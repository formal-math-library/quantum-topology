import Canon.Bridge.Proofs.Manifold3.Ohtsuki.MarkedForm
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.RingState
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.RingStep
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SlotSpan

/-!
# Insertion brackets as families with rings

An alternating sum over `K` insertions is zero or the value of a family with `K` rings and no
circle: the boxes stand on passengers behind a pure braid, and one leg of each is given to a ring.
The linking matrix of the strands other than rings and meridians is unimodular, so each meridian
is homologous to a combination of them.

## Main definitions

* `Canon.BraidGroup.pureClassMap`: the classes of combinations of pure braids.
* `Canon.BraidGroup.IsRinged`: factors given to rings.

## Main results

* `Canon.BraidGroup.exists_isRinged`
* `Canon.BraidGroup.exists_ringState`
-/

noncomputable section

namespace Canon.BraidGroup

open Function MonoidAlgebra
open scoped commutatorElement

variable {n M K : ℕ}

/-- The classes of a combination of pure braids with numbers. -/
def pureClassMap (n : ℕ) (φ : Fin n → ℤ) :
    MonoidAlgebra ℚ (pureBraidGroup n) →ₗ[ℚ] HomologySphereClass →₀ ℚ :=
  (classMap n φ).comp (mapDomainAlgHom ℚ ℚ (pureBraidGroup n).subtype).toLinearMap

/-- On a pure braid the class map gives its closure class. -/
theorem pureClassMap_of (φ : Fin n → ℤ) (x : pureBraidGroup n) :
    pureClassMap n φ (of ℚ _ x) = closureClass (x : BraidGroup n) φ := by
  simp only [pureClassMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply, mapDomainAlgHom_of,
    classMap_of]
  rfl

/-- Pure factors move around the closure. -/
theorem pureClassMap_mul_comm (φ : Fin n → ℤ) (a b : MonoidAlgebra ℚ (pureBraidGroup n)) :
    pureClassMap n φ (a * b) = pureClassMap n φ (b * a) := by
  induction a using MonoidAlgebra.induction_on with
  | of x =>
    induction b using MonoidAlgebra.induction_on with
    | of y =>
      rw [← map_mul, ← map_mul, pureClassMap_of, pureClassMap_of, Subgroup.coe_mul,
        Subgroup.coe_mul]
      exact closureClass_mul_comm _ (MonoidHom.mem_ker.1 y.2) φ
    | add b b' hb hb' => simp only [mul_add, add_mul, map_add, hb, hb']
    | smul c b hb => simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, map_smul, hb]
  | add a a' ha ha' => simp only [mul_add, add_mul, map_add, ha, ha']
  | smul c a ha => simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, map_smul, ha]

/-- The factors `b` of pure braids are given, through `ι`, to the packets `P` with rings and
meridians at the new positions. -/
structure IsRinged (φ : Fin n → ℤ) (b : Fin K → pureBraidGroup n) (p : Fin K → Fin n)
    (ι : pureBraidGroup n →* pureBraidGroup M) (P : Fin K → Bool → pureBraidGroup M)
    (e : Fin n ⊕ (Fin K ⊕ Fin K) ≃ Fin M) (ψ : Fin M → ℤ) : Prop where
  /-- The new positions are framed `0`. -/
  framing : ∀ x, ψ (e x) = Sum.elim φ 0 x
  /-- The classes are kept. -/
  classMap_eq : ∀ a, pureClassMap M ψ (mapDomainAlgHom ℚ ℚ ι a *
      (List.ofFn fun k => of ℚ _ (P k true) - of ℚ _ (P k false)).prod) =
    pureClassMap n φ (a * (List.ofFn fun k => of ℚ _ (b k) - 1).prod)
  forget_old : ∀ v y, forgetStrand (e (.inl v)) (ι y) = ι (forgetStrand v y)
  forget_new : ∀ x y, forgetStrand (e (.inr x)) (ι y) = ι y
  count_old : ∀ y a a', crossingCount (ι y : BraidGroup M) id s(e (.inl a), e (.inl a')) =
    crossingCount (y : BraidGroup n) id s(a, a')
  forget_packet : ∀ k o v, v ≠ p k → forgetStrand v (b k) = b k →
    forgetStrand (e (.inl v)) (P k o) = P k o
  forget_other : ∀ k l o, k ≠ l → forgetStrand (e (.inr (.inl k))) (P l o) = P l o
  forget_ring : ∀ k, forgetStrand (e (.inr (.inl k))) (P k true) =
    forgetStrand (e (.inr (.inl k))) (P k false)
  /-- A packet links the meridian once with the old position and minus once with the ring. -/
  count_packet : ∀ k o a a', crossingCount (P k o : BraidGroup M) id s(a, a') =
    (if s(e (.inl (p k)), e (.inr (.inr k))) = s(a, a') then 2 else 0) -
      if s(e (.inr (.inr k)), e (.inr (.inl k))) = s(a, a') then 2 else 0

/-- **Each factor given to a ring.** -/
theorem exists_isRinged : ∀ (K : ℕ) {n : ℕ} (φ : Fin n → ℤ) (b : Fin K → pureBraidGroup n)
    (p : Fin K → Fin n), (∀ k, b k ∈ commutator (pureBraidGroup n)) →
    (∀ k, forgetStrand (p k) (b k) = 1) →
    ∃ (M : ℕ) (ι : pureBraidGroup n →* pureBraidGroup M) (P : Fin K → Bool → pureBraidGroup M)
      (e : Fin n ⊕ (Fin K ⊕ Fin K) ≃ Fin M) (ψ : Fin M → ℤ), IsRinged φ b p ι P e ψ
  | 0, n, φ, b, p, _, _ => by
    refine ⟨n, MonoidHom.id _, fun k => k.elim0, Equiv.sumEmpty _ _, φ, ?_⟩
    constructor
    case framing => rintro (a | (k | k)); exacts [rfl, k.elim0, k.elim0]
    case classMap_eq => simp
    case forget_old => intro v y; rfl
    case forget_new => rintro (k | k) <;> exact k.elim0
    case count_old => intro y a a'; rfl
    all_goals exact fun k => k.elim0
  | K + 1, n, φ, b, p, hb, hp => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := (p (Fin.last K)).2; omega⟩
    obtain ⟨h, A, hcls, hAold, hhold, hkill, hAcount⟩ := exists_ring_step (p (Fin.last K))
    set y := b (Fin.last K) with hy
    set ι₂ := (pureInclusion (n + 2)).comp (pureInclusion (n + 1)) with hι₂
    have hιold : ∀ (v : Fin (n + 1)) x, forgetStrand v.castSucc.castSucc (ι₂ x) =
        ι₂ (forgetStrand v x) := fun v x => by
      simp [ι₂, forgetStrand_pureInclusion]
    have hιR : ∀ x, forgetStrand (Fin.last (n + 2)) (ι₂ x) = ι₂ x := fun x =>
      forgetStrand_last_pureInclusion _
    have hιm : ∀ x, forgetStrand (Fin.last (n + 1)).castSucc (ι₂ x) = ι₂ x := fun x => by
      simp [ι₂, forgetStrand_pureInclusion, forgetStrand_last_pureInclusion]
    have hιcount : ∀ x (a a' : Fin (n + 1)), crossingCount (ι₂ x : BraidGroup (n + 3)) id
        s(a.castSucc.castSucc, a'.castSucc.castSucc) =
          crossingCount (x : BraidGroup (n + 1)) id s(a, a') := fun x a a' => by
      simp only [ι₂, MonoidHom.comp_apply, coe_pureInclusion, crossingCount_inclusion]
      exact crossingCount_comp (x : BraidGroup (n + 1)) id
        (e := fun a => a.castSucc.castSucc)
        ((Fin.castSucc_injective _).comp (Fin.castSucc_injective _)) s(a, a')
    have hcomm : ∀ {N N' : ℕ} (f : pureBraidGroup N →* pureBraidGroup N') {x : pureBraidGroup N},
        x ∈ commutator (pureBraidGroup N) → f x ∈ commutator (pureBraidGroup N') :=
      fun {N N'} f {x} hx => by
        have := Subgroup.mem_map_of_mem f hx
        rw [_root_.commutator_def, Subgroup.map_commutator] at this
        rw [_root_.commutator_def]
        exact Subgroup.commutator_mono le_top le_top this
    obtain ⟨M, ι, P, e, ψ, ih⟩ := exists_isRinged K (Fin.snoc (Fin.snoc φ 0) 0)
      (fun k => ι₂ (b k.castSucc)) (fun k => (p k.castSucc).castSucc.castSucc)
      (fun k => hcomm ι₂ (hb _)) fun k => by rw [hιold, hp, map_one]
    -- the positions
    let R : Fin (n + 3) := Fin.last (n + 2)
    let m : Fin (n + 3) := (Fin.last (n + 1)).castSucc
    let new : Fin (n + 1) ⊕ (Fin (K + 1) ⊕ Fin (K + 1)) → Fin M := Sum.elim
      (fun a => e (.inl a.castSucc.castSucc))
      (Sum.elim (Fin.snoc (fun k => e (.inr (.inl k))) (e (.inl R)))
        (Fin.snoc (fun k => e (.inr (.inr k))) (e (.inl m))))
    have hbij : Bijective new := by
      refine (Fintype.bijective_iff_surjective_and_card new).2 ⟨fun x => ?_, ?_⟩
      · obtain ⟨(a | (k | k)), rfl⟩ := e.surjective x
        · induction a using Fin.lastCases with
          | last => exact ⟨.inr (.inl (Fin.last K)), by simp [new, R]⟩
          | cast a =>
            induction a using Fin.lastCases with
            | last => exact ⟨.inr (.inr (Fin.last K)), by simp [new, m]⟩
            | cast a => exact ⟨.inl a, rfl⟩
        · exact ⟨.inr (.inl k.castSucc), by simp [new]⟩
        · exact ⟨.inr (.inr k.castSucc), by simp [new]⟩
      · have := Fintype.card_congr e
        simp only [Fintype.card_sum, Fintype.card_fin] at this ⊢
        omega
    let D : Bool → pureBraidGroup (n + 3) := fun o => if o then A * h y else A
    refine ⟨M, ι.comp ι₂, Fin.snoc P fun o => ι (D o), Equiv.ofBijective new hbij, ψ, ?_⟩
    have hnew : ∀ x, Equiv.ofBijective new hbij x = new x := fun x => rfl
    constructor
    all_goals try simp only [hnew]
    case framing =>
      rintro (a | (k | k))
      · simp [new, ih.framing]
      all_goals
        induction k using Fin.lastCases with
        | last => simp [new, ih.framing, R, m]
        | cast k => simp [new, ih.framing]
    case classMap_eq =>
      intro a
      -- the last factor on its ring
      have hstep : ∀ a : MonoidAlgebra ℚ (pureBraidGroup (n + 1)),
          pureClassMap (n + 3) (Fin.snoc (Fin.snoc φ 0) 0)
            (mapDomainAlgHom ℚ ℚ ι₂ a * (of ℚ _ (D true) - of ℚ _ (D false))) =
          pureClassMap (n + 1) φ (a * (of ℚ _ y - 1)) := fun a => by
        induction a using MonoidAlgebra.induction_on with
        | of X =>
          have h₁ := hcls φ X y (hb _)
          have h₀ := hcls φ X 1 (one_mem _)
          rw [map_one, mul_one, mul_one] at h₀
          simp only [mapDomainAlgHom_of, mul_sub, mul_one, map_sub, ← map_mul, pureClassMap_of]
          rw [h₁, h₀]
          rfl
        | add a a' ha ha' => simp only [map_add, add_mul, ha, ha']
        | smul c a ha => simp only [map_smul, Algebra.smul_mul_assoc, ha]
      set a' := a * (List.ofFn fun k : Fin K => of ℚ _ (b k.castSucc) - 1).prod
      set Δ := of ℚ (pureBraidGroup (n + 3)) (D true) - of ℚ _ (D false) with hΔ
      have hprod : mapDomainAlgHom ℚ ℚ ι₂ (List.ofFn fun k : Fin K =>
          of ℚ _ (b k.castSucc) - 1).prod =
          (List.ofFn fun k : Fin K => of ℚ _ (ι₂ (b k.castSucc)) - 1).prod := by
        rw [map_list_prod, List.map_ofFn]
        simp [comp_def, map_sub]
      have hcomp : mapDomainAlgHom ℚ ℚ (ι.comp ι₂) a =
          mapDomainAlgHom ℚ ℚ ι (mapDomainAlgHom ℚ ℚ ι₂ a) := by
        induction a using MonoidAlgebra.induction_on with
        | of X => simp only [mapDomainAlgHom_of]; rfl
        | add a a' ha ha' => simp only [map_add, ha, ha']
        | smul c a ha => simp only [map_smul, ha]
      calc pureClassMap M ψ (mapDomainAlgHom ℚ ℚ (ι.comp ι₂) a * _)
          = pureClassMap M ψ (mapDomainAlgHom ℚ ℚ ι (Δ * mapDomainAlgHom ℚ ℚ ι₂ a) *
              (List.ofFn fun k => of ℚ _ (P k true) - of ℚ _ (P k false)).prod) := by
            rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
              ← mul_assoc, pureClassMap_mul_comm]
            simp only [Fin.snoc_castSucc, Fin.snoc_last, hΔ, hcomp, map_mul, map_sub,
              mapDomainAlgHom_of, mul_assoc]
        _ = pureClassMap (n + 3) (Fin.snoc (Fin.snoc φ 0) 0)
              (mapDomainAlgHom ℚ ℚ ι₂ a' * Δ) := by
            rw [ih.classMap_eq, ← hprod, mul_assoc, ← map_mul (mapDomainAlgHom ℚ ℚ ι₂),
              pureClassMap_mul_comm]
        _ = _ := by
            rw [hstep, List.ofFn_succ', List.concat_eq_append, List.prod_append,
              List.prod_singleton, ← mul_assoc]
    case forget_old =>
      intro v x
      simp [new, ih.forget_old, hιold]
    case forget_new =>
      rintro (k | k) x
      all_goals
        induction k using Fin.lastCases with
        | last => simp [new, ih.forget_old, R, m, hιR, hιm]
        | cast k => simp [new, ih.forget_new]
    case count_old =>
      intro x a a'
      simp [new, ih.count_old, hιcount]
    case forget_packet =>
      intro k o v hv hfix
      induction k using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, new, Sum.elim_inl, ih.forget_old]
        refine congrArg ι ?_
        cases o <;> simp [D, hAold v hv, hhold v y hv hfix]
      | cast k =>
        simp only [Fin.snoc_castSucc, new, Sum.elim_inl]
        exact ih.forget_packet k o _ (fun e' => hv (by simpa using e')) (by rw [hιold, hfix])
    case forget_other =>
      intro k l o hkl
      induction k using Fin.lastCases with
      | last =>
        induction l using Fin.lastCases with
        | last => exact absurd rfl hkl
        | cast l =>
          simp only [new, Sum.elim_inr, Sum.elim_inl, Fin.snoc_last, Fin.snoc_castSucc]
          exact ih.forget_packet l o R (Fin.castSucc_lt_last _).ne' (hιR _)
      | cast k =>
        induction l using Fin.lastCases with
        | last => simp [new, ih.forget_new]
        | cast l =>
          simp only [new, Sum.elim_inr, Sum.elim_inl, Fin.snoc_castSucc]
          exact ih.forget_other k l o fun e' => hkl (by rw [e'])
    case forget_ring =>
      intro k
      induction k using Fin.lastCases with
      | last =>
        simp only [new, Sum.elim_inr, Sum.elim_inl, Fin.snoc_last, ih.forget_old]
        refine congrArg ι ?_
        simp [D, R, hkill y (hp _)]
      | cast k =>
        simp only [new, Sum.elim_inr, Sum.elim_inl, Fin.snoc_castSucc]
        exact ih.forget_ring k
    case count_packet =>
      intro k o a a'
      induction k using Fin.lastCases with
      | cast k =>
        simp only [new, Sum.elim_inr, Sum.elim_inl, Fin.snoc_castSucc]
        exact ih.count_packet k o a a'
      | last =>
        simp only [new, Sum.elim_inr, Sum.elim_inl, Fin.snoc_last]
        have hD : ∀ c c', crossingCount (D o : BraidGroup (n + 3)) id s(c, c') =
            (if s((p (Fin.last K)).castSucc.castSucc, m) = s(c, c') then 2 else 0) -
              if s(m, R) = s(c, c') then 2 else 0 := fun c c' => by
          cases o
          · exact hAcount c c'
          · show crossingCount ((A * h y : pureBraidGroup _) : BraidGroup (n + 3)) id _ = _
            rw [crossingCount_coe_mul, hAcount, crossingCount_eq_zero_of_mem_commutator
              (Subgroup.map_subtype_commutator (pureBraidGroup (n + 3)) ▸
                Subgroup.mem_map_of_mem _ (hcomm h (hb _))), add_zero]
        obtain ⟨x, rfl⟩ := e.surjective a
        obtain ⟨x', rfl⟩ := e.surjective a'
        rcases x with c | z
        · rcases x' with c' | z'
          · simp [ih.count_old, hD, R, m]
          · rw [Sym2.eq_swap, crossingCount_eq_zero_of_forgetStrand (ih.forget_new _ _)]
            simp
        · rw [crossingCount_eq_zero_of_forgetStrand (ih.forget_new _ _)]
          simp

/-- The box on three positions from `a` on, among pure braids. -/
theorem exists_box (N a : ℕ) (h : a + 2 < N) :
    ∃ b ∈ commutator (pureBraidGroup N), (b : BraidGroup N) = boxAt N a ∧
      forgetStrand ⟨a, by omega⟩ b = 1 := by
  let u : pureBraidGroup N := standardBand ⟨a + 1, by omega⟩ ⟨a, by simp⟩
  let v : pureBraidGroup N := standardBand ⟨a + 2, h⟩ ⟨a + 1, by simp⟩
  refine ⟨⁅u, v⁆, ?_, ?_, ?_⟩
  · rw [_root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v)
  · have hband : ∀ (i : ℕ) (hi : i + 1 < N),
        (standardBand (⟨i + 1, hi⟩ : Fin N) ⟨i, by simp⟩ : BraidGroup N) = natGen N i ^ 2 :=
      fun i hi => by
        rw [coe_standardBand]
        show inclusion _ (lastLoop (i + 1) (Fin.last i)) = _
        rw [lastLoop_last, map_pow, inclusion_natGen _ (by omega)]
    rw [show ((⁅u, v⁆ : pureBraidGroup N) : BraidGroup N) =
        ⁅(u : BraidGroup N), (v : BraidGroup N)⁆ from
      map_commutatorElement (pureBraidGroup N).subtype u v, hband a, hband (a + 1) h]
    rfl
  · rw [map_commutatorElement,
      show forgetStrand ⟨a, _⟩ u = 1 by simp [u, forgetStrand_standardBand],
      commutatorElement_one_left]

/-- The count of a product of packets is the sum of theirs. -/
theorem crossingCount_ofFn_prod {m : ℕ} (g : Fin m → pureBraidGroup n) (z : Sym2 (Fin n)) :
    crossingCount (((List.ofFn g).prod : pureBraidGroup n) : BraidGroup n) id z =
      ∑ k, crossingCount (g k : BraidGroup n) id z := by
  have h := congrArg Multiplicative.toAdd (map_list_prod (pureCrossingCount id z) (List.ofFn g))
  rw [List.map_ofFn, List.prod_ofFn, toAdd_prod] at h
  exact h

/-- The linking numbers of the strands, rings and meridians. -/
def startLinking (A : Matrix (Fin n) (Fin n) ℤ) (p : Fin K → Fin n) :
    Fin n ⊕ (Fin K ⊕ Fin K) → Fin n ⊕ (Fin K ⊕ Fin K) → ℤ
  | .inl a, .inl c => A a c
  | .inl a, .inr (.inr k) => if a = p k then 1 else 0
  | .inr (.inr k), .inl a => if a = p k then 1 else 0
  | .inr (.inl k), .inr (.inr l) => if k = l then -1 else 0
  | .inr (.inr k), .inr (.inl l) => if k = l then -1 else 0
  | _, _ => 0

/-- **An insertion bracket is zero or the value of a family with rings and no circle.** -/
theorem exists_ringState {x : HomologySphereClass →₀ ℚ} (hx : x ∈ insertionBrackets K) :
    x = 0 ∨ ∃ s : RingState K, s.value = x ∧ s.circles = ∅ ∧ ∀ k, s.kill k = {s.ring k} := by
  classical
  rcases exists_ringed_slots hx with rfl | ⟨N, hN, q, φ, -, rfl⟩
  · exact .inl rfl
  choose b hb hbbox hkill using fun k : Fin K => exists_box N (3 * k) (by omega)
  let p : Fin K → Fin N := fun k => ⟨3 * k, by omega⟩
  obtain ⟨C, hC, -⟩ := ofMul_of_eq_sum q
  let A : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun a c => if a = c then φ a else C s(a, c)
  have hbox : mapDomainAlgHom ℚ ℚ (inclusion hN) (slotProduct (3 * K) 0 K) =
      augmentationProd ℚ (List.ofFn fun k => (b k : BraidGroup N)) := by
    rw [slotProduct, augmentationProd, map_list_prod, List.map_ofFn, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun k => ?_))
    simp only [comp_apply, map_sub, map_one, mapDomainAlgHom_of, hbbox, Nat.zero_add]
    rw [inclusion_boxAt _ (show 3 * (k : ℕ) + 2 < 3 * K by omega)]
  rw [hbox]
  by_cases hcl : ∃ c, IsClosureClass (q : BraidGroup N) φ c
  swap
  · refine .inl (classMap_eq_zero_of_not_exists (fun y hy => ?_) hcl)
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hy
    rw [← commutator_eq_pureSeries, hbbox]
    exact boxAt_mem_commutator _ _
  have hdet : IsUnit A.det := (exists_isClosureClass_iff (f := id)
    (isComponentLabelling_of_injective q injective_id) surjective_id
    (fun a => by simp [A]) fun a c hac => by
      rw [show A a c = C s(a, c) by simp [A, hac]]
      exact (hC _).symm).1 hcl
  obtain ⟨M, ι, P, e, ψ, h⟩ := exists_isRinged K φ b p hb hkill
  let ring : Fin K ↪ Fin M := ((Embedding.inl).trans Embedding.inr).trans e.toEmbedding
  let mer : Fin K ↪ Fin M := ((Embedding.inr).trans Embedding.inr).trans e.toEmbedding
  have hring : ∀ k, ring k = e (.inr (.inl k)) := fun k => rfl
  have hmer : ∀ k, mer k = e (.inr (.inr k)) := fun k => rfl
  let L : Matrix (Fin M) (Fin M) ℤ :=
    Matrix.of fun x y => startLinking A p (e.symm x) (e.symm y)
  let v : Fin K → Fin M → ℤ := fun k x => Sum.elim (fun a => A⁻¹ a (p k)) 0 (e.symm x)
  have hL : ∀ i j, L (e i) (e j) = startLinking A p i j := fun i j => by simp [L]
  have hv : ∀ k i, v k (e i) = Sum.elim (fun a => A⁻¹ a (p k)) 0 i := fun k i => by simp [v]
  have hcount : ∀ U : Fin K → Bool, ∀ x y, x ≠ y →
      crossingCount ((ι q * (List.ofFn fun k => P k (U k)).prod : pureBraidGroup M) :
        BraidGroup M) id s(x, y) = 2 * L x y := fun U x y hxy => by
    obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective y
    rw [hL, crossingCount_coe_mul, crossingCount_ofFn_prod]
    simp only [h.count_packet, Finset.sum_sub_distrib]
    have hnew : ∀ u w, crossingCount (ι q : BraidGroup M) id s(e (.inr u), w) = 0 := fun u w =>
      crossingCount_eq_zero_of_forgetStrand (h.forget_new u q) w
    have hnew' : ∀ a u, crossingCount (ι q : BraidGroup M) id s(e (.inl a), e (.inr u)) = 0 :=
      fun a u => by rw [Sym2.eq_swap, hnew]
    have hij : i ≠ j := fun hh => hxy (by rw [hh])
    rcases i with a | (k | k) <;> rcases j with c | (l | l) <;>
      simp only [startLinking, hnew, hnew', Sym2.eq_iff, e.injective.eq_iff, Sum.inl.injEq,
        Sum.inr.injEq, reduceCtorEq, false_and, and_false, or_false, false_or, if_false,
        Finset.sum_const_zero]
    · rw [h.count_old, hC, show A a c = C s(a, c) from if_neg fun hac => hij (by rw [hac])]
      ring
    case inl.inr.inr =>
      rw [Finset.sum_eq_single l (fun x _ hx => if_neg fun hh => hx hh.2) (by simp)]
      simp [eq_comm]
    case inr.inr.inl =>
      rw [Finset.sum_eq_single k (fun x _ hx => if_neg fun hh => hx hh.2) (by simp)]
      simp [eq_comm]
    case inr.inl.inr.inr =>
      rw [Finset.sum_eq_single k (fun x _ hx => if_neg fun hh => hx hh.2) (by simp)]
      by_cases hkl : k = l <;> simp [hkl]
    case inr.inr.inr.inl =>
      rw [Finset.sum_eq_single l (fun x _ hx => if_neg fun hh => hx hh.2) (by simp)]
      by_cases hkl : k = l <;> simp [hkl, eq_comm]
    all_goals simp
  have hdiag : ∀ x, L x x = ψ x := fun x => by
    obtain ⟨i, rfl⟩ := e.surjective x
    rw [hL, h.framing]
    rcases i with a | (k | k) <;> simp [startLinking, A]
  have hlk : ∀ k x, L (ring k) x = if x = mer k then -1 else 0 := fun k x => by
    obtain ⟨i, rfl⟩ := e.surjective x
    rw [hring, hmer, hL]
    rcases i with a | (l | l) <;> simp [startLinking, eq_comm]
  have hzero : ∀ k x, x ∈ (∅ : Finset (Fin M)) ∨ x ∈ Set.range ring ∨ x ∈ Set.range mer →
      v k x = 0 := fun k x hx => by
    obtain ⟨(a | u), rfl⟩ := e.surjective x
    · simp [hring, hmer] at hx
    · simp [hv]
  have hcomb : ∀ k x, x ∉ Set.range ring → x ∉ Set.range mer →
      (L.mulVec (Pi.single (mer k) 1 - v k)) x = 0 := fun k x hr hm => by
    obtain ⟨i, rfl⟩ := e.surjective x
    rcases i with a | (l | l)
    · rw [Matrix.mulVec_sub, Matrix.mulVec_single_one, Pi.sub_apply, sub_eq_zero, Matrix.col_apply,
        hmer, hL, Matrix.mulVec, dotProduct, ← Equiv.sum_comp e, Fintype.sum_sum_type]
      simp only [hL, hv, startLinking, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero]
      rw [← Matrix.mul_apply, A.mul_nonsing_inv hdet, Matrix.one_apply]
    · exact absurd ⟨l, rfl⟩ hr
    · exact absurd ⟨l, rfl⟩ hm
  refine .inr ⟨
    { size := M
      φ := ψ
      base := ι q
      packet := P
      ring := ring
      meridian := mer
      circles := ∅
      kill := fun k => {ring k}
      lk := L
      comb := v
      meridian_ne_ring := fun k l hkl => by simpa using e.injective hkl
      ring_notMem := fun k => Finset.notMem_empty _
      meridian_notMem := fun k => Finset.notMem_empty _
      forget_base := fun k => h.forget_new _ _
      forget_packet := h.forget_other
      ring_mem_kill := fun k => Finset.mem_singleton_self _
      kill_subset := fun k => Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
      card_kill_le := fun x => le_trans (Finset.card_le_one.2 fun k hk l hl => ring.injective <| by
        simp only [Finset.mem_filter, Finset.mem_singleton] at hk hl
        exact hk.2.symm.trans hl.2) one_le_two
      forget_kill := fun k => by
        rw [← Finset.insert_empty, forgetStrands_insert (Finset.notMem_empty _),
          forgetStrands_empty, MonoidHom.comp_id]
        exact h.forget_ring k
      crossingCount_eq := hcount
      lk_diag := hdiag
      lk_ring := hlk
      lk_circle := fun x hx => absurd hx (Finset.notMem_empty _)
      φ_circle := fun x hx => absurd hx (Finset.notMem_empty _)
      comb_eq_zero := hzero
      lk_comb := fun k x _ => hcomb k x }, ?_, rfl, fun k => rfl⟩
  -- the value
  have e₁ := h.classMap_eq (of ℚ _ q)
  simp only [mapDomainAlgHom_of, pureClassMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_mul, map_list_prod, List.map_ofFn, comp_def, map_sub, map_one] at e₁
  simp only [RingState.value, augmentationProd, List.map_ofFn, comp_def]
  exact e₁

end Canon.BraidGroup

end
