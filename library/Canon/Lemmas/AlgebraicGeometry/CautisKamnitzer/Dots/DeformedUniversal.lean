/-
Universal deformed chains over intersections of stack charts.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Overlap
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedCoordinates
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.StackChart
import Mathlib.Algebra.DualNumber

/-!
# Universal deformed chains

Over the dual numbers of the ring of an intersection of charts, one of them a stack chart, there is
a deformed chain in every direction which is universal among deformed chains framed by those charts
over all algebras with an element of square zero. On one stack chart this holds by coordinates, and
the others cut out an open subset, whose ring is a localisation: a unit modulo the deformation
parameter is a unit.

## Main definitions and results

* `CautisKamnitzer.IsDeformedFramed`: framed by every frame of a set.
* `CautisKamnitzer.IsUniversalDeformed`: the universal property.
* `CautisKamnitzer.exists_isUniversalDeformed`: existence, reducing to the universal chain.
-/

noncomputable section

open DualNumber TrivSqZeroExt

namespace DualNumber

variable {R B : Type*} [CommRing R] [Algebra ℂ R] [CommRing B] [Algebra ℂ B]

omit [Algebra ℂ R] in
/-- A dual number in terms of `ε`. -/
theorem inl_fst_add_inl_snd_mul_eps (x : R[ε]) : inl x.fst + inl x.snd * ε = x := by
  ext <;> simp

/-- Maps of algebras out of dual numbers agree if they do on the ring and at `ε`. -/
theorem algHom_eq_of_inl_of_eps {f g : R[ε] →ₐ[ℂ] B} (h : ∀ r : R, f (inl r) = g (inl r))
    (hε : f ε = g ε) : f = g :=
  AlgHom.ext fun x => by
    conv_lhs => rw [← inl_fst_add_inl_snd_mul_eps x, map_add, map_mul, h, h, hε]
    conv_rhs => rw [← inl_fst_add_inl_snd_mul_eps x, map_add, map_mul]

/-- The map out of dual numbers given on the ring and at `ε`. -/
def extendHom (f : R →ₐ[ℂ] B) (e : B) (he : e * e = 0) : R[ε] →ₐ[ℂ] B :=
  DualNumber.lift ⟨(f, e), he, fun _ => Commute.all _ _⟩

theorem extendHom_inl (f : R →ₐ[ℂ] B) (e : B) (he : e * e = 0) (r : R) :
    extendHom f e he (inl r) = f r :=
  lift_apply_inl _ r

theorem extendHom_eps (f : R →ₐ[ℂ] B) (e : B) (he : e * e = 0) : extendHom f e he ε = e :=
  lift_apply_eps _

/-- Forgetting `ε` is a local homomorphism. -/
theorem isLocalHom_fstHom : IsLocalHom (fstHom ℂ R R).toRingHom :=
  ⟨fun _ hx => isUnit_iff_isUnit_fst.2 hx⟩

end DualNumber

namespace CautisKamnitzer

open Submodule Chain

variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R] [Algebra ℂ A] [Algebra ℂ B]
  [Algebra ℂ R] {N n : ℕ}

/-- The members are framed by every frame of the set. -/
def IsDeformedFramed (S : Finset (Frame N n)) (L : ℕ → Submodule A (Fin 2 × Fin N → A)) : Prop :=
  ∀ s ∈ S, ∀ i : Fin (n + 1), (L i).IsFramed (s i)

omit [Algebra ℂ A] [Algebra ℂ B] in
/-- Base change keeps frames. -/
theorem IsDeformedFramed.map {S : Finset (Frame N n)} {L : ℕ → Submodule A (Fin 2 × Fin N → A)}
    (h : IsDeformedFramed S L) (f : A →+* B) : IsDeformedFramed S fun k => coordMap f (L k) :=
  fun s hs i => (h s hs i).imp' (fun M => M.map f) fun _ hM => hM.coordMap f

/-- `L` is universal among the deformed chains in the direction `c` framed by the set `S`. -/
def IsUniversalDeformed (S : Finset (Frame N n)) (c : Fin n → ℂ)
    (L : ℕ → Submodule R[ε] (Fin 2 × Fin N → R[ε])) : Prop :=
  IsDeformedChain n (deformationParam c ε) L ∧ IsDeformedFramed S L ∧
    ∀ (B : Type) [CommRing B] [Algebra ℂ B] (e : B),
      e * e = 0 → ∀ L' : ℕ → Submodule B (Fin 2 × Fin N → B),
        IsDeformedChain n (deformationParam c e) L' → IsDeformedFramed S L' →
          ∃! φ : R[ε] →ₐ[ℂ] B, φ ε = e ∧ ∀ k ≤ n, coordMap φ.toRingHom (L k) = L' k

omit [Algebra ℂ A] in
/-- A deformed chain has one system of coordinates. -/
theorem HasStepCoords.unique {w : ℕ → Fin 2} {hn : n ≤ N}
    {L : ℕ → Submodule A (Fin 2 × Fin N → A)} {t t' : Fin n → A} (hL : IsStackFramed w hn L)
    (h : HasStepCoords w hn L t) (h' : HasStepCoords w hn L t') : t = t' := by
  funext i
  obtain ⟨v, hv, h0, h1, ht⟩ := h i
  obtain ⟨v', hv', h0', h1', ht'⟩ := h' i
  rw [← ht, ← ht']
  obtain ⟨M, hM⟩ := hL (i + 1) i.2
  refine congrFun (sub_eq_zero.1 (hM.eq_zero_of_comp (sub_mem hv hv') (funext fun l => ?_))) _
  rw [stack_succ w (i.2.trans_le hn), Function.comp_apply, Pi.sub_apply, Pi.zero_apply]
  refine Fin.lastCases ?_ (fun j => ?_) l
  · rw [Fin.snoc_last, h1, h1', sub_self]
  · rw [Fin.snoc_castSucc, show v (stack w _ j) = 0 from congrFun h0 j,
      show v' (stack w _ j) = 0 from congrFun h0' j, sub_zero]

omit [Algebra ℂ A] in
/-- A deformed framed chain is stack framed by the word of a stack frame. -/
theorem IsDeformedFramed.isStackFramed {w : ℕ → Fin 2} {hn : n ≤ N} {S : Finset (Frame N n)}
    {L : ℕ → Submodule A (Fin 2 × Fin N → A)} (h : IsDeformedFramed S L)
    (hw : stackFrame w hn ∈ S) : IsStackFramed w hn L :=
  fun k hk => h _ hw ⟨k, Nat.lt_succ_of_le hk⟩

/-- Maps of algebras with the same composite give the same base change. -/
theorem coordMap_algHom_comp {C : Type} [CommRing C] [Algebra ℂ C] (g : B →ₐ[ℂ] C) (f : A →ₐ[ℂ] B)
    (L : Submodule A (Fin 2 × Fin N → A)) :
    coordMap g.toRingHom (coordMap f.toRingHom L) = coordMap (g.comp f).toRingHom L :=
  coordMap_coordMap f.toRingHom g.toRingHom L

/-- A stack chart carries a universal deformed chain, which reduces to a universal chain. -/
theorem exists_isUniversalDeformed_stack (w : ℕ → Fin 2) (hn : n < N) (c : Fin n → ℂ) :
    ∃ (L : ℕ → Submodule (MvPolynomial (Fin n) ℂ)[ε] (Fin 2 × Fin N → (MvPolynomial (Fin n) ℂ)[ε]))
      (K : Chain (MvPolynomial (Fin n) ℂ) N n),
      IsUniversalDeformed {stackFrame w hn.le} c L ∧ K.IsUniversalFor {stackFrame w hn.le} ∧
        ∀ k ≤ n, coordMap (fstHom ℂ _ _).toRingHom (L k) = K.member k := by
  let P := MvPolynomial (Fin n) ℂ
  obtain ⟨L, hL, hfr, hco⟩ := exists_isDeformedChain (A := P[ε]) w hn c eps_mul_eps
    fun i => inl (MvPolynomial.X i)
  have hS : IsDeformedFramed {stackFrame w hn.le} L := fun s hs i => by
    obtain rfl := Finset.mem_singleton.1 hs
    exact hfr i (Nat.le_of_lt_succ i.2)
  have huniv : IsUniversalDeformed {stackFrame w hn.le} c L := by
    refine ⟨hL, hS, fun B _ _ e he L' hL' hfr' => ?_⟩
    have hw' := hfr'.isStackFramed (Finset.mem_singleton_self _)
    obtain ⟨t, ht⟩ := exists_hasStepCoords hw'
    let φ := extendHom (MvPolynomial.aeval t) e he
    have hφt : φ.toRingHom ∘ (fun i => inl (MvPolynomial.X i)) = t := funext fun i =>
      (extendHom_inl (MvPolynomial.aeval t) e he _).trans (MvPolynomial.aeval_X t i)
    have hpar (ψ : P[ε] →ₐ[ℂ] B) (hψ : ψ ε = e) :
        (fun k => ψ.toRingHom (deformationParam c ε k)) = deformationParam c e := funext fun k =>
      (map_deformationParam ψ c ε k).trans (by rw [hψ])
    refine ⟨φ, ⟨extendHom_eps _ e he, fun k hk => ?_⟩, fun ψ hψ => ?_⟩
    · have hd := hL.map φ.toRingHom
      rw [hpar φ (extendHom_eps _ e he)] at hd
      have hc := hco.map φ.toRingHom
      rw [hφt] at hc
      exact hd.eq_of_hasStepCoords hL' ((hS.map φ.toRingHom).isStackFramed
        (Finset.mem_singleton_self _)) hw' hc ht hk
    · have hc : HasStepCoords w hn.le L' fun i => ψ (inl (MvPolynomial.X i)) := fun i => by
        obtain ⟨v, hv, h⟩ := hco.map ψ.toRingHom i
        exact ⟨v, hψ.2 (i + 1) i.2 ▸ hv, h⟩
      have := hc.unique hw' ht
      refine algHom_eq_of_inl_of_eps (fun r => ?_) (hψ.1.trans (extendHom_eps _ e he).symm)
      refine (DFunLike.congr_fun (MvPolynomial.algHom_ext (f := ψ.comp (inlAlgHom ℂ P P))
        (g := φ.comp (inlAlgHom ℂ P P)) fun i => ?_) r)
      exact (congrFun this i).trans (congrFun hφt i).symm
  have hd := hL.map (fstHom ℂ P P).toRingHom
  have hf := hS.map (fstHom ℂ P P).toRingHom
  obtain ⟨K, hK⟩ := hd.exists_chain (fun k _ =>
    (map_deformationParam (fstHom ℂ P P) c ε k).trans (by
      rw [show fstHom ℂ P P ε = 0 from fst_eps, deformationParam_zero]))
    (hf _ (Finset.mem_singleton_self _))
  refine ⟨L, K, huniv, ⟨fun s hs i => ?_, fun A _ _ K' hK' => ?_⟩, fun k hk => (hK k hk).symm⟩
  · rw [← member_eq_space K i.2, hK i (Nat.le_of_lt_succ i.2)]
    exact hf s hs i
  · have h' : IsDeformedChain n (deformationParam c (0 : A)) K'.member := by
      rw [funext fun k => deformationParam_zero (A := A) c k]
      exact K'.isDeformedChain_member
    have hf' : IsDeformedFramed {stackFrame w hn.le} K'.member := fun s hs i => by
      rw [member_eq_space K' i.2]
      exact hK' s hs i
    obtain ⟨φ, hφ, huq⟩ := huniv.2.2 A (0 : A) (mul_zero 0) K'.member h' hf'
    have hfac (ψ : P →ₐ[ℂ] A) {k : ℕ} (hk : k ≤ n) :
        (K.map ψ.toRingHom).member k = coordMap (ψ.comp (fstHom ℂ P P)).toRingHom (L k) := by
      rw [member_map, hK k hk, coordMap_algHom_comp]
    have hφfst : (φ.comp (inlAlgHom ℂ P P)).comp (fstHom ℂ P P) = φ :=
      algHom_eq_of_inl_of_eps (fun r => congrArg (fun x : P => φ (inl x)) (fst_inl P r))
        (((congrArg (fun x : P => φ (inl x)) fst_eps).trans
          (by rw [inl_zero, map_zero])).trans hφ.1.symm)
    refine ⟨φ.comp (inlAlgHom ℂ P P), ext_member fun k hk => ?_, fun ψ hψ => ?_⟩
    · rw [hfac _ hk, hφfst, hφ.2 k hk]
    · have := huq (ψ.comp (fstHom ℂ P P))
        ⟨(congrArg ψ fst_eps).trans (map_zero ψ), fun k hk => by rw [← hfac ψ hk, hψ]⟩
      exact AlgHom.ext fun r =>
        ((congrArg ψ (fst_inl P r)).symm.trans (DFunLike.congr_fun this (inl r)))

/-- **The universal deformed chain.** If a set of frames contains a stack frame, the dual numbers
over the ring of the universal chain carry a universal deformed chain reducing to it. -/
theorem exists_isUniversalDeformed {S : Finset (Frame N n)} {W : Chain R N n}
    (hW : W.IsUniversalFor S) {w : ℕ → Fin 2} (hn : n < N) (hw : stackFrame w hn.le ∈ S)
    (c : Fin n → ℂ) :
    ∃ L : ℕ → Submodule R[ε] (Fin 2 × Fin N → R[ε]), IsUniversalDeformed S c L ∧
      ∀ k ≤ n, coordMap (fstHom ℂ R R).toRingHom (L k) = W.member k := by
  let P := MvPolynomial (Fin n) ℂ
  obtain ⟨L₀, K, hL₀, hK, hred⟩ := exists_isUniversalDeformed_stack w hn c
  obtain ⟨χ, hχ, -⟩ := hK.2 R W fun s hs => by
    obtain rfl := Finset.mem_singleton.1 hs
    exact hW.1 _ hw
  let Φ : P[ε] →ₐ[ℂ] R[ε] := extendHom ((inlAlgHom ℂ R R).comp χ) ε eps_mul_eps
  have hΦ : (fstHom ℂ R R).comp Φ = χ.comp (fstHom ℂ P P) :=
    algHom_eq_of_inl_of_eps
      (fun r => (congrArg fst (extendHom_inl _ _ eps_mul_eps r)).trans
        ((fst_inl R (χ r)).trans (congrArg χ (fst_inl P r)).symm))
      ((congrArg fst (extendHom_eps _ _ eps_mul_eps)).trans
        (fst_eps.trans ((map_zero χ).symm.trans (congrArg χ fst_eps).symm)))
  let L := fun k => coordMap Φ.toRingHom (L₀ k)
  have hLW (k : ℕ) (hk : k ≤ n) : coordMap (fstHom ℂ R R).toRingHom (L k) = W.member k := by
    rw [coordMap_algHom_comp, hΦ, ← coordMap_algHom_comp, hred k hk, ← hχ, member_map]
  have hLd : IsDeformedChain n (deformationParam c ε) L := by
    have := hL₀.1.map Φ.toRingHom
    rwa [show (fun k => Φ.toRingHom (deformationParam c ε k)) = deformationParam c ε from
      funext fun k => (map_deformationParam Φ c ε k).trans (by
        rw [show Φ ε = ε from extendHom_eps _ _ eps_mul_eps])] at this
  refine ⟨L, ⟨hLd, fun s hs i => ?_, fun B _ _ e he L' hL' hfr' => ?_⟩, hLW⟩
  · have := DualNumber.isLocalHom_fstHom (R := R)
    obtain ⟨M, hM⟩ := hL₀.2.1 _ (Finset.mem_singleton_self _) i
    refine (hM.coordMap Φ.toRingHom).isFramed_of_isLocalHom (fstHom ℂ R R).toRingHom ?_
    rw [hLW i (Nat.le_of_lt_succ i.2), member_eq_space W i.2]
    exact hW.1 s hs i
  obtain ⟨φ', hφ', huq⟩ := hL₀.2.2 B e he L' hL' fun s hs i => by
    obtain rfl := Finset.mem_singleton.1 hs
    exact hfr' _ hw i
  let ψ : P →ₐ[ℂ] B := φ'.comp (inlAlgHom ℂ P P)
  obtain ⟨χ₁, hχ₁⟩ := exists_map_universalChain_eq (hK.1 _ (Finset.mem_singleton_self _))
  have hu : IsUnit (ψ (χ₁ (∏ t ∈ S, frameMinor (stackFrame w hn.le) t))) := by
    let π : B →ₐ[ℂ] B ⧸ Ideal.span {e} := Ideal.Quotient.mkₐ ℂ _
    have hπe : π e = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self e)
    have hπ : (π.comp ψ).comp (fstHom ℂ P P) = π.comp φ' :=
      algHom_eq_of_inl_of_eps (fun r => congrArg (fun x => π (φ' (inl x))) (fst_inl P r))
        ((congrArg (fun x => π (φ' (inl x))) fst_eps).trans
          (by rw [inl_zero, map_zero, map_zero]; exact ((congrArg π hφ'.1).trans hπe).symm))
    have hu' : IsUnit (π (ψ (χ₁ (∏ t ∈ S, frameMinor (stackFrame w hn.le) t)))) := by
      rw [show π (ψ (χ₁ (∏ t ∈ S, frameMinor (stackFrame w hn.le) t))) =
        (π.comp ψ).comp χ₁ (∏ t ∈ S, frameMinor (stackFrame w hn.le) t) from rfl, map_prod,
        IsUnit.prod_iff]
      refine fun t ht => (isFramedBy_map_universalChain_iff _ t _).1 fun i => ?_
      have e1 : (universalChain (stackFrame w hn.le)).map ((π.comp ψ).comp χ₁).toRingHom =
          K.map (π.comp ψ).toRingHom :=
        ((universalChain _).map_map χ₁.toRingHom (π.comp ψ).toRingHom).symm.trans (by rw [hχ₁])
      rw [e1, ← member_eq_space _ i.2, member_map, ← hred i (Nat.le_of_lt_succ i.2),
        coordMap_algHom_comp, hπ, ← coordMap_algHom_comp, hφ'.2 i (Nat.le_of_lt_succ i.2)]
      obtain ⟨M, hM⟩ := hfr' t ht i
      exact ⟨_, hM.coordMap π.toRingHom⟩
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 hu'
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1
      ((map_mul π _ _).trans (hy.trans (map_one π).symm)))
    exact .of_mul_eq_one (y * (1 - b * e)) (by linear_combination (-(1 - b * e)) * hb - b * b * he)
  let := χ.toRingHom.toAlgebra
  have hloc : IsLocalization.Away (χ₁ (∏ t ∈ S, frameMinor (stackFrame w hn.le) t)) R :=
    hK.isLocalizationAway hW (Finset.singleton_subset_iff.2 hw) hχ hχ₁
  let ψR : R →ₐ[ℂ] B :=
    { IsLocalization.Away.lift _ (g := ψ.toRingHom) hu with
      commutes' := fun r => by
        show IsLocalization.Away.lift _ (g := ψ.toRingHom) hu (algebraMap ℂ R r) = _
        rw [← χ.commutes r]
        exact (IsLocalization.Away.lift_eq _ hu (algebraMap ℂ P r)).trans (ψ.commutes r) }
  let φ := extendHom ψR e he
  have hφΦ : φ.comp Φ = φ' :=
    algHom_eq_of_inl_of_eps
      (fun r => (congrArg φ (extendHom_inl _ _ eps_mul_eps r)).trans
        ((extendHom_inl _ _ he (χ r)).trans (IsLocalization.Away.lift_eq _ hu r)))
      ((congrArg φ (extendHom_eps _ _ eps_mul_eps)).trans
        ((extendHom_eps _ _ he).trans hφ'.1.symm))
  refine ⟨φ, ⟨extendHom_eps _ e he, fun k hk => ?_⟩, fun φ₂ hφ₂ => ?_⟩
  · rw [coordMap_algHom_comp, hφΦ, hφ'.2 k hk]
  · have h2 := huq (φ₂.comp Φ)
      ⟨(congrArg φ₂ (extendHom_eps _ _ eps_mul_eps)).trans hφ₂.1, fun k hk => by
        rw [← coordMap_algHom_comp]
        exact hφ₂.2 k hk⟩
    have hinl : (φ₂.comp (inlAlgHom ℂ R R)).toRingHom = ψR.toRingHom := by
      refine IsLocalization.ringHom_ext
        (Submonoid.powers (χ₁ (∏ t ∈ S, frameMinor (stackFrame w hn.le) t)))
        (RingHom.ext fun r => ?_)
      have h3 := DFunLike.congr_fun h2 (inl r)
      rw [← hφΦ, AlgHom.comp_apply, AlgHom.comp_apply,
        show Φ (inl r) = inl (χ r) from extendHom_inl _ _ eps_mul_eps r,
        extendHom_inl _ _ he] at h3
      exact h3
    exact algHom_eq_of_inl_of_eps
      (fun r => (DFunLike.congr_fun hinl r).trans (extendHom_inl _ _ he r).symm)
      (hφ₂.1.trans (extendHom_eps _ e he).symm)

end CautisKamnitzer

end
