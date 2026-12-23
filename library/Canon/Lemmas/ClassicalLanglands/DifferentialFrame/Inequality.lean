import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GoodFiltration
import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Canon.Lemmas.RingTheory.DerivationTranscendence
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Bernstein's inequality for modules over a ring with a coordinate frame

Let `R` be an algebra of finite type over a field `k` of characteristic zero and let a frame have
derivations that kill `k` and whose gradients span `Rⁿ`. If `m` is an element of a filtered module
whose annihilator in `R` is the prime `p`, then a form of degree `d` killing the graded module
vanishes on the span of the gradients of the elements of `p`, a linear subspace of the fibre at
`p`: its `d`-fold commutators with elements of `p` kill `m`. This conormal space has dimension at
least `n - dim R/p`, so the characteristic variety of a non-zero module has dimension at least `n`.

This replaces the reduction of the inequality to Gabber's theorem or to Kashiwara's equivalence.
-/

noncomputable section

open MvPolynomial

universe u v w

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ}

/-- The derivations of the frame are `k`-linear and their values generate `Rⁿ`; so they form a
basis of the derivations of `R` over `k`. -/
structure IsCoordinate (Φ : DifferentialFrame R D n) (k : Type*) [CommRing k] [Algebra k R] :
    Prop where
  der_algebraMap : ∀ i c, Φ.der i (algebraMap k R c) = 0
  span_eq_top : Submodule.span R (Set.range fun f i => Φ.der i f) = ⊤

variable (Φ : DifferentialFrame R D n)

/-- The pullback of symbols to the space spanned by the gradients of a family of functions, read
over a field `K`. -/
def conormalHom {K : Type u} [CommRing K] [Algebra R K] {c : ℕ} (f : Fin c → R) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin c) K :=
  aeval fun i => ∑ j, C (algebraMap R K (Φ.der i (f j))) * X j

theorem conormalHom_hamiltonian {K : Type u} [CommRing K] [Algebra R K] {c : ℕ} (f : Fin c → R)
    (j : Fin c) (s : MvPolynomial (Fin n) R) :
    pderiv j (Φ.conormalHom (K := K) f s) = Φ.conormalHom f (Φ.hamiltonian (f j) s) := by
  classical
  induction s using MvPolynomial.induction_on with
  | C a =>
    rw [hamiltonian, derivation_C, map_zero, conormalHom, aeval_C,
      IsScalarTower.algebraMap_apply R K (MvPolynomial (Fin c) K), algebraMap_eq, pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [hamiltonian_mul_X, map_mul, pderiv_mul, hp, map_add, map_mul, map_mul]
    have hX : Φ.conormalHom (K := K) f (X i) = ∑ l, C (algebraMap R K (Φ.der i (f l))) * X l :=
      aeval_X _ i
    have hC : Φ.conormalHom (K := K) f (C (Φ.der i (f j))) = C (algebraMap R K (Φ.der i (f j))) := by
      rw [conormalHom, aeval_C, IsScalarTower.algebraMap_apply R K (MvPolynomial (Fin c) K),
        algebraMap_eq]
    have hd : pderiv j (∑ l, C (algebraMap R K (Φ.der i (f l))) * X l) =
        C (algebraMap R K (Φ.der i (f j))) := by
      rw [map_sum, Finset.sum_eq_single j] <;> simp +contextual [pderiv_X, eq_comm]
    rw [hX, hC, hd]
    ring

/-- Iterated derivatives of a symbol by a list of functions. -/
def iterHamiltonian : List R → MvPolynomial (Fin n) R → MvPolynomial (Fin n) R
  | [], s => s
  | f :: l, s => iterHamiltonian l (Φ.hamiltonian f s)

theorem hamiltonian_isHomogeneous {a : ℕ} {s : MvPolynomial (Fin n) R}
    (hs : s.IsHomogeneous (a + 1)) (f : R) : (Φ.hamiltonian f s).IsHomogeneous a := by
  rw [Φ.hamiltonian_apply]
  exact IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_pderiv hs i).C_mul _

/-- A form whose iterated derivatives by the `f j` vanish in `K` vanishes on their span. -/
theorem conormalHom_eq_zero {K : Type u} [Field K] [CharZero K] [Algebra R K] {c : ℕ}
    (f : Fin c → R) (a : ℕ) : ∀ {s : MvPolynomial (Fin n) R}, s.IsHomogeneous a →
    (∀ l : List R, (∀ g ∈ l, ∃ j, f j = g) → l.length = a →
      algebraMap R K (MvPolynomial.coeff 0 (Φ.iterHamiltonian l s)) = 0) →
    Φ.conormalHom (K := K) f s = 0 := by
  induction a with
  | zero =>
    intro s hs h
    have this := h [] (by simp) rfl
    rw [iterHamiltonian] at this
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hs.totalDegree_le), conormalHom, aeval_C, IsScalarTower.algebraMap_apply R K (MvPolynomial (Fin c) K), this,
      map_zero]
  | succ a ih =>
    intro s hs h
    set G := Φ.conormalHom (K := K) f s with hG
    have hd (j : Fin c) : pderiv j G = 0 := by
      rw [hG, conormalHom_hamiltonian]
      exact ih (Φ.hamiltonian_isHomogeneous hs (f j)) fun l hl hlen =>
        h (f j :: l) (List.forall_mem_cons.2 ⟨⟨j, rfl⟩, hl⟩) (by simp [hlen])
    have hGhom : G.IsHomogeneous (a + 1) := by
      have := hs.aeval (g := fun i => ∑ j, C (algebraMap R K (Φ.der i (f j))) * X j) (n := 1)
        fun i => IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _
      rwa [one_mul] at this
    have hEuler := hGhom.sum_X_mul_pderiv
    simp only [hd, mul_zero, Finset.sum_const_zero] at hEuler
    rw [nsmul_eq_mul, eq_comm, mul_eq_zero] at hEuler
    exact hEuler.resolve_left (Nat.cast_ne_zero.2 (Nat.succ_ne_zero a))

variable {M : Type w} [AddCommGroup M] [Module D M]

theorem exists_prime_coeff_smul [IsNoetherianRing R] [Nontrivial M] :
    ∃ (p : Ideal R) (m : M), p.IsPrime ∧ ∀ r, r ∈ p ↔ Φ.coeff r • m = 0 := by
  let ann (m : M) : Ideal R :=
    { carrier := {r | Φ.coeff r • m = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_add, add_smul, ha, hb, add_zero]
      smul_mem' := fun c r hr => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul] at hr ⊢
        rw [map_mul, mul_smul, hr, smul_zero] }
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  obtain ⟨p, ⟨m, hm, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 ‹IsNoetherianRing R›
    (Set.range fun m : {m : M // m ≠ 0} => ann m.1) ⟨_, ⟨m₀, hm₀⟩, rfl⟩ |>.imp fun p hp =>
      (show (∃ m, ∃ hm : m ≠ 0, ann m = p) ∧ _ from
        ⟨by obtain ⟨⟨m, hm⟩, h⟩ := hp.1; exact ⟨m, hm, h⟩, hp.2⟩)
  refine ⟨ann m, m, ⟨fun h => hm ?_, fun {a b} hab => ?_⟩, fun r => Iff.rfl⟩
  · have : Φ.coeff 1 • m = 0 := (Ideal.eq_top_iff_one _).1 h
    rwa [map_one, one_smul] at this
  · by_cases hb : Φ.coeff b • m = 0
    · exact Or.inr hb
    refine Or.inl (by_contra fun ha => hmax _ ⟨⟨_, hb⟩, rfl⟩ (lt_of_le_of_ne ?_ fun he => ha ?_))
    · intro r hr
      show Φ.coeff r • Φ.coeff b • m = 0
      rw [← mul_smul, ← map_mul, mul_comm, map_mul, mul_smul, (hr : Φ.coeff r • m = 0), smul_zero]
    · rw [he]
      show Φ.coeff a • Φ.coeff b • m = 0
      rw [← mul_smul, ← map_mul]
      exact hab

theorem coeff_prod_smul_eq_zero {p : Ideal R} {m : M} (hm : ∀ r ∈ p, Φ.coeff r • m = 0)
    (d : ℕ) : ∀ (l : List R), (∀ g ∈ l, g ∈ p) → l.length = d →
      ∀ P ∈ Φ.orderLT d, Φ.coeff l.prod • P • m = 0 := by
  induction d with
  | zero =>
    intro l _ _ P hP
    rw [orderLT_zero, AddSubgroup.mem_bot] at hP
    rw [hP, zero_smul, smul_zero]
  | succ d ih =>
    intro l hl hlen P hP
    obtain ⟨g, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    rw [List.forall_mem_cons] at hl
    rw [List.prod_cons, mul_comm, map_mul, mul_smul, ← mul_smul (Φ.coeff g) P m]
    have h : (Φ.coeff g * P) • m = -((P * Φ.coeff g - Φ.coeff g * P) • m) := by
      rw [sub_smul, mul_smul P, hm g hl.1, smul_zero, zero_sub, neg_neg]
    rw [h, smul_neg, ih l hl.2 (by simpa using hlen) _ (Φ.commutator_coeff_mem hP g), neg_zero]

theorem coeff_iterHamiltonian_mem {p : Ideal R} {m : M} (hm : ∀ r, r ∈ p ↔ Φ.coeff r • m = 0)
    (d : ℕ) : ∀ (l : List R), (∀ g ∈ l, g ∈ p) → l.length = d →
      ∀ P ∈ Φ.orderLT (d + 1), Φ.coeff l.prod • P • m = 0 →
        MvPolynomial.coeff 0 (Φ.iterHamiltonian l (Φ.symbol d P)) ∈ p := by
  induction d with
  | zero =>
    intro l _ hlen P hP h0
    rw [List.length_eq_zero_iff] at hlen
    subst hlen
    rw [List.prod_nil, map_one, one_smul] at h0
    have h := Φ.sub_nf_symbol_mem hP
    rw [orderLT_zero, AddSubgroup.mem_bot, sub_eq_zero] at h
    have hC : Φ.symbol 0 P = C (MvPolynomial.coeff 0 (Φ.symbol 0 P)) :=
      totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (Φ.symbol_isHomogeneous 0 P).totalDegree_le)
    rw [hC, nf_C] at h
    rw [h] at h0
    exact (hm _).2 h0
  | succ d ih =>
    intro l hl hlen P hP h0
    obtain ⟨g, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    rw [List.forall_mem_cons] at hl
    rw [iterHamiltonian, ← Φ.symbol_commutator_coeff hP g]
    refine ih l hl.2 (by simpa using hlen) _ (Φ.commutator_coeff_mem hP g) ?_
    rw [sub_smul, mul_smul P, (hm g).1 hl.1, smul_zero, zero_sub, smul_neg, mul_smul,
      ← mul_smul (Φ.coeff l.prod), ← map_mul, mul_comm, ← List.prod_cons, h0, neg_zero]

/-- A form killing the graded module of a cyclic module vanishes on the conormal space at the
annihilator of its generator. -/
theorem conormalHom_eq_zero_of_mem_annihilator {p : Ideal R} {m : M}
    (hm : ∀ r, r ∈ p ↔ Φ.coeff r • m = 0) (hspan : Submodule.span D {m} = ⊤) {K : Type u}
    [Field K] [CharZero K] [Algebra R K] (hK : ∀ r ∈ p, algebraMap R K r = 0) {c : ℕ}
    (f : Fin c → R) (hf : ∀ j, f j ∈ p) {s : MvPolynomial (Fin n) R}
    (hs : s ∈ Module.annihilator (MvPolynomial (Fin n) R) (Φ.spanFiltration {m} hspan).Gr) :
    Φ.conormalHom (K := K) f s = 0 := by
  set H := Φ.spanFiltration {m} hspan with hH
  rw [← sum_homogeneousComponent s, map_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  have ht := homogeneousComponent_isHomogeneous d s
  refine Φ.conormalHom_eq_zero f d ht fun l hl hlen => ?_
  have hlp : ∀ g ∈ l, g ∈ p := fun g hg => by
    obtain ⟨j, rfl⟩ := hl g hg
    exact hf j
  set P := Φ.nf (homogeneousComponent d s)
  have hm1 : m ∈ H.level (0 + 1) :=
    AddSubgroup.subset_closure ⟨1, Φ.one_mem_orderLT, m, rfl, (one_smul D m).symm⟩
  have hPm : P • m ∈ AddSubgroup.closure
      {x | ∃ Q ∈ Φ.orderLT d, ∃ g ∈ ({m} : Set M), x = Q • g} :=
    (H.mem_annihilator_iff ht).1 (H.homogeneousComponent_mem_annihilator hs d) 0 m hm1
  have hkill : Φ.coeff l.prod • P • m = 0 := by
    generalize P • m = y at hPm ⊢
    induction hPm using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨Q, hQ, g, rfl, rfl⟩ := hx
      exact Φ.coeff_prod_smul_eq_zero (fun r hr => (hm r).1 hr) d l hlp hlen Q hQ
    | zero => rw [smul_zero]
    | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]
    | neg x _ hx => rw [smul_neg, hx, neg_zero]
  have h := Φ.coeff_iterHamiltonian_mem hm d l hlp hlen P
    (Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT ht)) hkill
  rw [Φ.symbol_nf ht] at h
  exact hK _ h

variable {k : Type*} [Field k] [CharZero k] [Algebra k R]

/-- The derivation `R → K` given by a vector in the fibre. -/
def fibreDerivation (hΦ : Φ.IsCoordinate k) (K : Type u) [Field K] [Algebra R K] [Algebra k K]
    [IsScalarTower k R K] (v : Fin n → K) : Derivation k R K :=
  Derivation.mk'
    { toFun := fun r => ∑ i, v i * algebraMap R K (Φ.der i r)
      map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a b => by
        simp only [RingHom.id_apply, Algebra.smul_def, Derivation.leibniz,
          hΦ.der_algebraMap, mul_zero, add_zero, map_mul, ← IsScalarTower.algebraMap_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }
    fun a b => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul, Algebra.smul_def,
        map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

omit [CharZero k] in
theorem fibreDerivation_apply (hΦ : Φ.IsCoordinate k) (K : Type u) [Field K] [Algebra R K]
    [Algebra k K] [IsScalarTower k R K] (v : Fin n → K) (r : R) :
    Φ.fibreDerivation hΦ K v r = ∑ i, v i * algebraMap R K (Φ.der i r) := rfl

omit [CharZero k] in
/-- At a prime `p`, the gradients of elements of `p` contain an independent family so large that,
with the transcendence degree of `R/p`, it reaches `n`. -/
theorem exists_conormal_family (hΦ : Φ.IsCoordinate k) (p : Ideal R) [p.IsPrime] {K : Type u}
    [Field K] [CharZero K] [Algebra R K] [Algebra k K] [IsScalarTower k R K]
    (hK : RingHom.ker (algebraMap R K) = p) {r : ℕ} (hr : Algebra.trdeg k (R ⧸ p) = r) :
    ∃ (c : ℕ) (f : Fin c → R), (∀ j, f j ∈ p) ∧ n ≤ r + c ∧
      ∀ j : Fin c, ∃ v : Fin n → K, ∀ l : Fin c,
        ∑ i, v i * algebraMap R K (Φ.der i (f l)) = if l = j then 1 else 0 := by
  classical
  let g : p → (Fin n → K) := fun x i => algebraMap R K (Φ.der i x)
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent K (Set.range g)
  have : Finite b := hli.finite
  have := Fintype.ofFinite b
  obtain ⟨c, ⟨e⟩⟩ : ∃ c, Nonempty (Fin c ≃ b) := ⟨_, ⟨(Fintype.equivFin b).symm⟩⟩
  choose x hx using fun j => hb (e j).2
  refine ⟨c, fun j => x j, fun j => (x j).2, ?_, ?_⟩
  · let Λ : (Fin n → K) →ₗ[K] (Fin c → K) :=
      { toFun := fun v j => ∑ i, v i * algebraMap R K (Φ.der i (x j))
        map_add' := fun v w => by ext j; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun a v => by ext j; simp [Finset.mul_sum, mul_assoc] }
    let φ : R ⧸ p →+* K := Ideal.Quotient.lift p (algebraMap R K) fun a ha => by
      rwa [← hK] at ha
    let _ : Algebra (R ⧸ p) K := φ.toAlgebra
    have hφ : Function.Injective (algebraMap (R ⧸ p) K) := by
      refine (injective_iff_map_eq_zero φ).2 fun a ha => ?_
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [Ideal.Quotient.eq_zero_iff_mem, ← hK]
      exact ha
    have : FaithfulSMul k (R ⧸ p) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
    obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k (R ⧸ p)
    have hcard := ht.cardinalMk_eq_trdeg
    rw [hr] at hcard
    have : Finite t := Cardinal.lt_aleph0_iff_finite.1 (hcard ▸ Cardinal.natCast_lt_aleph0)
    have := Fintype.ofFinite t
    have hrt : Fintype.card t = r := by
      rw [← Nat.cast_inj (R := Cardinal.{u}), ← Cardinal.mk_fintype, hcard]
    choose y hy using fun a : t => Ideal.Quotient.mk_surjective (a : R ⧸ p)
    let δ : LinearMap.ker Λ →ₗ[K] (t → K) :=
      { toFun := fun v a => ∑ i, (v : Fin n → K) i * algebraMap R K (Φ.der i (y a))
        map_add' := fun v w => by ext a; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun a v => by ext b; simp [Finset.mul_sum, mul_assoc] }
    have hδ : Function.Injective δ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      set d := Φ.fibreDerivation hΦ K (v : Fin n → K) with hd
      have hdp : ∀ a ∈ p, d a = 0 := by
        intro a ha
        have hΛ : ∀ w ∈ Submodule.span K (Set.range g), ∑ i, (v : Fin n → K) i * w i = 0 := by
          intro w hw
          rw [← hspan] at hw
          induction hw using Submodule.span_induction with
          | mem w hw =>
            obtain ⟨j, hj⟩ := e.surjective ⟨w, hw⟩
            have h1 := congrFun (LinearMap.mem_ker.1 v.2) j
            rw [← show (e j : Fin n → K) = w from congrArg Subtype.val hj, ← hx j]
            exact h1
          | zero => simp
          | add w w' _ _ h h' => simp [mul_add, Finset.sum_add_distrib, h, h']
          | smul a w _ h =>
            simp only [Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_congr rfl fun i _ => mul_left_comm _ a _, ← Finset.mul_sum, h, mul_zero]
        exact hΛ _ (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
      let dq : R ⧸ p →ₗ[k] K := (p.restrictScalars k).liftQ d.toLinearMap hdp ∘ₗ
        (Submodule.Quotient.restrictScalarsEquiv k p).symm.toLinearMap
      have hdq (a : R) : dq (Ideal.Quotient.mk p a) = d a := rfl
      let D' : Derivation k (R ⧸ p) K := Derivation.mk' dq fun a b => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [← map_mul, hdq, hdq, hdq, Derivation.leibniz, Algebra.smul_def, Algebra.smul_def,
          Algebra.smul_def, Algebra.smul_def]
        rfl
      have := ht.isAlgebraic
      rw [Subtype.range_coe] at this
      have h0 : D' = 0 := D'.eq_zero_of_isAlgebraic_adjoin t (fun a ha => by
        have e : Ideal.Quotient.mk p (y ⟨a, ha⟩) = a := hy ⟨a, ha⟩
        rw [show D' a = dq a from rfl, ← e, hdq, hd, fibreDerivation_apply]
        exact congrFun hv ⟨a, ha⟩) hφ
      have hd0 (a : R) : ∑ i, (v : Fin n → K) i * algebraMap R K (Φ.der i a) = 0 := by
        rw [← Φ.fibreDerivation_apply hΦ K, ← hd, ← hdq, show dq _ = D' (Ideal.Quotient.mk p a) from rfl,
          h0, Derivation.zero_apply]
      refine Subtype.ext (funext fun i => ?_)
      have hi : (Pi.single i 1 : Fin n → R) ∈ Submodule.span R (Set.range fun f i => Φ.der i f) :=
        hΦ.span_eq_top ▸ trivial
      have key : ∀ w ∈ Submodule.span R (Set.range fun f i => Φ.der i f),
          ∑ i, (v : Fin n → K) i * algebraMap R K (w i) = 0 := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem w hw => obtain ⟨a, rfl⟩ := hw; exact hd0 a
        | zero => simp
        | add w w' _ _ h h' => simp [mul_add, Finset.sum_add_distrib, h, h']
        | smul a w _ h =>
          simp only [Pi.smul_apply, smul_eq_mul, map_mul]
          rw [Finset.sum_congr rfl fun i _ => mul_left_comm _ (algebraMap R K a) _,
            ← Finset.mul_sum, h, mul_zero]
      simpa [Pi.single_apply, apply_ite (algebraMap R K)] using key _ hi
    have h1 := LinearMap.finrank_range_add_finrank_ker Λ
    have h2 := LinearMap.finrank_le_finrank_of_injective hδ
    have h3 := Submodule.finrank_le (LinearMap.range Λ)
    rw [Module.finrank_fintype_fun_eq_card, hrt] at h2
    rw [Module.finrank_fin_fun] at h1 h3
    omega
  · have hli' : LinearIndependent K fun j i => algebraMap R K (Φ.der i (x j)) := by
      have h := hli.comp e e.injective
      simpa [Function.comp_def, ← hx] using h
    intro j
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K (Fin n → K),
        ∀ l, φ (fun i => algebraMap R K (Φ.der i (x l))) = if l = j then 1 else 0 := by
      let B := Module.Basis.extend hli'.linearIndepOn_id
      have hmem (l : Fin c) : (fun i => algebraMap R K (Φ.der i (x l))) ∈
          hli'.linearIndepOn_id.extend (Set.subset_univ _) :=
        hli'.linearIndepOn_id.subset_extend _ ⟨l, rfl⟩
      refine ⟨B.coord ⟨_, hmem j⟩, fun l => ?_⟩
      have hBl : (fun i => algebraMap R K (Φ.der i (x l))) = B ⟨_, hmem l⟩ :=
        (Module.Basis.extend_apply_self hli'.linearIndepOn_id ⟨_, hmem l⟩).symm
      rw [hBl, B.coord_apply, B.repr_self, Finsupp.single_apply]
      refine if_congr ?_ rfl rfl
      rw [Subtype.mk.injEq]
      exact hli'.injective.eq_iff
    refine ⟨fun i => φ (Pi.single i 1), fun l => ?_⟩
    rw [← hφ l]
    conv_rhs => rw [pi_eq_sum_univ' (fun i => algebraMap R K (Φ.der i (x l))), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

omit [CharZero k] in
/-- The kernel of the pullback to a conormal space of full dimension has a quotient of dimension
at least `n`. -/
theorem le_ringKrullDim_quotient_ker_conormalHom [Algebra.FiniteType k R] (p : Ideal R)
    [p.IsPrime] {K : Type u} [Field K] [Algebra R K] [Algebra k K] [IsScalarTower k R K]
    [Algebra (R ⧸ p) K] [IsScalarTower R (R ⧸ p) K] [IsScalarTower k (R ⧸ p) K]
    [IsFractionRing (R ⧸ p) K] {r c : ℕ} (hr : Algebra.trdeg k (R ⧸ p) = r) (f : Fin c → R)
    (hrc : n ≤ r + c) (hf : ∀ j : Fin c, ∃ v : Fin n → K, ∀ l : Fin c,
      ∑ i, v i * algebraMap R K (Φ.der i (f l)) = if l = j then 1 else 0) :
    (n : WithBot ℕ∞) ≤ ringKrullDim
      (MvPolynomial (Fin n) R ⧸ RingHom.ker (Φ.conormalHom (K := K) f)) := by
  classical
  set ψ := Φ.conormalHom (K := K) f with hψ
  set A := MvPolynomial (Fin n) R ⧸ RingHom.ker ψ
  let ι : A →ₐ[R] MvPolynomial (Fin c) K := Ideal.kerLiftAlg ψ
  have hι : Function.Injective ι := Ideal.kerLiftAlg_injective ψ
  have : IsDomain A := hι.isDomain
  have : Algebra.FiniteType k (MvPolynomial (Fin n) R) := .trans ‹_› inferInstance
  have : Algebra.FiniteType k A :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k (RingHom.ker ψ))
      Ideal.Quotient.mk_surjective
  let _ : Algebra A (MvPolynomial (Fin c) K) := ι.toRingHom.toAlgebra
  have : IsScalarTower k A (MvPolynomial (Fin c) K) :=
    IsScalarTower.of_algebraMap_eq fun a => ((ι.restrictScalars k).commutes a).symm
  have : FaithfulSMul A (MvPolynomial (Fin c) K) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hι
  have halg_C (b : R) : IsAlgebraic A (C (algebraMap R K b) : MvPolynomial (Fin c) K) := by
    rw [← algebraMap_eq, ← IsScalarTower.algebraMap_apply, ← AlgHom.commutes ι]
    exact isAlgebraic_algebraMap (R := A) (A := MvPolynomial (Fin c) K) (algebraMap R A b)
  have halg_K (a : K) : IsAlgebraic A (C a : MvPolynomial (Fin c) K) := by
    obtain ⟨x, s, hs, rfl⟩ := IsFractionRing.div_surjective (R ⧸ p) a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    have e (b : R) : algebraMap (R ⧸ p) K (Ideal.Quotient.mk p b) = algebraMap R K b :=
      (IsScalarTower.algebraMap_apply R (R ⧸ p) K b).symm
    rw [e, e]
    have hs' : algebraMap R K s ≠ 0 := by
      rw [← e, Ne, map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ p) K)]
      exact nonZeroDivisors.ne_zero hs
    refine IsAlgebraic.of_mul (y := (C (algebraMap R K s) : MvPolynomial (Fin c) K))
      (mem_nonZeroDivisors_of_ne_zero fun h => hs' (C_injective _ _ (h.trans (map_zero C).symm)))
      (halg_C s) ?_
    rw [← C_mul, mul_div_cancel₀ _ hs']
    exact halg_C x
  have halg_X (j : Fin c) : IsAlgebraic A (X j : MvPolynomial (Fin c) K) := by
    obtain ⟨v, hv⟩ := hf j
    have hsum : (X j : MvPolynomial (Fin c) K) = ∑ i, C (v i) * ψ (X i) := by
      simp only [hψ, conormalHom, aeval_X, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun l _ => show
        ∑ i, C (v i) * (C (algebraMap R K (Φ.der i (f l))) * X l) =
          C (if l = j then (1 : K) else 0) * X l by
        rw [← hv l, map_sum, Finset.sum_mul]
        simp [mul_assoc]]
      simp [apply_ite (C : K → MvPolynomial (Fin c) K)]
    rw [hsum]
    refine Finset.sum_induction _ (IsAlgebraic A) (fun _ _ => IsAlgebraic.add)
      (isAlgebraic_zero) fun i _ => (halg_K (v i)).mul ?_
    exact isAlgebraic_algebraMap (R := A) (A := MvPolynomial (Fin c) K)
      (Ideal.Quotient.mk (RingHom.ker ψ) (X i))
  have : Algebra.IsAlgebraic A (MvPolynomial (Fin c) K) := ⟨fun q => by
    induction q using MvPolynomial.induction_on with
    | C a => exact halg_K a
    | add p q hp hq => exact hp.add hq
    | mul_X p j hp => exact hp.mul (halg_X j)⟩
  have : FaithfulSMul k (R ⧸ p) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have : Algebra.IsAlgebraic (R ⧸ p) K := IsLocalization.isAlgebraic K (nonZeroDivisors (R ⧸ p))
  have hK : Algebra.trdeg k K = r := by
    rw [← trdeg_add_eq k (R ⧸ p) (A := K), hr, trdeg_eq_zero, add_zero]
  have hB : Algebra.trdeg k (MvPolynomial (Fin c) K) = (r + c : ℕ) := by
    rw [← trdeg_add_eq k K (A := MvPolynomial (Fin c) K), hK, MvPolynomial.trdeg_of_isDomain,
      Cardinal.mk_fin, Cardinal.lift_natCast, Nat.cast_add]
  have : FaithfulSMul k A := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  rw [← trdeg_add_eq k A (A := MvPolynomial (Fin c) K), trdeg_eq_zero (R := A), add_zero] at hB
  rw [Algebra.FiniteType.ringKrullDim_eq_of_trdeg_eq k hB]
  exact_mod_cast hrc

variable {M : Type w} [AddCommGroup M] [Module D M]

/-- Bernstein's inequality: the characteristic variety of a non-zero module with a good
filtration contains an irreducible closed set of dimension at least `n`. -/
theorem exists_prime_annihilator_le_dim [Algebra.FiniteType k R] (hΦ : Φ.IsCoordinate k)
    [Nontrivial M] {G : Φ.Filtration M} (hG : G.IsGood) :
    ∃ P : Ideal (MvPolynomial (Fin n) R), P.IsPrime ∧
      Module.annihilator (MvPolynomial (Fin n) R) G.Gr ≤ P ∧
      (n : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) R ⧸ P) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  obtain ⟨p, m, hp, hm⟩ := Φ.exists_prime_coeff_smul (M := M)
  set N := Submodule.span D {m}
  let m' : N := ⟨m, Submodule.mem_span_singleton_self m⟩
  have hm' : ∀ r, r ∈ p ↔ Φ.coeff r • m' = 0 := fun r => by
    rw [hm r, ← N.coe_eq_zero]
    rfl
  have hspan : Submodule.span D {m'} = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨P, hP⟩ := Submodule.mem_span_singleton.1 x.2
    exact Submodule.mem_span_singleton.2 ⟨P, Subtype.ext hP⟩
  let K := FractionRing (R ⧸ p)
  have : CharZero (R ⧸ p) := charZero_of_injective_algebraMap (algebraMap k (R ⧸ p)).injective
  have : CharZero K := IsFractionRing.charZero (R ⧸ p)
  obtain ⟨r, hr, -⟩ :=
    Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := R ⧸ p)
  have hker : RingHom.ker (algebraMap R K) = p := by
    rw [IsScalarTower.algebraMap_eq R (R ⧸ p) K, ← RingHom.comap_ker,
      (RingHom.injective_iff_ker_eq_bot _).1 (IsFractionRing.injective (R ⧸ p) K),
      ← RingHom.ker_eq_comap_bot, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
  obtain ⟨c, f, hfp, hrc, hf⟩ := Φ.exists_conormal_family hΦ p (K := K) hker hr
  refine ⟨RingHom.ker (Φ.conormalHom (K := K) f), RingHom.ker_isPrime _, ?_,
    Φ.le_ringKrullDim_quotient_ker_conormalHom p hr f hrc hf⟩
  have : (RingHom.ker (Φ.conormalHom (K := K) f)).IsPrime := RingHom.ker_isPrime _
  refine (?_ : _ ≤ Module.annihilator (MvPolynomial (Fin n) R)
    (G.comap N.subtype N.injective_subtype).Gr).trans ?_
  · exact (G.grComap N.subtype N.injective_subtype).annihilator_le_of_injective
      (G.grComap_injective _ _)
  · have hgood : (Φ.spanFiltration {m'} hspan).IsGood := by
      have hspan' : Submodule.span D ((({m'} : Finset N)) : Set N) = ⊤ := by simpa using hspan
      simpa using spanFiltration_isGood (Φ := Φ) {m'} hspan'
    refine ((hG.comap N.subtype N.injective_subtype).annihilator_le_radical hgood).trans ?_
    refine (Ideal.IsPrime.radical_le_iff inferInstance).2 fun s hs => ?_
    exact RingHom.mem_ker.2 (Φ.conormalHom_eq_zero_of_mem_annihilator hm' hspan
      (fun r hr => by rw [← hker] at hr; exact hr) f hfp hs)

end DifferentialFrame
