/-
Graded bases of residual fields made of bases of classes.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Berezinian
import Canon.Lemmas.FieldTheory.BVBFV.ResidualPairing
import Canon.FieldTheory.BVBFV.TorsionHalfDensity
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Bases of residual fields made of dual bases of classes

Bases of `H(M, ∂₁M)` have dual classes in `H(M, ∂₂M)` for the BV pairing, the two families make
up a graded basis of the residual fields, and the Berezinian of a change of these bases is, up
to sign, the alternating product of the squared determinants in `H(M, ∂₁M)`.

## Main results

* `BVBFV.exists_dual_classes`: dual classes exist.
* `BVBFV.exists_isMadeOf`: dual families of classes make up a graded basis.
* `BVBFV.abs_berezinian_eq_of_isMadeOf`: the Berezinian between two of these bases.
-/

open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section LinearAlgebra

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A family dual to a basis for a pairing with trivial left kernel is a basis. -/
theorem exists_basis_of_dual (φ : Y →ₗ[ℝ] X →ₗ[ℝ] ℝ) (a : Basis ι ℝ X) {v : ι → Y}
    (h : ∀ i j, φ (v i) (a j) = if i = j then 1 else 0) (hφ : ∀ y, φ y = 0 → y = 0) :
    ∃ β : Basis ι ℝ Y, ⇑β = v := by
  have hsum : ∀ (c : ι → ℝ) j, φ (∑ i, c i • v i) (a j) = c j := fun c j => by
    simp [h]
  have hli : LinearIndependent ℝ v := Fintype.linearIndependent_iff.2 fun c hc j => by
    simpa [hc] using (hsum c j).symm
  refine ⟨Basis.mk hli fun y _ => ?_, Basis.coe_mk _ _⟩
  have : y = ∑ i, φ y (a i) • v i := sub_eq_zero.1 <| hφ _ <| a.ext fun j => by
    rw [map_sub, LinearMap.sub_apply, hsum, sub_self, LinearMap.zero_apply]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Changes of dual bases have reciprocal determinants. -/
theorem det_mul_det_of_dual (φ : Y →ₗ[ℝ] X →ₗ[ℝ] ℝ) (a a' : Basis ι ℝ X) (β β' : Basis ι ℝ Y)
    (h : ∀ i j, φ (β i) (a j) = if i = j then 1 else 0)
    (h' : ∀ i j, φ (β' i) (a' j) = if i = j then 1 else 0) :
    a.det a' * β.det β' = 1 := by
  have hβ : ∀ y i, β.repr y i = φ y (a i) := fun y i =>
    LinearMap.congr_fun (β.ext (f₁ := β.coord i) (f₂ := φ.flip (a i)) fun j => by
      simp [h, Finsupp.single_apply]) y
  have hM : (a.toMatrix a').transpose * β.toMatrix β' = 1 := by
    ext l j
    have hs : φ (β' j) (∑ i, a.repr (a' l) i • a i) = φ (β' j) (a' l) := by rw [a.sum_repr]
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, Basis.toMatrix_apply, hβ]
    rw [show (∑ i, a.repr (a' l) i * φ (β' j) (a i)) = φ (β' j) (a' l) by
      rw [← hs, map_sum]; simp only [map_smul, smul_eq_mul], h']
    exact if_congr eq_comm rfl rfl
  rw [Basis.det_apply, Basis.det_apply, ← Matrix.det_transpose, ← Matrix.det_mul, hM,
    Matrix.det_one]

/-- A linear map sending one basis into the members of another one has, up to sign, their
change of basis as determinant. -/
theorem abs_det_eq_of_mem_range (e e' : Basis ι ℝ X) (L : X →ₗ[ℝ] X) (hL : Function.Injective L)
    (h : ∀ i, L (e i) ∈ Set.range e') : |e.det e'| = |LinearMap.det L| := by
  choose σ hσ using h
  have hinj : Function.Injective σ := fun i j hij =>
    e.injective (hL (by rw [← hσ, ← hσ, hij]))
  have hperm := e.det.map_perm (⇑e') (Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj))
  have hcomp : (⇑e' ∘ ⇑(Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj))) = L ∘ e :=
    funext fun i => hσ i
  rw [hcomp, Basis.det_comp, Basis.det_self, mul_one] at hperm
  rw [hperm, Units.smul_def, zsmul_eq_mul, abs_mul, ← Int.cast_abs, Int.isUnit_iff_abs_eq.1
    (Units.isUnit _), Int.cast_one, one_mul]

/-- The determinant of a product of maps over a set with at most one member. -/
theorem det_piMap_of_subsingleton {κ : Type*} [Subsingleton κ] {M : κ → Type*}
    [∀ k, AddCommGroup (M k)] [∀ k, Module ℝ (M k)] (f : ∀ k, M k →ₗ[ℝ] M k) :
    LinearMap.det (LinearMap.piMap f) = ∏ᶠ k, LinearMap.det (f k) := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · rw [LinearMap.det_eq_one_of_subsingleton, finprod_of_isEmpty]
  · have : Unique κ := uniqueOfSubsingleton k₀
    rw [finprod_unique, ← LinearMap.det_conj (LinearMap.piMap f) (LinearEquiv.piUnique ℝ M)]
    congr 1

end LinearAlgebra

/-- A product over the natural numbers with a given image in the integers. -/
theorem finprod_natCast_eq {R : Type*} [CommMonoid R] {m : ℕ} (h : ℕ → R)
    (hh : ∀ k, m ≤ k → h k = 1) (c : ℤ) :
    ∏ᶠ k : {k : ℕ // (k : ℤ) = c}, h k.1 =
      ∏ p ∈ Finset.range m, if (p : ℤ) = c then h p else 1 := by
  by_cases hc : ∃ k : ℕ, (k : ℤ) = c
  · obtain ⟨k, rfl⟩ := hc
    rw [finprod_eq_single (fun j : {j : ℕ // (j : ℤ) = k} => h j.1) ⟨k, rfl⟩
      fun j hj => absurd (Subtype.ext (by exact_mod_cast j.2)) hj]
    simp only [Nat.cast_inj, Finset.prod_ite_eq', Finset.mem_range]
    split_ifs with hk
    · rfl
    · exact hh k (not_lt.1 hk)
  · have : IsEmpty {k : ℕ // (k : ℤ) = c} := ⟨fun k => hc ⟨k.1, k.2⟩⟩
    rw [finprod_of_isEmpty]
    exact (Finset.prod_eq_one fun p _ => if_neg fun hp => hc ⟨p, hp⟩).symm

variable {n : ℕ} (P : PolarisedManifold n) {k : ℕ → ℕ}

/-- The dual pairing of classes of complementary degrees, with the sign of the BV pairing. -/
theorem residualPairing_residualB_residualA {p : ℕ} (hp : p ≤ n + 1)
    (y : P.cohomologyB (n + 1 - p)) (x : P.cohomologyA p) :
    residualPairing P ((n : ℤ) - 1 - (n + 1 - p : ℕ)) (1 - p) (residualB P (n + 1 - p) y)
      (residualA P p x) =
      ((-1 : ℝ) ^ (1 + n * (1 + p)) • classPairing P p (n + 1 - p)) y x := by
  rw [residualPairing_residualA P _ hp, compB_residualB_self]
  rfl

theorem eq_zero_of_smul_classPairing_right {p : ℕ} (hp : p ≤ n + 1)
    (y : P.cohomologyB (n + 1 - p))
    (hy : ((-1 : ℝ) ^ (1 + n * (1 + p)) • classPairing P p (n + 1 - p)) y = 0) : y = 0 :=
  eq_zero_of_classPairing_right P (p := p) (by omega) y fun x => by
    simpa using LinearMap.congr_fun hy x

/-- A family of classes of `H(M, ∂₂M)` is dual to bases of `H(M, ∂₁M)`. -/
def IsDualClasses (hA : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p))
    (hB : ∀ p, Fin (k p) → P.cohomologyB (n + 1 - p)) : Prop :=
  ∀ p ≤ n + 1, ∀ i j, residualPairing P ((n : ℤ) - 1 - (n + 1 - p : ℕ)) (1 - p)
    (residualB P (n + 1 - p) (hB p i)) (residualA P p (hA p j)) = if i = j then 1 else 0

/-- Dual classes exist. -/
theorem exists_dual_classes (hA : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p)) :
    ∃ hB, IsDualClasses P hA hB := by
  have : ∀ p, ∃ v : Fin (k p) → P.cohomologyB (n + 1 - p), p ≤ n + 1 → ∀ i j,
      ((-1 : ℝ) ^ (1 + n * (1 + p)) • classPairing P p (n + 1 - p)) (v i) (hA p j) =
        if i = j then 1 else 0 := by
    intro p
    by_cases hp : p ≤ n + 1
    · have := P.finiteDimensional_cohomologyB (n + 1 - p)
      have hperf : ((-1 : ℝ) ^ (1 + n * (1 + p)) • classPairing P p (n + 1 - p)).IsPerfPair :=
        .of_injective ((injective_iff_map_eq_zero _).2 (eq_zero_of_smul_classPairing_right P hp))
          ((injective_iff_map_eq_zero _).2 fun x hx =>
            eq_zero_of_classPairing_left P (q := n + 1 - p) (by omega) x fun y => by
              simpa using LinearMap.congr_fun hx y)
      choose v hv using fun i => hperf.bijective_left.2 ((hA p).coord i)
      exact ⟨v, fun _ i j => by rw [hv]; simp [Finsupp.single_apply, eq_comm]⟩
    · exact ⟨fun _ => 0, fun h => absurd h hp⟩
  choose hB hdual using this
  exact ⟨hB, fun p hp i j => by rw [residualPairing_residualB_residualA P hp]; exact hdual p hp i j⟩

variable {P} {hA hA' : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p)}
  {hB hB' : ∀ p, Fin (k p) → P.cohomologyB (n + 1 - p)}

/-- Dual classes form bases. -/
theorem IsDualClasses.exists_basis (h : IsDualClasses P hA hB) {p : ℕ} (hp : p ≤ n + 1) :
    ∃ β : Basis (Fin (k p)) ℝ (P.cohomologyB (n + 1 - p)), ⇑β = hB p :=
  exists_basis_of_dual _ (hA p)
    (fun i j => (residualPairing_residualB_residualA P hp _ _).symm.trans (h p hp i j))
    (eq_zero_of_smul_classPairing_right P hp)

variable (P) in
/-- There are no classes of `H(M, ∂₂M)` above the dimension. -/
theorem subsingleton_cohomologyB {q : ℕ} (hq : n + 1 < q) : Subsingleton (P.cohomologyB q) :=
  subsingleton_of_forall_eq 0 fun x => P.cohomologyB_eq_zero (by omega) x

variable (P) in
/-- There are no classes of `H(M, ∂₁M)` above the dimension. -/
theorem subsingleton_cohomologyA {q : ℕ} (hq : n + 1 < q) : Subsingleton (P.cohomologyA q) :=
  subsingleton_of_forall_eq 0 fun x => P.cohomologyA_eq_zero (by omega) x

theorem isEmpty_index_of_lt (hA : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p)) {p : ℕ}
    (hp : n + 1 < p) : IsEmpty (Fin (k p)) :=
  ⟨fun i => (hA p).ne_zero i (@Subsingleton.elim _ (subsingleton_cohomologyA P hp) _ _)⟩

/-- Dual families of classes make up a graded basis of the residual fields. -/
theorem exists_isMadeOf (h : IsDualClasses P hA hB) :
    ∃ e : GradedBasis (ResidualFields P), IsMadeOf (fun p => hA p) hB e := by
  have hq : ∀ q, ∃ (m : ℕ) (β : Basis (Fin m) ℝ (P.cohomologyB q)), ∀ y, y ∈ Set.range β ↔
      ∃ p ≤ n + 1, ∃ i, (⟨q, y⟩ : Σ q, P.cohomologyB q) = ⟨n + 1 - p, hB p i⟩ := by
    intro q
    by_cases hq : q ≤ n + 1
    · obtain ⟨p, hp, rfl⟩ : ∃ p, p ≤ n + 1 ∧ q = n + 1 - p := ⟨n + 1 - q, by omega, by omega⟩
      obtain ⟨β, hβ⟩ := h.exists_basis hp
      refine ⟨k p, β, fun y => ⟨fun ⟨i, hi⟩ => ⟨p, hp, i, by rw [← hi, hβ]⟩, ?_⟩⟩
      rintro ⟨p', hp', i, hi⟩
      obtain rfl : p' = p := by have := congrArg Sigma.fst hi; simp at this; omega
      exact ⟨i, by rw [hβ, eq_of_heq (Sigma.mk.inj hi).2]⟩
    · have := subsingleton_cohomologyB P (not_le.1 hq)
      refine ⟨0, Basis.empty _, fun y => ⟨fun ⟨i, _⟩ => i.elim0, ?_⟩⟩
      rintro ⟨p, -, i, hi⟩
      exact absurd (congrArg Sigma.fst hi) (by simp; omega)
  choose m β hβ using hq
  let _ : ∀ a : ℤ, Fintype {k : ℕ // (k : ℤ) = a} := fun a => Fintype.ofFinite _
  refine ⟨fun g => ?_, ?_⟩
  · have := finiteDimensional_residualFields P g
    let E : Basis _ ℝ (ResidualFields P g) :=
      (Pi.basis fun j : {p : ℕ // (p : ℤ) = 1 - g} => hA j.1).prod
        (Pi.basis fun j : {q : ℕ // (q : ℤ) = (n : ℤ) - 1 - g} => β j.1)
    exact E.reindex (E.indexEquiv (Module.finBasis ℝ (ResidualFields P g)))
  intro g v
  classical
  refine (Set.ext_iff.1 (Basis.range_reindex _ _) v).trans ⟨?_, ?_⟩
  · rintro ⟨⟨j, i⟩ | ⟨j, i⟩, rfl⟩
    · obtain ⟨p, hp⟩ := j
      obtain rfl : g = 1 - (p : ℤ) := by omega
      refine .inl ⟨p, le_of_not_gt fun hlt => (isEmpty_index_of_lt hA hlt).false i, i, ?_⟩
      refine Sigma.ext rfl (heq_of_eq ?_)
      exact Prod.ext ((Basis.prod_apply_inl_fst _ _ _).trans ((Pi.basis_apply _ _).trans rfl))
        (Basis.prod_apply_inl_snd _ _ _)
    · obtain ⟨q, hq⟩ := j
      obtain rfl : g = (n : ℤ) - 1 - (q : ℤ) := by omega
      obtain ⟨p, hp, i', hi'⟩ := (hβ q _).1 ⟨i, rfl⟩
      refine .inr ⟨p, hp, i', ?_⟩
      refine Eq.trans ?_ (congrArg (fun z : Σ q, P.cohomologyB q =>
        (⟨(n : ℤ) - 1 - z.1, residualB P z.1 z.2⟩ : Σ g, ResidualFields P g)) hi')
      exact Sigma.ext rfl (heq_of_eq (Prod.ext (Basis.prod_apply_inr_fst _ _ _)
        ((Basis.prod_apply_inr_snd _ _ _).trans ((Pi.basis_apply _ _).trans rfl))))
  · rintro (⟨p, hp, i, hi⟩ | ⟨p, hp, i, hi⟩)
    · obtain rfl : g = 1 - (p : ℤ) := congrArg Sigma.fst hi
      obtain rfl := eq_of_heq (Sigma.mk.inj hi).2
      exact ⟨.inl ⟨⟨p, by ring⟩, i⟩, Prod.ext
        ((Basis.prod_apply_inl_fst _ _ _).trans ((Pi.basis_apply _ _).trans rfl))
        (Basis.prod_apply_inl_snd _ _ _)⟩
    · obtain rfl : g = (n : ℤ) - 1 - ((n + 1 - p : ℕ) : ℤ) := congrArg Sigma.fst hi
      obtain rfl := eq_of_heq (Sigma.mk.inj hi).2
      obtain ⟨i', hi'⟩ := (hβ (n + 1 - p) (hB p i)).2 ⟨p, hp, i, rfl⟩
      exact ⟨.inr ⟨⟨n + 1 - p, by ring⟩, i'⟩, Prod.ext (Basis.prod_apply_inr_fst _ _ _)
        ((Basis.prod_apply_inr_snd _ _ _).trans ((Pi.basis_apply _ _).trans
          ((congrArg (fun y => Pi.single (M := fun j : {q : ℕ //
            (q : ℤ) = (n : ℤ) - 1 - ((n : ℤ) - 1 - (n + 1 - p : ℕ))} => P.cohomologyB j.1)
            ⟨n + 1 - p, by ring⟩ y) hi').trans rfl)))⟩

theorem negOnePow_one_sub_natCast (p : ℕ) :
    ((((1 : ℤ) - p).negOnePow : ℤˣ) : ℤ) = -((-1) ^ p) := by
  rw [Int.negOnePow_sub, Units.val_mul, Int.negOnePow_one, Int.coe_negOnePow_natCast,
    Units.val_neg, Units.val_one, neg_one_mul]

theorem negOnePow_natCast_sub_two (p : ℕ) :
    ((((p : ℤ) - 2).negOnePow : ℤˣ) : ℤ) = (-1) ^ p := by
  rw [Int.negOnePow_sub, Units.val_mul, Int.negOnePow_even 2 even_two, Int.coe_negOnePow_natCast,
    Units.val_one, mul_one]

/-- **The Berezinian between two bases made of dual classes.** -/
theorem abs_berezinian_eq_of_isMadeOf (h : IsDualClasses P hA hB) (h' : IsDualClasses P hA' hB')
    {e e' : GradedBasis (ResidualFields P)} (he : IsMadeOf (fun p => hA p) hB e)
    (he' : IsMadeOf (fun p => hA' p) hB' e') :
    |berezinian e e'| =
      ∏ p ∈ Finset.range (n + 2), ((hA p).det (hA' p) ^ 2) ^ (-((-1 : ℤ) ^ p)) := by
  classical
  set a : ℕ → ℝ := fun p => (hA p).det (hA' p) with ha
  set θA := fun p => (hA p).equiv (hA' p) (Equiv.refl _) with hθA
  have hdA : ∀ p, LinearMap.det (θA p : P.cohomologyA p →ₗ[ℝ] P.cohomologyA p) = a p := fun p => by
    rw [ha, ← mul_one (LinearMap.det _), ← (hA p).det_self, ← Basis.det_comp]
    congr 1
    funext i
    simp [hθA]
  have hq : ∀ q, ∃ θ : P.cohomologyB q ≃ₗ[ℝ] P.cohomologyB q,
      (∀ p ≤ n + 1, ∀ i y, (⟨q, y⟩ : Σ q, P.cohomologyB q) = ⟨n + 1 - p, hB p i⟩ →
        (⟨q, θ y⟩ : Σ q, P.cohomologyB q) = ⟨n + 1 - p, hB' p i⟩) ∧
      (n + 1 < q → LinearMap.det (θ : P.cohomologyB q →ₗ[ℝ] P.cohomologyB q) = 1) ∧
      ∀ p ≤ n + 1, q = n + 1 - p →
        LinearMap.det (θ : P.cohomologyB q →ₗ[ℝ] P.cohomologyB q) = (a p)⁻¹ := by
    intro q
    by_cases hq : q ≤ n + 1
    · obtain ⟨p, hp, rfl⟩ : ∃ p, p ≤ n + 1 ∧ q = n + 1 - p := ⟨n + 1 - q, by omega, by omega⟩
      obtain ⟨β, hβ⟩ := h.exists_basis hp
      obtain ⟨β', hβ'⟩ := h'.exists_basis hp
      refine ⟨β.equiv β' (Equiv.refl _), fun p' hp' i y hy => ?_, fun hlt => by omega,
        fun p' hp' hpp => ?_⟩
      · obtain rfl : p' = p := by have := congrArg Sigma.fst hy; simp at this; omega
        obtain rfl := eq_of_heq (Sigma.mk.inj hy).2
        rw [← hβ, Basis.equiv_apply, ← hβ']
        rfl
      · obtain rfl : p' = p := by omega
        refine eq_inv_of_mul_eq_one_right ?_
        have hθ : LinearMap.det (β.equiv β' (Equiv.refl _) :
            P.cohomologyB (n + 1 - p') →ₗ[ℝ] P.cohomologyB (n + 1 - p')) = β.det β' := by
          rw [← mul_one (LinearMap.det _), ← β.det_self, ← Basis.det_comp]
          congr 1
          funext i
          simp
        rw [hθ]
        have := det_mul_det_of_dual ((-1 : ℝ) ^ (1 + n * (1 + p')) • classPairing P p' (n + 1 - p'))
          (hA p') (hA' p') β β'
          (fun i j => ((congrArg (fun y => ((-1 : ℝ) ^ (1 + n * (1 + p')) •
            classPairing P p' (n + 1 - p')) y (hA p' j)) (congrFun hβ i)).trans
              (residualPairing_residualB_residualA P hp' _ _).symm).trans (h p' hp' i j))
          (fun i j => ((congrArg (fun y => ((-1 : ℝ) ^ (1 + n * (1 + p')) •
            classPairing P p' (n + 1 - p')) y (hA' p' j)) (congrFun hβ' i)).trans
              (residualPairing_residualB_residualA P hp' _ _).symm).trans (h' p' hp' i j))
        exact this
    · exact ⟨LinearEquiv.refl ℝ _, fun p _ i y hy => absurd (congrArg Sigma.fst hy) (by simp; omega),
        fun _ => by simp, fun p _ hp => by omega⟩
  choose θB hθB hdB hdB' using hq
  let L : ∀ g, ResidualFields P g →ₗ[ℝ] ResidualFields P g := fun g =>
    LinearMap.prodMap (LinearMap.piMap fun j : {p : ℕ // (p : ℤ) = 1 - g} =>
        (θA j.1 : P.cohomologyA j.1 →ₗ[ℝ] P.cohomologyA j.1))
      (LinearMap.piMap fun j : {q : ℕ // (q : ℤ) = (n : ℤ) - 1 - g} =>
        (θB j.1 : P.cohomologyB j.1 →ₗ[ℝ] P.cohomologyB j.1))
  have hLinj : ∀ g, Function.Injective (L g) := fun g v w hvw => Prod.ext
    (funext fun j => (θA j.1).injective (congrFun (congrArg Prod.fst hvw) j))
    (funext fun j => (θB j.1).injective (congrFun (congrArg Prod.snd hvw) j))
  have hLA : ∀ (p : ℕ) x, L (1 - p) (residualA P p x) = residualA P p (θA p x) := fun p x => by
    refine Prod.ext (funext fun j => ?_) (funext fun j => map_zero (θB j.1))
    obtain rfl : j = ⟨p, by ring⟩ := Subsingleton.elim _ _
    change θA p (Pi.single (M := fun j : {q : ℕ // (q : ℤ) = 1 - (1 - (p : ℤ))} => P.cohomologyA j.1)
        ⟨p, by ring⟩ x ⟨p, by ring⟩) =
      Pi.single (M := fun j : {q : ℕ // (q : ℤ) = 1 - (1 - (p : ℤ))} => P.cohomologyA j.1)
        ⟨p, by ring⟩ (θA p x) ⟨p, by ring⟩
    rw [Pi.single_eq_same, Pi.single_eq_same]
  have hLB : ∀ (q : ℕ) y, L ((n : ℤ) - 1 - q) (residualB P q y) = residualB P q (θB q y) := fun q y => by
    refine Prod.ext (funext fun j => map_zero (θA j.1)) (funext fun j => ?_)
    obtain rfl : j = ⟨q, by ring⟩ := Subsingleton.elim _ _
    change θB q (Pi.single (M := fun j : {r : ℕ // (r : ℤ) = (n : ℤ) - 1 - ((n : ℤ) - 1 - (q : ℤ))} =>
        P.cohomologyB j.1) ⟨q, by ring⟩ y ⟨q, by ring⟩) =
      Pi.single (M := fun j : {r : ℕ // (r : ℤ) = (n : ℤ) - 1 - ((n : ℤ) - 1 - (q : ℤ))} =>
        P.cohomologyB j.1) ⟨q, by ring⟩ (θB q y) ⟨q, by ring⟩
    rw [Pi.single_eq_same, Pi.single_eq_same]
  have hmem : ∀ g i, L g (e g i) ∈ Set.range (e' g) := by
    intro g i
    rw [he']
    rcases (he g (e g i)).1 ⟨i, rfl⟩ with ⟨p, hp, l, hl⟩ | ⟨p, hp, l, hl⟩
    · refine .inl ⟨p, hp, l, ?_⟩
      rw [show (⟨g, L g (e g i)⟩ : Σ g, ResidualFields P g) = ⟨1 - p, L (1 - p) (residualA P p (hA p l))⟩
        from congrArg (fun z : Σ g, ResidualFields P g => (⟨z.1, L z.1 z.2⟩ : Σ g, ResidualFields P g)) hl,
        hLA, hθA]
      simp
    · refine .inr ⟨p, hp, l, ?_⟩
      rw [show (⟨g, L g (e g i)⟩ : Σ g, ResidualFields P g) =
          ⟨(n : ℤ) - 1 - (n + 1 - p : ℕ), L _ (residualB P (n + 1 - p) (hB p l))⟩
        from congrArg (fun z : Σ g, ResidualFields P g => (⟨z.1, L z.1 z.2⟩ : Σ g, ResidualFields P g)) hl,
        hLB, eq_of_heq (Sigma.mk.inj (hθB _ p hp l _ rfl)).2]
  let s : Finset ℤ := (finite_setOf_nontrivial_residualFields P).toFinset ∪
    ((Finset.range (n + 2)).image fun p : ℕ => (1 : ℤ) - p) ∪
    (Finset.range (n + 2)).image fun p : ℕ => (p : ℤ) - 2
  have hdet : ∀ g, |(e g).det (e' g)| =
      |∏ p ∈ Finset.range (n + 2), if (1 : ℤ) - p = g then a p else 1| *
        |∏ p ∈ Finset.range (n + 2), if (p : ℤ) - 2 = g then (a p)⁻¹ else 1| := fun g => by
    have := fun j : {p : ℕ // (p : ℤ) = 1 - g} => P.finiteDimensional_cohomologyA j.1
    have := fun j : {q : ℕ // (q : ℤ) = (n : ℤ) - 1 - g} => P.finiteDimensional_cohomologyB j.1
    have : Finite {p : ℕ // (p : ℤ) = 1 - g} := Finite.of_subsingleton
    have : Finite {q : ℕ // (q : ℤ) = (n : ℤ) - 1 - g} := Finite.of_subsingleton
    rw [abs_det_eq_of_mem_range _ _ _ (hLinj g) (hmem g), ← abs_mul]
    refine congrArg _ ((LinearMap.det_prodMap _ _).trans (congrArg₂ (· * ·) ?_ ?_))
    · rw [det_piMap_of_subsingleton, finprod_natCast_eq (m := n + 2)
        (fun q => LinearMap.det (θA q : P.cohomologyA q →ₗ[ℝ] P.cohomologyA q)) (fun q hq => by
          have := subsingleton_cohomologyA P (show n + 1 < q by omega)
          exact LinearMap.det_eq_one_of_subsingleton _)]
      exact Finset.prod_congr rfl fun p _ => if_congr (by omega) (hdA p) rfl
    · rw [det_piMap_of_subsingleton, finprod_natCast_eq (m := n + 2)
        (fun q => LinearMap.det (θB q : P.cohomologyB q →ₗ[ℝ] P.cohomologyB q))
        (fun q hq => hdB q (by omega)), ← Finset.prod_range_reflect]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Finset.mem_range] at hp
      exact if_congr (by omega) (hdB' _ p (by omega) (by omega)) rfl
  rw [berezinian_eq_prod e e' (s := s) fun g hg => Finset.mem_union_left _ (Finset.mem_union_left _
    ((finite_setOf_nontrivial_residualFields P).mem_toFinset.2 hg)), Finset.abs_prod]
  have hite : ∀ (c : Prop) [Decidable c] (x : ℝ) (z : ℤ),
      (if c then x else 1) ^ z = if c then x ^ z else 1 := fun c _ x z => by
    split_ifs <;> simp
  simp only [abs_zpow, hdet, mul_zpow, Finset.abs_prod, ← Finset.prod_zpow, apply_ite abs,
    abs_one, abs_inv, hite, Finset.prod_mul_distrib]
  rw [Finset.prod_comm, Finset.prod_comm (s := s), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Finset.prod_ite_eq, Finset.prod_ite_eq, if_pos, if_pos, negOnePow_one_sub_natCast,
    negOnePow_natCast_sub_two, inv_zpow', ← mul_zpow, ← sq, sq_abs]
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))

end BVBFV
