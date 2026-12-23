/-
Intersection signs read through charts of the sources.
-/
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Intersection signs through maps of the sources

Precomposing two maps with orientation preserving maps of their sources does not change the sign
of an intersection.

## Main results

* `DiscEmbedding.intersectionSign_comp`: the invariance.
-/

open scoped Manifold
open Module Manifold

noncomputable section

namespace DiscEmbedding

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EA' : Type*} [NormedAddCommGroup EA'] [NormedSpace ℝ EA'] [FiniteDimensional ℝ EA']
  {HA' : Type*} [TopologicalSpace HA'] {IA' : ModelWithCorners ℝ EA' HA'}
  {A' : Type*} [TopologicalSpace A'] [ChartedSpace HA' A'] [IsManifold IA' 1 A']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [FiniteDimensional ℝ EB']
  {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'}
  {B' : Type*} [TopologicalSpace B'] [ChartedSpace HB' B'] [IsManifold IB' 1 B']
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]

open scoped Classical in
/-- **Signs through the sources.** Orientation preserving maps of the sources keep the sign. -/
theorem intersectionSign_comp {oA : Orientation IA A} {oA' : Orientation IA' A'}
    {oB : Orientation IB B} {oB' : Orientation IB' B'} (oN : Orientation IN N) {f : A → N}
    {g : B → N} {σ : A' → A} {τ : B' → B} {a : A'} {b : B'}
    (hσ : oA'.PreservesAt oA σ a) (hτ : oB'.PreservesAt oB τ b)
    (hσd : MDifferentiableAt IA' IA σ a) (hτd : MDifferentiableAt IB' IB τ b)
    (hfd : MDifferentiableAt IA IN f (σ a)) (hgd : MDifferentiableAt IB IN g (τ b)) :
    intersectionSign oA' oB' oN (f ∘ σ) (g ∘ τ) a b =
      intersectionSign oA oB oN f g (σ a) (τ b) := by
  obtain ⟨P, hP, hPo⟩ := hσ
  obtain ⟨Q, hQ, hQo⟩ := hτ
  let P' : EA' ≃ₗ[ℝ] EA := P
  let Q' : EB' ≃ₗ[ℝ] EB := Q
  have hsum : sumDeriv IA' IB' IN (f ∘ σ) (g ∘ τ) a b =
      (sumDeriv IA IB IN f g (σ a) (τ b)).comp
        ((P'.prodCongr Q' : (EA' × EB') ≃ₗ[ℝ] EA × EB) : (EA' × EB') →ₗ[ℝ] EA × EB) := by
    refine LinearMap.ext fun ⟨u, v⟩ => ?_
    have h1 : mfderiv IA' IN (f ∘ σ) a u = mfderiv IA IN f (σ a) (P u) := by
      rw [mfderiv_comp a hfd hσd]
      exact congrArg (mfderiv IA IN f (σ a)) (hP u).symm
    have h2 : mfderiv IB' IN (g ∘ τ) b v = mfderiv IB IN g (τ b) (Q v) := by
      rw [mfderiv_comp b hgd hτd]
      exact congrArg (mfderiv IB IN g (τ b)) (hQ v).symm
    exact congrArg₂ (fun x y : EN => x + y) h1 h2
  by_cases h : f (σ a) = g (τ b) ∧ Function.Bijective (sumDeriv IA IB IN f g (σ a) (τ b))
  · have h' : (f ∘ σ) a = (g ∘ τ) b ∧
        Function.Bijective (sumDeriv IA' IB' IN (f ∘ σ) (g ∘ τ) a b) :=
      ⟨h.1, by rw [hsum]; exact h.2.comp (P'.prodCongr Q').bijective⟩
    have he : LinearEquiv.ofBijective _ h'.2 =
        (P'.prodCongr Q').trans (LinearEquiv.ofBijective _ h.2) :=
      LinearEquiv.toLinearMap_injective hsum
    unfold intersectionSign
    rw [dif_pos h, dif_pos h']
    change (if _root_.Orientation.congr (LinearEquiv.ofBijective _ h'.2)
        (_root_.Orientation.prod
          (show _root_.Orientation ℝ EA' (Fin (finrank ℝ EA')) from oA'.toFun a)
          (show _root_.Orientation ℝ EB' (Fin (finrank ℝ EB')) from oB'.toFun b)) =
        (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (f (σ a)))
          then (1 : ℤ) else -1) =
      (if _root_.Orientation.congr (LinearEquiv.ofBijective _ h.2)
        (_root_.Orientation.prod
          (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun (σ a))
          (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun (τ b))) =
        (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (f (σ a)))
          then (1 : ℤ) else -1)
    rw [he, _root_.Orientation.congr_trans_apply, _root_.Orientation.congr_prodCongr_prod]
    have e1 : _root_.Orientation.congr P'
        (show _root_.Orientation ℝ EA' (Fin (finrank ℝ EA')) from oA'.toFun a) =
        (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun (σ a)) := hPo
    have e2 : _root_.Orientation.congr Q'
        (show _root_.Orientation ℝ EB' (Fin (finrank ℝ EB')) from oB'.toFun b) =
        (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun (τ b)) := hQo
    rw [e1, e2]
  · have h' : ¬((f ∘ σ) a = (g ∘ τ) b ∧
        Function.Bijective (sumDeriv IA' IB' IN (f ∘ σ) (g ∘ τ) a b)) := by
      rw [hsum]
      exact fun hh => h ⟨hh.1, (P'.prodCongr Q').bijective.of_comp_iff _ |>.1 hh.2⟩
    unfold intersectionSign
    rw [dif_neg h, dif_neg h']

end DiscEmbedding
