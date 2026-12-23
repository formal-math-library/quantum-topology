/-
Tests of the universal classes of Chern–Simons theory.
-/
import Canon.Geometry.Manifold.ChernSimons.Form.Invariant.Witnesses.Uniqueness
import Canon.Geometry.Manifold.ChernSimons.Form.Sanity
import Canon.Geometry.Manifold.ChernSimons.Form.UniversalClass
import Canon.Lemmas.ChernSimons.UniversalClass.Cocycle
import Canon.Lemmas.ChernSimons.Universal.Existence
import Canon.Lemmas.FurtherTheory.ChernSimons.FirstChernClass
import Canon.Lemmas.Gauge.TrivialisedProduct
import Canon.Lemmas.Manifold.FlatTorusPiCircle
import Canon.Manifold.Integral.Sanity

/-!
# Tests of the universal classes

Every class of degree four on the classifying space of a compact Lie group has a universal class, and
so has the first Chern class of the circle.  The Chern–Weil form has integral periods, and the multiples
of the form of the first Chern class by numbers that are not integers have no universal class.
-/

noncomputable section

namespace ChernSimons.UniversalClassSanity

open Bundle MulOpposite Manifold AlgebraicTopology
open scoped Manifold ContDiff Real
open ChernSimons.TrivialisedFields (product isSmooth_product isConnection_form)
open FurtherTheory.FirstChernClass (chernForm chernForm_apply)
open CircleLevel (levelCoord expVector levelCoord_expVector)

set_option maxSynthPendingDepth 3

section Compact

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

/-- Every class of degree four on the classifying space of a compact Lie group is refined by a
universal class, for the invariant form of its level. -/
theorem exists_universalClass {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG]
    [MulAction G EG] {ξ : EG → BG} (hξ : IsUniversalPrincipalBundle G ξ)
    (lam : singularCohomologyB ℤ BG ℤ 4) :
    ∃ pol : LieGroup.invariantForms I G 2, IsFormOfLevel I G ξ lam pol ∧
      Nonempty (UniversalClass (k := 1) pol) := by
  obtain ⟨D⟩ := Universal.nonempty_universalData I hξ lam
  exact ⟨D.form, D.isFormOfLevel, ⟨(FurtherTheory.UniversalCocycle.ofLevel D).universalClass (k := 1) rfl⟩⟩

end Compact

/-- The first Chern class of the circle has a universal class. -/
theorem nonempty_universalClass_chernForm : Nonempty (UniversalClass (k := 0) chernForm) := by
  obtain ⟨D⟩ := Universal.nonempty_universalData (𝓡 1) CircleLevel.isUniversalPrincipalBundle_circle 0
  obtain ⟨u, hu⟩ := FurtherTheory.FirstChernClass.exists_universalCocycle D
  exact ⟨u.universalClass (k := 0) hu⟩

/-- The Chern–Weil form has integral periods. -/
theorem exists_int_chainIntegral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] {k : ℕ}
    {pol : LieGroup.invariantForms I G (k + 1)} (U : UniversalClass pol)
    {z : SmoothSimplex U.IB U.B (2 * k + 1 + 1) →₀ ℤ} (hz : chainBoundary (2 * k + 1) z = 0) :
    ∃ n : ℤ, chainIntegral U.IB U.form z = n := by
  obtain ⟨c, -, h⟩ := U.hasRealImage
  exact ⟨c.1 z, h z hz⟩

/-- The map of degree one from `ℝ / ℤ` to the unit circle. -/
def winding (q : FlatTorus 1) : Circle :=
  FlatTorus.toPiCircle q 0

/-- The values of the map. -/
theorem winding_proj (y : EuclideanSpace ℝ (Fin 1)) :
    winding (FlatTorus.proj y) = Circle.exp (2 * π * y 0) :=
  congrFun (FlatTorus.toPiCircle_proj y) 0

/-- The map is smooth. -/
theorem contMDiff_winding : ContMDiff (𝓡 1) (𝓡 1) ∞ winding := by
  refine FlatTorus.contMDiff_of_comp_proj ?_
  rw [show winding ∘ FlatTorus.proj = _ from funext winding_proj]
  exact contMDiff_circleExp.comp
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).contMDiff

/-- The logarithmic derivative of the map. -/
theorem levelCoord_winding (q : FlatTorus 1) (v : EuclideanSpace ℝ (Fin 1)) :
    levelCoord (mfderiv (𝓡 1) (𝓡 1) (fun p => (winding q)⁻¹ * winding p) q v) = 2 * π * v 0 := by
  obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective q
  have h1 := mfderiv_comp_apply (g := fun p => (winding (FlatTorus.proj y))⁻¹ * winding p) y
    ((contMDiff_const.mul contMDiff_winding).mdifferentiable (n := ∞) (by simp) _)
    ((FlatTorus.contMDiff_proj ∞).mdifferentiable (by simp) y) v
  rw [FlatTorus.mfderiv_proj] at h1
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := (2 * π) • EuclideanSpace.proj 0
  have h2 : (fun p => (winding (FlatTorus.proj y))⁻¹ * winding p) ∘ FlatTorus.proj =
      Circle.exp ∘ fun x => L x - L y := funext fun x => by
    show (winding (FlatTorus.proj y))⁻¹ * winding (FlatTorus.proj x) = Circle.exp (L x - L y)
    rw [winding_proj, winding_proj, Circle.exp_sub, div_eq_mul_inv, mul_comm]
    rfl
  have h3 := mfderiv_comp_apply_of_eq (g := Circle.exp) (f := fun x => L x - L y) (y := (0 : ℝ)) y
    (contMDiff_circleExp.mdifferentiable (n := ∞) (by simp) _)
    (L.differentiableAt.sub_const _).mdifferentiableAt (sub_self _) v
  rw [← h2, mfderiv_eq_fderiv, fderiv_sub_const, L.fderiv] at h3
  have h4 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 (L v) = L v • expVector :=
    (congrArg _ (mul_one (L v)).symm).trans
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0).map_smul (L v) (1 : ℝ))
  refine (congrArg levelCoord (h1.symm.trans (h3.trans h4))).trans ?_
  refine (levelCoord.map_smul _ _).trans ?_
  rw [levelCoord_expVector, smul_eq_mul, mul_one]
  rfl

/-- **Integral classes.** The multiple by `t` of the form of the first Chern class has a universal
class only when `t` is an integer. -/
theorem isEmpty_universalClass_smul {t : ℝ} (ht : ∀ n : ℤ, t ≠ n) :
    IsEmpty (UniversalClass (k := 0) (t • chernForm)) := by
  refine ⟨fun U => ?_⟩
  let Θ : (product Circle (FlatTorus 1)).connections (𝓡 1) ((𝓡 1).prod (𝓡 1))
      (isSmooth_product (𝓡 1) Circle (𝓡 1)) :=
    ⟨_, isConnection_form (𝓡 1) (𝓡 1) (u := fun _ : FlatTorus 1 => (1 : Circle)) contMDiff_const⟩
  have key (g : FlatTorus 1 → Circle) (hg : ContMDiff (𝓡 1) (𝓡 1) ∞ g) {r : ℝ}
      (hr : ∀ q (v : EuclideanSpace ℝ (Fin 1)),
        levelCoord (mfderiv (𝓡 1) (𝓡 1) (fun p => (g q)⁻¹ * g p) q v) = 2 * π * (r * v 0)) :
      (product Circle (FlatTorus 1)).IsChernSimonsInvariant U (FlatTorus.orientation 1) Θ
        ((t * r : ℝ) : AddCircle (1 : ℝ)) := by
    have hs : ContMDiff (𝓡 1) ((𝓡 1).prod (𝓡 1)) ∞
        fun q => ((q, g q) : (product Circle (FlatTorus 1)).E) := contMDiff_id.prodMk hg
    refine (PrincipalBundle.isChernSimonsInvariant_iff (k := 0) hs fun _ => rfl).2
      (congrArg _ (Eq.symm ?_))
    let c : EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ :=
      ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) ((t * r) • EuclideanSpace.proj 0)
    refine (congrArg (Manifold.integral (𝓡 1) (FlatTorus.orientation 1)) (a₂ := fun _ => c)
      (funext fun q => ContinuousAlternatingMap.ext fun w => ?_)).trans
        ((Manifold.integral_flatTorus_const 1 c).trans (by simp [c]))
    have hw (v : Fin 1 → TangentSpace ((𝓡 1).prod (𝓡 1)) ((q, g q) : (product Circle (FlatTorus 1)).E)) :
      v = ![v 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
    have h1 := ChernSimonsFormSanity.chernSimonsForm_one_eq (𝓡 1) ((𝓡 1).prod (𝓡 1)) _ (t • chernForm) Θ
      (q, g q) (mfderiv (𝓡 1) ((𝓡 1).prod (𝓡 1))
        (fun q => ((q, g q) : (product Circle (FlatTorus 1)).E)) q (w 0))
    have h2 := mfderiv_comp_apply_of_eq (I := 𝓡 1) (I' := (𝓡 1).prod (𝓡 1)) (I'' := 𝓡 1)
      (g := fun p : (product Circle (FlatTorus 1)).E => ((1 : Circle) * g q)⁻¹ * (1 * p.2))
      (f := fun q => ((q, g q) : (product Circle (FlatTorus 1)).E)) q
      ((contMDiff_const.mul (contMDiff_const.mul contMDiff_snd)).mdifferentiable (n := ∞) (by simp) _)
      (hs.mdifferentiable (by simp) q) rfl (w 0)
    have h3 : ((fun p : (product Circle (FlatTorus 1)).E => ((1 : Circle) * g q)⁻¹ * (1 * p.2)) ∘
        fun q => ((q, g q) : (product Circle (FlatTorus 1)).E)) = fun p => (g q)⁻¹ * g p :=
      funext fun p => by simp
    rw [h3] at h2
    refine (pullback_apply _ _ _ _).trans ((congrArg _ (hw _)).trans (h1.trans ?_))
    refine (congrArg (fun a => t * (1 / (2 * π) * levelCoord a)) h2.symm).trans ?_
    rw [hr]
    show t * (1 / (2 * π) * (2 * π * (r * _))) = t * r * _
    field_simp
    rfl
  have h := (key _ contMDiff_winding (r := 1) fun q v => by rw [levelCoord_winding, one_mul]).unique
    (key _ (contMDiff_const (c := 1)) (r := 0) fun q v => by
      rw [mfderiv_const, zero_mul, mul_zero]
      exact map_zero _)
  rw [mul_one, mul_zero, AddCircle.coe_zero] at h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h
  exact ht n (by rw [← hn, zsmul_one])

end ChernSimons.UniversalClassSanity

end
