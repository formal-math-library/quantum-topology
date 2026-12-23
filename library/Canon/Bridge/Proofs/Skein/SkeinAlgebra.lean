/-
The skein algebras of a surface in the two parts of the library.
-/
import Canon.Bridge.Proofs.Skein.ThickeningStack
import Canon.Other.Proofs.Skein.SkeinAlgebra
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.MapComp

/-!
# The skein algebra in the two parts of the library

For a surface without boundary the skein algebra of links in `F × (0, 1)`, given by curves with
vector fields, is the skein algebra of bands in `F × ℝ`, as algebras over the coefficients: every
comparison of the two skein modules of `F × ℝ` that sends a link to its thickening gives an
isomorphism of algebras, and every linear map with this property gives a homomorphism.

## Main results

* `Skein.OtherBridge.thickeningModuleEquiv`: the skein modules of the two thickenings, in one
  library.
* `Skein.OtherBridge.algHomOfThickens`: the homomorphism of algebras given by a linear map of
  skein modules that thickens links, with `Skein.OtherBridge.algHomOfThickens_surjective`.
* `Skein.OtherBridge.algEquivOfThickens`: the isomorphism of algebras given by a comparison of
  skein modules that thickens links.
-/

open scoped Manifold ContDiff
open Function

noncomputable section

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F)

/-- The inverse change of height preserves orientation. -/
theorem isOrientationPreserving_toThickening :
    Canon.IsOrientationPreserving (thickenedOrientation o).toOther
      (Canon.Skein.thickeningOrientation o.toOther) toThickening := by
  intro p
  rw [← fromThickening_toThickening p]
  set q := toThickening p
  refine Canon.PreservesOrientationAt.of_comp_right
    (isOrientationPreserving_fromThickening o q) ?_
    ((contMDiff_toThickening.mdifferentiable (by simp)) _)
    ((contMDiff_fromThickening.mdifferentiable (by simp)) _)
  exact (Canon.preservesOrientationAt_id q).congr
    (Filter.Eventually.of_forall toThickening_fromThickening)

omit [IsManifold I ∞ F] [FiniteDimensional ℝ E] [TopologicalSpace F] [ChartedSpace H F] in
/-- The inverse change of height is injective. -/
theorem toThickening_injective :
    Injective (toThickening : F × ℝ → F × Canon.openUnitInterval) :=
  LeftInverse.injective fromThickening_toThickening

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- A map that is the identity induces the identity of the skein module. -/
theorem map_eq_self_of_eq_id {M : Type*} [TopologicalSpace M] [T2Space M] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [ChartedSpace H' M] [IsManifold J ∞ M]
    {o' : Canon.ManifoldOrientation J M} {k : M → M} (hk : k = id) (hks : ContMDiff J J ∞ k)
    (hki : Injective k) (hko : Canon.IsOrientationPreserving o' o' k)
    (x : Canon.SkeinModule o' R A) : Canon.SkeinModule.map R A hks hki hko x = x := by
  subst hk
  refine LinearMap.congr_fun (Canon.SkeinModule.hom_ext (g := Canon.SkeinModule.map R A hks hki hko)
    (h := LinearMap.id) fun L => ?_) x
  rw [Canon.SkeinModule.map_mk, LinearMap.id_apply]
  refine Canon.SkeinModule.mk_eq_mk_of_isIsotopic (Canon.FramedLink.isIsotopic_of_support_eq ?_)
  rw [Canon.FramedLink.support_map, tangentMap_id, Set.image_id]

variable [T2Space F]

/-- The skein modules of the two thickenings of a surface, for links given by curves with vector
fields. -/
def thickeningModuleEquiv :
    Canon.SkeinModule (Canon.Skein.thickeningOrientation o.toOther) R A ≃ₗ[R]
      Canon.SkeinModule (thickenedOrientation o).toOther R A :=
  LinearEquiv.ofLinearMap
    (Canon.SkeinModule.map R A contMDiff_fromThickening fromThickening_injective
      (isOrientationPreserving_fromThickening o))
    (Canon.SkeinModule.map R A contMDiff_toThickening toThickening_injective
      (isOrientationPreserving_toThickening o))
    (LinearMap.ext fun x => (Canon.SkeinModule.map_map_apply (k := id)
      (f := toThickening) (g := fromThickening)
      (funext fun p => (fromThickening_toThickening p).symm) contMDiff_toThickening
      toThickening_injective (isOrientationPreserving_toThickening o) contMDiff_fromThickening
      fromThickening_injective (isOrientationPreserving_fromThickening o) contMDiff_id
      injective_id (Canon.isOrientationPreserving_id _) x).trans
        (map_eq_self_of_eq_id R A rfl _ _ _ x))
    (LinearMap.ext fun x => (Canon.SkeinModule.map_map_apply (k := id)
      (f := fromThickening) (g := toThickening)
      (funext fun p => (toThickening_fromThickening p).symm) contMDiff_fromThickening
      fromThickening_injective (isOrientationPreserving_fromThickening o) contMDiff_toThickening
      toThickening_injective (isOrientationPreserving_toThickening o) contMDiff_id
      injective_id (Canon.isOrientationPreserving_id _) x).trans
        (map_eq_self_of_eq_id R A rfl _ _ _ x))

variable [BoundarylessManifold I F] {R A}

section Hom

variable
  (e : Canon.SkeinModule (thickenedOrientation o).toOther R A →ₗ[R]
    SkeinModule (thickenedOrientation o) R A)
  (he : ∀ K U, linkClass K = Quotient.mk _ U →
    e (Canon.SkeinModule.mk _ R A K) = SkeinModule.mk (thickenedOrientation o) R A U)

/-- The comparison of the skein modules of the two thickenings, on the skein algebra. -/
def algebraLinearMap : Canon.SkeinAlgebra o.toOther R A →ₗ[R] SkeinAlgebra o R A :=
  e.comp (thickeningModuleEquiv o R A).toLinearMap

omit [BoundarylessManifold I F] in
include he in
/-- A link goes to its class in the line thickening. -/
theorem algebraLinearMap_mk
    (K : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval))
    (U : FramedLink (I.prod 𝓘(ℝ)) (F × ℝ)) (h : thickeningClass K = Quotient.mk _ U) :
    algebraLinearMap o e (Canon.SkeinAlgebra.mk o.toOther R A K) =
      SkeinModule.mk (thickenedOrientation o) R A U := by
  show e (Canon.SkeinModule.map R A contMDiff_fromThickening fromThickening_injective
    (isOrientationPreserving_fromThickening o) (Canon.SkeinModule.mk _ R A K)) = _
  rw [Canon.SkeinModule.map_mk]
  exact he _ U h

include he in
/-- The comparison respects the unit. -/
theorem algebraLinearMap_one : algebraLinearMap o e 1 = 1 := by
  rw [Canon.SkeinAlgebra.one_eq_mk, algebraLinearMap_mk o e he _ ∅ thickeningClass_emptyLink,
    SkeinAlgebra.one_def]

include he in
/-- The comparison respects stacking. -/
theorem algebraLinearMap_mul (x y : Canon.SkeinAlgebra o.toOther R A) :
    algebraLinearMap o e (x * y) = algebraLinearMap o e x * algebraLinearMap o e y := by
  induction x using Canon.SkeinAlgebra.induction_on with
  | h0 => rw [zero_mul, map_zero, zero_mul]
  | hadd a b ha hb => rw [add_mul, map_add, map_add, ha, hb, add_mul]
  | hmk r K =>
  induction y using Canon.SkeinAlgebra.induction_on with
  | h0 => rw [mul_zero, map_zero, mul_zero]
  | hadd a b ha hb => rw [mul_add, map_add, map_add, ha, hb, mul_add]
  | hmk s K' =>
  obtain ⟨U, hU⟩ := Quotient.mk_surjective (thickeningClass K)
  obtain ⟨U', hU'⟩ := Quotient.mk_surjective (thickeningClass K')
  rw [smul_mul_smul_comm, map_smul, map_smul, map_smul, smul_mul_smul_comm,
    Canon.SkeinAlgebra.mk_mul_mk, algebraLinearMap_mk o e he K U hU.symm,
    algebraLinearMap_mk o e he K' U' hU'.symm, SkeinAlgebra.mk_mul_mk]
  congr 1
  refine algebraLinearMap_mk o e he _ _ ?_
  rw [thickeningClass_stack, ← hU, ← hU', LinkClass.mk_mul_mk]

/-- A linear map of the skein modules of `F × ℝ` that thickens links gives a homomorphism of the
skein algebras of the surface. -/
def algHomOfThickens : Canon.SkeinAlgebra o.toOther R A →ₐ[R] SkeinAlgebra o R A :=
  AlgHom.ofLinearMap (algebraLinearMap o e) (algebraLinearMap_one o e he)
    (algebraLinearMap_mul o e he)

/-- On a link the homomorphism of skein algebras is thickening. -/
theorem algHomOfThickens_mk (K : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval))
    (U : FramedLink (I.prod 𝓘(ℝ)) (F × ℝ)) (h : thickeningClass K = Quotient.mk _ U) :
    algHomOfThickens o e he (Canon.SkeinAlgebra.mk o.toOther R A K) =
      SkeinModule.mk (thickenedOrientation o) R A U :=
  algebraLinearMap_mk o e he K U h

/-- The homomorphism of skein algebras is onto when the linear map is. -/
theorem algHomOfThickens_surjective (hs : Surjective e) : Surjective (algHomOfThickens o e he) :=
  hs.comp (thickeningModuleEquiv o R A).surjective

end Hom

variable
  (e : Canon.SkeinModule (thickenedOrientation o).toOther R A ≃ₗ[R]
    SkeinModule (thickenedOrientation o) R A)
  (he : ∀ K U, linkClass K = Quotient.mk _ U →
    e (Canon.SkeinModule.mk _ R A K) = SkeinModule.mk (thickenedOrientation o) R A U)

/-- A comparison of the skein modules of `F × ℝ` that thickens links gives an isomorphism of the
skein algebras of the surface. -/
def algEquivOfThickens : Canon.SkeinAlgebra o.toOther R A ≃ₐ[R] SkeinAlgebra o R A :=
  AlgEquiv.ofLinearEquiv ((thickeningModuleEquiv o R A).trans e)
    (algebraLinearMap_one o e.toLinearMap he) (algebraLinearMap_mul o e.toLinearMap he)

/-- On a link the isomorphism of skein algebras is thickening. -/
theorem algEquivOfThickens_mk (K : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval))
    (U : FramedLink (I.prod 𝓘(ℝ)) (F × ℝ)) (h : thickeningClass K = Quotient.mk _ U) :
    algEquivOfThickens o e he (Canon.SkeinAlgebra.mk o.toOther R A K) =
      SkeinModule.mk (thickenedOrientation o) R A U :=
  algebraLinearMap_mk o e.toLinearMap he K U h

end Skein.OtherBridge
