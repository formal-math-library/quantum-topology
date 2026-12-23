import Canon.Lemmas.AlgebraicGeometry.SpecAction

/-!
# Constant points of affine schemes

A map of algebras `A → k` gives a point of `Spec A` with values in every scheme over `k`. The
constant points of an affine monoid scheme multiply as these maps do.

## Main definitions

* `AlgebraicGeometry.SpecAction.constantPoint`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

open scoped MonObj TensorProduct

namespace AlgebraicGeometry.SpecAction

open ComplementaryLemmas.CameralPresentation

attribute [local instance] monObjSpecOver

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] {T T' : Over (Spec (.of k))}

section Algebra

variable [Algebra k A]

variable (T) in
/-- The point of `Spec A` with values in `T` that a map `A → k` gives. -/
def constantPoint (χ : A →ₐ[k] k) : T ⟶ specOver k A :=
  ofComorphism ((scalars T).comp χ.toRingHom) (by
    rw [RingHom.comp_assoc]
    exact (congrArg (scalars T).comp χ.comp_algebraMap).trans (RingHom.comp_id _))

theorem comorphism_constantPoint (χ : A →ₐ[k] k) (a : A) :
    comorphism (constantPoint T χ) a = scalars T (χ a) :=
  DFunLike.congr_fun (comorphism_ofComorphism _ _) a

theorem comp_constantPoint (f : T' ⟶ T) (χ : A →ₐ[k] k) :
    f ≫ constantPoint T χ = constantPoint T' χ :=
  comorphism_injective (RingHom.ext fun a => by
    rw [comorphism_comp, comorphism_constantPoint, RingHom.comp_apply, comorphism_constantPoint]
    have e : T.hom.appTop ≫ f.left.appTop = T'.hom.appTop := by
      rw [← Scheme.Hom.comp_appTop, Over.w]
    exact congrArg (fun g => g.hom ((Scheme.ΓSpecIso (.of k)).inv (χ a))) e)

/-- The constant points with values in an affine scheme. -/
theorem constantPoint_specOver {B : Type u} [CommRing B] [Algebra k B] (χ : A →ₐ[k] k) :
    constantPoint (specOver k B) χ = specMap ((Algebra.ofId k B).comp χ) :=
  comorphism_injective (RingHom.ext fun a => by
    rw [comorphism_constantPoint, ← Category.id_comp (specMap _), comorphism_specMap]
    exact (comorphism_algebraMap (𝟙 (specOver k B)) (χ a)).symm)

/-- Every point with values in `k` is constant. -/
theorem constantPoint_surjective :
    Function.Surjective fun χ : A →ₐ[k] k => constantPoint (𝟙_ (Over (Spec (.of k)))) χ := fun y =>
  ⟨{ (Scheme.ΓSpecIso (.of k)).hom.hom.comp (comorphism y) with
      commutes' c := (congrArg (Scheme.ΓSpecIso (.of k)).hom (comorphism_algebraMap y c)).trans
        (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of k)).inv_hom_id c) },
    comorphism_injective (RingHom.ext fun x => (comorphism_constantPoint _ x).trans
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of k)).hom_inv_id (comorphism y x)))⟩

end Algebra

section Bialgebra

variable [Bialgebra k A]

theorem constantPoint_counit : constantPoint T (Bialgebra.counitAlgHom k A) = 1 :=
  comorphism_injective (RingHom.ext fun x => by
    rw [comorphism_constantPoint, comorphism_one]
    rfl)

/-- Constant points multiply as the maps do. -/
theorem constantPoint_mul {χ ψ ω : A →ₐ[k] k}
    (h : ∀ x, ω x = Algebra.TensorProduct.lift χ ψ (fun _ _ => Commute.all _ _)
      (Coalgebra.comul (R := k) x)) :
    constantPoint T ω = constantPoint T χ * constantPoint T ψ :=
  comorphism_injective (RingHom.ext fun x => by
    rw [comorphism_constantPoint, h, comorphism_mul]
    induction Coalgebra.comul (R := k) x with
    | zero => simp only [map_zero]
    | tmul p q =>
      rw [Algebra.TensorProduct.lift_tmul, map_mul, comorphism_lift, comorphism_constantPoint,
        comorphism_constantPoint]
    | add x y hx hy => simp only [map_add, hx, hy])

end Bialgebra

end AlgebraicGeometry.SpecAction
