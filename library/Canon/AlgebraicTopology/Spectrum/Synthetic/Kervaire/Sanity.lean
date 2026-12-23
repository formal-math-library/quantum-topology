import Canon.AlgebraicTopology.Spectrum.Synthetic.Kervaire
import Mathlib.CategoryTheory.MorphismProperty.Basic

universe w u

open CategoryTheory MonoidalCategory

noncomputable section

namespace SSet.SyntheticSpectra

variable {Sp : SSet.{u}} [Preadditive (hoFunctor.obj Sp)] [Limits.HasZeroObject (hoFunctor.obj Sp)]
  [HasShift (hoFunctor.obj Sp) ℤ] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj Sp) n).Additive]
  [Pretriangulated (hoFunctor.obj Sp)] [MonoidalCategory (hoFunctor.obj Sp)]
  [SymmetricCategory (hoFunctor.obj Sp)] [MonoidalPreadditive (hoFunctor.obj Sp)]
  [(curriedTensor (hoFunctor.obj Sp)).CommShift₂Int]
  [NatTrans.CommShift (leftUnitorNatIso (hoFunctor.obj Sp)).hom ℤ]
  {H : hoFunctor.obj Sp} (S : SyntheticSpectra.{w} Sp H)

/-- `S^{0,0} ≅ 𝟙`, through `Σ⁰ ≅ id`, `ν(S⁰) ≅ ν(𝟙)` and `ε⁻¹`. -/
def bigradedSphereZeroZeroIso : S.nu.bigradedSphere 0 0 ≅ 𝟙_ (hoFunctor.obj S.carrier) :=
  (shiftFunctorZero _ ℤ).app (S.nu.obj ((𝟙_ _)⟦(0 : ℤ)⟧)) ≪≫
    S.nu.mapIso ((shiftFunctorZero _ ℤ).app _) ≪≫ (asIso (Functor.LaxMonoidal.ε S.nu)).symm

/-- `λ ∈ π_{0,-1} S^{0,0}`, followed by `S^{0,0} ≅ 𝟙`, is `λ = σ_{S^{-1}}` followed
by `ν(ΣS^{-1}) ≅ ν(S⁰) ≅ 𝟙`.
Catalogue: ht-not-synthetic-deformation-parameter-lambda. -/
theorem lambdaClass_comp_bigradedSphereZeroZeroIso :
    S.lambdaClass ≫ S.bigradedSphereZeroZeroIso.hom =
      S.lambda ≫ S.nu.map ((shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by norm_num)).hom.app _) ≫
        inv (Functor.LaxMonoidal.ε S.nu) := by
  change ((shiftFunctorAdd' _ (1 : ℤ) 0 1 (add_zero 1)).hom.app _ ≫
    (S.σ.app ((𝟙_ _)⟦(-1 : ℤ)⟧))⟦(0 : ℤ)⟧' ≫
      (S.nu.map ((shiftFunctorAdd' _ (-1 : ℤ) 1 0 (by norm_num)).inv.app (𝟙_ _)))⟦(0 : ℤ)⟧') ≫
        ((shiftFunctorZero _ ℤ).hom.app _ ≫ S.nu.map ((shiftFunctorZero _ ℤ).hom.app _) ≫
          inv (Functor.LaxMonoidal.ε S.nu)) = _
  rw [shiftFunctorAdd'_add_zero_hom_app]
  simp only [Category.assoc, NatTrans.naturality_assoc, Functor.id_map, Functor.id_obj,
    Functor.comp_obj, Iso.inv_hom_id_app_assoc]
  simp [lambda, shiftFunctorCompIsoId]

/-- In every bidegree, `λ_{s,w} : S^{s,w-1} ⟶ S^{s,w}` is `Σ^{s-w}(λ ∧ id_{ν(ΣS^{w-1})})` under
`e : Σν(S^{w-1}) ≅ Σν(S^{-1}) ⊗ ν(ΣS^{w-1})`: `λ` acts on every sphere as `λ ∧ id`.
Catalogue: ht-not-synthetic-deformation-parameter-lambda. -/
theorem lambdaBigradedSphere_eq_lambdaSmash (s w : ℤ) : S.lambdaBigradedSphere s w =
    (shiftFunctorAdd' _ (1 : ℤ) (s - w) (s - (w - 1)) (by ring)).hom.app _ ≫
      ((S.nu.shiftObjIsoSphereTensor ((𝟙_ _)⟦w - 1⟧)).hom ≫ S.lambdaSmash _)⟦s - w⟧' ≫
        (S.nu.map ((shiftFunctorAdd' _ (w - 1) 1 w (by ring)).inv.app (𝟙_ _)))⟦s - w⟧' := by
  rw [lambdaBigradedSphere, S.σ_app_eq_lambdaSmash]
  rfl

/-- `λ_{s,w}` is invertible iff `σ` is invertible at `S^{w-1}` (`λ` is inverted exactly where `ν`
commutes with the suspension of `S^{w-1}`).
Catalogue: ht-not-synthetic-deformation-parameter-lambda. -/
theorem isIso_lambdaBigradedSphere_iff (s w : ℤ) :
    IsIso (S.lambdaBigradedSphere s w) ↔ IsIso (S.σ.app ((𝟙_ _)⟦w - 1⟧)) := by
  let e₁ := (shiftFunctorAdd' (hoFunctor.obj S.carrier) (1 : ℤ) (s - w) (s - (w - 1))
    (by ring)).app (S.nu.obj ((𝟙_ _)⟦w - 1⟧))
  let e₂ := (shiftFunctor (hoFunctor.obj S.carrier) (s - w)).mapIso
    (S.nu.mapIso ((shiftFunctorAdd' (hoFunctor.obj Sp) (w - 1) 1 w (by ring)).symm.app (𝟙_ _)))
  have sq : e₁.hom ≫ (S.σ.app ((𝟙_ _)⟦w - 1⟧))⟦s - w⟧' = S.lambdaBigradedSphere s w ≫ e₂.inv :=
    (Iso.eq_comp_inv e₂).2 (by rw [Category.assoc]; rfl)
  exact (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms _)
    (Arrow.isoMk (f := Arrow.mk (S.lambdaBigradedSphere s w))
      (g := Arrow.mk ((S.σ.app ((𝟙_ _)⟦w - 1⟧))⟦s - w⟧')) e₁ e₂.symm sq)).trans
    (isIso_iff_of_reflects_iso _ (shiftFunctor _ (s - w)))

/-- `λ·1 = λ`: `λ` times the unit `1 = id ∈ π_{0,0} S^{0,0}` is `λ ∈ π_{0,-1} S^{0,0}`.
Catalogue: ht-not-synthetic-deformation-parameter-lambda. -/
theorem lambdaMul_id : S.lambdaMul (𝟙 (S.nu.bigradedSphere 0 0)) = S.lambdaClass :=
  Category.comp_id _

/-- `λ·x = x ∘ Σ^{s-w}(λ ∧ id)` for every `x ∈ π_{s,w} X`: multiplication by `λ` is `λ ∧ id` on
the source sphere.
Catalogue: ht-not-synthetic-deformation-parameter-lambda. -/
theorem lambdaMul_eq_lambdaSmash {s w : ℤ} {X : hoFunctor.obj S.carrier}
    (x : S.nu.bigradedSphere s w ⟶ X) : S.lambdaMul x =
    ((shiftFunctorAdd' _ (1 : ℤ) (s - w) (s - (w - 1)) (by ring)).hom.app _ ≫
      ((S.nu.shiftObjIsoSphereTensor ((𝟙_ _)⟦w - 1⟧)).hom ≫ S.lambdaSmash _)⟦s - w⟧' ≫
        (S.nu.map ((shiftFunctorAdd' _ (w - 1) 1 w (by ring)).inv.app (𝟙_ _)))⟦s - w⟧') ≫ x := by
  rw [lambdaMul, lambdaBigradedSphere_eq_lambdaSmash]
  rfl

end SSet.SyntheticSpectra
