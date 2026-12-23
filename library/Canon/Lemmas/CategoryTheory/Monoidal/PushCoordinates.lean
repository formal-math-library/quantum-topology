import Canon.Lemmas.CategoryTheory.Monoidal.PushCoefficients

/-!
# Morphisms from pushforwards on maps from the unit

Let `D` have the convolution product of the objects over a commutative monoid object `U`.  The maps
from the unit to an object of `D` are the elements of its fibre at the unit of `U`.  So morphisms
from a pushforward are determined by their values on maps from the unit if the arrows from the given
object are determined by their values on elements of the fibre.

## Main definitions

* `CategoryTheory.unitEquiv`: maps from the unit as elements of the fibre.

## Main results

* `CategoryTheory.HasPush.coeff_comp`: morphisms from a pushforward on maps from the unit.
* `CategoryTheory.HasPush.bijective_coeff_comp`: pushforwards whose morphisms are given by these
  values.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  Functor.Monoidal GradedSystem ObjectProperty

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {U E : S} {d : E ⟶ U} {c : 𝒜 E} [CartesianMonoidalCategory S] [MonObj U]

attribute [local instance] Hom.monoid Hom.commMonoid

namespace GradedSystem

/-- The morphisms from the unit to an object over `U`. -/
theorem bijective_ofUnit (e : 𝒜 U) : Function.Bijective fun v : 𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map 1).obj e =>
    ofUnit (Y := placed F (𝟙 U) e) (1 : 𝟙_ S ⟶ U) (Category.comp_id _) v := by
  refine ((bijective_value isUniversal_unit e).of_comp_iff' _).1 ?_
  let t := toUnit (𝟙_ S)
  have : (F.map t).IsEquivalence := by
    rw [toUnit_unique t (𝟙 _)]
    infer_instance
  have h : (placed F (𝟙 U) e).degree (t ≫ 1) = (1 : 𝟙_ S ⟶ U) :=
    (Category.comp_id _).trans (MonObj.comp_one _)
  let i : (F.map t).obj ((F.map 1).obj e) ≅ (F.map 1).obj e :=
    (F.comp rfl).app e ≪≫
      eqToIso (congrArg (fun s => (F.map s).obj e) ((Category.comp_id _).symm.trans h))
  convert! ((εIso (F.map t)).symm.homCongr i).bijective.comp
    (Functor.FullyFaithful.ofFullyFaithful (F.map t)).homEquiv.bijective using 1
  funext v
  exact ((Category.assoc _ _ _).trans (congrArg (ε (F.map t) ≫ ·) (Category.assoc _ _ _)))

end GradedSystem

variable {D : Type*} [Category* D] {E' : D ⥤ 𝒜 U} [BraidedCategory S] [IsCommMonObj U]
  [E'.IsEquivalence] [HasConvolution F U]

variable (F E') in
/-- **Maps from the unit** are the elements of the fibre at the unit of `U`. -/
def unitEquiv (N : D) :
    letI := convolution F E'
    (𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map 1).obj (E'.obj N)) ≃ (𝟙_ D ⟶ N) :=
  letI := convolution F E'
  (Equiv.ofBijective _ (bijective_ofUnit (E'.obj N))).trans
    ((represented F U).fullyFaithfulι.homEquiv.symm.trans
      ((tensorReflected (E' ⋙ overBase F U)).fullyFaithfulι.homEquiv.symm.trans
        (((tensorReflectionAdjunction (E' ⋙ overBase F U)).homEquiv (𝟙_ _) N).symm.trans
          (convolutionUnitIso F E').symm.homFromEquiv)))

namespace HasPush

variable (h : HasPush F d c E') {p : 𝟙_ S ⟶ E} (w : p ≫ d = 1)

/-- **Morphisms from a pushforward** on maps from the unit. -/
theorem coeff_comp (u : 𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map p).obj c) {N : D} (f : h.push ⟶ N) :
    letI := convolution F E'
    h.coeff w u ≫ f = unitEquiv F E' N
      (u ≫ (F.map p).map (h.pushEquiv N f) ≫ (F.comp w).hom.app (E'.obj N)) := by
  let := convolution F E'
  let A := tensorReflectionAdjunction (E' ⋙ overBase F U)
  have e : mapOfUnit h.obj (j := p) w u ≫ A.homEquiv _ N f =
      homMk (homMk (ofUnit (Y := placed F (𝟙 U) (E'.obj N)) (1 : 𝟙_ S ⟶ U) (Category.comp_id _)
        (u ≫ (F.map p).map (h.pushEquiv N f) ≫ (F.comp w).hom.app (E'.obj N)))) := by
    refine ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ ?_)
    refine (congrArg (ofUnit (Y := placed F d c) p w u ≫ ·) (h.ofArrow_pushEquiv f).symm).trans ?_
    exact ofUnit_comp_ofIndex w u (Y := placed F (𝟙 U) (E'.obj N)) (j := d) (Category.comp_id _)
      (h.pushEquiv N f) w (Category.comp_id _)
  have e' := (congrArg ((tensorReflection _).map (mapOfUnit h.obj (j := p) w u) ≫ ·)
    ((A.homEquiv h.obj N).symm_apply_apply f).symm).trans
      ((A.homEquiv_naturality_left_symm _ _).symm.trans (congrArg (A.homEquiv _ N).symm e))
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e')

/-- **Morphisms from a pushforward are given by their values** on maps from the unit if arrows are
given by their values on elements of the fibre. -/
theorem bijective_coeff_comp {ι : Type*} (u : ι → (𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map p).obj c)) {N : D}
    (hu : Function.Bijective
      fun (φ : c ⟶ (F.map d).obj (E'.obj N)) i => u i ≫ (F.map p).map φ) :
    letI := convolution F E'
    Function.Bijective fun (f : h.push ⟶ N) i => h.coeff w (u i) ≫ f := by
  let := convolution F E'
  let e : (𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map p).obj ((F.map d).obj (E'.obj N))) ≃ (𝟙_ D ⟶ N) :=
    ((F.comp w).app (E'.obj N)).homToEquiv.trans (unitEquiv F E' N)
  convert! ((Equiv.refl ι).arrowCongr e).bijective.comp (hu.comp (h.pushEquiv N).bijective) using 1
  funext f i
  exact (h.coeff_comp w (u i) f).trans (congrArg (unitEquiv F E' N) (Category.assoc _ _ _).symm)

end HasPush

end CategoryTheory

end
