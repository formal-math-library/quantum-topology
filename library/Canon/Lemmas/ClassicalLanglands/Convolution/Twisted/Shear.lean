import Canon.ClassicalLanglands.TwistedProduct
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# The twisted product is a product

The map `[g, x] ↦ (g L⁺G, g x L⁺G)` identifies the twisted product `Gr ×̃ Gr` with `Gr × Gr`.  Under
this identification the convolution map is the second projection.
-/

noncomputable section

universe u v w

open CategoryTheory Opposite Limits

namespace CategoryTheory

/-- A binary fan of types whose pairing map is bijective is a limit, and conversely. -/
theorem nonempty_isLimit_binaryFan_type_iff {P X Y : Type w} (f : P ⟶ X) (g : P ⟶ Y) :
    Nonempty (IsLimit (BinaryFan.mk f g)) ↔ Function.Bijective fun p => (f p, g p) := by
  let h : BinaryFan.mk f g ⟶ Types.binaryProductCone X Y :=
    (Types.binaryProductLimit X Y).liftConeMorphism _
  have he : ⇑(ConcreteCategory.hom h.hom) = fun p => (f p, g p) := rfl
  constructor
  · rintro ⟨l⟩
    have : IsIso h := IsLimit.hom_isIso l (Types.binaryProductLimit X Y) h
    exact he ▸ (isIso_iff_bijective h.hom).1
      (show IsIso h.hom from (Cone.forget _).map_isIso h)
  · intro hb
    have : IsIso h.hom := (isIso_iff_bijective _).2 (he ▸ hb)
    have : IsIso h := Cone.cone_iso_of_hom_iso h
    exact ⟨(Types.binaryProductLimit X Y).ofIsoLimit (asIso h).symm⟩

/-- Sheafification turns a pointwise bijective pair of maps of presheaves of types into a pointwise
bijective pair. -/
theorem bijective_sheafifyMap_pair {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J (Type w)] {P Q₁ Q₂ : Cᵒᵖ ⥤ Type w} (f : P ⟶ Q₁) (g : P ⟶ Q₂)
    (h : ∀ X, Function.Bijective fun p => (f.app X p, g.app X p)) (X : Cᵒᵖ) :
    Function.Bijective fun p : ((presheafToSheaf J (Type w)).obj P).obj.obj X =>
      (((presheafToSheaf J (Type w)).map f).hom.app X p,
        ((presheafToSheaf J (Type w)).map g).hom.app X p) := by
  have hP : IsLimit (BinaryFan.mk f g) := evaluationJointlyReflectsLimits _ fun Y =>
    (isLimitMapConeBinaryFanEquiv _ f g).symm
      ((nonempty_isLimit_binaryFan_type_iff (f.app Y) (g.app Y)).2 (h Y)).some
  exact (nonempty_isLimit_binaryFan_type_iff _ _).1
    ⟨mapIsLimitOfPreservesOfIsLimit
      (presheafToSheaf J (Type w) ⋙ sheafToPresheaf J (Type w) ⋙ (evaluation Cᵒᵖ (Type w)).obj X)
      f g hP⟩

end CategoryTheory

namespace AlgebraicGeometry

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- A class of pairs `[g, x]` is the same as the pair of cosets of `g` and of `g x`. -/
theorem bijective_twistedCoset_pair (R : CommAlgCat.{u} k) :
    Function.Bijective fun p : (twistedCosetFunctor k H).obj R =>
      ((twistedCosetFst k H).app R p, (twistedCosetMul k H).app R p) := by
  constructor
  · intro p q hpq
    induction p using Quotient.inductionOn with
    | h a =>
    induction q using Quotient.inductionOn with
    | h b =>
      obtain ⟨g, x⟩ := a
      obtain ⟨g', x'⟩ := b
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hpq
      obtain ⟨a, ha⟩ := QuotientGroup.eq.1 (show AffineGrassmannian.ofLoop k H R g =
        AffineGrassmannian.ofLoop k H R g' from h₁)
      change g • x = g' • x' at h₂
      exact Quotient.sound ⟨a⁻¹,
        show g = g' * _ by rw [map_inv, ha]; group,
        show x' = _ • x by rw [map_inv, ha, mul_inv_rev, inv_inv, mul_smul, h₂, inv_smul_smul]⟩
  · rintro ⟨a, b⟩
    induction a using QuotientGroup.induction_on with
    | H g =>
      change AffineGrassmannian k H R at b
      exact ⟨Quotient.mk _ (g, g⁻¹ • b), Prod.ext rfl (smul_inv_smul g b)⟩

/-- **Shearing.**  The twisted product `Gr ×̃ Gr` is the product `Gr × Gr` by the first projection
and the convolution map. -/
theorem bijective_twistedFst_convolutionMul (R : CommAlgCat.{u} k) :
    Function.Bijective fun p : (twistedSquare k H).obj R =>
      ((twistedFst k H).app R p, (convolutionMul k H).app R p) := by
  refine bijective_sheafifyMap_pair
    (J := affineFppfTopology (CommRingCat.of k))
    (Functor.whiskerLeft (unopUnop _)
      (Functor.whiskerRight (twistedCosetFst k H) uliftFunctor.{u + 1}))
    (Functor.whiskerLeft (unopUnop _)
      (Functor.whiskerRight (twistedCosetMul k H) uliftFunctor.{u + 1}))
    (fun X => ⟨fun p q h => ?_, fun ⟨a, b⟩ => ?_⟩) (op (op R))
  · exact ULift.down_injective ((bijective_twistedCoset_pair X.unop.unop).1
      (Prod.ext (congrArg (fun r => r.1.down) h) (congrArg (fun r => r.2.down) h)))
  · obtain ⟨p, hp⟩ := (bijective_twistedCoset_pair X.unop.unop).2 (a.down, b.down)
    exact ⟨⟨p⟩, Prod.ext (ULift.ext _ _ (congrArg Prod.fst hp :))
      (ULift.ext _ _ (congrArg Prod.snd hp :))⟩

/-- Two points of the twisted product with the same first projection and the same product are
equal. -/
theorem twistedSquare_ext {R : CommAlgCat.{u} k} {p q : (twistedSquare k H).obj R}
    (h₁ : (twistedFst k H).app R p = (twistedFst k H).app R q)
    (h₂ : (convolutionMul k H).app R p = (convolutionMul k H).app R q) : p = q :=
  (bijective_twistedFst_convolutionMul R).1 (Prod.ext h₁ h₂)

variable (k H) in
/-- The twisted product as a product of two copies of the affine Grassmannian, the convolution map
becoming the second projection. -/
def twistedShear : twistedSquare k H ≅
    FunctorToTypes.prod (loopQuotient k H) (loopQuotient k H) :=
  haveI : ∀ R, IsIso ((FunctorToTypes.prod.lift (twistedFst k H) (convolutionMul k H)).app R) :=
    fun R => (isIso_iff_bijective _).2 (bijective_twistedFst_convolutionMul R)
  haveI := NatIso.isIso_of_isIso_app
    (FunctorToTypes.prod.lift (twistedFst k H) (convolutionMul k H))
  asIso (FunctorToTypes.prod.lift (twistedFst k H) (convolutionMul k H))

@[simp]
theorem twistedShear_hom_app {R : CommAlgCat.{u} k} (p : (twistedSquare k H).obj R) :
    (twistedShear k H).hom.app R p =
      ((twistedFst k H).app R p, (convolutionMul k H).app R p) :=
  rfl

end AlgebraicGeometry
