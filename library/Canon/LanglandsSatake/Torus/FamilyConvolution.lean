import Canon.LanglandsSatake.Torus.TriplePoints
import Canon.LanglandsSatake.Torus.TwistedExterior

/-!
# Associativity and units of the convolution of families of stalks

Both bracketings of a triple convolution are compared with the push-forward from the threefold
product, which gives the associativity isomorphism.  Under the bijection of `LT ×^{L⁺T} Gr_T`
with `Gr_T × Gr_T` convolution is the tensor product of graded spaces, and the comparison carries
the associativity and unit isomorphisms of the one to those of the other.

## Main definitions

* `LanglandsSatake.Torus.convolutionIso`: convolution as a tensor product of graded spaces.
* `LanglandsSatake.Torus.convolutionAssociator`: the associativity isomorphism of convolution.
-/

noncomputable section

set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory Limits LanglandsStatement

namespace LanglandsSatake.Torus

open scoped Classical
open GradedObject.Monoidal

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- The summand of a convolution at a point of the twisted product with given projections. -/
def ιConvolution (A B : Stalks k M) (q : TwistedPoints k M) {a b : TorusGrassmannianPoints k M}
    (ha : TwistedPoints.basePoint q = a) (hb : TwistedPoints.fibrePoint q = b)
    (y : TorusGrassmannianPoints k M) (hy : TwistedPoints.convolutionMap q = y) :
    A a ⊗ B b ⟶ convolution A B y :=
  eqToHom (by rw [← ha, ← hb]) ≫
    (twistedExterior A B).ιMapObj TwistedPoints.convolutionMap q y hy

theorem ιConvolution_rfl (A B : Stalks k M) (q : TwistedPoints k M)
    (y : TorusGrassmannianPoints k M) (hy : TwistedPoints.convolutionMap q = y) :
    ιConvolution A B q rfl rfl y hy =
      (twistedExterior A B).ιMapObj TwistedPoints.convolutionMap q y hy := by
  simp [ιConvolution]

/-- The map of convolutions induced by maps of families. -/
def convolutionHom {A A' B B' : Stalks k M} (f : A ⟶ A') (g : B ⟶ B') :
    convolution A B ⟶ convolution A' B' :=
  GradedObject.mapMap (fun q : TwistedPoints k M =>
    (f (TwistedPoints.basePoint q) ⊗ₘ g (TwistedPoints.fibrePoint q) :
      twistedExterior A B q ⟶ twistedExterior A' B' q)) TwistedPoints.convolutionMap

@[reassoc]
theorem ι_convolutionHom {A A' B B' : Stalks k M} (f : A ⟶ A') (g : B ⟶ B') (q : TwistedPoints k M)
    {a b : TorusGrassmannianPoints k M} (ha : TwistedPoints.basePoint q = a)
    (hb : TwistedPoints.fibrePoint q = b) (y : TorusGrassmannianPoints k M)
    (hy : TwistedPoints.convolutionMap q = y) :
    ιConvolution A B q ha hb y hy ≫ convolutionHom f g y =
      (f a ⊗ₘ g b) ≫ ιConvolution A' B' q ha hb y hy := by
  subst ha hb
  rw [ιConvolution_rfl, ιConvolution_rfl]
  exact GradedObject.ι_mapMap _ _ q y hy

/-- The map from a convolution to the tensor product of graded spaces. -/
def convolutionToTensor (A B : Stalks k M) (y : TorusGrassmannianPoints k M) :
    convolution A B y ⟶ GradedObject.Monoidal.tensorObj A B y :=
  GradedObject.descMapObj _ _ fun q hq =>
    ιTensorObj A B (TwistedPoints.basePoint q) (TwistedPoints.fibrePoint q) y
      ((TwistedPoints.convolutionMap_eq q).symm.trans hq)

/-- The map from the tensor product of graded spaces to a convolution. -/
def tensorToConvolution (A B : Stalks k M) (y : TorusGrassmannianPoints k M) :
    GradedObject.Monoidal.tensorObj A B y ⟶ convolution A B y :=
  tensorObjDesc fun a b hab =>
    ιConvolution A B (TwistedPoints.ofPair a b) (TwistedPoints.basePoint_ofPair a b)
      (TwistedPoints.fibrePoint_ofPair a b) y
      ((TwistedPoints.convolutionMap_ofPair a b).trans hab)

@[reassoc]
theorem ι_convolutionToTensor (A B : Stalks k M) (q : TwistedPoints k M)
    {a b : TorusGrassmannianPoints k M} (ha : TwistedPoints.basePoint q = a)
    (hb : TwistedPoints.fibrePoint q = b) (y : TorusGrassmannianPoints k M)
    (hy : TwistedPoints.convolutionMap q = y) :
    ιConvolution A B q ha hb y hy ≫ convolutionToTensor A B y =
      ιTensorObj A B a b y (by rw [← ha, ← hb, ← hy, TwistedPoints.convolutionMap_eq]) := by
  subst ha hb
  rw [ιConvolution_rfl, convolutionToTensor, GradedObject.ι_descMapObj]

/-- The summands indexed by equal points of the twisted product are equal. -/
theorem ιConvolution_congr (A B : Stalks k M) {q q' : TwistedPoints k M} (e : q = q')
    {a b : TorusGrassmannianPoints k M} (ha : TwistedPoints.basePoint q = a)
    (hb : TwistedPoints.fibrePoint q = b) (y : TorusGrassmannianPoints k M)
    (hy : TwistedPoints.convolutionMap q = y) :
    ιConvolution A B q ha hb y hy =
      ιConvolution A B q' (e ▸ ha) (e ▸ hb) y (e ▸ hy) := by
  subst e
  rfl

/-- Under the bijection of the twisted product with `Gr_T × Gr_T` convolution is the tensor
product of graded spaces. -/
def convolutionIso (A B : Stalks k M) : convolution A B ≅ A ⊗ B :=
  GradedObject.isoMk _ _ fun y =>
    { hom := convolutionToTensor A B y
      inv := tensorToConvolution A B y
      hom_inv_id := by
        refine GradedObject.mapObj_ext _ _ _ _ fun q hq => ?_
        rw [← ιConvolution_rfl, ι_convolutionToTensor_assoc]
        refine (ι_tensorObjDesc _ _ _ _).trans ?_
        refine Eq.trans ?_ (Category.comp_id _).symm
        exact ιConvolution_congr A B (TwistedPoints.ext (TwistedPoints.basePoint_ofPair _ _)
          (TwistedPoints.fibrePoint_ofPair _ _)) _ _ y _
      inv_hom_id := by
        refine tensorObj_ext _ _ fun a b hab => ?_
        refine ((ι_tensorObjDesc_assoc _ _ _ _ _).trans ?_).trans (Category.comp_id _).symm
        exact ι_convolutionToTensor A B _ _ _ y _ }

@[reassoc]
theorem ι_convolutionIso_hom (A B : Stalks k M) (q : TwistedPoints k M)
    {a b : TorusGrassmannianPoints k M} (ha : TwistedPoints.basePoint q = a)
    (hb : TwistedPoints.fibrePoint q = b) (y : TorusGrassmannianPoints k M)
    (hy : TwistedPoints.convolutionMap q = y) :
    ιConvolution A B q ha hb y hy ≫ (convolutionIso A B).hom y =
      ιTensorObj A B a b y (by rw [← ha, ← hb, ← hy, TwistedPoints.convolutionMap_eq]) :=
  ι_convolutionToTensor A B q ha hb y hy

/-- The comparison with the tensor product of graded spaces is natural. -/
@[reassoc]
theorem convolutionIso_hom_natural {A A' B B' : Stalks k M} (f : A ⟶ A') (g : B ⟶ B') :
    convolutionHom f g ≫ (convolutionIso A' B').hom = (convolutionIso A B).hom ≫ (f ⊗ₘ g) := by
  funext y
  change convolutionHom f g y ≫ convolutionToTensor A' B' y =
    convolutionToTensor A B y ≫ GradedObject.Monoidal.tensorHom f g y
  refine GradedObject.mapObj_ext _ _ _ _ fun q hq => ?_
  rw [← ιConvolution_rfl, ι_convolutionHom_assoc, ι_convolutionToTensor,
    ι_convolutionToTensor_assoc, GradedObject.Monoidal.ι_tensorHom]

/-- The convolution of two isomorphisms of families. -/
def convolutionMapIso {A A' B B' : Stalks k M} (e : A ≅ A') (e' : B ≅ B') :
    convolution A B ≅ convolution A' B' where
  hom := convolutionHom e.hom e'.hom
  inv := convolutionHom e.inv e'.inv
  hom_inv_id := by
    funext y
    change convolutionHom e.hom e'.hom y ≫ convolutionHom e.inv e'.inv y = 𝟙 _
    refine GradedObject.mapObj_ext _ _ _ _ fun q hq => ?_
    rw [← ιConvolution_rfl, ι_convolutionHom_assoc, ι_convolutionHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      show e.hom _ ≫ e.inv _ = 𝟙 (A _) from congrFun e.hom_inv_id _,
      show e'.hom _ ≫ e'.inv _ = 𝟙 (B _) from congrFun e'.hom_inv_id _, MonoidalCategory.id_tensorHom_id,
      Category.id_comp, Category.comp_id]
  inv_hom_id := by
    funext y
    change convolutionHom e.inv e'.inv y ≫ convolutionHom e.hom e'.hom y = 𝟙 _
    refine GradedObject.mapObj_ext _ _ _ _ fun q hq => ?_
    rw [← ιConvolution_rfl, ι_convolutionHom_assoc, ι_convolutionHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      show e.inv _ ≫ e.hom _ = 𝟙 (A' _) from congrFun e.inv_hom_id _,
      show e'.inv _ ≫ e'.hom _ = 𝟙 (B' _) from congrFun e'.inv_hom_id _, MonoidalCategory.id_tensorHom_id,
      Category.id_comp, Category.comp_id]

/-- Whiskering on the right and the comparison with the tensor product. -/
@[reassoc]
theorem convolutionIso_hom_natural_left {A A' : Stalks k M} (f : A ⟶ A') (B : Stalks k M) :
    convolutionHom f (𝟙 B) ≫ (convolutionIso A' B).hom = (convolutionIso A B).hom ≫ f ▷ B := by
  rw [convolutionIso_hom_natural, tensorHom_id]

/-- Whiskering on the left and the comparison with the tensor product. -/
@[reassoc]
theorem convolutionIso_hom_natural_right (A : Stalks k M) {B B' : Stalks k M} (g : B ⟶ B') :
    convolutionHom (𝟙 A) g ≫ (convolutionIso A B').hom = (convolutionIso A B).hom ≫ A ◁ g := by
  rw [convolutionIso_hom_natural, id_tensorHom]

section Triple

variable (A B C : Stalks k M)

/-- The threefold twisted exterior product. -/
abbrev tripleExterior : GradedObject (TriplePoints k M) (ModuleCat.{u} k) := fun t =>
  (A (TriplePoints.first t) ⊗ B (TriplePoints.second t)) ⊗ C (TriplePoints.third t)

/-- The push-forward of the threefold twisted exterior product along the threefold convolution
map. -/
abbrev tripleConvolution : Stalks k M :=
  (tripleExterior A B C).mapObj TriplePoints.convolutionMap

/-- The comparison of the triple convolution with the bracketing `(A ⋆ B) ⋆ C`, by composition of
push-forwards: along `(g₁, g₂, z) ↦ (g₁ g₂, z)` and then along the convolution map. -/
def tripleToLeft : tripleConvolution A B C ⟶ convolution (convolution A B) C := fun y =>
  (tripleExterior A B C).descMapObj TriplePoints.convolutionMap fun t ht =>
    ιConvolution A B (TriplePoints.leftInner t) (a := TriplePoints.first t)
        (b := TriplePoints.second t) rfl rfl _ rfl ▷ C (TriplePoints.third t) ≫
      ιConvolution (convolution A B) C (TriplePoints.leftOuter t) (b := TriplePoints.third t)
        (TriplePoints.basePoint_leftOuter t) rfl y ht

/-- The comparison of the triple convolution with the bracketing `A ⋆ (B ⋆ C)`, by composition of
push-forwards: along `(g₁, g₂, z) ↦ (g₁, g₂ z)` and then along the convolution map. -/
def tripleToRight : tripleConvolution A B C ⟶ convolution A (convolution B C) := fun y =>
  (tripleExterior A B C).descMapObj TriplePoints.convolutionMap fun t ht =>
    (α_ _ _ _).hom ≫
      A (TriplePoints.first t) ◁ ιConvolution B C (TriplePoints.rightInner t)
        (TriplePoints.basePoint_rightInner t) (TriplePoints.fibrePoint_rightInner t) _ rfl ≫
      ιConvolution A (convolution B C) (TriplePoints.rightOuter t)
        (TriplePoints.basePoint_rightOuter t) (TriplePoints.fibrePoint_rightOuter t) y
        ((TriplePoints.convolutionMap_rightOuter t).trans ht)

/-- The map from the triple convolution to the triple tensor product of graded spaces. -/
def tripleToTensor (y : TorusGrassmannianPoints k M) :
    tripleConvolution A B C y ⟶
      GradedObject.Monoidal.tensorObj (GradedObject.Monoidal.tensorObj A B) C y :=
  GradedObject.descMapObj _ _ fun t ht =>
    ιTensorObj₃' A B C (TriplePoints.first t) (TriplePoints.second t) (TriplePoints.third t) y
      ((TriplePoints.convolutionMap_eq t).symm.trans ht)

/-- The summand of the triple convolution at a point with given coordinates. -/
def ιTripleConvolution (t : TriplePoints k M) {a b c : TorusGrassmannianPoints k M}
    (ha : TriplePoints.first t = a) (hb : TriplePoints.second t = b)
    (hc : TriplePoints.third t = c) (y : TorusGrassmannianPoints k M)
    (hy : TriplePoints.convolutionMap t = y) : (A a ⊗ B b) ⊗ C c ⟶ tripleConvolution A B C y :=
  eqToHom (by rw [← ha, ← hb, ← hc]) ≫
    (tripleExterior A B C).ιMapObj TriplePoints.convolutionMap t y hy

theorem ιTripleConvolution_rfl (t : TriplePoints k M) (y : TorusGrassmannianPoints k M)
    (hy : TriplePoints.convolutionMap t = y) :
    ιTripleConvolution A B C t rfl rfl rfl y hy =
      (tripleExterior A B C).ιMapObj TriplePoints.convolutionMap t y hy := by
  simp [ιTripleConvolution]

@[reassoc]
theorem ι_tripleToTensor (t : TriplePoints k M) {a b c : TorusGrassmannianPoints k M}
    (ha : TriplePoints.first t = a) (hb : TriplePoints.second t = b)
    (hc : TriplePoints.third t = c) (y : TorusGrassmannianPoints k M)
    (hy : TriplePoints.convolutionMap t = y) :
    ιTripleConvolution A B C t ha hb hc y hy ≫ tripleToTensor A B C y =
      ιTensorObj₃' A B C a b c y
        (by rw [← ha, ← hb, ← hc, ← hy, TriplePoints.convolutionMap_eq]) := by
  subst ha hb hc
  rw [ιTripleConvolution_rfl, tripleToTensor, GradedObject.ι_descMapObj]

/-- The summands indexed by equal points of the threefold product are equal. -/
theorem ιTripleConvolution_congr {t t' : TriplePoints k M} (e : t = t')
    {a b c : TorusGrassmannianPoints k M} (ha : TriplePoints.first t = a)
    (hb : TriplePoints.second t = b) (hc : TriplePoints.third t = c)
    (y : TorusGrassmannianPoints k M) (hy : TriplePoints.convolutionMap t = y) :
    ιTripleConvolution A B C t ha hb hc y hy =
      ιTripleConvolution A B C t' (e ▸ ha) (e ▸ hb) (e ▸ hc) y (e ▸ hy) := by
  subst e
  rfl

/-- The map from the triple tensor product of graded spaces to the triple convolution. -/
def tensorToTriple (y : TorusGrassmannianPoints k M) :
    GradedObject.Monoidal.tensorObj (GradedObject.Monoidal.tensorObj A B) C y ⟶
      tripleConvolution A B C y :=
  GradedObject.mapBifunctor₁₂BifunctorDesc (F₁₂ := curriedTensor (ModuleCat.{u} k))
    (G := curriedTensor (ModuleCat.{u} k)) (ρ₁₂ := ρ₁₂) (X₁ := A) (X₂ := B) (X₃ := C)
    fun a b c (h : a + b + c = y) =>
      ιTripleConvolution A B C (TriplePoints.ofTriple a b c)
        (TriplePoints.coordinates_ofTriple a b c).1 (TriplePoints.coordinates_ofTriple a b c).2.1
        (TriplePoints.coordinates_ofTriple a b c).2.2 y (by
          obtain ⟨h₁, h₂, h₃⟩ := TriplePoints.coordinates_ofTriple a b c
          rw [TriplePoints.convolutionMap_eq, h₁, h₂, h₃]
          exact h)

@[reassoc]
theorem ι_tensorToTriple (a b c y : TorusGrassmannianPoints k M) (h : a + b + c = y) :
    ιTensorObj₃' A B C a b c y h ≫ tensorToTriple A B C y =
      ιTripleConvolution A B C (TriplePoints.ofTriple a b c)
        (TriplePoints.coordinates_ofTriple a b c).1 (TriplePoints.coordinates_ofTriple a b c).2.1
        (TriplePoints.coordinates_ofTriple a b c).2.2 y (by
          obtain ⟨h₁, h₂, h₃⟩ := TriplePoints.coordinates_ofTriple a b c
          rw [TriplePoints.convolutionMap_eq, h₁, h₂, h₃]
          exact h) :=
  GradedObject.ι_mapBifunctor₁₂BifunctorDesc (F₁₂ := curriedTensor (ModuleCat.{u} k))
    (G := curriedTensor (ModuleCat.{u} k)) (ρ₁₂ := ρ₁₂) (X₁ := A) (X₂ := B) (X₃ := C) _ a b c h

/-- Under the bijection of the threefold product with `Gr_T × Gr_T × Gr_T` the triple convolution
is the triple tensor product of graded spaces. -/
def tripleConvolutionIso : tripleConvolution A B C ≅ (A ⊗ B) ⊗ C :=
  GradedObject.isoMk _ _ fun y =>
    { hom := tripleToTensor A B C y
      inv := tensorToTriple A B C y
      hom_inv_id := by
        refine GradedObject.mapObj_ext _ _ _ _ fun t ht => ?_
        rw [← ιTripleConvolution_rfl, ι_tripleToTensor_assoc, ι_tensorToTriple]
        refine Eq.trans ?_ (Category.comp_id _).symm
        exact ιTripleConvolution_congr A B C (TriplePoints.ofTriple_coordinates t) _ _ _ y _
      inv_hom_id := by
        refine tensorObj₃'_ext _ _ fun a b c h => ?_
        refine ((ι_tensorToTriple_assoc A B C a b c y h _).trans ?_).trans
          (Category.comp_id _).symm
        exact ι_tripleToTensor A B C _ _ _ _ y _ }

/-- The comparison with `(A ⋆ B) ⋆ C` is that of the tensor products. -/
theorem tripleToLeft_comp :
    tripleToLeft A B C ≫ (convolutionIso (convolution A B) C).hom ≫
        (convolutionIso A B).hom ▷ C =
      (tripleConvolutionIso A B C).hom := by
  funext y
  change tripleToLeft A B C y ≫ convolutionToTensor (convolution A B) C y ≫
    GradedObject.Monoidal.tensorHom
      (X₂ := GradedObject.Monoidal.tensorObj A B) (convolutionToTensor A B) (𝟙 C) y =
        tripleToTensor A B C y
  refine GradedObject.mapObj_ext _ _ _ _ fun t ht => ?_
  conv_rhs => rw [← ιTripleConvolution_rfl, ι_tripleToTensor]
  rw [tripleToLeft, GradedObject.ι_descMapObj_assoc, Category.assoc,
    ι_convolutionToTensor_assoc, GradedObject.Monoidal.ι_tensorHom,
    GradedObject.categoryOfGradedObjects_id, tensorHom_id,
    ← MonoidalCategory.comp_whiskerRight_assoc, ι_convolutionToTensor]
  exact (ιTensorObj₃'_eq A B C _ _ _ y _ _ _).symm

/-- The comparison with `A ⋆ (B ⋆ C)` is that of the tensor products, followed by their
associativity isomorphism. -/
theorem tripleToRight_comp :
    tripleToRight A B C ≫ (convolutionIso A (convolution B C)).hom ≫
        A ◁ (convolutionIso B C).hom =
      (tripleConvolutionIso A B C).hom ≫ (α_ A B C).hom := by
  funext y
  change tripleToRight A B C y ≫ convolutionToTensor A (convolution B C) y ≫
    GradedObject.Monoidal.tensorHom
      (Y₂ := GradedObject.Monoidal.tensorObj B C) (𝟙 A) (convolutionToTensor B C) y =
      tripleToTensor A B C y ≫ (GradedObject.Monoidal.associator A B C).hom y
  refine GradedObject.mapObj_ext _ _ _ _ fun t ht => ?_
  conv_rhs => rw [← ιTripleConvolution_rfl, ι_tripleToTensor_assoc]
  rw [ιTensorObj₃'_associator_hom, tripleToRight, GradedObject.ι_descMapObj_assoc,
    Category.assoc, Category.assoc, ι_convolutionToTensor_assoc,
    GradedObject.Monoidal.ι_tensorHom, GradedObject.categoryOfGradedObjects_id, id_tensorHom,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ι_convolutionToTensor]
  refine congrArg ((α_ _ _ _).hom ≫ ·) ?_
  exact (ιTensorObj₃_eq A B C _ _ _ y _ _ _).symm

instance : IsIso (tripleToLeft A B C) := by
  have h := tripleToLeft_comp A B C
  rw [← IsIso.eq_comp_inv] at h
  rw [h]
  infer_instance

instance : IsIso (tripleToRight A B C) := by
  have h := tripleToRight_comp A B C
  rw [← IsIso.eq_comp_inv] at h
  rw [h]
  infer_instance

/-- The associativity isomorphism of convolution: both bracketings are the push-forward of the
threefold twisted exterior product.

See more: zhu-intro-affine-grassmannians p.60 -/
def convolutionAssociator :
    convolution (convolution A B) C ≅ convolution A (convolution B C) :=
  (asIso (tripleToLeft A B C)).symm ≪≫ asIso (tripleToRight A B C)

/-- The associativity isomorphism of convolution is that of the graded tensor product. -/
theorem convolutionAssociator_comp :
    (convolutionAssociator A B C).hom ≫ (convolutionIso A (convolution B C)).hom ≫
        A ◁ (convolutionIso B C).hom =
      (convolutionIso (convolution A B) C).hom ≫ (convolutionIso A B).hom ▷ C ≫
        (α_ A B C).hom := by
  refine (Category.assoc _ _ _).trans ((IsIso.inv_comp_eq _).2 ?_)
  refine (tripleToRight_comp A B C).trans ?_
  rw [← tripleToLeft_comp A B C]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

end Triple

/-- The left unit isomorphism: convolving with the delta family at the base point. -/
def convolutionLeftUnitor (A : Stalks k M) :
    convolution (𝟙_ (Stalks k M)) A ≅ A :=
  convolutionIso _ A ≪≫ λ_ A

/-- The right unit isomorphism: convolving with the delta family at the base point. -/
def convolutionRightUnitor (A : Stalks k M) :
    convolution A (𝟙_ (Stalks k M)) ≅ A :=
  convolutionIso A _ ≪≫ ρ_ A

/-- A map of convolutions, read on the tensor products through identifications of the source and
target with convolutions. -/
theorem convolutionHom_conj {A A' B B' L L' : Stalks k M} (f : A ⟶ A') (g : B ⟶ B')
    (e : L ≅ convolution A B) (e' : L' ≅ convolution A' B') :
    e.hom ≫ convolutionHom f g ≫ e'.inv =
      (e ≪≫ convolutionIso A B).symm.inv ≫ (f ⊗ₘ g) ≫ (e' ≪≫ convolutionIso A' B').symm.hom := by
  simp only [Iso.symm_inv, Iso.symm_hom, Iso.trans_hom, Iso.trans_inv, Category.assoc]
  rw [← convolutionIso_hom_natural_assoc, Iso.hom_inv_id_assoc]

/-- The associativity isomorphism read on the tensor products through identifications of the
convolutions that occur. -/
theorem convolutionAssociator_conj {A B C P Q L R : Stalks k M} (eP : P ≅ convolution A B)
    (eQ : Q ≅ convolution B C) (eL : L ≅ convolution P C) (eR : R ≅ convolution A Q) :
    (eL ≪≫ convolutionMapIso eP (Iso.refl C) ≪≫ convolutionAssociator A B C ≪≫
        convolutionMapIso (Iso.refl A) eQ.symm ≪≫ eR.symm).hom =
      (((eL ≪≫ convolutionIso P C).symm.symm ≪≫
          ((eP ≪≫ convolutionIso A B).symm.symm ⊗ᵢ Iso.refl C)) ≪≫ α_ A B C ≪≫
        ((Iso.refl A ⊗ᵢ (eQ ≪≫ convolutionIso B C).symm) ≪≫
          (eR ≪≫ convolutionIso A Q).symm)).hom := by
  have key : convolutionHom eP.hom (𝟙 C) ≫ (convolutionAssociator A B C).hom ≫
      convolutionHom (𝟙 A) eQ.inv =
      (convolutionIso P C).hom ≫ eP.hom ▷ C ≫ (convolutionIso A B).hom ▷ C ≫ (α_ A B C).hom ≫
        A ◁ (convolutionIso B C).inv ≫ A ◁ eQ.inv ≫ (convolutionIso A Q).inv := by
    rw [← cancel_mono (convolutionIso A Q).hom]
    simp only [Category.assoc, convolutionIso_hom_natural_right, Iso.inv_hom_id, Category.comp_id]
    rw [← convolutionIso_hom_natural_left_assoc, ← reassoc_of% (convolutionAssociator_comp A B C),
      whiskerLeft_hom_inv_assoc]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.symm_symm_eq, Iso.trans_inv, MonoidalCategory.tensorIso_hom,
    Iso.refl_hom, Iso.refl_inv, tensorHom_id, id_tensorHom, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, convolutionMapIso]
  rw [← reassoc_of% key]

/-- The left unit isomorphism read on the tensor product. -/
theorem convolutionLeftUnitor_conj {A U L : Stalks k M} (eU : U ≅ 𝟙_ (Stalks k M))
    (eL : L ≅ convolution U A) :
    (eL ≪≫ convolutionMapIso eU (Iso.refl A) ≪≫ convolutionLeftUnitor A).hom =
      (((eL ≪≫ convolutionIso U A).symm.symm ≪≫ (eU.symm.symm ⊗ᵢ Iso.refl A)) ≪≫ λ_ A).hom := by
  simp only [Iso.trans_hom, Iso.symm_symm_eq, MonoidalCategory.tensorIso_hom, Iso.refl_hom, tensorHom_id,
    Category.assoc, convolutionMapIso, convolutionLeftUnitor,
    convolutionIso_hom_natural_left_assoc]

/-- The right unit isomorphism read on the tensor product. -/
theorem convolutionRightUnitor_conj {A U L : Stalks k M} (eU : U ≅ 𝟙_ (Stalks k M))
    (eL : L ≅ convolution A U) :
    (eL ≪≫ convolutionMapIso (Iso.refl A) eU ≪≫ convolutionRightUnitor A).hom =
      (((eL ≪≫ convolutionIso A U).symm.symm ≪≫ (Iso.refl A ⊗ᵢ eU.symm.symm)) ≪≫ ρ_ A).hom := by
  simp only [Iso.trans_hom, Iso.symm_symm_eq, MonoidalCategory.tensorIso_hom, Iso.refl_hom, id_tensorHom,
    Category.assoc, convolutionMapIso, convolutionRightUnitor,
    convolutionIso_hom_natural_right_assoc]

end LanglandsSatake.Torus

end
