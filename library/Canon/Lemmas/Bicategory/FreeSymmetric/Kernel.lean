/-
The kernel of a model of a symmetric monoidal presentation: the classes of paragraphs with the
same value form a bicategory.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.Admissible
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval
import Canon.Lemmas.Bicategory.FreeSymmetric.TensorComponents

/-!
# The kernel of a model

A model `φ` of a symmetric monoidal presentation `P` in a symmetric monoidal bicategory `N`
gives a relation on the paragraphs of `P`: two parallel paragraphs are related when they have
the same value. This relation is a congruence, and the classes of paragraphs form a bicategory
(the first layer of laws), because the value of a class is well defined and injective and each
law holds among the values.

* `SymmetricMonoidalPresentation.Model.ker`: the relation.
* `SymmetricMonoidalPresentation.Model.val`: the value of a class, with the rules for computing
  the value of each operation of the bicategory of classes.
* `SymmetricMonoidalPresentation.Model.laws₁_ker`: the first layer of laws.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section

variable {B : Type*} [Bicategory B] {C : Type*} [Bicategory C] {F G : B ⥤ᵖ C}

/-- The components of a strong transformation satisfy the laws of a strong transformation. -/
theorem strongTransLaws (θ : F ⟶ G) : StrongTransLaws θ.app (fun _ _ f => θ.naturality f) :=
  ⟨fun _ _ _ _ η => θ.naturality_naturality η, θ.naturality_id,
    fun _ _ _ f g => θ.naturality_comp f g⟩

/-- The components of an adjoint equivalence of pseudofunctors satisfy its laws. -/
theorem Equivalence.adjointEquivalenceLaws (e : F ≌ G) :
    AdjointEquivalenceLaws e.hom.app (fun _ _ f => e.hom.naturality f) e.inv.app
      (fun _ _ f => e.inv.naturality f) e.unitAppIso e.counitAppIso :=
  ⟨strongTransLaws e.hom, strongTransLaws e.inv, fun _ _ f => e.unit.hom.as.naturality f,
    fun _ _ f => e.counit.hom.as.naturality f,
    fun a => Iso.ext (e.appAdjunction a).left_triangle⟩

end

namespace SymmetricMonoidalPresentation

namespace Model

open SymmetricMonoidalComputad

attribute [local implicit_reducible] Cells

variable {P : SymmetricMonoidalPresentation.{u}} {N : SymMonBicat.{w, v, u₁}} (φ : P.Model N)

/-- The kernel of a model: two parallel paragraphs are related when they have the same value. -/
def ker : ParRel P.toSymmetricMonoidalComputad :=
  fun _ _ _ _ p q => φ.paragraph p = φ.paragraph q

/-- The kernel of a model is a congruence. -/
theorem isCongruence_ker : IsCongruence φ.ker :=
  ⟨fun _ _ _ _ => ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩,
    fun _ _ _ _ _ _ _ _ _ hp hq => by
      simp only [ker, Model.paragraph, SymMonBicat.evalParagraph_append]
      exact congrArg₂ (fun x y => x ≫ y) hq hp,
    fun _ _ _ _ _ _ g' _ _ _ _ hp hq =>
      congrArg₂ (fun x y => y ▷ φ.sentence _ ≫ φ.sentence g' ◁ x) hp hq,
    fun _ _ _ _ _ _ _ _ _ _ _ _ hp hq =>
      congrArg₂ (fun x y => tensorMap₂ N.monoidal.tensor x y) hp hq⟩

/-- The generating relations of the presentation hold in the kernel of a model. -/
theorem ker_of_rel {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    {p q : Paragraph P.gen₂ f g} (h : P.rel p q) : φ.ker p q :=
  φ.rel_eq p q h

section Raw

variable {a b c a' b' : FreeMonoidalCategory P.gen₀}

/-- The value of a class of paragraphs under the kernel of the model: the common value of its
paragraphs. -/
def kerVal {f g : BinarySentence P.gen₁ a b} (η : Hom₂ φ.ker f g) :
    φ.sentence f ⟶ φ.sentence g :=
  Quot.lift φ.paragraph (fun _ _ h => h) η

/-- Two classes with the same value are equal. -/
theorem kerVal_injective {f g : BinarySentence P.gen₁ a b} :
    Function.Injective (φ.kerVal (f := f) (g := g)) := by
  rintro ⟨p⟩ ⟨q⟩ h
  exact Quot.sound h

/-- The value of the class of a paragraph. -/
theorem kerVal_mk {f g : BinarySentence P.gen₁ a b} (p : Paragraph P.gen₂ f g) :
    φ.kerVal (Quot.mk _ p) = φ.paragraph p :=
  rfl

/-- The value of the class of a symbol of Table 2.5. -/
theorem kerVal_sym {f g : BinarySentence P.gen₁ a b} (x : BinaryWord₂.Symbol P.gen₁ f g) :
    φ.kerVal (Hom₂.sym φ.ker x) = (N.evalSymbol₂ φ.obj φ.hom x).hom :=
  rfl

/-- The value of the class of the formal inverse of a symbol of Table 2.5. -/
theorem kerVal_symInv {f g : BinarySentence P.gen₁ a b} (x : BinaryWord₂.Symbol P.gen₁ f g) :
    φ.kerVal (Hom₂.symInv φ.ker x) = (N.evalSymbol₂ φ.obj φ.hom x).inv :=
  rfl

/-- The value of a vertical composite of classes. -/
theorem kerVal_vcomp (hc : IsCongruence φ.ker) {f g h : BinarySentence P.gen₁ a b}
    (η : Hom₂ φ.ker f g) (θ : Hom₂ φ.ker g h) :
    φ.kerVal (Hom₂.vcomp hc η θ) = φ.kerVal η ≫ φ.kerVal θ := by
  induction η using Quot.ind
  induction θ using Quot.ind
  exact SymMonBicat.evalParagraph_append N φ.obj φ.hom φ.hom₂ _ _

/-- The value of a horizontal composite of classes. -/
theorem kerVal_hcomp (hc : IsCongruence φ.ker) {f g : BinarySentence P.gen₁ b c}
    {f' g' : BinarySentence P.gen₁ a b} (η : Hom₂ φ.ker f g) (η' : Hom₂ φ.ker f' g') :
    φ.kerVal (Hom₂.hcomp hc η η') = φ.kerVal η' ▷ φ.sentence f ≫ φ.sentence g' ◁ φ.kerVal η := by
  induction η using Quot.ind
  induction η' using Quot.ind
  rfl

/-- The value of a tensor product of classes. -/
theorem kerVal_tensor (hc : IsCongruence φ.ker) {f g : BinarySentence P.gen₁ a b}
    {f' g' : BinarySentence P.gen₁ a' b'} (η : Hom₂ φ.ker f g) (η' : Hom₂ φ.ker f' g') :
    φ.kerVal (Hom₂.tensor hc η η') = tensorMap₂ N.monoidal.tensor (φ.kerVal η) (φ.kerVal η') := by
  induction η using Quot.ind
  induction η' using Quot.ind
  rfl

end Raw

section Cells

variable (hc : IsCongruence φ.ker) {a b c : Cells φ.ker hc}

private theorem kerVal_id_cells (f : a ⟶ b) : φ.kerVal (𝟙 f) = 𝟙 (φ.sentence f) :=
  rfl

private theorem kerVal_comp_cells {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    φ.kerVal (η ≫ θ) = φ.kerVal η ≫ φ.kerVal θ :=
  φ.kerVal_vcomp hc η θ

private theorem kerVal_whiskerLeft_cells (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    φ.kerVal (Cells.whiskerLeft hc f η) = φ.sentence f ◁ φ.kerVal η :=
  (φ.kerVal_hcomp hc η (𝟙 f)).trans
    ((congrArg (fun x => x ≫ φ.sentence f ◁ φ.kerVal η) (id_whiskerRight _ _)).trans
      (Category.id_comp _))

private theorem kerVal_whiskerRight_cells {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    φ.kerVal (Cells.whiskerRight hc η h) = φ.kerVal η ▷ φ.sentence h :=
  (φ.kerVal_hcomp hc (𝟙 h) η).trans
    ((congrArg (fun x => φ.kerVal η ▷ φ.sentence h ≫ x) (whiskerLeft_id _ _)).trans
      (Category.comp_id _))

private theorem kerVal_sym_cells {f g : a ⟶ b} (x : BinaryWord₂.Symbol P.gen₁ f g) :
    φ.kerVal (Hom₂.sym φ.ker x) = (N.evalSymbol₂ φ.obj φ.hom x).hom :=
  rfl

private theorem kerVal_symInv_cells {f g : a ⟶ b} (x : BinaryWord₂.Symbol P.gen₁ f g) :
    φ.kerVal (Hom₂.symInv φ.ker x) = (N.evalSymbol₂ φ.obj φ.hom x).inv :=
  rfl

private theorem kerVal_hcomp_cells {f g : b ⟶ c} {f' g' : a ⟶ b} (η : f ⟶ g) (η' : f' ⟶ g') :
    φ.kerVal (Hom₂.hcomp hc η η') = φ.kerVal η' ▷ φ.sentence f ≫ φ.sentence g' ◁ φ.kerVal η :=
  φ.kerVal_hcomp hc η η'

/-- The classes of paragraphs under the kernel of a model satisfy the first layer of laws: they
form a bicategory. -/
theorem laws₁_ker : Laws₁ φ.ker := by
  have hc := φ.isCongruence_ker
  refine ⟨hc, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals intros
  all_goals first | refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ | refine ⟨?_, ?_⟩ | skip
  all_goals apply φ.kerVal_injective
  all_goals simp only [kerVal_comp_cells, kerVal_id_cells, kerVal_whiskerLeft_cells,
    kerVal_whiskerRight_cells, kerVal_sym_cells, kerVal_symInv_cells, kerVal_hcomp_cells]
  all_goals first
    | exact Category.id_comp _ | exact Category.comp_id _ | exact Category.assoc _ _ _
    | exact Iso.hom_inv_id _ | exact Iso.inv_hom_id _
    | exact Bicategory.whiskerLeft_id _ _ | exact Bicategory.id_whiskerRight _ _
    | exact Bicategory.whiskerLeft_comp _ _ _ | exact Bicategory.comp_whiskerRight _ _ _
    | exact Bicategory.id_whiskerLeft _ | exact Bicategory.whiskerRight_id _
    | exact Bicategory.comp_whiskerLeft _ _ _ | exact Bicategory.whiskerRight_comp _ _ _
    | exact Bicategory.whisker_assoc _ _ _ | exact Bicategory.whisker_exchange _ _
    | exact Bicategory.pentagon _ _ _ _ | exact Bicategory.triangle _ _ | rfl

end Cells

section Carrier

attribute [local implicit_reducible] Carrier

variable {φ} {h₁ : Laws₁ φ.ker} {a b c d a' b' c' : Carrier φ.ker h₁}

/-- The value of an identity 1-cell of the bicategory of classes is an identity. -/
@[simp]
theorem sentence_id (a : Carrier φ.ker h₁) : φ.sentence (𝟙 a) = 𝟙 (φ.word a) :=
  rfl

/-- The value of a composite of 1-cells of the bicategory of classes is the composite of the
values. -/
@[simp]
theorem sentence_comp (f : a ⟶ b) (g : b ⟶ c) :
    φ.sentence (f ≫ g) = φ.sentence f ≫ φ.sentence g :=
  rfl

/-- The value of an identity 2-cell is an identity. -/
@[simp]
theorem kerVal_id (f : a ⟶ b) : φ.kerVal (𝟙 f) = 𝟙 (φ.sentence f) :=
  rfl

/-- The value of a vertical composite is the composite of the values. -/
@[simp]
theorem kerVal_comp {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    φ.kerVal (η ≫ θ) = φ.kerVal η ≫ φ.kerVal θ :=
  φ.kerVal_vcomp h₁.fst η θ

/-- The value of a left whiskering is the left whiskering of the values. -/
@[simp]
theorem kerVal_whiskerLeft (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    φ.kerVal (f ◁ η) = φ.sentence f ◁ φ.kerVal η :=
  φ.kerVal_whiskerLeft_cells h₁.fst f η

/-- The value of a right whiskering is the right whiskering of the values. -/
@[simp]
theorem kerVal_whiskerRight {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    φ.kerVal (η ▷ h) = φ.kerVal η ▷ φ.sentence h :=
  φ.kerVal_whiskerRight_cells h₁.fst η h

/-- The value of an invertible 2-cell of the bicategory of classes, as an invertible 2-cell. -/
def kerValIso (φ : P.Model N) {h₁ : Laws₁ φ.ker} {a b : Carrier φ.ker h₁} {f g : a ⟶ b}
    (e : f ≅ g) : φ.sentence f ≅ φ.sentence g where
  hom := φ.kerVal e.hom
  inv := φ.kerVal e.inv
  hom_inv_id := by rw [← kerVal_comp, e.hom_inv_id, kerVal_id]
  inv_hom_id := by rw [← kerVal_comp, e.inv_hom_id, kerVal_id]

/-- The value of the forward 2-cell of an isomorphism, through `kerValIso`. -/
@[simp]
theorem kerVal_hom {f g : a ⟶ b} (e : f ≅ g) : φ.kerVal e.hom = (φ.kerValIso e).hom :=
  rfl

/-- The value of the backward 2-cell of an isomorphism, through `kerValIso`. -/
@[simp]
theorem kerVal_inv {f g : a ⟶ b} (e : f ≅ g) : φ.kerVal e.inv = (φ.kerValIso e).inv :=
  rfl

/-- Two invertible 2-cells of the bicategory of classes with the same value are equal. -/
theorem kerValIso_injective {f g : a ⟶ b} :
    Function.Injective (φ.kerValIso (f := f) (g := g)) :=
  fun _ _ h => Iso.ext (φ.kerVal_injective (congrArg Iso.hom h))

/-- The value of a composite of isomorphisms. -/
@[simp]
theorem kerValIso_trans {f g h : a ⟶ b} (e : f ≅ g) (e' : g ≅ h) :
    φ.kerValIso (e ≪≫ e') = φ.kerValIso e ≪≫ φ.kerValIso e' :=
  Iso.ext (kerVal_comp e.hom e'.hom)

/-- The value of an inverse isomorphism. -/
@[simp]
theorem kerValIso_symm {f g : a ⟶ b} (e : f ≅ g) : φ.kerValIso e.symm = (φ.kerValIso e).symm :=
  rfl

/-- The value of an identity isomorphism. -/
@[simp]
theorem kerValIso_refl (f : a ⟶ b) : φ.kerValIso (Iso.refl f) = Iso.refl (φ.sentence f) :=
  rfl

/-- The value of a left whiskered isomorphism. -/
@[simp]
theorem kerValIso_whiskerLeftIso (f : a ⟶ b) {g h : b ⟶ c} (e : g ≅ h) :
    φ.kerValIso (whiskerLeftIso f e) = whiskerLeftIso (φ.sentence f) (φ.kerValIso e) :=
  Iso.ext (kerVal_whiskerLeft f e.hom)

/-- The value of a right whiskered isomorphism. -/
@[simp]
theorem kerValIso_whiskerRightIso {f g : a ⟶ b} (e : f ≅ g) (h : b ⟶ c) :
    φ.kerValIso (whiskerRightIso e h) = whiskerRightIso (φ.kerValIso e) (φ.sentence h) :=
  Iso.ext (kerVal_whiskerRight e.hom h)

/-- The value of the associator is the associator of the values. -/
@[simp]
theorem kerValIso_associator (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    φ.kerValIso (α_ f g h) = α_ (φ.sentence f) (φ.sentence g) (φ.sentence h) :=
  Iso.ext rfl

/-- The value of the left unitor is the left unitor of the value. -/
@[simp]
theorem kerValIso_leftUnitor (f : a ⟶ b) : φ.kerValIso (λ_ f) = λ_ (φ.sentence f) :=
  Iso.ext rfl

/-- The value of the right unitor is the right unitor of the value. -/
@[simp]
theorem kerValIso_rightUnitor (f : a ⟶ b) : φ.kerValIso (ρ_ f) = ρ_ (φ.sentence f) :=
  Iso.ext rfl

/-- The value of the invertible 2-cell named by a symbol of Table 2.5 is the structure 2-cell
of `N` that the symbol is read as. -/
@[simp]
theorem kerValIso_symIso {f g : a ⟶ b} (x : BinaryWord₂.Symbol P.gen₁ f g) :
    φ.kerValIso (symIso h₁ x) = N.evalSymbol₂ φ.obj φ.hom x :=
  rfl

/-- The value of a pasting of two naturality squares is the pasting of the values. -/
@[simp]
theorem kerValIso_pasteNat {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'}
    {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} (n₁ : u ≫ x₁' ≅ x₁ ≫ v) (n₂ : v ≫ x₂' ≅ x₂ ≫ w) :
    φ.kerValIso (pasteNat n₁ n₂) = pasteNat (φ.kerValIso n₁) (φ.kerValIso n₂) := by
  simp only [pasteNat, kerValIso_trans, kerValIso_symm, kerValIso_whiskerLeftIso,
    kerValIso_whiskerRightIso, kerValIso_associator, sentence_comp]

/-- The value of the naturality square of an identity transformation. -/
@[simp]
theorem kerValIso_idNat (f : a ⟶ b) : φ.kerValIso (idNat f) = idNat (φ.sentence f) := by
  simp only [idNat, kerValIso_trans, kerValIso_symm, kerValIso_leftUnitor,
    kerValIso_rightUnitor, sentence_comp, sentence_id]

/-- The value of the mate of a naturality square is the mate of the values. -/
@[simp]
theorem kerValIso_mateNatIso {u : a ⟶ a'} {u' : a' ⟶ a} {v : b ⟶ b'} {v' : b' ⟶ b} {p : a ⟶ b}
    {q : a' ⟶ b'} (ε : u' ≫ u ≅ 𝟙 a') (η' : 𝟙 b ≅ v ≫ v') (n : p ≫ v ≅ u ≫ q) :
    φ.kerValIso (mateNatIso ε η' n) =
      mateNatIso (φ.kerValIso ε) (φ.kerValIso η') (φ.kerValIso n) := by
  simp only [mateNatIso, kerValIso_trans, kerValIso_symm, kerValIso_whiskerLeftIso,
    kerValIso_whiskerRightIso, kerValIso_associator, kerValIso_leftUnitor,
    kerValIso_rightUnitor, sentence_comp, sentence_id]

/-- The value of the mate of a family of naturality cells along units and counits. -/
@[simp]
theorem kerValIso_mateNat {D : Type*} [Bicategory D] {F K : D ⥤ᵖ Carrier φ.ker h₁}
    {app : ∀ X : D, F.obj X ⟶ K.obj X} {app' : ∀ X : D, K.obj X ⟶ F.obj X}
    (nat : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), F.map f ≫ app Y ≅ app X ≫ K.map f)
    (u : ∀ X : D, 𝟙 (F.obj X) ≅ app X ≫ app' X) (c : ∀ X : D, app' X ≫ app X ≅ 𝟙 (K.obj X))
    ⦃X Y : D⦄ (f : X ⟶ Y) :
    φ.kerValIso (mateNat nat u c f) =
      mateNatIso (φ.kerValIso (c X)) (φ.kerValIso (u Y)) (φ.kerValIso (nat f)) :=
  kerValIso_mateNatIso (c X) (u Y) (nat f)

/-- The value of the zigzag of a unit and a counit is the zigzag of the values. -/
@[simp]
theorem kerValIso_leftZigzagIso {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b) :
    φ.kerValIso (leftZigzagIso η ε) = leftZigzagIso (φ.kerValIso η) (φ.kerValIso ε) := by
  simp only [leftZigzagIso, bicategoricalIsoComp, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, kerValIso_trans,
    kerValIso_refl, kerValIso_whiskerLeftIso, kerValIso_whiskerRightIso, kerValIso_associator,
    sentence_comp, sentence_id]

/-- The value of the 2-isomorphism `x ≅ y` given by a left inverse `m` and a unit `e`. -/
@[simp]
theorem kerValIso_isoOfLeftInverse {r : a ⟶ b} {x y : b ⟶ a} (m : r ≫ x ≅ 𝟙 a)
    (e : 𝟙 b ≅ y ≫ r) :
    φ.kerValIso (isoOfLeftInverse m e) = isoOfLeftInverse (φ.kerValIso m) (φ.kerValIso e) := by
  simp only [isoOfLeftInverse, kerValIso_trans, kerValIso_symm, kerValIso_whiskerLeftIso,
    kerValIso_whiskerRightIso, kerValIso_associator, kerValIso_leftUnitor,
    kerValIso_rightUnitor, sentence_comp, sentence_id]

/-- The value of the 2-isomorphism `x ≅ y` given by a right inverse `m` and a unit `e`. -/
@[simp]
theorem kerValIso_isoOfRightInverse {r : b ⟶ a} {x y : a ⟶ b} (m : x ≫ r ≅ 𝟙 a)
    (e : 𝟙 b ≅ r ≫ y) :
    φ.kerValIso (isoOfRightInverse m e) = isoOfRightInverse (φ.kerValIso m) (φ.kerValIso e) := by
  simp only [isoOfRightInverse, kerValIso_trans, kerValIso_symm, kerValIso_whiskerLeftIso,
    kerValIso_whiskerRightIso, kerValIso_associator, kerValIso_leftUnitor,
    kerValIso_rightUnitor, sentence_comp, sentence_id]

/-- The value of a composite `η ⊗≫ θ` through a structural isomorphism. -/
theorem kerVal_bicategoricalComp {f g h i : a ⟶ b} [BicategoricalCoherence g h] (η : f ⟶ g)
    (θ : h ⟶ i) :
    φ.kerVal (η ⊗≫ θ) = φ.kerVal η ≫ (φ.kerValIso (⊗𝟙 : g ≅ h)).hom ≫ φ.kerVal θ := by
  simp only [bicategoricalComp, kerVal_comp, kerVal_hom]

end Carrier

section Tensor

attribute [local implicit_reducible] Carrier

variable {φ} {h₁ : Laws₁ φ.ker}

/-- The value of a tensor product of 2-cells of the bicategory of classes is the tensor product
of the values. -/
theorem kerVal_tensorStruct_map₂ {X Y : Carrier φ.ker h₁ × Carrier φ.ker h₁} {f g : X ⟶ Y}
    (η : f ⟶ g) :
    φ.kerVal ((tensorStruct h₁).map₂ η) =
      tensorMap₂ N.monoidal.tensor (φ.kerVal η.1) (φ.kerVal η.2) :=
  φ.kerVal_tensor h₁.fst η.1 η.2

/-- The value of the comparison cell of the tensor product of two composites. -/
theorem kerValIso_tensorMapComp {X Y Z : Carrier φ.ker h₁ × Carrier φ.ker h₁} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    φ.kerValIso (tensorMapComp h₁ f g) =
      (tensorator N.monoidal.tensor (φ.sentence f.1) (φ.sentence g.1) (φ.sentence f.2)
        (φ.sentence g.2)).symm :=
  rfl

/-- The value of the comparison cell of the tensor product of two identities. -/
theorem kerValIso_tensorMapId (X : Carrier φ.ker h₁ × Carrier φ.ker h₁) :
    φ.kerValIso (tensorMapId h₁ X) = N.monoidal.tensorIdIso (φ.word X.1) (φ.word X.2) :=
  rfl

/-- The classes of paragraphs under the kernel of a model satisfy the second layer of laws: the
tensor product is a homomorphism of bicategories. -/
theorem laws₂_ker (h₁ : Laws₁ φ.ker) : Laws₂ h₁ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intros
  all_goals apply φ.kerVal_injective
  all_goals simp only [kerVal_tensorStruct_map₂, CategoryTheory.prod_Hom, CategoryTheory.prod_comp,
    CategoryTheory.prod_id_fst, CategoryTheory.prod_id_snd, prod_whiskerLeft_fst,
    prod_whiskerLeft_snd, prod_whiskerRight_fst, prod_whiskerRight_snd, prod_associator_hom_fst,
    prod_associator_hom_snd, prod_leftUnitor_hom_fst, prod_leftUnitor_hom_snd,
    prod_rightUnitor_hom_fst, prod_rightUnitor_hom_snd, kerVal_id, kerVal_comp,
    kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, kerVal_inv, kerValIso_associator,
    kerValIso_leftUnitor, kerValIso_rightUnitor, kerValIso_tensorMapComp, kerValIso_tensorMapId]
  · exact tensorMap₂_id N.monoidal.tensor _ _
  · exact tensorMap₂_comp N.monoidal.tensor _ _ _ _
  · exact tensorMap₂_whiskerLeft N.monoidal.tensor _ _ _ _
  · exact tensorMap₂_whiskerRight N.monoidal.tensor _ _ _ _
  · exact tensorMap₂_associator N.monoidal.tensor _ _ _ _ _ _
  · exact tensorMap₂_leftUnitor N.monoidal.tensor _ _
  · exact tensorMap₂_rightUnitor N.monoidal.tensor _ _

end Tensor

section TensorHom

attribute [local implicit_reducible] Carrier

variable {φ} {h₁ : Laws₁ φ.ker} {h₂ : Laws₂ h₁} {X Y Z : Carrier φ.ker h₁ × Carrier φ.ker h₁}

/-- The value of a tensor product of 1-cells is the tensor product of the values. -/
@[simp]
theorem sentence_tensor_map (f : X ⟶ Y) :
    φ.sentence ((tensor h₂).map f) = N.monoidal.tensor.map (φ.sentence f.1 ×ₘ φ.sentence f.2) :=
  rfl

/-- The value of a tensor product of 2-cells is the tensor product of the values. -/
@[simp]
theorem kerVal_tensor_map₂ {f g : X ⟶ Y} (η : f ⟶ g) :
    φ.kerVal ((tensor h₂).map₂ η) = tensorMap₂ N.monoidal.tensor (φ.kerVal η.1) (φ.kerVal η.2) :=
  kerVal_tensorStruct_map₂ η

/-- The value of the comparison cell of `⊗` at two composable pairs. -/
@[simp]
theorem kerValIso_tensor_mapComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    φ.kerValIso ((tensor h₂).mapComp f g) =
      N.monoidal.tensor.mapComp (φ.sentence f.1 ×ₘ φ.sentence f.2)
        (φ.sentence g.1 ×ₘ φ.sentence g.2) :=
  rfl

/-- The value of the comparison cell of `⊗` at a pair of identities. -/
@[simp]
theorem kerValIso_tensor_mapId (X : Carrier φ.ker h₁ × Carrier φ.ker h₁) :
    φ.kerValIso ((tensor h₂).mapId X) = N.monoidal.tensor.mapId (φ.word X.1, φ.word X.2) :=
  rfl

end TensorHom

end Model

end SymmetricMonoidalPresentation

end CategoryTheory.Bicategory
