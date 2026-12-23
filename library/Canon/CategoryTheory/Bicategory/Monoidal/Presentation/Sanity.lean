import Canon.CategoryTheory.Bicategory.Monoidal.Presentation
import Canon.Models.GradedIntBicat
import Mathlib.Data.Tree.Basic

section

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.PresentationSanity

/-- Helper model: one object. -/
def BoolModel : Type u := PUnit.{u + 1}

/-- 1-cells of the model, booleans. -/
structure Cell₁ : Type u where
  /-- The value. -/
  val : Bool

/-- 2-cells of the model, booleans under `&&`. -/
@[ext] structure Cell₂ : Type u where
  /-- The value. -/
  val : Bool

instance : Category.{u} Cell₁.{u} where
  Hom _ _ := Cell₂.{u}
  id _ := Cell₂.mk true
  comp x y := Cell₂.mk (x.val && y.val)
  id_comp _ := rfl
  comp_id x := by cases x with | mk b => cases b <;> rfl
  assoc x y z := by
    cases x with | mk x => cases y with | mk y => cases z with | mk z =>
      cases x <;> cases y <;> cases z <;> rfl

/-- Right unit law for 2-cells, reversed. -/
theorem comp_id₂ {f g : Cell₁.{u}} (x : f ⟶ g) : x = x ≫ 𝟙 g := (Category.comp_id x).symm

instance : Bicategory.{u, u} BoolModel.{u} where
  Hom _ _ := Cell₁.{u}
  id _ := ⟨false⟩
  comp f g := ⟨f.val || g.val⟩
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := ⟨Cell₂.mk true, Cell₂.mk true, rfl, rfl⟩
  leftUnitor _ := ⟨Cell₂.mk true, Cell₂.mk true, rfl, rfl⟩
  rightUnitor _ := ⟨Cell₂.mk true, Cell₂.mk true, rfl, rfl⟩
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := comp_id₂ η
  comp_whiskerLeft _ _ _ _ η := comp_id₂ η
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := comp_id₂ η
  whiskerRight_comp η _ _ := comp_id₂ η
  whisker_assoc _ _ _ η _ := comp_id₂ η
  whisker_exchange η θ := by
    cases η with | mk x => cases θ with | mk y => cases x <;> cases y <;> rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- In the model every invertible 2-cell is `true`. -/
theorem iso_hom_val {a b : BoolModel.{u}} {f g : a ⟶ b} (e : f ≅ g) : Cell₂.val e.hom = true := by
  have h : (Cell₂.val e.hom && Cell₂.val e.inv) = true := congrArg Cell₂.val e.hom_inv_id
  simp only [Bool.and_eq_true] at h
  exact h.1

/-- 2-cells of the model are determined by their value. -/
theorem hom₂_ext {a b : BoolModel.{u}} {f g : a ⟶ b} {x y : f ⟶ g}
    (h : Cell₂.val x = Cell₂.val y) : x = y := Cell₂.ext h

/-- Value of a 2-cell of the model. -/
@[simp] theorem val_comp {a b : BoolModel.{u}} {f g h : a ⟶ b} (x : f ⟶ g) (y : g ⟶ h) :
    Cell₂.val (x ≫ y) = (Cell₂.val x && Cell₂.val y) := rfl

/-- Value of a 2-cell of the model. -/
@[simp] theorem val_id {a b : BoolModel.{u}} (f : a ⟶ b) : Cell₂.val (𝟙 f) = true := rfl

/-- Value of a 2-cell of the model. -/
@[simp] theorem val_whiskerLeft {a b c : BoolModel.{u}} (f : a ⟶ b) {g h : b ⟶ c} (x : g ⟶ h) :
    Cell₂.val (f ◁ x) = Cell₂.val x := rfl

/-- Value of a 2-cell of the model. -/
@[simp] theorem val_whiskerRight {a b c : BoolModel.{u}} {f g : a ⟶ b} (x : f ⟶ g) (h : b ⟶ c) :
    Cell₂.val (x ▷ h) = Cell₂.val x := rfl

/-- In the model every invertible 2-cell is `true`. -/
theorem iso_inv_val {a b : BoolModel.{u}} {f g : a ⟶ b} (e : f ≅ g) : Cell₂.val e.inv = true :=
  iso_hom_val e.symm

/-- The invertible 2-cell `true`. -/
def iso₂ {a b : BoolModel.{u}} (f g : a ⟶ b) : f ≅ g := ⟨Cell₂.mk true, Cell₂.mk true, rfl, rfl⟩

/-- Strong transformations into the model, for pseudofunctors with equal actions on 2-cells. -/
def modelTrans {B : Type*} [Bicategory B] (F G : B ⥤ᵖ BoolModel.{u})
    (h : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), Cell₂.val (F.map₂ η) = Cell₂.val (G.map₂ η)) :
    F ⟶ G where
  app _ := ⟨false⟩
  naturality _ := iso₂ _ _
  naturality_naturality η := by
    apply hom₂_ext; show (Cell₂.val (F.map₂ η) && true) = Cell₂.val (G.map₂ η)
    simp only [h, Bool.and_true]
  naturality_id _ := by
    apply hom₂_ext; show (true && Cell₂.val (G.mapId _).hom) = (Cell₂.val (F.mapId _).hom && true)
    simp only [iso_hom_val, Bool.and_self]
  naturality_comp _ _ := by
    apply hom₂_ext
    show (true && Cell₂.val (G.mapComp _ _).hom) = (Cell₂.val (F.mapComp _ _).hom && true)
    simp only [iso_hom_val, Bool.and_self]

/-- Any two strong transformations into the model are isomorphic. -/
def modelModIso {B : Type*} [Bicategory B] {F G : B ⥤ᵖ BoolModel.{u}} (η θ : F ⟶ G) : η ≅ θ :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => iso₂ _ _) (fun _ => by
    apply hom₂_ext
    show (true && Cell₂.val (θ.naturality _).hom) = (Cell₂.val (η.naturality _).hom && true)
    simp only [iso_hom_val, Bool.and_self])

/-- Equivalences of pseudofunctors into the model with equal actions on 2-cells. -/
def modelEquiv {B : Type*} [Bicategory B] (F G : B ⥤ᵖ BoolModel.{u})
    (h : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), Cell₂.val (F.map₂ η) = Cell₂.val (G.map₂ η)) :
    F ≌ G :=
  Equivalence.mkOfAdjointifyCounit (f := modelTrans F G h)
    (g := modelTrans G F fun η => (h η).symm) (modelModIso _ _) (modelModIso _ _)

/-- The tensor of the model: `∨` on 1-cells, `∧` on 2-cells. -/
def modelTensor : BoolModel.{u} × BoolModel.{u} ⥤ᵖ BoolModel.{u} where
  obj _ := PUnit.unit
  map f := ⟨f.1.val || f.2.val⟩
  map₂ η := ⟨η.1.val && η.2.val⟩
  mapId _ := iso₂ _ _
  mapComp _ _ := iso₂ _ _
  map₂_id _ := rfl
  map₂_comp := by
    intros _ _ _ _ _ η θ
    obtain ⟨⟨a⟩, ⟨b⟩⟩ := η; obtain ⟨⟨c⟩, ⟨d⟩⟩ := θ
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  map₂_whisker_left := by
    intros _ _ _ _ _ _ η
    obtain ⟨⟨a⟩, ⟨b⟩⟩ := η; cases a <;> cases b <;> rfl
  map₂_whisker_right := by
    intros _ _ _ _ _ η _
    obtain ⟨⟨a⟩, ⟨b⟩⟩ := η; cases a <;> cases b <;> rfl
  map₂_associator _ _ _ := rfl
  map₂_left_unitor _ := rfl
  map₂_right_unitor _ := rfl

/-- Any two invertible 2-cells of the model between the same 1-cells are equal. -/
theorem iso_eq {a b : BoolModel.{u}} {f g : a ⟶ b} (e e' : f ≅ g) : e = e' :=
  Iso.ext (hom₂_ext ((iso_hom_val e).trans (iso_hom_val e').symm))

/-- The associator, pentagonator and unitors of the model. -/
def modelS : TensorAssociator BoolModel.{u} :=
  ⟨modelTensor, modelEquiv _ _ fun η => by
    obtain ⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨c⟩⟩ := η; cases a <;> cases b <;> cases c <;> rfl⟩

/-- The pentagonator of the model. -/
def modelπ : Pentagonator modelS.{u} := ⟨fun _ _ _ _ => iso₂ _ _, fun _ _ _ _ => rfl⟩

/-- The associahedron axiom holds in the model. -/
theorem modelπ_associahedron : modelπ.{u}.Associahedron := fun _ _ _ _ _ => rfl

/-- The unit and unitors of the model. -/
def modelU : TensorUnit modelS.{u} :=
  ⟨PUnit.unit, modelEquiv _ _ fun η => by obtain ⟨a⟩ := η; cases a <;> rfl,
    modelEquiv _ _ fun η => by obtain ⟨a⟩ := η; cases a <;> rfl⟩

/-- The 2-unitors of the model. -/
def modelν : TwoUnitors modelU.{u} :=
  ⟨fun _ _ => iso₂ _ _, fun _ _ => rfl, fun _ _ => iso₂ _ _, fun _ _ => rfl,
    fun _ _ => iso₂ _ _, fun _ _ => rfl⟩

/-- The symmetric monoidal structure of the model. -/
def modelSm : SymmetricMonoidalBicategory modelS.{u} modelπ modelπ_associahedron modelU modelν :=
  ⟨⟨⟨modelEquiv _ _ (fun η => by obtain ⟨⟨a⟩, ⟨b⟩⟩ := η; cases a <;> cases b <;> rfl),
    ⟨fun _ _ _ => iso₂ _ _, fun _ _ _ => rfl, fun _ _ _ => iso₂ _ _, fun _ _ _ => rfl⟩,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩,
    ⟨fun _ _ => iso₂ _ _, fun _ _ => rfl⟩, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ => rfl⟩

/-- The model as a bundled symmetric monoidal bicategory. -/
abbrev boolModel : SymmetricMonoidalBicat.{u, u, u} :=
  ⟨BoolModel, modelS, modelπ, modelπ_associahedron, modelU, ⟨modelν, fun _ _ _ => rfl,
    fun _ _ _ => rfl⟩, modelSm⟩

/-- The identity homomorphism of the model, strict. -/
def boolModelId : SymmetricMonoidalHomomorphismData boolModel.{u}.str boolModel.{u}.str where
  toPseudofunctor := Pseudofunctor.id _
  χ := modelEquiv _ _ fun η => by obtain ⟨⟨a⟩, ⟨b⟩⟩ := η; cases a <;> cases b <;> rfl
  ι := ⟨⟨false⟩, ⟨false⟩, iso₂ _ _, iso₂ _ _, iso_eq _ _⟩
  ω _ _ _ := iso₂ _ _
  ω_naturality _ _ _ := rfl
  γ _ := iso₂ _ _
  γ_naturality _ := rfl
  δ _ := iso₂ _ _
  δ_naturality _ := rfl
  u _ _ := iso₂ _ _
  u_naturality _ _ := rfl
  sha1 _ _ := hom₂_ext (by
    simp only [val_comp, val_whiskerRight, iso_hom_val, Bool.and_self, Pseudofunctor.id_mapComp,
      Iso.refl_inv, Pseudofunctor.id_mapId, Iso.refl_hom, whiskerLeft_comp, Category.assoc,
      val_whiskerLeft, iso_inv_val, val_id, Bool.and_true, Bool.true_and, Bool.true_eq]
    exact iso_hom_val _)

/-- The identity homomorphism of the model is strict. -/
theorem boolModelId_isStrict : (boolModelId.{u}).IsStrict where
  mapId_eq _ := ⟨rfl, iso_eq _ _⟩
  mapComp_eq _ _ := ⟨rfl, iso_eq _ _⟩
  tensor_obj _ _ := rfl
  χ_app _ _ := rfl
  χ_naturality _ _ := ⟨rfl, iso_eq _ _⟩
  unit_obj := rfl
  ι_hom := rfl
  u_eq _ _ := ⟨rfl, iso_eq _ _⟩
  ω_eq _ _ _ := ⟨rfl, iso_eq _ _⟩
  γ_eq _ := ⟨rfl, iso_eq _ _⟩
  δ_eq _ := ⟨rfl, iso_eq _ _⟩

end CategoryTheory.Bicategory.PresentationSanity

namespace CategoryTheory.Bicategory

open PresentationSanity

/-- With no generating 1-morphisms there is a binary word `x ⊗ 1 → x`: the formal inverse `r*`
of Table 2.4's `r_x : x → x ⊗ 1`. -/
theorem BinaryWord₁.nonempty_tensor_unit :
    Nonempty (BinaryWord₁ (G₀ := Unit) (fun _ _ => Empty)
      ((FreeMonoidalCategory.of ()).tensor .unit) (.of ())) :=
  ⟨.symInv (.rightUnitor _)⟩

/-- With no generating 1-morphisms there is no binary word between distinct generating
objects. -/
theorem BinaryWord₁.isEmpty_of_ne :
    IsEmpty (BinaryWord₁ (G₀ := Bool) (fun _ _ => Empty) (.of true) (.of false)) :=
  ⟨fun w => by
    cases w with
    | gen e => exact e.elim
    | sym x => cases x
    | symInv x => cases x⟩

/-- There is always a binary sentence `(a ⊗ b) ⊗ c → a ⊗ (c ⊗ b)`, namely `(I_a ⊗ β_{b,c}) ∘ α`. -/
theorem BinarySentence.nonempty_assoc_swap {G₀ : Type u}
    (G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u)
    (a b c : FreeMonoidalCategory G₀) :
    Nonempty (BinarySentence G₁ ((a.tensor b).tensor c) (a.tensor (c.tensor b))) :=
  ⟨.comp (.tensor (.word (.sym (.id a))) (.word (.sym (.braid b c)))) (.word (.sym (.assoc a b c)))⟩

/-- Without generators there is no single binary *word* `(x ⊗ y) ⊗ z → x ⊗ (z ⊗ y)`: the
composite of the previous check is a sentence, not a word. -/
theorem BinaryWord₁.isEmpty_assoc_swap :
    IsEmpty (BinaryWord₁ (G₀ := Option Bool) (fun _ _ => Empty)
      (((FreeMonoidalCategory.of none).tensor (.of (some true))).tensor (.of (some false)))
      ((FreeMonoidalCategory.of none).tensor ((FreeMonoidalCategory.of (some false)).tensor
        (.of (some true))))) :=
  ⟨fun w => by
    cases w with
    | gen e => exact e.elim
    | sym x => cases x
    | symInv x => cases x⟩

/-- Table 2.4's `r_x` goes `x → x ⊗ 1`: without generators the only binary word `x ⊗ 1 → x` is
its formal inverse `r*` (no structure symbol goes `x ⊗ 1 → x`). -/
theorem BinaryWord₁.eq_symInv_rightUnitor
    (w : BinaryWord₁ (G₀ := Unit) (fun _ _ => Empty)
      ((FreeMonoidalCategory.of ()).tensor .unit) (.of ())) :
    w = .symInv (.rightUnitor _) := by
  cases w with
  | gen e => exact e.elim
  | sym x => cases x
  | symInv x => cases x; rfl

/-- The number of leaves `true` of a binary word in `Bool`. -/
def PresentationSanity.trueCount : FreeMonoidalCategory Bool → ℕ
  | .of b => if b then 1 else 0
  | .unit => 0
  | .tensor a b => trueCount a + trueCount b

/-- Without generating 1-morphisms every binary sentence preserves the number of leaves `true`
(every Table 2.4 symbol permutes or drops units only). -/
theorem BinarySentence.trueCount_eq {a b : FreeMonoidalCategory Bool}
    (s : BinarySentence (fun _ _ => Empty) a b) : trueCount a = trueCount b := by
  induction s with
  | word w => cases w with
    | gen e => exact e.elim
    | sym x => cases x <;> simp only [trueCount, zero_add, add_zero] <;> omega
    | symInv x => cases x <;> simp only [trueCount, zero_add, add_zero] <;> omega
  | comp _ _ ih ih' => omega
  | tensor _ _ ih ih' => simp only [trueCount]; omega

/-- With no generating 1-morphisms there is no binary sentence `x → y` between distinct
generating objects. -/
theorem BinarySentence.isEmpty_of_true_false :
    IsEmpty (BinarySentence (G₀ := Bool) (fun _ _ => Empty) (.of true) (.of false)) :=
  ⟨fun s => by
    simpa only [trueCount, ↓reduceIte, Bool.false_eq_true, one_ne_zero] using
      BinarySentence.trueCount_eq s⟩

/-- Without generators a binary sentence `x → x` is `I_x`, `I_x*` or a composite: sentences are
words, composites and tensors, nothing else. -/
theorem BinarySentence.eq_id_or_eq_idInv_or_comp
    (s : BinarySentence (G₀ := Unit) (fun _ _ => Empty) (.of ()) (.of ())) :
    s = .word (.sym (.id _)) ∨ s = .word (.symInv (.id _)) ∨
      ∃ (b : FreeMonoidalCategory Unit) (f : BinarySentence (fun _ _ => Empty) b (.of ()))
        (g : BinarySentence (fun _ _ => Empty) (.of ()) b), s = .comp f g := by
  cases s with
  | word w => cases w with
    | gen e => exact e.elim
    | sym x => cases x; exact .inl rfl
    | symInv x => cases x; exact .inr (.inl rfl)
  | comp f g => exact .inr (.inr ⟨_, f, g, rfl⟩)

/-- The formal inverse of the syllepsis is a binary word `β_{b,a} ∘ β_{a,b} ⇒ I_{a⊗b}`. -/
theorem BinaryWord₂.nonempty_syllepsis_inv {G₀ : Type u}
    (G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u)
    (a b : FreeMonoidalCategory G₀) :
    Nonempty (BinaryWord₂ (G₁ := G₁) (fun _ _ => PEmpty)
      (.comp (.word (.sym (.braid b a))) (.word (.sym (.braid a b))))
      (.word (.sym (.id (a.tensor b))))) :=
  ⟨.symInv (.syllepsis a b)⟩

/-- Clause (1) over a computad: every generating 2-morphism gives a binary word with the same
source and target, which are binary sentences and may differ. -/
theorem BinaryWord₂.nonempty_of_gen₂ {G₀ : Type u}
    {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
    (G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u)
    {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (e : G₂ f g) :
    Nonempty (BinaryWord₂ G₂ f g) :=
  ⟨.gen e⟩

/-- A composite sentence, here `I_x ∘ I_x`, is an end of a symbol that fixes it: Table 2.5 lists
`id_f` for binary sentences, not only for binary words. -/
theorem BinaryWord₂.Symbol.nonempty_id_comp {G₀ : Type u}
    (G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u)
    (x : FreeMonoidalCategory G₀) :
    Nonempty (BinaryWord₂.Symbol G₁ (.comp (.word (.sym (.id x))) (.word (.sym (.id x))))
      (.comp (.word (.sym (.id x))) (.word (.sym (.id x))))) :=
  ⟨.id _⟩

/-- No binary word in `G₂ = ∅` goes `β_{x,y} ⇒ β*_{y,x}`: Table 2.5's syllepsis is
`I ⇒ β ∘ β`, not the `β ⇒ β•` of the GPS/McCrudden presentation. -/
theorem BinaryWord₂.isEmpty_braid_braidInv :
    IsEmpty (BinaryWord₂ (G₀ := Bool) (G₁ := fun _ _ => Empty) (fun _ _ => Empty)
      (.word (.sym (.braid (.of true) (.of false))))
      (.word (.symInv (.braid (.of false) (.of true))))) :=
  ⟨fun w => by
    cases w with
    | gen e => exact e.elim
    | sym x => cases x
    | symInv x => cases x⟩

/-- No Table 2.5 symbol goes `β_{y,x} ∘ β_{x,y} ⇒ I_{x⊗y}`: the syllepsis points the other way. -/
theorem BinaryWord₂.Symbol.isEmpty_braid_braid_id :
    IsEmpty (BinaryWord₂.Symbol (G₀ := Bool) (fun _ _ => Empty)
      (.comp (.word (.sym (.braid (.of false) (.of true))))
        (.word (.sym (.braid (.of true) (.of false)))))
      (.word (.sym (.id ((FreeMonoidalCategory.of true).tensor (.of false)))))) :=
  ⟨fun x => by cases x⟩

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}

/-- Concatenation of paragraphs is associative on the nose (paragraphs are non-binary words). -/
theorem Paragraph.append_assoc' {a b : FreeMonoidalCategory G₀} :
    ∀ {f g h k : BinarySentence G₁ a b} (p : Paragraph G₂ h k) (q : Paragraph G₂ g h)
      (r : Paragraph G₂ f g), (p.append q).append r = p.append (q.append r)
  | _, _, _, _, .single _, _, _ => rfl
  | _, _, _, _, .cons x p, q, r => congrArg (Paragraph.cons x) (Paragraph.append_assoc' p q r)

/-- A concatenation of two paragraphs is never a single atom. -/
theorem Paragraph.append_ne_single {a b : FreeMonoidalCategory G₀}
    {f g h : BinarySentence G₁ a b} (p : Paragraph G₂ g h) (q : Paragraph G₂ f g)
    (x : Paragraph.Atom G₂ f h) : p.append q ≠ .single x := by
  cases p <;> simp only [Paragraph.append, ne_eq, reduceCtorEq, not_false_eq_true]

/-- Every atom is a paragraph of length one: a paragraph that ends with the atom `x` is the
concatenation of a paragraph between the ends of `x` with the rest. -/
theorem Paragraph.exists_append_eq_cons {a b : FreeMonoidalCategory G₀}
    {f g h : BinarySentence G₁ a b} (x : Paragraph.Atom G₂ g h) (p : Paragraph G₂ f g) :
    ∃ q : Paragraph G₂ g h, q.append p = .cons x p :=
  ⟨.single x, rfl⟩

/-- A computad has generating 2-morphisms between parallel sentences only: two computads with the
same generating objects, 1-morphisms and 2-morphisms between parallel sentences are equal. -/
theorem SymmetricMonoidalComputad.eq_of_parallel {G G' : SymmetricMonoidalComputad.{u}}
    (h₀ : G.gen₀ = G'.gen₀) (h₁ : HEq G.gen₁ G'.gen₁)
    (h₂ : HEq
      (fun (a b : FreeMonoidalCategory G.gen₀) (f g : BinarySentence G.gen₁ a b) =>
        @SymmetricMonoidalComputad.gen₂ G a b f g)
      (fun (a b : FreeMonoidalCategory G'.gen₀) (f g : BinarySentence G'.gen₁ a b) =>
        @SymmetricMonoidalComputad.gen₂ G' a b f g)) : G = G' := by
  obtain ⟨X, X₁, X₂⟩ := G
  obtain ⟨Y, Y₁, Y₂⟩ := G'
  obtain rfl : X = Y := h₀
  obtain rfl : X₁ = Y₁ := eq_of_heq h₁
  exact congrArg (SymmetricMonoidalComputad.mk X X₁) (eq_of_heq h₂)

/-- A computad may have two generating 2-morphisms with the same source and target: `G₂` is a
set over the pairs of parallel binary sentences, not a relation on them. Here `G₀` is a point,
`G₁` is empty, and `G₂` has two elements over every pair. -/
theorem SymmetricMonoidalComputad.exists_gen₂_ne :
    ∃ (G : SymmetricMonoidalComputad.{u}) (a b : FreeMonoidalCategory G.gen₀)
      (f g : BinarySentence G.gen₁ a b) (e e' : G.gen₂ f g), e ≠ e' :=
  ⟨⟨PUnit, fun _ _ => PEmpty, fun _ _ => ULift Bool⟩, .unit, .unit, .word (.sym (.id _)),
    .word (.sym (.id _)), ⟨true⟩, ⟨false⟩, fun h => Bool.noConfusion (congrArg ULift.down h)⟩

/-- The source and the target of a generating 1-morphism are binary words in `G₀`, not
generating objects: a generating 1-morphism may go from a tensor product of two generating
objects to the unit word, as the evaluation of a dual pair does. Here `G₁` has one element over
every pair of binary words. -/
theorem SymmetricMonoidalComputad.exists_gen₁_tensor :
    ∃ (G : SymmetricMonoidalComputad.{u}) (x y : G.gen₀),
      Nonempty (G.gen₁ ((FreeMonoidalCategory.of x).tensor (.of y)) .unit) :=
  ⟨⟨PUnit, fun _ _ => PUnit, fun _ _ => PEmpty⟩, ⟨⟩, ⟨⟩, ⟨⟨⟩⟩⟩

/-- A computad may have two generating 1-morphisms with the same source and target: `G₁` is a
set over the pairs of binary words, not a relation on them. -/
theorem SymmetricMonoidalComputad.exists_gen₁_ne :
    ∃ (G : SymmetricMonoidalComputad.{u}) (a b : FreeMonoidalCategory G.gen₀)
      (f g : G.gen₁ a b), f ≠ g :=
  ⟨⟨PUnit, fun _ _ => ULift Bool, fun _ _ => PEmpty⟩, .unit, .unit, ⟨true⟩, ⟨false⟩,
    fun h => Bool.noConfusion (congrArg ULift.down h)⟩

/-- The source and the target of a generating 2-morphism are binary sentences, not binary
words: a generating 2-morphism may go from a composite of two sentences to a sentence, as the
cusps of a dual pair do. Here `G₂` has one element over every pair of parallel sentences. -/
theorem SymmetricMonoidalComputad.exists_gen₂_comp :
    ∃ (G : SymmetricMonoidalComputad.{u}) (a b c : FreeMonoidalCategory G.gen₀)
      (f : BinarySentence G.gen₁ b c) (g : BinarySentence G.gen₁ a b)
      (h : BinarySentence G.gen₁ a c), Nonempty (G.gen₂ (f.comp g) h) :=
  ⟨⟨PUnit, fun _ _ => PEmpty, fun _ _ => PUnit⟩, .unit, .unit, .unit, .word (.sym (.id _)),
    .word (.sym (.id _)), .word (.sym (.id _)), ⟨⟨⟩⟩⟩

/-- The structure symbols of Table 2.5 are not generating 2-morphisms: in a computad with
`G₂ = ∅` every binary word in `G₂` is a symbol `(x)` or the formal inverse `(x⁻¹)` of a symbol
(clauses (2) and (3) of Definition 2.72; clause (1) gives nothing). -/
theorem SymmetricMonoidalComputad.exists_binaryWord₂_eq_sym_or_eq_symInv :
    ∃ G : SymmetricMonoidalComputad.{0}, ∀ (a b : FreeMonoidalCategory G.gen₀)
      (f g : BinarySentence G.gen₁ a b) (w : BinaryWord₂ G.gen₂ f g),
      (∃ x, w = .sym x) ∨ ∃ x, w = .symInv x :=
  ⟨⟨Empty, fun _ _ => Empty, fun _ _ => Empty⟩, fun _ _ _ _ w => by
    cases w with
    | gen e => exact e.elim
    | sym x => exact .inl ⟨x, rfl⟩
    | symInv x => exact .inr ⟨x, rfl⟩⟩

/-- A family of generating 2-morphisms with a single element `(true) ⇒ (false)`, between
the two generating 1-morphisms `1 → 1` of the family `G₁ = Bool` over `G₀ = ∅`. -/
inductive PresentationSanity.OneCell : {a b : FreeMonoidalCategory PEmpty.{1}} →
    BinarySentence (fun _ _ => Bool) a b → BinarySentence (fun _ _ => Bool) a b → Type
  | cell : OneCell (a := .unit) (b := .unit) (.word (.gen true)) (.word (.gen false))

/-- Only the symbols of Table 2.5 have formal inverses (clause (3) of Definition 2.72); a
generating 2-morphism has none. So a computad may have a binary word in `G₂` from `f` to `g`
and none from `g` to `f`: here `G₂` is one generator `(true) ⇒ (false)` between two generating
1-morphisms `1 → 1`. -/
theorem SymmetricMonoidalComputad.exists_binaryWord₂_nonempty_isEmpty :
    ∃ (G : SymmetricMonoidalComputad.{0}) (a b : FreeMonoidalCategory G.gen₀)
      (f g : BinarySentence G.gen₁ a b),
      Nonempty (BinaryWord₂ G.gen₂ f g) ∧ IsEmpty (BinaryWord₂ G.gen₂ g f) :=
  ⟨⟨PEmpty, fun _ _ => Bool, @PresentationSanity.OneCell⟩, .unit, .unit, .word (.gen true),
    .word (.gen false), ⟨.gen .cell⟩, ⟨fun w => by
      cases w with
      | gen e => cases e
      | sym x => cases x
      | symInv x => cases x⟩⟩

/-- In F(G), `x ∘ x⁻¹ ~ id` for every Table 2.5 symbol `x` (the first clause of Def. 2.73). -/
theorem SymmetricMonoidalComputad.freeRel_sym_symInv (G : SymmetricMonoidalComputad.{u})
    {a b : FreeMonoidalCategory G.gen₀} {f g : BinarySentence G.gen₁ a b}
    (x : BinaryWord₂.Symbol G.gen₁ f g) :
    G.FreeRel (Paragraph.append (G₂ := G.gen₂) (.single (.word (.sym x)))
      (.single (.word (.symInv x)))) (.single (.word (.sym (.id g)))) := by
  intro N κ
  simp only [Paragraph.append, SymmetricMonoidalBicat.Interpretation.evalParagraph,
    SymmetricMonoidalBicat.Interpretation.evalAtom, SymmetricMonoidalBicat.evalSymbol₂,
    FreeMonoidalCategory.unit_eq_unit, FreeMonoidalCategory.tensor_eq_tensor, Iso.inv_hom_id,
    Iso.refl_hom]

/-- The source's worked example of Def. 2.73: `rᶜ` is natural, `ξ ∘ rᶜ_f ~ rᶜ_{f̃} ∘ (ξ ∗ id_I)`. -/
theorem SymmetricMonoidalComputad.freeRel_rightUnitComp_natural (G : SymmetricMonoidalComputad.{u})
    {a b : FreeMonoidalCategory G.gen₀} {f f' : BinarySentence G.gen₁ a b}
    (ξ : Paragraph.Atom G.gen₂ f f') :
    G.FreeRel (Paragraph.append (G₂ := G.gen₂) (.single (.word (.sym (.rightUnitComp f'))))
        (.single (.hcomp (.single ξ) (.single (.word (.sym (.id (.word (.sym (.id a))))))))))
      (Paragraph.append (.single ξ) (.single (.word (.sym (.rightUnitComp f))))) := by
  intro N κ
  simp only [SymmetricMonoidalBicat.evalSentence, SymmetricMonoidalBicat.evalSymbol₁,
    Bicategory.Equivalence.id, Paragraph.append,
    SymmetricMonoidalBicat.Interpretation.evalParagraph,
    SymmetricMonoidalBicat.Interpretation.evalAtom, SymmetricMonoidalBicat.evalSymbol₂,
    Iso.refl_hom, id_whiskerRight, id_whiskerLeft, Category.id_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

open Classical in
/-- The interpretation of `G` in the model sending the generating 2-morphism `e` to
`false` and every other one to `true`. -/
noncomputable def PresentationSanity.sepInterp (G : SymmetricMonoidalComputad.{u})
    {a b : FreeMonoidalCategory G.gen₀} {f g : BinarySentence G.gen₁ a b} (e : G.gen₂ f g) :
    boolModel.{u}.Interpretation G.gen₂ where
  obj _ := PUnit.unit
  inverses := SymmetricMonoidalBicat.InverseChoice.canonical _ _
  hom _ := ⟨false⟩
  hom₂ {a' b' f' g'} x := Cell₂.mk !(decide ((⟨a', b', f', g', x⟩ : Σ (a b : _) (f g :
    BinarySentence G.gen₁ a b), G.gen₂ f g) = ⟨a, b, f, g, e⟩))

/-- `~` is not total: distinct generating 2-morphisms are not identified in F(G) (separated in
the model). -/
theorem SymmetricMonoidalComputad.not_freeRel_gen (G : SymmetricMonoidalComputad.{u})
    {a b : FreeMonoidalCategory G.gen₀} {f g : BinarySentence G.gen₁ a b} (e e' : G.gen₂ f g)
    (h : e ≠ e') :
    ¬ G.FreeRel (Paragraph.single (.word (.gen e))) (Paragraph.single (.word (.gen e'))) := by
  intro hr
  have := congrArg Cell₂.val (hr _ (sepInterp G e))
  simp only [SymmetricMonoidalBicat.Interpretation.evalParagraph,
    SymmetricMonoidalBicat.Interpretation.evalAtom, sepInterp, decide_true, Bool.not_true,
    Sigma.mk.injEq, heq_eq_eq, true_and, Bool.false_eq, Bool.not_eq_eq_eq_not, Bool.not_false,
    decide_eq_true_eq] at this
  exact h this.symm

/-- Concatenation of paragraphs evaluates to vertical composition (diagrammatic order). -/
theorem SymmetricMonoidalBicat.Interpretation.evalParagraph_append
    {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
    {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}
    {N : SymmetricMonoidalBicat.{u, u, u}} (κ : N.Interpretation G₂)
    {a b : FreeMonoidalCategory G₀} :
    ∀ {f g h : BinarySentence G₁ a b} (p : Paragraph G₂ g h) (q : Paragraph G₂ f g),
      κ.evalParagraph (p.append q) = κ.evalParagraph q ≫ κ.evalParagraph p
  | _, _, _, .single x, q => by simp only [Paragraph.append, evalParagraph]
  | _, _, _, .cons x p, q => by
    simp only [Paragraph.append, evalParagraph, evalParagraph_append κ p q, Category.assoc]

/-- The identity word of a sentence is a unit for concatenation up to `~`: a paragraph
preceded by the identity word of its source is identified with the paragraph. -/
theorem SymmetricMonoidalComputad.freeRel_append_id {G : SymmetricMonoidalComputad.{u}}
    {a b : FreeMonoidalCategory G.gen₀} {f g : BinarySentence G.gen₁ a b}
    (p : Paragraph G.gen₂ f g) : G.FreeRel (p.append (.single (.word (.sym (.id f))))) p := by
  intro N κ
  simp only [SymmetricMonoidalBicat.Interpretation.evalParagraph_append,
    SymmetricMonoidalBicat.Interpretation.evalParagraph,
    SymmetricMonoidalBicat.Interpretation.evalAtom, SymmetricMonoidalBicat.evalSymbol₂,
    Iso.refl_hom, Category.id_comp]

/-- With no generating relations the congruence is equality. -/
theorem SymmetricMonoidalBicat.twoCellCongr_bot_iff (M : SymmetricMonoidalBicat.{w, v, u})
    {a b : M.carrier} {f g : a ⟶ b} (θ θ' : f ⟶ g) :
    M.TwoCellCongr (fun _ _ => False) θ θ' ↔ θ = θ' := by
  refine ⟨fun h => ?_, fun h => h ▸ .refl θ⟩
  induction h with
  | of h => exact h.elim
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp _ _ _ ih => rw [ih]
  | hcompLeft _ _ ih => rw [ih]
  | hcompRight _ _ ih => rw [ih]
  | tensorLeft _ _ ih => rw [ih]
  | tensorRight _ _ ih => rw [ih]

/-- The congruence is closed under left whiskering `f ◁ -` (the case `id_f ∗ -`). -/
theorem SymmetricMonoidalBicat.twoCellCongr_whiskerLeft (M : SymmetricMonoidalBicat.{w, v, u})
    {R : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → (f ⟶ g) → Prop} {a b c : M.carrier}
    (f : a ⟶ b) {g g' : b ⟶ c} {θ θ' : g ⟶ g'} (h : M.TwoCellCongr R θ θ') :
    M.TwoCellCongr R (f ◁ θ) (f ◁ θ') := by
  simpa only [id_whiskerRight, Category.id_comp] using TwoCellCongr.hcompRight (𝟙 f) h

/-- The quotient map identifies `θ ▷ h` and `θ' ▷ h` for every generating relation `(θ, θ')`. -/
theorem SymmetricMonoidalBicat.QuotientBy.map₂_whiskerRight_eq
    {M : SymmetricMonoidalBicat.{w, v, u}}
    {R : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → (f ⟶ g) → Prop} (Q : M.QuotientBy R)
    {a b c : M.carrier} {f f' : a ⟶ b} {θ θ' : f ⟶ f'} (hR : R θ θ') (h : b ⟶ c) :
    Q.proj.map₂ (θ ▷ h) = Q.proj.map₂ (θ' ▷ h) :=
  (Q.map₂_eq_iff _ _).2 (by
    simpa only [whiskerLeft_id, Category.comp_id] using
      TwoCellCongr.hcompLeft (R := R) (𝟙 h) (.of hR))

/-- A quotient by the empty set of relations is injective on 2-morphisms. -/
theorem SymmetricMonoidalBicat.QuotientBy.map₂_injective_of_bot
    {M : SymmetricMonoidalBicat.{w, v, u}} (Q : M.QuotientBy (fun _ _ => False))
    {a b : M.carrier} {f g : a ⟶ b} {θ θ' : f ⟶ g} (h : Q.proj.map₂ θ = Q.proj.map₂ θ') :
    θ = θ' :=
  (M.twoCellCongr_bot_iff θ θ').1 ((Q.map₂_eq_iff θ θ').1 h)

/-- If `M` has at most one 2-morphism from `f` to `g`, so has a quotient between their images. -/
theorem SymmetricMonoidalBicat.QuotientBy.subsingleton_hom₂ {M : SymmetricMonoidalBicat.{w, v, u}}
    {R : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → (f ⟶ g) → Prop} (Q : M.QuotientBy R)
    {a b : M.carrier} (f g : a ⟶ b) [Subsingleton (f ⟶ g)] :
    Subsingleton (Q.proj.map f ⟶ Q.proj.map g) :=
  (Q.map₂_surjective f g).subsingleton

/-- The quotient by no relations exists for the model: itself, with the identity strict
homomorphism. -/
theorem SymmetricMonoidalBicat.QuotientBy.nonempty_bot :
    Nonempty (boolModel.{u}.QuotientBy (fun _ _ => False)) :=
  ⟨{ quotient := boolModel
     proj := boolModelId
     isStrict := boolModelId_isStrict
     obj_bijective := Function.bijective_id
     map_bijective := fun _ _ => Function.bijective_id
     map₂_surjective := fun _ _ θ => ⟨θ, rfl⟩
     map₂_eq_iff := fun θ θ' => (boolModel.twoCellCongr_bot_iff θ θ').symm
     map₂_pentagonator := fun _ _ _ _ => HEq.rfl
     map₂_leftApp := fun _ _ => HEq.rfl
     map₂_middleApp := fun _ _ => HEq.rfl
     map₂_rightApp := fun _ _ => HEq.rfl
     map₂_hexR := fun _ _ _ => HEq.rfl
     map₂_hexS := fun _ _ _ => HEq.rfl
     map_assocInvApp := fun _ _ _ => HEq.rfl
     map₂_assocUnit := fun _ _ _ => HEq.rfl
     map₂_assocCounit := fun _ _ _ => HEq.rfl
     map_leftUnitorInv := fun _ => HEq.rfl
     map₂_leftUnitorUnit := fun _ => HEq.rfl
     map₂_leftUnitorCounit := fun _ => HEq.rfl
     map_rightUnitorInv := fun _ => HEq.rfl
     map₂_rightUnitorUnit := fun _ => HEq.rfl
     map₂_rightUnitorCounit := fun _ => HEq.rfl
     map_bInvApp := fun _ _ => HEq.rfl
     map₂_braidingUnit := fun _ _ => HEq.rfl
     map₂_braidingCounit := fun _ _ => HEq.rfl }⟩

/-- In F(P) the generating relations hold. -/
theorem SymmetricMonoidalPresentation.rel_of_rel (P : SymmetricMonoidalPresentation.{u})
    {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    {p q : Paragraph P.gen₂ f g} (h : P.rel p q) : P.Rel p q :=
  fun _ _ hκ => hκ p q h

/-- `F(G) → F(P)` is a quotient: paragraphs identified in F(G) are identified in F(P). -/
theorem SymmetricMonoidalPresentation.rel_of_freeRel (P : SymmetricMonoidalPresentation.{u})
    {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    {p q : Paragraph P.gen₂ f g} (h : P.toSymmetricMonoidalComputad.FreeRel p q) : P.Rel p q :=
  fun N κ _ => h N κ

/-- With no generating relations `F(P)` has the identification of `F(G)` (the direction
`Rel → FreeRel` uses that every interpretation respects the empty relation). -/
theorem SymmetricMonoidalPresentation.rel_iff_freeRel_of_empty
    (P : SymmetricMonoidalPresentation.{u})
    (hP : ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
      (p q : Paragraph P.gen₂ f g), ¬ P.rel p q)
    {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (p q : Paragraph P.gen₂ f g) : P.Rel p q ↔ P.toSymmetricMonoidalComputad.FreeRel p q :=
  ⟨fun h N κ => h N κ fun r s hr => (hP r s hr).elim,
    fun h N κ _ => h N κ⟩

/-- `F(P)`'s identification is not total: with no relations, distinct generating 2-morphisms
stay distinct. -/
theorem SymmetricMonoidalPresentation.not_rel_gen (P : SymmetricMonoidalPresentation.{u})
    (hP : ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
      (p q : Paragraph P.gen₂ f g), ¬ P.rel p q)
    {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b} (e e' : P.gen₂ f g)
    (h : e ≠ e') :
    ¬ P.Rel (Paragraph.single (.word (.gen e))) (Paragraph.single (.word (.gen e'))) := fun hr =>
  P.toSymmetricMonoidalComputad.not_freeRel_gen e e' h ((P.rel_iff_freeRel_of_empty hP _ _).1 hr)

/-- The generating relations of a presentation are any pairs of parallel paragraphs: a relation
may relate two different paragraphs. Here every two parallel paragraphs are related, and the
identity paragraph of the identity sentence of the unit word is related to the paragraph of the
formal inverse of that identity symbol. -/
theorem SymmetricMonoidalPresentation.exists_rel_ne :
    ∃ (P : SymmetricMonoidalPresentation.{u}) (a b : FreeMonoidalCategory P.gen₀)
      (f g : BinarySentence P.gen₁ a b) (p q : Paragraph P.gen₂ f g), P.rel p q ∧ p ≠ q :=
  ⟨⟨⟨PUnit, fun _ _ => PEmpty, fun _ _ => PEmpty⟩, fun _ _ => True⟩, .unit, .unit,
    .word (.sym (.id _)), .word (.sym (.id _)), .single (.word (.sym (.id _))),
    .single (.word (.symInv (.id _))), trivial, fun h => by cases h⟩

/-- A generating relation may have a vertical composite of several atoms on one side, as the
relations which make the cusps of a dual pair invertible do: its sides are paragraphs, not
atoms. -/
theorem SymmetricMonoidalPresentation.exists_rel_cons :
    ∃ (P : SymmetricMonoidalPresentation.{u}) (a : FreeMonoidalCategory P.gen₀)
      (f : BinarySentence P.gen₁ a a) (x : Paragraph.Atom P.gen₂ f f)
      (p : Paragraph P.gen₂ f f), P.rel (.cons x p) p :=
  ⟨⟨⟨PUnit, fun _ _ => PEmpty, fun _ _ => PEmpty⟩, fun _ _ => True⟩, .unit,
    .word (.sym (.id _)), .word (.sym (.id _)), .single (.word (.sym (.id _))), trivial⟩

/-- The generating relations need not relate a paragraph to itself: they are data of the
presentation, and the identification of `F(P)` is generated by them. -/
theorem SymmetricMonoidalPresentation.exists_not_rel_self :
    ∃ (P : SymmetricMonoidalPresentation.{u}) (a b : FreeMonoidalCategory P.gen₀)
      (f g : BinarySentence P.gen₁ a b) (p : Paragraph P.gen₂ f g), ¬ P.rel p p :=
  ⟨⟨⟨PUnit, fun _ _ => PEmpty, fun _ _ => PEmpty⟩, fun _ _ => False⟩, .unit, .unit,
    .word (.sym (.id _)), .word (.sym (.id _)), .single (.word (.sym (.id _))), id⟩

/-- The identification of `F(P)` is reflexive. -/
theorem SymmetricMonoidalPresentation.Rel.refl {P : SymmetricMonoidalPresentation.{u}}
    {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (p : Paragraph P.gen₂ f g) : P.Rel p p :=
  fun _ _ _ => rfl

/-- The identification of `F(P)` is symmetric. -/
theorem SymmetricMonoidalPresentation.Rel.symm {P : SymmetricMonoidalPresentation.{u}}
    {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    {p q : Paragraph P.gen₂ f g} (h : P.Rel p q) : P.Rel q p :=
  fun N κ hκ => (h N κ hκ).symm

/-- The identification of `F(P)` is transitive. -/
theorem SymmetricMonoidalPresentation.Rel.trans {P : SymmetricMonoidalPresentation.{u}}
    {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    {p q r : Paragraph P.gen₂ f g} (h : P.Rel p q) (h' : P.Rel q r) : P.Rel p r :=
  fun N κ hκ => (h N κ hκ).trans (h' N κ hκ)

/-- The identification of `F(P)` is closed under vertical composition with fixed paragraphs on
both sides: from `p ~ q` follows `x ∘ p ∘ y ~ x ∘ q ∘ y`. -/
theorem SymmetricMonoidalPresentation.Rel.append {P : SymmetricMonoidalPresentation.{u}}
    {a b : FreeMonoidalCategory P.gen₀} {f g h k : BinarySentence P.gen₁ a b}
    (x : Paragraph P.gen₂ h k) {p q : Paragraph P.gen₂ g h} (y : Paragraph P.gen₂ f g)
    (hpq : P.Rel p q) : P.Rel (x.append (p.append y)) (x.append (q.append y)) :=
  fun N κ hκ => by
    simp only [SymmetricMonoidalBicat.Interpretation.evalParagraph_append, hpq N κ hκ]

/-- The identification of `F(P)` is closed under horizontal composition with a fixed paragraph
on the right: from `p ~ q` follows `p ∗ r ~ q ∗ r`. -/
theorem SymmetricMonoidalPresentation.Rel.hcomp_left {P : SymmetricMonoidalPresentation.{u}}
    {a b c : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ b c}
    {f' g' : BinarySentence P.gen₁ a b} {p q : Paragraph P.gen₂ f g} (hpq : P.Rel p q)
    (r : Paragraph P.gen₂ f' g') :
    P.Rel (Paragraph.single (.hcomp p r)) (Paragraph.single (.hcomp q r)) :=
  fun N κ hκ => by
    simp only [SymmetricMonoidalBicat.Interpretation.evalParagraph,
      SymmetricMonoidalBicat.Interpretation.evalAtom, hpq N κ hκ]

/-- The identification of `F(P)` is closed under horizontal composition with a fixed paragraph
on the left: from `p ~ q` follows `r ∗ p ~ r ∗ q`. -/
theorem SymmetricMonoidalPresentation.Rel.hcomp_right {P : SymmetricMonoidalPresentation.{u}}
    {a b c : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ b c}
    {f' g' : BinarySentence P.gen₁ a b} (r : Paragraph P.gen₂ f g)
    {p q : Paragraph P.gen₂ f' g'} (hpq : P.Rel p q) :
    P.Rel (Paragraph.single (.hcomp r p)) (Paragraph.single (.hcomp r q)) :=
  fun N κ hκ => by
    simp only [SymmetricMonoidalBicat.Interpretation.evalParagraph,
      SymmetricMonoidalBicat.Interpretation.evalAtom, hpq N κ hκ]

/-- The identification of `F(P)` is closed under the tensor product with a fixed paragraph on
the right: from `p ~ q` follows `p ⊗ r ~ q ⊗ r`. -/
theorem SymmetricMonoidalPresentation.Rel.tensor_left {P : SymmetricMonoidalPresentation.{u}}
    {a b a' b' : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    {f' g' : BinarySentence P.gen₁ a' b'} {p q : Paragraph P.gen₂ f g} (hpq : P.Rel p q)
    (r : Paragraph P.gen₂ f' g') :
    P.Rel (Paragraph.single (.tensor p r)) (Paragraph.single (.tensor q r)) :=
  fun N κ hκ => by
    have h := hpq N κ hκ
    simp only [SymmetricMonoidalBicat.Interpretation.evalParagraph,
      SymmetricMonoidalBicat.Interpretation.evalAtom]
    rw [h]

/-- The identification of `F(P)` is closed under the tensor product with a fixed paragraph on
the left: from `p ~ q` follows `r ⊗ p ~ r ⊗ q`. -/
theorem SymmetricMonoidalPresentation.Rel.tensor_right {P : SymmetricMonoidalPresentation.{u}}
    {a b a' b' : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    {f' g' : BinarySentence P.gen₁ a' b'} (r : Paragraph P.gen₂ f g)
    {p q : Paragraph P.gen₂ f' g'} (hpq : P.Rel p q) :
    P.Rel (Paragraph.single (.tensor r p)) (Paragraph.single (.tensor r q)) :=
  fun N κ hκ => by
    have h := hpq N κ hκ
    simp only [SymmetricMonoidalBicat.Interpretation.evalParagraph,
      SymmetricMonoidalBicat.Interpretation.evalAtom]
    rw [h]

/-- The one relation of the test presentation `twoGenPresentation`: over the identity
sentence of the unit word, the generating 2-morphism `true` is related to the generating
2-morphism `false`. -/
inductive PresentationSanity.TwoGenRel : {a b : FreeMonoidalCategory PUnit.{u + 1}} →
    {f g : BinarySentence (fun _ _ => PEmpty.{u + 1}) a b} →
    Paragraph (G₁ := fun _ _ => PEmpty.{u + 1}) (fun _ _ => ULift.{u} Bool) f g →
    Paragraph (G₁ := fun _ _ => PEmpty.{u + 1}) (fun _ _ => ULift.{u} Bool) f g → Prop
  | mk : TwoGenRel (f := .word (.sym (.id .unit))) (g := .word (.sym (.id .unit)))
      (.single (.word (.gen ⟨true⟩))) (.single (.word (.gen ⟨false⟩)))

/-- A presentation with one generating object, no generating 1-morphism, two generating
2-morphisms `true`, `false` over every pair of parallel sentences, and the single relation
`true = false` over the identity sentence of the unit word. -/
def PresentationSanity.twoGenPresentation : SymmetricMonoidalPresentation.{u} :=
  ⟨⟨PUnit, fun _ _ => PEmpty, fun _ _ => ULift Bool⟩, TwoGenRel⟩

/-- The generating 2-morphism `v` of `twoGenPresentation` over the identity sentence of
the word `a`, as a paragraph. -/
def PresentationSanity.twoGen (a : FreeMonoidalCategory twoGenPresentation.{u}.gen₀) (v : Bool) :
    Paragraph twoGenPresentation.{u}.gen₂ (a := a) (b := a) (.word (.sym (.id a)))
      (.word (.sym (.id a))) :=
  .single (.word (.gen ⟨v⟩))

/-- The horizontal composite of the generating 2-morphism `v` over the identity
sentence of the unit word with the identity paragraph of that sentence. -/
def PresentationSanity.twoGenWhisker (v : Bool) :
    Paragraph twoGenPresentation.{u}.gen₂
      (BinarySentence.comp (.word (.sym (.id .unit))) (.word (.sym (.id .unit))))
      (BinarySentence.comp (.word (.sym (.id .unit))) (.word (.sym (.id .unit)))) :=
  .single (.hcomp (twoGen .unit v) (.single (.word (.sym (.id (.word (.sym (.id .unit))))))))

/-- The identification of `F(P)` is the congruence that `R` generates, not `R` itself: in the
test presentation, whose one relation equates two generators `x`, `y`, the horizontal
composites `x ∗ id` and `y ∗ id` are identified in `F(P)`. -/
theorem SymmetricMonoidalPresentation.rel_twoGenWhisker :
    twoGenPresentation.{u}.Rel (twoGenWhisker true) (twoGenWhisker false) :=
  Rel.hcomp_left (twoGenPresentation.rel_of_rel TwoGenRel.mk) _

/-- The pair `x ∗ id`, `y ∗ id` of the test presentation is not one of its generating
relations. -/
theorem SymmetricMonoidalPresentation.not_rel_twoGenWhisker :
    ¬ twoGenPresentation.{u}.rel (twoGenWhisker true) (twoGenWhisker false) := fun h => by
  cases h

/-- Whether a binary word is the unit word. -/
def PresentationSanity.isUnitWord : FreeMonoidalCategory PUnit.{u + 1} → Bool
  | .unit => true
  | _ => false

/-- The interpretation of the generators of `twoGenPresentation` in the one-object model
which sends the generating 2-morphism `v` over sentences with source word `a` to `v || c a`. -/
def PresentationSanity.twoGenInterp (c : FreeMonoidalCategory PUnit.{u + 1} → Bool) :
    boolModel.{u}.Interpretation twoGenPresentation.{u}.gen₂ where
  obj _ := PUnit.unit
  inverses := SymmetricMonoidalBicat.InverseChoice.canonical _ _
  hom e := e.elim
  hom₂ {a _ _ _} x := Cell₂.mk (x.down || c a)

/-- The pair `x ∗ id`, `y ∗ id` of the test presentation is not identified in `F(G)` either: it
is identified in `F(P)` only because `R` is closed up under horizontal composition. So the
identification of `F(P)` is more than the union of `R` and of the identification of `F(G)`. -/
theorem SymmetricMonoidalPresentation.not_freeRel_twoGenWhisker :
    ¬ twoGenPresentation.{u}.toSymmetricMonoidalComputad.FreeRel (twoGenWhisker true)
      (twoGenWhisker false) := fun hr =>
  Bool.noConfusion (congrArg Cell₂.val
    (hr _ (twoGenInterp fun _ => false)))

/-- The identification of `F(P)` is generated by `R` and no more: in the test presentation the
two generators over the identity sentence of `1 ⊗ 1`, which no relation mentions, are not
identified (they are separated by a model in which the relation holds). -/
theorem SymmetricMonoidalPresentation.not_rel_twoGen_tensor :
    ¬ twoGenPresentation.{u}.Rel (twoGen (.tensor .unit .unit) true)
      (twoGen (.tensor .unit .unit) false) := fun hr =>
  Bool.noConfusion (congrArg Cell₂.val
    (hr _ (twoGenInterp isUnitWord)
      fun _ _ hrs => by cases hrs; rfl))

/-- The identification of `F(P)` is not the equivalence relation generated by `R` together with
the identification of `F(G)`: in the test presentation that equivalence relation does not
contain the pair `x ∗ id`, `y ∗ id`, which `F(P)` identifies. -/
theorem SymmetricMonoidalPresentation.not_eqvGen_twoGenWhisker :
    ¬ Relation.EqvGen (fun p q => twoGenPresentation.{u}.rel p q ∨
        twoGenPresentation.{u}.toSymmetricMonoidalComputad.FreeRel p q)
      (twoGenWhisker true) (twoGenWhisker false) := by
  have key : ∀ p q : Paragraph twoGenPresentation.{u}.gen₂
      (BinarySentence.comp (.word (.sym (.id .unit))) (.word (.sym (.id .unit))))
      (BinarySentence.comp (.word (.sym (.id .unit))) (.word (.sym (.id .unit)))),
      Relation.EqvGen (fun p q => twoGenPresentation.{u}.rel p q ∨
        twoGenPresentation.{u}.toSymmetricMonoidalComputad.FreeRel p q) p q →
      twoGenPresentation.{u}.toSymmetricMonoidalComputad.FreeRel p q := by
    intro p q h
    induction h with
    | rel p q h =>
      rcases h with h | h
      · cases h
      · exact h
    | refl p => exact fun _ _ => rfl
    | symm p q _ ih => exact fun N κ => (ih N κ).symm
    | trans p q r _ _ ih ih' => exact fun N κ => (ih N κ).trans (ih' N κ)
  exact fun h => not_freeRel_twoGenWhisker (key _ _ h)

/-- The generating relations need not be symmetric: the symmetric closure is part of the
identification of `F(P)`, not of the data. -/
theorem SymmetricMonoidalPresentation.exists_rel_not_rel_symm :
    ∃ (P : SymmetricMonoidalPresentation.{u}) (a b : FreeMonoidalCategory P.gen₀)
      (f g : BinarySentence P.gen₁ a b) (p q : Paragraph P.gen₂ f g), P.rel p q ∧ ¬ P.rel q p :=
  ⟨twoGenPresentation, _, _, _, _, _, _, TwoGenRel.mk, fun h => by cases h⟩

/-- The generating relations need not be closed under horizontal composition with a fixed
paragraph: that closure is part of the identification of `F(P)`, not of the data. -/
theorem SymmetricMonoidalPresentation.exists_rel_not_rel_hcomp :
    ∃ (P : SymmetricMonoidalPresentation.{u}) (a b c : FreeMonoidalCategory P.gen₀)
      (f g : BinarySentence P.gen₁ b c) (f' g' : BinarySentence P.gen₁ a b)
      (p q : Paragraph P.gen₂ f g) (r : Paragraph P.gen₂ f' g'),
      P.rel p q ∧ ¬ P.rel (.single (.hcomp p r)) (.single (.hcomp q r)) :=
  ⟨twoGenPresentation, _, _, _, _, _, _, _, _, _, _, TwoGenRel.mk, not_rel_twoGenWhisker⟩

/-- Degenerate row: a choice of adjoint inverses in the one-object model sending every `x*` to
`true`. Every invertible 2-cell is `true`, so the triangles hold by `iso_eq`; only the field `inv`
is in earnest (`I_1* ≠ 𝟙`). -/
def PresentationSanity.twistedInverses {G₀ : Type u} (o : G₀ → boolModel.{u}.carrier) :
    boolModel.InverseChoice o where
  inv _ := ⟨true⟩
  unit _ := iso₂ _ _
  counit _ := iso₂ _ _
  left_triangle _ := iso_eq _ _

/-- The formal inverse `I_1*` need not evaluate to `𝟙`: in the model, with a choice of adjoint
inverses, `I_1` and `I_1*` have different values (so sentences can be evaluated injectively). -/
theorem SymmetricMonoidalBicat.exists_evalSentence_id_ne_symInv :
    ∃ (N : SymmetricMonoidalBicat.{u, u, u}) (o : PEmpty.{u + 1} → N.carrier)
      (ι : N.InverseChoice o),
      N.evalSentence o ι (G₁ := fun _ _ => PEmpty.{u + 1}) (fun e => PEmpty.elim e)
          (.word (.sym (.id .unit))) ≠
        N.evalSentence o ι (fun e => PEmpty.elim e) (.word (.symInv (.id .unit))) :=
  ⟨boolModel, PEmpty.elim, twistedInverses _, fun h => Bool.noConfusion (congrArg Cell₁.val h)⟩

universe w' v' u'

/-- Whiskering on the left with a 1-cell which has an inverse up to an invertible 2-cell is
injective on 2-cells. -/
theorem PresentationSanity.whiskerLeft_injective {B : Type*} [Bicategory B] {a b c : B}
    {e : a ⟶ b} {e' : b ⟶ a} (ε : e' ≫ e ≅ 𝟙 b) {f g : b ⟶ c} {η η' : f ⟶ g}
    (h : e ◁ η = e ◁ η') : η = η' := by
  have key : ∀ θ : f ⟶ g, θ = (λ_ f).inv ≫ ε.inv ▷ f ≫ (α_ e' e f).hom ≫ e' ◁ (e ◁ θ) ≫
      (α_ e' e g).inv ≫ ε.hom ▷ g ≫ (λ_ g).hom := by
    intro θ
    rw [← comp_whiskerLeft_assoc, ← whisker_exchange_assoc]
    simp
  rw [key η, key η', h]

/-- The step on which the universal property of the quotient `M → M/R` rests (Proposition
2.74): a monoidal homomorphism `H` out of `M` which gives the two 2-morphisms of every
generating relation the same image gives the same image to any two 2-morphisms that the
congruence generated by `R` relates. The closure under the tensor product uses the naturality
of the tensor comparison `χ` of `H`, whose components are equivalences. -/
theorem SymmetricMonoidalBicat.TwoCellCongr.map₂_eq {M : SymmetricMonoidalBicat.{w, v, u}}
    {S : SymmetricMonoidalBicat.{w', v', u'}}
    {R : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → (f ⟶ g) → Prop}
    (H : MonoidalHomomorphismData M.unit S.unit)
    (hR : ∀ {a b : M.carrier} {f g : a ⟶ b} (θ θ' : f ⟶ g), R θ θ' → H.map₂ θ = H.map₂ θ')
    {a b : M.carrier} {f g : a ⟶ b} {θ θ' : f ⟶ g} (h : M.TwoCellCongr R θ θ') :
    H.map₂ θ = H.map₂ θ' := by
  induction h with
  | of h => exact hR _ _ h
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp η ζ _ ih => simp only [PrelaxFunctor.map₂_comp, ih]
  | hcompLeft ζ _ ih =>
    simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right, ih]
  | hcompRight η _ ih =>
    simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, ih]
  | @tensorLeft a b a' b' f f' g g' θ θ' ζ _ ih =>
    refine whiskerLeft_injective (Equivalence.appEquivalence H.χ (a, a')).counit ?_
    have e₁ := H.χ.hom.naturality_naturality
      (show ((f, g) : (a, a') ⟶ (b, b')) ⟶ (f', g') from (θ, ζ))
    have e₂ := H.χ.hom.naturality_naturality
      (show ((f, g) : (a, a') ⟶ (b, b')) ⟶ (f', g') from (θ', ζ))
    have e₃ : ((H.toPseudofunctor.prod H.toPseudofunctor).comp S.tensor.tensor).map₂
          (show ((f, g) : (a, a') ⟶ (b, b')) ⟶ (f', g') from (θ, ζ)) =
        ((H.toPseudofunctor.prod H.toPseudofunctor).comp S.tensor.tensor).map₂
          (show ((f, g) : (a, a') ⟶ (b, b')) ⟶ (f', g') from (θ', ζ)) :=
      congrArg (fun t => S.tensor.tensor.map₂
        (show ((H.map f, H.map g) : (H.obj a, H.obj a') ⟶ (H.obj b, H.obj b')) ⟶
          (H.map f', H.map g') from (t, H.map₂ ζ))) ih
    rw [e₃, e₂] at e₁
    exact (Iso.cancel_iso_hom_left _ _ _).1 e₁.symm
  | @tensorRight a b a' b' f f' g g' η θ θ' _ ih =>
    refine whiskerLeft_injective (Equivalence.appEquivalence H.χ (a, a')).counit ?_
    have e₁ := H.χ.hom.naturality_naturality
      (show ((f, g) : (a, a') ⟶ (b, b')) ⟶ (f', g') from (η, θ))
    have e₂ := H.χ.hom.naturality_naturality
      (show ((f, g) : (a, a') ⟶ (b, b')) ⟶ (f', g') from (η, θ'))
    have e₃ : ((H.toPseudofunctor.prod H.toPseudofunctor).comp S.tensor.tensor).map₂
          (show ((f, g) : (a, a') ⟶ (b, b')) ⟶ (f', g') from (η, θ)) =
        ((H.toPseudofunctor.prod H.toPseudofunctor).comp S.tensor.tensor).map₂
          (show ((f, g) : (a, a') ⟶ (b, b')) ⟶ (f', g') from (η, θ')) :=
      congrArg (fun t => S.tensor.tensor.map₂
        (show ((H.map f, H.map g) : (H.obj a, H.obj a') ⟶ (H.obj b, H.obj b')) ⟶
          (H.map f', H.map g') from (H.map₂ η, t))) ih
    rw [e₃, e₂] at e₁
    exact (Iso.cancel_iso_hom_left _ _ _).1 e₁.symm

/-- The 2-morphism part of the universal property of the quotient (Proposition 2.74): a monoidal
homomorphism out of `M` which respects the generating relations is well defined on the
2-morphisms of `M/R`: 2-morphisms with the same image in `M/R` have the same image under it. -/
theorem SymmetricMonoidalBicat.QuotientBy.map₂_eq_of_proj_eq
    {M : SymmetricMonoidalBicat.{w, v, u}} {S : SymmetricMonoidalBicat.{w', v', u'}}
    {R : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → (f ⟶ g) → Prop} (Q : M.QuotientBy R)
    (H : MonoidalHomomorphismData M.unit S.unit)
    (hR : ∀ {a b : M.carrier} {f g : a ⟶ b} (θ θ' : f ⟶ g), R θ θ' → H.map₂ θ = H.map₂ θ')
    {a b : M.carrier} {f g : a ⟶ b} {θ θ' : f ⟶ g} (h : Q.proj.map₂ θ = Q.proj.map₂ θ') :
    H.map₂ θ = H.map₂ θ' :=
  TwoCellCongr.map₂_eq H hR ((Q.map₂_eq_iff θ θ').1 h)

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory.PresentationSanity

/-- Helper model: one object. -/
def PairModel : Type u := PUnit.{u + 1}

/-- 1-cells of the pair model, booleans. -/
structure PCell₁ : Type u where
  /-- The value. -/
  val : Bool

/-- 2-cells of the pair model, pairs of booleans under `&&`. -/
@[ext] structure PCell₂ : Type u where
  /-- The first coordinate, kept by the quotient. -/
  val : Bool
  /-- The second coordinate, forgotten by the quotient. -/
  aux : Bool

instance : Category.{u} PCell₁.{u} where
  Hom _ _ := PCell₂.{u}
  id _ := ⟨true, true⟩
  comp x y := ⟨x.val && y.val, x.aux && y.aux⟩
  id_comp _ := rfl
  comp_id _ := PCell₂.ext (Bool.and_true _) (Bool.and_true _)
  assoc _ _ _ := PCell₂.ext (Bool.and_assoc _ _ _) (Bool.and_assoc _ _ _)

/-- Right unit law for 2-cells of the pair model, reversed. -/
theorem pcomp_id₂ {f g : PCell₁.{u}} (x : f ⟶ g) : x = x ≫ 𝟙 g := (Category.comp_id x).symm

instance : Bicategory.{u, u} PairModel.{u} where
  Hom _ _ := PCell₁.{u}
  id _ := ⟨false⟩
  comp f g := ⟨f.val || g.val⟩
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := ⟨PCell₂.mk true true, PCell₂.mk true true, rfl, rfl⟩
  leftUnitor _ := ⟨PCell₂.mk true true, PCell₂.mk true true, rfl, rfl⟩
  rightUnitor _ := ⟨PCell₂.mk true true, PCell₂.mk true true, rfl, rfl⟩
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := pcomp_id₂ η
  comp_whiskerLeft _ _ _ _ η := pcomp_id₂ η
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := pcomp_id₂ η
  whiskerRight_comp η _ _ := pcomp_id₂ η
  whisker_assoc _ _ _ η _ := pcomp_id₂ η
  whisker_exchange η θ := PCell₂.ext (Bool.and_comm _ _) (Bool.and_comm _ _)
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- In the pair model every invertible 2-cell is `(true, true)`. -/
theorem piso_hom {a b : PairModel.{u}} {f g : a ⟶ b} (e : f ≅ g) :
    e.hom = PCell₂.mk true true := by
  have h : (PCell₂.val e.hom && PCell₂.val e.inv) = true := congrArg PCell₂.val e.hom_inv_id
  have h' : (PCell₂.aux e.hom && PCell₂.aux e.inv) = true := congrArg PCell₂.aux e.hom_inv_id
  simp only [Bool.and_eq_true] at h h'
  exact PCell₂.ext h.1 h'.1

/-- The invertible 2-cell `(true, true)` of the pair model. -/
def piso₂ {a b : PairModel.{u}} (f g : a ⟶ b) : f ≅ g :=
  ⟨PCell₂.mk true true, PCell₂.mk true true, rfl, rfl⟩

/-- Any two invertible 2-cells of the pair model between the same 1-cells are equal. -/
theorem piso_eq {a b : PairModel.{u}} {f g : a ⟶ b} (e e' : f ≅ g) : e = e' :=
  Iso.ext ((piso_hom e).trans (piso_hom e').symm)

/-- Strong transformations into the pair model, for pseudofunctors with equal actions on
2-cells. -/
def pairTrans {B : Type*} [Bicategory B] (F G : B ⥤ᵖ PairModel.{u})
    (h : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g),
      PCell₂.val (F.map₂ η) = PCell₂.val (G.map₂ η) ∧
        PCell₂.aux (F.map₂ η) = PCell₂.aux (G.map₂ η)) :
    F ⟶ G where
  app _ := ⟨false⟩
  naturality _ := piso₂ _ _
  naturality_naturality η := PCell₂.ext
    (show (PCell₂.val (F.map₂ η) && true) = PCell₂.val (G.map₂ η) from
      (Bool.and_true _).trans (h η).1)
    (show (PCell₂.aux (F.map₂ η) && true) = PCell₂.aux (G.map₂ η) from
      (Bool.and_true _).trans (h η).2)
  naturality_id _ := PCell₂.ext
    (show (true && PCell₂.val (G.mapId _).hom) = (PCell₂.val (F.mapId _).hom && true) by
      simp only [piso_hom])
    (show (true && PCell₂.aux (G.mapId _).hom) = (PCell₂.aux (F.mapId _).hom && true) by
      simp only [piso_hom])
  naturality_comp _ _ := PCell₂.ext
    (show (true && PCell₂.val (G.mapComp _ _).hom) = (PCell₂.val (F.mapComp _ _).hom && true) by
      simp only [piso_hom])
    (show (true && PCell₂.aux (G.mapComp _ _).hom) = (PCell₂.aux (F.mapComp _ _).hom && true) by
      simp only [piso_hom])

/-- Any two strong transformations into the pair model are isomorphic. -/
def pairModIso {B : Type*} [Bicategory B] {F G : B ⥤ᵖ PairModel.{u}} (η θ : F ⟶ G) : η ≅ θ :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => piso₂ _ _) (fun _ => PCell₂.ext
    (show (true && PCell₂.val (θ.naturality _).hom) = (PCell₂.val (η.naturality _).hom && true) by
      simp only [piso_hom])
    (show (true && PCell₂.aux (θ.naturality _).hom) = (PCell₂.aux (η.naturality _).hom && true) by
      simp only [piso_hom]))

/-- Equivalences of pseudofunctors into the pair model with equal actions on 2-cells. -/
def pairEquiv {B : Type*} [Bicategory B] (F G : B ⥤ᵖ PairModel.{u})
    (h : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g),
      PCell₂.val (F.map₂ η) = PCell₂.val (G.map₂ η) ∧
        PCell₂.aux (F.map₂ η) = PCell₂.aux (G.map₂ η)) :
    F ≌ G :=
  Equivalence.mkOfAdjointifyCounit (f := pairTrans F G h)
    (g := pairTrans G F fun η => ⟨(h η).1.symm, (h η).2.symm⟩) (pairModIso _ _) (pairModIso _ _)

/-- Interchange of `&&`. -/
theorem and_and_and_comm' (a b c d : Bool) : ((a && b) && (c && d)) = ((a && c) && (b && d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- The tensor of the pair model: `∨` on 1-cells, `∧` on 2-cells. -/
def pairTensor : PairModel.{u} × PairModel.{u} ⥤ᵖ PairModel.{u} where
  obj _ := PUnit.unit
  map f := ⟨f.1.val || f.2.val⟩
  map₂ η := PCell₂.mk (η.1.val && η.2.val) (η.1.aux && η.2.aux)
  mapId _ := piso₂ _ _
  mapComp _ _ := piso₂ _ _
  map₂_id _ := rfl
  map₂_comp _ _ := PCell₂.ext (and_and_and_comm' _ _ _ _) (and_and_and_comm' _ _ _ _)
  map₂_whisker_left := by intros; exact pcomp_id₂ _
  map₂_whisker_right := by intros; exact pcomp_id₂ _
  map₂_associator _ _ _ := rfl
  map₂_left_unitor _ := rfl
  map₂_right_unitor _ := rfl

/-- The associator of the pair model. -/
def pairS : TensorAssociator PairModel.{u} :=
  ⟨pairTensor, pairEquiv _ _ fun _ => ⟨Bool.and_assoc _ _ _, Bool.and_assoc _ _ _⟩⟩

/-- The pentagonator of the pair model. -/
def pairπ : Pentagonator pairS.{u} := ⟨fun _ _ _ _ => piso₂ _ _, fun _ _ _ _ => rfl⟩

/-- The associahedron condition holds in the pair model. -/
theorem pairπ_associahedron : pairπ.{u}.Associahedron := fun _ _ _ _ _ => rfl

/-- The unit and unitors of the pair model. -/
def pairU : TensorUnit pairS.{u} :=
  ⟨PUnit.unit, pairEquiv _ _ fun _ => ⟨rfl, rfl⟩,
    pairEquiv _ _ fun _ => ⟨Bool.and_true _, Bool.and_true _⟩⟩

/-- The 2-unitors of the pair model. -/
def pairν : TwoUnitors pairU.{u} :=
  ⟨fun _ _ => piso₂ _ _, fun _ _ => rfl, fun _ _ => piso₂ _ _, fun _ _ => rfl,
    fun _ _ => piso₂ _ _, fun _ _ => rfl⟩

/-- The symmetric monoidal structure of the pair model. -/
def pairSm : SymmetricMonoidalBicategory pairS.{u} pairπ pairπ_associahedron pairU pairν :=
  ⟨⟨⟨pairEquiv _ _ fun _ => ⟨Bool.and_comm _ _, Bool.and_comm _ _⟩,
    ⟨fun _ _ _ => piso₂ _ _, fun _ _ _ => rfl, fun _ _ _ => piso₂ _ _, fun _ _ _ => rfl⟩,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩,
    ⟨fun _ _ => piso₂ _ _, fun _ _ => rfl⟩, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ => rfl⟩

/-- The pair model as a bundled symmetric monoidal bicategory. -/
abbrev pairModel : SymmetricMonoidalBicat.{u, u, u} :=
  ⟨PairModel, pairS, pairπ, pairπ_associahedron, pairU, ⟨pairν, fun _ _ _ => rfl,
    fun _ _ _ => rfl⟩, pairSm⟩

/-- The pseudofunctor forgetting the second coordinate of 2-cells. -/
def pairProjFunctor : PairModel.{u} ⥤ᵖ BoolModel.{u} where
  obj _ := PUnit.unit
  map f := ⟨PCell₁.val f⟩
  map₂ η := Cell₂.mk (PCell₂.val η)
  mapId _ := iso₂ _ _
  mapComp _ _ := iso₂ _ _
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left := by intros; exact comp_id₂ _
  map₂_whisker_right := by intros; exact comp_id₂ _
  map₂_associator _ _ _ := rfl
  map₂_left_unitor _ := rfl
  map₂_right_unitor _ := rfl

/-- The quotient homomorphism from the pair model onto the model. -/
def pairProj : SymmetricMonoidalHomomorphismData pairModel.{u}.str boolModel.{u}.str where
  toPseudofunctor := pairProjFunctor
  χ := modelEquiv _ _ fun _ => rfl
  ι := ⟨⟨false⟩, ⟨false⟩, iso₂ _ _, iso₂ _ _, iso_eq _ _⟩
  ω _ _ _ := iso₂ _ _
  ω_naturality _ _ _ := rfl
  γ _ := iso₂ _ _
  γ_naturality _ := rfl
  δ _ := iso₂ _ _
  δ_naturality _ := rfl
  u _ _ := iso₂ _ _
  u_naturality _ _ := rfl
  sha1 _ _ := hom₂_ext (by
    simp only [val_comp, val_whiskerRight, iso_hom_val, Bool.and_self, val_whiskerLeft,
      iso_inv_val, Bool.and_true, Bool.true_and]
    exact (congrArg PCell₂.val (piso_hom _)).symm)

/-- The quotient homomorphism is strict. -/
theorem pairProj_isStrict : (pairProj.{u}).IsStrict where
  mapId_eq _ := ⟨rfl, iso_eq _ _⟩
  mapComp_eq _ _ := ⟨rfl, iso_eq _ _⟩
  tensor_obj _ _ := rfl
  χ_app _ _ := rfl
  χ_naturality _ _ := ⟨rfl, iso_eq _ _⟩
  unit_obj := rfl
  ι_hom := rfl
  u_eq _ _ := ⟨rfl, iso_eq _ _⟩
  ω_eq _ _ _ := ⟨rfl, iso_eq _ _⟩
  γ_eq _ := ⟨rfl, iso_eq _ _⟩
  δ_eq _ := ⟨rfl, iso_eq _ _⟩

/-- The generating relations, each 2-cell `(v, false)` of the pair model related to
`(v, true)`. -/
def pairRel {a b : PairModel.{u}} {f g : a ⟶ b} (θ θ' : f ⟶ g) : Prop :=
  PCell₂.val θ = PCell₂.val θ' ∧ PCell₂.aux θ = false ∧ PCell₂.aux θ' = true

/-- The congruence generated by `pairRel` identifies exactly the 2-cells with the same first
coordinate. -/
theorem twoCellCongr_pairRel_iff {a b : pairModel.{u}.carrier} {f g : a ⟶ b} (θ θ' : f ⟶ g) :
    pairModel.TwoCellCongr pairRel θ θ' ↔ PCell₂.val θ = PCell₂.val θ' := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | of h => exact h.1
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
    | comp η ζ _ ih => exact congrArg (fun v => PCell₂.val η && (v && PCell₂.val ζ)) ih
    | hcompLeft ζ _ ih => exact congrArg (· && PCell₂.val ζ) ih
    | hcompRight η _ ih => exact congrArg (PCell₂.val η && ·) ih
    | tensorLeft ζ _ ih => exact congrArg (· && PCell₂.val ζ) ih
    | tensorRight η _ ih => exact congrArg (PCell₂.val η && ·) ih
  · obtain ⟨v, x⟩ := θ
    obtain ⟨v', y⟩ := θ'
    obtain rfl : v = v' := h
    cases x <;> cases y
    · exact .refl _
    · exact .of ⟨rfl, rfl, rfl⟩
    · exact .symm (.of ⟨rfl, rfl, rfl⟩)
    · exact .refl _

/-- The quotient of the pair model by `pairRel`: the model, the quotient map forgetting the
second coordinate of 2-cells. A proper quotient (`pairModelQuotient_map₂`): the 2-cells
`Bool × Bool` of the pair model are identified along their second coordinate onto the 2-cells
`Bool` of the model.
Catalogue: qt-def-quotient-of-a-symmetric-monoidal-bicategory-by-a-set-of-gene. -/
def pairModelQuotient : SymmetricMonoidalBicat.QuotientBy pairModel.{u} pairRel where
  quotient := boolModel
  proj := pairProj
  isStrict := pairProj_isStrict
  obj_bijective := ⟨fun _ _ _ => rfl, fun x => ⟨x, rfl⟩⟩
  map_bijective _ _ := ⟨fun ⟨_⟩ ⟨_⟩ h => congrArg PCell₁.mk (congrArg Cell₁.val h),
    fun ⟨x⟩ => ⟨⟨x⟩, rfl⟩⟩
  map₂_surjective _ _ θ := ⟨PCell₂.mk (Cell₂.val θ) true, rfl⟩
  map₂_eq_iff θ θ' := ⟨fun h => (twoCellCongr_pairRel_iff θ θ').2 (congrArg Cell₂.val h),
    fun h => congrArg Cell₂.mk ((twoCellCongr_pairRel_iff θ θ').1 h)⟩
  map₂_pentagonator _ _ _ _ := HEq.rfl
  map₂_leftApp _ _ := HEq.rfl
  map₂_middleApp _ _ := HEq.rfl
  map₂_rightApp _ _ := HEq.rfl
  map₂_hexR _ _ _ := HEq.rfl
  map₂_hexS _ _ _ := HEq.rfl
  map_assocInvApp _ _ _ := HEq.rfl
  map₂_assocUnit _ _ _ := HEq.rfl
  map₂_assocCounit _ _ _ := HEq.rfl
  map_leftUnitorInv _ := HEq.rfl
  map₂_leftUnitorUnit _ := HEq.rfl
  map₂_leftUnitorCounit _ := HEq.rfl
  map_rightUnitorInv _ := HEq.rfl
  map₂_rightUnitorUnit _ := HEq.rfl
  map₂_rightUnitorCounit _ := HEq.rfl
  map_bInvApp _ _ := HEq.rfl
  map₂_braidingUnit _ _ := HEq.rfl
  map₂_braidingCounit _ _ := HEq.rfl

/-- The object of the pair model. -/
def pairPt : PairModel.{u} := PUnit.unit

/-- The 2-cell `(v, x)` of the pair model between identities. -/
def pairCell (v x : Bool) : 𝟙 pairPt.{u} ⟶ 𝟙 pairPt.{u} := PCell₂.mk v x

/-- The quotient is proper: it identifies the distinct 2-cells `(true, false)` and
`(true, true)` of `𝟙`, but not `(false, true)` and `(true, true)`. -/
theorem pairModelQuotient_map₂ :
    pairModelQuotient.{u}.proj.map₂ (pairCell true false) =
        pairModelQuotient.proj.map₂ (pairCell true true) ∧
      pairCell.{u} true false ≠ pairCell true true ∧
      pairModelQuotient.{u}.proj.map₂ (pairCell false true) ≠
        pairModelQuotient.proj.map₂ (pairCell true true) :=
  ⟨rfl, fun h => Bool.noConfusion (congrArg PCell₂.aux h),
    fun h => Bool.noConfusion (congrArg Cell₂.val h)⟩

/-- The quotient map of the pair model carries its pentagonator to the pentagonator of the
quotient at the image objects (`QuotientBy.map₂_pentagonator`, proved from the two models). -/
theorem pairModelQuotient_map₂_pentagonator :
    HEq (pairModelQuotient.{u}.proj.map₂ (pairModel.pentagonator.app pairPt pairPt pairPt
        pairPt).hom)
      (pairModelQuotient.{u}.quotient.pentagonator.app (pairProj.obj pairPt)
        (pairProj.obj pairPt) (pairProj.obj pairPt) (pairProj.obj pairPt)).hom :=
  HEq.rfl

end CategoryTheory.Bicategory.PresentationSanity

namespace CategoryTheory.Bicategory.PresentationSanity

/-- Addition in `ℤ/2` on `Bool`, by cases on the first argument. -/
def bxor : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

/-- `bxor b false = b`. -/
theorem bxor_false (b : Bool) : bxor b false = b := by cases b <;> rfl

/-- `bxor b b = false`. -/
theorem bxor_self (b : Bool) : bxor b b = false := by cases b <;> rfl

/-- Helper model: one object. -/
def XorModel : Type u := PUnit.{u + 1}

/-- The one 1-cell of the xor model. -/
structure XCell₁ : Type u where
  /-- The 1-cell. -/
  mk ::

/-- 2-cells of the xor model, booleans under `xor` (the group `ℤ/2`). -/
@[ext] structure XCell₂ : Type u where
  /-- The value. -/
  val : Bool

instance : Category.{u} XCell₁.{u} where
  Hom _ _ := XCell₂.{u}
  id _ := XCell₂.mk false
  comp x y := XCell₂.mk (bxor x.val y.val)
  id_comp _ := rfl
  comp_id x := XCell₂.ext (bxor_false x.val)
  assoc x y z := by
    cases x with | mk x => cases y with | mk y => cases z with | mk z =>
      cases x <;> cases y <;> cases z <;> rfl

/-- Right unit law for 2-cells of the xor model, reversed. -/
theorem xcomp_id₂ {f g : XCell₁.{u}} (x : f ⟶ g) : x = x ≫ 𝟙 g := (Category.comp_id x).symm

instance : Bicategory.{u, u} XorModel.{u} where
  Hom _ _ := XCell₁.{u}
  id _ := ⟨⟩
  comp _ _ := ⟨⟩
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := ⟨XCell₂.mk false, XCell₂.mk false, rfl, rfl⟩
  leftUnitor _ := ⟨XCell₂.mk false, XCell₂.mk false, rfl, rfl⟩
  rightUnitor _ := ⟨XCell₂.mk false, XCell₂.mk false, rfl, rfl⟩
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := xcomp_id₂ η
  comp_whiskerLeft _ _ _ _ η := xcomp_id₂ η
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := xcomp_id₂ η
  whiskerRight_comp η _ _ := xcomp_id₂ η
  whisker_assoc _ _ _ η _ := xcomp_id₂ η
  whisker_exchange η θ := by
    cases η with | mk x => cases θ with | mk y => cases x <;> cases y <;> rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- The invertible 2-cell `b` of the xor model (its own inverse). -/
def xiso {a b : XorModel.{u}} (f g : a ⟶ b) (v : Bool) : f ≅ g :=
  ⟨XCell₂.mk v, XCell₂.mk v, XCell₂.ext (bxor_self v), XCell₂.ext (bxor_self v)⟩

/-- A pseudofunctor into the xor model is flat if its unit and composition cells are
trivial. -/
def XFlat {B : Type*} [Bicategory B] (F : B ⥤ᵖ XorModel.{u}) : Prop :=
  (∀ a, XCell₂.val (F.mapId a).hom = false) ∧
    ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), XCell₂.val (F.mapComp f g).hom = false

/-- Strong transformations between flat pseudofunctors into the xor model with equal actions on
2-cells. -/
def xorTrans {B : Type*} [Bicategory B] (F G : B ⥤ᵖ XorModel.{u}) (hF : XFlat F) (hG : XFlat G)
    (h : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), XCell₂.val (F.map₂ η) = XCell₂.val (G.map₂ η)) :
    F ⟶ G where
  app _ := ⟨⟩
  naturality _ := xiso _ _ false
  naturality_naturality η := XCell₂.ext ((bxor_false _).trans (h η))
  naturality_id a := XCell₂.ext (by
    show XCell₂.val (G.mapId a).hom = bxor (XCell₂.val (F.mapId a).hom) false
    rw [hF.1, hG.1]; rfl)
  naturality_comp f g := XCell₂.ext (by
    show XCell₂.val (G.mapComp f g).hom = bxor (XCell₂.val (F.mapComp f g).hom) false
    rw [hF.2, hG.2]; rfl)

/-- Isomorphic strong transformations into the xor model, both with trivial naturality
cells. -/
def xorModIso {B : Type*} [Bicategory B] {F G : B ⥤ᵖ XorModel.{u}} (η θ : F ⟶ G)
    (hη : ∀ {a b : B} (f : a ⟶ b), XCell₂.val (η.naturality f).hom = false)
    (hθ : ∀ {a b : B} (f : a ⟶ b), XCell₂.val (θ.naturality f).hom = false) : η ≅ θ :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => xiso _ _ false) (fun f => XCell₂.ext (by
    show XCell₂.val (θ.naturality f).hom = bxor (XCell₂.val (η.naturality f).hom) false
    rw [hη, hθ]; rfl))

/-- Equivalences of flat pseudofunctors into the xor model with equal actions on 2-cells. -/
def xorEquiv {B : Type*} [Bicategory B] (F G : B ⥤ᵖ XorModel.{u}) (hF : XFlat F) (hG : XFlat G)
    (h : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), XCell₂.val (F.map₂ η) = XCell₂.val (G.map₂ η)) :
    F ≌ G :=
  Equivalence.mkOfAdjointifyCounit (f := xorTrans F G hF hG h)
    (g := xorTrans G F hG hF fun η => (h η).symm)
    (xorModIso _ _ (fun _ => rfl) (fun _ => rfl)) (xorModIso _ _ (fun _ => rfl) (fun _ => rfl))

/-- The tensor of the xor model: `xor` on 2-cells. -/
def xorTensor : XorModel.{u} × XorModel.{u} ⥤ᵖ XorModel.{u} where
  obj _ := PUnit.unit
  map _ := ⟨⟩
  map₂ η := XCell₂.mk (bxor η.1.val η.2.val)
  mapId _ := xiso _ _ false
  mapComp _ _ := xiso _ _ false
  map₂_id _ := rfl
  map₂_comp := by
    intros _ _ _ _ _ η θ
    obtain ⟨⟨a⟩, ⟨b⟩⟩ := η; obtain ⟨⟨c⟩, ⟨d⟩⟩ := θ
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  map₂_whisker_left := by
    intros _ _ _ _ _ _ η
    obtain ⟨⟨a⟩, ⟨b⟩⟩ := η; cases a <;> cases b <;> rfl
  map₂_whisker_right := by
    intros _ _ _ _ _ η _
    obtain ⟨⟨a⟩, ⟨b⟩⟩ := η; cases a <;> cases b <;> rfl
  map₂_associator _ _ _ := rfl
  map₂_left_unitor _ := rfl
  map₂_right_unitor _ := rfl

/-- The associator of the xor model. -/
def xorS : TensorAssociator XorModel.{u} :=
  ⟨xorTensor, xorEquiv _ _ ⟨fun _ => rfl, fun _ _ => rfl⟩ ⟨fun _ => rfl, fun _ _ => rfl⟩
    fun η => by obtain ⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨c⟩⟩ := η; cases a <;> cases b <;> cases c <;> rfl⟩

/-- The pentagonator of the xor model. -/
def xorπ : Pentagonator xorS.{u} := ⟨fun _ _ _ _ => xiso _ _ false, fun _ _ _ _ => rfl⟩

/-- The associahedron axiom holds in the xor model. -/
theorem xorπ_associahedron : xorπ.{u}.Associahedron := fun _ _ _ _ _ => rfl

/-- The unit and unitors of the xor model. -/
def xorU : TensorUnit xorS.{u} :=
  ⟨PUnit.unit,
    xorEquiv _ _ ⟨fun _ => rfl, fun _ _ => rfl⟩ ⟨fun _ => rfl, fun _ _ => rfl⟩
      fun η => by obtain ⟨a⟩ := η; cases a <;> rfl,
    xorEquiv _ _ ⟨fun _ => rfl, fun _ _ => rfl⟩ ⟨fun _ => rfl, fun _ _ => rfl⟩
      fun η => by obtain ⟨a⟩ := η; cases a <;> rfl⟩

/-- The 2-unitors of the xor model. -/
def xorν : TwoUnitors xorU.{u} :=
  ⟨fun _ _ => xiso _ _ false, fun _ _ => rfl, fun _ _ => xiso _ _ false, fun _ _ => rfl,
    fun _ _ => xiso _ _ false, fun _ _ => rfl⟩

/-- The symmetric monoidal structure of the xor model. -/
def xorSm : SymmetricMonoidalBicategory xorS.{u} xorπ xorπ_associahedron xorU xorν :=
  ⟨⟨⟨xorEquiv _ _ ⟨fun _ => rfl, fun _ _ => rfl⟩ ⟨fun _ => rfl, fun _ _ => rfl⟩
      (fun η => by obtain ⟨⟨a⟩, ⟨b⟩⟩ := η; cases a <;> cases b <;> rfl),
    ⟨fun _ _ _ => xiso _ _ false, fun _ _ _ => rfl, fun _ _ _ => xiso _ _ false,
      fun _ _ _ => rfl⟩,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩,
    ⟨fun _ _ => xiso _ _ false, fun _ _ => rfl⟩, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ => rfl⟩

/-- The xor model as a bundled symmetric monoidal bicategory. -/
abbrev xorModel : SymmetricMonoidalBicat.{u, u, u} :=
  ⟨XorModel, xorS, xorπ, xorπ_associahedron, xorU, ⟨xorν, fun _ _ _ => rfl,
    fun _ _ _ => rfl⟩, xorSm⟩

end CategoryTheory.Bicategory.PresentationSanity

namespace CategoryTheory.Bicategory

open PresentationSanity

/-- The zigzag paragraph `(ε_x ∗ id_x) ∘ a⁻¹ ∘ (id_x ∗ η_x) : x ∘ I_a ⇒ I_b ∘ x`. -/
def PresentationSanity.zig (G : SymmetricMonoidalComputad.{u}) {a b : FreeMonoidalCategory G.gen₀}
    (x : BinaryWord₁.Symbol G.gen₀ a b) :
    Paragraph G.gen₂ (BinarySentence.comp (.word (.sym x)) (.word (.sym (.id a))))
      (BinarySentence.comp (.word (.sym (.id b))) (.word (.sym x))) :=
  .cons (.hcomp (.single (.word (.sym (.counit x))))
      (.single (.word (.sym (.id (.word (.sym x)))))))
    (.cons (.word (.symInv (.assocComp (.word (.sym x)) (.word (.symInv x)) (.word (.sym x)))))
      (.single (.hcomp (.single (.word (.sym (.id (.word (.sym x))))))
        (.single (.word (.sym (.unit x)))))))

/-- The unitor paragraph `(ℓᶜ_x)⁻¹ ∘ rᶜ_x : x ∘ I_a ⇒ I_b ∘ x`. -/
def PresentationSanity.unitorPara (G : SymmetricMonoidalComputad.{u})
    {a b : FreeMonoidalCategory G.gen₀} (x : BinaryWord₁.Symbol G.gen₀ a b) :
    Paragraph G.gen₂ (BinarySentence.comp (.word (.sym x)) (.word (.sym (.id a))))
      (BinarySentence.comp (.word (.sym (.id b))) (.word (.sym x))) :=
  .cons (.word (.symInv (.leftUnitComp (.word (.sym x)))))
    (.single (.word (.sym (.rightUnitComp (.word (.sym x))))))

/-- The unit `η_x` and the counit `ε_x` of every structure 1-symbol `x` of Table 2.4 satisfy the
triangle identity in F(G): the zigzag of `x` is identified with `(ℓᶜ)⁻¹ ∘ rᶜ`. -/
theorem SymmetricMonoidalComputad.freeRel_zig (G : SymmetricMonoidalComputad.{u})
    {a b : FreeMonoidalCategory G.gen₀} (x : BinaryWord₁.Symbol G.gen₀ a b) :
    G.FreeRel (zig G x) (unitorPara G x) := by
  intro N κ
  have h := congrArg Iso.hom (κ.inverses.left_triangle x)
  simp only [leftZigzagIso, bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_assoc,
    Iso.trans_hom, whiskerRightIso_hom, Iso.refl_hom, whiskerRight_comp, id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id, whiskerLeftIso_hom, Iso.symm_hom] at h
  simp only [zig, unitorPara, SymmetricMonoidalBicat.Interpretation.evalParagraph,
    SymmetricMonoidalBicat.Interpretation.evalAtom, SymmetricMonoidalBicat.evalSymbol₂,
    SymmetricMonoidalBicat.evalSentence, Iso.refl_hom, Iso.symm_inv, whiskerLeft_id,
    id_whiskerRight, Category.comp_id, Category.id_comp, Category.assoc]
  exact h

/-- The loop `ε ∘ (ℓᶜ)⁻¹ ∘ rᶜ ∘ η : I_a ⇒ I_a* ∘ I_a ⇒ I_a* ⇒ I_a ∘ I_a* ⇒ I_a` made of the
unit `η` and the counit `ε` of the formal inverse of `I_a`. -/
def PresentationSanity.idLoop (G : SymmetricMonoidalComputad.{u})
    (a : FreeMonoidalCategory G.gen₀) :
    Paragraph G.gen₂ (BinarySentence.word (.sym (.id a))) (.word (.sym (.id a))) :=
  .cons (.word (.sym (.counit (.id a))))
    (.cons (.word (.symInv (.leftUnitComp (.word (.symInv (.id a))))))
      (.cons (.word (.sym (.rightUnitComp (.word (.symInv (.id a))))))
        (.single (.word (.sym (.unit (.id a)))))))

/-- If the 2-cells `η : 𝟙 ⟶ 𝟙 ≫ j` and `ε : j ≫ 𝟙 ⟶ 𝟙` satisfy the triangle identity, then the loop
`𝟙 ⟶ 𝟙 ≫ j ⟶ j ⟶ j ≫ 𝟙 ⟶ 𝟙` that they make is the identity. -/
theorem PresentationSanity.loop_eq_id {B : Type*} [Bicategory B] {a : B} {j : a ⟶ a}
    (η : 𝟙 a ⟶ 𝟙 a ≫ j) (ε : j ≫ 𝟙 a ⟶ 𝟙 a)
    (h : leftZigzag η ε = (λ_ _).hom ≫ (ρ_ _).inv) :
    ((η ≫ (λ_ j).hom) ≫ (ρ_ j).inv) ≫ ε = 𝟙 (𝟙 a) := by
  calc
    _ = (λ_ (𝟙 a)).inv ≫ leftZigzag η ε ≫ (λ_ (𝟙 a)).hom := by bicategory
    _ = 𝟙 (𝟙 a) := by rw [h]; bicategory

/-- The loop made of the unit and the counit of `I_a*` is the identity of `I_a` in F(G), also when
`G` has no generators at all. -/
theorem SymmetricMonoidalComputad.freeRel_idLoop (G : SymmetricMonoidalComputad.{u})
    (a : FreeMonoidalCategory G.gen₀) :
    G.FreeRel (idLoop G a) (.single (.word (.sym (.id (.word (.sym (.id a))))))) := fun _ κ =>
  loop_eq_id (κ.inverses.unit (.id a)).hom (κ.inverses.counit (.id a)).hom
    (congrArg Iso.hom (κ.inverses.left_triangle (.id a)))

end CategoryTheory.Bicategory

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.DualPairExample

/-- The generating objects of a dual pair: `L` and its dual `R`. -/
inductive DualObj : Type u
  | L
  | R

local notation "BW" => FreeMonoidalCategory DualObj

/-- The generating 1-morphisms: `ev : L ⊗ R → 1` and `coev : 1 → R ⊗ L`. -/
inductive DualGen₁ : FreeMonoidalCategory DualObj.{u} → FreeMonoidalCategory DualObj.{u} → Type u
  | ev : DualGen₁ ((FreeMonoidalCategory.of DualObj.L).tensor (.of DualObj.R)) .unit
  | coev : DualGen₁ .unit ((FreeMonoidalCategory.of DualObj.R).tensor (.of DualObj.L))

local notation "BS" => BinarySentence DualGen₁

/-- The identity sentence `I_a`. -/
def idS (a : BW) : BS a a := .word (.sym (.id a))

/-- The zigzag sentence `ℓ_L ∘ (ev ⊗ I_L) ∘ α*_{L,R,L} ∘ (I_L ⊗ coev) ∘ r_L : L → L`. -/
def zigL : BS (.of DualObj.L) (.of DualObj.L) :=
  .comp (.word (.sym (.leftUnitor (.of DualObj.L))))
    (.comp (.tensor (.word (.gen .ev)) (idS (.of DualObj.L)))
      (.comp (.word (.symInv (.assoc (.of DualObj.L) (.of DualObj.R) (.of DualObj.L))))
        (.comp (.tensor (idS (.of DualObj.L)) (.word (.gen .coev)))
          (.word (.sym (.rightUnitor (.of DualObj.L)))))))

/-- The zigzag sentence `r*_R ∘ (I_R ⊗ ev) ∘ α_{R,L,R} ∘ (coev ⊗ I_R) ∘ ℓ*_R : R → R`. -/
def zigR : BS (.of DualObj.R) (.of DualObj.R) :=
  .comp (.word (.symInv (.rightUnitor (.of DualObj.R))))
    (.comp (.tensor (idS (.of DualObj.R)) (.word (.gen .ev)))
      (.comp (.word (.sym (.assoc (.of DualObj.R) (.of DualObj.L) (.of DualObj.R))))
        (.comp (.tensor (.word (.gen .coev)) (idS (.of DualObj.R)))
          (.word (.symInv (.leftUnitor (.of DualObj.R)))))))

/-- The generating 2-morphisms: the cusps `α : zigL ⇒ I_L`, `β : zigR ⇒ I_R` and their
inverses. -/
inductive DualGen₂ : {a b : FreeMonoidalCategory DualObj.{u}} → BS a b → BS a b → Type u
  | cuspL : DualGen₂ zigL (idS _)
  | cuspLInv : DualGen₂ (idS _) zigL
  | cuspR : DualGen₂ zigR (idS _)
  | cuspRInv : DualGen₂ (idS _) zigR

/-- The one-atom paragraph of a generating 2-morphism. -/
def genP {a b : BW} {f g : BS a b} (e : DualGen₂ f g) : Paragraph @DualGen₂ f g :=
  .single (.word (.gen e))

/-- The identity paragraph `id_f`. -/
def idP {a b : BW} (f : BS a b) : Paragraph @DualGen₂ f f :=
  .single (.word (.sym (.id f)))

/-- The generating relations: the cusps are invertible, `α⁻¹ ∘ α = id`, `α ∘ α⁻¹ = id`, and the
same for `β`. -/
inductive DualRel : {a b : FreeMonoidalCategory DualObj.{u}} → {f g : BS a b} →
    Paragraph @DualGen₂ f g → Paragraph @DualGen₂ f g → Prop
  | cuspL_inv_cuspL : DualRel ((genP .cuspLInv).append (genP .cuspL)) (idP zigL)
  | cuspL_cuspL_inv : DualRel ((genP .cuspL).append (genP .cuspLInv)) (idP (idS _))
  | cuspR_inv_cuspR : DualRel ((genP .cuspRInv).append (genP .cuspR)) (idP zigR)
  | cuspR_cuspR_inv : DualRel ((genP .cuspR).append (genP .cuspRInv)) (idP (idS _))

/-- The symmetric monoidal 2-computad of a dual pair: generating objects `L`, `R`, 1-morphisms
`ev`, `coev`, 2-morphisms the two cusps and their inverses.
See more: Pstrągowski, On dualizable objects in monoidal bicategories (dual pairs); Schommer-Pries,
Definition 2.72. -/
def dualPairComputad : SymmetricMonoidalComputad.{u} where
  gen₀ := DualObj
  gen₁ := DualGen₁
  gen₂ := @DualGen₂

/-- The symmetric monoidal presentation of the free symmetric monoidal bicategory on a dual pair
with invertible cusps: the 2-computad `dualPairComputad` with the four relations making the cusps
invertible (no swallowtail relations: the pair is not required to be coherent).
See more: Pstrągowski, On dualizable objects in monoidal bicategories (dual pairs); Schommer-Pries,
Definition 2.75. -/
def dualPairPresentation : SymmetricMonoidalPresentation.{u} where
  toSymmetricMonoidalComputad := dualPairComputad
  rel := @DualRel

end CategoryTheory.Bicategory.DualPairExample

namespace CategoryTheory.Bicategory.PresentationSanity

open DualPairExample
open Canon.Models.GradedIntBicat (GModel GCell₁ GCell₂ gradedModel deg val cell oneCell)

/-- The generating objects in the graded model: `L ↦ 1`, `R ↦ -1`. -/
def gradedObj : DualObj.{u} → gradedModel.{u}.carrier
  | .L => ⟨1⟩
  | .R => ⟨-1⟩

/-- The values of the generating 1-morphisms: `ev : 1 + (-1) → 0` of degree `1` and
`coev : 0 → (-1) + 1` of degree `-1`. -/
def gradedHom : {a b : FreeMonoidalCategory DualObj.{u}} → DualGen₁ a b →
    (gradedModel.{u}.evalObj gradedObj a ⟶ gradedModel.{u}.evalObj gradedObj b)
  | _, _, .ev => GCell₁.mk (by decide) 1
  | _, _, .coev => GCell₁.mk (by decide) (-1)

/-- The values of the cusps: `α, β ↦ 1`, `α⁻¹, β⁻¹ ↦ -1`; each 2-cell exists because the degree
of the value of its source is computed to equal that of its target (`0`). -/
def gradedHom₂ : {a b : FreeMonoidalCategory DualObj.{u}} →
    {f g : BinarySentence DualGen₁ a b} → DualGen₂ f g →
    (gradedModel.{u}.evalSentence gradedObj (.canonical _ _) gradedHom f ⟶
      gradedModel.{u}.evalSentence gradedObj (.canonical _ _) gradedHom g)
  | _, _, _, _, .cuspL => cell rfl 1
  | _, _, _, _, .cuspLInv => cell rfl (-1)
  | _, _, _, _, .cuspR => cell rfl 1
  | _, _, _, _, .cuspRInv => cell rfl (-1)

/-- The dual pair `1 ⊣ -1` in the twice graded symmetric monoidal bicategory of `ℤ` (objects
integers, 1-cells of integer degree, 2-cells of integer value between 1-cells of equal degree):
`L ↦ 1`, `R ↦ -1`, `ev ↦` the 1-cell of degree `1`, `coev ↦` the 1-cell of degree `-1`, the cusps
`α, β ↦` the 2-cells of value `1` and their inverses `↦` those of value `-1`, between the values
of the zigzag sentences (degree `1 + (-1) = 0`) and of the identities.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.11, printed
p. 151 (pdf p. 177), after Definition 2.75 (an interpretation is such an assignment).
Dual pair data as in Pstrągowski, On dualizable objects in monoidal bicategories, Definition 2.9,
printed p. 19 (pdf p. 19). -/
def gradedDualInterp :
    gradedModel.{u}.Interpretation DualPairExample.dualPairPresentation.{u}.gen₂ where
  obj := gradedObj
  inverses := .canonical _ _
  hom := gradedHom
  hom₂ := gradedHom₂

/-- At the term, the value of the zigzag sentence `zigL` (the source of `α`) has degree `0`, that
of its target `I_L`, and `α` is sent to the 2-cell of value `1`, `α⁻¹` to that of value `-1`. -/
theorem gradedDualInterp_cuspL :
    deg (gradedModel.{u}.evalSentence gradedObj (.canonical _ _) gradedHom zigL) = 0 ∧
      val (gradedDualInterp.{u}.hom₂ DualGen₂.cuspL) = 1 ∧
      val (gradedDualInterp.{u}.hom₂ DualGen₂.cuspLInv) = -1 :=
  ⟨rfl, rfl, rfl⟩

/-- The interpretation respects the generating relations `R_d` (the cusps are invertible);
Schommer-Pries, §2.11, printed p. 151 (pdf p. 177). -/
theorem gradedDualInterp_rel {a b : FreeMonoidalCategory DualObj.{u}}
    {f g : BinarySentence DualGen₁ a b} (p q : Paragraph @DualGen₂ f g)
    (h : DualPairExample.dualPairPresentation.{u}.rel p q) :
    gradedDualInterp.evalParagraph p = gradedDualInterp.evalParagraph q := by
  cases h <;> exact Canon.Models.GradedIntBicat.hom₂_ext rfl

/-- The value of a horizontal composite of paragraphs in the graded model is the sum of the
values: the horizontal composite of the cusp `α` (on the later 1-morphism) with `α⁻¹`, a
paragraph from `zigL ∘ I_L` to `I_L ∘ zigL`, has value `1 + (-1)`, and that of `α` with itself,
from `zigL ∘ zigL` to `I_L ∘ I_L`, has value `1 + 1`. -/
theorem gradedDualInterp_hcomp :
    val (gradedDualInterp.{u}.evalParagraph
        (.single (.hcomp (genP .cuspL) (genP .cuspLInv)))) = 0 ∧
      val (gradedDualInterp.{u}.evalParagraph
        (.single (.hcomp (genP .cuspL) (genP .cuspL)))) = 2 :=
  ⟨rfl, rfl⟩

/-- The value of a tensor product of paragraphs in the graded model is the sum of the values:
the tensor product of the cusps `α` and `β`, a paragraph from `zigL ⊗ zigR` to `I_L ⊗ I_R`, has
value `1 + 1`, and that of `α` and `β⁻¹`, from `zigL ⊗ I_R` to `I_L ⊗ zigR`, has value
`1 + (-1)`. -/
theorem gradedDualInterp_tensor :
    val (gradedDualInterp.{u}.evalParagraph
        (.single (.tensor (genP .cuspL) (genP .cuspR)))) = 2 ∧
      val (gradedDualInterp.{u}.evalParagraph
        (.single (.tensor (genP .cuspL) (genP .cuspRInv)))) = 0 :=
  ⟨rfl, rfl⟩

/-- A vertical composite of two horizontal composites: `α ∗ α⁻¹` followed by `α⁻¹ ∗ α` is a
paragraph from `zigL ∘ I_L` to itself, of value `0` in the graded model, and it is not a single
atom. -/
theorem gradedDualInterp_cons_hcomp :
    val (gradedDualInterp.{u}.evalParagraph
        (.cons (.hcomp (genP .cuspLInv) (genP .cuspL))
          (.single (.hcomp (genP .cuspL) (genP .cuspLInv))))) = 0 ∧
      ∀ x : Paragraph.Atom @DualGen₂.{u} (zigL.comp (idS _)) (zigL.comp (idS _)),
        Paragraph.cons (.hcomp (genP .cuspLInv) (genP .cuspL))
          (.single (.hcomp (genP .cuspL) (genP .cuspLInv))) ≠ .single x :=
  ⟨rfl, fun _ h => by cases h⟩

/-- The source's first assertion about such assignments, that the cell assigned to a generator
has as source exactly the value of the generator's source, here at the cusp `α`: in every
interpretation of the dual pair in the graded model the degrees of `ev` and `coev` cancel
(Schommer-Pries, §2.11, printed p. 151, pdf p. 177). -/
theorem deg_ev_add_deg_coev
    (κ : gradedModel.{u}.Interpretation DualPairExample.dualPairPresentation.{u}.gen₂) :
    deg (κ.hom .ev) + deg (κ.hom .coev) = 0 := by
  have h1 := GCell₂.eq (κ.hom₂ DualGen₂.cuspL)
  have h2 := GCell₂.eq (κ.inverses.unit (.assoc (.of .L) (.of .R) (.of .L))).hom
  change (((0 + (0 + GCell₁.k (κ.hom .coev))) +
    GCell₁.k (κ.inverses.inv (.assoc (.of .L) (.of .R) (.of .L)))) +
    (GCell₁.k (κ.hom .ev) + 0)) + 0 = 0 at h1
  change 0 = 0 + GCell₁.k (κ.inverses.inv (.assoc (.of .L) (.of .R) (.of .L))) at h2
  show GCell₁.k (κ.hom .ev) + GCell₁.k (κ.hom .coev) = 0
  omega

/-- A competitor assignment of the generating 1-morphisms: `ev` and `coev` both of degree `1`. -/
def competitorHom : {a b : FreeMonoidalCategory DualObj.{u}} → DualGen₁ a b →
    (gradedModel.{u}.evalObj gradedObj a ⟶ gradedModel.{u}.evalObj gradedObj b)
  | _, _, .ev => GCell₁.mk (by decide) 1
  | _, _, .coev => GCell₁.mk (by decide) 1

/-- The competitor fails: with `ev`, `coev` both of degree `1` there is no 2-cell from the value
of `zigL` (degree `2`) to that of `I_L` (degree `0`), so no value for `α`, and no interpretation
sends `ev` and `coev` to 1-cells of degree `1`. -/
theorem competitorHom_fails :
    IsEmpty (gradedModel.{u}.evalSentence gradedObj (.canonical _ _) competitorHom zigL ⟶
      gradedModel.{u}.evalSentence gradedObj (.canonical _ _) competitorHom (idS _)) ∧
    ¬ ∃ κ : gradedModel.{u}.Interpretation DualPairExample.dualPairPresentation.{u}.gen₂,
      deg (κ.hom .ev) = 1 ∧ deg (κ.hom .coev) = 1 :=
  ⟨⟨fun x => absurd (GCell₂.eq x) (by decide)⟩, fun ⟨κ, he, hc⟩ => by
    have := deg_ev_add_deg_coev κ; omega⟩

/-- In the graded model not every two parallel 1-cells are joined by a 2-cell, and the value of
the cusp `α` is not the only 2-cell between the values of its source and target (`1 ≠ 0`). -/
theorem gradedDualInterp_separates :
    IsEmpty (oneCell (⟨0⟩ : gradedModel.{u}.carrier) 0 ⟶ oneCell ⟨0⟩ 1) ∧
    gradedDualInterp.{u}.hom₂ DualGen₂.cuspL ≠ cell rfl 0 :=
  ⟨⟨fun x => absurd (GCell₂.eq x) (by decide)⟩, fun h => absurd (congrArg val h) (by decide)⟩

/-- The invertible 2-cell of value `v` between 1-cells of equal degree in the graded model. -/
def gradedIso {a b : gradedModel.{u}.carrier} {f g : a ⟶ b} (h : deg f = deg g) (v : ℤ) :
    f ≅ g :=
  ⟨cell h v, cell h.symm (-v),
    by apply Canon.Models.GradedIntBicat.hom₂_ext; exact add_neg_cancel v,
    by apply Canon.Models.GradedIntBicat.hom₂_ext; exact neg_add_cancel v⟩

/-- In the graded model the value of the left zigzag of `η` and `ε` is the sum of their values
(the associator in between has value `0`). -/
theorem graded_val_leftZigzag {a b : gradedModel.{u}.carrier} {f : a ⟶ b} {g : b ⟶ a}
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) : val (leftZigzag η ε) = val η + val ε := by
  show val η + (0 + val ε) = val η + val ε
  omega

/-- In the graded model the value of the left zigzag of two invertible 2-cells is the sum of
the values of their forward cells. -/
theorem graded_val_leftZigzagIso {a b : gradedModel.{u}.carrier} {f : a ⟶ b} {g : b ⟶ a}
    (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b) :
    val (leftZigzagIso η ε).hom = val η.hom + val ε.hom :=
  graded_val_leftZigzag η.hom ε.hom

/-- In the graded model the right-hand side `λ ≫ ρ⁻¹` of a triangle identity has value `0`. -/
theorem graded_val_triangle_rhs {a b : gradedModel.{u}.carrier} (f : a ⟶ b) :
    val (λ_ f ≪≫ (ρ_ f).symm).hom = 0 := rfl

/-- Adjoint inverses in the twice graded model of `ℤ` at `L ↦ 1`, `R ↦ -1`, twisted by `k`: the
inverse `x•` of the value of a Table 2.4 symbol `x` is the only possible one, of degree `0`
(every structure 1-cell of the model has degree `0`; the field `inv` is not free here), the
unit `𝟙 ≅ x ≫ x•` is the 2-cell of value `k` and the counit `x• ≫ x ≅ 𝟙` that of value `-k`;
the triangle identity holds because `k + (-k) = 0`.
Structure after Schommer-Pries, Definition 2.73. -/
def gradedTwistedInverses (k : ℤ) : gradedModel.{u}.InverseChoice gradedObj where
  inv x := GCell₁.mk (GCell₁.eq (gradedModel.evalSymbol₁ gradedObj x).hom).symm
    (-deg (gradedModel.evalSymbol₁ gradedObj x).hom)
  unit x := gradedIso (add_neg_cancel (deg (gradedModel.evalSymbol₁ gradedObj x).hom)).symm k
  counit x := gradedIso (neg_add_cancel (deg (gradedModel.evalSymbol₁ gradedObj x).hom)) (-k)
  left_triangle _ := Iso.ext (Canon.Models.GradedIntBicat.hom₂_ext
    ((graded_val_leftZigzagIso _ _).trans (add_neg_cancel k)))

/-- The twisted inverses with twist `1` on `gradedModel` (objects ℤ) at `L ↦ 1`, `R ↦ -1`: the
unit of every symbol has value `1`, the counit value `-1`. The triangles hold by `1 + (-1) = 0`
and fail for the pair `(1, 0)` (`graded_unitTwist_fails`). The field `inv` is forced here: every
structure 1-cell has degree `0`, so `x•` is the canonical inverse. -/
def gradedInverses : gradedModel.{u}.InverseChoice gradedObj := gradedTwistedInverses 1

/-- In every choice of adjoint inverses in the graded model the values of the unit and the counit
of a Table 2.4 symbol cancel: this is the triangle identity read through the values. -/
theorem graded_val_unit_add_counit {G₀ : Type u}
    {o : G₀ → gradedModel.{u}.carrier} (ι : gradedModel.InverseChoice o)
    {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b) :
    val (ι.unit x).hom + val (ι.counit x).hom = 0 :=
  (graded_val_leftZigzagIso _ _).symm.trans
    ((congrArg (fun e => val e.hom) (ι.left_triangle x)).trans (graded_val_triangle_rhs _))

/-- The fields of a choice of adjoint inverses at a Table 2.4 symbol `x` assemble into an adjoint
equivalence, with the value of `x` as its 1-cell. -/
def inverseChoiceEquiv {N : SymmetricMonoidalBicat.{u, u, u}} {G₀ : Type u} {o : G₀ → N.carrier}
    (ι : N.InverseChoice o) {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b) :
    N.evalObj o a ≌ N.evalObj o b where
  hom := (N.evalSymbol₁ o x).hom
  inv := ι.inv x
  unit := ι.unit x
  counit := ι.counit x
  left_triangle := ι.left_triangle x

/-- At the term the unit of `α_{L,R,L}` has value `1` and its counit value `-1`, and `α•` has
the degree opposite to that of `α`. -/
theorem gradedInverses_assoc :
    val (gradedInverses.{u}.unit (.assoc (.of .L) (.of .R) (.of .L))).hom = 1 ∧
      val (gradedInverses.{u}.counit (.assoc (.of .L) (.of .R) (.of .L))).hom = -1 ∧
      deg (gradedInverses.{u}.inv (.assoc (.of .L) (.of .R) (.of .L))) =
        -deg (gradedModel.evalSymbol₁ gradedObj (.assoc (.of .L) (.of .R) (.of .L))).hom :=
  ⟨rfl, rfl, rfl⟩

/-- The statement of `gradedInverses_assoc` with the further clause that `α•` has degree `0`,
as every structure 1-cell of the model does, so that `x•` is forced. -/
theorem gradedInverses_assoc_deg_zero :
    val (gradedInverses.{u}.unit (.assoc (.of .L) (.of .R) (.of .L))).hom = 1 ∧
      val (gradedInverses.{u}.counit (.assoc (.of .L) (.of .R) (.of .L))).hom = -1 ∧
      deg (gradedInverses.{u}.inv (.assoc (.of .L) (.of .R) (.of .L))) =
        -deg (gradedModel.evalSymbol₁ gradedObj (.assoc (.of .L) (.of .R) (.of .L))).hom ∧
      deg (gradedInverses.{u}.inv (.assoc (.of .L) (.of .R) (.of .L))) = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The competitor cells: the unit of `α_{L,R,L}` twisted by `1`, the counit untwisted (value
`0`). Both 2-cells exist, but their left zigzag is not `λ ≫ ρ⁻¹`, and no choice of adjoint
inverses in the graded model has a unit of value `k ≠ 0` and a counit of value `0` at any symbol
of Table 2.4, be it `α`, `ℓ`, `r`, `β` or an identity. -/
theorem graded_unitTwist_fails :
    leftZigzagIso (gradedInverses.{u}.unit (.assoc (.of .L) (.of .R) (.of .L)))
        (gradedIso (f := gradedInverses.{u}.inv (.assoc (.of .L) (.of .R) (.of .L)) ≫
            (gradedModel.evalSymbol₁ gradedObj (.assoc (.of .L) (.of .R) (.of .L))).hom)
          (neg_add_cancel _) 0) ≠ λ_ _ ≪≫ (ρ_ _).symm ∧
      ∀ {G₀ : Type u} (o : G₀ → gradedModel.{u}.carrier) {a b : FreeMonoidalCategory G₀}
        (x : BinaryWord₁.Symbol G₀ a b) (k : ℤ), k ≠ 0 → ¬ ∃ ι : gradedModel.InverseChoice o,
          val (ι.unit x).hom = k ∧ val (ι.counit x).hom = 0 :=
  ⟨fun h => absurd ((graded_val_leftZigzagIso _ _).symm.trans
      ((congrArg (fun e => val e.hom) h).trans (graded_val_triangle_rhs _))) (by decide),
    fun o _ _ x k hk ⟨ι, hu, hc⟩ => by
      have := graded_val_unit_add_counit ι x
      omega⟩

/-- Separation: the term is not the canonical choice (whose unit of `α_{L,R,L}` has value `0`),
and the twists `k` are pairwise distinct choices. -/
theorem gradedInverses_separates :
    gradedInverses.{u} ≠ SymmetricMonoidalBicat.InverseChoice.canonical _ _ ∧
      Function.Injective (gradedTwistedInverses.{u}) :=
  ⟨fun h => absurd (congrArg
      (fun ι : gradedModel.InverseChoice gradedObj =>
        val (ι.unit (.assoc (.of .L) (.of .R) (.of .L))).hom) h) (by decide),
    fun k l h => congrArg
      (fun ι : gradedModel.InverseChoice gradedObj =>
        val (ι.unit (.assoc (.of .L) (.of .R) (.of .L))).hom) h⟩

/-- At `L ↦ 1`, `R ↦ -1` the value in the graded model of every Table 2.4 symbol has
degree `0`. -/
theorem gradedObj_deg_evalSymbol₁ :
    ∀ {a b : FreeMonoidalCategory DualObj.{u}} (x : BinaryWord₁.Symbol DualObj a b),
      deg (gradedModel.{u}.evalSymbol₁ gradedObj x).hom = 0
  | _, _, .id _ => rfl
  | _, _, .assoc _ _ _ => rfl
  | _, _, .leftUnitor _ => rfl
  | _, _, .rightUnitor _ => rfl
  | _, _, .braid _ _ => rfl

/-- In every choice of adjoint inverses in the graded model at `L ↦ 1`, `R ↦ -1` the inverse
`x•` has degree `0`: a unit `𝟙 ≅ x ≫ x•` forces `deg x + deg x• = 0`, and `deg x = 0`. So the
field `inv` is forced. -/
theorem graded_deg_inv (ι : gradedModel.{u}.InverseChoice gradedObj)
    {a b : FreeMonoidalCategory DualObj.{u}} (x : BinaryWord₁.Symbol DualObj a b) :
    deg (ι.inv x) = 0 := by
  have h : (0 : ℤ) = deg (gradedModel.{u}.evalSymbol₁ gradedObj x).hom + deg (ι.inv x) :=
    GCell₂.eq (ι.unit x).hom
  have := gradedObj_deg_evalSymbol₁ x
  omega

/-- The module's comparison `x• ≅ x⁻¹` with the canonical inverse sees the twist: for the
inverses twisted by `k` it has value `-k` at every Table 2.4 symbol. -/
theorem gradedTwistedInverses_invIso (k : ℤ) {a b : FreeMonoidalCategory DualObj.{u}}
    (x : BinaryWord₁.Symbol DualObj a b) :
    val (SymmetricMonoidalBicat.InverseChoice.invIso _ _ (gradedTwistedInverses.{u} k) x).hom =
      -k := by
  cases x <;> (show 0 + (0 + (0 + (-k + 0))) = -k; omega)

/-- At the term the comparison `α• ≅ α⁻¹` of the module has value `-1` at every associator,
while at the canonical choice it has value `0`. -/
theorem gradedInverses_invIso (a b c : FreeMonoidalCategory DualObj.{u}) :
    val (SymmetricMonoidalBicat.InverseChoice.invIso _ _ gradedInverses.{u}
        (.assoc a b c)).hom = -1 ∧
      val (SymmetricMonoidalBicat.InverseChoice.invIso _ _
        (SymmetricMonoidalBicat.InverseChoice.canonical gradedModel.{u} gradedObj)
        (.assoc a b c)).hom = 0 :=
  ⟨rfl, rfl⟩

/-- At the term the value of the Table 2.5 symbol `S_{a,b,c}` (the hexagonator conjugated by the
chosen inverses of three associators) is `-1`, while at the canonical choice it is `0`: the
module's evaluation of 2-cells depends on the chosen inverses. -/
theorem gradedInverses_hexS (a b c : FreeMonoidalCategory DualObj.{u}) :
    val (gradedModel.{u}.evalSymbol₂ gradedObj gradedInverses gradedHom (.hexS a b c)).hom =
        -1 ∧
      val (gradedModel.{u}.evalSymbol₂ gradedObj
        (SymmetricMonoidalBicat.InverseChoice.canonical gradedModel.{u} gradedObj) gradedHom
        (.hexS a b c)).hom = 0 :=
  ⟨rfl, rfl⟩

/-- The unit values of `gradedSymbolInverses`: `1` at `α`, `2` at `ℓ`, `3` at `r`, `4` at `β`
and `5` at `I_u`. -/
def symbolTwist : {a b : FreeMonoidalCategory DualObj.{u}} → BinaryWord₁.Symbol DualObj a b → ℤ
  | _, _, .id _ => 5
  | _, _, .assoc _ _ _ => 1
  | _, _, .leftUnitor _ => 2
  | _, _, .rightUnitor _ => 3
  | _, _, .braid _ _ => 4

/-- Adjoint inverses in the twice graded model of `ℤ` at `L ↦ 1`, `R ↦ -1` whose twist depends on
the symbol: the unit of `x` has value `symbolTwist x` and its counit the opposite value, so that
the triangle identities hold. The field `inv` is forced, as for every choice in this model
(`graded_deg_inv`). -/
def gradedSymbolInverses : gradedModel.{u}.InverseChoice gradedObj where
  inv x := GCell₁.mk (GCell₁.eq (gradedModel.evalSymbol₁ gradedObj x).hom).symm
    (-deg (gradedModel.evalSymbol₁ gradedObj x).hom)
  unit x := gradedIso (add_neg_cancel (deg (gradedModel.evalSymbol₁ gradedObj x).hom)).symm
    (symbolTwist x)
  counit x := gradedIso (neg_add_cancel (deg (gradedModel.evalSymbol₁ gradedObj x).hom))
    (-symbolTwist x)
  left_triangle x := Iso.ext (Canon.Models.GradedIntBicat.hom₂_ext
    ((graded_val_leftZigzagIso _ _).trans (add_neg_cancel (symbolTwist x))))

/-- The twist of `gradedSymbolInverses` depends on the symbol: its units at `α_{L,R,L}`, `ℓ_L`,
`r_L`, `β_{L,R}`, `I_L` have the five distinct values `1`, `2`, `3`, `4`, `5`; so it is none of the
choices `gradedTwistedInverses k`, whose units all have the same value `k`. -/
theorem gradedSymbolInverses_unit :
    val (gradedSymbolInverses.{u}.unit (.assoc (.of .L) (.of .R) (.of .L))).hom = 1 ∧
      val (gradedSymbolInverses.{u}.unit (.leftUnitor (.of .L))).hom = 2 ∧
      val (gradedSymbolInverses.{u}.unit (.rightUnitor (.of .L))).hom = 3 ∧
      val (gradedSymbolInverses.{u}.unit (.braid (.of .L) (.of .R))).hom = 4 ∧
      val (gradedSymbolInverses.{u}.unit (.id (.of .L))).hom = 5 ∧
      ∀ k : ℤ, gradedSymbolInverses.{u} ≠ gradedTwistedInverses k :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun k h => by
    have e₁ : (1 : ℤ) = k := congrArg (fun ι : gradedModel.{u}.InverseChoice gradedObj =>
      val (ι.unit (.assoc (.of DualObj.L) (.of DualObj.R) (.of DualObj.L))).hom) h
    have e₂ : (2 : ℤ) = k := congrArg (fun ι : gradedModel.{u}.InverseChoice gradedObj =>
      val (ι.unit (.leftUnitor (.of DualObj.L))).hom) h
    omega⟩

/-- The values of the cusps for the twisted inverses: `α, β ↦ 1`, `α⁻¹, β⁻¹ ↦ -1`, between the
values of the zigzag sentences and the identities computed with `gradedInverses`. -/
def gradedTwistedHom₂ : {a b : FreeMonoidalCategory DualObj.{u}} →
    {f g : BinarySentence DualGen₁ a b} → DualGen₂ f g →
    (gradedModel.{u}.evalSentence gradedObj gradedInverses gradedHom f ⟶
      gradedModel.{u}.evalSentence gradedObj gradedInverses gradedHom g)
  | _, _, _, _, .cuspL => cell rfl 1
  | _, _, _, _, .cuspLInv => cell rfl (-1)
  | _, _, _, _, .cuspR => cell rfl 1
  | _, _, _, _, .cuspRInv => cell rfl (-1)

/-- The dual pair `1 ⊣ -1` in the twice graded model of `ℤ` as in `gradedDualInterp`, but with
the twisted inverses `gradedInverses` in place of the canonical ones. -/
def gradedTwistedDualInterp :
    gradedModel.{u}.Interpretation DualPairExample.dualPairPresentation.{u}.gen₂ where
  obj := gradedObj
  inverses := gradedInverses
  hom := gradedHom
  hom₂ := gradedTwistedHom₂

/-- The interpretation with twisted inverses respects the generating relations `R_d`. -/
theorem gradedTwistedDualInterp_rel {a b : FreeMonoidalCategory DualObj.{u}}
    {f g : BinarySentence DualGen₁ a b} (p q : Paragraph @DualGen₂ f g)
    (h : DualPairExample.dualPairPresentation.{u}.rel p q) :
    gradedTwistedDualInterp.evalParagraph p = gradedTwistedDualInterp.evalParagraph q := by
  cases h <;> exact Canon.Models.GradedIntBicat.hom₂_ext rfl

/-- The module's evaluation of paragraphs sees the chosen inverses: the one-atom paragraph
`S_{L,R,L}` has value `-1` under the interpretation with twisted inverses and value `0` under
`gradedDualInterp`, which differs from it only in the choice of inverses. -/
theorem gradedTwistedDualInterp_hexS :
    val (gradedTwistedDualInterp.{u}.evalParagraph
      (.single (.word (.sym (.hexS (G₁ := DualGen₁) (.of DualObj.L) (.of DualObj.R)
        (.of DualObj.L)))) : Paragraph @DualGen₂ _ _)) = -1 ∧
    val (gradedDualInterp.{u}.evalParagraph
      (.single (.word (.sym (.hexS (G₁ := DualGen₁) (.of DualObj.L) (.of DualObj.R)
        (.of DualObj.L)))) : Paragraph @DualGen₂ _ _)) = 0 :=
  ⟨rfl, rfl⟩

end CategoryTheory.Bicategory.PresentationSanity

namespace CategoryTheory.Bicategory

/-- Without generating 1-morphisms, the binary words `x → x` on a generating object are the
identity symbol `(I_x)` and its formal inverse `(I_x*)`: rule (3) lists `I_u` among the symbols
with a formal inverse, and nothing else is a word. -/
theorem BinaryWord₁.eq_sym_id_or_eq_symInv_id
    (w : BinaryWord₁ (G₀ := Unit) (fun _ _ => Empty) (.of ()) (.of ())) :
    w = .sym (.id _) ∨ w = .symInv (.id _) := by
  cases w with
  | gen e => exact e.elim
  | sym x => cases x; exact Or.inl rfl
  | symInv x => cases x; exact Or.inr rfl

/-- Table 2.4's `ℓ_x` goes `1 ⊗ x → x`: it is the only structure symbol with this source and
target. -/
theorem BinaryWord₁.Symbol.eq_leftUnitor
    (x : BinaryWord₁.Symbol Unit ((FreeMonoidalCategory.unit).tensor (.of ())) (.of ())) :
    x = .leftUnitor _ := by
  cases x; rfl

/-- No structure symbol goes `x → 1 ⊗ x`: the direction of `ℓ` is not reversible among the
symbols. -/
theorem BinaryWord₁.Symbol.isEmpty_leftUnitor_reversed :
    IsEmpty (BinaryWord₁.Symbol Unit (.of ()) ((FreeMonoidalCategory.unit).tensor (.of ()))) :=
  ⟨fun x => by cases x⟩

/-- Without generators the only binary word `1 ⊗ x → x` is the symbol `(ℓ_x)` itself, and the
only binary word `x → 1 ⊗ x` is its formal inverse `(ℓ_x*)`. -/
theorem BinaryWord₁.eq_sym_leftUnitor
    (w : BinaryWord₁ (G₀ := Unit) (fun _ _ => Empty)
      ((FreeMonoidalCategory.unit).tensor (.of ())) (.of ()))
    (w' : BinaryWord₁ (G₀ := Unit) (fun _ _ => Empty)
      (.of ()) ((FreeMonoidalCategory.unit).tensor (.of ()))) :
    w = .sym (.leftUnitor _) ∧ w' = .symInv (.leftUnitor _) := by
  constructor
  · cases w with
    | gen e => exact e.elim
    | sym x => cases x; rfl
    | symInv x => cases x
  · cases w' with
    | gen e => exact e.elim
    | sym x => cases x
    | symInv x => cases x; rfl

/-- Table 2.4's `α_{x,y,z}` goes `(x ⊗ y) ⊗ z → x ⊗ (y ⊗ z)`: on three different generating
objects it is the only structure symbol with this source and target. -/
theorem BinaryWord₁.Symbol.eq_assoc
    (x : BinaryWord₁.Symbol (Option Bool)
      (((FreeMonoidalCategory.of none).tensor (.of (some true))).tensor (.of (some false)))
      ((FreeMonoidalCategory.of none).tensor ((FreeMonoidalCategory.of (some true)).tensor
        (.of (some false))))) :
    x = .assoc _ _ _ := by
  cases x; rfl

/-- No structure symbol goes `x ⊗ (y ⊗ z) → (x ⊗ y) ⊗ z`: re-bracketing to the left is only the
formal inverse `α*`. -/
theorem BinaryWord₁.Symbol.isEmpty_assoc_reversed :
    IsEmpty (BinaryWord₁.Symbol (Option Bool)
      ((FreeMonoidalCategory.of none).tensor ((FreeMonoidalCategory.of (some true)).tensor
        (.of (some false))))
      (((FreeMonoidalCategory.of none).tensor (.of (some true))).tensor (.of (some false)))) :=
  ⟨fun x => by cases x⟩

/-- Without generators the only binary word `(x ⊗ y) ⊗ z → x ⊗ (y ⊗ z)` on three different
generating objects is the symbol `(α_{x,y,z})`. -/
theorem BinaryWord₁.eq_sym_assoc
    (w : BinaryWord₁ (G₀ := Option Bool) (fun _ _ => Empty)
      (((FreeMonoidalCategory.of none).tensor (.of (some true))).tensor (.of (some false)))
      ((FreeMonoidalCategory.of none).tensor ((FreeMonoidalCategory.of (some true)).tensor
        (.of (some false))))) :
    w = .sym (.assoc _ _ _) := by
  cases w with
  | gen e => exact e.elim
  | sym x => cases x; rfl
  | symInv x => cases x

/-- Table 2.4's `β_{x,y}` goes `x ⊗ y → y ⊗ x`, and the structure symbols `x ⊗ y → y ⊗ x` on two
different generating objects are `β_{x,y}` alone. -/
theorem BinaryWord₁.Symbol.eq_braid
    (x : BinaryWord₁.Symbol Bool
      ((FreeMonoidalCategory.of true).tensor (.of false))
      ((FreeMonoidalCategory.of false).tensor (.of true))) :
    x = .braid _ _ := by
  cases x; rfl

/-- Without generators there are exactly two binary words `x ⊗ y → y ⊗ x` on two different
generating objects: the symbol `(β_{x,y})` and the formal inverse `(β_{y,x}*)`; they differ. -/
theorem BinaryWord₁.eq_sym_braid_or_eq_symInv_braid
    (w : BinaryWord₁ (G₀ := Bool) (fun _ _ => Empty)
      ((FreeMonoidalCategory.of true).tensor (.of false))
      ((FreeMonoidalCategory.of false).tensor (.of true))) :
    (w = .sym (.braid _ _) ∨ w = .symInv (.braid _ _)) ∧
      (.sym (.braid _ _) : BinaryWord₁ (G₀ := Bool) (fun _ _ => Empty)
        ((FreeMonoidalCategory.of true).tensor (.of false))
        ((FreeMonoidalCategory.of false).tensor (.of true))) ≠ .symInv (.braid _ _) := by
  refine ⟨?_, fun h => by cases h⟩
  cases w with
  | gen e => exact e.elim
  | sym x => cases x; exact Or.inl rfl
  | symInv x => cases x; exact Or.inr rfl

/-- The structure symbols out of a generating object `x` are `I_x : x → x` and
`r_x : x → x ⊗ 1` only: the target of a symbol `x → b` is `x` or `x ⊗ 1`. -/
theorem BinaryWord₁.Symbol.target_of_source_of {b : FreeMonoidalCategory Unit}
    (x : BinaryWord₁.Symbol Unit (.of ()) b) :
    b = .of () ∨ b = (FreeMonoidalCategory.of ()).tensor .unit := by
  cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The word `(I_x)` and its formal inverse `(I_x*)` are two different words. -/
theorem BinaryWord₁.sym_id_ne_symInv_id :
    (.sym (.id _) : BinaryWord₁ (G₀ := Unit) (fun _ _ => Empty) (.of ()) (.of ())) ≠
      .symInv (.id _) :=
  fun h => by cases h

/-- A generator `f : a → b` gives the word `(f) : a → b`, and different generators give different
words. -/
theorem BinaryWord₁.gen_injective {G₀ : Type u}
    {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
    {a b : FreeMonoidalCategory G₀} :
    Function.Injective (BinaryWord₁.gen : G₁ a b → BinaryWord₁ G₁ a b) :=
  fun _ _ h => by cases h; rfl

/-- The printed form of the generating 1-morphisms, a set `G1` with source and target maps
`s, t : G1 → BW(G₀)`, against the definition `BinarySentence` over the family of fibres
`G₁ a b = {f ∈ G1 | s f = a, t f = b}`: `G1` is in bijection with `Σ a b, G₁ a b` with `s, t`
the two projections; the sentences over the set, read as `Σ a b, BinarySentence G₁ a b` with
the projections as source and target, have fibre over `(a, b)` in bijection with
`BinarySentence G₁ a b` by `y ↦ ⟨a, b, y⟩`; and each generator `f` is a sentence from `s f` to
`t f`, distinct generators giving distinct sentences. -/
theorem BinarySentence.exists_sigmaEquiv_of_sourceTarget {G₀ G1 : Type u}
    (s t : G1 → FreeMonoidalCategory G₀) :
    (∃ e : G1 ≃ Σ a b : FreeMonoidalCategory G₀, {f : G1 // s f = a ∧ t f = b},
      ∀ f, (e f).1 = s f ∧ (e f).2.1 = t f) ∧
    (∀ a b : FreeMonoidalCategory G₀,
      ∃ e : BinarySentence (fun a b => {f : G1 // s f = a ∧ t f = b}) a b ≃
        {x : Σ a b, BinarySentence (fun a b => {f : G1 // s f = a ∧ t f = b}) a b //
          x.1 = a ∧ x.2.1 = b}, ∀ y, (e y).1 = ⟨a, b, y⟩) ∧
    Function.Injective fun f : G1 =>
      (⟨s f, t f, .word (.gen ⟨f, rfl, rfl⟩)⟩ :
        Σ a b, BinarySentence (fun a b => {f : G1 // s f = a ∧ t f = b}) a b) := by
  refine ⟨⟨⟨fun f => ⟨s f, t f, f, rfl, rfl⟩, fun x => x.2.2.1, fun _ => rfl,
      fun ⟨_, _, _, ha, hb⟩ => by subst ha hb; rfl⟩, fun _ => ⟨rfl, rfl⟩⟩, fun a b => ?_, ?_⟩
  · refine ⟨Equiv.ofBijective (fun y => ⟨⟨a, b, y⟩, rfl, rfl⟩) ⟨fun y y' h => ?_, ?_⟩,
      fun _ => rfl⟩
    · simpa using congrArg Subtype.val h
    · rintro ⟨⟨a', b', y⟩, h₁, h₂⟩
      dsimp only at h₁ h₂
      subst h₁ h₂
      exact ⟨y, rfl⟩
  · intro f f' h
    have h' := congrArg (fun x : Σ a b,
        BinarySentence (fun a b => {f : G1 // s f = a ∧ t f = b}) a b =>
      match x with
      | ⟨_, _, .word (.gen y)⟩ => some y.1
      | _ => none) h
    simpa using h'

/-- The printed form of the generating 1-morphisms, a set `G1` with source and target maps
`s, t : G1 → BW(G₀)`, against the definition `BinaryWord₁` over a family `G₁ a b`, in both
directions: `G1` is in bijection with `Σ a b, G₁ a b` for the family of fibres
`G₁ a b = {f // s f = a ∧ t f = b}`, with `s, t` the two projections; every family `G₁` is the
family of fibres of its total space `Σ a b, G₁ a b` under the projections, by `y ↦ ⟨a, b, y⟩`;
and the generator words `(f)` of the family of fibres are distinct for distinct `f ∈ G1`. -/
theorem BinaryWord₁.exists_sigmaEquiv_of_sourceTarget {G₀ G1 : Type u}
    (s t : G1 → FreeMonoidalCategory G₀) :
    (∃ e : G1 ≃ Σ a b : FreeMonoidalCategory G₀, {f : G1 // s f = a ∧ t f = b},
      ∀ f, (e f).1 = s f ∧ (e f).2.1 = t f) ∧
    (∀ (G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u)
        (a b : FreeMonoidalCategory G₀),
      ∃ e : G₁ a b ≃ {x : Σ a b, G₁ a b // x.1 = a ∧ x.2.1 = b}, ∀ y, (e y).1 = ⟨a, b, y⟩) ∧
    Function.Injective fun f : G1 =>
      (⟨s f, t f, .gen ⟨f, rfl, rfl⟩⟩ :
        Σ a b, BinaryWord₁ (fun a b => {f : G1 // s f = a ∧ t f = b}) a b) := by
  refine ⟨⟨⟨fun f => ⟨s f, t f, f, rfl, rfl⟩, fun x => x.2.2.1, fun _ => rfl,
      fun ⟨_, _, _, ha, hb⟩ => by subst ha hb; rfl⟩, fun _ => ⟨rfl, rfl⟩⟩, fun G₁ a b => ?_, ?_⟩
  · refine ⟨Equiv.ofBijective (fun y => ⟨⟨a, b, y⟩, rfl, rfl⟩) ⟨fun y y' h => ?_, ?_⟩,
      fun _ => rfl⟩
    · simpa using congrArg Subtype.val h
    · rintro ⟨⟨a', b', y⟩, h₁, h₂⟩
      dsimp only at h₁ h₂
      subst h₁ h₂
      exact ⟨y, rfl⟩
  · intro f f' h
    have h' := congrArg (fun x : Σ a b,
        BinaryWord₁ (fun a b => {f : G1 // s f = a ∧ t f = b}) a b =>
      match x with
      | ⟨_, _, .gen y⟩ => some y.1
      | _ => none) h
    simpa using h'

/-- The printed form of a symmetric monoidal 2-computad, a triple `(G₀, G1, G2)` with
`s, t : G1 → BW(G₀)` and `s, t : G2 → BS(G₀, G1, s, t)` satisfying `s s = s t`, `t s = t t`
(sentences read as `Σ a b, BinarySentence G₁ a b` over the family of fibres `G₁`), against the
definition `SymmetricMonoidalComputad`: the computad of fibres, `gen₁ a b = {f // s f = a ∧
t f = b}` and `gen₂ f g = {e // s e = f ∧ t e = g}`, has `G1 ≃ Σ a b, gen₁ a b` and
`G2 ≃ Σ a b (f g : BS gen₁ a b), gen₂ f g`, with the sources and targets the projections. -/
theorem SymmetricMonoidalComputad.exists_sigmaEquiv_of_triple {G₀ G1 G2 : Type u}
    (s t : G1 → FreeMonoidalCategory G₀)
    (s₂ t₂ : G2 → Σ a b, BinarySentence (fun a b => {f : G1 // s f = a ∧ t f = b}) a b)
    (hs : ∀ e, (s₂ e).1 = (t₂ e).1) (ht : ∀ e, (s₂ e).2.1 = (t₂ e).2.1) :
    (let C : SymmetricMonoidalComputad.{u} :=
      ⟨G₀, fun a b => {f : G1 // s f = a ∧ t f = b},
        fun {a b} f g => {e : G2 // s₂ e = ⟨a, b, f⟩ ∧ t₂ e = ⟨a, b, g⟩}⟩
    (∃ e₁ : G1 ≃ Σ a b, C.gen₁ a b, ∀ f, (e₁ f).1 = s f ∧ (e₁ f).2.1 = t f) ∧
    ∃ e₂ : G2 ≃ Σ a b, Σ (f g : BinarySentence C.gen₁ a b), C.gen₂ f g,
      ∀ e, s₂ e = ⟨(e₂ e).1, (e₂ e).2.1, (e₂ e).2.2.1⟩ ∧
        t₂ e = ⟨(e₂ e).1, (e₂ e).2.1, (e₂ e).2.2.2.1⟩) := by
  intro C
  refine ⟨⟨⟨fun f => ⟨s f, t f, f, rfl, rfl⟩, fun x => x.2.2.1, fun _ => rfl,
      fun ⟨_, _, _, ha, hb⟩ => by subst ha hb; rfl⟩, fun _ => ⟨rfl, rfl⟩⟩, ?_⟩
  have hg : ∀ e, ∃ g : BinarySentence C.gen₁ (s₂ e).1 (s₂ e).2.1,
      t₂ e = ⟨(s₂ e).1, (s₂ e).2.1, g⟩ := by
    intro e
    have h₁ := hs e
    have h₂ := ht e
    revert h₁ h₂
    rcases t₂ e with ⟨a', b', g⟩
    intro h₁ h₂
    dsimp only at h₁ h₂
    subst h₁ h₂
    exact ⟨g, rfl⟩
  let π : (Σ a b, Σ (f g : BinarySentence C.gen₁ a b), C.gen₂ f g) → G2 := fun x => x.2.2.2.2.1
  have hπ : Function.Bijective π := by
    refine ⟨?_, fun e => ?_⟩
    · rintro ⟨a, b, f, g, e, h₁, h₂⟩ ⟨a', b', f', g', e', h₁', h₂'⟩ (he : e = e')
      subst he
      rw [h₁] at h₁'
      rw [h₂] at h₂'
      cases h₁'
      cases h₂'
      rfl
    · obtain ⟨g, hg⟩ := hg e
      exact ⟨⟨(s₂ e).1, (s₂ e).2.1, (s₂ e).2.2, g, e, rfl, hg⟩, rfl⟩
  refine ⟨(Equiv.ofBijective π hπ).symm, fun e => ?_⟩
  obtain ⟨h₁, h₂⟩ := ((Equiv.ofBijective π hπ).symm e).2.2.2.2.2
  have he : ((Equiv.ofBijective π hπ).symm e).2.2.2.2.1 = e :=
    Equiv.ofBijective_apply_symm_apply π hπ e
  rw [he] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The converse direction for the definition `SymmetricMonoidalComputad` against the printed
triple `(G₀, G1, G2)`: every computad `G` arises from the sets `G1 = Σ a b, gen₁ a b` and
`G2 = Σ a b (f g : BS gen₁ a b), gen₂ f g` with sources and targets the projections. The two
projections of `G2` are automatically globular (they share the first two indices), and `gen₁ a b`
and `gen₂ f g` are in bijection with the fibres of these projections, by `y ↦ ⟨a, b, y⟩` and
`y ↦ ⟨a, b, f, g, y⟩`. -/
theorem SymmetricMonoidalComputad.exists_genEquiv_fiber (G : SymmetricMonoidalComputad.{u}) :
    (∀ x : Σ a b, Σ (f g : BinarySentence G.gen₁ a b), G.gen₂ f g,
      (⟨x.1, x.2.1, x.2.2.1⟩ : Σ a b, BinarySentence G.gen₁ a b).1 =
        (⟨x.1, x.2.1, x.2.2.2.1⟩ : Σ a b, BinarySentence G.gen₁ a b).1 ∧
      (⟨x.1, x.2.1, x.2.2.1⟩ : Σ a b, BinarySentence G.gen₁ a b).2.1 =
        (⟨x.1, x.2.1, x.2.2.2.1⟩ : Σ a b, BinarySentence G.gen₁ a b).2.1) ∧
    (∀ a b : FreeMonoidalCategory G.gen₀,
      ∃ e : G.gen₁ a b ≃ {x : Σ a b, G.gen₁ a b // x.1 = a ∧ x.2.1 = b},
        ∀ y, (e y).1 = ⟨a, b, y⟩) ∧
    ∀ (a b : FreeMonoidalCategory G.gen₀) (f g : BinarySentence G.gen₁ a b),
      ∃ e : G.gen₂ f g ≃ {x : Σ a b, Σ (f g : BinarySentence G.gen₁ a b), G.gen₂ f g //
        (⟨x.1, x.2.1, x.2.2.1⟩ : Σ a b, BinarySentence G.gen₁ a b) = ⟨a, b, f⟩ ∧
        (⟨x.1, x.2.1, x.2.2.2.1⟩ : Σ a b, BinarySentence G.gen₁ a b) = ⟨a, b, g⟩},
      ∀ y, (e y).1 = ⟨a, b, f, g, y⟩ := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun a b => ?_, fun a b f g => ?_⟩
  · refine ⟨Equiv.ofBijective (fun y => ⟨⟨a, b, y⟩, rfl, rfl⟩) ⟨fun y y' h => ?_, ?_⟩,
      fun _ => rfl⟩
    · simpa using congrArg Subtype.val h
    · rintro ⟨⟨a', b', y⟩, h₁, h₂⟩
      dsimp only at h₁ h₂
      subst h₁ h₂
      exact ⟨y, rfl⟩
  · refine ⟨Equiv.ofBijective (fun y => ⟨⟨a, b, f, g, y⟩, rfl, rfl⟩) ⟨fun y y' h => ?_, ?_⟩,
      fun _ => rfl⟩
    · simpa using congrArg Subtype.val h
    · rintro ⟨⟨a', b', f', g', y⟩, h₁, h₂⟩
      cases h₁
      cases h₂
      exact ⟨y, rfl⟩

/-- The printed form of the generating 2-morphisms, a set `G2` with source and target maps into
the sentences `Σ a b, BinarySentence G₁ a b` satisfying `s s = s t`, `t s = t t`, against the
definition `BinaryWord₂` over the family of fibres `G₂ f g = {e ∈ G2 | s e = f, t e = g}`:
`G2 ≃ Σ a b f g, G₂ f g` with the sources and targets the projections, and the generator words
`(e)` of the family of fibres are distinct for distinct `e ∈ G2`. -/
theorem BinaryWord₂.exists_sigmaEquiv_of_sourceTarget {G₀ G2 : Type u}
    {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
    (s₂ t₂ : G2 → Σ a b, BinarySentence G₁ a b)
    (hs : ∀ e, (s₂ e).1 = (t₂ e).1) (ht : ∀ e, (s₂ e).2.1 = (t₂ e).2.1) :
    (let G₂ : ∀ {a b : FreeMonoidalCategory G₀},
        BinarySentence G₁ a b → BinarySentence G₁ a b → Type u :=
      fun {a b} f g => {e : G2 // s₂ e = ⟨a, b, f⟩ ∧ t₂ e = ⟨a, b, g⟩}
    ∃ e₂ : G2 ≃ Σ a b, Σ (f g : BinarySentence G₁ a b), G₂ f g,
      (∀ e, s₂ e = ⟨(e₂ e).1, (e₂ e).2.1, (e₂ e).2.2.1⟩ ∧
        t₂ e = ⟨(e₂ e).1, (e₂ e).2.1, (e₂ e).2.2.2.1⟩) ∧
      Function.Injective fun e : G2 =>
        (⟨(e₂ e).1, (e₂ e).2.1, (e₂ e).2.2.1, (e₂ e).2.2.2.1, .gen (e₂ e).2.2.2.2⟩ :
          Σ a b, Σ (f g : BinarySentence G₁ a b), BinaryWord₂ @G₂ f g)) := by
  intro G₂
  have hg : ∀ e, ∃ g : BinarySentence G₁ (s₂ e).1 (s₂ e).2.1,
      t₂ e = ⟨(s₂ e).1, (s₂ e).2.1, g⟩ := by
    intro e
    have h₁ := hs e
    have h₂ := ht e
    revert h₁ h₂
    rcases t₂ e with ⟨a', b', g⟩
    intro h₁ h₂
    dsimp only at h₁ h₂
    subst h₁ h₂
    exact ⟨g, rfl⟩
  let π : (Σ a b, Σ (f g : BinarySentence G₁ a b), G₂ f g) → G2 := fun x => x.2.2.2.2.1
  have hπ : Function.Bijective π := by
    refine ⟨?_, fun e => ?_⟩
    · rintro ⟨a, b, f, g, e, h₁, h₂⟩ ⟨a', b', f', g', e', h₁', h₂'⟩ (he : e = e')
      subst he
      rw [h₁] at h₁'
      rw [h₂] at h₂'
      cases h₁'
      cases h₂'
      rfl
    · obtain ⟨g, hg⟩ := hg e
      exact ⟨⟨(s₂ e).1, (s₂ e).2.1, (s₂ e).2.2, g, e, rfl, hg⟩, rfl⟩
  have he : ∀ e, ((Equiv.ofBijective π hπ).symm e).2.2.2.2.1 = e :=
    Equiv.ofBijective_apply_symm_apply π hπ
  refine ⟨(Equiv.ofBijective π hπ).symm, fun e => ?_, fun e e' h => ?_⟩
  · obtain ⟨h₁, h₂⟩ := ((Equiv.ofBijective π hπ).symm e).2.2.2.2.2
    rw [he] at h₁ h₂
    exact ⟨h₁, h₂⟩
  · have h' := congrArg (fun x : Σ a b, Σ (f g : BinarySentence G₁ a b), BinaryWord₂ @G₂ f g =>
      match x with
      | ⟨_, _, _, _, .gen y⟩ => some y.1
      | _ => none) h
    simp only [Option.some.injEq] at h'
    rwa [he, he] at h'

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory.PresentationSanity

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}

/-- The sentence of the identity symbol `I_a`. -/
abbrev idSentence (a : FreeMonoidalCategory G₀) : BinarySentence G₁ a a :=
  .word (.sym (.id a))

/-- The sentence of the associator symbol `α_{a,b,c}`. -/
abbrev assocSentence (a b c : FreeMonoidalCategory G₀) :
    BinarySentence G₁ ((a.tensor b).tensor c) (a.tensor (b.tensor c)) :=
  .word (.sym (.assoc a b c))

/-- The sentence of the left unitor symbol `ℓ_a`. -/
abbrev leftUnitorSentence (a : FreeMonoidalCategory G₀) :
    BinarySentence G₁ (.tensor .unit a) a :=
  .word (.sym (.leftUnitor a))

/-- The sentence of the right unitor symbol `r_a`. -/
abbrev rightUnitorSentence (a : FreeMonoidalCategory G₀) :
    BinarySentence G₁ a (a.tensor .unit) :=
  .word (.sym (.rightUnitor a))

/-- The sentence of the braiding symbol `β_{a,b}`. -/
abbrev braidSentence (a b : FreeMonoidalCategory G₀) :
    BinarySentence G₁ (a.tensor b) (b.tensor a) :=
  .word (.sym (.braid a b))

/-- The shape of a binary sentence, the tree of its composites (label `10`) and tensor
products (label `11`) whose leaves are its words: no label for a generator, the number of the
Table 2.4 symbol for a symbol (`0` for `I`, `1` for `α`, `2` for `ℓ`, `3` for `r`, `4` for `β`),
and that number plus `5` for its formal inverse. -/
def sentenceShape :
    {a b : FreeMonoidalCategory G₀} → BinarySentence G₁ a b → BinaryTree ℕ
  | _, _, .word (.gen _) => .nil
  | _, _, .word (.sym x) => .node x.ctorIdx .nil .nil
  | _, _, .word (.symInv x) => .node (x.ctorIdx + 5) .nil .nil
  | _, _, .comp f g => .node 10 (sentenceShape f) (sentenceShape g)
  | _, _, .tensor f g => .node 11 (sentenceShape f) (sentenceShape g)

end CategoryTheory.Bicategory.PresentationSanity

namespace CategoryTheory.Bicategory

section Direction

open PresentationSanity

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}

/-- The symbol `φ⊗_{(f,g),(f',g')}` of Table 2.5 goes from `(f ⊗ g) ∘ (f' ⊗ g')` to
`(f ∘ f') ⊗ (g ∘ g')`: no symbol goes back. -/
theorem BinaryWord₂.Symbol.isEmpty_tensorator_reversed {a b c a' b' c' : FreeMonoidalCategory G₀}
    (f : BinarySentence G₁ b c) (g : BinarySentence G₁ b' c') (f' : BinarySentence G₁ a b)
    (g' : BinarySentence G₁ a' b') :
    IsEmpty (BinaryWord₂.Symbol G₁
      (.tensor (.comp f f') (.comp g g'))
      (.comp (.tensor f g) (.tensor f' g'))) :=
  ⟨fun x => by
    have key : ∀ {p q : FreeMonoidalCategory G₀} {F G : BinarySentence G₁ p q},
        BinaryWord₂.Symbol G₁ F G →
        sentenceShape F = sentenceShape (G₁ := G₁)
          (.tensor (.comp f f') (.comp g g')) →
        sentenceShape G = sentenceShape (G₁ := G₁)
          (.comp (.tensor f g) (.tensor f' g')) → False := by
      intro p q F G y h₁ h₂
      cases y <;> simp_all [sentenceShape, BinaryWord₁.Symbol.ctorIdx]
    exact key x rfl rfl⟩

/-- The symbol `φ⊗_{a,a'}` goes from `I_{a⊗a'}` to `I_a ⊗ I_{a'}`: no symbol goes back. -/
theorem BinaryWord₂.Symbol.isEmpty_tensorUnit_reversed (a a' : FreeMonoidalCategory G₀) :
    IsEmpty (BinaryWord₂.Symbol G₁
      (.tensor (idSentence a) (idSentence a'))
      (idSentence (a.tensor a'))) :=
  ⟨fun x => by
    have key : ∀ {p q : FreeMonoidalCategory G₀} {F G : BinarySentence G₁ p q},
        BinaryWord₂.Symbol G₁ F G →
        sentenceShape F = sentenceShape (G₁ := G₁)
          (.tensor (idSentence a) (idSentence a')) →
        sentenceShape G = sentenceShape (G₁ := G₁)
          (idSentence (a.tensor a')) → False := by
      intro p q F G y h₁ h₂
      cases y <;> simp_all [sentenceShape, BinaryWord₁.Symbol.ctorIdx]
    exact key x rfl rfl⟩

/-- The naturality symbol `α_{f,g,h}` goes from `(f ⊗ (g ⊗ h)) ∘ α_{a,b,c}` to
`α_{a',b',c'} ∘ ((f ⊗ g) ⊗ h)`: no symbol goes back. -/
theorem BinaryWord₂.Symbol.isEmpty_assocNat_reversed {a b c a' b' c' : FreeMonoidalCategory G₀}
    (f : BinarySentence G₁ a a') (g : BinarySentence G₁ b b') (h : BinarySentence G₁ c c') :
    IsEmpty (BinaryWord₂.Symbol G₁
      (.comp (assocSentence a' b' c') (.tensor (.tensor f g) h))
      (.comp (.tensor f (.tensor g h)) (assocSentence a b c))) :=
  ⟨fun x => by
    have key : ∀ {p q : FreeMonoidalCategory G₀} {F G : BinarySentence G₁ p q},
        BinaryWord₂.Symbol G₁ F G →
        sentenceShape F = sentenceShape (G₁ := G₁)
          (.comp (assocSentence a' b' c') (.tensor (.tensor f g) h)) →
        sentenceShape G = sentenceShape (G₁ := G₁)
          (.comp (.tensor f (.tensor g h)) (assocSentence a b c)) → False := by
      intro p q F G y h₁ h₂
      cases y <;> simp_all [sentenceShape, BinaryWord₁.Symbol.ctorIdx]
    exact key x rfl rfl⟩

/-- The naturality symbol `ℓ_f` goes from `f ∘ ℓ_a` to `ℓ_b ∘ (I_1 ⊗ f)`: no symbol goes back. -/
theorem BinaryWord₂.Symbol.isEmpty_leftUnitNat_reversed {a b : FreeMonoidalCategory G₀}
    (f : BinarySentence G₁ a b) :
    IsEmpty (BinaryWord₂.Symbol G₁
      (.comp (leftUnitorSentence b) (.tensor (idSentence .unit) f))
      (.comp f (leftUnitorSentence a))) :=
  ⟨fun x => by
    have key : ∀ {p q : FreeMonoidalCategory G₀} {F G : BinarySentence G₁ p q},
        BinaryWord₂.Symbol G₁ F G →
        sentenceShape F = sentenceShape (G₁ := G₁)
          (.comp (leftUnitorSentence b) (.tensor (idSentence .unit) f)) →
        sentenceShape G = sentenceShape (G₁ := G₁)
          (.comp f (leftUnitorSentence a)) → False := by
      intro p q F G y h₁ h₂
      cases y <;> simp_all [sentenceShape, BinaryWord₁.Symbol.ctorIdx]
    exact key x rfl rfl⟩

/-- The naturality symbol `r_f` goes from `(f ⊗ I_1) ∘ r_a` to `r_b ∘ f`: no symbol goes back. -/
theorem BinaryWord₂.Symbol.isEmpty_rightUnitNat_reversed {a b : FreeMonoidalCategory G₀}
    (f : BinarySentence G₁ a b) :
    IsEmpty (BinaryWord₂.Symbol G₁
      (.comp (rightUnitorSentence b) f)
      (.comp (.tensor f (idSentence .unit)) (rightUnitorSentence a))) :=
  ⟨fun x => by
    have key : ∀ {p q : FreeMonoidalCategory G₀} {F G : BinarySentence G₁ p q},
        BinaryWord₂.Symbol G₁ F G →
        sentenceShape F = sentenceShape (G₁ := G₁)
          (.comp (rightUnitorSentence b) f) →
        sentenceShape G = sentenceShape (G₁ := G₁)
          (.comp (.tensor f (idSentence .unit)) (rightUnitorSentence a)) → False := by
      intro p q F G y h₁ h₂
      cases y <;> simp_all [sentenceShape, BinaryWord₁.Symbol.ctorIdx]
    exact key x rfl rfl⟩

/-- The naturality symbol `β_{f,g}` goes from `(g ⊗ f) ∘ β_{a,b}` to `β_{a',b'} ∘ (f ⊗ g)`: no
symbol goes back. -/
theorem BinaryWord₂.Symbol.isEmpty_braidNat_reversed {a b a' b' : FreeMonoidalCategory G₀}
    (f : BinarySentence G₁ a a') (g : BinarySentence G₁ b b') :
    IsEmpty (BinaryWord₂.Symbol G₁
      (.comp (braidSentence a' b') (.tensor f g))
      (.comp (.tensor g f) (braidSentence a b))) :=
  ⟨fun x => by
    have key : ∀ {p q : FreeMonoidalCategory G₀} {F G : BinarySentence G₁ p q},
        BinaryWord₂.Symbol G₁ F G →
        sentenceShape F = sentenceShape (G₁ := G₁)
          (.comp (braidSentence a' b') (.tensor f g)) →
        sentenceShape G = sentenceShape (G₁ := G₁)
          (.comp (.tensor g f) (braidSentence a b)) → False := by
      intro p q F G y h₁ h₂
      cases y <;> simp_all [sentenceShape, BinaryWord₁.Symbol.ctorIdx]
    exact key x rfl rfl⟩

/-- The pentagonator `π_{a,b,c,d}` goes from `(I_a ⊗ α_{b,c,d}) ∘ α_{a,b⊗c,d} ∘ (α_{a,b,c} ⊗ I_d)`
to `α_{a,b,c⊗d} ∘ α_{a⊗b,c,d}`: no symbol goes back. -/
theorem BinaryWord₂.Symbol.isEmpty_pentagonator_reversed (a b c d : FreeMonoidalCategory G₀) :
    IsEmpty (BinaryWord₂.Symbol G₁
      (.comp (assocSentence a b (c.tensor d)) (assocSentence (a.tensor b) c d))
      (.comp (.comp (.tensor (idSentence a) (assocSentence b c d))
          (assocSentence a (b.tensor c) d))
        (.tensor (assocSentence a b c) (idSentence d)))) :=
  ⟨fun x => by
    have key : ∀ {p q : FreeMonoidalCategory G₀} {F G : BinarySentence G₁ p q},
        BinaryWord₂.Symbol G₁ F G →
        sentenceShape F = sentenceShape (G₁ := G₁)
          (.comp (assocSentence a b (c.tensor d)) (assocSentence (a.tensor b) c d)) →
        sentenceShape G = sentenceShape (G₁ := G₁)
          (.comp (.comp (.tensor (idSentence a) (assocSentence b c d))
              (assocSentence a (b.tensor c) d))
            (.tensor (assocSentence a b c) (idSentence d))) → False := by
      intro p q F G y h₁ h₂
      cases y <;> simp_all [sentenceShape, BinaryWord₁.Symbol.ctorIdx]
    exact key x rfl rfl⟩

/-- The symbol `μ_{a,b}` goes from `(I_a ⊗ ℓ_b) ∘ α_{a,1,b} ∘ (r_a ⊗ I_b)` to `I_{a⊗b}`: no symbol
goes back. -/
theorem BinaryWord₂.Symbol.isEmpty_middleUnitor_reversed (a b : FreeMonoidalCategory G₀) :
    IsEmpty (BinaryWord₂.Symbol G₁
      (idSentence (a.tensor b))
      (.comp (.comp (.tensor (idSentence a) (leftUnitorSentence b)) (assocSentence a .unit b))
        (.tensor (rightUnitorSentence a) (idSentence b)))) :=
  ⟨fun x => by
    have key : ∀ {p q : FreeMonoidalCategory G₀} {F G : BinarySentence G₁ p q},
        BinaryWord₂.Symbol G₁ F G →
        sentenceShape F = sentenceShape (G₁ := G₁)
          (idSentence (a.tensor b)) →
        sentenceShape G = sentenceShape (G₁ := G₁)
          (.comp (.comp (.tensor (idSentence a) (leftUnitorSentence b)) (assocSentence a .unit b))
            (.tensor (rightUnitorSentence a) (idSentence b))) → False := by
      intro p q F G y h₁ h₂
      cases y <;> simp_all [sentenceShape, BinaryWord₁.Symbol.ctorIdx]
    exact key x rfl rfl⟩

/-- The symbol `λ_{a,b}` goes from `ℓ_a ⊗ I_b` to `ℓ_{a⊗b} ∘ α_{1,a,b}`: no symbol goes back. -/
theorem BinaryWord₂.Symbol.isEmpty_leftUnitor₂_reversed (a b : FreeMonoidalCategory G₀) :
    IsEmpty (BinaryWord₂.Symbol G₁
      (.comp (leftUnitorSentence (a.tensor b)) (assocSentence .unit a b))
      (.tensor (leftUnitorSentence a) (idSentence b))) :=
  ⟨fun x => by
    have key : ∀ {p q : FreeMonoidalCategory G₀} {F G : BinarySentence G₁ p q},
        BinaryWord₂.Symbol G₁ F G →
        sentenceShape F = sentenceShape (G₁ := G₁)
          (.comp (leftUnitorSentence (a.tensor b)) (assocSentence .unit a b)) →
        sentenceShape G = sentenceShape (G₁ := G₁)
          (.tensor (leftUnitorSentence a) (idSentence b)) → False := by
      intro p q F G y h₁ h₂
      cases y <;> simp_all [sentenceShape, BinaryWord₁.Symbol.ctorIdx]
    exact key x rfl rfl⟩

/-- The symbol `ρ_{a,b}` goes from `I_a ⊗ r_b` to `α_{a,b,1} ∘ r_{a⊗b}`: no symbol goes back. -/
theorem BinaryWord₂.Symbol.isEmpty_rightUnitor₂_reversed (a b : FreeMonoidalCategory G₀) :
    IsEmpty (BinaryWord₂.Symbol G₁
      (.comp (assocSentence a b .unit) (rightUnitorSentence (a.tensor b)))
      (.tensor (idSentence a) (rightUnitorSentence b))) :=
  ⟨fun x => by
    have key : ∀ {p q : FreeMonoidalCategory G₀} {F G : BinarySentence G₁ p q},
        BinaryWord₂.Symbol G₁ F G →
        sentenceShape F = sentenceShape (G₁ := G₁)
          (.comp (assocSentence a b .unit) (rightUnitorSentence (a.tensor b))) →
        sentenceShape G = sentenceShape (G₁ := G₁)
          (.tensor (idSentence a) (rightUnitorSentence b)) → False := by
      intro p q F G y h₁ h₂
      cases y <;> simp_all [sentenceShape, BinaryWord₁.Symbol.ctorIdx]
    exact key x rfl rfl⟩

/-- The hexagonator `R_{a,b,c}` goes from `α_{b,c,a} ∘ β_{a,b⊗c} ∘ α_{a,b,c}` to
`(I_b ⊗ β_{a,c}) ∘ α_{b,a,c} ∘ (β_{a,b} ⊗ I_c)`: no symbol goes back. -/
theorem BinaryWord₂.Symbol.isEmpty_hexR_reversed (a b c : FreeMonoidalCategory G₀) :
    IsEmpty (BinaryWord₂.Symbol G₁
      (.comp (.comp (.tensor (idSentence b) (braidSentence a c)) (assocSentence b a c))
        (.tensor (braidSentence a b) (idSentence c)))
      (.comp (.comp (assocSentence b c a) (braidSentence a (b.tensor c)))
        (assocSentence a b c))) :=
  ⟨fun x => by
    have key : ∀ {p q : FreeMonoidalCategory G₀} {F G : BinarySentence G₁ p q},
        BinaryWord₂.Symbol G₁ F G →
        sentenceShape F = sentenceShape (G₁ := G₁)
          (.comp (.comp (.tensor (idSentence b) (braidSentence a c)) (assocSentence b a c))
            (.tensor (braidSentence a b) (idSentence c))) →
        sentenceShape G = sentenceShape (G₁ := G₁)
          (.comp (.comp (assocSentence b c a) (braidSentence a (b.tensor c)))
            (assocSentence a b c)) → False := by
      intro p q F G y h₁ h₂
      cases y <;> simp_all [sentenceShape, BinaryWord₁.Symbol.ctorIdx]
    exact key x rfl rfl⟩

/-- The second hexagonator `S_{a,b,c}` goes from `α*_{c,a,b} ∘ β_{a⊗b,c} ∘ α*_{a,b,c}` to
`(β_{a,c} ⊗ I_b) ∘ α*_{a,c,b} ∘ (I_a ⊗ β_{b,c})`: no symbol goes back. -/
theorem BinaryWord₂.Symbol.isEmpty_hexS_reversed (a b c : FreeMonoidalCategory G₀) :
    IsEmpty (BinaryWord₂.Symbol G₁
      (.comp (.comp (.tensor (braidSentence a c) (idSentence b)) (.word (.symInv (.assoc a c b))))
        (.tensor (idSentence a) (braidSentence b c)))
      (.comp (.comp (.word (.symInv (.assoc c a b))) (braidSentence (a.tensor b) c))
        (.word (.symInv (.assoc a b c))))) :=
  ⟨fun x => by
    have key : ∀ {p q : FreeMonoidalCategory G₀} {F G : BinarySentence G₁ p q},
        BinaryWord₂.Symbol G₁ F G →
        sentenceShape F = .node 10 (.node 10 (.node 11 (.node 4 .nil .nil) (.node 0 .nil .nil))
          (.node 6 .nil .nil)) (.node 11 (.node 0 .nil .nil) (.node 4 .nil .nil)) →
        sentenceShape G = .node 10 (.node 10 (.node 6 .nil .nil) (.node 4 .nil .nil))
          (.node 6 .nil .nil) → False := by
      intro p q F G y h₁ h₂
      cases y <;> simp_all [sentenceShape, BinaryWord₁.Symbol.ctorIdx]
    exact key x rfl rfl⟩

/-- The unit `η_x` goes from `I_a` to `x* ∘ x`: no symbol goes back. -/
theorem BinaryWord₂.Symbol.isEmpty_unit_reversed {a b : FreeMonoidalCategory G₀}
    (x : BinaryWord₁.Symbol G₀ a b) :
    IsEmpty (BinaryWord₂.Symbol G₁ (.comp (.word (.symInv x)) (.word (.sym x))) (idSentence a)) :=
  ⟨fun y => by
    have key : ∀ {p q : FreeMonoidalCategory G₀} {F G : BinarySentence G₁ p q} (n : ℕ),
        BinaryWord₂.Symbol G₁ F G →
        sentenceShape F = .node 10 (.node (n + 5) .nil .nil) (.node n .nil .nil) →
        sentenceShape G = .node 0 .nil .nil → False := by
      intro p q F G n y h₁ h₂
      cases y <;> simp_all [sentenceShape, BinaryWord₁.Symbol.ctorIdx]
      omega
    exact key _ y rfl rfl⟩

/-- The counit `ε_x` goes from `x ∘ x*` to `I_b`: no symbol goes back. -/
theorem BinaryWord₂.Symbol.isEmpty_counit_reversed {a b : FreeMonoidalCategory G₀}
    (x : BinaryWord₁.Symbol G₀ a b) :
    IsEmpty (BinaryWord₂.Symbol G₁ (idSentence b) (.comp (.word (.sym x)) (.word (.symInv x)))) :=
  ⟨fun y => by
    have key : ∀ {p q : FreeMonoidalCategory G₀} {F G : BinarySentence G₁ p q} (n : ℕ),
        BinaryWord₂.Symbol G₁ F G → sentenceShape F = .node 0 .nil .nil →
        sentenceShape G = .node 10 (.node n .nil .nil) (.node (n + 5) .nil .nil) → False := by
      intro p q F G n y h₁ h₂
      cases y <;> simp_all [sentenceShape, BinaryWord₁.Symbol.ctorIdx]
      omega
    exact key _ y rfl rfl⟩

/-- The symbol `aᶜ` goes from `(f ∘ f') ∘ f''` to `f ∘ (f' ∘ f'')`: no symbol goes back. -/
theorem BinaryWord₂.Symbol.isEmpty_assocComp_reversed {a b c d : FreeMonoidalCategory G₀}
    (f : BinarySentence G₁ c d) (f' : BinarySentence G₁ b c) (f'' : BinarySentence G₁ a b) :
    IsEmpty (BinaryWord₂.Symbol G₁ (.comp f (.comp f' f'')) (.comp (.comp f f') f'')) :=
  ⟨fun y => by
    have key : ∀ {p q : FreeMonoidalCategory G₀} {F G : BinarySentence G₁ p q}
        (s t u : BinaryTree ℕ), BinaryWord₂.Symbol G₁ F G →
        sentenceShape F = .node 10 s (.node 10 t u) →
        sentenceShape G = .node 10 (.node 10 s t) u → False := by
      intro p q F G s t u y h₁ h₂
      cases y with
      | id =>
        have h := congrArg BinaryTree.numNodes (BinaryTree.node.inj (h₁.symm.trans h₂)).2.1
        simp only [BinaryTree.numNodes] at h
        omega
      | assocComp =>
        have h := congrArg BinaryTree.numNodes (BinaryTree.node.inj h₁).2.1
        have h' := congrArg BinaryTree.numNodes (BinaryTree.node.inj h₂).2.1
        simp only [sentenceShape, BinaryTree.numNodes] at h h'
        omega
      | leftUnitComp =>
        have h := congrArg BinaryTree.numNodes h₁
        have h' := congrArg BinaryTree.numNodes h₂
        simp only [sentenceShape, BinaryTree.numNodes] at h h'
        omega
      | _ => simp_all [sentenceShape, BinaryWord₁.Symbol.ctorIdx]
    exact key _ _ _ y rfl rfl⟩

/-- The symbol `rᶜ` goes from `f ∘ I_a` to `f`: no symbol goes back. -/
theorem BinaryWord₂.Symbol.isEmpty_rightUnitComp_reversed {a b : FreeMonoidalCategory G₀}
    (f : BinarySentence G₁ a b) : IsEmpty (BinaryWord₂.Symbol G₁ f (.comp f (idSentence a))) :=
  ⟨fun y => by
    have key : ∀ {p q : FreeMonoidalCategory G₀} {F G : BinarySentence G₁ p q},
        BinaryWord₂.Symbol G₁ F G →
        sentenceShape G = .node 10 (sentenceShape F) (.node 0 .nil .nil) → False := by
      intro p q F G y h
      have h' := congrArg BinaryTree.numNodes h
      cases y <;> first
        | (simp only [sentenceShape, BinaryTree.numNodes] at h'; omega)
        | simp [sentenceShape, BinaryWord₁.Symbol.ctorIdx] at h
    exact key y rfl⟩

/-- The symbol `ℓᶜ` goes from `I_b ∘ f` to `f`: no symbol goes back. -/
theorem BinaryWord₂.Symbol.isEmpty_leftUnitComp_reversed {a b : FreeMonoidalCategory G₀}
    (f : BinarySentence G₁ a b) : IsEmpty (BinaryWord₂.Symbol G₁ f (.comp (idSentence b) f)) :=
  ⟨fun y => by
    have key : ∀ {p q : FreeMonoidalCategory G₀} {F G : BinarySentence G₁ p q},
        BinaryWord₂.Symbol G₁ F G →
        sentenceShape G = .node 10 (.node 0 .nil .nil) (sentenceShape F) → False := by
      intro p q F G y h
      have h' := congrArg BinaryTree.numNodes h
      cases y <;> first
        | (simp only [sentenceShape, BinaryTree.numNodes] at h'; omega)
        | simp [sentenceShape, BinaryWord₁.Symbol.ctorIdx] at h
    exact key y rfl⟩

end Direction

section Consequence

open PresentationSanity

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}

/-- Transposition along a structure symbol: a paragraph `f ⇒ g ∘ x` gives one `f ∘ x* ⇒ g`. -/
theorem Paragraph.nonempty_comp_symInv {a b c : FreeMonoidalCategory G₀}
    (x : BinaryWord₁.Symbol G₀ a b) {f : BinarySentence G₁ a c} {g : BinarySentence G₁ b c}
    (p : Paragraph G₂ f (.comp g (.word (.sym x)))) :
    Nonempty (Paragraph G₂ (.comp f (.word (.symInv x))) g) :=
  ⟨.cons (.word (.sym (.rightUnitComp g)))
    (.cons (.hcomp (.single (.word (.sym (.id g)))) (.single (.word (.sym (.counit x)))))
      (.cons (.word (.sym (.assocComp g (.word (.sym x)) (.word (.symInv x)))))
        (.single (.hcomp p (.single (.word (.sym (.id (.word (.symInv x))))))))))⟩

/-- Whiskering: a paragraph `f ⇒ g` gives one `f ∘ h ⇒ g ∘ h` for every sentence `h`. -/
theorem Paragraph.nonempty_whiskerRight {a b c : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ b c} (p : Paragraph G₂ f g) (h : BinarySentence G₁ a b) :
    Nonempty (Paragraph G₂ (.comp f h) (.comp g h)) :=
  ⟨.single (.hcomp p (.single (.word (.sym (.id h)))))⟩

/-- A paragraph `f ⇒ g` may stand beside an identity: it gives one `f ⊗ I_c ⇒ g ⊗ I_c`. -/
theorem Paragraph.nonempty_tensor_id {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (p : Paragraph G₂ f g) (c : FreeMonoidalCategory G₀) :
    Nonempty (Paragraph G₂ (.tensor f (.word (.sym (.id c))))
      (.tensor g (.word (.sym (.id c))))) :=
  ⟨.single (.tensor p (.single (.word (.sym (.id _)))))⟩

/-- `I_a ⊗ I_{a'}` is a unit for composition: `(I_a ⊗ I_{a'}) ∘ f ⇒ f` (by `φ⊗_{a,a'}`). -/
theorem Paragraph.nonempty_tensorId_comp {a a' c : FreeMonoidalCategory G₀}
    (f : BinarySentence G₁ c (a.tensor a')) :
    Nonempty (Paragraph G₂ (.comp (.tensor (idSentence a) (idSentence a')) f) f) :=
  ⟨.cons (.word (.sym (.leftUnitComp f)))
    (.single (.hcomp (.single (.word (.symInv (.tensorUnit a a'))))
      (.single (.word (.sym (.id f))))))⟩

/-- The interchange law: `(f ⊗ I) ∘ (I ⊗ g) ⇒ (I ⊗ g) ∘ (f ⊗ I)` (by `φ⊗`, twice). -/
theorem Paragraph.nonempty_interchange {a b a' b' : FreeMonoidalCategory G₀}
    (f : BinarySentence G₁ a b) (g : BinarySentence G₁ a' b') :
    Nonempty (Paragraph G₂
      (.comp (.tensor f (idSentence b')) (.tensor (idSentence a) g))
      (.comp (.tensor (idSentence b) g) (.tensor f (idSentence a')))) :=
  ⟨.cons (.word (.symInv (.tensorator (idSentence b) g f (idSentence a'))))
    (.cons (.tensor (.single (.word (.symInv (.leftUnitComp f))))
        (.single (.word (.symInv (.rightUnitComp g)))))
      (.cons (.tensor (.single (.word (.sym (.rightUnitComp f))))
          (.single (.word (.sym (.leftUnitComp g)))))
        (.single (.word (.sym (.tensorator f (idSentence b') (idSentence a) g))))))⟩

/-- Naturality of `α`: `f ⊗ (g ⊗ h)` is `α ∘ ((f ⊗ g) ⊗ h) ∘ α*`. -/
theorem Paragraph.nonempty_assoc_conj {a b c a' b' c' : FreeMonoidalCategory G₀}
    (f : BinarySentence G₁ a a') (g : BinarySentence G₁ b b') (h : BinarySentence G₁ c c') :
    Nonempty (Paragraph G₂
      (.comp (.comp (assocSentence a' b' c') (.tensor (.tensor f g) h))
        (.word (.symInv (.assoc a b c))))
      (.tensor f (.tensor g h))) :=
  Paragraph.nonempty_comp_symInv _ (.single (.word (.symInv (.assocNat f g h))))

/-- Naturality of `ℓ`: `f` is `ℓ_b ∘ (I_1 ⊗ f) ∘ ℓ_a*`. -/
theorem Paragraph.nonempty_leftUnitor_conj {a b : FreeMonoidalCategory G₀}
    (f : BinarySentence G₁ a b) :
    Nonempty (Paragraph G₂
      (.comp (.comp (leftUnitorSentence b) (.tensor (idSentence .unit) f))
        (.word (.symInv (.leftUnitor a)))) f) :=
  Paragraph.nonempty_comp_symInv _ (.single (.word (.symInv (.leftUnitNat f))))

/-- Naturality of `r`: `f ⊗ I_1` is `r_b ∘ f ∘ r_a*`. -/
theorem Paragraph.nonempty_rightUnitor_conj {a b : FreeMonoidalCategory G₀}
    (f : BinarySentence G₁ a b) :
    Nonempty (Paragraph G₂
      (.comp (.comp (rightUnitorSentence b) f) (.word (.symInv (.rightUnitor a))))
      (.tensor f (idSentence .unit))) :=
  Paragraph.nonempty_comp_symInv _ (.single (.word (.symInv (.rightUnitNat f))))

/-- Naturality of `β`: `g ⊗ f` is `β ∘ (f ⊗ g) ∘ β*`. -/
theorem Paragraph.nonempty_braid_conj {a b a' b' : FreeMonoidalCategory G₀}
    (f : BinarySentence G₁ a a') (g : BinarySentence G₁ b b') :
    Nonempty (Paragraph G₂
      (.comp (.comp (braidSentence a' b') (.tensor f g)) (.word (.symInv (.braid a b))))
      (.tensor g f)) :=
  Paragraph.nonempty_comp_symInv _ (.single (.word (.symInv (.braidNat f g))))

/-- `π` writes `α_{a,b,c⊗d}` through three associators and `α_{a⊗b,c,d}*`. -/
theorem Paragraph.nonempty_pentagon (a b c d : FreeMonoidalCategory G₀) :
    Nonempty (Paragraph G₂
      (.comp (.comp (.comp (.tensor (idSentence a) (assocSentence b c d))
          (assocSentence a (b.tensor c) d)) (.tensor (assocSentence a b c) (idSentence d)))
        (.word (.symInv (.assoc (a.tensor b) c d))))
      (assocSentence a b (c.tensor d))) :=
  Paragraph.nonempty_comp_symInv _ (.single (.word (.sym (.pentagonator a b c d))))

/-- The triangle: `(I_a ⊗ ℓ_b) ∘ α_{a,1,b} ∘ (r_a ⊗ I_b) ⇒ I_a ⊗ I_b` (by `μ`). -/
theorem Paragraph.nonempty_triangle (a b : FreeMonoidalCategory G₀) :
    Nonempty (Paragraph G₂
      (.comp (.comp (.tensor (idSentence a) (leftUnitorSentence b))
          (assocSentence a .unit b)) (.tensor (rightUnitorSentence a) (idSentence b)))
      (.tensor (idSentence a) (idSentence b))) :=
  ⟨.cons (.word (.sym (.tensorUnit a b))) (.single (.word (.sym (.middleUnitor a b))))⟩

/-- `λ` writes `ℓ_{a⊗b}` as `(ℓ_a ⊗ I_b) ∘ α*`. -/
theorem Paragraph.nonempty_leftUnitor_tensor (a b : FreeMonoidalCategory G₀) :
    Nonempty (Paragraph G₂
      (.comp (.tensor (leftUnitorSentence a) (idSentence b))
        (.word (.symInv (.assoc .unit a b))))
      (leftUnitorSentence (a.tensor b))) :=
  Paragraph.nonempty_comp_symInv _ (.single (.word (.sym (.leftUnitor₂ a b))))

/-- `ρ` writes `α_{a,b,1}` as `(I_a ⊗ r_b) ∘ r_{a⊗b}*`. -/
theorem Paragraph.nonempty_rightUnitor_tensor (a b : FreeMonoidalCategory G₀) :
    Nonempty (Paragraph G₂
      (.comp (.tensor (idSentence a) (rightUnitorSentence b))
        (.word (.symInv (.rightUnitor (a.tensor b)))))
      (assocSentence a b .unit)) :=
  Paragraph.nonempty_comp_symInv _ (.single (.word (.sym (.rightUnitor₂ a b))))

/-- `R` writes `α_{b,c,a} ∘ β_{a,b⊗c}` through two braidings and `α_{a,b,c}*`. -/
theorem Paragraph.nonempty_hexagon (a b c : FreeMonoidalCategory G₀) :
    Nonempty (Paragraph G₂
      (.comp (.comp (.comp (.tensor (idSentence b) (braidSentence a c)) (assocSentence b a c))
          (.tensor (braidSentence a b) (idSentence c))) (.word (.symInv (.assoc a b c))))
      (.comp (assocSentence b c a) (braidSentence a (b.tensor c)))) :=
  Paragraph.nonempty_comp_symInv _ (.single (.word (.symInv (.hexR a b c))))

end Consequence

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory

open DualPairExample

/-- Clauses (1)–(3) of Definition 2.72 for an arbitrary computad: a binary word in `G₂` from `f`
to `g` is exactly one of a generator from `f` to `g`, a Table 2.5 symbol from `f` to `g`, or the
formal inverse of a symbol from `g` to `f`. -/
theorem SymmetricMonoidalComputad.exists_binaryWord₂_equiv_sum (G : SymmetricMonoidalComputad.{u})
    {a b : FreeMonoidalCategory G.gen₀} (f g : BinarySentence G.gen₁ a b) :
    ∃ e : BinaryWord₂ G.gen₂ f g ≃
        G.gen₂ f g ⊕ BinaryWord₂.Symbol G.gen₁ f g ⊕ BinaryWord₂.Symbol G.gen₁ g f,
      (∀ x, e (.gen x) = .inl x) ∧ (∀ x, e (.sym x) = .inr (.inl x)) ∧
        ∀ x, e (.symInv x) = .inr (.inr x) :=
  ⟨{ toFun := fun w => match w with
        | .gen x => .inl x
        | .sym x => .inr (.inl x)
        | .symInv x => .inr (.inr x)
     invFun := Sum.elim .gen (Sum.elim .sym .symInv)
     left_inv := fun w => by cases w <;> rfl
     right_inv := fun x => by rcases x with x | x | x <;> rfl },
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The source and the target of a generating 2-morphism are parallel sentences and need not be
equal: the cusp `α` of the dual pair goes from the zigzag sentence to `I_L`, another sentence. -/
theorem SymmetricMonoidalComputad.exists_gen₂_source_ne_target :
    ∃ (G : SymmetricMonoidalComputad.{u}) (a b : FreeMonoidalCategory G.gen₀)
      (f g : BinarySentence G.gen₁ a b), f ≠ g ∧ Nonempty (G.gen₂ f g) :=
  ⟨dualPairComputad, _, _, zigL, idS _, fun h => (nomatch h), ⟨.cuspL⟩⟩

/-- In the computad of a dual pair the only binary word from the zigzag sentence on `L` to `I_L`
is the cusp `(α)`: no symbol of Table 2.5, and no formal inverse of one, joins them. -/
theorem DualPairExample.binaryWord₂_zigL_eq_cuspL
    (w : BinaryWord₂ dualPairComputad.{u}.gen₂ zigL (idS _)) :
    w = .gen DualGen₂.cuspL := by
  cases w with
  | gen e => cases e; rfl
  | sym x => cases x
  | symInv x => cases x

/-- The computad of a dual pair has two generating 1-morphisms, `L ⊗ R → 1` and `1 → R ⊗ L`, and
no generating 1-morphism in the other direction `1 → L ⊗ R`. -/
theorem DualPairExample.dualPairComputad_gen₁ :
    Nonempty (dualPairComputad.{u}.gen₁
        ((FreeMonoidalCategory.of DualObj.L).tensor (.of .R)) .unit) ∧
      Nonempty (dualPairComputad.{u}.gen₁ .unit
        ((FreeMonoidalCategory.of DualObj.R).tensor (.of .L))) ∧
      IsEmpty (dualPairComputad.{u}.gen₁ .unit
        ((FreeMonoidalCategory.of DualObj.L).tensor (.of .R))) :=
  ⟨⟨.ev⟩, ⟨.coev⟩, ⟨fun e => nomatch e⟩⟩

end CategoryTheory.Bicategory

end
