/-
A model of the anomaly-free modular presentation by empty manifolds and bordisms.
-/
import Canon.Bordism.BordismBicatCells
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation

/-!
# The empty model

Between empty surfaces there is only one class of bordisms whose 3-manifold is empty, and these
classes are closed under composition, disjoint union and inversion.  So every assignment of empty
manifolds, surfaces and classes to the generators of a presentation satisfies all relations.

* `BordismPresentation.EmptyModel.IsNullClass`: every bordism of the class is empty.
* `BordismPresentation.EmptyModel.isNullClass_paragraph`: the value of a paragraph in empty
  generators is empty.
* `BordismPresentation.EmptyModel.emptyModel`: the model of the anomaly-free modular presentation
  whose generating object is the empty manifold.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory BordismB Oriented
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace BordismPresentation.EmptyModel

variable {m : ℕ}

/-- Every bordism between bordisms of the class `c` has no points. -/
def IsNullClass {M N : ClosedOrientedManifold m} {S T : BordismB M N}
    (c : TwoBordism.Class S T) : Prop :=
  ∀ W : TwoBordism S T, TwoBordism.Class.mk W = c → IsEmpty W.carrier

/-- A class with one empty bordism has only empty bordisms. -/
theorem isNullClass_mk {M N : ClosedOrientedManifold m} {S T : BordismB M N}
    (W : TwoBordism S T) [IsEmpty W.carrier] : IsNullClass (TwoBordism.Class.mk W) := by
  intro W' h
  obtain ⟨ψ, -⟩ := TwoBordism.Class.mk_eq_mk_iff.1 h
  exact ⟨fun x => IsEmpty.false (ψ x)⟩

/-- Two classes of empty bordisms are equal. -/
theorem IsNullClass.eq {M N : ClosedOrientedManifold m} {S T : BordismB M N}
    {c d : TwoBordism.Class S T} (hc : IsNullClass c) (hd : IsNullClass d) : c = d := by
  obtain ⟨W, rfl⟩ := TwoBordism.Class.exists_rep c
  obtain ⟨W', rfl⟩ := TwoBordism.Class.exists_rep d
  have := hc W rfl
  have := hd W' rfl
  exact TwoBordism.Class.mk_eq_mk_iff.2
    ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
       contMDiff_toFun := fun x => isEmptyElim x
       contMDiff_invFun := fun x => isEmptyElim x },
      fun x => isEmptyElim x, 1, one_pos, fun p _ => isEmptyElim (W.sourceCollar p),
      fun p _ => isEmptyElim (W.targetCollar p), fun p _ => isEmptyElim (W.inCollar p),
      fun p _ => isEmptyElim (W.outCollar p)⟩

/-- The vertical composite of two classes of empty bordisms is one, and so are two classes whose
vertical composite is one. -/
theorem isNullClass_vcomp {M N : ClosedOrientedManifold m} {S T U : BordismB M N}
    (c : TwoBordism.Class S T) (d : TwoBordism.Class T U) :
    IsNullClass (TwoBordism.Class.vcomp c d) ↔ IsNullClass c ∧ IsNullClass d := by
  obtain ⟨W₁, W₂, X, j₁, j₂, hc, hd, hX, ⟨-, -, ⟨hcover, -⟩, -⟩, -⟩ :=
    TwoBordism.Class.isVComp_vcomp c d
  rw [← hX]
  subst hc hd
  constructor
  · intro h
    have := h X rfl
    have : IsEmpty W₁.carrier := Function.isEmpty j₁
    have : IsEmpty W₂.carrier := Function.isEmpty j₂
    exact ⟨isNullClass_mk W₁, isNullClass_mk W₂⟩
  · rintro ⟨h₁, h₂⟩
    have := h₁ W₁ rfl
    have := h₂ W₂ rfl
    have : IsEmpty X.carrier := by
      refine ⟨fun x => ?_⟩
      have hx : x ∈ Set.range j₁ ∪ Set.range j₂ := hcover ▸ Set.mem_univ x
      rcases hx with ⟨a, -⟩ | ⟨a, -⟩ <;> exact IsEmpty.false a
    exact isNullClass_mk X

/-- The class of the cylinder over an empty surface is empty. -/
theorem isNullClass_id {M N : ClosedOrientedManifold m} (S : BordismB M N)
    [h : IsEmpty S.carrier] : IsNullClass (TwoBordism.Class.id S) := by
  have : IsEmpty (TwoBordism.cylinder S).carrier :=
    inferInstanceAs (IsEmpty (Set.Icc (0 : ℝ) 1 × S.carrier))
  exact isNullClass_mk _

/-- The horizontal composite of two classes of empty bordisms is empty. -/
theorem isNullClass_hglue {M N P : ClosedOrientedManifold m} {S T : BordismB M N}
    {S' T' : BordismB N P} {c : TwoBordism.Class S T} {d : TwoBordism.Class S' T'}
    (hc : IsNullClass c) (hd : IsNullClass d) : IsNullClass (TwoBordism.Class.hglue c d) := by
  obtain ⟨W, W', X, j, j', h₁, h₂, hX, ⟨-, -, ⟨-, -, ⟨hcover, -⟩, -⟩, -⟩⟩ :=
    TwoBordism.Class.isHComp_hglue c d
  have := hc W h₁
  have := hd W' h₂
  have : IsEmpty X.carrier := by
    refine ⟨fun x => ?_⟩
    have hx : x ∈ Set.range j ∪ Set.range j' := hcover ▸ Set.mem_univ x
    rcases hx with ⟨a, -⟩ | ⟨a, -⟩ <;> exact IsEmpty.false a
  rw [← hX]
  exact isNullClass_mk X

/-- The disjoint union of two classes of empty bordisms is empty. -/
theorem isNullClass_sum {M N M' N' : ClosedOrientedManifold m} {S T : BordismB M N}
    {S' T' : BordismB M' N'} {c : TwoBordism.Class S T} {d : TwoBordism.Class S' T'}
    (hc : IsNullClass c) (hd : IsNullClass d) : IsNullClass (TwoBordism.Class.sum c d) := by
  obtain ⟨W, rfl⟩ := TwoBordism.Class.exists_rep c
  obtain ⟨W', rfl⟩ := TwoBordism.Class.exists_rep d
  have := hc W rfl
  have := hd W' rfl
  have : IsEmpty (W.sum W').carrier := inferInstanceAs (IsEmpty (W.carrier ⊕ W'.carrier))
  exact isNullClass_mk _

variable {X Y : (BordismBicat m).carrier}

/-- A 1-cell of the bordism bicategory is an empty bordism. -/
abbrev IsNullHom (f : X ⟶ Y) : Prop :=
  IsEmpty (BordismB.carrier f)

/-- The two directions of an isomorphism out of an empty 1-cell are empty. -/
theorem isNullClass_iso {f g : X ⟶ Y} (hf : IsNullHom f) (e : f ≅ g) :
    IsNullClass (m := m) (S := f) (T := g) e.hom ∧
      IsNullClass (m := m) (S := g) (T := f) e.inv := by
  have h : TwoBordism.Class.vcomp (S := f) (T := g) (U := f) e.hom e.inv =
      TwoBordism.Class.id f := e.hom_inv_id
  exact (isNullClass_vcomp _ _).1 (h ▸ isNullClass_id (h := hf))

/-- A 1-cell isomorphic to an empty one is empty. -/
theorem isNullHom_of_iso {f g : X ⟶ Y} (hf : IsNullHom f) (e : f ≅ g) : IsNullHom g := by
  obtain ⟨W, hW⟩ := TwoBordism.Class.exists_rep (S := f) (T := g) e.hom
  have := (isNullClass_iso hf e).1 W hW
  exact ⟨fun p => IsEmpty.false (W.targetCollar (Manifold.halfLineMk 0, p))⟩

/-- A composite 1-cell is empty exactly when both factors are. -/
theorem isNullHom_comp {Z : (BordismBicat m).carrier} (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsNullHom (f ≫ g) ↔ IsNullHom f ∧ IsNullHom g := by
  constructor
  · intro h
    have : IsEmpty (GlueCarrier (M := X.as) (N := Y.as) (P := Z.as) f g) := h
    exact ⟨Function.isEmpty (glueInl (M := X.as) (N := Y.as) (P := Z.as) f g),
      Function.isEmpty (glueInr (M := X.as) (N := Y.as) (P := Z.as) f g)⟩
  · rintro ⟨hf, hg⟩
    refine ⟨fun x => ?_⟩
    have hx := (range_glueInl_union_range_glueInr (M := X.as) (N := Y.as) (P := Z.as) f g).symm ▸
      Set.mem_univ x
    rcases hx with ⟨a, -⟩ | ⟨a, -⟩
    exacts [hf.false a, hg.false a]

/-- The identity of an empty object is empty. -/
theorem isNullHom_id (X : (BordismBicat m).carrier) (h : IsEmpty X.as.carrier) :
    IsNullHom (𝟙 X) :=
  inferInstanceAs (IsEmpty (Set.Icc (0 : ℝ) 1 × X.as.carrier))

variable {G₀ : Type}

/-- Every binary word has an empty value when the generating objects have. -/
theorem isEmpty_evalWord {o : G₀ → (BordismBicat m).carrier} (ho : ∀ x, IsEmpty (o x).as.carrier) :
    ∀ a : FreeMonoidalCategory G₀, IsEmpty ((BordismBicat m).evalWord o a).as.carrier
  | .of x => ho x
  | .unit => inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty m).carrier)
  | .tensor a b =>
    have := isEmpty_evalWord ho a
    have := isEmpty_evalWord ho b
    inferInstanceAs (IsEmpty
      (((BordismBicat m).evalWord o a).as.carrier ⊕ ((BordismBicat m).evalWord o b).as.carrier))

variable {o : G₀ → (BordismBicat m).carrier} (ho : ∀ x, IsEmpty (o x).as.carrier)
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type}
  (mo : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
    ((BordismBicat m).evalWord o a ⟶ (BordismBicat m).evalWord o b))
  (hm : ∀ {a b : FreeMonoidalCategory G₀} (x : G₁ a b), IsNullHom (mo x))

include ho in
/-- The values of a structure symbol and of its formal inverse are empty. -/
theorem isNullHom_symbol {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b) :
    IsNullHom ((BordismBicat m).evalSymbolHom o x) ∧
      IsNullHom ((BordismBicat m).evalSymbolInv o (fun _ => 𝟙 _) x) :=
  (isNullHom_comp _ _).1 (isNullHom_of_iso (isNullHom_id _ (isEmpty_evalWord ho a))
    ((BordismBicat m).evalSymbolUnit o (fun _ => 𝟙 _) (fun _ => Iso.refl _) x))

include ho hm in
/-- The value of every binary sentence in empty generators is empty. -/
theorem isNullHom_sentence : ∀ {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b),
    IsNullHom ((BordismBicat m).evalSentence o mo f)
  | _, _, .word (.gen x) => hm x
  | _, _, .word (.sym x) => (isNullHom_symbol ho x).1
  | _, _, .word (.symInv x) => (isNullHom_symbol ho x).2
  | _, _, .comp f g => (isNullHom_comp _ _).2 ⟨isNullHom_sentence g, isNullHom_sentence f⟩
  | _, _, .tensor (a := a) (b := b) (a' := a') (b' := b') f g =>
    have := isNullHom_sentence f
    have := isNullHom_sentence g
    inferInstanceAs (IsEmpty (BordismB.carrier ((BordismBicat m).evalSentence o mo f) ⊕
      BordismB.carrier ((BordismBicat m).evalSentence o mo g)))

variable {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type}
  (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat m).evalSentence o mo f ⟶ (BordismBicat m).evalSentence o mo g))
  (ht : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (x : G₂ f g),
    IsNullClass (m := m) (t x))

include ho hm ht in
mutual
/-- The value of every paragraph in empty generators is empty. -/
theorem isNullClass_paragraph : ∀ {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (p : Paragraph G₂ f g),
    IsNullClass (m := m) ((BordismBicat m).evalParagraph o mo t p)
  | _, _, _, _, .single x => isNullClass_atom x
  | _, _, _, _, .cons x p => (isNullClass_vcomp _ _).2 ⟨isNullClass_paragraph p, isNullClass_atom x⟩

/-- The value of a paragraph which is not a concatenation, in empty generators, is empty. -/
theorem isNullClass_atom : ∀ {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (x : Paragraph.Atom G₂ f g),
    IsNullClass (m := m) ((BordismBicat m).evalAtomOf o (fun _ => 𝟙 _) mo
      (fun y => (BordismBicat m).evalSymbol₂ o mo y) t x)
  | _, _, _, _, .word (.gen e) => ht e
  | _, _, _, _, .word (.sym x) =>
    (isNullClass_iso (isNullHom_sentence ho mo hm _) ((BordismBicat m).evalSymbol₂ o mo x)).1
  | _, _, _, _, .word (.symInv x) =>
    (isNullClass_iso (isNullHom_sentence ho mo hm _) ((BordismBicat m).evalSymbol₂ o mo x)).2
  | _, _, _, _, .hcomp p p' => (isNullClass_vcomp _ _).2
      ⟨isNullClass_hglue (isNullClass_paragraph p')
        (isNullClass_id (h := isNullHom_sentence ho mo hm _)),
        isNullClass_hglue (isNullClass_id (h := isNullHom_sentence ho mo hm _))
          (isNullClass_paragraph p)⟩
  | _, _, _, _, .tensor p p' => isNullClass_sum (isNullClass_paragraph p) (isNullClass_paragraph p')
end

/-- The diffeomorphism between two empty bordisms with the same ends. -/
def emptyDiffeo {M N : ClosedOrientedManifold m} (f g : BordismB M N) (hf : IsEmpty f.carrier)
    (hg : IsEmpty g.carrier) : CollarDiffeo f g :=
  haveI := hf
  haveI := hg
  ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
     contMDiff_toFun := fun x => isEmptyElim x
     contMDiff_invFun := fun x => isEmptyElim x },
    fun x => isEmptyElim x,
    ⟨1, one_pos, fun p _ => isEmptyElim (BordismB.inCollar f p)⟩,
    ⟨1, one_pos, fun p _ => isEmptyElim (BordismB.outCollar f p)⟩⟩

/-- The mapping cylinder between two empty bordisms is empty. -/
theorem isNullClass_emptyDiffeo {M N : ClosedOrientedManifold m} {f g : BordismB M N}
    (hf : IsEmpty f.carrier) (hg : IsEmpty g.carrier) :
    IsNullClass (TwoBordism.Class.ofDiffeo (emptyDiffeo f g hf hg)) := by
  have : IsEmpty (TwoBordism.mappingCylinder (emptyDiffeo f g hf hg).toDiffeomorph
      (emptyDiffeo f g hf hg).preserves (emptyDiffeo f g hf hg).inCollar
      (emptyDiffeo f g hf hg).outCollar).carrier :=
    haveI := hf
    inferInstanceAs (IsEmpty (Set.Icc (0 : ℝ) 1 × BordismB.carrier f))
  exact isNullClass_mk _

/-- The generating object of the empty model, the empty 1-manifold. -/
abbrev emptyObj : PUnit.{1} → (BordismBicat 1).carrier :=
  fun _ => (BordismBicat 1).monoidal.tensorUnit.unit

/-- The 1-morphisms of the empty model: empty cylinders. -/
def emptyHom : {a b : FreeMonoidalCategory PUnit.{1}} → RibbonGen₁ a b →
    ((BordismBicat 1).evalWord emptyObj a ⟶ (BordismBicat 1).evalWord emptyObj b)
  | _, _, .pants => (BordismBicat 1).monoidal.tensorUnit.lApp (emptyObj PUnit.unit)
  | _, _, .copants =>
    (BordismBicat 1).monoidal.tensorUnit.leftUnitor.inv.app (emptyObj PUnit.unit)
  | _, _, .cup => 𝟙 _
  | _, _, .cap => 𝟙 _

/-- The generating object of the empty model has no points. -/
theorem isEmpty_emptyObj (x : PUnit.{1}) : IsEmpty (emptyObj x).as.carrier :=
  inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier)

/-- The 1-morphisms of the empty model are empty. -/
theorem isNullHom_emptyHom {a b : FreeMonoidalCategory PUnit.{1}} (x : RibbonGen₁ a b) :
    IsNullHom (emptyHom x) := by
  cases x
  · exact (isNullHom_symbol (o := emptyObj) isEmpty_emptyObj
      (.leftUnitor (.of PUnit.unit))).1
  · exact (isNullHom_symbol (o := emptyObj) isEmpty_emptyObj
      (.leftUnitor (.of PUnit.unit))).2
  · exact isNullHom_id _ (isEmpty_emptyObj PUnit.unit)
  · exact isNullHom_id _ (isEmpty_emptyObj PUnit.unit)

/-- The empty model of the anomaly-free modular presentation: the generating object is the empty
1-manifold and every other generator has an empty value. -/
def emptyModel : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1) where
  obj := emptyObj
  hom := emptyHom
  hom₂ {_ _ f g} _ := TwoBordism.Class.ofDiffeo (emptyDiffeo _ _
    (isNullHom_sentence isEmpty_emptyObj emptyHom isNullHom_emptyHom f)
    (isNullHom_sentence isEmpty_emptyObj emptyHom isNullHom_emptyHom g))
  rel_eq r s _ := by
    refine IsNullClass.eq (isNullClass_paragraph isEmpty_emptyObj emptyHom isNullHom_emptyHom _
      (fun _ => ?_) r) (isNullClass_paragraph isEmpty_emptyObj emptyHom isNullHom_emptyHom _
      (fun _ => ?_) s) <;> exact isNullClass_emptyDiffeo _ _

end BordismPresentation.EmptyModel
