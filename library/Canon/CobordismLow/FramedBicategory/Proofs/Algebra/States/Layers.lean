import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LiftPaths
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Exchanges
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Shifted

/-!
# Layers with one further inserted pair

Given layers `G`, a further kind of layer inserts a pair at the head. Every layer of the extended
kind is either a layer of `G` or the insertion at the head followed by a path of `G`.

## Main definitions

* `CobordismLow.InsertLayer`: the extended layers.
* `CobordismLow.InsertSplit`, `Layer.insertSplit`, `Layer.insertSplitIso`: the two forms of a
  layer.
* `CobordismLow.IsImage`: a path of the extended layers is that of a path of `G`.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory

universe w v u o g

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M}

/-- The layers of `G` and the insertion of a pair at the head. -/
inductive InsertLayer (a b : O) (G : List O → List O → Type g) :
    List O → List O → Type (max o g)
  /-- A layer of `G`. -/
  | old {L L' : List O} (f : G L L') : InsertLayer a b G L L'
  /-- The pair is inserted at the head. -/
  | ins (L : List O) : InsertLayer a b G L (a :: b :: L)

variable {a b : O} {G : List O → List O → Type g}
  (hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L'))
  (d : unit ⟶ tensorObj (obj a) (obj b))

/-- The 1-morphism named by an extended layer. -/
@[reducible]
def InsertLayer.eval : ∀ {L L' : List O}, InsertLayer a b G L L' → (nest obj L ⟶ nest obj L')
  | _, _, .old f => hom f
  | _, _, .ins L => coevHead d (nest obj L)

/-- A layer of `G`, or the insertion at the head followed by a path of `G`. -/
inductive InsertSplit (a b : O) (G : List O → List O → Type g) :
    List O → List O → Type (max o g)
  /-- A layer of `G`. -/
  | base {L L' : List O} (f : Layer G L L') : InsertSplit a b G L L'
  /-- The insertion followed by a path. -/
  | ins {L L' : List O} (post : Layers G (a :: b :: L) L') : InsertSplit a b G L L'

/-- The 1-morphism named by a split layer. -/
@[reducible]
def InsertSplit.eval : ∀ {L L' : List O}, InsertSplit a b G L L' → (nest obj L ⟶ nest obj L')
  | _, _, .base f => f.eval obj hom
  | L, _, .ins post => coevHead d (nest obj L) ≫ post.eval obj hom

variable (a b G) in
/-- The path by which a letter behind an inserted pair comes to its front. -/
@[reducible]
def shiftPath (x : O) (L : List O) : Layers G (a :: b :: x :: L) (x :: a :: b :: L) :=
  .cons (.cons a (.swap b x L)) (.single (.swap a x (b :: L)))

/-- A split layer with a letter put in front. -/
@[reducible]
def InsertSplit.cons (x : O) :
    ∀ {L L' : List O}, InsertSplit a b G L L' → InsertSplit a b G (x :: L) (x :: L')
  | _, _, .base f => .base (.cons x f)
  | L, _, .ins post => .ins ((shiftPath a b G x L).append (post.lift x))

/-- A letter in front of a split layer slides past its pair. -/
def InsertSplit.consIso (x : O) : ∀ {L L' : List O} (s : InsertSplit a b G L L'),
    tensorHom (𝟙 (obj x)) (s.eval hom d) ≅ (s.cons x).eval hom d
  | _, _, .base _ => Iso.refl _
  | L, _, .ins post =>
      (compTensorLeft (obj x) _ _).symm ≪≫
        whiskerRightIso (coevHeadShift d (obj x) (nest obj L)) _ ≪≫
        α_ _ _ _ ≪≫
        whiskerLeftIso _ (α_ _ _ _ ≪≫
          whiskerLeftIso _ (whiskerLeftIso _ (post.evalLift obj hom x).symm))

/-- The two forms of an extended layer. -/
@[reducible]
def insertSplit : ∀ {L L' : List O}, Layer (InsertLayer a b G) L L' → InsertSplit a b G L L'
  | _, _, .swap x y L => .base (.swap x y L)
  | _, _, .of (.old f) => .base (.of f)
  | _, _, .of (.ins _) => .ins (.nil _)
  | _, _, .cons x f => (insertSplit f).cons x

/-- An extended layer names the 1-morphism of its form. -/
def insertSplitIso : ∀ {L L' : List O} (f : Layer (InsertLayer a b G) L L'),
    f.eval obj (InsertLayer.eval hom d) ≅ (insertSplit f).eval hom d
  | _, _, .swap _ _ _ => Iso.refl _
  | _, _, .of (.old _) => Iso.refl _
  | _, _, .of (.ins _) => (ρ_ _).symm
  | _, _, .cons x f =>
      tensorIso (Iso.refl _) (insertSplitIso f) ≪≫ (insertSplit f).consIso hom d x

/-- An extended layer is that of a layer of `G`. -/
inductive IsImageLayer : ∀ {L L' : List O} (f : Layer (InsertLayer a b G) L L')
    (g : Layer G L L'), (f.eval obj (InsertLayer.eval hom d) ≅ g.eval obj hom) → Prop
  /-- An exchange. -/
  | swap (x y : O) (L : List O) : IsImageLayer (.swap x y L) (.swap x y L) (Iso.refl _)
  /-- A layer of `G` at the head. -/
  | old {L L' : List O} (f : G L L') : IsImageLayer (.of (.old f)) (.of f) (Iso.refl _)
  /-- The same behind a letter. -/
  | cons (x : O) {L L' : List O} {f : Layer (InsertLayer a b G) L L'} {g : Layer G L L'}
      {ι : f.eval obj (InsertLayer.eval hom d) ≅ g.eval obj hom} (h : IsImageLayer f g ι) :
      IsImageLayer (.cons x f) (.cons x g) (tensorIso (Iso.refl _) ι)

/-- A path of extended layers is that of a path of `G`. -/
inductive IsImage : ∀ {L L' : List O} (p : Layers (InsertLayer a b G) L L')
    (q : Layers G L L'), (p.eval obj (InsertLayer.eval hom d) ≅ q.eval obj hom) → Prop
  /-- The empty path. -/
  | nil (L : List O) : IsImage (.nil L) (.nil L) (Iso.refl _)
  /-- A layer and a path. -/
  | cons {L L' L'' : List O} {f : Layer (InsertLayer a b G) L L'} {g : Layer G L L'}
      {ι : f.eval obj (InsertLayer.eval hom d) ≅ g.eval obj hom}
      (hf : IsImageLayer hom d f g ι) {p : Layers (InsertLayer a b G) L' L''}
      {q : Layers G L' L''} {ι' : p.eval obj (InsertLayer.eval hom d) ≅ q.eval obj hom}
      (hp : IsImage p q ι') :
      IsImage (.cons f p) (.cons g q) (whiskerRightIso ι _ ≪≫ whiskerLeftIso _ ι')

/-- The image of a layer is split as that layer. -/
theorem IsImageLayer.split_eq : ∀ {L L' : List O} {f : Layer (InsertLayer a b G) L L'}
    {g : Layer G L L'} {ι : f.eval obj (InsertLayer.eval hom d) ≅ g.eval obj hom},
    IsImageLayer hom d f g ι →
    ∃ h : insertSplit f = .base g, (insertSplitIso hom d f).hom ≫
      eqToHom (congrArg (InsertSplit.eval hom d) h) = ι.hom := by
  intro L L' f g ι h
  induction h with
  | swap x y L => exact ⟨rfl, by simp [insertSplitIso]⟩
  | old f => exact ⟨rfl, by simp [insertSplitIso]⟩
  | @cons x L L' f g ι h ih =>
    obtain ⟨h', h''⟩ := ih
    refine ⟨congrArg (InsertSplit.cons x) h', ?_⟩
    have key : ∀ (s : InsertSplit a b G L L') (hs : s = .base g)
        (j : f.eval obj (InsertLayer.eval hom d) ≅ s.eval hom d),
        j.hom ≫ eqToHom (congrArg (InsertSplit.eval hom d) hs) = ι.hom →
        (tensorIso (Iso.refl (𝟙 (obj x))) j ≪≫ s.consIso hom d x).hom ≫
            eqToHom (congrArg (InsertSplit.eval hom d) (congrArg (InsertSplit.cons x) hs)) =
          (tensorIso (Iso.refl (𝟙 (obj x))) ι).hom := by
      intro s hs j hj
      subst hs
      simp only [eqToHom_refl, Category.comp_id] at hj ⊢
      simp [InsertSplit.consIso, hj]
    exact key _ h' _ h''

/-- A path of `G` as a path of extended layers. -/
theorem exists_isImageLayer : ∀ {L L' : List O} (g : Layer G L L'),
    ∃ f ι, IsImageLayer (obj := obj) hom d f g ι
  | _, _, .swap x y L => ⟨_, _, .swap x y L⟩
  | _, _, .of f => ⟨_, _, .old f⟩
  | _, _, .cons x g =>
      let ⟨_, _, h⟩ := exists_isImageLayer g
      ⟨_, _, .cons x h⟩

/-- Every path of `G` has an image. -/
theorem exists_isImage : ∀ {L L' : List O} (q : Layers G L L'),
    ∃ p ι, IsImage (obj := obj) hom d p q ι
  | _, _, .nil L => ⟨_, _, .nil L⟩
  | _, _, .cons g q =>
      let ⟨_, _, h⟩ := exists_isImageLayer hom d g
      let ⟨_, _, h'⟩ := exists_isImage q
      ⟨_, _, .cons h h'⟩

end CobordismLow
