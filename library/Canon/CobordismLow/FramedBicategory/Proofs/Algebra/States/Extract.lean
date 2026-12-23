import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Layers

/-!
# A pair pulled out of a path

A path of extended layers in which the further pair is inserted once is that pair inserted at the
head followed by a path of the layers `G`; one without it is a path of `G`.

## Main definitions

* `CobordismLow.Extracted`: the three forms of a path of extended layers.
* `CobordismLow.extract`, `CobordismLow.extractIso`: the form of a path and its comparison.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory

universe w v u o g

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {G : List O → List O → Type g}

/-- A path of `G`, the pair followed by a path of `G`, or a path in which the pair is inserted
several times. -/
inductive Extracted (a b : O) (G : List O → List O → Type g) (L L' : List O) : Type (max o g)
  /-- The pair is not inserted. -/
  | none (q : Layers G L L')
  /-- The pair is inserted once. -/
  | once (q : Layers G (a :: b :: L) L')
  /-- The pair is inserted several times. -/
  | many (p : Layers (InsertLayer a b G) L L')

variable (hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L'))
  (d : unit ⟶ tensorObj (obj a) (obj b)) {L L' L'' : List O}

/-- The 1-morphism of a form of a path. -/
@[reducible]
def Extracted.eval : Extracted a b G L L' → (nest obj L ⟶ nest obj L')
  | .none q => q.eval obj hom
  | .once q => coevHead d (nest obj L) ≫ q.eval obj hom
  | .many p => p.eval obj (InsertLayer.eval hom d)

/-- The form of a path from those of its first layer and of the rest. -/
@[reducible]
def Extracted.cons (p : Layers (InsertLayer a b G) L L'') :
    InsertSplit a b G L L' → Extracted a b G L' L'' → Extracted a b G L L''
  | .base g, .none q => .none (.cons g q)
  | .base g, .once q => .once (.cons (.cons a (.cons b g)) q)
  | .ins post, .none q => .once (post.append q)
  | .ins _, .once _ => .many p
  | .base _, .many _ => .many p
  | .ins _, .many _ => .many p

/-- The first layer passes the pair of the rest. -/
def Extracted.consIso (f : Layer (InsertLayer a b G) L L')
    (p : Layers (InsertLayer a b G) L' L'') :
    ∀ (s : InsertSplit a b G L L'), (f.eval obj (InsertLayer.eval hom d) ≅ s.eval hom d) →
      ∀ (E : Extracted a b G L' L''), (p.eval obj (InsertLayer.eval hom d) ≅ E.eval hom d) →
        ((Layers.cons f p).eval obj (InsertLayer.eval hom d) ≅
          (Extracted.cons (.cons f p) s E).eval hom d)
  | .base _, j, .none _, i => whiskerRightIso j _ ≪≫ whiskerLeftIso _ i
  | .base g, j, .once _, i =>
      (whiskerRightIso j _ ≪≫ whiskerLeftIso _ i) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (coevHeadNat d (g.eval obj hom)) _ ≪≫ α_ _ _ _
  | .ins post, j, .none q, i =>
      (whiskerRightIso j _ ≪≫ whiskerLeftIso _ i) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (post.evalAppend obj hom q).symm
  | .ins _, _, .once _, _ => Iso.refl _
  | .base _, _, .many _, _ => Iso.refl _
  | .ins _, _, .many _, _ => Iso.refl _

/-- The form of a path of extended layers. -/
@[reducible]
def extract : ∀ {L L' : List O}, Layers (InsertLayer a b G) L L' → Extracted a b G L L'
  | _, _, .nil L => .none (.nil L)
  | _, _, .cons f p => Extracted.cons (.cons f p) (insertSplit f) (extract p)

/-- A path names the 1-morphism of its form. -/
def extractIso : ∀ {L L' : List O} (p : Layers (InsertLayer a b G) L L'),
    p.eval obj (InsertLayer.eval hom d) ≅ (extract p).eval hom d
  | _, _, .nil _ => Iso.refl _
  | _, _, .cons f p =>
      Extracted.consIso hom d f p (insertSplit f) (insertSplitIso hom d f) (extract p)
        (extractIso p)

/-- The image of a path of `G` has that form. -/
theorem IsImage.extract_eq {L L' : List O} {p : Layers (InsertLayer a b G) L L'}
    {q : Layers G L L'} {ι : p.eval obj (InsertLayer.eval hom d) ≅ q.eval obj hom}
    (h : IsImage hom d p q ι) :
    ∃ e : extract p = .none q, (extractIso hom d p).hom ≫
      eqToHom (congrArg (Extracted.eval hom d) e) = ι.hom := by
  induction h with
  | nil L => exact ⟨rfl, by simp [extractIso]⟩
  | @cons L L₁ L₂ f g ι₀ hf p q ι₁ hp ih =>
    obtain ⟨e₁, h₁⟩ := ih
    obtain ⟨e₀, h₀⟩ := IsImageLayer.split_eq hom d hf
    have key : ∀ (s : InsertSplit a b G L L₁) (j : f.eval obj (InsertLayer.eval hom d) ≅
        s.eval hom d) (hs : s = .base g) (E : Extracted a b G L₁ L₂)
        (i : p.eval obj (InsertLayer.eval hom d) ≅ E.eval hom d) (hE : E = .none q),
        j.hom ≫ eqToHom (congrArg (InsertSplit.eval hom d) hs) = ι₀.hom →
        i.hom ≫ eqToHom (congrArg (Extracted.eval hom d) hE) = ι₁.hom →
        (Extracted.consIso hom d f p s j E i).hom ≫
            eqToHom (congrArg (Extracted.eval hom d)
              (show Extracted.cons (.cons f p) s E = .none (.cons g q) by rw [hs, hE])) =
          (whiskerRightIso ι₀ _ ≪≫ whiskerLeftIso _ ι₁).hom := by
      intro s j hs E i hE hj hi
      subst hs hE
      simp only [eqToHom_refl, Category.comp_id] at hj hi
      simp [Extracted.consIso, hj, hi]
    exact ⟨by rw [extract, e₀, e₁], key _ _ e₀ _ _ e₁ h₀ h₁⟩

end CobordismLow
