/-
Adjoints of sentences with units and counits which are values of paragraphs.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.Lemmas.BordismPresentation.Generation.ParagraphIso

/-!
# Adjoint sentences

If every generating 1-morphism has, among the values of sentences, a right adjoint whose unit and
counit are values of paragraphs, then so does every sentence.  The mate of a 2-cell out of such a
sentence determines it by operations on values of paragraphs, and such adjoints are unique up to
isomorphisms by values of paragraphs.

## Main results

* `BordismPresentation.Generation.hasParagraphAdjoint`: every sentence has such an adjoint.
* `BordismPresentation.Generation.IsParagraphAdjunction.isParagraphValue_of_mate`: a 2-cell
  whose mate is the value of a paragraph is one.
* `BordismPresentation.Generation.IsParagraphAdjunction.rightAdjoint_paragraphIsomorphic`:
  uniqueness.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace BordismPresentation.Generation

section Reverse

variable {B : Type*} [Bicategory B] {x y : B} {f : x ⟶ y} {g : y ⟶ x}

/-- An adjunction with invertible unit and counit may be read backwards. -/
theorem exists_reversed_adjunction (η : 𝟙 x ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 y) (adj : f ⊣ g)
    (hη : adj.unit = η.hom) (hε : adj.counit = ε.hom) :
    ∃ adj' : g ⊣ f, adj'.unit = ε.inv ∧ adj'.counit = η.inv := by
  have hl := adj.left_triangle
  have hr := adj.right_triangle
  rw [hη, hε] at hl hr
  refine ⟨⟨ε.inv, η.inv, ?_, ?_⟩, rfl, rfl⟩
  · rw [← rightZigzagIso_inv]
    exact Iso.inv_ext (by
      rw [rightZigzagIso_hom, hr]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id])
  · rw [← leftZigzagIso_inv]
    exact Iso.inv_ext (by
      rw [leftZigzagIso_hom, hl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id])

end Reverse

variable {N : SymMonBicat.{w, v, u₁}} {G₀ : Type u} {o : G₀ → N.carrier}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g)}
  {a b c a' b' : FreeMonoidalCategory G₀}

variable (N o m t) in
/-- The adjunction between the values of the sentences `f` and `g` has values of paragraphs as
unit and counit. -/
def IsParagraphAdjunction (f : BinarySentence G₁ a b) (g : BinarySentence G₁ b a)
    (adj : N.evalSentence o m f ⊣ N.evalSentence o m g) : Prop :=
  IsParagraphValue N o m t (.id a) (g.comp f) adj.unit ∧
    IsParagraphValue N o m t (f.comp g) (.id b) adj.counit

variable (N o m t) in
/-- The sentence `f` has a right adjoint sentence by values of paragraphs. -/
def HasParagraphAdjoint (f : BinarySentence G₁ a b) : Prop :=
  ∃ g adj, IsParagraphAdjunction N o m t f g adj

/-- The values of a structure symbol and of its formal inverse are adjoint, by the values of
the unit and counit symbols. -/
theorem exists_symbol_adjunction (x : BinaryWord₁.Symbol G₀ a b) :
    ∃ adj : N.evalSymbolHom o x ⊣ N.evalSymbolInv o (fun _ => 𝟙 _) x,
      adj.unit = (N.evalSymbolUnit o (fun _ => 𝟙 _) (fun _ => Iso.refl _) x).hom ∧
        adj.counit = (N.evalSymbolCounit o (fun _ => 𝟙 _) (fun _ => Iso.refl _) x).hom := by
  cases x with
  | id a =>
    refine ⟨Adjunction.id _, ?_, ?_⟩
    · show (ρ_ (𝟙 (N.evalWord o a))).inv = 𝟙 _ ≫ (λ_ (𝟙 (N.evalWord o a))).inv
      exact unitors_inv_equal.symm.trans (Category.id_comp _).symm
    · exact (Category.comp_id _).symm
  | assoc a b c => exact ⟨N.monoidal.associator.appAdjunction _, rfl, rfl⟩
  | leftUnitor a => exact ⟨N.monoidal.tensorUnit.leftUnitor.appAdjunction _, rfl, rfl⟩
  | rightUnitor a =>
    exact exists_reversed_adjunction
      (N.monoidal.tensorUnit.rightUnitor.unitAppIso (N.evalWord o a))
      (N.monoidal.tensorUnit.rightUnitor.counitAppIso (N.evalWord o a))
      (N.monoidal.tensorUnit.rightUnitor.appAdjunction _) rfl rfl
  | braid a b => exact ⟨N.symmetric.braiding.appAdjunction _, rfl, rfl⟩

/-- A structure symbol has its formal inverse as right adjoint. -/
theorem hasParagraphAdjoint_sym (x : BinaryWord₁.Symbol G₀ a b) :
    HasParagraphAdjoint N o m t (.word (.sym x) : BinarySentence G₁ a b) := by
  obtain ⟨adj, hη, hε⟩ := exists_symbol_adjunction (N := N) (o := o) x
  refine ⟨.word (.symInv x), adj, ?_, ?_⟩
  · rw [hη]; exact IsParagraphValue.sym (.unit x)
  · rw [hε]; exact IsParagraphValue.sym (.counit x)

/-- The formal inverse of a structure symbol has the symbol as right adjoint. -/
theorem hasParagraphAdjoint_symInv (x : BinaryWord₁.Symbol G₀ a b) :
    HasParagraphAdjoint N o m t (.word (.symInv x) : BinarySentence G₁ b a) := by
  obtain ⟨adj, hη, hε⟩ := exists_symbol_adjunction (N := N) (o := o) x
  obtain ⟨adj', hη', hε'⟩ := exists_reversed_adjunction _ _ adj hη hε
  refine ⟨.word (.sym x), adj', ?_, ?_⟩
  · rw [hη']; exact IsParagraphValue.symInv (.counit x)
  · rw [hε']; exact IsParagraphValue.symInv (.unit x)

namespace IsParagraphAdjunction

/-- Adjunctions by values of paragraphs compose. -/
theorem comp {f₁ : BinarySentence G₁ a b} {g₁ : BinarySentence G₁ b a}
    {f₂ : BinarySentence G₁ b c} {g₂ : BinarySentence G₁ c b}
    {adj₁ : N.evalSentence o m f₁ ⊣ N.evalSentence o m g₁}
    {adj₂ : N.evalSentence o m f₂ ⊣ N.evalSentence o m g₂}
    (h₁ : IsParagraphAdjunction N o m t f₁ g₁ adj₁)
    (h₂ : IsParagraphAdjunction N o m t f₂ g₂ adj₂) :
    IsParagraphAdjunction N o m t (f₂.comp f₁) (g₁.comp g₂) (adj₁.comp adj₂) := by
  constructor
  · have e : (adj₁.comp adj₂).unit = adj₁.unit ≫
        N.evalSentence o m f₁ ◁ ((λ_ _).inv ≫ adj₂.unit ▷ N.evalSentence o m g₁ ≫
          (α_ _ _ _).hom) ≫ (α_ _ _ _).inv := by
      dsimp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit]
      bicategory
    rw [e]
    exact h₁.1.comp <|
      (((IsParagraphIso.leftUnitor g₁).2.comp <|
        (h₂.1.whiskerRight g₁).comp (IsParagraphIso.associator f₂ g₂ g₁).1).whiskerLeft f₁).comp
      (IsParagraphIso.associator f₁ f₂ (g₁.comp g₂)).2
  · have e : (adj₁.comp adj₂).counit = (α_ _ _ _).hom ≫
        N.evalSentence o m g₂ ◁ ((α_ _ _ _).inv ≫ adj₁.counit ▷ N.evalSentence o m f₂ ≫
          (λ_ _).hom) ≫ adj₂.counit := by
      dsimp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit]
      bicategory
    rw [e]
    exact (IsParagraphIso.associator g₂ g₁ (f₂.comp f₁)).1.comp <|
      (((IsParagraphIso.associator g₁ f₁ f₂).2.comp <|
        (h₁.2.whiskerRight f₂).comp (IsParagraphIso.leftUnitor f₂).1).whiskerLeft g₂).comp h₂.2

/-- Adjunctions by values of paragraphs have tensor products. -/
theorem tensor {f : BinarySentence G₁ a b} {g : BinarySentence G₁ b a}
    {f' : BinarySentence G₁ a' b'} {g' : BinarySentence G₁ b' a'}
    {adj : N.evalSentence o m f ⊣ N.evalSentence o m g}
    {adj' : N.evalSentence o m f' ⊣ N.evalSentence o m g'}
    (h : IsParagraphAdjunction N o m t f g adj)
    (h' : IsParagraphAdjunction N o m t f' g' adj') :
    IsParagraphAdjunction N o m t (f.tensor f') (g.tensor g')
      (N.monoidal.tensorAdjunction adj adj') :=
  ⟨(IsParagraphIso.tensorIdIso a a').2.comp <|
      (h.1.tensor h'.1).comp (IsParagraphIso.tensorator f g f' g').2,
    (IsParagraphIso.tensorator g f g' f').1.comp <|
      (h.2.tensor h'.2).comp (IsParagraphIso.tensorIdIso b b').1⟩

/-- A 2-cell out of a left adjoint whose mate is the value of a paragraph is the value of a
paragraph. -/
theorem isParagraphValue_of_mate {f h : BinarySentence G₁ a b} {g : BinarySentence G₁ b a}
    {adj : N.evalSentence o m f ⊣ N.evalSentence o m g}
    (hadj : IsParagraphAdjunction N o m t f g adj)
    {x : N.evalSentence o m f ⟶ N.evalSentence o m h}
    (hx : IsParagraphValue N o m t (.id a) (g.comp h)
      (adj.unit ≫ x ▷ N.evalSentence o m g)) :
    IsParagraphValue N o m t f h x := by
  have e : x = (λ_ _).inv ≫ (adj.unit ≫ x ▷ N.evalSentence o m g) ▷ N.evalSentence o m f ≫
      (α_ _ _ _).hom ≫ N.evalSentence o m h ◁ adj.counit ≫ (ρ_ _).hom := by
    symm
    calc
      _ = (λ_ _).inv ≫ adj.unit ▷ N.evalSentence o m f ≫ (α_ _ _ _).hom ≫
          (x ▷ (N.evalSentence o m g ≫ N.evalSentence o m f) ≫
            N.evalSentence o m h ◁ adj.counit) ≫ (ρ_ _).hom := by bicategory
      _ = (λ_ _).inv ≫ leftZigzag adj.unit adj.counit ≫ x ▷ 𝟙 _ ≫ (ρ_ _).hom := by
        rw [← whisker_exchange]; dsimp only [leftZigzag]; bicategory
      _ = _ := by rw [adj.left_triangle]; simp
  rw [e]
  exact (IsParagraphIso.leftUnitor f).2.comp <| (hx.whiskerRight f).comp <|
    (IsParagraphIso.associator h g f).1.comp <|
      (hadj.2.whiskerLeft h).comp (IsParagraphIso.rightUnitor h).1

/-- The conjugate of a value of a paragraph along adjunctions by values of paragraphs is the
value of a paragraph. -/
theorem isParagraphValue_conjugate {f f' : BinarySentence G₁ a b}
    {g g' : BinarySentence G₁ b a}
    {adj : N.evalSentence o m f ⊣ N.evalSentence o m g}
    {adj' : N.evalSentence o m f' ⊣ N.evalSentence o m g'}
    (h : IsParagraphAdjunction N o m t f g adj)
    (h' : IsParagraphAdjunction N o m t f' g' adj')
    {x : N.evalSentence o m f' ⟶ N.evalSentence o m f}
    (hx : IsParagraphValue N o m t f' f x) :
    IsParagraphValue N o m t g g' (conjugateEquiv adj adj' x) := by
  rw [conjugateEquiv_apply']
  exact (IsParagraphIso.rightUnitor g).2.comp <| (h'.1.whiskerLeft g).comp <|
    ((hx.whiskerRight g').whiskerLeft g).comp <|
    (IsParagraphIso.associator g f g').2.comp <| (h.2.whiskerRight g').comp
      (IsParagraphIso.leftUnitor g').1

/-- Right adjoints by values of paragraphs of paragraph-isomorphic sentences are
paragraph-isomorphic. -/
theorem rightAdjoint_paragraphIsomorphic {f f' : BinarySentence G₁ a b}
    {g g' : BinarySentence G₁ b a}
    {adj : N.evalSentence o m f ⊣ N.evalSentence o m g}
    {adj' : N.evalSentence o m f' ⊣ N.evalSentence o m g'}
    (h : IsParagraphAdjunction N o m t f g adj)
    (h' : IsParagraphAdjunction N o m t f' g' adj')
    (e : ParagraphIsomorphic N o m t f f') : ParagraphIsomorphic N o m t g g' := by
  obtain ⟨e, he⟩ := e
  refine ⟨conjugateIsoEquiv adj adj' e.symm, h.isParagraphValue_conjugate h' he.2, ?_⟩
  exact h'.isParagraphValue_conjugate h he.1

end IsParagraphAdjunction

/-- Every sentence has a right adjoint by values of paragraphs if every generating 1-morphism
has one. -/
theorem hasParagraphAdjoint
    (hgen : ∀ {a b : FreeMonoidalCategory G₀} (e : G₁ a b),
      HasParagraphAdjoint N o m t (.word (.gen e))) :
    ∀ {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b),
      HasParagraphAdjoint N o m t f
  | _, _, .word (.gen e) => hgen e
  | _, _, .word (.sym x) => hasParagraphAdjoint_sym x
  | _, _, .word (.symInv x) => hasParagraphAdjoint_symInv x
  | _, _, .comp f g =>
    let ⟨_, _, hf⟩ := hasParagraphAdjoint hgen f
    let ⟨_, _, hg⟩ := hasParagraphAdjoint hgen g
    ⟨_, _, hg.comp hf⟩
  | _, _, .tensor f g =>
    let ⟨_, _, hf⟩ := hasParagraphAdjoint hgen f
    let ⟨_, _, hg⟩ := hasParagraphAdjoint hgen g
    ⟨_, _, hf.tensor hg⟩

end BordismPresentation.Generation
