/-
Bending reduces the 2-cells between sentence values to those into closed sentences.
-/
import Canon.Lemmas.BordismPresentation.Generation.Adjoints
import Canon.Lemmas.BordismPresentation.Generation.Conjugate

/-!
# Bending

Let values of the generators of a symmetric monoidal computad be given.  Suppose that every
generating 1-morphism has an adjoint by values of paragraphs and that every generating object is
dual to itself by sentences whose cusp is paragraph-isomorphic to an identity.  If every 2-cell
from the identity of the unit to the value of a closed sentence is the value of a paragraph, then
so is every 2-cell between values of sentences.

## Main definitions

* `BordismPresentation.Generation.AllParagraphValues`: every 2-cell between sentences with these
  ends is the value of a paragraph.
* `BordismPresentation.Generation.Bendable`: the word may be moved from the source to the target.

## Main results

* `BordismPresentation.Generation.bendable_of_cusp`, `BordismPresentation.Generation.bendable`.
* `BordismPresentation.Generation.allParagraphValues_of_closed`: the reduction.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace BordismPresentation.Generation

variable {N : SymMonBicat.{w, v, u₁}} {G₀ : Type u} {o : G₀ → N.carrier}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g)}

variable (N o m t) in
/-- Every 2-cell between values of sentences from `a` to `b` is the value of a paragraph. -/
def AllParagraphValues (a b : FreeMonoidalCategory G₀) : Prop :=
  ∀ (f g : BinarySentence G₁ a b) (x : N.evalSentence o m f ⟶ N.evalSentence o m g),
    IsParagraphValue N o m t f g x

variable (N o m t) in
/-- If the 2-cells between sentences out of `z` are values of paragraphs, then so are those
between sentences out of `z ⊗ w`. -/
def Bendable (w : FreeMonoidalCategory G₀) : Prop :=
  ∀ z : FreeMonoidalCategory G₀, (∀ b, AllParagraphValues N o m t z b) →
    ∀ b, AllParagraphValues N o m t (z.tensor w) b

namespace ParagraphIsomorphic

variable {a b c d : FreeMonoidalCategory G₀}

/-- An identity on the left factor distributes over a composite. -/
theorem tensorLeft_comp (z : FreeMonoidalCategory G₀) (f : BinarySentence G₁ a b)
    (g : BinarySentence G₁ b c) :
    ParagraphIsomorphic N o m t ((BinarySentence.id z).tensor (g.comp f))
      (((BinarySentence.id z).tensor g).comp ((BinarySentence.id z).tensor f)) :=
  ((comp_id (.id z)).symm.tensor (refl (g.comp f))).trans (tensor_comp _ _ f g)

/-- An identity on the right factor distributes over a composite. -/
theorem tensorRight_comp (f : BinarySentence G₁ a b) (g : BinarySentence G₁ b c)
    (z : FreeMonoidalCategory G₀) :
    ParagraphIsomorphic N o m t ((g.comp f).tensor (BinarySentence.id z))
      ((g.tensor (BinarySentence.id z)).comp (f.tensor (BinarySentence.id z))) :=
  ((refl (g.comp f)).tensor (comp_id (.id z)).symm).trans (tensor_comp f g _ _)

/-- Rewriting a composite inside a longer one. -/
theorem comp_assoc_congr {b' : FreeMonoidalCategory G₀} {f : BinarySentence G₁ b c}
    {g : BinarySentence G₁ c d} {f' : BinarySentence G₁ b b'} {g' : BinarySentence G₁ b' d}
    (h : ParagraphIsomorphic N o m t (g.comp f) (g'.comp f')) (k : BinarySentence G₁ a b) :
    ParagraphIsomorphic N o m t (g.comp (f.comp k)) (g'.comp (f'.comp k)) :=
  (assoc k f g).symm.trans ((h.comp (refl k)).trans (assoc k f' g'))

/-- Contracting a composite inside a longer one. -/
theorem comp_contract {f : BinarySentence G₁ b c}
    {g : BinarySentence G₁ c d} {h : BinarySentence G₁ b d}
    (e : ParagraphIsomorphic N o m t (g.comp f) h) (k : BinarySentence G₁ a b) :
    ParagraphIsomorphic N o m t (g.comp (f.comp k)) (h.comp k) :=
  (assoc k f g).symm.trans (e.comp (refl k))

end ParagraphIsomorphic

open ParagraphIsomorphic in
/-- A retraction transports the property that all 2-cells are values of paragraphs. -/
theorem AllParagraphValues.of_retraction {a a' b : FreeMonoidalCategory G₀}
    (l : BinarySentence G₁ a' a) (l' : BinarySentence G₁ a a')
    (e : ParagraphIsomorphic N o m t (l.comp l') (.id a))
    (h : AllParagraphValues N o m t a' b) : AllParagraphValues N o m t a b := fun f g x =>
  (((ParagraphConjugate.id_whiskerLeft x).symm.trans
      (ParagraphConjugate.whiskerLeft_congr e.symm x)).trans
    (ParagraphConjugate.comp_whiskerLeft l' l x)).isParagraphValue
      ((h (f.comp l) (g.comp l) _).whiskerLeft l')

section Cusp

variable {w w' : FreeMonoidalCategory G₀}

open ParagraphIsomorphic in
/-- The composite by which a circle is bent away and back is paragraph-isomorphic to the identity
when the cusp is. -/
theorem bend_paragraphIsomorphic_id (c : BinarySentence G₁ .unit (w.tensor w'))
    (ev : BinarySentence G₁ (w'.tensor w) .unit)
    (hK : ParagraphIsomorphic N o m t
      (BinarySentence.comp (.word (.symInv (.rightUnitor w)))
        (((BinarySentence.id w).tensor ev).comp
          (BinarySentence.comp (.word (.sym (.assoc w w' w)))
            ((c.tensor (.id w)).comp (.word (.symInv (.leftUnitor w))))))) (.id w))
    (z : FreeMonoidalCategory G₀) :
    ParagraphIsomorphic N o m t
      (BinarySentence.comp (.word (.symInv (.rightUnitor (z.tensor w))))
        (((BinarySentence.id (z.tensor w)).tensor ev).comp
          (BinarySentence.comp (.word (.sym (.assoc (z.tensor w) w' w)))
            ((BinarySentence.comp (.word (.symInv (.assoc z w w')))
              (((BinarySentence.id z).tensor c).comp (.word (.sym (.rightUnitor z))))).tensor
                (.id w)))))
      (.id (z.tensor w)) := by
  -- the right unit at `z ⊗ w`
  have hr : ParagraphIsomorphic N o m t
      (.word (.symInv (.rightUnitor (z.tensor w))) : BinarySentence G₁ _ _)
      (((BinarySentence.id z).tensor (.word (.symInv (.rightUnitor w)))).comp
        (.word (.sym (.assoc z w .unit)))) := by
    obtain ⟨g₁, adj₁, h₁⟩ := hasParagraphAdjoint_sym (N := N) (o := o) (m := m) (t := t)
      (.rightUnitor w)
    obtain ⟨adjw, hwη, hwε⟩ := exists_symbol_adjunction (N := N) (o := o)
      (BinaryWord₁.Symbol.rightUnitor w)
    obtain ⟨adjz, hzη, hzε⟩ := exists_symbol_adjunction (N := N) (o := o)
      (BinaryWord₁.Symbol.id z)
    obtain ⟨adjzw, hrη, hrε⟩ := exists_symbol_adjunction (N := N) (o := o)
      (BinaryWord₁.Symbol.rightUnitor (z.tensor w))
    obtain ⟨adja, haη, haε⟩ := exists_symbol_adjunction (N := N) (o := o)
      (BinaryWord₁.Symbol.assoc z w .unit)
    have pw : IsParagraphAdjunction N o m t (.word (.sym (.rightUnitor w)))
        (.word (.symInv (.rightUnitor w))) adjw :=
      ⟨hwη ▸ IsParagraphValue.sym (.unit _), hwε ▸ IsParagraphValue.sym (.counit _)⟩
    have pz : IsParagraphAdjunction N o m t (.id z)
        (.word (.symInv (.id z))) adjz :=
      ⟨hzη ▸ IsParagraphValue.sym (.unit _), hzε ▸ IsParagraphValue.sym (.counit _)⟩
    have pr : IsParagraphAdjunction N o m t (.word (.sym (.rightUnitor (z.tensor w))))
        (.word (.symInv (.rightUnitor (z.tensor w)))) adjzw :=
      ⟨hrη ▸ IsParagraphValue.sym (.unit _), hrε ▸ IsParagraphValue.sym (.counit _)⟩
    have pa : IsParagraphAdjunction N o m t (.word (.sym (.assoc z w .unit)))
        (.word (.symInv (.assoc z w .unit))) adja :=
      ⟨haη ▸ IsParagraphValue.sym (.unit _), haε ▸ IsParagraphValue.sym (.counit _)⟩
    have hz : ParagraphIsomorphic N o m t
        (.word (.symInv (.id z)) : BinarySentence G₁ z z) (.id z) :=
      (id_comp _).symm.trans (.ofSymbol (.counit (.id z)))
    have key := (pz.tensor pw).rightAdjoint_paragraphIsomorphic (pr.comp pa)
      (.ofSymbol (.rightUnitor₂ z w))
    refine ((comp_id _).symm.trans (((refl _).comp
      (ParagraphIsomorphic.ofSymbol (.unit (.assoc z w .unit)))).trans
      (comp_contract (refl _) _))).trans (key.symm.trans (hz.tensor (refl _)) |>.comp (refl _))
  -- the assembly
  set aInv : BinarySentence G₁ _ _ := .word (.symInv (.assoc z w w'))
  set C := (BinarySentence.id z).tensor c
  set R : BinarySentence G₁ z (z.tensor .unit) := .word (.sym (.rightUnitor z))
  have hB : ParagraphIsomorphic N o m t ((aInv.comp (C.comp R)).tensor (.id w))
      ((aInv.tensor (.id w)).comp ((C.tensor (.id w)).comp (R.tensor (.id w)))) :=
    (tensorRight_comp _ _ w).trans ((refl _).comp (tensorRight_comp _ _ w))
  have hev : ParagraphIsomorphic N o m t
      (BinarySentence.comp (.word (.sym (.assoc z w .unit)))
        ((BinarySentence.id (z.tensor w)).tensor ev))
      (((BinarySentence.id z).tensor ((BinarySentence.id w).tensor ev)).comp
        (.word (.sym (.assoc z w (w'.tensor w))))) :=
    ((refl _).comp ((tensor_id z w).symm.tensor (refl ev))).trans
      (ParagraphIsomorphic.ofSymbol (.assocNat (.id z) (.id w) ev)).symm
  have hpent : ParagraphIsomorphic N o m t
      (BinarySentence.comp (.word (.sym (.assoc z w (w'.tensor w))))
        (.word (.sym (.assoc (z.tensor w) w' w))))
      (((BinarySentence.id z).tensor (.word (.sym (.assoc w w' w)))).comp
        (BinarySentence.comp (.word (.sym (.assoc z (w.tensor w') w)))
          ((BinarySentence.word (.sym (.assoc z w w'))).tensor (.id w)))) :=
    (ParagraphIsomorphic.ofSymbol (.pentagonator z w w' w)).symm.trans (assoc _ _ _)
  have hcancel : ParagraphIsomorphic N o m t
      (((BinarySentence.word (.sym (.assoc z w w'))).tensor (.id w)).comp
        (aInv.tensor (.id w))) (.id _) :=
    (tensorRight_comp _ _ w).symm.trans
      (((ParagraphIsomorphic.ofSymbol (.counit (.assoc z w w'))).tensor (refl _)).trans
        (tensor_id _ _))
  have hc : ParagraphIsomorphic N o m t
      (BinarySentence.comp (.word (.sym (.assoc z (w.tensor w') w))) (C.tensor (.id w)))
      (((BinarySentence.id z).tensor (c.tensor (.id w))).comp
        (.word (.sym (.assoc z .unit w)))) :=
    (ParagraphIsomorphic.ofSymbol (.assocNat (.id z) c (.id w))).symm
  have hmid : ParagraphIsomorphic N o m t
      (BinarySentence.comp (.word (.sym (.assoc z .unit w))) (R.tensor (.id w)))
      ((BinarySentence.id z).tensor (.word (.symInv (.leftUnitor w)))) := by
    have hl : ParagraphIsomorphic N o m t (.id (z.tensor (FreeMonoidalCategory.unit.tensor w)))
        (((BinarySentence.id z).tensor (.word (.symInv (.leftUnitor w)))).comp
          ((BinarySentence.id z).tensor (.word (.sym (.leftUnitor w))))) :=
      ((tensor_id _ _).symm.trans ((refl _).tensor
        (ParagraphIsomorphic.ofSymbol (.unit (.leftUnitor w))))).trans (tensorLeft_comp z _ _)
    refine (id_comp _).symm.trans ((hl.comp (refl _)).trans ((assoc _ _ _).trans
      (((refl _).comp ?_).trans (comp_id _))))
    exact (assoc _ _ _).symm.trans (ParagraphIsomorphic.ofSymbol (.middleUnitor z w))
  refine ((hr.comp ((refl _).comp ((refl _).comp hB))).trans (assoc _ _ _)).trans ?_
  refine ((refl _).comp (comp_assoc_congr hev _)).trans ?_
  refine ((refl _).comp ((refl _).comp ((comp_assoc_congr hpent _).trans
    ((refl _).comp (assoc _ _ _))))).trans ?_
  refine ((refl _).comp ((refl _).comp ((refl _).comp ((refl _).comp
    ((comp_contract hcancel _).trans (id_comp _)))))).trans ?_
  refine ((refl _).comp ((refl _).comp ((refl _).comp
    ((comp_assoc_congr hc _).trans ((refl _).comp hmid))))).trans ?_
  refine ((refl _).comp ((refl _).comp ((refl _).comp
    (tensorLeft_comp z _ _).symm))).trans ?_
  refine ((refl _).comp ((refl _).comp (tensorLeft_comp z _ _).symm)).trans ?_
  refine ((refl _).comp (tensorLeft_comp z _ _).symm).trans ?_
  exact (tensorLeft_comp z _ _).symm.trans (((refl _).tensor hK).trans (tensor_id z w))

open ParagraphConjugate in
/-- A word with a dual word and a cusp paragraph-isomorphic to the identity may be bent away. -/
theorem bendable_of_cusp (c : BinarySentence G₁ .unit (w.tensor w'))
    (ev : BinarySentence G₁ (w'.tensor w) .unit)
    (hK : ParagraphIsomorphic N o m t
      (BinarySentence.comp (.word (.symInv (.rightUnitor w)))
        (((BinarySentence.id w).tensor ev).comp
          (BinarySentence.comp (.word (.sym (.assoc w w' w)))
            ((c.tensor (.id w)).comp (.word (.symInv (.leftUnitor w))))))) (.id w)) :
    Bendable N o m t w := by
  intro z hz b f g x
  set B : BinarySentence G₁ z ((z.tensor w).tensor w') :=
    BinarySentence.comp (.word (.symInv (.assoc z w w')))
      (((BinarySentence.id z).tensor c).comp (.word (.sym (.rightUnitor z))))
  set a' : BinarySentence G₁ _ _ := .word (.sym (.assoc b w' w))
  set p := (BinarySentence.id b).tensor ev
  set r' : BinarySentence G₁ _ b := .word (.symInv (.rightUnitor b))
  -- the bent cell is a paragraph value
  set y := tensorMap₂ N.monoidal.tensor x
    (𝟙 (N.evalSentence o m (.id w' : BinarySentence G₁ w' w')))
  have hX : IsParagraphValue N o m t ((f.tensor (.id w')).comp B) ((g.tensor (.id w')).comp B)
      (N.evalSentence o m B ◁ y) := hz _ _ _ _
  have hZ := (((hX.tensor (IsParagraphValue.id (.id w))).whiskerRight a').whiskerRight
    p).whiskerRight r'
  refine ParagraphConjugate.isParagraphValue ?_ hZ
  -- tensoring with the identity
  have h₁ := ((ParagraphConjugate.refl (t := t) (f := (f.tensor (.id w')).comp B)
    (g := (g.tensor (.id w')).comp B) (N.evalSentence o m B ◁ y)).tensor
    (((ParagraphConjugate.id_whiskerLeft (t := t) (f := .id w) (g := .id w)
      (𝟙 (N.evalSentence o m (.id w : BinarySentence G₁ w w)))).symm))).trans
        (tensor_whiskerLeft (f := f.tensor (.id w')) (g := g.tensor (.id w')) B (.id w) y _)
  -- the associator
  have hid : ParagraphConjugate N o m t (f := (BinarySentence.id w').tensor (.id w))
      (g := (BinarySentence.id w').tensor (.id w)) (f' := .id (w'.tensor w))
      (g' := .id (w'.tensor w))
      (tensorMap₂ N.monoidal.tensor
        (𝟙 (N.evalSentence o m (.id w' : BinarySentence G₁ w' w')))
        (𝟙 (N.evalSentence o m (.id w : BinarySentence G₁ w w))))
      (𝟙 (N.evalSentence o m (.id (w'.tensor w) : BinarySentence G₁ _ _))) := by
    have e : tensorMap₂ N.monoidal.tensor
        (𝟙 (N.evalSentence o m (.id w' : BinarySentence G₁ w' w')))
        (𝟙 (N.evalSentence o m (.id w : BinarySentence G₁ w w))) =
          𝟙 (N.evalSentence o m ((BinarySentence.id w').tensor (.id w) :
            BinarySentence G₁ _ _)) :=
      N.monoidal.tensor.map₂_id _
    rw [e]
    exact ParagraphConjugate.id (ParagraphIsomorphic.tensor_id w' w)
  have h₂ := (assocNat x (𝟙 (N.evalSentence o m (.id w' : BinarySentence G₁ w' w')))
    (𝟙 (N.evalSentence o m (.id w : BinarySentence G₁ w w)))).trans
      (((ParagraphConjugate.refl (t := t) x).tensor hid).whiskerLeft
        (.word (.sym (.assoc (z.tensor w) w' w))))
  -- the evaluation slides
  have hev₁ : ParagraphConjugate N o m t (f := ev.comp (.id _)) (g := ev.comp (.id _))
      (f' := ev) (g' := ev)
      (𝟙 (N.evalSentence o m (.id (w'.tensor w) : BinarySentence G₁ _ _)) ▷ N.evalSentence o m ev)
      (𝟙 (N.evalSentence o m ev)) := by
    have e : 𝟙 (N.evalSentence o m (.id (w'.tensor w) : BinarySentence G₁ _ _)) ▷
        N.evalSentence o m ev = 𝟙 (N.evalSentence o m (ev.comp (.id _))) :=
      id_whiskerRight _ _
    rw [e]
    exact ParagraphConjugate.id (ParagraphIsomorphic.comp_id ev)
  have hev₂ : ParagraphConjugate N o m t (f := BinarySentence.comp (.id .unit) ev)
      (g := BinarySentence.comp (.id .unit) ev) (f' := ev) (g' := ev)
      (N.evalSentence o m ev ◁ 𝟙 (N.evalSentence o m (.id .unit : BinarySentence G₁ _ _)))
      (𝟙 (N.evalSentence o m ev)) := by
    have e : N.evalSentence o m ev ◁ 𝟙 (N.evalSentence o m (.id .unit : BinarySentence G₁ _ _)) =
        𝟙 (N.evalSentence o m (BinarySentence.comp (.id .unit) ev)) :=
      whiskerLeft_id _ _
    rw [e]
    exact ParagraphConjugate.id (ParagraphIsomorphic.id_comp ev)
  have h₃ := ((tensor_whiskerRight x
    (𝟙 (N.evalSentence o m (.id (w'.tensor w) : BinarySentence G₁ _ _)))
      (.id b) ev).symm.trans ((ParagraphConjugate.whiskerRight_id x).tensor hev₁)).trans
    (((ParagraphConjugate.id_whiskerLeft (t := t) x).tensor hev₂).symm.trans
      (tensor_whiskerLeft (.id (z.tensor w)) ev x _))
  -- the right unit slides
  set u := tensorMap₂ N.monoidal.tensor x
    (𝟙 (N.evalSentence o m (.id .unit : BinarySentence G₁ _ _)))
  have h₄ : ParagraphConjugate N o m t (f := r'.comp (f.tensor (.id .unit)))
      (g := r'.comp (g.tensor (.id .unit)))
      (f' := f.comp (.word (.symInv (.rightUnitor (z.tensor w)))))
      (g' := g.comp (.word (.symInv (.rightUnitor (z.tensor w)))))
      (u ▷ N.evalSentence o m r')
      (N.evalSentence o m
        (.word (.symInv (.rightUnitor (z.tensor w))) : BinarySentence G₁ _ _) ◁ x) :=
    (((ParagraphConjugate.id_whiskerLeft (f := f.tensor (.id .unit))
        (g := g.tensor (.id .unit)) u).symm.trans
      ((ParagraphConjugate.whiskerLeft_congr (f := f.tensor (.id .unit))
        (g := g.tensor (.id .unit))
        (ParagraphIsomorphic.ofSymbol (.counit (.rightUnitor (z.tensor w)))).symm u).trans
          (ParagraphConjugate.comp_whiskerLeft (f := f.tensor (.id .unit))
            (g := g.tensor (.id .unit)) _ _ u))).whiskerRight r').trans <|
    (ParagraphConjugate.whisker_assoc _ _ r').trans <|
    (((unitNat x).symm.whiskerRight r').trans
      ((ParagraphConjugate.whiskerRight_comp x _ r').trans
        ((ParagraphConjugate.whiskerRight_congr x
          (ParagraphIsomorphic.ofSymbol (.unit (.rightUnitor b))).symm).trans
            (ParagraphConjugate.whiskerRight_id x)))).whiskerLeft _
  -- slide through
  have s₂ := ((h₁.whiskerRight a').trans (whisker_assoc _ _ a')).trans
    ((h₂.whiskerLeft _).trans (ParagraphConjugate.comp_whiskerLeft _ _ _).symm)
  have s₃ := ((s₂.whiskerRight p).trans (whisker_assoc _ _ p)).trans
    ((h₃.whiskerLeft _).trans (ParagraphConjugate.comp_whiskerLeft _ _ _).symm)
  have s₄ := ((s₃.whiskerRight r').trans (whisker_assoc _ _ r')).trans
    ((h₄.whiskerLeft _).trans (ParagraphConjugate.comp_whiskerLeft _ _ _).symm)
  exact (s₄.trans ((ParagraphConjugate.whiskerLeft_congr
    (bend_paragraphIsomorphic_id c ev hK z) x).trans
      (ParagraphConjugate.id_whiskerLeft x))).symm

end Cusp

/-- Every word may be bent away if every generating object may. -/
theorem bendable (h : ∀ x : G₀, Bendable N o m t (.of x)) :
    ∀ w : FreeMonoidalCategory G₀, Bendable N o m t w
  | .of x => h x
  | .unit => fun z hz b =>
    (hz b).of_retraction (.word (.sym (.rightUnitor z))) (.word (.symInv (.rightUnitor z)))
      (.ofSymbol (.counit (.rightUnitor z)))
  | .tensor v₁ v₂ => fun z hz b =>
    (bendable h v₂ _ (bendable h v₁ z hz) b).of_retraction (.word (.sym (.assoc z v₁ v₂)))
      (.word (.symInv (.assoc z v₁ v₂))) (.ofSymbol (.counit (.assoc z v₁ v₂)))

/-- The reduction to closed sentences: if generators have adjoints, objects may be bent away and
every 2-cell from the identity of the unit into a closed sentence is the value of a paragraph,
then every 2-cell between values of sentences is. -/
theorem allParagraphValues_of_closed
    (hgen : ∀ {a b : FreeMonoidalCategory G₀} (e : G₁ a b),
      HasParagraphAdjoint N o m t (.word (.gen e)))
    (hbend : ∀ x : G₀, Bendable N o m t (.of x))
    (hclosed : ∀ (k : BinarySentence G₁ .unit .unit)
      (x : N.evalSentence o m (.id .unit : BinarySentence G₁ _ _) ⟶ N.evalSentence o m k),
      IsParagraphValue N o m t (.id .unit) k x)
    (a b : FreeMonoidalCategory G₀) : AllParagraphValues N o m t a b := by
  have h₀ : ∀ b, AllParagraphValues N o m t (.unit : FreeMonoidalCategory G₀) b := fun b f g x => by
    obtain ⟨g', adj, hadj⟩ := hasParagraphAdjoint hgen f
    exact hadj.isParagraphValue_of_mate (hclosed _ _)
  exact (bendable hbend a .unit h₀ b).of_retraction (.word (.sym (.leftUnitor a)))
    (.word (.symInv (.leftUnitor a))) (.ofSymbol (.counit (.leftUnitor a)))

end BordismPresentation.Generation
