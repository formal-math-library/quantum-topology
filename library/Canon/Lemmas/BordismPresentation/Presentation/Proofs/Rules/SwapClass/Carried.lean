/-
Isomorphisms which are values of one paragraph in two models and carry labelled points in one.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Data
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.Marked
import Canon.Lemmas.Bicategory.ParagraphCalculus

/-!
# Values in two models, with labelled points

An invertible 2-cell between values of sentences in a model `φ` is carried by a model `φ₀` in the
bordism bicategory, for given labels, when some paragraph and one back have it and its inverse as
values in `φ` and have in `φ₀` the classes of the mapping cylinders of a diffeomorphism matching the
labelled points and of its inverse.

A label may be absent from a bordism, so labels are maps to options.  This is closed under
composition, gluing and disjoint union, and holds of the structure symbols over manifolds without
points.

## Main definitions

* `IsCarried`: an invertible 2-cell is carried.
* `labelComp`, `labelTensor`: the labels of composites and tensor products.

## Main results

* `IsCarried.glue`, `IsCarried.sum`: the operations.
* `exists_rightUnitorInvNat_map`: the inverse right unitor puts a bordism into the first summand.
* `IsCarried.associator`, `leftUnitor`, `rightUnitor`, `tensorator`, `leftUnitNat`,
  `rightUnitNat`: the symbols which move labelled points.
-/

universe w v u₁ u x

open CategoryTheory Bicategory BordismB
open BordismB.BordismBicat (monoidalCells)
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace BordismPresentation.SwapClass

open Generation ParagraphCalculus
open TwoBordism (Class)

/-- An invertible 2-cell whose class is that of a mapping cylinder has the class of the inverse
diffeomorphism as its inverse. -/
theorem inv_eq_ofDiffeo {X Y : (BordismBicat 1).carrier} {f g : X ⟶ Y} (e : f ≅ g)
    {q : CollarDiffeo (M := X.as) (N := Y.as) f g} (h : e.hom = Class.ofDiffeo q) :
    e.inv = Class.ofDiffeo q.symm :=
  Iso.inv_ext ((congrArg (Class.vcomp · (Class.ofDiffeo q.symm)) h).trans
    (Class.vcomp_ofDiffeo_symm q))

open Oriented.CobBicat in
/-- The naturality cell of the inverse right unitor at a bordism between manifolds without points
puts it into the first summand. -/
theorem exists_rightUnitorInvNat_map {X Y : Oriented.CobBicat 1} [IsEmpty X.as.carrier]
    [IsEmpty Y.as.carrier] (f : X ⟶ Y) :
    ∃ Θ : BordismB.carrier (f ≫ companion (Tight.sumEmpty Y).symm) →
        BordismB.carrier (companion (Tight.sumEmpty X).symm ≫ homSum f (𝟙 (emptyObj 1))),
      Class.IsMappingCylinder (M := X.as)
        (squareCell (φ := (Tight.sumEmpty X).symm) (ψ := (Tight.sumEmpty Y).symm)
          (homSumEmpty f).symm (isCellMap_symm (isOver_homSumEmpty f))).hom Θ ∧
      ∀ w : BordismB.carrier f, Θ (glueL f (companion (Tight.sumEmpty Y).symm) w) =
        glueR (companion (Tight.sumEmpty X).symm) (homSum f (𝟙 (emptyObj 1))) (Sum.inl w) := by
  obtain ⟨Θ, hΘ, -, h⟩ := exists_lineMap_squareCell (φ := (Tight.sumEmpty X).symm)
    (ψ := (Tight.sumEmpty Y).symm) (homSumEmpty f).symm (isCellMap_symm (isOver_homSumEmpty f))
    (fun _ x => isEmptyElim x) (fun _ x => isEmptyElim x)
  refine ⟨Θ, hΘ, fun w => h w (fun ⟨q, _⟩ => isEmptyElim q.2) fun ⟨q, _⟩ => ?_⟩
  exact Sum.elim (fun x : X.as.carrier => isEmptyElim x)
    (fun x => isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) x) q.2

variable {P : SymmetricMonoidalPresentation.{u}} {N : SymMonBicat.{w, v, u₁}}
  {φ₀ : P.Model (BordismBicat 1)} {φ : P.Model N} {A : Type x}
  {a b c d a' b' c' : FreeMonoidalCategory P.gen₀}

/-- The labelled points of a composite. -/
def labelComp {f : BinarySentence P.gen₁ a b} {g : BinarySentence P.gen₁ b c}
    (i : A → Option (valueBordism φ₀.obj φ₀.hom f).carrier)
    (j : A → Option (valueBordism φ₀.obj φ₀.hom g).carrier) :
    A → Option (valueBordism φ₀.obj φ₀.hom (g.comp f)).carrier := fun x =>
  ((i x).map (glueL (valueBordism φ₀.obj φ₀.hom f) (valueBordism φ₀.obj φ₀.hom g))).or
    ((j x).map (glueR (valueBordism φ₀.obj φ₀.hom f) (valueBordism φ₀.obj φ₀.hom g)))

/-- The labelled points of a tensor product. -/
def labelTensor {f : BinarySentence P.gen₁ a b} {g : BinarySentence P.gen₁ a' b'}
    (i : A → Option (valueBordism φ₀.obj φ₀.hom f).carrier)
    (j : A → Option (valueBordism φ₀.obj φ₀.hom g).carrier) :
    A → Option (valueBordism φ₀.obj φ₀.hom (f.tensor g)).carrier := fun x =>
  ((i x).map fun w => (Sum.inl w : (valueBordism φ₀.obj φ₀.hom f).carrier ⊕
      (valueBordism φ₀.obj φ₀.hom g).carrier)).or
    ((j x).map fun w => (Sum.inr w : (valueBordism φ₀.obj φ₀.hom f).carrier ⊕
      (valueBordism φ₀.obj φ₀.hom g).carrier))

variable (φ₀) in
/-- The invertible 2-cell `e` is carried: paragraphs give it and its inverse in `φ`, and in `φ₀`
the classes of a diffeomorphism matching the labels and of its inverse. -/
def IsCarried (f g : BinarySentence P.gen₁ a b) (e : φ.sentence f ≅ φ.sentence g)
    (i : A → Option (valueBordism φ₀.obj φ₀.hom f).carrier)
    (j : A → Option (valueBordism φ₀.obj φ₀.hom g).carrier) : Prop :=
  ∃ (p : Paragraph P.gen₂ f g) (p' : Paragraph P.gen₂ g f)
    (q : CollarDiffeo (valueBordism φ₀.obj φ₀.hom f) (valueBordism φ₀.obj φ₀.hom g)),
    φ.paragraph p = e.hom ∧ φ.paragraph p' = e.inv ∧ φ₀.paragraph p = Class.ofDiffeo q ∧
      φ₀.paragraph p' = Class.ofDiffeo q.symm ∧ ∀ x, (i x).map q = j x

namespace IsCarried

variable {f g h : BinarySentence P.gen₁ a b} {e : φ.sentence f ≅ φ.sentence g}
  {i : A → Option (valueBordism φ₀.obj φ₀.hom f).carrier}
  {j : A → Option (valueBordism φ₀.obj φ₀.hom g).carrier}

/-- An identity is carried. -/
theorem refl (f : BinarySentence P.gen₁ a b)
    (i : A → Option (valueBordism φ₀.obj φ₀.hom f).carrier) :
    IsCarried (φ := φ) φ₀ f f (Iso.refl _) i i :=
  ⟨.idCell f, .idCell f, CollarDiffeo.refl _, rfl, rfl, (Class.ofDiffeo_refl _).symm,
    (Class.ofDiffeo_refl _).symm, fun x => by cases i x <;> rfl⟩

/-- The inverse of a carried cell is carried. -/
theorem symm (he : IsCarried φ₀ f g e i j) : IsCarried φ₀ g f e.symm j i := by
  obtain ⟨p, p', q, h₁, h₂, h₃, h₄, h₅⟩ := he
  refine ⟨p', p, q.symm, h₂, h₁, h₄, h₃, fun x => ?_⟩
  rw [← h₅ x]
  cases i x with
  | none => rfl
  | some w => exact congrArg some (q.symm_apply_apply w)

/-- A composite of carried cells is carried. -/
theorem trans {e' : φ.sentence g ≅ φ.sentence h}
    {k : A → Option (valueBordism φ₀.obj φ₀.hom h).carrier} (he : IsCarried φ₀ f g e i j)
    (he' : IsCarried φ₀ g h e' j k) : IsCarried φ₀ f h (e ≪≫ e') i k := by
  obtain ⟨p, p', q, h₁, h₂, h₃, h₄, h₅⟩ := he
  obtain ⟨r, r', s, k₁, k₂, k₃, k₄, k₅⟩ := he'
  refine ⟨r.append p, p'.append r', q.trans s, ?_, ?_, ?_, ?_, fun x => ?_⟩
  · exact (N.evalParagraph_append φ.obj φ.hom φ.hom₂ r p).trans (congrArg₂ (· ≫ ·) h₁ k₁)
  · exact (N.evalParagraph_append φ.obj φ.hom φ.hom₂ p' r').trans (congrArg₂ (· ≫ ·) k₂ h₂)
  · exact ((BordismBicat 1).evalParagraph_append φ₀.obj φ₀.hom φ₀.hom₂ r p).trans
      ((congrArg₂ Class.vcomp h₃ k₃).trans (Class.vcomp_ofDiffeo q s))
  · exact ((BordismBicat 1).evalParagraph_append φ₀.obj φ₀.hom φ₀.hom₂ p' r').trans
      ((congrArg₂ Class.vcomp k₄ h₄).trans (Class.vcomp_ofDiffeo s.symm q.symm))
  · rw [← k₅ x, ← h₅ x]
    cases i x <;> rfl

/-- Equal cells and equal labels may be exchanged. -/
theorem congr {e' : φ.sentence f ≅ φ.sentence g}
    {i' : A → Option (valueBordism φ₀.obj φ₀.hom f).carrier}
    {j' : A → Option (valueBordism φ₀.obj φ₀.hom g).carrier} (he : IsCarried φ₀ f g e i j)
    (h : e'.hom = e.hom) (hi : ∀ x, i' x = i x) (hj : ∀ x, j' x = j x) :
    IsCarried φ₀ f g e' i' j' := by
  rwa [Iso.ext h, funext hi, funext hj]

/-- The value of a symbol which is the mapping cylinder of a map matching the labels is carried. -/
theorem of_symbol (s : BinaryWord₂.Symbol P.gen₁ f g)
    {Θ : (valueBordism φ₀.obj φ₀.hom f).carrier → (valueBordism φ₀.obj φ₀.hom g).carrier}
    (hΘ : Class.IsMappingCylinder (S := valueBordism φ₀.obj φ₀.hom f)
      (T := valueBordism φ₀.obj φ₀.hom g) ((BordismBicat 1).evalSymbol₂ φ₀.obj φ₀.hom s).hom Θ)
    (hl : ∀ x, (i x).map Θ = j x) :
    IsCarried φ₀ f g (N.evalSymbol₂ φ.obj φ.hom s) i j := by
  obtain ⟨q, hq, hz⟩ := exists_collarDiffeo_of_isMappingCylinder hΘ
  refine ⟨.ofSym s, .ofSymInv s, q, rfl, rfl, hq, inv_eq_ofDiffeo _ hq, fun x => ?_⟩
  rw [← hl x]
  cases i x with
  | none => rfl
  | some w => exact congrArg some (hz w)

/-- The value of a symbol whose inverse is the mapping cylinder of a map matching the labels is
carried backwards. -/
theorem of_symbol_inv (s : BinaryWord₂.Symbol P.gen₁ g f)
    {Θ : (valueBordism φ₀.obj φ₀.hom f).carrier → (valueBordism φ₀.obj φ₀.hom g).carrier}
    (hΘ : Class.IsMappingCylinder (S := valueBordism φ₀.obj φ₀.hom f)
      (T := valueBordism φ₀.obj φ₀.hom g) ((BordismBicat 1).evalSymbol₂ φ₀.obj φ₀.hom s).inv Θ)
    (hl : ∀ x, (i x).map Θ = j x) :
    IsCarried φ₀ f g (N.evalSymbol₂ φ.obj φ.hom s).symm i j := by
  obtain ⟨q, hq, hz⟩ := exists_collarDiffeo_of_isMappingCylinder hΘ
  refine ⟨.ofSymInv s, .ofSym s, q, rfl, rfl, hq,
    inv_eq_ofDiffeo ((BordismBicat 1).evalSymbol₂ φ₀.obj φ₀.hom s).symm hq, fun x => ?_⟩
  rw [← hl x]
  cases i x with
  | none => rfl
  | some w => exact congrArg some (hz w)

/-- Carried cells glue. -/
theorem glue {f' g' : BinarySentence P.gen₁ b c} {e' : φ.sentence f' ≅ φ.sentence g'}
    {i' : A → Option (valueBordism φ₀.obj φ₀.hom f').carrier}
    {j' : A → Option (valueBordism φ₀.obj φ₀.hom g').carrier}
    (he : IsCarried φ₀ f g e i j) (he' : IsCarried φ₀ f' g' e' i' j') :
    IsCarried φ₀ (f'.comp f) (g'.comp g)
      (whiskerRightIso e (φ.sentence f') ≪≫ whiskerLeftIso (φ.sentence g) e')
      (labelComp i i') (labelComp j j') := by
  obtain ⟨p, p', q, h₁, h₂, h₃, h₄, h₅⟩ := he
  obtain ⟨r, r', s, k₁, k₂, k₃, k₄, k₅⟩ := he'
  refine ⟨seq (Paragraph.whiskerLeft f' p) (Paragraph.whiskerRight r g),
    seq (Paragraph.whiskerLeft g' p') (Paragraph.whiskerRight r' f), glueDiffeo q s,
    ?_, ?_, ?_, ?_, fun x => ?_⟩
  · exact (evalParagraph_seq _ _ _ _ _ _ _ _).trans (congrArg₂ (· ≫ ·)
      ((evalParagraph_whiskerLeft _ _ _ _ _ _ p f').trans (congrArg (· ▷ φ.sentence f') h₁))
      ((evalParagraph_whiskerRight _ _ _ _ _ _ g r).trans (congrArg (φ.sentence g ◁ ·) k₁)))
  · refine ((evalParagraph_seq _ _ _ _ _ _ _ _).trans (congrArg₂ (· ≫ ·)
      ((evalParagraph_whiskerLeft _ _ _ _ _ _ p' g').trans (congrArg (· ▷ φ.sentence g') h₂))
      ((evalParagraph_whiskerRight _ _ _ _ _ _ f r').trans
        (congrArg (φ.sentence f ◁ ·) k₂)))).trans ?_
    exact (whisker_exchange _ _).symm
  · exact (evalParagraph_seq _ _ _ _ _ _ _ _).trans ((congrArg₂ (· ≫ ·)
      ((evalParagraph_whiskerLeft _ _ _ _ _ _ p f').trans (congrArg (· ▷ _) h₃))
      ((evalParagraph_whiskerRight _ _ _ _ _ _ g r).trans (congrArg (_ ◁ ·) k₃))).trans
        ((Oriented.CobBicat.whiskerRight_comp_whiskerLeft_eq _ _).trans
          (Class.hglue_ofDiffeo q s)))
  · refine Eq.trans ?_ (congrArg Class.ofDiffeo (glueDiffeo_symm q s).symm)
    exact (evalParagraph_seq _ _ _ _ _ _ _ _).trans ((congrArg₂ (· ≫ ·)
      ((evalParagraph_whiskerLeft _ _ _ _ _ _ p' g').trans (congrArg (· ▷ _) h₄))
      ((evalParagraph_whiskerRight _ _ _ _ _ _ f r').trans (congrArg (_ ◁ ·) k₄))).trans
        ((Oriented.CobBicat.whiskerRight_comp_whiskerLeft_eq _ _).trans
          (Class.hglue_ofDiffeo q.symm s.symm)))
  · simp only [labelComp, ← h₅ x, ← k₅ x]
    rcases i x with _ | w <;> rcases i' x with _ | w'
    all_goals first
      | rfl
      | exact congrArg some (glueDiffeo_glueL q s _)
      | exact congrArg some (glueDiffeo_glueR q s _)

/-- A carried cell after a sentence is carried. -/
theorem whiskerLeft (h : BinarySentence P.gen₁ c a)
    (k : A → Option (valueBordism φ₀.obj φ₀.hom h).carrier) (he : IsCarried φ₀ f g e i j) :
    IsCarried φ₀ (f.comp h) (g.comp h) (whiskerLeftIso (φ.sentence h) e) (labelComp k i)
      (labelComp k j) :=
  ((refl h k).glue he).congr
    ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (id_whiskerRight _ _).symm))
    (fun _ => rfl) fun _ => rfl

/-- A carried cell before a sentence is carried. -/
theorem whiskerRight (he : IsCarried φ₀ f g e i j) (h : BinarySentence P.gen₁ b c)
    (k : A → Option (valueBordism φ₀.obj φ₀.hom h).carrier) :
    IsCarried φ₀ (h.comp f) (h.comp g) (whiskerRightIso e (φ.sentence h)) (labelComp i k)
      (labelComp j k) :=
  (he.glue (refl h k)).congr
    ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (whiskerLeft_id _ _).symm))
    (fun _ => rfl) fun _ => rfl

/-- Carried cells add up. -/
theorem sum {f' g' : BinarySentence P.gen₁ a' b'} {e' : φ.sentence f' ≅ φ.sentence g'}
    {i' : A → Option (valueBordism φ₀.obj φ₀.hom f').carrier}
    {j' : A → Option (valueBordism φ₀.obj φ₀.hom g').carrier}
    (he : IsCarried φ₀ f g e i j) (he' : IsCarried φ₀ f' g' e' i' j') :
    IsCarried φ₀ (f.tensor f') (g.tensor g') (N.monoidal.tensorHomIso e e')
      (labelTensor i i') (labelTensor j j') := by
  obtain ⟨p, p', q, h₁, h₂, h₃, h₄, h₅⟩ := he
  obtain ⟨r, r', s, k₁, k₂, k₃, k₄, k₅⟩ := he'
  have hs : (q.sum s).symm = q.symm.sum s.symm :=
    CollarDiffeo.ext fun x => by rcases x with x | x <;> rfl
  refine ⟨p.tensor r, p'.tensor r', q.sum s, ?_, ?_, ?_, ?_, fun x => ?_⟩
  · exact (evalParagraph_tensor _ _ _ _ _ _ p r).trans
      (congrArg₂ (tensorMap₂ N.monoidal.tensor) h₁ k₁)
  · exact (evalParagraph_tensor _ _ _ _ _ _ p' r').trans
      (congrArg₂ (tensorMap₂ N.monoidal.tensor) h₂ k₂)
  · exact (evalParagraph_tensor _ _ _ _ _ _ p r).trans
      ((congrArg₂ (tensorMap₂ (BordismBicat 1).monoidal.tensor) h₃ k₃).trans
        (Class.sum_ofDiffeo q s))
  · refine Eq.trans ?_ (congrArg Class.ofDiffeo hs.symm)
    exact (evalParagraph_tensor _ _ _ _ _ _ p' r').trans
      ((congrArg₂ (tensorMap₂ (BordismBicat 1).monoidal.tensor) h₄ k₄).trans
        (Class.sum_ofDiffeo q.symm s.symm))
  · simp only [labelTensor, ← h₅ x, ← k₅ x]
    cases i x <;> cases i' x <;> rfl

/-- The associator is carried. -/
theorem associator (f : BinarySentence P.gen₁ a b) (g : BinarySentence P.gen₁ b c)
    (h : BinarySentence P.gen₁ c d) (i : A → Option (valueBordism φ₀.obj φ₀.hom f).carrier)
    (j : A → Option (valueBordism φ₀.obj φ₀.hom g).carrier)
    (k : A → Option (valueBordism φ₀.obj φ₀.hom h).carrier) :
    IsCarried φ₀ (h.comp (g.comp f)) ((h.comp g).comp f)
      (α_ (φ.sentence f) (φ.sentence g) (φ.sentence h)) (labelComp (labelComp i j) k)
      (labelComp i (labelComp j k)) := by
  obtain ⟨Θ, hΘ, hl, hm, hr⟩ := (monoidalCells 1).associator
    (φ₀.sentence f) (φ₀.sentence g) (φ₀.sentence h)
  refine (of_symbol_inv (φ := φ) (.assocComp h g f) hΘ fun x => ?_).congr rfl (fun _ => rfl)
    fun _ => rfl
  simp only [labelComp]
  rcases i x with _ | w <;> rcases j x with _ | w' <;> rcases k x with _ | w''
  all_goals first
    | rfl
    | exact congrArg some (hl _)
    | exact congrArg some (hm _)
    | exact congrArg some (hr _)

/-- The left unitor is carried. -/
theorem leftUnitor [IsEmpty ((BordismBicat 1).evalWord φ₀.obj a).as.carrier]
    (f : BinarySentence P.gen₁ a b) (i : A → Option (valueBordism φ₀.obj φ₀.hom f).carrier) :
    IsCarried φ₀ (f.comp (BinarySentence.id a)) f (λ_ (φ.sentence f))
      (labelComp (fun _ => none) i) i := by
  obtain ⟨Θ, hΘ, ⟨ε, -, hr⟩, -⟩ := (monoidalCells 1).leftUnitor (φ₀.sentence f)
  refine of_symbol (φ := φ) (.rightUnitComp f) hΘ fun x => ?_
  simp only [labelComp]
  rcases i x with _ | w
  · rfl
  · exact congrArg some (hr w fun ⟨q, _⟩ => isEmptyElim q.2)

/-- The right unitor is carried. -/
theorem rightUnitor [IsEmpty ((BordismBicat 1).evalWord φ₀.obj b).as.carrier]
    (f : BinarySentence P.gen₁ a b) (i : A → Option (valueBordism φ₀.obj φ₀.hom f).carrier) :
    IsCarried φ₀ ((BinarySentence.id b).comp f) f (ρ_ (φ.sentence f))
      (labelComp i fun _ => none) i := by
  obtain ⟨Θ, hΘ, ⟨ε, -, hr⟩, -⟩ := (monoidalCells 1).rightUnitor (φ₀.sentence f)
  refine of_symbol (φ := φ) (.leftUnitComp f) hΘ fun x => ?_
  simp only [labelComp]
  rcases i x with _ | w
  · rfl
  · exact congrArg some (hr w fun ⟨q, _⟩ => isEmptyElim q.2)

/-- The tensorator is carried. -/
theorem tensorator (f : BinarySentence P.gen₁ a b) (f' : BinarySentence P.gen₁ b c)
    (g : BinarySentence P.gen₁ a' b') (g' : BinarySentence P.gen₁ b' c')
    (i : A → Option (valueBordism φ₀.obj φ₀.hom f).carrier)
    (i' : A → Option (valueBordism φ₀.obj φ₀.hom f').carrier)
    (j : A → Option (valueBordism φ₀.obj φ₀.hom g).carrier)
    (j' : A → Option (valueBordism φ₀.obj φ₀.hom g').carrier)
    (hd : ∀ x, i' x = none ∨ j x = none) :
    IsCarried φ₀ ((f'.tensor g').comp (f.tensor g)) ((f'.comp f).tensor (g'.comp g))
      (Bicategory.tensorator N.monoidal.tensor (φ.sentence f) (φ.sentence f') (φ.sentence g)
        (φ.sentence g'))
      (labelComp (labelTensor i j) (labelTensor i' j'))
      (labelTensor (labelComp i i') (labelComp j j')) := by
  obtain ⟨Θ, hΘ, h₁, h₂, h₃, h₄⟩ := (monoidalCells 1).tensorComp
    (φ₀.sentence f) (φ₀.sentence f') (φ₀.sentence g) (φ₀.sentence g')
  refine ((of_symbol_inv (φ := φ) (.tensorator f' g' f g) hΘ fun x => ?_).symm).congr rfl
    (fun _ => rfl) fun _ => rfl
  have hx := hd x
  revert hx
  simp only [labelComp, labelTensor]
  rcases i x with _ | w <;> rcases i' x with _ | w' <;> rcases j x with _ | z <;>
    rcases j' x with _ | z' <;> intro hx
  all_goals first
    | (rcases hx with h | h <;> cases h; done)
    | rfl
    | exact congrArg some (h₁ _)
    | exact congrArg some (h₂ _)
    | exact congrArg some (h₃ _)
    | exact congrArg some (h₄ _)

/-- The naturality cell of the left unitor moves a bordism between empty manifolds out of the
product with the unit. -/
theorem leftUnitNat [IsEmpty ((BordismBicat 1).evalWord φ₀.obj a).as.carrier]
    [IsEmpty ((BordismBicat 1).evalWord φ₀.obj b).as.carrier]
    (f : BinarySentence P.gen₁ a b) (i : A → Option (valueBordism φ₀.obj φ₀.hom f).carrier) :
    IsCarried φ₀
      ((BinarySentence.word (.sym (.leftUnitor b))).comp ((BinarySentence.id .unit).tensor f))
      (f.comp (.word (.sym (.leftUnitor a)))) (N.monoidal.tensorUnit.lNat (φ.sentence f))
      (labelComp (labelTensor (fun _ => none) i) fun _ => none)
      (labelComp (fun _ => none) i) := by
  obtain ⟨⟨Θ, hΘ, _⟩, hf⟩ := (monoidalCells 1).leftUnitorNat (φ₀.sentence f)
  refine (of_symbol_inv (φ := φ) (.leftUnitNat f) hΘ fun x => ?_).congr rfl (fun _ => rfl)
    fun _ => rfl
  simp only [labelComp, labelTensor]
  rcases i x with _ | w
  · rfl
  · exact congrArg some (isPieceMap_apply hf w)

/-- The naturality cell of the inverse right unitor moves a bordism between empty manifolds into
the product with the unit. -/
theorem rightUnitNat [IsEmpty ((BordismBicat 1).evalWord φ₀.obj a).as.carrier]
    [IsEmpty ((BordismBicat 1).evalWord φ₀.obj b).as.carrier]
    (f : BinarySentence P.gen₁ a b) (i : A → Option (valueBordism φ₀.obj φ₀.hom f).carrier) :
    IsCarried φ₀ ((BinarySentence.word (.sym (.rightUnitor b))).comp f)
      ((f.tensor (BinarySentence.id .unit)).comp (.word (.sym (.rightUnitor a))))
      (N.monoidal.tensorUnit.rightUnitor.inv.naturality (φ.sentence f))
      (labelComp i fun _ => none) (labelComp (fun _ => none) (labelTensor i fun _ => none)) := by
  obtain ⟨Θ, hΘ, h⟩ := exists_rightUnitorInvNat_map (φ₀.sentence f)
  refine (of_symbol_inv (φ := φ) (.rightUnitNat f) hΘ fun x => ?_).congr rfl (fun _ => rfl)
    fun _ => rfl
  simp only [labelComp, labelTensor]
  rcases i x with _ | w
  · rfl
  · exact congrArg some (h w)

end IsCarried

end BordismPresentation.SwapClass
