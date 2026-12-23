/-
Shifts of a paragraph with closed pieces added.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.Bicategory.ParagraphCalculus
import Canon.Lemmas.BordismPresentation.Signature.Shift.Functional

/-!
# Shifts of split paragraphs

Over a class which is not tame the shifts need not be determined by their images: closed pieces
of one class can be permuted.  For a paragraph over a tame class tensored with a composite of
endomorphisms of the unit over tame classes the order does not matter, the endomorphisms of the
unit commuting.  So there the shifts are still determined, provided that their images determine
those of the factors up to such a permutation.

* `BordismPresentation.Signature.closedProduct`: a composite of endomorphisms of the unit.
* `BordismPresentation.Signature.IsShiftExact.map_injOn_tensor_closedProduct`: the criterion.
* `BordismPresentation.Signature.tensorUnit_injective`: tensoring with the unit forgets nothing.
-/

universe w v u₁ w' v' u₁' u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation.Signature

open Planar Set

section

variable {B : Type u} [Bicategory.{w, v} B] {a : B}

/-- Loops of an object commute. -/
theorem loop_comp_comm (x y : 𝟙 a ⟶ 𝟙 a) : x ≫ y = y ≫ x := by
  have h : inLoop x (𝟙 a) = x := by
    simp [inLoop, whiskerRight_id, unitors_equal, unitors_inv_equal]
  simpa [h] using inLoop_natural x y

end

variable {N : SymMonBicat.{w, v, u}}

/-- A 2-cell is determined by its tensor product with the identity of the unit. -/
theorem tensorUnit_injective {X Y : N.carrier} {f g : X ⟶ Y} {α β : f ⟶ g}
    (h : tensorMap₂ N.monoidal.tensor α (𝟙 (𝟙 N.monoidal.tensorUnit.unit)) =
      tensorMap₂ N.monoidal.tensor β (𝟙 (𝟙 N.monoidal.tensorUnit.unit))) : α = β := by
  have hα := N.monoidal.tensorUnit.rightUnitor.hom.naturality_naturality (a := X) (b := Y) α
  have hβ := N.monoidal.tensorUnit.rightUnitor.hom.naturality_naturality (a := X) (b := Y) β
  refine SymBicatGeneral.whiskerLeft_injective_of_isEquivalence
    ⟨_, ⟨N.monoidal.tensorUnit.rightUnitor.unitAppIso X⟩,
      ⟨N.monoidal.tensorUnit.rightUnitor.counitAppIso X⟩⟩ α β ?_
  refine (cancel_epi (N.monoidal.tensorUnit.rightUnitor.hom.naturality f).hom).1 ?_
  exact hα.symm.trans ((congrArg (· ▷ _ ≫ _) h).trans hβ)

variable {P : SymmetricMonoidalPresentation.{u}} {E : SymMonBicat.{w, v, u₁}}
  {B : SymMonBicat.{w', v', u₁'}}

/-- The identity sentence of the unit word. -/
abbrev unitSentence (P : SymmetricMonoidalPresentation.{u}) :
    BinarySentence P.gen₁ (.unit : FreeMonoidalCategory P.gen₀) .unit :=
  .word (.sym (.id .unit))

/-- The composite of a list of endomorphisms of the unit. -/
def closedProduct (l : List (Paragraph P.gen₂ (unitSentence P) (unitSentence P))) :
    Paragraph P.gen₂ (unitSentence P) (unitSentence P) :=
  l.foldr Paragraph.append (.idCell (unitSentence P))

/-- The value of a composite of endomorphisms of the unit. -/
theorem paragraph_closedProduct (φ : P.Model E)
    (l : List (Paragraph P.gen₂ (unitSentence P) (unitSentence P))) :
    φ.paragraph (closedProduct l) =
      (l.map fun r => End.of (φ.paragraph r)).prod := by
  induction l with
  | nil => exact ParagraphCalculus.evalParagraph_idCell _ _ _ _ _ _ _
  | cons r l ih =>
    rw [closedProduct, List.foldr_cons, List.map_cons, List.prod_cons]
    exact (E.evalParagraph_append φ.obj φ.hom φ.hom₂ r (closedProduct l)).trans
      (congrArg (· ≫ φ.paragraph r) ih)

variable {φ : P.Model E} {ψ : P.Model B}
  {L : ∀ x : P.gen₀, Set (𝟙 (φ.obj x) ⟶ 𝟙 (φ.obj x))}

/-- A shift of a composite of endomorphisms of the unit is a composite of shifts of the
factors. -/
theorem exists_prod_eq : ∀ {k : ℕ} (r : Fin k → Paragraph P.gen₂ (unitSentence P) (unitSentence P)),
    ∀ w ∈ paragraphShifts φ L (closedProduct (List.ofFn r)),
      ∃ v : Fin k → End (φ.sentence (unitSentence P)),
        (∀ i, v i ∈ paragraphShifts φ L (r i)) ∧ (List.ofFn v).prod = w
  | 0, _, w, hw => by
    simp only [List.ofFn_zero, closedProduct, List.foldr_nil, Paragraph.idCell, paragraphShifts,
      atomShifts, sentenceShifts, wordShifts, mem_image2, mem_singleton_iff] at hw
    obtain ⟨_, ⟨_, rfl, _, rfl, rfl⟩, _, ⟨_, rfl, _, rfl, rfl⟩, rfl⟩ := hw
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    simp only [List.ofFn_zero, List.prod_nil, End.one_def]
    erw [inLoop_id, outLoop_id, Category.id_comp, Category.id_comp, Category.comp_id]
    rfl
  | k + 1, r, w, hw => by
    rw [List.ofFn_succ, closedProduct, List.foldr_cons, paragraphShifts_append] at hw
    obtain ⟨w₁, hw₁, v₀, hv₀, rfl⟩ := hw
    obtain ⟨v, hv, rfl⟩ := exists_prod_eq (fun i => r i.succ) w₁ hw₁
    exact ⟨Fin.cons v₀ v, Fin.cases hv₀ hv, by simp [List.ofFn_succ, End.mul_def]⟩

variable (π : ModelComparison φ ψ)

/-- The images of factors determine the factors up to a permutation of equal pieces. -/
def IsClosedSplit (Over : CellRel ψ) {a b : FreeMonoidalCategory P.gen₀}
    {f g : BinarySentence P.gen₁ a b} (q₀ : Paragraph P.gen₂ f g) {k : ℕ}
    (r : Fin k → Paragraph P.gen₂ (unitSentence P) (unitSentence P)) : Prop :=
  ∀ (α α' : ψ.sentence f ⟶ ψ.sentence g)
    (β β' : Fin k → End (ψ.sentence (unitSentence P))),
    Over α (ψ.paragraph q₀) → Over α' (ψ.paragraph q₀) →
    (∀ i, Over (β i) (ψ.paragraph (r i))) → (∀ i, Over (β' i) (ψ.paragraph (r i))) →
    tensorMap₂ B.monoidal.tensor α (List.ofFn β).prod =
      tensorMap₂ B.monoidal.tensor α' (List.ofFn β').prod →
    α = α' ∧ ∃ σ : Equiv.Perm (Fin k), ∀ i, r (σ i) = r i ∧ β' i = β (σ i)

/-- The image of a composite of endomorphisms of the unit. -/
theorem ModelComparison.map_prod (hφ : IsParagraphFull φ)
    (l : List (End (φ.sentence (unitSentence P)))) :
    π.map l.prod = (l.map fun x => End.of (π.map x)).prod := by
  induction l with
  | nil =>
    refine Eq.trans ?_ ((π.map_paragraph (.idCell (unitSentence P))).trans
      (ParagraphCalculus.evalParagraph_idCell _ _ _ _ _ _ _))
    exact congrArg π.map (ParagraphCalculus.evalParagraph_idCell _ _ _ _ _ _ _).symm
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons, End.mul_def, π.map_comp hφ, ih]
    rfl

namespace IsShiftExact

variable {π} {Over : CellRel ψ} {Tame : CellPred ψ} (hX : IsShiftExact π L Over Tame)
  (hL : IsLoopFamily φ L) (hφ : IsParagraphFull φ)

include hX hL hφ

/-- Over tame pieces the shifts of a paragraph with closed pieces added are determined by their
images. -/
theorem map_injOn_tensor_closedProduct {a b : FreeMonoidalCategory P.gen₀}
    {f g : BinarySentence P.gen₁ a b} {q₀ : Paragraph P.gen₂ f g} {k : ℕ}
    {r : Fin k → Paragraph P.gen₂ (unitSentence P) (unitSentence P)}
    (h₀ : Tame (ψ.paragraph q₀)) (hr : ∀ i, Tame (ψ.paragraph (r i)))
    (hs : IsClosedSplit Over q₀ r) :
    InjOn π.map (paragraphShifts φ L (q₀.tensor (closedProduct (List.ofFn r)))) := by
  intro v hv v' hv' h
  rw [Paragraph.tensor, paragraphShifts, atomShifts] at hv hv'
  obtain ⟨v₀, hv₀, w, hw, rfl⟩ := hv
  obtain ⟨v₀', hv₀', w', hw', rfl⟩ := hv'
  obtain ⟨x, hx, rfl⟩ := exists_prod_eq r w hw
  obtain ⟨x', hx', rfl⟩ := exists_prod_eq r w' hw'
  dsimp only at h ⊢
  rw [π.map_tensor hφ, π.map_tensor hφ, π.map_prod hφ, π.map_prod hφ,
    List.map_ofFn, List.map_ofFn] at h
  obtain ⟨e₀, σ, hσ⟩ := hs _ _ _ _ (hX.over_map hφ q₀ v₀ hv₀) (hX.over_map hφ q₀ v₀' hv₀')
    (fun i => hX.over_map hφ (r i) (x i) (hx i))
    (fun i => hX.over_map hφ (r i) (x' i) (hx' i)) h
  have e : ∀ i, x' i = x (σ i) := fun i =>
    hX.map_injOn hL hφ (r i) (hr i) (hx' i) ((hσ i).1 ▸ hx (σ i)) (hσ i).2
  rw [hX.map_injOn hL hφ q₀ h₀ hv₀ hv₀' e₀,
    show x' = x ∘ σ from funext e,
    (σ.ofFn_comp_perm x).prod_eq' (List.pairwise_of_forall fun y z => loop_comp_comm z y)]

end IsShiftExact

end BordismPresentation.Signature
