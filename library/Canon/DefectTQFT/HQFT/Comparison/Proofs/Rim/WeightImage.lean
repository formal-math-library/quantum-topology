/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.ImageLabels
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Natural
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.DrawnColours

/-!
# The weight at a coupon follows images of graphs

A map of graphs keeps degrees and colours of arcs, so a choice of summands for the image gives one
for the graph, with the same labels at the slits.  Rows of the image are renamed rows, and the
pairings, the moves and so the mates of renamed rows are the same.  So a coupon and its image pair
in the same way.

## Main definitions

* `FurtherProofs.HQFTComparison.restrictChoices`: the choices of a graph given by its image.

## Main results

* `FurtherProofs.HQFTComparison.upperAt_restrictChoices`: they have the same labels.
* `FurtherProofs.HQFTComparison.couponPairing_image`: coupons pair as their images do.
-/

open Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open DefectTQFT DefectTQFT.TetraSystem

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

open FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT HQFTExterior FieldTheoryResults.CutExterior FieldTheoryResults.CouponRows
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction Pivotal CategoryTheory.Semisimple
open DefectTQFT.SurgeryHQFT.OpenBook
open _root_.StateSum (slotsObj scalarTraceForm)

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C]

variable [MonoidalCategory C]

/-- Mates for pairings that are the same are the same. -/
theorem rightMate_heq {A A' B B' a a' b b' : C} {p : ExactPairing A A'} {q : ExactPairing B B'}
    {p' : ExactPairing a a'} {q' : ExactPairing b b'} (hA : A = a) (hA' : A' = a') (hB : B = b)
    (hB' : B' = b') (hp : p ≍ p') (hq : q ≍ q') {f : A ⟶ B} {g : a ⟶ b} (hf : f ≍ g) :
    rightMate A A' B B' f ≍ rightMate a a' b b' g := by
  subst hA hA' hB hB'
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hq
  rw [eq_of_heq hf]

variable [Preadditive C] [Linear k C]

section Rename

variable (Z : BraidedGCrossed k G C) {ι ι' : Type}

/-- Morphisms along a row given by the same morphisms of the same colours are the same. -/
theorem rowMap_congr_heq {V V' W W' : ι → C} (hV : V = W) (hV' : V' = W')
    {φ : ℕ → ∀ a, V a ⟶ V' a} {ψ : ℕ → ∀ a, W a ⟶ W' a} (h : ∀ n a, φ n a ≍ ψ n a)
    (r : List (G × ι)) : rowMap Z r φ ≍ rowMap Z r ψ := by
  subst hV hV'
  rw [show φ = ψ from funext fun n => funext fun a => eq_of_heq (h n a)]

/-- The moves of a renamed row are those of the row. -/
theorem rowMoveIso_map_heq (V : ι → C) (e : ι' → ι) (g : G) : ∀ r : List (G × ι'),
    rowMoveIso Z V g (r.map (Prod.map id e)) ≍ rowMoveIso Z (fun a => V (e a)) g r
  | [] => HEq.rfl
  | a :: r => by
    have key : ∀ {A B A' B' : C} (_ : A = A') (_ : B = B') (t : A ≅ (Z.action.F g).obj B)
        (t' : A' ≅ (Z.action.F g).obj B') (_ : t ≍ t'),
        (tensorIso ((Z.action.γ g a.1).app (V (e a.2))).symm t ≪≫
            Functor.Monoidal.μIso (Z.action.F g) ((Z.action.F a.1).obj (V (e a.2))) B) ≍
          (tensorIso ((Z.action.γ g a.1).app (V (e a.2))).symm t' ≪≫
            Functor.Monoidal.μIso (Z.action.F g) ((Z.action.F a.1).obj (V (e a.2))) B') := by
      rintro A B _ _ rfl rfl t t' h
      rw [eq_of_heq h]
    exact key ((congrArg (rowObj Z V) (by simp only [List.map_map]; rfl)).trans
      (rowObj_map Z V e (r.map (moveLabel g)))) (rowObj_map Z V e r) _ _
      (rowMoveIso_map_heq V e g r)

/-- A morphism between renamed rows, moved, is the morphism between the rows, moved. -/
theorem moved_map_heq (V : ι → C) (e : ι' → ι) (g : G) {r r' : List (G × ι')}
    {f : rowObj Z V (r.map (Prod.map id e)) ⟶ rowObj Z V (r'.map (Prod.map id e))}
    {f' : rowObj Z (fun a => V (e a)) r ⟶ rowObj Z (fun a => V (e a)) r'} (hf : f ≍ f') :
    ((rowMoveIso Z V g (r.map (Prod.map id e))).hom ≫ (Z.action.F g).map f ≫
        (rowMoveIso Z V g (r'.map (Prod.map id e))).inv) ≍
      ((rowMoveIso Z (fun a => V (e a)) g r).hom ≫ (Z.action.F g).map f' ≫
        (rowMoveIso Z (fun a => V (e a)) g r').inv) := by
  have hm : ∀ l : List (G × ι'), rowObj Z V ((l.map (Prod.map id e)).map (moveLabel g)) =
      rowObj Z (fun a => V (e a)) (l.map (moveLabel g)) := fun l =>
    (congrArg (rowObj Z V) (by simp only [List.map_map]; rfl)).trans (rowObj_map Z V e _)
  have key : ∀ {A B A' B' : C} (_ : A = A') (_ : B = B') (t : A ≅ (Z.action.F g).obj B)
      (t' : A' ≅ (Z.action.F g).obj B') (_ : t ≍ t'), t.hom ≍ t'.hom ∧ t.inv ≍ t'.inv := by
    rintro A B _ _ rfl rfl t t' h
    rw [eq_of_heq h]
    exact ⟨HEq.rfl, HEq.rfl⟩
  have kmap : ∀ {B D B' D' : C} (_ : B = B') (_ : D = D') (t : B ⟶ D) (t' : B' ⟶ D')
      (_ : t ≍ t'), (Z.action.F g).map t ≍ (Z.action.F g).map t' := by
    rintro B D _ _ rfl rfl t t' h
    rw [eq_of_heq h]
  have hr := rowObj_map Z V e r
  have hr' := rowObj_map Z V e r'
  exact heq_comp (hm r) (congrArg _ hr) (hm r')
    (key (hm r) hr _ _ (rowMoveIso_map_heq Z V e g r)).1
    (heq_comp (congrArg _ hr) (congrArg _ hr') (hm r') (kmap hr hr' _ _ hf)
      (key (hm r') hr' _ _ (rowMoveIso_map_heq Z V e g r')).2)

/-- Morphisms of the colours along a renamed row are those along the row. -/
theorem rowMap_map_heq {V V' : ι → C} (e : ι' → ι) (r : List (G × ι'))
    (φ : ℕ → ∀ a, V a ⟶ V' a) :
    rowMap Z (r.map (Prod.map id e)) φ ≍ rowMap Z r fun n a => φ n (e a) :=
  (conj_eqToHom_iff_heq _ _ (rowObj_map Z V e r) (rowObj_map Z V' e r)).1 (by
    rw [← rowMap_map_assoc]
    simp)

end Rename

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C}

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] in
/-- Pairings of coupons with the same slits and the same action are equal. -/
theorem segPairing_congr {J : Type*} [Fintype J] [DecidableEq J] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}
    {S S' : J → C} {D : ∀ j, _root_.StateSum.TraceDual tr (S j) (S' j)} {I₀ : Type*}
    {B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)} {B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b)}
    [DecidableEq G] {n : G → ℕ} {T : ∀ g, Fin (n g) → C}
    (hR : ∀ g, γ.IsRepresentativeSimples k g (T g))
    [∀ g V, HasBiproduct (summand (T g) (duals (T g)) V)] {deg : J → G}
    (hS : ∀ j, γ.component (deg j) (S j))
    {ι ι' : Type} {hi lo : ι → J} {hi' lo' : ι' → J} {M M' : ℕ}
    {ins outs : Fin M → List (G × ι)} {ins' outs' : Fin M' → List (G × ι')} {sh : Fin M → G}
    {sh' : Fin M' → G}
    {mc : ∀ c, slotsObj S S' T (dualRow hi lo ((outs c).map (moveLabel (sh c)))) (𝟙_ C) ⟶
      slotsObj S S' T (dualRow hi lo ((ins c).map (moveLabel (sh c)))) (𝟙_ C)}
    {mc' : ∀ c, slotsObj S S' T (dualRow hi' lo' ((outs' c).map (moveLabel (sh' c)))) (𝟙_ C) ⟶
      slotsObj S S' T (dualRow hi' lo' ((ins' c).map (moveLabel (sh' c)))) (𝟙_ C)}
    {c : Fin M} {c' : Fin M'}
    (hin : dualRow hi lo ((ins c).map (moveLabel (sh c))) =
      dualRow hi' lo' ((ins' c').map (moveLabel (sh' c'))))
    (hout : dualRow hi lo ((outs c).map (moveLabel (sh c))) =
      dualRow hi' lo' ((outs' c').map (moveLabel (sh' c'))))
    (hmc : mc c ≍ mc' c') (v t' : J) (l l' : List (Cell J I₀)) :
    segPairing S S' D B B' hR hS hi lo ins outs sh mc c v t' l l' =
      segPairing S S' D B B' hR hS hi' lo' ins' outs' sh' mc' c' v t' l l' := by
  simp only [segPairing, segWeight]
  generalize mc c = f at hmc
  generalize mc' c' = f' at hmc
  revert f f'
  rw [hin, hout]
  intro f f' hmc
  rw [eq_of_heq hmc]

section Rows

variable (hγ : γ.IsGFusion k) (R : Reps k γ) [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A) (E : Finset G)

/-- The colours of slits with the given labels in the finite family. -/
abbrev finSlit {ι : Type} (hi lo : ι → R.FinLabel E) : ι → γ.GCentre :=
  slitColour R.isRepresentative (_root_.StateSum.Graded.label R.S E)
    (fun j => ((_root_.StateSum.Graded.label R.S E j)ᘁ : C)) hi lo

/-- The pairing of a row with its slits in the finite family. -/
abbrev finRowPairing {ι : Type} (hi lo : ι → R.FinLabel E) (r : List (G × ι)) :
    ExactPairing (rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) r).1
      (slotsObj (_root_.StateSum.Graded.label R.S E)
        (fun j => ((_root_.StateSum.Graded.label R.S E j)ᘁ : C)) R.S (dualRow hi lo r) (𝟙_ C)) :=
  rowPairing R.isRepresentative hγ.anchor cr (fun j => R.finTraceDual j) hi lo
    (scalarDim_reps_ne_zero hγ R) r

/-- The pairing of a renamed row is that of the row. -/
theorem finRowPairing_map_heq {ι ι' : Type} (hi lo : ι → R.FinLabel E) (e : ι' → ι) :
    ∀ r : List (G × ι'), finRowPairing hγ R cr E hi lo (r.map (Prod.map id e)) ≍
      finRowPairing hγ R cr E (fun a => hi (e a)) (fun a => lo (e a)) r
  | [] => HEq.rfl
  | a :: r => by
    have key : ∀ {A B Y Y' Z Z' : C} (_ : Y = Y') (_ : Z = Z') (s : ExactPairing A B)
        (t : ExactPairing Y Z) (t' : ExactPairing Y' Z') (_ : t ≍ t'),
        (letI := s; letI := t; (inferInstance : ExactPairing (A ⊗ Y) (Z ⊗ B))) ≍
          (letI := s; letI := t'; (inferInstance : ExactPairing (A ⊗ Y') (Z' ⊗ B))) := by
      rintro A B Y _ Z _ rfl rfl s t t' h
      rw [eq_of_heq h]
    exact key (congrArg (·.1)
        (rowObj_map (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) e r))
      (congrArg (fun l => slotsObj (_root_.StateSum.Graded.label R.S E)
        (fun j => ((_root_.StateSum.Graded.label R.S E j)ᘁ : C)) R.S l (𝟙_ C))
        (by simp only [dualRow, List.map_map]; rfl))
      _ _ _ (finRowPairing_map_heq hi lo e r)

/-- The action on slits of a morphism between rows: the mate of the moved morphism. -/
def rowMate {ι : Type} (hi lo : ι → R.FinLabel E) (r r' : List (G × ι))
    (f : rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) r') :
    slotsObj (_root_.StateSum.Graded.label R.S E)
        (fun j => ((_root_.StateSum.Graded.label R.S E j)ᘁ : C)) R.S
        (dualRow hi lo (r'.map (moveLabel 1))) (𝟙_ C) ⟶
      slotsObj (_root_.StateSum.Graded.label R.S E)
        (fun j => ((_root_.StateSum.Graded.label R.S E j)ᘁ : C)) R.S
        (dualRow hi lo (r.map (moveLabel 1))) (𝟙_ C) :=
  letI := finRowPairing hγ R cr E hi lo (r.map (moveLabel 1))
  letI := finRowPairing hγ R cr E hi lo (r'.map (moveLabel 1))
  rightMate
    (rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) (r.map (moveLabel 1))).1 _
    (rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) (r'.map (moveLabel 1))).1 _
    ((rowMoveIso (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) 1 r).hom ≫
      ((Crossing.structure' hγ.anchor cr).action.F 1).map f ≫
      (rowMoveIso (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) 1 r').inv).f

/-- The action on slits of a morphism between renamed rows is that of the morphism between the
rows. -/
theorem rowMate_map_heq {ι ι' : Type} (hi lo : ι → R.FinLabel E) {hi' lo' : ι' → R.FinLabel E}
    (e : ι' → ι) (hhi : (fun a => hi (e a)) = hi') (hlo : (fun a => lo (e a)) = lo')
    {q q' : List (G × ι)} {r r' : List (G × ι')} (hq : q = r.map (Prod.map id e))
    (hq' : q' = r'.map (Prod.map id e))
    {f : rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) q ⟶
      rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) q'}
    {f' : rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi' lo') r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi' lo') r'} (hf : f ≍ f') :
    rowMate hγ R cr E hi lo q q' f ≍ rowMate hγ R cr E hi' lo' r r' f' := by
  subst hhi hlo hq hq'
  have hl : ∀ l : List (G × ι'), (l.map (Prod.map id e)).map (moveLabel 1) =
      (l.map (moveLabel 1)).map (Prod.map id e) := fun l => by simp only [List.map_map]; rfl
  have hobj : ∀ l : List (G × ι'),
      rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo)
          ((l.map (Prod.map id e)).map (moveLabel 1)) =
        rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E (fun a => hi (e a))
          (fun a => lo (e a))) (l.map (moveLabel 1)) := fun l =>
    (congrArg _ (hl l)).trans (rowObj_map _ _ e _)
  have hp : ∀ l : List (G × ι'),
      finRowPairing hγ R cr E hi lo ((l.map (Prod.map id e)).map (moveLabel 1)) ≍
        finRowPairing hγ R cr E (fun a => hi (e a)) (fun a => lo (e a)) (l.map (moveLabel 1)) :=
    fun l => (congr_arg_heq (finRowPairing hγ R cr E hi lo) (hl l)).trans
      (finRowPairing_map_heq hγ R cr E hi lo e _)
  have hs : ∀ l : List (G × ι'),
      slotsObj (_root_.StateSum.Graded.label R.S E)
          (fun j => ((_root_.StateSum.Graded.label R.S E j)ᘁ : C)) R.S
          (dualRow hi lo ((l.map (Prod.map id e)).map (moveLabel 1))) (𝟙_ C) =
        slotsObj (_root_.StateSum.Graded.label R.S E)
          (fun j => ((_root_.StateSum.Graded.label R.S E j)ᘁ : C)) R.S
          (dualRow (fun a => hi (e a)) (fun a => lo (e a)) (l.map (moveLabel 1))) (𝟙_ C) :=
    fun l => congrArg (fun l => slotsObj (_root_.StateSum.Graded.label R.S E)
      (fun j => ((_root_.StateSum.Graded.label R.S E j)ᘁ : C)) R.S l (𝟙_ C))
      (by simp only [dualRow, List.map_map]; rfl)
  have kf : ∀ {A B A' B' : γ.GCentre} (_ : A = A') (_ : B = B') (t : A ⟶ B) (t' : A' ⟶ B')
      (_ : t ≍ t'), t.f ≍ t'.f := by
    rintro A B _ _ rfl rfl t t' h
    rw [eq_of_heq h]
  exact rightMate_heq (congrArg (·.1) (hobj r)) (hs r) (congrArg (·.1) (hobj r')) (hs r')
    (hp r) (hp r') (kf (hobj r) (hobj r') _ _
      (moved_map_heq (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) e 1 hf))

end Rows

variable (hγ : γ.IsGFusion k) (R : Reps k γ) [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  (dec : ∀ (a : G) (A : γ.GCentre),
    (Crossing.structure' hγ.anchor cr).grading.component a A → ColourSplit R a A)
  {P Q : Filling (Crossing.structure' hγ.anchor cr) φ} {i : P.bare.W → Q.bare.W}

theorem arcSplit_image (F : P.GraphImage Q i) (a : P.graph.Arc) :
    arcSplit hγ R dec Q (arcImage F a) ≍ arcSplit hγ R dec P a := by
  have key : ∀ {d d' : G} {A A' : γ.GCentre}
      (h : (Crossing.structure' hγ.anchor cr).grading.component d A)
      (h' : (Crossing.structure' hγ.anchor cr).grading.component d' A'),
      d = d' → A = A' → dec d A h ≍ dec d' A' h' := by
    rintro d _ A _ h h' rfl rfl
    rfl
  exact key _ _ (degree_image F a) (F.colour_eq a)

/-- The summands of the colour of an arc are those of the colour of its image. -/
theorem splitType_image (F : P.GraphImage Q i) (a : P.graph.Arc) :
    (arcSplit hγ R dec Q (arcImage F a)).ι = (arcSplit hγ R dec P a).ι := by
  have key : ∀ {d d' : G} {A A' : γ.GCentre} (s : ColourSplit R d A) (s' : ColourSplit R d' A'),
      d = d' → A = A' → s ≍ s' → s.ι = s'.ι := by
    rintro d _ A _ s s' rfl rfl h
    rw [eq_of_heq h]
  exact key _ _ (degree_image F a) (F.colour_eq a) (arcSplit_image hγ R dec F a)

/-- The choices of a graph given by choices of its image. -/
def restrictChoices (F : P.GraphImage Q i) (κ : Choices hγ R dec Q) : Choices hγ R dec P :=
  fun a => cast (splitType_image hγ R dec F a) (κ (arcImage F a))

/-- The chosen summand of an arc and that of its image agree in labels and maps. -/
theorem chosen_restrictChoices (F : P.GraphImage Q i) (κ : Choices hγ R dec Q)
    (a : P.graph.Arc) :
    upperAt hγ R dec P (restrictChoices hγ R dec F κ) a = upperAt hγ R dec Q κ (arcImage F a) ∧
      lowerAt hγ R dec P (restrictChoices hγ R dec F κ) a =
        lowerAt hγ R dec Q κ (arcImage F a) ∧
      (arcSplit hγ R dec Q (arcImage F a)).p (κ (arcImage F a)) ≍
          (arcSplit hγ R dec P a).p (restrictChoices hγ R dec F κ a) ∧
        (arcSplit hγ R dec Q (arcImage F a)).q (κ (arcImage F a)) ≍
          (arcSplit hγ R dec P a).q (restrictChoices hγ R dec F κ a) := by
  have key : ∀ {d d' : G} {A A' : γ.GCentre} (s : ColourSplit R d A) (s' : ColourSplit R d' A')
      (l : s.ι) (l' : s'.ι), d = d' → A = A' → s ≍ s' → l' ≍ l →
      s'.hi l' = s.hi l ∧ s'.lo l' = s.lo l ∧ s.p l ≍ s'.p l' ∧ s.q l ≍ s'.q l' := by
    rintro d _ A _ s s' l l' rfl rfl h hl
    obtain rfl := eq_of_heq h
    obtain rfl := eq_of_heq hl
    exact ⟨rfl, rfl, HEq.rfl, HEq.rfl⟩
  exact key _ _ _ _ (degree_image F a) (F.colour_eq a) (arcSplit_image hγ R dec F a)
    (cast_heq _ _)

/-- The labels at the slits are kept. -/
theorem upperAt_restrictChoices (F : P.GraphImage Q i) (κ : Choices hγ R dec Q)
    (a : P.graph.Arc) :
    upperAt hγ R dec P (restrictChoices hγ R dec F κ) a = upperAt hγ R dec Q κ (arcImage F a) ∧
      lowerAt hγ R dec P (restrictChoices hγ R dec F κ) a =
        lowerAt hγ R dec Q κ (arcImage F a) :=
  ⟨(chosen_restrictChoices hγ R dec F κ a).1, (chosen_restrictChoices hγ R dec F κ a).2.1⟩

section Coupon

variable (F : P.GraphImage Q i) (κ : Choices hγ R dec Q) (E : Finset G)
  (hE : ∀ a, (upperAt hγ R dec Q κ a).1 ∈ E ∧ (lowerAt hγ R dec Q κ a).1 ∈ E)
  (hE' : ∀ a, (upperAt hγ R dec P (restrictChoices hγ R dec F κ) a).1 ∈ E ∧
    (lowerAt hγ R dec P (restrictChoices hγ R dec F κ) a).1 ∈ E)

/-- The labels in the finite family are kept. -/
theorem slitLabels_image :
    (fun a => upperIn hγ R dec Q κ E hE (arcImage F a)) =
        upperIn hγ R dec P (restrictChoices hγ R dec F κ) E hE' ∧
      (fun a => lowerIn hγ R dec Q κ E hE (arcImage F a)) =
        lowerIn hγ R dec P (restrictChoices hγ R dec F κ) E hE' := by
  have key : ∀ (j j' : R.Label) (h : j.1 ∈ E) (h' : j'.1 ∈ E), j' = j →
      (⟨⟨j.1, h⟩, j.2⟩ : R.FinLabel E) = ⟨⟨j'.1, h'⟩, j'.2⟩ := by
    rintro j _ h h' rfl
    rfl
  exact ⟨funext fun a => key _ _ _ _ (chosen_restrictChoices hγ R dec F κ a).1,
    funext fun a => key _ _ _ _ (chosen_restrictChoices hγ R dec F κ a).2.1⟩

/-- The morphism between the chosen summands at the image of a coupon is that at the coupon. -/
theorem couponHom_image (c : Fin P.graph.coupons) :
    couponHom hγ R dec Q κ E hE (F.index c) ≍
      couponHom hγ R dec P (restrictChoices hγ R dec F κ) E hE' c := by
  have hcol : (fun a => Q.colouring.colour (arcImage F a)) = P.colouring.colour :=
    funext F.colour_eq
  have hslit : (fun a => slitIn hγ R dec Q κ E hE (arcImage F a)) =
      slitIn hγ R dec P (restrictChoices hγ R dec F κ) E hE' := by
    obtain ⟨h₁, h₂⟩ := slitLabels_image hγ R dec F κ E hE hE'
    show finSlit R E (fun a => upperIn hγ R dec Q κ E hE (arcImage F a))
        (fun a => lowerIn hγ R dec Q κ E hE (arcImage F a)) = _
    rw [h₁, h₂]
  have hrow : ∀ {V : Q.graph.Arc → γ.GCentre} {W : P.graph.Arc → γ.GCentre}
      (_ : (fun a => V (arcImage F a)) = W) {l : List (G × Q.graph.Arc)}
      {l' : List (G × P.graph.Arc)} (_ : l = l'.map (Prod.map id (arcImage F))),
      rowObj (Crossing.structure' hγ.anchor cr) V l =
        rowObj (Crossing.structure' hγ.anchor cr) W l' := by
    rintro V W rfl l l' rfl
    exact rowObj_map _ V _ l'
  have hmap : ∀ {V V' : Q.graph.Arc → γ.GCentre} {W W' : P.graph.Arc → γ.GCentre}
      (_ : (fun a => V (arcImage F a)) = W) (_ : (fun a => V' (arcImage F a)) = W')
      {φ : ℕ → ∀ a, V a ⟶ V' a} {ψ : ℕ → ∀ a, W a ⟶ W' a}
      (_ : ∀ n a, φ n (arcImage F a) ≍ ψ n a) {l : List (G × Q.graph.Arc)}
      {l' : List (G × P.graph.Arc)} (_ : l = l'.map (Prod.map id (arcImage F))),
      rowMap (Crossing.structure' hγ.anchor cr) l φ ≍
        rowMap (Crossing.structure' hγ.anchor cr) l' ψ := by
    rintro V V' W W' hV hV' φ ψ h l l' rfl
    exact (rowMap_map_heq _ _ l' φ).trans (rowMap_congr_heq _ hV hV' h l')
  obtain ⟨h₀, h₁, hh⟩ := F.hom_eq c
  refine heq_comp (hrow hslit (inputs_image F c)) (hrow hcol (inputs_image F c))
    (hrow hslit (outputs_image F c))
    (hmap hslit hcol (fun _ a => (chosen_restrictChoices hγ R dec F κ a).2.2.2) (inputs_image F c))
    (heq_comp (hrow hcol (inputs_image F c)) (hrow hcol (outputs_image F c))
      (hrow hslit (outputs_image F c)) ?_
      (hmap hcol hslit (fun _ a => (chosen_restrictChoices hγ R dec F κ a).2.2.1)
        (outputs_image F c)))
  exact (conj_eqToHom_iff_heq _ _ h₀ h₁.symm).1 hh

/-- **A coupon pairs as its image does.** -/
theorem couponPairing_image (χ : Q.bare.W → R.FinLabel E) (s : Q.bare.W → ℕ)
    (c : Fin P.graph.coupons) :
    couponPairing hγ R dec Q κ E hE χ s (F.index c) =
      couponPairing hγ R dec P (restrictChoices hγ R dec F κ) E hE' (χ ∘ i) (s ∘ i) c := by
  classical
  obtain ⟨h₁, h₂⟩ := slitLabels_image hγ R dec F κ E hE hE'
  have hrows : ∀ {l : List (G × Q.graph.Arc)} {l' : List (G × P.graph.Arc)},
      l = l'.map (Prod.map id (arcImage F)) →
      dualRow (upperIn hγ R dec Q κ E hE) (lowerIn hγ R dec Q κ E hE) (l.map (moveLabel 1)) =
        dualRow (upperIn hγ R dec P (restrictChoices hγ R dec F κ) E hE')
          (lowerIn hγ R dec P (restrictChoices hγ R dec F κ) E hE') (l'.map (moveLabel 1)) := by
    rintro l l' rfl
    rw [← h₁, ← h₂]
    simp only [dualRow, List.map_map]
    rfl
  simp only [couponPairing, firstSide_image F, lastSide_image F, sheetCells_image F,
    Function.comp_apply]
  exact segPairing_congr R.isRepresentative _ (hrows (inputs_image F c))
    (hrows (outputs_image F c))
    (rowMate_map_heq hγ R cr E _ _ (arcImage F) h₁ h₂ (inputs_image F c) (outputs_image F c)
      (couponHom_image hγ R dec F κ E hE hE' c)) _ _ _ _

end Coupon

end FurtherProofs.HQFTComparison

end
