import Canon.HigherCat.HomotopyRightKan.Witnesses.Criterion
import Canon.HigherCat.MonoidalFun.Sanity
import Canon.HigherFusion.Ribbon.Calculus
import Canon.HigherFusion.Ribbon.Calculus.Witnesses.NaturalFamilies
import Canon.HigherFusion.Ribbon.FixedPoint.Sanity
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.Lemmas.HigherFusion.Ribbon.CoherentInverse
import Canon.Lemmas.HigherFusion.Ribbon.DiscreteExtension
import Canon.Lemmas.HigherFusion.Ribbon.Examples.FreeLabels
import Canon.Lemmas.HigherFusion.Ribbon.Examples.StrandCount

/-!
# Tests of graphical calculi

A complete ribbon category carries the calculus of its underlying category, so the point and the
twice delooped integers have one.  Pictures without strands join the cells, so a calculus forces
the two ends of an arrow in a delooping direction to agree: the category with two objects and one
arrow between them, placed in the first direction, has none.  Nor have the free groups on the
labellings of the integers, although they are functorial in framed pictures: a calculus into sets
has no more natural families for the operators than values.  Nor are the values of the flagged
category one, as strands counted without signs are natural for operators and not for pictures.
A calculus is the homotopy right Kan extension of the values of the category, exhibited by its
comparison, and any two calculi have equivalent values.  Calculi are just the diagrams that a natural
transformation exhibits as the extension of a weakly equivalent replacement of the values.
A calculus agrees with its category on cells and extends from representables to their sums.
-/

namespace HigherFusion.Calculus.Sanity

open CategoryTheory Simplicial Opposite HigherBord HigherCat MonoidalCategory FurtherTheory

noncomputable section

/-- The levels of an extension to rotated pictures are Kan. -/
theorem kanComplex_ribbon (C : RotatedPictureExtension) (k : (Fin 3 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (C.Y.obj k) :=
  C.isPresentation.1.1.kanComplex_obj 0 k.unop

/-- A calculus is the homotopy right Kan extension of the values of the triple simplicial space,
not only of its own restriction: its comparison exhibits it so, as a map into the cobar resolution
of the values, which is weakly equivalent to them. -/
theorem exhibits_values {Y : NUpleSimplicialSpace.{0} 3} (hY : ∀ k, SSet.KanComplex (Y.obj k))
    (Γ : FramedPictureKanExtension Y) :
    IsHomotopyRightKanExtension BoxCell.toFramed (cobar.transpose Γ.comparison) :=
  (isHomotopyRightKanExtension_transpose_iff (f := BoxCell.toFramed) (G := Γ.G)
    (V := BoxCell.toIndex.op ⋙ Y) Γ.kanComplex (fun _ => hY _) Γ.isWeakEquivalence_comparison).2
    ((isHomotopyRightKanExtension_id_iff Γ.kanComplex).1 Γ.isRightKanExtension)

/-- A strict comparison exhibits the calculus as the homotopy right Kan extension of the values as
it stands. -/
theorem exhibits_values_of_strict {Y : NUpleSimplicialSpace.{0} 3}
    (hY : ∀ k, SSet.KanComplex (Y.obj k)) (Γ : FramedPictureKanExtension Y)
    (η : BoxCell.toFramed.op ⋙ Γ.G ⟶ BoxCell.toIndex.op ⋙ Y)
    (h : Γ.comparison = coherentNat.ofNatTrans η) :
    IsHomotopyRightKanExtension BoxCell.toFramed η := by
  refine (isHomotopyRightKanExtension_transpose_ofNatTrans_iff (V := BoxCell.toIndex.op ⋙ Y)
    (fun _ => hY _) η).1 ?_
  rw [← h]
  exact exhibits_values hY Γ

/-- **Calculi in the words of A.2.8.**  For a triple simplicial space `Y` of Kan complexes a diagram
`G` of Kan complexes is a calculus exactly when the values of `Y` have a weakly equivalent
replacement `F` and a natural transformation from the restriction of `G` to `F` that is a weak
equivalence, so that `G` extends the values, and exhibits `G` as the homotopy right Kan extension of
`F`. -/
theorem exists_eq_iff_exists_replacement {Y : NUpleSimplicialSpace.{0} 3}
    (hY : ∀ k, SSet.KanComplex (Y.obj k)) (G : FramedPictureCellᵒᵖ ⥤ SSet.{0}) :
    (∃ Γ : FramedPictureKanExtension Y, Γ.G = G) ↔ (∀ J, SSet.KanComplex (G.obj J)) ∧
      ∃ (F : BoxCellᵒᵖ ⥤ SSet.{0}) (w : BoxCell.toIndex.op ⋙ Y ⟶ F)
        (η : BoxCell.toFramed.op ⋙ G ⟶ F), (∀ J, SSet.KanComplex (F.obj J)) ∧
          (∀ J, IsWeakEquivalence (w.app J)) ∧ (∀ J, IsWeakEquivalence (η.app J)) ∧
            IsHomotopyRightKanExtension BoxCell.toFramed η := by
  constructor
  · rintro ⟨Γ, rfl⟩
    exact ⟨Γ.kanComplex, _, cobar.unit _, cobar.transpose Γ.comparison,
      kanComplex_cobar fun _ => hY _, cobar.isWeakEquivalence_unit_app _,
      (forall_isWeakEquivalence_component_iff _).1 Γ.isWeakEquivalence_comparison,
      exhibits_values hY Γ⟩
  · rintro ⟨hG, F, w, η, hF, hw, hη, h⟩
    obtain ⟨c, hc⟩ := (coherentNat.isWeakEquivalence_postcomp_of_levelwise
      (BoxCell.toFramed.op ⋙ G) hw (fun _ => hY _) hF).bijective_mapπ₀.2
        (SSet.π₀.mk (coherentNat.ofNatTrans η))
    obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
    rw [SSet.mapπ₀_mk] at hc
    refine ⟨⟨G, hG, v, fun J => (hw J).of_comp_right ?_,
      (isHomotopyRightKanExtension_id_iff hG).2 fun K => ?_⟩, rfl⟩
    · have h1 := coherentNat.homotopyClass_component_eq hc.symm J
      rw [coherentNat.component_ofNatTrans] at h1
      exact (hη J).of_homotopyClass_eq h1
    · exact (coherentNat.isWeakEquivalence_postcomp_of_levelwise _ hη (fun _ => hG _)
        hF).of_comp_right ((isHomotopyRightKanExtension_iff hF η).1 h K)

/-- The values of a triple simplicial space determine a calculus: any two have weakly equivalent
values, the coherent transformations out of the framed pictures into a cell, on the operators, to
the values. -/
theorem values_unique {Y : NUpleSimplicialSpace.{0} 3} (hY : ∀ k, SSet.KanComplex (Y.obj k))
    (Γ Γ' : FramedPictureKanExtension Y) (K : FramedPictureCell) :
    ∃ (S : SSet.{0}) (w : Γ.G.obj (op K) ⟶ S) (w' : Γ'.G.obj (op K) ⟶ S),
      IsWeakEquivalence w ∧ IsWeakEquivalence w' := by
  have key : ∀ Γ : FramedPictureKanExtension Y, ∃ w : Γ.G.obj (op K) ⟶ coherentNat
      (BoxCell.toFramed.op ⋙ yoneda.obj K ⋙ SimplicialObject.const Type)
      (cobar (BoxCell.toIndex.op ⋙ Y)), IsWeakEquivalence w := fun Γ => by
    have hs : IsWeakEquivalence ((identityPicture K).coherentNatSection Γ.G) :=
      ((identityPicture K).isWeakEquivalence_evalAt Γ.G).of_comp_right
        ((identityPicture K).coherentNatSection_evalAt Γ.G ▸ isWeakEquivalence_id _)
    have hr := (isHomotopyRightKanExtension_iff (f := BoxCell.toFramed) (G := Γ.G)
      (kanComplex_cobar (H := BoxCell.toIndex.op ⋙ Y) fun _ => hY _)
      (cobar.transpose Γ.comparison)).1 (exhibits_values hY Γ) K
    exact ⟨_, hs.comp hr⟩
  obtain ⟨w, hw⟩ := key Γ
  obtain ⟨w', hw'⟩ := key Γ'
  exact ⟨_, w, w', hw, hw'⟩

/-- The extension property, read on every framed picture. -/
theorem isWeakEquivalence_reindex {Y : NUpleSimplicialSpace.{0} 3} (Γ : FramedPictureKanExtension Y)
    (K : FramedPictureCell) :
    IsWeakEquivalence (coherentNat.reindex BoxCell.toFramed.op
      (yoneda.obj K ⋙ SimplicialObject.const Type) Γ.G) :=
  (isHomotopyRightKanExtension_id_iff Γ.kanComplex).1 Γ.isRightKanExtension K

/-- A complete ribbon category restricts to a calculus of its underlying category. -/
theorem exists_of_isFixedPoint {C : RotatedPictureExtension} (hC : C.IsFixedPoint) :
    ∃ Γ : FramedPictureKanExtension C.Y, Γ.G = FramedPictureCell.incl.op ⋙ C.G :=
  ⟨⟨FramedPictureCell.incl.op ⋙ C.G, fun _ => C.kanComplex _, C.comparison,
    C.isWeakEquivalence_comparison, hC.isRightKanExtension⟩, rfl⟩

/-- A complete ribbon category has a calculus. -/
theorem nonempty_of_isFixedPoint {C : RotatedPictureExtension} (hC : C.IsFixedPoint) :
    Nonempty (FramedPictureKanExtension C.Y) :=
  let ⟨Γ, _⟩ := exists_of_isFixedPoint hC
  ⟨Γ⟩

/-- Conversely, completeness is a calculus inside the values on all pictures. -/
theorem isFixedPoint_iff (C : RotatedPictureExtension) :
    C.IsFixedPoint ↔ IsKMonoidal 2 0 C.Y ∧ HasAdjoints C.Y ∧
      ∃ Γ : FramedPictureKanExtension C.Y, Γ.G = FramedPictureCell.incl.op ⋙ C.G := by
  refine ⟨fun hC => ⟨hC.isKMonoidal, hC.hasAdjoints, exists_of_isFixedPoint hC⟩, ?_⟩
  rintro ⟨h1, h2, Γ, hG⟩
  exact .of_reindex h1 h2 fun K => hG ▸ isWeakEquivalence_reindex Γ K

/-- The point has a calculus. -/
theorem nonempty_point : Nonempty (FramedPictureKanExtension Category.Sanity.pointY) :=
  nonempty_of_isFixedPoint FixedPoint.Sanity.isFixedPoint_pointRibbon

/-- The twice delooped integers, with their many objects, have a calculus. -/
theorem nonempty_integers : Nonempty (FramedPictureKanExtension (GroupExample.category ℤ)) :=
  nonempty_of_isFixedPoint (C := GroupExample.ribbon ℤ) GroupExample.isFixedPoint_ribbon

/-- On the standard cell of a multi-index the values are those of the category. -/
theorem exists_standard_equivalence {Y : NUpleSimplicialSpace.{0} 3} (Γ : FramedPictureKanExtension Y)
    (k : Fin 3 → SimplexCategory) :
    ∃ f : Γ.G.obj (op (FramedPictureCell.mk (Cell.standard fun i => (k i).len))) ⟶ Y.obj (op k),
      IsWeakEquivalence f :=
  ⟨coherentNat.component Γ.comparison (op (Cell.standard fun i => (k i).len)),
    Γ.isWeakEquivalence_comparison _⟩

/-- Restriction to the operators loses nothing out of the pictures into two cells. -/
theorem isWeakEquivalence_reindex_two {Y : NUpleSimplicialSpace.{0} 3}
    (Γ : FramedPictureKanExtension Y) (K L : FramedPictureCell) :
    IsWeakEquivalence (coherentNat.reindex BoxCell.toFramed.op
      (pairSum (yoneda.obj K) (yoneda.obj L) ⋙ SimplicialObject.const Type) Γ.G) :=
  isWeakEquivalence_reindex_sum _ Γ.kanComplex (isWeakEquivalence_reindex Γ K)
    (isWeakEquivalence_reindex Γ L)

/-- The flagged category of the integers extends to framed pictures by its signed fluxes, but
this is no calculus: agreeing with the category on cells is not enough. -/
theorem ne_flagged (Γ : FramedPictureKanExtension (FlaggedExample.category ℤ)) :
    Γ.G ≠ FramedPictureCell.incl.op ⋙ (FlaggedExample.ribbon ℤ).G := fun h =>
  FlaggedExample.not_isWeakEquivalence_reindex
    (h ▸ isWeakEquivalence_reindex Γ (FramedPictureCell.mk FlaggedExample.pointBox))

/-- The values are spaces: a calculus of the point does not take the interval as its value. -/
theorem ne_interval (Γ : FramedPictureKanExtension ((Functor.const _).obj (𝟙_ SSet.{0}))) :
    Γ.G ≠ (Functor.const _).obj (Δ[1] : SSet.{0}) := fun h =>
  not_kanComplex_stdSimplex_one (by
    have := Γ.kanComplex (op (FramedPictureCell.mk (Cell.standard fun _ => 0)))
    rwa [h] at this)

/-- Two objects and one arrow between them, placed in the first direction. -/
def arrowY : NUpleSimplicialSpace.{0} 3 :=
  (Pi.eval (fun _ => SimplexCategory) (0 : Fin 3)).op ⋙ yoneda.obj ⦋1⦌ ⋙ discrete

/-- The cell with the single interval `[4 j - 3, 4 j - 1]` in the first direction. -/
def endCell (j : Fin 2) : Cell :=
  ⟨0, fun _ => 0, fun i =>
    { a := fun _ _ => (if i = 0 then 4 * ((j : ℕ) : ℝ) else 0) - 3
      b := fun _ _ => (if i = 0 then 4 * ((j : ℕ) : ℝ) else 0) - 1
      smooth_a := fun _ => ExtSimplex.isSmooth_const _
      smooth_b := fun _ => ExtSimplex.isSmooth_const _
      lt := fun _ _ => by linarith
      a_mono := fun _ _ _ _ => le_rfl
      b_mono := fun _ _ _ _ => le_rfl },
    fun _ p p' h _ => absurd h (by simp [Subsingleton.elim (α := Fin 1) p p'])⟩

/-- The cell with the single interval `[-3, 3]` in the first direction. -/
def wideCell : Cell :=
  ⟨0, fun _ => 0, fun i =>
    { a := fun _ _ => -3
      b := fun _ _ => if i = 0 then 3 else -1
      smooth_a := fun _ => ExtSimplex.isSmooth_const _
      smooth_b := fun _ => ExtSimplex.isSmooth_const _
      lt := fun _ _ => by split_ifs <;> norm_num
      a_mono := fun _ _ _ _ => le_rfl
      b_mono := fun _ _ _ _ => le_rfl },
    fun _ p p' h _ => absurd h (by simp [Subsingleton.elim (α := Fin 1) p p'])⟩

/-- The cell of one arrow in the first direction. -/
def arrowCell : Cell :=
  Cell.standard ![1, 0, 0]

/-- A cell with one interval in the second direction has no room for strands. -/
theorem tubeSpace_eq_empty {J : Cell} (h : J.len 1 = 0) : J.tubeSpace = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun x hx => hx.2.2 ⟨0, (hx.1 1).1.le,
    (hx.1 1).2.le.trans_eq (congrArg (fun p => (J.I 1).b p x.2) (Fin.ext (by simpa using h)))⟩

/-- Out of a cell without room into a cell over the point there is at most one framed picture. -/
theorem framed_eq_of_empty {J K : FramedPictureCell} (hJ : J.cell.tubeSpace = ∅)
    (hK : K.cell.dim = 0) (f g : J ⟶ K) : f = g := by
  have hp : f.1.tube.param = g.1.tube.param := OrderHom.ext _ _ (funext fun _ => Fin.ext (by
    have := (f.1.tube.param ‹_›).2
    have := (g.1.tube.param ‹_›).2
    omega))
  have hU : ∀ h : J ⟶ K, ∀ x, x ∉ h.1.tube.U := fun h x hx => by
    simpa [hJ] using h.1.tube.subset hx
  refine Subtype.ext (Picture.ext (TubeMap.ext hp
    ((Set.eq_empty_iff_forall_notMem.2 (hU f)).trans (Set.eq_empty_iff_forall_notMem.2 (hU g)).symm)
    (funext fun x => (f.1.tube.eq_zero x (hU f x)).trans (g.1.tube.eq_zero x (hU g x)).symm))
    (f.2.trans g.2.symm) (funext fun x => funext fun t =>
      (f.1.frame_eq_zero x (hU f x) t).trans (g.1.frame_eq_zero x (hU g x) t).symm))

/-- There is an empty picture between any two cells. -/
theorem nonempty_hom (J K : FramedPictureCell) :
    Nonempty (J ⟶ K) := by
  let p : Fin (J.cell.dim + 1) →o Fin (K.cell.dim + 1) := OrderHom.const _ 0
  have ht : IsTubeMap J.cell K.cell p ∅ 0 := by
    dsimp only [IsTubeMap]
    exact ⟨isOpen_empty, Set.empty_subset _, fun _ _ => rfl, fun _ h => h.elim,
      contDiffOn_const.mono fun _ h => h, fun _ h => h.elim, fun _ h => h.elim,
      fun _ h => h.elim, fun _ h => h.elim,
      fun L _ _ => ⟨∅, Set.empty_subset _, isCompact_empty, fun _ h => h.elim⟩,
      fun L _ _ W _ _ => by simp⟩
  exact ⟨⟨⟨(⟨(p, ∅, 0), ht⟩, 1, fun _ _ => 0), fun _ _ _ => rfl, continuousOn_const,
    fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩, rfl⟩⟩

/-- The category with two objects and one arrow between them in the first direction has no
calculus: pictures without strands would identify the two objects. -/
theorem isEmpty_arrowY : IsEmpty (FramedPictureKanExtension arrowY) := by
  refine ⟨fun Γ => ?_⟩
  let opJ : ∀ j : Fin 2, @Quiver.Hom BoxCell _ (endCell j) arrowCell := fun j =>
    ⟨(OrderHom.id, fun i => OrderHom.const _ ⟨if i = 0 then (j : ℕ) else 0, by
      change _ < (![1, 0, 0] : Fin 3 → ℕ) i + 1
      have := j.2
      fin_cases i <;> simp
      omega⟩), fun i p s => by
      change 4 * (((if i = 0 then (j : ℕ) else 0) : ℕ) : ℝ) - 3 ≤
          (if i = 0 then 4 * ((j : ℕ) : ℝ) else 0) - 3 ∧
        (if i = 0 then 4 * ((j : ℕ) : ℝ) else 0) - 1 ≤
          4 * (((if i = 0 then (j : ℕ) else 0) : ℕ) : ℝ) - 1
      split_ifs <;> simp⟩
  let uJ : ∀ j : Fin 2, @Quiver.Hom BoxCell _ (endCell j) wideCell := fun j =>
    ⟨(OrderHom.id, fun i => OrderHom.id), fun i p s => by
      have : ((j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 j.2
      have h0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
      change (-3 : ℝ) ≤ (if i = 0 then 4 * ((j : ℕ) : ℝ) else 0) - 3 ∧
        (if i = 0 then 4 * ((j : ℕ) : ℝ) else 0) - 1 ≤ (if i = 0 then (3 : ℝ) else -1)
      split_ifs <;> constructor <;> linarith⟩
  obtain ⟨e⟩ := nonempty_hom (FramedPictureCell.mk wideCell)
    (FramedPictureCell.mk arrowCell)
  have hc : ∀ j, BoxCell.toFramed.map (opJ j) = BoxCell.toFramed.map (uJ j) ≫ e := fun j =>
    framed_eq_of_empty (tubeSpace_eq_empty rfl) rfl _ _
  let φ := Γ.comparison
  let val : ∀ J : BoxCell, (Γ.G.obj (op (BoxCell.toFramed.obj J))) _⦋0⦌ →
      ((BoxCell.toIndex.obj J) 0 ⟶ ⦋1⦌) := fun J x =>
    SSet.yonedaEquiv (φ.1.evalAt (op J) x)
  have hnat : ∀ {J K : BoxCell} (g : J ⟶ K) (x : (Γ.G.obj (op (BoxCell.toFramed.obj K))) _⦋0⦌),
      val J ((Γ.G.map (BoxCell.toFramed.map g).op).app (op ⦋0⦌) x) =
        BoxCell.toIndex.map g 0 ≫ val K x := fun {J K} g x =>
    (congrArg SSet.yonedaEquiv (φ.2.evalAt_map g.op (hasConstantPaths_discrete _) x)).trans
      (SSet.yonedaEquiv_comp _ _)
  obtain ⟨x, hx⟩ : ∃ x, val arrowCell x = SimplexCategory.Hom.mk
      (⟨fun p => ⟨p, p.2⟩, fun _ _ h => h⟩ : Fin (1 + 1) →o Fin (1 + 1)) := by
    obtain ⟨c, hc'⟩ := (Γ.isWeakEquivalence_comparison (op arrowCell)).bijective_mapπ₀.2
      (SSet.π₀.mk (X := (BoxCell.toIndex.op ⋙ arrowY).obj (op arrowCell))
        (SimplexCategory.Hom.mk
          (⟨fun p => ⟨p, p.2⟩, fun _ _ h => h⟩ : Fin (1 + 1) →o Fin (1 + 1))))
    induction c with | _ x
    rw [SSet.mapπ₀_mk, MonoidalFunSanity.component_app_eq_evalAt_app] at hc'
    exact ⟨x, congrArg (discreteHomEquiv (𝟙 _)) hc'⟩
  let z := val wideCell ((Γ.G.map e.op).app (op ⦋0⦌) x)
  have hz : ∀ j, BoxCell.toIndex.map (opJ j) 0 ≫ val arrowCell x =
      BoxCell.toIndex.map (uJ j) 0 ≫ z := fun j => by
    refine ((hnat (opJ j) x).symm.trans (congrArg (val (endCell j)) ?_)).trans (hnat (uJ j) _)
    rw [hc j]
    exact ConcreteCategory.congr_hom (congrArg (fun f => NatTrans.app f (op ⦋0⦌))
      (Γ.G.map_comp e.op (BoxCell.toFramed.map (uJ j)).op)) x
  have h0 := congrArg (fun f => ((SimplexCategory.Hom.toOrderHom f) 0 : ℕ)) (hz 0)
  have h1 := congrArg (fun f => ((SimplexCategory.Hom.toOrderHom f) 0 : ℕ)) (hz 1)
  rw [hx] at h0 h1
  exact Nat.zero_ne_one (h0.trans h1.symm)

/-- Right Kan extending need not extend: the category with one arrow has a homotopy right Kan
extension to framed pictures, by its natural families, but no calculus. -/
theorem exists_rightKan_of_arrowY :
    ∃ (G : FramedPictureCellᵒᵖ ⥤ SSet.{0})
      (η : BoxCell.toFramed.op ⋙ G ⟶ BoxCell.toIndex.op ⋙ arrowY),
      (∀ J, SSet.KanComplex (G.obj J)) ∧
        IsHomotopyRightKanExtension BoxCell.toFramed η ∧
        IsEmpty (FramedPictureKanExtension arrowY) := by
  let W := BoxCell.toIndex.op ⋙ (Pi.eval (fun _ => SimplexCategory) (0 : Fin 3)).op ⋙ yoneda.obj ⦋1⦌
  exact ⟨naturalFamilies W ⋙ discrete, Functor.whiskerRight (valueAtIdentity W) discrete,
    fun _ => discrete_kanComplex _, isRightKanExtension_naturalFamilies W, isEmpty_arrowY⟩

/-- Into levels that are sets, a family of values on the framed pictures into a cell that is
natural for the operators is determined at the identity picture. -/
theorem natTrans_ext_at_id {V : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type}
    (Γ : FramedPictureKanExtension (V ⋙ discrete)) (K : BoxCell)
    (θ θ' : BoxCell.toFramed.op ⋙ yoneda.obj (BoxCell.toFramed.obj K) ⟶ BoxCell.toIndex.op ⋙ V)
    (h : θ.app (op K) (𝟙 (BoxCell.toFramed.obj K)) = θ'.app (op K) (𝟙 (BoxCell.toFramed.obj K))) :
    θ = θ' :=
  natTrans_ext_of_isWeakEquivalence_reindex (V := BoxCell.toIndex.op ⋙ V) BoxCell.toFramed.op
    Γ.kanComplex Γ.comparison
    Γ.isWeakEquivalence_comparison (P := yoneda.obj (BoxCell.toFramed.obj K)) (k := op K)
    (w := { elt := 𝟙 (BoxCell.toFramed.obj K)
            arrow := fun p => p.op
            map_arrow := fun p => Category.comp_id p
            arrow_map := fun f => congrArg Quiver.Hom.op (Category.comp_id f.unop) })
    (isWeakEquivalence_reindex Γ _) θ θ' h

/-- For levels that are sets the calculus is the right Kan extension of sets: every cell `K` has
one component of values for each natural family, for the operators, of values at the framed
pictures into `K`; the family of a value gives at a picture the comparison of its restriction. -/
theorem values_eq_natural_families {V : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type}
    (Γ : FramedPictureKanExtension (V ⋙ discrete)) (K : FramedPictureCell) :
    ∃ θ : (Γ.G.obj (op K)) _⦋0⦌ →
        (BoxCell.toFramed.op ⋙ yoneda.obj K ⟶ BoxCell.toIndex.op ⋙ V),
      (∀ x y, SSet.π₀.mk x = SSet.π₀.mk y ↔ θ x = θ y) ∧ (∀ f, ∃ x, θ x = f) ∧
        ∀ x (J : BoxCell) (g : BoxCell.toFramed.obj J ⟶ K), (θ x).app (op J) g =
          (coherentNat.component Γ.comparison (op J)).app (op ⦋0⦌)
            ((Γ.G.map g.op).app (op ⦋0⦌) x) := by
  let J₀ : BoxCell := K.cell
  let w : UniversalElement (yoneda.obj K) (BoxCell.toFramed.op.obj (op J₀)) :=
    { elt := 𝟙 K
      arrow := fun p => p.op
      map_arrow := fun p => Category.comp_id p
      arrow_map := fun f => congrArg Quiver.Hom.op (Category.comp_id f.unop) }
  obtain ⟨h₁, h₂⟩ := exists_valuesAt_eq_and_iff (V := BoxCell.toIndex.op ⋙ V) BoxCell.toFramed.op
    Γ.kanComplex Γ.comparison Γ.isWeakEquivalence_comparison w
    (isWeakEquivalence_reindex Γ K)
  exact ⟨valuesAt (V := BoxCell.toIndex.op ⋙ V) BoxCell.toFramed.op Γ.comparison w, h₁, h₂,
    fun x J g => rfl⟩

/-- The free abelian groups on the labellings of the twice delooped integers have values on
framed pictures that are theirs on operators, and yet they have no calculus. -/
theorem isEmpty_freeLabels : IsEmpty (FramedPictureKanExtension FreeLabels.levels) := by
  obtain ⟨θ, θ', h, hne⟩ := FreeLabels.exists_ne_operators
  exact ⟨fun Γ => hne (natTrans_ext_at_id (V := FreeLabels.gridLabels ⋙ FreeLabels.freeType) Γ
    (show BoxCell from square 0) θ θ' h)⟩

/-- The values of a calculus of the twice delooped integers on the cell of one gap have more
than one component. -/
theorem exists_distinct_values (Γ : FramedPictureKanExtension (GroupExample.category ℤ)) :
    ∃ x y : (Γ.G.obj (op (FramedPictureCell.mk (Cell.standard ![1, 1, 0])))) _⦋0⦌,
      SSet.π₀.mk x ≠ SSet.π₀.mk y := by
  have hlen : (fun i : Fin 2 => ⦋(Cell.standard ![1, 1, 0]).len i.castSucc⦌) = fun _ => ⦋1⦌ :=
    funext fun i => by fin_cases i <;> rfl
  obtain ⟨a, b, hab⟩ : ∃ a b : (barSet 2 ℤ).obj (op fun i : Fin 2 =>
      ⦋(Cell.standard ![1, 1, 0]).len i.castSucc⦌), a ≠ b := by
    rw [hlen]
    exact ⟨_, _, (barSet.cubeEquiv (k := 2) (A := ℤ)).symm.injective.ne zero_ne_one⟩
  have hs := (Γ.isWeakEquivalence_comparison (op (Cell.standard ![1, 1, 0]))).bijective_mapπ₀.2
  obtain ⟨z, hz⟩ := hs (SSet.π₀.mk a)
  obtain ⟨z', hz'⟩ := hs (SSet.π₀.mk b)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective z
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective z'
  refine ⟨x, y, fun hxy => hab ?_⟩
  exact congrArg (discreteHomEquiv (𝟙 _))
    ((hz.symm.trans (congrArg _ hxy)).trans hz')

end

end HigherFusion.Calculus.Sanity
