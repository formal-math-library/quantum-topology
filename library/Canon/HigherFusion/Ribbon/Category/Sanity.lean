import Canon.HigherCat.Adjoints.Sanity
import Canon.HigherCat.KMonoidal.Sanity
import Canon.HigherFusion.Ribbon.Category.Witnesses.CongruentFlags
import Canon.HigherFusion.Ribbon.Picture.Sanity
import Canon.Lemmas.Bordism.Higher.TrivialFixedPoint
import Canon.Lemmas.FurtherTheory.CoherentComponents
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.HigherFusion.Ribbon.Examples.FlaggedExample
import Canon.Lemmas.HigherFusion.Ribbon.Examples.GroupExample

/-!
# Tests of the cells with operators and of ribbon categories

Operators may move intervals into larger ones and several into one, and may not move an interval out
of the one of its image.  Their pictures are inclusions with constant frames and no rotation, which
determine the operators and are not all pictures.  The category with one object and one morphism and
the twice delooped group of the integers are flagged ribbon categories, the second with more than
one object; in a flagged ribbon category the pictures that only turn the frames act by isomorphisms
and carry framed pictures to framed ones; in every one the values of the cells with the same
intervals in the standard places are those of the underlying category, and two points without arrows
are the underlying category of none.  Connectedness in one direction gives it in the other, the
values on a delooping are connected Kan complexes, operators act on components through their maps of
intervals alone, in some the objects are not all equivalent, some are not complete, and to one of
these no complete one has a Dwyer–Kan equivalence.
-/

namespace HigherFusion.Category.Sanity

open CategoryTheory Simplicial Opposite HigherBord HigherCat MonoidalCategory

noncomputable section

/-- The cell with two intervals `[-3, -5/2]` and `[-3/2, -1]` in every direction. -/
def twoInside : Cell :=
  ⟨0, fun _ => 1, fun _ =>
    { a := fun j _ => 3 / 2 * ((j : ℕ) : ℝ) - 3
      b := fun j _ => 3 / 2 * ((j : ℕ) : ℝ) - 5 / 2
      smooth_a := fun _ => ExtSimplex.isSmooth_const _
      smooth_b := fun _ => ExtSimplex.isSmooth_const _
      lt := fun _ _ => by linarith
      a_mono := fun _ _ h _ => by gcongr; exact h
      b_mono := fun _ _ h _ => by gcongr; exact h }, fun i j j' h s => by
    have h' : ((j : ℕ) : ℝ) + 1 ≤ ((j' : ℕ) : ℝ) := by exact_mod_cast h
    dsimp only
    linarith⟩

/-- The cell with the interval `[-3, -1]` in every direction. -/
def oneInterval : Cell :=
  Cell.standard fun _ => 0

/-- Two intervals inside one: an operator that is a degeneracy. -/
theorem exists_degeneracy :
    ∃ e : @Quiver.Hom BoxCell _ twoInside oneInterval,
      ∀ i, (BoxCell.toIndex.map e i).toOrderHom 0 = (BoxCell.toIndex.map e i).toOrderHom 1 := by
  refine ⟨⟨(OrderHom.id, fun _ => OrderHom.const _ 0), fun i j s => ?_⟩, fun _ => rfl⟩
  have h0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : ((j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 j.2
  change 4 * (((0 : Fin 1) : ℕ) : ℝ) - 3 ≤ 3 / 2 * ((j : ℕ) : ℝ) - 3 ∧
    3 / 2 * ((j : ℕ) : ℝ) - 5 / 2 ≤ 4 * (((0 : Fin 1) : ℕ) : ℝ) - 1
  rw [Fin.val_zero, Nat.cast_zero]
  constructor <;> linarith

/-- The cell with two standard intervals in each of the first two directions, so with a gap round
`0`, and the two intervals `[-3, -5/2]` and `[-3/2, -1]` in the third. -/
def twoBeads : Cell :=
  ⟨0, fun _ => 1,
    ![HigherTangle.standardIntervals 1 0, HigherTangle.standardIntervals 1 0, twoInside.I 2],
    fun i j j' h s => by
      fin_cases i
      · exact (Cell.standard fun _ => 1).separated 0 h s
      · exact (Cell.standard fun _ => 1).separated 1 h s
      · exact twoInside.separated 2 h s⟩

/-- No operator carries the second standard interval `[1, 3]` into the first `[-3, -1]`. -/
theorem isEmpty_standard_hom :
    IsEmpty (@Quiver.Hom BoxCell _ (Cell.standard fun _ => 1) oneInterval) := by
  refine ⟨fun e => ?_⟩
  have h := (e.2 0 (Fin.last 1) (ExtSimplex.vertex 0)).2
  have hv : ((e.1.2 0 (Fin.last 1) : Fin _) : ℕ) = 0 :=
    Nat.lt_one_iff.1 (e.1.2 0 (Fin.last 1)).2
  change 4 * (((Fin.last 1 : Fin 2) : ℕ) : ℝ) - 1 ≤ 4 * (((e.1.2 0 (Fin.last 1)) : ℕ) : ℝ) - 1 at h
  rw [hv] at h
  norm_num [Fin.val_last] at h

/-- The picture of an operator has no rotation, keeps the points and has the constant frame. -/
theorem toFramed_map {J K : BoxCell} (e : J ⟶ K) (x : SpacePoint J.cell.dim)
    (hx : x ∈ (Picture.tube (BoxCell.toPicture.map e)).U) (t : unitInterval) :
    Picture.rot (BoxCell.toPicture.map e) = 1 ∧
      (Picture.tube (BoxCell.toPicture.map e)).ψ x = x.1 ∧
      Picture.frame (BoxCell.toPicture.map e) x t = 1 :=
  ⟨rfl, Set.indicator_of_mem (s := (Picture.tube (BoxCell.toPicture.map e)).U) hx Prod.fst,
    congrFun (Set.indicator_of_mem (s := (Picture.tube (BoxCell.toPicture.map e)).U) hx
      (1 : SpacePoint J.cell.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ)) t⟩

/-- An operator is determined by its picture: the interval containing an interval is unique, as
the intervals of a cell do not meet. -/
theorem faithful_toPicture : BoxCell.toPicture.Faithful := by
  refine ⟨fun {J K} {e e'} h => ?_⟩
  have hp : e.1.1 = e'.1.1 := congrArg (fun f : Picture J.cell K.cell => f.tube.param) h
  refine Subtype.ext (Prod.ext hp (funext fun i => OrderHom.ext _ _ (funext fun j => ?_)))
  let s : ExtSimplex J.cell.dim := ExtSimplex.vertex 0
  obtain ⟨h1, h2⟩ := e.2 i j s
  obtain ⟨h1', h2'⟩ := e'.2 i j s
  rw [← hp] at h1' h2'
  have hlt := (J.cell.I i).lt j s
  rcases lt_trichotomy (e.1.2 i j) (e'.1.2 i j) with h' | h' | h'
  · have := K.cell.separated i h' (ExtSimplex.map e.1.1 s)
    linarith
  · exact h'
  · have := K.cell.separated i h' (ExtSimplex.map e.1.1 s)
    linarith

open Picture.Sanity in
/-- Not every picture is one of an operator: the straight strand with its frame turned by a half
turn is none. -/
theorem exists_picture_ne_toPicture :
    ∃ f : Picture Tube.Sanity.onePoint Tube.Sanity.onePoint,
      ∀ e : @Quiver.Hom BoxCell _ Tube.Sanity.onePoint Tube.Sanity.onePoint,
        BoxCell.toPicture.map e ≠ f := by
  obtain ⟨f, -, hf⟩ := exists_picture_halfTurn
  refine ⟨f, fun e he => ?_⟩
  have h1 : halfTurn = 1 := (hf (ExtSimplex.vertex 0)).symm.trans (by rw [← he]; rfl)
  have h2 := congrArg (fun g => rotationMatrix g 0 0) h1
  change (-1 : ℝ) = 1 at h2
  norm_num at h2

/-- A degeneracy as a picture: an operator takes the cell with two intervals in the third
direction to the standard cell with one; its tube contains the points of the strand over the middles
of both intervals, fixes them, and so carries both intervals into the one interval of the target. -/
theorem exists_toPicture_degeneracy :
    ∃ e : @Quiver.Hom BoxCell _ twoBeads (Cell.standard ![1, 1, 0]),
      ∀ h ∈ ({-11 / 4, -5 / 4} : Set ℝ),
        ((![0, 0, h], ExtSimplex.vertex 0) : SpacePoint twoBeads.dim) ∈
            (Picture.tube (BoxCell.toPicture.map e)).U ∧
          (Cell.standard ![1, 1, 0]).InSlab 2
            ((Picture.tube (BoxCell.toPicture.map e)).ψ (![0, 0, h], ExtSimplex.vertex 0),
              ExtSimplex.vertex 0) := by
  refine ⟨⟨(OrderHom.id, fun i => match i with
    | 0 => OrderHom.id
    | 1 => OrderHom.id
    | 2 => OrderHom.const _ (0 : Fin 1)), fun i j s => ?_⟩, fun h hh => ?_⟩
  · fin_cases i
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨le_rfl, le_rfl⟩
    · have h0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1 : ((j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 j.2
      change 4 * (((0 : Fin 1) : ℕ) : ℝ) - 3 ≤ 3 / 2 * ((j : ℕ) : ℝ) - 3 ∧
        3 / 2 * ((j : ℕ) : ℝ) - 5 / 2 ≤ 4 * (((0 : Fin 1) : ℕ) : ℝ) - 1
      rw [Fin.val_zero, Nat.cast_zero]
      constructor <;> linarith
  · have hh' : h = -11 / 4 ∨ h = -5 / 4 := hh
    have hz : (-3 : ℝ) < h ∧ h < -1 := by rcases hh' with rfl | rfl <;> norm_num
    have hK : ((![0, 0, h], ExtSimplex.vertex 0) : SpacePoint 0) ∈
        (Cell.standard ![1, 1, 0]).tubeSpace := by
      refine ⟨fun i => ?_, ?_, ?_⟩
      · fin_cases i
        · change 4 * ((0 : ℕ) : ℝ) - 3 < 0 ∧ 0 < 4 * ((1 : ℕ) : ℝ) - 1
          norm_num
        · change 4 * ((0 : ℕ) : ℝ) - 3 < 0 ∧ 0 < 4 * ((1 : ℕ) : ℝ) - 1
          norm_num
        · change 4 * ((0 : ℕ) : ℝ) - 3 < h ∧ h < 4 * ((0 : ℕ) : ℝ) - 1
          norm_num [hz]
      all_goals
        rintro ⟨(j : Fin 2), hj⟩
        change 4 * ((j : ℕ) : ℝ) - 3 ≤ 0 ∧ 0 ≤ 4 * ((j : ℕ) : ℝ) - 1 at hj
        fin_cases j <;> norm_num at hj
    have hU : ((![0, 0, h], ExtSimplex.vertex 0) : SpacePoint twoBeads.dim) ∈
        {x : SpacePoint twoBeads.dim | x ∈ boxFamily twoBeads.I ∧
          (x.1, ExtSimplex.map (OrderHom.id : Fin 1 →o Fin 1) x.2) ∈
            (Cell.standard ![1, 1, 0]).tubeSpace} := by
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i
        · change 4 * ((0 : ℕ) : ℝ) - 3 < 0 ∧ 0 < 4 * ((1 : ℕ) : ℝ) - 1
          norm_num
        · change 4 * ((0 : ℕ) : ℝ) - 3 < 0 ∧ 0 < 4 * ((1 : ℕ) : ℝ) - 1
          norm_num
        · change 3 / 2 * ((0 : ℕ) : ℝ) - 3 < h ∧ h < 3 / 2 * ((1 : ℕ) : ℝ) - 5 / 2
          norm_num [hz]
      · change ((![0, 0, h], ExtSimplex.map id (ExtSimplex.vertex (0 : Fin 1))) : SpacePoint 0) ∈
          (Cell.standard ![1, 1, 0]).tubeSpace
        rw [ExtSimplex.map_id]
        exact hK
    refine ⟨hU, (0 : Fin 1), ?_⟩
    have hψ := congrFun (Set.indicator_of_mem hU Prod.fst) (2 : Fin 3)
    exact ⟨(show 4 * ((0 : ℕ) : ℝ) - 3 ≤ h by norm_num [hz.1.le]).trans_eq hψ.symm,
      hψ.trans_le (show h ≤ 4 * ((0 : ℕ) : ℝ) - 1 by norm_num [hz.2.le])⟩

/-- The picture of an identity operator is the identity picture, the whole strand region of the
cell with its frames. -/
theorem toPicture_id (J : BoxCell) :
    BoxCell.toPicture.map (𝟙 J) = Picture.id J.cell ∧
      (Picture.tube (BoxCell.toPicture.map (𝟙 J))).U = J.cell.tubeSpace :=
  ⟨CellOperator.picture_id J, TubeMap.id_U J.cell⟩

/-- The multi-index of a standard cell. -/
theorem toIndex_standard (k : Fin 3 → SimplexCategory) :
    BoxCell.toIndex.obj (Cell.standard fun i => (k i).len) = k :=
  rfl

/-- The delooping of the category with one object and one morphism. -/
def pointY : NUpleSimplicialSpace.{0} 3 :=
  orderedBar 2 PUnit.{1}

/-- Its levels have one simplex in each dimension. -/
theorem subsingleton_pointY (m : (Fin 3 → SimplexCategory)ᵒᵖ) (q : SimplexCategoryᵒᵖ) :
    Subsingleton ((pointY.obj m).obj q) := by
  change Subsingleton ((orderedBarSet 2 PUnit).obj ((splitLast 2).op.obj m))
  exact ⟨fun a b => functor_ext_of_preorder fun t => Subtype.ext (Subsingleton.elim _ _)⟩

/-- The point is a terminal simplicial set. -/
theorem subsingleton_unit (q : SimplexCategoryᵒᵖ) : Subsingleton ((𝟙_ SSet.{0}).obj q) :=
  inferInstanceAs (Subsingleton PUnit)

/-- A map of simplicial sets with one simplex in each dimension is a weak equivalence. -/
theorem isWeakEquivalence_of_subsingleton {A B : SSet.{0}} (f : A ⟶ B)
    (hA : ∀ q, Subsingleton (A.obj q)) (hB : ∀ q, Subsingleton (B.obj q))
    (h : ∀ q, Nonempty (A.obj q)) : IsWeakEquivalence f := by
  have : ∀ q, IsIso (f.app q) := fun q => (isIso_iff_bijective _).2
    ⟨fun a b _ => (hA q).elim a b, fun b => ⟨(h q).some, (hB q).elim _ b⟩⟩
  have : IsIso f := NatIso.isIso_of_isIso_app f
  exact isWeakEquivalence_of_isIso f

/-- The levels of the point are not empty. -/
theorem nonempty_pointY (m : (Fin 3 → SimplexCategory)ᵒᵖ) (q : SimplexCategoryᵒᵖ) :
    Nonempty ((pointY.obj m).obj q) :=
  ⟨(Functor.const _).obj (barSet.zero PUnit _)⟩

/-- The delooped point is a rigid braided monoidal category. -/
theorem isKMonoidal_pointY : IsKMonoidal 2 0 pointY ∧ HasAdjoints pointY := by
  have : IsOrderedAddMonoid PUnit.{1} :=
    { add_le_add_left := fun _ _ _ _ => le_of_eq (Subsingleton.elim _ _) }
  refine ⟨isKMonoidal_orderedBar PUnit, fun j hj hj' f => ?_⟩
  have hs : ∀ a b, Subsingleton (((((pointY.cells j)).obj a).obj b) _⦋0⦌) := fun a b =>
    subsingleton_pointY _ _
  obtain ⟨x⟩ : Nonempty ((((pointY.cells j) _⦋0⦌) _⦋0⦌) _⦋0⦌) := nonempty_pointY _ _
  have hf : f = degenerateSimplex (pointY.cells j) 1 x := (hs _ _).elim _ _
  rw [hf]
  exact ⟨⟨_, isAdjointPair_degenerateSimplex x⟩, ⟨_, isAdjointPair_degenerateSimplex x⟩⟩

/-- The constant diagram at the point on pictures. -/
def pointG : PictureCellᵒᵖ ⥤ SSet.{0} :=
  (Functor.const _).obj (𝟙_ SSet.{0})

/-- The ribbon category with one object and one morphism. -/
def pointRibbon : RotatedPictureExtension where
  Y := pointY
  isPresentation := ⟨isKMonoidal_pointY.1.1.1, isKMonoidal_pointY.1.2 1 rfl, pointY, 𝟙 _,
    isDwyerKanEquivalence_id_hom pointY, isKMonoidal_pointY⟩
  G := pointG
  kanComplex _ := kanComplex_tensorUnit
  comparison := coherentNat.ofNatTrans
    { app := fun J => SSet.const (nonempty_pointY _ _).some
      naturality := fun J J' e => by
        ext q x
        exact (subsingleton_pointY _ _).elim _ _ }
  isWeakEquivalence_comparison J :=
    isWeakEquivalence_of_subsingleton _ subsingleton_unit (subsingleton_pointY _)
      fun _ => ⟨PUnit.unit⟩

/-- In every ribbon category the values on the standard cell of a multi-index are those of the
underlying category. -/
theorem exists_standard_equivalence (C : RotatedPictureExtension) (k : Fin 3 → SimplexCategory) :
    ∃ f : C.G.obj (op (PictureCell.mk (Cell.standard fun i => (k i).len))) ⟶ C.Y.obj (op k),
      IsWeakEquivalence f :=
  ⟨coherentNat.component C.comparison (op (Cell.standard fun i => (k i).len)),
    C.isWeakEquivalence_comparison _⟩

/-- The underlying category is a delooping: its level with one interval pair in the second
direction is weakly contractible. -/
theorem isWeakEquivalence_toUnit_delooping (C : RotatedPictureExtension) :
    IsWeakEquivalence (CartesianMonoidalCategory.toUnit
      (C.Y.obj (op fun i => if i = 0 then ⦋1⦌ else ⦋0⦌))) :=
  (isJConnected_iff 1 C.Y).1 C.isPresentation.2.1 1 rfl _ rfl fun a ha => by
    rw [if_pos (show a = 0 from Fin.ext (Nat.lt_one_iff.1 ha))]

/-- The pictures see a delooping too: on the standard cell with one gap in the first direction
and none in the second, the values of every ribbon category are weakly contractible, so that
ribbon functors keep the base point. -/
theorem isWeakEquivalence_toUnit_values (C : RotatedPictureExtension) :
    IsWeakEquivalence (CartesianMonoidalCategory.toUnit
      (C.G.obj (op (PictureCell.mk (Cell.standard fun i =>
        ((fun a : Fin 3 => if a = 0 then ⦋1⦌ else ⦋0⦌) i).len))))) := by
  obtain ⟨f, hf⟩ := exists_standard_equivalence C fun a : Fin 3 => if a = 0 then ⦋1⦌ else ⦋0⦌
  rw [← CartesianMonoidalCategory.comp_toUnit f]
  exact hf.comp (isWeakEquivalence_toUnit_delooping C)

/-- The twice delooped integers are a rigid braided monoidal category. -/
theorem isKMonoidal_integers :
    IsKMonoidal 2 0 (GroupExample.ribbon ℤ).Y ∧ HasAdjoints (GroupExample.ribbon ℤ).Y :=
  ⟨GroupExample.isKMonoidal_category ℤ, GroupExample.hasAdjoints_category ℤ⟩

/-- The ribbon category of the integers has different values on the cell of one point. -/
theorem exists_distinct_values :
    ∃ x y : ((GroupExample.ribbon ℤ).G.obj
      (op (PictureCell.mk (Cell.standard ![1, 1, 0])))) _⦋0⦌, x ≠ y := by
  have hlen : (fun i : Fin 2 => ⦋(Cell.standard ![1, 1, 0]).len i.castSucc⦌) = fun _ => ⦋1⦌ :=
    funext fun i => by fin_cases i <;> rfl
  suffices ∃ x y : (barSet 2 ℤ).obj (op fun i : Fin 2 =>
      ⦋(Cell.standard ![1, 1, 0]).len i.castSucc⦌), x ≠ y from this
  rw [hlen]
  exact ⟨_, _, (barSet.cubeEquiv (k := 2) (A := ℤ)).symm.injective.ne zero_ne_one⟩

/-- Two points without arrows are not the underlying category of a ribbon category: it has to be
a delooping. -/
theorem ne_constant_two (C : RotatedPictureExtension) :
    C.Y ≠ (Functor.const _).obj (HigherCat.discrete.obj Bool) := by
  intro h
  have hw := isWeakEquivalence_toUnit_delooping C
  rw [h] at hw
  obtain ⟨u⟩ := (isWeakEquivalence_toUnit_discrete_iff Bool).1 hw
  exact Bool.false_ne_true ((u.uniq false).trans (u.uniq true).symm)

/-- A picture with the identity tube only turns the frames, and it has an inverse. -/
theorem isIso_of_tube_eq_id {J : PictureCell} (f : J ⟶ J) (hf : Picture.tube f = 𝟙 J.cell) :
    IsIso f := by
  have hU : (Picture.tube f).U = J.cell.tubeSpace := by rw [hf]; exact TubeMap.id_U J.cell
  have hdet : ∀ x ∈ J.cell.tubeSpace, ∀ t, (Picture.frame f x t).det ≠ 0 := by
    intro x hx t
    rcases eq_or_lt_of_le (unitInterval.nonneg t) with ht | ht
    · rw [show t = 0 from Subtype.ext ht.symm, Picture.frame_zero f x (hU ▸ hx), hf,
        show spaceJacobian (𝟙 J.cell : J.cell ⟶ J.cell).ψ x = 1 from
          TubeMap.spaceJacobian_indicator_fst (TubeMap.id J.cell).isOpen
            ((TubeMap.id_U J.cell).symm ▸ hx), Matrix.det_one]
      exact one_ne_zero
    · exact (Picture.det_frame_pos f x (hU ▸ hx) t ht).ne'
  have hfr : IsFraming (𝟙 J.cell) ⟨fun s => (Picture.rot f s)⁻¹, (Picture.rot f).continuous.inv⟩
      (J.cell.tubeSpace.indicator fun x t => (Picture.frame f x t)⁻¹) := by
    dsimp only [IsFraming]
    refine ⟨fun x hx t => ?_, ?_, fun x hx => ?_, fun x hx t ht => ?_, fun x hx => ?_⟩
    · exact congrFun (Set.indicator_of_notMem (fun h => hx ((TubeMap.id_U J.cell).symm ▸ h)) _) t
    · refine ContinuousOn.congr (f := fun p : SpacePoint J.cell.dim × unitInterval =>
        (Picture.frame f p.1 p.2)⁻¹) ?_ fun p hp =>
          congrFun (Set.indicator_of_mem ((TubeMap.id_U J.cell).le hp.1) _) p.2
      intro p hp
      have hp' : p.1 ∈ J.cell.tubeSpace := (TubeMap.id_U J.cell).le hp.1
      refine ContinuousAt.comp_continuousWithinAt (continuousAt_matrix_inv _ ?_)
        ((((Picture.continuousOn_frame f).mono fun q hq =>
          ⟨hU ▸ (TubeMap.id_U J.cell).le hq.1, hq.2⟩) p hp))
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hdet _ hp' _)
    · have hx' : x ∈ J.cell.tubeSpace := (TubeMap.id_U J.cell).le hx
      rw [Set.indicator_of_mem hx', Picture.frame_zero f x (hU ▸ hx'), hf,
        show spaceJacobian (𝟙 J.cell : J.cell ⟶ J.cell).ψ x = 1 from
          TubeMap.spaceJacobian_indicator_fst (TubeMap.id J.cell).isOpen hx, inv_one]
    · have hx' : x ∈ J.cell.tubeSpace := (TubeMap.id_U J.cell).le hx
      rw [Set.indicator_of_mem hx', Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact inv_pos.2 (Picture.det_frame_pos f x (hU ▸ hx') t ht)
    · have hx' : x ∈ J.cell.tubeSpace := (TubeMap.id_U J.cell).le hx
      rw [Set.indicator_of_mem hx', Picture.frame_one f x (hU ▸ hx')]
      refine Matrix.inv_eq_left_inv ?_
      exact congrArg rotationMatrix (inv_mul_cancel (Picture.rot f x.2))
  have hpar : (Picture.tube f).param = OrderHom.id := by rw [hf]; rfl
  let g : Picture J.cell J.cell := Subtype.mk
    (𝟙 J.cell, ⟨fun s => (Picture.rot f s)⁻¹, (Picture.rot f).continuous.inv⟩,
      J.cell.tubeSpace.indicator fun x t => (Picture.frame f x t)⁻¹) hfr
  refine ⟨⟨g, ?_, ?_⟩⟩
  · refine Picture.ext ((Category.comp_id _).trans hf) ?_ (funext fun x => funext fun t => ?_)
    · refine ContinuousMap.ext fun s => ?_
      change (Picture.rot f (ExtSimplex.map (Picture.tube f).param s))⁻¹ * Picture.rot f s = 1
      rw [hpar, OrderHom.id_coe, ExtSimplex.map_id, inv_mul_cancel]
    · change Picture.compFrame f g x t = J.cell.tubeSpace.indicator
        (1 : SpacePoint J.cell.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ) x t
      by_cases hx : x ∈ J.cell.tubeSpace
      · have hxc : x ∈ TubeMap.compSet (Picture.tube f) (𝟙 J.cell : J.cell ⟶ J.cell) := by
          change x ∈ (Picture.tube f ≫ 𝟙 J.cell).U
          rw [Category.comp_id, hU]
          exact hx
        have hT : (Picture.tube f).toTarget x = x := by
          rw [hf]
          exact Prod.ext (TubeMap.id_ψ _ hx) (ExtSimplex.map_id x.2)
        rw [Picture.compFrame_of_mem f g hxc, Set.indicator_of_mem hx]
        change (J.cell.tubeSpace.indicator fun x t => (Picture.frame f x t)⁻¹)
          ((Picture.tube f).toTarget x) t * _ = 1
        rw [hT, Set.indicator_of_mem hx]
        exact Matrix.nonsing_inv_mul _ (hdet x hx t).isUnit
      · rw [Set.indicator_of_notMem hx]
        refine congrFun (Set.indicator_of_notMem (fun h => hx ?_) _) t
        exact hU ▸ h.1
  · refine Picture.ext ((Category.id_comp _).trans hf) ?_ (funext fun x => funext fun t => ?_)
    · refine ContinuousMap.ext fun s => ?_
      change Picture.rot f (ExtSimplex.map OrderHom.id s) * (Picture.rot f s)⁻¹ = 1
      rw [OrderHom.id_coe, ExtSimplex.map_id, mul_inv_cancel]
    · change Picture.compFrame g f x t = J.cell.tubeSpace.indicator
        (1 : SpacePoint J.cell.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ) x t
      by_cases hx : x ∈ J.cell.tubeSpace
      · have hxc : x ∈ TubeMap.compSet (𝟙 J.cell : J.cell ⟶ J.cell) (Picture.tube f) := by
          change x ∈ (𝟙 J.cell ≫ Picture.tube f).U
          rw [Category.id_comp, hU]
          exact hx
        have hT : (𝟙 J.cell : J.cell ⟶ J.cell).toTarget x = x :=
          Prod.ext (TubeMap.id_ψ _ hx) (ExtSimplex.map_id x.2)
        rw [Picture.compFrame_of_mem g f hxc, Set.indicator_of_mem hx]
        change Picture.frame f ((𝟙 J.cell : J.cell ⟶ J.cell).toTarget x) t *
          (J.cell.tubeSpace.indicator fun x t => (Picture.frame f x t)⁻¹) x t = 1
        rw [hT, Set.indicator_of_mem hx]
        exact Matrix.mul_nonsing_inv _ (hdet x hx t).isUnit
      · rw [Set.indicator_of_notMem hx]
        refine congrFun (Set.indicator_of_notMem (fun h => hx ?_) _) t
        exact (TubeMap.id_U J.cell).le h.1

open Picture.Sanity in
/-- The rotations act: on the cell of a strand a picture turns the frame by a half turn, it
carries framed pictures to framed ones by conjugation, and in every flagged ribbon category its
value is an isomorphism. -/
theorem exists_turn (D : RotatedPictureExtension) :
    ∃ f : PictureCell.mk Tube.Sanity.onePoint ⟶ PictureCell.mk Tube.Sanity.onePoint,
      Picture.rot f (ExtSimplex.vertex 0) = halfTurn ∧ IsIso (D.G.map f.op) ∧
        ∃ f' : PictureCell.mk Tube.Sanity.onePoint ⟶ PictureCell.mk Tube.Sanity.onePoint,
          f' ≫ f = 𝟙 _ ∧ ∀ g, Picture.rot g = 1 → Picture.rot (f' ≫ g ≫ f) = 1 := by
  obtain ⟨f₀, hf, hf'⟩ := exists_picture_halfTurn
  let f : PictureCell.mk Tube.Sanity.onePoint ⟶ PictureCell.mk Tube.Sanity.onePoint := f₀
  have : IsIso f := isIso_of_tube_eq_id f hf
  refine ⟨f, hf' _, inferInstance, inv f, IsIso.inv_hom_id f, fun g hg => ?_⟩
  refine ContinuousMap.ext fun s => ?_
  rw [comp_rot, comp_rot, hg, ContinuousMap.one_apply, mul_one]
  refine Eq.trans ?_ (congrArg (fun p => Picture.rot p s) (IsIso.inv_hom_id f))
  change _ = Picture.rot f (ExtSimplex.map (Picture.tube (inv f)).param s) * Picture.rot (inv f) s
  exact congrArg (fun r => Picture.rot f r * _) (Subsingleton.elim (α := ExtSimplex 0) _ _)

/-- Connectedness in the second direction gives it in the first: every level with no gap in the
first direction is weakly contractible, so there is one object up to equivalence. -/
theorem isJConnected_zero (C : RotatedPictureExtension) : IsJConnected 0 C.Y := by
  intro i hi k
  obtain rfl : i = 0 := Fin.ext hi
  have h0 : IsWeakEquivalence (CartesianMonoidalCategory.toUnit (C.Y.obj (op (zeroIndex 3)))) :=
    isWeakEquivalence_toUnit_of_index_retract C.Y
      (q := fun i : Fin 3 => if i = 0 then ⦋1⦌ else ⦋0⦌) (fun _ => Or.inr rfl)
      (isWeakEquivalence_toUnit_delooping C)
  have he := C.isPresentation.1.2 0 (fun _ => ⦋1⦌) k
  have hz : (freezeFunctor (0 : Fin 3) fun _ => ⦋1⦌).obj (zeroIndex 3) = zeroIndex 3 :=
    funext fun a => by fin_cases a <;> rfl
  refine IsWeakEquivalence.of_comp_left he ?_
  rw [CartesianMonoidalCategory.comp_toUnit]
  exact (congrArg (fun q => IsWeakEquivalence (CartesianMonoidalCategory.toUnit
    (C.Y.obj (op q)))) hz).mpr h0

/-- The values on a delooping are connected and any two of their points are joined by an edge,
whichever is the start. -/
theorem nonempty_edge_values (C : RotatedPictureExtension)
    (x y : (C.G.obj (op (PictureCell.mk (Cell.standard fun i =>
      ((fun a : Fin 3 => if a = 0 then ⦋1⦌ else ⦋0⦌) i).len)))) _⦋0⦌) :
    Nonempty (SSet.Edge x y) := by
  have := C.kanComplex (op (PictureCell.mk (Cell.standard fun i =>
      ((fun a : Fin 3 => if a = 0 then ⦋1⦌ else ⦋0⦌) i).len)))
  exact nonempty_edge_of_π₀_mk_eq _
    ((isWeakEquivalence_toUnit_values C).bijective_mapπ₀.injective rfl)

/-- On components the values see of an operator only its maps of intervals: moving a parameter or
shrinking an interval is invisible. -/
theorem mapπ₀_operator_eq (C : RotatedPictureExtension) {J K : BoxCell} (e e' : J ⟶ K)
    (h : BoxCell.toIndex.map e = BoxCell.toIndex.map e') :
    SSet.mapπ₀ (C.G.map (BoxCell.toPicture.map e).op) =
      SSet.mapπ₀ (C.G.map (BoxCell.toPicture.map e').op) := by
  funext p
  apply (C.isWeakEquivalence_comparison (op J)).bijective_mapπ₀.injective
  have he := FurtherTheory.mapπ₀_component_naturality C.comparison e.op p
  have he' := FurtherTheory.mapπ₀_component_naturality C.comparison e'.op p
  refine he.symm.trans (Eq.trans ?_ he')
  change SSet.mapπ₀ (C.Y.map (BoxCell.toIndex.map e).op) _ =
    SSet.mapπ₀ (C.Y.map (BoxCell.toIndex.map e').op) _
  rw [h]

/-- The objects of an extension need not be equivalent to one another: for the integers the values
on the cell of one point are not weakly contractible. -/
theorem exists_not_contractible_values :
    ∃ C : RotatedPictureExtension, ¬ IsWeakEquivalence (CartesianMonoidalCategory.toUnit
      (C.G.obj (op (PictureCell.mk (Cell.standard ![1, 1, 0]))))) := by
  refine ⟨GroupExample.ribbon ℤ, fun h => ?_⟩
  have hlen : (fun i : Fin 2 => ⦋(Cell.standard ![1, 1, 0]).len i.castSucc⦌) = fun _ => ⦋1⦌ :=
    funext fun i => by fin_cases i <;> rfl
  obtain ⟨u⟩ := (isWeakEquivalence_toUnit_discrete_iff ((barSet 2 ℤ).obj
    (op fun i : Fin 2 => ⦋(Cell.standard ![1, 1, 0]).len i.castSucc⦌))).1 h
  rw [hlen] at u
  exact (barSet.cubeEquiv (k := 2) (A := ℤ)).symm.injective.ne zero_ne_one
    ((u.uniq _).trans (u.uniq _).symm)

/-- The underlying category need not be complete: the codiscrete category on the labellings by two
elements, delooped twice, extends to pictures, though it is itself no 2-monoidal complete
category; only its completion, the point, is one. -/
theorem exists_not_isKMonoidal :
    ∃ C : RotatedPictureExtension, ¬ IsKMonoidal 2 0 C.Y :=
  ⟨FlaggedExample.ribbon (ZMod 2), fun h =>
    FlaggedExample.not_satisfiesCSS_category (ZMod 2) (h.1.2.2.1 (Fin.last 2) le_rfl)⟩

/-- The completion goes out of the underlying category and need not come with a map into it: label
the gaps by integers modulo `4` at all intervals of heights, equal modulo `2` for each gap. -/
theorem exists_not_exists_isDwyerKanEquivalence_hom :
    ∃ C : RotatedPictureExtension, ¬ ∃ (T : NUpleSimplicialSpace.{0} 3) (c : T ⟶ C.Y),
      IsDwyerKanEquivalence c ∧ IsKMonoidal 2 0 T := by
  have h : 2 ∣ 4 := by decide
  have hf := ZMod.castHom_surjective h
  exact ⟨CongruentFlags.ribbon (ZMod.castHom h (ZMod 2)).toAddMonoidHom hf,
    CongruentFlags.not_exists_isKMonoidal _ hf (b := 1) (by decide) (by decide +revert)⟩

end

end HigherFusion.Category.Sanity
