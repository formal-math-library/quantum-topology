import Canon.CobordismLow.Framed.Composition
import Canon.CobordismLow.Framed.DisjointUnion
import Canon.CobordismLow.Framed.Examples
import Canon.Lemmas.CobordismLow.CircleTwist
import Canon.Lemmas.CobordismLow.CircleTwistComposite
import Canon.Lemmas.CobordismLow.Curves
import Canon.Lemmas.CobordismLow.Sum
import Canon.Lemmas.CobordismLow.SumEquivalent
import Canon.Models.CobordismLow.FramedCap
import Canon.Models.CobordismLow.FramedTorus

/-!
# Tests of disjoint unions

Both summands are kept with their framings and lengths are the larger ones: the union of the
standard points has one positive and one negative point in that order, and the union of a twisted
strand with an identity has the twisted framing on the first summand only.
-/

namespace CobordismLow.DisjointUnionSanity

open Set Function

variable {X X' Y Y' : FramedPoints}

/-- The points of the first summand are those tagged by `0`. -/
theorem mem_disjUnion_left (u : Ambient) :
    pointTag 0 u ∈ (X.disjUnion Y).carrier ↔ u ∈ X.carrier := by
  simp only [FramedPoints.disjUnion, Finset.mem_disjUnion, Finset.mem_map]
  refine ⟨?_, fun h ↦ .inl ⟨u, h, rfl⟩⟩
  rintro (⟨v, hv, e⟩ | ⟨v, -, e⟩)
  · rwa [← injective_pointTag 0 e]
  · exact absurd e (pointTag_ne one_ne_zero v u)

/-- The points of the second summand are those tagged by `1`. -/
theorem mem_disjUnion_right (u : Ambient) :
    pointTag 1 u ∈ (X.disjUnion Y).carrier ↔ u ∈ Y.carrier := by
  simp only [FramedPoints.disjUnion, Finset.mem_disjUnion, Finset.mem_map]
  refine ⟨?_, fun h ↦ .inr ⟨u, h, rfl⟩⟩
  rintro (⟨v, -, e⟩ | ⟨v, hv, e⟩)
  · exact absurd e (pointTag_ne zero_ne_one v u)
  · rwa [← injective_pointTag 1 e]

/-- The number of points adds. -/
theorem card_disjUnion : (X.disjUnion Y).carrier.card = X.carrier.card + Y.carrier.card := by
  simp [FramedPoints.disjUnion]

/-- The first summand keeps its framing. -/
theorem frame_disjUnion_left (u : Ambient) : (X.disjUnion Y).frame (pointTag 0 u) = X.frame u := by
  show extend (pointTag 0) X.frame 0 _ + extend (pointTag 1) Y.frame 0 _ = _
  rw [(injective_pointTag 0).extend_apply,
    extend_apply' _ _ _ fun ⟨v, hv⟩ ↦ pointTag_ne one_ne_zero v u hv]
  simp

/-- The second summand keeps its framing. -/
theorem frame_disjUnion_right (u : Ambient) : (X.disjUnion Y).frame (pointTag 1 u) = Y.frame u := by
  show extend (pointTag 0) X.frame 0 _ + extend (pointTag 1) Y.frame 0 _ = _
  rw [(injective_pointTag 1).extend_apply,
    extend_apply' _ _ _ fun ⟨v, hv⟩ ↦ pointTag_ne zero_ne_one v u hv]
  simp

/-- Example: the positive and the negative point side by side, in that order. -/
theorem positive_disjUnion_negative :
    (FramedPoints.positive.disjUnion .negative).carrier.card = 2 ∧
      (FramedPoints.positive.disjUnion .negative).frame (pointTag 0 0) = ![(1, 0), (0, 1)] ∧
      (FramedPoints.positive.disjUnion .negative).frame (pointTag 1 0) = ![(1, 0), (0, -1)] := by
  refine ⟨?_, ?_, ?_⟩
  · simp [card_disjUnion, FramedPoints.positive, FramedPoints.negative, FramedPoints.singleton]
  · simp [frame_disjUnion_left, FramedPoints.positive, FramedPoints.singleton]
  · simp [frame_disjUnion_right, FramedPoints.negative, FramedPoints.singleton]

/-- Disjoint union is not commutative on the nose. -/
theorem positive_disjUnion_negative_ne :
    FramedPoints.positive.disjUnion .negative ≠ FramedPoints.negative.disjUnion .positive :=
  fun h ↦ by
    have := congrFun (congrArg (fun Z ↦ (FramedPoints.frame Z (pointTag 0 0))) h) 1
    simp only [frame_disjUnion_left] at this
    norm_num [FramedPoints.positive, FramedPoints.negative, FramedPoints.singleton] at this

/-- Two points are not one point. -/
theorem positive_disjUnion_positive_ne :
    FramedPoints.positive.disjUnion .positive ≠ FramedPoints.positive := fun h ↦ by
  have := congrArg (fun Z ↦ (FramedPoints.carrier Z).card) h
  simp [card_disjUnion, FramedPoints.positive, FramedPoints.singleton] at this

/-- The union of two empty manifolds is empty. -/
theorem empty_disjUnion_empty : FramedPoints.empty.disjUnion .empty = FramedPoints.empty := by
  have h : (FramedPoints.empty.disjUnion .empty).carrier = ∅ :=
    Finset.card_eq_zero.1 (by simp [card_disjUnion, FramedPoints.empty])
  exact FramedPoints.ext h (funext fun x ↦
    (FramedPoints.frame_eq_zero _ x (h ▸ Finset.notMem_empty x)).trans rfl)

/-- The length of a union is the larger length. -/
theorem length_disjUnion (M : FramedBordism X Y) (N : FramedBordism X' Y') :
    M.length ≤ (M.disjUnion N).length ∧ N.length ≤ (M.disjUnion N).length ∧
      ((M.disjUnion N).length = M.length ∨ (M.disjUnion N).length = N.length) :=
  ⟨le_max_left _ _, le_max_right _ _, max_choice _ _⟩

/-- The union of two identities is the identity of the union. -/
theorem id_disjUnion_id : (FramedBordism.id X).disjUnion (FramedBordism.id Y) =
    FramedBordism.id (X.disjUnion Y) :=
  FramedBordism.ext (max_self (0 : ℝ)) (FramedPoints.sheet_disjUnion X Y).symm

/-- The first bordism of a union is kept with its framing. -/
theorem frame_bordism_disjUnion_left (M : FramedBordism X Y) (N : FramedBordism X' Y')
    (p : SurfaceSpace) (i : Fin 2) :
    (surfaceTag 0 p ∈ (M.disjUnion N).toSurface.carrier ↔ p ∈ M.toSurface.carrier) ∧
      surfaceUntag ((M.disjUnion N).toSurface.frame (surfaceTag 0 p) i) =
        M.toSurface.frame p i := by
  refine ⟨FramedSurface.surfaceTag_mem_disjUnion_left _ _, ?_⟩
  simp [FramedBordism.disjUnion, FramedSurface.frame_disjUnion_left, surfaceShift_apply,
    surfaceUntag, unshiftCoords_shiftCoords]

/-- The second bordism of a union is kept with its framing. -/
theorem frame_bordism_disjUnion_right (M : FramedBordism X Y) (N : FramedBordism X' Y')
    (p : SurfaceSpace) (i : Fin 2) :
    (surfaceTag 1 p ∈ (M.disjUnion N).toSurface.carrier ↔ p ∈ N.toSurface.carrier) ∧
      surfaceUntag ((M.disjUnion N).toSurface.frame (surfaceTag 1 p) i) =
        N.toSurface.frame p i := by
  refine ⟨FramedSurface.surfaceTag_mem_disjUnion_right _ _, ?_⟩
  simp [FramedBordism.disjUnion, FramedSurface.frame_disjUnion_right, surfaceShift_apply,
    surfaceUntag, unshiftCoords_shiftCoords]

/-- Example: a strand with a full turn beside an identity has length one, and halfway it has the
turned framing on the first summand and the standard one on the second. -/
theorem twist_disjUnion_id :
    ((Models.twist 1).disjUnion (FramedBordism.id .positive)).length = 1 ∧
      ((Models.twist 1).disjUnion (FramedBordism.id .positive)).toSurface.frame
        (0, (1 / 2, pointTag 0 0)) 0 = (-1, (0, 0)) ∧
      ((Models.twist 1).disjUnion (FramedBordism.id .positive)).toSurface.frame
        (0, (1 / 2, pointTag 1 0)) 0 = (1, (0, 0)) := by
  have h0 : ((0 : ℝ), ((1 / 2 : ℝ), pointTag 0 (0 : Ambient))) =
      surfaceTag 0 (0, (1 / 2, 0)) := rfl
  have h1 : ((0 : ℝ), ((1 / 2 : ℝ), pointTag 1 (0 : Ambient))) =
      surfaceTag 1 (0, (1 / 2, 0)) := rfl
  have ha : Models.twistAngle 1 (1 / 2) = Real.pi := by
    norm_num [Models.twistAngle, Real.smoothTransition.projIcc, Real.smoothTransition,
      expNegInvGlue]
    field_simp
    norm_num
  refine ⟨max_eq_left zero_le_one, ?_, ?_⟩
  · rw [h0]
    simp only [FramedBordism.disjUnion, FramedSurface.frame_disjUnion_left, surfaceShift_apply,
      Models.twist]
    rw [Models.twistSurface_frame rfl, ha]
    simp [Models.rotatedBasis]
  · rw [h1]
    simp [FramedBordism.disjUnion, FramedSurface.frame_disjUnion_right, surfaceShift_apply,
      FramedBordism.id, FramedPoints.sheet, FramedPoints.positive, FramedPoints.singleton]

variable {M N : FramedBordism X Y} {M' N' : FramedBordism X' Y'}

/-- The union of two cylinders is the cylinder on the union. -/
theorem cylinder_disjUnion_cylinder (M : FramedBordism X Y) (M' : FramedBordism X' Y') :
    (FramedTwoBordism.id M).disjUnion (FramedTwoBordism.id M') =
      FramedTwoBordism.id (M.disjUnion M') :=
  FramedTwoBordism.ext rfl

/-- For equal lengths the union of two gluings is the gluing of the unions. -/
theorem disjUnion_gluing {Z Z' : FramedPoints} (M : FramedBordism X Y) (N : FramedBordism X' Y')
    (M' : FramedBordism Y Z) (N' : FramedBordism Y' Z') (h : M.length = N.length) :
    (M.disjUnion N).comp (M'.disjUnion N') = (M.comp M').disjUnion (N.comp N') :=
  FramedBordism.disjUnion_comp M N M' N' h

/-- Both surfaces of a union are kept with their framings. -/
theorem surface_disjUnion (S : FramedTwoBordism M N) (T : FramedTwoBordism M' N')
    (p : SurfaceSpace) (i : Fin 2) :
    (surfaceTag 0 p ∈ (S.disjUnion T).toSurface.carrier ↔ p ∈ S.toSurface.carrier) ∧
      (surfaceTag 1 p ∈ (S.disjUnion T).toSurface.carrier ↔ p ∈ T.toSurface.carrier) ∧
      surfaceUntag ((S.disjUnion T).toSurface.frame (surfaceTag 0 p) i) =
        S.toSurface.frame p i ∧
      surfaceUntag ((S.disjUnion T).toSurface.frame (surfaceTag 1 p) i) =
        T.toSurface.frame p i := by
  refine ⟨FramedSurface.surfaceTag_mem_disjUnion_left _ _,
    FramedSurface.surfaceTag_mem_disjUnion_right _ _, ?_, ?_⟩ <;>
  simp [FramedTwoBordism.disjUnion, FramedSurface.frame_disjUnion_left,
    FramedSurface.frame_disjUnion_right, surfaceShift_apply, surfaceUntag,
    unshiftCoords_shiftCoords]

open TwistedCylinder in
/-- Example: beside the untwisted cylinder of the circle, the cell with one turn has at height
one half the opposite frame on the first summand and the straight frame on the second. -/
theorem fullTwist_disjUnion_cylinder :
    ((fullTwist 1).disjUnion (FramedTwoBordism.id circle)).toSurface.frame
        (surfaceTag 0 (1 / 2, (3, 0))) 0 = (-1, (0, 0)) ∧
      ((fullTwist 1).disjUnion (FramedTwoBordism.id circle)).toSurface.frame
        (surfaceTag 1 (1 / 2, (3, 0))) 0 = (1, (0, 0)) := by
  have hm : (((1 / 2 : ℝ), ((3 : ℝ), (0 : Ambient))) : SurfaceSpace) ∈ cylinderSet :=
    line_mem (1 / 2)
  have ha : turns 1 (1 / 2) = Real.pi := by
    norm_num [turns, Real.smoothTransition, expNegInvGlue]
    field_simp
    norm_num
  constructor
  · simp only [FramedTwoBordism.disjUnion, FramedSurface.frame_disjUnion_left, fullTwist, twist,
      turned, Set.indicator_of_mem hm, turnedFrame, ha]
    simp [surfaceShift_apply]
  · simp only [FramedTwoBordism.disjUnion, FramedSurface.frame_disjUnion_right,
      FramedTwoBordism.id, circle, straight, turned, Set.indicator_of_mem hm, turnedFrame]
    simp [surfaceShift_apply]

variable {P : FramedBordism X Y} {P' : FramedBordism X' Y'}

/-- Interchange with vertical composition: a composite of two unions is equivalent to the union
of the composites, whichever bands and shifts are used for the three. -/
theorem interchange_isVertComp {S : FramedTwoBordism M N} {T : FramedTwoBordism N P}
    {U : FramedTwoBordism M P} {S' : FramedTwoBordism M' N'} {T' : FramedTwoBordism N' P'}
    {U' : FramedTwoBordism M' P'} {W : FramedTwoBordism (M.disjUnion M') (P.disjUnion P')}
    (hU : S.IsVertComp T U) (hU' : S'.IsVertComp T' U')
    (hW : (S.disjUnion S').IsVertComp (T.disjUnion T') W) :
    W.IsEquivalent (U.disjUnion U') := by
  obtain ⟨V, V', hV, hV', hVV⟩ := FramedTwoBordism.exists_isVertComp_disjUnion S T S' T'
  exact FramedSurface.IsEquivalent.trans (hW.isEquivalent_of_same hVV)
    (FramedSurface.IsEquivalent.disjUnion (hV.isEquivalent_of_same hU)
      (hV'.isEquivalent_of_same hU'))

/-- Equivalent summands have equivalent unions. -/
theorem isEquivalent_disjUnion {S S₁ : FramedTwoBordism M N} {T T₁ : FramedTwoBordism M' N'}
    (hS : S.IsEquivalent S₁) (hT : T.IsEquivalent T₁) :
    (S.disjUnion T).IsEquivalent (S₁.disjUnion T₁) :=
  FramedSurface.IsEquivalent.disjUnion hS hT

open TwistedCylinder in
/-- Example of interchange with nontrivial cells: one and two turns side by side, composed with
three turns and two turns back, are four turns beside none. -/
theorem interchange_fullTwist
    {W : FramedTwoBordism (circle.disjUnion circle) (circle.disjUnion circle)}
    (h : ((fullTwist 1).disjUnion (fullTwist 2)).IsVertComp
      ((fullTwist 3).disjUnion (fullTwist (-2))) W) :
    W.IsEquivalent ((fullTwist 4).disjUnion (FramedTwoBordism.id circle)) := by
  obtain ⟨U, hU, hU'⟩ := exists_isVertComp_fullTwist 1 3
  obtain ⟨V, hV, hV'⟩ := exists_isVertComp_fullTwist 2 (-2)
  refine FramedSurface.IsEquivalent.trans (interchange_isVertComp hU hV h)
    (isEquivalent_disjUnion hU' ?_)
  rw [← fullTwist_zero]
  exact hV'

open TwistedCylinder in
/-- Example: two cells turning equally, side by side, turn together: at each height both copies show
the frame of a single one, so neither is shifted or rescaled. -/
theorem fullTwist_disjUnion_fullTwist (n : ℤ) (s : ℝ) (i : Fin 2) :
    surfaceUntag (((fullTwist n).disjUnion (fullTwist n)).toSurface.frame
        (surfaceTag 0 (line s)) i) = turnedFrame (turns n) (line s) i ∧
      surfaceUntag (((fullTwist n).disjUnion (fullTwist n)).toSurface.frame
        (surfaceTag 1 (line s)) i) = turnedFrame (turns n) (line s) i := by
  have e := (surface_disjUnion (fullTwist n) (fullTwist n) (line s) i)
  have h : (fullTwist n).toSurface.frame (line s) = turnedFrame (turns n) (line s) :=
    indicator_of_mem (line_mem s) _
  exact ⟨e.2.2.1.trans (congrFun h i), e.2.2.2.trans (congrFun h i)⟩

open TwistedCylinder in
/-- Example: a closed torus beside a twisted cylinder. The torus is met at height zero and time one
only, while the cylinder goes on at every height. -/
theorem torus_disjUnion_fullTwist :
    surfaceTag 0 ((0 : ℝ), ((1 : ℝ), FramedTorus.pos 1 0 1 0)) ∈
        (FramedTorus.cell.disjUnion (fullTwist 1)).toSurface.carrier ∧
      surfaceTag 0 ((1 : ℝ), ((1 : ℝ), FramedTorus.pos 1 0 1 0)) ∉
        (FramedTorus.cell.disjUnion (fullTwist 1)).toSurface.carrier ∧
      ∀ s, surfaceTag 1 (line s) ∈
        (FramedTorus.cell.disjUnion (fullTwist 1)).toSurface.carrier := by
  refine ⟨Or.inl ⟨_, FramedTorus.mem_torusSet (by norm_num) (by norm_num), rfl⟩, fun h ↦ ?_,
    fun s ↦ Or.inr ⟨_, line_mem s, rfl⟩⟩
  obtain ⟨h0, -⟩ := (FramedSurface.surfaceTag_mem_disjUnion_left _ _).1 h
  norm_num at h0

/-- Example: two tori side by side are disjoint closed components, so their union is no cylinder
up to equivalence. -/
theorem torus_disjUnion_torus :
    (∀ p ∈ FramedTorus.torusSet, surfaceTag 0 p ≠ surfaceTag 1 p ∧
      surfaceTag 0 p ∈ (FramedTorus.cell.disjUnion FramedTorus.cell).toSurface.carrier ∧
      surfaceTag 1 p ∈ (FramedTorus.cell.disjUnion FramedTorus.cell).toSurface.carrier) ∧
    ¬ (FramedTorus.cell.disjUnion FramedTorus.cell).IsEquivalent (FramedTwoBordism.id _) := by
  refine ⟨fun p hp ↦ ⟨fun e ↦ pointTag_ne zero_ne_one _ _ (congrArg (·.2.2) e),
    Or.inl ⟨p, hp, rfl⟩, Or.inr ⟨p, hp, rfl⟩⟩, ?_⟩
  rintro ⟨K, -, f, g, ⟨hf, -, -⟩, -⟩
  have hp := FramedTorus.mem_torusSet (x := 1) (y := 0) (z := 1) (w := 0) (by norm_num)
    (by norm_num)
  rcases hf (Or.inl ⟨_, hp, rfl⟩) with ⟨_, hq, -⟩ | ⟨_, hq, -⟩ <;>
    exact Finset.notMem_empty _ hq

/-- Example: two births of a circle side by side. Below height zero the union is empty, at height
zero it has one point in each summand, and above height one it is two framed cylinders. -/
theorem birth_disjUnion_birth :
    (∀ q ∈ (FramedCap.cell.disjUnion FramedCap.cell).toSurface.carrier, 0 ≤ q.1 ∧
      (q.1 = 0 → q = surfaceTag 0 (0, (2, 0)) ∨ q = surfaceTag 1 (0, (2, 0)))) ∧
    ∀ p ∈ TwistedCylinder.cylinderSet, 1 < p.1 →
      (FramedCap.cell.disjUnion FramedCap.cell).toSurface.frame (surfaceTag 0 p) =
          (FramedCap.rim.disjUnion FramedCap.rim).toSurface.frame (surfaceTag 0 p) ∧
        (FramedCap.cell.disjUnion FramedCap.cell).toSurface.frame (surfaceTag 1 p) =
          (FramedCap.rim.disjUnion FramedCap.rim).toSurface.frame (surfaceTag 1 p) := by
  have hc : ∀ r ∈ FramedCap.diskSet, r.1 = 0 → r = ((0 : ℝ), ((2 : ℝ), (0 : Ambient))) := by
    rintro _ ⟨x, rfl⟩ h
    have h' : x 0 ^ 2 + x 1 ^ 2 = 0 := h
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    simp [FramedCap.param, FramedCap.sq2, h0, h1]
  refine ⟨?_, fun p hp hs ↦ ⟨?_, ?_⟩⟩
  · rintro _ (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact ⟨(FramedCap.height_nonneg hr : 0 ≤ r.1), fun h ↦ Or.inl (congrArg _ (hc r hr h))⟩
    · exact ⟨(FramedCap.height_nonneg hr : 0 ≤ r.1), fun h ↦ Or.inr (congrArg _ (hc r hr h))⟩
  all_goals
    simp only [FramedTwoBordism.disjUnion, FramedBordism.disjUnion, FramedCap.cell,
      FramedSurface.frame_disjUnion_left, FramedSurface.frame_disjUnion_right,
      FramedCap.frame_eq hs hp]

end CobordismLow.DisjointUnionSanity
