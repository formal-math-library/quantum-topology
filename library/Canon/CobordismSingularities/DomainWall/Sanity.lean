import Canon.CobordismSingularities.DomainWall
import Canon.CobordismSingularities.Cone
import Canon.CobordismSingularities.FreeBoundaryInclusion
import Canon.CobordismSingularities.LinkEvaluation
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.CobordismSingularities.Structured.OfFramed
import Canon.Lemmas.CobordismSingularities.DomainWall
import Canon.Lemmas.CobordismProgram.DomainWall.Sides
import Canon.Lemmas.CobordismSingularities.SidePaths

/-!
# Tests for the datum of domain walls

The link of a wall is one point of each side.  The positive one has the frame of the end of the
half-interval and the negative one the same frame with the radial vector reversed, and both occur
next to every wall of a bordism; there are walls, as the cone on the link has one, and with one
side left out it is no bordism.  Framed
bordisms go to the side of their sign, at distance one from the wall, and the distance does not
matter.  The two inclusions differ: a non-empty object on the positive side is in no component of
an object on the negative side.  They are what the interval that crosses the wall joins: its source
is, up to a path, a cube with its frame put on the negative side and its target one put on the
positive side, with the same values of the framing.  Followed by the positive part the positive
inclusion is that of the bordisms with empty free boundary.
-/


namespace CobordismSingularities.DomainWallSanity

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat CobordismProgram

variable {n : ℕ}

/-- The points of the link: the positive one at the place `0`, the negative one at the place
`1`, over the box of a link. -/
theorem link_point {z : (wallDatum n).toShape.Graph 0 0}
    (hz : z ∈ (wallDatum n).link 0 PUnit.unit 0) :
    z.1.1.2 ∈ boxFamily (linkIntervals (n + 1) 0) ∧
      ((z.2.proj.ofTopology = true ∧ z.1.1.1 = shiftInf 0 0) ∨
        (z.2.proj.ofTopology = false ∧ z.1.1.1 = shiftInf 1 0)) := by
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
  obtain ⟨h1, h2, -, h4⟩ := mem_wallPoints.1 hβ
  refine ⟨h2, ?_⟩
  fin_cases β
  · exact Or.inl ⟨congrArg (fun y => y.proj.ofTopology) h4, by simpa using h1⟩
  · exact Or.inr ⟨congrArg (fun y => y.proj.ofTopology) h4, by simpa using h1⟩

/-- The frames of the two points: a vector keeps its components along the wall, and its radial
component, read by the last frame vector, is kept on the positive and negated on the negative
point. -/
theorem link_frame {z : (wallDatum n).toShape.Graph 0 0}
    (hz : z ∈ (wallDatum n).link 0 PUnit.unit 0) :
    ((show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) (Fin.last n) =
        if (show Bool from z.2.proj.ofTopology) then z.1.2.2 0 else -z.1.2.2 0) ∧
      ∀ q : Fin n, (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) q.castSucc =
        z.1.2.2 q.succ := by
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
  obtain ⟨-, -, -, h4⟩ := mem_wallPoints.1 hβ
  have key : ∀ p : Fin (n + 1), (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) p =
      (if wallPointSide β = false ∧ finRotate (n + 1) p = 0 then LinearEquiv.neg ℝ
        else LinearEquiv.refl ℝ ℝ) (z.1.2.2 (finRotate (n + 1) p)) := by
    intro p
    rw [h4]
    show (halfIntervalFrame n).repr.symm (WithLp.toLp 2 fun d : Fin (n + 1) =>
      (if wallPointSide β = false ∧ d = 0 then LinearEquiv.neg ℝ else LinearEquiv.refl ℝ ℝ)
        (z.1.2.2 d)) p = _
    simp [halfIntervalFrame, OrthonormalBasis.reindex, finRotate_apply,
      EuclideanSpace.basisFun, Equiv.piCongrLeft'_apply]
  have hs : z.2.proj.ofTopology = wallPointSide β := congrArg (fun y => y.proj.ofTopology) h4
  refine ⟨?_, fun q => ?_⟩
  · rw [key, finRotate_last, hs]
    cases wallPointSide β <;> simp
  · rw [key, finRotate_apply, Fin.coeSucc_eq_succ]
    simp [Fin.succ_ne_zero]

/-- The positive point is the end of the standard half-interval. -/
theorem positive_point_eq_end {w : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0}
    (hw : w ∈ (halfIntervalEnd n).cell.1.2 (0 : Fin 1)) :
    ((((shiftInf 0 w.1.1.1, w.1.1.2), (shiftInf 0 w.1.2.1, w.1.2.2)),
      ⟨WithTopology.toTopology ⊥ true, w.2.snd⟩) : (wallDatum n).toShape.Graph 0 0) ∈
        (wallDatum n).link 0 PUnit.unit 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := (StrSimplex.mem_graphInf_box _ _ _ w).1 hw
  refine Set.mem_iUnion.2 ⟨0, mem_wallPoints.2 ⟨by simp [h1], h2, by rw [h3], ?_⟩⟩
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  show w.2.snd = wallFrame n true w.1.2.2
  rw [h4]
  show (halfIntervalFrame n).repr.symm (WithLp.toLp 2 w.1.2.2) =
    (halfIntervalFrame n).repr.symm (WithLp.toLp 2 fun d : Fin (n + 1) =>
      (if true = false ∧ d = 0 then LinearEquiv.neg ℝ else LinearEquiv.refl ℝ ℝ) (w.1.2.2 d))
  simp

/-- **The spaces of the datum.**  As a structured datum its space of codimension zero is two
points, the sides, and that of codimension one a single point: the manifolds and their walls are
framed. -/
theorem toStructured_bases (n : ℕ) :
    Nonempty (((wallDatum n).toStructured.bundle 0).Base ≃ₜ Bool) ∧
      Nonempty (((wallDatum n).toStructured.bundle 1).Base ≃ₜ (PUnit : Type)) := by
  have : ∀ j : Fin 2, DiscreteTopology ((wallDatum n).toStructured.bundle j).Base := fun j =>
    inferInstanceAs (DiscreteTopology (WithDiscreteTopology ((wallDatum n).Label j)))
  refine ⟨⟨⟨WithTopology.equiv _ _, ?_, ?_⟩⟩, ⟨⟨WithTopology.equiv _ _, ?_, ?_⟩⟩⟩ <;>
    exact continuous_of_discreteTopology

/-- **`E_1 = X_1 × {x, y}`.**  At every time of the box the link is exactly two points, one of
each side. -/
theorem link_two_points (n : ℕ) {t : Fin (n + 1) → ℝ} {u : ExtSimplex 0}
    (ht : (t, u) ∈ boxFamily (linkIntervals (n + 1) 0)) (s : Bool) :
    ∃! v : ℕ → ℝ, ∃ z ∈ (wallDatum n).link 0 PUnit.unit 0,
      z.1.1 = (v, (t, u)) ∧ z.2.proj.ofTopology = s := by
  refine ⟨shiftInf (if s then 0 else 1) 0, ?_, ?_⟩
  · refine ⟨(((shiftInf (if s then 0 else 1) 0, (t, u)), (shiftInf 0 0, 0)),
      ⟨WithTopology.toTopology ⊥ s, wallFrame n s 0⟩), Set.mem_iUnion.2
        ⟨if s then 0 else 1, mem_wallPoints.2 ?_⟩, rfl, rfl⟩
    cases s <;> exact ⟨by simp, ht, rfl, rfl⟩
  · rintro v ⟨z, hz, hzv, hzs⟩
    rcases (link_point hz).2 with ⟨hb, hp⟩ | ⟨hb, hp⟩ <;> rw [hb] at hzs <;> subst hzs <;>
      exact ((congrArg Prod.fst hzv).symm.trans hp).trans (by simp)

/-- Next to every point of a wall there are regular points of both sides. -/
theorem both_sides_at_wall {m : SegalGamma} {K : (Fin (n + 1) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (p : (((wallDatum n).bord.obj m).obj K).obj L) (β : Fin m)
    {zS : (wallDatum n).toShape.Graph 1 L.unop.len} (hS : zS ∈ p.1.2 1 β) (s : Bool) :
    ∃ z ∈ p.1.2 0 β, z.2.proj.ofTopology = s ∧ z.1.1.2 = zS.1.1.2 ∧ z.1.1.1 0 = 0 :=
  wallDatum_exists_both_sides p β hS s

/-- There are walls: the cone on the link has one, with both sides next to it. -/
theorem exists_wall (n : ℕ) :
    (((wallDatum n).cone PUnit.unit).1.2 1 (0 : Fin 1)).Nonempty ∧
      ∀ s : Bool, ∃ z ∈ ((wallDatum n).cone PUnit.unit).1.2 0 (0 : Fin 1),
        z.2.proj.ofTopology = s := by
  let z : (wallDatum n).toShape.Graph (Fin.last 1) 0 :=
    ((((0 : ℕ → ℝ), (fun _ => 1 / 2, ExtSimplex.vertex 0)),
      ((0 : ℕ → ℝ), (0 : Fin (n + 1) → ℝ))),
      ⟨WithTopology.toTopology ⊥ PUnit.unit, vertexFrame (wallDatum n).length_le 0⟩)
  have hz : z ∈ ((wallDatum n).cone PUnit.unit).1.2 (Fin.last 1) (0 : Fin 1) := by
    refine ((wallDatum n).coneGraphs_last PUnit.unit (0 : Fin 1)).symm.subset
      ⟨rfl, fun q => ?_, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl⟩
    rw [(SingularityDatum.coneIntervals_span q _).1, (SingularityDatum.coneIntervals_span q _).2]
    norm_num [z]
  refine ⟨⟨z, hz⟩, fun s => ?_⟩
  obtain ⟨y, hy, hs, -⟩ :=
    wallDatum_exists_both_sides ((wallDatum n).cone PUnit.unit) (0 : Fin 1) hz s
  exact ⟨y, hy, hs⟩

/-- **Non-example.** The cone on the link with the negative side left out is no manifold with a
domain wall: a wall is never at the end of one side alone. -/
theorem not_one_sided (n : ℕ) :
    ¬ (wallDatum n).toShape.IsTuple ((wallDatum n).cone PUnit.unit).1.1
      (Fin.cases (fun β => ((wallDatum n).cone PUnit.unit).1.2 0 β ∩
          {z | z.2.proj.ofTopology = (true : Bool)})
        fun j β => ((wallDatum n).cone PUnit.unit).1.2 j.succ β) := by
  intro h
  obtain ⟨⟨zS, hS⟩, -⟩ := exists_wall n
  let p : (((wallDatum n).bord.obj (1 : ℕ)).obj (op (morphismIndex (n + 1) 1))).obj (op ⦋0⦌) :=
    ⟨(((wallDatum n).cone PUnit.unit).1.1,
      Fin.cases (fun β => ((wallDatum n).cone PUnit.unit).1.2 0 β ∩
          {z | z.2.proj.ofTopology = (true : Bool)})
        fun j β => ((wallDatum n).cone PUnit.unit).1.2 j.succ β), h⟩
  obtain ⟨y, ⟨-, hy⟩, hs, -⟩ := wallDatum_exists_both_sides p (0 : Fin 1) (zS := zS) hS false
  exact Bool.false_ne_true (hs.symm.trans hy)

/-- A framed bordism on the side `s` lies at the distance one from the wall on this side, over
the same intervals, with its body coordinates behind; every tangent vector is moved with its point
and keeps its value in the framing. -/
theorem sideInclusion_place (s : Bool) (m : SegalGamma)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (p : (((PBordFrGamma (n + 1) (n + 1)).obj m).obj K).obj L) (β : Fin m) :
    let q := (((wallSideInclusion n s).app m).app K).app L p
    q.1.1.1 = p.1.1 ∧
      (∀ w ∈ p.1.2 β, ∃ z ∈ q.1.1.2 β, (∀ i, z.1.1.1 (i + 1) = w.1.1.1 i) ∧
        z.1.1.2 = w.1.1.2 ∧ (∀ i, z.1.2.1 (i + 1) = w.1.2.1 i) ∧ z.1.2.1 0 = 0 ∧
          z.1.2.2 = w.1.2.2 ∧ z.2 = w.2) ∧
      ∀ z ∈ q.1.1.2 β, z.1.1.1 0 = if s then 1 else -1 :=
  ⟨rfl, fun w hw => ⟨_, ⟨w, hw, rfl⟩, fun _ => rfl, rfl, fun _ => rfl, rfl, rfl, rfl⟩, by
    rintro _ ⟨w, -, rfl⟩
    rfl⟩

/-- The positive part of a framed bordism put on the negative side is empty; of one put on the
positive side it is everything. -/
theorem sideInclusion_plusPart (m : SegalGamma)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (p : (((PBordFrGamma (n + 1) (n + 1)).obj m).obj K).obj L) (β : Fin m) :
    ((((wallSideInclusion n false).app m).app K).app L p).plus.1.1.2 β = ∅ ∧
      ((((wallSideInclusion n true).app m).app K).app L p).plus.1.1.2 β =
        ((((wallSideInclusion n true).app m).app K).app L p).1.1.2 β := by
  refine ⟨Set.eq_empty_of_forall_notMem ?_, Set.inter_eq_left.2 ?_⟩
  · rintro z ⟨hz, h⟩
    have h0 := (sideInclusion_place false m K L p β).2.2 z hz
    have h' : (0 : ℝ) ≤ z.1.1.1 0 := h
    rw [h0] at h'
    norm_num at h'
  · intro z hz
    show (0 : ℝ) ≤ z.1.1.1 0
    rw [(sideInclusion_place true m K L p β).2.2 z hz]
    norm_num

/-- A framed bordism on the positive side, seen in the bordisms with free boundary, is that
bordism with empty free boundary. -/
theorem plusPart_sideInclusion (n : ℕ) :
    wallSideInclusion n true ≫ PBordFrWallGamma.plusPart n (n + 1) = freeBoundaryInclusion n := by
  ext m K L p : 8
  refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
  funext β
  exact Set.inter_eq_left.2 (GraphInf.shift_subset_halfSpace (p.1.2 β))

/-- Each of the two inclusions is injective. -/
theorem sideInclusion_injective (s : Bool) (m : SegalGamma)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ) :
    Function.Injective ((((wallSideInclusion n s).app m).app K).app L) := fun _ _ h =>
  Subtype.ext (Prod.ext (congrArg (fun r => r.1.1.1) h :) (funext fun β =>
    Set.image_injective.2 (GraphInf.shift_injective _) (congrArg (fun r => r.1.1.2 β) h :)))

/-- **The two inclusions differ.**  A non-empty object put on the positive side is in the component
of no object put on the negative side. -/
theorem sides_ne {m : SegalGamma} {K : (Fin (n + 1) → SimplexCategory)ᵒᵖ}
    (hK : (K.unop 0).len = 0)
    (p q : (((PBordFrGamma (n + 1) (n + 1)).obj m).obj K) _⦋0⦌) (β : Fin m)
    (hp : (p.1.2 β).Nonempty) :
    SSet.π₀.mk ((((wallSideInclusion n true).app m).app K).app (op ⦋0⦌) p) ≠
      SSet.π₀.mk ((((wallSideInclusion n false).app m).app K).app (op ⦋0⦌) q) := by
  intro h
  have h1 := (plus_eq_empty_congr hK β h).2 (sideInclusion_plusPart m K _ q β).1
  rw [(sideInclusion_plusPart m K _ p β).2] at h1
  obtain ⟨w, hw⟩ := hp
  obtain ⟨z, hz, -⟩ := (sideInclusion_place true m K _ p β).2.1 w hw
  exact (Set.eq_empty_iff_forall_notMem.1 h1) z hz

/-- The distance from the wall is harmless: at any other distance on the same side the included
bordism is in the same component. -/
theorem distance_harmless (s : Bool) {a : ℝ} (ha : 0 < (if s then 1 else -1) * a)
    (m : SegalGamma) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ)
    (p : (((PBordFrGamma (n + 1) (n + 1)).obj m).obj K) _⦋0⦌) :
    SSet.π₀.mk ((((wallSideInclusion n s).app m).app K).app (op ⦋0⦌) p) =
      SSet.π₀.mk ((((PBordFrWallGamma.sideInclusion n (n + 1) a
        (right_ne_zero_of_mul ha.ne')).app m).app K).app (op ⦋0⦌) p) := by
  let a₀ : ℝ := if s then 1 else -1
  refine (exists_edge_sideInclusion (a := a₀) (left_ne_zero_of_mul ha.ne')
    (ψ := fun _ => a₀ - a) contDiff_const p (fun _ _ => le_rfl) (fun _ _ _ => ?_) _ rfl
    fun β => ?_).elim SSet.π₀.sound
  · show 0 < a₀ * (a₀ - (a₀ - a))
    rwa [sub_sub_cancel]
  have hd : ∀ (x : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ)) (v : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ)),
      fderiv ℝ (fun _ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) => a₀ - a) x v = 0 := fun x v => by
    simp
  ext z
  show z ∈ GraphInf.shift a '' p.1.2 β ↔ _ ∈ GraphInf.shift a₀ '' p.1.2 β
  have key : ∀ w, Fold.moveTriple (fun _ => a₀ - a) z = GraphInf.shift a₀ w ↔
      z = GraphInf.shift a w := fun w => by
    obtain ⟨⟨⟨x, t⟩, u, v⟩, e⟩ := z
    simp only [Fold.moveTriple, GraphInf.shift, Prod.ext_iff, hd, add_zero, Function.update_eq_self]
    refine and_congr (and_congr (and_congr
      ⟨fun h => funext fun i => ?_, fun h => funext fun i => ?_⟩ Iff.rfl) Iff.rfl) Iff.rfl
    · cases i with
      | zero =>
        have := congrFun h 0
        simp [shiftInf] at this ⊢
        linarith
      | succ i => simpa [shiftInf] using congrFun h (i + 1)
    · cases i with
      | zero =>
        have := congrFun h 0
        simp [shiftInf] at this ⊢
        linarith
      | succ i => simpa [shiftInf] using congrFun h (i + 1)
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, ((key w).2 rfl).symm⟩
  · rintro ⟨w, hw, e⟩
    exact ⟨w, hw, ((key w).1 e.symm).symm⟩

/-- **The sides are the ends of the crossing.**  The source, for `i = 0`, of the interval that
crosses the wall is in the component of the cube with its frame put on the negative side, and the
target, for `i = 1`, in that of the cube put on the positive side. -/
theorem crossingEnd_component (n : ℕ) (i : Fin 2) :
    SSet.π₀.mk ((((wallSideInclusion n (decide (i = 1))).app (1 : ℕ)).app _).app (op ⦋0⦌)
        (crossingCube (crossingEndHom n i).op)) =
      SSet.π₀.mk ((((PBordFrWallGamma n (n + 1)).obj (1 : ℕ)).map (crossingEndHom n i).op).app
        (op ⦋0⦌) (PBordFrWallGamma.crossing n)) := by
  refine (exists_edge_crossing (crossingEndHom n i).op ?_ (crossingCube _) rfl rfl
    fun x hx => ?_).elim SSet.π₀.sound
  · cases decide (i = 1) <;> norm_num
  · obtain ⟨h1, h2⟩ := (mem_boxFamily_crossingEnd n i x).1 hx
    refine ⟨h1, ?_⟩
    fin_cases i <;> simp at h2 ⊢ <;> linarith

/-- The framing of an end of the crossing is that of the cube put on its side, at the same
times and on the same tangent vectors, and the two lie on the same side. -/
theorem crossingEnd_frame (n : ℕ) (i : Fin 2) {z}
    (hz : z ∈ ((((PBordFrWallGamma n (n + 1)).obj (1 : ℕ)).map (crossingEndHom n i).op).app
        (op ⦋0⦌) (PBordFrWallGamma.crossing n)).1.1.2 0) :
    ∃ z' ∈ ((((wallSideInclusion n (decide (i = 1))).app (1 : ℕ)).app _).app (op ⦋0⦌)
        (crossingCube (crossingEndHom n i).op)).1.1.2 0,
      z'.1.1.2 = z.1.1.2 ∧ z'.1.2.2 = z.1.2.2 ∧ z'.2 = z.2 ∧ 0 < z'.1.1.1 0 * z.1.1.1 0 := by
  obtain ⟨hb, hx, -, hv⟩ := (mem_crossingEnd n i z).1 hz
  refine ⟨_, ⟨((((0 : ℕ → ℝ), z.1.1.2), ((0 : ℕ → ℝ), z.1.2.2)),
    ⟨PUnit.unit, crossingFrame n z.1.2.2⟩), (mem_crossingCube _ _).2 ⟨rfl, hb, rfl, rfl⟩, rfl⟩,
    rfl, rfl, hv.symm, ?_⟩
  show 0 < (if decide (i = 1) then (1 : ℝ) else -1) * z.1.1.1 0
  rw [hx, extendZero_one_zero]
  obtain ⟨-, h2⟩ := (mem_boxFamily_crossingEnd n i _).1 hb
  fin_cases i <;> simp at h2 ⊢ <;> linarith

end CobordismSingularities.DomainWallSanity
