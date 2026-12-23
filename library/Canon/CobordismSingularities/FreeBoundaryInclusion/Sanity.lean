import Canon.Bordism.Higher.FramedBoundary.Sanity
import Canon.CobordismProgram.FreeBoundary.Sanity
import Canon.CobordismSingularities.FreeBoundaryInclusion
import Canon.Lemmas.CobordismSingularities.InclusionHeight
import Canon.Lemmas.CobordismSingularities.ObjectPaths
import Canon.Lemmas.CobordismSingularities.SidePaths
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Tests for the inclusion of the framed bordisms among those with free boundary

* The included bordisms have empty free boundary, the intervals of the original and the height `1`
  over the hyperplane; the inclusion is injective on simplices and misses the half-interval.
* The included point is the open unit cube with the standard framing.
* The height is harmless: an included bordism lies in the component of its image at any other
  positive height.
* The inclusion agrees with the half-interval, the one-morphism that makes a point free: the
  target of the half-interval has at each time and on each vector the value of the framing of the
  cube with the frame of the interval, included, and is in the component of this included cube.
* Whether the target of a 1-morphism is empty depends only on its component, so the half-interval
  is not in the component of an empty 1-morphism.
-/

namespace CobordismSingularities.FreeBoundaryInclusionSanity

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismProgram

variable {n : ℕ} {m : SegalGamma} {K : (Fin (n + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- An included bordism has empty free boundary. -/
theorem colouredBoundary_empty (q : (((PBordFrGamma (n + 1) (n + 1)).obj m).obj K).obj L)
    (β : Fin m) :
    StableBdryTuple.colouredBoundary
      ((((freeBoundaryInclusion n).app m).app K).app L q).1 β = ∅ :=
  FramedBoundarySanity.colouredBoundary_inclusion q β

/-- Every triple of an included bordism has height `1` and the time of a triple of the
original. -/
theorem height_one (q : (((PBordFrGamma (n + 1) (n + 1)).obj m).obj K).obj L) (β : Fin m) {z}
    (hz : z ∈ ((((freeBoundaryInclusion n).app m).app K).app L q).1.1.2 β) :
    z.1.1.1 0 = 1 ∧ z.1.2.1 0 = 0 ∧ ∃ w ∈ q.1.2 β, w.1.1.2 = z.1.1.2 ∧ w.2 = z.2 := by
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨rfl, rfl, w, hw, rfl, rfl⟩

/-- The included bordism has the intervals of the original. -/
theorem intervals (q : (((PBordFrGamma (n + 1) (n + 1)).obj m).obj K).obj L) :
    ((((freeBoundaryInclusion n).app m).app K).app L q).1.1.1 = q.1.1 :=
  rfl

/-- The included bordism is the original one with a coordinate put in front, `1` for points and `0`
for vectors: times, time components and values of the framing are kept, and nothing is lost. -/
theorem mem_iff (q : (((PBordFrGamma (n + 1) (n + 1)).obj m).obj K).obj L) (β : Fin m)
    (z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) L.unop.len) :
    z ∈ ((((freeBoundaryInclusion n).app m).app K).app L q).1.1.2 β ↔
      ∃ w ∈ q.1.2 β, z.1.1.1 0 = 1 ∧ (∀ p, z.1.1.1 (p + 1) = w.1.1.1 p) ∧
        z.1.2.1 0 = 0 ∧ (∀ p, z.1.2.1 (p + 1) = w.1.2.1 p) ∧
        z.1.1.2 = w.1.1.2 ∧ z.1.2.2 = w.1.2.2 ∧ z.2 = w.2 := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl, fun _ => rfl, rfl, fun _ => rfl, rfl, rfl, rfl⟩
  · rintro ⟨w, hw, h0, hs, g0, gs, ht, hv, hval⟩
    refine ⟨w, hw, Prod.ext (Prod.ext (Prod.ext (funext fun p => ?_) ht.symm)
      (Prod.ext (funext fun p => ?_) hv.symm)) hval.symm⟩
    · cases p with
      | zero => exact h0.symm
      | succ p => exact (hs p).symm
    · cases p with
      | zero => exact g0.symm
      | succ p => exact (gs p).symm

/-- The inclusion is injective on simplices. -/
theorem injective (q q' : (((PBordFrGamma (n + 1) (n + 1)).obj m).obj K).obj L)
    (h : (((freeBoundaryInclusion n).app m).app K).app L q =
      (((freeBoundaryInclusion n).app m).app K).app L q') : q = q' := by
  have h' := congrArg (fun p => p.1.1) h
  have hG : ∀ β, GraphInf.shift 1 '' q.1.2 β = GraphInf.shift 1 '' q'.1.2 β := fun β =>
    congrFun (congrArg Prod.snd h') β
  refine Subtype.ext (Prod.ext (congrArg (fun p => p.1) h' :) (funext fun β => ?_))
  refine Set.image_injective.2 (fun z w e => ?_) (hG β)
  have hx : ∀ (a : ℝ) (v v' : ℕ → ℝ), shiftInf a v = shiftInf a v' → v = v' := fun a v v' hv =>
    funext fun p => congrFun hv (p + 1)
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) (congrArg Prod.snd e :)
  · exact hx 1 _ _ (congrArg (fun u => u.1.1.1) e)
  · exact congrArg (fun u => u.1.1.2) e
  · exact hx 0 _ _ (congrArg (fun u => u.1.2.1) e)
  · exact congrArg (fun u => u.1.2.2) e

/-- The included point carries the standard framing: its times are those of the open unit cube,
and over each of them every vector of the time directions has itself as value. -/
theorem point_standard_framing (n : ℕ) (t u : Fin (n + 1) → ℝ)
    (v : TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1))))) :
    (∃ z ∈ ((((freeBoundaryInclusion n).app (1 : ℕ)).app _).app _
        (PBordFrGamma.point (n + 1))).1.1.2 0,
      z.1.1.2.1 = t ∧ z.1.2.2 = u ∧ z.2 = v) ↔
      (∀ i, 0 < t i ∧ t i < 1) ∧ v = ⟨PUnit.unit, WithLp.toLp 2 u⟩ := by
  constructor
  · rintro ⟨z, ⟨w, hw, rfl⟩, rfl, rfl, rfl⟩
    obtain ⟨-, ht, -, hv⟩ := (PBordFrGamma.mem_point_graph (n + 1) w).1 hw
    exact ⟨ht, hv⟩
  · rintro ⟨ht, rfl⟩
    exact ⟨_, ⟨(((0, t, ExtSimplex.vertex 0), (0, u)), ⟨PUnit.unit, WithLp.toLp 2 u⟩),
      (PBordFrGamma.mem_point_graph (n + 1) _).2 ⟨rfl, ht, rfl, rfl⟩, rfl⟩, rfl, rfl, rfl⟩

/-- The height `1` is harmless: an included bordism is in the component of the same bordism
included at any other positive height. -/
theorem height_harmless {a : ℝ} (ha : 0 < a)
    (q : (((PBordFrGamma (n + 1) (n + 1)).obj m).obj K) _⦋0⦌) :
    SSet.π₀.mk ((((freeBoundaryInclusion n).app m).app K).app (op ⦋0⦌) q) =
      SSet.π₀.mk ((((PBordFrBdryGamma.inclusionAt n (n + 1) a ha.ne').app m).app K).app
        (op ⦋0⦌) q) :=
  (exists_edge_inclusionAt ha q).elim SSet.π₀.sound

/-- **Non-example.** The half-interval is not an included framed bordism. -/
theorem halfInterval_not_mem
    (q : (((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)).obj (op (arrowIndex n))) _⦋0⦌) :
    (((freeBoundaryInclusion n).app (1 : ℕ)).app (op (arrowIndex n))).app (op ⦋0⦌) q ≠
      halfInterval n :=
  FreeBoundarySanity.inclusion_ne q

/-- The vertex at large height of the multi-index of the 1-morphisms. -/
def lastVertex (n : ℕ) : zeroIndex (n + 1) ⟶ morphismIndex (n + 1) 1 :=
  fun _ => SimplexCategory.const ⦋0⦌ _ (Fin.last _)

/-- The constant maps at the last vertices are kept by the equalities of multi-indices. -/
theorem lastVertex_comp_eqToHom {c c' : Fin (n + 1) → SimplexCategory} (e : c = c') :
    ((fun _ => SimplexCategory.const ⦋0⦌ _ (Fin.last _) : zeroIndex (n + 1) ⟶ c) ≫ eqToHom e) =
      fun _ => SimplexCategory.const ⦋0⦌ _ (Fin.last _) := by
  subst e
  exact Category.comp_id _

/-- The target of a 1-morphism is empty. -/
def TargetEmpty {L : SimplexCategoryᵒᵖ}
    (p : (((freeBoundaryBord n).obj (1 : ℕ)).obj (op (morphismIndex (n + 1) 1))).obj L) : Prop :=
  ((((freeBoundaryBord n).obj (1 : ℕ)).map (lastVertex n).op).app L p).1.1.2 0 = ∅

/-- Whether the target is empty is constant along paths. -/
theorem targetEmpty_edge
    {x y : (((freeBoundaryBord n).obj (1 : ℕ)).obj (op (morphismIndex (n + 1) 1))) _⦋0⦌}
    (e : SSet.Edge x y) : TargetEmpty x ↔ TargetEmpty y := by
  let X := ((freeBoundaryBord n).obj (1 : ℕ)).obj (op (morphismIndex (n + 1) 1))
  let T := ((freeBoundaryBord n).obj (1 : ℕ)).map (lastVertex n).op
  have key : ∀ i : Fin 2, TargetEmpty (X.map (SimplexCategory.δ i).op e.edge) ↔
      TargetEmpty e.edge := fun i => by
    have hnat : T.app (op ⦋0⦌) (X.map (SimplexCategory.δ i).op e.edge) =
        (((freeBoundaryBord n).obj (1 : ℕ)).obj (op (zeroIndex (n + 1)))).map
          (SimplexCategory.δ i).op (T.app (op ⦋1⦌) e.edge) :=
      NatTrans.naturality_apply T (SimplexCategory.δ i).op e.edge
    show (T.app (op ⦋0⦌) (X.map (SimplexCategory.δ i).op e.edge)).1.1.2 0 = ∅ ↔
      (T.app (op ⦋1⦌) e.edge).1.1.2 0 = ∅
    rw [hnat]
    constructor
    · exact eq_empty_of_preimage_object (T.app (op ⦋1⦌) e.edge).1 rfl 0 _
    · intro h
      show GraphInf.map _ ⁻¹' (T.app (op ⦋1⦌) e.edge).1.1.2 0 = ∅
      rw [h, Set.preimage_empty]
  exact ((iff_of_eq (congrArg TargetEmpty e.src_eq)).symm.trans (key 1)).trans
    ((key 0).symm.trans (iff_of_eq (congrArg TargetEmpty e.tgt_eq)))

/-- Whether the target is empty depends only on the component. -/
theorem targetEmpty_congr
    {x y : (((freeBoundaryBord n).obj (1 : ℕ)).obj (op (morphismIndex (n + 1) 1))) _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) : TargetEmpty x ↔ TargetEmpty y := by
  have := congrArg (SSet.π₀.lift TargetEmpty fun _ _ e => propext (targetEmpty_edge e)) h
  simpa using this

/-- The target of the half-interval is not empty. -/
theorem not_targetEmpty_halfIntervalCell : ¬ TargetEmpty (halfIntervalCell n) := by
  intro h
  have e : ((freeBoundaryBord n).obj (1 : ℕ)).map
        (eqToHom (morphismIndex_one_eq n)).op ≫
      ((freeBoundaryBord n).obj (1 : ℕ)).map (lastVertex n).op =
        ((freeBoundaryBord n).obj (1 : ℕ)).map
          (show zeroIndex (n + 1) ⟶ arrowIndex n from
            fun _ => SimplexCategory.const ⦋0⦌ _ (Fin.last _)).op := by
    rw [← Functor.map_comp, ← op_comp]
    exact congrArg (fun v => ((freeBoundaryBord n).obj (1 : ℕ)).map (Quiver.Hom.op v))
      (lastVertex_comp_eqToHom (morphismIndex_one_eq n))
  have h' : (FreeBoundarySanity.targetEnd n).1.1.2 0 = ∅ := by
    unfold FreeBoundarySanity.targetEnd
    rw [← e]
    exact h
  let y : Total 1 (n + 1) 0 := (fun _ => 7 / 8 - 1 / 2, fun _ => 7 / 8, ExtSimplex.vertex 0)
  have hz := FreeBoundarySanity.targetEnd_mem y 0 (fun i => ⟨by norm_num [y], by norm_num [y]⟩)
    (by norm_num [y]) (by norm_num [y])
  rw [h'] at hz
  exact hz

/-- **Non-example.** A 1-morphism with empty target is not in the component of the
half-interval. -/
theorem mk_ne_halfIntervalCell
    {x : (((freeBoundaryBord n).obj (1 : ℕ)).obj (op (morphismIndex (n + 1) 1))) _⦋0⦌}
    (hx : TargetEmpty x) : SSet.π₀.mk x ≠ SSet.π₀.mk (halfIntervalCell n) := fun h =>
  not_targetEmpty_halfIntervalCell ((targetEmpty_congr h).1 hx)

/-- The target of the half-interval is the positive part of that of the interval that crosses a
wall, and its framing is that of the included cube, at the same times and on the same vectors. -/
theorem halfInterval_target_frame (n : ℕ) {z}
    (hz : z ∈ (StableWallTuple.plus ((((PBordFrWallGamma n (n + 1)).obj (1 : ℕ)).map
      (crossingEndHom n 1).op).app (op ⦋0⦌) (PBordFrWallGamma.crossing n))).1.1.2 0) :
    ∃ z' ∈ ((((freeBoundaryInclusion n).app (1 : ℕ)).app _).app (op ⦋0⦌)
        (crossingCube (crossingEndHom n 1).op)).1.1.2 0,
      z'.1.1.2 = z.1.1.2 ∧ z'.1.2.2 = z.1.2.2 ∧ z'.2 = z.2 := by
  obtain ⟨hb, -, -, hv⟩ := (mem_crossingEnd n 1 z).1 hz.1
  exact ⟨_, ⟨((((0 : ℕ → ℝ), z.1.1.2), ((0 : ℕ → ℝ), z.1.2.2)),
    ⟨PUnit.unit, crossingFrame n z.1.2.2⟩), (mem_crossingCube _ _).2 ⟨rfl, hb, rfl, rfl⟩, rfl⟩,
    rfl, rfl, hv.symm⟩

/-- **The target of the half-interval is an included point**: it lies in the component of the
included cube with the frame of the interval. -/
theorem halfInterval_target_component (n : ℕ) :
    SSet.π₀.mk ((((freeBoundaryInclusion n).app (1 : ℕ)).app _).app (op ⦋0⦌)
        (crossingCube (crossingEndHom n 1).op)) =
      SSet.π₀.mk (FreeBoundarySanity.targetEnd n) := by
  let v := crossingEndHom n 1
  have hI : (crossingCube v.op).1.1 = (FreeBoundarySanity.targetEnd n).1.1.1 :=
    funext fun i => congrArg (IntSimplex.reindex (v i).toOrderHom)
      (congrFun FreeBoundarySanity.intervals_crossing i).symm
  obtain ⟨e⟩ := exists_edge_crossing v.op (a := 1) one_ne_zero (crossingCube v.op)
    rfl rfl fun x hx => by
      rw [hI] at hx
      exact ⟨((FreeBoundarySanity.targetEnd_box_iff x.1 x.2).1 hx).1, by
      have := ((FreeBoundarySanity.targetEnd_box_iff x.1 x.2).1 hx).2
      linarith⟩
  have h := congrArg (SSet.mapπ₀ (((PBordFrWallGamma.plusPart n (n + 1)).app (1 : ℕ)).app _))
    (SSet.π₀.sound e)
  have h1 : StableWallTuple.plus ((((PBordFrWallGamma n (n + 1)).obj (1 : ℕ)).map v.op).app
      (op ⦋0⦌) (PBordFrWallGamma.crossing n)) = FreeBoundarySanity.targetEnd n :=
    (congrArg (fun T => T.app (op ⦋0⦌) (PBordFrWallGamma.crossing n))
      (((PBordFrWallGamma.plusPart n (n + 1)).app (1 : ℕ)).naturality v.op) :).trans
        (congrArg ((((freeBoundaryBord n).obj (1 : ℕ)).map v.op).app (op ⦋0⦌))
          FreeBoundarySanity.plusPart_crossing)
  have h2 : StableWallTuple.plus ((((PBordFrWallGamma.sideInclusion n (n + 1) 1
      one_ne_zero).app (1 : ℕ)).app _).app (op ⦋0⦌) (crossingCube (crossingEndHom n 1).op)) =
      (((freeBoundaryInclusion n).app (1 : ℕ)).app _).app (op ⦋0⦌)
        (crossingCube (crossingEndHom n 1).op) :=
    congrArg (fun T => ((T.app (1 : ℕ)).app _).app (op ⦋0⦌)
        (crossingCube (crossingEndHom n 1).op))
      (DomainWallSanity.plusPart_sideInclusion_one n (n + 1))
  exact (congrArg SSet.π₀.mk h2).symm.trans (h.trans (congrArg SSet.π₀.mk h1))

end CobordismSingularities.FreeBoundaryInclusionSanity
