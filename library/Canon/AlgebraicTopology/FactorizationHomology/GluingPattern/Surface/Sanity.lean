import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Surface
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the surface of a gluing pattern

* The structure: the projection of `Σ(P)` to the plane is a local diffeomorphism with the
  identity as differential, and it preserves orientation, so the smooth structure and the
  orientation of `Σ(P)` are those of the plane, pulled back; the set of points of `Σ(P)` is
  small in every universe and its topology has a countable basis.
* The disc: over the strip `0 < y < 1` the projection is bijective; for the pattern of rank `0`
  the projection is injective with the strip as image, so `Σ(P)` is the disc.
* The handles: `Σ(P)` meets the lower edge of the disc exactly over the `2 n` boundary
  intervals, and the points over the middles of the intervals `P(i)` and `P(i')` are joined by a
  path outside the disc, along the band of `H_i`; over a point of the plane below the disc
  there is one point of `Σ(P)` for each band that contains it, so bands that cross in the plane
  are not glued.  For the annulus `(1, 2)` the projection is injective; for the punctured torus
  `(1, 3, 2, 4)` it is not.
* Connectedness: `Σ(P)` is path connected, every handle being joined to the disc along its
  band.
* The marked interval: its collar is the part `1/2 < y < 1` of the disc, the image of the
  half-plane `0 ≤ x` is the part `3/4 ≤ y`, the collar is proper at its end, the end `x → +∞`
  is the upper edge `y = 1`, and the collar does not meet the handles.
-/

namespace GluingPatternSurfaceSanity

universe u v

open scoped Manifold ContDiff Topology
open FactorizationHomology GluingPattern Set Filter

variable {n : ℕ} (P : Surface.GluingPattern n)

section Structure

/-- Every chart of `Σ(P)` is a restriction of the projection to the plane. -/
theorem chartAt_eq_proj (m : (markedInterval.{u} P).1) :
    ⇑(chartAt (markedInterval.{u} P).1.model m) =
      fun m : (markedInterval.{u} P).1 => proj.{u} P m :=
  atlas_eq_proj P _ (chart_mem_atlas (Orthant ∅) (show Carrier.{u} P from m))

/-- The projection of `Σ(P)` to the plane is continuous and open. -/
theorem isOpenMap_proj : IsOpenMap fun m : (markedInterval.{u} P).1 => proj.{u} P m :=
  (isLocalHomeomorph_proj P).isOpenMap

/-- The differential of the projection of `Σ(P)` to the plane is the identity at every point. -/
theorem mfderiv_proj (m : (markedInterval.{u} P).1) :
    mfderiv (markedInterval.{u} P).1.corners (orthantCorners ∅)
        (fun m : (markedInterval.{u} P).1 => proj.{u} P m) m =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Manifold.mfderiv_of_atlas_eq (I := orthantCorners ∅) (M := Carrier.{u} P) (atlas_eq_proj P) m

/-- The projection of `Σ(P)` to the plane is a local diffeomorphism. -/
theorem isLocalDiffeomorph_proj :
    IsLocalDiffeomorph (markedInterval.{u} P).1.corners (orthantCorners ∅) ∞
      fun m : (markedInterval.{u} P).1 => proj.{u} P m :=
  show IsLocalDiffeomorph (orthantCorners ∅) (orthantCorners ∅) ∞ (proj.{u} P) from fun m => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun y =>
        Manifold.contMDiff_of_atlas_eq (atlas_eq_proj P) ∞ y) ?_
    rw [Manifold.mfderiv_of_atlas_eq (atlas_eq_proj P) m]
    exact Function.bijective_id

/-- The projection of `Σ(P)` to the plane preserves orientation: the orientation of `Σ(P)` is
the standard orientation of the plane, pulled back. -/
theorem preserves_proj :
    (markedInterval.{u} P).1.orientation.Preserves
      (Manifold.Orientation.ofModel (orthantCorners ∅)
        ((Manifold.Orientation.euclidean 2).toFun 0)) (proj.{u} P) := by
  change (Manifold.orientationOfAtlasEq (I := orthantCorners ∅) (atlas_eq_proj.{u} P)
    ((Manifold.Orientation.euclidean 2).toFun 0)).Preserves _ (proj.{u} P)
  rw [Manifold.Orientation.preserves_iff]
  intro m
  refine ⟨LinearEquiv.refl ℝ _, fun v => ?_, ?_⟩
  · rw [Manifold.mfderiv_of_atlas_eq (atlas_eq_proj P) m]
    rfl
  · exact DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ)
      (M := EuclideanSpace ℝ (Fin 2)) _) _

/-- The set of points of `Σ(P)` is small in every universe, being a subset of `ℝ² × ℝ`: the
surface of a gluing pattern in the universe `u` is a surface with a small set of points, of
those at which factorization homology is the colimit over the discs. -/
theorem small_markedInterval : Small.{v} (markedInterval.{u} P).1 :=
  inferInstanceAs (Small.{v} (ULift.{u} ↥(points P)))

/-- The topology of `Σ(P)` has a countable basis. -/
theorem secondCountableTopology_markedInterval :
    SecondCountableTopology (markedInterval.{u} P).1 :=
  (Homeomorph.ulift (X := ↥(points P))).secondCountableTopology

end Structure

section Disc

/-- A point of `Σ(P)` over the closed upper half-plane lies at height `0`. -/
theorem height_eq_zero {m : Carrier.{u} P} (hm : 0 ≤ (proj.{u} P m).val 1) : m.down.1.2 = 0 := by
  rcases m.down.2 with ⟨_, _, hz⟩ | ⟨i, _, hz⟩
  · exact hz
  · have h0 : (0 : ℝ) ≤ m.down.1.1 1 := hm
    change m.down.1.2 = ((i : ℕ) + 1 : ℝ) * min (m.down.1.1 1) 0 at hz
    rw [hz, min_eq_right h0, mul_zero]

/-- Over the closed upper half-plane the projection of `Σ(P)` is injective: there is only the
disc, and where the handles meet its lower edge they are glued to it. -/
theorem eq_of_proj_eq_of_nonneg {m m' : (markedInterval.{u} P).1}
    (h : proj.{u} P m = proj.{u} P m') (hm : 0 ≤ (proj.{u} P m).val 1) : m = m' := by
  have h1 : m.down.1.1 = m'.down.1.1 := congrArg Subtype.val h
  have hm' : 0 ≤ (proj.{u} P m').val 1 := h ▸ hm
  exact ULift.ext _ _ (Subtype.ext (Prod.ext h1
    ((height_eq_zero P hm).trans (height_eq_zero P hm').symm)))

/-- Every point of the strip `0 < y < 1` is the projection of a point of `Σ(P)`. -/
theorem exists_proj_eq (q : Orthant ∅) (h0 : 0 < q.val 1) (h1 : q.val 1 < 1) :
    ∃ m : (markedInterval.{u} P).1, proj.{u} P m = q :=
  ⟨ULift.up ⟨(q.val, 0), Or.inl ⟨h0, h1, rfl⟩⟩, Subtype.ext rfl⟩

/-- The surface of the gluing pattern of rank `0` is the disc: its projection to the plane is
injective. -/
theorem injective_proj_of_rank_zero (P : Surface.GluingPattern 0) :
    Function.Injective fun m : (markedInterval.{u} P).1 => proj.{u} P m := fun m m' h => by
  rcases m.down.2 with ⟨h0, _, _⟩ | ⟨i, _, _⟩
  · exact eq_of_proj_eq_of_nonneg P h h0.le
  · exact i.elim0

/-- The surface of the gluing pattern of rank `0` is the disc: the image of its projection to
the plane is the strip `0 < y < 1`. -/
theorem range_proj_of_rank_zero (P : Surface.GluingPattern 0) :
    range (fun m : (markedInterval.{u} P).1 => proj.{u} P m) =
      {q | 0 < q.val 1 ∧ q.val 1 < 1} := by
  ext q
  constructor
  · rintro ⟨m, rfl⟩
    rcases m.down.2 with ⟨h0, h1, _⟩ | ⟨i, _, _⟩
    · exact ⟨h0, h1⟩
    · exact i.elim0
  · rintro ⟨h0, h1⟩
    exact exists_proj_eq P q h0 h1

end Disc

section Handles

/-- The image of `Σ(P)` in the plane is the strip together with the bands of the handles. -/
theorem range_proj :
    range (fun m : (markedInterval.{u} P).1 => proj.{u} P m) =
      {q | (0 < q.val 1 ∧ q.val 1 < 1) ∨ ∃ i, q.val ∈ markedInterval.band P i} := by
  ext q
  constructor
  · rintro ⟨m, rfl⟩
    rcases m.down.2 with ⟨h0, h1, _⟩ | ⟨i, hi, _⟩
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨i, hi⟩
  · rintro (⟨h0, h1⟩ | ⟨i, hi⟩)
    · exact exists_proj_eq P q h0 h1
    · exact ⟨ULift.up ⟨(q.val, ((i : ℕ) + 1 : ℝ) * min (q.val 1) 0), Or.inr ⟨i, hi, rfl⟩⟩,
        Subtype.ext rfl⟩

/-- Over a point of the plane on or below the lower edge of the disc there is one point of
`Σ(P)` for each handle whose band contains it: bands that lie over one another are not
glued. -/
theorem card_fibre (q : EuclideanSpace ℝ (Fin 2)) (hq : q 1 ≤ 0) :
    Nat.card {m : (markedInterval.{u} P).1 // (proj.{u} P m).val = q} =
      Nat.card {i : Fin n // q ∈ markedInterval.band P i} := by
  let f : {i : Fin n // q ∈ markedInterval.band P i} →
      {m : Carrier.{u} P // (proj.{u} P m).val = q} :=
    fun i => ⟨ULift.up ⟨(q, ((i.1 : ℕ) + 1 : ℝ) * min (q 1) 0), Or.inr ⟨i.1, i.2, rfl⟩⟩, rfl⟩
  have hinj : Function.Injective f := by
    intro i j h
    have hz : ((i.1 : ℕ) + 1 : ℝ) * min (q 1) 0 = ((j.1 : ℕ) + 1 : ℝ) * min (q 1) 0 :=
      congrArg (fun m : {m : Carrier.{u} P // (proj.{u} P m).val = q} => m.1.down.1.2) h
    rcases hq.lt_or_eq with hlt | heq
    · rw [min_eq_left hlt.le] at hz
      have h1 : ((i.1 : ℕ) : ℝ) + 1 = (j.1 : ℕ) + 1 := mul_right_cancel₀ hlt.ne hz
      have h2 : (i.1 : ℕ) = (j.1 : ℕ) := by exact_mod_cast add_right_cancel h1
      exact Subtype.ext (Fin.ext h2)
    · exact Subtype.ext (eq_of_mem_band P i.2 j.2 (by rw [heq]; norm_num))
  have hsurj : Function.Surjective f := by
    rintro ⟨m, hm⟩
    rcases m.down.2 with ⟨h0, _, _⟩ | ⟨i, hi, hz⟩
    · exact absurd (hm ▸ h0 : 0 < q 1) (not_lt.2 hq)
    · have hm' : m.down.1.1 = q := hm
      refine ⟨⟨i, hm' ▸ hi⟩, Subtype.ext (ULift.ext _ _ (Subtype.ext (Prod.ext hm'.symm ?_)))⟩
      change ((i : ℕ) + 1 : ℝ) * min (q 1) 0 = m.down.1.2
      rw [hz, hm']
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm

/-- The band of the handle `H_i` crosses the lower edge `y = 0` of the disc exactly over the
boundary intervals `P(i)` and `P(i')`: the handle is attached there. -/
theorem mem_band_zero_iff (i : Fin n) (x : ℝ) :
    (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) ∈ markedInterval.band P i ↔
      x ∈ Ioo ((P.toEquiv (.inl i) : ℕ) + 1 / 4 : ℝ) ((P.toEquiv (.inl i) : ℕ) + 3 / 4) ∨
        x ∈ Ioo ((P.toEquiv (.inr i) : ℕ) + 1 / 4 : ℝ) ((P.toEquiv (.inr i) : ℕ) + 3 / 4) := by
  simp only [markedInterval.band, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩
    · exact h
    · norm_num at h
  · intro h
    exact ⟨by norm_num, Or.inl ⟨by norm_num, h⟩⟩

/-- The handles are attached along the boundary intervals of the pattern: there is a point of
`Σ(P)` over the point `(x, 0)` of the lower edge of the disc exactly when `x` lies in one of
the `2 n` intervals, the interval of the end `e` of a handle being
`P(e) + 1/4 < x < P(e) + 3/4`. -/
theorem exists_proj_eq_edge_iff (x : ℝ) :
    (∃ m : (markedInterval.{u} P).1, (proj.{u} P m).val = !₂[x, 0]) ↔
      ∃ e : Fin n ⊕ Fin n,
        x ∈ Ioo ((P.toEquiv e : ℕ) + 1 / 4 : ℝ) ((P.toEquiv e : ℕ) + 3 / 4) := by
  have hy : (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
  constructor
  · rintro ⟨m, hm⟩
    have hm' : m.down.1.1 = !₂[x, 0] := hm
    rcases m.down.2 with ⟨h0, _, _⟩ | ⟨i, hi, _⟩
    · rw [hm', hy] at h0
      exact absurd h0 (lt_irrefl _)
    · rw [hm'] at hi
      rcases (mem_band_zero_iff P i x).1 hi with h | h
      · exact ⟨.inl i, h⟩
      · exact ⟨.inr i, h⟩
  · rintro ⟨e | e, h⟩
    · have hi := (mem_band_zero_iff P e x).2 (Or.inl h)
      exact ⟨ULift.up ⟨(!₂[x, 0], ((e : ℕ) + 1 : ℝ) * min ((!₂[x, 0] :
        EuclideanSpace ℝ (Fin 2)) 1) 0), Or.inr ⟨e, hi, rfl⟩⟩, rfl⟩
    · have hi := (mem_band_zero_iff P e x).2 (Or.inr h)
      exact ⟨ULift.up ⟨(!₂[x, 0], ((e : ℕ) + 1 : ℝ) * min ((!₂[x, 0] :
        EuclideanSpace ℝ (Fin 2)) 1) 0), Or.inr ⟨e, hi, rfl⟩⟩, rfl⟩

/-- The legs of the band of the handle `H_i`: below the middle of each of the intervals `P(i)`
and `P(i')` the band reaches from the lower edge of the disc down to the depth `2`. -/
theorem leg_mem_band (i : Fin n) (y : ℝ) (h1 : -2 < y) (h2 : y ≤ 0) :
    (!₂[(P.toEquiv (.inl i) : ℕ) + 1 / 2, y] : EuclideanSpace ℝ (Fin 2)) ∈
        markedInterval.band P i ∧
      (!₂[(P.toEquiv (.inr i) : ℕ) + 1 / 2, y] : EuclideanSpace ℝ (Fin 2)) ∈
        markedInterval.band P i := by
  have hx : ∀ x : ℝ, (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) 0 = x := fun _ => rfl
  have hy : ∀ x : ℝ, (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) 1 = y := fun _ => rfl
  constructor
  · refine ⟨by rw [hy]; exact h1, Or.inl ⟨by rw [hy]; linarith, Or.inl ?_⟩⟩
    rw [hx]
    constructor <;> linarith
  · refine ⟨by rw [hy]; exact h1, Or.inl ⟨by rw [hy]; linarith, Or.inr ?_⟩⟩
    rw [hx]
    constructor <;> linarith

/-- The bar of the band of the handle `H_i`: at the depth `3/2` the band contains the segment
between the middles of the intervals `P(i)` and `P(i')`, so that its two legs are joined and
the handle is one band from the interval `P(i)` to the interval `P(i')`. -/
theorem bar_mem_band (i : Fin n) (x : ℝ) (h1 : ((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 / 2 ≤ x)
    (h2 : x ≤ (P.toEquiv (.inr i) : ℕ) + 1 / 2) :
    (!₂[x, -3 / 2] : EuclideanSpace ℝ (Fin 2)) ∈ markedInterval.band P i := by
  have hx : (!₂[x, -3 / 2] : EuclideanSpace ℝ (Fin 2)) 0 = x := rfl
  have hy : (!₂[x, -3 / 2] : EuclideanSpace ℝ (Fin 2)) 1 = -3 / 2 := rfl
  refine ⟨by rw [hy]; norm_num, Or.inr ⟨by rw [hy]; norm_num, ?_⟩⟩
  rw [hx]
  constructor <;> linarith

/-- A band stays below the upper edge `y = 1` of the disc and above the line `y = -2`. -/
theorem lt_of_mem_band {i : Fin n} {q : EuclideanSpace ℝ (Fin 2)}
    (h : q ∈ markedInterval.band P i) : -2 < q 1 ∧ q 1 < 1 := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨h, _⟩ | ⟨h, _⟩
  · exact h
  · linarith

/-- In the plane, the middles of the intervals `P(i)` and `P(i')` on the line `y = 0` are joined
inside the band of `H_i` by a path on or below this line: down the first leg, along the bar and
up the second leg. -/
theorem joinedIn_band (i : Fin n) :
    JoinedIn (markedInterval.band P i ∩ {q | q 1 ≤ 0})
      (!₂[((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 / 2, 0] : EuclideanSpace ℝ (Fin 2))
      !₂[((P.toEquiv (.inr i) : ℕ) : ℝ) + 1 / 2, 0] := by
  have hlt : ((P.toEquiv (.inl i) : ℕ) : ℝ) < (P.toEquiv (.inr i) : ℕ) := by
    exact_mod_cast Fin.lt_def.1 (P.lt' i)
  have h1 : JoinedIn (markedInterval.band P i ∩ {q | q 1 ≤ 0})
      (!₂[((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 / 2, 0] : EuclideanSpace ℝ (Fin 2))
      !₂[((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 / 2, -3 / 2] := by
    refine JoinedIn.of_segment_subset ?_
    rintro z ⟨s, t, hs, ht, hst, rfl⟩
    have e0 : (s • (!₂[((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) +
        t • !₂[((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 / 2, -3 / 2]) 0 =
        s * ((P.toEquiv (.inl i) : ℕ) + 1 / 2) + t * ((P.toEquiv (.inl i) : ℕ) + 1 / 2) := rfl
    have e1 : (s • (!₂[((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) +
        t • !₂[((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 / 2, -3 / 2]) 1 = s * 0 + t * (-3 / 2) := rfl
    rw [← add_mul, hst, one_mul] at e0
    refine ⟨⟨by rw [e1]; linarith, Or.inl ⟨by rw [e1]; linarith, Or.inl ?_⟩⟩, ?_⟩
    · rw [e0]
      constructor <;> linarith
    · change _ ≤ (0 : ℝ)
      rw [e1]
      linarith
  have h2 : JoinedIn (markedInterval.band P i ∩ {q | q 1 ≤ 0})
      (!₂[((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 / 2, -3 / 2] : EuclideanSpace ℝ (Fin 2))
      !₂[((P.toEquiv (.inr i) : ℕ) : ℝ) + 1 / 2, -3 / 2] := by
    refine JoinedIn.of_segment_subset ?_
    rintro z ⟨s, t, hs, ht, hst, rfl⟩
    have e0 : (s • (!₂[((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 / 2, -3 / 2] : EuclideanSpace ℝ (Fin 2)) +
        t • !₂[((P.toEquiv (.inr i) : ℕ) : ℝ) + 1 / 2, -3 / 2]) 0 =
        s * ((P.toEquiv (.inl i) : ℕ) + 1 / 2) + t * ((P.toEquiv (.inr i) : ℕ) + 1 / 2) := rfl
    have e1 : (s • (!₂[((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 / 2, -3 / 2] : EuclideanSpace ℝ (Fin 2)) +
        t • !₂[((P.toEquiv (.inr i) : ℕ) : ℝ) + 1 / 2, -3 / 2]) 1 =
        s * (-3 / 2) + t * (-3 / 2) := rfl
    rw [← add_mul, hst, one_mul] at e1
    have h3 := mul_nonneg ht (sub_nonneg.2 hlt.le)
    have h4 := mul_nonneg hs (sub_nonneg.2 hlt.le)
    obtain rfl : s = 1 - t := by linarith
    refine ⟨⟨by rw [e1]; norm_num, Or.inr ⟨by rw [e1]; norm_num, ?_⟩⟩, ?_⟩
    · rw [e0]
      constructor <;> linarith
    · change _ ≤ (0 : ℝ)
      rw [e1]
      norm_num
  have h3 : JoinedIn (markedInterval.band P i ∩ {q | q 1 ≤ 0})
      (!₂[((P.toEquiv (.inr i) : ℕ) : ℝ) + 1 / 2, -3 / 2] : EuclideanSpace ℝ (Fin 2))
      !₂[((P.toEquiv (.inr i) : ℕ) : ℝ) + 1 / 2, 0] := by
    refine JoinedIn.of_segment_subset ?_
    rintro z ⟨s, t, hs, ht, hst, rfl⟩
    have e0 : (s • (!₂[((P.toEquiv (.inr i) : ℕ) : ℝ) + 1 / 2, -3 / 2] : EuclideanSpace ℝ (Fin 2)) +
        t • !₂[((P.toEquiv (.inr i) : ℕ) : ℝ) + 1 / 2, 0]) 0 =
        s * ((P.toEquiv (.inr i) : ℕ) + 1 / 2) + t * ((P.toEquiv (.inr i) : ℕ) + 1 / 2) := rfl
    have e1 : (s • (!₂[((P.toEquiv (.inr i) : ℕ) : ℝ) + 1 / 2, -3 / 2] : EuclideanSpace ℝ (Fin 2)) +
        t • !₂[((P.toEquiv (.inr i) : ℕ) : ℝ) + 1 / 2, 0]) 1 = s * (-3 / 2) + t * 0 := rfl
    rw [← add_mul, hst, one_mul] at e0
    refine ⟨⟨by rw [e1]; linarith, Or.inl ⟨by rw [e1]; linarith, Or.inr ?_⟩⟩, ?_⟩
    · rw [e0]
      constructor <;> linarith
    · change _ ≤ (0 : ℝ)
      rw [e1]
      linarith
  exact (h1.trans h2).trans h3

/-- The handle `H_i` joins the boundary intervals `P(i)` and `P(i')`: the points of `Σ(P)` over
the middles of these two intervals on the lower edge of the disc are joined by a path in `Σ(P)`
that stays outside the disc, in the part `y ≤ 0`. -/
theorem joinedIn_handle (i : Fin n) (a b : (markedInterval.{u} P).1)
    (ha : (proj.{u} P a).val = !₂[((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 / 2, 0])
    (hb : (proj.{u} P b).val = !₂[((P.toEquiv (.inr i) : ℕ) : ℝ) + 1 / 2, 0]) :
    JoinedIn {m : (markedInterval.{u} P).1 | (proj.{u} P m).val 1 ≤ 0} a b := by
  obtain ⟨γ, hγ⟩ := joinedIn_band P i
  have hy : ∀ x : ℝ, (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := fun _ => rfl
  let f : unitInterval → Carrier.{u} P := fun t =>
    ULift.up ⟨(γ t, ((i : ℕ) + 1 : ℝ) * min (γ t 1) 0), Or.inr ⟨i, (hγ t).1, rfl⟩⟩
  have hf : Continuous f :=
    continuous_uliftUp.comp (Continuous.subtype_mk (γ.continuous.prodMk
      (continuous_const.mul (((continuous_coord 1).comp γ.continuous).min continuous_const))) _)
  have h0 : f 0 = a := by
    refine eq_of_proj_eq_of_nonneg P (Subtype.ext (γ.source.trans ha.symm)) ?_
    change 0 ≤ (γ 0) 1
    rw [γ.source, hy]
  have h1 : f 1 = b := by
    refine eq_of_proj_eq_of_nonneg P (Subtype.ext (γ.target.trans hb.symm)) ?_
    change 0 ≤ (γ 1) 1
    rw [γ.target, hy]
  exact ⟨⟨⟨f, hf⟩, h0, h1⟩, fun t => (hγ t).2⟩

/-- The surface of a gluing pattern of rank `1` lies in the plane: its projection is
injective. -/
theorem injective_proj_of_rank_one (P : Surface.GluingPattern 1) :
    Function.Injective fun m : (markedInterval.{u} P).1 => proj.{u} P m := fun m m' h => by
  have h1 : m.down.1.1 = m'.down.1.1 := congrArg Subtype.val h
  refine ULift.ext _ _ (Subtype.ext (Prod.ext h1 ?_))
  have key : ∀ m : Carrier.{u} P, m.down.1.2 = min (m.down.1.1 1) 0 := by
    intro m
    rcases m.down.2 with ⟨h0, _, hz⟩ | ⟨i, _, hz⟩
    · rw [hz, min_eq_right h0.le]
    · rw [hz, Subsingleton.elim i 0]
      simp
  rw [key m, key m', h1]

/-- The gluing pattern `(1, 2)` of the annulus. -/
def annulus : Surface.GluingPattern 1 :=
  ⟨finSumFinEquiv.trans (finCongr rfl), by decide⟩

/-- The gluing pattern `(1, 3, 2, 4)` of the punctured torus. -/
def torus : Surface.GluingPattern 2 where
  toEquiv :=
    { toFun := Sum.elim ![0, 1] ![2, 3]
      invFun := ![.inl 0, .inl 1, .inr 0, .inr 1]
      left_inv := by decide
      right_inv := by decide }
  lt' := by decide

/-- The surface of the annulus `(1, 2)` lies in the plane. -/
theorem injective_proj_annulus :
    Function.Injective fun m : (markedInterval.{u} annulus).1 => proj.{u} annulus m :=
  injective_proj_of_rank_one annulus

/-- The two handles of the punctured torus `(1, 3, 2, 4)` are linked: their bands cross in the
plane without meeting, and the projection of the surface to the plane is not injective. -/
theorem not_injective_proj_torus :
    ¬ Function.Injective fun m : (markedInterval.{u} torus).1 => proj.{u} torus m := by
  intro h
  have hx : (!₂[(3 / 2 : ℝ), -3 / 2] : EuclideanSpace ℝ (Fin 2)) 0 = 3 / 2 := rfl
  have hy : (!₂[(3 / 2 : ℝ), -3 / 2] : EuclideanSpace ℝ (Fin 2)) 1 = -3 / 2 := rfl
  have h0 : (!₂[(3 / 2 : ℝ), -3 / 2] : EuclideanSpace ℝ (Fin 2)) ∈ markedInterval.band torus 0 := by
    refine ⟨by rw [hy]; norm_num, Or.inr ⟨by rw [hy]; norm_num, ?_⟩⟩
    rw [hx]
    have ha : ((torus.toEquiv (.inl 0) : ℕ) : ℝ) = 0 := by norm_num [torus]
    have hb : ((torus.toEquiv (.inr 0) : ℕ) : ℝ) = 2 := by norm_num [torus]
    rw [ha, hb]
    constructor <;> norm_num
  have h1 : (!₂[(3 / 2 : ℝ), -3 / 2] : EuclideanSpace ℝ (Fin 2)) ∈ markedInterval.band torus 1 := by
    refine ⟨by rw [hy]; norm_num, Or.inr ⟨by rw [hy]; norm_num, ?_⟩⟩
    rw [hx]
    have ha : ((torus.toEquiv (.inl 1) : ℕ) : ℝ) = 1 := by norm_num [torus]
    have hb : ((torus.toEquiv (.inr 1) : ℕ) : ℝ) = 3 := by norm_num [torus]
    rw [ha, hb]
    constructor <;> norm_num
  have hcard := card_fibre.{u} torus _ (by rw [hy]; norm_num :
    (!₂[(3 / 2 : ℝ), -3 / 2] : EuclideanSpace ℝ (Fin 2)) 1 ≤ 0)
  have hsub : Subsingleton {m : (markedInterval.{u} torus).1 //
      (proj.{u} torus m).val = !₂[(3 / 2 : ℝ), -3 / 2]} :=
    ⟨fun a b => Subtype.ext (h (Subtype.ext (a.2.trans b.2.symm)))⟩
  have hle : Nat.card {i : Fin 2 // (!₂[(3 / 2 : ℝ), -3 / 2] : EuclideanSpace ℝ (Fin 2)) ∈
      markedInterval.band torus i} ≤ 1 := hcard ▸ Finite.card_le_one_iff_subsingleton.2 hsub
  have hone : (⟨0, h0⟩ : {i : Fin 2 // (!₂[(3 / 2 : ℝ), -3 / 2] : EuclideanSpace ℝ (Fin 2)) ∈
      markedInterval.band torus i}) = ⟨1, h1⟩ :=
    (Finite.card_le_one_iff_subsingleton.1 hle).elim _ _
  have h01 : (0 : Fin 2) = 1 := congrArg Subtype.val hone
  exact absurd h01 (by decide)

end Handles

section Connected

/-- A rectangle of the plane, given by convex sets of abscissas and of ordinates, is
convex. -/
theorem convex_rect {X Y : Set ℝ} (hX : Convex ℝ X) (hY : Convex ℝ Y) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | q 0 ∈ X ∧ q 1 ∈ Y} :=
  fun _ hq _ hq' _ _ hs ht hst => ⟨hX hq.1 hq'.1 hs ht hst, hY hq.2 hq'.2 hs ht hst⟩

/-- Two points of a rectangle of the plane are joined in it. -/
theorem joinedIn_rect {X Y : Set ℝ} (hX : Convex ℝ X) (hY : Convex ℝ Y)
    {q q' : EuclideanSpace ℝ (Fin 2)} (hq : q 0 ∈ X ∧ q 1 ∈ Y) (hq' : q' 0 ∈ X ∧ q' 1 ∈ Y) :
    JoinedIn {q : EuclideanSpace ℝ (Fin 2) | q 0 ∈ X ∧ q 1 ∈ Y} q q' :=
  ((convex_rect hX hY).isPathConnected ⟨q, hq⟩).joinedIn q hq q' hq'

/-- The point of `Σ(P)` on the disc over a point of the strip `0 < y < 1`. -/
def discPt (q : EuclideanSpace ℝ (Fin 2)) (h : q 0 ∈ (univ : Set ℝ) ∧ q 1 ∈ Ioo (0 : ℝ) 1) :
    (markedInterval.{u} P).1 :=
  (ULift.up ⟨(q, 0), Or.inl ⟨h.2.1, h.2.2, rfl⟩⟩ : Carrier.{u} P)

/-- The point of `Σ(P)` on the band of the handle `H_i` over a point of the plane. -/
def bandPt (i : Fin n) (q : EuclideanSpace ℝ (Fin 2)) (h : q ∈ markedInterval.band P i) :
    (markedInterval.{u} P).1 :=
  (ULift.up ⟨(q, ((i : ℕ) + 1 : ℝ) * min (q 1) 0), Or.inr ⟨i, h, rfl⟩⟩ : Carrier.{u} P)

/-- Two points of the disc are joined by a path in `Σ(P)`. -/
theorem joined_discPt {q q' : EuclideanSpace ℝ (Fin 2)}
    (h : q 0 ∈ (univ : Set ℝ) ∧ q 1 ∈ Ioo (0 : ℝ) 1)
    (h' : q' 0 ∈ (univ : Set ℝ) ∧ q' 1 ∈ Ioo (0 : ℝ) 1) :
    Joined (discPt.{u} P q h) (discPt.{u} P q' h') := by
  obtain ⟨γ, hγ⟩ := joinedIn_rect convex_univ (convex_Ioo (0 : ℝ) 1) h h'
  let f : unitInterval → Carrier.{u} P := fun t => discPt.{u} P (γ t) (hγ t)
  have hf : Continuous f :=
    continuous_uliftUp.comp (Continuous.subtype_mk (γ.continuous.prodMk continuous_const) _)
  exact ⟨⟨⟨f, hf⟩, by simp only [f, γ.source], by simp only [f, γ.target]⟩⟩

/-- Two points of the band of a handle whose projections are joined inside the band are joined
by a path in `Σ(P)`. -/
theorem joined_bandPt (i : Fin n) {q q' : EuclideanSpace ℝ (Fin 2)}
    (h : q ∈ markedInterval.band P i) (h' : q' ∈ markedInterval.band P i)
    (hj : JoinedIn (markedInterval.band P i) q q') :
    Joined (bandPt.{u} P i q h) (bandPt.{u} P i q' h') := by
  obtain ⟨γ, hγ⟩ := hj
  let f : unitInterval → Carrier.{u} P := fun t => bandPt.{u} P i (γ t) (hγ t)
  have hf : Continuous f :=
    continuous_uliftUp.comp (Continuous.subtype_mk (γ.continuous.prodMk
      (continuous_const.mul (((continuous_coord 1).comp γ.continuous).min continuous_const))) _)
  exact ⟨⟨⟨f, hf⟩, by simp only [f, γ.source], by simp only [f, γ.target]⟩⟩

/-- Above the lower edge of the disc the band of a handle lies on the disc. -/
theorem bandPt_eq_discPt (i : Fin n) {q : EuclideanSpace ℝ (Fin 2)}
    (h : q ∈ markedInterval.band P i) (h' : q 0 ∈ (univ : Set ℝ) ∧ q 1 ∈ Ioo (0 : ℝ) 1) :
    bandPt.{u} P i q h = discPt.{u} P q h' :=
  ULift.ext _ _ (Subtype.ext (Prod.ext rfl (by
    change ((i : ℕ) + 1 : ℝ) * min (q 1) 0 = 0
    rw [min_eq_right h'.2.1.le, mul_zero])))

/-- A point of a leg of the band of a handle is joined in `Σ(P)` to a point of the disc. -/
theorem joined_leg (i : Fin n) (e : Fin n ⊕ Fin n) (he : e = .inl i ∨ e = .inr i)
    {q : EuclideanSpace ℝ (Fin 2)} (h : q ∈ markedInterval.band P i)
    (hx : q 0 ∈ Ioo ((P.toEquiv e : ℕ) + 1 / 4 : ℝ) ((P.toEquiv e : ℕ) + 3 / 4))
    (hy : q 1 ∈ Ioo (-2 : ℝ) 1) :
    ∃ (q' : EuclideanSpace ℝ (Fin 2)) (h' : q' 0 ∈ (univ : Set ℝ) ∧ q' 1 ∈ Ioo (0 : ℝ) 1),
      Joined (bandPt.{u} P i q h) (discPt.{u} P q' h') := by
  have hsub : {q : EuclideanSpace ℝ (Fin 2) |
      q 0 ∈ Ioo ((P.toEquiv e : ℕ) + 1 / 4 : ℝ) ((P.toEquiv e : ℕ) + 3 / 4) ∧
        q 1 ∈ Ioo (-2 : ℝ) 1} ⊆ markedInterval.band P i := by
    rintro z ⟨hz0, hz1⟩
    rcases he with rfl | rfl
    · exact ⟨hz1.1, Or.inl ⟨hz1.2, Or.inl hz0⟩⟩
    · exact ⟨hz1.1, Or.inl ⟨hz1.2, Or.inr hz0⟩⟩
  have h0 : (!₂[q 0, 1 / 2] : EuclideanSpace ℝ (Fin 2)) 0 = q 0 := rfl
  have h1 : (!₂[q 0, 1 / 2] : EuclideanSpace ℝ (Fin 2)) 1 = 1 / 2 := rfl
  have hmem : (!₂[q 0, 1 / 2] : EuclideanSpace ℝ (Fin 2)) 0 ∈
      Ioo ((P.toEquiv e : ℕ) + 1 / 4 : ℝ) ((P.toEquiv e : ℕ) + 3 / 4) ∧
      (!₂[q 0, 1 / 2] : EuclideanSpace ℝ (Fin 2)) 1 ∈ Ioo (-2 : ℝ) 1 := by
    rw [h0, h1]
    exact ⟨hx, by norm_num, by norm_num⟩
  have hd : (!₂[q 0, 1 / 2] : EuclideanSpace ℝ (Fin 2)) 0 ∈ (univ : Set ℝ) ∧
      (!₂[q 0, 1 / 2] : EuclideanSpace ℝ (Fin 2)) 1 ∈ Ioo (0 : ℝ) 1 := by
    rw [h1]
    exact ⟨mem_univ _, by norm_num, by norm_num⟩
  refine ⟨!₂[q 0, 1 / 2], hd, ?_⟩
  rw [← bandPt_eq_discPt.{u} P i (hsub hmem) hd]
  exact joined_bandPt P i h (hsub hmem)
    ((joinedIn_rect (convex_Ioo _ _) (convex_Ioo _ _) ⟨hx, hy⟩ hmem).mono hsub)

/-- The surface `Σ(P)` is path connected: every point of a handle is joined to the disc along
its band, and the disc is convex. -/
theorem pathConnectedSpace_markedInterval : PathConnectedSpace (markedInterval.{u} P).1 := by
  have hb : (!₂[(0 : ℝ), 1 / 2] : EuclideanSpace ℝ (Fin 2)) 0 ∈ (univ : Set ℝ) ∧
      (!₂[(0 : ℝ), 1 / 2] : EuclideanSpace ℝ (Fin 2)) 1 ∈ Ioo (0 : ℝ) 1 := by
    have h1 : (!₂[(0 : ℝ), 1 / 2] : EuclideanSpace ℝ (Fin 2)) 1 = 1 / 2 := rfl
    rw [h1]
    exact ⟨mem_univ _, by norm_num, by norm_num⟩
  have key : ∀ m : (markedInterval.{u} P).1, Joined m (discPt.{u} P !₂[(0 : ℝ), 1 / 2] hb) := by
    intro m
    have hm : (m : Carrier.{u} P).down.1 ∈ points P := (m : Carrier.{u} P).down.2
    rcases hm with ⟨h0, h1, hz⟩ | ⟨i, hi, hz⟩
    · have hd : (m : Carrier.{u} P).down.1.1 0 ∈ (univ : Set ℝ) ∧
          (m : Carrier.{u} P).down.1.1 1 ∈ Ioo (0 : ℝ) 1 := ⟨mem_univ _, h0, h1⟩
      have hm' : m = discPt.{u} P _ hd :=
        ULift.ext _ _ (Subtype.ext (Prod.ext rfl hz))
      rw [hm']
      exact joined_discPt P hd hb
    · have hm' : m = bandPt.{u} P i _ hi :=
        ULift.ext _ _ (Subtype.ext (Prod.ext rfl hz))
      rw [hm']
      have hlt : ((P.toEquiv (.inl i) : ℕ) : ℝ) < (P.toEquiv (.inr i) : ℕ) := by
        exact_mod_cast Fin.lt_def.1 (P.lt' i)
      have hi' := hi
      obtain ⟨hy2, ⟨hy1, hx | hx⟩ | ⟨hy1, hx⟩⟩ := hi'
      · obtain ⟨q', h', hj⟩ := joined_leg.{u} P i (.inl i) (Or.inl rfl) hi hx ⟨hy2, hy1⟩
        exact hj.trans (joined_discPt P h' hb)
      · obtain ⟨q', h', hj⟩ := joined_leg.{u} P i (.inr i) (Or.inr rfl) hi hx ⟨hy2, hy1⟩
        exact hj.trans (joined_discPt P h' hb)
      · -- along the bar to the first leg
        set q := (m : Carrier.{u} P).down.1.1
        have hsub : {z : EuclideanSpace ℝ (Fin 2) |
            z 0 ∈ Ioo ((P.toEquiv (.inl i) : ℕ) + 1 / 4 : ℝ) ((P.toEquiv (.inr i) : ℕ) + 3 / 4) ∧
              z 1 ∈ Ioo (-2 : ℝ) (-1)} ⊆ markedInterval.band P i := fun z hz =>
          ⟨hz.2.1, Or.inr ⟨hz.2.2, hz.1⟩⟩
        have e0 : (!₂[((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 / 2, q 1] :
            EuclideanSpace ℝ (Fin 2)) 0 = (P.toEquiv (.inl i) : ℕ) + 1 / 2 := rfl
        have e1 : (!₂[((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 / 2, q 1] :
            EuclideanSpace ℝ (Fin 2)) 1 = q 1 := rfl
        have hmem : (!₂[((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 / 2, q 1] :
            EuclideanSpace ℝ (Fin 2)) 0 ∈
              Ioo ((P.toEquiv (.inl i) : ℕ) + 1 / 4 : ℝ) ((P.toEquiv (.inr i) : ℕ) + 3 / 4) ∧
            (!₂[((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 / 2, q 1] :
              EuclideanSpace ℝ (Fin 2)) 1 ∈ Ioo (-2 : ℝ) (-1) := by
          rw [e0, e1]
          exact ⟨⟨by linarith, by linarith⟩, hy2, hy1⟩
        have hleg : (!₂[((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 / 2, q 1] :
            EuclideanSpace ℝ (Fin 2)) 0 ∈
              Ioo ((P.toEquiv (.inl i) : ℕ) + 1 / 4 : ℝ) ((P.toEquiv (.inl i) : ℕ) + 3 / 4) := by
          rw [e0]
          exact ⟨by linarith, by linarith⟩
        have hy' : (!₂[((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 / 2, q 1] :
            EuclideanSpace ℝ (Fin 2)) 1 ∈ Ioo (-2 : ℝ) 1 := by
          rw [e1]
          exact ⟨hy2, by linarith⟩
        have hj1 := joined_bandPt.{u} P i hi (hsub hmem)
          ((joinedIn_rect (convex_Ioo _ _) (convex_Ioo _ _) ⟨hx, hy2, hy1⟩ hmem).mono hsub)
        obtain ⟨q', h', hj2⟩ :=
          joined_leg.{u} P i (.inl i) (Or.inl rfl) (hsub hmem) hleg hy'
        exact (hj1.trans hj2).trans (joined_discPt P h' hb)
  exact ⟨⟨discPt.{u} P !₂[(0 : ℝ), 1 / 2] hb⟩, fun x y => (key x).trans (key y).symm⟩

end Connected

section MarkedInterval

/-- The underlying map of the marked interval is the collar. -/
theorem markedInterval_apply (x : FactorizationHomology.Surface.plane.{u} false) :
    FactorizationHomology.Surface.Hom.toContinuousMap (markedInterval.{u} P).2 x =
      collar.{u} P x :=
  rfl

/-- The point of the collar with coordinates `(x, y)` lies over the point
`(-y, (1 + σ(x)) / 2)` of the plane: `x` is the depth and `y` runs along the interval. -/
theorem proj_markedInterval (x y : ℝ) :
    (proj.{u} P (FactorizationHomology.Surface.Hom.toContinuousMap (markedInterval.{u} P).2
      (ModelDisk.ofPlane.{u} !₂[x, y]))).val = !₂[-y, (1 + Real.sigmoid x) / 2] := by
  change collarMap (ModelDisk.toPlane (ModelDisk.ofPlane.{u} !₂[x, y])) = _
  rw [ModelDisk.toPlane_ofPlane]
  rfl

/-- The second coordinate of a point of the collar. -/
theorem proj_markedInterval_one (x : FactorizationHomology.Surface.plane.{u} false) :
    (proj.{u} P (FactorizationHomology.Surface.Hom.toContinuousMap (markedInterval.{u} P).2 x)).val
      1 = (1 + Real.sigmoid (ModelDisk.toPlane x 0)) / 2 :=
  rfl

/-- The collar of the marked interval is the part `1/2 < y` of the disc. -/
theorem range_markedInterval :
    range (FactorizationHomology.Surface.Hom.toContinuousMap (markedInterval.{u} P).2) =
      {m : Carrier.{u} P | 1 / 2 < (proj.{u} P m).val 1} := by
  ext m
  constructor
  · rintro ⟨x, rfl⟩
    have h := proj_markedInterval_one P x
    have h1 := Real.sigmoid_pos (ModelDisk.toPlane x 0)
    change (1 : ℝ) / 2 < (proj.{u} P
      (FactorizationHomology.Surface.Hom.toContinuousMap (markedInterval.{u} P).2 x)).val 1
    rw [h]
    linarith
  · intro hm
    have hm' : (1 : ℝ) / 2 < (proj.{u} P m).val 1 := hm
    have hz : m.down.1.2 = 0 := height_eq_zero P (by linarith)
    have h1 : (proj.{u} P m).val 1 < 1 := by
      rcases m.down.2 with ⟨_, h1, _⟩ | ⟨i, hi, _⟩
      · exact h1
      · exact (lt_of_mem_band P hi).2
    obtain ⟨t, ht⟩ : 2 * (proj.{u} P m).val 1 - 1 ∈ range Real.sigmoid := by
      rw [Real.range_sigmoid]
      constructor <;> linarith
    refine ⟨ModelDisk.ofPlane.{u} !₂[t, -(m.down.1.1 0)], ?_⟩
    refine ULift.ext _ _ (Subtype.ext (Prod.ext ?_ hz.symm))
    refine (proj_markedInterval.{u} P t (-(m.down.1.1 0))).trans (PiLp.ext fun i => ?_)
    fin_cases i
    · exact neg_neg (m.down.1.1 0)
    · change (1 + Real.sigmoid t) / 2 = m.down.1.1 1
      rw [ht]
      change (1 + (2 * m.down.1.1 1 - 1)) / 2 = m.down.1.1 1
      ring

/-- The image of the half-plane `0 ≤ x` of the collar is the part `3/4 ≤ y` of the surface,
which is closed. -/
theorem image_markedInterval_zero :
    FactorizationHomology.Surface.Hom.toContinuousMap (markedInterval.{u} P).2 ''
        {p | 0 ≤ ModelDisk.toPlane p 0} =
      {m : Carrier.{u} P | 3 / 4 ≤ (proj.{u} P m).val 1} := by
  have h : collarHeight 0 = 3 / 4 := by
    unfold collarHeight
    rw [Real.sigmoid_zero]
    norm_num
  refine (image_collarHom.{u} P 0).trans ?_
  rw [h]
  rfl

/-- The collar of the marked interval is proper at its end
(`FactorizationHomology.Surface.IsProperAtEnd`): for every `t` the image of the half-plane
`t ≤ x` is closed in `Σ(P)`, so that nothing of the surface lies beyond the interval. -/
theorem isProperAtEnd_markedInterval :
    FactorizationHomology.Surface.IsProperAtEnd (markedInterval.{u} P).2 :=
  isProperAtEnd_collarHom P

/-- The end `x → +∞` of the collar of the marked interval is the upper edge `y = 1` of the
disc. -/
theorem tendsto_markedInterval (y : ℝ) :
    Tendsto (fun x : ℝ => (proj.{u} P (FactorizationHomology.Surface.Hom.toContinuousMap
      (markedInterval.{u} P).2 (ModelDisk.ofPlane.{u} !₂[x, y]))).val 1) atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => (1 + Real.sigmoid x) / 2) atTop (𝓝 1) := by
    simpa using (Real.tendsto_sigmoid_atTop.const_add 1).div_const 2
  refine h.congr fun x => ?_
  rw [proj_markedInterval]
  rfl

/-- Along the marked interval the collar coordinate `y` runs from right to left: the surface
lies on the left of its boundary, as the orientation asks. -/
theorem proj_markedInterval_zero (x y : ℝ) :
    (proj.{u} P (FactorizationHomology.Surface.Hom.toContinuousMap (markedInterval.{u} P).2
      (ModelDisk.ofPlane.{u} !₂[x, y]))).val 0 = -y := by
  rw [proj_markedInterval]
  rfl

/-- The collar of the marked interval does not meet the handles, which hang from the lower edge
of the disc: every point of `Σ(P)` on or below the line `y = 0` is outside the collar. -/
theorem notMem_range_markedInterval (m : (markedInterval.{u} P).1)
    (hm : (proj.{u} P m).val 1 ≤ 0) :
    m ∉ range (FactorizationHomology.Surface.Hom.toContinuousMap (markedInterval.{u} P).2) := by
  rintro ⟨x, rfl⟩
  rw [proj_markedInterval_one] at hm
  linarith [Real.sigmoid_pos (ModelDisk.toPlane x 0)]

end MarkedInterval

end GluingPatternSurfaceSanity
