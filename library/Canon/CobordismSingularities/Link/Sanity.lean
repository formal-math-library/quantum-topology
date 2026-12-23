import Canon.CobordismSingularities.Cone.Sanity
import Canon.CobordismSingularities.Evaluation
import Canon.CobordismSingularities.Datum.Sanity
import Canon.CobordismSingularities.Link
import Canon.CobordismSingularities.LinkPoints
import Canon.CobordismSingularities.Structured.OfFramed
import Canon.Lemmas.CobordismSingularities.InclusionImage
import Canon.Lemmas.CobordismSingularities.LinkRecovery
import Canon.Lemmas.CobordismSingularities.LinkTangent
import Canon.Lemmas.CobordismSingularities.SphereCylinder

/-!
# Tests for links and data with one kind of singularity

Links.

* Examples: the empty manifold, in every codimension; the sphere `S^i` framed as the boundary of
  the ball, in every dimension and codimension; a framed point, also away from the origin of
  `ℝ^∞`; two points with opposite radial frames; the circle framed by its arc length, of
  codimension two.
* Non-examples: the slanted line, which changes along the radial direction, and the box that
  reaches across a looped direction, which has boundary.
* A link is a compact manifold of dimension `i` with `TY ⊕ ℝ ⊕ ℝ^(n-i-1)` trivialised: at every
  point its body vectors form a space of dimension `i` and the frame is an isomorphism of it plus
  the directions from `i` on.  It is the product of its fibre over one time with the times allowed
  to it.
* `O(n - i - 1)` acts by turning the frame of the stratum.

The datum of one link.

* Exactly the codimensions `0` and `i + 1` have a label, and they have one each; as spaces they
  are points, so the regular stratum is framed.
* Its link at the label of codimension `i + 1` has no singular point and is `Y`, read by dropping
  the radial coordinates, which are `1`; of the point it is one point, of the sphere the sphere.
  Read through a frame it is `Y` turned by the frame.
* The data of this kind with radial coordinates `1` on their link are exactly those of links, each
  of one link.

The closed morphism and the framed bordisms.

* The morphism `Y` is the link up to a move of body coordinates, stays between the intervals
  of the looped directions, and leaves free the coordinates of the stratum at which the cone
  is put.
* It determines the link, so that of a point and of the empty manifold differ.
* It commutes with turning, an action that changes the morphism of the sphere.
* It is the link object of the datum: both give the same bordism of `Y`-manifolds, the end of
  the cone on `Y`, which starts at the empty manifold and is no framed bordism; on a sphere it has
  regular points at every small radial coordinate, on the empty manifold none.
* The framed bordisms keep their points, vectors and framings, at radial coordinates `1`, and get
  no singular point; their images are all such bordisms, and the inclusion is injective.
-/

namespace CobordismSingularities.LinkSanity

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat
open DatumSanity (pointLink twoPointLink pointLink_translate twoPointLink_translate standardFrame)

variable {n : ℕ}

/-- The cells in which links are given. -/
abbrev Cell (n i : ℕ) : Type :=
  (((PBordFrGamma n n).obj (1 : ℕ)).obj (op (morphismIndex n i))) _⦋0⦌

/-- The triples of point, vector and value of framed bordisms without parameters. -/
abbrev FrTriple (n : ℕ) : Type :=
  GraphInf (EuclideanSpace ℝ (Fin n)) (Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0

/-! ### Examples of links -/

/-- No bordism, over the intervals of links. -/
noncomputable def emptyCell (n i : ℕ) : Cell n i :=
  StableStrTuple.gamma (m' := 1) (fun _ => 0)
    (⟨(linkIntervals n i, fun _ => (StrSimplex.box (linkIntervals n i) PUnit.unit
        (DatumSanity.standardFrame n)).graphInf), ⟨0, fun _ => ⟨_, rfl, rfl⟩⟩,
      Subsingleton.pairwise⟩ : StableStrTuple (EuclideanSpace ℝ (Fin n))
        (Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n 1 (fun d => (morphismIndex n i d).len) 0)

/-- It has no point. -/
theorem notMem_emptyCell (n i : ℕ) (z : FrTriple n) : z ∉ (emptyCell n i).1.2 (0 : Fin 1) := by
  intro hz
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
  obtain ⟨h, -⟩ := Set.mem_iUnion.1 hβ
  exact (Fin.succ_ne_zero (0 : Fin 1)) h.symm

/-- The empty manifold, a link of every codimension. -/
noncomputable def emptyLink (n : ℕ) (i : Fin n) : Link n i where
  cell := emptyCell n i.val
  intervals_eq := rfl
  closed z hz := absurd hz (notMem_emptyCell n i.val z)
  cylinder z hz := absurd hz (notMem_emptyCell n i.val z)

/-- In every codimension there is an empty link. -/
theorem exists_empty (n : ℕ) (i : Fin n) :
    ∃ Y : Link n i, Y.cell.1.2 (0 : Fin 1) = ∅ :=
  ⟨emptyLink n i, Set.eq_empty_of_forall_notMem (notMem_emptyCell n i.val)⟩

/-- The framed point at the place `(a, b, 0, …)` of `ℝ^∞`, over the intervals of links of
codimension one. -/
noncomputable def pointCell (n : ℕ) (a b : ℝ) : Cell (n + 1) 0 :=
  ((DatumSanity.pointLink n).shift b).shift a

/-- The triples of the framed point. -/
theorem mem_pointCell (n : ℕ) (a b : ℝ) (z : FrTriple (n + 1)) :
    z ∈ (pointCell n a b).1.2 (0 : Fin 1) ↔ z.1.1.1 = shiftInf a (shiftInf b 0) ∧
      z.1.1.2 ∈ boxFamily (linkIntervals (n + 1) 0) ∧
      z.1.2.1 = shiftInf 0 (shiftInf 0 0) ∧
      z.2 = ⟨PUnit.unit, DatumSanity.standardFrame (n + 1) z.1.2.2⟩ := by
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := (StrSimplex.mem_graphInf_box _ _ _ w).1 hw
    exact ⟨congrArg (fun v => shiftInf a (shiftInf b v)) h1, h2,
      congrArg (fun v => shiftInf 0 (shiftInf 0 v)) h3, h4⟩
  · obtain ⟨⟨⟨z1, z2⟩, z3, z4⟩, z5⟩ := z
    rintro ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    subst h1 h3 h4
    exact ⟨_, ⟨((((0 : ℕ → ℝ), z2), ((0 : ℕ → ℝ), z4)), _),
      (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, h2, rfl, rfl⟩, rfl⟩, rfl⟩

/-- A framed point, wherever it is put, is a link of codimension one. -/
noncomputable def pointY (n : ℕ) (a b : ℝ) : Link (n + 1) 0 where
  cell := pointCell n a b
  intervals_eq := rfl
  closed _ _ _ hd := absurd hd (Nat.not_lt_zero _)
  cylinder z hz t _ hbox := by
    obtain ⟨h1, -, h3, h4⟩ := (mem_pointCell n a b z).1 hz
    exact (mem_pointCell n a b _).2 ⟨h1, hbox, h3, h4⟩

/-- A framed point, the link of manifolds with boundary. -/
noncomputable def point (n : ℕ) : Link (n + 1) 0 where
  cell := pointLink n
  intervals_eq := rfl
  closed _ _ _ hd := absurd hd (Nat.not_lt_zero _)
  cylinder z hz t _ ht := pointLink_translate n z hz t ht

/-- Two points with opposite radial frames. -/
noncomputable def twoPoints (n : ℕ) : Link (n + 1) 0 where
  cell := twoPointLink n
  intervals_eq := rfl
  closed _ _ _ hd := absurd hd (Nat.not_lt_zero _)
  cylinder z hz t _ ht := twoPointLink_translate n z hz t ht

/-- A time in the box of the links of codimension `i + 1`. -/
noncomputable def midTime (n i : ℕ) (d : Fin n) : ℝ := if (d : ℕ) = i then 7 / 8 else 1 / 2

/-- It is in the box. -/
theorem midTime_mem (n i : ℕ) :
    ((midTime n i, ExtSimplex.vertex 0) : (Fin n → ℝ) × ExtSimplex 0) ∈
      boxFamily (linkIntervals n i) := by
  intro d
  simp only [midTime, linkIntervals]
  rcases lt_trichotomy (d : ℕ) i with h | h | h
  · simp only [h.ne, h, if_true, if_false]
    refine ⟨show (0 : ℝ) < 1 / 2 by norm_num, ?_⟩
    show (1 / 2 : ℝ) < if ((Fin.last _ : Fin ((morphismIndex n i d).len + 1)) : ℕ) = 0
      then 1 / 4 else 1
    rw [if_neg (by simp [morphismIndex_of_lt h])]
    norm_num
  · simp only [h, lt_irrefl, if_true, if_false]
    exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩
  · simp only [h.not_gt, h.ne', if_false]
    exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩

/-- The point is a link that is not empty. -/
theorem point_nonempty (n : ℕ) : ((point n).cell.1.2 (0 : Fin 1)).Nonempty :=
  ⟨(((0, (midTime (n + 1) 0, ExtSimplex.vertex 0)), (0, 0)), ⟨PUnit.unit, standardFrame (n + 1) 0⟩),
    (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, midTime_mem (n + 1) 0, rfl, rfl⟩⟩

/-- There are links of codimension one that are not empty. -/
theorem exists_point (n : ℕ) :
    ∃ Y : Link (n + 1) 0, (Y.cell.1.2 (0 : Fin 1)).Nonempty :=
  ⟨point n, point_nonempty n⟩

/-- The circle framed by its arc length as a link of codimension two. -/
noncomputable def circleY (n : ℕ) : Link (n + 2) 1 where
  cell := DatumSanity.circleTuple n
  intervals_eq := rfl
  closed z hz d hd := by
    obtain rfl : d = 0 := Fin.ext (Nat.lt_one_iff.1 hd)
    obtain ⟨y, v, hy, h1, h2, rfl⟩ := (mem_circleCylinder_iff _ _ _ _ z).1 hz
    exact ⟨hy.2.2, h2⟩
  cylinder z hz t ht hbox := by
    obtain ⟨y, v, hy, h1, h2, rfl⟩ := (mem_circleCylinder_iff _ _ _ _ z).1 hz
    exact (mem_circleCylinder_iff _ _ _ _ _).2
      ⟨(y.1, t, y.2.2), v, ⟨hbox, hy.2.1, (ht 0 Nat.zero_lt_one).trans hy.2.2⟩, h1, h2, rfl⟩

/-- There is a link of codimension two whose points fill exactly the unit circle: a closed
manifold of dimension one. -/
theorem exists_circle (n : ℕ) : ∃ Y : Link (n + 2) 1,
    (fun z => (z.1.1.1 0, z.1.1.1 1)) '' Y.cell.1.2 (0 : Fin 1) =
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} := by
  refine ⟨circleY n, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, v, hy, -, -, rfl⟩ := (mem_circleCylinder_iff _ _ _ _ z).1 hz
    exact hy.2.1
  · rintro ⟨a, b⟩ hab
    let y : Total 2 (n + 2) 0 := (![a, b], midTime (n + 2) 1, ExtSimplex.vertex 0)
    have hy : y ∈ circleCylinderSet (linkIntervals (n + 2) 1) :=
      ⟨midTime_mem (n + 2) 1, hab, by simp [y, midTime]⟩
    exact ⟨_, (mem_circleCylinder_iff _ _ _ _ _).2 ⟨y, 0, hy, by simp, rfl, rfl⟩, rfl⟩

/-- The unit sphere of the first `i + 1` coordinates with the framing in which the radial
direction is the outward normal and the later directions keep their order. -/
noncomputable def sphere (n : ℕ) (i : Fin n) : Link n i where
  cell := sphereTuple i (standardFrame n)
  intervals_eq := rfl
  closed := sphereTuple_closed i (standardFrame n)
  cylinder := sphereTuple_cylinder i (standardFrame n)

/-- **The sphere `S^i`, in every dimension `n` and codimension `i + 1`.**  There is a link whose
points fill the unit sphere of the first `i + 1` coordinates, at which the frame of a vector with
no body component and radial component `1` alone is the outward normal, and of one along a later
direction that direction: `TS^i ⊕ ℝ ⊕ ℝ^(n-i-1) = ℝ^n`. -/
theorem exists_sphere (n : ℕ) (i : Fin n) : ∃ Y : Link n i,
    (fun z => z.1.1.1) '' Y.cell.1.2 (0 : Fin 1) =
        {v : ℕ → ℝ | ∑ q : Fin (i.val + 1), v q ^ 2 = 1 ∧ ∀ p, i.val < p → v p = 0} ∧
      ∀ z ∈ Y.cell.1.2 (0 : Fin 1), z.1.2.1 = 0 →
        ∀ c : Fin n, z.1.2.2 = Pi.single c 1 → i.val ≤ c.val ∧
          ∀ d : Fin n, (show EuclideanSpace ℝ (Fin n) from z.2.snd) d =
            if c = i then (if d.val ≤ i.val then z.1.1.1 d else 0)
            else (if d = c then 1 else 0) := by
  refine ⟨sphere n i, sphereTuple_points i (standardFrame n), fun z hz hu c hc => ?_⟩
  have hci : i.val ≤ c.val := by
    by_contra h
    have h0 := (sphereTuple_closed i (standardFrame n) z hz c (Nat.not_le.1 h)).2
    rw [hc, Pi.single_eq_same] at h0
    exact one_ne_zero h0
  obtain ⟨y, u, hy, -, -, rfl⟩ := (mem_sphereCylinder_iff i _ _ _ z).1 hz
  refine ⟨hci, fun d => ?_⟩
  have hu0 : u.1 = 0 := extendZero_injective _ (Eq.trans (show extendZero _ u.1 = 0 from hu)
    (funext fun p => by simp [extendZero]))
  have hu2 : u.2 = Pi.single c 1 := hc
  show sphereCoords i y.1 u d = _
  simp only [sphereCoords, hu0, hu2, Pi.zero_apply, zero_add, Total.toInf]
  by_cases hd : d.val ≤ i.val
  · rw [dif_pos hd]
    by_cases h : c = i
    · subst h
      rw [if_pos rfl, if_pos hd, Pi.single_eq_same, one_mul]
      exact (dif_pos (Nat.lt_succ_of_le hd) : extendZero _ y.1 d.val = _).symm
    · rw [if_neg h, if_neg (fun e : d = c => h (Fin.ext (le_antisymm (e ▸ hd) hci))),
        Pi.single_eq_of_ne (Ne.symm h), zero_mul]
  · rw [dif_neg hd]
    by_cases h : c = i
    · subst h
      rw [if_pos rfl, if_neg hd, Pi.single_eq_of_ne (fun e => hd (by rw [e]))]
    · rw [if_neg h, Pi.single_apply]

/-- **A manifold of dimension `i` with `TY ⊕ ℝ ⊕ ℝ^(n-i-1)` trivialised.**  At every point of a
link the body vectors form a space of dimension `i`, and the framing is a linear isomorphism of
it plus the radial direction and the `n - i - 1` later ones onto `ℝ^n`, with no vector outside. -/
theorem exists_frame {i : Fin n} (Y : Link n i) {z : FrTriple n}
    (hz : z ∈ Y.cell.1.2 (0 : Fin 1)) :
    ∃ (T : Submodule ℝ (ℕ → ℝ))
      (e : (T × ({d : Fin n // i.val ≤ d.val} → ℝ)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ T = i.val ∧
      ∀ (u : ℕ → ℝ) (w : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)),
        (((z.1.1, (u, w)), ⟨PUnit.unit, v⟩) : FrTriple n) ∈ Y.cell.1.2 (0 : Fin 1) ↔
          ∃ hu : u ∈ T, (∀ d : Fin n, d.val < i.val → w d = 0) ∧
            v = e (⟨u, hu⟩, fun d => w d.1) :=
  Y.exists_tangent_frame hz

/-- **Compactness.**  The points of a link at one time form a compact set. -/
theorem isCompact_fibre {i : Fin n} (Y : Link n i) {q : (Fin n → ℝ) × ExtSimplex 0}
    (hq : q ∈ boxFamily (linkIntervals n i.val)) :
    IsCompact ((fun z => z.1.1) '' Y.cell.1.2 (0 : Fin 1) ∩ Prod.snd ⁻¹' {q}) := by
  obtain ⟨r, hr⟩ := Y.cell.2.1
  obtain ⟨σ, hI, hG⟩ := hr (0 : Fin 1)
  have hK := σ.proper {q} (Set.singleton_subset_iff.2 (by rw [hI, Y.intervals_eq]; exact hq))
    isCompact_singleton
  have hc : Continuous (Total.toInf : Total r n 0 → TotalInf n 0) := by
    refine Continuous.prodMk (continuous_pi fun p => ?_) continuous_snd
    unfold extendZero
    split
    · exact (continuous_apply _).comp continuous_fst
    · exact continuous_const
  convert hK.image hc using 1
  rw [← hG]
  ext y
  constructor
  · rintro ⟨⟨_, ⟨p, rfl⟩, rfl⟩, hy⟩
    exact ⟨p.1.1, ⟨p.2.1, hy⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxq⟩, rfl⟩
    exact ⟨⟨_, ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩, rfl⟩, hxq⟩

/-- **Two sides of a wall.**  The two points of `twoPoints` have opposite radial frames: at the same
vector of the box the first frame component is `1` at the one and `-1` at the other. -/
theorem twoPoints_frames (n : ℕ) :
    ∃ z ∈ (twoPoints n).cell.1.2 (0 : Fin 1), ∃ w ∈ (twoPoints n).cell.1.2 (0 : Fin 1),
      z.1.1.1 0 = 0 ∧ w.1.1.1 0 = 1 ∧ z.1.2 = w.1.2 ∧
        (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) 0 = 1 ∧
        (show EuclideanSpace ℝ (Fin (n + 1)) from w.2.snd) 0 = -1 := by
  have mem : ∀ (β : Fin 2), (GraphInf.shift ((β : ℕ) : ℝ)
      (((((0 : ℕ → ℝ), (midTime (n + 1) 0, ExtSimplex.vertex 0)),
          ((0 : ℕ → ℝ), Pi.single 0 1)),
        (⟨PUnit.unit, ![standardFrame (n + 1), DatumSanity.flippedFrame n] β (Pi.single 0 1)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
            (Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1))))))) : FrTriple (n + 1)) ∈
      (twoPointLink n).1.2 0 := fun β =>
    Set.mem_iUnion.2 ⟨β, Set.mem_iUnion.2 ⟨by fin_cases β <;> rfl, _,
      (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, midTime_mem (n + 1) 0, rfl, rfl⟩, rfl⟩⟩
  refine ⟨_, mem 0, _, mem 1, Nat.cast_zero, Nat.cast_one, rfl, ?_, ?_⟩
  · simp [GraphInf.shift, standardFrame]
  · simp [GraphInf.shift, DatumSanity.flippedFrame, standardFrame]

/-- **Non-example.** The slanted line changes along the radial direction: no link. -/
theorem not_link_slanted (n : ℕ) :
    ¬ ∃ Y : Link (n + 1) 0, Y.cell = DatumSanity.slantedLink n := by
  rintro ⟨Y, hY⟩
  have hbox : ∀ a : ℝ, 3 / 4 < a → a < 1 →
      ((Function.update (midTime (n + 1) 0) 0 a, ExtSimplex.vertex 0) :
        (Fin (n + 1) → ℝ) × ExtSimplex 0) ∈ boxFamily (linkIntervals (n + 1) 0) := by
    intro a h1 h2 d
    rcases eq_or_ne d 0 with rfl | hd
    · simp only [Function.update_self, linkIntervals, Fin.val_zero, lt_irrefl, if_false, if_true]
      exact ⟨h1, h2⟩
    · simp only [Function.update_of_ne hd]
      exact midTime_mem (n + 1) 0 d
  let y : Total 1 (n + 1) 0 :=
    (fun _ => 7 / 8, Function.update (midTime (n + 1) 0) 0 (7 / 8), ExtSimplex.vertex 0)
  have hy : y ∈ (PBordSimplex.graphBox (linkIntervals (n + 1) 0)
      (ContinuousLinearMap.proj 0) 0).M :=
    ⟨hbox _ (by norm_num) (by norm_num), by simp [y]⟩
  let v : verticalBundle (PBordSimplex.graphBox (linkIntervals (n + 1) 0)
      (ContinuousLinearMap.proj 0) 0).M := ⟨(y, 0), hy, Submodule.zero_mem _⟩
  obtain ⟨z, hz, hzy⟩ : ∃ z ∈ (DatumSanity.slantedLink n).1.2 (0 : Fin 1),
      z.1.1 = ((extendZero 1 y.1, y.2) : (ℕ → ℝ) × (Fin (n + 1) → ℝ) × ExtSimplex 0) :=
    ⟨_, ⟨v, rfl⟩, rfl⟩
  have hq := Y.cylinder z (hY.symm ▸ hz)
    (Function.update (midTime (n + 1) 0) 0 (4 / 5)) (fun d hd => absurd hd (Nat.not_lt_zero _))
    (by rw [hzy]; exact hbox _ (by norm_num) (by norm_num))
  rw [hY] at hq
  obtain ⟨q, hq'⟩ := hq
  have e1 : extendZero 1 q.1.1.1 0 = extendZero 1 y.1 0 :=
    (congrArg (fun w => w.1.1.1 0) hq').trans (congrArg (fun w => w.1 0) hzy)
  have e2 : q.1.1.2.1 = Function.update (midTime (n + 1) 0) 0 (4 / 5) :=
    congrArg (fun z => z.1.1.2.1) hq'
  rw [extendZero_one_zero, extendZero_one_zero] at e1
  have e3 : q.1.1.1 0 = q.1.1.2.1 0 - 0 := q.2.1.2
  rw [e1, e2] at e3
  norm_num [y] at e3

/-- **Non-example.** The box across the looped direction has boundary: no link. -/
theorem not_link_box (n : ℕ) :
    ¬ ∃ Y : Link (n + 2) 1, Y.cell = DatumSanity.boxTuple n := by
  rintro ⟨Y, hY⟩
  have hbox : ((Function.update (midTime (n + 2) 1) 0 (1 / 8), ExtSimplex.vertex 0) :
      (Fin (n + 2) → ℝ) × ExtSimplex 0) ∈ boxFamily (linkIntervals (n + 2) 1) := by
    intro d
    rcases eq_or_ne d 0 with rfl | hd
    · simp only [Function.update_self, linkIntervals, Fin.val_zero, zero_lt_one, if_true]
      refine ⟨show (0 : ℝ) < 1 / 8 by norm_num, ?_⟩
      show (1 / 8 : ℝ) < if ((Fin.last _ :
        Fin ((morphismIndex (n + 2) 1 0).len + 1)) : ℕ) = 0 then 1 / 4 else 1
      split_ifs <;> norm_num
    · simp only [Function.update_of_ne hd]
      exact midTime_mem (n + 2) 1 d
  have hw : ((((0 : ℕ → ℝ), (Function.update (midTime (n + 2) 1) 0 (1 / 8), ExtSimplex.vertex 0)),
      ((0 : ℕ → ℝ), (0 : Fin (n + 2) → ℝ))),
      (⟨PUnit.unit, DatumSanity.standardFrame (n + 2) 0⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin (n + 2)))
          (Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))))) ∈
        (DatumSanity.boxTuple n).1.2 (0 : Fin 1) :=
    (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, hbox, rfl, rfl⟩
  have h := (Y.closed _ (hY.symm ▸ hw) 0 Nat.zero_lt_one).1
  norm_num at h

/-- A link is the product of its fibre over one time and the times allowed to it: at the height
`1/2` of the looped directions, anywhere in the box of the others. -/
theorem mem_iff_fibre {i : Fin n} (Y : Link n i) (z : FrTriple n) (s : Fin n → ℝ)
    (hs : ((s, z.1.1.2.2) : (Fin n → ℝ) × ExtSimplex 0) ∈ boxFamily (linkIntervals n i.val))
    (hlow : ∀ d : Fin n, d.val < i.val → s d = 1 / 2) :
    z ∈ Y.cell.1.2 (0 : Fin 1) ↔
      (z.1.1.2 ∈ boxFamily (linkIntervals n i.val) ∧
        (∀ d : Fin n, d.val < i.val → z.1.1.2.1 d = 1 / 2)) ∧
      ((((z.1.1.1, (s, z.1.1.2.2)), z.1.2), z.2) : FrTriple n) ∈ Y.cell.1.2 (0 : Fin 1) := by
  constructor
  · intro hz
    obtain ⟨r, hr⟩ := Y.cell.2.1
    obtain ⟨σ, hI, hG⟩ := hr (0 : Fin 1)
    obtain ⟨q, hq⟩ : z ∈ Set.range _ := hG.symm ▸ hz
    refine ⟨⟨?_, fun d hd => (Y.closed z hz d hd).1⟩,
      Y.cylinder z hz s (fun d hd => (hlow d hd).trans (Y.closed z hz d hd).1.symm) hs⟩
    subst hq
    exact Y.intervals_eq ▸ hI ▸ σ.subset_box q.1.1 q.2.1
  · rintro ⟨⟨hb, hhalf⟩, hz⟩
    exact Y.cylinder _ hz z.1.1.2.1 (fun d hd => (hhalf d hd).trans (hlow d hd).symm) hb

/-! ### The action of `O(n - i - 1)` -/

/-- The automorphism of the box directions that turns those of the stratum by `A`. -/
noncomputable def boxTurn (n i : ℕ) (A : EuclideanSpace ℝ (Fin (n - (i + 1))) ≃ₗᵢ[ℝ]
    EuclideanSpace ℝ (Fin (n - (i + 1)))) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  (exists_boxRotation n i A).choose

/-- The link with the frame of the stratum turned by `A`: the action of `O(n - i - 1)`. -/
noncomputable def turn {i : Fin n} (A : EuclideanSpace ℝ (Fin (n - (i.val + 1))) ≃ₗᵢ[ℝ]
    EuclideanSpace ℝ (Fin (n - (i.val + 1)))) (Y : Link n i) : Link n i :=
  (Y.exists_boxTurned (boxTurn n i.val A)
    fun w d hd => (exists_boxRotation n i.val A).choose_spec.1 w d hd.le).choose

/-- The triple at the place, body vector and value of `z` with the vector `w` in the box. -/
def withBox (z : FrTriple n) (w : Fin n → ℝ) : FrTriple n := ((z.1.1, (z.1.2.1, w)), z.2)

/-- The vectors of a turned link at the radial component `b` and `v` are those of the link at `b`
and `A v`, with the same values. -/
theorem mem_turn {i : Fin n} (A : EuclideanSpace ℝ (Fin (n - (i.val + 1))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (n - (i.val + 1)))) (Y : Link n i) (z : FrTriple n) (b : ℝ)
    (v : EuclideanSpace ℝ (Fin (n - (i.val + 1)))) :
    withBox z (linkDirection n i.val b v) ∈ (turn A Y).cell.1.2 (0 : Fin 1) ↔
      withBox z (linkDirection n i.val b (A v)) ∈ Y.cell.1.2 (0 : Fin 1) := by
  refine Iff.trans (Set.ext_iff.1 (Y.exists_boxTurned (boxTurn n i.val A)
    fun w d hd => (exists_boxRotation n i.val A).choose_spec.1 w d hd.le).choose_spec _) ?_
  exact Iff.of_eq (congrArg (fun w => withBox z w ∈ Y.cell.1.2 (0 : Fin 1))
    ((exists_boxRotation n i.val A).choose_spec.2 b v))

/-- Links with the same triples over the vectors `(b, v)` of the box are equal. -/
theorem link_ext {i : Fin n} {Y Y' : Link n i}
    (h : ∀ (z : FrTriple n) b v, withBox z (linkDirection n i.val b v) ∈ Y.cell.1.2 (0 : Fin 1) ↔
      withBox z (linkDirection n i.val b v) ∈ Y'.cell.1.2 (0 : Fin 1)) : Y = Y' := by
  have hc : Y.cell = Y'.cell := by
    refine Subtype.ext (Prod.ext (Y.intervals_eq.trans Y'.intervals_eq.symm)
      (funext fun β => ?_))
    obtain rfl : β = (0 : Fin 1) := Fin.fin_one_eq_zero β
    ext z
    constructor
    · intro hz
      obtain ⟨b, v, e⟩ := exists_eq_linkDirection fun d hd => (Y.closed z hz d hd).2
      have hz' := (h z b v).1 (by rwa [← e])
      rwa [← e] at hz'
    · intro hz
      obtain ⟨b, v, e⟩ := exists_eq_linkDirection fun d hd => (Y'.closed z hz d hd).2
      have hz' := (h z b v).2 (by rwa [← e])
      rwa [← e] at hz'
  cases Y
  cases Y'
  cases hc
  rfl

/-! ### The datum of one link -/

/-- Exactly the codimensions `0` and `i + 1` have labels. -/
theorem nonempty_label_iff {i : Fin n} (Y : Link n i) (j : Fin (i.val + 2)) :
    Nonempty (Y.datum.Label j) ↔ j = 0 ∨ j = Fin.last (i.val + 1) := by
  constructor
  · rintro ⟨⟨h | h⟩⟩
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  · rintro (rfl | rfl)
    · exact ⟨⟨Or.inl rfl⟩⟩
    · exact ⟨⟨Or.inr rfl⟩⟩

/-- Every codimension has at most one label. -/
theorem subsingleton_label {i : Fin n} (Y : Link n i) (j : Fin (i.val + 2)) :
    Subsingleton (Y.datum.Label j) :=
  ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩

/-- Dropping the first `k` coordinates and the label: a regular triple read as a framed one. -/
def dropRadial {L : Type} (k : ℕ) (z : StratumGraph n 0 L 0) : FrTriple n :=
  ((((fun p => z.1.1.1 (k + p)), z.1.1.2), ((fun p => z.1.2.1 (k + p)), z.1.2.2)),
    ⟨PUnit.unit, z.2.snd⟩)

/-- Radial coordinates in front do not change the rest. -/
theorem prefixInf_add (k : ℕ) (c : ℝ) (v : ℕ → ℝ) (p : ℕ) : prefixInf k c v (k + p) = v p := by
  simp [prefixInf]

/-- Dropping inverts the inclusion of framed triples. -/
theorem dropRadial_baseGraph {k : ℕ} (X : SingularityDatum n k) (x : X.Label 0)
    (w : FrTriple n) : dropRadial k (X.baseGraph x w) = w := by
  obtain ⟨⟨⟨w1, w2⟩, w3, w4⟩, ⟨w5, w6⟩⟩ := w
  simp only [dropRadial, SingularityDatum.baseGraph, prefixInf_add]

/-- The link of the datum has no singular point. -/
theorem datum_link_succ {i : Fin n} (Y : Link n i) (j : Fin i.val) :
    Y.datum.link (Fin.last i.val) Y.singularLabel j.succ = ∅ :=
  (SingularityDatum.baseInclusion_graphs (Link.baseDatum i) (Link.regularLabel i.val) _
    Y.cell).2.2 j 0

/-- The link of the datum is `Y`: dropping the radial coordinates, which are `1` on points and `0`
on vectors, identifies its regular part with the given bordism. -/
theorem datum_link_zero {i : Fin n} (Y : Link n i) :
    Set.BijOn (dropRadial i.val) (Y.datum.link (Fin.last i.val) Y.singularLabel 0)
        (Y.cell.1.2 (0 : Fin 1)) ∧
      ∀ z ∈ Y.datum.link (Fin.last i.val) Y.singularLabel 0, ∀ p < i.val,
        z.1.1.1 p = 1 ∧ z.1.2.1 p = 0 := by
  have h : Y.datum.link (Fin.last i.val) Y.singularLabel 0 =
      (Link.baseDatum i).baseGraph (Link.regularLabel i.val) '' Y.cell.1.2 (0 : Fin 1) :=
    congrFun (SingularityDatum.baseInclusion_graphs (Link.baseDatum i)
      (Link.regularLabel i.val) _ Y.cell).2.1 0
  rw [h]
  refine ⟨⟨?_, ?_, fun w hw => ⟨_, ⟨w, hw, rfl⟩, dropRadial_baseGraph _ _ w⟩⟩, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (dropRadial_baseGraph _ _ w).symm ▸ hw
  · rintro _ ⟨w, -, rfl⟩ _ ⟨w', -, rfl⟩ e
    exact congrArg _
      (((dropRadial_baseGraph _ _ w).symm.trans e).trans (dropRadial_baseGraph _ _ w'))
  · rintro _ ⟨w, -, rfl⟩ p hp
    exact ⟨if_pos hp, if_pos hp⟩

/-- **Links are the data with one kind of singularity.**  A datum of length `i + 1` with one
label in the codimensions `0` and `i + 1` and none between, the points of whose link have radial
coordinates `1`, is that of exactly one link. -/
theorem existsUnique_datum_eq {i : Fin n} (X : SingularityDatum n (i.val + 1))
    (hL : X.Label = fun j => Link.Label i.val j.val)
    (h : ∀ x, ∀ z ∈ X.link (Fin.last i.val) x 0, ∀ p < i.val, z.1.1.1 p = 1) :
    ∃! Y : Link n i, Y.datum = X := by
  obtain ⟨hle, L, link, isLink⟩ := X
  subst hL
  let X : SingularityDatum n (i.val + 1) := ⟨hle, fun j => Link.Label i.val j, link, isLink⟩
  let x : X.Label (Fin.last i.val).succ := Link.Label.ofEq (Or.inr rfl)
  obtain ⟨Y, hs, h0⟩ := X.exists_link_eq (Fin.last i.val) x (Link.regularLabel i.val)
    fun j z hz => by
      cases j using Fin.cases with
      | succ j => exact (Link.label_elim j.isLt z.2.proj.ofTopology).elim
      | zero => exact ⟨rfl, heq_of_eq rfl, h x z hz⟩
  have hY : Y.datum = X := by
    have e : Y.linkStrata = link := by
      funext d y j
      obtain rfl : d = Fin.last i.val := Fin.ext (Nat.succ_injective (Link.eq_of_label y))
      obtain rfl : y = x := rfl
      cases j using Fin.cases with
      | succ j => exact (datum_link_succ Y j).trans (hs j).symm
      | zero =>
        exact Eq.trans (congrFun (SingularityDatum.baseInclusion_graphs (Link.baseDatum i)
          (Link.regularLabel i.val) _ Y.cell).2.1 0) h0.symm
    show Link.datum Y = ⟨hle, fun j => Link.Label i.val j, link, isLink⟩
    simp only [Link.datum, e]
    rfl
  exact ⟨Y, hY, fun Y' hY' => Link.ext_of_datum_link (by
    have := hY'.trans hY.symm
    injection this with _ hl
    exact congrFun (congrFun (congrFun hl (Fin.last i.val)) Y'.singularLabel) 0)⟩

/-- **`X_0` is a point, not `BO(n)`, and `X_(i+1)` one too.**  As a singularity datum the datum
has one point in the spaces of the codimensions `0` and `i + 1` and none in the others. -/
theorem toStructured_bases {i : Fin n} (Y : Link n i) (j : Fin (i.val + 2)) :
    Subsingleton (Y.datum.toStructured.bundle j).Base ∧
      (Nonempty (Y.datum.toStructured.bundle j).Base ↔ j = 0 ∨ j = Fin.last (i.val + 1)) :=
  ⟨⟨fun a b => (congrArg (WithTopology.toTopology ⊥)
      ((subsingleton_label Y j).elim a.ofTopology b.ofTopology) :)⟩,
    Iff.trans ⟨fun ⟨a⟩ => ⟨a.ofTopology⟩, fun ⟨a⟩ => ⟨WithTopology.toTopology ⊥ a⟩⟩
      (nonempty_label_iff Y j)⟩

/-- The points of `E_x` at the one label of codimension `i + 1` are those of `Y`. -/
theorem datum_linkPoints {i : Fin n} (Y : Link n i) :
    (fun p : (ℕ → ℝ) × _ => p.1) '' Y.datum.linkPoints (Fin.last i.val) Y.singularLabel 0 =
      (fun z => prefixInf i.val 1 z.1.1.1) '' Y.cell.1.2 (0 : Fin 1) := by
  rw [SingularityDatum.linkPoints, Set.image_image,
    show Y.datum.link (Fin.last i.val) Y.singularLabel 0 =
      (Link.baseDatum i).baseGraph (Link.regularLabel i.val) '' Y.cell.1.2 (0 : Fin 1) from
      congrFun (SingularityDatum.baseInclusion_graphs (Link.baseDatum i)
        (Link.regularLabel i.val) _ Y.cell).2.1 0]
  exact Set.image_image _ _ _

/-- For manifolds with boundary, Example 4.3.22, `E_1 → X_1` is a bijection: the link at the one
label of codimension one has exactly one point. -/
theorem point_linkPoints (n : ℕ) :
    ∃! p, p ∈ (point n).datum.linkPoints (Fin.last 0) (point n).singularLabel 0 := by
  obtain ⟨w, hw⟩ := point_nonempty n
  refine ⟨(0, Link.regularLabel 0), ?_, fun p hp => Prod.ext ?_ rfl⟩
  · have h : (0 : ℕ → ℝ) ∈ (fun p : (ℕ → ℝ) × _ => p.1) ''
        (point n).datum.linkPoints (Fin.last 0) (point n).singularLabel 0 := by
      exact (Set.ext_iff.1 (datum_linkPoints (point n)) 0).2
        ⟨w, hw, ((StrSimplex.mem_graphInf_box _ _ _ w).1 hw).1⟩
    obtain ⟨⟨-, y⟩, hy, rfl⟩ := h
    exact hy
  · have h := (Set.ext_iff.1 (datum_linkPoints (point n)) p.1).1 ⟨p, hp, rfl⟩
    obtain ⟨z, hz, e⟩ := h
    rw [← e]
    exact ((StrSimplex.mem_graphInf_box _ _ _ z).1 hz).1

/-- The points of `E_x` for the sphere fill the unit sphere, behind radial coordinates `1`. -/
theorem sphere_linkPoints (n : ℕ) (i : Fin n) :
    (fun p : (ℕ → ℝ) × _ => p.1) ''
        (sphere n i).datum.linkPoints (Fin.last i.val) (sphere n i).singularLabel 0 =
      prefixInf i.val 1 ''
        {v : ℕ → ℝ | ∑ q : Fin (i.val + 1), v q ^ 2 = 1 ∧ ∀ p, i.val < p → v p = 0} := by
  rw [datum_linkPoints, ← sphereTuple_points i (standardFrame n)]
  exact (Set.image_image _ _ _).symm

/-- **The fibre over a frame.**  Read through the orthonormal frame `α` at the one point of
`X_(i+1)`, the fibre of the datum is `Y` with its frame turned by `α`. -/
theorem frameCylinder_turn {i : Fin n} (Y : Link n i)
    (α : OrthonormalFrameB (n - ((Fin.last i.val).val + 1))
      (Y.datum.toStructured.bundle (Fin.last i.val).succ).Fiber)
    (z : Y.datum.toShape.Graph 0 0) (b : ℝ) (v : EuclideanSpace ℝ (Fin (n - (i.val + 1))))
    (hb : z.1.2.2 = linkDirection n i.val b v) (hp : ∀ p < i.val, z.1.1.1 p = 1 ∧ z.1.2.1 p = 0) :
    z ∈ Y.datum.toStructured.toStructuredShape.frameCylinder (Fin.last i.val) α 0 ↔
      dropRadial i.val z ∈ (turn α.basis.repr.symm Y).cell.1.2 (0 : Fin 1) := by
  have hL := Y.datum.isLink (Fin.last i.val) α.proj.ofTopology
  have hx : α.proj.ofTopology = Y.singularLabel := (subsingleton_label Y _).elim _ _
  have inj : ∀ v v', linkDirection n i.val b v = linkDirection n i.val b v' → v = v' := by
    intro v v' e
    ext q
    have := congrFun e ⟨i.val + 1 + q, by have := q.isLt; omega⟩
    simp only [linkDirection, dif_pos (show i.val < i.val + 1 + (q : ℕ) by omega)] at this
    simpa using this
  have e : dropRadial i.val z =
      withBox (dropRadial i.val z) (linkDirection n i.val b v) :=
    Prod.ext (Prod.ext rfl (Prod.ext rfl hb)) rfl
  refine Iff.trans ?_ ((mem_turn α.basis.repr.symm Y (dropRadial i.val z) b v).symm.trans
    (Iff.of_eq (congrArg (fun y => y ∈ (turn α.basis.repr.symm Y).cell.1.2 (0 : Fin 1)) e.symm)))
  obtain ⟨⟨hmap, -, hsurj⟩, -⟩ := datum_link_zero Y
  constructor
  · rintro ⟨hbox, hl, b', v', hv', zF, hF, hq, hq', h4⟩
    obtain rfl : b' = b := by
      have := congrFun (hv'.symm.trans hb) i
      simpa [linkDirection] using this
    obtain rfl : v' = v := inj _ _ (hv'.symm.trans hb)
    have hm := hL.mem_of_time hF hbox hl
    rw [hx] at hm
    refine Set.mem_of_eq_of_mem ?_ (hmap hm)
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ hq'.symm)) ?_
    · exact funext fun p => (congrFun (congrArg Prod.fst hq) (i.val + p)).symm
    · exact funext fun p => (congrFun (congrArg Prod.snd hq) (i.val + p)).symm
    · exact TotalSpace.ext rfl (heq_of_eq (congrArg (fun y => y.snd) h4 :).symm)
  · intro hm
    obtain ⟨w, hw, hwe⟩ := hsurj hm
    have hbox : z.1.1.2 ∈ boxFamily (linkIntervals n i.val) := by
      have := (Y.datum.isLink (Fin.last i.val) Y.singularLabel).1.1 0 |>.subset_box 0 hw
      have e2 : w.1.1.2 = z.1.1.2 := congrArg (fun y => y.1.1.2) hwe
      exact e2 ▸ this
    have hlow : ∀ d : Fin n, d.val < i.val → z.1.1.2.1 d = 1 / 2 := fun d hd =>
      (Y.closed _ hm d hd).1
    refine ⟨hbox, hlow, b, v, hb, w, ?_, ?_, congrArg (fun y => y.1.2.2) hwe, ?_⟩
    · rw [show α.proj.ofTopology = Y.singularLabel from hx]
      exact hw
    · have hwp := (datum_link_zero Y).2 w hw
      refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
      · rcases lt_or_ge p i.val with h | h
        · exact (hwp p h).1.trans (hp p h).1.symm
        · have e3 : w.1.1.1 (i.val + (p - i.val)) = z.1.1.1 (i.val + (p - i.val)) :=
            congrFun (congrArg (fun y => y.1.1.1) hwe) (p - i.val)
          rwa [Nat.add_sub_cancel' h] at e3
      · rcases lt_or_ge p i.val with h | h
        · exact (hwp p h).2.trans (hp p h).2.symm
        · have e3 : w.1.2.1 (i.val + (p - i.val)) = z.1.2.1 (i.val + (p - i.val)) :=
            congrFun (congrArg (fun y => y.1.2.1) hwe) (p - i.val)
          rwa [Nat.add_sub_cancel' h] at e3
    · exact TotalSpace.ext (congrArg (WithTopology.toTopology ⊥)
        ((subsingleton_label Y _).elim _ _) :) (heq_of_eq (congrArg (fun y => y.2.snd) hwe :))

/-! ### The closed morphism -/

/-- Reading the coordinates at the places of the moved ones. -/
def unmove (i : ℕ) (z : FrTriple n) : FrTriple n :=
  ((((fun q => z.1.1.1 (linkBody i q)), z.1.1.2), ((fun q => z.1.2.1 (linkBody i q)), z.1.2.2)),
    z.2)

/-- The closed morphism is `Y` up to a move of body coordinates: same times, vectors and
framing. -/
theorem object_bijOn {i : Fin n} (Y : Link n i) :
    Y.object.1.1 = linkIntervals n i.val ∧
      Set.BijOn (unmove i.val) (Y.object.1.2 (0 : Fin 1)) (Y.cell.1.2 (0 : Fin 1)) := by
  have h : ∀ w : FrTriple n, unmove i.val (moveBody i.val w) = w := by
    intro w
    simp only [unmove, moveBody, bodyEmb, (linkBody_injective i.val).extend_apply]
  refine ⟨Y.intervals_eq, ?_, ?_, fun w hw => ⟨_, ⟨w, hw, rfl⟩, h w⟩⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (h w).symm ▸ hw
  · rintro _ ⟨w, -, rfl⟩ _ ⟨w', -, rfl⟩ e
    rw [h, h] at e
    rw [e]

/-- The closed morphism has boundary nowhere: it stays, with no velocity, at the height `1/2` of
the looped directions, between their two intervals. -/
theorem object_closed {i : Fin n} (Y : Link n i) {z : FrTriple n}
    (hz : z ∈ Y.object.1.2 (0 : Fin 1)) (d : Fin n) (hd : d.val < i.val) :
    z.1.1.2.1 d = 1 / 2 ∧ z.1.2.2 d = 0 :=
  Y.closed (unmove i.val z) ((object_bijOn Y).2.mapsTo hz) d hd

/-- **A loop object.**  Over either interval of a looped direction the closed morphism is empty:
in those directions it runs from the empty manifold to itself. -/
theorem object_faces_empty {i : Fin n} (Y : Link n i) {z : FrTriple n}
    (hz : z ∈ Y.object.1.2 (0 : Fin 1)) (d : Fin n) (hd : d.val < i.val)
    (j : Fin ((morphismIndex n i.val d).len + 1)) (s : ExtSimplex 0) :
    ¬ ((Y.object.1.1 d).a j s ≤ z.1.1.2.1 d ∧ z.1.1.2.1 d ≤ (Y.object.1.1 d).b j s) := by
  rw [(object_closed Y hz d hd).1, congrFun (object_bijOn Y).1 d]
  rcases halfFreeBelow_linkIntervals i d hd j s with h | h
  · exact fun h' => h'.1.not_gt h
  · exact fun h' => h'.2.not_gt h

/-- The closed morphism leaves free the body coordinates of the stratum of the cone point. -/
theorem object_avoids {i : Fin n} (Y : Link n i) {z : FrTriple n}
    (hz : z ∈ Y.object.1.2 (0 : Fin 1)) {q : ℕ} (hq : 2 ^ (i.val + 1) ∣ q + 1) :
    z.1.1.1 q = 0 ∧ z.1.2.1 q = 0 := by
  obtain ⟨w, -, rfl⟩ := hz
  have h : ¬ ∃ p, linkBody i.val p = q := fun ⟨p, hp⟩ =>
    not_dvd_linkBody i.val p (hp.symm ▸ hq)
  exact ⟨Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h⟩

/-- The intervals of the closed morphism are those of links: `[0, 1/4] ≤ [3/4, 1]` in the looped
directions, `[3/4, 1]` in the radial one, `[0, 1]` afterwards. -/
theorem object_intervals {i : Fin n} (Y : Link n i) (d : Fin n) (s : ExtSimplex 0) :
    ((Y.object.1.1 d).a 0 s, (Y.object.1.1 d).b 0 s) =
      if (d : ℕ) < i.val then (0, 1 / 4) else if (d : ℕ) = i.val then (3 / 4, 1) else (0, 1) := by
  rw [show Y.object.1.1 d = linkIntervals n i.val d from congrFun Y.intervals_eq d]
  unfold linkIntervals
  split_ifs <;> rfl

/-- The closed morphism determines the link. -/
theorem object_injective {i : Fin n} (Y Y' : Link n i) (h : Y.object = Y'.object) :
    Y.cell = Y'.cell := by
  refine Subtype.ext (Prod.ext (Y.intervals_eq.trans Y'.intervals_eq.symm) (funext fun β => ?_))
  refine Set.image_injective.2 ?_ (congrFun (congrArg (fun p => p.1.2) h) β :
    moveBody i.val '' Y.cell.1.2 β = moveBody i.val '' Y'.cell.1.2 β)
  intro z w hzw
  exact Prod.ext (Prod.ext
    (Prod.ext (bodyEmb_injective _ (congrArg (fun y => y.1.1.1) hzw))
      (congrArg (fun y => y.1.1.2) hzw :))
    (Prod.ext (bodyEmb_injective _ (congrArg (fun y => y.1.2.1) hzw))
      (congrArg (fun y => y.1.2.2) hzw :))) (congrArg Prod.snd hzw :)

/-- The triples of the closed morphism are those of the link with the coordinates moved. -/
theorem mem_object_moveBody {i : Fin n} (Y : Link n i) (z : FrTriple n) :
    moveBody i.val z ∈ Y.object.1.2 (0 : Fin 1) ↔ z ∈ Y.cell.1.2 (0 : Fin 1) := by
  have h : ∀ w : FrTriple n, unmove i.val (moveBody i.val w) = w := by
    intro w
    simp only [unmove, moveBody, bodyEmb, (linkBody_injective i.val).extend_apply]
  constructor
  · intro hz
    exact h z ▸ (object_bijOn Y).2.mapsTo hz
  · exact fun hz => ⟨z, hz, rfl⟩

/-- **Equivariance.**  The closed morphism of the link turned by `A` is that of the link turned
by `A`. -/
theorem object_turn {i : Fin n} (A : EuclideanSpace ℝ (Fin (n - (i.val + 1))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (n - (i.val + 1)))) (Y : Link n i) (z : FrTriple n) (b : ℝ)
    (v : EuclideanSpace ℝ (Fin (n - (i.val + 1)))) :
    withBox z (linkDirection n i.val b v) ∈ (turn A Y).object.1.2 (0 : Fin 1) ↔
      withBox z (linkDirection n i.val b (A v)) ∈ Y.object.1.2 (0 : Fin 1) := by
  constructor
  · rintro ⟨w, hw, hwe⟩
    have e3 : w.1.2.2 = linkDirection n i.val b v := congrArg (fun y => y.1.2.2) hwe
    refine ⟨withBox w (linkDirection n i.val b (A v)), (mem_turn A Y w b v).1 ?_, ?_⟩
    · rwa [withBox, ← e3]
    · exact Prod.ext (Prod.ext (congrArg (fun y => y.1.1) hwe :)
        (Prod.ext (congrArg (fun y => y.1.2.1) hwe :) rfl)) (congrArg Prod.snd hwe :)
  · rintro ⟨w, hw, hwe⟩
    have e3 : w.1.2.2 = linkDirection n i.val b (A v) := congrArg (fun y => y.1.2.2) hwe
    refine ⟨withBox w (linkDirection n i.val b v), (mem_turn A Y w b v).2 ?_, ?_⟩
    · rwa [withBox, ← e3]
    · exact Prod.ext (Prod.ext (congrArg (fun y => y.1.1) hwe :)
        (Prod.ext (congrArg (fun y => y.1.2.1) hwe :) rfl)) (congrArg Prod.snd hwe :)

/-- **An action.**  Turning by `1` changes nothing, and turning twice turns by the composite. -/
theorem object_turn_turn {i : Fin n} (A B : EuclideanSpace ℝ (Fin (n - (i.val + 1))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (n - (i.val + 1)))) (Y : Link n i) :
    (turn (LinearIsometryEquiv.refl ℝ _) Y).object = Y.object ∧
      (turn A (turn B Y)).object = (turn (A.trans B) Y).object := by
  refine ⟨congrArg Link.object (link_ext fun z b v => mem_turn _ Y z b v),
    congrArg Link.object (link_ext fun z b v => ?_)⟩
  rw [mem_turn, mem_turn, mem_turn]
  rfl

/-- **The fibre sphere.**  Read at the moved places the closed morphism of the sphere fills the
unit sphere, and turning the frame of the stratum by `-1`, where it has one, gives another
morphism. -/
theorem sphere_object (n : ℕ) (i : Fin n) :
    (fun z => (fun q => z.1.1.1 (linkBody i.val q))) '' (sphere n i).object.1.2 (0 : Fin 1) =
        {v : ℕ → ℝ | ∑ q : Fin (i.val + 1), v q ^ 2 = 1 ∧ ∀ p, i.val < p → v p = 0} ∧
      (i.val + 1 < n →
        (turn (LinearIsometryEquiv.neg ℝ) (sphere n i)).object ≠ (sphere n i).object) := by
  refine ⟨?_, fun hn h => ?_⟩
  · rw [← sphereTuple_points i (standardFrame n)]
    have e := (object_bijOn (sphere n i)).2.image_eq
    show (fun z => z.1.1.1) ∘ unmove i.val '' _ = _
    rw [Set.image_comp, e]
    rfl
  · let e₀ : EuclideanSpace ℝ (Fin (n - (i.val + 1))) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let w : Fin n → ℝ := linkDirection n i.val 0 e₀
    let y : Total (i.val + 1) n 0 := (Pi.single 0 1, midTime n i.val, ExtSimplex.vertex 0)
    have hy : y ∈ sphereCylinderSet i (linkIntervals n i.val) := by
      refine ⟨midTime_mem n i.val, ?_, fun d hd => if_neg hd.ne⟩
      simp [y, Pi.single_apply]
    let z : FrTriple n := ((y.toInf, (extendZero (i.val + 1) 0, w)),
      ⟨PUnit.unit, standardFrame n (sphereCoords i y.1 (0, w))⟩)
    have hz : z ∈ (sphere n i).cell.1.2 (0 : Fin 1) :=
      (mem_sphereCylinder_iff i _ _ _ z).2 ⟨y, (0, w), hy, by simp,
        fun d hd => by simp [w, linkDirection, hd.ne, Nat.not_lt.2 hd.le], rfl⟩
    have hc := object_injective _ _ h
    have hz' : withBox z w ∈ (turn (LinearIsometryEquiv.neg ℝ) (sphere n i)).cell.1.2 (0 : Fin 1) :=
      hc.symm ▸ hz
    have h2 := (mem_turn (LinearIsometryEquiv.neg ℝ) (sphere n i) z 0 e₀).1 hz'
    obtain ⟨y', u, -, -, -, he⟩ := (mem_sphereCylinder_iff i _ _ _ _).1 h2
    have hu : linkDirection n i.val 0 (-e₀) = u.2 := congrArg (fun y => y.1.2.2) he
    have hv : sphereCoords i y.1 (0, w) = sphereCoords i y'.1 u :=
      (standardFrame n).injective (congrArg (fun y => y.2.snd) he :)
    have := congrFun hv ⟨i.val + 1, hn⟩
    simp only [sphereCoords, dif_neg (Nat.not_succ_le_self i.val), ← hu] at this
    simp [w, e₀, linkDirection] at this
    norm_num at this

/-- The point and the empty manifold are different links, and their closed morphisms differ. -/
theorem point_object_ne_empty (n : ℕ) : (point n).object ≠ (emptyLink (n + 1) 0).object := by
  intro h
  obtain ⟨z, hz⟩ := point_nonempty n
  rw [object_injective _ _ h] at hz
  exact notMem_emptyCell (n + 1) 0 z hz

/-- The link object of the datum and `Y` are one bordism of `Y`-manifolds. -/
theorem inclusion_linkObject {i : Fin n} (Y : Link n i) :
    ((Y.datum.inclusion.app (1 : ℕ)).app (op (morphismIndex n i.val))).app _
        (Y.datum.linkObject Y.singularLabel) =
      ((Y.frInclusion.app (1 : ℕ)).app (op (morphismIndex n i.val))).app _ Y.object := by
  rw [Y.linkObject_eq]
  rfl

/-- **A morphism from the empty manifold to `Y`.**  The cone on `Y` ends at the closed morphism
`Y` included among the `Y`-manifolds. -/
theorem cone_end {i : Fin n} (Y : Link n i) :
    ((Y.datum.bord.obj (1 : ℕ)).map (targetHom i).op).app _ (Y.datum.cone Y.singularLabel) =
      ((Y.frInclusion.app (1 : ℕ)).app (op (morphismIndex n i.val))).app _ Y.object :=
  (Y.datum.target_cone Y.singularLabel).trans (inclusion_linkObject Y)

/-- **The added morphism.**  The cone on `Y` starts at the empty manifold and is none of the
framed bordisms: the manifolds with singularities are more. -/
theorem cone_notMem_frInclusion {i : Fin n} (Y : Link n i) :
    (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).IsTrivialOn
        (A := Y.datum.bord) (Y.datum.cone Y.singularLabel) ∧
      ¬ ∃ q, ((Y.frInclusion.app (1 : ℕ)).app (op (morphismIndex n (i.val + 1)))).app _ q =
        Y.datum.cone Y.singularLabel := by
  refine ⟨Y.datum.isTrivialOn_cone Y.singularLabel, ?_⟩
  rintro ⟨q, hq⟩
  obtain ⟨z, hz⟩ := ConeSanity.vertex_nonempty Y.datum Y.singularLabel
  rw [← hq] at hz
  exact (Set.eq_empty_iff_forall_notMem.1
    ((Y.datum.baseInclusion_graphs (Link.regularLabel i.val) _ q).2.2 (Fin.last i.val) 0) z) hz

/-- The regular points of the link object are those of the closed morphism. -/
theorem linkObject_regular {i : Fin n} (Y : Link n i) :
    (Y.datum.linkObject Y.singularLabel).1.2 0 (0 : Fin 1) =
      Y.datum.below.baseGraph (Link.regularLabel i.val) '' Y.object.1.2 (0 : Fin 1) := by
  rw [Y.linkObject_eq]
  exact congrFun (Y.datum.below.baseInclusion_graphs (Link.regularLabel i.val) _ Y.object).2.1 0

/-- **The cone on a sphere.**  In every codimension it has a vertex and, at every radial
coordinate in `[0, 1)`, regular points. -/
theorem sphere_cone (n : ℕ) (i : Fin n) {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) :
    ((((sphere n i).datum.cone (sphere n i).singularLabel).1.2 (Fin.last (i.val + 1))
        (0 : Fin 1)).Nonempty) ∧
      ∃ z ∈ ((sphere n i).datum.cone (sphere n i).singularLabel).1.2
          ((0 : Fin (i.val + 1)).castSucc) (0 : Fin 1), z.1.1.1 0 = a := by
  refine ⟨ConeSanity.vertex_nonempty _ _, ?_⟩
  obtain ⟨w, hw, -⟩ := (Set.ext_iff.1 (sphere_object n i).1 (Pi.single 0 1)).2
    ⟨by simp [Pi.single_apply, Finset.sum_ite_eq'], fun p hp => Pi.single_eq_of_ne (by omega) _⟩
  have hw' : (sphere n i).datum.below.baseGraph (Link.regularLabel i.val) w ∈
      ((sphere n i).datum.linkObject (sphere n i).singularLabel).1.2 0 (0 : Fin 1) := by
    rw [linkObject_regular]
    exact ⟨w, hw, rfl⟩
  obtain ⟨z, hz, -, ha, -⟩ := ConeSanity.exists_cone_point (sphere n i).datum
    (sphere n i).singularLabel 0 hw' h0 h1
  exact ⟨z, hz, ha⟩

/-- **The cone on the empty manifold is a point**, the vertex, times the box. -/
theorem emptyLink_cone (n : ℕ) (i : Fin n) :
    ((emptyLink n i).datum.cone (emptyLink n i).singularLabel).1.2
        ((0 : Fin (i.val + 1)).castSucc) (0 : Fin 1) = ∅ ∧
      (((emptyLink n i).datum.cone (emptyLink n i).singularLabel).1.2 (Fin.last (i.val + 1))
        (0 : Fin 1)).Nonempty := by
  refine ⟨Set.eq_empty_of_forall_notMem fun z hz => ?_, ConeSanity.vertex_nonempty _ _⟩
  obtain ⟨w, hw, -⟩ := ConeSanity.cone_point_from_link _ _ 0 z hz
  rw [linkObject_regular] at hw
  obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hw
  exact notMem_emptyCell n i.val v hv

/-! ### The framed bordisms among the `Y`-manifolds -/

/-- An included bordism keeps its intervals and has no singular point. -/
theorem frInclusion_strata {i : Fin n} (Y : Link n i) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (p : (((PBordFrGamma n n).obj (1 : ℕ)).obj K) _⦋0⦌) (j : Fin (i.val + 1)) (β : Fin 1) :
    (((Y.frInclusion.app (1 : ℕ)).app K).app (op ⦋0⦌) p).1.1 = p.1.1 ∧
      (((Y.frInclusion.app (1 : ℕ)).app K).app (op ⦋0⦌) p).1.2 j.succ β = ∅ :=
  ⟨(Y.datum.baseInclusion_graphs (Link.regularLabel i.val) K p).1,
    (Y.datum.baseInclusion_graphs (Link.regularLabel i.val) K p).2.2 j β⟩

/-- The included bordisms keep intervals, points, vectors and framings, with `1` in the radial
coordinates. -/
theorem frInclusion_regular {i : Fin n} (Y : Link n i) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (p : (((PBordFrGamma n n).obj (1 : ℕ)).obj K) _⦋0⦌) (β : Fin 1) :
    (((Y.frInclusion.app (1 : ℕ)).app K).app (op ⦋0⦌) p).1.1 = p.1.1 ∧
      Set.BijOn (dropRadial (i.val + 1))
        ((((Y.frInclusion.app (1 : ℕ)).app K).app (op ⦋0⦌) p).1.2 0 β) (p.1.2 β) ∧
      ∀ z ∈ (((Y.frInclusion.app (1 : ℕ)).app K).app (op ⦋0⦌) p).1.2 0 β, ∀ q ≤ i.val,
        z.1.1.1 q = 1 ∧ z.1.2.1 q = 0 := by
  obtain ⟨h1, h2, -⟩ := Y.datum.baseInclusion_graphs (Link.regularLabel i.val) K p
  refine ⟨h1, ?_⟩
  rw [show (((Y.frInclusion.app (1 : ℕ)).app K).app (op ⦋0⦌) p).1.2 0 β = _ from congrFun h2 β]
  refine ⟨⟨?_, ?_, fun w hw => ⟨_, ⟨w, hw, rfl⟩, dropRadial_baseGraph _ _ w⟩⟩, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (dropRadial_baseGraph Y.datum _ w).symm ▸ hw
  · rintro _ ⟨w, -, rfl⟩ _ ⟨w', -, rfl⟩ e
    exact congrArg _
      (((dropRadial_baseGraph _ _ w).symm.trans e).trans (dropRadial_baseGraph _ _ w'))
  · rintro _ ⟨w, -, rfl⟩ q hq
    exact ⟨if_pos (Nat.lt_succ_of_le hq), if_pos (Nat.lt_succ_of_le hq)⟩

/-- **`M_0` empty.**  A bordism of `Y`-manifolds is included from the framed bordisms exactly when
its singular stratum is empty and the radial coordinates of its points are `1`. -/
theorem frInclusion_range_iff {i : Fin n} (Y : Link n i) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (p : ((Y.datum.bord.obj (1 : ℕ)).obj K) _⦋0⦌) :
    (∃ q, (((Y.frInclusion.app (1 : ℕ)).app K).app (op ⦋0⦌)) q = p) ↔
      (∀ β, p.1.2 (Fin.last (i.val + 1)) β = ∅) ∧
        ∀ β, ∀ z ∈ p.1.2 0 β, ∀ q ≤ i.val, z.1.1.1 q = 1 := by
  refine (Y.datum.exists_baseInclusion_eq_iff (Link.regularLabel i.val) p).trans
    ⟨fun h => ⟨fun β => Set.eq_empty_of_forall_notMem fun z hz =>
      Nat.succ_ne_zero i.val (h _ β z hz).1,
      fun β z hz q hq => (h 0 β z hz).2.2 q (Nat.lt_succ_of_le hq)⟩, fun ⟨h1, h2⟩ j β z hz => ?_⟩
  rcases (nonempty_label_iff Y j).1 ⟨z.2.proj.ofTopology⟩ with rfl | rfl
  · exact ⟨rfl, heq_of_eq ((subsingleton_label Y 0).elim _ _),
      fun q hq => h2 β z hz q (Nat.le_of_lt_succ hq)⟩
  · rw [h1 β] at hz
    exact hz.elim

/-- Different framed bordisms stay different. -/
theorem frInclusion_injective {i : Fin n} (Y : Link n i) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    Function.Injective (((Y.frInclusion.app (1 : ℕ)).app K).app (op ⦋0⦌)) := by
  intro p q h
  have hp := frInclusion_regular Y K p
  have hq := frInclusion_regular Y K q
  refine Subtype.ext (Prod.ext ((hp 0).1.symm.trans ((congrArg (fun r => r.1.1) h :).trans
    (hq 0).1)) (funext fun β => ?_))
  rw [← (hp β).2.1.image_eq, ← (hq β).2.1.image_eq, h]

end CobordismSingularities.LinkSanity
