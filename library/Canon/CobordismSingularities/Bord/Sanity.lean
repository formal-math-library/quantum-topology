import Canon.CobordismSingularities.Bord
import Canon.CobordismSingularities.Datum.Sanity
import Canon.CobordismSingularities.Link.Sanity
import Canon.CobordismSingularities.Structured.OfFramed.Sanity
import Canon.Lemmas.CobordismSingularities.BendStratum
import Canon.Lemmas.CobordismSingularities.ConeSpaceTuple
import Canon.Lemmas.CobordismSingularities.LengthZero

/-!
# Tests for tuples of bordisms with singularities

The coordinates.

* In length three the radial coordinates of the codimensions `1`, `2`, `3` are `2`, `1`, `0`.
* At a cone point of codimension `i + 1` the radial coordinate, the coordinates of the stratum
  and those of the link are complementary: every coordinate is of exactly one of these kinds,
  and a link puts different coordinates at different places; so the product of a stratum, the
  radial line and a link is embedded.
* The coordinates of nested links agree.

The cones and the tuples, for any labels and links.

* A point of a cone has a radial coordinate that is not negative, and its frame is read from the
  point of the link whose component in the radial direction is the radial component.
* With a point in the standard frame as link the cone is a half line, and the first frame
  coordinate along it is the radial component: the frame points away from the vertex.
* In every stratum the radial coordinates of deeper codimensions are not negative; a point where
  one vanishes lies over a point of that stratum and of the link at its label, and over a point of
  a stratum every point of the link gives points with all small radial coordinates.
* Each member of a tuple is a `1`-tuple, different members have no point in common, and all of
  them lie in one finite-dimensional subspace of `ℝ^∞`.
* In length zero a tuple is a tuple of disjoint bordisms with a framing and a label, and the
  label of a stratum is constant along connected families of its points.
* The stratum of codimension `j` has dimension `n - j`; a datum with no labels in the last
  codimension has the tuples of the shorter one.
* The tuples of a framed datum are those of the structured one with the product walls.

The radial direction.

* Reading the links of one codimension in the coordinate `t = 1 - r` of a collar is a bijection
  of links, and the cone on them is then the collar in `t`, the stratum at `t = 1`.

The space of a member of a tuple of a datum.

* It is one Hausdorff space, compact over compact sets of times, with every stratum a closed
  subspace; near a stratum it is the image of `(0, 1]` times the wall, `1` going by the
  projection, and over a point of the stratum the wall is the link at its label.

The datum.

* The empty bordism is a tuple exactly when every link is a closed manifold of the shorter datum
  and the length is at most the dimension; a shape with a link that is no such manifold, or one
  longer than the dimension, has no tuples at all.
* The intervals of a link are `[0, 1/4] ≤ [3/4, 1]`, `[3/4, 1]` and `[0, 1]`.

Examples.

* With a framed point as link there is a tuple with a cone point and regular points up to it, and
  with a sphere as link likewise, in every codimension.
* With empty links an isolated singular point of any codimension.
* Non-example: with that link a cone point with no regular point.
* A link of codimension two: the slice at the time `1/2` of the looped direction.
* Non-examples of links: a line that changes along the radial direction, an interval across the
  looped direction, an end without the interval that reaches it.
-/

namespace CobordismSingularities.BordSanity

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

/-! ### The coordinates -/

/-- The radial coordinates in length three. -/
theorem radial_values : radialCoord 3 0 = 2 ∧ radialCoord 3 1 = 1 ∧ radialCoord 3 2 = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- The link never uses the coordinates of the stratum at which it sits or the radial one. -/
theorem linkCoord_avoids {k i : ℕ} (hi : i < k) (q : ℕ) :
    linkCoord k i q ∉ stratumCoords k (i + 1) ∧ linkCoord k i q ≠ radialCoord k i :=
  DatumSanity.linkCoord_notMem hi q

/-- Different coordinates of a link go to different places. -/
theorem linkCoord_ne {k i : ℕ} (hi : i < k) {q q' : ℕ} (h : q ≠ q') :
    linkCoord k i q ≠ linkCoord k i q' :=
  fun e => h (CobordismSingularities.linkCoord_injective hi.le e)

/-- The stratum does not use the radial coordinate of its cone. -/
theorem radialCoord_notMem_stratumCoords {k i : ℕ} (hi : i < k) :
    radialCoord k i ∉ stratumCoords k (i + 1) := by
  rintro (h | ⟨h, -⟩) <;> simp only [radialCoord] at h <;> omega

/-- Every coordinate is the radial one, one of the stratum, or one of the link. -/
theorem coord_cases {k i : ℕ} (hi : i < k) (p : ℕ) :
    p = radialCoord k i ∨ p ∈ stratumCoords k (i + 1) ∨ ∃ q, linkCoord k i q = p := by
  simp only [radialCoord, stratumCoords, Set.mem_ofPred_eq]
  by_cases h1 : p < k
  · by_cases h2 : p ≤ k - (i + 1)
    · rcases h2.lt_or_eq with h | h
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inl h
    · refine Or.inr (Or.inr ⟨p - (k - i), ?_⟩)
      rw [linkCoord_of_lt (by omega)]
      omega
  · by_cases h2 : 2 ^ i ∣ p - k + 1
    · obtain ⟨b, hb⟩ := h2
      obtain ⟨a, rfl | rfl⟩ := b.even_or_odd'
      · exact Or.inr (Or.inl (Or.inr ⟨by omega, a, by rw [hb, pow_succ, mul_assoc]⟩))
      · refine Or.inr (Or.inr ⟨2 ^ i * (a + 1) - 1 + i, ?_⟩)
        rw [linkCoord_of_le (Nat.le_add_left i _), Nat.add_sub_cancel]
        have hpos : 0 < 2 ^ i * (a + 1) := Nat.mul_pos (by positivity) a.succ_pos
        have h := linkBody_of_eq (i := i) (q := 2 ^ i * (a + 1) - 1) (a := a + 1) (by omega)
        have e : 2 * (a + 1) - 1 = 2 * a + 1 := by omega
        rw [e, ← hb] at h
        omega
    · refine Or.inr (Or.inr ⟨p - k + i, ?_⟩)
      rw [linkCoord_of_le (Nat.le_add_left i _), Nat.add_sub_cancel, linkBody_of_not_dvd h2]
      omega

/-- The product of the radial line, a link and a stratum of its codimension is embedded: a
coordinate sum determines all three. -/
theorem product_coords_unique {k i : ℕ} (hi : i < k) {a a' : ℝ} {e e' v v' : ℕ → ℝ}
    (hv : ∀ p ∉ stratumCoords k (i + 1), v p = 0) (hv' : ∀ p ∉ stratumCoords k (i + 1), v' p = 0)
    (h : Pi.single (radialCoord k i) a + linkEmb k i e + v =
      Pi.single (radialCoord k i) a' + linkEmb k i e' + v') :
    a = a' ∧ e = e' ∧ v = v' := by
  have hr := fun u => linkEmb_eq_zero (fun q => (linkCoord_avoids hi q).2) (v := u)
  have ha : a = a' := by
    have := congrFun h (radialCoord k i)
    simpa [hr, hv _ (radialCoord_notMem_stratumCoords hi),
      hv' _ (radialCoord_notMem_stratumCoords hi)] using this
  have he : e = e' := funext fun q => by
    have := congrFun h (linkCoord k i q)
    simpa [linkEmb_apply_linkCoord hi.le, hv _ (linkCoord_avoids hi q).1,
      hv' _ (linkCoord_avoids hi q).1, Pi.single_eq_of_ne (linkCoord_avoids hi q).2] using this
  exact ⟨ha, he, add_left_cancel (a := Pi.single (radialCoord k i) a + linkEmb k i e)
    (by rw [h, ha, he])⟩

/-- Nested corners: a coordinate of a link of a shallower codimension, moved as a coordinate of a
link of a deeper one, is where that shallower link puts it, radial coordinates included. -/
theorem linkCoord_nested {k i i' : ℕ} (h : i' < i) (hi : i ≤ k) (p : ℕ) :
    linkCoord k i (linkCoord i i' p) = linkCoord k i' p ∧
      linkCoord k i (radialCoord i i') = radialCoord k i' := by
  refine ⟨CobordismSingularities.linkCoord_linkCoord h hi p, ?_⟩
  rw [linkCoord_of_lt (by simp only [radialCoord]; omega)]
  simp only [radialCoord]
  omega

/-- The vector of a link of codimension two in dimension three read with radial component `5` over
a vector of frame `7` has the components `0, 5, 7`. -/
theorem direction_value :
    linkDirection 3 1 5 (WithLp.toLp 2 fun _ => 7) = ![0, 5, 7] :=
  DatumSanity.linkDirection_value

/-! ### Cones and tuples of any shape -/

variable {n k : ℕ} {X : SingularityShape n k}

/-- Over points of the stratum with radial coordinate zero the cone has radial coordinates that
are not negative, and its frame is that of a point of the link whose component in the radial
direction is the radial component. -/
theorem coneGraph_radial {l : ℕ} (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (G : Set (X.Graph i.succ l))
    (hG : ∀ zS ∈ G, zS.1.1.1 (radialCoord k i) = 0 ∧ zS.1.2.1 (radialCoord k i) = 0)
    {z : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l} (hz : z ∈ X.coneGraph i j G) :
    0 ≤ z.1.1.1 (radialCoord k i) ∧
      ∃ zS ∈ G, ∃ zE ∈ X.link i zS.2.proj.ofTopology j, z.2 = zE.2 ∧
        ∀ d : Fin n, (d : ℕ) = i → zE.1.2.2 d = z.1.2.1 (radialCoord k i) := by
  obtain ⟨zS, hS, zE, hE, a, b, ha, h1, h2, h3, h4⟩ := hz
  have h0 : ∀ v, linkEmb k i v (radialCoord k i) = 0 := fun v =>
    Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => (linkCoord_avoids i.is_lt q).2 hq
  refine ⟨?_, zS, hS, zE, hE, h4, fun d hd => ?_⟩
  · rw [h1]
    simp only [Pi.add_apply, Pi.single_eq_same, h0, (hG zS hS).1, add_zero]
    exact ha
  · rw [h2, h3]
    simp [linkDirection, hd, h0, (hG zS hS).2]

/-- With a point in the standard frame as link, the first frame coordinate of a vector at the
cone is its radial component: at the boundary of a manifold the first frame vector points away
from the vertex. -/
theorem pointCone_frame {n l : ℕ} (X : SingularityShape (n + 1) 1)
    (hX : ∀ x, ∀ zE ∈ X.link 0 x 0,
      (zE.2.snd : EuclideanSpace ℝ (Fin (n + 1))) = WithLp.toLp 2 zE.1.2.2)
    (G : Set (X.Graph (Fin.succ 0) l)) (hG : ∀ zS ∈ G, zS.1.2.1 0 = 0)
    {z : X.Graph ((0 : Fin 1).castLE (Nat.le_succ 1)) l} (hz : z ∈ X.coneGraph 0 0 G) :
    (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) 0 = z.1.2.1 0 := by
  obtain ⟨zS, hS, zE, hE, a, b, -, -, h2, h3, h4⟩ := hz
  have h0 : linkEmb 1 0 zE.1.2.1 0 = 0 :=
    linkEmb_eq_zero (fun q => (linkCoord_avoids Nat.zero_lt_one q).2) _
  rw [h4, h2, hX _ zE hE, h3]
  simp [linkDirection, radialCoord, h0, hG zS hS]

/-- With a point in the standard frame as link, the other frame coordinates of a vector at the
cone are, in their order, those of the stratum beneath it: the frame of the stratum follows the
radial one. -/
theorem pointCone_frame_tail {n l : ℕ} (X : SingularityShape (n + 1) 1)
    (hX : ∀ x, ∀ zE ∈ X.link 0 x 0,
      (zE.2.snd : EuclideanSpace ℝ (Fin (n + 1))) = WithLp.toLp 2 zE.1.2.2)
    {zS : X.Graph (Fin.succ 0) l}
    {z : X.Graph ((0 : Fin 1).castLE (Nat.le_succ 1)) l} (hz : z ∈ X.coneGraph 0 0 {zS})
    (e : Fin (n + 1 - 1)) :
    (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) ⟨(e : ℕ) + 1, by omega⟩ =
      (show EuclideanSpace ℝ (Fin (n + 1 - 1)) from zS.2.snd) e := by
  obtain ⟨w, rfl, zE, hE, a, b, -, -, -, h3, h4⟩ := hz
  rw [h4, hX _ zE hE, h3]
  simp [linkDirection]

/-- The cone on a point is a half line: its radial coordinates are the numbers that are not
negative. -/
theorem pointCone_halfLine {n l : ℕ} (X : SingularityShape (n + 1) 1)
    (hX : ∀ x (u : Fin (n + 1) → ℝ), ∃ zE ∈ X.link 0 x 0, zE.1.2.2 = u)
    (zS : X.Graph (Fin.succ 0) l) (h0 : zS.1.1.1 0 = 0) :
    (fun z => z.1.1.1 0) '' X.coneGraph 0 0 {zS} = Set.Ici 0 := by
  have hr : ∀ u, linkEmb 1 0 u 0 = 0 :=
    fun u => linkEmb_eq_zero (fun q => (linkCoord_avoids Nat.zero_lt_one q).2) u
  ext a
  constructor
  · rintro ⟨z, ⟨w, rfl, zE, -, c, b, hc, h1, -, -, -⟩, rfl⟩
    show 0 ≤ z.1.1.1 0
    rw [h1]
    simpa [radialCoord, h0, hr] using hc
  · intro ha
    obtain ⟨zE, hE, hu⟩ := hX zS.2.proj.ofTopology (linkDirection (n + 1) 0 0 zS.2.snd)
    refine ⟨((_, _), _), ⟨zS, rfl, zE, hE, a, 0, ha, rfl, rfl, hu, rfl⟩, ?_⟩
    simpa [radialCoord, h0] using hr zE.1.1.1

variable {l m : ℕ} {K : Fin n → ℕ} {I : ∀ d : Fin n, IntSimplex (K d) l}
  {G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)}

/-- In every stratum the radial coordinates of deeper codimensions are not negative. -/
theorem tuple_radial_nonneg (h : X.IsTuple I G) (j : Fin (k + 1)) (β : Fin m)
    {z : X.Graph j l} (hz : z ∈ G j β) (i : Fin k) (hij : (j : ℕ) < (i : ℕ) + 1) :
    0 ≤ z.1.1.1 (radialCoord k i) := by
  obtain ⟨r, σ, -, hσ⟩ := h.1 j
  obtain ⟨F, -, -, hF⟩ := (hσ β).2.2
  rw [hF] at hz
  obtain ⟨q, rfl⟩ := hz
  show 0 ≤ extendZero r q.1.1.1 (radialCoord k i)
  unfold extendZero
  split
  · exact q.2.2 ⟨_, ‹_›⟩ (by show k - ((i : ℕ) + 1) < k - (j : ℕ); omega)
  · exact le_rfl

/-- A point at radial coordinate zero lies over a point of that stratum, at the same time, and
comes from the link at its label. -/
theorem tuple_corner (h : X.IsTuple I G) (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m)
    {z : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l}
    (hz : z ∈ G (j.castLE (Nat.succ_le_succ i.isLt.le)) β)
    (h0 : z.1.1.1 (radialCoord k i) = 0) :
    ∃ zS ∈ G i.succ β, zS.1.1.2 = z.1.1.2 ∧ ∃ zE ∈ X.link i zS.2.proj.ofTopology j,
      z.2 = zE.2 := by
  obtain ⟨ε, -, hpos, hε⟩ := h.2.2 i j β
  have hlt : z.1.1.1 (radialCoord k i) < ε z.1.1.2 :=
    h0 ▸ hpos _ ((h.1 _).subset_box β hz)
  obtain ⟨zS, hS, zE, hE, a, b, -, h1, -, -, h4⟩ := (hε z hlt).1 hz
  exact ⟨zS, hS, by rw [h1], zE, hE, h4⟩

/-- Over a point of a stratum every vector of the link read along the radial direction gives
points with every small radial coordinate. -/
theorem tuple_near (h : X.IsTuple I G) (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m)
    {zS : X.Graph i.succ l} (hS : zS ∈ G i.succ β)
    {zE : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) 0}
    (hE : zE ∈ X.link i zS.2.proj.ofTopology j) (b : ℝ)
    (hb : zE.1.2.2 = linkDirection n i b zS.2.snd) :
    ∃ δ > 0, ∀ a : ℝ, 0 ≤ a → a < δ →
      ((((Pi.single (radialCoord k i) a + linkEmb k i zE.1.1.1 + zS.1.1.1, zS.1.1.2),
          (Pi.single (radialCoord k i) b + linkEmb k i zE.1.2.1 + zS.1.2.1, zS.1.2.2)), zE.2) :
        X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l) ∈
          G (j.castLE (Nat.succ_le_succ i.isLt.le)) β := by
  obtain ⟨ε, -, hpos, hε⟩ := h.2.2 i j β
  refine ⟨ε zS.1.1.2, hpos _ ((h.1 _).subset_box β hS), fun a ha haε => ?_⟩
  refine (hε _ ?_).2 ⟨zS, hS, zE, hE, a, b, ha, rfl, rfl, hb, rfl⟩
  show ((Pi.single (radialCoord k i) a : ℕ → ℝ) + linkEmb k i zE.1.1.1 + zS.1.1.1)
    (radialCoord k i) < ε zS.1.1.2
  have h1 : linkEmb k i zE.1.1.1 (radialCoord k i) = 0 :=
    Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => (linkCoord_avoids i.is_lt q).2 hq
  have h2 := h.2.1 i.succ β zS hS _ (radialCoord_notMem_stratumCoords i.is_lt)
  simp only [Pi.add_apply, Pi.single_eq_same, h1, h2.1, add_zero]
  exact haε

/-- Each member of a tuple is by itself one: a `1`-tuple over the same intervals. -/
theorem tuple_member (h : X.IsTuple I G) (β : Fin m) :
    X.IsTuple (m := 1) I fun j _ => G j β :=
  ⟨fun j => let ⟨r, σ, _, hσ⟩ := h.strata j
    ⟨r, fun _ => σ β, Subsingleton.pairwise, fun _ => hσ β⟩,
    ⟨fun j _ => h.cones.1 j β, fun i j _ => h.cones.2 i j β⟩, h.links, h.length_le⟩

/-- Different members of a tuple have no point in common. -/
theorem tuple_disjoint (h : X.IsTuple I G) (j : Fin (k + 1)) {β β' : Fin m} (hne : β ≠ β')
    {z w : X.Graph j l} (hz : z ∈ G j β) (hw : w ∈ G j β') : z.1.1 ≠ w.1.1 := by
  obtain ⟨r, σ, hd, hσ⟩ := h.strata j
  obtain ⟨F, -, -, hF⟩ := (hσ β).2.2
  obtain ⟨F', -, -, hF'⟩ := (hσ β').2.2
  rw [hF] at hz
  rw [hF'] at hw
  obtain ⟨q, rfl⟩ := hz
  obtain ⟨q', rfl⟩ := hw
  exact fun e => Set.disjoint_left.1 (hd hne) q.2.1.1 (Total.toInf_injective e ▸ q'.2.1.1)

/-- **Any ambient space.**  All strata and members of a tuple, with their vectors, lie in one
`ℝ^r ⊂ ℝ^∞`, the space `V` in which the family is embedded. -/
theorem tuple_common_ambient (h : X.IsTuple I G) :
    ∃ r : ℕ, ∀ j β, ∀ z ∈ G j β, ∀ p : ℕ, r ≤ p → z.1.1.1 p = 0 ∧ z.1.2.1 p = 0 := by
  choose r σ _ hσ using h.strata
  refine ⟨Finset.univ.sup r, fun j β z hz p hp => ?_⟩
  obtain ⟨F, -, -, hG⟩ := (hσ j β).2.2
  rw [hG] at hz
  obtain ⟨q, rfl⟩ := hz
  have hlt : ¬ p < r j := not_lt.2 ((Finset.le_sup (Finset.mem_univ j)).trans hp)
  exact ⟨dif_neg hlt, dif_neg hlt⟩

/-- **Labels are locally constant.** Along a connected family of points of a stratum the label
is constant. -/
theorem tuple_label_connected (h : X.IsTuple I G) (j : Fin (k + 1)) (β : Fin m)
    {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] (γ : T → X.Graph j l)
    (hγ : ∀ t, γ t ∈ G j β) (hc : Continuous fun t => (γ t).1.1) (s t : T) :
    (γ s).2.proj = (γ t).2.proj := by
  obtain ⟨r, σ, -, hσ⟩ := h.strata j
  obtain ⟨F, hF, hlin, hG⟩ := (hσ β).2.2
  let x : T → Total r n l := fun t => (fun p => (γ t).1.1.1 p, (γ t).1.1.2)
  have hx : ∀ t, ∃ q : cornerBundle (σ β).M (k - (j : ℕ)),
      q.1.1 = x t ∧ (F q).proj = (γ t).2.proj := fun t => by
    obtain ⟨q, hq⟩ := hG ▸ hγ t
    refine ⟨q, Prod.ext (funext fun p => ?_) (congrArg (fun z => z.1.1.2) hq),
      congrArg (fun z => z.2.proj) hq⟩
    have := congrArg (fun z => z.1.1.1 (p : ℕ)) hq
    simpa [Total.toInf, extendZero, p.isLt] using this
  choose q hq hl using hx
  let q0 : T → cornerBundle (σ β).M (k - (j : ℕ)) := fun t =>
    ⟨(x t, 0), ⟨hq t ▸ (q t).2.1.1, Submodule.zero_mem _⟩, hq t ▸ (q t).2.2⟩
  have hc' : Continuous fun t => (F (q0 t)).proj := by
    have hq0 : Continuous q0 := Continuous.subtype_mk
      ((((continuous_pi fun p : Fin r => (continuous_apply (p : ℕ)).comp hc.fst).prodMk
        hc.snd)).prodMk
        continuous_const) _
    exact (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin (n - (j : ℕ))))
      (Bundle.Trivial (WithDiscreteTopology (X.Label j))
        (EuclideanSpace ℝ (Fin (n - (j : ℕ)))))).comp
      (hF.comp hq0)
  have he : ∀ t, (F (q0 t)).proj = (γ t).2.proj := fun t => by
    obtain ⟨a, e, he⟩ := hlin (x t) (hq t ▸ (q t).2.1.1) (hq t ▸ (q t).2.2)
    rw [he (q0 t) rfl, ← hl t, he (q t) (hq t)]
  rw [← he s, ← he t]
  exact PreconnectedSpace.constant ‹_› hc'

/-- In length zero a tuple is a tuple of disjoint bordisms with a framing and a label. -/
theorem isTuple_zero_iff_framed {n l m : ℕ} {K : Fin n → ℕ} (Y : SingularityShape n 0)
    (I : ∀ d : Fin n, IntSimplex (K d) l) (G : ∀ j : Fin 1, Fin m → Set (Y.Graph j l)) :
    Y.IsTuple I G ↔
      ∃ q : StableStrTuple (EuclideanSpace ℝ (Fin n))
          (Trivial (WithDiscreteTopology (Y.Label 0)) (EuclideanSpace ℝ (Fin n))) n n m K l,
        q.1 = (I, G 0) :=
  ((SingularityShape.isTuple_zero_iff _ I G).trans (isStratum_zero_iff I (G 0))).trans
    ⟨fun h => ⟨⟨(I, G 0), h⟩, rfl⟩, fun ⟨⟨p, hp⟩, h⟩ => by
      subst h
      exact hp⟩

/-! ### The datum -/

/-- **The stratification.**  The stratum of codimension `j` has dimension `n - j`: with a single
interval in a direction before `j` it is empty, so a manifold of dimension below `j` has no points
of codimension `j`. -/
theorem tuple_stratum_empty (h : X.IsTuple I G) (j : Fin (k + 1)) (d : Fin n)
    (hd : (d : ℕ) < j) (hK : K d = 0) (β : Fin m) : G j β = ∅ := by
  obtain ⟨r, σ, -, hσ⟩ := h.strata j
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨x, hx, -⟩ := (hσ β).2.2.exists_mem hz
  have hn : n - (j : ℕ) + d < n := by
    have := h.length_le
    have := j.is_lt
    omega
  exact Set.notMem_empty x (((σ β).eq_empty_of_lt_of_eq_zero d hn hK) ▸ hx)

/-- **The general notion gives this one back.**  The tuples of a framed datum are the tuples of
the structured datum with discrete spaces and trivial bundles whose walls are the products: the
data with other spaces and bundles have their bordisms there. -/
theorem isTuple_iff_structured {n k m l : ℕ} (Y : SingularityDatum n k) {K : Fin n → ℕ}
    (I : ∀ d : Fin n, IntSimplex (K d) l)
    (G : ∀ j : Fin (k + 1), Fin m → Set (Y.toShape.Graph j l)) :
    Y.toShape.IsTuple I G ↔
      Y.toStructured.toStructuredShape.IsTuple I G (Y.toShape.productWalls G) :=
  OfFramedSanity.isTuple_iff Y I G

/-- **Completion.**  A datum with no labels in the last codimension is not distinguished from the
shorter one: its tuples have no points there, those of the shorter datum are tuples of it, and
these are all of them at the new radial coordinate `1`. -/
theorem tuple_completion {n k l m : ℕ} (Y : SingularityDatum n (k + 1))
    [IsEmpty (Y.Label (Fin.last (k + 1)))] {K : Fin n → ℕ} (I : ∀ d : Fin n, IntSimplex (K d) l)
    (G : ∀ j : Fin (k + 2), Fin m → Set (Y.toShape.Graph j l)) :
    (Y.toShape.IsTuple I G → ∀ β, G (Fin.last (k + 1)) β = ∅) ∧
    ((Y.toShape.IsTuple I G ∧ ∀ (j : Fin (k + 1)) β, ∀ z ∈ G j.castSucc β, z.1.1.1 0 = 1) ↔
      ∃ G', Y.below.toShape.IsTuple I G' ∧ Y.toShape.shiftGraphs G' = G) := by
  have hE : ∀ β, G (Fin.last (k + 1)) β = ∅ := fun β =>
    Set.eq_empty_of_forall_notMem fun z _ =>
      IsEmpty.false (show Y.Label (Fin.last (k + 1)) from z.2.proj.ofTopology)
  refine ⟨fun _ => hE, fun ⟨h, h1⟩ => ?_, fun ⟨G', h', e⟩ => ?_⟩
  · let p : ((Y.bord.obj (m : ℕ)).obj (op fun d => SimplexCategory.mk (K d))).obj (op ⦋l⦌) :=
      ⟨(I, G), h⟩
    obtain ⟨q, hq⟩ := (Y.exists_inclusion_eq_iff p).2 ⟨hE, h1⟩
    have hI : q.1.1 = I := congrArg (fun r => r.1.1) hq
    exact ⟨q.1.2, hI ▸ q.2, congrArg (fun r => r.1.2) hq⟩
  · subst e
    refine ⟨Y.toShape.isTuple_shiftGraphs Y.length_le Y.isLink ⟨(I, G'), h'⟩, fun j β z hz => ?_⟩
    simp only [SingularityShape.shiftGraphs, Fin.lastCases_castSucc] at hz
    obtain ⟨w, -, rfl⟩ := hz
    rfl

/-- The empty bordism is a tuple exactly when the shape is a singularity datum. -/
theorem isTuple_empty_iff {n k l m : ℕ} (Y : SingularityShape n k) {K : Fin n → ℕ}
    (I : ∀ d : Fin n, IntSimplex (K d) l) :
    Y.IsTuple (m := m) I (fun _ _ => ∅) ↔ (∀ i x, Y.IsLink i x) ∧ k ≤ n :=
  ⟨fun h => ⟨h.links, h.length_le⟩, fun h => ⟨fun _ => isStratum_empty _, ⟨fun _ _ _ hz => hz.elim,
    fun _ _ _ => ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos,
      fun z _ => iff_of_false (Set.notMem_empty z) fun ⟨_, hS, _⟩ => hS.elim⟩⟩, h.1, h.2⟩⟩

/-- **Non-example.** A shape of length one in dimension zero has no tuples, whatever its links: a
datum has no strata of negative dimension. -/
theorem not_tuple_too_long {l m : ℕ} (Y : SingularityShape 0 1)
    (I : ∀ d : Fin 0, IntSimplex ((fun _ => 0) d) l)
    (G : ∀ j : Fin 2, Fin m → Set (Y.Graph j l)) : ¬ Y.IsTuple (K := fun _ => 0) I G :=
  fun h => absurd h.length_le (by omega)

/-- **Non-example.** With all graphs as the link of codimension two there is no tuple, not even
the empty one: such a link is no closed manifold. -/
theorem not_tuple_full_link {l m : ℕ} {K : Fin 2 → ℕ} (I : ∀ d : Fin 2, IntSimplex (K d) l)
    (G : ∀ j : Fin 3, Fin m → Set ((DatumSanity.twoShape 2 fun _ => Set.univ).Graph j l)) :
    ¬ (DatumSanity.twoShape 2 fun _ => Set.univ).IsTuple I G := by
  intro h
  let z : StratumGraph 2 0 PUnit 0 :=
    (((0, (0, ExtSimplex.vertex 0)), (0, 0)), ⟨WithTopology.toTopology ⊥ PUnit.unit, 0⟩)
  have hz : z ∈ (DatumSanity.twoShape 2 fun _ => Set.univ).link 1 PUnit.unit 0 :=
    (DatumSanity.twoShape_link_one 2 (fun _ => Set.univ) PUnit.unit 0).symm ▸ Set.mem_univ z
  have := (((h.links 1 PUnit.unit).2 0 z hz).1 0 Nat.zero_lt_one).1
  change (0 : ℝ) = 1 / 2 at this
  norm_num at this

/-- **Links are cylinders.** For a tuple each link lies over exactly the times that are `1/2` in
the looped directions, in the end `(3/4, 1)` in the radial direction and in `(0, 1)` afterwards,
and it is the same over all of them. -/
theorem tuple_link_cylinder {n k l m : ℕ} {X : SingularityShape n k} {K : Fin n → ℕ}
    {I : ∀ d : Fin n, IntSimplex (K d) l} {G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)}
    (h : X.IsTuple I G) (i : Fin k) (x : X.Label i.succ) (j : Fin ((i : ℕ) + 1))
    {z : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) 0} (hz : z ∈ X.link i x j)
    (t : Fin n → ℝ) :
    ((((z.1.1.1, (t, z.1.1.2.2)), z.1.2), z.2) :
        X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) 0) ∈ X.link i x j ↔
      ∀ d : Fin n, if (d : ℕ) < i then t d = 1 / 2 else
        if (d : ℕ) = i then 3 / 4 < t d ∧ t d < 1 else 0 < t d ∧ t d < 1 := by
  obtain ⟨⟨hs, -⟩, hl⟩ := h.links i x
  constructor
  · intro ht d
    have hd := (hs j).subset_box (0 : Fin 1) ht d
    split_ifs with h1 h2
    · exact ((hl j _ ht).1 d h1).1
    · simpa [linkIntervals, h2, upperInterval] using hd
    · simpa [linkIntervals, h1, h2, IntSimplex.unitFamily] using hd
  · intro ht
    refine (hl j z hz).2 t (fun d hd => ?_) fun d => ?_
    · have := ht d
      rw [if_pos hd] at this
      rw [this, ((hl j z hz).1 d hd).1]
    · have := ht d
      split_ifs at this with h1 h2
      · have hlen : (morphismIndex n i d).len = 1 := by simp [morphismIndex, h1]
        simp [linkIntervals, endIntervals, h1, this, hlen]
        norm_num
      · simpa [linkIntervals, h2, upperInterval] using this
      · simpa [linkIntervals, h1, h2, IntSimplex.unitFamily] using this

/-- **Non-example.** With a line that changes along the radial direction as link there is no
tuple, not even the empty one. -/
theorem not_tuple_slanted {n l m : ℕ} {K : Fin (n + 1) → ℕ}
    (I : ∀ d : Fin (n + 1), IntSimplex (K d) l) :
    ¬ (DatumSanity.oneShape (n + 1) (DatumSanity.oneLabel
      ((DatumSanity.slantedLink n).1.2 0))).IsTuple (m := m) I fun _ _ => ∅ :=
  fun h => DatumSanity.not_isLink_slanted n (h.links 0 PUnit.unit)

/-- **Non-example.** With the bare end of an interval as link of codimension two there is no
tuple: links are manifolds with singularities themselves. -/
theorem not_tuple_bare_end {n l m : ℕ} {K : Fin (n + 2) → ℕ}
    (I : ∀ d : Fin (n + 2), IntSimplex (K d) l) :
    ¬ (DatumSanity.bareEndShape n).IsTuple (m := m) I fun _ _ => ∅ :=
  fun h => DatumSanity.not_isLink_bare_end n (h.links 1 PUnit.unit)

/-- The first and the last end of the intervals of a link in each direction. -/
theorem linkIntervals_values (n i : ℕ) (d : Fin n) (s : ExtSimplex 0) :
    ((linkIntervals n i d).a 0 s, (linkIntervals n i d).b 0 s) =
      if (d : ℕ) < i then (0, 1 / 4) else if (d : ℕ) = i then (3 / 4, 1) else (0, 1) := by
  unfold linkIntervals
  split_ifs <;> simp [endIntervals, upperInterval, IntSimplex.unitFamily]

/-- **Non-example.** A line that changes along the radial direction is no link. -/
theorem not_isLink_slanted (n : ℕ) :
    ¬ (DatumSanity.oneShape (n + 1)
      (DatumSanity.oneLabel ((DatumSanity.slantedLink n).1.2 0))).IsLink 0 PUnit.unit :=
  DatumSanity.not_isLink_slanted n

/-- **Non-example.** An end of an interval without the interval is no link: a link is a manifold
with singularities, with product neighbourhoods of its cone points. -/
theorem not_isLink_bare_end (n : ℕ) :
    ¬ (DatumSanity.bareEndShape n).IsLink 1 PUnit.unit :=
  DatumSanity.not_isLink_bare_end n

/-- An interval across the looped direction, off the wall, as a link of codimension two. -/
noncomputable def intervalAcross : SingularityShape 2 2 :=
  DatumSanity.twoShape 2 fun a => (Fin.cases
    (GraphInf.shift 1 '' DatumSanity.oneLabel (StrSimplex.box (linkIntervals 2 1) PUnit.unit
      (DatumSanity.standardFrame 2)).graphInf) (fun _ => ∅) :
    ∀ b : Fin 2, Set (StratumGraph 2 (b : ℕ) PUnit 0)) a

/-- **Non-example.** An interval across the looped direction is no link: a link is closed. -/
theorem not_isLink_across : ¬ intervalAcross.IsLink 1 PUnit.unit := by
  intro h
  let t : Fin 2 → ℝ := fun d => if (d : ℕ) = 0 then 1 / 8 else 7 / 8
  have ht : ((t, ExtSimplex.vertex 0) : (Fin 2 → ℝ) × ExtSimplex 0) ∈
      boxFamily (linkIntervals 2 1) := by
    intro d
    fin_cases d
    · refine ⟨show (0 : ℝ) < 1 / 8 by norm_num, ?_⟩
      show (1 / 8 : ℝ) < if ((Fin.last _ : Fin ((morphismIndex 2 1 0).len + 1)) : ℕ) = 0
        then 1 / 4 else 1
      split_ifs <;> norm_num
    · exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩
  let w : GraphInf (EuclideanSpace ℝ (Fin 2)) (Trivial PUnit (EuclideanSpace ℝ (Fin 2))) 2 0 :=
    (((0, (t, ExtSimplex.vertex 0)), (0, 0)), ⟨PUnit.unit, DatumSanity.standardFrame 2 0⟩)
  have hz : GraphInf.shift 1 ((w.1, ⟨WithTopology.toTopology ⊥ PUnit.unit, w.2.snd⟩) :
      StratumGraph 2 0 PUnit 0) ∈ intervalAcross.link 1 PUnit.unit 0 :=
    (DatumSanity.twoShape_link_one 2 _ PUnit.unit 0).symm ▸
      ⟨_, ⟨w, (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, ht, rfl, rfl⟩, rfl⟩, rfl⟩
  have := ((h.2 0 _ hz).1 0 Nat.zero_lt_one).1
  change t 0 = 1 / 2 at this
  norm_num [t] at this

/-- **Non-example.** With an interval across the looped direction as link there is no tuple:
links are closed. -/
theorem not_tuple_across {l m : ℕ} {K : Fin 2 → ℕ} (I : ∀ d : Fin 2, IntSimplex (K d) l) :
    ¬ intervalAcross.IsTuple (m := m) I fun _ _ => ∅ :=
  fun h => not_isLink_across (h.links 1 PUnit.unit)

/-- The slice of the box at the time `1/2` of the looped direction, with no regular point, as a
link of codimension two. -/
noncomputable def midSlice : SingularityShape 2 2 :=
  DatumSanity.twoShape 2 fun a => DatumSanity.isolatedGraphs one_le_two
    (⟨fun _ => PUnit, fun _ _ _ => ∅⟩ : SingularityShape 2 1) (linkIntervals 2 1) PUnit.unit a 0

/-- The slice at the time `1/2` of the looped direction is a link: in this direction a link sits
in the middle. -/
theorem isLink_midSlice : midSlice.IsLink 1 PUnit.unit := by
  have hI : SliceFree 1 (linkIntervals 2 1) := by
    intro d hd j s
    obtain rfl : d = 0 := Fin.ext (Nat.lt_one_iff.1 hd)
    show 1 / 2 < (if (j : ℕ) = 0 then (0 : ℝ) else 3 / 4) ∨
      (if (j : ℕ) = 0 then (1 / 4 : ℝ) else 1) < 1 / 2
    split_ifs
    · exact Or.inr (by norm_num)
    · exact Or.inl (by norm_num)
  have hl : ∀ a : Fin 2, midSlice.link 1 PUnit.unit a =
      DatumSanity.isolatedGraphs one_le_two
        (⟨fun _ => PUnit, fun _ _ _ => ∅⟩ : SingularityShape 2 1) (linkIntervals 2 1)
        PUnit.unit a 0 :=
    DatumSanity.twoShape_link_one 2 _ PUnit.unit
  have h := DatumSanity.isTuple_isolated one_le_two (midSlice.truncate 1 one_le_two)
    (fun i x j => by
      obtain rfl : i = 0 := Fin.eq_zero i
      simp [SingularityShape.link, SingularityShape.truncate, midSlice, DatumSanity.twoShape]
      rfl)
    (linkIntervals 2 1) hI PUnit.unit
  have e : (fun (a : Fin 2) (_ : Fin 1) => midSlice.link 1 PUnit.unit a) =
      DatumSanity.isolatedGraphs one_le_two (midSlice.truncate 1 one_le_two)
        (linkIntervals 2 1) PUnit.unit :=
    funext fun a => funext fun β => by rw [Fin.eq_zero β]; exact hl a
  refine ⟨⟨fun a => ?_, ?_⟩, fun a z hz => ?_⟩
  · exact (congrFun e a).symm ▸ h.strata a
  · exact e.symm ▸ h.cones
  · match a with
    | 0 =>
      rw [hl 0] at hz
      exact hz.elim
    | 1 =>
      obtain ⟨y, hy, u, rfl⟩ := (hl 1) ▸ hz
      have hu := (mem_verticalSpace_slice _ one_le_two hy u.1).1 u.2
      refine ⟨fun d hd => ⟨hy.2 d hd, hu d hd⟩, fun t ht hbox => (hl 1).symm ▸ ?_⟩
      have hy' : ((y.1, t, y.2.2) : Total 0 2 0) ∈ sliceSet 1 (linkIntervals 2 1) :=
        ⟨hbox, fun d hd => (ht d hd).trans (hy.2 d hd)⟩
      exact ⟨(y.1, t, y.2.2), hy',
        ⟨u.1, (mem_verticalSpace_slice _ one_le_two hy' u.1).2 hu⟩, rfl⟩

/-! ### The coordinate of a collar

A collar `(0, 1] × q*E` has the coordinate `t = 1 - r`, which grows towards the cone point.  The
links of one codimension read in this coordinate are again links, and this is an involution. -/

section Collar

variable {n k : ℕ} {X : SingularityShape n k}

/-- A vector of the box with the component `c` negated. -/
def negComponent (c : ℕ) (v : Fin n → ℝ) : Fin n → ℝ := fun d => if (d : ℕ) = c then -v d else v d

theorem negComponent_negComponent (c : ℕ) (v : Fin n → ℝ) :
    negComponent c (negComponent c v) = v := by
  funext d
  simp only [negComponent]
  split_ifs <;> simp

theorem negComponent_linkDirection (i : ℕ) (b : ℝ) (v : EuclideanSpace ℝ (Fin (n - (i + 1)))) :
    negComponent i (linkDirection n i b v) = linkDirection n i (-b) v := by
  funext d
  simp only [negComponent, linkDirection]
  split_ifs <;> first | omega | simp

/-- A point of a graph with the component `c` of its box vector negated. -/
def negGraph {j : ℕ} {L : Type} {l : ℕ} (c : ℕ) (z : StratumGraph n j L l) : StratumGraph n j L l :=
  ((z.1.1, (z.1.2.1, negComponent c z.1.2.2)), z.2)

theorem negGraph_negGraph {j : ℕ} {L : Type} {l : ℕ} (c : ℕ) (z : StratumGraph n j L l) :
    negGraph c (negGraph c z) = z := by
  simp [negGraph, negComponent_negComponent]

/-- The shape whose links of the codimension `i + 1` are those of `X` read in the coordinate of a
collar. -/
abbrev collarShape (X : SingularityShape n k) (i : Fin k) : SingularityShape n k :=
  ⟨X.Label, fun i' x j => {z | if i' = i then negGraph i z ∈ X.link i' x j else z ∈ X.link i' x j}⟩

theorem mem_collarShape_link (i : Fin k) (x : X.Label i.succ) (j : Fin ((i : ℕ) + 1))
    (z : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) 0) :
    z ∈ (collarShape X i).link i x j ↔ negGraph i z ∈ X.link i x j :=
  iff_of_eq (if_pos rfl)

theorem collarShape_link_self (i : Fin k) (x : X.Label i.succ) (j : Fin ((i : ℕ) + 1)) :
    (collarShape X i).link i x j = negGraph i ⁻¹' X.link i x j :=
  Set.ext (mem_collarShape_link i x j)

/-- Read twice the links are back. -/
theorem collarShape_collarShape (X : SingularityShape n k) (i : Fin k) :
    collarShape (collarShape X i) i = X := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i' x j
  ext z
  show (if i' = i then (if i' = i then _ else _) else if i' = i then _ else _) ↔ _
  split_ifs
  · rw [negGraph_negGraph]
  · exact Iff.rfl

/-- **The radial direction.** The cone on the links read in the coordinate of a collar is the
collar `t ≤ 1` over the stratum at `t = 1`, with the `ℝ` of the codimension of a link the direction
of `t`. -/
theorem coneGraph_collarShape {l : ℕ} (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (G : Set (X.Graph i.succ l)) (z : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l) :
    z ∈ (collarShape X i).coneGraph i j G ↔
      ∃ zS ∈ G, ∃ zE ∈ X.link i zS.2.proj.ofTopology j, ∃ t c : ℝ, t ≤ 1 ∧
        z.1.1 = (Pi.single (radialCoord k i) (1 - t) + linkEmb k i zE.1.1.1 + zS.1.1.1, zS.1.1.2) ∧
        z.1.2 = (Pi.single (radialCoord k i) (-c) + linkEmb k i zE.1.2.1 + zS.1.2.1, zS.1.2.2) ∧
        zE.1.2.2 = linkDirection n i c zS.2.snd ∧ z.2 = zE.2 := by
  constructor
  · rintro ⟨zS, hS, zE, hE, a, b, ha, h1, h2, h3, h4⟩
    refine ⟨zS, hS, negGraph i zE, (mem_collarShape_link (X := X) i _ j zE).1 hE, 1 - a, -b,
      by linarith, ?_, ?_, ?_, h4⟩
    · rw [sub_sub_cancel]; exact h1
    · rw [neg_neg]; exact h2
    · show negComponent i zE.1.2.2 = _
      rw [h3, negComponent_linkDirection]
  · rintro ⟨zS, hS, zE, hE, t, c, ht, h1, h2, h3, h4⟩
    refine ⟨zS, hS, negGraph i zE, ?_, 1 - t, -c, by linarith, h1, h2, ?_, h4⟩
    · exact (mem_collarShape_link (X := X) i _ j _).2
        ((negGraph_negGraph (i : ℕ) zE).symm ▸ hE)
    · show negComponent i zE.1.2.2 = _
      rw [h3, negComponent_linkDirection]

/-- **The choice of the radial direction is harmless.** The links read in the coordinate of a
collar are links. -/
theorem isLink_collarShape (hn : k ≤ n) {i : Fin k} {x : X.Label i.succ} (h : X.IsLink i x) :
    (collarShape X i).IsLink i x := by
  let p : Fin n := ⟨i, i.isLt.trans_le hn⟩
  have hneg : ∀ v : Fin n → ℝ, negComponent i v = v + (-2 * v p) • Pi.single p 1 := by
    intro v
    funext d
    by_cases hd : d = p
    · subst hd
      simp [negComponent, p]
      ring
    · have : (d : ℕ) ≠ i := fun e => hd (Fin.ext e)
      simp [negComponent, this, hd]
  refine ⟨⟨fun j => ?_, ?_, ?_⟩, fun j z hz => ?_⟩
  · obtain ⟨r, σ, hdis, hσ⟩ := h.1.1 j
    refine ⟨r, σ, hdis, fun β => ⟨(hσ β).1, (hσ β).2.1, ?_⟩⟩
    obtain ⟨F, hF, hlin, hG⟩ := (hσ β).2.2
    have mem : ∀ y : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) 0,
        y ∈ X.link i x j ↔ ∃ q : cornerBundle (σ β).M ((i : ℕ) - j),
          ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), F q) = y := fun y => by
      rw [show X.link i x j = _ from hG]; rfl
    have hsingle : ∀ y ∈ (σ β).M, (∀ q : Fin r, (q : ℕ) < (i : ℕ) - j → 0 ≤ y.1 q) →
        ((0, Pi.single p 1) : (Fin r → ℝ) × (Fin n → ℝ)) ∈ verticalSpace (σ β).M y := by
      intro y hy hc
      refine single_mem_verticalSpace (σ β) p hy fun τ hτ => ?_
      have hm := (mem _).2 ⟨⟨(y, 0), ⟨hy, Submodule.zero_mem _⟩, hc⟩, rfl⟩
      have hbox := (σ β).subset_box y hy
      obtain ⟨q, hq⟩ := (mem _).1 ((h.2 j _ hm).2 (Function.update y.2.1 p τ)
        (fun d hd => Function.update_of_ne (fun e => by subst e; simp [p] at hd) _ _)
        (show (Function.update y.2.1 p τ, y.2.2) ∈ boxFamily (linkIntervals n i) by
          rw [← (hσ β).1]
          intro d
          rcases eq_or_ne d p with rfl | hd
          · simpa using hτ y.2.2
          · simpa [Function.update_of_ne hd] using hbox d))
      have e : q.1.1.toInf = Total.toInf (y.1, Function.update y.2.1 p τ, y.2.2) :=
        congrArg (fun w => w.1.1) hq
      exact Total.toInf_injective e ▸ q.2.1.1
    let R : ((Fin r → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] (Fin r → ℝ) × (Fin n → ℝ) :=
      { toFun := fun v => (v.1, negComponent i v.2)
        map_add' := fun v w => by
          refine Prod.ext rfl (funext fun d => ?_)
          simp only [negComponent, Prod.snd_add, Pi.add_apply]
          split_ifs <;> simp [add_comm]
        map_smul' := fun a v => by
          refine Prod.ext rfl (funext fun d => ?_)
          simp only [negComponent, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> simp }
    have hRR : ∀ v, R (R v) = v := fun v => Prod.ext rfl (negComponent_negComponent _ _)
    have hR : ∀ y ∈ (σ β).M, (∀ q : Fin r, (q : ℕ) < (i : ℕ) - j → 0 ≤ y.1 q) →
        ∀ v ∈ verticalSpace (σ β).M y, R v ∈ verticalSpace (σ β).M y := by
      intro y hy hc v hv
      have : R v = v + (-2 * v.2 p) • ((0, Pi.single p 1) : (Fin r → ℝ) × (Fin n → ℝ)) :=
        Prod.ext (by simp [R]) (by simpa [R] using hneg v.2)
      rw [this]
      exact Submodule.add_mem _ hv (Submodule.smul_mem _ _ (hsingle y hy hc))
    let S : cornerBundle (σ β).M ((i : ℕ) - j) → cornerBundle (σ β).M ((i : ℕ) - j) :=
      fun q => ⟨(q.1.1, R q.1.2), ⟨q.2.1.1, hR _ q.2.1.1 q.2.2 _ q.2.1.2⟩, q.2.2⟩
    have hS : ∀ q, S (S q) = q := fun q => Subtype.ext (Prod.ext rfl (hRR _))
    refine ⟨F ∘ S, hF.comp ?_, fun y hy hc => ?_, ?_⟩
    · exact (continuous_subtype_val.fst.prodMk
        (R.continuous_of_finiteDimensional.comp continuous_subtype_val.snd)).subtype_mk _
    · obtain ⟨a, e, he⟩ := hlin y hy hc
      let T : verticalSpace (σ β).M y ≃ₗ[ℝ] verticalSpace (σ β).M y :=
        LinearEquiv.ofInvolutive (R.restrict (hR y hy hc)) fun v => Subtype.ext (hRR v.1)
      refine ⟨a, T.trans e, fun q hq => ?_⟩
      subst hq
      exact (he (S q) rfl).trans rfl
    · rw [collarShape_link_self]
      ext z
      rw [Set.mem_preimage, mem]
      constructor
      · rintro ⟨q, hq⟩
        refine ⟨S q, ?_⟩
        have := congrArg (negGraph i) hq
        rw [negGraph_negGraph] at this
        rw [← this]
        show ((_, _), F (S (S q))) = _
        rw [hS]
        rfl
      · rintro ⟨q, rfl⟩
        exact ⟨S q, rfl⟩
  · intro j β z hz
    exact h.1.2.1 j β (negGraph i z) ((mem_collarShape_link (X := X) i x j z).1 hz) 
  · intro a b β
    obtain ⟨ε, hc, hpos, hcol⟩ := h.1.2.2 a b β
    refine ⟨ε, hc, hpos, fun z hz => ?_⟩
    have e : (collarShape X i).link (a.castLE i.isLt.le) = X.link (a.castLE i.isLt.le) := by
      funext y c
      ext w
      simp [collarShape, SingularityShape.link, Fin.ext_iff, a.isLt.ne]
    refine (mem_collarShape_link (X := X) i x (b.castLE (Nat.succ_le_succ a.isLt.le)) z).trans
      ((hcol (negGraph i z) hz).trans ?_)
    constructor
    · rintro ⟨zS, hS, zE, hE, c, d, hc', h1, h2, h3, h4⟩
      refine ⟨negGraph i zS, ?_, zE, ?_, c, d, hc', h1, ?_, h3, h4⟩
      · exact (mem_collarShape_link (X := X) i x _ _).2
          ((negGraph_negGraph (i : ℕ) zS).symm ▸ hS)
      · show zE ∈ (collarShape X i).link (a.castLE i.isLt.le) _ _
        rw [e]; exact hE
      · refine Prod.ext (congrArg Prod.fst h2 :) ?_
        show z.1.2.2 = negComponent i zS.1.2.2
        rw [← negComponent_negComponent (i : ℕ) z.1.2.2]
        exact congrArg (negComponent (i : ℕ)) (congrArg Prod.snd h2)
    · rintro ⟨zS, hS, zE, hE, c, d, hc', h1, h2, h3, h4⟩
      replace hS := (mem_collarShape_link (X := X) i x _ _).1 hS
      refine ⟨negGraph i zS, hS, zE, ?_, c, d, hc', h1, ?_, h3, h4⟩
      · change zE ∈ (collarShape X i).link (a.castLE i.isLt.le) _ _ at hE
        rw [e] at hE; exact hE
      · refine Prod.ext (congrArg Prod.fst h2 :) ?_
        exact congrArg (negComponent (i : ℕ)) (show z.1.2.2 = zS.1.2.2 by rw [h2])
  · replace hz := (mem_collarShape_link (X := X) i x j z).1 hz
    obtain ⟨hfix, hmove⟩ := h.2 j _ hz
    exact ⟨fun d hd => ⟨(hfix d hd).1,
      by simpa [negGraph, negComponent, hd.ne] using (hfix d hd).2⟩,
      fun t ht hb => (mem_collarShape_link (X := X) i x j _).2 (hmove t ht hb)⟩

/-- Reading in the coordinate of a collar is a bijection between the links. -/
theorem isLink_collarShape_iff (hn : k ≤ n) (i : Fin k) (x : X.Label i.succ) :
    (collarShape X i).IsLink i x ↔ X.IsLink i x :=
  ⟨fun h => by
    have key : ∀ Y, Y = X → ∀ y : Y.Label i.succ, y ≍ x → Y.IsLink i y → X.IsLink i x := by
      rintro Y rfl y hy hY
      exact eq_of_heq hy ▸ hY
    exact key _ (collarShape_collarShape X i) x HEq.rfl (isLink_collarShape hn h),
    isLink_collarShape hn⟩

end Collar

/-! ### The space of a member

A member of a tuple of a datum is one space `M`: the strata glued by collapsing every wall to the
stratum under it. -/

section Space

open Topology

variable {X : SingularityDatum n k} {l m : ℕ} {K : Fin n → ℕ}
  {I : ∀ d : Fin n, IntSimplex (K d) l}
  {G : ∀ j : Fin (k + 1), Fin m → Set (X.toShape.Graph j l)}

/-- The space `M` of a member is Hausdorff, compact over compact sets of times, and has the
stratum `i + 1` as a closed subspace. -/
theorem tuple_space (h : X.toShape.IsTuple I G) (β : Fin m) (i : Fin k) :
    let hc := SingularityShape.isConfiguration_pointSets h β
    T2Space (ConeSpace.Space hc ((i : ℕ) + 1)) ∧
      (∀ T ⊆ boxFamily I, IsCompact T →
        IsCompact (ConeSpace.time hc (c := (i : ℕ) + 1) ⁻¹' T)) ∧
      IsClosedEmbedding (ConeSpace.stratum hc i) :=
  ⟨ConeSpace.t2Space _, fun _ hT hTc => ConeSpace.isCompact_preimage_time _ hT hTc,
    ConeSpace.isClosedEmbedding_stratum _ i⟩

/-- The collar of the stratum `i + 1` in `M`: an open `U` around it and a map of `(0, 1]` times
the wall into `U` that is an open embedding off the stratum on `(0, 1)`, the projection at `1`,
and a quotient map as soon as every fibre of the projection is inhabited. -/
theorem tuple_collar (h : X.toShape.IsTuple I G) (β : Fin m) (i : Fin k) :
    let hc := SingularityShape.isConfiguration_pointSets h β
    ∃ (U : Set (ConeSpace.Space hc ((i : ℕ) + 1)))
      (f : Set.Ioc (0 : ℝ) 1 × ConeSpace.Wall hc i → U),
      IsOpen U ∧ Set.range (ConeSpace.stratum hc i) ⊆ U ∧
      IsOpenEmbedding (fun p : {p : Set.Ioc (0 : ℝ) 1 × ConeSpace.Wall hc i // p.1.1 < 1} =>
        (f p.1).1) ∧
      (∀ p, p.1.1 < 1 → (f p).1 ∉ Set.range (ConeSpace.stratum hc i)) ∧
      (∀ a, (f (⟨1, zero_lt_one, le_rfl⟩, a)).1 =
        ConeSpace.stratum hc i (ConeSpace.wallPoint hc i a)) ∧
      ((∀ zS ∈ G i.succ β, ∃ j, (X.link i zS.2.proj.ofTopology j).Nonempty) →
        IsQuotientMap f) := by
  intro hc
  obtain ⟨ε, hε⟩ := ConeSpace.exists_isCollarHeight hc i
  exact ⟨ConeSpace.collarSet hc i ε, ConeSpace.collarMap hε, ConeSpace.isOpen_collarSet hε,
    fun _ ⟨y, hy⟩ => hy ▸ ConeSpace.stratum_mem_collarSet y,
    ConeSpace.isOpenEmbedding_collarMap hε,
    fun p hp ⟨y, hy⟩ => ConeSpace.collarMap_ne_stratum hε hp y hy.symm,
    ConeSpace.collarMap_one hε,
    fun hne => ConeSpace.isQuotientMap_collarMap hε
      ((SingularityDatum.wallPoint_surjective_iff h β i).2 hne)⟩

/-- Over a point of a stratum the wall is the link at its label, so the wall is `q*E`. -/
theorem tuple_wall (h : X.toShape.IsTuple I G) (β : Fin m) (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) {zS : X.toShape.Graph i.succ l} (hS : zS ∈ G i.succ β) :
    {x | x ∈ SingularityShape.pointSets G β (j.castLE (Nat.succ_le_succ i.isLt.le)) ∧
      ConeSpace.radial i x = 0 ∧ ConeSpace.stratumPoint i x = zS.1.1} =
      (fun e : ℕ → ℝ => ((linkEmb k i e + zS.1.1.1, zS.1.1.2) : TotalInf n l)) ''
        ((fun w => w.1.1.1) '' X.link i zS.2.proj.ofTopology j) :=
  SingularityDatum.wall_fibre_eq h β i j hS

end Space

/-! ### Manifolds with boundary -/

/-- A shape of length two with the slice at the time `1/2` as link is a datum: it has tuples. -/
theorem exists_tuple_midSlice {l m : ℕ} {K : Fin 2 → ℕ} (I : ∀ d : Fin 2, IntSimplex (K d) l) :
    midSlice.IsTuple (m := m) I fun _ _ => ∅ := by
  refine (isTuple_empty_iff midSlice I).2 ⟨fun i x => ?_, le_rfl⟩
  match i, x with
  | 0, x => exact DatumSanity.isLink_of_empty midSlice 0 x (DatumSanity.twoShape_link_zero 2 _ x)
  | 1, PUnit.unit => exact isLink_midSlice

/-- With a framed point as link there is a tuple with a cone point and a regular point at radial
coordinate zero: the half interval. -/
theorem exists_tuple_cone (n : ℕ) :
    ∃ I G, (DatumSanity.pointDatum n).toShape.IsTuple
        (K := fun d => (morphismIndex (n + 1) 1 d).len) (l := 0) (m := 1) I G ∧
      (G (Fin.last 1) 0).Nonempty ∧
        ∃ z ∈ G ((0 : Fin 1).castLE (Nat.le_succ 1)) 0, z.1.1.1 0 = 0 := by
  obtain ⟨p, h⟩ := DatumSanity.pointDatum_exists_singular n
  exact ⟨_, _, p.2, h⟩

/-- **Manifolds with one kind of singularity.**  In every codimension the cone on a sphere is a
tuple: it has a vertex and, at every radial coordinate in `[0, 1)`, regular points. -/
theorem exists_tuple_sphere_cone (n : ℕ) (i : Fin n) {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) :
    ∃ I G, (LinkSanity.sphere n i).datum.toShape.IsTuple
        (K := fun d => (morphismIndex n (i.val + 1) d).len) (l := 0) (m := 1) I G ∧
      (G (Fin.last (i.val + 1)) 0).Nonempty ∧
        ∃ z ∈ G ((0 : Fin (i.val + 1)).castSucc) 0, z.1.1.1 0 = a :=
  ⟨_, _, ((LinkSanity.sphere n i).datum.cone (LinkSanity.sphere n i).singularLabel).2,
    LinkSanity.sphere_cone n i h0 h1⟩

/-- With empty links an isolated singular point of any codimension is a tuple: the stratum is kept
although no collar point goes to it. -/
theorem exists_tuple_isolated (n k : ℕ) :
    ∃ I G, (DatumSanity.emptyLinks n k).toShape.IsTuple (K := fun _ => 1) (l := 0) (m := 1) I G ∧
      (G (Fin.last k) 0).Nonempty :=
  ⟨_, _, (DatumSanity.isolatedCell n k).2, DatumSanity.isolatedCell_nonempty n k⟩

/-- **Non-example.** With a framed point as link a cone point needs regular points around it. -/
theorem not_tuple_isolated (n : ℕ) :
    ¬ ∃ I G, (DatumSanity.pointDatum n).toShape.IsTuple
        (K := fun _ => 1) (l := 0) (m := 1) I G ∧
      (G (Fin.last 1) 0).Nonempty ∧ G ((0 : Fin 1).castLE (Nat.le_succ 1)) 0 = ∅ :=
  fun ⟨I, G, h, h'⟩ => DatumSanity.pointDatum_not_isolated n ⟨⟨(I, G), h⟩, h'⟩

end CobordismSingularities.BordSanity
