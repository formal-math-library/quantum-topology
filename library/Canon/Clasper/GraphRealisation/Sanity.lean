/-
Tests of realisations of trivalent graphs.
-/
import Canon.Clasper.GraphRealisation
import Canon.Lemmas.Clasper.HopfCircleLinking
import Canon.Lemmas.Clasper.SeparatedY
import Canon.Lemmas.Clasper.ThetaRealisation
import Canon.Lemmas.Jacobi.EdgeWedgeTranslation
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherNotions.LeafCore
import Canon.Lemmas.FurtherNotions.PushedTheta
import Canon.Manifold.Orientation.Sphere

/-!
# Tests of realisations of trivalent graphs

* Two Y-claspers in `ℝ³` realise the theta graph whose edges join equal slots.
* Two copies of one Y-clasper realise no graph.
* The standard Hopf circles take their values; they have Gauss linking integral `4π` and do not link
  their parallels.  So in every realisation in `ℝ³` the oriented cores of the two leaves of an edge
  have linking integral `4π`, each leaf has framing zero, and leaves of different edges do not link.
* Y-graphs that realise the theta graph realise it with the half-edges at one vertex permuted if
  and only if the permutation is even: the cyclic orders at the vertices count.
* Each surface of a realisation has one node, three leaves and three bands, and the leaves lie two by
  two in disjoint balls, one for each edge.
* The half planes of the stubs take their values, are exchanged by a half turn that exchanges the
  circles, and miss the plane of the other circle; so in a realisation each leaf spans a disc off
  the band of the leaf that it is linked with, and off all nodes and all bands but its own.
* Disjoint Y-graphs in parallel planes, whose leaves are unlinked, realise no graph.
* The middle of one of the two Y-graphs can be pushed towards the other, far from the leaves, until
  they meet: from then on they realise the graph no more.
* Orientation-preserving embeddings carry realisations along, so that the 3-sphere has them too.
-/

noncomputable section

namespace Clasper

namespace GraphRealisationSanity

open FurtherNotions
open scoped Manifold ContDiff

/-- Example. The theta graph is realised by two Y-claspers in `ℝ³`. -/
theorem exists_isGraphRealisation :
    ∃ S : Fin 2 → GraphClasper (Manifold.Orientation.euclidean 3)
        (∅ : Set (EuclideanSpace ℝ (Fin 3))),
      IsGraphRealisation twistedTheta S :=
  ⟨thetaY, isGraphRealisation_thetaY⟩

/-- Non-example. Two copies of one Y-clasper realise no graph, as they are not disjoint. -/
theorem not_isGraphRealisation_const (D : Jacobi.Diagram (Fin 2) Empty) :
    ¬ IsGraphRealisation D (fun _ => thetaY 0) := by
  rintro ⟨hY, hd, -⟩
  obtain ⟨x, hx⟩ := (hY 0).2.2.2.nonempty
  exact Set.disjoint_left.1 (hd (show (0 : Fin 2) ≠ 1 by decide)) hx hx

/-- The two circles start at `(1, 0, 0)` and `(2, 0, 0)`; a quarter of a turn later they are at
`(0, 1, 0)` and `(1, 0, -1)`. -/
theorem hopfCircle_values :
    hopfCircle false 1 0 = WithLp.toLp 2 ![1, 0, 0] ∧
      hopfCircle true 1 0 = WithLp.toLp 2 ![2, 0, 0] ∧
      hopfCircle false 1 (Real.pi / 2) = WithLp.toLp 2 ![0, 1, 0] ∧
      hopfCircle true 1 (Real.pi / 2) = WithLp.toLp 2 ![1, 0, -1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [hopfCircle]

/-- The linking number is `+1`, not `-1`: the second circle crosses the plane of the first inside
its disc only at the centre, and there it goes in the direction of `(0, 0, 1)`, to which the first
circle turns counterclockwise; its other crossing is at `(2, 0, 0)`, outside the disc. -/
theorem hopfCircle_crosses_upwards :
    hopfCircle true 1 Real.pi = WithLp.toLp 2 ![0, 0, 0] ∧
      HasDerivAt (fun t => hopfCircle true 1 t 2) 1 Real.pi ∧
      hopfCircle true 1 0 0 = 2 := by
  refine ⟨by norm_num [hopfCircle], ?_, by norm_num [hopfCircle]⟩
  have h : HasDerivAt (fun t => -(1 * Real.sin t)) (-(1 * Real.cos Real.pi)) Real.pi :=
    ((Real.hasDerivAt_sin Real.pi).const_mul 1).neg
  simpa [hopfCircle] using h

/-- The two standard circles have Gauss linking integral `4π`, linking number `+1`, and each has
linking integral `0` with its parallel. -/
theorem linkingIntegral_hopfCircle :
    Knot.linkingIntegral (hopfCircle false 1) (hopfCircle true 1) = 4 * Real.pi ∧
      Knot.linkingIntegral (hopfCircle false 1) (hopfCircle false (11 / 10)) = 0 ∧
      Knot.linkingIntegral (hopfCircle true 1) (hopfCircle true (11 / 10)) = 0 := by
  refine ⟨?_, Knot.linkingIntegral_eq_zero_of_flat (fun _ => by simp [hopfCircle])
      (fun _ => by simp [hopfCircle]),
    Knot.linkingIntegral_eq_zero_of_apply_one_eq_zero (fun _ => by simp [hopfCircle])
      (fun _ => by simp [hopfCircle])⟩
  have h0 : hopfCircle false 1 = fun t => WithLp.toLp 2 ![Real.cos t, Real.sin t, 0] := by
    funext t
    simp [hopfCircle]
  have h1 : hopfCircle true 1 = fun t => WithLp.toLp 2 ![1 + Real.cos t, 0, -Real.sin t] := by
    funext t
    simp [hopfCircle]
  rw [h0, h1]
  exact Knot.linkingIntegral_positiveHopfPair

/-- The stub of each circle leaves it outwards in the plane of that circle: `(1, 2, 0)` and
`(1, 0, -2)` are on the stubs, their mirror images are not. -/
theorem hopfStub_values :
    WithLp.toLp 2 ![1, 2, 0] ∈ hopfStub false ∧ WithLp.toLp 2 ![1, 0, -2] ∈ hopfStub true ∧
      WithLp.toLp 2 ![1, -2, 0] ∉ hopfStub false ∧ WithLp.toLp 2 ![1, 0, 2] ∉ hopfStub true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hopfStub]

/-- In star charts without twists, which orient the surfaces of the Y-graphs `S`, `c a r` is the
circle of radius `r` on the leaf at the slot `a`, the core for `r = 1` and a parallel for
`r = 3 / 2`, and `B a` is the band between that slot and that leaf. -/
def AreLeafCurves {m : ℕ}
    (S : Fin m → GraphClasper (Manifold.Orientation.euclidean 3)
      (∅ : Set (EuclideanSpace ℝ (Fin 3))))
    (c : Fin m × Fin 3 → ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (B : Fin m × Fin 3 → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ v, ∃ ends χ leafAt, IsAtlas (Manifold.Orientation.euclidean 3) ∅ (S v).leaf (S v).diskLeaf
      (S v).node (S v).edge ends (fun _ => false) χ ∧ Function.Bijective leafAt ∧
    ∀ i, (∀ n, (ends (Sum.inl (leafAt i))).1 = (ends (Sum.inr (Sum.inr (n, i)))).1) ∧
      B (v, i) = (S v).edge (ends (Sum.inl (leafAt i))).1 ∧
      c (v, i) = fun r t : ℝ => χ (Sum.inl (leafAt i)) (0, r * Complex.exp (t * Complex.I))

/-- The half turn about the line `x = 1 / 2`, `z = -y`. -/
def halfTurn (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 - p 0, -p 2, -p 1]

/-- Property.  In a realisation every leaf spans an embedded disc that meets the Y-graphs only in
leaves at the ends of its edge and in its own band: no node and no other band passes through it. -/
theorem exists_disc_of_isGraphRealisation {m : ℕ} {D : Jacobi.Diagram (Fin m) Empty}
    {S : Fin m → GraphClasper (Manifold.Orientation.euclidean 3)
      (∅ : Set (EuclideanSpace ℝ (Fin 3)))} (hS : IsGraphRealisation D S) :
    ∃ c B, AreLeafCurves S c B ∧
      ∀ a, ∃ δ : ℂ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ δ ∧ Function.Injective δ ∧
        (∀ t : ℝ, δ (Complex.exp (t * Complex.I)) = c a 1 t) ∧
        Disjoint (δ '' Metric.closedBall 0 1) (B (D.slotPair a)) ∧
        ∀ w, (S w).carrier ∩ δ '' Metric.closedBall 0 1 ⊆
          (⋃ l, (S a.1).leaf l) ∪ (⋃ l, (S (D.slotPair a).1).leaf l) ∪ B a := by
  obtain ⟨-, -, ends, χ, leafAt, φ, hA, hb, hl, -, h⟩ := hS
  refine ⟨fun a r t => χ a.1 (Sum.inl (leafAt a.1 a.2)) (0, r * Complex.exp (t * Complex.I)),
    fun a => (S a.1).edge (ends a.1 (Sum.inl (leafAt a.1 a.2))).1,
    fun v => ⟨ends v, χ v, leafAt v, hA v, hb v, fun i => ⟨hl v i, rfl, rfl⟩⟩, fun a => ?_⟩
  -- the circle `b` lies in a plane, which misses the other stub
  have key : ∀ t ∈ D.tailSlots, ∀ b e, e ∩ Set.range (φ t) ⊆ φ t '' hopfStub (!b) →
      ∃ δ : ℂ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ δ ∧ Function.Injective δ ∧
        (∀ s : ℝ, δ (Complex.exp (s * Complex.I)) = φ t (hopfCircle b 1 s)) ∧
        Disjoint (δ '' Metric.closedBall 0 1) e ∧
        δ '' Metric.closedBall 0 1 ⊆ Set.range (φ t) := by
    intro t ht b e he
    obtain ⟨hloc, hinj, -⟩ := h t ht
    let f : ℂ → EuclideanSpace ℝ (Fin 3) := fun z =>
      WithLp.toLp 2 (if b then ![1 + z.re, 0, -z.im] else ![z.re, z.im, 0])
    refine ⟨φ t ∘ f, (contMDiff_iff_contDiff.1 hloc.contMDiff).comp ?_, hinj.comp fun z w hzw => ?_,
      fun s => congrArg (φ t) ?_, Set.disjoint_left.2 ?_,
      (Set.image_subset_range _ _).trans (Set.range_comp_subset_range _ _)⟩
    · have hre : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
      have him : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
      rw [contDiff_euclidean]
      intro i
      cases b <;> fin_cases i <;> simp [f] <;> fun_prop
    · have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hzw
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hzw
      have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hzw
      cases b <;> simp [f] at h0 h1 h2 <;> exact Complex.ext h0 (by assumption)
    · cases b <;> simp [f, hopfCircle, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · rintro _ ⟨z, -, rfl⟩ hz
      obtain ⟨p, hp, hpz⟩ := he ⟨hz, Set.mem_range_self _⟩
      rw [hinj hpz] at hp
      cases b <;> simp [f, hopfStub] at hp
  -- what lies in the ball of an edge lies on one of its two leaves or on one of their bands
  have hall : ∀ t ∈ D.tailSlots, ∀ w, ∀ x ∈ (S w).carrier, x ∈ Set.range (φ t) →
      (x ∈ ⋃ l, (S t.1).leaf l) ∨ (x ∈ ⋃ l, (S (D.slotPair t).1).leaf l) ∨
        x ∈ (S t.1).edge (ends t.1 (Sum.inl (leafAt t.1 t.2))).1 ∨
        x ∈ (S (D.slotPair t).1).edge
          (ends (D.slotPair t).1 (Sum.inl (leafAt (D.slotPair t).1 (D.slotPair t).2))).1 := by
    intro t ht w x hx hxt
    obtain ⟨-, -, -, -, hball, -⟩ := h t ht
    obtain ⟨a, ha, hm⟩ := Set.mem_iUnion₂.1 (hball w ⟨hx, hxt⟩)
    obtain ⟨-, hm⟩ := Set.mem_iUnion.1 hm
    rcases ha with rfl | rfl <;> rcases hm with hm | hm
    · exact Or.inl (Set.mem_iUnion.2 ⟨_, hm⟩)
    · exact Or.inr (Or.inr (Or.inl hm))
    · exact Or.inr (Or.inl (Set.mem_iUnion.2 ⟨_, hm⟩))
    · exact Or.inr (Or.inr (Or.inr hm))
  rcases Jacobi.Diagram.mem_tailSlots_or_slotPair_mem D a with ha | ha
  · obtain ⟨-, -, -, -, -, -, hT, he⟩ := h a ha
    obtain ⟨δ, h1, h2, h3, h4, h5⟩ := key a ha false _ hT
    refine ⟨δ, h1, h2, fun s => (h3 s).trans (by simpa using (he s).1.symm), h4, fun w x hx => ?_⟩
    rcases hall a ha w x hx.1 (h5 hx.2) with hm | hm | hm | hm
    · exact Or.inl (Or.inl hm)
    · exact Or.inl (Or.inr hm)
    · exact Or.inr hm
    · exact absurd hm (Set.disjoint_left.1 h4 hx.2)
  · obtain ⟨b, rfl⟩ : ∃ b, a = D.slotPair b :=
      ⟨_, (Jacobi.Diagram.slotPair_slotPair_apply D a).symm⟩
    rw [Jacobi.Diagram.slotPair_slotPair_apply] at ha ⊢
    obtain ⟨-, -, -, -, -, hF, -, he⟩ := h b ha
    obtain ⟨δ, h1, h2, h3, h4, h5⟩ := key b ha true _ hF
    refine ⟨δ, h1, h2, fun s => (h3 s).trans (by simpa using (he s).2.2.1.symm), h4,
      fun w x hx => ?_⟩
    rcases hall b ha w x hx.1 (h5 hx.2) with hm | hm | hm | hm
    · exact Or.inl (Or.inr hm)
    · exact Or.inl (Or.inl hm)
    · exact absurd hm (Set.disjoint_left.1 h4 hx.2)
    · exact Or.inr hm

/-- Property.  The two stubs are disjoint, each misses the plane of the other circle, and a half
turn exchanges them and the two circles, with their orientations reversed.  So in a realisation no
band threads the leaf that its own leaf is linked with: each leaf spans a disc off the band of the
other. -/
theorem edge_avoids_disc :
    (Disjoint (hopfStub false) (hopfStub true) ∧ ∀ b r t, hopfCircle (!b) r t ∉ hopfStub b ∧
      halfTurn (hopfCircle b r t) = hopfCircle (!b) r (Real.pi - t)) ∧
    (∀ b p, p ∈ hopfStub b ↔ halfTurn p ∈ hopfStub (!b)) ∧
    ∀ {m : ℕ} {D : Jacobi.Diagram (Fin m) Empty}
      {S : Fin m → GraphClasper (Manifold.Orientation.euclidean 3)
        (∅ : Set (EuclideanSpace ℝ (Fin 3)))}, IsGraphRealisation D S →
      ∃ c B, AreLeafCurves S c B ∧
        ∀ a, ∃ δ : ℂ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ δ ∧ Function.Injective δ ∧
          (∀ t : ℝ, δ (Complex.exp (t * Complex.I)) = c a 1 t) ∧
          Disjoint (δ '' Metric.closedBall 0 1) (B (D.slotPair a)) := by
  refine ⟨⟨Set.disjoint_left.2 fun p hp hq => ?_, fun b r t => ⟨?_, ?_⟩⟩, fun b p => ?_,
    fun hS => ?_⟩
  · simp [hopfStub] at hp hq
    linarith [hp.1, hq.1]
  · cases b <;> simp [hopfStub, hopfCircle]
  · cases b <;>
      simp [halfTurn, hopfCircle, Real.sin_pi_sub, Real.cos_pi_sub, ← sub_eq_add_neg]
  · cases b <;> simp [halfTurn, hopfStub, and_comm]
  · obtain ⟨c, B, hcB, h⟩ := exists_disc_of_isGraphRealisation hS
    refine ⟨c, B, hcB, fun a => ?_⟩
    obtain ⟨δ, h1, h2, h3, h4, -⟩ := h a
    exact ⟨δ, h1, h2, h3, h4⟩

/-- The circles are smooth. -/
theorem contDiff_hopfCircle (b : Bool) (r : ℝ) : ContDiff ℝ ∞ (hopfCircle b r) := by
  rw [contDiff_euclidean]
  intro i
  cases b <;> fin_cases i <;> simp [hopfCircle] <;> fun_prop

/-- The circles have period `2π`. -/
theorem periodic_hopfCircle (b : Bool) (r : ℝ) :
    Function.Periodic (hopfCircle b r) (2 * Real.pi) := fun t => by
  simp [hopfCircle]

/-- The circles of radius at most `11 / 10` lie in the ball of radius `5`. -/
theorem hopfCircle_mem_ball (b : Bool) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 11 / 10) (t : ℝ) :
    hopfCircle b r t ∈ Metric.ball 0 5 := by
  rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num), Fin.sum_univ_three]
  have hr : r ^ 2 * Real.sin t ^ 2 + r ^ 2 * Real.cos t ^ 2 = r ^ 2 := by
    rw [← mul_add, Real.sin_sq_add_cos_sq, mul_one]
  cases b <;>
  · simp [hopfCircle, mul_pow, sq_abs]
    nlinarith [mul_le_mul h1 h1 h0 (by norm_num), mul_le_mul_of_nonneg_left (Real.cos_le_one t) h0]

/-- The four circles are disjoint where the linking integrals ask for it. -/
theorem hopfCircle_ne (b : Bool) (s t : ℝ) :
    hopfCircle false 1 s ≠ hopfCircle true 1 t ∧
      hopfCircle b 1 s ≠ hopfCircle b (11 / 10) t := by
  constructor
  · intro h
    have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    have hy := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
    have hz := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    simp [hopfCircle] at hx hy hz
    have hs := Real.sin_sq_add_cos_sq s
    have ht := Real.sin_sq_add_cos_sq t
    rw [hy] at hs
    rw [hz] at ht
    have e : Real.cos s * Real.cos t = 1 / 2 := by rw [hx] at hs ⊢; nlinarith
    nlinarith [congrArg (fun x => x ^ 2) e]
  · intro h
    have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    have hy := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
    have hz := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    have hs := Real.sin_sq_add_cos_sq s
    have ht := Real.sin_sq_add_cos_sq t
    cases b <;> simp [hopfCircle] at hx hy hz
    · rw [hx, hy] at hs
      nlinarith
    · rw [hx, hz] at hs
      nlinarith

/-- Property.  The two standard circles have Gauss linking integral `4π`, linking number `+1`, and
each has linking integral `0` with its parallel.  So in a realisation in `ℝ³` the oriented cores of
the two leaves of every edge are smooth closed curves with linking integral `4π`, the parallel of
every leaf has linking integral `0` with its core, and so have the cores of leaves of two edges. -/
theorem linkingIntegral_of_isGraphRealisation :
    (Knot.linkingIntegral (hopfCircle false 1) (hopfCircle true 1) = 4 * Real.pi ∧
      ∀ b, Knot.linkingIntegral (hopfCircle b 1) (hopfCircle b (11 / 10)) = 0) ∧
    ∀ {m : ℕ} {D : Jacobi.Diagram (Fin m) Empty}
      {S : Fin m → GraphClasper (Manifold.Orientation.euclidean 3)
        (∅ : Set (EuclideanSpace ℝ (Fin 3)))}, IsGraphRealisation D S →
      ∃ c B, AreLeafCurves S c B ∧
        ∀ a, ContDiff ℝ 2 (c a 1) ∧ Function.Periodic (c a 1) (2 * Real.pi) ∧
          Knot.linkingIntegral (c a 1) (c (D.slotPair a) 1) = 4 * Real.pi ∧
          Knot.linkingIntegral (c a 1) (c a (3 / 2)) = 0 ∧
          ∀ b, b ≠ a → b ≠ D.slotPair a → Knot.linkingIntegral (c a 1) (c b 1) = 0 := by
  have hpair : Knot.linkingIntegral (hopfCircle false 1) (hopfCircle true 1) = 4 * Real.pi := by
    have h0 : hopfCircle false 1 = fun t => WithLp.toLp 2 ![Real.cos t, Real.sin t, 0] := by
      funext t
      simp [hopfCircle]
    have h1 : hopfCircle true 1 = fun t => WithLp.toLp 2 ![1 + Real.cos t, 0, -Real.sin t] := by
      funext t
      simp [hopfCircle]
    rw [h0, h1]
    exact Knot.linkingIntegral_positiveHopfPair
  have hpar : ∀ b, Knot.linkingIntegral (hopfCircle b 1) (hopfCircle b (11 / 10)) = 0 := by
    rintro (_ | _)
    · exact Knot.linkingIntegral_eq_zero_of_flat (fun _ => by simp [hopfCircle])
        fun _ => by simp [hopfCircle]
    · exact Knot.linkingIntegral_eq_zero_of_apply_one_eq_zero (fun _ => by simp [hopfCircle])
        fun _ => by simp [hopfCircle]
  refine ⟨⟨hpair, hpar⟩, ?_⟩
  rintro m D S ⟨-, -, ends, χ, leafAt, φ, hA, hb, hl, -, h⟩
  set c : Fin m × Fin 3 → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun a r t =>
    χ a.1 (Sum.inl (leafAt a.1 a.2)) (0, (r : ℂ) * Complex.exp (t * Complex.I)) with hc
  have c1 : ∀ a, c a 1 = leafCore (χ a.1) (leafAt a.1 a.2) := fun a => funext fun t => by
    simp [hc, leafCore]
  refine ⟨c, fun a => (S a.1).edge (ends a.1 (Sum.inl (leafAt a.1 a.2))).1,
    fun v => ⟨ends v, χ v, leafAt v, hA v, hb v, fun i => ⟨hl v i, rfl, rfl⟩⟩, fun a => ?_⟩
  obtain ⟨t, ht, hat⟩ : ∃ t, t ∈ D.tailSlots ∧ (a = t ∨ a = D.slotPair t) := by
    rcases Jacobi.Diagram.mem_tailSlots_or_slotPair_mem D a with ha | ha
    · exact ⟨a, ha, Or.inl rfl⟩
    · exact ⟨_, ha, Or.inr (Jacobi.Diagram.slotPair_slotPair_apply D a).symm⟩
  obtain ⟨hloc, hinj, hor, -, hball, -, -, he⟩ := h t ht
  set A : Bool → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun b r s => φ t (hopfCircle b r s)
  have e0 : c t 1 = A false 1 := funext fun s => by
    simpa [hc, A] using (he s).1
  have e0' : c t (3 / 2) = A false (11 / 10) := funext fun s => by
    simpa [hc, A] using (he s).2.1
  have e1 : c (D.slotPair t) 1 = A true 1 := funext fun s => by
    simpa [hc, A] using (he s).2.2.1
  have e1' : c (D.slotPair t) (3 / 2) = A true (11 / 10) := funext fun s => by
    simpa [hc, A] using (he s).2.2.2
  have hφ : ContDiff ℝ ∞ (φ t) := contMDiff_iff_contDiff.1 hloc.contMDiff
  have hs : ∀ b r, ContDiff ℝ 2 (A b r) := fun b r =>
    (hφ.comp (contDiff_hopfCircle b r)).of_le ENat.LEInfty.out
  have hp : ∀ b r, Function.Periodic (A b r) (2 * Real.pi) := fun b r s =>
    congrArg (φ t) (periodic_hopfCircle b r s)
  have key : ∀ b b' r r', (∀ x y, hopfCircle b r x ≠ hopfCircle b' r' y) → 0 ≤ r → r ≤ 11 / 10 →
      0 ≤ r' → r' ≤ 11 / 10 → Knot.linkingIntegral (A b r) (A b' r') =
        Knot.linkingIntegral (hopfCircle b r) (hopfCircle b' r') :=
    fun b b' r r' hne h0 h1 h0' h1' => Knot.linkingIntegral_comp_of_preserves hloc hinj hor
      ((contDiff_hopfCircle b r).of_le ENat.LEInfty.out)
      ((contDiff_hopfCircle b' r').of_le ENat.LEInfty.out) (periodic_hopfCircle b r)
      (periodic_hopfCircle b' r') hne (hopfCircle_mem_ball b h0 h1) (hopfCircle_mem_ball b' h0' h1')
  -- the other leaves do not meet the ball, in which the curve shrinks to a point
  have hoff : ∀ b, b ≠ t → b ≠ D.slotPair t → ∀ i,
      Knot.linkingIntegral (A i 1) (c b 1) = 0 := fun b hbt hbt' i => by
    have hout : ∀ s, c b 1 s ∉ Set.range (φ t) := fun s hr => by
      rw [c1] at hr
      have hc := leafCore_mem (hA b.1) (leafAt b.1 b.2) s
      obtain ⟨a', ha', hm⟩ := Set.mem_iUnion₂.1 (hball b.1
        ⟨Or.inl (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨_, hc⟩))), hr⟩)
      obtain ⟨hv, hm⟩ := Set.mem_iUnion.1 hm
      obtain ⟨v, j⟩ := a'
      obtain rfl : v = b.1 := hv
      rcases hm with hm | hm
      · refine leafCore_notMem_leaf (hA b.1) (fun e => ?_) s hm
        have : (b.1, j) = b := Prod.ext rfl ((hb b.1).1 e)
        rcases this ▸ ha' with h | h
        · exact hbt h
        · exact hbt' h
      · exact leafCore_notMem_edge (hA b.1) _ _ s hm
    have hcb : ContDiff ℝ ∞ (c b 1) := by
      rw [c1]
      exact contDiff_leafCore (hA b.1) _
    have hpb : Function.Periodic (c b 1) (2 * Real.pi) := by
      rw [c1]
      exact periodic_leafCore _ _
    have := Knot.linkingIntegral_eq_of_contDiff_family
      (g₁ := fun u s => φ t (u • hopfCircle i 1 s)) (g₂ := fun _ => c b 1)
      ((hφ.comp (contDiff_fst.smul ((contDiff_hopfCircle i 1).comp contDiff_snd))).of_le
        ENat.LEInfty.out) ((hcb.comp contDiff_snd).of_le ENat.LEInfty.out)
      (fun u s => by simp only [periodic_hopfCircle i 1 s]) (fun _ => hpb)
      (fun u s s' e => hout s' ⟨_, e⟩) 1 0
    simp only [one_smul, zero_smul] at this
    rw [show A i 1 = fun s => φ t (hopfCircle i 1 s) from rfl, this, Knot.linkingIntegral_symm
      contDiff_const (hcb.of_le (by simp)) fun s s' e => hout s' ⟨0, e⟩,
      Knot.linkingIntegral_const_right]
  have hpair' := (key false true 1 1 (fun x y => (hopfCircle_ne false x y).1)
    zero_le_one (by norm_num) zero_le_one (by norm_num)).trans hpair
  rcases hat with rfl | rfl
  · rw [e0, e0', e1]
    exact ⟨hs _ _, hp _ _, hpair', (key false false 1 (11 / 10)
      (fun x y => (hopfCircle_ne false x y).2) zero_le_one (by norm_num) (by norm_num)
      le_rfl).trans (hpar _), fun b hb hb' => hoff b hb hb' false⟩
  · rw [Jacobi.Diagram.slotPair_slotPair_apply, e0, e1, e1']
    refine ⟨hs _ _, hp _ _, ?_, (key true true 1 (11 / 10)
      (fun x y => (hopfCircle_ne true x y).2) zero_le_one (by norm_num) (by norm_num)
      le_rfl).trans (hpar _), fun b hb hb' => hoff b hb' hb true⟩
    rw [Knot.linkingIntegral_symm ((hs _ _).of_le one_le_two) ((hs _ _).of_le one_le_two)
      fun x y hxy => (hopfCircle_ne false y x).1 (hinj hxy).symm]
    exact hpair'

/-- The theta graph whose edges join the slot `i` of the first vertex to the slot `σ i` of the
second one. -/
def permutedTheta (σ : Equiv.Perm (Fin 3)) : Jacobi.Diagram (Fin 2) Empty where
  pair := (show Function.Involutive (Sum.map (fun x : Fin 2 × Fin 3 =>
      if x.1 = 0 then (1, σ x.2) else (0, σ.symm x.2)) id :
      Jacobi.HalfEdge (Fin 2) Empty → Jacobi.HalfEdge (Fin 2) Empty) by
    intro x; revert σ x; decide).toPerm
  pair_pair := by revert σ; decide
  pair_ne := by revert σ; decide

theorem permutedTheta_one : permutedTheta 1 = twistedTheta :=
  Jacobi.Diagram.ext (by decide)

/-- The cyclic order at a vertex matters, and nothing else of the numbering of the slots: Y-graphs
that realise the theta graph realise it with the half-edges at one vertex permuted if and only if
the permutation is even. -/
theorem isGraphRealisation_permutedTheta_iff
    {S : Fin 2 → GraphClasper (Manifold.Orientation.euclidean 3)
      (∅ : Set (EuclideanSpace ℝ (Fin 3)))} (hS : IsGraphRealisation (permutedTheta 1) S)
    (σ : Equiv.Perm (Fin 3)) :
    IsGraphRealisation (permutedTheta σ) S ↔ Equiv.Perm.sign σ = 1 := by
  rw [permutedTheta_one] at hS
  have hpair : ∀ i, (permutedTheta σ).slotPair (0, i) = (1, σ i) := fun i => rfl
  constructor
  · intro hS'
    obtain ⟨c, B, hs, h⟩ := linkingIntegral_of_isGraphRealisation.2 hS
    obtain ⟨c', B', hs', h'⟩ := linkingIntegral_of_isGraphRealisation.2 hS'
    choose ends χ leafAt hA hb hl using hs
    choose ends' χ' leafAt' hA' hb' hl' using hs'
    choose b r hr hlk using fun v => exists_slot_order (G := S v)
      (by rw [(hS.1 v).1]; exact one_pos) (hA v) (hA' v) (hb' v) (fun i => (hl v i).1)
      fun i => (hl' v i).1
    have c1 : ∀ v i, c (v, i) 1 = leafCore (χ v) (leafAt v i) := fun v i => funext fun t => by
      simp [(hl v i).2.2, leafCore]
    have c1' : ∀ v i, c' (v, i) 1 = leafCore (χ' v) (leafAt' v i) := fun v i => funext fun t => by
      simp [(hl' v i).2.2, leafCore]
    -- the slot of the second atlas at which the leaf at the slot `j` of the first one is
    set τ : Fin 2 → Fin 3 → Fin 3 := fun v j => if b v then -(r v + j) else r v + j with hτ
    have hoff : ∀ (v w : Fin 2), v ≠ w → ∀ l l' t, leafCore (χ' v) l t ∉ (S w).leaf l' ∧
        leafCore (χ v) l t ∉ (S w).leaf l' := fun v w hvw l l' t => by
      have hsub : ∀ u l, (S u).leaf l ⊆ (S u).carrier := fun u l x hx =>
        Or.inl (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨l, hx⟩)))
      exact ⟨fun hm => Set.disjoint_left.1 (hS.2.1 hvw) (hsub v l (leafCore_mem (hA' v) l t))
        (hsub w l' hm), fun hm => Set.disjoint_left.1 (hS.2.1 hvw)
        (hsub v l (leafCore_mem (hA v) l t)) (hsub w l' hm)⟩
    have key : ∀ j k, τ 1 k = σ (τ 0 j) → j = k ∧ b 0 = b 1 := fun j k hjk => by
      have h1 := (h' (0, τ 0 j)).2.2.1
      have hc' : ContDiff ℝ 1 (leafCore (χ' 0) (leafAt 0 j)) :=
        (contDiff_leafCore (hA' 0) _).of_le (by simp)
      have hc : ContDiff ℝ 1 (leafCore (χ 1) (leafAt 1 k)) :=
        (contDiff_leafCore (hA 1) _).of_le (by simp)
      have hc0 : ContDiff ℝ 1 (leafCore (χ 0) (leafAt 0 j)) :=
        (contDiff_leafCore (hA 0) _).of_le (by simp)
      rw [hpair, ← hjk, c1', c1'] at h1
      simp only [hτ, hr] at h1
      rw [hlk 1 _ _ hc' (periodic_leafCore _ _) fun u => (hoff 0 1 (by decide) _ _ u).1,
        Knot.linkingIntegral_symm hc' hc fun s t e => (hoff 0 1 (by decide) _ _ s).1
          (e ▸ leafCore_mem (hA 1) _ t),
        hlk 0 _ _ hc (periodic_leafCore _ _) fun u => (hoff 1 0 (by decide) _ _ u).2,
        Knot.linkingIntegral_symm hc hc0 fun s t e => (hoff 1 0 (by decide) _ _ s).2
          (e ▸ leafCore_mem (hA 0) _ t)] at h1
      have hpi := Real.pi_pos
      by_cases hjk' : j = k
      · subst hjk'
        refine ⟨rfl, ?_⟩
        have h2 := (h (0, j)).2.2.1
        rw [c1, c1] at h2
        erw [h2] at h1
        revert h1
        cases b 0 <;> cases b 1 <;> simp <;> linarith
      · exfalso
        have h2 := (h (0, j)).2.2.2.2 (1, k) (by simp) fun e => hjk' (congrArg Prod.snd e).symm
        rw [c1, c1] at h2
        rw [h2] at h1
        simp at h1
    have hτσ : ∀ j, τ 1 j = σ (τ 0 j) ∧ b 0 = b 1 := fun j => by
      obtain ⟨k, hk⟩ : ∃ k, τ 1 k = σ (τ 0 j) := by
        have : ∀ (b : Bool) (r x : Fin 3), ∃ k, (if b then -(r + k) else r + k) = x := by decide
        exact this _ _ _
      obtain ⟨rfl, hb⟩ := key j k hk
      exact ⟨hk, hb⟩
    have hsign : ∀ (σ : Equiv.Perm (Fin 3)) (c : Fin 3), (∀ x, σ x = x + c) →
        Equiv.Perm.sign σ = 1 := by decide
    refine hsign σ (if b 0 then r 0 - r 1 else r 1 - r 0) fun x => ?_
    obtain ⟨j, rfl⟩ : ∃ j, τ 0 j = x := by
      have : ∀ (b : Bool) (r x : Fin 3), ∃ k, (if b then -(r + k) else r + k) = x := by decide
      exact this _ _ _
    rw [← (hτσ j).1]
    simp only [hτ, ← (hτσ j).2]
    cases b 0 <;> simp <;> abel
  · intro hσ
    obtain ⟨c, hc⟩ : ∃ c, ∀ x, σ x = x + c := by revert σ; decide
    obtain ⟨hY, hd, ends, χ, leafAt, φ, hA, hb, hl, hdis, h⟩ := hS
    have htail : ∀ (σ : Equiv.Perm (Fin 3)) (a : Fin 2 × Fin 3),
        a ∈ (permutedTheta σ).tailSlots ↔ a.1 = 0 := by decide
    -- the chart of the second node is rotated
    set r : Fin 2 → Fin 3 := ![0, -c] with hr
    refine ⟨hY, hd, fun v => (rotatePlace fun _ => r v).trans (ends v),
      fun v k => χ v k ∘ slotRot (rotateAt (fun _ => r v) k), fun v i => leafAt v (r v + i), φ,
      fun v => (hA v).rotate fun _ => r v,
      fun v => (hb v).comp (Equiv.addLeft (r v)).bijective, fun v i n => hl v (r v + i) n,
      fun a ha a' ha' hne => hdis (mem_tailSlots_twistedTheta.2 ((htail σ a).1 ha))
        (mem_tailSlots_twistedTheta.2 ((htail σ a').1 ha')) hne, ?_⟩
    rintro ⟨v, i⟩ ha
    obtain rfl : v = 0 := (htail σ _).1 ha
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h (0, i) (mem_tailSlots_twistedTheta.2 rfl)
    have hp : twistedTheta.slotPair (0, i) = (1, i) := rfl
    rw [hpair, hc]
    rw [hp] at h4 h5 h7 h8
    have e0 : leafAt 0 (r 0 + i) = leafAt 0 i := by simp [hr]
    have e1 : leafAt 1 (r 1 + (i + c)) = leafAt 1 i := by simp [hr]
    refine ⟨h1, h2, h3, ?_, fun w x hx => ?_, ?_, ?_, fun t => ?_⟩
    · rintro a (rfl | rfl)
      · exact (congrArg (S 0).leaf e0).le.trans (h4 (0, i) (Or.inl rfl))
      · exact (congrArg (S 1).leaf e1).le.trans (h4 (1, i) (Or.inr rfl))
    · obtain ⟨a, ha, hm⟩ := Set.mem_iUnion₂.1 (h5 w hx)
      obtain ⟨hw, hm⟩ := Set.mem_iUnion.1 hm
      rcases ha with rfl | rfl
      · refine Set.mem_iUnion₂.2 ⟨(0, i), Or.inl rfl, Set.mem_iUnion.2 ⟨hw, ?_⟩⟩
        change x ∈ (S 0).leaf (leafAt 0 (r 0 + i)) ∪
          (S 0).edge (ends 0 (Sum.inl (leafAt 0 (r 0 + i)))).1
        rwa [e0]
      · refine Set.mem_iUnion₂.2 ⟨(1, i + c), Or.inr rfl, Set.mem_iUnion.2 ⟨hw, ?_⟩⟩
        change x ∈ (S 1).leaf (leafAt 1 (r 1 + (i + c))) ∪
          (S 1).edge (ends 1 (Sum.inl (leafAt 1 (r 1 + (i + c))))).1
        rwa [e1]
    · change (S 0).edge (ends 0 (Sum.inl (leafAt 0 (r 0 + i)))).1 ∩ _ ⊆ _
      rwa [e0]
    · change (S 1).edge (ends 1 (Sum.inl (leafAt 1 (r 1 + (i + c))))).1 ∩ _ ⊆ _
      rwa [e1]
    · simpa only [Function.comp_apply, rotateAt, Sum.elim_inl, slotRot_zero, e0, e1] using h8 t

/-- The shear of `ℝ³` that moves the points of the first axis up by `c`, and the points at distance
at least `1` from it not at all. -/
def push (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0 + c * Real.smoothTransition (1 - x 1 ^ 2 - x 2 ^ 2), x 1, x 2]

/-- The shear is an orientation-preserving embedding. -/
theorem isEmbedding_push (c : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (push c) ∧
    Function.Injective (push c) ∧
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) (push c) := by
  let f : ℂ → ℝ := fun ζ => c * Real.smoothTransition (1 - ζ.re ^ 2 - ζ.im ^ 2)
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (Complex.reCLM.contDiff.pow 2)).sub (Complex.imCLM.contDiff.pow 2)))
  exact ⟨contMDiff_shift hf, injective_shift f, preserves_shift hf⟩

/-- The two Y-claspers of the theta graph, the second of which is pushed up by `c` in its middle. -/
def pushedTheta (c : ℝ) (v : Fin 2) :
    GraphClasper (Manifold.Orientation.euclidean 3) (∅ : Set (EuclideanSpace ℝ (Fin 3))) :=
  (thetaY v).map (Manifold.Orientation.euclidean 3) ∅ (push (if v = 0 then 0 else c))
    (isEmbedding_push _).1 (isEmbedding_push _).2.1 (isEmbedding_push _).2.2
    (fun _ => ModelWithCorners.interior_eq_univ.ge trivial) (fun _ => Iff.rfl)

/-- The Y-graphs of a realisation are disjoint: the middle of the second Y-clasper lies `4` below
the first one, and it can be pushed up by less than `4`, and not by more, although nothing moves
near the leaves. -/
theorem isGraphRealisation_pushedTheta_iff (c : ℝ) :
    IsGraphRealisation (permutedTheta 1) (pushedTheta c) ↔ c < 4 := by
  have hfar : ∀ c x, 1 ≤ x 1 ^ 2 + x 2 ^ 2 → push c x = x := fun c x hx => by
    ext i
    fin_cases i <;> simp [push, Real.smoothTransition.zero_of_nonpos
      (show 1 - x 1 ^ 2 - x 2 ^ 2 ≤ 0 by linarith)]
  have h0 : ∀ x, push 0 x = x := fun x => by
    ext i
    fin_cases i <;> simp [push]
  rw [permutedTheta_one]
  refine (isGraphRealisation_map_thetaY_iff (fun _ => (isEmbedding_push _).1)
    (fun _ => (isEmbedding_push _).2.1) (fun _ => (isEmbedding_push _).2.2)
    fun v => hfar _).trans ?_
  simp only [if_true, one_ne_zero, if_false, funext h0, Set.image_id']
  constructor
  · intro hd
    by_contra! hc
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc' (zero_le_one' ℝ)
      (f := fun r => c * Real.smoothTransition (1 - r ^ 2)) (by fun_prop) (show (4 : ℝ) ∈ _ by
        simpa using hc)
    have hr1 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
    have hY : ∀ v : Fin 2, WithLp.toLp 2 ![if v = 0 then 0 else -4, r, 0] ∈ (thetaY v).carrier :=
      fun v => (mem_carrier_thetaY_iff (by simpa using hr1)).2 (by simp)
    refine Set.disjoint_left.1 hd (hY 0) ⟨_, hY 1, ?_⟩
    ext i
    fin_cases i <;> simp [push]
    linarith
  · intro hc
    refine Set.disjoint_left.2 ?_
    rintro x hx ⟨y, hy, hxy⟩
    obtain rfl : push c y = x := hxy
    rcases le_total 1 (y 1 ^ 2 + y 2 ^ 2) with h | h
    · rw [hfar c y h] at hx
      exact Set.disjoint_left.1 ThetaRealisation.disjoint_thetaY hx hy
    · have h1 := (mem_carrier_thetaY_iff (v := 0) (x := push c y) h).1 hx
      have h2 := (mem_carrier_thetaY_iff (v := 1) h).1 hy
      simp [push] at h1 h2
      have hs := Real.smoothTransition.le_one (1 - y 1 ^ 2 - y 2 ^ 2)
      rcases hs.eq_or_lt with hs | hs
      · rw [hs] at h1
        linarith
      · nlinarith [Real.smoothTransition.nonneg (1 - y 1 ^ 2 - y 2 ^ 2)]

/-- Property. An orientation-preserving embedding carries the realisations of a graph along. -/
theorem isGraphRealisation_map {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) M'} {m : ℕ}
    {D : Jacobi.Diagram (Fin m) Empty} {S : Fin m → GraphClasper o (∅ : Set M)}
    (hS : IsGraphRealisation D S) {j : M → M'} (hj : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j)
    (hinj : Function.Injective j) (hor : o.Preserves o' j) :
    IsGraphRealisation D fun v => (S v).map o' (∅ : Set M') j hj.contMDiff hinj hor
      (fun _ => ModelWithCorners.interior_eq_univ.ge trivial) (fun _ => Iff.rfl) := by
  have hint : ∀ x, j x ∈ (𝓡 3).interior M' := fun _ => ModelWithCorners.interior_eq_univ.ge trivial
  have hc : ∀ v, ((S v).map o' (∅ : Set M') j hj.contMDiff hinj hor hint
      (fun _ => Iff.rfl)).carrier = j '' (S v).carrier := fun v =>
    GraphClasper.carrier_map (S v) hj.contMDiff hinj hor hint fun _ => Iff.rfl
  obtain ⟨hY, hd, ends, χ, leafAt, φ, hA, hb, hl, hdis, h⟩ := hS
  refine ⟨fun v => ⟨(hY v).1, (hY v).2.1, (hY v).2.2.1, ?_⟩, fun v w hvw => ?_, ends,
    fun v c => j ∘ χ v c, leafAt, fun a => j ∘ φ a, fun v => ?_, hb, hl, fun a ha b hb hab => ?_,
    fun a ha => ?_⟩
  · exact (hc v).symm ▸ (hY v).2.2.2.image _ hj.contMDiff.continuous.continuousOn
  · have := (Set.disjoint_image_iff hinj).2 (hd hvw)
    rwa [← hc v, ← hc w] at this
  · exact (hA v).map hj.contMDiff hinj hor hint fun _ => Iff.rfl
  · show Disjoint (Set.range (j ∘ φ a)) (Set.range (j ∘ φ b))
    rw [Set.range_comp, Set.range_comp]
    exact (Set.disjoint_image_iff hinj).2 (hdis ha hb hab)
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h a ha
    refine ⟨fun x => IsLocalDiffeomorphAt.comp (g := j) (𝓡 3) M' (h1 x) (hj (φ a x)), hinj.comp h2,
      fun x => (hor _).comp (h3 x) (hj.contMDiff.mdifferentiableAt (by simp))
        (h1.contMDiff.mdifferentiableAt (by simp)), fun b hb => ?_, fun w => ?_, ?_, ?_,
      fun t => ⟨congrArg j (h8 t).1, congrArg j (h8 t).2.1, congrArg j (h8 t).2.2.1,
        congrArg j (h8 t).2.2.2⟩⟩
    · rw [Set.range_comp]
      exact Set.image_mono (h4 b hb)
    · change (GraphClasper.carrier _) ∩ Set.range (j ∘ φ a) ⊆ _
      rw [hc w, Set.range_comp, ← Set.image_inter hinj]
      refine (Set.image_mono (h5 w)).trans ?_
      simp only [Set.image_iUnion, Set.image_union]
      exact le_rfl
    · change j '' _ ∩ Set.range (j ∘ φ a) ⊆ j ∘ φ a '' _
      rw [Set.range_comp, ← Set.image_inter hinj, Set.image_comp]
      exact Set.image_mono h6
    · change j '' _ ∩ Set.range (j ∘ φ a) ⊆ j ∘ φ a '' _
      rw [Set.range_comp, ← Set.image_inter hinj, Set.image_comp]
      exact Set.image_mono h7

/-- Example. The theta graph is realised by two Y-claspers in the 3-sphere. -/
theorem exists_isGraphRealisation_sphere :
    ∃ S : Fin 2 → GraphClasper (Manifold.sphereOrientation 3)
        (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      IsGraphRealisation (permutedTheta 1) S := by
  rw [permutedTheta_one]
  exact ⟨_, isGraphRealisation_map isGraphRealisation_thetaY
    (fun x => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (I := 𝓡 3) (J := 𝓡 3) (n := ∞)
      (by simp) BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun y => Knot.contMDiff_stereoInv y)
      (Knot.mfderiv_stereoInv_bijective x)) Knot.stereoInv_injective Knot.preserves_stereoInv⟩

/-- Three slots at a vertex cannot all be joined among themselves. -/
theorem exists_slotPair_fst_ne {m : ℕ} (D : Jacobi.Diagram (Fin m) Empty) (v : Fin m) :
    ∃ i, (D.slotPair (v, i)).1 ≠ v := by
  by_contra! hall
  have key : ∀ f : Fin 3 → Fin 3, (∀ i, f (f i) = i) → ∃ i, f i = i := by decide
  obtain ⟨i, hi⟩ := key (fun i => (D.slotPair (v, i)).2) fun i => by
    have e : (v, (D.slotPair (v, i)).2) = D.slotPair (v, i) := Prod.ext (hall i).symm rfl
    show (D.slotPair (v, (D.slotPair (v, i)).2)).2 = i
    rw [e, Jacobi.Diagram.slotPair_slotPair_apply]
  have e : D.slotPair (v, i) = (v, i) := Prod.ext (hall i) hi
  refine D.pair_ne (Sum.inl (v, i)) ?_
  have e' := congrArg (Equiv.sumEmpty (Fin m × Fin 3) Empty).symm e
  simpa [Jacobi.Diagram.slotPair] using e'

/-- Non-example. Disjoint Y-graphs in parallel planes realise no graph: some edge joins two
vertices, and the cores of leaves in two planes have linking integral `0`, not `4π`. -/
theorem not_isGraphRealisation_separatedY {m : ℕ}
    (D : Jacobi.Diagram (Fin (m + 1)) Empty) :
    ¬ IsGraphRealisation D separatedY := by
  intro hS
  obtain ⟨c, B, hc, h⟩ := linkingIntegral_of_isGraphRealisation.2 hS
  obtain ⟨i, hi⟩ := exists_slotPair_fst_ne D 0
  have hx : ∀ a t, c a 1 t 0 = ((a.1 : ℕ) : ℝ) := by
    rintro ⟨v, j⟩ t
    obtain ⟨ends, χ, leafAt, hA, -, hl⟩ := hc v
    have e : c (v, j) 1 = leafCore χ (leafAt j) := funext fun t => by simp [(hl j).2.2, leafCore]
    rw [e]
    exact apply_zero_of_mem_separatedY
      (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨leafAt j, leafCore_mem hA _ t⟩))))
  have hlt : ((0 : ℕ) : ℝ) < ((D.slotPair (0, i)).1 : ℕ) :=
    Nat.cast_lt.2 (Nat.pos_of_ne_zero fun e => hi (Fin.ext e))
  obtain ⟨sc, pc, e, -⟩ := h (0, i)
  obtain ⟨sd, pd, -, -⟩ := h (D.slotPair (0, i))
  rw [Knot.linkingIntegral_eq_zero_of_apply_zero_lt sc sd pc pd
    (a := (((D.slotPair (0, i)).1 : ℕ) : ℝ) / 2)
    (fun s => by rw [hx]; simpa using hlt)
    (fun s => by rw [hx]; simp only [Nat.cast_zero] at hlt; linarith)] at e
  linarith [Real.pi_pos]

/-- Example.  Some Y-graphs realise the theta graph with its edges permuted by `σ` exactly for the
even permutations `σ`: the bands tie the cyclic orders at the vertices to those of the leaves. -/
theorem exists_isGraphRealisation_iff_sign :
    ∃ S : Fin 2 → GraphClasper (Manifold.Orientation.euclidean 3)
        (∅ : Set (EuclideanSpace ℝ (Fin 3))),
      ∀ σ, IsGraphRealisation (permutedTheta σ) S ↔ Equiv.Perm.sign σ = 1 :=
  ⟨thetaY, isGraphRealisation_permutedTheta_iff (permutedTheta_one ▸ isGraphRealisation_thetaY)⟩

/-- Property.  Each surface of a realisation is connected and has one node, three leaves and three
bands. -/
theorem pieces_of_isGraphRealisation {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {m : ℕ} {D : Jacobi.Diagram (Fin m) Empty}
    {S : Fin m → GraphClasper o (∅ : Set M)} (hS : IsGraphRealisation D S) (v : Fin m) :
    IsConnected (S v).carrier ∧ (S v).numNodes = 1 ∧ (S v).numLeaves = 3 ∧
      (S v).numDiskLeaves = 0 ∧ (S v).numEdges = 3 := by
  obtain ⟨hY, -, ends, -⟩ := hS
  obtain ⟨h1, h2, h3, h4⟩ := hY v
  have h := Fintype.card_congr (ends v)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, h1, h2,
    h3] at h
  exact ⟨h4, h1, h2, h3, by omega⟩

/-- Property.  The leaves of a realisation lie two by two in disjoint open balls, one for each edge
of the graph. -/
theorem exists_balls_of_isGraphRealisation {m : ℕ} {D : Jacobi.Diagram (Fin m) Empty}
    {S : Fin m → GraphClasper (Manifold.Orientation.euclidean 3)
      (∅ : Set (EuclideanSpace ℝ (Fin 3)))} (hS : IsGraphRealisation D S) :
    ∃ U : Fin m × Fin 3 → Set (EuclideanSpace ℝ (Fin 3)),
      (D.tailSlots : Set (Fin m × Fin 3)).PairwiseDisjoint U ∧
      (∀ h ∈ D.tailSlots, IsOpen (U h) ∧ Nonempty (U h ≃ₜ EuclideanSpace ℝ (Fin 3)) ∧
        {a : Σ v, Fin (S v).numLeaves | (S a.1).leaf a.2 ⊆ U h}.ncard = 2) ∧
      ∀ v l, ∃ h ∈ D.tailSlots, (S v).leaf l ⊆ U h := by
  obtain ⟨-, -, ends, χ, leafAt, φ, hA, hb, -, hdis, h⟩ := hS
  refine ⟨fun a => Set.range (φ a), hdis, fun a ha => ?_, fun v l => ?_⟩
  · obtain ⟨h1, h2, -, h4, h5, -⟩ := h a ha
    have hφ := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap h1.contMDiff.continuous h2
      h1.isOpenMap
    refine ⟨hφ.isOpen_range, ⟨hφ.isEmbedding.toHomeomorph.symm⟩, ?_⟩
    have e : {b : Σ v, Fin (S v).numLeaves | (S b.1).leaf b.2 ⊆ Set.range (φ a)} =
        (fun b : Fin m × Fin 3 => ⟨b.1, leafAt b.1 b.2⟩) '' {a, D.slotPair a} := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro ⟨v, l⟩ hl
        have hc := leafCore_mem (hA v) l 0
        obtain ⟨⟨w, j⟩, hb', hm⟩ := Set.mem_iUnion₂.1
          (h5 v ⟨Or.inl (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨l, hc⟩))), hl hc⟩)
        obtain ⟨rfl, hm⟩ := Set.mem_iUnion.1 hm
        refine ⟨(w, j), hb', ?_⟩
        rcases hm with hm | hm
        · by_contra hne
          exact leafCore_notMem_leaf (hA w) (fun e => hne (by rw [← e])) 0 hm
        · exact absurd hm (leafCore_notMem_edge (hA w) l _ 0)
      · rintro _ ⟨b, hb', rfl⟩
        exact h4 b hb'
    have hinj : Function.Injective fun b : Fin m × Fin 3 =>
        (⟨b.1, leafAt b.1 b.2⟩ : Σ v, Fin (S v).numLeaves) := by
      rintro ⟨v, i⟩ ⟨w, j⟩ hvw
      obtain ⟨rfl, hij⟩ := Sigma.mk.inj_iff.1 hvw
      exact Prod.ext rfl ((hb v).1 (eq_of_heq hij))
    rw [e, hinj.injOn.ncard_image, Set.ncard_pair fun hp => D.pair_ne (Sum.inl a) ?_]
    simpa [Jacobi.Diagram.slotPair] using
      congrArg (Equiv.sumEmpty (Fin m × Fin 3) Empty).symm hp.symm
  · obtain ⟨i, rfl⟩ := (hb v).2 l
    rcases Jacobi.Diagram.mem_tailSlots_or_slotPair_mem D (v, i) with ha | ha
    · exact ⟨_, ha, (h _ ha).2.2.2.1 (v, i) (Or.inl rfl)⟩
    · refine ⟨_, ha, (h _ ha).2.2.2.1 (v, i) (Or.inr ?_)⟩
      exact (Jacobi.Diagram.slotPair_slotPair_apply D _).symm

end GraphRealisationSanity

end Clasper

end
