import Canon.Export.Skein.StateBracket
import Canon.Lemmas.Export.Skein.BracketMap
import Canon.Lemmas.Export.Skein.BracketWitness.FlatSurface
import Canon.Lemmas.Export.Skein.BracketWitness.KleinCircles
import Canon.Lemmas.Export.Skein.BracketWitness.Values
import Canon.Lemmas.Manifold.MoebiusStripCore
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.HalfPlaneBall
import Canon.Lemmas.Skein.ThreadedDiagramFiniteType
import Canon.Lemmas.Surface.SmoothMulticurveExamples

/-!
# Tests of resolutions and of the Kauffman bracket

* Resolutions exist at every state; a diagram without crossings is its own resolution; at a
  single crossing the two resolutions form a Kauffman triple with the diagram.
* A smooth multicurve has no trivial circle; on the half-plane every circle is trivial.
* The figure eight has two circles at the empty state, whose smoothing joins the marked corners,
  one at the other.
* The core of the Möbius band is one-sided, a line of the plane is two-sided; a one-sided circle
  with one half twist has the factor `1`, three half twists give `-A³`.
* Over an oriented surface without boundary every multicurve without trivial circles has a flat
  lift, and the class of the multicurve, with coefficient `1`, is its bracket.
* Over the Klein bottle a multicurve of two one-sided circles is the bracket of the link with one
  positive half twist over each of them.
* In an interval bundle a link has exactly one bracket, whatever diagram, discs and resolutions
  are chosen, and links of equal class in the skein module have the same one.
* The brackets of the empty link, the flat circle, the circle with a left-handed full twist and
  the lifted figure eight are `1`, `δ`, `(-A³)⁻¹ δ` and `-A³ δ`, with `δ = -A² - A⁻²`.
-/

noncomputable section

namespace Export.StateBracketSanity

open scoped Manifold ContDiff Topology
open Set Skein Skein.Fibred Skein.SurfaceDiagram BracketWitness

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

/-- Coordinate discs at crossings are crossing charts. -/
theorem isCrossingDisc_iff {D : SurfaceDiagram B} {x : F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} :
    IsCrossingDisc D x e ↔ IsCrossingChart D x e :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩,
    fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩⟩

/-- **Only the disc of radius `2` matters**: a crossing disc cut down to the preimage of an
open ball of larger radius is still one. -/
theorem isCrossingDisc_cut {D : SurfaceDiagram B} {x : F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (h : IsCrossingDisc D x e) {r : ℝ}
    (hr : 2 < r) :
    IsCrossingDisc D x (e.symm.restrOpen (Metric.ball 0 r) Metric.isOpen_ball).symm := by
  obtain ⟨⟨hf, hs⟩, hx, h0, hb, hc, hm⟩ := h
  refine ⟨⟨hf.mono fun q hq => ?_, hs.mono fun v hv => hv.1⟩, ⟨hx, ?_⟩, h0,
    fun v hv => ⟨hb hv, Metric.closedBall_subset_ball hr hv⟩, fun q hq => hc q hq.1, hm⟩
  · exact hq.1
  · show e x ∈ Metric.ball 0 r
    rw [h0]
    exact Metric.mem_ball_self (by linarith)

/-- **Every state has a resolution.** -/
theorem exists_isStateResolution [T2Space F] (D : SurfaceDiagram B) {S : Set F}
    (hS : S ⊆ D.crossings) : ∃ D', IsStateResolution D S D' := by
  classical
  set t := D.finite_crossings.toFinset with ht
  have htD : (t : Set F) = D.crossings := D.finite_crossings.coe_toFinset
  obtain ⟨e, he, hd⟩ := exists_pairwiseDisjoint_crossingCharts (s := t) htD.le
    (U := fun _ => univ) fun _ _ => Filter.univ_mem
  obtain ⟨D', h, hc⟩ := Export.exists_isResolution (s := t) (D := D) (e := e)
    (P := fun x => if x ∈ S then smoothingB else smoothingA)
    (fun x _ => by split_ifs; exacts [isPicture_smoothingB, isPicture_smoothingA])
    (fun x hx => (he x hx).1) hd
  refine ⟨D', hS, by rw [hc, htD, sdiff_self], e,
    fun x hx => isCrossingDisc_iff.2 (he x (htD.symm.subset hx)).1, htD ▸ hd,
    fun x hx q hq => ⟨fun hxS => ?_, fun hxS => ?_⟩,
    fun q hq => (h.2 q fun x hx => hq x (htD.subset hx)).1⟩
  all_goals simpa [hxS] using (h.1 x (htD.symm.subset hx) q hq).1

/-- A diagram without crossings is its one resolution, at the empty state. -/
theorem isStateResolution_iff_of_no_crossing {D D' : SurfaceDiagram B} (hD : D.crossings = ∅)
    {S : Set F} : IsStateResolution D S D' ↔ S = ∅ ∧ D' = D := by
  constructor
  · rintro ⟨hS, hD', e, -, -, -, hout⟩
    refine ⟨subset_empty_iff.1 (hD ▸ hS), ext' (Set.ext fun q => hout q (by simp [hD]))
      (funext fun q => ?_)⟩
    rw [D'.mark_eq_false_of_notMem (by simp [hD']), D.mark_eq_false_of_notMem (by simp [hD])]
  · rintro ⟨rfl, rfl⟩
    let e₀ : F → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)) := fun x =>
      { toFun := fun _ => 0
        invFun := fun _ => x
        source := ∅
        target := ∅
        map_source' := fun _ h => h.elim
        map_target' := fun _ h => h.elim
        left_inv' := fun _ h => h.elim
        right_inv' := fun _ h => h.elim
        open_source := isOpen_empty
        open_target := isOpen_empty
        continuousOn_toFun := continuousOn_empty _
        continuousOn_invFun := continuousOn_empty _ }
    exact ⟨empty_subset _, hD, e₀, by simp [hD], by simp [hD], by simp [hD],
      fun q _ => Iff.rfl⟩

variable [T2Space F]

/-- **A smooth multicurve has no trivial circle.** -/
theorem trivialCircles_multicurve {X : Set F} (h : Surface.IsSmoothMulticurve X) :
    trivialCircles X = ∅ ∧ nonTrivialPart X = X :=
  ⟨eq_empty_iff_forall_notMem.2 fun _ ⟨⟨_, hx, hC⟩, hb⟩ =>
      (h.connectedComponentIn hx).2 (hC ▸ hb),
    Subset.antisymm (fun _ hx => hx.1) fun _ hx => ⟨hx, (h.connectedComponentIn hx).2⟩⟩

/-- On the half-plane every circle is trivial. -/
theorem nonTrivialPart_halfPlane [T2Space (EuclideanHalfSpace 2)]
    {D : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2))} (hD : D.crossings = ∅) :
    nonTrivialPart D.carrier = ∅ :=
  nonTrivial_empty hD

/-- **The resolutions of the figure eight**: one circle at the state with the crossing, where the
unmarked corners are joined, two at the empty state, where the marked ones are. -/
theorem trivialCircles_eight [T2Space (EuclideanHalfSpace 2)] {w : ℝ}
    (hb : IsBandFamily 𝓘(ℝ, Space) (bands eightCurve eightNormal w))
    {D D' : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2))}
    (hD : IsLinkDiagramOver spaceOrientation proj
      (fun i t => bands eightCurve eightNormal w i (t, 0)) D) :
    (IsStateResolution D {node} D' → (trivialCircles D'.carrier).ncard = 1) ∧
      (IsStateResolution D ∅ D' → (trivialCircles D'.carrier).ncard = 2) := by
  have hs := shadow_of_linkDiagram hD
  have hcr := eight_crossings hb hs
  have hn : node ∈ D.crossings := hcr.symm.subset rfl
  constructor <;> rintro ⟨-, hD', e, he, -, hin, hout⟩
  · exact (eight_resolution hb hs (isCrossingDisc_iff.1 (he _ hn)) (b := false)
      (fun q hq => by simpa using (hin _ hn q hq).1 rfl)
      (fun q hq => hout q fun x hx => by rwa [hcr.subset hx]) hD').trans (by simp)
  · exact (eight_resolution hb hs (isCrossingDisc_iff.1 (he _ hn)) (b := true)
      (fun q hq => by simpa using (hin _ hn q hq).2 (notMem_empty _))
      (fun q hq => hout q fun x hx => by rwa [hcr.subset hx]) hD').trans (if_pos rfl)

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- Without circles the factor of the framing is `(-A³)^⌊h/2⌋`. -/
theorem framingFactor_empty {R : Type*} [CommRing R] (A : Rˣ) (h : ℤ) :
    framingFactor A h (∅ : Set F) = (-(A ^ 3)) ^ (h / 2) := by
  have : oneSidedCircles (∅ : Set F) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun C ⟨⟨x, hx, _⟩, _⟩ => hx.elim
  simp [framingFactor, this]

section Sides

open Manifold.MoebiusStrip

/-- **The core of the Möbius band is one-sided.** -/
theorem not_isTwoSidedCircle_core : ¬ IsTwoSidedCircle (range core) :=
  fun ⟨_, hU, hC, hUc, hn⟩ => hn (isPreconnected_sdiff_range_core hU hC hUc)

/-- The core of the Möbius band is one one-sided circle. -/
theorem oneSidedCircles_core : oneSidedCircles (range core) = {range core} := by
  obtain ⟨hc, hx⟩ := isPreconnected_range_core
  ext C
  exact ⟨fun ⟨⟨x, hx, h⟩, _⟩ => h.symm.trans (hc.connectedComponentIn hx),
    fun h => by
      rw [mem_singleton_iff.1 h]
      exact ⟨⟨_, hx, hc.connectedComponentIn hx⟩, not_isTwoSidedCircle_core⟩⟩

/-- A line of the plane is two-sided. -/
theorem isTwoSidedCircle_line : IsTwoSidedCircle (univ ×ˢ {0} : Set (ℝ × ℝ)) := by
  refine ⟨univ, isOpen_univ, subset_univ _, isConnected_univ, fun h => ?_⟩
  have hy : ∀ y : ℝ, y ≠ 0 → y ∈ Prod.snd '' (univ \ univ ×ˢ {0} : Set (ℝ × ℝ)) := fun y hy =>
    ⟨(0, y), ⟨trivial, fun h => hy h.2⟩, rfl⟩
  obtain ⟨⟨a, b⟩, ⟨-, hb⟩, hb0⟩ := ((h.image _ continuous_snd.continuousOn).Icc_subset
    (hy (-1) (by norm_num)) (hy 1 one_ne_zero)) ⟨by norm_num, zero_le_one⟩
  exact hb ⟨trivial, hb0⟩

/-- The cores of two bands side by side are two one-sided circles: without half twists their
factor is `(-A³)⁻¹`. -/
theorem framingFactor_twoCores {R : Type*} [CommRing R] (A : Rˣ) :
    framingFactor A 0 twoCores = (-(A ^ 3))⁻¹ := by
  obtain ⟨hcomp, hne⟩ := components_twoCores
  have h2 : oneSidedCircles twoCores = {Sum.inl '' range core, Sum.inr '' range core} := by
    rw [← hcomp]
    refine Subset.antisymm (fun C h => h.1) fun C hC => ⟨hC, fun ⟨U, hU, hCU, hUc, hn⟩ => hn ?_⟩
    rcases hcomp.subset hC with rfl | rfl
    · exact isPreconnected_sdiff_image_core Topology.IsOpenEmbedding.inl
        isClopen_range_inl.isClosed hU hCU hUc
    · exact isPreconnected_sdiff_image_core Topology.IsOpenEmbedding.inr
        isClopen_range_inr.isClosed hU hCU hUc
  rw [framingFactor, h2, ncard_pair hne]
  norm_num

/-- A one-sided circle with one half twist is the element of the basis: its factor is `1`; with
three half twists it is `-A³`, with minus one `(-A³)⁻¹`. -/
theorem framingFactor_core {R : Type*} [CommRing R] (A : Rˣ) :
    framingFactor A 1 (range core) = 1 ∧ framingFactor A 3 (range core) = -(A ^ 3) ∧
      framingFactor A (-1) (range core) = (-(A ^ 3))⁻¹ := by
  simp [framingFactor, oneSidedCircles_core]

end Sides

variable {R : Type*} [CommRing R] (A : Rˣ) [T2Space (EuclideanHalfSpace 2)]

/-- The bracket of a link whose diagram has no crossing. -/
theorem bracket_crossingless {L : FramedLink 𝓘(ℝ, Space) Space} {n : ℕ}
    {b : Fin n → ℝ × ℝ → Space} {a : ℤ} {k : ℕ}
    (ha : ∀ h, IsFramingHalfTwists spaceOrientation proj b h → h = a)
    (hk : ∀ D, IsLinkDiagramOver spaceOrientation proj (fun i t => b i (t, 0)) D →
      D.crossings = ∅ ∧ (trivialCircles D.carrier).ncard = k)
    (h₀ : Surface.IsSmoothMulticurve (∅ : Set (EuclideanHalfSpace 2)))
    {g : Surface.SmoothMulticurveClass (EuclideanHalfSpace 2) →₀ R}
    (hg : IsKauffmanBracket spaceOrientation proj R A L b g) :
    g = Finsupp.single (Surface.SmoothMulticurveClass.mk ∅ h₀)
      ((((-(A ^ 3)) ^ (a / 2) : Rˣ) : R) * (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ k) := by
  obtain ⟨-, D, h, s, res, cls, hD, hh, hs, hres, rfl⟩ := hg
  obtain ⟨hcr, hn⟩ := hk D hD
  obtain rfl : s = ∅ := by rw [← Finset.coe_eq_empty, hs, hcr]
  obtain ⟨hr, hcls⟩ := hres ∅ (by simp)
  obtain ⟨-, hD'⟩ := (isStateResolution_iff_of_no_crossing hcr).1 hr
  rw [hD', nonTrivialPart_halfPlane hcr] at hcls
  obtain ⟨_, hc⟩ := hcls
  rw [Finset.powerset_empty, Finset.sum_singleton, ha h hh, hD', hn, nonTrivialPart_halfPlane hcr,
    framingFactor_empty, ← hc]
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, zpow_zero, Units.val_one,
    one_mul]

/-- The bracket of the empty link is the empty multicurve. -/
theorem bracket_empty {L : FramedLink 𝓘(ℝ, Space) Space} {b : Fin 0 → ℝ × ℝ → Space}
    (h₀ : Surface.IsSmoothMulticurve (∅ : Set (EuclideanHalfSpace 2)))
    {g : Surface.SmoothMulticurveClass (EuclideanHalfSpace 2) →₀ R}
    (hg : IsKauffmanBracket spaceOrientation proj R A L b g) :
    g = Finsupp.single (Surface.SmoothMulticurveClass.mk ∅ h₀) 1 := by
  refine (bracket_crossingless A (a := 0) (k := 0) (fun h => count_empty) (fun D hD => ?_) h₀
    hg).trans (by simp)
  have hc : D.carrier = ∅ := by
    rw [hD.2.2.2.1]
    exact eq_empty_iff_forall_notMem.2 fun y ⟨i, _⟩ => i.elim0
  refine ⟨eq_empty_iff_forall_notMem.2 fun q hq => ?_, ?_⟩
  · exact notMem_empty q (hc.subset (IsCrossingAt.mem hq))
  · rw [show trivialCircles D.carrier = ∅ from eq_empty_iff_forall_notMem.2
      fun C ⟨⟨x, hx, _⟩, _⟩ => by simp [hc] at hx, ncard_empty]

/-- **The bracket of the flat circle is `-A² - A⁻²`.** -/
theorem bracket_flat {w : ℝ} (hw : 0 < w) {L : FramedLink 𝓘(ℝ, Space) Space}
    (h₀ : Surface.IsSmoothMulticurve (∅ : Set (EuclideanHalfSpace 2)))
    {g : Surface.SmoothMulticurveClass (EuclideanHalfSpace 2) →₀ R}
    (hg : IsKauffmanBracket spaceOrientation proj R A L (bands circleCurve radial w) g) :
    g = Finsupp.single (Surface.SmoothMulticurveClass.mk ∅ h₀)
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) :=
  (bracket_crossingless A (a := 0) (k := 1)
    (fun h => count_eq (fun θ => (norm_shadowL_le θ).1) (flat_germ hw hg.1.2.1))
    (fun D hD => circle_diagram hg.1.2.1 (shadow_of_linkDiagram hD)) h₀ hg).trans (by simp)

/-- **A left-handed full twist multiplies the bracket by `(-A³)⁻¹`.** -/
theorem bracket_twisted {w : ℝ} (hw : 0 < w) {L : FramedLink 𝓘(ℝ, Space) Space}
    (h₀ : Surface.IsSmoothMulticurve (∅ : Set (EuclideanHalfSpace 2)))
    {g : Surface.SmoothMulticurveClass (EuclideanHalfSpace 2) →₀ R}
    (hg : IsKauffmanBracket spaceOrientation proj R A L (bands circleCurve turning w) g) :
    g = Finsupp.single (Surface.SmoothMulticurveClass.mk ∅ h₀)
      ((((-(A ^ 3))⁻¹ : Rˣ) : R) * (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)) :=
  (bracket_crossingless A (a := -2) (k := 1)
    (fun h => count_eq (fun θ => (norm_shadowL_le θ).1) (twisted_germ hw hg.1.2.1))
    (fun D hD => circle_diagram hg.1.2.1 (shadow_of_linkDiagram hD)) h₀ hg).trans
    (by rw [show (-2 : ℤ) / 2 = -1 by norm_num, zpow_neg_one, pow_one])

/-- **The bracket of the lifted figure eight is `-A³ (-A² - A⁻²)`**: one positive curl of the
blackboard framing multiplies by `-A³`. -/
theorem bracket_eight {w : ℝ} (hw : 0 < w) {L : FramedLink 𝓘(ℝ, Space) Space}
    (h₀ : Surface.IsSmoothMulticurve (∅ : Set (EuclideanHalfSpace 2)))
    {g : Surface.SmoothMulticurveClass (EuclideanHalfSpace 2) →₀ R}
    (hg : IsKauffmanBracket spaceOrientation proj R A L (bands eightCurve eightNormal w) g) :
    g = Finsupp.single (Surface.SmoothMulticurveClass.mk ∅ h₀)
      (-(A : R) ^ 3 * (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)) := by
  classical
  obtain ⟨hr, D, h, s, res, cls, hD, hh, hs, hres, rfl⟩ := hg
  have hb := hr.2.1
  obtain rfl : s = {node} := by
    rw [← Finset.coe_inj, hs, eight_crossings hb (shadow_of_linkDiagram hD), Finset.coe_singleton]
  have hcls : ∀ S ∈ ({node} : Finset (EuclideanHalfSpace 2)).powerset,
      cls S = Surface.SmoothMulticurveClass.mk ∅ h₀ := fun S hS => by
    obtain ⟨⟨-, hD', -⟩, hc⟩ := hres S hS
    rw [nonTrivialPart_halfPlane hD'] at hc
    obtain ⟨_, hc⟩ := hc
    exact hc.symm
  have hnt : ∀ S ∈ ({node} : Finset (EuclideanHalfSpace 2)).powerset,
      nonTrivialPart (res S).carrier = ∅ := fun S hS =>
    nonTrivialPart_halfPlane (hres S hS).1.2.1
  have hA := (hres {node} (by simp)).1
  have hB := (hres ∅ (by simp)).1
  rw [Finset.coe_singleton] at hA
  rw [Finset.coe_empty] at hB
  rw [count_eq (fun θ => (norm_shadowL_le θ).2) (eight_germ hw hb) hh,
    show ({node} : Finset (EuclideanHalfSpace 2)).powerset = {∅, {node}} by
      ext S; simp [Finset.subset_singleton_iff],
    Finset.sum_pair (Finset.singleton_ne_empty node).symm, hcls ∅ (by simp),
    hcls {node} (by simp), ← Finsupp.single_add, (trivialCircles_eight hb hD).1 hA,
    (trivialCircles_eight hb hD).2 hB]
  simp only [Finset.card_empty, Finset.card_singleton, Nat.cast_zero, Nat.cast_one, mul_zero,
    mul_one, pow_one]
  rw [hnt _ (by simp), hnt _ (by simp), framingFactor_empty, Int.zero_ediv, zpow_zero,
    Units.val_one, one_mul, one_mul, show (1 : ℤ) - 2 = -1 by norm_num, zpow_neg_one,
    show (1 : ℤ) - 0 = 1 by norm_num, zpow_one]
  congr 1
  linear_combination eight_state_sum A

/-- The flat circle, the twisted circle and the figure eight have brackets. -/
theorem exists_isKauffmanBracket :
    (∃ w, 0 < w ∧ ∃ L g,
      IsKauffmanBracket spaceOrientation proj R A L (bands circleCurve radial w) g) ∧
    (∃ w, 0 < w ∧ ∃ L g,
      IsKauffmanBracket spaceOrientation proj R A L (bands circleCurve turning w) g) ∧
    ∃ w, 0 < w ∧ ∃ L g,
      IsKauffmanBracket spaceOrientation proj R A L (bands eightCurve eightNormal w) g := by
  classical
  have h₀ : Surface.IsSmoothMulticurve (∅ : Set (EuclideanHalfSpace 2)) :=
    Surface.isSmoothMulticurve_empty
  have key : ∀ {b : Fin 1 → ℝ × ℝ → Space} {L : FramedLink 𝓘(ℝ, Space) Space}
      {D : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2))} {h : ℤ},
      IsRegularProjection spaceOrientation proj L b →
      IsLinkDiagramOver spaceOrientation proj (fun i t => b i (t, 0)) D →
      IsFramingHalfTwists spaceOrientation proj b h →
      ∃ g, IsKauffmanBracket spaceOrientation proj R A L b g := by
    intro b L D h hr hD hh
    have hres : ∀ S : Finset (EuclideanHalfSpace 2), ∃ D',
        (S : Set _) ⊆ D.crossings → IsStateResolution D (S : Set _) D' := fun S => by
      by_cases hS : (S : Set _) ⊆ D.crossings
      · obtain ⟨D', hD'⟩ := exists_isStateResolution D hS
        exact ⟨D', fun _ => hD'⟩
      · exact ⟨D, fun h => absurd h hS⟩
    choose res hres using hres
    refine ⟨_, hr, D, h, D.finite_crossings.toFinset, res,
      fun _ => Surface.SmoothMulticurveClass.mk ∅ h₀, hD, hh, Set.Finite.coe_toFinset _,
      fun S hS => ⟨hres S fun x hx => ?_, ?_⟩, rfl⟩
    · exact (D.finite_crossings.mem_toFinset).1 (Finset.mem_powerset.1 hS hx)
    · rw [nonTrivialPart_halfPlane (hres S fun x hx =>
        (D.finite_crossings.mem_toFinset).1 (Finset.mem_powerset.1 hS hx)).2.1]
      exact ⟨h₀, rfl⟩
  obtain ⟨w₁, L₁, D₁, a₁, b₁, c₁, hw₁, -⟩ := exists_flat_data
  obtain ⟨w₂, L₂, D₂, a₂, b₂, c₂, hw₂, -⟩ := exists_twisted_data
  obtain ⟨w₃, L₃, D₃, a₃, b₃, c₃, hw₃, -⟩ := exists_eight_data
  exact ⟨⟨w₁, hw₁, L₁, key a₁ b₁ c₁⟩, ⟨w₂, hw₂, L₂, key a₂ b₂ c₂⟩, ⟨w₃, hw₃, L₃, key a₃ b₃ c₃⟩⟩

omit [T2Space (EuclideanHalfSpace 2)] in
/-- **No choice matters.**  In an interval bundle, two brackets of links with the same class in
the skein module are equal; so a link has one bracket for all bands, diagrams, discs and
resolutions. -/
theorem bracket_eq_of_mk_eq {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} (hE : Module.finrank ℝ E = 3)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    {G : Type*} [TopologicalSpace G] [T2Space G] [ChartedSpace (EuclideanHalfSpace 2) G]
    [IsManifold (𝓡∂ 2) ∞ G] {o : Manifold.Orientation I M} {p : M → G} {s : G → M}
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    {R : Type*} [CommRing R] {A : Rˣ} {L L' : FramedLink I M} {n n' : ℕ}
    {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}
    {g g' : Surface.SmoothMulticurveClass G →₀ R}
    (hg : IsKauffmanBracket o p R A L b g) (hg' : IsKauffmanBracket o p R A L' b' g')
    (hL : SkeinModule.mk o R A L = SkeinModule.mk o R A L') : g = g' := by
  obtain ⟨f, hf⟩ := exists_linearMap_isKauffmanBracket hE o p s hps R A
  rw [← (hf L n b hg.1).2 g hg, ← (hf L' n' b' hg'.1).2 g' hg', hL]

omit [T2Space (EuclideanHalfSpace 2)] in
/-- **An essential multicurve is its own bracket.**  A multicurve of an oriented surface without
boundary is lifted flat to the thickened surface; the bracket of the lift is its class, with
coefficient `1`. -/
theorem exists_bracket_flatLift {G : Type*} [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanHalfSpace 2) G] [IsManifold (𝓡∂ 2) ∞ G]
    [BoundarylessManifold (𝓡∂ 2) G] (o : Manifold.Orientation (𝓡∂ 2) G) {C : Set G}
    (hC : Surface.IsSmoothMulticurve C) {R : Type*} [CommRing R] (A : Rˣ) :
    ∃ (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (G × ℝ)) (n : ℕ)
      (b : Fin n → ℝ × ℝ → G × ℝ),
      (L : Set (G × ℝ)) ⊆ univ ×ˢ {1 / 2} ∧ (∀ i t, (b i (t, 0)).1 ∈ C) ∧
      IsKauffmanBracket (thickenedOrientation o) Prod.fst R A L b
        (Finsupp.single (Surface.SmoothMulticurveClass.mk C hC) 1) := by
  obtain ⟨L, n, b, D, hflat, hr, hD, hh, hcr, hcar, hone⟩ := exists_flat_diagram o hC
  refine ⟨L, n, b, hflat, fun i t => ?_, hr, D, 0, ∅, fun _ => D,
    fun _ => Surface.SmoothMulticurveClass.mk C hC, hD, hh, by simp [hcr], fun S hS => ?_, ?_⟩
  · rw [← hcar, hD.2.2.2.1]
    exact ⟨i, t, rfl⟩
  · obtain rfl : S = ∅ := by simpa using hS
    refine ⟨(isStateResolution_iff_of_no_crossing hcr).2 ⟨by simp, rfl⟩, ?_⟩
    rw [hcar, (trivialCircles_multicurve hC).2]
    exact ⟨hC, rfl⟩
  · rw [Finset.powerset_empty, Finset.sum_singleton, hcar, (trivialCircles_multicurve hC).1,
      (trivialCircles_multicurve hC).2]
    simp [framingFactor, hone]

omit [T2Space (EuclideanHalfSpace 2)] in
/-- **The core of the annulus.**  On the open half-plane without the point `(2, 0)` the circle
about this point is essential: a link over it has the class of this circle as bracket, with
coefficient `1`, and not a multiple of the empty multicurve. -/
theorem exists_bracket_annulusCore {R : Type*} [CommRing R] [Nontrivial R] (A : Rˣ) :
    ∃ (C : Set OpenPuncturedPlane.surface) (hC : Surface.IsSmoothMulticurve C)
      (o : Manifold.Orientation (𝓡∂ 2) OpenPuncturedPlane.surface)
      (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (OpenPuncturedPlane.surface × ℝ)) (n : ℕ)
      (b : Fin n → ℝ × ℝ → OpenPuncturedPlane.surface × ℝ),
      C.Nonempty ∧ IsKauffmanBracket (thickenedOrientation o) Prod.fst R A L b
        (Finsupp.single (Surface.SmoothMulticurveClass.mk C hC) 1) := by
  have hc := Surface.isSmoothSimpleClosedCurve_preimage_circle OpenPuncturedPlane.circle_subset_surface
  have hC := hc.isSmoothMulticurve (Surface.not_boundsSmoothDisk_preimage_circle
    OpenPuncturedPlane.circle_subset_surface OpenPuncturedPlane.apply_one_ne_zero)
  let o := HalfPlaneBand.halfPlaneOrientation.restrictOpens OpenPuncturedPlane.surface
  have : BoundarylessManifold (𝓡∂ 2) OpenPuncturedPlane.surface := ⟨fun x => by
    show extChartAt (𝓡∂ 2) x x ∈ interior (range (𝓡∂ 2))
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact x.2.1⟩
  obtain ⟨L, n, b, -, -, hb⟩ := exists_bracket_flatLift o hC A
  exact ⟨_, hC, o, L, n, b, hc.isConnected.nonempty, hb⟩

omit [T2Space (EuclideanHalfSpace 2)] in
/-- **In the basis a one-sided circle has a positive half twist.**  The Klein bottle has a
multicurve `C` of two one-sided circles.  In the oriented interval bundle there are links over `C`,
of two annuli, with `2`, `0` and `4` half twists in all; their brackets are the class of `C` with
the coefficients `1`, `(-A³)⁻¹` and `-A³`.  So the link with one positive half twist in each annulus
is the element of the basis. -/
theorem exists_bracket_kleinCircles {R : Type*} [CommRing R] (A : Rˣ) :
    ∃ (o : Manifold.Orientation kleinModel KleinBundle) (C : Set Manifold.KleinBottle)
      (hC : Surface.IsSmoothMulticurve C), (oneSidedCircles C).ncard = 2 ∧
      ∀ a ∈ ({(2, 1), (0, (-(A ^ 3))⁻¹), (4, -(A ^ 3))} : Set (ℤ × Rˣ)),
        ∃ (L : FramedLink kleinModel KleinBundle) (b : Fin 2 → ℝ × ℝ → KleinBundle),
          (∀ i t, kleinProj (b i (t, 0)) ∈ C) ∧ IsFramingHalfTwists o kleinProj b a.1 ∧
            IsKauffmanBracket o kleinProj R A L b
              (Finsupp.single (Surface.SmoothMulticurveClass.mk C hC) (a.2 : R)) := by
  obtain ⟨o, C, hC, h2, h⟩ := exists_kleinCircles
  refine ⟨o, C, hC, h2, fun a ha => ?_⟩
  obtain ⟨k, hk, hka, hak⟩ : ∃ k : Fin 2 → ℤ, (∀ i, Odd (k i)) ∧ ∑ i, k i = a.1 ∧
      (-(A ^ 3)) ^ (a.1 / 2 - 1) = a.2 := by
    obtain rfl | rfl | rfl := ha
    · exact ⟨![1, 1], by simp [Fin.forall_fin_two], by simp, by simp⟩
    · exact ⟨![1, -1], by simp [Fin.forall_fin_two], by simp, by simp⟩
    · exact ⟨![3, 1], by simp [Fin.forall_fin_two]; decide, by simp, by simp⟩
  obtain ⟨L, b, D, hr, hD, rfl, hcr, hh⟩ := h k hk
  rw [hka] at hh
  refine ⟨L, b, fun i t => ?_, hh, hr, D, a.1, ∅, fun _ => D,
    fun _ => Surface.SmoothMulticurveClass.mk D.carrier hC, hD, hh, by simp [hcr],
    fun S hS => ?_, ?_⟩
  · rw [hD.2.2.2.1]
    exact ⟨i, t, rfl⟩
  · obtain rfl : S = ∅ := by simpa using hS
    refine ⟨(isStateResolution_iff_of_no_crossing hcr).2 ⟨by simp, rfl⟩, ?_⟩
    rw [(trivialCircles_multicurve hC).2]
    exact ⟨hC, rfl⟩
  · rw [Finset.powerset_empty, Finset.sum_singleton, (trivialCircles_multicurve hC).1,
      (trivialCircles_multicurve hC).2]
    simp [framingFactor, h2, hak]

end Export.StateBracketSanity

end
