/-
The graph of a lift with bands along its link, as a graph in the sphere.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.Straight.Lift
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Extend.Bands
import Canon.Lemmas.FurtherProofs.Exterior.BoxChart
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.LoopPresentation

/-!
# A lifted graph with its bands in the sphere

Seen in the sphere, the boxes of a lifted graph and the bands along its link form a ribbon graph
with one more coupon for each component.  With the constant map and unit colours it is a filling
of the empty surface, lifted to space along the surgery on the empty link.

## Main definitions

* `ShortProofs.SurgeryHQFT.bandedGraph`: the graph.
* `ShortProofs.SurgeryHQFT.trivialFilling`: a graph in the sphere as a filling.

## Main results

* `ShortProofs.SurgeryHQFT.nonempty_graphLift_bandedGraph`: its lift along the empty link.
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

/-- The place of a port lies inside the width of its coupon. -/
private theorem portPlace_mem_Ioo {n : ℕ} (i : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    portPlace n i s ∈ Ioo (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have hi₀ : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have h₀ : 0 ≤ s := hs.1
  have h₁ : s ≤ 1 := hs.2
  unfold portPlace
  constructor
  · exact div_pos (by linarith) (by linarith)
  · rw [div_lt_one (by linarith)]
    linarith

/-- A box of space is a box of the sphere. -/
theorem isBoxEmbedding_spaceSphere {e : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (he : IsSpaceBox e) : IsBoxEmbedding (sphereBare).toCobordism fun q => spaceSphere (e q) := by
  obtain ⟨U, hU, hbox, hs, hi, ho⟩ := he
  refine ⟨U, hU, hbox, (contMDiff_spaceSphere).comp_contMDiffOn hs.contMDiffOn,
    (spaceSphere_injective).comp_injOn hi, fun p _ =>
      (show (𝓡∂ 3).IsInteriorPoint (spaceSphere (e p)) from
        BoundarylessManifold.isInteriorPoint), fun p hp => ?_⟩
  change Manifold.Orientation.PreservesAt _
    (SphereCobordism.ofOrientation SphereCobordism.orientation).toOrientation _ p
  rw [SphereCobordism.toOrientation_ofOrientation]
  exact (preserves_spaceSphere _).comp (ho p hp) (contMDiff_spaceSphere.mdifferentiableAt (by simp))
    ((hs.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).mdifferentiableAt

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

/-- Near the box, a lifted arc continues the lifted coupon at its start. -/
theorem eventually_arc_start (L : GraphLift P) (a : P.graph.Arc) :
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
      L.arc a (s, 1 + t, z) =
        L.coupon a.1 (portPlace (P.graph.size a.1) a.2 s, 3 * t, z) := by
  obtain ⟨δ, hδ, H⟩ := P.graph.arc_start a
  let Q : ℝ → ℝ × ℝ → Prop := fun t q =>
      (∀ i u, L.link i u ≠ L.arc a (q.1, 1 + t, q.2)) ∧
      P.graph.arc a (q.1, 1 + t, q.2) = L.surgery (Knot.stereoInv (L.arc a (q.1, 1 + t, q.2))) ∧
      (∀ i u, L.link i u ≠ L.coupon a.1 (portPlace (P.graph.size a.1) a.2 q.1, 3 * t, q.2)) ∧
      P.graph.coupon a.1 (portPlace (P.graph.size a.1) a.2 q.1, 3 * t, q.2) =
        L.surgery (Knot.stereoInv
          (L.coupon a.1 (portPlace (P.graph.size a.1) a.2 q.1, 3 * t, q.2)))
  have hA : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∀ᶠ r : ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), q), Q r.1 r.2 := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    have h₁ : Continuous fun r : ℝ × ℝ × ℝ => (r.2.1, 1 + r.1, r.2.2) := by fun_prop
    have h₂ : Continuous fun r : ℝ × ℝ × ℝ =>
        (portPlace (P.graph.size a.1) a.2 r.2.1, 3 * r.1, r.2.2) := by
      unfold portPlace
      fun_prop
    filter_upwards [(h₁.tendsto (0, s, z)).eventually ((L.arc_eq a).filter_mono
        (nhds_le_nhdsSet (show (s, 1 + (0 : ℝ), z) ∈ box from ⟨hs, by norm_num, hz⟩))),
      (h₂.tendsto (0, s, z)).eventually ((L.coupon_eq a.1).filter_mono
        (nhds_le_nhdsSet (show (portPlace (P.graph.size a.1) a.2 s, 3 * (0 : ℝ), z) ∈ box from
          ⟨Ioo_subset_Icc_self (portPlace_mem_Ioo a.2 hs), by norm_num, hz⟩)))] with r h h'
    exact ⟨h.1, h.2, h'.1, h'.2⟩
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ', hδ', H'⟩ := Metric.eventually_nhds_iff.1
    (hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (P := Q) hA)
  refine ⟨min δ δ', lt_min hδ hδ', fun s hs z hz t ht => ?_⟩
  obtain ⟨h₁, e₁, h₂, e₂⟩ := H' (show dist t 0 < δ' by
    rw [Real.dist_eq, sub_zero]; exact ht.trans_le (min_le_right _ _)) (s, z) ⟨hs, hz⟩
  exact L.eq_of_surgery_eq h₁ h₂
    (e₁.symm.trans ((H s hs z hz t (ht.trans_le (min_le_left _ _))).trans e₂))

/-- Near the box, a lifted arc continues the lifted coupon at its end. -/
theorem eventually_arc_end (L : GraphLift P) (a : P.graph.Arc) :
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
      L.arc a (s, t, z) = L.coupon (P.graph.perm a).1
        (portPlace (P.graph.size (P.graph.perm a).1) (P.graph.perm a).2 s, 1 + 3 * t, z) := by
  obtain ⟨δ, hδ, H⟩ := P.graph.arc_end a
  set b := P.graph.perm a
  let Q : ℝ → ℝ × ℝ → Prop := fun t q =>
      (∀ i u, L.link i u ≠ L.arc a (q.1, t, q.2)) ∧
      P.graph.arc a (q.1, t, q.2) = L.surgery (Knot.stereoInv (L.arc a (q.1, t, q.2))) ∧
      (∀ i u, L.link i u ≠ L.coupon b.1 (portPlace (P.graph.size b.1) b.2 q.1, 1 + 3 * t, q.2)) ∧
      P.graph.coupon b.1 (portPlace (P.graph.size b.1) b.2 q.1, 1 + 3 * t, q.2) =
        L.surgery (Knot.stereoInv
          (L.coupon b.1 (portPlace (P.graph.size b.1) b.2 q.1, 1 + 3 * t, q.2)))
  have hA : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∀ᶠ r : ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), q), Q r.1 r.2 := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    have h₁ : Continuous fun r : ℝ × ℝ × ℝ => (r.2.1, r.1, r.2.2) := by fun_prop
    have h₂ : Continuous fun r : ℝ × ℝ × ℝ =>
        (portPlace (P.graph.size b.1) b.2 r.2.1, 1 + 3 * r.1, r.2.2) := by
      unfold portPlace
      fun_prop
    filter_upwards [(h₁.tendsto (0, s, z)).eventually ((L.arc_eq a).filter_mono
        (nhds_le_nhdsSet (show (s, (0 : ℝ), z) ∈ box from ⟨hs, by norm_num, hz⟩))),
      (h₂.tendsto (0, s, z)).eventually ((L.coupon_eq b.1).filter_mono
        (nhds_le_nhdsSet (show (portPlace (P.graph.size b.1) b.2 s, 1 + 3 * (0 : ℝ), z) ∈ box from
          ⟨Ioo_subset_Icc_self (portPlace_mem_Ioo b.2 hs), by norm_num, hz⟩)))] with r h h'
    exact ⟨h.1, h.2, h'.1, h'.2⟩
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ', hδ', H'⟩ := Metric.eventually_nhds_iff.1
    (hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (P := Q) hA)
  refine ⟨min δ δ', lt_min hδ hδ', fun s hs z hz t ht => ?_⟩
  obtain ⟨h₁, e₁, h₂, e₂⟩ := H' (show dist t 0 < δ' by
    rw [Real.dist_eq, sub_zero]; exact ht.trans_le (min_le_right _ _)) (s, z) ⟨hs, hz⟩
  exact L.eq_of_surgery_eq h₁ h₂
    (e₁.symm.trans ((H s hs z hz t (ht.trans_le (min_le_left _ _))).trans e₂))

/-- Lifted boxes of different coupons are apart. -/
theorem disjoint_coupon_lift (L : GraphLift P) {c c' : Fin P.graph.coupons} (h : c ≠ c') :
    Disjoint (L.coupon c '' box) (L.coupon c' '' box) := by
  refine disjoint_left.2 fun y ⟨q, hq, e⟩ ⟨q', hq', e'⟩ => ?_
  refine (P.graph.coupon_disjoint c c' h).ne_of_mem (mem_image_of_mem _ hq)
    (mem_image_of_mem _ hq') ?_
  rw [((L.coupon_eq c).self_of_nhdsSet q hq).2, ((L.coupon_eq c').self_of_nhdsSet q' hq').2,
    e, e']

/-- Lifted boxes of different arcs are apart. -/
theorem disjoint_arc_lift (L : GraphLift P) {a a' : P.graph.Arc} (h : a ≠ a') :
    Disjoint (L.arc a '' box) (L.arc a' '' box) := by
  refine disjoint_left.2 fun y ⟨q, hq, e⟩ ⟨q', hq', e'⟩ => ?_
  refine (P.graph.arc_disjoint a a' h).ne_of_mem (mem_image_of_mem _ hq)
    (mem_image_of_mem _ hq') ?_
  rw [((L.arc_eq a).self_of_nhdsSet q hq).2, ((L.arc_eq a').self_of_nhdsSet q' hq').2, e, e']

/-- A lifted arc meets a lifted coupon only at its ends. -/
theorem arc_coupon_lift (L : GraphLift P) (a : P.graph.Arc) (c : Fin P.graph.coupons)
    {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box) (e : L.arc a p = L.coupon c q) :
    (p.2.1 = 1 ∧ c = a.1) ∨ (p.2.1 = 0 ∧ c = (P.graph.perm a).1) :=
  P.graph.arc_coupon a c p hp q hq (by
    rw [((L.arc_eq a).self_of_nhdsSet p hp).2, ((L.coupon_eq c).self_of_nhdsSet q hq).2, e])

variable {L : GraphLift P}

/-- The sizes of the coupons of the graph and of the bands. -/
def bandedSize (P : Filling S φ) (m : ℕ) (c : Fin P.graph.coupons ⊕ Fin m) : ℕ :=
  Sum.elim P.graph.size (fun _ => 1) c

/-- The ports of the graph and of the bands: those of the graph, and one for each band. -/
def bandedPorts (P : Filling S φ) (m : ℕ) :
    ((c : Fin P.graph.coupons ⊕ Fin m) × Fin (bandedSize P m c)) ≃ P.graph.Arc ⊕ Fin m :=
  (Equiv.sumSigmaDistrib fun c => Fin (bandedSize P m c)).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaUnique (Fin m) fun _ => Fin 1))

/-- The arcs of the graph with bands, named by their ports. -/
def bandedArcEquiv (P : Filling S φ) (m : ℕ) :
    ((c : Fin (P.graph.coupons + m)) × Fin (bandedSize P m (finSumFinEquiv.symm c))) ≃
      P.graph.Arc ⊕ Fin m :=
  (Equiv.sigmaCongrLeft finSumFinEquiv.symm).trans (bandedPorts P m)

/-- The coupon of a port of the graph with bands. -/
theorem bandedArcEquiv_fst (m : ℕ)
    (a : (c : Fin (P.graph.coupons + m)) × Fin (bandedSize P m (finSumFinEquiv.symm c))) :
    finSumFinEquiv.symm a.1 = Sum.map Sigma.fst id (bandedArcEquiv P m a) := by
  obtain ⟨c, i⟩ := a
  simp only [bandedArcEquiv, Equiv.trans_apply, Equiv.sigmaCongrLeft_apply]
  revert i
  generalize finSumFinEquiv.symm c = c'
  intro i
  cases c' <;> rfl

/-- The thickened coupons of the graph and the bands in the sphere. -/
def bandedCoupon (B : LoopBands L) (c : Fin P.graph.coupons ⊕ Fin L.components) :
    ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  Sum.elim L.coupon B.coupon c

/-- The thickened arcs of the graph and the bands. -/
def bandedArc (B : LoopBands L) (a : P.graph.Arc ⊕ Fin L.components) :
    ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  Sum.elim L.arc B.arc a

/-- The place across its coupon of the port of an arc or a band. -/
def bandedPlace (P : Filling S φ) {m : ℕ} (a : P.graph.Arc ⊕ Fin m) (s : ℝ) : ℝ :=
  Sum.elim (fun a => portPlace (P.graph.size a.1) a.2 s) (fun _ => portPlace 1 0 s) a

/-- The place of a port of the graph with bands. -/
theorem portPlace_bandedArcEquiv (m : ℕ)
    (a : (c : Fin (P.graph.coupons + m)) × Fin (bandedSize P m (finSumFinEquiv.symm c))) (s : ℝ) :
    portPlace (bandedSize P m (finSumFinEquiv.symm a.1)) a.2 s =
      bandedPlace P (bandedArcEquiv P m a) s := by
  obtain ⟨c, i⟩ := a
  simp only [bandedArcEquiv, Equiv.trans_apply, Equiv.sigmaCongrLeft_apply]
  revert i
  generalize finSumFinEquiv.symm c = c'
  intro i
  rcases c' with d | b
  · rfl
  · have hi : (i : ℕ) = 0 := by
      have := i.isLt
      simp only [bandedSize, Sum.elim_inr] at this
      omega
    show portPlace 1 (i : ℕ) s = portPlace 1 0 s
    rw [hi]

/-- A point of a coupon of the graph with bands in line with a port. -/
theorem bandedCoupon_port (B : LoopBands L)
    (a : (c : Fin (P.graph.coupons + L.components)) ×
      Fin (bandedSize P L.components (finSumFinEquiv.symm c))) (s t z : ℝ) :
    bandedCoupon B (finSumFinEquiv.symm a.1)
        (portPlace (bandedSize P L.components (finSumFinEquiv.symm a.1)) a.2 s, t, z) =
      Sum.elim (fun d => L.coupon d.1 (portPlace (P.graph.size d.1) d.2 s, t, z))
        (fun b => B.coupon b (portPlace 1 0 s, t, z)) (bandedArcEquiv P L.components a) := by
  rw [portPlace_bandedArcEquiv, bandedArcEquiv_fst]
  rcases bandedArcEquiv P L.components a with d | b <;> rfl

/-- Different coupons of the graph with bands are apart. -/
theorem disjoint_bandedCoupon (B : LoopBands L) {c c' : Fin P.graph.coupons ⊕ Fin L.components}
    (h : c ≠ c') : Disjoint (bandedCoupon B c '' box) (bandedCoupon B c' '' box) := by
  rcases c with d | b <;> rcases c' with d' | b'
  · exact disjoint_coupon_lift L fun e => h (congrArg _ e)
  · exact ((B.disjoint_coupon b' d).mono_left subset_union_left).symm
  · exact (B.disjoint_coupon b d').mono_left subset_union_left
  · exact (B.disjoint b b' fun e => h (congrArg _ e)).mono subset_union_left subset_union_left

/-- Different arcs of the graph with bands are apart. -/
theorem disjoint_bandedArc (B : LoopBands L) {a a' : P.graph.Arc ⊕ Fin L.components}
    (h : a ≠ a') : Disjoint (bandedArc B a '' box) (bandedArc B a' '' box) := by
  rcases a with d | b <;> rcases a' with d' | b'
  · exact disjoint_arc_lift L fun e => h (congrArg _ e)
  · exact ((B.disjoint_arc b' d).mono_left subset_union_right).symm
  · exact (B.disjoint_arc b d').mono_left subset_union_right
  · exact (B.disjoint b b' fun e => h (congrArg _ e)).mono subset_union_right subset_union_right

/-- The port at which an arc of the graph with bands ends. -/
def bandedPerm (P : Filling S φ) (m : ℕ) : Equiv.Perm
    ((c : Fin (P.graph.coupons + m)) × Fin (bandedSize P m (finSumFinEquiv.symm c))) :=
  (bandedArcEquiv P m).trans
    ((Equiv.sumCongr P.graph.perm (Equiv.refl (Fin m))).trans (bandedArcEquiv P m).symm)

/-- The ends of the arcs of the graph with bands. -/
theorem bandedArcEquiv_perm (m : ℕ)
    (a : (c : Fin (P.graph.coupons + m)) × Fin (bandedSize P m (finSumFinEquiv.symm c))) :
    bandedArcEquiv P m (bandedPerm P m a) =
      Sum.map P.graph.perm id (bandedArcEquiv P m a) := by
  simp only [bandedPerm, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply,
    Equiv.coe_refl]

/-- **The graph with bands in the sphere.** -/
def bandedGraph (B : LoopBands L) : RibbonGraph (sphereBare).toCobordism where
  coupons := P.graph.coupons + L.components
  size c := bandedSize P L.components (finSumFinEquiv.symm c)
  size_pos c := by
    rcases finSumFinEquiv.symm c with d | b
    · exact P.graph.size_pos d
    · exact one_pos
  perm := bandedPerm P L.components
  coupon c q := spaceSphere (bandedCoupon B (finSumFinEquiv.symm c) q)
  arc a q := spaceSphere (bandedArc B (bandedArcEquiv P L.components a) q)
  isBoxEmbedding_coupon c := isBoxEmbedding_spaceSphere (by
    rcases finSumFinEquiv.symm c with d | b
    · exact L.isSpaceBox_coupon d
    · exact B.isSpaceBox_coupon b)
  isBoxEmbedding_arc a := isBoxEmbedding_spaceSphere (by
    rcases bandedArcEquiv P L.components a with d | b
    · exact L.isSpaceBox_arc d
    · exact B.isSpaceBox_arc b)
  arc_start a := by
    simp only [bandedCoupon_port]
    rcases bandedArcEquiv P L.components a with d | b
    · obtain ⟨δ, hδ, H⟩ := eventually_arc_start L d
      exact ⟨δ, hδ, fun s hs z hz t ht => congrArg spaceSphere (H s hs z hz t ht)⟩
    · obtain ⟨δ, hδ, H⟩ := B.arc_start b
      exact ⟨δ, hδ, fun s hs z hz t ht => congrArg spaceSphere (H s hs z hz t ht)⟩
  arc_end a := by
    simp only [bandedCoupon_port, bandedArcEquiv_perm]
    rcases bandedArcEquiv P L.components a with d | b
    · obtain ⟨δ, hδ, H⟩ := eventually_arc_end L d
      exact ⟨δ, hδ, fun s hs z hz t ht => congrArg spaceSphere (H s hs z hz t ht)⟩
    · obtain ⟨δ, hδ, H⟩ := B.arc_end b
      exact ⟨δ, hδ, fun s hs z hz t ht => congrArg spaceSphere (H s hs z hz t ht)⟩
  coupon_disjoint c c' h := by
    refine disjoint_left.2 ?_
    rintro y ⟨q, hq, e⟩ ⟨q', hq', e'⟩
    refine (disjoint_bandedCoupon B (finSumFinEquiv.symm.injective.ne h)).ne_of_mem
      (mem_image_of_mem _ hq) (mem_image_of_mem _ hq') (spaceSphere_injective (e.trans e'.symm))
  arc_disjoint a a' h := by
    refine disjoint_left.2 ?_
    rintro y ⟨q, hq, e⟩ ⟨q', hq', e'⟩
    refine (disjoint_bandedArc B ((bandedArcEquiv P L.components).injective.ne h)).ne_of_mem
      (mem_image_of_mem _ hq) (mem_image_of_mem _ hq') (spaceSphere_injective (e.trans e'.symm))
  arc_coupon a c p hp q hq e := by
    have e' := spaceSphere_injective e
    have h₁ := bandedArcEquiv_fst L.components a
    have h₂ := bandedArcEquiv_fst L.components (bandedPerm P L.components a)
    rw [bandedArcEquiv_perm] at h₂
    rw [← finSumFinEquiv.symm.injective.eq_iff (a := c) (b := a.1),
      ← finSumFinEquiv.symm.injective.eq_iff (a := c) (b := (bandedPerm P L.components a).1),
      h₁, h₂]
    generalize bandedArcEquiv P L.components a = u at e' ⊢
    generalize finSumFinEquiv.symm c = v at e' ⊢
    rcases u with d | b <;> rcases v with d' | b' <;>
      simp only [bandedArc, bandedCoupon, Sum.elim_inl, Sum.elim_inr] at e'
    · simpa using arc_coupon_lift L d d' hp hq e'
    · exact absurd e'.symm ((B.disjoint_arc b' d).ne_of_mem (Or.inl (mem_image_of_mem _ hq))
        (mem_image_of_mem _ hp))
    · exact absurd e' ((B.disjoint_coupon b d').ne_of_mem (Or.inr (mem_image_of_mem _ hp))
        (mem_image_of_mem _ hq))
    · obtain rfl : b = b' := by
        by_contra hb
        exact (B.disjoint b b' hb).ne_of_mem (Or.inr (mem_image_of_mem _ hp))
          (Or.inl (mem_image_of_mem _ hq)) e'
      simpa using B.arc_coupon b p hp q hq e'

/-- A graph in the sphere with the constant map, unit colours and zero morphisms. -/
def trivialFilling (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G)
    (Γ : RibbonGraph (sphereBare).toCobordism) : Filling S φ where
  bare := sphereBare
  isEmpty₀ := inferInstanceAs (IsEmpty (SphereCobordism.emptySurface).M)
  graph := Γ
  map := ContinuousMap.const _ x
  map_basepoint _ _ _ := rfl
  colouring :=
    { arcTrack := fun _ => Path.refl x
      couponTrack := fun _ => Path.refl x
      degree := fun _ => 1
      degree_eq := fun a => ⟨x, Path.refl x, Path.refl x,
        fun s => ⟨Γ.arc_notMem a
          ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [s.2.2], by linarith [s.2.1]⟩,
            by norm_num, by norm_num⟩ one_ne_zero, rfl⟩,
        fun s => ⟨arc_meridianLoop_notMem Γ a s, rfl⟩,
        by simp [mk_refl_eq_one]⟩
      colour := fun _ => 𝟙_ C
      colour_mem := fun _ => S.grading.unit_mem
      inElem := fun _ _ => 1
      inElem_eq := fun c i => ⟨Path.refl x, fun s => ⟨by
          have hi := Γ.portPlace_mem ⟨c, i⟩
          exact Γ.coupon_notMem c
            ⟨⟨by nlinarith [s.2.1, s.2.2, hi.1], by nlinarith [s.2.1, s.2.2, hi.2]⟩,
              ⟨by linarith [s.2.2], by linarith [s.2.1]⟩, by norm_num, by norm_num⟩ one_ne_zero,
          rfl⟩,
        by simp [mk_refl_eq_one]⟩
      outElem := fun _ _ => 1
      outElem_eq := fun c j => ⟨x, Path.refl x, Path.refl x,
        fun s => ⟨by
          have hj := Γ.portPlace_mem ⟨c, j⟩
          exact Γ.coupon_notMem c
            ⟨⟨by nlinarith [s.2.1, s.2.2, hj.1], by nlinarith [s.2.1, s.2.2, hj.2]⟩,
              ⟨by linarith [s.2.1], by linarith [s.2.2]⟩, by norm_num, by norm_num⟩ one_ne_zero,
          rfl⟩,
        fun s => ⟨Γ.arc_notMem _
          ⟨⟨by norm_num, by norm_num⟩, ⟨s.2.1, s.2.2⟩, by norm_num, by norm_num⟩ one_ne_zero,
          rfl⟩,
        by simp [mk_refl_eq_one]⟩
      hom := fun _ => 0 }

/-- **The graph with bands lifts to space along the empty link.** -/
theorem nonempty_graphLift_bandedGraph (B : LoopBands L) :
    ∃ L' : GraphLift (trivialFilling S φ (bandedGraph B)), L'.components = 0 ∧
      (∀ c, L'.coupon c = bandedCoupon B (finSumFinEquiv.symm c)) ∧
      ∀ a, L'.arc a = bandedArc B (bandedArcEquiv P L.components a) := by
  refine ⟨{
    components := 0
    link := spaceEmptyLink
    tube := sphereTube
    surgery := sphereSurgery
    isSurgeryMap := isSurgeryMap_sphereSurgery
    coupon := fun c => bandedCoupon B (finSumFinEquiv.symm c)
    arc := fun a => bandedArc B (bandedArcEquiv P L.components a)
    isSpaceBox_coupon := fun c => ?_
    isSpaceBox_arc := fun a => ?_
    coupon_eq := fun c => Eventually.of_forall fun q => ⟨fun i => i.elim0, rfl⟩
    arc_eq := fun a => Eventually.of_forall fun q => ⟨fun i => i.elim0, rfl⟩ },
    rfl, fun _ => rfl, fun _ => rfl⟩
  · rcases finSumFinEquiv.symm c with d | b
    · exact L.isSpaceBox_coupon d
    · exact B.isSpaceBox_coupon b
  · rcases bandedArcEquiv P L.components a with d | b
    · exact L.isSpaceBox_arc d
    · exact B.isSpaceBox_arc b

end ShortProofs.SurgeryHQFT

end
