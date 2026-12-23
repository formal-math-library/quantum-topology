/-
The outer circle of a pair of pants in a disc with holes.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.NodeMap

/-!
# The outer circle of a node

Of the three circles of a node of a bracketing one is joined to the outer circle of the disc outside
the node.  So a homeomorphism which fixes the outside of the disc and carries a node onto a node
carries the outer circle to the outer circle.

## Main result

* `AdditionalLemmas.Lego.two_le_norm_of_image_nodeRegion`
-/

open Metric Set Surface BordismPresentation.GenusZero

noncomputable section

namespace AdditionalLemmas.Lego

variable {k : ℕ} {t t' : Bracketing Unit} {x x' : ℕ × ℕ × ℕ}

/-- Larger blocks have larger circles. -/
theorem nodeRadius_mono {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) : nodeRadius m ≤ nodeRadius n := by
  rcases h.eq_or_lt with rfl | h
  · rfl
  · have := norm_nodeCentre_sub_add_lt (k := 0) (s := 0) (s' := 0) hm h le_rfl (by omega)
    linarith [norm_nonneg (nodeCentre 0 0 m - nodeCentre 0 0 n)]

/-- **The outer circle of a node.**  If a homeomorphism which fixes the outside of the disc carries
one node onto another, then the lowest point of the outer circle of the first one does not go to a
circle of a hole of the second one. -/
theorem two_le_norm_of_image_nodeRegion {u : ℂ ≃ₜ ℂ} (hu : ∀ z, nodeRadius k ≤ ‖z‖ → u z = z)
    (ht : size t = k) (hx : x ∈ pieces 0 t) (ht' : size t' = k) (hx' : x' ∈ pieces 0 t')
    (h : u '' nodeRegion k x' = nodeRegion k x) {w : ℂ}
    (hw : nodeMap k x.1 x.2.1 x.2.2 w = u (nodePoint k x')) : 2 ≤ ‖w‖ := by
  obtain ⟨hp, hq, -, hxk⟩ := mem_pieces hx
  obtain ⟨hp', hq', -, hxk'⟩ := mem_pieces hx'
  rw [ht] at hxk
  rw [ht'] at hxk'
  rw [← (norm_nodeMap_sub_outer (k := k) (s := x.1) hp hq w).1, hw]
  set c := nodeCentre k x.1 (x.2.1 + x.2.2) with hc
  set r := nodeRadius (x.2.1 + x.2.2) with hr
  set o : ℂ := -nodeRadius k * Complex.I with ho
  have hR : 0 < nodeRadius k := nodeRadius_pos (by omega)
  have hon : ‖o‖ = nodeRadius k := by
    rw [ho, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
  have him : ∀ (s m : ℕ), (nodeCentre k s m).im = 0 := fun s m => Complex.ofReal_im _
  have hle : ∀ {z : ℂ} {s m : ℕ}, ‖z - nodeCentre k s m‖ < nodeRadius m → -nodeRadius m < z.im :=
    fun {z s m} hz => by
      have := (Complex.abs_im_le_norm _).trans_lt hz
      rw [Complex.sub_im, him, sub_zero] at this
      exact (abs_lt.1 this).1
  -- the way from the lowest point to the outer circle misses the node
  have hseg : ∀ z ∈ segment ℝ (nodePoint k x') o, z ∉ nodeRegion k x' := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩ hz
    have h1 := hle (mem_ball_iff_norm.1 hz.1)
    have h2 := nodeRadius_mono (m := x'.2.1 + x'.2.2) (by omega) (show _ ≤ k by omega)
    have h3 : (a • nodePoint k x' + b • o : ℂ).im =
        -(a * nodeRadius (x'.2.1 + x'.2.2) + b * nodeRadius k) := by
      simp [nodePoint, ho, him]
      ring
    rw [h3] at h1
    nlinarith
  have hcov : u '' segment ℝ (nodePoint k x') o ⊆
      (ball c r)ᶜ ∪ (closedBall (nodeCentre k x.1 x.2.1) (nodeRadius x.2.1) ∪
        closedBall (nodeCentre k (x.1 + x.2.1) x.2.2) (nodeRadius x.2.2)) := by
    rintro _ ⟨z, hz, rfl⟩
    by_contra hn
    rw [mem_union, not_or, notMem_compl_iff] at hn
    have h1 : u z ∈ u '' nodeRegion k x' := h ▸ hn
    exact hseg z hz (u.injective.mem_set_image.1 h1)
  have hpre : IsPreconnected (u '' segment ℝ (nodePoint k x') o) :=
    (convex_segment _ _).isPreconnected.image _ u.continuous.continuousOn
  have hdisj : ∀ z, z ∈ closedBall (nodeCentre k x.1 x.2.1) (nodeRadius x.2.1) ∪
      closedBall (nodeCentre k (x.1 + x.2.1) x.2.2) (nodeRadius x.2.2) → z ∈ ball c r := by
    have key : ∀ {s m : ℕ}, 1 ≤ m → m < x.2.1 + x.2.2 → x.1 ≤ s → s + m ≤ x.1 + (x.2.1 + x.2.2) →
        ∀ z ∈ closedBall (nodeCentre k s m) (nodeRadius m), z ∈ ball c r := by
      intro s m h1 h2 h3 h4 z hz
      have h5 := norm_nodeCentre_sub_add_lt (k := k) h1 h2 h3 h4
      rw [mem_closedBall_iff_norm] at hz
      rw [mem_ball_iff_norm]
      have := norm_add_le (z - nodeCentre k s m) (nodeCentre k s m - c)
      rw [sub_add_sub_cancel] at this
      linarith
    rintro z (hz | hz)
    · exact key hp (by omega) le_rfl (by omega) z hz
    · exact key hq (by omega) (by omega) (by omega) z hz
  have hout : o ∈ (ball c r)ᶜ := fun hm => by
    have h1 := hle (mem_ball_iff_norm.1 hm)
    have h2 := nodeRadius_mono (m := x.2.1 + x.2.2) (by omega) (show _ ≤ k by omega)
    rw [ho] at h1
    simp at h1
    linarith
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre _ _ isOpen_ball.isClosed_compl
    (isClosed_closedBall.union isClosed_closedBall) hcov (by
      rw [eq_empty_iff_forall_notMem]
      exact fun z hz => hz.2.1 (hdisj z hz.2.2)) with hs | hs
  · have := hs (mem_image_of_mem u (left_mem_segment ℝ _ o))
    rwa [mem_compl_iff, mem_ball_iff_norm, not_lt] at this
  · have := hs (mem_image_of_mem u (right_mem_segment ℝ _ o))
    rw [hu o hon.ge] at this
    exact absurd (hdisj o this) hout

end AdditionalLemmas.Lego
