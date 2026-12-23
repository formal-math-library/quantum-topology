/-
A domain which does not jump across two added circles.
-/
import Canon.Lemmas.FloerAnalysis.MOV.DomainJump

/-!
# A domain does not jump across two added circles

Let two closed connected sets `A`, `B` be added to a closed set `O` of curves.  If a function is
split along `A` and along `B` against the other curves, as a domain is that has no corner there,
and is constant near one point of `A ∩ B`, then near every point off `O` it has one value off all
the curves.  Near the crossing of an added pair of circles two opposite quarters lie in regions
with basepoints, so a domain without negative coefficients and without corner there vanishes near
that crossing.

## Main results

* `FloerAnalysis.BP.eventually_const_of_split`: one value near every point off the old curves.
-/

open Set Filter Topology Metric

namespace FloerAnalysis.BP

variable {X : Type*} [TopologicalSpace X] {A B O : Set X} {φ : X → ℤ}

/-- At a point of `A` off the other set a removable function has one value nearby. -/
theorem exists_eventually_eq_of_isRemovable {p : X} (hB : IsClosed B) (hp : p ∉ B)
    (h : IsRemovable A B φ p) : ∃ c, ∀ᶠ q in 𝓝 p, q ∈ (A ∪ B)ᶜ → φ q = c := by
  obtain ⟨V, hV, hpV, g, hg, hφ⟩ := h
  have hmem : V \ B ∈ 𝓝 p := (hV.sdiff hB).mem_nhds ⟨hpV, hp⟩
  refine ⟨g p, ?_⟩
  filter_upwards [((hg.continuousAt hmem).eventually ((isOpen_discrete {g p}).mem_nhds rfl)),
    hV.mem_nhds hpV] with q hq hqV hqU
  exact (hφ q ⟨hqV, hqU⟩).trans hq

/-- A function that is removable across both sets at a common point off the old curves has one
value near it. -/
theorem exists_eventually_eq_of_isRemovable_both {p : X} (hO : IsClosed O) (hpA : p ∈ A)
    (hpO : p ∉ O) (hax : HasAxisCharts A (B ∪ O)) (hA : IsRemovable A (B ∪ O) φ p)
    (hB : IsRemovable B (A ∪ O) φ p) :
    ∃ c, ∀ᶠ q in 𝓝 p, q ∈ (A ∪ B ∪ O)ᶜ → φ q = c := by
  obtain ⟨e, het, he0, heAB⟩ := hax p hpA
  obtain ⟨V, hV, hpV, g, hg, hφ⟩ := hA
  obtain ⟨V', hV', hpV', g', hg', hφ'⟩ := hB
  have h0 : (0 : ℂ) ∈ e.target := by simp [het]
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 (inter_mem ((e.continuousAt_symm h0).preimage_mem_nhds
    (inter_mem (hV.mem_nhds (he0 ▸ hpV)) (inter_mem (hV'.mem_nhds (he0 ▸ hpV'))
      (hO.isOpen_compl.mem_nhds (he0 ▸ hpO))))) (ball_mem_nhds (0 : ℂ) one_pos))
  have hcont : ContinuousOn e.symm (ball 0 r) := e.symm.continuousOn.mono fun w hw => by
    rw [e.symm_source, het]
    exact (hrV hw).2
  -- off the axes the three sets are avoided
  have hA0 : ∀ z ∈ ball (0 : ℂ) r, z.im ≠ 0 → e.symm z ∉ A := fun z hz hne h =>
    hne ((heAB z (hrV hz).2).1.1 h)
  have hB0 : ∀ z ∈ ball (0 : ℂ) r, z.re ≠ 0 → e.symm z ∉ B ∪ O := fun z hz hne h =>
    hne ((heAB z (hrV hz).2).2 h)
  -- the values of the two extensions on the half discs
  have hg'c : ∀ H : Set ℂ, Convex ℝ H → H ⊆ ball 0 r → (∀ z ∈ H, z.im ≠ 0) →
      ∀ z ∈ H, ∀ z' ∈ H, g' (e.symm z) = g' (e.symm z') := by
    intro H hH hHr hne z hz z' hz'
    refine eq_of_continuousOn_of_isPreconnected hg' (hH.isPreconnected.image _ (hcont.mono hHr)) ?_
      (mem_image_of_mem _ hz) (mem_image_of_mem _ hz')
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(hrV (hHr hw)).1.2.1,
      fun h => h.elim (hA0 w (hHr hw) (hne w hw)) (hrV (hHr hw)).1.2.2⟩
  have hgc : ∀ z ∈ ball (0 : ℂ) r ∩ {z | 0 < z.re}, ∀ z' ∈ ball (0 : ℂ) r ∩ {z | 0 < z.re},
      g (e.symm z) = g (e.symm z') := by
    intro z hz z' hz'
    refine eq_of_continuousOn_of_isPreconnected hg
      (((convex_ball _ _).inter (convex_halfSpace_re_gt 0)).isPreconnected.image _
        (hcont.mono inter_subset_left)) ?_ (mem_image_of_mem _ hz) (mem_image_of_mem _ hz')
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(hrV hw.1).1.1, hB0 w hw.1 (ne_of_gt hw.2)⟩
  set zp : ℂ := ⟨r / 4, r / 4⟩ with hzp
  set zm : ℂ := ⟨r / 4, -(r / 4)⟩ with hzm
  have hzb : ∀ t : ℝ, |t| = r / 4 → (⟨r / 4, t⟩ : ℂ) ∈ ball (0 : ℂ) r := fun t ht => by
    rw [mem_ball_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only
    rw [ht, abs_of_pos (by linarith)]
    linarith
  have hzpb : zp ∈ ball (0 : ℂ) r := hzb _ (abs_of_pos (by linarith))
  have hzmb : zm ∈ ball (0 : ℂ) r := hzb _ (by rw [abs_neg, abs_of_pos (by linarith)])
  have hoff : ∀ z ∈ ball (0 : ℂ) r, z.im ≠ 0 → z.re ≠ 0 → e.symm z ∈ (A ∪ B ∪ O)ᶜ := by
    intro z hz him hre h
    rw [mem_union, mem_union] at h
    rcases h with (h | h) | h
    · exact hA0 z hz him h
    · exact hB0 z hz hre (Or.inl h)
    · exact hB0 z hz hre (Or.inr h)
  have hU₁ : ∀ {q : X}, q ∈ (A ∪ B ∪ O)ᶜ → q ∉ A ∪ (B ∪ O) := fun h => by
    rwa [← union_assoc]
  have hU₂ : ∀ {q : X}, q ∈ (A ∪ B ∪ O)ᶜ → q ∉ B ∪ (A ∪ O) := fun h => by
    rwa [← union_assoc, union_comm B A]
  have hφg : ∀ z ∈ ball (0 : ℂ) r, e.symm z ∈ (A ∪ B ∪ O)ᶜ → φ (e.symm z) = g (e.symm z) ∧
      φ (e.symm z) = g' (e.symm z) := fun z hz h =>
    ⟨hφ _ ⟨(hrV hz).1.1, hU₁ h⟩, hφ' _ ⟨(hrV hz).1.2.1, hU₂ h⟩⟩
  have hzpo := hoff zp hzpb (by simp [hzp, hr.ne']) (by simp [hzp, hr.ne'])
  have hzmo := hoff zm hzmb (by simp [hzm, hr.ne']) (by simp [hzm, hr.ne'])
  have hmid : g' (e.symm zp) = g' (e.symm zm) := by
    rw [← (hφg zp hzpb hzpo).2, ← (hφg zm hzmb hzmo).2, (hφg zp hzpb hzpo).1,
      (hφg zm hzmb hzmo).1]
    exact hgc zp ⟨hzpb, show 0 < zp.re by simp [hzp, hr]⟩ zm
      ⟨hzmb, show 0 < zm.re by simp [hzm, hr]⟩
  refine ⟨g' (e.symm zp), ?_⟩
  have hnb : e.source ∩ e ⁻¹' ball 0 r ∈ 𝓝 p := by
    refine (e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨he0 ▸ e.map_target h0, ?_⟩
    rw [mem_preimage, ← he0, e.right_inv h0]
    exact mem_ball_self hr
  filter_upwards [hnb] with q ⟨hqs, hqr⟩ hqU
  have him : (e q).im ≠ 0 := fun h => by
    have := (heAB (e q) (hrV hqr).2).1.2 h
    rw [e.left_inv hqs] at this
    exact hqU (Or.inl (Or.inl this))
  rw [← e.left_inv hqs, (hφg (e q) hqr (by rwa [e.left_inv hqs])).2]
  rcases him.lt_or_gt with hlt | hgt
  · rw [hmid]
    exact hg'c _ ((convex_ball _ _).inter (convex_halfSpace_im_lt 0)) inter_subset_left
      (fun z hz => ne_of_lt hz.2) _ ⟨hqr, hlt⟩ _ ⟨hzmb, show zm.im < 0 by simp [hzm, hr]⟩
  · exact hg'c _ ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)) inter_subset_left
      (fun z hz => ne_of_gt hz.2) _ ⟨hqr, hgt⟩ _ ⟨hzpb, show 0 < zp.im by simp [hzp, hr]⟩

/-- A function split along two connected closed sets added to the curves `O`, and with one value
near one of their common points, has one value near each point off `O`. -/
theorem eventually_const_of_split (hA : IsClosed A) (hB : IsClosed B) (hO : IsClosed O)
    (hAc : IsPreconnected A) (hBc : IsPreconnected B) (hsA : IsSplit A (B ∪ O) φ)
    (hsB : IsSplit B (A ∪ O) φ) (haxA : HasAxisCharts A (B ∪ O))
    (haxB : HasAxisCharts B (A ∪ O)) {x : X} (hxA : x ∈ A) (hxB : x ∈ B)
    (hx : ∃ c, ∀ᶠ q in 𝓝 x, q ∈ (A ∪ B ∪ O)ᶜ → φ q = c) :
    ∀ p ∈ Oᶜ, ∃ c, ∀ᶠ q in 𝓝 p, q ∈ (A ∪ B ∪ O)ᶜ → φ q = c := by
  have hrem : ∀ {P Q : Set X}, P ∪ Q = A ∪ B ∪ O → IsRemovable P Q φ x := by
    intro P Q hPQ
    obtain ⟨c, hc⟩ := hx
    obtain ⟨V, hVs, hV, hxV⟩ := mem_nhds_iff.1 hc
    exact ⟨V, hV, hxV, fun _ => c, continuousOn_const, fun q hq => hVs hq.1 (hPQ ▸ hq.2)⟩
  have heA : A ∪ (B ∪ O) = A ∪ B ∪ O := (union_assoc A B O).symm
  have heB : B ∪ (A ∪ O) = A ∪ B ∪ O := by rw [← union_assoc, union_comm B A]
  have hremA := isRemovable_of_isPreconnected hsA (hB.union hO) haxA hAc Subset.rfl hxA (hrem heA)
  have hremB := isRemovable_of_isPreconnected hsB (hA.union hO) haxB hBc Subset.rfl hxB (hrem heB)
  intro p hp
  by_cases hpA : p ∈ A
  · by_cases hpB : p ∈ B
    · exact exists_eventually_eq_of_isRemovable_both hO hpA hp haxA (hremA p hpA) (hremB p hpB)
    · obtain ⟨c, hc⟩ := exists_eventually_eq_of_isRemovable (hB.union hO)
        (fun h => h.elim hpB hp) (hremA p hpA)
      exact ⟨c, hc.mono fun q hq hqU => hq (heA.symm ▸ hqU)⟩
  · by_cases hpB : p ∈ B
    · obtain ⟨c, hc⟩ := exists_eventually_eq_of_isRemovable (hA.union hO)
        (fun h => h.elim hpA hp) (hremB p hpB)
      exact ⟨c, hc.mono fun q hq hqU => hq (heB.symm ▸ hqU)⟩
    · have hmem : (A ∪ B ∪ O)ᶜ ∈ 𝓝 p := (((hA.union hB).union hO).isOpen_compl).mem_nhds
        fun h => h.elim (fun h => h.elim hpA hpB) hp
      have hc : ContinuousAt φ p := by
        rw [← heA] at hmem
        exact hsA.continuousOn.continuousAt hmem
      exact ⟨φ p, (hc.eventually ((isOpen_discrete {φ p}).mem_nhds rfl)).mono fun q hq _ => hq⟩

end FloerAnalysis.BP
