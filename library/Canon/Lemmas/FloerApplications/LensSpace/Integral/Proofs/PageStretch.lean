/-
The disc left of a page cut by open bands about the arcs.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Disc
import Canon.Lemmas.FloerApplications.Contact.Diagram.PageCut

/-!
# The page off the bands of a basis of arcs is a closed disc

A page cut identifies the two sides over each arc, and each half of a strip about the arc lifts
to the cut disc beside one of them.  Stretching each lifted half over its part at height at least
`η` embeds the closed disc in the page, onto the page off the open bands of height `η`.

## Main results

* `FarFloer.LensSpace.exists_isPageCut_comp`: page cuts are carried by embeddings of the page.
* `FarFloer.LensSpace.exists_cutHalves`: the lifted halves of the strips.
* `FarFloer.LensSpace.exists_stretchedDisc`: the embedded closed disc.
-/

open Set Metric Function Topology
open FarFloer.Contact FarFloer.Contact.BandedDisc

noncomputable section

namespace FarFloer.LensSpace

/-- The sign of a half of a strip. -/
def halfSign : Bool → ℝ
  | true => 1
  | false => -1

@[simp] theorem halfSign_mul_self (b : Bool) : halfSign b * halfSign b = 1 := by
  cases b <;> simp [halfSign]

/-- The sign of the other half is opposite. -/
theorem halfSign_mul_not (b : Bool) (u : ℝ) : halfSign (!b) * u = -(halfSign b * u) := by
  cases b <;> simp [halfSign]

variable {M : Type*} [TopologicalSpace M] [T2Space M] {κ : Type*} [Finite κ] {B : Set M}
  {π : M → ℂ} {Q : ℂ → M} {a : κ × Bool → ℝ → ℂ} {F : κ → ℝ × ℝ → M}

omit [T2Space M] [Finite κ] in
/-- The arcs of a page cut are injective and meet the binding in their ends alone. -/
theorem arc_injOn_and_mem_iff {α : κ → ℝ → M} (h : IsPageCut B π Q a α) (i : κ) :
    InjOn (α i) (Icc (-1) 1) ∧ ∀ s ∈ Icc (-1 : ℝ) 1, α i s ∈ B ↔ |s| = 1 := by
  refine ⟨fun s hs t ht e => ?_, fun s hs => ?_⟩
  · rcases h.eq_or_of_apply_eq (h.side_mem_closedBall (i, true) hs)
      (h.side_mem_closedBall (i, true) ht)
      (by rw [h.apply_side i true s hs, h.apply_side i true t ht, e])
      with e' | ⟨j, b, u, hu, e1, e2⟩
    · exact h.injOn_side _ hs ht e'
    · have h1 : ((i, true) : κ × Bool) = (j, b) := by
        by_contra hne
        exact Set.disjoint_left.1 (h.disjoint_side hne) ⟨s, hs, rfl⟩ ⟨u, hu, e1.symm⟩
      have h2 : ((i, true) : κ × Bool) = (j, !b) := by
        by_contra hne
        exact Set.disjoint_left.1 (h.disjoint_side hne) ⟨t, ht, rfl⟩ ⟨u, hu, e2.symm⟩
      rw [h1] at h2
      simp at h2
  · rw [← h.apply_side i true s hs, h.mem_iff (h.side_mem_closedBall _ hs), h.norm_side _ s hs]
    constructor
    · rintro ⟨-, hn⟩
      by_contra hne
      exact hn (i, true) ⟨s, abs_lt.1 (lt_of_le_of_ne (abs_le.2 hs) hne), rfl⟩
    · refine fun hs1 => ⟨rfl, fun p ⟨t, ht, e⟩ => ?_⟩
      obtain rfl : p = (i, true) := by
        by_contra hne
        exact Set.disjoint_left.1 (h.disjoint_side hne) ⟨t, Ioo_subset_Icc_self ht, e⟩ ⟨s, hs, rfl⟩
      rw [h.injOn_side _ hs (Ioo_subset_Icc_self ht) e.symm] at hs1
      exact (abs_lt.2 ht).ne hs1

omit [Finite κ] in
/-- **A page cut is carried by an embedding of the page**, the arcs being parametrised anew. -/
theorem exists_isPageCut_comp {α α' : κ → ℝ → M} (h : IsPageCut B π Q a α) {ρ : M → M}
    {B' : Set M} {π' : M → ℂ} (hρ : ContinuousOn ρ (B ∪ {q | π q = -1}))
    (hρi : InjOn ρ (B ∪ {q | π q = -1}))
    (himg : ρ '' (B ∪ {q | π q = -1}) = B' ∪ {q | π' q = -1})
    (hρB : ∀ q ∈ B ∪ {q | π q = -1}, ρ q ∈ B' ↔ q ∈ B)
    (hα' : ∀ i, ContinuousOn (α' i) (Icc (-1) 1)) (hα'i : ∀ i, InjOn (α' i) (Icc (-1) 1))
    (hα : ∀ i, α' i '' Icc (-1) 1 = ρ '' (α i '' Icc (-1) 1))
    (hα'B : ∀ i, ∀ s ∈ Icc (-1 : ℝ) 1, α' i s ∈ B' ↔ |s| = 1) :
    ∃ a', IsPageCut B' π' (ρ ∘ Q) a' α' := by
  set I : Set ℝ := Icc (-1) 1
  have hαK : ∀ i, MapsTo (α i) I (B ∪ {q | π q = -1}) := fun i s hs => by
    rw [← h.apply_side i true s hs]
    exact h.image_eq.le (mem_image_of_mem Q (h.side_mem_closedBall _ hs))
  have hαc : ∀ i, ContinuousOn (α i) I := fun i =>
    (h.continuousOn.comp (h.continuousOn_side (i, true)) fun s hs =>
      h.side_mem_closedBall _ hs).congr fun s hs => (h.apply_side i true s hs).symm
  have hinj : ∀ i, InjOn (ρ ∘ α i) I := fun i =>
    hρi.comp (arc_injOn_and_mem_iff h i).1 (hαK i)
  set g : κ → ℝ → ℝ := fun i s => invFunOn (ρ ∘ α i) I (α' i s)
  have hmem : ∀ i, ∀ s ∈ I, α' i s ∈ (ρ ∘ α i) '' I := fun i s hs => by
    rw [image_comp, ← hα]
    exact mem_image_of_mem _ hs
  have hg : ∀ i, MapsTo (g i) I I := fun i s hs => invFunOn_mem (hmem i s hs)
  have hge : ∀ i, ∀ s ∈ I, ρ (α i (g i s)) = α' i s := fun i s hs => invFunOn_eq (hmem i s hs)
  have hgi : ∀ i, InjOn (g i) I := fun i s hs t ht e =>
    hα'i i hs ht (by rw [← hge i s hs, ← hge i t ht, e])
  have hgs : ∀ i, SurjOn (g i) I I := fun i t ht => by
    obtain ⟨s, hs, e⟩ := (hα i).ge (mem_image_of_mem ρ (mem_image_of_mem (α i) ht))
    exact ⟨s, hs, hinj i (hg i hs) ht ((hge i s hs).trans e)⟩
  have habs : ∀ i, ∀ s ∈ I, |g i s| = 1 ↔ |s| = 1 := fun i s hs => by
    rw [← hα'B i s hs, ← hge i s hs, hρB _ (hαK i (hg i hs)),
      (arc_injOn_and_mem_iff h i).2 _ (hg i hs)]
  have hgo : ∀ i, g i '' Ioo (-1) 1 = Ioo (-1) 1 := fun i => by
    refine subset_antisymm ?_ fun t ht => ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact abs_lt.1 (lt_of_le_of_ne (abs_le.2 (hg i (Ioo_subset_Icc_self hs))) fun e =>
        (abs_lt.2 hs).ne ((habs i s (Ioo_subset_Icc_self hs)).1 e))
    · obtain ⟨s, hs, rfl⟩ := hgs i (Ioo_subset_Icc_self ht)
      exact ⟨s, abs_lt.1 (lt_of_le_of_ne (abs_le.2 hs) fun e =>
        (abs_lt.2 ht).ne ((habs i s hs).2 e)), rfl⟩
  have hgI : ∀ i, g i '' I = I := fun i => (hgs i).image_eq_of_mapsTo (hg i)
  refine ⟨fun p s => a p (g p.1 s), hρ.comp h.continuousOn ?_, ?_, fun p => ?_, fun p => ?_,
    fun p s hs => h.norm_side p _ (hg p.1 hs), ?_, fun i b s hs => ?_, fun {x y} hx hy e => ?_,
    fun {x} hx => ?_⟩
  · exact fun x hx => h.image_eq.le (mem_image_of_mem Q hx)
  · rw [image_comp, h.image_eq, himg]
  · refine (h.continuousOn_side p).comp ?_ (hg p.1)
    refine (continuousOn_image_of_comp (g := invFunOn (ρ ∘ α p.1) I) isCompact_Icc
      (hρ.comp (hαc p.1) (hαK p.1)) (continuousOn_id.congr fun t ht => ?_)).comp (hα' p.1)
      (hmem p.1)
    exact hinj p.1 (invFunOn_mem ⟨t, ht, rfl⟩) ht (invFunOn_eq ⟨t, ht, rfl⟩)
  · exact (h.injOn_side p).comp (hgi p.1) (hg p.1)
  · intro p q hne
    show Disjoint ((a p ∘ g p.1) '' I) ((a q ∘ g q.1) '' I)
    rw [image_comp, image_comp, hgI, hgI]
    exact h.disjoint_side hne
  · exact (congrArg ρ (h.apply_side i b _ (hg i hs))).trans (hge i s hs)
  · refine (h.eq_or_of_apply_eq hx hy (hρi (h.image_eq.le (mem_image_of_mem Q hx))
      (h.image_eq.le (mem_image_of_mem Q hy)) e)).imp_right ?_
    rintro ⟨i, b, t, ht, e1, e2⟩
    obtain ⟨s, hs, rfl⟩ := hgs i ht
    exact ⟨i, b, s, hs, e1, e2⟩
  · rw [comp_apply, hρB _ (h.image_eq.le (mem_image_of_mem Q hx)), h.mem_iff hx]
    refine and_congr_right fun _ => forall_congr' fun p => not_congr ?_
    show _ ↔ x ∈ (a p ∘ g p.1) '' Ioo (-1) 1
    rw [image_comp, hgo]

variable (hQ : IsPageCut B π Q a fun i σ => F i ((σ + 1) / 2, 0))
  (hF : ∀ i, ContinuousOn (F i) (Icc 0 1 ×ˢ Icc (-1) 1))
  (hinj : ∀ {i j p q}, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 → q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 →
    F i p = F j q → i = j ∧ p = q)
  (hK : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F i p ∈ B ∪ {q | π q = -1})
  (hopen : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, ∃ V, IsOpen V ∧ F i p ∈ V ∧
    V ∩ (B ∪ {q | π q = -1}) ⊆ F i '' (Icc 0 1 ×ˢ Ioo (-1) 1))

include hQ hF hinj hK hopen

omit [Finite κ] in
/-- **The lifted halves.**  The half of each strip on either side of its arc lifts to a closed set
of the cut disc; the halves over different strips and on different sides are disjoint, cover all
points over the strips, and have one point over each point of the half. -/
theorem exists_cutHalves : ∃ P : κ × Bool → Set ℂ,
    (∀ k, IsClosed (P k) ∧ P k ⊆ closedBall 0 1) ∧
    (∀ k, ∀ x ∈ P k, ∃ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      0 ≤ halfSign k.2 * p.2 ∧ Q x = F k.1 p) ∧
    (Pairwise fun k l => Disjoint (P k) (P l)) ∧
    (∀ i, ∀ x ∈ closedBall (0 : ℂ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      Q x = F i p → ∃ b, x ∈ P (i, b)) ∧
    (∀ k, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, 0 ≤ halfSign k.2 * p.2 →
      ∃ x ∈ P k, Q x = F k.1 p) ∧
    ∀ k, ∀ x ∈ P k, ∀ y ∈ P k, Q x = Q y → x = y := by
  set box : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 with hbox
  let S : κ × Bool → Set ℂ := fun k =>
    {x ∈ closedBall (0 : ℂ) 1 | ∃ p ∈ box, 0 < halfSign k.2 * p.2 ∧ Q x = F k.1 p}
  have hPb : ∀ k, closure (S k) ⊆ closedBall 0 1 := fun k =>
    closure_minimal (fun x hx => hx.1) isClosed_closedBall
  have hboxc : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hPF : ∀ k, ∀ x ∈ closure (S k), ∃ p ∈ box, 0 ≤ halfSign k.2 * p.2 ∧ Q x = F k.1 p := by
    intro k x hx
    have hC : IsClosed (F k.1 '' (box ∩ {p | 0 ≤ halfSign k.2 * p.2})) :=
      ((hboxc.inter_right (isClosed_le continuous_const (continuous_const.mul
        continuous_snd))).image_of_continuousOn ((hF k.1).mono inter_subset_left)).isClosed
    have hm := (hQ.continuousOn.mono (hPb k)).image_closure
    obtain ⟨p, ⟨hp, hpu⟩, hpx⟩ := closure_minimal (by
      rintro _ ⟨y, ⟨-, p, hp, hpu, e⟩, rfl⟩
      exact ⟨p, ⟨hp, hpu.le⟩, e.symm⟩) hC (hm (mem_image_of_mem Q hx))
    exact ⟨p, hp, hpu, hpx.symm⟩
  -- every point of a closed half has a lift
  have hex : ∀ k, ∀ p ∈ box, 0 ≤ halfSign k.2 * p.2 → ∃ x ∈ closure (S k), Q x = F k.1 p := by
    intro k p hp hpu
    have hC : IsClosed (box ∩ F k.1 ⁻¹' (Q '' closure (S k))) :=
      (hF k.1).preimage_isClosed_of_isClosed hboxc.isClosed
        (IsCompact.image_of_continuousOn
          ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (hPb k))
          (hQ.continuousOn.mono (hPb k))).isClosed
    have hsub : ∀ r ∈ box, 0 < halfSign k.2 * r.2 → r ∈ box ∩ F k.1 ⁻¹' (Q '' closure (S k)) := by
      intro r hr hru
      obtain ⟨x, hx, e⟩ := hQ.image_eq.ge (hK k.1 r hr)
      exact ⟨hr, x, subset_closure ⟨hx, r, hr, hru, e⟩, e⟩
    have hlim : Filter.Tendsto (fun t : ℝ => (p.1, (1 - t) * p.2 + t * halfSign k.2))
        (𝓝[>] 0) (𝓝 p) := by
      refine Filter.Tendsto.mono_left (Continuous.tendsto' ?_ 0 p (by simp)) nhdsWithin_le_nhds
      fun_prop
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (p.1, (1 - t) * p.2 + t * halfSign k.2) ∈
        box ∩ F k.1 ⁻¹' (Q '' closure (S k)) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      refine hsub _ ⟨hp.1, ?_⟩ ?_
      · obtain ⟨h1, h2⟩ := hp.2
        cases k.2 <;> simp only [halfSign] <;> constructor <;> nlinarith [ht.1, ht.2]
      · simp only [mul_add, mul_left_comm (halfSign k.2), halfSign_mul_self]
        nlinarith [ht.1, ht.2]
    obtain ⟨-, x, hx, e⟩ := hC.mem_of_tendsto hlim hev
    exact ⟨x, hx, e⟩
  -- the halves are disjoint
  have hdisj : ∀ i b x, x ∈ closure (S (i, b)) → x ∉ closure (S (i, !b)) := by
    intro i b x hx hx'
    obtain ⟨p, hp, hpu, hpx⟩ := hPF _ x hx
    obtain ⟨q, hq, hqu, hqx⟩ := hPF _ x hx'
    obtain ⟨-, rfl⟩ := hinj hp hq (hpx.symm.trans hqx)
    have hp0 : halfSign b * p.2 = 0 := by
      rw [halfSign_mul_not] at hqu
      linarith
    have hp2 : p.2 = 0 := by
      have := congrArg (halfSign b * ·) hp0
      simpa [← mul_assoc] using this
    obtain ⟨V, hV, hxV, hVK⟩ := hopen i p ⟨hp.1, by rw [hp2]; norm_num⟩
    have hxb := hPb _ hx
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhdsWithin_iff.1
      ((hQ.continuousOn x hxb).preimage_mem_nhdsWithin (hV.mem_nhds (show Q x ∈ V from hpx ▸ hxV)))
    have hsub : ∀ y ∈ ball x r ∩ closedBall 0 1, Q y ∈ F i '' box := fun y hy =>
      image_mono (Set.prod_mono Subset.rfl Ioo_subset_Icc_self)
        (hVK ⟨hrV hy, hQ.image_eq.le (mem_image_of_mem Q hy.2)⟩)
    set f : ℂ → ℝ := fun y => halfSign b * (invFunOn (F i) box (Q y)).2 with hf
    have hfQ : ∀ {y : ℂ} {q}, q ∈ box → Q y = F i q → f y = halfSign b * q.2 := fun {y q} hq e => by
      have := invFunOn_eq (f := F i) (s := box) ⟨q, hq, rfl⟩
      have h' := hinj (invFunOn_mem (f := F i) (s := box) ⟨q, hq, rfl⟩) hq this
      rw [hf]
      simp only [e, h'.2]
    have hfc : ContinuousOn f (ball x r ∩ closedBall 0 1) := by
      refine continuousOn_const.mul (continuous_snd.comp_continuousOn
        ((continuousOn_image_of_comp (g := invFunOn (F i) box) hboxc (hF i) ?_).comp
          (hQ.continuousOn.mono inter_subset_right) hsub))
      refine continuousOn_id.congr fun q hq => ?_
      exact (hinj (invFunOn_mem (f := F i) (s := box) ⟨q, hq, rfl⟩) hq
        (invFunOn_eq (f := F i) (s := box) ⟨q, hq, rfl⟩)).2
    set W := ball x r ∩ ball (0 : ℂ) 1
    have hW : IsPreconnected W := ((convex_ball x r).inter (convex_ball 0 1)).isPreconnected
    have hne : ∀ y ∈ W, f y ≠ 0 := fun y hy h0 => by
      obtain ⟨q, hq, e⟩ := hsub y ⟨hy.1, ball_subset_closedBall hy.2⟩
      have h2 : q.2 = 0 := by
        have := congrArg (halfSign b * ·) ((hfQ hq e.symm).symm.trans h0)
        simpa [← mul_assoc] using this
      have hs : 2 * q.1 - 1 ∈ Icc (-1 : ℝ) 1 :=
        ⟨by linarith [hq.1.1], sub_le_iff_le_add.2
            ((two_mul _).trans_le (add_le_add hq.1.2 hq.1.2))⟩
      obtain ⟨c, hc⟩ := hQ.exists_eq_side (i := i) (ball_subset_closedBall hy.2) hs (by
        rw [← e]
        exact congrArg (F i) (Prod.ext (by ring) h2))
      exact (mem_ball_zero_iff.1 hy.2).ne (hc ▸ hQ.norm_side _ _ hs)
    -- both signs are met in `W`
    have hmeet : ∀ c, x ∈ closure (S (i, c)) → ∃ y ∈ W, 0 < halfSign c * halfSign b * f y := by
      intro c hc
      obtain ⟨z, hz, hzr⟩ := Metric.mem_closure_iff.1 hc r hr
      obtain ⟨hzb, q, hq, hqu, e⟩ := hz
      have hzW : z ∈ closure W := by
        rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hzb) with hz1 | hz1
        · have hb' : z ∈ closure (ball (0 : ℂ) 1) := by
            rw [closure_ball _ one_ne_zero]
            exact hzb
          exact isOpen_ball.inter_closure ⟨by rwa [mem_ball, dist_comm], hb'⟩
        · exact subset_closure ⟨by rwa [mem_ball, dist_comm], mem_ball_zero_iff.2 hz1⟩
      have hzU : z ∈ ball x r ∩ closedBall 0 1 := ⟨by rwa [mem_ball, dist_comm], hzb⟩
      by_contra hcon
      push Not at hcon
      have hle : halfSign c * halfSign b * f z ≤ 0 := by
        have hcont : ContinuousWithinAt (fun y => halfSign c * halfSign b * f y) W z :=
          ((continuousOn_const.mul hfc) z hzU).mono
            (inter_subset_inter_right _ ball_subset_closedBall)
        exact (isClosed_Iic (a := (0 : ℝ))).closure_subset
          (closure_mono (by rintro _ ⟨y, hy, rfl⟩; exact hcon y hy) (hcont.mem_closure_image hzW))
      rw [hfQ hq e, mul_assoc, ← mul_assoc (halfSign b), halfSign_mul_self, one_mul] at hle
      exact hqu.not_ge hle
    obtain ⟨y, hy, hy'⟩ := hmeet b hx
    obtain ⟨z, hz, hz'⟩ := hmeet (!b) hx'
    simp only [halfSign_mul_self, one_mul, halfSign_mul_not, neg_mul] at hy' hz'
    obtain ⟨w, hw, hw0⟩ := hW.intermediate_value hz hy
      (hfc.mono (inter_subset_inter_right _ ball_subset_closedBall))
      (show (0 : ℝ) ∈ Icc (f z) (f y) from ⟨by linarith, hy'.le⟩)
    exact hne w hw hw0
  refine ⟨fun k => closure (S k), fun k => ⟨isClosed_closure, hPb k⟩, hPF, fun k l hkl => ?_,
    fun i x hx p hp e => ?_, hex, fun k x hx y hy e => ?_⟩
  · refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨p, hp, -, hpx⟩ := hPF k x hx
    obtain ⟨q, hq, -, hqx⟩ := hPF l x hx'
    have hi := (hinj hp hq (hpx.symm.trans hqx)).1
    obtain ⟨i, b⟩ := k
    obtain ⟨j, c⟩ := l
    obtain rfl : i = j := hi
    have hbc : c = !b := by revert hkl; cases b <;> cases c <;> simp
    exact hdisj i b x hx (hbc ▸ hx')
  · rcases lt_trichotomy p.2 0 with hu | hu | hu
    · exact ⟨false, subset_closure ⟨hx, p, hp, by simpa [halfSign] using hu, e⟩⟩
    · obtain ⟨y, hy, ey⟩ := hex (i, true) p hp (by simp [halfSign, hu])
      obtain ⟨z, hz, ez⟩ := hex (i, false) p hp (by simp [halfSign, hu])
      rcases eq_or_ne x y with rfl | hxy
      · exact ⟨true, hy⟩
      refine ⟨false, ?_⟩
      have hyz : y ≠ z := fun h => hdisj i true y hy (by rw [Bool.not_true, h]; exact hz)
      rcases hQ.eq_or_of_apply_eq hx (hPb _ hy) (e.trans ey.symm) with h | ⟨j, b, s, hs, h1, h2⟩
      · exact absurd h hxy
      rcases hQ.eq_or_of_apply_eq (hPb _ hy) (hPb _ hz) (ey.trans ez.symm) with
        h | ⟨j', b', s', hs', h1', h2'⟩
      · exact absurd h hyz
      have hp' : ((j, !b) : κ × Bool) = (j', b') := by
        by_contra hne
        exact Set.disjoint_left.1 (hQ.disjoint_side hne) ⟨s, hs, h2.symm⟩ ⟨s', hs', h1'.symm⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp'
      obtain rfl : s' = s := hQ.injOn_side _ hs' hs (h1'.symm.trans h2)
      rw [Bool.not_not] at h2'
      rwa [h1, ← h2']
    · exact ⟨true, subset_closure ⟨hx, p, hp, by simpa [halfSign] using hu, e⟩⟩
  · obtain ⟨i, b⟩ := k
    rcases hQ.eq_or_of_apply_eq (hPb _ hx) (hPb _ hy) e with h | ⟨j, c, s, hs, h1, h2⟩
    · exact h
    exfalso
    obtain ⟨p, hp, hpu, hpx⟩ := hPF _ x hx
    have hs' : ((s + 1) / 2, (0 : ℝ)) ∈ box :=
      ⟨⟨div_nonneg (neg_le_iff_add_nonneg.1 hs.1) zero_le_two, (div_le_one₀ zero_lt_two).2
          (le_sub_iff_add_le.1 (hs.2.trans (by norm_num)))⟩, by norm_num⟩
    obtain ⟨hij, rfl⟩ := hinj hp hs' (hpx.symm.trans (h1 ▸ hQ.apply_side j c s hs))
    obtain rfl : i = j := hij
    -- the lift to the other half would be a third point over the arc
    obtain ⟨z, hz, ez⟩ := hex (i, !b) _ hp (by simp)
    rcases hQ.eq_or_of_apply_eq (hPb _ hz) (hPb _ hx) (ez.trans hpx.symm) with
      h | ⟨j', c', s', hs', h1', h2'⟩
    · exact hdisj i b x hx (h ▸ hz)
    · have hp' : ((i, c) : κ × Bool) = (j', !c') := by
        by_contra hne
        exact Set.disjoint_left.1 (hQ.disjoint_side hne) ⟨s, hs, h1.symm⟩ ⟨s', hs', h2'.symm⟩
      obtain ⟨rfl, hcc⟩ := Prod.mk.inj hp'
      subst hcc
      obtain rfl : s' = s := hQ.injOn_side _ hs' hs (h2'.symm.trans h1)
      rw [Bool.not_not] at h2
      exact hdisj i b y hy (h2 ▸ h1' ▸ hz)

/-- **The stretched disc.**  The page off the open bands of height `η` about the arcs is the
image of an embedding of the closed disc, and the open disc covers what is also off the binding
and off the closed bands. -/
theorem exists_stretchedDisc
    (hB : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F i p ∈ B ↔ p.1 = 0 ∨ p.1 = 1)
    {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) :
    ∃ D : ℂ → M, ContinuousOn D (closedBall 0 1) ∧ InjOn D (closedBall 0 1) ∧
      D '' closedBall 0 1 = (B ∪ {q | π q = -1}) \ ⋃ i, F i '' (Icc 0 1 ×ˢ Ioo (-η) η) ∧
      D '' ball 0 1 =
        (B ∪ {q | π q = -1}) \ (B ∪ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-η) η)) := by
  classical
  obtain ⟨P, hP, hPF, hPd, hcover, hex, hPi⟩ := exists_cutHalves hQ hF hinj hK hopen
  set box : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 with hbox
  have hboxc : IsCompact box := isCompact_Icc.prod isCompact_Icc
  set Φ : Bool → ℝ × ℝ → ℝ × ℝ := fun b p => (p.1, halfSign b * η + (1 - η) * p.2) with hΦ
  have hΦh : ∀ b, ∀ p ∈ box, 0 ≤ halfSign b * p.2 →
      Φ b p ∈ box ∧ η ≤ halfSign b * (Φ b p).2 := fun b p hp hu => by
    obtain ⟨h1, h2⟩ := hp.2
    refine ⟨⟨hp.1, ?_⟩, ?_⟩
    · cases b <;> simp only [hΦ, halfSign] <;> constructor <;> nlinarith [hη.1, hη.2]
    · cases b <;> simp only [hΦ, halfSign] at hu ⊢ <;> nlinarith [hη.1, hη.2]
  set D : ℂ → M := fun x => if h : ∃ k, x ∈ P k then
    F h.choose.1 (Φ h.choose.2 (invFunOn (F h.choose.1) box (Q x))) else Q x with hD
  have hDP : ∀ {k x p}, x ∈ P k → p ∈ box → Q x = F k.1 p → D x = F k.1 (Φ k.2 p) := by
    intro k x p hx hp e
    have h : ∃ k, x ∈ P k := ⟨k, hx⟩
    have hk : h.choose = k := by
      by_contra hne
      exact Set.disjoint_left.1 (hPd hne) h.choose_spec hx
    simp only [hD, dif_pos h, hk]
    congr 2
    rw [e]
    exact (hinj (invFunOn_mem (f := F k.1) (s := box) ⟨p, hp, rfl⟩) hp
      (invFunOn_eq (f := F k.1) (s := box) ⟨p, hp, rfl⟩)).2
  have hDQ : ∀ {x}, (∀ k, x ∉ P k) → D x = Q x := fun hx => dif_neg (not_exists.2 hx)
  -- off the strips nothing moves
  set R := closedBall (0 : ℂ) 1 ∩
    Q ⁻¹' ((B ∪ {q | π q = -1}) \ ⋃ i, F i '' (Icc 0 1 ×ˢ Ioo (-1) 1)) with hR
  have hDR : ∀ x ∈ R, D x = Q x := fun x hx => by
    by_cases h : ∃ k, x ∈ P k
    · obtain ⟨k, hk⟩ := h
      obtain ⟨p, hp, hu, e⟩ := hPF k x hk
      rw [hDP hk hp e, e]
      have h1 : halfSign k.2 * p.2 = 1 := by
        obtain ⟨h1, h2⟩ := hp.2
        by_contra hne
        refine hx.2.2 (mem_iUnion.2 ⟨k.1, p, ⟨hp.1, ?_⟩, e.symm⟩)
        cases hb : k.2 <;> simp only [hb, halfSign] at hu hne
        · exact ⟨lt_of_le_of_ne h1 fun h => hne (by linarith), by linarith⟩
        · exact ⟨by linarith, lt_of_le_of_ne h2 fun h => hne (by linarith)⟩
      refine congrArg _ (Prod.ext rfl ?_)
      show halfSign k.2 * η + (1 - η) * p.2 = p.2
      have hp2 : p.2 = halfSign k.2 := by
        calc p.2 = halfSign k.2 * halfSign k.2 * p.2 := by rw [halfSign_mul_self, one_mul]
          _ = halfSign k.2 := by rw [mul_assoc, h1, mul_one]
      rw [hp2]
      ring
    · exact hDQ (not_exists.1 h)
  have hcov : closedBall (0 : ℂ) 1 ⊆ R ∪ ⋃ k, P k := fun x hx => by
    by_cases hm : Q x ∈ ⋃ i, F i '' (Icc 0 1 ×ˢ Ioo (-1) 1)
    · obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 hm
      obtain ⟨b, hb⟩ := hcover i x hx p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩ e.symm
      exact Or.inr (mem_iUnion.2 ⟨(i, b), hb⟩)
    · exact Or.inl ⟨hx, hQ.image_eq.le (mem_image_of_mem Q hx), hm⟩
  have hKc : IsClosed (B ∪ {q | π q = -1}) := hQ.image_eq ▸
    ((isCompact_closedBall _ _).image_of_continuousOn hQ.continuousOn).isClosed
  have hRc : IsClosed R := by
    refine hQ.continuousOn.preimage_isClosed_of_isClosed isClosed_closedBall
      ⟨isOpen_iff_forall_mem_open.2 fun q hq => ?_⟩
    by_cases hqK : q ∈ B ∪ {q | π q = -1}
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 (not_not.1 fun h => hq ⟨hqK, h⟩)
      obtain ⟨V, hV, hpV, hVK⟩ := hopen i p hp
      exact ⟨V, fun z hz hz' => hz'.2 (mem_iUnion.2 ⟨i, hVK ⟨hz, hz'.1⟩⟩), hV, hpV⟩
    · exact ⟨(B ∪ {q | π q = -1})ᶜ, fun z hz hz' => hz hz'.1, hKc.isOpen_compl, hqK⟩
  have hDc : ContinuousOn D (closedBall 0 1) := by
    refine (ContinuousOn.union_of_isClosed ((hQ.continuousOn.mono inter_subset_left).congr hDR) ?_
      hRc (isClosed_iUnion_of_finite fun k => (hP k).1)).mono hcov
    refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _) (fun k => (hP k).1)
      fun k => ?_
    have hmaps : MapsTo Q (P k) (F k.1 '' box) := fun x hx =>
      let ⟨p, hp, _, e⟩ := hPF k x hx; ⟨p, hp, e.symm⟩
    have hc : ContinuousOn (invFunOn (F k.1) box) (F k.1 '' box) :=
      continuousOn_image_of_comp hboxc (hF k.1) (continuousOn_id.congr fun q hq =>
        (hinj (invFunOn_mem (f := F k.1) (s := box) ⟨q, hq, rfl⟩) hq
          (invFunOn_eq (f := F k.1) (s := box) ⟨q, hq, rfl⟩)).2)
    refine ((((hF k.1).comp (show Continuous (Φ k.2) by fun_prop).continuousOn ?_ :
      ContinuousOn (F k.1 ∘ Φ k.2) (box ∩ {p | 0 ≤ halfSign k.2 * p.2}))).comp
      (hc.comp (hQ.continuousOn.mono (hP k).2) hmaps) ?_).congr ?_
    · exact fun p (hp : p ∈ box ∩ {p | 0 ≤ halfSign k.2 * p.2}) => (hΦh _ p hp.1 hp.2).1
    · intro x hx
      obtain ⟨p, hp, hu, e⟩ := hPF k x hx
      show invFunOn (F k.1) box (Q x) ∈ box ∩ {p | 0 ≤ halfSign k.2 * p.2}
      rw [e, (hinj (invFunOn_mem (f := F k.1) (s := box) ⟨p, hp, rfl⟩) hp
        (invFunOn_eq (f := F k.1) (s := box) ⟨p, hp, rfl⟩)).2]
      exact ⟨hp, hu⟩
    · intro x hx
      obtain ⟨p, hp, hu, e⟩ := hPF k x hx
      rw [hDP hx hp e]
      show _ = F k.1 (Φ k.2 (invFunOn (F k.1) box (Q x)))
      rw [e, (hinj (invFunOn_mem (f := F k.1) (s := box) ⟨p, hp, rfl⟩) hp
        (invFunOn_eq (f := F k.1) (s := box) ⟨p, hp, rfl⟩)).2]
  -- where a point goes
  have hkind : ∀ x ∈ closedBall (0 : ℂ) 1,
      (∃ k, x ∈ P k ∧ ∃ p ∈ box, 0 ≤ halfSign k.2 * p.2 ∧ Q x = F k.1 p ∧
        D x = F k.1 (Φ k.2 p)) ∨ (D x = Q x ∧ ∀ i, Q x ∉ F i '' box) := fun x hx => by
    by_cases h : ∃ k, x ∈ P k
    · obtain ⟨k, hk⟩ := h
      obtain ⟨p, hp, hu, e⟩ := hPF k x hk
      exact Or.inl ⟨k, hk, p, hp, hu, e, hDP hk hp e⟩
    · refine Or.inr ⟨hDQ (not_exists.1 h), fun i ⟨p, hp, e⟩ => h ?_⟩
      obtain ⟨b, hb⟩ := hcover i x hx p hp e.symm
      exact ⟨_, hb⟩
  have hDi : InjOn D (closedBall 0 1) := fun x hx y hy e => by
    rcases hkind x hx with ⟨k, hk, p, hp, hu, ex, dx⟩ | ⟨dx, nx⟩ <;>
      rcases hkind y hy with ⟨l, hl, q, hq, hv, ey, dy⟩ | ⟨dy, ny⟩
    · rw [dx, dy] at e
      obtain ⟨e1, e2⟩ := hinj (hΦh _ p hp hu).1 (hΦh _ q hq hv).1 e
      have h2 : k.2 = l.2 := by
        have h1 := (hΦh _ p hp hu).2
        have h1' := (hΦh _ q hq hv).2
        rw [e2] at h1
        by_contra hne
        rw [Bool.eq_not.2 hne, halfSign_mul_not] at h1
        exact hη.1.not_ge (h1.trans (neg_nonpos.2 (hη.1.le.trans h1')))
      obtain rfl : k = l := Prod.ext e1 h2
      obtain ⟨e3, e4⟩ := Prod.mk.inj e2
      have : p = q := Prod.ext e3
        (mul_left_cancel₀ (sub_pos.2 hη.2).ne' (add_left_cancel e4))
      exact hPi k x hk y hl (by rw [ex, ey, this])
    · exact absurd ⟨_, (hΦh _ p hp hu).1, dx.symm.trans (e.trans dy)⟩ (ny k.1)
    · exact absurd ⟨_, (hΦh _ q hq hv).1, dy.symm.trans (e.symm.trans dx)⟩ (nx l.1)
    · rcases hQ.eq_or_of_apply_eq hx hy (dx.symm.trans (e.trans dy)) with h |
        ⟨i, b, s, hs, rfl, -⟩
      · exact h
      · exact absurd ⟨_, ⟨⟨div_nonneg (neg_le_iff_add_nonneg.1 hs.1) zero_le_two,
          (div_le_one₀ zero_lt_two).2
          (le_sub_iff_add_le.1 (hs.2.trans (by norm_num)))⟩, by norm_num⟩,
          (hQ.apply_side i b s hs).symm⟩ (nx i)
  have himage : D '' closedBall 0 1 =
      (B ∪ {q | π q = -1}) \ ⋃ i, F i '' (Icc 0 1 ×ˢ Ioo (-η) η) := by
    refine subset_antisymm ?_ fun q hq => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rcases hkind x hx with ⟨k, -, p, hp, hu, -, dx⟩ | ⟨dx, nx⟩
      · rw [dx]
        refine ⟨hK _ _ (hΦh _ p hp hu).1, fun hm => ?_⟩
        obtain ⟨j, r, hr, e⟩ := mem_iUnion.1 hm
        obtain ⟨-, rfl⟩ := hinj ⟨hr.1, (neg_le_neg hη.2.le).trans hr.2.1.le, hr.2.2.le.trans
            hη.2.le⟩
          (hΦh _ p hp hu).1 e
        have h1 := (hΦh _ p hp hu).2
        cases hb : k.2 <;> simp only [hb, halfSign] at h1 hr <;> linarith [hr.2.1, hr.2.2]
      · rw [dx]
        refine ⟨hQ.image_eq.le (mem_image_of_mem Q hx), fun hm => ?_⟩
        obtain ⟨j, r, hr, e⟩ := mem_iUnion.1 hm
        exact nx j ⟨r, ⟨hr.1, (neg_le_neg hη.2.le).trans hr.2.1.le, hr.2.2.le.trans hη.2.le⟩, e⟩
    · by_cases hs : ∃ i, q ∈ F i '' box
      · obtain ⟨i, r, hr, rfl⟩ := hs
        have hb : ∃ b, η ≤ halfSign b * r.2 := by
          by_contra h
          push Not at h
          have h1 := h true
          have h2 := h false
          simp only [halfSign] at h1 h2
          exact hq.2 (mem_iUnion.2 ⟨i, r, ⟨hr.1, by linarith, by linarith⟩, rfl⟩)
        obtain ⟨b, hb⟩ := hb
        set p : ℝ × ℝ := (r.1, (r.2 - halfSign b * η) / (1 - η))
        have h1η : 0 < 1 - η := sub_pos.2 hη.2
        have hp : p ∈ box ∧ 0 ≤ halfSign b * p.2 := by
          obtain ⟨h1, h2⟩ := hr.2
          refine ⟨⟨hr.1, ?_⟩, ?_⟩
          · cases b <;> simp only [p, halfSign] at hb ⊢ <;>
              exact ⟨(le_div_iff₀ h1η).2 (by linarith), (div_le_iff₀ h1η).2 (by linarith)⟩
          · rw [← mul_div_assoc, mul_sub, ← mul_assoc, halfSign_mul_self, one_mul]
            exact div_nonneg (sub_nonneg.2 hb) h1η.le
        obtain ⟨x, hx, e⟩ := hex (i, b) p hp.1 hp.2
        refine ⟨x, (hP _).2 hx, (hDP hx hp.1 e).trans (congrArg _ (Prod.ext rfl ?_))⟩
        show halfSign b * η + (1 - η) * ((r.2 - halfSign b * η) / (1 - η)) = r.2
        rw [mul_div_cancel₀ _ h1η.ne', add_sub_cancel]
      · obtain ⟨x, hx, rfl⟩ := hQ.image_eq.ge hq.1
        refine ⟨x, hx, ?_⟩
        rcases hkind x hx with ⟨k, -, p, hp, -, e, -⟩ | ⟨dx, -⟩
        exacts [absurd ⟨k.1, p, hp, e.symm⟩ hs, dx]
  refine ⟨D, hDc, hDi, himage, ?_⟩
  -- the circle goes to the binding and the edges
  have hcircle : ∀ x ∈ closedBall (0 : ℂ) 1,
      D x ∈ B ∪ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-η) η) ↔ ‖x‖ = 1 := by
    intro x hx
    rcases hkind x hx with ⟨k, hk, p, hp, hu, e, dx⟩ | ⟨dx, nx⟩
    · have hs1 : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ↔ ‖x‖ = 1 := by
        constructor
        · intro h
          by_cases h' : p.1 = 0 ∨ p.1 = 1
          · exact ((hQ.mem_iff hx).1 (e ▸ (hB _ p hp).2 h')).1
          have h0 : p.2 = 0 := by tauto
          have hs : 2 * p.1 - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hp.1.1], sub_le_iff_le_add.2
              ((two_mul _).trans_le (add_le_add hp.1.2 hp.1.2))⟩
          obtain ⟨c, hc⟩ := hQ.exists_eq_side (i := k.1) hx hs
            (e.trans (congrArg (F k.1) (Prod.ext (by ring) h0)))
          exact hc ▸ hQ.norm_side _ _ hs
        · intro h
          by_cases hxB : Q x ∈ B
          · exact ((hB _ p hp).1 (e ▸ hxB)).imp_right Or.inl
          have hside : ∃ j, x ∈ a j '' Ioo (-1) 1 := by
            by_contra hne
            exact hxB ((hQ.mem_iff hx).2 ⟨h, not_exists.1 hne⟩)
          obtain ⟨⟨j, c⟩, s, hs, rfl⟩ := hside
          obtain ⟨-, rfl⟩ := hinj hp ⟨⟨div_nonneg (neg_le_iff_add_nonneg.1 hs.1.le) zero_le_two,
              (add_div_two_lt_right.2 hs.2).le⟩,
              by norm_num⟩
            (e.symm.trans (hQ.apply_side j c s (Ioo_subset_Icc_self hs)))
          exact Or.inr (Or.inr rfl)
      rw [← hs1, dx]
      have hm := (hΦh _ p hp hu).1
      have h1 := (hΦh _ p hp hu).2
      constructor
      · rintro (h | h)
        · exact ((hB _ _ hm).1 h).imp_right Or.inl
        · obtain ⟨j, r, hr, er⟩ := mem_iUnion.1 h
          obtain ⟨-, rfl⟩ := hinj ⟨hr.1, (neg_le_neg hη.2.le).trans hr.2.1, hr.2.2.trans hη.2.le⟩
            hm er
          refine Or.inr (Or.inr ?_)
          obtain ⟨h2, h3⟩ := hr.2
          cases hb : k.2 <;> simp only [hb, hΦ, halfSign] at h1 h2 h3 hu ⊢ <;> nlinarith [hη.2]
      · rintro (h | h | h)
        · exact Or.inl ((hB _ _ hm).2 (Or.inl h))
        · exact Or.inl ((hB _ _ hm).2 (Or.inr h))
        · refine Or.inr (mem_iUnion.2 ⟨k.1, _, ⟨hm.1, ?_⟩, rfl⟩)
          cases k.2 <;> simp only [hΦ, halfSign, h] <;> constructor <;> linarith [hη.1]
    · rw [dx]
      constructor
      · rintro (h | h)
        · exact ((hQ.mem_iff hx).1 h).1
        · obtain ⟨j, r, hr, er⟩ := mem_iUnion.1 h
          exact absurd
            ⟨r, ⟨hr.1, (neg_le_neg hη.2.le).trans hr.2.1, hr.2.2.trans hη.2.le⟩, er⟩ (nx j)
      · intro h
        refine Or.inl ((hQ.mem_iff hx).2 ⟨h, fun k hk => ?_⟩)
        obtain ⟨s, hs, rfl⟩ := hk
        obtain ⟨i, b⟩ := k
        exact nx i ⟨_, ⟨⟨div_nonneg (neg_le_iff_add_nonneg.1 hs.1.le) zero_le_two,
            (add_div_two_lt_right.2 hs.2).le⟩, by norm_num⟩,
          (hQ.apply_side i b s (Ioo_subset_Icc_self hs)).symm⟩
  refine subset_antisymm ?_ fun q hq => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(himage.le (mem_image_of_mem D (ball_subset_closedBall hx))).1, fun h =>
      (mem_ball_zero_iff.1 hx).ne ((hcircle x (ball_subset_closedBall hx)).1 h)⟩
  · obtain ⟨x, hx, rfl⟩ := himage.ge ⟨hq.1, fun h => hq.2 (Or.inr
      (iUnion_mono (fun i => image_mono (Set.prod_mono Subset.rfl Ioo_subset_Icc_self)) h))⟩
    exact ⟨x, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hx) fun h =>
      hq.2 ((hcircle x hx).2 h)), rfl⟩

end FarFloer.LensSpace

end
