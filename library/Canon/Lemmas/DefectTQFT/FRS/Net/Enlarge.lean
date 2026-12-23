/-
Moves stay moves in slightly larger discs.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.MarkMove
import Canon.Lemmas.DefectTQFT.FRS.Net.Outward

/-!
# Enlarging the disc of a move

The disc of a move, or of a move at a mark, may be replaced by any slightly larger concentric one.
So the radius may be chosen generically.

## Main results

* `DefectTQFT.Net.IsMove.exists_enlarge`, `DefectTQFT.Net.IsMarkMove.exists_enlarge`.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [T2Space X]
  {M G G' : Set X} {D D₁ : Disc X}

omit [T2Space X] in
/-- In a larger concentric disc, linking in the smaller one and along the part between. -/
theorem Linked.of_subset {H : Set X} {a b : X} (h : Linked H D a b)
    (hsub : D.carrier ⊆ D₁.carrier) : Linked H D₁ a b :=
  connectedComponentIn_mono a (inter_subset_inter_right _ hsub) h

/-- **Linking in a larger disc.** If the part of a closed set between two concentric circles
retracts onto its points on the inner one along connected parts, two points are linked in the
larger disc exactly when their retracts are linked in the smaller one. -/
theorem linked_enlarge_iff {H A : Set X} (hH : IsClosed H) (hsub : D.carrier ⊆ D₁.carrier)
    (hA : H ∩ (D₁.carrier \ D.openPart) = A) {π : X → X} (hπ : ContinuousOn π A)
    (hπD : ∀ x ∈ A ∩ D.carrier, π x = x)
    (hπA : ∀ x ∈ A, π x ∈ H ∩ D.rim ∧ π x ∈ connectedComponentIn A x) {a b : X}
    (ha : a ∈ H ∩ D₁.carrier) (hb : b ∈ H ∩ D₁.carrier) :
    ∀ a' b', (a ∈ D.carrier ∧ a' = a ∨ a ∈ A ∧ a' = π a) →
      (b ∈ D.carrier ∧ b' = b ∨ b ∈ A ∧ b' = π b) →
      (Linked H D₁ a b ↔ Linked H D a' b') := by
  classical
  have hAc : IsClosed A := hA ▸ hH.inter (D₁.isClosed_carrier.sdiff D.isOpen_openPart)
  set ρ : X → X := fun x => if x ∈ D.carrier then x else π x with hρ
  have hρD : ∀ x ∈ D.carrier, ρ x = x := fun x hx => by simp [hρ, hx]
  have hρA : ∀ x ∈ A, ρ x = π x := fun x hx => by
    by_cases h : x ∈ D.carrier
    · rw [hρD x h, hπD x ⟨hx, h⟩]
    · simp [hρ, h]
  have hcont : ContinuousOn ρ ((H ∩ D.carrier) ∪ A) :=
    (continuousOn_id.congr fun x hx => hρD x hx.2).union_of_isClosed (hπ.congr hρA)
      (hH.inter D.isClosed_carrier) hAc
  have hcover : H ∩ D₁.carrier ⊆ (H ∩ D.carrier) ∪ A := fun x hx => by
    by_cases h : x ∈ D.carrier
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr (hA ▸ ⟨hx.1, hx.2, fun ho => h (D.openPart_subset_carrier ho)⟩)
  have hmaps : MapsTo ρ (H ∩ D₁.carrier) (H ∩ D.carrier) := fun x hx => by
    rcases hcover hx with h | h
    · rw [hρD x h.2]
      exact h
    · rw [hρA x h]
      exact ⟨(hπA x h).1.1, D.rim_subset_carrier (hπA x h).1.2⟩
  have hlink : ∀ x ∈ H ∩ D₁.carrier, Linked H D₁ x (ρ x) := fun x hx => by
    rcases hcover hx with h | h
    · rw [hρD x h.2]
      exact mem_connectedComponentIn hx
    · rw [hρA x h]
      have hAsub : A ⊆ H ∩ D₁.carrier := hA ▸ inter_subset_inter_right _ sdiff_subset
      exact connectedComponentIn_mono x hAsub (hπA x h).2
  intro a' b' ha' hb'
  have hea : a' = ρ a := by
    rcases ha' with ⟨h, e⟩ | ⟨h, e⟩
    exacts [e.trans (hρD a h).symm, e.trans (hρA a h).symm]
  have heb : b' = ρ b := by
    rcases hb' with ⟨h, e⟩ | ⟨h, e⟩
    exacts [e.trans (hρD b h).symm, e.trans (hρA b h).symm]
  subst hea heb
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (isPreconnected_connectedComponentIn.image ρ
      (hcont.mono ((connectedComponentIn_subset _ _).trans hcover))).subset_connectedComponentIn
      (mem_image_of_mem ρ (mem_connectedComponentIn ha))
      (((hmaps.mono_left (connectedComponentIn_subset (H ∩ D₁.carrier) a))).image_subset)
      (mem_image_of_mem ρ h)
  · exact ((hlink a ha).trans (h.of_subset hsub)).trans (hlink b hb).symm

/-- What `IsMove.exists_enlarge` and its variant at marks share: the retraction for both nets. -/
theorem IsMove.exists_retraction (h : IsMove M G G' D) (hM : M.Finite) {b : ℝ}
    (hb : D.radius < b) :
    ∃ (D₁ : Disc X) (π : X → X), D₁.chart = D.chart ∧ D₁.centre = D.centre ∧
      D.radius < D₁.radius ∧ D₁.radius < b ∧
      ∀ r (hr : 0 < r) (hle : r ≤ D₁.radius), D.radius ≤ r →
        IsMove M G G' (D₁.shrink r hr hle) ∧ D.carrier ⊆ (D₁.shrink r hr hle).carrier ∧
        ∀ H, H = G ∨ H = G' → ∀ x ∈ H ∩ (D₁.shrink r hr hle).carrier,
          x ∈ D.carrier ∨
            (π x ∈ H ∩ D.carrier ∧
              π x ∈ connectedComponentIn (H ∩ ((D₁.shrink r hr hle).carrier \ D.openPart)) x) := by
  obtain ⟨D₁, π, hc, hx, hR, hRb, hMeq, hπc, hπid, hr⟩ :=
    h.cuts_left.exists_outer h.left.isClosed hM h.marks_subset_left hb
  refine ⟨D₁, π, hc, hx, hR, hRb, fun r hr0 hle hRr => ?_⟩
  obtain ⟨hcut, hπA, hreach⟩ := hr r hr0 hle hRr
  set Dr := D₁.shrink r hr0 hle with hDr
  have hcd : ∀ y, Dr.coord y = D.coord y := fun y => by
    show D₁.coord y = _
    rw [Disc.coord, hc]; rfl
  have hsub : D.carrier ⊆ Dr.carrier := fun y hy => by
    refine ⟨show y ∈ D₁.chart.source by rw [hc]; exact hy.1, ?_⟩
    rw [mem_preimage, hcd, show Dr.centre = D.centre from hx]
    exact closedBall_subset_closedBall hRr hy.2
  have hopen : D.openPart ⊆ Dr.openPart := fun y hy => by
    refine ⟨show y ∈ D₁.chart.source by rw [hc]; exact hy.1, ?_⟩
    rw [mem_preimage, hcd, show Dr.centre = D.centre from hx]
    exact ball_subset_ball hRr hy.2
  have hcp : Dr.centrePt = D.centrePt := by
    show D₁.coord.symm D₁.centre = D.coord.symm D.centre
    rw [Disc.coord, Disc.coord, hc, hx]
  -- outside the old open disc the nets agree
  have hout : ∀ {S : Set X}, Disjoint S D.openPart → G ∩ S = G' ∩ S := fun {S} hS => by
    have key : ∀ T : Set X, T ∩ S = (T \ D.openPart) ∩ S := fun T => Set.ext fun y =>
      ⟨fun hy => ⟨⟨hy.1, hS.notMem_of_mem_left hy.2⟩, hy.2⟩, fun hy => ⟨hy.1.1, hy.2⟩⟩
    rw [key G, key G', h.agree]
  have hA : G' ∩ (Dr.carrier \ D.openPart) = G ∩ (Dr.carrier \ D.openPart) :=
    (hout disjoint_sdiff_left).symm
  have hrimout : Disjoint Dr.rim D.openPart := disjoint_left.2 fun y hy hy' =>
    (mem_ball.1 (hopen hy').2).ne (mem_sphere.1 hy.2)
  have hcut' : CutsCleanly M G' Dr := by
    rcases hRr.eq_or_lt with heq | hlt
    · subst heq
      have hrim : Dr.rim = D.rim := by
        simp only [Disc.rim, hDr, Disc.shrink, Disc.coord, hc, hx]
      refine ⟨hrim ▸ h.cuts_right.finite, fun q hq => h.cuts_right.notMem_marks q (hrim ▸ hq),
        fun q hq => ?_⟩
      obtain ⟨E, θ, h1, h2, h3, h4, h5⟩ := h.cuts_right.crossing q (hrim ▸ hq)
      refine ⟨E, θ, h1.trans hc.symm, h2, h3, ?_, ?_⟩ <;>
        rw [hcd, show Dr.centre = D.centre from hx]
      exacts [h4, h5]
    refine hcut.congr D.isClosed_carrier.isOpen_compl (fun y hy hyD => ?_)
      (hout (disjoint_left.2 fun y hy hy' => hy (D.openPart_subset_carrier hy')))
    have h1 : dist (Dr.coord y) Dr.centre = r := mem_sphere.1 hy.2
    rw [hcd, show Dr.centre = D.centre from hx] at h1
    have h2 : dist (D.coord y) D.centre ≤ D.radius := mem_closedBall.1 hyD.2
    linarith
  -- the data for either net
  have hπA' : ∀ H, H = G ∨ H = G' → H ∩ (Dr.carrier \ D.openPart) = G ∩ (Dr.carrier \ D.openPart) ∧
      ∀ x ∈ G ∩ (Dr.carrier \ D.openPart), π x ∈ H ∩ D.rim := by
    rintro H (rfl | rfl)
    · exact ⟨rfl, fun x hx => (hπA x hx).1⟩
    · exact ⟨hA, fun x hx => h.inter_rim ▸ (hπA x hx).1⟩
  have hπD : ∀ x ∈ G ∩ (Dr.carrier \ D.openPart) ∩ D.carrier, π x = x := fun x hx =>
    hπid x ⟨hx.1.1, (D.openPart_union_rim.symm ▸ hx.2).resolve_left hx.1.2.2⟩
  have hπc' : ContinuousOn π (G ∩ (Dr.carrier \ D.openPart)) :=
    hπc.mono (inter_subset_inter_right _ (sdiff_subset_sdiff_left (D₁.carrier_shrink_subset _ _)))
  have hback : ∀ H, H = G ∨ H = G' → ∀ x ∈ H ∩ Dr.carrier, x ∈ D.carrier ∨
      (π x ∈ H ∩ D.carrier ∧
        π x ∈ connectedComponentIn (H ∩ (Dr.carrier \ D.openPart)) x) := fun H hH x hx => by
    by_cases hxD : x ∈ D.carrier
    · exact Or.inl hxD
    obtain ⟨he, hmem⟩ := hπA' H hH
    have hxA : x ∈ G ∩ (Dr.carrier \ D.openPart) :=
      he ▸ ⟨hx.1, hx.2, fun ho => hxD (D.openPart_subset_carrier ho)⟩
    exact Or.inr ⟨⟨(hmem x hxA).1, D.rim_subset_carrier (hmem x hxA).2⟩,
      he.symm ▸ (hπA x hxA).2⟩
  have hlinked : ∀ H, H = G ∨ H = G' → (∀ x ∈ H ∩ D.carrier, ∃ p ∈ H ∩ D.rim, Linked H D x p) →
      ∀ x ∈ H ∩ Dr.carrier, ∃ q ∈ H ∩ Dr.rim, Linked H Dr x q := by
    intro H hH hl x hx
    obtain ⟨x', hx', hxx'⟩ : ∃ x' ∈ H ∩ D.carrier, Linked H Dr x x' := by
      rcases hback H hH x hx with h' | ⟨h1, h2⟩
      exacts [⟨x, ⟨hx.1, h'⟩, mem_connectedComponentIn hx⟩,
        ⟨π x, h1, connectedComponentIn_mono x (inter_subset_inter_right _ sdiff_subset) h2⟩]
    obtain ⟨p, hp, hxp⟩ := hl x' hx'
    have hpG : p ∈ G ∩ D.rim := by
      rcases hH with rfl | rfl
      exacts [hp, h.inter_rim.symm ▸ hp]
    obtain ⟨q, hq, hqp⟩ := hreach p hpG
    have hqH : q ∈ H ∩ Dr.rim := by
      rcases hH with rfl | rfl
      exacts [hq, hout hrimout ▸ hq]
    refine ⟨q, hqH, (hxx'.trans (hxp.of_subset hsub)).trans ?_⟩
    have hqA : q ∈ G ∩ (Dr.carrier \ D.openPart) :=
      ⟨hq.1, Dr.rim_subset_carrier hq.2, hrimout.notMem_of_mem_left hq.2⟩
    have hl : Linked H Dr q (π q) := connectedComponentIn_mono q
      ((hπA' H hH).1 ▸ inter_subset_inter_right _ sdiff_subset) (hπA q hqA).2
    exact hqp ▸ hl.symm
  refine ⟨⟨h.left, h.right, ?_, fun y hy => ?_, h.marks_subset_left, h.marks_subset_right, hcut,
    hcut', hlinked G (Or.inl rfl) h.linked_left, hlinked G' (Or.inr rfl) h.linked_right,
    fun a ha b hb => ?_⟩, hsub, hback⟩
  · have := hout (S := Dr.openPartᶜ) (disjoint_left.2 fun y hy hy' => hy (hopen hy'))
    simpa [Set.sdiff_eq] using this
  · have hy₁ : y ∈ M ∩ D₁.carrier := ⟨hy.1, D₁.carrier_shrink_subset hr0 hle hy.2⟩
    rw [hcp]
    exact h.marks (hMeq ▸ hy₁)
  · -- both are linked as their retracts are in the old disc
    have hterm : ∀ x ∈ G ∩ Dr.rim ∪ M ∩ Dr.carrier, x ∈ G ∩ Dr.carrier ∧ x ∈ G' ∩ Dr.carrier ∧
        ∃ x', x' ∈ G ∩ D.rim ∪ M ∩ D.carrier ∧
          (x ∈ D.carrier ∧ x' = x ∨ x ∈ G ∩ (Dr.carrier \ D.openPart) ∧ x' = π x) := by
      rintro x (hx | hx)
      · have hxA : x ∈ G ∩ (Dr.carrier \ D.openPart) :=
          ⟨hx.1, Dr.rim_subset_carrier hx.2, hrimout.notMem_of_mem_left hx.2⟩
        exact ⟨⟨hx.1, hxA.2.1⟩, ⟨(hout hrimout ▸ hx : x ∈ G' ∩ Dr.rim).1, hxA.2.1⟩, π x,
          Or.inl (hπA x hxA).1, Or.inr ⟨hxA, rfl⟩⟩
      · have hxD : x ∈ M ∩ D.carrier :=
          hMeq ▸ (⟨hx.1, D₁.carrier_shrink_subset hr0 hle hx.2⟩ : x ∈ M ∩ D₁.carrier)
        exact ⟨⟨h.marks_subset_left hx.1, hx.2⟩, ⟨h.marks_subset_right hx.1, hx.2⟩, x, Or.inr hxD,
          Or.inl ⟨hxD.2, rfl⟩⟩
    obtain ⟨ha₁, ha₂, a', ha', hea⟩ := hterm a ha
    obtain ⟨hb₁, hb₂, b', hb', heb⟩ := hterm b hb
    rw [linked_enlarge_iff h.left.isClosed hsub rfl hπc' hπD hπA ha₁ hb₁ a' b' hea heb,
      linked_enlarge_iff h.right.isClosed hsub hA hπc' hπD
        (fun x hx => ⟨h.inter_rim ▸ (hπA x hx).1, (hπA x hx).2⟩) ha₂ hb₂ a' b' hea heb]
    exact h.linked_iff a' ha' b' hb'

/-- **Moves stay moves** in every slightly larger concentric disc. -/
theorem IsMove.exists_enlarge (h : IsMove M G G' D) (hM : M.Finite) {b : ℝ} (hb : D.radius < b) :
    ∃ D₁ : Disc X, D₁.chart = D.chart ∧ D₁.centre = D.centre ∧ D.radius < D₁.radius ∧
      D₁.radius < b ∧ ∀ r (hr : 0 < r) (hle : r ≤ D₁.radius), D.radius ≤ r →
        IsMove M G G' (D₁.shrink r hr hle) := by
  obtain ⟨D₁, _, hc, hx, hR, hRb, hmove⟩ := h.exists_retraction hM hb
  exact ⟨D₁, hc, hx, hR, hRb, fun r hr hle hRr => (hmove r hr hle hRr).1⟩

/-- **Moves at marks stay moves at marks** in every slightly larger concentric disc. -/
theorem IsMarkMove.exists_enlarge {Z : X → Disc X} (h : IsMarkMove Z M G G' D) (hM : M.Finite)
    {b : ℝ} (hb : D.radius < b) :
    ∃ D₁ : Disc X, D₁.chart = D.chart ∧ D₁.centre = D.centre ∧ D.radius < D₁.radius ∧
      D₁.radius < b ∧ ∀ r (hr : 0 < r) (hle : r ≤ D₁.radius), D.radius ≤ r →
        IsMarkMove Z M G G' (D₁.shrink r hr hle) := by
  classical
  obtain ⟨t, hmiss, hg', harc, hlt⟩ := h.gap
  have hrim : Disjoint (G ∩ D.rim) (D.radial t) :=
    hmiss.mono_left (inter_subset_inter_right _ D.rim_subset_carrier)
  obtain ⟨D₁, π, hc, hx, hR, hRb, hmove⟩ := h.isMove.exists_retraction hM
    (lt_min hb (lt_min h.off_boundary h.concentric.2.2))
  simp only [lt_min_iff] at hRb
  have hcd : ∀ y, D₁.coord y = D.coord y := fun y => by rw [Disc.coord, hc]; rfl
  have hcp : D₁.centrePt = D.centrePt := by
    show D₁.coord.symm D₁.centre = D.coord.symm D.centre
    rw [Disc.coord, Disc.coord, hc, hx]
  -- the free radius stays free a little further out
  set P : Set Plane := (fun ρ => polar D.centre ρ t) '' Icc 0 D₁.radius
  have hPc : IsClosed P := (isCompact_Icc.image (by fun_prop)).isClosed
  set K := G ∩ ((D₁.carrier \ D.openPart) ∩ D₁.coord ⁻¹' P) with hK
  have hK1 : K ⊆ D₁.carrier := fun y hy => hy.2.1.1
  have hKc : IsCompact K := by
    have hcl : IsClosed (D₁.carrier ∩ D₁.coord ⁻¹' P) :=
      D₁.continuousOn_coord.preimage_isClosed_of_isClosed D₁.isClosed_carrier hPc
    have e : K = (G ∩ (D₁.carrier ∩ D₁.coord ⁻¹' P)) \ D.openPart := by
      ext y; simp [hK, Set.mem_sdiff]; tauto
    rw [e]
    exact D₁.isCompact_carrier.of_isClosed_subset
      ((h.isMove.left.isClosed.inter hcl).sdiff D.isOpen_openPart) fun y hy => hy.1.2.1
  obtain ⟨m, hm, hKm⟩ : ∃ m, D.radius < m ∧ ∀ y ∈ K, m ≤ dist (D.coord y) D.centre := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨D.radius + 1, by linarith, by simp [he]⟩
    · have hcont : ContinuousOn (fun y => dist (D.coord y) D.centre) K :=
        (continuous_id.dist continuous_const).comp_continuousOn
          ((D₁.continuousOn_coord.mono hK1).congr fun y _ => (hcd y).symm)
      obtain ⟨y, hy, hmin⟩ := hKc.exists_isMinOn hne hcont
      refine ⟨_, ?_, hmin⟩
      have hsrc : y ∈ D.chart.source := hc ▸ (hK1 hy).1
      refine (not_lt.1 fun h' => hy.2.1.2 ⟨hsrc, mem_ball.2 h'⟩).lt_of_ne fun he => ?_
      obtain ⟨ρ, hρ, hρe⟩ := hy.2.2
      replace hρe : polar D.centre ρ t = D.coord y := hρe.trans (hcd y)
      have hρR : ρ = D.radius := by
        rw [← hρe, dist_polar, abs_of_nonneg hρ.1] at he
        exact he.symm
      exact hrim.notMem_of_mem_left ⟨hy.1, hsrc, mem_sphere.2 he.symm⟩
        ⟨ρ, mem_Ioi.2 (hρR ▸ D.radius_pos), hρe⟩
  obtain ⟨R₂, hR₂, hR₂'⟩ := exists_between (lt_min hR hm)
  rw [lt_min_iff] at hR₂'
  set D₂ := D₁.shrink R₂ (D.radius_pos.trans hR₂) hR₂'.1.le
  refine ⟨D₂, hc, hx, hR₂, hR₂'.1.trans hRb.1, fun r hr hle hRr => ?_⟩
  set Dr := D₂.shrink r hr hle with hDr
  obtain ⟨hmv, hsub, hback⟩ := hmove r hr (hle.trans hR₂'.1.le) hRr
  have hrad : ∀ u, Dr.radial u = D.radial u := fun u => by
    simp only [Disc.radial]
    ext y
    show D₁.coord y ∈ (fun ρ => polar D₁.centre ρ u) '' Ioi 0 ↔ _
    rw [hcd, hx]
    rfl
  have hr2 : r ≤ R₂ := hle
  -- no point of the net on the radius outside the old disc
  have hfree : ∀ y ∈ Dr.carrier, y ∈ G → y ∉ D.openPart → y ∉ D.radial t := by
    rintro y hy hyG hyo ⟨ρ, hρ, hρe⟩
    replace hρe : polar D.centre ρ t = D.coord y := hρe
    have hd : dist (D.coord y) D.centre ≤ r := by
      have h1 : dist (D₁.coord y) D₁.centre ≤ r := mem_closedBall.1 hy.2
      rwa [hcd, hx] at h1
    have hρr : ρ ≤ r := by
      rwa [← hρe, dist_polar, abs_of_pos (mem_Ioi.1 hρ)] at hd
    have := hKm y ⟨hyG, ⟨D₁.carrier_shrink_subset hr (hle.trans hR₂'.1.le) hy, hyo⟩,
      ρ, ⟨(mem_Ioi.1 hρ).le, (hρr.trans hr2).trans hR₂'.1.le⟩, hρe.trans (hcd y).symm⟩
    linarith [hR₂'.2]
  have hsame : ∀ y, y ∉ D.openPart → (y ∈ G ↔ y ∈ G') := fun y hy =>
    ⟨fun h' => ((h.isMove.agree ▸ ⟨h', hy⟩ : y ∈ G' \ D.openPart)).1,
      fun h' => ((h.isMove.agree.symm ▸ ⟨h', hy⟩ : y ∈ G \ D.openPart)).1⟩
  have hcentre : ∀ H, H = G ∨ H = G' →
      (∀ x ∈ H ∩ D.carrier, Linked H D D.centrePt x) →
      ∀ x ∈ H ∩ Dr.carrier, Linked H Dr Dr.centrePt x := by
    intro H hH hl x hx'
    rw [show Dr.centrePt = D.centrePt from hcp]
    rcases hback H hH x hx' with h' | ⟨h1, h2⟩
    · exact (hl x ⟨hx'.1, h'⟩).of_subset hsub
    · exact ((hl _ h1).of_subset hsub).trans
        (Linked.symm (connectedComponentIn_mono x (inter_subset_inter_right _ sdiff_subset) h2))
  have hin : ∀ {y}, y ∈ G' ∩ Dr.carrier → y ∈ D.radial t → y ∈ D.carrier := fun {y} hy hyt =>
    D.openPart_subset_carrier
      (not_not.1 fun ho => hfree y hy.2 ((hsame y ho).2 hy.1) ho hyt)
  refine ⟨hmv, ?_, ?_, ?_, hcentre G (Or.inl rfl) h.linked_left,
    hcentre G' (Or.inr rfl) h.linked_right, t, ?_, ?_, ?_, ?_⟩
  · rw [show Dr.centrePt = D.centrePt from hcp]; exact h.centre_mem
  · show r < D₁.centre 0
    rw [hx]
    linarith [hRb.2.1, hR₂'.1, hr2]
  · rw [show Dr.centrePt = D.centrePt from hcp]
    exact ⟨hc.trans h.concentric.1, hx.trans h.concentric.2.1,
      show r < _ by linarith [hRb.2.2, hR₂'.1, hr2]⟩
  all_goals rw [hrad]
  · refine disjoint_left.2 fun y hy hyt => ?_
    by_cases ho : y ∈ D.openPart
    · exact hmiss.notMem_of_mem_left ⟨hy.1, D.openPart_subset_carrier ho⟩ hyt
    · exact hfree y hy.2 hy.1 ho hyt
  · exact fun y hy z hz => hg' ⟨⟨hy.1.1, hin hy.1 hy.2⟩, hy.2⟩ ⟨⟨hz.1.1, hin hz.1 hz.2⟩, hz.2⟩
  · intro y hy
    filter_upwards [harc y ⟨⟨hy.1.1, hin hy.1 hy.2⟩, hy.2⟩] with z hz
    show z ∈ G' ↔ dist (D₁.coord z) D₁.centre = dist (D₁.coord y) D₁.centre
    rw [hcd, hcd, hx]
    exact hz
  · intro y hy
    rw [show Dr.centrePt = D.centrePt from hcp]
    rcases hback G' (Or.inr rfl) y ⟨hy.1.1, hy.2⟩ with h' | ⟨h1, h2⟩
    · exact (hlt y ⟨hy.1, h'⟩).of_subset hsub
    have hsubt : G' ∩ (Dr.carrier \ D.openPart) ⊆ (G' \ D.radial t) ∩ Dr.carrier := fun z hz =>
      ⟨⟨hz.1, fun hzt => hfree z hz.2.1 ((hsame z hz.2.2).2 hz.1) hz.2.2 hzt⟩, hz.2.1⟩
    exact ((hlt (π y) ⟨⟨h1.1, (hsubt (connectedComponentIn_subset _ _ h2)).1.2⟩,
      h1.2⟩).of_subset hsub).trans (Linked.symm (connectedComponentIn_mono y hsubt h2))

end

end DefectTQFT.Net
