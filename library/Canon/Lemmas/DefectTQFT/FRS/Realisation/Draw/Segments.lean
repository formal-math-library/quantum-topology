/-
The segments of a divided net, cut at its points.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Cuts
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Drawn

/-!
# Segments between the points of a divided net

Cut segments with their rays cover the net, disjointly from one another, so each segment with its
two rays is a whole part of the net between the chosen points. For a divided net a segment inside
the surface therefore has one end at a vertex and one at an edge, and any other segment lies on
the boundary.

## Main results

* `DefectTQFT.Net.IsCuts.component_subset`: a part of the net is a segment with its two rays.
* `DefectTQFT.FRS.IsDivision.ends_of_interior`: an inner segment joins a vertex to an edge.
-/

open Set Metric Topology Filter RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.Net

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {ι : Type*}
  {n : ι → ℕ} {G P : Set X} {D : ι → Disc X} {θ : ∀ i, Fin (n i) → ℝ → ℝ}
  {a : ∀ i, Fin (n i) → ℝ} {S : Type*} {γ : S → ℝ → X} {slot : S × Bool → Σ i, Fin (n i)}

namespace IsCuts

variable (h : IsCuts G P D θ a γ slot)
include h

/-- A segment avoids the chosen points. -/
theorem mem_sdiff (σ : S) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : γ σ s ∈ G \ P :=
  connectedComponentIn_subset _ _ (h.subset σ s hs)

variable (hstar : ∀ i, IsStar G (D i) (θ i))
include hstar

/-- A segment meets a ray only if it ends on it, and then beyond the slot. -/
theorem slot_eq_of_eq_rayCurve (ha : ∀ i j, a i j ∈ Ioo 0 (D i).radius) {σ : S} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {i : ι} {j : Fin (n i)} {ρ : ℝ} (hρ : ρ ∈ Ioc 0 (D i).radius)
    (he : γ σ s = (D i).rayCurve (θ i) j ρ) : ∃ e, slot (σ, e) = ⟨i, j⟩ ∧ a i j ≤ ρ := by
  obtain ⟨e, j', he', ρ', hρ', hx, -⟩ := h.tail i σ s hs
    (he ▸ ((hstar i).rayCurve_mem (Ioc_subset_Icc_self hρ)).2)
  obtain ⟨rfl, rfl⟩ := (hstar i).rayCurve_injective ⟨(ha i j').1.trans_le hρ'.1, hρ'.2⟩
    (Ioc_subset_Icc_self hρ) (hx.symm.trans he)
  exact ⟨e, he', hρ'.1⟩

omit h hstar in
/-- A segment with its two rays. -/
private theorem isClosed_piece [T2Space X] (h : IsCuts G P D θ a γ slot)
    (hstar : ∀ i, IsStar G (D i) (θ i)) (ha : ∀ i j, a i j ∈ Ioo 0 (D i).radius) (σ : S) :
    IsClosed (γ σ '' Icc 0 1 ∪ ⋃ e, (D (slot (σ, e)).1).rayCurve (θ _) (slot (σ, e)).2 ''
      Icc 0 (a _ (slot (σ, e)).2)) :=
  ((isCompact_Icc.image_of_continuousOn (h.smooth σ).continuousOn).isClosed).union
    (isClosed_iUnion_of_finite fun _ => (isCompact_Icc.image_of_continuousOn
      (((hstar _).continuousOn_rayCurve _).mono (Icc_subset_Icc_right (ha _ _).2.le))).isClosed)

/-- **The part of the net through a segment is the segment with its two rays.** -/
theorem component_subset [T2Space X] [Finite S] (ha : ∀ i j, a i j ∈ Ioo 0 (D i).radius)
    (hP : range (fun i => (D i).centrePt) = P)
    (hapart : ∀ i i', i ≠ i' → Disjoint (D i).carrier (D i').carrier) (σ : S) :
    connectedComponentIn (G \ P) (γ σ 0) ⊆ γ σ '' Icc 0 1 ∪
      ⋃ e, (D (slot (σ, e)).1).rayCurve (θ _) (slot (σ, e)).2 ''
        Icc 0 (a _ (slot (σ, e)).2) := by
  set K : S → Set X := fun σ => γ σ '' Icc 0 1 ∪
    ⋃ e, (D (slot (σ, e)).1).rayCurve (θ _) (slot (σ, e)).2 '' Icc 0 (a _ (slot (σ, e)).2)
    with hK
  -- a point of `G \ P` on a ray
  have hray : ∀ x ∈ G \ P, ∀ σ e, ∀ ρ ∈ Icc 0 (a _ (slot (σ, e)).2),
      x = (D (slot (σ, e)).1).rayCurve (θ _) (slot (σ, e)).2 ρ →
        ρ ∈ Ioc 0 (D (slot (σ, e)).1).radius := by
    intro x hx σ e ρ hρ he
    refine ⟨hρ.1.lt_of_ne fun h0 => hx.2 (hP ▸ ⟨(slot (σ, e)).1, ?_⟩),
      hρ.2.trans (ha _ _).2.le⟩
    rw [he, ← h0]
    simp [Disc.rayCurve, Disc.centrePt]
  -- the pieces are apart
  have hone : ∀ x ∈ G \ P, ∀ σ σ', x ∈ K σ → x ∈ K σ' → σ = σ' := by
    have key : ∀ x ∈ G \ P, ∀ σ σ', ∀ e, ∀ ρ ∈ Icc 0 (a _ (slot (σ', e)).2),
        x = (D (slot (σ', e)).1).rayCurve (θ _) (slot (σ', e)).2 ρ → x ∈ K σ → σ = σ' := by
      intro x hx σ σ' e ρ hρ he hσ
      have hρ' := hray x hx σ' e ρ hρ he
      rcases hσ with ⟨s, hs, hsx⟩ | hσ
      · obtain ⟨e', he', -⟩ := h.slot_eq_of_eq_rayCurve hstar ha hs hρ' (hsx.trans he)
        exact (Prod.mk.inj (h.bijective.1 (he'.trans (Sigma.eta _)))).1
      · obtain ⟨e', r, hr, hre⟩ := mem_iUnion.1 hσ
        have hr' := hray x hx σ e' r hr hre.symm
        have heq := hre.trans he
        revert hr' heq hρ' hρ hr hre he
        generalize hy : slot (σ, e') = y
        generalize hy' : slot (σ', e) = y'
        obtain ⟨i, j⟩ := y
        obtain ⟨i', j'⟩ := y'
        intro hρ he hρ' hr hre hr' heq
        obtain rfl : i = i' := by
          by_contra hne
          exact (hapart i i' hne).notMem_of_mem_left
            ((hstar i).rayCurve_mem (Ioc_subset_Icc_self hr')).2
            (heq ▸ ((hstar i').rayCurve_mem (Ioc_subset_Icc_self hρ')).2)
        obtain ⟨rfl, -⟩ := (hstar i).rayCurve_injective hr' (Ioc_subset_Icc_self hρ') heq
        exact (Prod.mk.inj (h.bijective.1 (hy.trans hy'.symm))).1
    intro x hx σ σ' hσ hσ'
    rcases hσ' with ⟨s', hs', hx'⟩ | hσ'
    · rcases hσ with ⟨s, hs, hx''⟩ | hσ
      · exact (h.injective σ σ' s hs s' hs' (hx''.trans hx'.symm)).1
      · obtain ⟨e, r, hr, hre⟩ := mem_iUnion.1 hσ
        exact (key x hx σ' σ e r hr hre.symm (Or.inl ⟨s', hs', hx'⟩)).symm
    · obtain ⟨e, r, hr, hre⟩ := mem_iUnion.1 hσ'
      exact key x hx σ σ' e r hr hre.symm hσ
  -- they cover
  have hall : ∀ x ∈ G \ P, ∃ σ, x ∈ K σ := by
    intro x hx
    rcases h.cover x hx.1 with ⟨i, rfl⟩ | ⟨i, j, ρ, hρ, rfl⟩ | ⟨σ, s, hs, rfl⟩
    · exact absurd (hP ▸ ⟨i, rfl⟩) hx.2
    · obtain ⟨⟨σ, e⟩, hse⟩ := h.bijective.2 ⟨i, j⟩
      refine ⟨σ, Or.inr (mem_iUnion.2 ⟨e, ?_⟩)⟩
      rw [hse]
      exact mem_image_of_mem _ (Ioo_subset_Icc_self hρ)
    · exact ⟨σ, Or.inl (mem_image_of_mem _ hs)⟩
  set C := connectedComponentIn (G \ P) (γ σ 0) with hC
  have h0 : γ σ 0 ∈ C := mem_connectedComponentIn (h.mem_sdiff σ (left_mem_Icc.2 zero_le_one))
  have hCsub : C ⊆ G \ P := connectedComponentIn_subset _ _
  intro x hx
  obtain ⟨τ, hτ⟩ := hall x (hCsub hx)
  by_cases hτσ : τ = σ
  · exact hτσ ▸ hτ
  obtain ⟨y, hy, hy1, hy2⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
    (K σ) (⋃ τ : {τ : S // τ ≠ σ}, K τ) (isClosed_piece h hstar ha σ)
    (isClosed_iUnion_of_finite fun τ => isClosed_piece h hstar ha _)
    (fun z hz => by
      obtain ⟨τ', hτ'⟩ := hall z (hCsub hz)
      by_cases hτσ' : τ' = σ
      · exact Or.inl (hτσ' ▸ hτ')
      · exact Or.inr (mem_iUnion.2 ⟨⟨τ', hτσ'⟩, hτ'⟩))
    ⟨γ σ 0, h0, Or.inl (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))⟩
    ⟨x, hx, mem_iUnion.2 ⟨⟨τ, hτσ⟩, hτ⟩⟩
  obtain ⟨⟨τ', hne⟩, hy2⟩ := mem_iUnion.1 hy2
  exact absurd (hone y (hCsub hy) σ τ' hy1 hy2).symm hne

/-- A chosen point at the edge of the part of a segment is the centre at one of its ends. -/
theorem exists_end_eq [T2Space X] [Finite S] (ha : ∀ i j, a i j ∈ Ioo 0 (D i).radius)
    (hP : range (fun i => (D i).centrePt) = P)
    (hapart : ∀ i i', i ≠ i' → Disjoint (D i).carrier (D i').carrier) {σ : S} {i : ι}
    (hi : (D i).centrePt ∈ closure (connectedComponentIn (G \ P) (γ σ 0))) :
    ∃ e, (slot (σ, e)).1 = i := by
  rcases (isClosed_piece h hstar ha σ).closure_subset_iff.2
    (h.component_subset hstar ha hP hapart σ) hi with ⟨s, hs, hsx⟩ | hi
  · exact absurd (hsx.symm ▸ (h.mem_sdiff σ hs).2) (not_not.2 (hP ▸ ⟨i, rfl⟩))
  · obtain ⟨e, r, hr, hre⟩ := mem_iUnion.1 hi
    have hmem := ((hstar _).rayCurve_mem (j := (slot (σ, e)).2) (ρ := r)
      ⟨hr.1, hr.2.trans (ha _ _).2.le⟩).2
    rw [hre] at hmem
    refine ⟨e, by_contra fun hne => (hapart _ _ hne).notMem_of_mem_left hmem ?_⟩
    exact (D i).openPart_subset_carrier (D i).centrePt_mem_openPart

end IsCuts

end DefectTQFT.Net

namespace DefectTQFT.FRS

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {M G V E : Set X}

namespace IsDivision

variable (hdiv : IsDivision M G V E) (hG : Net.IsNet G)
include hdiv

omit hG in
/-- Off the points of a division the net is straight. -/
theorem exists_line {x : X} (hx : x ∈ G \ (V ∪ E)) : ∃ (W : Net.Disc X) (t : ℝ),
    W.centrePt = x ∧ Net.IsStar G W ![fun _ => t, fun _ => t + Real.pi] :=
  hdiv.straight x ⟨hx.1, fun h => hx.2 (Or.inl h)⟩

include hG

/-- Every component of a divided net has a point of the division. -/
theorem component_inter_nonempty {x : X} (hx : x ∈ G) :
    (connectedComponentIn G x ∩ (V ∪ E)).Nonempty := by
  by_cases hxP : x ∈ V ∪ E
  · exact ⟨x, mem_connectedComponentIn hx, hxP⟩
  by_cases hxi : x ∈ (𝓡∂ 2).interior X
  · obtain ⟨a, ha, e, -, hcl⟩ := hdiv.segment x ⟨hx, hxP⟩ hxi
    refine ⟨a, ?_, Or.inl ha⟩
    have hsub : closure (connectedComponentIn (G \ (V ∪ E)) x) ⊆ G :=
      hG.isClosed.closure_subset_iff.2 ((connectedComponentIn_subset _ _).trans sdiff_subset)
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn (show x ∈ G \ (V ∪ E) from ⟨hx, hxP⟩))) hsub
      (hcl ▸ mem_insert _ _)
  · rw [← ModelWithCorners.compl_boundary, notMem_compl_iff] at hxi
    obtain ⟨a, ha, haV⟩ := hdiv.circle x hxi
    exact ⟨a, connectedComponentIn_mono _ hG.boundary_subset ha, Or.inl haV⟩

variable {n : ↥(V ∪ E) → ℕ} {D : ↥(V ∪ E) → Net.Disc X}
  {θ : ∀ i, Fin (n i) → ℝ → ℝ} {a : ∀ i, Fin (n i) → ℝ} {S : Type*} {γ : S → ℝ → X}
  {slot : S × Bool → Σ i, Fin (n i)}

omit hG in
/-- **An inner segment runs between a vertex and an edge.** -/
theorem ends_of_interior [T2Space X] [Finite S] (hD : ∀ i, (D i).centrePt = i.1)
    (h : Net.IsCuts G (V ∪ E) D θ a γ slot) (hstar : ∀ i, Net.IsStar G (D i) (θ i))
    (ha : ∀ i j, a i j ∈ Ioo 0 (D i).radius)
    (hapart : ∀ i i', i ≠ i' → Disjoint (D i).carrier (D i').carrier) {σ : S}
    (hσ : γ σ 0 ∈ (𝓡∂ 2).interior X) :
    (slot (σ, false)).1.1 ∈ E ↔ (slot (σ, true)).1.1 ∉ E := by
  have hP : range (fun i => (D i).centrePt) = V ∪ E := by
    simp only [hD, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
  have h0 := h.mem_sdiff σ (left_mem_Icc.2 zero_le_one)
  obtain ⟨v, hv, e, he, hcl⟩ := hdiv.segment _ h0 hσ
  obtain ⟨ev, hev⟩ := h.exists_end_eq hstar ha hP hapart (σ := σ) (i := ⟨v, Or.inl hv⟩)
    (by rw [hD, hcl]; exact mem_insert _ _)
  obtain ⟨ee, hee⟩ := h.exists_end_eq hstar ha hP hapart (σ := σ) (i := ⟨e, Or.inr he⟩)
    (by rw [hD, hcl]; exact mem_insert_of_mem _ (mem_insert _ _))
  have hev' : (slot (σ, ev)).1.1 ∉ E := by
    rw [hev]
    exact hdiv.disjoint.notMem_of_mem_left hv
  have hee' : (slot (σ, ee)).1.1 ∈ E := by rw [hee]; exact he
  cases ev <;> cases ee
  · exact absurd hee' hev'
  · exact iff_of_false hev' (not_not.2 hee')
  · exact iff_of_true hee' hev'
  · exact absurd hee' hev'

omit hG in
/-- A segment is inside or on the boundary. -/
theorem segment_interior_iff [T2Space X] [IsManifold (𝓡∂ 2) ∞ X]
    (h : Net.IsCuts G (V ∪ E) D θ a γ slot) (σ : S) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    γ σ s ∈ (𝓡∂ 2).interior X ↔ γ σ 0 ∈ (𝓡∂ 2).interior X := by
  refine ⟨fun hi => ?_, fun hi => Net.segment_subset_interior (fun x => hdiv.exists_line) hi
    (h.subset σ s hs)⟩
  refine Net.segment_subset_interior (fun x => hdiv.exists_line) hi ?_
  rw [← connectedComponentIn_eq (h.subset σ s hs)]
  exact mem_connectedComponentIn (h.mem_sdiff σ (left_mem_Icc.2 zero_le_one))

end IsDivision

end DefectTQFT.FRS

end
