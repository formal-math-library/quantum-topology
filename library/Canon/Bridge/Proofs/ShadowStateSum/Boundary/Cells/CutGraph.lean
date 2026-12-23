/-
A ball less a neighbourhood of a graph in its boundary sphere.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Cells.GraphScale

/-!
# Cutting a graph off a ball

In a finite complex let the vertices in `P` span the plane, and let a set `Γ` of them be such that
no face has more than two in it and the link of each face with vertices in `Γ` is a ball whose
sphere is its part in the plane.  Then the points where four times each weight at `Γ` and the total
weight there add up to at most one are carried onto the whole space, their part in the plane and
the level onto the plane.  The vertices are pushed off first, then the edges, then the weights are
scaled.

## Main results

* `Canon.ShadowRow.exists_cutGraph`: the cut.
-/

noncomputable section

open Set Metric Geometry Geometry.SimplicialComplex Canon Topology

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {Γ : Finset E} {y : E} {P : Set E}

/-- The links of the faces in `Γ` are balls with spheres in the plane. -/
def HasBallLinks (T : SimplicialComplex ℝ E) (P : Set E) (Γ : Finset E) : Prop :=
  ∀ σ ∈ T.faces, σ ⊆ Γ → ∃ (n : ℕ) (φ : (Fin n → ℝ) → E), ContinuousOn φ (closedBall 0 1) ∧
    BijOn φ (closedBall 0 1) (T.link σ).space ∧
      ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, φ x ∈ vertexPlane T P ↔ ‖x‖ = 1

/-- A finite sum of coordinates is continuous. -/
theorem continuousOn_sum_bary [FiniteDimensional ℝ E] (hT : T.faces.Finite) (s : Finset E) :
    ContinuousOn (fun y ↦ ∑ u ∈ s, bary T u y) T.space :=
  continuousOn_finsetSum _ fun u _ ↦ continuousOn_bary hT u

omit [DecidableEq E] in
/-- Conditions on the coordinates cut out closed sets. -/
theorem isClosed_setOf_mem (hT : T.faces.Finite) {f : E → ℝ} (hf : ContinuousOn f T.space)
    {C : Set ℝ} (hC : IsClosed C) : IsClosed {y | y ∈ T.space ∧ f y ∈ C} :=
  hf.preimage_isClosed_of_isClosed
    (hT.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed hC

/-- The vertices in `Γ` with positive weight at a point span a face with at most two vertices. -/
theorem exists_support (hΓ : ∀ t ∈ T.faces, (t ∩ Γ).card ≤ 2) (hy : y ∈ T.space) :
    ∃ S ⊆ Γ, S.card ≤ 2 ∧ (S.Nonempty → S ∈ T.faces) ∧ (∀ u ∈ Γ, u ∈ S ↔ 0 < bary T u y) ∧
      ∑ u ∈ Γ, bary T u y = ∑ u ∈ S, bary T u y := by
  obtain ⟨t, ht, hyt⟩ := exists_face_mem_openFace T hy
  obtain ⟨hnn, hout, -, -⟩ := bary_spec ht (openFace_subset_convexHull t hyt)
  refine ⟨t ∩ Γ, Finset.inter_subset_right, hΓ t ht,
    fun hne ↦ T.down_closed ht Finset.inter_subset_left hne, fun u hu ↦ ?_, ?_⟩
  · rw [Finset.mem_inter, and_iff_left hu, bary_pos_iff ht hyt]
  · exact (Finset.sum_subset Finset.inter_subset_right fun u hu hu' ↦
      hout u fun h ↦ hu' (Finset.mem_inter.2 ⟨h, hu⟩)).symm

/-- Where the weights at `Γ` are at most `3 / 4`, a pair with sum at least `4 / 5` has all the
weight at `Γ`, and its two weights are positive. -/
theorem pair_of_le (hΓ : ∀ t ∈ T.faces, (t ∩ Γ).card ≤ 2) (hy : y ∈ T.space) {e : Finset E}
    (he : e ⊆ Γ) (hec : e.card = 2) (hle : ∀ u ∈ Γ, bary T u y ≤ 3 / 4)
    (h : 4 / 5 ≤ ∑ u ∈ e, bary T u y) :
    (∀ u ∈ e, 0 < bary T u y) ∧ (∀ u ∈ Γ, u ∉ e → bary T u y = 0) ∧
      ∑ u ∈ Γ, bary T u y = ∑ u ∈ e, bary T u y := by
  obtain ⟨S, hS, hSc, -, hSy, hsum⟩ := exists_support hΓ hy
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hec
  rw [Finset.sum_pair hab] at h
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at he
  have ha : 0 < bary T a y := by linarith [hle b he.2]
  have hb : 0 < bary T b y := by linarith [hle a he.1]
  have heS : ({a, b} : Finset E) ⊆ S := by
    simp [Finset.insert_subset_iff, (hSy a he.1).2 ha, (hSy b he.2).2 hb]
  have hSe : ({a, b} : Finset E) = S :=
    Finset.eq_of_subset_of_card_le heS (hSc.trans_eq (Finset.card_pair hab).symm)
  refine ⟨fun u hu ↦ ?_, fun u hu hne ↦ ?_, hsum.trans (by rw [hSe])⟩
  · rcases Finset.mem_insert.1 hu with rfl | hu
    exacts [ha, Finset.mem_singleton.1 hu ▸ hb]
  · exact le_antisymm (not_lt.1 fun h ↦ hne (hSe ▸ (hSy u hu).2 h)) (bary_nonneg hy u)

variable [FiniteDimensional ℝ E] (hT : T.faces.Finite) (hΓP : ↑Γ ⊆ P)
  (hΓ : ∀ t ∈ T.faces, (t ∩ Γ).card ≤ 2) (hlink : HasBallLinks T P Γ)
include hT hΓP hΓ hlink

omit hΓ in
/-- The vertices are pushed off. -/
theorem exists_cutVertices :
    ∃ G : E → E, ContinuousOn G {y | y ∈ T.space ∧ ∀ u ∈ Γ, bary T u y ≤ 3 / 4} ∧
      BijOn G {y | y ∈ T.space ∧ ∀ u ∈ Γ, bary T u y ≤ 3 / 4} T.space ∧
        ∀ y ∈ {y | y ∈ T.space ∧ ∀ u ∈ Γ, bary T u y ≤ 3 / 4},
          (y ∈ vertexPlane T P ∨ ∃ u ∈ Γ, bary T u y = 3 / 4) ↔ G y ∈ vertexPlane T P := by
  classical
  set I := Γ.filter fun u ↦ {u} ∈ T.faces with hI
  set S : E → ℝ → Set E := fun u c ↦ {y | y ∈ T.space ∧ bary T u y ∈ Icc (1 / 2) c} with hS
  set B := {y | y ∈ T.space ∧ ∀ u ∈ Γ, bary T u y ≤ 1 / 2} with hB
  have other : ∀ {y u w}, y ∈ T.space → 1 / 2 ≤ bary T u y → w ≠ u → bary T w y ≤ 1 / 2 := by
    intro y u w hy hu hne
    have := sum_bary_le_one hy {w, u}
    rw [Finset.sum_pair hne] at this
    linarith
  have hpiece : ∀ u ∈ I, ∃ g : E → E, (ContinuousOn g (S u (3 / 4)) ∧
      BijOn g (S u (3 / 4)) (S u 1) ∧ ∀ y ∈ S u (3 / 4), bary T u y = 1 / 2 → g y = y) ∧
        ∀ y ∈ S u (3 / 4),
          (y ∈ vertexPlane T P ∨ bary T u y = 3 / 4 ↔ g y ∈ vertexPlane T P) := by
    intro u hu
    obtain ⟨huΓ, huT⟩ := Finset.mem_filter.1 hu
    obtain ⟨n, φ, hφ, hbij, hrim⟩ := hlink {u} huT (Finset.singleton_subset_iff.2 huΓ)
    obtain ⟨g, hg, hgb, hfix, hgp⟩ := exists_starCollapse (β₀ := 1 / 2) (β₁ := 3 / 4)
      (ω := fun _ β _ ↦ β) hφ hbij hrim (by simpa using hΓP huΓ) (isCompact_singleton (x := (0 : ℝ)))
      (by norm_num) (by norm_num) (fun _ _ ↦ continuous_snd)
      (fun _ _ β hβ ↦ ⟨fun _ _ ↦ by linarith [hβ.1], by simp⟩)
      (fun l hl l' hl' _ _ _ ↦ (mem_singleton_iff.1 hl).trans (mem_singleton_iff.1 hl').symm)
    have he : ∀ c, starPart T {u} {(0 : ℝ)} (fun _ β _ ↦ β) (1 / 2) c = S u c := fun c ↦ by
      ext y
      simp [starPart, hS]
    simp only [he, Finset.sum_singleton] at hg hgb hfix hgp
    exact ⟨g, ⟨hg, hgb, hfix⟩, fun y hy ↦ (hgp y hy).1⟩
  choose! g hg hgR using hpiece
  obtain ⟨G, hGc, hGb, hGp⟩ := exists_glue_pieces (B := B) (I := I) (g := g)
    (S := fun u ↦ S u (3 / 4)) (T := fun u ↦ S u 1)
    (P := fun y ↦ y ∈ vertexPlane T P ∨ ∃ u ∈ Γ, bary T u y = 3 / 4)
    (Q := fun y ↦ y ∈ vertexPlane T P)
    (by
      have : B = T.space ∩ ⋂ u ∈ Γ, {y | y ∈ T.space ∧ bary T u y ∈ Iic (1 / 2)} := by
        ext y
        simp only [hB, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_Iic]
        exact ⟨fun h ↦ ⟨h.1, fun u hu ↦ ⟨h.1, h.2 u hu⟩⟩, fun h ↦ ⟨h.1, fun u hu ↦ (h.2 u hu).2⟩⟩
      rw [this]
      exact (hT.isCompact_biUnion fun s _ ↦
        s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed.inter
          (isClosed_biInter fun u _ ↦ isClosed_setOf_mem hT (continuousOn_bary hT u) isClosed_Iic))
    (fun u _ ↦ isClosed_setOf_mem hT (continuousOn_bary hT u) isClosed_Icc)
    (fun u _ w _ hne y hy ↦ ⟨hy.1.1, fun z _ ↦ by
      rcases eq_or_ne z u with rfl | h
      · exact other hy.1.1 hy.2.2.1 hne
      · exact other hy.1.1 hy.1.2.1 h⟩)
    (fun u _ w _ hne y hy ↦ ⟨hy.1.1, fun z _ ↦ by
      rcases eq_or_ne z u with rfl | h
      · exact other hy.1.1 hy.2.2.1 hne
      · exact other hy.1.1 hy.1.2.1 h⟩)
    (fun u hu y hy ↦ ⟨hy.1.1, hy.1.2.1,
      (hy.2.2 u (Finset.mem_filter.1 hu).1).trans (by norm_num)⟩)
    (fun u hu ↦ ⟨(hg u hu).1, (hg u hu).2.1, fun y hy ↦ (hg u hu).2.2 y hy.1
      (le_antisymm (hy.2.2 u (Finset.mem_filter.1 hu).1) hy.1.2.1)⟩)
    (fun y hy ↦ or_iff_left fun ⟨u, hu, h⟩ ↦ by linarith [hy.2 u hu])
    (fun u hu y hy ↦ by
      rw [← hgR u hu y hy]
      refine or_congr_right ⟨fun ⟨w, hw, h⟩ ↦ ?_, fun h ↦ ⟨u, (Finset.mem_filter.1 hu).1, h⟩⟩
      rcases eq_or_ne w u with rfl | hne
      · exact h
      · linarith [other hy.1 hy.2.1 hne])
  have hunion : ∀ c, B ∪ ⋃ u ∈ I, S u c ⊆ T.space := fun c y hy ↦ by
    rcases hy with hy | hy
    · exact hy.1
    · obtain ⟨u, -, hyu⟩ := mem_iUnion₂.1 hy
      exact hyu.1
  have hmem : ∀ y ∈ T.space, ∀ c, (∀ u ∈ Γ, bary T u y ≤ c) → y ∈ B ∪ ⋃ u ∈ I, S u c := by
    intro y hy c hc
    by_cases h : ∀ u ∈ Γ, bary T u y ≤ 1 / 2
    · exact .inl ⟨hy, h⟩
    push Not at h
    obtain ⟨u, hu, hlt⟩ := h
    obtain ⟨t, ht, hyt⟩ := exists_face_mem_openFace T hy
    have hut : u ∈ t := (bary_pos_iff ht hyt u).1 (by linarith)
    exact .inr (mem_biUnion (Finset.mem_filter.2 ⟨hu, T.down_closed ht
      (Finset.singleton_subset_iff.2 hut) (Finset.singleton_nonempty u)⟩) ⟨hy, hlt.le, hc u hu⟩)
  have h34 : B ∪ ⋃ u ∈ I, S u (3 / 4) =
      {y | y ∈ T.space ∧ ∀ u ∈ Γ, bary T u y ≤ 3 / 4} := by
    refine Subset.antisymm (fun y hy ↦ ⟨hunion _ hy, fun u hu ↦ ?_⟩) fun y hy ↦ hmem y hy.1 _ hy.2
    rcases hy with hy | hy
    · linarith [hy.2 u hu]
    · obtain ⟨w, -, hyw⟩ := mem_iUnion₂.1 hy
      rcases eq_or_ne u w with rfl | hne
      · exact hyw.2.2
      · linarith [other hyw.1 hyw.2.1 hne]
  have h1 : B ∪ ⋃ u ∈ I, S u 1 = T.space :=
    (hunion 1).antisymm fun y hy ↦ hmem y hy 1 fun u _ ↦ by simpa using sum_bary_le_one hy {u}
  rw [h34] at hGc hGp
  rw [h34, h1] at hGb
  exact ⟨G, hGc, hGb, hGp⟩

/-- The edges are pushed off. -/
theorem exists_cutEdges :
    ∃ G : E → E,
      ContinuousOn G {y | y ∈ T.space ∧ (∀ u ∈ Γ, bary T u y ≤ 3 / 4) ∧
        ∑ u ∈ Γ, bary T u y ≤ 9 / 10} ∧
      BijOn G {y | y ∈ T.space ∧ (∀ u ∈ Γ, bary T u y ≤ 3 / 4) ∧ ∑ u ∈ Γ, bary T u y ≤ 9 / 10}
        {y | y ∈ T.space ∧ ∀ u ∈ Γ, bary T u y ≤ 3 / 4} ∧
      ∀ y ∈ {y | y ∈ T.space ∧ (∀ u ∈ Γ, bary T u y ≤ 3 / 4) ∧ ∑ u ∈ Γ, bary T u y ≤ 9 / 10},
        (y ∈ vertexPlane T P ∨ (∃ u ∈ Γ, bary T u y = 3 / 4) ∨
            ∑ u ∈ Γ, bary T u y = 9 / 10) ↔
          (G y ∈ vertexPlane T P ∨ ∃ u ∈ Γ, bary T u (G y) = 3 / 4) := by
  classical
  set I := (Γ.powersetCard 2).filter fun e ↦ e ∈ T.faces with hI
  set L := {y | y ∈ T.space ∧ ∀ u ∈ Γ, bary T u y ≤ 3 / 4} with hL
  set S : Finset E → ℝ → Set E :=
    fun e c ↦ {y | y ∈ L ∧ ∑ u ∈ e, bary T u y ∈ Icc (4 / 5) c} with hS
  set B := {y | y ∈ L ∧ ∑ u ∈ Γ, bary T u y ≤ 4 / 5} with hB
  have hIm : ∀ {e}, e ∈ I → e ⊆ Γ ∧ e.card = 2 ∧ e ∈ T.faces := fun he ↦
    ⟨(Finset.mem_powersetCard.1 (Finset.mem_filter.1 he).1).1,
      (Finset.mem_powersetCard.1 (Finset.mem_filter.1 he).1).2, (Finset.mem_filter.1 he).2⟩
  have hall : ∀ {e c y}, e ∈ I → y ∈ S e c →
      (∀ u ∈ e, 0 < bary T u y) ∧ (∀ u ∈ Γ, u ∉ e → bary T u y = 0) ∧
        ∑ u ∈ Γ, bary T u y = ∑ u ∈ e, bary T u y :=
    fun he hy ↦ pair_of_le hΓ hy.1.1 (hIm he).1 (hIm he).2.1 hy.1.2 hy.2.1
  have hpiece : ∀ e ∈ I, ∃ g : E → E, (ContinuousOn g (S e (9 / 10)) ∧
      BijOn g (S e (9 / 10)) (S e 1) ∧
        ∀ y ∈ S e (9 / 10), ∑ u ∈ e, bary T u y = 4 / 5 → g y = y) ∧
      ∀ y ∈ S e (9 / 10),
        (y ∈ vertexPlane T P ∨ ∑ u ∈ e, bary T u y = 9 / 10 ↔ g y ∈ vertexPlane T P) ∧
          ((∃ u ∈ e, bary T u y = 3 / 4) ↔ ∃ u ∈ e, bary T u (g y) = 3 / 4) := by
    intro e he
    obtain ⟨heΓ, hec, heT⟩ := hIm he
    obtain ⟨n, φ, hφ, hbij, hrim⟩ := hlink e heT heΓ
    obtain ⟨a, b, hab, hee⟩ := Finset.card_eq_two.1 hec
    let ω : ℝ → ℝ → E → ℝ := fun l β u ↦
      if u = a then β - 3 / 4 + l * (3 / 2 - β) else 3 / 4 - l * (3 / 2 - β)
    have hωa : ∀ l β, ω l β a = β - 3 / 4 + l * (3 / 2 - β) := fun l β ↦ if_pos rfl
    have hωb : ∀ l β, ω l β b = 3 / 4 - l * (3 / 2 - β) := fun l β ↦ if_neg hab.symm
    have hmem : ∀ {p : E → Prop}, (∀ u ∈ e, p u) ↔ p a ∧ p b := by simp [hee]
    have hex : ∀ {p : E → Prop}, (∃ u ∈ e, p u) ↔ p a ∨ p b := by simp [hee]
    have hsum : ∀ f : E → ℝ, ∑ u ∈ e, f u = f a + f b := fun f ↦ by rw [hee, Finset.sum_pair hab]
    obtain ⟨g, hg, hgb, hfix, hgp⟩ := exists_starCollapse (β₀ := 4 / 5) (β₁ := 9 / 10) (ω := ω)
      hφ hbij hrim ((Finset.coe_subset.2 heΓ).trans hΓP) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (by norm_num) (by norm_num)
      (fun u _ ↦ by
        simp only [ω]
        split_ifs <;> fun_prop)
      (fun l hl β hβ ↦ by
        refine ⟨hmem.2 ⟨?_, ?_⟩, by rw [hsum, hωa, hωb]; ring⟩
        · rw [hωa]; nlinarith [hl.1, hl.2, hβ.1, hβ.2]
        · rw [hωb]; nlinarith [hl.1, hl.2, hβ.1, hβ.2])
      (fun l _ l' _ β hβ h ↦ by
        have := (hmem.1 h).1
        rw [hωa, hωa] at this
        exact mul_right_cancel₀ (by linarith [hβ.2] : (3 / 2 : ℝ) - β ≠ 0) (by linarith))
    have hpart : ∀ c ≤ 1, starPart T e (Icc 0 1) ω (4 / 5) c = S e c := fun c hc ↦ by
      ext y
      constructor
      · rintro ⟨hy, hβ, l, hl, hw⟩
        refine ⟨⟨hy, fun u hu ↦ ?_⟩, hβ⟩
        have h1 := hw a (by simp [hee])
        have h2 := hw b (by simp [hee])
        rw [hωa] at h1
        rw [hωb] at h2
        by_cases hue : u ∈ e
        · rw [hee, Finset.mem_insert, Finset.mem_singleton] at hue
          rcases hue with rfl | rfl <;> nlinarith [hl.1, hl.2, hβ.1, hβ.2]
        · have hadd : bary T u y + ∑ z ∈ e, bary T z y ≤ 1 := by
            rw [← Finset.sum_insert (f := fun z ↦ bary T z y) hue]
            exact sum_bary_le_one hy _
          linarith [hβ.1]
      · rintro ⟨⟨hy, hle⟩, hβ⟩
        refine ⟨hy, hβ, ?_⟩
        have ha := hle a (heΓ (by simp [hee]))
        have hb := hle b (heΓ (by simp [hee]))
        have hsy := hsum fun u ↦ bary T u y
        set β := ∑ u ∈ e, bary T u y
        have hd : (0 : ℝ) < 3 / 2 - β := by linarith [hβ.2]
        refine ⟨(bary T a y - (β - 3 / 4)) / (3 / 2 - β),
          ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩, hmem.2 ⟨?_, ?_⟩⟩
        · rw [hωa, div_mul_cancel₀ _ hd.ne']; ring
        · rw [hωb, div_mul_cancel₀ _ hd.ne']; linarith
    rw [hpart _ (by norm_num)] at hg hgb hfix hgp
    rw [hpart 1 le_rfl] at hgb
    refine ⟨g, ⟨hg, hgb, hfix⟩, fun y hy ↦ ⟨(hgp y hy).1, ?_⟩⟩
    obtain ⟨-, l, hl, h1, h2⟩ := hgp y hy
    have key : ∀ z : E, ∑ u ∈ e, bary T u z ∈ Icc (4 / 5) (1 : ℝ) →
        (∀ u ∈ e, bary T u z = ω l (∑ u ∈ e, bary T u z) u) →
          ((∃ u ∈ e, bary T u z = 3 / 4) ↔ l = 0 ∨ l = 1) := fun z hz hw ↦ by
      rw [hex, (hmem.1 hw).1, (hmem.1 hw).2, hωa, hωb]
      have hd : (0 : ℝ) < 3 / 2 - ∑ u ∈ e, bary T u z := by linarith [hz.2]
      constructor
      · rintro (h | h)
        · exact .inr (mul_right_cancel₀ hd.ne' (by linarith))
        · exact .inl (mul_right_cancel₀ hd.ne' (by linarith))
      · rintro (rfl | rfl)
        · exact .inr (by ring)
        · exact .inl (by ring)
    rw [key y ⟨hy.2.1, hy.2.2.trans (by norm_num)⟩ h1, key (g y) (hgb.mapsTo hy).2 h2]
  choose! g hg hgR using hpiece
  have hmeet : ∀ {e e'}, e ∈ I → e' ∈ I → e ≠ e' → ∀ {c c'}, S e c ∩ S e' c' ⊆ B := by
    intro e e' he he' hne c c' y hy
    exfalso
    refine hne (Finset.eq_of_subset_of_card_le (fun u hu ↦ by_contra fun h ↦ ?_)
      (by rw [(hIm he).2.1, (hIm he').2.1]))
    have := (hall he' hy.2).2.1 u ((hIm he).1 hu) h
    linarith [(hall he hy.1).1 u hu]
  have hclosedL : IsClosed L := by
    have : L = T.space ∩ ⋂ u ∈ Γ, {y | y ∈ T.space ∧ bary T u y ∈ Iic (3 / 4)} := by
      ext y
      simp only [hL, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_Iic]
      exact ⟨fun h ↦ ⟨h.1, fun u hu ↦ ⟨h.1, h.2 u hu⟩⟩, fun h ↦ ⟨h.1, fun u hu ↦ (h.2 u hu).2⟩⟩
    rw [this]
    exact (hT.isCompact_biUnion fun s _ ↦
      s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed.inter
        (isClosed_biInter fun u _ ↦ isClosed_setOf_mem hT (continuousOn_bary hT u) isClosed_Iic)
  obtain ⟨G, hGc, hGb, hGp⟩ := exists_glue_pieces (B := B) (I := I) (g := g)
    (S := fun e ↦ S e (9 / 10)) (T := fun e ↦ S e 1)
    (P := fun y ↦ y ∈ vertexPlane T P ∨ (∃ u ∈ Γ, bary T u y = 3 / 4) ∨
      ∑ u ∈ Γ, bary T u y = 9 / 10)
    (Q := fun y ↦ y ∈ vertexPlane T P ∨ ∃ u ∈ Γ, bary T u y = 3 / 4)
    (((continuousOn_sum_bary hT Γ).mono fun _ h ↦ h.1).preimage_isClosed_of_isClosed hclosedL
      isClosed_Iic)
    (fun e _ ↦ ((continuousOn_sum_bary hT e).mono fun _ h ↦ h.1).preimage_isClosed_of_isClosed
      hclosedL isClosed_Icc)
    (fun e he e' he' hne ↦ hmeet he he' hne) (fun e he e' he' hne ↦ hmeet he he' hne)
    (fun e he y hy ↦ ⟨hy.1.1, hy.1.2.1, by
      rw [← (hall he hy.1).2.2]
      linarith [hy.2.2]⟩)
    (fun e he ↦ ⟨(hg e he).1, (hg e he).2.1, fun y hy ↦ (hg e he).2.2 y hy.1
      (le_antisymm (by rw [← (hall he hy.1).2.2]; exact hy.2.2) hy.1.2.1)⟩)
    (fun y hy ↦ or_congr_right (or_iff_left fun h ↦ by linarith [hy.2]))
    (fun e he y hy ↦ by
      obtain ⟨hR, hM⟩ := hgR e he y hy
      have hy' : g e y ∈ S e 1 := (hg e he).2.1.mapsTo hy
      have hred : ∀ {c z}, z ∈ S e c →
          ((∃ u ∈ Γ, bary T u z = 3 / 4) ↔ ∃ u ∈ e, bary T u z = 3 / 4) := fun hz ↦
        ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, by_contra fun hue ↦ by linarith [(hall he hz).2.1 u hu hue], h⟩,
          fun ⟨u, hu, h⟩ ↦ ⟨u, (hIm he).1 hu, h⟩⟩
      rw [hred hy, hred hy', (hall he hy).2.2, ← hR, hM]
      simp only [or_comm, or_assoc])
  have hmem : ∀ y ∈ L, ∀ c, ∑ u ∈ Γ, bary T u y ≤ c → y ∈ B ∪ ⋃ e ∈ I, S e c := by
    intro y hy c hc
    by_cases h : ∑ u ∈ Γ, bary T u y ≤ 4 / 5
    · exact .inl ⟨hy, h⟩
    rw [not_le] at h
    obtain ⟨e, he, hec, heT, hey, hsum⟩ := exists_support hΓ hy.1
    have hne : e.Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty] at hn
      simp [hn] at hsum
      linarith
    have hc2 : e.card = 2 := by
      by_contra hn
      obtain ⟨u, hu⟩ := Finset.card_eq_one.1 (show e.card = 1 by have := hne.card_pos; omega)
      rw [hu, Finset.sum_singleton] at hsum
      linarith [hy.2 u (he (by simp [hu]))]
    exact .inr (mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨he, hc2⟩, heT hne⟩)
      ⟨hy, by rw [← hsum]; exact h.le, by rwa [← hsum]⟩)
  have h9 : B ∪ ⋃ e ∈ I, S e (9 / 10) = {y | y ∈ T.space ∧
      (∀ u ∈ Γ, bary T u y ≤ 3 / 4) ∧ ∑ u ∈ Γ, bary T u y ≤ 9 / 10} := by
    refine Subset.antisymm (fun y hy ↦ ?_) fun y hy ↦ hmem y ⟨hy.1, hy.2.1⟩ _ hy.2.2
    rcases hy with hy | hy
    · exact ⟨hy.1.1, hy.1.2, by linarith [hy.2]⟩
    · obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 hy
      exact ⟨hye.1.1, hye.1.2, (hall he hye).2.2.trans_le hye.2.2⟩
  have h1 : B ∪ ⋃ e ∈ I, S e 1 = L := by
    refine Subset.antisymm (fun y hy ↦ ?_) fun y hy ↦ hmem y hy 1 (sum_bary_le_one hy.1 Γ)
    rcases hy with hy | hy
    · exact hy.1
    · obtain ⟨e, -, hye⟩ := mem_iUnion₂.1 hy
      exact hye.1
  rw [h9] at hGc hGp
  rw [h9, h1] at hGb
  exact ⟨G, hGc, hGb, hGp⟩

/-- **Cutting a graph off a ball.** -/
theorem exists_cutGraph :
    ∃ G : E → E,
      ContinuousOn G {y | y ∈ T.space ∧
        ∀ u ∈ Γ, 4 * bary T u y + ∑ w ∈ Γ, bary T w y ≤ 1} ∧
      BijOn G {y | y ∈ T.space ∧ ∀ u ∈ Γ, 4 * bary T u y + ∑ w ∈ Γ, bary T w y ≤ 1} T.space ∧
      ∀ y ∈ {y | y ∈ T.space ∧ ∀ u ∈ Γ, 4 * bary T u y + ∑ w ∈ Γ, bary T w y ≤ 1},
        (y ∈ vertexPlane T P ∨ ∃ u ∈ Γ, 4 * bary T u y + ∑ w ∈ Γ, bary T w y = 1) ↔
          G y ∈ vertexPlane T P := by
  classical
  obtain ⟨G₁, hG₁c, hG₁b, hG₁p⟩ := exists_cutVertices hT hΓP hlink
  obtain ⟨G₂, hG₂c, hG₂b, hG₂p⟩ := exists_cutEdges hT hΓP hΓ hlink
  let NA : (Γ → ℝ) → ℝ := fun b ↦ 4 * ‖b‖ + ∑ u, b u
  let NL : (Γ → ℝ) → ℝ := fun b ↦ max (4 / 3 * ‖b‖) (10 / 9 * ∑ u, b u)
  have hsumle : ∀ b : Γ → ℝ, (∀ u, 0 ≤ b u) →
      0 ≤ ∑ u, b u ∧ ∑ u, b u ≤ Γ.card * ‖b‖ := fun b hb ↦
    ⟨Finset.sum_nonneg fun u _ ↦ hb u,
      (Finset.sum_le_card_nsmul _ _ ‖b‖ fun u _ ↦
        (le_abs_self _).trans (norm_le_pi_norm b u)).trans_eq (by simp)⟩
  have hNA : IsGauge NA := by
    refine ⟨by fun_prop, fun r b hr ↦ ?_, ⟨4 + Γ.card, by positivity, fun b hb ↦ ?_⟩,
      fun b hb h ↦ ?_⟩
    · simp only [NA, norm_smul, Real.norm_of_nonneg hr, Pi.smul_apply, smul_eq_mul,
        ← Finset.mul_sum]
      ring
    · obtain ⟨h0, h1⟩ := hsumle b hb
      have hn := norm_nonneg b
      have hc : (0 : ℝ) ≤ Γ.card := Nat.cast_nonneg _
      constructor <;> simp only [NA] <;> nlinarith
    · obtain ⟨h0, h1⟩ := hsumle b hb
      rcases (norm_nonneg b).eq_or_lt with h2 | h2
      · rw [← h2, mul_zero] at h1
        linarith
      · simp only [NA] at h
        linarith
  have hNL : IsGauge NL := by
    refine ⟨by fun_prop, fun r b hr ↦ ?_, ⟨4 + 10 / 9 * Γ.card, by positivity, fun b hb ↦ ?_⟩,
      fun b hb h ↦ ?_⟩
    · simp only [NL, norm_smul, Real.norm_of_nonneg hr, Pi.smul_apply, smul_eq_mul,
        ← Finset.mul_sum, mul_max_of_nonneg _ _ hr]
      congr 1 <;> ring
    · obtain ⟨h0, h1⟩ := hsumle b hb
      have hn := norm_nonneg b
      have hc : (0 : ℝ) ≤ Γ.card := Nat.cast_nonneg _
      refine ⟨?_, max_le (by nlinarith) (by nlinarith)⟩
      have : 4 / 3 * ‖b‖ ≤ NL b := le_max_left _ _
      nlinarith
    · have : 10 / 9 * ∑ u, b u ≤ 1 := (le_max_right _ _).trans h
      linarith
  obtain ⟨S, hSc, hSb, hSp⟩ := exists_graphScale hT hNA hNL P
  have hW : ∀ z, ∑ u, graphWeights T Γ z u = ∑ u ∈ Γ, bary T u z := fun z ↦
    Finset.sum_coe_sort Γ fun u ↦ bary T u z
  -- the gauges and the conditions on the weights
  have hnorm : ∀ z ∈ T.space, ∀ c, 0 ≤ c →
      (‖graphWeights T Γ z‖ ≤ c ↔ ∀ u ∈ Γ, bary T u z ≤ c) := fun z hz c hc ↦ by
    rw [pi_norm_le_iff_of_nonneg hc]
    simp only [Real.norm_eq_abs, graphWeights, abs_of_nonneg (bary_nonneg hz _), Subtype.forall]
  have hmax : ∀ z ∈ T.space, Γ.Nonempty →
      ∃ u ∈ Γ, bary T u z = ‖graphWeights T Γ z‖ := fun z hz hne ↦ by
    obtain ⟨u, hu, hu'⟩ := Γ.exists_max_image (bary T · z) hne
    exact ⟨u, hu, le_antisymm ((hnorm z hz _ (norm_nonneg _)).1 le_rfl u hu)
      ((hnorm z hz _ (bary_nonneg hz u)).2 hu')⟩
  have hle : ∀ z ∈ T.space, ∀ u ∈ Γ, bary T u z ≤ ‖graphWeights T Γ z‖ := fun z hz ↦
    (hnorm z hz _ (norm_nonneg _)).1 le_rfl
  have hA : ∀ z ∈ T.space, NA (graphWeights T Γ z) ≤ 1 ↔
      ∀ u ∈ Γ, 4 * bary T u z + ∑ w ∈ Γ, bary T w z ≤ 1 := fun z hz ↦ by
    simp only [NA, hW]
    refine ⟨fun h u hu ↦ by linarith [hle z hz u hu], fun h ↦ ?_⟩
    rcases Γ.eq_empty_or_nonempty with he | hne
    · have h0 : ‖graphWeights T Γ z‖ ≤ 0 := (hnorm z hz 0 le_rfl).2 (by simp [he])
      simp [he]
      linarith
    · obtain ⟨u, hu, hu'⟩ := hmax z hz hne
      rw [← hu']
      exact h u hu
  have hA1 : ∀ z ∈ T.space, NA (graphWeights T Γ z) ≤ 1 → (NA (graphWeights T Γ z) = 1 ↔
      ∃ u ∈ Γ, 4 * bary T u z + ∑ w ∈ Γ, bary T w z = 1) := fun z hz hz1 ↦ by
    refine ⟨fun h ↦ ?_, fun ⟨u, hu, h⟩ ↦ le_antisymm hz1 ?_⟩
    · rcases Γ.eq_empty_or_nonempty with he | hne
      · have h0 : ‖graphWeights T Γ z‖ ≤ 0 := (hnorm z hz 0 le_rfl).2 (by simp [he])
        simp only [NA, hW, he, Finset.sum_empty] at h
        linarith
      · obtain ⟨u, hu, hu'⟩ := hmax z hz hne
        exact ⟨u, hu, by rw [hu', ← hW]; exact h⟩
    · simp only [NA, hW]
      linarith [hle z hz u hu]
  have hL : ∀ z ∈ T.space, NL (graphWeights T Γ z) ≤ 1 ↔
      (∀ u ∈ Γ, bary T u z ≤ 3 / 4) ∧ ∑ u ∈ Γ, bary T u z ≤ 9 / 10 := fun z hz ↦ by
    simp only [NL, hW, max_le_iff]
    rw [← hnorm z hz _ (by norm_num)]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hL1 : ∀ z ∈ T.space, NL (graphWeights T Γ z) ≤ 1 → (NL (graphWeights T Γ z) = 1 ↔
      (∃ u ∈ Γ, bary T u z = 3 / 4) ∨ ∑ u ∈ Γ, bary T u z = 9 / 10) := fun z hz hz1 ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm hz1 ?_⟩
    · rcases max_choice (4 / 3 * ‖graphWeights T Γ z‖) (10 / 9 * ∑ u, graphWeights T Γ z u)
        with e | e
      · have h1 : 4 / 3 * ‖graphWeights T Γ z‖ = 1 := e.symm.trans h
        rcases Γ.eq_empty_or_nonempty with he | hne
        · have h0 : ‖graphWeights T Γ z‖ ≤ 0 := (hnorm z hz 0 le_rfl).2 (by simp [he])
          linarith
        · obtain ⟨u, hu, hu'⟩ := hmax z hz hne
          exact .inl ⟨u, hu, by linarith⟩
      · have h1 : 10 / 9 * ∑ u, graphWeights T Γ z u = 1 := e.symm.trans h
        rw [hW] at h1
        exact .inr (by linarith)
    · simp only [NL, hW]
      rcases h with ⟨u, hu, h⟩ | h
      · exact le_trans (by linarith [hle z hz u hu]) (le_max_left _ _)
      · exact le_trans (by linarith) (le_max_right _ _)
  set A := {y | y ∈ T.space ∧ ∀ u ∈ Γ, 4 * bary T u y + ∑ w ∈ Γ, bary T w y ≤ 1}
  have hAeq : {y | y ∈ T.space ∧ NA (graphWeights T Γ y) ≤ 1} = A :=
    Set.ext fun z ↦ and_congr_right (hA z)
  have hLeq : {y | y ∈ T.space ∧ NL (graphWeights T Γ y) ≤ 1} =
      {y | y ∈ T.space ∧ (∀ u ∈ Γ, bary T u y ≤ 3 / 4) ∧ ∑ u ∈ Γ, bary T u y ≤ 9 / 10} :=
    Set.ext fun z ↦ and_congr_right (hL z)
  rw [hAeq] at hSc
  rw [hAeq, hLeq] at hSb
  refine ⟨G₁ ∘ G₂ ∘ S, hG₁c.comp (hG₂c.comp hSc hSb.mapsTo) (hG₂b.mapsTo.comp hSb.mapsTo),
    hG₁b.comp (hG₂b.comp hSb), fun y hy ↦ ?_⟩
  have hy1 := (hA y hy.1).2 hy.2
  obtain ⟨hN, hR⟩ := hSp y hy.1 hy1
  have hSy := hSb.mapsTo hy
  have h2 := hG₂b.mapsTo hSy
  simp only [Function.comp_apply]
  rw [← hG₁p _ h2, ← hG₂p _ hSy, ← hA1 y hy.1 hy1, ← hN,
    hL1 _ hSy.1 (hN.trans_le hy1), hR]

end Canon.ShadowRow

end
