/-
The regions that a small free pair of circles cuts out, and the marks in them.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreePieces
import Canon.Lemmas.FloerAnalysis.Stab.ModelPoints
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple

/-!
# The regions of a small pair

Off the two circles of parameter `0 < τ ≤ 1` there are the lens, the two bigons and the outside,
all connected, and the outside reaches beyond any small disc about the centre.  So marks in the
regions of a diagram, none in the disc of the coordinate, the origin and a mark in each bigon meet
every region of the diagram with the pair.

## Main definitions

* `FloerAnalysis.Link.IsFreeMarks`: a positive parameter, one mark at the origin and one in each
  bigon.

## Main results

* `FloerAnalysis.Link.meetsEveryRegion_free`: the marks meet every region.
-/

open Set Metric Complex HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

/-! ### The plane -/

variable {τ : ℝ}

/-- The parameter is positive, one mark is the origin and there is one in each bigon: inside the
first circle outside the second, and conversely. -/
structure IsFreeMarks (τ : ℝ) (μ : Fin 3 → ℂ) : Prop where
  /-- The parameter is positive, so `lowerFn` is negative inside the first circle. -/
  pos : 0 < τ
  /-- The mark of the lens is the origin. -/
  zero : μ 0 = 0
  /-- The mark of the first bigon. -/
  one : lowerFn τ (μ 1) < 0 ∧ 0 < upperFn τ (μ 1)
  /-- The mark of the second bigon. -/
  two : 0 < lowerFn τ (μ 2) ∧ upperFn τ (μ 2) < 0

/-- The marks are off the circles. -/
theorem IsFreeMarks.forms_ne_zero {μ : Fin 3 → ℂ} (h : IsFreeMarks τ μ) (m : Fin 3) :
    lowerFn τ (μ m) ≠ 0 ∧ upperFn τ (μ m) ≠ 0 := by
  fin_cases m
  · change lowerFn τ (μ 0) ≠ 0 ∧ upperFn τ (μ 0) ≠ 0
    simp [h.zero, lowerFn, upperFn, h.pos.ne']
  · exact ⟨h.one.1.ne, h.one.2.ne'⟩
  · exact ⟨h.two.1.ne', h.two.2.ne⟩

/-- The marks lie in the pieces, in their order. -/
theorem IsFreeMarks.mem_freePiece {μ : Fin 3 → ℂ} (h : IsFreeMarks τ μ) (m : Fin 3) :
    μ m ∈ freePiece τ m := by
  fin_cases m
  · simp [freePiece, freeSign, h.zero, lowerFn, upperFn, h.pos]
  · simp [freePiece, freeSign, h.one.1, h.one.2]
  · simp [freePiece, freeSign, h.two.1, h.two.2]

/-! ### The surface -/

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {c : BoundaryCoordinates X 1} {l : ℝ}

/-- The coordinate of a point over `e`. -/
theorem coord_freePoint {e : ℂ} (he : (l : ℂ) * e ∈ (c.coord 0).target) :
    freePoint c l e ∈ (c.coord 0).source ∧ c.coord 0 (freePoint c l e) = (l : ℂ) * e :=
  ⟨(c.coord 0).map_target he, (c.coord 0).right_inv he⟩

/-- Where the points over `e` are on a new circle. -/
theorem mem_range_free_iff (hc : (c.coord 0).target = ball 0 4) (h : IsFreeScale τ l) (h0 : 0 < τ)
    {e : ℂ}
    (he : (l : ℂ) * e ∈ (c.coord 0).target) :
    (freePoint c l e ∈ range (freeLower c τ l) ↔ lowerFn τ e = 0) ∧
      (freePoint c l e ∈ range (freeUpper c τ l) ↔ upperFn τ e = 0) := by
  rw [range_freeLower c h, range_freeUpper c h, lowerFn_eq_zero_iff h0, upperFn_eq_zero_iff]
  have hinj : ∀ {s : Set ℂ}, (∀ e' ∈ s, (l : ℂ) * e' ∈ (c.coord 0).target) →
      (freePoint c l e ∈ freePoint c l '' s ↔ e ∈ s) := fun hs =>
    ⟨fun ⟨e', he', hee⟩ => mul_left_cancel₀ (ofReal_ne_zero.2 h.pos.ne')
      ((c.coord 0).symm.injOn (hs e' he') he hee) ▸ he', fun h' => mem_image_of_mem _ h'⟩
  exact ⟨hinj (h.sphere_mem_target hc).1, hinj (h.sphere_mem_target hc).2⟩

/-- A point of a new circle is over a zero of one of the functions. -/
theorem exists_of_mem_range_free (hc : (c.coord 0).target = ball 0 4) (h : IsFreeScale τ l)
    (h0 : 0 < τ) {x : X}
    (hx : x ∈ range (freeLower c τ l) ∪ range (freeUpper c τ l)) :
    ∃ e, (lowerFn τ e = 0 ∨ upperFn τ e = 0) ∧ (l : ℂ) * e ∈ (c.coord 0).target ∧
      x = freePoint c l e := by
  rw [range_freeLower c h, range_freeUpper c h] at hx
  rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
  · exact ⟨e, Or.inl ((lowerFn_eq_zero_iff h0).2 he),
      (h.sphere_mem_target hc).1 e he, rfl⟩
  · exact ⟨e, Or.inr (upperFn_eq_zero_iff.2 he), (h.sphere_mem_target hc).2 e he, rfl⟩

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
/-- The union of the circles with the new ones in front. -/
theorem iUnion_cons_union {d : ℕ} (a b : Fin d → Set X) (A B : Set X) :
    (⋃ k, (Fin.cons A a : Fin (d + 1) → Set X) k ∪ (Fin.cons B b : Fin (d + 1) → Set X) k) =
      (A ∪ B) ∪ ⋃ k, a k ∪ b k := by
  ext x
  simp [Fin.exists_fin_succ]

variable {d : ℕ} {a b : Fin d → Set X}
  (hc : (c.coord 0).target = ball 0 4) (h : IsFreeScale τ l) (h0 : 0 < τ)
  (hdis : Disjoint (c.coord 0).source (⋃ k, a k ∪ b k))

include hc h h0 hdis in
/-- A connected set of the plane off the two circles lies over one region. -/
theorem freePoint_mem_component {S : Set ℂ} (hS : IsPreconnected S)
    (hoff : ∀ z ∈ S, lowerFn τ z ≠ 0 ∧ upperFn τ z ≠ 0)
    (ht : ∀ z ∈ S, (l : ℂ) * z ∈ (c.coord 0).target) {e e' : ℂ} (he : e ∈ S) (he' : e' ∈ S) :
    freePoint c l e' ∈ connectedComponentIn
      ((range (freeLower c τ l) ∪ range (freeUpper c τ l)) ∪ ⋃ k, a k ∪ b k)ᶜ
      (freePoint c l e) := by
  have hcont : ContinuousOn (freePoint c l) S :=
    (c.coord 0).continuousOn_symm.comp (continuous_const.mul continuous_id).continuousOn ht
  refine ((hS.image _ hcont).subset_connectedComponentIn (mem_image_of_mem _ he) ?_)
    (mem_image_of_mem _ he')
  rintro _ ⟨z, hz, rfl⟩ ((hl | hu) | hold)
  · exact (hoff z hz).1 ((mem_range_free_iff hc h h0 (ht z hz)).1.1 hl)
  · exact (hoff z hz).2 ((mem_range_free_iff hc h h0 (ht z hz)).2.1 hu)
  · exact Set.disjoint_left.1 hdis (coord_freePoint (ht z hz)).1 hold

include hc h h0 hdis in
/-- **Marks outside the disc of the coordinate and the three marks meet every region.** -/
theorem meetsEveryRegion_free [T2Space X] (hcl : IsClosed (⋃ k, a k ∪ b k)) {B : Set X}
    (hB : MeetsEveryRegion a b B) (hBs : Disjoint (c.coord 0).source B) {z₀ : X}
    (hsrc : (c.coord 0).source ⊆ connectedComponentIn (⋃ k, a k ∪ b k)ᶜ z₀) {μ : Fin 3 → ℂ}
    (hμ : IsFreeMarks τ μ) :
    MeetsEveryRegion (Fin.cons (range (freeLower c τ l)) a) (Fin.cons (range (freeUpper c τ l)) b)
      (B ∪ range fun m => freePoint c l (μ m)) := by
  intro x hx
  rw [iUnion_cons_union] at hx ⊢
  set C := ((range (freeLower c τ l) ∪ range (freeUpper c τ l)) ∪ ⋃ k, a k ∪ b k)ᶜ with hC
  have h1 : τ ≤ 1 := (le_abs_self τ).trans h.le_one
  have hl4 : 4 * l < τ := by simpa [abs_of_pos h0] using h.small
  have hl := h.pos
  set R := 4 * l / τ with hR
  have hR1 : R < 1 := (div_lt_one h0).2 hl4
  have hR0 : 0 < R := div_pos (by linarith) h0
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  -- points off the small disc
  have hfar : ∀ y ∉ (⋃ k, a k ∪ b k),
      y ∉ (c.coord 0).symm '' closedBall 0 R →
      ∃ z ∈ B, z ∈ connectedComponentIn C y := by
    intro y hy hyD
    obtain ⟨z, hzB, hz⟩ := hB y hy
    refine ⟨z, hzB, ?_⟩
    set O := connectedComponentIn (⋃ k, a k ∪ b k)ᶜ y with hO
    set D := (c.coord 0).symm '' closedBall 0 R with hD
    have hnew : range (freeLower c τ l) ∪ range (freeUpper c τ l) ⊆ D := by
      intro q hq
      obtain ⟨e, he, -, rfl⟩ := exists_of_mem_range_free hc h h0 hq
      refine ⟨(l : ℂ) * e, mem_closedBall_zero_iff.2 ?_, rfl⟩
      rw [norm_mul, norm_real, Real.norm_of_nonneg hl.le, hR, le_div_iff₀ h0]
      have he3 := (norm_lt_radius h0 h1 (he.imp le_of_eq le_of_eq)).le
      rw [le_div_iff₀ h0] at he3
      nlinarith [mul_le_mul_of_nonneg_left he3 hl.le]
    have hDs : D ⊆ (c.coord 0).source := by
      rintro _ ⟨w, hw, rfl⟩
      exact (c.coord 0).map_target (hc ▸ closedBall_subset_ball (by linarith) hw)
    have hsub : O \ D ⊆ C := fun q hq hq' => by
      rcases hq' with h' | h'
      · exact hq.2 (hnew h')
      · exact connectedComponentIn_subset _ _ hq.1 h'
    by_cases hO0 : Disjoint O (c.coord 0).source
    · exact (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hy) fun q hq => hsub ⟨hq, fun hd =>
          Set.disjoint_left.1 hO0 hq (hDs hd)⟩) hz
    · obtain ⟨q, hq, hqs⟩ := Set.not_disjoint_iff.1 hO0
      have heq : connectedComponentIn (⋃ k, a k ∪ b k)ᶜ z₀ = O :=
        (connectedComponentIn_eq (hsrc hqs)).trans (connectedComponentIn_eq hq).symm
      exact ((Stab.isPreconnected_sdiff_disc (c.coord 0) hc (by linarith) (by linarith)
        (IsOpen.connectedComponentIn hcl.isOpen_compl) isPreconnected_connectedComponentIn
        (hsrc.trans heq.subset)).subset_connectedComponentIn ⟨mem_connectedComponentIn hy, hyD⟩ hsub)
        ⟨hz, fun hd => Set.disjoint_left.1 hBs (hDs hd) hzB⟩
  have hxold : x ∉ ⋃ k, a k ∪ b k := fun h' => hx (Or.inr h')
  by_cases hxD : x ∈ (c.coord 0).symm '' closedBall 0 R
  swap
  · obtain ⟨z, hzB, hz⟩ := hfar x hxold hxD
    exact ⟨z, Or.inl hzB, hz⟩
  obtain ⟨w, hw, rfl⟩ := hxD
  obtain ⟨e, rfl⟩ : ∃ e, (l : ℂ) * e = w :=
    ⟨w / l, mul_div_cancel₀ w (ofReal_ne_zero.2 hl.ne')⟩
  change freePoint c l e ∉ _ at hx
  change ∃ z ∈ _, z ∈ connectedComponentIn C (freePoint c l e)
  have het : (l : ℂ) * e ∈ (c.coord 0).target := hc ▸ closedBall_subset_ball (by linarith) hw
  have hne1 : lowerFn τ e ≠ 0 := fun h' =>
    hx (Or.inl (Or.inl ((mem_range_free_iff hc h h0 het).1.2 h')))
  have hne2 : upperFn τ e ≠ 0 := fun h' =>
    hx (Or.inl (Or.inr ((mem_range_free_iff hc h h0 het).2.2 h')))
  have ht : ∀ z ∈ ball (0 : ℂ) (4 / l), (l : ℂ) * z ∈ (c.coord 0).target := fun z hz => by
    rw [hc, mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hl.le]
    rw [mem_ball_zero_iff, lt_div_iff₀ hl] at hz
    linarith
  have heb : e ∈ ball (0 : ℂ) (4 / l) := by
    rw [hc, mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hl.le] at het
    rw [mem_ball_zero_iff, lt_div_iff₀ hl]
    linarith
  have h34 : 3 / τ < 4 / l := by
    rw [div_lt_div_iff₀ h0 hl]
    linarith
  rcases mem_freePiece_or_pos hne1 hne2 with ⟨i, hi⟩ | hout
  · refine ⟨_, Or.inr ⟨i, rfl⟩, freePoint_mem_component hc h h0 hdis
      (isPreconnected_freePiece h0 i) (fun z hz => ?_)
      (fun z hz => ht z ((freePiece_subset_ball h0 h1 i).trans (ball_subset_ball h34.le) hz)) hi
      (hμ.mem_freePiece i)⟩
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · exact lt_irrefl (0 : ℝ) (by simpa [h'] using hz.2)
    · exact lt_irrefl (0 : ℝ) (by simpa [h'] using hz.1)
  · set q : ℂ := ((5 / τ : ℝ) : ℂ)
    have hq : ‖q‖ = 5 / τ := by
      rw [norm_real, Real.norm_of_nonneg (by positivity)]
    have hqb : q ∈ ball (0 : ℂ) (4 / l) := by
      rw [mem_ball_zero_iff, hq, div_lt_div_iff₀ h0 hl]
      linarith
    have h35 : 3 / τ < 5 / τ := div_lt_div_of_pos_right (by norm_num) h0
    have hqo : 0 < lowerFn τ q ∧ 0 < upperFn τ q :=
      ⟨not_le.1 fun hn => (norm_lt_radius h0 h1 (Or.inl hn)).not_ge (hq ▸ h35.le),
        not_le.1 fun hn => (norm_lt_radius h0 h1 (Or.inr hn)).not_ge (hq ▸ h35.le)⟩
    have hmem := freePoint_mem_component hc h h0 hdis
      (isPreconnected_outside h0 h1 (show 4 / τ < 4 / l from div_lt_div_of_pos_left four_pos hl
        (by linarith))) (fun z hz => ⟨hz.1.1.ne', hz.1.2.ne'⟩) (fun z hz => ht z hz.2)
      ⟨hout, heb⟩ ⟨hqo, hqb⟩
    obtain ⟨z, hzB, hz⟩ := hfar (freePoint c l q)
      (fun h' => connectedComponentIn_subset _ _ hmem (Or.inr h')) (by
        rintro ⟨v, hv, hve⟩
        have hv' := (c.coord 0).symm.injOn
          (show v ∈ (c.coord 0).target from hc ▸ closedBall_subset_ball (by linarith) hv)
          (ht q hqb) hve
        have h5 : l * (5 / τ) = 5 / 4 * R := by rw [hR]; ring
        rw [mem_closedBall_zero_iff, hv', norm_mul, norm_real, Real.norm_of_nonneg hl.le,
          hq, h5] at hv
        linarith)
    exact ⟨z, Or.inl hzB, by rwa [connectedComponentIn_eq hmem]⟩

end FloerAnalysis.Link

end
