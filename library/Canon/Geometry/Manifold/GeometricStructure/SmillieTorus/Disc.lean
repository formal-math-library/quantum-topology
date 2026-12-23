import Canon.Geometry.Manifold.GeometricStructure.SmillieTorus.Vertex

namespace SmillieAffine

open Set Filter Topology

variable {v : Fin 4 → ℂ}

/-- Near `p`, a continuous map meets a closed set only if it meets it at `p`. -/
theorem eventually_mem_imp {f : ℂ → ℂ} (hf : Continuous f) {C : Set ℂ} (hC : IsClosed C)
    (p : ℂ) : ∀ᶠ u in 𝓝 p, f u ∈ C → f p ∈ C := by
  by_cases h : f p ∈ C
  · exact Filter.Eventually.of_forall fun _ _ => h
  · filter_upwards [hf.continuousAt.preimage_mem_nhds (hC.isOpen_compl.mem_nhds h)] with u hu h'
    exact absurd h' hu

/-- The generic developed disc: a finite family with distinct values at `p`, closed under the
gluing at `p`, whose pieces cover a neighbourhood of `p` and agree over each point, gives a
developed disc about `p`. -/
theorem developedDisc_of {ι : Type} [Finite ι] (hv : IsSimpleQuadrilateral v) {p : ℂ}
    {τ : ι → (ℂ ≃ᵃ[ℝ] ℂ)}
    (hτ : ∀ i j, τ i p = τ j p → i = j)
    (hcov : ∀ᶠ u in 𝓝 p, ∃ i, τ i u ∈ quadrilateralRegion v)
    (hsame : ∀ᶠ u in 𝓝 p, ∀ i j (hi : τ i u ∈ quadrilateralRegion v)
      (hj : τ j u ∈ quadrilateralRegion v), proj v ⟨_, hi⟩ = proj v ⟨_, hj⟩)
    (h1 : ∀ i, τ i p ∈ segment ℝ (v 0) (v 1) → ∃ j, ∀ x, τ j x = σ₁ v (τ i x))
    (h2 : ∀ i, τ i p ∈ σ₁ v '' segment ℝ (v 0) (v 1) → ∃ j, ∀ x, σ₁ v (τ j x) = τ i x)
    (h3 : ∀ i, τ i p ∈ segment ℝ (v 0) (v 3) → ∃ j, ∀ x, τ j x = σ₂ v (τ i x))
    (h4 : ∀ i, τ i p ∈ σ₂ v '' segment ℝ (v 0) (v 3) → ∃ j, ∀ x, σ₂ v (τ j x) = τ i x)
    (h5 : ∀ i, τ i p ∈ range v → ∀ m, ∃ j, τ j p = v m) :
    ∃ r > 0, DevelopedDisc v p r τ := by
  have hF := fibres hv
  have hc : ∀ i, Continuous (τ i) := fun i => (τ i).continuous_of_finiteDimensional
  have loc : ∀ C : Set ℂ, IsClosed C → ∀ᶠ u in 𝓝 p, ∀ i, τ i u ∈ C → τ i p ∈ C := fun C hC =>
    Filter.eventually_all.2 fun i => eventually_mem_imp (hc i) hC p
  have sep : ∀ᶠ u in 𝓝 p, ∀ i j, i ≠ j → dist (τ i u) (τ i p) < dist (τ i p) (τ j p) / 2 := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => absurd hij h
    · have hd : 0 < dist (τ i p) (τ j p) / 2 := half_pos (dist_pos.2 fun e => hij (hτ i j e))
      filter_upwards [((hc i).tendsto p).eventually (Metric.ball_mem_nhds _ hd)] with u hu _
      exact hu
  have hvx : ∀ᶠ u in 𝓝 p, ∀ m : Fin 4, ∀ i, τ i u ∈ ({v m} : Set ℂ) →
      τ i p ∈ ({v m} : Set ℂ) :=
    Filter.eventually_all.2 fun m => loc _ isClosed_singleton
  have cl01 : IsClosed (segment ℝ (v 0) (v 1)) := (isCompact_segment_ℂ _ _).isClosed
  have cl03 : IsClosed (segment ℝ (v 0) (v 3)) := (isCompact_segment_ℂ _ _).isClosed
  have cl01' : IsClosed (σ₁ v '' segment ℝ (v 0) (v 1)) :=
    ((isCompact_segment_ℂ _ _).image continuous_σ₁).isClosed
  have cl03' : IsClosed (σ₂ v '' segment ℝ (v 0) (v 3)) :=
    ((isCompact_segment_ℂ _ _).image continuous_σ₂).isClosed
  obtain ⟨r, hr, hP⟩ := Metric.eventually_nhds_iff_ball.1 (hcov.and (hsame.and (sep.and
    ((loc _ cl01).and ((loc _ cl01').and ((loc _ cl03).and ((loc _ cl03').and hvx)))))))
  refine ⟨r, hr, ?_⟩
  have hsep : ∀ i j u u', u ∈ Metric.ball p r → u' ∈ Metric.ball p r → τ i u = τ j u' →
      i = j := by
    intro i j u u' hu hu' e
    by_contra hij
    have a := (hP u hu).2.2.1 i j hij
    have b := (hP u' hu').2.2.1 j i (Ne.symm hij)
    have t := dist_triangle (τ i p) (τ i u) (τ j p)
    have c : dist (τ i u) (τ j p) = dist (τ j u') (τ j p) := by rw [e]
    linarith [dist_comm (τ i u) (τ i p), dist_comm (τ j p) (τ i p)]
  refine ⟨fun u hu => (hP u hu).1, fun i j u hi hj hu => (hP u hu).2.1 i j hi hj, ?_, ?_, ?_, ?_⟩
  · intro i j u u' hi hj hu hu' h
    obtain ⟨-, -, -, l01, -, l03, -, lv⟩ := hP u hu
    obtain ⟨-, -, -, m01, -, m03, -, mv⟩ := hP u' hu'
    rcases (hF ⟨_, hi⟩ ⟨_, hj⟩).1 h with e | ⟨⟨m, hm⟩, ⟨m', hm'⟩⟩ | ⟨hs, e⟩ | ⟨hs, e⟩ |
        ⟨hs, e⟩ | ⟨hs, e⟩
    · have e' : τ i u = τ j u' := congrArg Subtype.val e
      obtain rfl := hsep i j u u' hu hu' e'
      exact (τ i).injective e'
    · have a : τ i p = v m := lv m i hm.symm
      have b : τ j p = v m' := mv m' j hm'.symm
      have a' : u = p := (τ i).injective (hm.symm.trans a.symm)
      have b' : u' = p := (τ j).injective (hm'.symm.trans b.symm)
      rw [a', b']
    · obtain ⟨j', hj'⟩ := h1 i (l01 i hs)
      have e' : τ j' u = τ j u' := (hj' u).trans e.symm
      obtain rfl := hsep j' j u u' hu hu' e'
      exact (τ j').injective e'
    · obtain ⟨i', hi'⟩ := h1 j (m01 j hs)
      have e' : τ i' u' = τ i u := (hi' u').trans e.symm
      obtain rfl := hsep i' i u' u hu' hu e'
      exact ((τ i').injective e').symm
    · obtain ⟨j', hj'⟩ := h3 i (l03 i hs)
      have e' : τ j' u = τ j u' := (hj' u).trans e.symm
      obtain rfl := hsep j' j u u' hu hu' e'
      exact (τ j').injective e'
    · obtain ⟨i', hi'⟩ := h3 j (m03 j hs)
      have e' : τ i' u' = τ i u := (hi' u').trans e.symm
      obtain rfl := hsep i' i u' u hu' hu e'
      exact ((τ i').injective e').symm
  · intro i j u hu hs e x
    obtain ⟨j', hj'⟩ := h1 i ((hP u hu).2.2.2.1 i hs)
    have e' : τ j' u = τ j u := (hj' u).trans e
    obtain rfl := hsep j' j u u hu hu e'
    exact hj' x
  · intro i j u hu hs e x
    obtain ⟨j', hj'⟩ := h3 i ((hP u hu).2.2.2.2.2.1 i hs)
    have e' : τ j' u = τ j u := (hj' u).trans e
    obtain rfl := hsep j' j u u hu hu e'
    exact hj' x
  · rintro z w h ⟨i, u, hu, hz⟩
    obtain ⟨-, -, -, l01, l01', l03, l03', lv⟩ := hP u hu
    rcases (hF z w).1 h with e | ⟨⟨m, hm⟩, ⟨m', hm'⟩⟩ | ⟨hs, e⟩ | ⟨hs, e⟩ | ⟨hs, e⟩ | ⟨hs, e⟩
    · exact ⟨i, u, hu, by rw [← e]; exact hz⟩
    · have a : τ i p = v m := lv m i (hz.symm.trans hm.symm)
      obtain ⟨j, hj⟩ := h5 i ⟨m, a.symm⟩ m'
      exact ⟨j, p, Metric.mem_ball_self hr, hm'.symm.trans hj.symm⟩
    · rw [hz] at hs e
      obtain ⟨j, hj⟩ := h1 i (l01 i hs)
      exact ⟨j, u, hu, e.trans (hj u).symm⟩
    · have hz' : τ i u ∈ σ₁ v '' segment ℝ (v 0) (v 1) := ⟨w, hs, e.symm.trans hz⟩
      obtain ⟨j, hj⟩ := h2 i (l01' i hz')
      refine ⟨j, u, hu, σ₁_inj hv ?_⟩
      rw [hj, ← hz]
      exact e.symm
    · rw [hz] at hs e
      obtain ⟨j, hj⟩ := h3 i (l03 i hs)
      exact ⟨j, u, hu, e.trans (hj u).symm⟩
    · have hz' : τ i u ∈ σ₂ v '' segment ℝ (v 0) (v 3) := ⟨w, hs, e.symm.trans hz⟩
      obtain ⟨j, hj⟩ := h4 i (l03' i hz')
      refine ⟨j, u, hu, σ₂_inj hv ?_⟩
      rw [hj, ← hz]
      exact e.symm

/-- The family at the vertex: `id`, `σ₂`, `σ₁` and `σ₁ ∘ σ₂`, sending `v 0` to `v 0`, `v 1`,
`v 3` and `v 2`. -/
noncomputable def vertexFamily (hv : IsSimpleQuadrilateral v) : Fin 4 → (ℂ ≃ᵃ[ℝ] ℂ) :=
  ![AffineEquiv.refl ℝ ℂ, σ₂A hv, σ₁A hv, (σ₂A hv).trans (σ₁A hv)]

/-- The corner of the vertex family: the vertex to which each member sends `v 0`. -/
def vertexIndex : Fin 4 → Fin 4 := ![0, 1, 3, 2]

/-- Each member of the vertex family sends `v 0` to its corner. -/
theorem vertexFamily_v0 (hv : IsSimpleQuadrilateral v) (i : Fin 4) :
    vertexFamily hv i (v 0) = v (vertexIndex i) := by
  fin_cases i
  · rfl
  · exact σ₂_v0
  · exact σ₁_v0
  · show σ₁ v (σ₂ v (v 0)) = v 2
    rw [σ₂_v0, σ₁_v1' hv]

/-- A member of the vertex family that sends `v 0` into `[v 0, v 1]` is followed by `σ₁` to
another member. -/
theorem vertexFamily_seg01 (hv : IsSimpleQuadrilateral v) (i : Fin 4)
    (hi : vertexFamily hv i (v 0) ∈ segment ℝ (v 0) (v 1)) :
    ∃ j, ∀ x, vertexFamily hv j x = σ₁ v (vertexFamily hv i x) := by
  rw [vertexFamily_v0] at hi
  fin_cases i
  · exact ⟨2, fun _ => rfl⟩
  · exact ⟨3, fun _ => rfl⟩
  · exact (disjoint_left.1 (disj02 hv) hi (right_mem_segment ℝ _ _)).elim
  · exact (disjoint_left.1 (disj02 hv) hi (left_mem_segment ℝ _ _)).elim

/-- A member of the vertex family that sends `v 0` into `[v 0, v 3]` is followed by `σ₂` to
another member (the similarities commute). -/
theorem vertexFamily_seg03 (hv : IsSimpleQuadrilateral v) (i : Fin 4)
    (hi : vertexFamily hv i (v 0) ∈ segment ℝ (v 0) (v 3)) :
    ∃ j, ∀ x, vertexFamily hv j x = σ₂ v (vertexFamily hv i x) := by
  have comm := σ₁_σ₂_comm (vertex_ne hv (by decide)) (vertex_ne hv (by decide)) (v := v)
  rw [vertexFamily_v0] at hi
  fin_cases i
  · exact ⟨1, fun _ => rfl⟩
  · exact (disjoint_left.1 (disj13 hv) (left_mem_segment ℝ _ _) hi).elim
  · exact ⟨3, fun x => comm x⟩
  · exact (disjoint_left.1 (disj13 hv) (right_mem_segment ℝ _ _) hi).elim

/-- The family at the vertex spans a developed disc about `v 0`. -/
theorem developedDisc_vertex (hv : IsSimpleQuadrilateral v) :
    ∃ r > 0, DevelopedDisc v (v 0) r (vertexFamily hv) := by
  have h10 : v 1 ≠ v 0 := vertex_ne hv (by decide)
  have h30 : v 3 ≠ v 0 := vertex_ne hv (by decide)
  have hval := vertexFamily_v0 hv
  have hk : Function.Injective vertexIndex := by decide
  obtain ⟨r, hr, hD⟩ := vertexDisc hv
  have hD' := Metric.eventually_nhds_iff_ball.2 ⟨r, hr, hD⟩
  have comm := σ₁_σ₂_comm h10 h30
  have s23 : ∀ {x : ℂ}, x ∈ segment ℝ (v 2) (v 3) → x ∈ segment ℝ (v 0) (v 1) → False :=
    fun h h' => disjoint_left.1 (disj02 hv) h' h
  have s12 : ∀ {x : ℂ}, x ∈ segment ℝ (v 1) (v 2) → x ∈ segment ℝ (v 0) (v 3) → False :=
    fun h h' => disjoint_left.1 (disj13 hv) h h'
  apply developedDisc_of hv
  · intro i j e
    rw [hval, hval] at e
    exact hk (hv.1 e)
  · filter_upwards [hD'] with u hu
    rcases hu.1 with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  · filter_upwards [hD'] with u hu
    obtain ⟨-, c2, c3, c4, c5, c6, c7⟩ := hu
    have hF := fibres hv
    have g01 : ∀ (hi : u ∈ quadrilateralRegion v) (hj : σ₂ v u ∈ quadrilateralRegion v),
        proj v ⟨u, hi⟩ = proj v ⟨σ₂ v u, hj⟩ := fun hi hj =>
      (hF _ _).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c2 hi hj, rfl⟩)))))
    have g02 : ∀ (hi : u ∈ quadrilateralRegion v) (hj : σ₁ v u ∈ quadrilateralRegion v),
        proj v ⟨u, hi⟩ = proj v ⟨σ₁ v u, hj⟩ := fun hi hj =>
      (hF _ _).2 (Or.inr (Or.inr (Or.inl ⟨c3 hi hj, rfl⟩)))
    have g03 : ∀ (hi : u ∈ quadrilateralRegion v)
        (hj : σ₁ v (σ₂ v u) ∈ quadrilateralRegion v),
        proj v ⟨u, hi⟩ = proj v ⟨σ₁ v (σ₂ v u), hj⟩ := fun hi hj => by
      have e := c4 hi hj
      subst e
      refine (hF _ _).2 (Or.inr (Or.inl ⟨⟨0, rfl⟩, ⟨2, ?_⟩⟩))
      show v 2 = σ₁ v (σ₂ v (v 0))
      rw [σ₂_v0, σ₁_v1' hv]
    have g12 : ∀ (hi : σ₂ v u ∈ quadrilateralRegion v) (hj : σ₁ v u ∈ quadrilateralRegion v),
        proj v ⟨σ₂ v u, hi⟩ = proj v ⟨σ₁ v u, hj⟩ := fun hi hj => by
      have e := c5 hi hj
      subst e
      exact (hF _ _).2 (Or.inr (Or.inl ⟨⟨1, σ₂_v0.symm⟩, ⟨3, σ₁_v0.symm⟩⟩))
    have g13 : ∀ (hi : σ₂ v u ∈ quadrilateralRegion v)
        (hj : σ₁ v (σ₂ v u) ∈ quadrilateralRegion v),
        proj v ⟨σ₂ v u, hi⟩ = proj v ⟨σ₁ v (σ₂ v u), hj⟩ := fun hi hj =>
      (hF _ _).2 (Or.inr (Or.inr (Or.inl ⟨c6 hi hj, rfl⟩)))
    have g23 : ∀ (hi : σ₁ v u ∈ quadrilateralRegion v)
        (hj : σ₁ v (σ₂ v u) ∈ quadrilateralRegion v),
        proj v ⟨σ₁ v u, hi⟩ = proj v ⟨σ₁ v (σ₂ v u), hj⟩ := fun hi hj =>
      (hF _ _).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨c7 hi (by rw [← comm]; exact hj), comm u⟩)))))
    intro i j hi hj
    fin_cases i <;> fin_cases j
    · rfl
    · exact g01 hi hj
    · exact g02 hi hj
    · exact g03 hi hj
    · exact (g01 hj hi).symm
    · rfl
    · exact g12 hi hj
    · exact g13 hi hj
    · exact (g02 hj hi).symm
    · exact (g12 hj hi).symm
    · rfl
    · exact g23 hi hj
    · exact (g03 hj hi).symm
    · exact (g13 hj hi).symm
    · exact (g23 hj hi).symm
    · rfl
  · exact vertexFamily_seg01 hv
  · intro i hi
    rw [hval] at hi
    obtain ⟨y, hy, e⟩ := hi
    have hy' := σ₁_mem hv hy
    rw [e] at hy'
    fin_cases i
    · exact (s23 hy' (left_mem_segment ℝ _ _)).elim
    · exact (s23 hy' (right_mem_segment ℝ _ _)).elim
    · exact ⟨0, fun _ => rfl⟩
    · exact ⟨1, fun _ => rfl⟩
  · exact vertexFamily_seg03 hv
  · intro i hi
    rw [hval] at hi
    obtain ⟨y, hy, e⟩ := hi
    have hy' := σ₂_mem hv hy
    rw [e] at hy'
    fin_cases i
    · exact (s12 hy' (left_mem_segment ℝ _ _)).elim
    · exact ⟨0, fun _ => rfl⟩
    · exact (s12 hy' (right_mem_segment ℝ _ _)).elim
    · exact ⟨2, fun x => (comm x).symm⟩
  · intro _ _ m
    fin_cases m
    · exact ⟨0, hval 0⟩
    · exact ⟨1, hval 1⟩
    · exact ⟨3, hval 3⟩
    · exact ⟨2, hval 2⟩

/-- The family at an edge: `id` and one of Smillie's similarities. -/
noncomputable def edgeFamily (g : ℂ ≃ᵃ[ℝ] ℂ) : Fin 2 → (ℂ ≃ᵃ[ℝ] ℂ) :=
  ![AffineEquiv.refl ℝ ℂ, g]

/-- An inner point of a segment is not its first end. -/
theorem ne_left_of_mem_openSegment {a b p : ℂ} (hab : a ≠ b) (hp : p ∈ openSegment ℝ a b) :
    p ≠ a := by
  rintro rfl
  exact hab (left_mem_openSegment_iff.1 hp)

/-- An inner point of a segment is not its second end. -/
theorem ne_right_of_mem_openSegment {a b p : ℂ} (hab : a ≠ b) (hp : p ∈ openSegment ℝ a b) :
    p ≠ b := by
  rintro rfl
  exact hab (right_mem_openSegment_iff.1 hp)

/-- At an inner point `p` of `[v 0, v 1]`, a member of the family `id, σ₁` that sends `p` into
`[v 0, v 1]` is followed by `σ₁` to another member. -/
theorem edgeFamily₁_seg01 (hv : IsSimpleQuadrilateral v) {p : ℂ}
    (hp : p ∈ openSegment ℝ (v 0) (v 1)) (i : Fin 2)
    (hi : edgeFamily (σ₁A hv) i p ∈ segment ℝ (v 0) (v 1)) :
    ∃ j, ∀ x, edgeFamily (σ₁A hv) j x = σ₁ v (edgeFamily (σ₁A hv) i x) := by
  have hp' : p ∈ segment ℝ (v 0) (v 1) := openSegment_subset_segment ℝ _ _ hp
  fin_cases i
  · exact ⟨1, fun _ => rfl⟩
  · exact (σ₁_not_mem hv hp' hi).elim

/-- At an inner point `p` of `[v 0, v 1]`, no member of the family `id, σ₁` sends `p` into
`[v 0, v 3]`. -/
theorem edgeFamily₁_seg03 (hv : IsSimpleQuadrilateral v) {p : ℂ}
    (hp : p ∈ openSegment ℝ (v 0) (v 1)) (i : Fin 2)
    (hi : edgeFamily (σ₁A hv) i p ∈ segment ℝ (v 0) (v 3)) :
    ∃ j, ∀ x, edgeFamily (σ₁A hv) j x = σ₂ v (edgeFamily (σ₁A hv) i x) := by
  have hp' : p ∈ segment ℝ (v 0) (v 1) := openSegment_subset_segment ℝ _ _ hp
  have n0 : p ≠ v 0 := ne_left_of_mem_openSegment (vertex_ne hv (by decide)) hp
  fin_cases i
  · exact (n0 (meet30 hv hi hp')).elim
  · exact (n0 (eq_v0_of_σ₁_mem hv hp' hi)).elim

/-- At an inner point `p` of `[v 0, v 3]`, no member of the family `id, σ₂` sends `p` into
`[v 0, v 1]`. -/
theorem edgeFamily₂_seg01 (hv : IsSimpleQuadrilateral v) {p : ℂ}
    (hp : p ∈ openSegment ℝ (v 0) (v 3)) (i : Fin 2)
    (hi : edgeFamily (σ₂A hv) i p ∈ segment ℝ (v 0) (v 1)) :
    ∃ j, ∀ x, edgeFamily (σ₂A hv) j x = σ₁ v (edgeFamily (σ₂A hv) i x) := by
  have hp' : p ∈ segment ℝ (v 0) (v 3) := openSegment_subset_segment ℝ _ _ hp
  have n0 : p ≠ v 0 := ne_left_of_mem_openSegment (vertex_ne hv (by decide)) hp
  fin_cases i
  · exact (n0 (meet30 hv hp' hi)).elim
  · exact (n0 (eq_v0_of_σ₂_mem hv hp' hi)).elim

/-- At an inner point `p` of `[v 0, v 3]`, a member of the family `id, σ₂` that sends `p` into
`[v 0, v 3]` is followed by `σ₂` to another member. -/
theorem edgeFamily₂_seg03 (hv : IsSimpleQuadrilateral v) {p : ℂ}
    (hp : p ∈ openSegment ℝ (v 0) (v 3)) (i : Fin 2)
    (hi : edgeFamily (σ₂A hv) i p ∈ segment ℝ (v 0) (v 3)) :
    ∃ j, ∀ x, edgeFamily (σ₂A hv) j x = σ₂ v (edgeFamily (σ₂A hv) i x) := by
  have hp' : p ∈ segment ℝ (v 0) (v 3) := openSegment_subset_segment ℝ _ _ hp
  fin_cases i
  · exact ⟨1, fun _ => rfl⟩
  · exact (σ₂_not_mem hv hp' hi).elim

/-- The family `id, σ₁` spans a developed disc about an inner point of `[v 0, v 1]`. -/
theorem developedDisc_edge₁ (hv : IsSimpleQuadrilateral v) {p : ℂ}
    (hp : p ∈ openSegment ℝ (v 0) (v 1)) :
    ∃ r > 0, DevelopedDisc v p r (edgeFamily (σ₁A hv)) := by
  have hp' : p ∈ segment ℝ (v 0) (v 1) := openSegment_subset_segment ℝ _ _ hp
  have n0 : p ≠ v 0 := ne_left_of_mem_openSegment (vertex_ne hv (by decide)) hp
  have n1 : p ≠ v 1 := ne_right_of_mem_openSegment (vertex_ne hv (by decide)) hp
  have notv : p ∉ range v := fun h => by
    rcases vertex_of_mem01 hv h hp' with e | e
    · exact n0 e
    · exact n1 e
  obtain ⟨r, hr, hD⟩ := edgeHalfDisc hv p hp
  have hD' := Metric.eventually_nhds_iff_ball.2 ⟨r, hr, hD⟩
  have hF := fibres hv
  apply developedDisc_of hv
  · intro i j e
    fin_cases i <;> fin_cases j
    · rfl
    · exact (disjoint_left.1 (disj02 hv) hp'
        (by rw [show p = σ₁ v p from e]; exact σ₁_mem hv hp')).elim
    · exact (disjoint_left.1 (disj02 hv) hp'
        (by rw [show p = σ₁ v p from e.symm]; exact σ₁_mem hv hp')).elim
    · rfl
  · filter_upwards [hD'] with u hu
    rcases hu.1 with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · filter_upwards [hD'] with u hu
    have g : ∀ (hi : u ∈ quadrilateralRegion v) (hj : σ₁ v u ∈ quadrilateralRegion v),
        proj v ⟨u, hi⟩ = proj v ⟨σ₁ v u, hj⟩ := fun hi hj =>
      (hF _ _).2 (Or.inr (Or.inr (Or.inl ⟨hu.2 hi hj, rfl⟩)))
    intro i j hi hj
    fin_cases i <;> fin_cases j
    · rfl
    · exact g hi hj
    · exact (g hj hi).symm
    · rfl
  · exact edgeFamily₁_seg01 hv hp
  · intro i hi
    obtain ⟨y, hy, e⟩ := hi
    have hy' := σ₁_mem hv hy
    rw [e] at hy'
    fin_cases i
    · exact (disjoint_left.1 (disj02 hv) hp' hy').elim
    · exact ⟨0, fun _ => rfl⟩
  · exact edgeFamily₁_seg03 hv hp
  · intro i hi
    obtain ⟨y, hy, e⟩ := hi
    have hy' := σ₂_mem hv hy
    rw [e] at hy'
    fin_cases i
    · exact (n1 (meet01 hv hp' hy')).elim
    · have e2 : σ₁ v p = v 2 := meet12 hv hy' (σ₁_mem hv hp')
      exact (n1 (σ₁_inj hv (e2.trans (σ₁_v1' hv).symm))).elim
  · intro i hi
    fin_cases i
    · exact (notv hi).elim
    · exact (notv (range_of_σ₁ hv hp' hi)).elim

/-- The family `id, σ₂` spans a developed disc about an inner point of `[v 0, v 3]`. -/
theorem developedDisc_edge₂ (hv : IsSimpleQuadrilateral v) {p : ℂ}
    (hp : p ∈ openSegment ℝ (v 0) (v 3)) :
    ∃ r > 0, DevelopedDisc v p r (edgeFamily (σ₂A hv)) := by
  have hp' : p ∈ segment ℝ (v 0) (v 3) := openSegment_subset_segment ℝ _ _ hp
  have n0 : p ≠ v 0 := ne_left_of_mem_openSegment (vertex_ne hv (by decide)) hp
  have n3 : p ≠ v 3 := ne_right_of_mem_openSegment (vertex_ne hv (by decide)) hp
  have notv : p ∉ range v := fun h => by
    rcases vertex_of_mem03 hv h hp' with e | e
    · exact n0 e
    · exact n3 e
  obtain ⟨r, hr, hD⟩ := edgeHalfDisc_σ₂ hv p hp
  have hD' := Metric.eventually_nhds_iff_ball.2 ⟨r, hr, hD⟩
  have hF := fibres hv
  apply developedDisc_of hv
  · intro i j e
    fin_cases i <;> fin_cases j
    · rfl
    · exact (disjoint_left.1 (disj13 hv)
        (by rw [show p = σ₂ v p from e]; exact σ₂_mem hv hp') hp').elim
    · exact (disjoint_left.1 (disj13 hv)
        (by rw [show p = σ₂ v p from e.symm]; exact σ₂_mem hv hp') hp').elim
    · rfl
  · filter_upwards [hD'] with u hu
    rcases hu.1 with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · filter_upwards [hD'] with u hu
    have g : ∀ (hi : u ∈ quadrilateralRegion v) (hj : σ₂ v u ∈ quadrilateralRegion v),
        proj v ⟨u, hi⟩ = proj v ⟨σ₂ v u, hj⟩ := fun hi hj =>
      (hF _ _).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu.2 hi hj, rfl⟩)))))
    intro i j hi hj
    fin_cases i <;> fin_cases j
    · rfl
    · exact g hi hj
    · exact (g hj hi).symm
    · rfl
  · exact edgeFamily₂_seg01 hv hp
  · intro i hi
    obtain ⟨y, hy, e⟩ := hi
    have hy' := σ₁_mem hv hy
    rw [e] at hy'
    fin_cases i
    · exact (n3 (meet23 hv hy' hp')).elim
    · have e2 : σ₂ v p = v 2 := meet12 hv (σ₂_mem hv hp') hy'
      exact (n3 (σ₂_inj hv (e2.trans (σ₂_v3' hv).symm))).elim
  · exact edgeFamily₂_seg03 hv hp
  · intro i hi
    obtain ⟨y, hy, e⟩ := hi
    have hy' := σ₂_mem hv hy
    rw [e] at hy'
    fin_cases i
    · exact (disjoint_left.1 (disj13 hv) hy' hp').elim
    · exact ⟨0, fun _ => rfl⟩
  · intro i hi
    fin_cases i
    · exact (notv hi).elim
    · exact (notv (range_of_σ₂ hv hp' hi)).elim

end SmillieAffine
