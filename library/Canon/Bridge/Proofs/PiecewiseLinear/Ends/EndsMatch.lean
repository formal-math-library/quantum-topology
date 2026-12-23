import Canon.Bridge.Proofs.PiecewiseLinear.Ends.StarComplex

/-!
# The ends of a punctured polyhedron

A piecewise-affine bijection between finite polyhedra less cone points, with piecewise-affine
inverse, carries the ends onto the ends: for each cone point on one side there is one on the
other, and the points close to the first go to points close to the second.

* `Canon.Ends.HasConeStars`: finitely many vertices whose closed stars are cones over surfaces.
* `Canon.Ends.TendsToEnd`: the map takes the end at one vertex to the end at another.
* `Canon.Ends.IsPuncturedBijection.exists_end`: every end goes to an end.
-/

open Set Geometry

namespace Canon.Ends

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [LinearOrder F]

/-- The closed stars of the vertices in `V` are cones over surfaces and no edge joins two of
them. -/
structure HasConeStars (X : SimplicialComplex ℝ E) (V : Finset E) : Prop where
  finite : X.faces.Finite
  vertex_mem : ∀ v ∈ V, ({v} : Finset E) ∈ X.faces
  isCone : ∀ v ∈ V, IsConeOnSurface (starComplex X v) v
  separated : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → ({v, w} : Finset E) ∉ X.faces

/-- A piecewise-affine bijection off two finite sets of cone points, with inverse. -/
structure IsPuncturedBijection (X : SimplicialComplex ℝ E) (V : Finset E)
    (X' : SimplicialComplex ℝ F) (V' : Finset F) (f : E → F) (f' : F → E) : Prop where
  source : HasConeStars X V
  target : HasConeStars X' V'
  bijOn : BijOn f (X.space \ V) (X'.space \ V')
  invOn : InvOn f' f (X.space \ V) (X'.space \ V')
  piecewiseAffine : IsPiecewiseAffineOn f (X.space \ V)
  piecewiseAffine' : IsPiecewiseAffineOn f' (X'.space \ V')

/-- Points close enough to `v` go as close to `v'` as desired. -/
def TendsToEnd (X : SimplicialComplex ℝ E) (V : Finset E) (X' : SimplicialComplex ℝ F)
    (f : E → F) (v : E) (v' : F) : Prop :=
  ∀ c < (1 : ℝ), ∃ c' < (1 : ℝ), ∀ x ∈ X.space \ (V : Set E), c' ≤ bary X v x →
    c < bary X' v' (f x)

variable {X : SimplicialComplex ℝ E} {V : Finset E} {X' : SimplicialComplex ℝ F} {V' : Finset F}
  {f : E → F} {f' : F → E} {v w : E}

/-- Points of the link of one cone point are not cone points. -/
theorem HasConeStars.notMem_of_baseSet (h : HasConeStars X V) (hv : v ∈ V) {x : E}
    (hx : x ∈ baseSet (starComplex X v) v) : x ∉ (V : Set E) := fun hxV ↦ by
  obtain ⟨s, ⟨⟨hs, hvs⟩, hvns⟩, hxs⟩ := mem_iUnion₂.1 hx
  have hxs' : x ∈ s := Finset.singleton_subset_iff.1 (face_subset_of_mem (h.vertex_mem x hxV) hs
    (by rw [openFace_singleton]; rfl) hxs)
  exact h.separated v hv x hxV (fun he ↦ hvns (he ▸ hxs')) (X.down_closed hvs
    (Finset.insert_subset_insert v (Finset.singleton_subset_iff.2 hxs'))
    (Finset.insert_nonempty _ _))

/-- Off the cone points every coordinate at a cone point is less than one. -/
theorem bary_lt_one_of_notMem {x : E} (hx : x ∈ X.space \ (V : Set E)) (hv : v ∈ V) :
    bary X v x < 1 :=
  (bary_le_one hx.1).lt_of_ne fun h ↦ hx.2 (eq_of_bary_eq_one hx.1 h ▸ hv)

/-- Near each cone point there are points with any coordinate less than one. -/
theorem HasConeStars.exists_bary_eq (h : HasConeStars X V) (hv : v ∈ V) {c : ℝ} (hc : 0 ≤ c)
    (hc1 : c < 1) : ∃ x ∈ X.space \ (V : Set E), bary X v x = c := by
  obtain ⟨b, hb⟩ := (isConnected_baseSet (h.isCone v hv)).nonempty
  obtain ⟨hm, hbm⟩ := add_smul_mem_starComplex hb (t := 1 - c) ⟨by linarith, by linarith⟩
  refine ⟨_, ⟨starComplex_space_subset hm, fun hV ↦ ?_⟩, hbm.trans (by ring)⟩
  rcases eq_or_ne (v + (1 - c) • (b - v)) v with he | he
  · rw [he, bary_self (h.vertex_mem v hv)] at hbm
    linarith
  · have hV' : v + (1 - c) • (b - v) ∈ V := hV
    have h1 := bary_add_le_one (starComplex_space_subset hm) he (v := v + (1 - c) • (b - v))
      (w := v)
    rw [bary_self (h.vertex_mem _ hV'), hbm] at h1
    rcases hc.eq_or_lt with hc0 | hc0
    · rw [← hc0, sub_zero, one_smul, add_sub_cancel] at hV'
      exact h.notMem_of_baseSet hv hb hV'
    · linarith

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [LinearOrder E] in
/-- Barycentric coordinates are continuous on the space. -/
theorem continuousOn_bary (hX : X.faces.Finite) (v : E) :
    ContinuousOn (bary X v) X.space := by
  classical
  exact (isPiecewiseAffineOn_vertexMap hX _).1.congr fun x hx ↦ bary_eq_vertexMap v hx

namespace IsPuncturedBijection

variable (h : IsPuncturedBijection X V X' V' f f')
include h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The inverse is a punctured bijection. -/
theorem symm : IsPuncturedBijection X' V' X V f' f :=
  ⟨h.target, h.source, h.bijOn.symm h.invOn.symm, h.invOn.symm, h.piecewiseAffine',
    h.piecewiseAffine⟩

/-- Points away from the cone points go to points away from a given one. -/
theorem exists_bound {c : ℝ} (hc : c < 1) {v' : F} (hv' : v' ∈ V') :
    ∃ c' < (1 : ℝ), ∀ x ∈ X.space \ (V : Set E), (∀ v ∈ V, bary X v x ≤ c) →
      bary X' v' (f x) < c' := by
  set Z := {x | x ∈ X.space ∧ ∀ v ∈ V, bary X v x ≤ c} with hZ
  have hZV : Z ⊆ X.space \ (V : Set E) := fun x hx ↦ ⟨hx.1, fun hxV ↦ by
    have := hx.2 x hxV
    rw [bary_self (h.source.vertex_mem x hxV)] at this
    linarith⟩
  have hX : IsCompact X.space :=
    h.source.finite.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hZc : IsCompact Z := by
    have hsplit : Z = X.space ∩ ⋂ v ∈ V, (X.space ∩ bary X v ⁻¹' Iic c) := by
      ext x
      simp only [hZ, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_Iic]
      exact ⟨fun hx ↦ ⟨hx.1, fun v hv ↦ ⟨hx.1, hx.2 v hv⟩⟩, fun hx ↦ ⟨hx.1, fun v hv ↦ (hx.2 v hv).2⟩⟩
    rw [hsplit]
    exact hX.inter_right (isClosed_biInter fun v _ ↦
      (continuousOn_bary h.source.finite v).preimage_isClosed_of_isClosed hX.isClosed isClosed_Iic)
  have hcont : ContinuousOn (fun x ↦ bary X' v' (f x)) Z :=
    (continuousOn_bary h.target.finite v').comp (h.piecewiseAffine.1.mono hZV)
      fun x hx ↦ (h.bijOn.mapsTo (hZV hx)).1
  rcases Z.eq_empty_or_nonempty with hZe | hZne
  · exact ⟨c, hc, fun x hx hxc ↦ absurd (show x ∈ Z from ⟨hx.1, hxc⟩) (by simp [hZe])⟩
  obtain ⟨x₀, hx₀, hmax⟩ := hZc.exists_isMaxOn hZne hcont
  obtain ⟨c', hc', hc'1⟩ := exists_between (bary_lt_one_of_notMem (h.bijOn.mapsTo (hZV hx₀)) hv')
  exact ⟨c', hc'1, fun x hx hxc ↦ (hmax (show x ∈ Z from ⟨hx.1, hxc⟩)).trans_lt hc'⟩

/-- Every end goes to an end. -/
theorem exists_end (hv : v ∈ V) : ∃ v' ∈ V', TendsToEnd X V X' f v v' := by
  obtain ⟨c₁, hc₁, hb₁⟩ := h.symm.exists_bound (c := 1 / 2) (by norm_num) hv
  set d := max c₁ (1 / 2) with hd
  have hd0 : 0 < d := lt_max_of_lt_right (by norm_num)
  have hd1 : d < 1 := max_lt hc₁ (by norm_num)
  set U := {x | x ∈ X.space ∧ d ≤ bary X v x ∧ bary X v x < 1} with hU
  have hUV : U ⊆ X.space \ (V : Set E) := fun x hx ↦ ⟨hx.1, fun hxV ↦ by
    rcases eq_or_ne x v with rfl | he
    · exact hx.2.2.ne (bary_self (h.source.vertex_mem x hxV))
    · have h1 := bary_add_le_one hx.1 he (v := x) (w := v)
      rw [bary_self (h.source.vertex_mem x hxV)] at h1
      linarith [hx.2.1]⟩
  have hnear : ∀ x ∈ X.space \ (V : Set E), d ≤ bary X v x →
      ∃ v' ∈ V', 1 / 2 < bary X' v' (f x) := fun x hx hdx ↦ by
    by_contra hno
    push Not at hno
    have := hb₁ (f x) (h.bijOn.mapsTo hx) hno
    rw [h.invOn.1 hx] at this
    linarith [le_max_left c₁ (1 / 2 : ℝ)]
  have hconn := (isPreconnected_setOf_le_bary (h.source.isCone v hv) hd0).image f
    (h.piecewiseAffine.1.mono hUV)
  obtain ⟨x₀, hx₀, hx₀d⟩ := h.source.exists_bary_eq hv hd0.le hd1
  obtain ⟨v', hv', hx₀'⟩ := hnear x₀ hx₀ hx₀d.ge
  have hall : ∀ x ∈ U, 1 / 2 < bary X' v' (f x) := fun x hxU ↦ by
    by_contra hn
    have hcl : ∀ w, IsClosed (X'.space ∩ bary X' w ⁻¹' Ici (1 / 2)) := fun w ↦
      (continuousOn_bary h.target.finite w).preimage_isClosed_of_isClosed
        (h.target.finite.isCompact_biUnion fun s _ ↦
          s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed isClosed_Ici
    obtain ⟨v'', hv'', hxv''⟩ := hnear x (hUV hxU) hxU.2.1
    obtain ⟨_, ⟨z, hzU, rfl⟩, hz₁, hz₂⟩ := isPreconnected_closed_iff.1 hconn
      (X'.space ∩ bary X' v' ⁻¹' Ici (1 / 2))
      (⋃ w ∈ V'.erase v', X'.space ∩ bary X' w ⁻¹' Ici (1 / 2))
      (hcl v') (isClosed_biUnion_finset fun w _ ↦ hcl w) (by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨w, hw, hzw⟩ := hnear z (hUV hz) hz.2.1
        have hfz := (h.bijOn.mapsTo (hUV hz)).1
        by_cases hwv : w = v'
        · exact .inl ⟨hfz, hwv ▸ hzw.le⟩
        · exact .inr (mem_biUnion (Finset.mem_erase.2 ⟨hwv, hw⟩) ⟨hfz, hzw.le⟩))
      ⟨f x₀, mem_image_of_mem f ⟨hx₀.1, hx₀d.ge, bary_lt_one_of_notMem hx₀ hv⟩,
        (h.bijOn.mapsTo hx₀).1, hx₀'.le⟩
      ⟨f x, mem_image_of_mem f hxU, mem_biUnion (Finset.mem_erase.2
        ⟨fun he ↦ hn (he ▸ hxv''), hv''⟩) ⟨(h.bijOn.mapsTo (hUV hxU)).1, hxv''.le⟩⟩
    obtain ⟨w, hw, hz₂'⟩ := mem_iUnion₂.1 hz₂
    obtain ⟨w', hw', hzw'⟩ := hnear z (hUV hzU) hzU.2.1
    have hwne := (Finset.mem_erase.1 hw).1
    have hfz := (h.bijOn.mapsTo (hUV hzU)).1
    have e₁ : (1 / 2 : ℝ) ≤ bary X' v' (f z) := hz₁.2
    have e₂ : (1 / 2 : ℝ) ≤ bary X' w (f z) := hz₂'.2
    rcases eq_or_ne w' v' with rfl | hne
    · linarith [bary_add_le_one hfz hwne.symm]
    · linarith [bary_add_le_one hfz hne]
  refine ⟨v', hv', fun c hc ↦ ?_⟩
  obtain ⟨c₂, hc₂, hb₂⟩ := h.symm.exists_bound (c := max c (1 / 2)) (max_lt hc (by norm_num)) hv
  refine ⟨max c₂ d, max_lt hc₂ hd1, fun x hx hcx ↦ ?_⟩
  have hhalf := hall x ⟨hx.1, (le_max_right _ _).trans hcx, bary_lt_one_of_notMem hx hv⟩
  by_contra hn
  push Not at hn
  have := hb₂ (f x) (h.bijOn.mapsTo hx) fun w _ ↦ by
    rcases eq_or_ne w v' with rfl | hne
    · exact hn.trans (le_max_left _ _)
    · have := bary_add_le_one (h.bijOn.mapsTo hx).1 hne
      exact le_max_of_le_right (by linarith)
  rw [h.invOn.1 hx] at this
  linarith [le_max_left c₂ d]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Ends are carried back where they came from. -/
theorem eq_of_tendsToEnd {v' : F} (hv : v ∈ V)
    (h₁ : TendsToEnd X V X' f v v') (h₂ : TendsToEnd X' V' X f' v' w) : w = v := by
  obtain ⟨c₂, hc₂, hb₂⟩ := h₂ (3 / 4) (by norm_num)
  obtain ⟨c₁, hc₁, hb₁⟩ := h₁ c₂ hc₂
  obtain ⟨x, hx, hxc⟩ := h.source.exists_bary_eq hv
    (le_max_of_le_right (by norm_num) : (0 : ℝ) ≤ max c₁ (3 / 4)) (max_lt hc₁ (by norm_num))
  have := hb₂ (f x) (h.bijOn.mapsTo hx) (hb₁ x hx (hxc ▸ le_max_left _ _)).le
  rw [h.invOn.1 hx] at this
  by_contra hne
  linarith [bary_add_le_one hx.1 hne, hxc, le_max_right c₁ (3 / 4 : ℝ)]

end IsPuncturedBijection

end Canon.Ends
