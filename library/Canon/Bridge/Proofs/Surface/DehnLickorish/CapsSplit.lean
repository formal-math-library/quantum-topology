/-
The two capped points on the two sides of the image of the curve `c 0`.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.ArcSides
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappedCurves
import Canon.Bridge.Proofs.Surface.DehnLickorish.ChainChart
import Canon.Bridge.Proofs.Surface.DehnLickorish.CutEnds
import Canon.Bridge.Proofs.Surface.DehnLickorish.StandardSystem

/-!
# A system cut along `c 1` and `c 3`

Cut along `c 1` and capped at `p`, `q`, then along the image of `c 3`: the image of `c 0` bounds a
disc which holds one of the new caps and one of `p`, `q`, as the arcs of `c 4` and of `c 2` show.

## Main results

* `Surface.DehnLickorish.exists_disc_split`.
-/

noncomputable section

open Set Function Filter Metric Canon
open scoped Topology Manifold ContDiff

namespace Surface.DehnLickorish

variable {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier] {g : ℕ}
  {c : ℕ → SimpleClosedCurve (𝓡 2) S.carrier}

omit [ConnectedSpace S.carrier] in
/-- A curve takes one value at parameters differing by integers. -/
private theorem curve_add_int (γ : SimpleClosedCurve (𝓡 2) S.carrier) (t : ℝ) (m : ℤ) :
    γ (t + m) = γ t := by
  simpa using γ.periodic.int_mul m t

omit [ConnectedSpace S.carrier] in
/-- A single crossing of `γ` with `δ`, moved into the period after a parameter off `δ`. -/
private theorem exists_crossing_Ioo {γ δ : SimpleClosedCurve (𝓡 2) S.carrier}
    (h : (γ.range ∩ δ.range).ncard = 1) {s : ℝ} (hs : γ s ∉ δ.range) :
    ∃ u ∈ Ioo s (s + 1), γ u ∈ δ.range ∧ ∀ t, γ t ∈ δ.range → ∃ m : ℤ, t = u + m := by
  obtain ⟨u, hu, huniq⟩ := SimpleClosedCurve.exists_param_of_ncard_eq_one h
  refine ⟨u + ((-⌊u - s⌋ : ℤ) : ℝ), ⟨?_, ?_⟩, (curve_add_int γ u _).symm ▸ hu, fun t ht => ?_⟩
  · have h1 := Int.floor_le (u - s)
    refine lt_of_le_of_ne (by push_cast; linarith) fun he => hs ?_
    rw [he]
    exact (curve_add_int γ u _).symm ▸ hu
  · have h1 := Int.lt_floor_add_one (u - s)
    push_cast
    linarith
  · obtain ⟨m, hm⟩ := huniq t ht
    exact ⟨m + ⌊u - s⌋, by push_cast; linarith⟩

omit [ConnectedSpace S.carrier] in
/-- Within an open period after a crossing there is no other one. -/
private theorem notMem_of_Ioo {γ δ : SimpleClosedCurve (𝓡 2) S.carrier} {u : ℝ}
    (huniq : ∀ t, γ t ∈ δ.range → ∃ m : ℤ, t = u + m) {t : ℝ} (ht : t ∈ Ioo u (u + 1)) :
    γ t ∉ δ.range := fun h => by
  obtain ⟨m, rfl⟩ := huniq t h
  have h1 : (0 : ℝ) < m := by linarith [ht.1]
  have h2 : (m : ℝ) < 1 := by linarith [ht.2]
  have h3 : (0 : ℤ) < m := by exact_mod_cast h1
  have h4 : m < (1 : ℤ) := by exact_mod_cast h2
  omega

/-- Two parameters of one open period that differ by an integer are equal. -/
private theorem eq_of_Ioo {a t u : ℝ} (ht : t ∈ Ioo a (a + 1)) (hu : u ∈ Ioo a (a + 1)) {m : ℤ}
    (h : t = u + m) : t = u := by
  have h1 : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith [ht.1, hu.2]
  have h2 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.2, hu.1]
  obtain rfl : m = 0 := by linarith [Int.cast_lt.1 h1, Int.cast_lt.1 h2]
  simpa using h

/-- A period before, approached from the left. -/
private theorem tendsto_sub_one_nhdsLT (s : ℝ) :
    Tendsto (fun t : ℝ => t - 1) (𝓝[<] (s + 1)) (𝓝[<] s) :=
  tendsto_nhdsWithin_iff.2 ⟨((continuous_sub_right (1 : ℝ)).tendsto' _ _ (by simp)).mono_left
    nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t ht => by
      simp only [mem_Iio] at ht ⊢; exact sub_lt_iff_lt_add.2 ht⟩

variable (hg : 2 ≤ g) (hS : homTwoCard S.carrier = 2 ^ (2 * g))
  (hmeet : ∀ i ∈ humphriesIndices g, ∀ j ∈ humphriesIndices g, humphriesMeets i j →
    (c i).IsTransverse (c j) ∧ ((c i).range ∩ (c j).range).ncard = 1)
  (hdisj : ∀ i ∈ humphriesIndices g, ∀ j ∈ humphriesIndices g, i ≠ j → ¬ humphriesMeets i j →
    Disjoint (c i).range (c j).range)
include hg hS hmeet hdisj

/-- After cuts along `c 1` and the image of `c 3`, the image of `c 0` is the unit circle of a
chart whose disc holds one cap of either cut, and the arc of `c 2` from that cap of the first cut
to `c 3` meets neither before its end. -/
theorem exists_disc_split (C : (c 1).CutAndCap) {δ : SimpleClosedCurve (𝓡 2) C.surface.carrier}
    (hδ : ∀ t, δ t = C.toFun (c 3 t)) {b : ℝ × ℝ → S.carrier} (hb : IsAnnularBand (𝓡 2) b)
    (hbc : ∀ t, b (t, 0) = c 3 t) (hb₁ : range b ⊆ (c 1).rangeᶜ) (D : δ.CutAndCap)
    (hD : D.band = C.toFun ∘ b) :
    ∃ (f : ℂ → D.surface.carrier) (p q : C.surface.carrier) (x y : D.surface.carrier) (u s : ℝ),
      IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ f ∧ Injective f ∧
      f '' sphere 0 1 = D.toFun '' (C.toFun '' (c 0).range) ∧
      C.centres = {p, q} ∧ p ≠ q ∧ D.centres = {x, y} ∧ x ≠ y ∧
      x ∈ f '' ball 0 1 ∧ y ∉ f '' closedBall 0 1 ∧
      D.toFun p ∈ f '' ball 0 1 ∧ D.toFun q ∉ f '' closedBall 0 1 ∧
      c 2 s ∈ (c 3).range ∧
      Tendsto (fun τ => C.toFun (c 2 (u + τ * (s - u)))) (𝓝[>] 0) (𝓝 p) ∧
      (∀ τ ∈ Ioc (0 : ℝ) 1, c 2 (u + τ * (s - u)) ∉ (c 1).range) ∧
      ∀ τ ∈ Ioo (0 : ℝ) 1, c 2 (u + τ * (s - u)) ∉ (c 3).range := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 2 := ⟨g - 2, by omega⟩
  have hidx : ∀ {i}, i ≤ 2 * (n + 2) → i ∈ humphriesIndices (n + 2) := fun {i} hi => by
    rw [humphriesIndices, if_pos (by omega), Finset.mem_range]; omega
  have hm : ∀ i j, i ≤ 2 * (n + 2) → j ≤ 2 * (n + 2) → humphriesMeets i j →
      (c i).IsTransverse (c j) ∧ ((c i).range ∩ (c j).range).ncard = 1 :=
    fun i j hi hj => hmeet i (hidx hi) j (hidx hj)
  have hd : ∀ i j, i ≤ 2 * (n + 2) → j ≤ 2 * (n + 2) → i ≠ j → ¬ humphriesMeets i j →
      Disjoint (c i).range (c j).range := fun i j hi hj => hdisj i (hidx hi) j (hidx hj)
  have hoff : ∀ i, i ≤ 2 * (n + 2) → i ≠ 1 → i ≠ 2 → (c i).range ⊆ (c 1).rangeᶜ :=
    fun i hi h1 h2 => subset_compl_iff_disjoint_right.2
      (hd i 1 hi (by omega) h1 (by unfold humphriesMeets; omega))
  -- images on the first capped surface
  have himg : ∀ {A B : Set S.carrier}, A ⊆ (c 1).rangeᶜ → B ⊆ (c 1).rangeᶜ → Disjoint A B →
      Disjoint (C.toFun '' A) (C.toFun '' B) := fun hA hB h => disjoint_iff_inter_eq_empty.2 <| by
    rw [← C.leftInvOn.injOn.image_inter hA hB, h.inter_eq, image_empty]
  have hδr : δ.range = C.toFun '' (c 3).range := by
    rw [show δ.range = range fun t => C.toFun (c 3 t) from congrArg range (funext hδ)]
    exact range_comp C.toFun (c 3).toFun
  have hγ1 : IsConnected (c 1).rangeᶜ :=
    S.isConnected_compl_of_isTransverse (hm 1 2 (by omega) (by omega) (.inl ⟨le_rfl, rfl⟩)).1
      (hm 1 2 (by omega) (by omega) (.inl ⟨le_rfl, rfl⟩)).2
  have := C.connectedSpace_surface hγ1
  have hS₁ := C.homTwoCard_surface (n := n + 1) hγ1 hS
  obtain ⟨a₀, ha₀, ha₀r⟩ := C.exists_curve_toFun (c 0) (hoff 0 (by omega) (by omega) (by omega))
  obtain ⟨a₄, ha₄, ha₄r⟩ := C.exists_curve_toFun (c 4) (hoff 4 (by omega) (by omega) (by omega))
  have ht34 : δ.IsTransverse a₄ := SimpleClosedCurve.CutAndCap.isTransverse_toFun
    (hm 3 4 (by omega) (by omega) (.inl ⟨by omega, rfl⟩)).1
    (hoff 3 (by omega) (by omega) (by omega)) (hoff 4 (by omega) (by omega) (by omega)) hδ ha₄
  have h34 : (δ.range ∩ a₄.range).ncard = 1 := by
    rw [hδr, ha₄r, SimpleClosedCurve.CutAndCap.ncard_inter_image_toFun
      (hoff 3 (by omega) (by omega) (by omega)) (hoff 4 (by omega) (by omega) (by omega))]
    exact (hm 3 4 (by omega) (by omega) (.inl ⟨by omega, rfl⟩)).2
  have hγ3 : IsConnected δ.rangeᶜ := C.surface.isConnected_compl_of_isTransverse ht34 h34
  have := D.connectedSpace_surface hγ3
  have hS₂ := D.homTwoCard_surface (n := n) hγ3 hS₁
  have ha₀off : a₀.range ⊆ δ.rangeᶜ := by
    rw [ha₀r, hδr, subset_compl_iff_disjoint_right]
    exact himg (hoff 0 (by omega) (by omega) (by omega)) (hoff 3 (by omega) (by omega) (by omega))
      (hd 0 3 (by omega) (by omega) (by omega) (by unfold humphriesMeets; omega))
  obtain ⟨A₀, hA₀, hA₀r⟩ := D.exists_curve_toFun a₀ ha₀off
  -- the chain on the twice capped surface
  classical
  have hoff₂ : ∀ i, 1 ≤ i → i ≤ 2 * n → C.toFun '' (c (i + 4)).range ⊆ δ.rangeᶜ := fun i h h' => by
    rw [hδr, subset_compl_iff_disjoint_right]
    exact himg (hoff _ (by omega) (by omega) (by omega)) (hoff 3 (by omega) (by omega) (by omega))
      (hd _ 3 (by omega) (by omega) (by omega) (by unfold humphriesMeets; omega))
  have hex : ∀ i, ∃ (d₁ : SimpleClosedCurve (𝓡 2) C.surface.carrier)
      (d₂ : SimpleClosedCurve (𝓡 2) D.surface.carrier), 1 ≤ i ∧ i ≤ 2 * n →
        (∀ t, d₁ t = C.toFun (c (i + 4) t)) ∧ d₁.range = C.toFun '' (c (i + 4)).range ∧
        (∀ t, d₂ t = D.toFun (d₁ t)) ∧ d₂.range = D.toFun '' d₁.range := fun i => by
    by_cases hi : 1 ≤ i ∧ i ≤ 2 * n
    · obtain ⟨d₁, h₁, h₁r⟩ :=
        C.exists_curve_toFun (c (i + 4)) (hoff _ (by omega) (by omega) (by omega))
      obtain ⟨d₂, h₂, h₂r⟩ := D.exists_curve_toFun d₁ (h₁r ▸ hoff₂ i hi.1 hi.2)
      exact ⟨d₁, d₂, fun _ => ⟨h₁, h₁r, h₂, h₂r⟩⟩
    · exact ⟨a₀, A₀, fun h => absurd h hi⟩
  choose d₁ d₂ hd₂ using hex
  have hchain : IsTransverseChain d₂ (2 * n) := by
    refine ⟨fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i j h1 h2 h3 => ?_⟩
    · obtain ⟨e1, e1r, f1, -⟩ := hd₂ i ⟨h1, by omega⟩
      obtain ⟨e2, e2r, f2, -⟩ := hd₂ (i + 1) ⟨by omega, h2⟩
      exact SimpleClosedCurve.CutAndCap.isTransverse_toFun
        (SimpleClosedCurve.CutAndCap.isTransverse_toFun
          (hm (i + 4) (i + 1 + 4) (by omega) (by omega) (.inl ⟨by omega, by omega⟩)).1
          (hoff _ (by omega) (by omega) (by omega)) (hoff _ (by omega) (by omega) (by omega))
          e1 e2)
        (e1r ▸ hoff₂ i h1 (by omega)) (e2r ▸ hoff₂ (i + 1) (by omega) h2) f1 f2
    · obtain ⟨-, e1r, -, f1r⟩ := hd₂ i ⟨h1, by omega⟩
      obtain ⟨-, e2r, -, f2r⟩ := hd₂ (i + 1) ⟨by omega, h2⟩
      rw [f1r, f2r, e1r, e2r, SimpleClosedCurve.CutAndCap.ncard_inter_image_toFun
        (hoff₂ i h1 (by omega)) (hoff₂ (i + 1) (by omega) h2),
        SimpleClosedCurve.CutAndCap.ncard_inter_image_toFun
          (hoff _ (by omega) (by omega) (by omega)) (hoff _ (by omega) (by omega) (by omega))]
      exact (hm (i + 4) (i + 1 + 4) (by omega) (by omega) (.inl ⟨by omega, by omega⟩)).2
    · obtain ⟨-, e1r, -, f1r⟩ := hd₂ i ⟨h1, by omega⟩
      obtain ⟨-, e2r, -, f2r⟩ := hd₂ j ⟨by omega, h3⟩
      rw [f1r, f2r, e1r, e2r, disjoint_iff_inter_eq_empty,
        ← D.leftInvOn.injOn.image_inter (hoff₂ i h1 (by omega)) (hoff₂ j (by omega) h3),
        (himg (hoff _ (by omega) (by omega) (by omega)) (hoff _ (by omega) (by omega) (by omega))
          (hd _ _ (by omega) (by omega) (by omega) (by unfold humphriesMeets; omega))).inter_eq,
        image_empty]
  have hA₀d : ∀ i, 1 ≤ i → i ≤ 2 * n → Disjoint A₀.range (d₂ i).range := fun i h1 h2 => by
    obtain ⟨-, e1r, -, f1r⟩ := hd₂ i ⟨h1, h2⟩
    rw [hA₀r, f1r, e1r, disjoint_iff_inter_eq_empty,
      ← D.leftInvOn.injOn.image_inter ha₀off (hoff₂ i h1 h2), ha₀r,
      (himg (hoff 0 (by omega) (by omega) (by omega)) (hoff _ (by omega) (by omega) (by omega))
        (hd _ _ (by omega) (by omega) (by omega) (by unfold humphriesMeets; omega))).inter_eq,
      image_empty]
  have hcA₀ : ∀ z ∈ D.centres, z ∉ A₀.range := fun z hz hzA => by
    rw [hA₀r] at hzA
    obtain ⟨w, hw, rfl⟩ := hzA
    exact D.mapsTo_toFun (ha₀off hw) hz
  by_contra hG
  obtain ⟨f, hf, hfi, hfS⟩ := A₀.exists_planeChart_off_chain hS₂ hchain hA₀d
    (hcA₀ (D.disc₁ 0) (.inl rfl))
  -- the chart on the Euclidean plane
  set L := Complex.orthonormalBasisOneI.repr.symm
  set φ : EuclideanSpace ℝ (Fin 2) → D.surface.carrier := f ∘ L
  have hφ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ := fun v =>
    (L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph v).comp (K := 𝓡 2)
      (P := D.surface.carrier) (hf _)
  have hφi : Injective φ := hfi.comp L.injective
  have hsph : φ '' sphere 0 1 = A₀.range := by
    rw [image_comp, L.image_sphere, map_zero, hfS]
  have hball : φ '' ball 0 1 = f '' ball 0 1 := by rw [image_comp, L.image_ball, map_zero]
  -- a band about the image of `c 0`
  obtain ⟨b₀, hb₀, -, hb₀c, hb₀1, hb₀3⟩ := (c 0).exists_band_off_two
    (γ := c 1) (γ' := c 3)
    (hd 0 1 (by omega) (by omega) (by omega) (by unfold humphriesMeets; omega))
    (hd 0 3 (by omega) (by omega) (by omega) (by unfold humphriesMeets; omega))
  have hB₀ := SimpleClosedCurve.CutAndCap.isAnnularBand_toFun_comp (c := C) hb₀ hb₀1
  have hB₀off : range (C.toFun ∘ b₀) ⊆ δ.rangeᶜ := by
    rw [range_comp, hδr, subset_compl_iff_disjoint_right]
    exact himg hb₀1 (hoff 3 (by omega) (by omega) (by omega))
      (subset_compl_iff_disjoint_right.1 hb₀3)
  have hBB := SimpleClosedCurve.CutAndCap.isAnnularBand_toFun_comp (c := D) hB₀ hB₀off
  have hBc : range (fun x => (D.toFun ∘ C.toFun ∘ b₀) (x, 0)) = φ '' sphere 0 1 := by
    rw [hsph, show A₀.range = range fun t => A₀ t from rfl]
    exact congrArg range (funext fun t => by
      show D.toFun (C.toFun (b₀ (t, 0))) = A₀ t
      rw [hA₀, ha₀, hb₀c])
  -- the arc of `c 4`
  obtain ⟨s₄, hs₄, hs₄u⟩ := SimpleClosedCurve.exists_param_of_ncard_eq_one
    (by rw [inter_comm]; exact h34 : (a₄.range ∩ δ.range).ncard = 1)
  have h40 : (c 4).range ∩ (c 0).range = (c 0).range ∩ (c 4).range := inter_comm _ _
  have hs₄' : c 4 s₄ ∈ (c 3).range := by
    rw [ha₄, hδr] at hs₄
    exact C.leftInvOn.injOn.mem_image_iff (hoff 3 (by omega) (by omega) (by omega))
      (hoff 4 (by omega) (by omega) (by omega) ⟨s₄, rfl⟩) |>.1 hs₄
  obtain ⟨s₀, hs₀I, hs₀, hs₀u⟩ := exists_crossing_Ioo
    (h40 ▸ (hm 0 4 (by omega) (by omega) (.inr (.inr (.inl ⟨rfl, rfl⟩)))).2)
    (fun h => disjoint_left.1
      (hd 0 3 (by omega) (by omega) (by omega) (by unfold humphriesMeets; omega)) h hs₄')
  have h34off : ∀ t ∈ Ioo s₄ (s₄ + 1), a₄ t ∈ δ.rangeᶜ := fun t ht h => notMem_of_Ioo hs₄u ht h
  have hA4 : ∀ t ∈ Ioo s₄ (s₄ + 1), t ≠ s₀ → D.toFun (a₄ t) ∉ φ '' sphere 0 1 :=
    fun t ht hne h => by
    rw [hsph, hA₀r, D.leftInvOn.injOn.mem_image_iff ha₀off (h34off t ht), ha₀r, ha₄,
      C.leftInvOn.injOn.mem_image_iff (hoff 0 (by omega) (by omega) (by omega))
        (hoff 4 (by omega) (by omega) (by omega) ⟨t, rfl⟩)] at h
    obtain ⟨m, hm⟩ := hs₀u t h
    exact hne (eq_of_Ioo ht hs₀I hm)
  have ht04 : ((hB₀.parallel 0)).IsTransverse a₄ := by
    have h := SimpleClosedCurve.CutAndCap.isTransverse_toFun
      (hm 0 4 (by omega) (by omega) (.inr (.inr (.inl ⟨rfl, rfl⟩)))).1
      (hoff 0 (by omega) (by omega) (by omega)) (hoff 4 (by omega) (by omega) (by omega)) ha₀ ha₄
    have hfun : (hB₀.parallel 0).toFun = a₀.toFun :=
      funext fun t => (congrArg C.toFun (hb₀c t)).trans (ha₀ t).symm
    unfold SimpleClosedCurve.IsTransverse SimpleClosedCurve.velocity at h ⊢
    rw [hfun]
    exact h
  obtain ⟨k, hk, hk'⟩ := hB₀.exists_side_of_transverse ht04 (s := s₀)
    (hs₀.elim fun t ht => ⟨t, (congrArg C.toFun ((hb₀c t).trans ht)).trans (ha₄ s₀).symm⟩)
  have hlift : ∀ (d : Bool) (t : ℝ), (a₄ t ∈ range (C.toFun ∘ b₀) ∧
      0 < coreSide d * bandHeight (C.toFun ∘ b₀) (a₄ t)) →
      ∃ q : ℝ × ℝ, D.toFun (a₄ t) = (D.toFun ∘ C.toFun ∘ b₀) q ∧ 0 < coreSide d * q.2 := by
    rintro d t ⟨⟨q, hq⟩, h⟩
    rw [← hq, hB₀.bandHeight_apply] at h
    exact ⟨q, congrArg D.toFun hq.symm, h⟩
  obtain ⟨a, a', haa, hane, hra, hla⟩ := D.exists_ends ht34 hs₄
  have hla' : Tendsto (fun t => D.toFun (a₄ t)) (𝓝[<] (s₄ + 1)) (𝓝 a') := by
    exact (hla.comp (tendsto_sub_one_nhdsLT s₄)).congr
      fun t => congrArg D.toFun (a₄.periodic.sub_eq t)
  have hoffc : ∀ z ∈ D.centres, z ∉ φ '' sphere 0 1 := fun z hz => hsph ▸ hcA₀ z hz
  have hsplit4 : a ∈ φ '' ball 0 1 ↔ a' ∉ φ '' ball 0 1 :=
    ends_mem_iff_of_crossing hφ hφi hBB hBc hs₀I
      (D.contMDiffOn_toFun.continuousOn.comp a₄.contMDiff_toFun.continuous.continuousOn
        fun t ht => h34off t ht)
      hA4 (hk.mono fun t => hlift k t) (hk'.mono fun t => hlift _ t) hra hla'
      (hoffc a (haa ▸ .inl rfl)) (hoffc a' (haa ▸ .inr rfl))
  -- the two arcs of `c 2`
  obtain ⟨s₁, hs₁, hs₁u⟩ := SimpleClosedCurve.exists_param_of_ncard_eq_one
    (by rw [inter_comm]; exact (hm 1 2 (by omega) (by omega) (.inl ⟨le_rfl, rfl⟩)).2 :
      ((c 2).range ∩ (c 1).range).ncard = 1)
  obtain ⟨s₃, hs₃I, hs₃, hs₃u⟩ := exists_crossing_Ioo
    (hm 2 3 (by omega) (by omega) (.inl ⟨by omega, rfl⟩)).2
    (fun h => disjoint_left.1
      (hd 1 3 (by omega) (by omega) (by omega) (by unfold humphriesMeets; omega)) hs₁ h)
  have h21 : ∀ t ∈ Ioo s₁ (s₁ + 1), c 2 t ∉ (c 1).range := fun t ht => notMem_of_Ioo hs₁u ht
  have h23 : ∀ t ∈ Ioo s₁ (s₁ + 1), t ≠ s₃ → c 2 t ∉ (c 3).range := fun t ht hne h => by
    obtain ⟨m, hm⟩ := hs₃u t h
    exact hne (eq_of_Ioo ht hs₃I hm)
  obtain ⟨p₀, q₀, hpq, hpqne, hp₀, hq₀⟩ :=
    C.exists_ends (hm 1 2 (by omega) (by omega) (.inl ⟨le_rfl, rfl⟩)).1 hs₁
  have hq₀' : Tendsto (fun t => C.toFun (c 2 t)) (𝓝[<] (s₁ + 1)) (𝓝 q₀) := by
    exact (hq₀.comp (tendsto_sub_one_nhdsLT s₁)).congr
      fun t => congrArg C.toFun ((c 2).periodic.sub_eq t)
  have hcen : ∀ z ∈ C.centres, z ∈ δ.rangeᶜ ∧ D.toFun z ∉ φ '' sphere 0 1 := fun z hz => by
    have hzi : ∀ i, i ≤ 2 * (n + 2) → i ≠ 1 → i ≠ 2 → z ∉ C.toFun '' (c i).range :=
      fun i hi h1 h2 ⟨w, hw, hwz⟩ => C.mapsTo_toFun (hoff i hi h1 h2 hw) (hwz ▸ hz)
    have h3 : z ∈ δ.rangeᶜ := hδr ▸ hzi 3 (by omega) (by omega) (by omega)
    refine ⟨h3, ?_⟩
    rw [hsph, hA₀r, D.leftInvOn.injOn.mem_image_iff ha₀off h3, ha₀r]
    exact hzi 0 (by omega) (by omega) (by omega)
  obtain ⟨k₃, hk₃, hk₃'⟩ := hb.exists_side_of_transverse (γ := c 2) (s := s₃) (by
      have h := (hm 3 2 (by omega) (by omega) (.inr (.inl ⟨by omega, rfl⟩))).1
      have hfun : (hb.parallel 0).toFun = (c 3).toFun := funext hbc
      unfold SimpleClosedCurve.IsTransverse SimpleClosedCurve.velocity at h ⊢
      rw [hfun]
      exact h) (hs₃.elim fun t ht => ⟨t, (hbc t).trans ht⟩)
  have hBD := SimpleClosedCurve.CutAndCap.isAnnularBand_toFun_comp (c := C) hb hb₁
  have hk₃D : ∀ (d : Bool) (l : Filter ℝ), l ≤ 𝓝 s₃ →
      (∀ᶠ t in l, c 2 t ∈ range b ∧ 0 < coreSide d * bandHeight b (c 2 t)) →
      Tendsto (fun t => D.toFun (C.toFun (c 2 t))) l
        (𝓝 (bif d then D.disc₁ 0 else D.disc₂ 0)) := fun d l hl h => by
    have heq : ∀ {t}, c 2 t ∈ range b →
        bandHeight D.band (C.toFun (c 2 t)) = bandHeight b (c 2 t) := by
      rintro t ⟨q, hq⟩
      rw [← hq, hb.bandHeight_apply, hD, show C.toFun (b q) = (C.toFun ∘ b) q from rfl,
        hBD.bandHeight_apply]
    have hsr : c 2 s₃ ∈ (hb.parallel 0).range :=
      hs₃.elim fun t ht => ⟨t, (hbc t).trans ht⟩
    obtain ⟨hsr', h0⟩ := hb.mem_range_parallel_iff.1 hsr
    have hH : Tendsto (fun t => bandHeight b (c 2 t)) l (𝓝 0) :=
      h0 ▸ (hb.contDiffAt_height_comp (c 2) hsr').continuousAt.tendsto.mono_left hl
    refine D.tendsto_toFun_side (hH.congr' (h.mono fun t ht => (heq ht.1).symm))
      (h.mono fun t ht => ⟨?_, (heq ht.1).symm ▸ ht.2⟩)
    obtain ⟨q, hq⟩ := ht.1
    exact ⟨q, by rw [hD, ← hq]; rfl⟩
  set x₀ := bif k₃ then D.disc₁ 0 else D.disc₂ 0 with hx₀
  set y₀ := bif (!k₃) then D.disc₁ 0 else D.disc₂ 0 with hy₀
  have hxy : D.centres = {y₀, x₀} ∧ y₀ ≠ x₀ := by
    have hne : D.disc₁ 0 ≠ D.disc₂ 0 :=
      Set.disjoint_iff_forall_ne.1 D.disjoint_discs ⟨0, rfl⟩ ⟨0, rfl⟩
    cases k₃
    · exact ⟨rfl, hne⟩
    · exact ⟨pair_comm _ _, hne.symm⟩
  have hsplit : x₀ ∈ φ '' ball 0 1 ↔ y₀ ∉ φ '' ball 0 1 := by
    rcases pair_eq_pair_iff.1 (haa.symm.trans hxy.1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun h h' => hsplit4.1 h' h, fun h => by_contra fun h' => h (hsplit4.2 h')⟩
    · exact hsplit4
  have hoff2 : ∀ t ∈ Ioo s₁ (s₁ + 1), t ≠ s₃ →
      C.toFun (c 2 t) ∈ δ.rangeᶜ ∧ D.toFun (C.toFun (c 2 t)) ∉ φ '' sphere 0 1 := fun t ht hne => by
    have h3 : C.toFun (c 2 t) ∈ δ.rangeᶜ := fun h => by
      rw [hδr, C.leftInvOn.injOn.mem_image_iff (hoff 3 (by omega) (by omega) (by omega))
        (h21 t ht)] at h
      exact h23 t ht hne h
    refine ⟨h3, fun h => ?_⟩
    rw [hsph, hA₀r, D.leftInvOn.injOn.mem_image_iff ha₀off h3, ha₀r,
      C.leftInvOn.injOn.mem_image_iff (hoff 0 (by omega) (by omega) (by omega)) (h21 t ht)] at h
    exact disjoint_left.1 (hd 2 0 (by omega) (by omega) (by omega)
      (by unfold humphriesMeets; omega)) ⟨t, rfl⟩ h
  have hlim : ∀ {z} {l : Filter ℝ}, z ∈ C.centres →
      Tendsto (fun t => C.toFun (c 2 t)) l (𝓝 z) →
      Tendsto (fun t => D.toFun (C.toFun (c 2 t))) l (𝓝 (D.toFun z)) := fun hz h =>
    (D.contMDiffOn_toFun.continuousOn.continuousAt
      (δ.isCompact_range.isClosed.isOpen_compl.mem_nhds (hcen _ hz).1)).tendsto.comp h
  have hc2 : ContinuousOn (fun t => D.toFun (C.toFun (c 2 t))) (Ioo s₁ (s₁ + 1) \ {s₃}) :=
    D.contMDiffOn_toFun.continuousOn.comp
      (C.contMDiffOn_toFun.continuousOn.comp (c 2).contMDiff_toFun.continuous.continuousOn
        fun t ht => h21 t ht.1) fun t ht => (hoff2 t ht.1 ht.2).1
  have hp₀c : p₀ ∈ C.centres := hpq ▸ .inl rfl
  have hq₀c : q₀ ∈ C.centres := hpq ▸ .inr rfl
  have hy₀c : y₀ ∈ D.centres := hxy.1 ▸ .inl rfl
  have hx₀c : x₀ ∈ D.centres := hxy.1 ▸ .inr rfl
  have hfirst : D.toFun p₀ ∈ φ '' ball 0 1 ↔ y₀ ∈ φ '' ball 0 1 :=
    ends_mem_iff_of_arc hφ hs₃I.1
      (hc2.mono fun t ht => ⟨⟨ht.1, ht.2.trans hs₃I.2⟩, ht.2.ne⟩)
      (fun t ht => (hoff2 t ⟨ht.1, ht.2.trans hs₃I.2⟩ ht.2.ne).2) (hlim hp₀c hp₀)
      (hk₃D _ _ nhdsWithin_le_nhds hk₃') (hcen _ hp₀c).2 (hoffc _ hy₀c)
  have hsecond : x₀ ∈ φ '' ball 0 1 ↔ D.toFun q₀ ∈ φ '' ball 0 1 :=
    ends_mem_iff_of_arc hφ hs₃I.2
      (hc2.mono fun t ht => ⟨⟨hs₃I.1.trans ht.1, ht.2⟩, ht.1.ne'⟩)
      (fun t ht => (hoff2 t ⟨hs₃I.1.trans ht.1, ht.2⟩ ht.1.ne').2)
      (hk₃D _ _ nhdsWithin_le_nhds hk₃) (hlim hq₀c hq₀') (hoffc _ hx₀c) (hcen _ hq₀c).2
  have hout : ∀ {z}, z ∉ φ '' sphere 0 1 → z ∉ φ '' ball 0 1 → z ∉ f '' closedBall 0 1 := by
    intro z h h' hz
    rw [hsph, ← hfS] at h
    rw [hball] at h'
    rw [← ball_union_sphere, image_union] at hz
    exact hz.elim h' h
  refine hG ?_
  by_cases hy : y₀ ∈ φ '' ball 0 1
  · have hx : x₀ ∉ φ '' ball 0 1 := fun h => hsplit.1 h hy
    refine ⟨f, p₀, q₀, y₀, x₀, s₁, s₃, hf, hfi, by rw [hfS, hA₀r, ha₀r], hpq, hpqne, hxy.1, hxy.2,
      hball ▸ hy, hout (hoffc _ hx₀c) hx, hball ▸ hfirst.2 hy,
      hout (hcen _ hq₀c).2 fun h => hx (hsecond.2 h), hs₃, ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
    · refine hp₀.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact ((continuous_const.add (continuous_id.mul continuous_const)).tendsto' _ _
          (by simp)).mono_left nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun τ (hτ : 0 < τ) =>
          lt_add_of_pos_right _ (mul_pos hτ (sub_pos.2 hs₃I.1))
    · refine h21 _ ⟨lt_add_of_pos_right _ (mul_pos hτ.1 (sub_pos.2 hs₃I.1)), ?_⟩
      nlinarith [hs₃I.1, hs₃I.2, hτ.2]
    · refine h23 _ ⟨lt_add_of_pos_right _ (mul_pos hτ.1 (sub_pos.2 hs₃I.1)), ?_⟩ ?_
      · nlinarith [hs₃I.1, hs₃I.2, hτ.2]
      · exact ne_of_lt (lt_sub_iff_add_lt'.1 (mul_lt_of_lt_one_left (sub_pos.2 hs₃I.1) hτ.2))
  · have hx : x₀ ∈ φ '' ball 0 1 := hsplit.2 hy
    refine ⟨f, q₀, p₀, x₀, y₀, s₁ + 1, s₃, hf, hfi, by rw [hfS, hA₀r, ha₀r],
      hpq.trans (pair_comm _ _), hpqne.symm, hxy.1.trans (pair_comm _ _), hxy.2.symm,
      hball ▸ hx, hout (hoffc _ hy₀c) hy, hball ▸ hsecond.1 hx,
      hout (hcen _ hp₀c).2 fun h => hy (hfirst.1 h), hs₃, ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
    · refine hq₀'.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact ((continuous_const.add (continuous_id.mul continuous_const)).tendsto' _ _
          (by simp)).mono_left nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun τ (hτ : 0 < τ) =>
          add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hτ (sub_neg.2 hs₃I.2))
    · refine h21 _ ⟨?_, add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hτ.1 (sub_neg.2 hs₃I.2))⟩
      nlinarith [hs₃I.1, hs₃I.2, hτ.2]
    · refine h23 _ ⟨?_, add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hτ.1 (sub_neg.2 hs₃I.2))⟩ ?_
      · nlinarith [hs₃I.1, hs₃I.2, hτ.2]
      · exact ne_of_gt (by nlinarith [hs₃I.2, hτ.2])

end Surface.DehnLickorish

end
