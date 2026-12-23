/-
The limit of holomorphic curves of index one is one curve.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.ConnectedLimit
import Canon.Lemmas.EmbeddedContact.Nearby.OneComponent
import Canon.Lemmas.EmbeddedContact.Nearby.ThinSheets
import Canon.Lemmas.EmbeddedContact.Nearby.TurnedCharts
import Canon.Lemmas.EmbeddedContact.SheetedEnd.EndWindings
import Canon.Lemmas.EmbeddedContact.SheetedEnd.HyperbolicOrbit
import Canon.Lemmas.EmbeddedContact.SheetedEnd.IndexOne
import Canon.Lemmas.EmbeddedContact.WeightedCurve.OneCurve

/-!
# The limit of curves of index one

Let holomorphic curves tend to a current, and let this current have index one together with some
cylinders over closed orbits. Then the current is a single curve with multiplicity one.  Otherwise
it contains a cylinder over a closed orbit at which the curve has an end; the winding numbers of the
curve there force the orbit to be hyperbolic, and then its multiplicity is too large for an
admissible orbit set.

## Main result

* `EmbeddedContact.TendstoCurrent.exists_eq_single`
-/

open Complex EmbeddedContact.Ends Filter Function Manifold3 Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {L : ℝ}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {P N q : Set M →₀ ℕ} {𝒟 : Set (ℝ × M) →₀ ℕ}
  {v : ℕ → Parametrisation M}

/-- **The limit** of curves whose currents have index one is one curve with multiplicity one. -/
theorem TendstoCurrent.exists_eq_single (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hreg : ∀ u : Parametrisation M, u.IsCurve α J → ¬ IsOrbitCylinder α u → ∀ n,
      HasCurveIndex α J u n → 1 ≤ n) (hs : IsNearSequence o α J L α' X')
    (h : TendstoCurrent α J α' X' v P N 𝒟)
    (hI : HasECHIndex α J (P + q) (N + q) (𝒟 + cylinderCurrent q) 1)
    (hP : IsAdmissibleOrbitSet α (P + q)) (hN : IsAdmissibleOrbitSet α (N + q))
    (hC : ∀ C ∈ (P + N).support, HasCharts α J α' X' C) : ∃ u : Parametrisation M,
      u.IsCurve α J ∧ ¬ IsOrbitCylinder α u ∧ 𝒟 = .single u.image 1 := by
  classical
  have hJ := hI.1
  obtain ⟨u, P₀, N₀, q₀, hu, hu0, hPN₀, -, -, hq₀, hd, h1, -, -⟩ := hI.exists_eq_add hα hn he hreg
  have hu' {q : Set M →₀ ℕ} (hq : IsOrbitSet α q) : cylinderCurrent q u.image = 0 := by
    by_contra h2
    obtain ⟨C, hC, h3⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support
      (Finsupp.mem_support_iff.2 h2))
    exact hu0 ⟨C, hq C hC, h3.symm⟩
  have hq : IsOrbitSet α q := fun C hC => hP.1 C (by
    rw [Finsupp.mem_support_iff, Finsupp.add_apply]
    exact (Nat.add_pos_right _ (Finsupp.mem_support_iff.1 hC).bot_lt).ne')
  have h𝒟 : 𝒟 u.image = 1 := by
    simpa [hu' hq, hu' hq₀] using DFunLike.congr_fun h1 u.image
  have hsupp : 𝒟.support ⊆ (.single u.image 1 + cylinderCurrent q₀ : Set (ℝ × M) →₀ ℕ).support :=
    h1 ▸ Finsupp.support_mono le_self_add
  obtain ⟨q', h2, hP₀, hN₀⟩ := h.exists_eq_single_add hα hJ hu hu0 hPN₀ hq₀ hsupp
  rw [h𝒟, one_smul] at hP₀ hN₀
  rw [h𝒟] at h2
  refine ⟨u, hu, hu0, ?_⟩
  by_contra hne
  have h3 : q' + q = q₀ := cylinderCurrent_injective (add_left_cancel (a := .single u.image 1) (by
    rw [← h1, h2, add_assoc, cylinderCurrent, cylinderCurrent, cylinderCurrent,
      Finsupp.mapDomain_add]))
  obtain ⟨C, hCq⟩ : ∃ C, q' C ≠ 0 := by
    by_contra! h4
    exact hne (h2.trans (by rw [show q' = 0 from Finsupp.ext h4]; simp [cylinderCurrent]))
  have hCq₀ (C : Set M) (hC : q' C ≠ 0) : C ∈ q₀.support := by
    rw [← h3, Finsupp.mem_support_iff, Finsupp.add_apply]
    exact (Nat.add_pos_left hC.bot_lt _).ne'
  have hCo := hq₀ C (hCq₀ C hCq)
  have hC𝒟 : 𝒟 (univ ×ˢ C) ≠ 0 := by
    rw [h2, Finsupp.add_apply]
    refine (Nat.add_pos_right _ (Nat.pos_of_ne_zero ?_)).ne'
    rwa [cylinderCurrent, Finsupp.mapDomain_apply fun C C' h => by
      simpa using congrArg (Prod.mk (0 : ℝ) ⁻¹' ·) h]
  have hd' (S : Set (ℝ × M)) (hS : S ∈ 𝒟.support) :
      S = u.image ∨ ∃ C ∈ reebOrbits α, S = univ ×ˢ C ∧ Disjoint S u.image := by
    refine (Finset.mem_union.1 (Finsupp.support_add (hsupp hS))).imp (fun h4 => ?_) fun h4 => ?_
    · exact Finset.mem_singleton.1 (Finsupp.support_single_subset h4)
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h4)
      exact ⟨C, hq₀ C hC, rfl, hd C hC⟩
  -- the curve has an end at `C`
  obtain ⟨z, hz, σ, k, hzC⟩ := h.exists_isEnd hα hJ he hu (h𝒟 ▸ one_ne_zero) hd' hCo hC𝒟
  have h4 := Finsupp.mem_support_iff.1 (hPN₀.mem_support hz hzC)
  -- near `C` it is a function with several values
  have hPN : IsOrbitSet α (P + N) := fun C hC => (Finset.mem_union.1 (Finsupp.support_add hC)).elim
    (fun hC => hP.1 C (Finsupp.support_mono le_self_add hC))
    fun hC => hN.1 C (Finsupp.support_mono le_self_add hC)
  obtain ⟨U, hU, hU'⟩ := exists_mem_nhdsSet_forall_disjoint hα hPN hCo
  have hCP : P C ≠ 0 := by
    rw [hP₀, Finsupp.add_apply]
    exact (Nat.add_pos_right _ hCq.bot_lt).ne'
  obtain ⟨θ, K, Φ, K', Φ', hΦ⟩ := hC C (Finsupp.support_mono le_self_add
    (Finsupp.mem_support_iff.2 hCP)) U hU
  have hX := isTamedStructure_complexStructure hα hJ
  have hut := hu.isTamedCurve hα hJ
  obtain ⟨m, hm, hmu⟩ := hut.exists_isWeightedCurve hα he hX
  have hU₀ (C') (hC' : C' ∈ (P₀ + N₀).support) : C' ≠ C → Disjoint (closure U) C' :=
    hU' C' (Finsupp.support_mono (by rw [hP₀, hN₀]; exact add_le_add le_self_add le_self_add) hC')
  have hΦ' := hΦ.turn
  obtain ⟨n, s₀, y, y', hy, hyu⟩ := Parametrisation.exists_isSheeted hα hut hPN₀ hm hmu
    hΦ.toIsFibredChart (fun p hp => (hΦ.mem p hp).1) hU₀
  obtain ⟨n', s₀', w, w', hw, hwu⟩ := Parametrisation.exists_isSheeted hα hut hPN₀ hm hmu
    hΦ'.toIsFibredChart (fun p hp => (hΦ'.mem p hp).1) hU₀
  -- the values are not zero
  have h0 {σ : ℤˣ} {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}
      (hΦ : IsFibredChart α (complexStructure α J) σ C K Φ) {s₀ : ℝ} {n : ℕ} {y : ℝ × ℝ → Fin n → ℂ}
      (hy : ∀ x : ℝ × ℝ, s₀ < x.1 → {z | ‖z‖ < 1 ∧ Φ (x.1, x.2, z) ∈ u.image} = range (y x)) :
      ∀ᶠ s in atTop, ∀ t, ∏ i, y (s, t) i ≠ 0 := by
    filter_upwards [eventually_gt_atTop s₀] with s hs t h5
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h5
    obtain ⟨γ, T, -, hγ, h6, -⟩ := hΦ.exists_isReebOrbit
    have h7 : (0 : ℂ) ∈ {z | ‖z‖ < 1 ∧ Φ (s, t, z) ∈ u.image} :=
      (hy (s, t) hs).symm ▸ ⟨i, hi⟩
    refine disjoint_left.1 (hd C (hCq₀ C hCq)) ⟨mem_univ _, ?_⟩ h7.2
    rw [h6, ← hγ]
    exact mem_range_self _
  obtain ⟨W, hW⟩ := hy.exists_hasWinding hΦ.toIsFibredTube (hΦ.isNondegenerateTube n)
    (F := fun v => ∏ i, v i) (by fun_prop) (fun σ v => Equiv.prod_comp σ v)
    (h0 hΦ.toIsFibredChart hyu)
  obtain ⟨W', hW'⟩ := hw.exists_hasWinding hΦ'.toIsFibredTube (hΦ'.isNondegenerateTube n')
    (F := fun v => ∏ i, v i) (by fun_prop) (fun σ v => Equiv.prod_comp σ v)
    (h0 hΦ'.toIsFibredChart hwu)
  have h5 := hI.floor_add_ceil_sub_eq hα hn he hreg hu hu0 (by simp [h𝒟]) hΦ.hasRotation
    hΦ.toIsFibredChart (k := 𝒟 (univ ×ˢ C)) hC𝒟.bot_lt (by simp) hy hyu hw hwu hW hW'
  have h6 := h.add_le_floor_add_floor hα he hJ hs hu h𝒟 hd' hΦ hU' hC𝒟 hy hyu hw hwu hW hW'
  rw [mul_neg, Int.floor_neg] at h6
  -- so the orbit is hyperbolic
  have h7 := Int.floor_le_ceil ((n' + 𝒟 (univ ×ˢ C) : ℕ) * θ)
  have h8 : ((n + 𝒟 (univ ×ˢ C) : ℕ) * θ : ℝ) = ⌊((n + 𝒟 (univ ×ˢ C) : ℕ) * θ : ℝ)⌋ :=
    ((Int.le_ceil _).trans (Int.cast_le.2 (by omega))).antisymm (Int.floor_le _)
  have h9 := hΦ.toIsFibredChart.isHyperbolicOrbit hα hn hΦ.hasRotation
    (Nat.add_pos_right n hC𝒟.bot_lt) h8
  have h10 := hP.2 C h9
  have h11 := hN.2 C h9
  rw [Finsupp.add_apply] at h4 h10 h11
  rw [hP₀, Finsupp.add_apply] at h10
  rw [hN₀, Finsupp.add_apply] at h11
  omega

end EmbeddedContact
