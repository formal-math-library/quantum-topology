/-
Normal crossings divisors in holomorphic charts.
-/
import Canon.Lemmas.DeligneWeight.Crossing.Projective
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.NormalCrossing
import Canon.Lemmas.FurtherNotions.WeightFiltration.Pairs.Retract

/-!
# Normal crossings in holomorphic charts

A set of points of a smooth projective variety is a normal crossings divisor exactly when it is,
near each point, the union of some coordinate hyperplanes of a holomorphic chart.

## Main results

* `FurtherNotions.isNormalCrossing_iff_exists_isHolomorphicChart`
-/

open Filter Module Module.Grassmannian Set Topology

namespace FurtherNotions

open WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {n a b : ℕ} {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}

/-- Rows are dual to some vectors. -/
theorem exists_rowValues_eq_dualValues
    {W : Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b}
    {A : Fin a ⊕ Fin b → Fin n → ℂ} (hA : IsRows W A) : ∃ w, rowValues w A = dualValues a b := by
  obtain ⟨w₁, hw₁⟩ := hA.1.exists_dual
  obtain ⟨w₂, hw₂⟩ := hA.2.exists_dual
  exact ⟨Sum.elim w₁ w₂, Prod.ext (funext₂ hw₁) (funext₂ hw₂)⟩

/-- The points of the coframes near a coframe of a point are near this point. -/
theorem eventually_mem_of_isRows {x : S} {A : Fin a ⊕ Fin b → Fin n → ℂ} (hA : IsRows x.1 A)
    {N : Set S} (hN : IsOpen N) (hx : x ∈ N) : ∀ᶠ B in 𝓝 A, ∀ y : S, IsRows y.1 B → y ∈ N := by
  have hex (B : coframeSpace S) : ∃ W ∈ S, IsRows W B.1 := B.2
  choose p hp using hex
  let π (B : coframeSpace S) : S := ⟨p B, (hp B).1⟩
  have hπ : Continuous π := continuous_of_isRows continuous_subtype_val fun B => (hp B).2
  obtain ⟨O, hO, hON⟩ := isOpen_induced_iff.1 (hN.preimage hπ)
  have hAO : A ∈ O := by
    have : (⟨A, x.1, x.2, hA⟩ : coframeSpace S) ∈ π ⁻¹' N := by
      rwa [mem_preimage, show π ⟨A, x.1, x.2, hA⟩ = x from Subtype.ext ((hp _).2.eq hA)]
    rwa [← hON] at this
  filter_upwards [hO.mem_nhds hAO] with B hB y hy
  have : (⟨B, y.1, y.2, hy⟩ : coframeSpace S) ∈ π ⁻¹' N := by rwa [← hON]
  rwa [mem_preimage, show π ⟨B, y.1, y.2, hy⟩ = y from Subtype.ext ((hp _).2.eq hy)] at this

/-- The union of some coordinate hyperplanes of a holomorphic chart is a divisor with normal
crossings on the space of the coframes. -/
theorem isCrossingAt_of_isHolomorphicChart (hS : IsNonsingularPair S) {D : Set S} {x : S}
    {A : Fin a ⊕ Fin b → Fin n → ℂ} (hA : IsRows x.1 A) {d : ℕ}
    {e : OpenPartialHomeomorph S (Fin d → ℂ)} (he : IsHolomorphicChart e) (hx : x ∈ e.source)
    {T : Finset (Fin d)} (hD : ∀ y ∈ e.source, y ∈ D ↔ ∃ j ∈ T, e y j = 0) :
    IsCrossingAt (coframeSpace S) (coframeSpace (Subtype.val '' D)) A := by
  have hAS : A ∈ coframeSpace S := ⟨x.1, x.2, hA⟩
  have hY := isNonsingularPair_iff_isSubmanifoldAt.1 hS A hAS
  obtain ⟨σ, hσ, hσr⟩ := he.exists_rows
  obtain ⟨Q, hQ⟩ := he.exists_coord
  obtain ⟨w, hw⟩ := exists_rowValues_eq_dualValues hA
  obtain ⟨R, hR, hRS, hRR⟩ := hY.exists_retract hAS
  have hRA : R A = A := hRR.self_of_nhds hAS
  have hev := eventually_mem_of_isRows hA e.open_source hx
  -- the coordinates of the chart as functions of all rows near `A`
  have hQR : ∀ j, ContDiffAt ℂ 1 (fun B => Q (R B) j) A := fun j => contDiffAt_of_eventually <| by
    have hRe : ∀ᶠ B in 𝓝 A, ∀ y : S, IsRows y.1 (R B) → y ∈ e.source :=
      hR.continuousAt.eventually (by rwa [hRA])
    filter_upwards [hRS, hRe, hR.eventually (by simp)] with B ⟨W, hW, hB⟩ hBe hBR
    exact differentiableAt_pi.1 ((hQ ⟨W, hW⟩ (hBe _ hB) _ hB).1.comp B
      (hBR.differentiableAt one_ne_zero)) j
  refine IsTransverseAt.isCrossingAt (κ := T) (h := fun j B => Q (R B) j)
    (hY.isTransverseAt fun b' => ?_) (fun j => hQR j) ?_
  · -- the rows of the points on a line in the chart
    classical
    let u (j : Fin d) : ℂ := if h : j ∈ T then b' ⟨j, h⟩ else 0
    let l (t : ℂ) : Fin d → ℂ := e x + t • u
    have hl : HasDerivAt l u 0 := by
      have h1 := ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add (e x)
      rwa [one_smul] at h1
    have hl0 : l 0 = e x := by simp [l]
    have hx' := e.map_source hx
    have hσx : IsRows x.1 (σ (e x)) := by simpa only [e.left_inv hx] using hσr _ hx'
    have hσd := hσ.differentiableAt (e.open_target.mem_nhds hx')
    have hwσ := (isTransverse_congr hA hσx).1 (isTransverse_of_rowValues hw)
    let γ (t : ℂ) := pairDualRows w (σ (l t))
    have hγ0 : γ 0 = A := by
      show pairDualRows w (σ (l 0)) = A
      rw [hl0, pairDualRows_congr hσx hA, pairDualRows_eq_self hw]
    have hγ : HasDerivAt γ (fderiv ℂ (fun z => pairDualRows w (σ z)) (e x) u) 0 := by
      have h1 := (DifferentiableAt.comp (g := pairDualRows w) (e x)
        (differentiableAt_pairDualRows hwσ) hσd).hasFDerivAt
      rw [← hl0] at h1 ⊢
      exact h1.comp_hasDerivAt 0 hl
    have hγS : ∀ᶠ t in 𝓝 0, l t ∈ e.target ∧ IsRows (e.symm (l t)).1 (γ t) := by
      have h1 : ∀ᶠ z in 𝓝 (l 0), z ∈ e.target ∧ IsTransverse w (σ z) := by
        rw [hl0]
        exact (e.open_target.eventually_mem hx').and
          (hσd.continuousAt.eventually (eventually_isTransverse hwσ))
      exact (hl.continuousAt.eventually h1).mono fun t ht =>
        ⟨ht.1, (hσr _ ht.1).pairDualRows ht.2⟩
    refine ⟨γ, _, hγ0, hγ, hγS.mono fun t ht => ⟨_, (e.symm (l t)).2, ht.2⟩, fun j _ => ?_⟩
    have h1 := ((hQR j).differentiableAt one_ne_zero).hasFDerivAt
    rw [← hγ0] at h1 hRR
    have h2 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ)
      j.1).hasFDerivAt.comp_hasDerivAt 0 hl
    rw [← hγ0, (h1.comp_hasDerivAt 0 hγ).unique (h2.congr_of_eventuallyEq ?_)]
    · exact dif_pos j.2
    filter_upwards [hγS, hγ.continuousAt.eventually hRR] with t ht htR
    show Q (R (γ t)) j = l t j
    rw [htR ⟨_, (e.symm (l t)).2, ht.2⟩, (hQ _ (e.map_target ht.1) _ ht.2).2, e.right_inv ht.1]
  · filter_upwards [hev, hRR] with B hB hBR ⟨W, hW, hBW⟩
    have hBe := hB ⟨W, hW⟩ hBW
    rw [hBR ⟨W, hW, hBW⟩, (hQ _ hBe _ hBW).2]
    refine Iff.trans ⟨?_, fun h => ⟨W, ⟨_, h, rfl⟩, hBW⟩⟩ ((hD _ hBe).trans (by simp))
    rintro ⟨_, ⟨y, hy, rfl⟩, hyB⟩
    rwa [← show y = ⟨W, hW⟩ from Subtype.ext (IsRows.eq hyB hBW)]

/-- **Normal crossings in holomorphic charts**: a set of points of a nonsingular variety is a normal
crossings divisor exactly when it is, near each point, the union of some coordinate hyperplanes of a
holomorphic chart. -/
theorem isNormalCrossing_iff_exists_isHolomorphicChart (hS : IsNonsingularPair S) {D : Set S} :
    IsNormalCrossing D ↔ ∀ x : S, ∃ (d : ℕ) (e : OpenPartialHomeomorph S (Fin d → ℂ))
      (T : Finset (Fin d)), IsHolomorphicChart e ∧ x ∈ e.source ∧
        ∀ y ∈ e.source, y ∈ D ↔ ∃ j ∈ T, e y j = 0 := by
  refine ⟨fun hD x => ?_, fun h => isNormalCrossing_of_isCrossingAt fun A ⟨W, hW, hA⟩ => ?_⟩
  · obtain ⟨d, e, hx, he⟩ := exists_isHolomorphicChart hS x
    obtain ⟨e', T, he', hx', -, hT⟩ := DeligneWeight.exists_isHolomorphicChart_crossing hD he hx
    exact ⟨d, e', T, he', hx', hT⟩
  · obtain ⟨d, e, T, he, hx, hT⟩ := h ⟨W, hW⟩
    exact isCrossingAt_of_isHolomorphicChart hS (x := ⟨W, hW⟩) hA he hx hT

end FurtherNotions
