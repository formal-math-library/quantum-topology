import Canon.Surface.Wajnryb.Proofs.Relations.Model
import Canon.Surface.Wajnryb.Proofs.Twists.Inverse

/-!
# Left-handed twists about freely homotopic curves

A parametrised simple closed curve of a closed surface is carried by an isotopy onto a smooth one
representing the same element of the fundamental group or its inverse.  So left-handed twists
about simple closed curves that represent, up to conjugation and inversion, the same element are
equal; also for the identity, as then both curves bound discs and both twists are trivial.

## Main results

* `Surface.exists_simpleClosedCurve_of_loopRepresents`
* `Surface.IsLeftDehnTwist.eq_of_loopRepresents`
-/

noncomputable section

namespace Surface

open Set Function Metric
open scoped Manifold ContDiff unitInterval
open Canon (LoopRepresents)

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {x₀ : S} {g : ℕ}

omit [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- Freely homotopic closed curves represent the same elements. -/
theorem loopRepresents_of_loopHomotopic {γ δ : ℝ → S} (h : LoopHomotopic γ δ)
    {u : FundamentalGroup S x₀} (hu : LoopRepresents γ u) : LoopRepresents δ u := by
  obtain ⟨H, hH, h0, h1, hp⟩ := h
  obtain rfl : γ = fun t => H (0, t) := funext fun t => (h0 t).symm
  obtain rfl : δ = fun t => H (1, t) := funext fun t => (h1 t).symm
  exact Canon.LoopRepresents.of_homotopy (H := ⟨H, hH⟩) hp hu

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- Two parameters of one simple closed curve represent an element or its inverse. -/
theorem loopRepresents_or_inv_of_range_subset {γ δ : ℝ → S} (hγ : Continuous γ)
    (hγp : Periodic γ 1) (hγi : ∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n)
    (hδ : Continuous δ) (hδp : Periodic δ 1) (hδi : ∀ s t, δ s = δ t → ∃ n : ℤ, t = s + n)
    (hr : range δ ⊆ range γ) {u : FundamentalGroup S x₀} (hu : LoopRepresents γ u) :
    LoopRepresents δ u ∨ LoopRepresents δ u⁻¹ := by
  obtain ⟨ε, rfl | rfl, h⟩ := exists_sign_loopHomotopic hγ hγp hγi hδ hδp hδi hr
  · exact .inl (loopRepresents_of_loopHomotopic h.symm (by simpa using hu))
  · exact .inr (loopRepresents_of_loopHomotopic h.symm (by simpa using hu.reverse hγp))

/-- A simple closed curve is isotopic to a smooth one representing the same element or its
inverse. -/
theorem exists_simpleClosedCurve_of_loopRepresents [CompactSpace S] {γ : ℝ → S}
    (hγ : Continuous γ) (hγp : Periodic γ 1) (hγi : ∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n)
    {u : FundamentalGroup S x₀} (hu : LoopRepresents γ u) :
    ∃ a : Canon.SimpleClosedCurve (𝓡 2) S, IsotopicWithCompactSupport (range γ) a.range ∧
      (LoopRepresents a.toFun u ∨ LoopRepresents a.toFun u⁻¹) := by
  obtain ⟨a, F, hF, h0, -, h1⟩ := exists_isotopy_image_eq_smooth isClosed_empty
    (isSimpleClosedCurve_range_of_periodic hγ hγp hγi) (disjoint_empty _)
  refine ⟨a, ⟨F, hF, h0, ⟨univ, isCompact_univ, fun t x hx => (hx (mem_univ x)).elim⟩, h1⟩, ?_⟩
  have hH : LoopHomotopic γ fun t => F 1 (γ t) :=
    ⟨fun p => F (projIcc 0 1 zero_le_one p.1) (γ p.2),
      hF.comp (((continuous_projIcc (h := zero_le_one (α := ℝ))).comp continuous_fst).prodMk
        (hγ.comp continuous_snd)),
      fun t => by simp [h0], fun t => by simp, fun s t => by simp [hγp t]⟩
  refine loopRepresents_or_inv_of_range_subset ((F 1).continuous.comp hγ) (hγp.comp _)
    (fun s t h => hγi s t ((F 1).injective h)) a.contMDiff_toFun.continuous a.periodic
    a.injective_mod ?_ (loopRepresents_of_loopHomotopic hH hu)
  show a.range ⊆ _
  rw [← h1, ← range_comp]

/-- A left-handed twist about a smooth curve bounding a disc of a chart is trivial. -/
theorem IsLeftDehnTwist.eq_one_of_disc [CompactSpace S] {Sg : ClosedOriented S g}
    {a : Canon.SimpleClosedCurve (𝓡 2) S} {φ : HomeoMod Sg.orientation (∅ : Set S)}
    (hφ : IsLeftDehnTwist Sg.orientation a.range φ)
    (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))) (he : closedBall 0 1 ⊆ e.target)
    (ha : a.range = e.symm '' sphere 0 1) : φ = 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨b, hb, hcore, hp⟩ :=
    a.exists_band Sg.orientation.toOther Canon.Skein.Torus.planeOrientation
  obtain ⟨ψ, hψ⟩ :=
    exists_isDehnTwist_of_band Sg.orientation (P := (∅ : Set S)) hb hp (disjoint_empty _)
  rw [show (range fun t : ℝ => b (t, 0)) = a.range from congrArg range (funext hcore)] at hψ
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective ψ
  rw [hφ.eq hψ.isLeftDehnTwist, ← QuotientGroup.mk_inv, toHomeoMod_mk]
  refine Sg.mk_eq_one_of_isPositiveDehnTwist (f := f⁻¹) rfl ?_ e he ha
  rwa [IsPositiveDehnTwist, QuotientGroup.mk_inv, inv_inv]

/-- **One class, one twist.** Left-handed twists about simple closed curves representing, up to
conjugation and inversion, one element of the fundamental group are equal. -/
theorem IsLeftDehnTwist.eq_of_loopRepresents [CompactSpace S] {Sg : ClosedOriented S g}
    {φ ψ : HomeoMod Sg.orientation (∅ : Set S)} {γ δ : ℝ → S}
    (hγ : Continuous γ) (hγp : Periodic γ 1) (hγi : ∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n)
    (hδ : Continuous δ) (hδp : Periodic δ 1) (hδi : ∀ s t, δ s = δ t → ∃ n : ℤ, t = s + n)
    (hφ : IsLeftDehnTwist Sg.orientation (range γ) φ)
    (hψ : IsLeftDehnTwist Sg.orientation (range δ) ψ) {u v : FundamentalGroup S x₀}
    (hu : LoopRepresents γ u) (hv : LoopRepresents δ v) (huv : IsConj u v ∨ IsConj u v⁻¹) :
    φ = ψ := by
  obtain ⟨a, hai, ha⟩ := exists_simpleClosedCurve_of_loopRepresents hγ hγp hγi hu
  obtain ⟨b, hbi, hb⟩ := exists_simpleClosedCurve_of_loopRepresents hδ hδp hδi hv
  have hinv : ∀ {w z : FundamentalGroup S x₀}, IsConj w z → IsConj w⁻¹ z⁻¹ := fun h => by
    obtain ⟨c, rfl⟩ := isConj_iff.1 h
    exact isConj_iff.2 ⟨c, conj_inv.symm⟩
  have hb' : LoopRepresents b.toFun u ∨ LoopRepresents b.toFun u⁻¹ := by
    rcases huv with h | h <;> rcases hb with hb | hb
    · exact .inl (hb.of_isConj h.symm)
    · exact .inr (hb.of_isConj (hinv h).symm)
    · exact .inr (hb.of_isConj (by simpa using (hinv h).symm))
    · exact .inl (hb.of_isConj h.symm)
  obtain ⟨ε, hε, hab⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      LoopHomotopic a.toFun fun s => b.toFun (ε * s) := by
    have hperiodic : ∀ w : FundamentalGroup S x₀, LoopRepresents a.toFun w →
        LoopRepresents b.toFun w ∨ LoopRepresents b.toFun w⁻¹ → ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
          LoopHomotopic a.toFun fun s => b.toFun (ε * s) := fun w hw hw' => by
      rcases hw' with h | h
      · obtain ⟨H, hH, h0, h1⟩ := hw.exists_homotopy h a.periodic b.periodic
        exact ⟨1, .inl rfl, H, H.continuous, h0 0 le_rfl,
          fun t => by simpa using h1 1 le_rfl t, hH⟩
      · have hp : Periodic (fun s => b.toFun (-s)) 1 := fun s => by
          show b.toFun (-(s + 1)) = b.toFun (-s)
          rw [show -(s + 1) = -s - 1 by ring, b.periodic.sub_eq]
        obtain ⟨H, hH, h0, h1⟩ := hw.exists_homotopy
          (by simpa using h.reverse b.periodic) a.periodic hp
        exact ⟨-1, .inr rfl, H, H.continuous, h0 0 le_rfl,
          fun t => by simpa using h1 1 le_rfl t, hH⟩
    rcases ha with ha | ha
    · exact hperiodic _ ha hb'
    · exact hperiodic _ ha (by rwa [inv_inv, or_comm])
  rcases exists_discs_or_exists_diffeomorph_isotopy Sg.orientation a b hε hab with
    ⟨e, e', ⟨he, hr⟩, he', hr'⟩ | ⟨f, G, hG, hG0, hG1, hf⟩
  · rw [(hφ.of_isotopic hai).eq_one_of_disc e he hr,
      (hψ.of_isotopic hbi).eq_one_of_disc e' he' hr']
  · exact (hφ.of_isotopic hai).eq_of_isotopic (hψ.of_isotopic hbi)
      ⟨G, hG, hG0, ⟨univ, isCompact_univ, fun t x hx => (hx (mem_univ x)).elim⟩,
        by rw [hG1]; exact hf⟩

end Surface
