/-
Splitting sets of the nearby members of a family of relative heights.
-/
import Canon.Bridge.Proofs.Sutured.Moves.RelativePseudoGradient
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Stability

/-!
# Stability of relative splitting sets

In a smooth family of heights with one germ at the boundary the lower side of a cut of one Morse
member is one of the nearby Morse members: outside a compact set all members and their fields are
the given ones, and inside the cut is kept.

## Main results

* `Sutured.Moves.eventually_isRelSplittingSet`: nearby members keep the splitting sets.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

open Canon EndFlow

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {P : Type u} [TopologicalSpace P]
  [T2Space P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}
  {v₀ : M → EuclideanSpace ℝ (Fin 3)} {g : M → ℝ} {F : ℝ → M → ℝ} {t₀ : ℝ} {U : Set P}

/-- A splitting set of one Morse member of a family with a common germ is one of the nearby Morse
members. -/
theorem eventually_isRelSplittingSet (hB : IsBoundaryPair ι v₀ g)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => F q.1 q.2)) {O : Set M}
    (hO : IsOpen O) (hbO : (𝓡∂ 3).boundary M ⊆ O) (hFO : ∀ t, EqOn (F t) g O)
    (hf : IsRelFunction ι g (F t₀)) (hU : IsRelSplittingSet ι v₀ g (F t₀) U) :
    ∀ᶠ t in 𝓝 t₀, IsRelFunction ι g (F t) → IsRelSplittingSet ι v₀ g (F t) U := by
  obtain ⟨v, h, hv, hs, hend, rfl⟩ := hU
  have hι := hB.isInteriorModel
  obtain ⟨hloc, hsig⟩ := locallyCompact_and_sigmaCompact (P := P) hι
  set X := pullField ι v
  set G : ℝ → P → ℝ := fun t => F t ∘ ι
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry G) :=
    hF.comp (contMDiff_fst.prodMk (hι.contMDiff.comp contMDiff_snd))
  -- outside a compact set nothing moves
  obtain ⟨K, hK, hKp⟩ := mem_cocompact.1
    ((eventually_cocompact_of_boundary hι (hO.mem_nhdsSet.2 hbO)).and
      ((hv.eventually_eq hι).and hB.eventually_increases))
  have hout : ∀ (t : ℝ) (y : P), y ∉ K → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (G t) y (X y) := by
    intro t y hy
    obtain ⟨hyO, hXy, hgy⟩ := hKp hy
    have he : G t =ᶠ[𝓝 y] g ∘ ι := by
      filter_upwards [(hO.preimage hι.contMDiff.continuous).mem_nhds hyO] with z hz
      exact hFO t hz
    rw [show X y = pullField ι v₀ y from hXy, differential, he.mfderiv_eq]
    exact hgy
  have hrate : Continuous fun q : ℝ × P => differential (𝓡 3) 𝓘(ℝ, ℝ) (G q.1) q.2 (X q.2) :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).continuous.comp
      ((contMDiff_tangentMap_family (g := G) hG).continuous.comp
        (continuous_fst.prodMk (hs.pseudoGradient.contMDiff_field.continuous.comp continuous_snd)))
  have hZc : IsClosed {y | h y = 0} := isClosed_eq hs.cut.contMDiff.continuous continuous_const
  have hlevel : ∀ᶠ t in 𝓝 t₀, ∀ y ∈ {y | h y = 0} ∩ K,
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (G t) y (X y) :=
    (hK.inter_left hZc).eventually_forall_of_forall_eventually
      (P := fun t y => 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (G t) y (X y)) fun y hy =>
      (hrate.tendsto (t₀, y)).eventually (eventually_gt_nhds (hs.pseudoGradient.pos y fun hc =>
        hs.cut.ne_zero_of_field_eq_zero (hs.pseudoGradient.eq_zero y hc) hy.1))
  have hsides : ∀ᶠ t in 𝓝 t₀, ∀ p ∈ K, IsCriticalPoint (𝓡 3) (G t) p →
      (h p < 0 ↔ IsLowCritical (G t) p) := by
    refine hK.eventually_forall_of_forall_eventually
      (P := fun t p => IsCriticalPoint (𝓡 3) (G t) p → (h p < 0 ↔ IsLowCritical (G t) p))
      fun x _ => ?_
    by_cases hx : IsCriticalPoint (𝓡 3) (G t₀) x
    · have hsign : ∀ᶠ z : ℝ × P in 𝓝 (t₀, x), (h z.2 < 0 ↔ h x < 0) := by
        refine continuousAt_snd.eventually (p := fun y => h y < 0 ↔ h x < 0) ?_
        have hc := hs.cut.contMDiff.continuous.tendsto x
        rcases (hs.cut.ne_zero_of_field_eq_zero (hs.pseudoGradient.eq_zero x hx)).lt_or_gt
          with hl | hl
        · exact (hc.eventually (eventually_lt_nhds hl)).mono fun y hy => iff_of_true hy hl
        · exact (hc.eventually (eventually_gt_nhds hl)).mono fun y hy =>
            iff_of_false hy.asymm hl.asymm
      filter_upwards [hsign, eventually_isLowCritical_iff hG hf.isMorse hx] with z h1 h2 hc
      rw [h1, hs.neg_iff x hx, h2 hc]
    · exact (eventually_not_isCriticalPoint hG BoundarylessManifold.isInteriorPoint hx).mono
        fun z hz hc => absurd hc hz
  filter_upwards [hlevel, hsides] with t hpos hside hfm
  have hcrit : ∀ p, IsCriticalPoint (𝓡 3) (G t) p → p ∈ K ∧ h p ≠ 0 := by
    intro p hp
    have h0 : differential (𝓡 3) 𝓘(ℝ, ℝ) (G t) p (X p) = 0 := DFunLike.congr_fun hp.2 (X p)
    have hpK : p ∈ K := by_contra fun hn => (hout t p hn).ne' h0
    exact ⟨hpK, fun hh => (hpos p ⟨hh, hpK⟩).ne' h0⟩
  have hcont : Continuous fun y => differential (𝓡 3) 𝓘(ℝ, ℝ) (G t) y (X y) :=
    hrate.comp (continuous_const.prodMk continuous_id)
  obtain ⟨K₁, hK₁, hKK₁⟩ := exists_compact_superset hK
  set L : Set P := {y | h y = 0} ∪ (interior K₁)ᶜ
  have hLc : IsClosed L := hZc.union isOpen_interior.isClosed_compl
  obtain ⟨i, e, he, hdis, hdisL⟩ := hfm.exists_normalCharts hB hLc fun p hp hpL =>
    hpL.elim (hcrit p hp).2 fun hn => hn (hKK₁ (hcrit p hp).1)
  have : Finite {p // IsCriticalPoint (𝓡 3) (G t) p} := (hfm.finite_critical hB).to_subtype
  obtain ⟨Z, hZ, hZX, -⟩ := exists_linearField_of_finite hfm.isMorse.1 (fun q => (he q).2.1)
    (fun q => q.2) (fun p hp => ⟨⟨p, hp⟩, rfl⟩) hdis (K := fun q => {q.1})
    (fun q => isClosed_singleton) (fun q => singleton_subset_iff.2 (he q).2.1.mem_source)
    (fun q => rfl) hdisL X fun x₀ hx₀ => by
      by_cases hL : x₀ ∈ L
      · have hp₀ : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (G t) x₀ (X x₀) := by
          by_cases hxK : x₀ ∈ K
          · exact hpos x₀ ⟨hL.resolve_right fun hn => hn (hKK₁ hxK), hxK⟩
          · exact hout t x₀ hxK
        exact ⟨{y | 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (G t) y (X y)},
          (isOpen_lt continuous_const hcont).mem_nhds hp₀, fun y => X y,
          hs.pseudoGradient.contMDiff_field.contMDiffOn, fun y hy => ⟨fun _ => hy, fun _ => rfl⟩⟩
      · obtain ⟨W, hW, V, hV, hVp⟩ := exists_local_field_pos hfm.isMorse.1 hx₀
        exact ⟨_, inter_mem hW (hLc.isOpen_compl.mem_nhds hL), V, hV.mono inter_subset_left,
          fun y hy => ⟨fun _ => hVp y hy.1, fun hyL => absurd hyL hy.2⟩⟩
  obtain ⟨v', hv', hpull⟩ := exists_isRelField_of_pullField hB hZ <| by
    filter_upwards [mem_cocompact.2 ⟨K₁, hK₁, Subset.rfl⟩, hv.eventually_eq hι] with y hy hy'
    rw [hZX (Or.inr fun hin => hy (interior_subset hin))]
    exact hy'
  refine ⟨v', h, hv', hpull.symm ▸ ⟨hZ, ⟨hs.cut.contMDiff, fun x hx => ?_⟩,
    fun p hp => hside p (hcrit p hp).1 hp⟩, hend, rfl⟩
  exact (hs.cut.pos x hx).trans_eq (by rw [hZX (Or.inl hx)])

end Sutured.Moves
