import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.Setting

/-!
# Persistence of the critical points under small changes

A setting restricts to any smaller domain and set of parameters which lose no critical point.  Off
its support a change moves no critical point, and a small one creates no critical point in a given
compact set free of them.

## Main results

* `CobordismGeneral.FramedFunctions.Euclidean.IsSetting.restrict`.
* `CobordismGeneral.FramedFunctions.Euclidean.IsSetting.exists_disjoint_criticalOn`.
* `CobordismGeneral.FramedFunctions.Euclidean.IsSmallChange.mem_criticalOn_iff`.
-/

open Set Filter Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions.Euclidean

variable {n l : ℕ} {f : Point n l → ℝ} {ω : Label n l} {U U' : Set (Point n l)}
  {O O' : Set (stdSimplex ℝ (Fin (l + 1)))} {h : Point n l → ℝ} {dω : Label n l} {ε : ℝ}

namespace IsSetting

/-- A smaller domain and fewer parameters, as long as no critical point over them is lost. -/
theorem restrict (hs : IsSetting f ω U O) (hU' : IsOpen U') (hO' : IsOpen O') (hUU : U' ⊆ U)
    (hOO : O' ⊆ O) (hcrit : criticalOn f U ∩ Prod.snd ⁻¹' O' ⊆ U') : IsSetting f ω U' O' where
  isOpen := hU'
  isOpen_params := hO'
  interior_params s hs' := hs.interior_params s (hOO hs')
  smooth := hs.smooth.mono hUU
  continuous_label := hs.continuous_label.mono hUU
  proper K hKO hK := by
    have heq : criticalOn f U' ∩ Prod.snd ⁻¹' K = criticalOn f U ∩ Prod.snd ⁻¹' K := by
      ext q
      exact ⟨fun hq ↦ ⟨⟨hUU hq.1.1, hq.1.2⟩, hq.2⟩,
        fun hq ↦ ⟨⟨hcrit ⟨hq.1, hKO hq.2⟩, hq.1.2⟩, hq.2⟩⟩
    rw [heq]
    exact hs.proper K (hKO.trans hOO) hK

/-- **No new critical points far from the old ones.** A small change creates no critical point in
a compact set free of them. -/
theorem exists_disjoint_criticalOn (hs : IsSetting f ω U O) {C : Set (Point n l)}
    (hC : IsCompact C) (hCU : C ⊆ U) (hd : Disjoint (criticalOn f U) C) :
    ∃ ε > 0, ∀ (U' : Set (Point n l)) (O' : Set (stdSimplex ℝ (Fin (l + 1))))
      (h : Point n l → ℝ) (dω : Label n l), IsSmallChange U' O' h dω ε →
        Disjoint (criticalOn (f + h) U) C := by
  obtain ⟨m, hm, hmC⟩ :=
    hC.exists_forall_le' (((hs.smooth.fibreDeriv hs.isOpen).continuousOn.mono hCU).norm)
      fun q hq ↦ norm_pos_iff.2 fun h0 ↦ disjoint_left.1 hd ⟨hCU hq, h0⟩ hq
  refine ⟨m / 2, half_pos hm, fun U' O' h dω hc ↦ disjoint_left.2 fun q hq hqC ↦ ?_⟩
  have he : fibreDeriv (f + h) q = fibreDeriv f q + fibreDeriv h q :=
    ((hs.smooth.hasFDerivAt (hCU hqC)).add (hc.smooth.hasFDerivAt (mem_univ q))).fderiv
  have h0 : fibreDeriv f q = -fibreDeriv h q := eq_neg_of_add_eq_zero_left (he.symm.trans hq.2)
  have := hmC q hqC
  rw [h0, norm_neg] at this
  linarith [(hc.small q).2]

end IsSetting

namespace IsSmallChange

/-- A change vanishes near the points off its support. -/
theorem exists_support_nhds (hc : IsSmallChange U O h dω ε) :
    ∃ Z, IsCompact Z ∧ Z ⊆ U ∩ Prod.snd ⁻¹' O ∧ ∀ q ∉ Z, h =ᶠ[𝓝 q] 0 ∧ dω q = 0 := by
  obtain ⟨Z, hZ, hZU, h0⟩ := hc.exists_support
  exact ⟨Z, hZ, hZU, fun q hq ↦
    ⟨(hZ.isClosed.isOpen_compl.eventually_mem hq).mono fun p hp ↦ (h0 p hp).1, (h0 q hq).2⟩⟩

/-- A critical point near which the family is unchanged is an old one. -/
theorem mem_criticalOn_iff {q : Point n l} (hq : h =ᶠ[𝓝 q] 0) :
    q ∈ criticalOn (f + h) U ↔ q ∈ criticalOn f U := by
  simp [criticalOn, (fibreDeriv_add_of_eventuallyEq hq).eq_of_nhds]

end IsSmallChange

end CobordismGeneral.FramedFunctions.Euclidean
