/-
A path between two almost complex structures of a four-manifold on the same side.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.TwoStructures

/-!
# A path between two almost complex structures

Let `J` and `K` be almost complex structures that induce the orientation, with a negative sum of the
diagonal entries of `K J` at every point.  Then `G = (1 + t) K + (1 - t) J` is invertible for `t` in
`[0, 1]`, and `G K G⁻¹` is a path from `J` to `K`.

## Main results

* `FloerAnalysis.IsAlmostComplexFamilyOn.exists_path`: the path.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Module

noncomputable section

namespace FloerAnalysis

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {U : Set X}
  {J K : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}

section Sections

variable {Z : Type*} [TopologicalSpace Z] {b : Z → X} {s : Set Z} {z₀ : Z}
  {u u' : ∀ z, TangentSpace (𝓡∂ 4) (b z)}

/-- Combinations of continuous fields are continuous. -/
theorem continuousWithinAt_smul_add_smul {r r' : Z → ℝ} (hr : ContinuousWithinAt r s z₀)
    (hr' : ContinuousWithinAt r' s z₀)
    (hu : ContinuousWithinAt (fun z => (⟨b z, u z⟩ : TangentBundle (𝓡∂ 4) X)) s z₀)
    (hu' : ContinuousWithinAt (fun z => (⟨b z, u' z⟩ : TangentBundle (𝓡∂ 4) X)) s z₀) :
    ContinuousWithinAt
      (fun z => (⟨b z, r z • u z + r' z • u' z⟩ : TangentBundle (𝓡∂ 4) X)) s z₀ := by
  rw [FiberBundle.continuousWithinAt_totalSpace] at hu hu' ⊢
  refine ⟨hu.1, ((hr.smul hu.2).add (hr'.smul hu'.2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => ?_) ?_⟩
  · exact ((tangentCoordChange (𝓡∂ 4) (b z) (b z₀) (b z)).map_add _ _).trans
      (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))
  · exact ((tangentCoordChange (𝓡∂ 4) (b z₀) (b z₀) (b z₀)).map_add _ _).trans
      (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))

/-- The inverse of a continuous family of isomorphisms of tangent spaces is continuous. -/
theorem continuousWithinAt_inverse_apply
    {G : ∀ z, TangentSpace (𝓡∂ 4) (b z) →L[ℝ] TangentSpace (𝓡∂ 4) (b z)}
    (hG : ∀ f : ∀ z, TangentSpace (𝓡∂ 4) (b z),
      ContinuousWithinAt (fun z => (⟨b z, f z⟩ : TangentBundle (𝓡∂ 4) X)) s z₀ →
      ContinuousWithinAt (fun z => (⟨b z, G z (f z)⟩ : TangentBundle (𝓡∂ 4) X)) s z₀)
    (hi : ∀ z ∈ s, (G z).IsInvertible) (h₀ : z₀ ∈ s)
    (hu : ContinuousWithinAt (fun z => (⟨b z, u z⟩ : TangentBundle (𝓡∂ 4) X)) s z₀) :
    ContinuousWithinAt (fun z => (⟨b z, (G z).inverse (u z)⟩ : TangentBundle (𝓡∂ 4) X)) s z₀ := by
  let C : Z → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := fun z =>
    tangentCoordChange (𝓡∂ 4) (b z) (b z₀) (b z)
  let D : Z → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := fun z =>
    tangentCoordChange (𝓡∂ 4) (b z₀) (b z) (b z)
  let M : Z → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := G
  let L : Z → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := fun z =>
    (C z).comp ((M z).comp (D z))
  rw [FiberBundle.continuousWithinAt_totalSpace] at hu ⊢
  have hs : ∀ᶠ z in 𝓝[s] z₀, b z ∈ (extChartAt (𝓡∂ 4) (b z₀)).source :=
    hu.1.eventually (extChartAt_source_mem_nhds _)
  have hCD : ∀ z, b z ∈ (extChartAt (𝓡∂ 4) (b z₀)).source → ∀ v, C z (D z v) = v := fun z hz v =>
    (tangentCoordChange_comp ⟨⟨hz, mem_extChartAt_source _⟩, hz⟩).trans (tangentCoordChange_self hz)
  have hDC : ∀ z, b z ∈ (extChartAt (𝓡∂ 4) (b z₀)).source → ∀ v, D z (C z v) = v := fun z hz v =>
    (tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hz⟩, mem_extChartAt_source _⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source _))
  have hL : ContinuousWithinAt L s z₀ := continuousWithinAt_clm_apply.2 fun v =>
    ((FiberBundle.continuousWithinAt_totalSpace _ _).1 (hG (fun z => D z v)
      ((FiberBundle.continuousWithinAt_totalSpace _ _).2 ⟨hu.1,
        continuousWithinAt_const.congr_of_eventuallyEq (hs.mono fun z hz => hCD z hz v)
          (hCD z₀ (mem_extChartAt_source _) v)⟩))).2
  have hkey : ∀ z ∈ s, b z ∈ (extChartAt (𝓡∂ 4) (b z₀)).source → (L z).IsInvertible ∧
      C z ((M z).inverse (u z)) = (L z).inverse (C z (u z)) := fun z hz hz' => by
    have hM : (M z).IsInvertible := hi z hz
    let c := ContinuousLinearEquiv.equivOfInverse (C z) (D z) (hDC z hz') (hCD z hz')
    have h1 : (L z).IsInvertible := (ContinuousLinearMap.isInvertible_equiv (f := c)).comp
      (hM.comp (ContinuousLinearMap.isInvertible_equiv (f := c.symm)))
    exact ⟨h1, (h1.inverse_apply_eq.2 (congrArg (C z) ((congrArg (M z) (hDC z hz' _)).trans
      (hM.self_apply_inverse _)).symm)).symm⟩
  obtain ⟨e, he⟩ := (hkey z₀ h₀ (mem_extChartAt_source _)).1
  have hinv : ContinuousWithinAt (fun z => (L z).inverse) s z₀ :=
    ContinuousAt.comp_continuousWithinAt (g := ContinuousLinearMap.inverse)
      (he ▸ (contDiffAt_map_inverse (n := 0) e).continuousAt) hL
  refine ⟨hu.1, (hinv.clm_apply hu.2).congr_of_eventuallyEq ?_
    (hkey z₀ h₀ (mem_extChartAt_source _)).2⟩
  filter_upwards [self_mem_nhdsWithin, hs] with z hz hz' using (hkey z hz hz').2

end Sections

/-- **A path between two almost complex structures** on the same side. -/
theorem IsAlmostComplexFamilyOn.exists_path (hJ : IsAlmostComplexFamilyOn oX U fun _ => J)
    (hK : IsAlmostComplexFamilyOn oX U fun _ => K)
    (h : ∀ x ∈ U, LinearMap.trace ℝ (TangentSpace (𝓡∂ 4) x) ↑((K x).comp (J x)) < 0) :
    ∃ H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x,
      IsAlmostComplexFamilyOn oX U H ∧ ∀ x ∈ U, H 0 x = J x ∧ H 1 x = K x := by
  let G : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x := fun t x =>
    (1 + t) • K x + (1 - t) • J x
  have hJ2 : ∀ x ∈ U, ∀ v, J x (J x v) = -v := fun x hx =>
    (hJ.2 0 ⟨le_rfl, zero_le_one⟩ x hx).1
  have hK2 : ∀ x ∈ U, ∀ v, K x (K x v) = -v := fun x hx =>
    (hK.2 0 ⟨le_rfl, zero_le_one⟩ x hx).1
  have hG0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, ∀ v, G t x v = 0 → v = 0 := fun t ht x hx v hv => by
    by_contra hv0
    have hv' : (1 + t) • K x v + (1 - t) • J x v = 0 := hv
    rcases ht.2.eq_or_lt with rfl | ht1
    · refine hv0 (neg_eq_zero.1 ((hK2 x hx v).symm.trans ?_))
      have h2 : K x v = 0 := by simpa [one_add_one_eq_two] using hv'
      rw [h2, map_zero]
    · have h1 : J x v = (0 : ℝ) • v + (-((1 + t) / (1 - t))) • K x v := by
        have h3 : 1 - t ≠ 0 := (sub_pos.2 ht1).ne'
        linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (1 - t)⁻¹ • hv'
      have h2 := mul_trace_comp_neg (hJ2 x hx) (hK2 x hx) (hJ.2 0 ⟨le_rfl, zero_le_one⟩ x hx).2
        (hK.2 0 ⟨le_rfl, zero_le_one⟩ x hx).2 hv0 h1
      refine h2.not_gt (mul_pos_of_neg_of_neg (neg_neg_of_pos ?_) (h x hx))
      exact div_pos (by linarith [ht.1]) (sub_pos.2 ht1)
  have hGi : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, (G t x).IsInvertible := fun t ht x hx => by
    have : T2Space (TangentSpace (𝓡∂ 4) x) := inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin 4)))
    have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 4) x) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
    exact ⟨(LinearEquiv.ofInjectiveEndo (G t x).toLinearMap
      ((injective_iff_map_eq_zero _).2 (hG0 t ht x hx))).toContinuousLinearEquiv, rfl⟩
  let H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x := fun t x =>
    (G t x).comp ((K x).comp (G t x).inverse)
  have hHG : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, ∀ v, H t x (G t x v) = G t x (K x v) :=
    fun t ht x hx v => congrArg (fun w => G t x (K x w)) ((hGi t ht x hx).inverse_apply_self v)
  have hH2 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, ∀ v, H t x (H t x v) = -v := fun t ht x hx v => by
    rw [← (hGi t ht x hx).self_apply_inverse v, hHG t ht x hx, hHG t ht x hx, hK2 x hx, map_neg]
  have hH01 : ∀ x ∈ U, H 0 x = J x ∧ H 1 x = K x := fun x hx => by
    refine ⟨ContinuousLinearMap.ext fun v => ?_, ContinuousLinearMap.ext fun v => ?_⟩
    · rw [← (hGi 0 ⟨le_rfl, zero_le_one⟩ x hx).self_apply_inverse v,
        hHG 0 ⟨le_rfl, zero_le_one⟩ x hx]
      simp [G, hK2 x hx, hJ2 x hx, add_comm]
    · rw [← (hGi 1 ⟨zero_le_one, le_rfl⟩ x hx).self_apply_inverse v,
        hHG 1 ⟨zero_le_one, le_rfl⟩ x hx]
      simp [G]
  have hc : ∀ {L : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x},
      (IsAlmostComplexFamilyOn oX U fun _ => L) → ∀ (f : ∀ z : ℝ × TangentBundle (𝓡∂ 4) X,
        TangentSpace (𝓡∂ 4) z.2.1) (p : ℝ × TangentBundle (𝓡∂ 4) X),
      p ∈ Icc (0 : ℝ) 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' U) →
      ContinuousWithinAt (fun z => (⟨z.2.1, f z⟩ : TangentBundle (𝓡∂ 4) X))
        (Icc 0 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' U)) p →
      ContinuousWithinAt (fun z => (⟨z.2.1, L z.2.1 (f z)⟩ : TangentBundle (𝓡∂ 4) X))
        (Icc 0 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' U)) p := fun {L} hL f p hp hf =>
    (hL.1 (p.1, ⟨p.2.1, f p⟩) hp).comp (f := fun z : ℝ × TangentBundle (𝓡∂ 4) X =>
      (z.1, (⟨z.2.1, f z⟩ : TangentBundle (𝓡∂ 4) X)))
      (continuous_fst.continuousWithinAt.prodMk hf) fun z hz => hz
  have hHc : ContinuousOn (fun p : ℝ × TangentBundle (𝓡∂ 4) X =>
      (⟨p.2.1, H p.1 p.2.1 p.2.2⟩ : TangentBundle (𝓡∂ 4) X))
      (Icc 0 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' U)) := fun p hp => by
    have hG : ∀ f : ∀ z : ℝ × TangentBundle (𝓡∂ 4) X, TangentSpace (𝓡∂ 4) z.2.1,
        ContinuousWithinAt (fun z => (⟨z.2.1, f z⟩ : TangentBundle (𝓡∂ 4) X))
          (Icc 0 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' U)) p →
        ContinuousWithinAt (fun z => (⟨z.2.1, G z.1 z.2.1 (f z)⟩ : TangentBundle (𝓡∂ 4) X))
          (Icc 0 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' U)) p := fun f hf =>
      continuousWithinAt_smul_add_smul (b := fun z : ℝ × TangentBundle (𝓡∂ 4) X => z.2.1)
        (by fun_prop) (by fun_prop) (hc hK f p hp hf) (hc hJ f p hp hf)
    exact hG _ (hc hK _ p hp (continuousWithinAt_inverse_apply
      (b := fun z : ℝ × TangentBundle (𝓡∂ 4) X => z.2.1) hG (fun z hz => hGi z.1 hz.1 z.2.1 hz.2) hp
      continuous_snd.continuousWithinAt))
  refine ⟨H, ⟨hHc, fun t ht x hx => ⟨hH2 t ht x hx, ?_⟩⟩, hH01⟩
  refine inducesOrientationAt_of_preconnected (Z := Icc (0 : ℝ) 1) (b := fun _ => x)
    (J := fun t => H t x) continuous_const (fun t => hH2 t t.2 x hx) (fun f t₀ hf => ?_)
    (z₀ := ⟨0, le_rfl, zero_le_one⟩) ?_ ⟨t, ht⟩
  · exact (continuousWithinAt_univ _ _).1 ((hHc (t₀, ⟨x, f t₀⟩) ⟨t₀.2, hx⟩).comp
      (f := fun z : Icc (0 : ℝ) 1 => ((z : ℝ), (⟨x, f z⟩ : TangentBundle (𝓡∂ 4) X)))
      (continuous_subtype_val.continuousAt.prodMk hf).continuousWithinAt fun z _ => ⟨z.2, hx⟩)
  · show InducesOrientationAt oX x (H 0 x)
    rw [(hH01 x hx).1]
    exact (hJ.2 0 ⟨le_rfl, zero_le_one⟩ x hx).2

end FloerAnalysis
