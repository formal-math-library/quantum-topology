/-
Orientations preserved by a map which is injective in the interior.
-/
import Canon.Lemmas.BordismPresentation.Markings.Connected.PieceModel
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PlaneImage

/-!
# Orientations preserved by a map

A continuous map of surfaces which is injective on a connected interior preserves an orientation of
the first surface or the opposite one.

## Main definitions

* `AdditionalLemmas.Lego.PreservesInside`: the map carries one orientation to the other.

## Main results

* `AdditionalLemmas.Lego.preservesInside_or_neg`: one of the two orientations is preserved.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Surface BordismPresentation BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {φ : ℂ → S} {z : ℂ}

/-- A map followed from complex conjugation preserves the opposite orientation. -/
theorem preservesOrientationAt_neg (h : PreservesOrientationAt o φ (conj z)) :
    PreservesOrientationAt (-o) (φ ∘ conj) z := by
  obtain ⟨A, hA, hd⟩ := h
  refine ⟨Complex.conjAe.toLinearEquiv.trans A, ?_, ?_⟩
  · have hm : _root_.Orientation.map (Fin 2) Complex.conjAe.toLinearEquiv Complex.orientation =
        -Complex.orientation :=
      (_root_.Orientation.map_eq_neg_iff_det_neg _ _
        (by rw [Fintype.card_fin, Complex.finrank_real_complex])).2
        (show LinearMap.det Complex.conjAe.toLinearMap < 0 by
          rw [Complex.det_conjAe]; norm_num)
    have e : ∀ x : _root_.Orientation ℝ ℂ (Fin 2),
        _root_.Orientation.map (Fin 2) (Complex.conjAe.toLinearEquiv.trans A) x =
          _root_.Orientation.map (Fin 2) A
            (_root_.Orientation.map (Fin 2) Complex.conjAe.toLinearEquiv x) := fun x => by
      induction x using Module.Ray.ind with
      | _ v hv => rfl
    rw [e, hm, _root_.Orientation.map_neg, _root_.Orientation.reindex_neg]
    exact congrArg Neg.neg hA
  · have hs : ∀ w, Complex.conjCLE.symm w = conj w := fun w =>
      Complex.conjCLE.symm_apply_eq.2 (Complex.conj_conj w).symm
    have h' := hd.conj Complex.conjCLE
    rw [show Complex.conjCLE (conj z) = z from Complex.conj_conj z] at h'
    refine h'.congr (.of_forall fun w => ?_)
    simp only [Function.comp_apply, hs]
    rfl

variable [FiniteDimensional ℝ E]

/-- A map does not preserve two opposite orientations. -/
theorem not_preservesOrientationAt_neg (h : PreservesOrientationAt o φ z) :
    ¬ PreservesOrientationAt (-o) φ z := fun h' => by
  have hn : -(-o) = o := by
    obtain ⟨f, hf⟩ := o
    have key : ∀ g hg, g = f → (⟨g, hg⟩ : Manifold.Orientation I S) = ⟨f, hf⟩ := by
      rintro g hg rfl
      rfl
    exact key _ _ (funext fun x => show -(-f x) = f x from neg_neg (f x))
  refine not_preservesOrientationAt_conj h (hn ▸ preservesOrientationAt_neg ?_)
  rwa [Complex.conj_conj]

/-- An injective continuous map of an open set of the plane preserves an orientation or the
opposite one. -/
theorem preservesOrientationAt_or_neg (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S)
    {U : Set ℂ} (hU : IsOpen U) (hc : ContinuousOn φ U) (hi : InjOn φ U) (hz : z ∈ U) :
    PreservesOrientationAt o φ z ∨ PreservesOrientationAt (-o) φ z := by
  refine (preservesOrientationAt_or_conj hE o hU hc hi hz).imp_right fun h => ?_
  have := preservesOrientationAt_neg h
  rwa [Function.comp_assoc, show (conj : ℂ → ℂ) ∘ conj = id from funext Complex.conj_conj] at this

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold I' ∞ Y]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The map carries the first orientation to the second one off the boundary. -/
def PreservesInside (o' : Manifold.Orientation I' Y) (o : Manifold.Orientation I S) (π : Y → S) :
    Prop :=
  ∀ y ∉ I'.boundary Y, ∃ (f : ℂ → Y) (u : ℂ) (W : Set ℂ), IsOpen W ∧ u ∈ W ∧ ContinuousOn f W ∧
    InjOn f W ∧ f u = y ∧ PreservesOrientationAt o' f u ∧ PreservesOrientationAt o (π ∘ f) u

/-- **The orientation of the source.**  A continuous map of surfaces, injective on the connected
interior, preserves the given orientation of its source there or the opposite one. -/
theorem preservesInside_or_neg (hE : Module.finrank ℝ E = 2) (hE' : Module.finrank ℝ E' = 2)
    (o : Manifold.Orientation I S) (o' : Manifold.Orientation I' Y) {π : Y → S} (hπ : Continuous π)
    (hi : InjOn π (I'.boundary Y)ᶜ) (hc : IsPreconnected (I'.boundary Y)ᶜ) :
    PreservesInside o' o π ∨ PreservesInside (-o') o π := by
  have hbd : IsClosed (I'.boundary Y) :=
    ModelWithCorners.isClosed_boundary (I := I') (M := Y) (n := ∞) (by simp)
  let A : Manifold.Orientation I' Y → Set Y := fun o₁ =>
    {y | ∃ (f : ℂ → Y) (u : ℂ) (W : Set ℂ), IsOpen W ∧ u ∈ W ∧ ContinuousOn f W ∧ InjOn f W ∧
      f u = y ∧ PreservesOrientationAt o₁ f u ∧ PreservesOrientationAt o (π ∘ f) u}
  -- maps of the plane into the interior
  have hmap : ∀ {f : ℂ → Y} {W : Set ℂ}, IsOpen W → ContinuousOn f W → InjOn f W →
      ContinuousOn (π ∘ f) (W ∩ f ⁻¹' (I'.boundary Y)ᶜ) ∧
        InjOn (π ∘ f) (W ∩ f ⁻¹' (I'.boundary Y)ᶜ) ∧ IsOpen (W ∩ f ⁻¹' (I'.boundary Y)ᶜ) :=
    fun hW hf hfi => ⟨hπ.comp_continuousOn (hf.mono inter_subset_left),
      hi.comp (hfi.mono inter_subset_left) fun _ hw => hw.2,
      hf.isOpen_inter_preimage hW hbd.isOpen_compl⟩
  have hopen : ∀ o₁, IsOpen (A o₁ ∩ (I'.boundary Y)ᶜ) := fun o₁ => by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨⟨f, u, W, hW, hu, hf, hfi, rfl, h₁, h₂⟩, hy⟩
    obtain ⟨hc', hi', hW'⟩ := hmap hW hf hfi
    have e₁ := eventually_preservesOrientationAt hE' hW hf hfi hu h₁
    have e₂ := eventually_preservesOrientationAt hE hW' hc' hi' ⟨hu, hy⟩ h₂
    have e₀ : ∀ᶠ w in 𝓝 u, w ∈ W ∩ f ⁻¹' (I'.boundary Y)ᶜ := hW'.mem_nhds ⟨hu, hy⟩
    obtain ⟨T, hT, hTo, huT⟩ := eventually_nhds_iff.1 (e₀.and (e₁.and e₂))
    have hTW : T ⊆ W := fun w hw => (hT w hw).1.1
    refine mem_of_superset ((isOpen_image_planeMap I' hE' hTo (hf.mono hTW)
      (hfi.mono hTW)).mem_nhds ⟨u, huT, rfl⟩) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨f, w, W, hW, hTW hw, hf, hfi, rfl, (hT w hw).2.1, (hT w hw).2.2⟩, (hT w hw).1.2⟩
  have hcov : (I'.boundary Y)ᶜ ⊆ A o' ∩ (I'.boundary Y)ᶜ ∪ A (-o') ∩ (I'.boundary Y)ᶜ := by
    intro y hy
    obtain ⟨e, he⟩ := isPlanarAt_of_isInteriorPoint I' hE'
      ((I'.isInteriorPoint_iff_not_isBoundaryPoint y).2 hy)
    let r : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
    have hW : IsOpen (r ⁻¹' e.target) := e.open_target.preimage r.continuous
    have hu : r.symm (e y) ∈ r ⁻¹' e.target := by
      show r (r.symm (e y)) ∈ e.target
      rw [r.apply_symm_apply]
      exact e.map_source he
    have hf : ContinuousOn (e.symm ∘ r) (r ⁻¹' e.target) :=
      e.continuousOn_symm.comp r.continuous.continuousOn fun _ h => h
    have hfi : InjOn (e.symm ∘ r) (r ⁻¹' e.target) := e.symm.injOn.comp r.injective.injOn
      fun _ h => h
    have hfu : (e.symm ∘ r) (r.symm (e y)) = y := by
      rw [Function.comp_apply, r.apply_symm_apply, e.left_inv he]
    -- one of the map and its conjugate preserves the orientation downstairs
    obtain ⟨f, u, W, hW, hu, hf, hfi, hfu, h⟩ : ∃ (f : ℂ → Y) (u : ℂ) (W : Set ℂ), IsOpen W ∧
        u ∈ W ∧ ContinuousOn f W ∧ InjOn f W ∧ f u = y ∧ PreservesOrientationAt o (π ∘ f) u := by
      obtain ⟨hc', hi', hW'⟩ := hmap hW hf hfi
      rcases preservesOrientationAt_or_conj hE o hW' hc' hi' ⟨hu, by rwa [mem_preimage, hfu]⟩
        with h | h
      · exact ⟨_, _, _, hW, hu, hf, hfi, hfu, h⟩
      · refine ⟨(e.symm ∘ r) ∘ conj, conj (r.symm (e y)), conj ⁻¹' (r ⁻¹' e.target),
          hW.preimage Complex.continuous_conj, ?_, hf.comp Complex.continuous_conj.continuousOn
            fun _ h => h, hfi.comp (star_injective.injOn) fun _ h => h, ?_, h⟩
        · rwa [mem_preimage, Complex.conj_conj]
        · rwa [Function.comp_apply, Complex.conj_conj]
    exact (preservesOrientationAt_or_neg hE' o' hW hf hfi hu).imp
      (fun h' => ⟨⟨f, u, W, hW, hu, hf, hfi, hfu, h', h⟩, hy⟩)
      fun h' => ⟨⟨f, u, W, hW, hu, hf, hfi, hfu, h', h⟩, hy⟩
  have hdisj : Disjoint (A o' ∩ (I'.boundary Y)ᶜ) (A (-o') ∩ (I'.boundary Y)ᶜ) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨f, u, W, hW, hu, hf, hfi, rfl, h₁, h₂⟩, -⟩
      ⟨⟨f', u', W', hW', hu', hf', hfi', e, h₁', h₂'⟩, -⟩
    exact not_preservesOrientationAt_neg ((preservesOrientationAt_comp_iff hE' hW hf hfi hu h₁ h₂
      hW' hf' hfi' hu' e.symm).1 h₂') h₁'
  exact (hc.subset_or_subset (hopen o') (hopen (-o')) hdisj hcov).imp (fun h y hy => (h hy).1)
    fun h y hy => (h hy).1

end AdditionalLemmas.Lego
