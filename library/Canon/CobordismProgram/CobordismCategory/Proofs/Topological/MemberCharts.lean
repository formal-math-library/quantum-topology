import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.NormalMap
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.DomainChart
import Canon.Lemmas.Manifold.SubmersiveLevelSet
import Canon.Lemmas.Manifold.SubmersiveLevelSet.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Charts of the members of a family

A member of a family given by equations is a manifold, and so is the part of a member on which a
function that is regular at its zeros is non-negative, with the zeros as boundary.

## Main results

* `FurtherTheorems.TopologicalCobordism.IsCutOut.exists_domainChart`
* `FurtherTheorems.TopologicalCobordism.IsCutOut.exists_domainChart_sublevel`
-/

open Set Filter Function Module Manifold Canon Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheorems.TopologicalCobordism

variable {V B F H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ B H} {K O : Set V} {x : V}

/-- Coordinates near a point in which `K` is the part with vanishing second coordinate and first
coordinate in the range of the model restrict to a chart of `K`. -/
theorem exists_domainChart_of_coordinates (hO : IsOpen O) (hx : x ∈ O) {f : V → B × F}
    (hf : ContDiffOn ℝ ∞ f O) {A : V ≃L[ℝ] B × F} (hA : HasFDerivAt f (A : V →L[ℝ] B × F) x)
    (hK : ∀ y ∈ O, y ∈ K ↔ (f y).2 = 0 ∧ (f y).1 ∈ range I) :
    ∃ c : DomainChart I K, x ∈ c.source ∧ c.coord x = (f x).1 := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨Γ, hxΓ, hΓO, hΓf, hΓ, hΓs⟩ := exists_openPartialHomeomorph_contDiffOn hO hx hf hA
  refine ⟨⟨Γ.source, {z | (z, (0 : F)) ∈ Γ.target}, fun y ↦ (Γ y).1, fun z ↦ Γ.symm (z, 0),
    Γ.open_source, Γ.open_target.preimage (continuous_id.prodMk continuous_const),
    contDiff_fst.comp_contDiffOn hΓ,
    hΓs.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hz ↦ hz, fun y hy ↦ ?_,
    fun z hz ↦ ?_, fun y hy ↦ ?_, fun z hz ↦ ?_⟩, hxΓ, congrArg Prod.fst (hΓf x)⟩
  · obtain ⟨h₁, h₂⟩ := (hK y (hΓO hy.2)).1 hy.1
    rw [← hΓf] at h₁ h₂
    refine ⟨?_, h₂⟩
    show ((Γ y).1, (0 : F)) ∈ Γ.target
    rw [← h₁]
    exact Γ.map_source hy.2
  · refine ⟨(hK _ (hΓO (Γ.map_target hz.1))).2 ?_, Γ.map_target hz.1⟩
    rw [← hΓf, Γ.right_inv hz.1]
    exact ⟨rfl, hz.2⟩
  · obtain ⟨h₁, -⟩ := (hK y (hΓO hy.2)).1 hy.1
    rw [← hΓf] at h₁
    rw [← h₁, Prod.mk.eta, Γ.left_inv hy.2]
  · rw [Γ.right_inv hz.1]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [TopologicalSpace P] {k m : ℕ} {S : Set (E × P)} {e : E} {s : P}

/-- **The charts of a member.** -/
theorem IsCutOut.exists_domainChart (hS : IsCutOut k S) (hE : finrank ℝ E = m + k)
    (he : (e, s) ∈ S) : ∃ c : DomainChart (𝓡 m) {e | (e, s) ∈ S}, e ∈ c.source := by
  obtain ⟨f, O, hO, heO, hf, hsurj, hfS⟩ := hS _ he
  obtain ⟨π, T, hT⟩ := exists_continuousLinearEquiv_prod_of_surjective (n := m)
    (F := EuclideanSpace ℝ (Fin k)) (by rw [hE, finrank_euclideanSpace_fin]) (hsurj _ heO)
  have hO' : IsOpen {y | (y, s) ∈ O} := hO.preimage (Continuous.prodMk_left s)
  have hfd : HasFDerivAt (fun y ↦ f (y, s)) (fibreDeriv f (e, s)) e :=
    ((hf.1 _ heO).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨c, hc, -⟩ := exists_domainChart_of_coordinates (I := 𝓡 m) hO' heO
    (f := fun y ↦ (π y, f (y, s)))
    (π.contDiff.contDiffOn.prodMk fun y hy ↦ (hf.1 (y, s) hy).contDiffWithinAt)
    (hT ▸ π.hasFDerivAt.prodMk hfd) fun y hy ↦
      ⟨fun h ↦ ⟨(hfS _ hy).1 h, by simp⟩, fun h ↦ (hfS _ hy).2 h.1⟩
  exact ⟨c, hc⟩

/-- **The charts of a part of a member**, where a function regular at its zeros is non-negative. A
point has positive first coordinate exactly if the function is positive there. -/
theorem IsCutOut.exists_domainChart_sublevel (hS : IsCutOut k S) (hE : finrank ℝ E = m + 1 + k)
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (he : (e, s) ∈ S) (hge : 0 ≤ g e)
    (hreg : g e = 0 → ∃ w ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, s) ∈ S} e),
      fderiv ℝ g e w ≠ 0) :
    ∃ c : DomainChart (𝓡∂ (m + 1)) ({e | (e, s) ∈ S} ∩ {e | 0 ≤ g e}), e ∈ c.source ∧
      (0 < c.coord e 0 ↔ 0 < g e) := by
  obtain ⟨f, O, hO, heO, hf, hsurj, hfS⟩ := hS _ he
  have hO' : IsOpen {y | (y, s) ∈ O} := hO.preimage (Continuous.prodMk_left s)
  have hfd : HasFDerivAt (fun y ↦ f (y, s)) (fibreDeriv f (e, s)) e :=
    ((hf.1 _ heO).differentiableAt (by simp)).hasFDerivAt
  have hfO : ContDiffOn ℝ ∞ (fun y ↦ f (y, s)) {y | (y, s) ∈ O} := fun y hy ↦
    (hf.1 (y, s) hy).contDiffWithinAt
  have hgd : HasFDerivAt g (fderiv ℝ g e) e := ((hg.differentiable (by simp)) e).hasFDerivAt
  have hr : ∀ z : EuclideanSpace ℝ (Fin (m + 1)), z ∈ range (𝓡∂ (m + 1)) ↔ 0 ≤ z 0 := fun z ↦ by
    rw [range_modelWithCornersEuclideanHalfSpace]
    rfl
  rcases hge.lt_or_eq with h | h
  · obtain ⟨π, T, hT⟩ := exists_continuousLinearEquiv_prod_of_surjective (n := m + 1)
      (F := EuclideanSpace ℝ (Fin k)) (by rw [hE, finrank_euclideanSpace_fin]) (hsurj _ heO)
    let b : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1 - π e
    have hb : (π e + b) 0 = 1 := by simp [b]
    have hW : IsOpen {y | 0 < g y ∧ 0 < (π y + b) 0} :=
      (isOpen_lt continuous_const hg.continuous).inter (isOpen_lt continuous_const
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.comp
          (π.continuous.add continuous_const)))
    obtain ⟨c, hc, hce⟩ := exists_domainChart_of_coordinates (I := 𝓡∂ (m + 1)) (x := e)
      (K := {e | (e, s) ∈ S} ∩ {e | 0 ≤ g e}) (hO'.inter hW) ⟨heO, h, hb ▸ one_pos⟩
      (f := fun y ↦ (π y + b, f (y, s)))
      ((π.contDiff.add contDiff_const).contDiffOn.prodMk (hfO.mono inter_subset_left))
      (hT ▸ (π.hasFDerivAt.add_const b).prodMk hfd) fun y hy ↦ by
        refine ⟨fun h ↦ ⟨(hfS _ hy.1).1 h.1, (hr _).2 hy.2.2.le⟩, fun h ↦
          ⟨(hfS _ hy.1).2 h.1, hy.2.1.le⟩⟩
    exact ⟨c, hc, by rw [hce]; exact iff_of_true (hb ▸ one_pos) h⟩
  · obtain ⟨w, hw, hgw⟩ := hreg h.symm
    rw [span_tangentConeAt_slice hO hf hsurj hfS heO he] at hw
    have hs₂ : Surjective ((fibreDeriv f (e, s)).prod (fderiv ℝ g e)) := fun z ↦ by
      obtain ⟨u, hu⟩ := hsurj _ heO z.1
      refine ⟨u + ((z.2 - fderiv ℝ g e u) / fderiv ℝ g e w) • w, Prod.ext ?_ ?_⟩
      · simp [hu, show fibreDeriv f (e, s) w = 0 from hw]
      · simp [hgw]
    obtain ⟨π, T, hT⟩ := exists_continuousLinearEquiv_prod_of_surjective (n := m)
      (F := EuclideanSpace ℝ (Fin k) × ℝ) (by
        rw [hE, finrank_prod, finrank_euclideanSpace_fin, finrank_self]
        ring) hs₂
    let C : (ℝ × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (EuclideanSpace.equiv (Fin m) ℝ)).trans
        ((Fin.consEquivL ℝ fun _ : Fin (m + 1) ↦ ℝ).trans
          (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm)
    let R : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ]
        EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin k) :=
      (ContinuousLinearEquiv.prodComm ℝ _ _).trans ((ContinuousLinearEquiv.prodAssoc ℝ _ _ _).trans
        ((ContinuousLinearEquiv.prodComm ℝ _ _).trans (C.prodCongr (.refl ℝ _))))
    obtain ⟨c, hc, hce⟩ := exists_domainChart_of_coordinates (I := 𝓡∂ (m + 1)) (x := e)
      (K := {e | (e, s) ∈ S} ∩ {e | 0 ≤ g e}) (A := T.trans R) hO' heO
      (f := fun y ↦ R (π y, f (y, s), g y))
      (R.contDiff.comp_contDiffOn (π.contDiff.contDiffOn.prodMk (hfO.prodMk hg.contDiffOn)))
      (by
        have h₁ := R.hasFDerivAt.comp e (π.hasFDerivAt.prodMk (hfd.prodMk hgd))
        rw [← hT] at h₁
        exact h₁) fun y hy ↦ ⟨fun h ↦ ⟨(hfS _ hy).1 h.1, (hr _).2 h.2⟩, fun h ↦
          ⟨(hfS _ hy).2 h.1, (hr _).1 h.2⟩⟩
    exact ⟨c, hc, by rw [hce]; exact Iff.rfl⟩

end FurtherTheorems.TopologicalCobordism
