/-
Holomorphic curves in flow boxes of the Reeb field.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.OrderMap
import Canon.Lemmas.EmbeddedContact.Adjunction.BaseOrder
import Canon.Lemmas.EmbeddedContact.Adjunction.Basic
import Canon.Lemmas.EmbeddedContact.Adjunction.ReebFlowBox
import Canon.Lemmas.EmbeddedContact.Local.Branches
import Canon.Lemmas.EmbeddedContact.Translation
import Canon.Lemmas.Manifold3.ReebFlow

/-!
# Holomorphic curves in flow boxes

Near each of its points a holomorphic curve in the symplectisation of a closed contact manifold is
given by two functions `W` and `Q` in a flow box.  The translates of the curve add constants to `W`,
and the contact part of the derivative is that of `Q`, up to linear maps that keep the orientation.

## Main results

* `EmbeddedContact.hasContactOrder_iff`: the order of the contact part of the derivative.
* `EmbeddedContact.Parametrisation.IsCurve.exists_isFlowBoxCurve`: the two functions.
-/

open Complex Filter Manifold3 Set Topology
open BorderedFloer.Strips.Adjunction (HasOrder)
open EmbeddedContact.Ends (modelDeriv)
open FarFloer.Taubes (structureInChart reebVector curveDeriv)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- The two-form vanishes on the multiples of the Reeb vector alone. -/
theorem IsComplexPlane.eq_smul_of_form_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] ℝ} {η : E [⋀^Fin 2]→L[ℝ] ℝ} {J : E →L[ℝ] E} {R : E} (h : IsComplexPlane A η J R)
    {v : E} (hv : ∀ w, η ![v, w] = 0) : v = A v • R := by
  by_contra hne
  have h1 := h.form_pos (v - A v • R) (by simp [h.apply_reeb]) (sub_ne_zero.2 hne)
  rw [sub_eq_add_neg, ← neg_smul, h.form_add_smul, hv] at h1
  exact h1.false

/-- The Reeb vector has no component in the plane. -/
theorem IsComplexPlane.planeCoord_reeb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] ℝ} {η : E [⋀^Fin 2]→L[ℝ] ℝ} {J : E →L[ℝ] E} {R : E} (h : IsComplexPlane A η J R)
    (w : E) : planeCoord η J w R = 0 := by
  rw [planeCoord_apply, form_swap η R w, h.form_reeb, h.form_reeb, neg_zero, zero_div]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x}
  {u : Parametrisation M} {z : u.Domain} {Ψ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {l : ℂ → ℂ →L[ℝ] ℝ} {W Q : ℂ → ℂ}

/-- The contact plane at a point, with the Reeb vector. -/
theorem exists_isComplexPlane_reebVector (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (x : M) : ∃ A, (∀ v, α x (fun _ => v) = A v) ∧
      IsComplexPlane (E := EuclideanSpace ℝ (Fin 3)) A (Manifold.extDeriv (𝓡 3) α x) (J x)
        (reebVector α x) := by
  obtain ⟨A, R, hA, h⟩ := exists_isComplexPlane hα hJ x
  have hR := isReebVector_reebVector hα x
  exact ⟨A, hA, { h with apply_reeb := (hA _).symm.trans hR.1, form_reeb := hR.2 }⟩

section

variable (hu : u.IsCurve α J) (hz : z ∈ u.interior)
  (hΨ : IsFlowBox (structureInChart α J (u.map z).2) Ψ l)
  (hW : ContDiffAt ℝ ∞ W (chartAt ℂ z z)) (hQ : ContDiffAt ℝ ∞ Q (chartAt ℂ z z))
  (h0 : ((W (chartAt ℂ z z)).im, Q (chartAt ℂ z z)) = 0)
  (hF : ∀ᶠ ζ in 𝓝 (chartAt ℂ z z),
    u.inCharts z (u.map z).2 ζ = ((W ζ).re, Ψ ((W ζ).im, Q ζ)))
include hu hz hΨ hW hQ h0 hF

/-- The differential of a curve in a flow box, in charts. -/
theorem eventually_fderiv_inCharts : ∀ᶠ ζ in 𝓝 (chartAt ℂ z z),
    ζ ∈ u.chartDomain z (u.map z).2 ∧ ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ Ψ ((W ζ).im, Q ζ) ∧
      e (1, 0) = tangentCoordChange (𝓡 3) (u.map ((chartAt ℂ z).symm ζ)).2 (u.map z).2
        (u.map ((chartAt ℂ z).symm ζ)).2 (reebVector α (u.map ((chartAt ℂ z).symm ζ)).2) ∧
      ∀ h, fderiv ℝ (u.inCharts z (u.map z).2) ζ h =
        ((fderiv ℝ W ζ h).re, e ((fderiv ℝ W ζ h).im, fderiv ℝ Q ζ h)) := by
  have hp : ContinuousAt (fun ζ => ((W ζ).im, Q ζ)) (chartAt ℂ z z) :=
    (continuous_im.continuousAt.comp hW.continuousAt).prodMk hQ.continuousAt
  filter_upwards [(hu.isOpen_chartDomain z _).mem_nhds (Parametrisation.mem_chartDomain hz),
    hΨ.eventually_fderiv_eq hW hQ h0 hF, hF, hp.eventually (h0.symm ▸ hΨ.eventually_apply_eq),
    hp.eventually (h0.symm ▸ hΨ.apply_line)] with ζ h1 h2 h3 ⟨e, he, _⟩ h4
  refine ⟨h1, e, he, ?_, fun h => by rw [h2, ← he]; rfl⟩
  have h5 : Ψ ((W ζ).im, Q ζ) =
    extChartAt (𝓡 3) (u.map z).2 (u.map ((chartAt ℂ z).symm ζ)).2 := (congrArg Prod.snd h3).symm
  rw [h5, structureInChart_one h1.2.2, ← he] at h4
  exact (congrArg Prod.snd h4).symm

/-- **Tangencies to the cylinders over trajectories** in a flow box. -/
theorem eventually_isVerticalAt_iff (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) :
    ∀ᶠ ζ in 𝓝 (chartAt ℂ z z),
      IsVerticalAt α u ((chartAt ℂ z).symm ζ) ↔ fderiv ℝ Q ζ = 0 := by
  have := hu.2.2.2.1
  filter_upwards [eventually_fderiv_inCharts hu hz hΨ hW hQ h0 hF] with ζ ⟨h1, e, _, h2, h3⟩
  set y := (chartAt ℂ z).symm ζ
  let T := tangentCoordChange (𝓡 3) (u.map y).2 (u.map z).2 (u.map y).2
  obtain ⟨A, -, hP⟩ := exists_isComplexPlane_reebVector hα hJ (u.map y).2
  obtain ⟨d, hd, h4⟩ := Parametrisation.exists_fderiv_inCharts h1.1 h1.2.2
    ((hu.2.2.2.2.1.contMDiffAt (hu.isOpen_interior.mem_nhds h1.2.1)).mdifferentiableAt (by simp))
  have h5 (h : ℂ) : T (u.projDeriv y (d * h)) = e ((fderiv ℝ W ζ h).im, fderiv ℝ Q ζ h) :=
    congrArg Prod.snd ((h4 h).symm.trans (h3 h))
  refine ⟨fun hv => ContinuousLinearMap.ext fun h => ?_, fun hQ0 h w => ?_⟩
  · have h6 := h5 h
    rw [hP.eq_smul_of_form_eq_zero (hv (d * h)), map_smul, ← h2, ← map_smul] at h6
    simpa using (congrArg Prod.snd (e.injective h6)).symm
  · have h6 := h5 (h / d)
    have h7 (r : ℝ) : ((r, 0) : ℝ × ℂ) = r • (1, 0) := by simp
    rw [mul_div_cancel₀ _ hd, hQ0, zero_apply, h7, map_smul, h2, ← map_smul] at h6
    have h8 := congrArg (tangentCoordChange (𝓡 3) (u.map z).2 (u.map y).2 (u.map y).2) h6
    rw [tangentCoordChange_apply_apply h1.2.2, tangentCoordChange_apply_apply h1.2.2] at h8
    have h9 := hP.form_add_smul (fderiv ℝ W ζ (h / d)).im 0 w
    rw [zero_add, ← h8] at h9
    exact h9.trans (ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) rfl)

/-- **The contact part of the derivative** in a flow box. -/
theorem exists_contactDeriv_eq (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hψ : α (u.map z).2 (fun _ => ψ (u.map z).2) = 0) (hψ0 : ψ (u.map z).2 ≠ 0)
    (hs : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
      (u.map z).2) :
    ∃ L : ℂ → ℂ →L[ℝ] ℂ, ContDiffAt ℝ ∞ L (chartAt ℂ z z) ∧ 0 < (L (chartAt ℂ z z)).det ∧
      ∀ᶠ ζ in 𝓝 (chartAt ℂ z z), ∀ h, contactDeriv α J ψ u z ζ h = L ζ (fderiv ℝ Q ζ h) := by
  obtain ⟨Φ, hΦ, hΦs⟩ := exists_planeCoord_eq hα hJ (u.map z).2
  let X (ζ : ℂ) : M := (u.map ((chartAt ℂ z).symm ζ)).2
  let T (x : M) := tangentCoordChange (𝓡 3) x (u.map z).2 x
  let S (ζ : ℂ) : EuclideanSpace ℝ (Fin 3) := T (X ζ) (ψ (X ζ))
  let L (ζ : ℂ) : ℂ →L[ℝ] ℂ := (Φ ((u.inCharts z (u.map z).2 ζ).2, S ζ)).comp
    ((fderiv ℝ Ψ ((W ζ).im, Q ζ)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))
  have hX0 : X (chartAt ℂ z z) = (u.map z).2 := by
    simp only [X, (chartAt ℂ z).left_inv (mem_chart_source ℂ z)]
  have hm := Parametrisation.mem_chartDomain hz
  have := hu.2.2.2.1
  have hX {ζ : ℂ} (hζ : ζ ∈ u.chartDomain z (u.map z).2) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ X ζ :=
    contMDiffAt_snd.comp ζ ((hu.2.2.2.2.1.contMDiffAt (hu.isOpen_interior.mem_nhds hζ.2.1)).comp ζ
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := z)).contMDiffAt
        ((chartAt ℂ z).open_target.mem_nhds hζ.1)))
  have hF' {ζ : ℂ} (hζ : ζ ∈ u.chartDomain z (u.map z).2) :
      ContDiffAt ℝ ∞ (u.inCharts z (u.map z).2) ζ :=
    (hu.isHolomorphicOn hα hJ z (u.map z).2).1.contDiffAt
      ((hu.isOpen_chartDomain z (u.map z).2).mem_nhds hζ)
  have hS : ContDiffAt ℝ ∞ S (chartAt ℂ z z) := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
        (fun ζ => (⟨X ζ, ψ (X ζ)⟩ : TangentBundle (𝓡 3) M)) (chartAt ℂ z z) :=
      ContMDiffAt.comp (f := X) _ (by rwa [hX0]) (hX hm)
    have h2 := (Bundle.contMDiffAt_totalSpace.1 h1).2.contDiffAt
    rw [hX0] at h2
    exact h2
  have hS0 : ((u.inCharts z (u.map z).2 (chartAt ℂ z z)).2, S (chartAt ℂ z z)) =
      (extChartAt (𝓡 3) (u.map z).2 (u.map z).2, T (u.map z).2 (ψ (u.map z).2)) :=
    congrArg (fun x => (extChartAt (𝓡 3) (u.map z).2 x, T x (ψ x))) hX0
  refine ⟨L, ?_, ?_, ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fun ζ => Φ ((u.inCharts z (u.map z).2 ζ).2, S ζ)) (chartAt ℂ z z) :=
      ContDiffAt.comp (g := Φ) _ (by rw [hS0]; exact hΦs _ hψ hψ0) ((hF' hm).snd.prodMk hS)
    have h2 : ContDiffAt ℝ ∞ (fun ζ => fderiv ℝ Ψ ((W ζ).im, Q ζ)) (chartAt ℂ z z) :=
      ContDiffAt.comp (g := fderiv ℝ Ψ) _ (by
        rw [h0]; exact hΨ.contDiffAt.fderiv_right (m := ∞) (by simp))
          ((imCLM.contDiff.contDiffAt.comp _ hW).prodMk hQ)
    exact h1.clm_comp (h2.clm_comp contDiffAt_const)
  · obtain ⟨A, hA, hP⟩ := exists_isComplexPlane_reebVector hα hJ (u.map z).2
    have hΨ0 : Ψ 0 = extChartAt (𝓡 3) (u.map z).2 (u.map z).2 := by
      have h1 := congrArg Prod.snd hF.self_of_nhds
      rw [h0] at h1
      exact h1.symm.trans (congrArg Prod.fst hS0)
    have hT (w : EuclideanSpace ℝ (Fin 3)) : T (u.map z).2 w = w :=
      tangentCoordChange_self (mem_extChartAt_source (I := 𝓡 3) (u.map z).2)
    have h1 (a : ℂ) : A (fderiv ℝ Ψ 0 (0, a)) = 0 ∧
        J (u.map z).2 (fderiv ℝ Ψ 0 (0, a)) = fderiv ℝ Ψ 0 (0, I * a) := by
      have h2 := structureInChart_mk (α := α) (J := J) (mem_extChartAt_source (I := 𝓡 3)
        (u.map z).2) 0 (fderiv ℝ Ψ 0 (0, a))
      rw [zero_smul, zero_add, ← hΨ0] at h2
      have h3 := (hΨ.apply_zero a).symm.trans ((congrArg (fun w =>
        structureInChart α J (u.map z).2 (Ψ 0) (0, w)) (hT _).symm).trans h2)
      exact ⟨(hA _).symm.trans (neg_eq_zero.1 (congrArg Prod.fst h3).symm),
        ((congrArg Prod.snd h3).trans (hT _)).symm⟩
    have h2 : L (chartAt ℂ z z) = (planeCoord (E := EuclideanSpace ℝ (Fin 3))
        (Manifold.extDeriv (𝓡 3) α (u.map z).2) (J (u.map z).2) (ψ (u.map z).2)).comp
          ((fderiv ℝ Ψ 0).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) := by
      refine ContinuousLinearMap.ext fun a =>
        Eq.trans ?_ (hΦ _ (mem_extChartAt_source (u.map z).2) _ _)
      have h3 : L (chartAt ℂ z z) a = Φ ((u.inCharts z (u.map z).2 (chartAt ℂ z z)).2,
        S (chartAt ℂ z z)) (fderiv ℝ Ψ ((W (chartAt ℂ z z)).im, Q (chartAt ℂ z z)) (0, a)) := rfl
      rw [h3, hS0, h0]
      exact congrArg _ (hT _).symm
    rw [h2, hP.det_planeCoord_comp ((hA _).symm.trans hψ) hψ0]
    refine div_pos ?_ (hP.form_pos _ ((hA _).symm.trans hψ) hψ0)
    have h3 := (h1 1).2
    rw [mul_one] at h3
    obtain ⟨e, he⟩ := hΨ.isInvertible
    have h4 := hP.form_pos _ (h1 1).1 (by
      rw [← he]
      exact fun h => by simpa using e.injective (h.trans (map_zero e).symm))
    exact (congrArg (fun w => Manifold.extDeriv (𝓡 3) α (u.map z).2 ![_, w]) h3) ▸ h4
  · filter_upwards [eventually_fderiv_inCharts hu hz hΨ hW hQ h0 hF] with ζ ⟨hζ, e, he, h2, h3⟩ h
    obtain ⟨A, -, hP⟩ := exists_isComplexPlane_reebVector hα hJ (X ζ)
    have h4 : T (X ζ) (modelDeriv X ζ h) = e ((fderiv ℝ W ζ h).im, fderiv ℝ Q ζ h) :=
      (DFunLike.congr_fun ((hasFDerivAt_extChartAt_comp ((hX hζ).mdifferentiableAt (by simp))
        hζ.2.2).unique ((hF' hζ).differentiableAt (by simp)).hasFDerivAt.snd) h).trans
          (congrArg Prod.snd (h3 h))
    have h5 : ((fderiv ℝ W ζ h).im, fderiv ℝ Q ζ h) =
      (fderiv ℝ W ζ h).im • ((1, 0) : ℝ × ℂ) + (0, fderiv ℝ Q ζ h) := by simp
    have h6 := hΦ (X ζ) hζ.2.2 (ψ (X ζ))
    refine (frameCoord_eq ..).trans ((h6 _).symm.trans ?_)
    have h7 := (h6 (reebVector α (X ζ))).trans (hP.planeCoord_reeb _)
    rw [h5, map_add, map_smul, h2] at h4
    refine (congrArg _ h4).trans ?_
    rw [map_add, map_smul, h7, smul_zero, zero_add]
    exact congrArg (fun B : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
      Φ ((u.inCharts z (u.map z).2 ζ).2, S ζ) (B (0, fderiv ℝ Q ζ h))) he

/-- **The order of the contact part of the derivative** in a flow box. -/
theorem hasContactOrder_iff (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {j : ℝ × ℂ → ℂ →L[ℝ] ℂ} (hb : IsFlowBoxCurve j l W Q (chartAt ℂ z z)) {m : ℤ} :
    HasContactOrder α J u z m ↔ HasOrder (fun ζ => fderiv ℝ Q ζ 1) (chartAt ℂ z z) m := by
  have h1 {ψ : (x : M) → TangentSpace (𝓡 3) x} (hψ : IsFrameOn α ψ {(u.map z).2})
      (hs : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
        (u.map z).2) :
      (∀ᶠ ζ in 𝓝 (chartAt ℂ z z), fderiv ℝ Q ζ = 0 → contactDeriv α J ψ u z ζ 1 = 0) ∧
      ∀ m : ℤ, HasOrder (fun ζ => fderiv ℝ Q ζ 1) (chartAt ℂ z z) m →
        HasOrder (fun ζ => contactDeriv α J ψ u z ζ 1) (chartAt ℂ z z) m := by
    obtain ⟨L, hL, hL0, hLe⟩ := exists_contactDeriv_eq hu hz hΨ hW hQ h0 hF hα hJ (hψ _ rfl).1
      (hψ _ rfl).2 hs
    refine ⟨hLe.mono fun ζ h h2 => by rw [h, h2, zero_apply, map_zero], fun m hm =>
      hm.clm_map hL.continuousAt hL0 (nhdsWithin_le_nhds ?_)
        (nhdsWithin_le_nhds (hLe.mono fun ζ h => h 1))⟩
    filter_upwards [eventually_eventually_nhds.2 hLe, eventually_differentiableAt (hL.clm_apply
      ((hQ.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1 : ℂ)))))]
      with ζ h2 h3
    exact h3.continuousAt.congr (h2.mono fun ζ' h => (h 1).symm)
  refine ⟨fun ⟨ψ, hψ, _, hs, ho⟩ => ?_, fun h => ?_⟩
  · obtain ⟨h2, h3⟩ := h1 hψ hs
    rcases hb.exists_hasOrder with h4 | ⟨m', h4⟩
    · obtain ⟨ζ, h5, h6⟩ := (((h2.and h4).filter_mono nhdsWithin_le_nhds).and
        ho.eventually_ne_zero).exists
      exact absurd (h5.1 h5.2) h6
    · rwa [ho.unique (h3 _ h4)]
  · obtain ⟨φ, hφ, hφ0, hφs⟩ := exists_localFrame hα hJ (u.map z).2
    have h2 : IsFrameOn α φ {(u.map z).2} := by
      rintro _ rfl
      exact ⟨hφ _, hφ0⟩
    have h3 := hφs.contMDiffAt ((chartAt _ (u.map z).2).open_source.mem_nhds (mem_chart_source _ _))
    exact ⟨φ, h2, .of_forall hφ, h3, (h1 h2 h3).2 m h⟩

end

/-- A holomorphic curve in the flow box at one of its points. -/
theorem Parametrisation.IsCurve.exists_isFlowBox (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) {φ : ℝ → M → M} (hφ : IsReebFlow α φ) (hu : u.IsCurve α J)
    (hz : z ∈ u.interior) :
    ∃ Ψ l W Q, IsFlowBox (structureInChart α J (u.map z).2) Ψ l ∧
      (∀ t, Ψ (t, 0) = extChartAt (𝓡 3) (u.map z).2 (φ t (u.map z).2)) ∧
      IsFlowBoxCurve (boxField (structureInChart α J (u.map z).2) Ψ) l W Q (chartAt ℂ z z) ∧
      ((W (chartAt ℂ z z)).im, Q (chartAt ℂ z z)) = 0 ∧
      (∀ᶠ ζ in 𝓝 (chartAt ℂ z z),
        u.inCharts z (u.map z).2 ζ = ((W ζ).re, Ψ ((W ζ).im, Q ζ))) ∧
      ∃ G : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ,
        ∀ ζ, ((W ζ).im, Q ζ) = G (u.inCharts z (u.map z).2 ζ).2 := by
  obtain ⟨Ψ, l, hΨ, hΨ0⟩ := EmbeddedContact.exists_isFlowBox hα hJ hφ (u.map z).2
  have hU := (hu.isOpen_chartDomain z (u.map z).2).mem_nhds (Parametrisation.mem_chartDomain hz)
  obtain ⟨h1, h2⟩ := hu.isHolomorphicOn hα hJ z (u.map z).2
  obtain ⟨W, Q, h3⟩ := hΨ.exists_isFlowBoxCurve (h1.contDiffAt hU) (by
    rw [← Prod.mk_zero_zero, hΨ0, hφ.2.1, Parametrisation.inCharts,
      (chartAt ℂ z).left_inv (mem_chart_source ℂ z)]) (eventually_of_mem hU h2)
  exact ⟨Ψ, l, W, Q, hΨ, hΨ0, h3⟩

/-- **Holomorphic curves in flow boxes**: near every point. -/
theorem Parametrisation.IsCurve.exists_isFlowBoxCurve [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J)
    (hz : z ∈ u.interior) :
    ∃ j l W Q, IsFlowBoxCurve j l W Q (chartAt ℂ z z) ∧
      (∀ᶠ r in 𝓝 (chartAt ℂ z z, chartAt ℂ z z), ∀ c : ℝ,
        u.map ((chartAt ℂ z).symm r.1) = (u.shift c).map ((chartAt ℂ z).symm r.2) ↔
          Q r.1 = Q r.2 ∧ W r.1 = W r.2 + c) ∧
      (∀ᶠ ζ in 𝓝 (chartAt ℂ z z),
        IsVerticalAt α u ((chartAt ℂ z).symm ζ) ↔ fderiv ℝ Q ζ = 0) ∧
      (curveDeriv u z = 0 →
        fderiv ℝ W (chartAt ℂ z z) = 0 ∧ fderiv ℝ Q (chartAt ℂ z z) = 0) ∧
      ∀ m : ℤ, HasContactOrder α J u z m ↔
        HasOrder (fun ζ => fderiv ℝ Q ζ 1) (chartAt ℂ z z) m := by
  obtain ⟨φ, hφ⟩ := Reeb.exists_isReebFlow hα
  obtain ⟨Ψ, l, W, Q, hΨ, -, hb, h0, hF, G, hG⟩ := hu.exists_isFlowBox hα hJ hφ hz
  have hm := Parametrisation.mem_chartDomain hz
  have hU := (hu.isOpen_chartDomain z (u.map z).2).mem_nhds hm
  have hW := hb.contDiffAt
  have hQ := hb.contDiffAt_base
  refine ⟨_, l, W, Q, hb, ?_, eventually_isVerticalAt_iff hu hz hΨ hW hQ h0 hF hα hJ, fun h3 => ?_,
    fun m => hasContactOrder_iff hu hz hΨ hW hQ h0 hF hα hJ hb⟩
  · have h3 := (eventually_of_mem hU fun _ h => h).and hF
    rw [nhds_prod_eq]
    filter_upwards [h3.prod_mk h3] with r ⟨⟨h3, h4⟩, h5, h6⟩ c
    have h7 : (u.map ((chartAt ℂ z).symm r.1)).2 = (u.map ((chartAt ℂ z).symm r.2)).2 ↔
        (W r.1).im = (W r.2).im ∧ Q r.1 = Q r.2 := by
      refine ⟨fun h => Prod.mk.inj ((hG _).trans ((congrArg (fun x =>
        G (extChartAt (𝓡 3) (u.map z).2 x)) h).trans (hG _).symm)), fun h =>
          (extChartAt (𝓡 3) (u.map z).2).injOn h3.2.2 h5.2.2 ((congrArg Prod.snd h4).trans ?_)⟩
      rw [h.1, h.2]
      exact (congrArg Prod.snd h6).symm
    have h8 : (u.map ((chartAt ℂ z).symm r.1)).1 = (W r.1).re := congrArg Prod.fst h4
    have h9 : (u.map ((chartAt ℂ z).symm r.2)).1 = (W r.2).re := congrArg Prod.fst h6
    have h10 : W r.1 = W r.2 + c ↔ (W r.1).re = (W r.2).re + c ∧ (W r.1).im = (W r.2).im := by
      simp [Complex.ext_iff]
    rw [Prod.ext_iff, h10]
    change (u.map ((chartAt ℂ z).symm r.1)).1 = (u.map ((chartAt ℂ z).symm r.2)).1 + c ∧
      (u.map ((chartAt ℂ z).symm r.1)).2 = (u.map ((chartAt ℂ z).symm r.2)).2 ↔ _
    rw [h7, h8, h9]
    tauto
  · obtain ⟨-, e, -, -, h4⟩ := (eventually_fderiv_inCharts hu hz hΨ hW hQ h0 hF).self_of_nhds
    have h5 (h : ℂ) : (fderiv ℝ W (chartAt ℂ z z) h).re = 0 ∧
        ((fderiv ℝ W (chartAt ℂ z z) h).im, fderiv ℝ Q (chartAt ℂ z z) h) = 0 := by
      have h6 := h4 h
      rw [(hu.fderiv_inCharts_eq_zero_iff hm).2 (by
        rwa [(chartAt ℂ z).left_inv (mem_chart_source ℂ z)])] at h6
      exact ⟨(congrArg Prod.fst h6).symm,
        e.injective ((congrArg Prod.snd h6).symm.trans (map_zero e).symm)⟩
    exact ⟨ContinuousLinearMap.ext fun h => Complex.ext (h5 h).1 (congrArg Prod.fst (h5 h).2),
      ContinuousLinearMap.ext fun h => congrArg Prod.snd (h5 h).2⟩

end EmbeddedContact
