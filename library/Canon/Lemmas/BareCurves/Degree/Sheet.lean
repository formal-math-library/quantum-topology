/-
The hits of a surface with a sheet over the zero section.
-/
import Canon.Lemmas.BareCurves.Degree.Ray
import Canon.Lemmas.Manifold.SignedZeros.Graph

/-!
# The hits with a sheet over the zero section

A surface in the cotangent space of a point meets the sheet of the multiples of a covector `c` where
it crosses the ray of `c`, with the same signs.

## Main result

* `BareCurves.hasZeroNumber_sheet`
-/

open KnotContact Manifold Set SignedZeros SkeinCount
open SkeinsOnBranes.Flat
open Homfly (shadow)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The plane across a ray and the half-line along it, with the base, as six-space. -/
private def lift : Room →L[ℝ] Phase := LinearMap.toContinuousLinearMap
  { toFun := fun r => (-floor r.2, !₂[r.1 0, r.1 1, -r.2 0])
    map_add' := fun r s => by ext i <;> fin_cases i <;> simp [add_comm]
    map_smul' := fun a r => by ext i <;> fin_cases i <;> simp }

/-- A map that permutes the coordinates and changes some of their signs. -/
private theorem det_neg_of_eq {L : Room →ₗ[ℝ] Room}
    (h : ∀ r, L r = (!₂[-r.2 1, -r.1 0], !₂[-r.2 2, -r.1 1, -r.2 3, r.2 0])) :
    LinearMap.det L < 0 := by
  have h1 : L ∘ₗ L ∘ₗ L = LinearMap.prodMap (-LinearMap.id)
      (Matrix.toLpLin 2 2 (Matrix.diagonal ![1, -1, 1, 1])) := LinearMap.ext fun r => by
    simp only [LinearMap.comp_apply, h]
    ext i <;> fin_cases i <;> simp [Matrix.mulVec_diagonal]
  have h2 := congrArg LinearMap.det h1
  rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_prodMap, ← neg_one_smul ℝ,
    LinearMap.det_smul, LinearMap.det_id, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin,
    Matrix.det_diagonal] at h2
  simp [Fin.prod_univ_succ] at h2
  nlinarith [mul_self_nonneg (LinearMap.det L)]

/-- These coordinates, with a linear map of the fibre that keeps its orientation, reverse the
orientation of six-space. -/
private theorem exists_lift_det {ρ : Space →L[ℝ] Space} (hρ : 0 < ρ.det) :
    ∃ (σ : Space ≃L[ℝ] Space) (B : Room →L[ℝ] Room), (∀ y, σ y = ρ y) ∧
      (∀ r, B r = phaseRoom ((lift r).1, σ.symm (lift r).2)) ∧ B.det < 0 := by
  obtain ⟨T, hT⟩ := exists_equiv_phaseRoom
  let σ := ρ.toContinuousLinearEquivOfDetNeZero hρ.ne'
  let C : Phase →L[ℝ] Phase := .prodMap (.id ℝ Space) (σ.symm : Space →L[ℝ] Space)
  refine ⟨σ, (T : Phase →L[ℝ] Room) ∘L C ∘L lift, fun y => rfl, fun r => congrFun hT _, ?_⟩
  have h1 : ((T : Phase →L[ℝ] Room) ∘L C ∘L lift).toLinearMap =
      (T.toLinearEquiv.toLinearMap ∘ₗ C.toLinearMap ∘ₗ T.toLinearEquiv.symm.toLinearMap) ∘ₗ
        ((T : Phase →L[ℝ] Room) ∘L lift).toLinearMap :=
    LinearMap.ext fun r => by simp
  have h2 : LinearMap.det C.toLinearMap = LinearMap.det σ.toLinearEquiv.symm.toLinearMap := by
    refine (LinearMap.det_prodMap _ _).trans ?_
    rw [ContinuousLinearMap.coe_id, LinearMap.det_id, one_mul]
    rfl
  have h3 : 0 < LinearMap.det σ.toLinearEquiv.toLinearMap := hρ
  have h4 := σ.toLinearEquiv.det_symm_mul_det
  have h5 : LinearMap.det ((T : Phase →L[ℝ] Room) ∘L lift).toLinearMap < 0 :=
    det_neg_of_eq fun r => by simp [hT, phaseRoom, lift, floor]
  refine (congrArg LinearMap.det h1).trans_lt ?_
  rw [LinearMap.det_comp, LinearMap.det_conj, h2]
  exact mul_neg_of_pos_of_neg (pos_of_mul_pos_left (h4 ▸ one_pos) h3.le) h5

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {κ} {W : Type*} [TopologicalSpace W] [T2Space W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {o : Manifold.Orientation (𝓡∂ 4) W} {κ'} {V' : Set W} {ψ₀ : W → EuclideanSpace ℝ (Fin 4)}
  {w : S → Space} {n : ℤ} {c : Space} {ρ : Space →L[ℝ] Space}

/-- **The hits with one sheet** over the zero section are the crossings of the ray of `c`.  The map
`ψ₀` gives the coordinates of the sheet, and `ρ` moves the ray to an axis. -/
theorem hasZeroNumber_sheet (hκ : IsInsideAtlas (BorderedRiemannSurface.orientation S) κ)
    (hκ' : IsInsideAtlas o κ') (hV' : IsOpen V')
    (hψ₀ : ContMDiff (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ ψ₀)
    (ho : o.Preserves (-Manifold.Orientation.euclidean 4) ψ₀) (hi : InjOn ψ₀ V')
    (h0 : ∀ s : ℝ, 0 < s → ∃ y ∈ (𝓡∂ 4).interior W, y ∈ V' ∧ ψ₀ y = s • EuclideanSpace.single 0 1)
    (hU : ∀ y ∈ V', ‖shadow (floor (ψ₀ y))‖ < 1 / 2) (hρ : 0 < ρ.det)
    (hρc : ρ c = EuclideanSpace.single 2 1) (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Space) ∞ w)
    (h : HasZeroNumber κ {x | 0 < ρ (w x) 2} (fun x => axisPlane (ρ (w x))) n) :
    HasZeroNumber (fun r => (κ r.1).prod (κ' r.2))
      ({x : (𝓡∂ 2).interior S | 0 < ρ (w x) 2} ×ˢ {y : (𝓡∂ 4).interior W | y.1 ∈ V'})
      (fun r => phaseRoom (0, w r.1) -
        phaseRoom (discPoint (floor (ψ₀ r.2)), ψ₀ r.2 0 • c)) n := by
  obtain ⟨σ, B, hσ, hB, hBd⟩ := exists_lift_det hρ
  let V : Set ((𝓡∂ 2).interior S) := {x | 0 < ρ (w x) 2}
  have hρw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Space) ∞ fun p => ρ (w p) := ρ.contMDiff.comp hw
  have hρ2 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun p => ρ (w p) 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contMDiff.comp hρw
  have hV : IsOpen V := isOpen_lt continuous_const (hρ2.continuous.comp continuous_subtype_val)
  let e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  let ψ (p : S) : EuclideanSpace ℝ (Fin 4) := ρ (w p) 2 • e₀
  have hψ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ ψ := hρ2.smul contMDiff_const
  let z (x : (𝓡∂ 2).interior S) : EuclideanSpace ℝ (Fin 2) := axisPlane (ρ (w x))
  have hz : Continuous z := (axisPlane.continuous.comp hρw.continuous).comp continuous_subtype_val
  let V₁ : Set ((𝓡∂ 4).interior W) := {y | y.1 ∈ V'}
  have hV₁ : IsOpen V₁ := hV'.preimage continuous_subtype_val
  have hκκ := hκ.isOrientedAtlas.prod hκ'.isOrientedAtlas
  have : Nonempty ((𝓡∂ 4).interior W) := let ⟨y, hy, _⟩ := h0 1 one_pos; ⟨⟨y, hy⟩⟩
  have h1 := hκ.isOrientedAtlas.hasZeroNumber_graph hκ'.isOrientedAtlas hV hV₁ (z := z)
    (ψ := fun x => ψ x) (ψ₀ := fun y : (𝓡∂ 4).interior W => ψ₀ y) (s := -1) hz.continuousOn
    (fun x _ => hκ.smoothAt hψ.contMDiffAt) (fun y _ => hκ'.smoothAt hψ₀.contMDiffAt)
    (fun y _ => by simpa using (hκ'.jacobianSign_eq hψ₀.contMDiffAt).2 (ho y)) (by decide)
    (fun y hy y' hy' h => Subtype.ext (hi hy hy' h))
    (fun x hx _ => let ⟨y, hy, hy', h⟩ := h0 _ hx; ⟨⟨y, hy⟩, hy', h⟩) h
  have hψ₀c : Continuous fun r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W => ψ₀ r.2 :=
    hψ₀.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hρc2 : Continuous fun r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W => ρ (w r.1) 2 :=
    hρ2.continuous.comp (continuous_subtype_val.comp continuous_fst)
  have hX : ContinuousOn (fun r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W =>
      discPoint (floor (ψ₀ r.2))) (V ×ˢ V₁) := fun r hr =>
    ContinuousAt.comp_continuousWithinAt (g := discPoint)
      (contDiffAt_discPoint (hU _ hr.2)).continuousAt
        (floor.continuous.comp hψ₀c).continuousWithinAt
  have h2 := hκκ.hasZeroNumber_of_segment (hV.prod hV₁)
    (g := fun r => (z r.1, (ψ₀ r.2 0 - ρ (w r.1) 2) • e₀ + edgeLinear (discPoint (floor (ψ₀ r.2)))))
    ((hz.comp continuous_fst).prodMk (hψ₀c.sub (hρc2.smul continuous_const))).continuousOn
    ((hz.comp continuous_fst).continuousOn.prodMk ?_) h1 fun r hr t ht => ?_
  · have h3 := hκκ.hasZeroNumber_clm_apply h2 (B := fun _ => B) (s := -1)
      (fun _ _ => contDiffAt_const) (fun _ _ => sign_neg hBd) (by decide)
    rw [← mul_assoc, SignType.coe_neg, SignType.coe_one, neg_mul_neg, one_mul, one_mul] at h3
    refine h3.congr fun r _ => ?_
    let X := discPoint (floor (ψ₀ r.2))
    have h4 : lift (z r.1, (ψ₀ r.2 0 - ρ (w r.1) 2) • e₀ + edgeLinear X) =
        (-X, σ (w r.1 - ψ₀ r.2 0 • c)) := by
      rw [map_sub, map_smul, hσ, hσ, hρc]
      refine Prod.ext ?_ ?_
      · ext i
        fin_cases i <;> simp [lift, floor, e₀, edgeLinear_apply]
      · ext i
        fin_cases i <;> simp [lift, z, axisPlane_apply, e₀, edgeLinear_apply]
    obtain ⟨T, hT⟩ := exists_equiv_phaseRoom
    refine (hB _).trans ?_
    rw [h4, σ.symm_apply_apply, ← hT, ← map_sub]
    exact congrArg T (Prod.ext (zero_sub X).symm rfl)
  · exact ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp hψ₀c).sub hρc2).smul
      continuous_const).continuousOn.add (edgeLinear.continuous.comp_continuousOn hX)
  · obtain ⟨D, hD, h3⟩ : ∃ D > 0, discPoint (floor (ψ₀ r.2)) =
        !₂[ψ₀ r.2 1 / D, ψ₀ r.2 2 / D, ψ₀ r.2 3] :=
      ⟨√(1 / 4 - ‖shadow (floor (ψ₀ r.2))‖ ^ 2), Real.sqrt_pos.2
        (by nlinarith [hU _ hr.2, norm_nonneg (shadow (floor (ψ₀ r.2)))]), rfl⟩
    have h4 : 0 < 1 - t + t / D := by
      rcases ht.1.eq_or_lt with rfl | h4
      · simp
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 ht.2) (div_pos h4 hD)
    have h5 (a : ℝ) : (1 - t) * a + t * (a / D) = 0 ↔ a = 0 := by
      rw [mul_div_left_comm, mul_comm (1 - t), ← mul_add, mul_eq_zero, or_iff_left h4.ne']
    have h6 (a : ℝ) : (1 - t) * a + t * a = 0 ↔ a = 0 := by
      rw [← add_mul, sub_add_cancel, one_mul]
    simp only [Prod.ext_iff, PiLp.ext_iff, Fin.forall_fin_succ, e₀, h3]
    simp [edgeLinear_apply, h5, h6]

end BareCurves
