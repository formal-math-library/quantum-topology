import Canon.CobordismProgram.Wall.Proofs.Collar.Hessian
import Canon.CobordismProgram.Wall.Proofs.Folded.AddedDirection
import Canon.CobordismProgram.Wall.Proofs.Folded.Equivalence

/-!
# The data of a collared bordism at its wall are those of the wall

A bordism with a standard collar has a wall.  A frame chart at a point of the wall restricts along
the collar to one of the wall, and one of the wall extends along the collar; the critical data
differ by one positive direction, so the conditions of the filtration by the index on the
critical points on the wall agree.  The collared filtration is thus that of the bordisms with a
wall, met with the bordisms with a collar, and it is local in this one.

## Main results

* `CobordismProgram.Folded.isAdmissible_labelledWallSide_of_hasCollar`: a collar gives a wall.
* `CobordismProgram.Folded.collarFiltration_eq`: the comparison.
* `CobordismProgram.Folded.isLocal_collarFiltration`: the collared filtration is local in that of
  the bordisms with a wall.
-/

open CategoryTheory Opposite Set Filter Canon Canon.Bordism
open CobordismGeneral (labelType CriticalData IsCriticalIn criticalData IsFrameChart)
open CobordismGeneral.Generation (Coord)
open CobordismLow (Opens.fieldBord Opens.value Local.Sub Local.IsLocal Local.Sub.homOfLE)
open CobordismProgram.Collar (HasCollar collarShear collarSub collarFiltration)
open CobordismProgram.Excision (IsAdmissible)
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Folded

variable {n : ℕ}

/-- A collar gives a wall. -/
theorem isAdmissible_labelledWallSide_of_hasCollar {L : Type} [TopologicalSpace L] {m : ℕ}
    {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a} (h : HasCollar σ) :
    IsAdmissible (labelledWallSide n L) σ := by
  refine ⟨fun p hp ↦ ?_, fun i j p hij hp b w ↦ ?_⟩ <;> obtain ⟨c, hc, hv⟩ := h.frame_normal p hp
  · simp [hv, hc]
  · obtain ⟨e, he, hew⟩ := σ.family.isBordismFamily_total.submersive p.1 p.2 i j hij w
    refine ⟨e + ((b - e.1 0) / c) • (Opens.value σ p).1 (Fin.last n), Submodule.add_mem _ he
      (Submodule.smul_mem _ _
        (((σ.str : TangentField _ σ.family.total).isAdmissible p).2 _)), ?_, fun i' hi' ↦ ?_⟩
    · simp [hv, hc.ne']
    · simp [hv, hew i' hi']

variable {m : ℕ} {k : Fin (n + 2) → ℕ} {a : SimplexCategory}

/-- The embedding of the hyperplane of the first coordinates, as a continuous map. -/
def padMap (n : ℕ) : Coord n →L[ℝ] Coord (n + 1) :=
  LinearMap.toContinuousLinearMap (padLast n)

/-- The first coordinates, as a continuous map. -/
def dropMap (n : ℕ) : Coord (n + 1) →L[ℝ] Coord n :=
  LinearMap.toContinuousLinearMap (dropLast n)

/-- A chart along a collar, restricted to the wall. -/
def restrictChart (c : Coord (n + 2) → Ambient (n + 2)) (η : Coord (n + 1)) : Ambient (n + 1) :=
  wallPlace (n + 1) (collarShear (n + 1) (c (padMap (n + 1) η)))

/-- A chart of the wall, extended along a collar of rate `c₀`. -/
def extendChart (c₀ : ℝ) (c : Coord (n + 1) → Ambient (n + 1)) (ξ : Coord (n + 2)) :
    Ambient (n + 2) :=
  (Function.update (wallLift (n + 1) (c (dropMap (n + 1) ξ))).1 0 (c₀ * ξ (Fin.last (n + 1))),
    (wallLift (n + 1) (c (dropMap (n + 1) ξ))).2 +
      Pi.single (Fin.last (n + 1)) ((c₀ * ξ (Fin.last (n + 1))) ^ 2))

/-- An extended chart moves onto the wall along the collar to the chart. -/
theorem collarShear_extendChart (c₀ : ℝ) (c : Coord (n + 1) → Ambient (n + 1)) (ξ : Coord (n + 2)) :
    collarShear (n + 1) (extendChart c₀ c ξ) = wallLift (n + 1) (c (dropMap (n + 1) ξ)) := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)
  · rcases eq_or_ne j 0 with rfl | hj <;>
      simp [collarShear, extendChart, fst_wallLift_zero, *]
  · rcases eq_or_ne i (Fin.last (n + 1)) with rfl | hi <;>
      simp [collarShear, extendChart, *]

/-- Restricting an extended chart gives it back. -/
theorem restrictChart_extendChart (c₀ : ℝ) (c : Coord (n + 1) → Ambient (n + 1)) :
    restrictChart (extendChart c₀ c) = c := funext fun η ↦ by
  rw [restrictChart, collarShear_extendChart, wallPlace_wallLift]
  exact congrArg c (dropLast_padLast η)

section Calculus

/-- The square of a function vanishing to first order has no cubic term. -/
theorem iteratedDeriv_three_mul_self {h : ℝ → ℝ} (hh : ContDiffAt ℝ 3 h 0) (h₀ : h 0 = 0)
    (h₁ : deriv h 0 = 0) : iteratedDeriv 3 (fun r ↦ h r * h r) 0 = 0 := by
  have hsq : fderiv ℝ (fun y : ℝ ↦ y * y) 0 = 0 := by
    ext
    simp
  have := CobordismLow.DimensionTwo.Framed.iteratedDeriv_three_comp (t := fun y : ℝ ↦ y * y)
    (γ := h) (by fun_prop) hh
  simpa [Function.comp_def, h₀, h₁, hsq] using this

end Calculus

variable {σ : StructuredFamily (fieldStructure (labelType (n + 2))) m k a} {p : σ.family.total}

/-- The frame of the wall lifts to the first vectors along a collar. -/
theorem wallLift_wallFrame_of_hasCollar (h : HasCollar σ) (hp : p.1.1.1 0 = 0) (i : Fin (n + 1)) :
    wallLift (n + 1) (wallFrame (Opens.value σ p).1 i) = (Opens.value σ p).1 i.castSucc := by
  obtain ⟨c, hc, hv⟩ := h.frame_normal p hp
  rw [wallLift_wallFrame (by simp [hv, hc.ne']), h.frame_tangent p hp i]
  simp

/-- Along a collar the first position does not move to first order on the hyperplane. -/
theorem fderiv_fst_pad (h : HasCollar σ) (hp : p.1.1.1 0 = 0)
    {c : Coord (n + 2) → Ambient (n + 2)}
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (Opens.value σ p).1 c)
    (w : Coord (n + 1)) : fderiv ℝ (fun ξ ↦ (c ξ).1 0) 0 (padMap (n + 1) w) = 0 := by
  rw [hc.fderiv_fst, Fin.sum_univ_castSucc]
  simp [h.frame_tangent p hp, padMap, padLast]

/-- The derivative on the hyperplane of a function of a chart. -/
theorem fderiv_comp_padMap {F : Coord (n + 2) → ℝ} (hF : DifferentiableAt ℝ F 0)
    (w : Coord (n + 1)) :
    fderiv ℝ (fun η ↦ F (padMap (n + 1) η)) 0 w = fderiv ℝ F 0 (padMap (n + 1) w) := by
  have hF' : HasFDerivAt F (fderiv ℝ F 0) (padMap (n + 1) 0) := by
    simpa using hF.hasFDerivAt
  exact DFunLike.congr_fun (hF'.comp (0 : Coord (n + 1))
    (padMap (n + 1)).hasFDerivAt).fderiv w

/-- The times of a restricted chart. -/
theorem snd_restrictChart (c : Coord (n + 2) → Ambient (n + 2)) (η : Coord (n + 1))
    (i : Fin (n + 1)) : (restrictChart c η).2 i = (c (padMap (n + 1) η)).2 i.succ -
      if i = Fin.last n then (c (padMap (n + 1) η)).1 0 * (c (padMap (n + 1) η)).1 0 else 0 := by
  rcases eq_or_ne i (Fin.last n) with rfl | hi
  · simp [restrictChart, wallPlace_apply, collarShear, Fin.tail, sq]
  · have : i.succ ≠ Fin.last (n + 1) := fun he ↦ hi (Fin.succ_injective _ (by
      rw [Fin.succ_last]; exact he))
    simp [restrictChart, wallPlace_apply, collarShear, Fin.tail, hi, this]

/-- The positions of a restricted chart. -/
theorem fst_restrictChart (c : Coord (n + 2) → Ambient (n + 2)) (η : Coord (n + 1)) (j : ℕ) :
    (restrictChart c η).1 j =
      if j = 0 then (c (padMap (n + 1) η)).2 0 else (c (padMap (n + 1) η)).1 j := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp [restrictChart, wallPlace_apply, collarShear, (Fin.last_pos' (n := n + 1)).ne]
  · simp [restrictChart, wallPlace_apply, collarShear, hj]

/-- **A frame chart at a point of the wall restricts along the collar to one of the wall.** -/
theorem isFrameChart_restrictChart (h : HasCollar σ) (hp : p.1.1.1 0 = 0)
    {c : Coord (n + 2) → Ambient (n + 2)}
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (Opens.value σ p).1 c) :
    IsFrameChart (wallLift (n + 1) ⁻¹' fibre σ.family.total p.1.2) (wallPlace (n + 1) p.1.1)
      (wallFrame (Opens.value σ p).1) (restrictChart c) where
  apply_zero := by
    rw [restrictChart, map_zero, hc.apply_zero, Collar.collarShear_of_eq_zero _ hp]
  eventually_mem := by
    have ht : Tendsto (fun η ↦ c (padMap (n + 1) η)) (𝓝 0) (𝓝 p.1.1) := by
      have := hc.continuousAt.tendsto
      rw [hc.apply_zero] at this
      exact this.comp ((padMap (n + 1)).continuous.tendsto' 0 0 (map_zero _))
    filter_upwards [(ht.prodMk_nhds (tendsto_const_nhds (x := p.1.2))).eventually
        (h.product p hp),
      ((padMap (n + 1)).continuous.tendsto' 0 0 (map_zero _)).eventually hc.eventually_mem]
      with η hη hmem
    show wallLift (n + 1) (wallPlace (n + 1) _) ∈ fibre σ.family.total p.1.2
    rw [wallLift_wallPlace (by simp [collarShear])]
    exact hη.1 hmem
  contDiffAt_fst j := by
    have hpad := (padMap (n + 1)).contDiff.contDiffAt (x := 0) (n := ∞)
    simp only [fst_restrictChart]
    rcases eq_or_ne j 0 with rfl | hj
    · exact ContDiffAt.comp (g := fun ξ ↦ (c ξ).2 0) 0
        (by rw [map_zero]; exact contDiffAt_pi.1 hc.contDiffAt_snd 0) hpad
    · simp only [hj, if_false]
      exact ContDiffAt.comp (g := fun ξ ↦ (c ξ).1 j) 0
        (by rw [map_zero]; exact hc.contDiffAt_fst j) hpad
  contDiffAt_snd := contDiffAt_pi.2 fun i ↦ by
    have hpad := (padMap (n + 1)).contDiff.contDiffAt (x := 0) (n := ∞)
    simp only [snd_restrictChart]
    refine (ContDiffAt.comp (g := fun ξ ↦ (c ξ).2 i.succ) 0
      (by rw [map_zero]; exact contDiffAt_pi.1 hc.contDiffAt_snd _) hpad).sub ?_
    have hℓ := ContDiffAt.comp (g := fun ξ ↦ (c ξ).1 0) 0
      (by rw [map_zero]; exact hc.contDiffAt_fst 0) hpad
    split_ifs
    exacts [hℓ.mul hℓ, contDiffAt_const]
  fderiv_fst j w := by
    simp only [fst_restrictChart]
    rcases eq_or_ne j 0 with rfl | hj
    · simp only [if_true]
      rw [fderiv_comp_padMap (F := fun ξ ↦ (c ξ).2 0)
          ((contDiffAt_pi.1 hc.contDiffAt_snd 0).differentiableAt (by simp)),
        CobordismGeneral.fderiv_time hc, Fin.sum_univ_castSucc]
      simp only [padMap, LinearMap.coe_toContinuousLinearMap', padLast_last, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← wallLift_wallFrame_of_hasCollar h hp i]
      simp [padLast, wallLift_apply]
    · simp only [hj, if_false]
      rw [fderiv_comp_padMap (F := fun ξ ↦ (c ξ).1 j)
          ((hc.contDiffAt_fst j).differentiableAt (by simp)), hc.fderiv_fst, Fin.sum_univ_castSucc]
      simp only [padMap, LinearMap.coe_toContinuousLinearMap', padLast_last, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← wallLift_wallFrame_of_hasCollar h hp i]
      simp [padLast, wallLift_apply, hj]
  fderiv_snd w := funext fun i ↦ by
    have hd : ∀ j, DifferentiableAt ℝ (fun η ↦ (c (padMap (n + 1) η)).2 j) 0 := fun j ↦
      DifferentiableAt.comp (g := fun ξ ↦ (c ξ).2 j) 0
        (by rw [map_zero]; exact (contDiffAt_pi.1 hc.contDiffAt_snd j).differentiableAt (by simp))
        (padMap (n + 1)).differentiableAt
    have hℓ : DifferentiableAt ℝ (fun η ↦ (c (padMap (n + 1) η)).1 0) 0 :=
      DifferentiableAt.comp (g := fun ξ ↦ (c ξ).1 0) 0
        (by rw [map_zero]; exact (hc.contDiffAt_fst 0).differentiableAt (by simp))
        (padMap (n + 1)).differentiableAt
    have hℓd : DifferentiableAt ℝ (fun η ↦ if i = Fin.last n then
        (c (padMap (n + 1) η)).1 0 * (c (padMap (n + 1) η)).1 0 else 0) 0 := by
      split_ifs
      exacts [hℓ.fun_mul hℓ, differentiableAt_const _]
    have hℓ₀ : fderiv ℝ (fun η ↦ if i = Fin.last n then
        (c (padMap (n + 1) η)).1 0 * (c (padMap (n + 1) η)).1 0 else 0) 0 = 0 := by
      split_ifs
      · rw [fderiv_fun_mul hℓ hℓ]
        simp [hc.apply_zero, hp]
      · simp
    rw [show (fderiv ℝ (fun η ↦ (restrictChart c η).2) 0 w) i =
        fderiv ℝ (fun η ↦ (restrictChart c η).2 i) 0 w from
      (DFunLike.congr_fun (fderiv_apply (differentiableAt_pi.2 fun i ↦ by
        simp only [snd_restrictChart]
        refine (hd _).fun_sub ?_
        split_ifs
        exacts [hℓ.fun_mul hℓ, differentiableAt_const _]) i) w).symm]
    simp only [snd_restrictChart]
    rw [fderiv_fun_sub (hd _) hℓd, hℓ₀, sub_zero,
      fderiv_comp_padMap (F := fun ξ ↦ (c ξ).2 i.succ)
        ((contDiffAt_pi.1 hc.contDiffAt_snd _).differentiableAt (by simp)),
      CobordismGeneral.fderiv_time hc, Fin.sum_univ_castSucc, Finset.sum_apply]
    simp only [padMap, LinearMap.coe_toContinuousLinearMap', padLast_last, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← wallLift_wallFrame_of_hasCollar h hp j]
    simp [padLast, wallLift_apply]

/-- **A chart of the wall extends along the collar to a frame chart.** -/
theorem isFrameChart_extendChart (h : HasCollar σ) (hp : p.1.1.1 0 = 0) {c₀ : ℝ}
    (hnorm : (Opens.value σ p).1 (Fin.last (n + 1)) = (Pi.single 0 c₀, 0))
    {c : Coord (n + 1) → Ambient (n + 1)}
    (hc : IsFrameChart (wallLift (n + 1) ⁻¹' fibre σ.family.total p.1.2) (wallPlace (n + 1) p.1.1)
      (wallFrame (Opens.value σ p).1) c) :
    IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (Opens.value σ p).1 (extendChart c₀ c) := by
  have hd : ∀ {F : Coord (n + 1) → ℝ}, DifferentiableAt ℝ F 0 → ∀ w,
      fderiv ℝ (fun ξ ↦ F (dropMap (n + 1) ξ)) 0 w = fderiv ℝ F 0 (dropMap (n + 1) w) :=
    fun {F} hF w ↦ by
    have hF' : HasFDerivAt F (fderiv ℝ F 0) (dropMap (n + 1) 0) := by simpa using hF.hasFDerivAt
    exact DFunLike.congr_fun (hF'.comp (0 : Coord (n + 2)) (dropMap (n + 1)).hasFDerivAt).fderiv w
  have hdrop := (dropMap (n + 1)).contDiff.contDiffAt (x := 0) (n := ∞)
  have hfst : ∀ j, ContDiffAt ℝ ∞ (fun ξ ↦ (c (dropMap (n + 1) ξ)).1 j) 0 := fun j ↦
    ContDiffAt.comp (g := fun η ↦ (c η).1 j) 0 (by rw [map_zero]; exact hc.contDiffAt_fst j) hdrop
  have hsnd : ∀ i, ContDiffAt ℝ ∞ (fun ξ ↦ (c (dropMap (n + 1) ξ)).2 i) 0 := fun i ↦
    ContDiffAt.comp (g := fun η ↦ (c η).2 i) 0
      (by rw [map_zero]; exact contDiffAt_pi.1 hc.contDiffAt_snd i) hdrop
  have hline : ContDiff ℝ ∞ fun ξ : Coord (n + 2) ↦ c₀ * ξ (Fin.last (n + 1)) := by fun_prop
  have happ : extendChart c₀ c 0 = p.1.1 := by
    refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)
    · rcases eq_or_ne j 0 with rfl | hj <;>
        simp [extendChart, hc.apply_zero, wallLift_wallPlace hp, *]
    · simp [extendChart, hc.apply_zero, wallLift_wallPlace hp]
  have hdiff : ∀ i, DifferentiableAt ℝ
      (fun ξ ↦ (wallLift (n + 1) (c (dropMap (n + 1) ξ))).2 i) 0 := fun i ↦ by
    induction i using Fin.cases with
    | zero => simpa [wallLift_apply] using (hfst 0).differentiableAt (by simp)
    | succ i => simpa [wallLift_apply] using (hsnd i).differentiableAt (by simp)
  refine
    { apply_zero := happ
      eventually_mem := ?_
      contDiffAt_fst := fun j ↦ ?_
      contDiffAt_snd := contDiffAt_pi.2 fun i ↦ ?_
      fderiv_fst := fun j w ↦ ?_
      fderiv_snd := fun w ↦ funext fun i ↦ ?_ }
  · have ht : Tendsto (extendChart c₀ c) (𝓝 0) (𝓝 p.1.1) := by
      have hcont : ContinuousAt (extendChart c₀ c) 0 := by
        have hcd : ContinuousAt (fun ξ ↦ wallLift (n + 1) (c (dropMap (n + 1) ξ))) 0 :=
          (wallLift (n + 1)).continuous.continuousAt.comp (hc.continuousAt.comp_of_eq
            (dropMap (n + 1)).continuous.continuousAt (map_zero _))
        exact ((hcd.fst.update 0 hline.continuous.continuousAt)).prodMk
          (hcd.snd.add (((continuous_single (Fin.last (n + 1))).comp
            (hline.continuous.pow 2)).continuousAt))
      simpa [ContinuousAt, happ] using hcont
    filter_upwards [(ht.prodMk_nhds (tendsto_const_nhds (x := p.1.2))).eventually
        (h.product p hp),
      ((dropMap (n + 1)).continuous.tendsto' 0 0 (map_zero _)).eventually hc.eventually_mem]
      with ξ hξ hmem
    refine hξ.2 ?_
    rw [collarShear_extendChart]
    exact hmem
  · rcases eq_or_ne j 0 with rfl | hj
    · simpa [extendChart] using hline.contDiffAt
    · simpa [extendChart, wallLift_apply, hj] using hfst j
  · simp only [extendChart, Pi.add_apply]
    refine ContDiffAt.add ?_ ?_
    · induction i using Fin.cases with
      | zero => simpa [wallLift_apply] using hfst 0
      | succ i => simpa [wallLift_apply] using hsnd i
    · rcases eq_or_ne i (Fin.last (n + 1)) with rfl | hi
      · simpa using (hline.pow 2).contDiffAt
      · simp [hi, contDiffAt_const]
  · rcases eq_or_ne j 0 with rfl | hj
    · have h₁ : HasFDerivAt (fun ξ : Coord (n + 2) ↦ c₀ * ξ (Fin.last (n + 1)))
          (c₀ • ContinuousLinearMap.proj (Fin.last (n + 1))) 0 :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) ↦ ℝ)
          (Fin.last (n + 1))).hasFDerivAt).const_mul c₀
      rw [show (fun ξ ↦ (extendChart c₀ c ξ).1 0) = fun ξ ↦ c₀ * ξ (Fin.last (n + 1)) from
        funext fun ξ ↦ by simp [extendChart], h₁.fderiv, Fin.sum_univ_castSucc]
      simp [h.frame_tangent p hp, hnorm]
      ring
    · rw [show (fun ξ ↦ (extendChart c₀ c ξ).1 j) = fun ξ ↦ (c (dropMap (n + 1) ξ)).1 j from
        funext fun ξ ↦ by simp [extendChart, wallLift_apply, hj],
        hd ((hc.contDiffAt_fst j).differentiableAt (by simp)), hc.fderiv_fst]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      rw [show ((Opens.value σ p).1 (Fin.last (n + 1))).1 j = 0 by rw [hnorm]; simp [hj],
        mul_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← wallLift_wallFrame_of_hasCollar h hp i]
      simp [dropMap, dropLast, wallLift_apply, hj]
  · have hsq : DifferentiableAt ℝ (fun ξ : Coord (n + 2) ↦
        (Pi.single (Fin.last (n + 1)) ((c₀ * ξ (Fin.last (n + 1))) ^ 2) : Coord (n + 2)) i) 0 := by
      rcases eq_or_ne i (Fin.last (n + 1)) with rfl | hi
      · simpa using (hline.pow 2).differentiable (by simp) 0
      · simp [hi]
    have hsq₀ : fderiv ℝ (fun ξ : Coord (n + 2) ↦
        (Pi.single (Fin.last (n + 1)) ((c₀ * ξ (Fin.last (n + 1))) ^ 2) : Coord (n + 2)) i) 0 = 0 :=
        by
      rcases eq_or_ne i (Fin.last (n + 1)) with rfl | hi
      · simp [pow_two, fderiv_fun_mul (hline.differentiable (by simp) 0)
          (hline.differentiable (by simp) 0)]
      · simp [hi]
    rw [show (fderiv ℝ (fun ξ ↦ (extendChart c₀ c ξ).2) 0 w) i =
        fderiv ℝ (fun ξ ↦ (extendChart c₀ c ξ).2 i) 0 w from
      (DFunLike.congr_fun (fderiv_apply (differentiableAt_pi.2 fun i ↦ by
        simp only [extendChart, Pi.add_apply]
        refine (hdiff i).add ?_
        rcases eq_or_ne i (Fin.last (n + 1)) with rfl | hi
        · simpa using (hline.pow 2).differentiable (by simp) 0
        · simp [hi]) i) w).symm]
    simp only [extendChart, Pi.add_apply]
    rw [fderiv_fun_add (hdiff i) hsq, hsq₀, add_zero, Finset.sum_apply, Fin.sum_univ_castSucc]
    simp only [hnorm, Pi.smul_apply, Pi.zero_apply, smul_zero, add_zero]
    induction i using Fin.cases with
    | zero =>
      simp only [wallLift_apply, Fin.cons_zero]
      rw [hd ((hc.contDiffAt_fst 0).differentiableAt (by simp)), hc.fderiv_fst]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← wallLift_wallFrame_of_hasCollar h hp i]
      simp [dropMap, dropLast, wallLift_apply]
    | succ i =>
      simp only [wallLift_apply, Fin.cons_succ]
      rw [hd ((contDiffAt_pi.1 hc.contDiffAt_snd i).differentiableAt (by simp)),
        CobordismGeneral.fderiv_time hc]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← wallLift_wallFrame_of_hasCollar h hp j]
      simp [dropMap, dropLast, wallLift_apply]

/-- A critical chart restricts to a critical one, with one positive direction fewer. -/
theorem isAddedDirection_restrictChart (h : HasCollar σ) (hp : p.1.1.1 0 = 0)
    {c : Coord (n + 2) → Ambient (n + 2)}
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (Opens.value σ p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last (n + 1))) 0 = 0)
    (hsplit : Relative.IsWallSplit (criticalData c (Opens.value σ p).2)) :
    fderiv ℝ (fun η ↦ (restrictChart c η).2 (Fin.last n)) 0 = 0 ∧
      IsAddedDirection (criticalData c (Opens.value σ p).2)
        (criticalData (restrictChart c) (wallLabel (Opens.value σ p).2)) := by
  set f : Coord (n + 2) → ℝ := fun ξ ↦ (c ξ).2 (Fin.last (n + 1)) with hf
  set ℓ : Coord (n + 1) → ℝ := fun η ↦ (c (padMap (n + 1) η)).1 0 with hℓ
  set g : Coord (n + 1) → ℝ := fun η ↦ (restrictChart c η).2 (Fin.last n) with hg
  have hc' := isFrameChart_restrictChart h hp hc
  have hgfun : ∀ η, g η + ℓ η * ℓ η = f (padMap (n + 1) η) := fun η ↦ by
    simp [g, f, ℓ, snd_restrictChart, Fin.succ_last]
  have hfc : ContDiffAt ℝ 2 f (padMap (n + 1) 0) := by
    rw [map_zero]
    exact (CobordismGeneral.contDiffAt_lastTime hc.contDiffAt_snd).of_le (by norm_num)
  have hpad : ContDiffAt ℝ 2 (padMap (n + 1) : Coord (n + 1) → Coord (n + 2)) 0 :=
    (padMap (n + 1)).contDiff.contDiffAt
  have hℓc' : ContDiffAt ℝ 2 ℓ 0 := ContDiffAt.comp (g := fun ξ ↦ (c ξ).1 0) 0 (by
    rw [map_zero]
    exact (hc.contDiffAt_fst 0).of_le (WithTop.coe_le_coe.2 le_top)) hpad
  have hℓ₀ : ℓ 0 = 0 := by simp [ℓ, hc.apply_zero, hp]
  have hdℓ : fderiv ℝ ℓ 0 = 0 := ContinuousLinearMap.ext fun w ↦ by
    rw [fderiv_comp_padMap (F := fun ξ ↦ (c ξ).1 0)
      ((hc.contDiffAt_fst 0).differentiableAt (by simp)), fderiv_fst_pad h hp hc]
    rfl
  have hgc : ContDiffAt ℝ 2 g 0 :=
    (CobordismGeneral.contDiffAt_lastTime hc'.contDiffAt_snd).of_le (by norm_num)
  have hgd : fderiv ℝ g 0 = 0 := by
    have hl := hℓc'.differentiableAt (by norm_num)
    have hsum : fderiv ℝ (fun η ↦ g η + ℓ η * ℓ η) 0 = fderiv ℝ g 0 := by
      rw [fderiv_fun_add (hgc.differentiableAt (by norm_num)) (hl.fun_mul hl),
        fderiv_fun_mul hl hl, hdℓ]
      simp
    rw [← hsum, show (fun η ↦ g η + ℓ η * ℓ η) = fun η ↦ f (padMap (n + 1) η) from funext hgfun]
    ext w
    rw [fderiv_comp_padMap
        ((CobordismGeneral.contDiffAt_lastTime hc.contDiffAt_snd).differentiableAt
      (by norm_num)), hcrit]
    rfl
  refine ⟨hgd,
    ⟨_, hsplit.2.1, (fderiv ℝ (fderiv ℝ g) 0).toLinearMap₁₂, fun v w ↦ ?_, fun v w ↦ ?_⟩,
    fun b ↦ ?_, fun i ↦ rfl⟩
  · rw [CobordismGeneral.criticalData_eq_ofJet hc'.contDiffAt_snd]
    rfl
  · -- the Hessians on the hyperplane agree
    have hhyp : ∀ u u', fderiv ℝ (fderiv ℝ f) 0 (padMap (n + 1) u) (padMap (n + 1) u') =
        fderiv ℝ (fderiv ℝ g) 0 u u' := fun u u' ↦ by
      have h₁ := Collar.fderiv_fderiv_comp_add_sq (τ := g) (ψ := id) hgc contDiffAt_id hℓc' hgd
        hℓ₀ u u'
      have h₂ := Collar.fderiv_fderiv_comp_add_sq (τ := f) (ψ := padMap (n + 1))
        (ℓ := fun _ ↦ (0 : ℝ)) hfc hpad contDiffAt_const (by rw [map_zero]; exact hcrit) rfl u u'
      simp only [id_eq, hgfun, hdℓ, fderiv_id, ContinuousLinearMap.coe_id', id_eq,
        zero_apply, mul_zero, add_zero] at h₁
      simp only [mul_zero, add_zero, fderiv_const_apply, ContinuousLinearMap.fderiv, map_zero,
        zero_apply] at h₂
      rw [← h₁, h₂]
    set D := fderiv ℝ (fderiv ℝ f) 0 with hD
    have hsymm : ∀ u u', D u u' = D u' u := CobordismGeneral.chartJet_symm hc.contDiffAt_snd
      (Opens.value σ p).2
    have hJ : ∀ u u', (criticalData c (Opens.value σ p).2).hessian u u' = D u u' := fun u u' ↦ by
      rw [CobordismGeneral.criticalData_eq_ofJet hc.contDiffAt_snd]
      rfl
    set e : Coord (n + 2) := Pi.single (Fin.last (n + 1)) 1 with he
    have hdec : ∀ u : Coord (n + 2), u =
        padMap (n + 1) (dropLast (n + 1) u) + u (Fin.last (n + 1)) • e := fun u ↦
      funext (Fin.lastCases (by simp [padMap, padLast, he]) fun i ↦ by
        simp [padMap, dropLast, padLast, he, (Fin.castSucc_lt_last i).ne])
    have horth : ∀ u : Coord (n + 1), D e (padMap (n + 1) u) = 0 := fun u ↦ by
      rw [← hJ]
      exact hsplit.1 _ (padLast_last u)
    rw [hJ, hJ]
    conv_lhs => rw [hdec v, hdec w]
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, horth, hsymm _ e, hhyp]
    rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]
    ring
  · show iteratedDeriv 3 (fun r : ℝ ↦ f (r • padMap (n + 1) b)) 0 =
      iteratedDeriv 3 (fun r : ℝ ↦ g (r • b)) 0
    have hl : ContDiffAt ℝ 3 (fun r : ℝ ↦ r • b) 0 := contDiffAt_id.smul contDiffAt_const
    have hg3 : ContDiffAt ℝ 3 (fun r : ℝ ↦ g (r • b)) 0 := ContDiffAt.comp (g := g) 0
      (by rw [zero_smul]; exact CobordismGeneral.contDiffAt_lastTime hc'.contDiffAt_snd) hl
    have hℓ3 : ContDiffAt ℝ 3 (fun r : ℝ ↦ ℓ (r • b)) 0 :=
      ContDiffAt.comp (g := fun ξ ↦ (c ξ).1 0) 0 (by
        simp only [zero_smul, map_zero]
        exact (hc.contDiffAt_fst 0).of_le (WithTop.coe_le_coe.2 le_top))
        ((padMap (n + 1)).contDiff.contDiffAt.comp 0 hl)
    have hline₁ : deriv (fun r : ℝ ↦ ℓ (r • b)) 0 = 0 := by
      have hd : HasFDerivAt ℓ (0 : Coord (n + 1) →L[ℝ] ℝ) ((0 : ℝ) • b) := by
        rw [zero_smul, ← hdℓ]
        exact (hℓc'.differentiableAt (by norm_num)).hasFDerivAt
      exact (hd.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const b)).deriv
    rw [show (fun r : ℝ ↦ f (r • padMap (n + 1) b)) =
        fun r ↦ g (r • b) + ℓ (r • b) * ℓ (r • b) from funext fun r ↦ by rw [hgfun, map_smul],
      iteratedDeriv_fun_add hg3 (hℓ3.mul hℓ3),
      iteratedDeriv_three_mul_self hℓ3 (by simp [hℓ₀]) hline₁, add_zero]

/-- **The data of a collared bordism at a point of its wall are those of the wall.** -/
theorem isCriticalIn_iff_of_hasCollar {d : CobordismLow.Local.Index (n + 2)}
    {l : SimplexCategoryᵒᵖ} {z : ((Opens.fieldBord (labelType (n + 2))).obj d).obj l}
    (hz : (collarSub (n + 1)).Mem z) (k : ℕ) (p : (CobordismGeneral.Generation.family z).total)
    (hp : p.1.1.1 0 = 0) :
    IsCriticalIn (CriticalData.IsInFiltration k)
        (z : StructuredFamily (fieldStructure (labelType (n + 2))) _ _ _) p ↔
      ∀ c, IsFrameChart (wallLift (n + 1) ⁻¹' fibre (CobordismGeneral.Generation.family z).total
          p.1.2) (wallPlace (n + 1) p.1.1) (wallFrame (Opens.value
            (z : StructuredFamily (fieldStructure (labelType (n + 2))) _ _ _) p).1) c →
        fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 →
          CriticalData.IsInFiltration k (criticalData c (wallLabel (Opens.value
            (z : StructuredFamily (fieldStructure (labelType (n + 2))) _ _ _) p).2)) := by
  have hσ : HasCollar (z : StructuredFamily (fieldStructure (labelType (n + 2))) _ _ _) := hz
  have hsplit := Collar.hasWallSplit_collarSub (n + 1) hz p hp
  obtain ⟨c₀, -, hnorm⟩ := hσ.frame_normal p hp
  constructor
  · intro hQ c hc hcrit
    have hext := isFrameChart_extendChart hσ hp hnorm hc
    have hcrit' : fderiv ℝ (fun ξ ↦ (extendChart c₀ c ξ).2 (Fin.last (n + 1))) 0 = 0 := by
      rw [CobordismGeneral.fderiv_time_eq_zero_iff hext]
      refine Fin.lastCases (by rw [hnorm]; rfl) fun i ↦ ?_
      rw [← wallLift_wallFrame_of_hasCollar hσ hp i, ← Fin.succ_last]
      simpa [wallLift_apply] using (CobordismGeneral.fderiv_time_eq_zero_iff hc _).1 hcrit i
    obtain ⟨-, hadd⟩ := isAddedDirection_restrictChart hσ hp hext hcrit'
      (hsplit _ hext hcrit')
    rw [restrictChart_extendChart] at hadd
    exact hadd.isInFiltration_iff.1 (hQ _ hext hcrit')
  · intro hQ c hc hcrit
    obtain ⟨hcrit', hadd⟩ := isAddedDirection_restrictChart hσ hp hc hcrit (hsplit c hc hcrit)
    exact hadd.isInFiltration_iff.2 (hQ _ (isFrameChart_restrictChart hσ hp hc) hcrit')

/-- **The collared filtration is that by the data of the wall, met with the bordisms with a
collar.** -/
theorem collarFiltration_eq (k : ℕ) :
    collarFiltration (n + 1) k = Local.Sub.inter (wallFiltration n k) (collarSub (n + 1)) :=
  le_antisymm
    (fun _ _ _ ⟨hcrit, hcol⟩ ↦ by
      have hw := isAdmissible_labelledWallSide_of_hasCollar hcol
      exact ⟨⟨fun p hp ↦
        ⟨hw.1 p hp, (isCriticalIn_iff_of_hasCollar hcol k p hp).1 (hcrit p hp)⟩, hw.2⟩, hcol⟩)
    fun _ _ _ ⟨hwall, hcol⟩ ↦
      ⟨fun p hp ↦ (isCriticalIn_iff_of_hasCollar hcol k p hp).2 (hwall.1 p hp).2, hcol⟩

/-- The collared filtration lies in that of the bordisms with a wall. -/
theorem collarFiltration_le_wallFiltration (k : ℕ) :
    collarFiltration (n + 1) k ≤ wallFiltration n k := by
  rw [collarFiltration_eq]
  exact fun _ _ _ h ↦ h.1

/-- **A standard collar costs nothing in the filtration.** The collared filtration is local in
that of the bordisms with a wall. -/
theorem isLocal_collarFiltration (k : ℕ) :
    Local.IsLocal (Local.Sub.homOfLE (collarFiltration_le_wallFiltration (n := n) k)) := by
  suffices ∀ {A : Local.Sub (Opens.fieldBord (labelType (n + 2)))}
      (_ : A = Local.Sub.inter (wallFiltration n k) (collarSub (n + 1)))
      (hle : A ≤ wallFiltration n k), Local.IsLocal (Local.Sub.homOfLE hle) from
    this (collarFiltration_eq k) _
  rintro A rfl hle
  exact isLocal_collar_wallDataSub
    (CobordismGeneral.Generation.isOpenCondition_isInFiltration (n := n) k)

end CobordismProgram.Folded
