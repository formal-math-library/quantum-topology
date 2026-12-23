import Canon.CobordismGeneral.Sites.Proofs.Patches.Basic
import Canon.CobordismProgram.Wall.Proofs.Collar.Centres
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Tangency to the collar gives the collar

The points moved along the standard collar from a point with first position `y` have velocity
`collarVec (y + t)` at the time `t`.  When near a point of the wall this velocity is tangent to
a family of one patch, the moved points stay in the family, so the family is the product of the
wall with the collar there.

## Main definitions

* `CobordismProgram.Transfer.collarMove n x t`: the point moved along the collar.

## Main results

* `CobordismProgram.Transfer.eventually_collarMove_mem`: moved points stay for a short time.
* `CobordismProgram.Transfer.eventually_product_of_tangent`: the product near the wall.
* `CobordismProgram.Transfer.hasCollar_of_tangent`: the standard collar.
-/

open Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismGeneral (labelType)
open CobordismGeneral.Generation (Coord)
open CobordismGeneral.Sites (IsPatchOf)
open CobordismProgram.Collar (collarShear collarVec collarShear_add)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Transfer

variable {n : ℕ}

/-- A point moved along the collar. -/
def collarMove (n : ℕ) (x : Bordism.Ambient (n + 1)) (t : ℝ) : Bordism.Ambient (n + 1) :=
  x + ((Pi.single 0 t, Pi.single (Fin.last n) (2 * x.1 0 * t + t ^ 2)) : Bordism.Ambient (n + 1))

/-- Its first position. -/
@[simp]
theorem collarMove_fst_zero (x : Bordism.Ambient (n + 1)) (t : ℝ) :
    (collarMove n x t).1 0 = x.1 0 + t := by
  simp [collarMove]

/-- Moves add. -/
theorem collarMove_collarMove (x : Bordism.Ambient (n + 1)) (a b : ℝ) :
    collarMove n (collarMove n x a) b = collarMove n x (a + b) := by
  conv_lhs => rw [collarMove, collarMove_fst_zero]
  simp only [collarMove, add_assoc, Prod.mk_add_mk, ← Pi.single_add]
  congr 3
  ring

/-- A point is its sheared point moved by its first position. -/
theorem collarMove_collarShear (x : Bordism.Ambient (n + 1)) :
    collarMove n (collarShear n x) (x.1 0) = x := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)
  · rcases eq_or_ne j 0 with rfl | hj
    · simp [collarMove, collarShear]
    · simp [collarMove, collarShear, hj]
  · rcases eq_or_ne i (Fin.last n) with rfl | hi
    · simp [collarMove, collarShear]
    · simp [collarMove, collarShear, hi]

/-- The move is continuous in the point and the time. -/
theorem continuous_collarMove :
    Continuous fun z : Bordism.Ambient (n + 1) × ℝ ↦ collarMove n z.1 z.2 := by
  refine continuous_fst.add (((continuous_single (A := fun _ : ℕ ↦ ℝ) 0).comp
    continuous_snd).prodMk
      ((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).comp ?_))
  fun_prop

variable {N m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k a}
  {dom : Set (Coord (n + 1) × Canon.TopologicalSimplex a.len)}
  {φ : Coord (n + 1) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord (n + 1)}
  (h : IsPatchOf σ.family.total univ dom φ) {O : Set (Point (n + 1) a.len)} (hO : IsOpen O)
  (htan : ∀ z ∈ O, z ∈ σ.family.total →
    collarVec n (z.1.1 0) ∈ verticalTangent σ.family.total z)
include h hO htan

/-- **Moved points stay for a short time.** -/
theorem eventually_collarMove_mem {q : Coord (n + 1) × Canon.TopologicalSimplex a.len}
    (hq : q ∈ dom) (hqO : inclPoint N (φ q, q.2) ∈ O) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      ((collarMove n (inclLinear (n + 1) N (φ q)) t, q.2) : Point (n + 1) a.len) ∈
        σ.family.total := by
  obtain ⟨u, s⟩ := q
  let ι := inclLinear (n + 1) N
  let π := projLinear (n + 1) N
  let x₀ : (Fin N → ℝ) × Coord (n + 1) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Coord (n + 1)))).comp ι
  let A := fibreDeriv φ (u, s)
  have htan' : ∀ x, (x, s) ∈ dom → inclPoint N (φ (x, s), s) ∈ O →
      ∃ e, ι (fibreDeriv φ (x, s) e) = collarVec n (x₀ (φ (x, s))) := fun x hx hxO ↦ by
    have ht := htan _ hxO (h.mem_inter hx).2
    rw [h.verticalTangent_eq (q := (x, s)) hx] at ht
    obtain ⟨_, ⟨e, rfl⟩, he⟩ := ht
    refine ⟨e, he.trans ?_⟩
    simp [x₀, ι, inclPoint_eq]
  obtain ⟨e₀, he₀⟩ := htan' u hq hqO
  -- the first position is a coordinate of a left inverse of the derivative
  obtain ⟨L₀, hL₀⟩ := A.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (h.injective_fibreDeriv _ hq))
  have hdx : x₀ (A e₀) = 1 := by
    change (ι (A e₀)).1 0 = 1
    rw [he₀]
    simp [collarVec]
  let L : (Fin N → ℝ) × Coord (n + 1) →L[ℝ] Coord (n + 1) :=
    L₀.toContinuousLinearMap + (x₀ - (x₀.comp A).comp L₀.toContinuousLinearMap).smulRight e₀
  have hL : ∀ v, L (A v) = v := fun v ↦ by
    have e : L₀ (A v) = v := DFunLike.congr_fun hL₀ v
    simp [L, e]
  have hx₀ : ∀ z, x₀ (A (L z)) = x₀ z := fun z ↦ by
    simp [L, hdx]
  let f : Coord (n + 1) → Coord (n + 1) := fun w ↦ L (φ (w, s))
  have hf : ContDiffAt ℝ ∞ f u := L.contDiff.contDiffAt.comp u (h.smooth.1 (u, s) hq)
  have hf' : HasFDerivAt f
      (ContinuousLinearEquiv.refl ℝ (Coord (n + 1)) : Coord (n + 1) →L[ℝ] Coord (n + 1)) u :=
    (L.hasFDerivAt.comp u (h.smooth.hasFDerivAt (q := (u, s)) hq)).congr_fderiv
      (ContinuousLinearMap.ext hL)
  set inv := hf.localInverse hf' (by simp) with hinv
  have hinvu : inv (f u) = u := hf.localInverse_apply_image hf' (by simp)
  have hinvd : ContDiffAt ℝ ∞ inv (f u) := hf.to_localInverse hf' (by simp)
  have hstrict := hf.hasStrictFDerivAt' hf' (by simp)
  -- the curve in the coordinates
  let V := π (collarVec n (x₀ (φ (u, s))))
  let W := π ((0, Pi.single (Fin.last n) 1) : Bordism.Ambient (n + 1))
  let γ : ℝ → (Fin N → ℝ) × Coord (n + 1) := fun t ↦ φ (u, s) + t • V + t ^ 2 • W
  have hVW : ι V = collarVec n (x₀ (φ (u, s))) ∧
      ι W = ((0, Pi.single (Fin.last n) 1) : Bordism.Ambient (n + 1)) := by
    refine ⟨?_, Prod.ext (funext fun j ↦ ?_) rfl⟩
    · change ι (π _) = _
      rw [← he₀]
      exact congrArg ι (projLinear_inclLinear _)
    · simp only [ι, W, π, projLinear, inclLinear]
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_pi', Pi.zero_apply]
      split_ifs <;> simp
  have hγ : ∀ t, ι (γ t) = collarMove n (ι (φ (u, s))) t := fun t ↦ by
    simp only [γ, map_add, map_smul, hVW.1, hVW.2, collarMove, collarVec, add_assoc]
    congr 1
    refine Prod.ext ?_ ?_
    · simp [← Pi.single_smul', mul_one]
    · change t • Pi.single (Fin.last n) (2 * x₀ (φ (u, s))) + t ^ 2 • Pi.single (Fin.last n) 1 = _
      rw [← Pi.single_smul', ← Pi.single_smul', ← Pi.single_add]
      congr 1
      simp [x₀, ι]
      ring
  have hγ0 : ∀ t, x₀ (γ t) = x₀ (φ (u, s)) + t := fun t ↦ by
    change (ι (γ t)).1 0 = _
    rw [hγ, collarMove_fst_zero]
    rfl
  have hγd : ∀ t, HasDerivAt γ (V + (2 * t) • W) t := fun t ↦ by
    have h₁ := ((hasDerivAt_id t).smul_const V).const_add (φ (u, s))
    have h₂ := (hasDerivAt_pow 2 t).smul_const W
    exact (h₁.add h₂).congr_deriv (by simp)
  have hVt : ∀ t, ι (V + (2 * t) • W) = collarVec n (x₀ (γ t)) := fun t ↦ by
    rw [map_add, map_smul, hVW.1, hVW.2, hγ0]
    refine Prod.ext (by simp [collarVec]) ?_
    change Pi.single (Fin.last n) _ + (2 * t) • Pi.single (Fin.last n) 1 = _
    rw [← Pi.single_smul', ← Pi.single_add]
    congr 1
    simp
    ring
  let ψ : ℝ → Coord (n + 1) := fun t ↦ inv (L (γ t))
  have hψ0 : ψ 0 = u := by simp only [ψ, γ]; simpa [f] using hinvu
  have hLγ : ContinuousAt (fun t ↦ L (γ t)) 0 := (L.continuous.comp (by fun_prop)).continuousAt
  have hLγ0 : L (γ 0) = f u := by simp [γ, f]
  have hψc : Tendsto ψ (𝓝 0) (𝓝 u) := by
    have := (hinvd.continuousAt.comp_of_eq hLγ hLγ0).tendsto
    rwa [comp_apply, hLγ0, hinvu] at this
  have hpt : ContinuousAt (fun w ↦ inclPoint N (φ (w, s), s)) u :=
    (continuous_inclPoint N).continuousAt.comp
      ((h.smooth.1 (u, s) hq).continuousAt.prodMk continuousAt_const)
  have hgood : ∀ᶠ w in 𝓝 u, (w, s) ∈ dom ∧ inclPoint N (φ (w, s), s) ∈ O ∧
      (∀ᶠ w' in 𝓝 w, inv (f w') = w') ∧
      DifferentiableAt ℝ inv (f w) := by
    filter_upwards [(Continuous.prodMk_left s).continuousAt.eventually (h.isOpen.mem_nhds hq),
      hpt.eventually (hO.mem_nhds hqO), hstrict.eventually_left_inverse.eventually_nhds,
      hf.continuousAt.eventually ((hinvd.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually
        (by simp))] with w h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄.differentiableAt (by simp)⟩
  have hright : ∀ᶠ t in 𝓝 (0 : ℝ), f (ψ t) = L (γ t) := by
    have := hstrict.eventually_right_inverse
    rw [← hLγ0] at this
    exact hLγ.eventually this
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 ((hψc.eventually hgood).and hright)
  refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun t ht ↦ ?_⟩
  have key : ∀ y ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (fun t ↦ φ (ψ t, s) - γ t) 0 y := fun y hy ↦ by
    obtain ⟨⟨hd, hyO, hleft, hinvy⟩, hr⟩ := hball hy
    obtain ⟨e, he⟩ := htan' _ hd hyO
    have hLy : x₀ (φ (ψ y, s)) = x₀ (γ y) := by
      rw [← hx₀ (φ (ψ y, s)), ← hx₀ (γ y)]
      exact congrArg (fun v ↦ x₀ (A v)) hr
    have hev : fibreDeriv φ (ψ y, s) e = V + (2 * y) • W :=
      LeftInverse.injective projLinear_inclLinear (by rw [hVt, ← hLy]; exact he)
    have hφd := h.smooth.hasFDerivAt (q := (ψ y, s)) hd
    have hfd : HasFDerivAt f (L.comp (fibreDeriv φ (ψ y, s))) (ψ y) :=
      L.hasFDerivAt.comp (ψ y) hφd
    have hid : (fderiv ℝ inv (f (ψ y))).comp (L.comp (fibreDeriv φ (ψ y, s))) =
        ContinuousLinearMap.id ℝ (Coord (n + 1)) :=
      (hinvy.hasFDerivAt.comp (ψ y) hfd).unique ((hasFDerivAt_id (ψ y)).congr_of_eventuallyEq
        hleft)
    have hψd : HasDerivAt ψ e y := by
      refine ((hr ▸ hinvy).hasFDerivAt.comp_hasDerivAt y
        (L.hasFDerivAt.comp_hasDerivAt y (hγd y))).congr_deriv ?_
      rw [← hr, ← hev]
      exact DFunLike.congr_fun hid e
    have := (hφd.comp_hasDerivAt y hψd).sub (hγd y)
    rwa [hev, sub_self] at this
  have hconst : φ (ψ t, s) - γ t = φ (ψ 0, s) - γ 0 :=
    Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_ball (0 : ℝ) δ)
      (fun y hy ↦ (key y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hy,
          (key y hy).hasFDerivAt.fderiv]
        exact ContinuousLinearMap.ext fun v ↦ by simp)
      (Metric.mem_ball.2 ht) (Metric.mem_ball_self hδ)
  have h0 : φ (ψ t, s) = γ t := sub_eq_zero.1 (hconst.trans (by rw [hψ0]; simp [γ]))
  have hmem := (h.mem_inter (hball ht).1.1).2
  rw [inclPoint_eq, h0] at hmem
  rwa [← hγ t]

/-- **Where the velocity is tangent the family is the product with the collar.** -/
theorem eventually_product_of_tangent {p : σ.family.total} (hp : p.1.1.1 0 = 0)
    (hpO : p.1 ∈ O) :
    ∀ᶠ z in 𝓝 (p : Point (n + 1) a.len),
      z ∈ σ.family.total ↔ (collarShear n z.1, z.2) ∈ σ.family.total := by
  set U : Set (Point (n + 1) a.len) := O ∩ timeParam ⁻¹' σ.family.intervals.box
  have hU : U ∈ 𝓝 p.1 := inter_mem (hO.mem_nhds hpO)
    (continuous_timeParam.continuousAt.preimage_mem_nhds
      (σ.family.intervals.isOpen_box.mem_nhds (σ.family.isBordismFamily_total.mem_box _ p.2)))
  let H : Point (n + 1) a.len × ℝ → Point (n + 1) a.len := fun w ↦
    (collarMove n (collarShear n w.1.1) (w.2 * w.1.1.1 0), w.1.2)
  have hH : Continuous H :=
    (continuous_collarMove.comp (((Collar.continuous_collarShear n).comp
      (continuous_fst.comp continuous_fst)).prodMk (by fun_prop))).prodMk (by fun_prop)
  have hHp : ∀ t, H (p.1, t) = p.1 := fun t ↦ by
    refine Prod.ext ?_ rfl
    simp only [H, Collar.collarShear_of_eq_zero _ hp, hp, mul_zero]
    simp [collarMove]
  have hev : ∀ᶠ z in 𝓝 p.1, ∀ t ∈ Icc (0 : ℝ) 1, H (z, t) ∈ U :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ ↦
      hH.continuousAt.eventually (by rw [hHp]; exact hU)
  filter_upwards [hev] with z hz
  let c : ℝ → Point (n + 1) a.len := fun t ↦ H (z, t)
  have hc : Continuous c := hH.comp (Continuous.prodMk_right z)
  have hc0 : c 0 = (collarShear n z.1, z.2) := by simp [c, H, collarMove]
  have hc1 : c 1 = z := by simp [c, H, collarMove_collarShear]
  set S : Set (Icc (0 : ℝ) 1) := {t | c t ∈ σ.family.total}
  have hSo : IsOpen S := isOpen_iff_mem_nhds.2 fun t ht ↦ by
    obtain ⟨q, hq, hqe⟩ : c t ∈ (fun q ↦ inclPoint N (φ q, q.2)) '' dom := by
      rw [h.image_eq]
      exact ⟨trivial, ht⟩
    dsimp only at hqe
    have hev' := eventually_collarMove_mem h hO htan hq (by rw [hqe]; exact (hz t t.2).1)
    have hcont : Tendsto (fun t' : Icc (0 : ℝ) 1 ↦ ((t' : ℝ) - t) * z.1.1 0) (𝓝 t) (𝓝 0) := by
      refine Continuous.tendsto' (by fun_prop) _ _ ?_
      simp
    filter_upwards [hcont.eventually hev'] with t' ht'
    rw [inclPoint_eq] at hqe
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hqe
    dsimp only at h₁ h₂
    rw [h₁, h₂] at ht'
    simp only [c, H, collarMove_collarMove] at ht' ⊢
    change ((collarMove n _ ((t' : ℝ) * z.1.1 0), z.2) : Point (n + 1) a.len) ∈ σ.family.total
    convert ht' using 4
    ring
  have hSc : IsClosed S := isClosed_of_closure_subset fun t ht ↦
    σ.family.isBordismFamily_total.isClosed _
      ((hc.comp continuous_subtype_val).continuousAt.continuousWithinAt.mem_closure ht fun _ h ↦ h)
      (hz t t.2).2
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  constructor <;> intro hm
  · have := IsClopen.eq_univ ⟨hSc, hSo⟩ ⟨⟨1, right_mem_Icc.2 zero_le_one⟩, by
      change c 1 ∈ σ.family.total
      rwa [hc1]⟩
    have h0 : c 0 ∈ σ.family.total :=
      (this.ge (mem_univ (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)) :)
    rwa [hc0] at h0
  · have := IsClopen.eq_univ ⟨hSc, hSo⟩ ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, by
      change c 0 ∈ σ.family.total
      rwa [hc0]⟩
    have h1 : c 1 ∈ σ.family.total :=
      (this.ge (mem_univ (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)) :)
    rwa [hc1] at h1

omit hO htan in
/-- **A standard collar from tangency.** A family of one patch has a standard collar when the
velocity is tangent near the wall and the frame is in place on the wall. -/
theorem hasCollar_of_tangent
    (htan : ∀ p : σ.family.total, p.1.1.1 0 = 0 → ∀ᶠ z in 𝓝 (p : Point (n + 1) a.len),
      z ∈ σ.family.total → collarVec n (z.1.1 0) ∈ verticalTangent σ.family.total z)
    (hfirst : ∀ p : σ.family.total, p.1.1.1 0 = 0 →
      ∀ i : Fin n, ((Opens.value σ p).1 i.castSucc).1 0 = 0)
    (hlast : ∀ p : σ.family.total, p.1.1.1 0 = 0 →
      ∃ c > 0, (Opens.value σ p).1 (Fin.last n) = (Pi.single 0 c, 0)) :
    Collar.HasCollar σ where
  frame_tangent := hfirst
  frame_normal := hlast
  product p hp := by
    obtain ⟨O, hO', hOo, hpO⟩ := eventually_nhds_iff.1 (htan p hp)
    exact eventually_product_of_tangent h hOo hO' hp hpO

end CobordismProgram.Transfer
