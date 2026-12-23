/-
The system of curves of a pair of smooth families on the closed surface of a frame.
-/
import Canon.Bridge.Proofs.Heegaard.Smoothing
import Canon.Bridge.Proofs.Sutured.Nice.PlaneSurface
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Frame

/-!
# The system of a pair of smooth families

A pair of crossing smooth families on the closed surface of a frame is a transverse system of
curves, the first family being alpha.  Each curve is the core of an oriented band with the same
parameter, up to the factor `2π`.

## Main definitions

* `Sutured.Nice.pairSystem P w`: the system, with base points `w`.

## Main results

* `Sutured.Nice.isTransverse_pairSystem`, `Sutured.Nice.exists_pairFrame`.
-/

noncomputable section

open Set Filter Topology Function Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice
open FloerAnalysis.Cells
open scoped Manifold ContDiff Real

namespace Sutured.Nice

variable {M : Type*} {F : Frame M} {d k : ℕ} (P : CurvePair F.Closed d) (w : Fin k → F.Closed)

/-- The system of the two families: alpha is the first. -/
def pairSystem : CurveSystem F.Closed d k :=
  ⟨fun i => range (P.curve false i), fun i => range (P.curve true i), w⟩

/-- A path is the curve read along the exponential. -/
theorem range_path (c : Bool) (i : Fin d) : range (P.path c i) = range (P.curve c i) :=
  Surjective.range_comp Circle.exp_surjective _

/-- The curves of the family `a` of the system. -/
theorem circle_pairSystem (a : Bool) (i : Fin d) :
    (pairSystem P w).circle a i = range (P.curve (!a) i) := by
  cases a <;> rfl

/-- The alpha union is the first family. -/
theorem alphaUnion_pairSystem : (pairSystem P w).alphaUnion = P.union false := rfl

/-- The beta union is the second family. -/
theorem betaUnion_pairSystem : (pairSystem P w).betaUnion = P.union true := rfl

/-- The complement is the set off both families. -/
theorem complement_pairSystem : (pairSystem P w).complement = P.off := by
  ext q
  rw [P.mem_off_iff, Bool.forall_bool]
  exact not_or

/-- The velocity of a curve read in the plane, with the parameter of period one. -/
theorem hasDerivAt_turn (c : Bool) (i : Fin d) (t : ℝ) :
    HasDerivAt (fun u => Frame.toPlane (chartAt ℂ (P.path c i (2 * π * t))
        (P.path c i (2 * π * u))))
      (Frame.toPlane ((2 * π) • HeegaardFloer.velocity (P.curve c i) (Circle.exp (2 * π * t))))
      t := by
  have h := HeegaardFloer.CurveFamily.hasDerivAt_velocity ((P.isCurveFamily c).contMDiff i)
    (2 * π * t)
  have h2 := h.scomp t ((hasDerivAt_id' t).const_mul (2 * π))
  rw [mul_one] at h2
  exact (Frame.toPlane : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp_hasDerivAt t h2

variable (hsm : ∀ c i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (P.path c i))
include hsm

/-- The parameters of period one are smooth. -/
theorem contMDiff_turn (c : Bool) (i : Fin d) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun t => P.path c i (2 * π * t) :=
  Frame.contMDiff_plane F ((hsm c i).comp (contDiff_const.mul contDiff_id).contMDiff)

/-- The differential of a parameter of period one. -/
theorem mfderiv_turn (c : Bool) (i : Fin d) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun u => P.path c i (2 * π * u)) t (1 : ℝ) =
      Frame.toPlane ((2 * π) • HeegaardFloer.velocity (P.curve c i) (Circle.exp (2 * π * t))) := by
  rw [((contMDiff_turn P hsm c i).mdifferentiableAt (by simp)).mfderiv]
  simp only [mfld_simps, fderivWithin_univ]
  exact (DFunLike.congr_fun (hasDerivAt_turn P c i t).hasFDerivAt.fderiv 1).trans (one_smul ℝ _)

/-- The curve with the parameter of period one. -/
def turnCurve (c : Bool) (i : Fin d) : Canon.SimpleClosedCurve (𝓡 2) F.Closed where
  toFun t := P.path c i (2 * π * t)
  contMDiff_toFun := contMDiff_turn P hsm c i
  periodic t := P.path_congr (by simp [mul_add, Circle.exp_add])
  injective_mod s t h := by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (P.eq_of_path_eq h).2
    exact ⟨-n, mul_left_cancel₀ Real.two_pi_pos.ne' (by push_cast; linarith)⟩
  immersion t h := (P.isCurveFamily c).velocity_ne_zero i (Circle.exp (2 * π * t)) <| by
    rw [mfderiv_turn P hsm c i t] at h
    have h' := Frame.toPlane.injective (h.trans Frame.toPlane.map_zero.symm)
    exact (smul_eq_zero.1 h').resolve_left Real.two_pi_pos.ne'

/-- A band with a curve as its core, positively oriented. -/
theorem exists_pairBand (c : Bool) (i : Fin d) :
    ∃ e, IsOrientedBand F.orientation e ∧ ∀ t, e (t, (0 : ℝ)) = P.path c i (2 * π * t) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨e, he, hcore, hpos⟩ := (turnCurve P hsm c i).exists_band F.orientation pairOrientation
  exact ⟨e, ⟨he, hpos⟩, hcore⟩

/-- Near each point of a curve there is a smooth coordinate that vanishes exactly on its family,
whose differential kills exactly the velocity. -/
theorem exists_height (c : Bool) (i : Fin d) (t : ℝ) :
    ∃ h : F.Closed → ℝ,
      (∀ᶠ z in 𝓝 (P.path c i (2 * π * t)), ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ h z ∧
        (z ∈ P.union c ↔ h z = 0)) ∧
      ∀ v : EuclideanSpace ℝ (Fin 2),
        mfderiv (𝓡 2) 𝓘(ℝ, ℝ) h (P.path c i (2 * π * t)) v = (0 : ℝ) →
          ∃ x : ℝ, v = x • Frame.toPlane
            ((2 * π) • HeegaardFloer.velocity (P.curve c i) (Circle.exp (2 * π * t))) := by
  obtain ⟨e, ⟨he, -⟩, hcore⟩ := exists_pairBand P hsm c i
  obtain ⟨Φ, hΦt, hΦe⟩ := he.isLocalDiffeomorph (t, (0 : ℝ))
  set p := P.path c i (2 * π * t)
  have hp : Φ (t, 0) = p := ((hΦe hΦt).symm).trans (hcore t)
  have hpt : p ∈ Φ.target := hp ▸ Φ.map_source hΦt
  have hinv : Φ.symm p = (t, 0) := hp ▸ Φ.left_inv' hΦt
  refine ⟨fun z => (Φ.symm z).2, ?_, fun v hv => ?_⟩
  · obtain ⟨N, hN, harc⟩ := P.exists_nhd_arc c i (2 * π * t) one_pos
    filter_upwards [Φ.open_target.mem_nhds hpt, hN] with z hz hzN
    refine ⟨(contDiff_snd.contMDiff.contMDiffAt.comp z
      (Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.open_target.mem_nhds hz))), ?_, fun h => ?_⟩
    · intro hu
      obtain ⟨u, -, hz'⟩ := harc z ⟨hzN, hu⟩
      have h1 : e (Φ.symm z) = e ((2 * π * t + u) / (2 * π), 0) := by
        rw [hcore, mul_div_cancel₀ _ Real.two_pi_pos.ne', ← hz']
        exact (hΦe (Φ.map_target' hz)).trans (Φ.right_inv' hz)
      exact (he.injective_mod _ _ h1).1
    · have h1 : z = e (Φ.symm z) :=
        ((hΦe (Φ.map_target' hz)).trans (Φ.right_inv' hz)).symm
      rw [h1, show Φ.symm z = ((Φ.symm z).1, 0) from Prod.ext rfl h, hcore]
      exact P.path_mem_union c i _
  · -- the kernel is spanned by the image of the first axis
    have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) Φ.symm p :=
      Φ.symm.mdifferentiableAt (by simp) hpt
    have hed : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (t, 0) :=
      he.contMDiff.mdifferentiableAt (by simp)
    set y : ℝ × ℝ := mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) Φ.symm p v with hy
    have hy2 : y.2 = 0 := by
      have hc := mfderiv_comp p ((contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
        (n := ∞)).contMDiff.mdifferentiableAt (by simp)) hd
      rw [show mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun z => (Φ.symm z).2) p = _ from hc, mfderiv_eq_fderiv,
        fderiv_snd] at hv
      exact hv
    have hid : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (t, 0) y = v := by
      have hev : (e ∘ Φ.symm) =ᶠ[𝓝 p] id := by
        filter_upwards [Φ.open_target.mem_nhds hpt] with z hz
        exact (hΦe (Φ.map_target' hz)).trans (Φ.right_inv' hz)
      have hgen : ∀ q, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q → Φ.symm p = q →
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q y = v := by
        rintro q hq rfl
        have hc := (hev.mfderiv_eq (I := 𝓡 2) (I' := 𝓡 2)).symm.trans (mfderiv_comp p hq hd)
        rw [mfderiv_id] at hc
        exact (congrArg (fun A => A v) hc).symm
      exact hgen _ hed hinv
    refine ⟨y.1, ?_⟩
    have hline : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun u => e (u, (0 : ℝ))) t (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (t, 0) ((1 : ℝ), (0 : ℝ)) := by
      have hl : HasFDerivAt (fun u : ℝ => (u, (0 : ℝ)))
          (ContinuousLinearMap.toSpanSingleton ℝ ((1 : ℝ), (0 : ℝ))) t :=
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : ℝ))).hasFDerivAt
      refine (mfderiv_comp_apply t hed hl.differentiableAt.mdifferentiableAt (1 : ℝ)).trans
        (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (t, 0)) ?_)
      rw [mfderiv_eq_fderiv, hl.fderiv]
      exact one_smul ℝ _
    rw [show (fun u => e (u, (0 : ℝ))) = fun u => P.path c i (2 * π * u) from funext hcore] at hline
    have hw := (mfderiv_turn P hsm c i t).symm.trans hline
    have hy' : y = y.1 • ((1 : ℝ), (0 : ℝ)) := Prod.ext (by simp) (by simp [hy2])
    set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (t, 0)
    have hv' : L y = v := hid
    rw [hy', map_smul] at hv'
    exact hv'.symm.trans (congrArg (y.1 • ·) hw.symm)

/-- The system is transverse. -/
theorem isTransverse_pairSystem : (pairSystem P w).IsTransverse F.orientation := by
  intro p hp
  obtain ⟨i, θ, hθ⟩ := P.exists_path_eq (hp.1 : p ∈ P.union false)
  obtain ⟨j, φ, hφ⟩ := P.exists_path_eq (hp.2 : p ∈ P.union true)
  have hi : P.path false i (2 * π * (θ / (2 * π))) = p := by
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hθ]
  have hj : P.path true j (2 * π * (φ / (2 * π))) = p := by
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hφ]
  obtain ⟨hA, hA', hAv⟩ := exists_height P hsm false i (θ / (2 * π))
  obtain ⟨hB, hB', hBv⟩ := exists_height P hsm true j (φ / (2 * π))
  rw [hi] at hA' hAv
  rw [hj] at hB' hBv
  set f : F.Closed → EuclideanSpace ℝ (Fin 2) := fun z => !₂[hB z, hA z] with hfdef
  have hsmf : ∀ᶠ z in 𝓝 p, ContMDiffAt (𝓡 2) (𝓡 2) ∞ f z := by
    filter_upwards [hA', hB'] with z h1 h2
    exact (pairEquiv.symm.contDiff.contMDiff.contMDiffAt (x := (hB z, hA z))).comp z
      (h2.1.prodMk_space h1.1) |>.congr_of_eventuallyEq <| .of_forall fun q =>
        pairEquiv.injective (by simp [f, pairEquiv])
  have hbij : Bijective (mfderiv (𝓡 2) (𝓡 2) f p) := by
    set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) f p
    have h : Injective D → Surjective D := D.toLinearMap.injective_iff_surjective.1
    suffices hinj : ∀ v : EuclideanSpace ℝ (Fin 2), mfderiv (𝓡 2) (𝓡 2) f p v = 0 → v = 0 by
      have hi' : Injective D := (injective_iff_map_eq_zero _).2 hinj
      exact ⟨hi', h hi'⟩
    intro v hv
    have hk : ∀ l, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun z => f z l) p v = (0 : ℝ) := fun l => by
      rw [show (fun z => f z l) = EuclideanSpace.proj l ∘ f from rfl,
        mfderiv_comp p (EuclideanSpace.proj l).differentiableAt.mdifferentiableAt
          (hsmf.self_of_nhds.mdifferentiableAt (by simp))]
      show mfderiv (𝓡 2) 𝓘(ℝ, ℝ) _ (f p) (mfderiv (𝓡 2) (𝓡 2) f p v) = (0 : ℝ)
      rw [hv]
      exact map_zero _
    obtain ⟨x, hx⟩ := hAv v (by have := hk 1; simp [f] at this; exact this)
    obtain ⟨y, hy⟩ := hBv v (by have := hk 0; simp [f] at this; exact this)
    set VA := HeegaardFloer.velocity (P.curve false i) (Circle.exp (2 * π * (θ / (2 * π))))
    set VB := HeegaardFloer.velocity (P.curve true j) (Circle.exp (2 * π * (φ / (2 * π))))
    have hind : (starRingEnd ℂ VA * VB).im ≠ 0 := P.crosses _ _ _ _ (hi.trans hj.symm)
    have he : x • ((2 * π) • VA) = y • ((2 * π) • VB) := by
      apply Frame.toPlane.injective
      rw [map_smul Frame.toPlane x, map_smul Frame.toPlane y, ← hx, ← hy]
    have hx0 : x = 0 := by
      by_contra hx0
      refine hind ?_
      have hAB : VA = (y / x) • VB := by
        have h := congrArg (fun V : ℂ => (x * (2 * π))⁻¹ • V) he
        simp only [smul_smul] at h
        rw [inv_mul_cancel₀ (by positivity), one_smul] at h
        rw [h]; congr 1; field_simp
      rw [hAB, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc,
        ← Complex.normSq_eq_conj_mul_self]
      simp
    rw [hx, hx0, zero_smul]
  obtain ⟨c, hc, hpc, hzero⟩ := Bridge.exists_isPositiveChart_axes F.orientation hsmf hbij
  have hcp : c p = 0 := by
    have h0 : hA p = 0 := hA'.self_of_nhds.2.1 (hi ▸ P.path_mem_union false i _)
    have h1 : hB p = 0 := hB'.self_of_nhds.2.1 (hj ▸ P.path_mem_union true j _)
    ext l
    refine (hzero p hpc l).2 ?_
    fin_cases l <;> simp [f, h0, h1]
  refine CurveSystem.nonempty_crossingChart hc hpc hcp ?_ ?_
  · filter_upwards [hA', c.open_source.mem_nhds hpc] with z hz hzs
    exact hz.2.trans ((by simp [f]) : hA z = 0 ↔ f z 1 = 0) |>.trans (hzero z hzs 1).symm
  · filter_upwards [hB', c.open_source.mem_nhds hpc] with z hz hzs
    exact hz.2.trans ((by simp [f]) : hB z = 0 ↔ f z 0 = 0) |>.trans (hzero z hzs 0).symm

/-- A frame of the system whose cores are the paths. -/
theorem exists_pairFrame : ∃ G : (pairSystem P w).CurveFrame F.orientation,
    ∀ a i t, G.core a i t = P.path (!a) i (2 * π * t) := by
  choose e he hcore using fun a i => exists_pairBand P hsm (!a) i
  refine ⟨⟨isTransverse_pairSystem P w hsm, e, he, fun a i => ?_, fun a i j hij => ?_⟩, hcore⟩
  · rw [funext (hcore a i), circle_pairSystem, ← range_path]
    exact Surjective.range_comp (f := fun t : ℝ => 2 * π * t)
      (mul_left_surjective₀ Real.two_pi_pos.ne') (P.path (!a) i)
  · simp only [Function.onFun, circle_pairSystem]
    exact (P.isCurveFamily _).disjoint hij

end Sutured.Nice
