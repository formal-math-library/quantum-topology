/-
A Seifert fibration is a product over a punctured plane of regular points.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.RegularBand
import Canon.Bridge.Proofs.Manifold.OrientationLoop
import Canon.Lemmas.Topology.CircleBundleAnnulus
import Canon.Other.Proofs.Lemmas.Topology.Plane.AxisPunctures
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Products over punctured planes

In an oriented 3-manifold a circle bundle over the plane without finitely many points is trivial.
Around one puncture it is trivial because inversion as monodromy would give an
orientation-reversing loop; vertical strips with one puncture each are then glued along their
common lines.

## Main results

* `Manifold3.exists_isTrivialPullback_compl_zero`: one puncture.
* `Manifold3.exists_isTrivialPullback_compl_nat`: the punctures `0, 1, …, n - 1`.
* `Manifold3.SeifertFibration.exists_product_compl_nat`: the product for a Seifert fibration.
-/

open Set Function Metric Topology
open scoped Manifold

noncomputable section

namespace Manifold3

/-- A trivialisation of a pullback only depends on the map over the set. -/
theorem isTrivialPullback_congr {E B B' F : Type*} [TopologicalSpace E] [TopologicalSpace B']
    [TopologicalSpace F] {p : E → B} {f f' : B' → B} {A : Set B'} {Φ : E × B' → F}
    {Ψ : B' × F → E} (h : IsTrivialPullback p f A Φ Ψ) (he : EqOn f f' A) :
    IsTrivialPullback p f' A Φ Ψ where
  continuousOn_coord := h.continuousOn_coord.mono fun _ hx => ⟨hx.1, hx.2.trans (he hx.1).symm⟩
  continuousOn_param := h.continuousOn_param
  proj_param b hb v := (h.proj_param b hb v).trans (he hb)
  coord_param := h.coord_param
  param_coord x b hb hx := h.param_coord x b hb (hx.trans (he hb).symm)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {B : Type*} [TopologicalSpace B] {p : M → B}

omit [TopologicalSpace B] in
/-- Pulled back to the plane without the origin along a map which is injective near the origin, a
locally trivial map of an oriented 3-manifold with fibre the circle is trivial. -/
theorem exists_isTrivialPullback_compl_zero (o : Manifold.Orientation (𝓡 3) M)
    {g : ({0}ᶜ : Set ℂ) → B} (hgi : InjOn g {z | ‖(z : ℂ)‖ < 1 / 2})
    (hloc : ∀ z, ∃ A ∈ 𝓝 z, ∃ (Φ : M × ({0}ᶜ : Set ℂ) → Circle)
      (Ψ : ({0}ᶜ : Set ℂ) × Circle → M), IsTrivialPullback p g A Φ Ψ) :
    ∃ (Φ : M × ({0}ᶜ : Set ℂ) → Circle) (Ψ : ({0}ᶜ : Set ℂ) × Circle → M),
      IsTrivialPullback p g univ Φ Ψ := by
  let γ : Circle × ℝ → ({0}ᶜ : Set ℂ) := fun q =>
    ⟨Real.exp q.2 • (q.1 : ℂ), by simp [Complex.real_smul, Circle.coe_ne_zero]⟩
  have hγ : Continuous γ :=
    ((Real.continuous_exp.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  have hγn : ∀ q, ‖(γ q : ℂ)‖ = Real.exp q.2 := fun q => by
    simp [γ, Circle.norm_coe]
  have hγi : Injective γ := fun q q' h => by
    have h2 : q.2 = q'.2 := Real.exp_injective (by rw [← hγn, ← hγn, h])
    refine Prod.ext (Subtype.ext ?_) h2
    have h1 := congrArg Subtype.val h
    simp only [γ, h2] at h1
    exact smul_right_injective ℂ (Real.exp_ne_zero _) h1
  let w : ℝ × ℝ → ({0}ᶜ : Set ℂ) := fun b => γ (Circle.exp (2 * Real.pi * b.1), b.2)
  have hw : Continuous w := hγ.comp (((by fun_prop : Continuous fun b : ℝ × ℝ =>
    Circle.exp (2 * Real.pi * b.1))).prodMk continuous_snd)
  have hper : ∀ s t, (g ∘ w) (s + 1, t) = (g ∘ w) (s, t) := fun s t => by
    simp [w, mul_add, Circle.exp_add]
  obtain ⟨J, P, hJ, hPc, hPp, hPJ, hPi, hPs⟩ := exists_twisted_param hper fun b => by
    obtain ⟨A, hA, Φ, Ψ, h⟩ := hloc (w b)
    exact ⟨_, hw.continuousAt.preimage_mem_nhds hA, _, _, h.comp hw⟩
  rcases hJ with rfl | rfl
  · obtain ⟨e₀, he₀, hee⟩ := exists_descend_annulus hPc hPJ
    let dir : ({0}ᶜ : Set ℂ) → Circle × ℝ := fun z =>
      (⟨‖(z : ℂ)‖⁻¹ • (z : ℂ), by
        simp [Submonoid.unitSphere, inv_mul_cancel₀ (norm_ne_zero_iff.2 z.2)]⟩,
        Real.log ‖(z : ℂ)‖)
    have hdir : Continuous dir := by
      have hn : Continuous fun z : ({0}ᶜ : Set ℂ) => ‖(z : ℂ)‖ :=
        continuous_norm.comp continuous_subtype_val
      exact (((hn.inv₀ fun z => norm_ne_zero_iff.2 z.2).smul continuous_subtype_val).subtype_mk
        _).prodMk (hn.log fun z => norm_ne_zero_iff.2 z.2)
    have hγdir : ∀ z, γ (dir z) = z := fun z => by
      refine Subtype.ext ?_
      simp only [γ, dir, Real.exp_log (norm_pos_iff.2 z.2)]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 z.2), one_smul]
    let j : ({0}ᶜ : Set ℂ) × Circle → M := fun q => e₀ (dir q.1, q.2)
    have hjc : Continuous j := he₀.comp ((hdir.comp continuous_fst).prodMk continuous_snd)
    have hlift : ∀ z, ∃ c : ℝ × ℝ, w c = z ∧ ∀ v, j (z, v) = P (c, v) := by
      intro z
      obtain ⟨x, hx⟩ := Circle.exp_surjective (dir z).1
      refine ⟨(x / (2 * Real.pi), (dir z).2), ?_, fun v => ?_⟩
      · simp only [w]
        rw [show 2 * Real.pi * (x / (2 * Real.pi)) = x by field_simp, hx]
        exact hγdir z
      · rw [← hee]
        simp only [j]
        rw [show 2 * Real.pi * (x / (2 * Real.pi)) = x by field_simp, hx]
    have hjp : ∀ q, p (j q) = g q.1 := fun q => by
      obtain ⟨c, h1, h2⟩ := hlift q.1
      rw [show q = (q.1, q.2) from rfl, h2, hPp, Function.comp_apply, h1]
    have hji : ∀ z, Injective fun v => j (z, v) := fun z v v' h => by
      obtain ⟨c, -, h2⟩ := hlift z
      simp only [h2] at h
      exact hPi c h
    have hjs : ∀ z x, p x = g z → ∃ v, j (z, v) = x := fun z x hx => by
      obtain ⟨c, h1, h2⟩ := hlift z
      obtain ⟨v, hv⟩ := hPs c x (by rw [Function.comp_apply, h1]; exact hx)
      exact ⟨v, (h2 v).trans hv⟩
    let Φ : M × ({0}ᶜ : Set ℂ) → Circle := fun x => invFun (fun v => j (x.2, v)) x.1
    refine ⟨Φ, j, ?_, ?_, fun b _ v => hjp (b, v),
      fun b _ v => leftInverse_invFun (hji b) v, fun x b _ hx => invFun_eq (hjs b x hx)⟩
    · -- the coordinate has a closed graph in a compact space
      rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
      intro C hC
      have h : Set.domRestrict {x | x.2 ∈ univ ∧ p x.1 = g x.2} Φ ⁻¹' C =
          Subtype.val ⁻¹' (Prod.fst ''
            {q : (M × ({0}ᶜ : Set ℂ)) × Circle | j (q.1.2, q.2) = q.1.1 ∧ q.2 ∈ C}) := by
        ext ⟨⟨x, z⟩, -, hx⟩
        constructor
        · intro hxC
          exact ⟨((x, z), Φ (x, z)), ⟨invFun_eq (hjs z x hx), hxC⟩, rfl⟩
        · rintro ⟨⟨⟨x', z'⟩, v⟩, ⟨hv, hvC⟩, hxx⟩
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hxx
          simp only at hv
          show Φ (x', z') ∈ C
          rw [← hv, show Φ (j (z', v), z') = v from leftInverse_invFun (hji z') v]
          exact hvC
      rw [h]
      refine (isClosedMap_fst_of_compactSpace _ ?_).preimage continuous_subtype_val
      exact (isClosed_eq (hjc.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
        (continuous_fst.comp continuous_fst)).inter (hC.preimage continuous_snd)
    · rw [univ_prod_univ, continuousOn_univ]
      exact hjc
  · -- inversion would reverse the orientation around the puncture
    exfalso
    let τ : ℝ → ℝ := fun y => y / (4 * (1 + |y|))
    have hτi : ∀ y z, τ y = τ z → y = z := by
      intro y z h
      simp only [τ, div_eq_div_iff (show 4 * (1 + |y|) ≠ 0 by positivity)
        (show 4 * (1 + |z|) ≠ 0 by positivity)] at h
      rcases le_total 0 y with hy | hy <;> rcases le_total 0 z with hz | hz <;>
        simp only [abs_of_nonneg, abs_of_nonpos, hy, hz] at h <;> nlinarith
    have hτb : ∀ y, |τ y| < 1 / 4 := fun y => by
      simp only [τ, abs_div, abs_of_pos (show 0 < 4 * (1 + |y|) by positivity)]
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hτn : ∀ y, τ (-y) = -τ y := fun y => by simp [τ, neg_div]
    have hτc : Continuous τ := continuous_id.div (by fun_prop) fun y => by positivity
    have hsmall : ∀ s y, ‖(w (s, τ y - 2) : ℂ)‖ < 1 / 2 := fun s y => by
      rw [hγn]
      calc Real.exp (τ y - 2) < Real.exp (-1) :=
            Real.exp_lt_exp.2 (by linarith [(abs_lt.1 (hτb y)).2])
        _ < 1 / 2 := Real.exp_neg_one_lt_half
    let F : unitInterval × EuclideanSpace ℝ (Fin 3) → M := fun q =>
      P (((q.1 : ℝ) + τ (q.2 0), τ (q.2 1) - 2), Circle.exp (τ (q.2 2)))
    refine o.false_of_reflected_loop F ?_ (fun u x x' h => ?_)
      (SphereDegree.coordReflection (2 : Fin 3)).toLinearIsometry.toContinuousLinearMap ?_ ?_
    · exact hPc.comp (by fun_prop)
    · have h0 := congrArg p h
      simp only [F] at h0 h
      rw [hPp, hPp] at h0
      have hcong := Prod.ext_iff.mp (hγi (hgi (hsmall _ _) (hsmall _ _) h0))
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hcong.1
      have hm' : τ (x 0) = τ (x' 0) + m := by
        refine mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) ?_
        linarith
      have hb := abs_lt.1 (hτb (x 0))
      have hb' := abs_lt.1 (hτb (x' 0))
      have hm1 : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
      have hm2 : -1 < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
      obtain rfl : m = 0 := by omega
      have e0 : x 0 = x' 0 := hτi _ _ (by simpa using hm')
      have e1 : x 1 = x' 1 := hτi _ _ (by simpa using hcong.2)
      simp only [e0, e1] at h
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hPi _ h)
      have hc := abs_lt.1 (hτb (x 2))
      have hc' := abs_lt.1 (hτb (x' 2))
      have hn1 : n < 1 := by
        exact_mod_cast (show (n : ℝ) < 1 by nlinarith [Real.two_le_pi])
      have hn2 : -1 < n := by
        exact_mod_cast (show (-1 : ℝ) < n by nlinarith [Real.two_le_pi])
      obtain rfl : n = 0 := by omega
      have e2 : x 2 = x' 2 := hτi _ _ (by simpa using hn)
      ext i
      fin_cases i <;> assumption
    · refine lt_of_eq_of_lt (SphereDegree.det_coordReflection (2 : Fin 3)) (by norm_num)
    · intro x
      simp only [F, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry,
        SphereDegree.coordReflection_apply, Set.Icc.coe_zero, Set.Icc.coe_one,
        if_neg (show ¬(0 : Fin 3) = 2 by decide), if_neg (show ¬(1 : Fin 3) = 2 by decide),
        if_true, zero_add, hτn, Circle.exp_neg]
      rw [add_comm (1 : ℝ), hPJ]

omit [TopologicalSpace B] in
/-- Pulled back to the plane without the points `0, 1, …, n - 1` along an injective map, a locally
trivial map of an oriented 3-manifold with fibre the circle is trivial. -/
theorem exists_isTrivialPullback_compl_nat (o : Manifold.Orientation (𝓡 3) M) (n : ℕ)
    {f : Canon.AxisPunctures.complement n → B} (hfi : Injective f)
    (hloc : ∀ z, ∃ A ∈ 𝓝 z, ∃ (Φ : M × Canon.AxisPunctures.complement n → Circle)
      (Ψ : Canon.AxisPunctures.complement n × Circle → M), IsTrivialPullback p f A Φ Ψ) :
    ∃ (Φ : M × Canon.AxisPunctures.complement n → Circle)
      (Ψ : Canon.AxisPunctures.complement n × Circle → M), IsTrivialPullback p f univ Φ Ψ := by
  let s : Set ℂ := Canon.AxisPunctures.complement n
  have hre : Continuous fun z : s => (z : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  -- over a closed half-plane without punctures
  have half : ∀ (k : ℝ × ℝ → s), Continuous k → ∀ A : Set s,
      (∀ z ∈ A, k ((z : ℂ).re, (z : ℂ).im) = z) →
        ∃ (Φ : M × s → Circle) (Ψ : s × Circle → M), IsTrivialPullback p f A Φ Ψ := by
    intro k hk A hkA
    obtain ⟨Φ, Ψ, h⟩ := exists_isTrivialPullback_univ (p := p) (f := f ∘ k) (F := Circle)
      fun b => by
      obtain ⟨A, hA, Φ, Ψ, h⟩ := hloc (k b)
      exact ⟨_, hk.continuousAt.preimage_mem_nhds hA, _, _, h.comp hk⟩
    have h' := h.comp (k := fun z : s => ((z : ℂ).re, (z : ℂ).im))
      (hre.prodMk (Complex.continuous_im.comp continuous_subtype_val))
    exact ⟨_, _, isTrivialPullback_congr (h'.mono (A' := A) (fun z _ => mem_univ _))
      fun z hz => congrArg f (hkA z hz)⟩
  -- over a closed strip about one puncture
  have strip : ∀ m < n, ∃ (Φ : M × s → Circle) (Ψ : s × Circle → M), IsTrivialPullback p f
      {z | (m : ℝ) - 1 / 2 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ (m : ℝ) + 1 / 2} Φ Ψ := by
    intro m hm
    let c : ℝ → ℝ := fun x => max (-(1 / 2)) (min (1 / 2) x)
    have hc0 : ∀ x, c x = 0 → x = 0 := by
      intro x hx
      simp only [c, max_def, min_def] at hx
      split_ifs at hx <;> linarith
    have hcb : ∀ x, |c x| ≤ 1 / 2 := fun x =>
      abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hcid : ∀ x, |x| ≤ 1 / 2 → c x = x := fun x hx => by
      obtain ⟨h1, h2⟩ := abs_le.1 hx
      simp only [c, min_eq_right h2, max_eq_right h1]
    have hmem : ∀ z : ({0}ᶜ : Set ℂ), (⟨(m : ℝ) + c (z : ℂ).re, (z : ℂ).im⟩ : ℂ) ∈ s := by
      intro z ⟨k, hk⟩ hzk
      have h1 := congrArg Complex.re hzk
      have h2 := congrArg Complex.im hzk
      simp only [Complex.natCast_re, Complex.natCast_im] at h1 h2
      rcases eq_or_ne k m with rfl | hne
      · refine z.2 (Complex.ext (hc0 _ (by linarith)) h2)
      · have h3 := abs_le.1 (hcb (z : ℂ).re)
        rcases lt_or_gt_of_ne hne with h | h
        · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
          linarith
        · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast h
          linarith
    let k : ({0}ᶜ : Set ℂ) → s := fun z => ⟨_, hmem z⟩
    have hk : Continuous k := by
      refine Continuous.subtype_mk ?_ _
      have h : (fun z : ({0}ᶜ : Set ℂ) => (⟨(m : ℝ) + c (z : ℂ).re, (z : ℂ).im⟩ : ℂ)) =
          fun z : ({0}ᶜ : Set ℂ) =>
          (((m : ℝ) + c (z : ℂ).re : ℝ) : ℂ) + ((z : ℂ).im : ℂ) * Complex.I := by
        funext z; apply Complex.ext <;> simp
      rw [h]
      fun_prop
    have hki : InjOn (f ∘ k) {z | ‖(z : ℂ)‖ < 1 / 2} := fun z hz z' hz' h => by
      have h' := congrArg Subtype.val (hfi h)
      refine Subtype.ext (Complex.ext ?_ (congrArg Complex.im h' :))
      have h1 := congrArg Complex.re h'
      simp only [k] at h1
      rwa [hcid _ ((Complex.abs_re_le_norm _).trans hz.le),
        hcid _ ((Complex.abs_re_le_norm _).trans hz'.le), add_right_inj] at h1
    obtain ⟨Φ, Ψ, h⟩ := exists_isTrivialPullback_compl_zero o hki fun z => by
      obtain ⟨A, hA, Φ, Ψ, h⟩ := hloc (k z)
      exact ⟨_, hk.continuousAt.preimage_mem_nhds hA, _, _, h.comp hk⟩
    let ι : s → ({0}ᶜ : Set ℂ) := fun z => ⟨(z : ℂ) - m, sub_ne_zero.2 (z.2 ⟨m, hm⟩)⟩
    have h' := h.comp (k := ι) ((continuous_subtype_val.sub continuous_const).subtype_mk _)
    refine ⟨_, _, isTrivialPullback_congr (h'.mono (fun z _ => mem_univ _)) fun z hz => ?_⟩
    refine congrArg f (Subtype.ext (Complex.ext ?_ (by simp [k, ι])))
    simp only [k, ι, Complex.sub_re, Complex.natCast_re]
    rw [hcid _ (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)]
    ring
  -- the line `re = a` off the punctures
  have hline : ∀ (m : ℕ) (y : ℝ), (⟨(m : ℝ) - 1 / 2, y⟩ : ℂ) ∈ s := by
    intro m y ⟨k, hk⟩ h
    have h1 := congrArg Complex.re h
    simp only [Complex.natCast_re] at h1
    rcases le_or_gt m k with h' | h'
    · have : (m : ℝ) ≤ k := by exact_mod_cast h'
      linarith
    · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast h'
      linarith
  let r : ℕ → s → s := fun m z => ⟨_, hline m (z : ℂ).im⟩
  have hr : ∀ m, Continuous (r m) := fun m => by
    refine Continuous.subtype_mk ?_ _
    have h : (fun z : s => (⟨(m : ℝ) - 1 / 2, (z : ℂ).im⟩ : ℂ)) = fun z : s =>
        (((m : ℝ) - 1 / 2 : ℝ) : ℂ) + ((z : ℂ).im : ℂ) * Complex.I := by
      funext z; apply Complex.ext <;> simp
    rw [h]
    fun_prop
  have hrfix : ∀ (m : ℕ) (z : s), (z : ℂ).re = (m : ℝ) - 1 / 2 → r m z = z := fun m z h =>
    Subtype.ext (Complex.ext h.symm rfl)
  have left : ∀ m ≤ n, ∃ (Φ : M × s → Circle) (Ψ : s × Circle → M),
      IsTrivialPullback p f {z | (z : ℂ).re ≤ (m : ℝ) - 1 / 2} Φ Ψ := by
    intro m
    induction m with
    | zero =>
      intro _
      have hk0 : ∀ b : ℝ × ℝ, (⟨min b.1 (((0 : ℕ) : ℝ) - 1 / 2), b.2⟩ : ℂ) ∈ s := by
        intro b ⟨k, hk⟩ h
        have h1 := congrArg Complex.re h
        simp only [Complex.natCast_re] at h1
        have h2 := min_le_right b.1 (((0 : ℕ) : ℝ) - 1 / 2)
        have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        simp only [Nat.cast_zero] at h2 h1
        linarith
      refine half (fun b => ⟨_, hk0 b⟩) ?_ _ fun z hz =>
        Subtype.ext (Complex.ext (min_eq_left hz) rfl)
      refine Continuous.subtype_mk ?_ _
      exact Complex.equivRealProdCLM.symm.continuous.comp
        ((continuous_fst.min continuous_const).prodMk continuous_snd)
    | succ m ih =>
      intro hm
      obtain ⟨Φ₁, Ψ₁, h₁⟩ := ih (by omega)
      obtain ⟨Φ₂, Ψ₂, h₂⟩ := strip m (by omega)
      obtain ⟨Φ, Ψ, h, -, -⟩ := h₁.exists_glue h₂ (isClosed_le hre continuous_const)
        ((isClosed_le continuous_const hre).inter (isClosed_le hre continuous_const))
        (r := r m) (hr m).continuousOn
        (fun z _ => ⟨by simp [r], by simp [r], by simp [r]; linarith⟩)
        fun z hz => hrfix m z (le_antisymm hz.1 hz.2.1)
      refine ⟨Φ, Ψ, h.mono fun z hz => ?_⟩
      rcases le_or_gt (z : ℂ).re ((m : ℝ) - 1 / 2) with h' | h'
      · exact Or.inl h'
      · refine Or.inr ⟨h'.le, ?_⟩
        have : (z : ℂ).re ≤ ((m + 1 : ℕ) : ℝ) - 1 / 2 := hz
        push_cast at this
        linarith
  obtain ⟨Φ₁, Ψ₁, h₁⟩ := left n le_rfl
  have hkn : ∀ b : ℝ × ℝ, (⟨max b.1 ((n : ℝ) - 1 / 2), b.2⟩ : ℂ) ∈ s := by
    intro b ⟨k, hk⟩ h
    have h1 := congrArg Complex.re h
    simp only [Complex.natCast_re] at h1
    have h2 := le_max_right b.1 ((n : ℝ) - 1 / 2)
    have h3 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    linarith
  obtain ⟨Φ₂, Ψ₂, h₂⟩ := half (fun b => ⟨_, hkn b⟩)
    (Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_fst.max continuous_const).prodMk continuous_snd)) _)
    {z | (n : ℝ) - 1 / 2 ≤ (z : ℂ).re}
    fun z hz => Subtype.ext (Complex.ext (max_eq_left hz) rfl)
  obtain ⟨Φ, Ψ, h, -, -⟩ := h₁.exists_glue h₂ (isClosed_le hre continuous_const)
    (isClosed_le continuous_const hre) (r := r n) (hr n).continuousOn
    (fun z _ => ⟨by simp [r], show (n : ℝ) - 1 / 2 ≤ _ from le_rfl⟩)
    fun z hz => hrfix n z (le_antisymm hz.1 hz.2)
  exact ⟨Φ, Ψ, h.mono fun z _ => le_total (z : ℂ).re _⟩

/-- **Over a punctured plane of regular points a Seifert fibration of an oriented 3-manifold is a
product.** -/
theorem SeifertFibration.exists_product_compl_nat (S : SeifertFibration M)
    (o : Manifold.Orientation (𝓡 3) M) (n : ℕ)
    {f : Canon.AxisPunctures.complement n → Quotient S.fibres} (hf : IsOpenEmbedding f)
    (hreg : range f ⊆ S.regularPart) :
    ∃ (Φ : M × Canon.AxisPunctures.complement n → Circle)
      (Ψ : Canon.AxisPunctures.complement n × Circle → M),
      IsTrivialPullback S.fibreMk f univ Φ Ψ :=
  exists_isTrivialPullback_compl_nat o n hf.injective fun z => by
    obtain ⟨A, hA, Φ, Ψ, h⟩ := S.exists_isTrivialPullback_nhds (hreg (mem_range_self z))
    exact ⟨_, hf.continuous.continuousAt.preimage_mem_nhds hA, _, _, h.comp hf.continuous⟩

end Manifold3
