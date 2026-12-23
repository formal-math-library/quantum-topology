/-
Small discs of the surface of a link with tunnels about points of the boundary tori.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.SurfacePieces
import Canon.Lemmas.FloerAnalysis.SURG.SurfaceLift
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction

/-!
# Discs of the surface on the boundary tori

About a point of a boundary torus away from the closed feet of the tunnels the torus is the
surface of the link with tunnels, so its angles give small discs of the surface in every
neighbourhood of the point.

## Main definitions and results

* `FloerAnalysis.Link.torusMap`: a boundary torus in angles about a point;
* `FloerAnalysis.Link.exists_torusDisc`: the discs.
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology Real

namespace FloerAnalysis.Link

open Manifold3 Manifold3.TunnelFilling
open FloerAnalysis.Surgery (closedFeet isCompact_closedFeet exists_contMDiff_lift
  injective_mfderiv_of_level)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

section Torus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- The `i`-th boundary torus in the angles about the point with angles `a` and `θ`. -/
def torusMap (T : Knot.Tube L) (i : Fin n) (a θ : ℝ) (q : E2) : M :=
  T i (a + q 0, (Circle.exp (θ + q 1) : ℂ))

/-- It is smooth. -/
theorem contMDiff_torusMap (T : Knot.Tube L) (i : Fin n) (a θ : ℝ) :
    ContMDiff (𝓡 2) (𝓡 3) ∞ (torusMap T i a θ) := by
  have h : ContDiff ℝ ∞ fun q : E2 => Complex.exp (((θ + q 1 : ℝ) : ℂ) * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun q : E2 => θ + q 1)).mul
      contDiff_const).cexp
  exact (T.contMDiff i).comp
    (((by fun_prop : ContDiff ℝ ∞ fun q : E2 => a + q 0).contMDiff).prodMk h.contMDiff)

/-- Its differential is injective. -/
theorem injective_mfderiv_torusMap (T : Knot.Tube L) (i : Fin n) (a θ : ℝ) (q : E2) :
    Injective (mfderiv (𝓡 2) (𝓡 3) (torusMap T i a θ) q) := by
  set z : ℂ := Complex.exp (((θ + q 1 : ℝ) : ℂ) * Complex.I)
  have h1 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun q : E2 => a + q 0) q
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_add a).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ)
      (fun q : E2 => Complex.exp (((θ + q 1 : ℝ) : ℂ) * Complex.I)) q
      (z • (Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) :=
    (((Complex.ofRealCLM.hasFDerivAt.comp q
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_add θ)).mul_const
        Complex.I).cexp).hasMFDerivAt
  have h : HasMFDerivAt (𝓡 2) (𝓡 3) (torusMap T i a θ) q
      ((mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) _).comp _) :=
    ((T.contMDiff i).mdifferentiable (by simp) _).hasMFDerivAt.comp q (h1.prodMk h2)
  rw [h.mfderiv]
  refine (T.mfderiv_injective i _).comp fun (v : E2) (v' : E2) e => ?_
  have e1 : v 0 = v' 0 := congrArg Prod.fst e
  have e2 : z * (Complex.I * (v 1 : ℂ)) = z * (Complex.I * (v' 1 : ℂ)) := congrArg Prod.snd e
  refine (PiLp.ext fun l => ?_ : (show E2 from v) = (show E2 from v'))
  fin_cases l
  · exact e1
  · exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero
      (mul_left_cancel₀ (Complex.exp_ne_zero _) e2)

/-- On a small disc it is injective. -/
theorem eq_of_torusMap_eq (T : Knot.Tube L) {i : Fin n} {a θ : ℝ} {q q' : E2} (hq : ‖q‖ < 1)
    (hq' : ‖q'‖ < 1) (h : torusMap T i a θ q = torusMap T i a θ q') : q = q' := by
  obtain ⟨-, hv, k, hk⟩ := T.injective h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Subtype.ext hv)
  have hb : ∀ {p : E2}, ‖p‖ < 1 → ∀ l, |p l| < 1 := fun hp l =>
    ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ l)).trans_lt hp
  have hz : ∀ {k : ℤ} {l : Fin 2}, q l - q' l = k * (2 * π) → q l = q' l := fun {k l} h => by
    have hpi := Real.pi_gt_three
    have h0 := abs_lt.1 (hb hq l)
    have h1 := abs_lt.1 (hb hq' l)
    have hk1 : (k : ℝ) < 1 := by nlinarith
    have hk2 : (-1 : ℝ) < k := by nlinarith
    have hk1' : k < 1 := by exact_mod_cast hk1
    have hk2' : (-1 : ℤ) < k := by exact_mod_cast hk2
    obtain rfl : k = 0 := by omega
    simpa [sub_eq_zero] using h
  ext l
  fin_cases l
  · exact hz (k := k) (by simpa using hk)
  · exact hz (k := m) (show q 1 - q' 1 = _ by linarith)

end Torus

variable {M : Canon.ClosedOrientedManifold 3} {n t : ℕ} {L : Knot.Link (𝓡 3) M.carrier n}
  {T : Knot.Tube L} {φ : Fin t → E3 → M.carrier}
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E2 X] [IsManifold (𝓡 2) ∞ X]
  [CompactSpace X] {C : X × ℝ → M.carrier}

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] in
/-- **Discs on a boundary torus**: in every neighbourhood of a point of the surface that lies on
a boundary torus off the closed feet there is a disc read in the angles of the torus, whose unit
disc covers all small angles. -/
theorem exists_torusDisc (hφ : IsTunnelCharts T.closedTube φ)
    (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C) (hinj : Injective C)
    (hr : range (Diag.level C) = frontier (linkBody T φ)) {i : Fin n} {a θ : ℝ}
    {U : Set X} (hU : IsOpen U) {x : X} (hxU : x ∈ U)
    (hx : Diag.level C x = T i (a, (Circle.exp θ : ℂ)))
    (hfeet : T i (a, (Circle.exp θ : ℂ)) ∉ ⋃ j, φ j '' closedFeet) :
    ∃ r, 0 < r ∧ r < 1 ∧ ∃ e : E2 → X, Topology.IsOpenEmbedding e ∧
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e ∧ range e ⊆ U ∧
      (∀ y, ∃ q, ‖q‖ < r ∧ Diag.level C (e y) = torusMap T i a θ q) ∧
      ∀ q, ‖q‖ ≤ r / 2 → ∃ y, ‖y‖ ≤ 1 ∧ Diag.level C (e y) = torusMap T i a θ q := by
  have hι : Topology.IsEmbedding (Diag.level C) := (Continuous.isClosedEmbedding
    (Surgery.contMDiff_level hC).continuous
    fun _ _ e => congrArg Prod.fst (hinj e)).isEmbedding
  obtain ⟨V, hV, rfl⟩ := hι.toIsInducing.isOpen_iff.1 hU
  set f := torusMap T i a θ
  have hf := contMDiff_torusMap T i a θ
  have h0 : f 0 = T i (a, (Circle.exp θ : ℂ)) := by simp [f, torusMap]
  have hcl : IsClosed (⋃ j, φ j '' closedFeet) :=
    (isCompact_iUnion fun j => isCompact_closedFeet.image
      (isOpenEmbedding_tunnel hφ j).continuous).isClosed
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1
    ((hV.inter hcl.isOpen_compl).preimage hf.continuous) 0
      (show f 0 ∈ V ∩ _ by rw [h0]; exact ⟨hx ▸ hxU, hfeet⟩)
  set r := min r₀ (1 / 2)
  have hr0 : 0 < r := lt_min hr₀ (by norm_num)
  have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  set u := OpenPartialHomeomorph.univBall (0 : E2) r
  have hus : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hut : u.target = ball (0 : E2) r := OpenPartialHomeomorph.univBall_target _ hr0
  have hun : ∀ y, ‖u y‖ < r := fun y =>
    mem_ball_zero_iff.1 (hut ▸ u.map_source (hus ▸ mem_univ y))
  have hfu : ∀ y, f (u y) ∈ V ∩ (⋃ j, φ j '' closedFeet)ᶜ := fun y =>
    hball (mem_ball_zero_iff.2 ((hun y).trans_le (min_le_left _ _)))
  have hud : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ u := fun y =>
    ⟨{ u.toPartialEquiv with
        open_source := u.open_source
        open_target := u.open_target
        contMDiffOn_toFun :=
          (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).contMDiff.contMDiffOn
        contMDiffOn_invFun := by
          change ContMDiffOn (𝓡 2) (𝓡 2) ∞ u.symm u.target
          rw [hut]
          exact OpenPartialHomeomorph.contDiffOn_univBall_symm (n := (⊤ : ℕ∞)) |>.contMDiffOn },
      hus ▸ mem_univ y, fun _ _ => rfl⟩
  have hsub : range (f ∘ u) ⊆ range (Diag.level C) := by
    rintro _ ⟨y, rfl⟩
    exact hr ▸ apply_mem_frontier_linkBody hφ (hfu y).2
  have hγ : ContMDiff (𝓡 2) (𝓡 3) ∞ (f ∘ u) := hf.comp hud.contMDiff
  obtain ⟨e, he, hle⟩ := exists_contMDiff_lift hC hinj hγ hsub
  have hei : Injective e := fun y y' h => u.injOn (hus ▸ mem_univ y) (hus ▸ mem_univ y')
    (eq_of_torusMap_eq T ((hun y).trans hr1) ((hun y').trans hr1)
      ((hle y).symm.trans ((congrArg (Diag.level C) h).trans (hle y'))))
  have hbij : ∀ y, Bijective (mfderiv (𝓡 2) (𝓡 2) e y) := fun y => by
    have hinj' : Injective (mfderiv (𝓡 2) (𝓡 2) e y) := by
      refine injective_mfderiv_of_level hC hle (he.mdifferentiable (by simp) y) ?_
      rw [mfderiv_comp y (hf.mdifferentiable (by simp) _)
        (hud.contMDiff.mdifferentiable (by simp) y)]
      exact (injective_mfderiv_torusMap T i a θ _).comp
        ((hud y).mfderivToContinuousLinearEquiv (by simp)).injective
    let D : E2 →L[ℝ] E2 := mfderiv (𝓡 2) (𝓡 2) e y
    exact ⟨hinj', LinearMap.surjective_of_injective (f := D.toLinearMap) hinj'⟩
  have hel : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e := fun y =>
    Canon.isLocalDiffeomorphAt_of_injOn isOpen_univ he.contMDiffOn hei.injOn
      (fun z _ => hbij z) (mem_univ y)
  refine ⟨r, hr0, hr1, e, .of_continuous_injective_isOpenMap he.continuous hei
    hel.isLocalHomeomorph.isOpenMap, hel, ?_, fun y => ⟨u y, hun y, hle y⟩, fun q hq => ?_⟩
  · rintro _ ⟨y, rfl⟩
    show Diag.level C (e y) ∈ V
    rw [hle]
    exact (hfu y).1
  · have hqt : q ∈ u.target := hut ▸ mem_ball_zero_iff.2 (by linarith)
    refine ⟨u.symm q, ?_, by rw [hle, comp_apply, u.right_inv hqt]⟩
    have happly : ∀ v : E2, u v = (r * (√(1 + ‖v‖ ^ 2))⁻¹) • v := fun v => by
      rw [show u = OpenPartialHomeomorph.univBall (0 : E2) r from rfl,
        OpenPartialHomeomorph.univBall, dif_pos hr0]
      show r • OpenPartialHomeomorph.univUnitBall v +ᵥ (0 : E2) = _
      simp [OpenPartialHomeomorph.univUnitBall_apply, smul_smul]
    have happ := happly (u.symm q)
    rw [u.right_inv hqt] at happ
    set w := u.symm q
    have hs : 0 < √(1 + ‖w‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [happ, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hq
    have h2 : 2 * ‖w‖ ≤ √(1 + ‖w‖ ^ 2) := by
      rw [mul_assoc, ← div_eq_inv_mul] at hq
      have := (div_le_iff₀ hs).1 (by nlinarith : ‖w‖ / √(1 + ‖w‖ ^ 2) ≤ 1 / 2)
      linarith
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 + ‖w‖ ^ 2 by positivity), norm_nonneg w]

end FloerAnalysis.Link

end
