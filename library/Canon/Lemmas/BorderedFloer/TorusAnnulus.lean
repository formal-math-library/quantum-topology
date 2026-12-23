/-
Immersed annuli in the punctured torus as periodic strips in the plane.
-/
import Canon.BorderedFloer.IntersectionFloer
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.BorderedFloer.PuncturedTorus.Homotopy
import Canon.Lemmas.Manifold.ImmersionComposite
import Canon.Lemmas.Manifold.TorusMaps
import Canon.Lemmas.StableMappingClass.Examples.Annulus
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Immersed annuli in the punctured torus

The torus is `S¹ × S¹` with the puncture at `1`, covered by the plane with the lattice over the
puncture.

## Main results

* `boundsImmersedAnnulus_iff`: the annuli of `BoundsImmersedAnnulus` are the smooth
  immersions of `S¹ × [0, 1]` in the punctured torus whose sides run along the two curves.
-/

open Set Function Manifold
open BorderedFloer.PuncturedTorus
open scoped ContDiff Manifold Real Topology

noncomputable section

namespace BorderedFloer.TorusAnnulus

/-- The point of the torus under a point of the plane; the lattice lies over `1`. -/
def torusPoint (x : ℝ × ℝ) : Circle × Circle :=
  torusCover ((2 * π) • x)

/-- The parameters of one point of the circle differ by integers. -/
theorem exp_eq_iff {s t : ℝ} :
    Circle.exp (2 * π * s) = Circle.exp (2 * π * t) ↔ ∃ m : ℤ, s = t + m := by
  rw [Circle.exp_eq_exp]
  refine exists_congr fun m => ⟨fun h => ?_, fun h => by rw [h]; ring⟩
  exact mul_left_cancel₀ Real.two_pi_pos.ne' (h.trans (by ring))

/-- The points of the plane over one point of the torus differ by vectors of the lattice. -/
theorem torusPoint_eq_iff {x y : ℝ × ℝ} :
    torusPoint x = torusPoint y ↔ ∃ k, x = y + latticePoint k := by
  simp only [torusPoint, torusCover, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.ext_iff,
    exp_eq_iff, latticePoint, Prod.fst_add, Prod.snd_add, Prod.exists]
  exact ⟨fun ⟨⟨a, ha⟩, b, hb⟩ => ⟨a, b, ha, hb⟩, fun ⟨a, b, ha, hb⟩ => ⟨⟨a, ha⟩, b, hb⟩⟩

/-- The lattice is the set of the points over the puncture. -/
theorem torusPoint_eq_one_iff {x : ℝ × ℝ} : torusPoint x = 1 ↔ ∃ k, x = latticePoint k := by
  rw [show (1 : Circle × Circle) = torusPoint 0 from Prod.ext (by simp [torusPoint, torusCover])
    (by simp [torusPoint, torusCover]), torusPoint_eq_iff]
  simp

/-- The covering of the torus by the plane is a local diffeomorphism. -/
theorem isLocalDiffeomorph_torusPoint :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ torusPoint := fun x =>
  IsLocalDiffeomorphAt.comp (hf := (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ × ℝ)
    (Units.mk0 (2 * π) Real.two_pi_pos.ne')).toDiffeomorph.isLocalDiffeomorph x)
    (hg := isLocalDiffeomorph_torusCover _)

/-- The covering of the annulus by the strip is a local diffeomorphism. -/
theorem isLocalDiffeomorph_strip :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞
      (Prod.map (fun t : ℝ => Circle.exp (2 * π * t)) (id : unitInterval → unitInterval)) :=
  (isLocalDiffeomorph_circleExp_mul Real.two_pi_pos.ne').prodMap
    (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞).isLocalDiffeomorph

/-- A parameter of a point of the circle. -/
theorem exp_arg_div (z : Circle) : Circle.exp (2 * π * (Complex.arg z / (2 * π))) = z := by
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]

/-- The strip covers the annulus. -/
theorem strip_surjective : Surjective
    (Prod.map (fun t : ℝ => Circle.exp (2 * π * t)) (id : unitInterval → unitInterval)) :=
  Surjective.prodMap (fun z => ⟨_, exp_arg_div z⟩) surjective_id

/-- A map of the line with period one is a map of the circle. -/
theorem exists_circleMap {Z : Type*} (g : ℝ → Z) (hg : ∀ x, g (x + 1) = g x) :
    ∃ G : Circle → Z, ∀ x, G (Circle.exp (2 * π * x)) = g x := by
  refine ⟨fun z => g (Complex.arg z / (2 * π)), fun x => ?_⟩
  obtain ⟨m, hm⟩ := exp_eq_iff.1 (exp_arg_div (Circle.exp (2 * π * x)))
  show g _ = g x
  rw [hm]
  simpa using (show Periodic g 1 from hg).int_mul m x

/-- The inclusion of the strip in the plane. -/
def incl (y : ℝ × unitInterval) : ℝ × ℝ := (y.1, y.2)

/-- The inclusion of the strip in the plane is smooth. -/
theorem contMDiff_incl : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) ∞ incl :=
  contMDiff_fst.prodMk_space (contMDiff_subtypeVal_Icc.comp contMDiff_snd)

/-- The inclusion of the strip in the plane has bijective differentials. -/
theorem bijective_mfderiv_incl (y : ℝ × unitInterval) :
    Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) incl y) := by
  have h : Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (Prod.map (id : ℝ → ℝ) (Subtype.val : unitInterval → ℝ)) y) := by
    rw [mfderiv_prodMap mdifferentiableAt_id
      (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := ∞) (by simp)), mfderiv_id]
    exact bijective_id.prodMap (StableMappingClass.Annulus.bijective_mfderiv_val y.2)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h

variable {F : Circle × unitInterval → Circle × Circle} {f : ℝ × ℝ → ℝ × ℝ}

/-- A map of the annulus with a smooth lift is smooth. -/
theorem contMDiff_of_lift (hf : ContDiff ℝ ∞ f)
    (hF : ∀ (x : ℝ) (u : unitInterval), F (Circle.exp (2 * π * x), u) = torusPoint (f (x, u))) :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) ∞ F := by
  refine isLocalDiffeomorph_strip.contMDiff_of_comp strip_surjective ?_
  rw [show F ∘ Prod.map (fun t : ℝ => Circle.exp (2 * π * t)) id = torusPoint ∘ f ∘ incl from
    funext fun y => hF y.1 y.2]
  exact isLocalDiffeomorph_torusPoint.contMDiff.comp (hf.contMDiff.comp contMDiff_incl)

/-- A map of the annulus is an immersion where its lift is. -/
theorem injective_mfderiv_iff (hf : ContDiff ℝ ∞ f)
    (hF : ∀ (x : ℝ) (u : unitInterval), F (Circle.exp (2 * π * x), u) = torusPoint (f (x, u)))
    (x : ℝ) (u : unitInterval) :
    Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) F (Circle.exp (2 * π * x), u)) ↔
      Injective (fderiv ℝ f (x, u)) := by
  have h1 := mfderiv_comp (x, u) ((contMDiff_of_lift hf hF).mdifferentiableAt (by simp)
    (x := (Circle.exp (2 * π * x), u)))
    ((isLocalDiffeomorph_strip (x, u)).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp (x, u) (isLocalDiffeomorph_torusPoint.contMDiff.mdifferentiableAt
    (by simp) (x := f (x, u))) ((hf.contMDiff.comp contMDiff_incl).mdifferentiableAt (by simp))
  have h3 := mfderiv_comp (x, u) (hf.contMDiff.mdifferentiableAt (by simp)
    (x := incl (x, u))) (contMDiff_incl.mdifferentiableAt (by simp))
  rw [show F ∘ Prod.map (fun t : ℝ => Circle.exp (2 * π * t)) id = torusPoint ∘ f ∘ incl from
    funext fun y => hF y.1 y.2] at h1
  have e := congrArg DFunLike.coe (h1.symm.trans (h2.trans (congrArg _ h3)))
  simp only [ContinuousLinearMap.coe_comp] at e
  have hb := ((isLocalDiffeomorph_strip (x, u)).mfderivToContinuousLinearEquiv
    (by simp)).bijective
  have hi := ((isLocalDiffeomorph_torusPoint (f (x, u))).mfderivToContinuousLinearEquiv
    (by simp)).injective
  rw [← Injective.of_comp_iff' _ hb]
  refine (iff_of_eq (congrArg Injective e)).trans ((hi.of_comp_iff _).trans
    ((Injective.of_comp_iff' _ (bijective_mfderiv_incl (x, u))).trans ?_))
  rw [mfderiv_eq_fderiv]
  rfl

/-- Two lifts of one map of a connected space differ by a vector of the lattice. -/
theorem exists_eq_add_latticePoint {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [Nonempty X] {r r' : X → ℝ × ℝ} (hr : Continuous r) (hr' : Continuous r')
    (h : ∀ x, torusPoint (r x) = torusPoint (r' x)) : ∃ k, ∀ x, r x = r' x + latticePoint k := by
  choose k hk using fun x => torusPoint_eq_iff.1 (h x)
  have hd : ∀ x, r x - r' x = latticePoint (k x) := fun x => by rw [hk x, add_sub_cancel_left]
  have hs : (range fun x => r x - r' x).Subsingleton :=
    ((countable_range latticePoint).mono (by
      rintro _ ⟨x, rfl⟩
      exact ⟨k x, (hd x).symm⟩)).isTotallyDisconnected _ subset_rfl
      (isPreconnected_range (hr.sub hr'))
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨k x₀, fun x => ?_⟩
  rw [← hd x₀, ← show r x - r' x = r x₀ - r' x₀ from hs ⟨x, rfl⟩ ⟨x₀, rfl⟩, add_sub_cancel]

/-- Maps of a contractible space to the torus lift to the plane. -/
theorem exists_lift {X : Type*} [TopologicalSpace X] [ContractibleSpace X]
    {G : X → Circle × Circle} (hG : Continuous G) :
    ∃ g : X → ℝ × ℝ, Continuous g ∧ ∀ x, torusPoint (g x) = G x := by
  have h (c : C(X, Circle)) : ∃ θ : C(X, ℝ), ∀ x, Circle.exp (θ x) = c x :=
    Circle.exists_lift_of_nullhomotopic c ((id_nullhomotopic X).comp_right c)
  obtain ⟨a, ha⟩ := h ⟨fun x => (G x).1, by fun_prop⟩
  obtain ⟨b, hb⟩ := h ⟨fun x => (G x).2, by fun_prop⟩
  refine ⟨fun x => (2 * π)⁻¹ • (a x, b x), by fun_prop, fun x => ?_⟩
  rw [torusPoint, smul_inv_smul₀ Real.two_pi_pos.ne']
  exact Prod.ext (ha x) (hb x)

/-- The lift of a smooth map of the annulus is smooth on the strip. -/
theorem contDiffOn_lift {g : ℝ × ℝ → ℝ × ℝ} (hg : Continuous g)
    (hF : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) ∞ F)
    (hgF : ∀ (x : ℝ) (u : unitInterval), torusPoint (g (x, u)) = F (Circle.exp (2 * π * x), u)) :
    ContDiffOn ℝ ∞ g (univ ×ˢ Icc 0 1) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡∂ 1)) ∞
      (fun y : ℝ × ℝ => (Circle.exp (2 * π * y.1), projIcc 0 1 zero_le_one y.2))
      (univ ×ˢ Icc 0 1) :=
    (((isLocalDiffeomorph_circleExp_mul Real.two_pi_pos.ne').contMDiff.comp
      contDiff_fst.contMDiff).contMDiffOn).prodMk
      (contMDiffOn_projIcc.comp contDiff_snd.contMDiff.contMDiffOn fun y hy => hy.2)
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (torusPoint ∘ g) (univ ×ˢ Icc 0 1) :=
    (hF.comp_contMDiffOn h1).congr fun y hy => by
      rw [comp_apply, comp_apply, ← hgF, projIcc_of_mem _ hy.2]
  refine contMDiffOn_iff_contDiffOn.1 fun y hy => ?_
  have hy' := isLocalDiffeomorph_torusPoint (g y)
  refine (hy'.localInverse_contMDiffAt.comp_contMDiffWithinAt y
    (h2 y hy)).congr_of_eventuallyEq_of_mem ?_ hy
  filter_upwards [(hg.continuousAt.eventually hy'.localInverse_eventuallyEq_left).filter_mono
    nhdsWithin_le_nhds] with z hz
  exact hz.symm

/-- A lift that is smooth on the strip agrees there with a smooth map of the plane that has the same
period modulo the lattice. -/
theorem exists_contDiff_extension {g : ℝ × ℝ → ℝ × ℝ} {q : ℤ × ℤ}
    (hg : ContDiffOn ℝ ∞ g (univ ×ˢ Icc 0 1))
    (hq : ∀ x u, g (x + 1, u) = g (x, u) + latticePoint q) :
    ∃ f : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ f ∧ (∀ x u, f (x + 1, u) = f (x, u) + latticePoint q) ∧
      ∀ x, ∀ u ∈ Icc (0 : ℝ) 1, f (x, u) = g (x, u) := by
  obtain ⟨g', hg', he⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex convex_univ
    (by simp) isClosed_univ zero_lt_one hg
  rw [univ_prod_univ, contDiffOn_univ] at hg'
  have hl : ContDiff ℝ ∞ fun y : ℝ × ℝ => y.1 • latticePoint q := contDiff_fst.smul contDiff_const
  -- the difference from the linear map is a map of the annulus, which extends near every point
  have hπ : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (fun t : ℝ => Circle.exp (2 * π * t)) (id : ℝ → ℝ)) := by
    have h := (isLocalDiffeomorph_circleExp_mul (n := ∞) Real.two_pi_pos.ne').prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  obtain ⟨h, hh⟩ := exists_circleMap (fun x u => g (x, u) - x • latticePoint q) fun x =>
    funext fun u => by rw [hq, add_smul, one_smul, add_sub_add_right_eq_sub]
  obtain ⟨H, hH, hHh⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local
    (I := (𝓡 1).prod 𝓘(ℝ, ℝ)) (C := univ ×ˢ Icc (0 : ℝ) 1) (isClosed_univ.prod isClosed_Icc)
    (f := uncurry h) fun y hy => by
      have hσ := hπ (Complex.arg y.1 / (2 * π), y.2)
      have hy' : y ∈ hσ.localInverse.source := by
        have := hσ.localInverse_mem_source
        rwa [show Prod.map (fun t : ℝ => Circle.exp (2 * π * t)) id
          (Complex.arg y.1 / (2 * π), y.2) = y from Prod.ext (exp_arg_div y.1) rfl] at this
      refine ⟨_, hσ.localInverse_open_source.mem_nhds hy', _,
        (hg'.sub hl).contMDiff.comp_contMDiffOn hσ.localInverse_contMDiffOn, fun z hz => ?_⟩
      have hz' := hσ.localInverse_right_inv hz.1
      set w := hσ.localInverse z
      have hw : w.2 ∈ Icc (0 : ℝ) 1 := (congrArg Prod.snd hz' : w.2 = z.2) ▸ hz.2.2
      exact (congrArg (· - w.1 • latticePoint q) (he w.1 (mem_univ _) w.2 hw)).trans
        ((congrFun (hh w.1) w.2).symm.trans (congrArg (uncurry h) hz'))
  refine ⟨fun y => H (Circle.exp (2 * π * y.1), y.2) + y.1 • latticePoint q,
    (contMDiff_iff_contDiff.1 (hH.comp hπ.contMDiff)).add hl, fun x u => ?_, fun x u hu => ?_⟩
  · simp only [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, add_smul, one_smul, add_assoc]
  · have := (hHh (x := (Circle.exp (2 * π * x), u)) ⟨mem_univ _, hu⟩).trans (congrFun (hh x) u)
    simp only [this, sub_add_cancel]

/-- A side of an immersed annulus that runs along an immersed closed curve covers it a number of
times that is not zero. -/
theorem exists_side {γ c : ℝ → ℝ × ℝ} {α : Circle → Circle} (hγ : IsImmersedCurve γ)
    (hα : Continuous α) (hc : ContDiff ℝ ∞ c) (hc0 : ∀ x, deriv c x ≠ 0)
    (h : ∀ x t, α (Circle.exp (2 * π * x)) = Circle.exp (2 * π * t) →
      torusPoint (c x) = torusPoint (γ t)) :
    ∃ (φ : ℝ → ℝ) (e : ℤ) (k : ℤ × ℤ), ContDiff ℝ ∞ φ ∧ e ≠ 0 ∧ (∀ x, φ (x + 1) = φ x + e) ∧
      ∀ x, c x = γ (φ x) + latticePoint k := by
  obtain ⟨g, hg, hgα⟩ := exists_lift (G := fun x : ℝ => (α (Circle.exp (2 * π * x)), 1))
    (by fun_prop)
  set φ : ℝ → ℝ := fun x => (g x).1
  have hφ : Continuous φ := by fun_prop
  have hφα (x : ℝ) : α (Circle.exp (2 * π * x)) = Circle.exp (2 * π * φ x) :=
    (congrArg Prod.fst (hgα x)).symm
  obtain ⟨m, hm⟩ := exists_eq_add_latticePoint (r := fun x => g (x + 1)) (r' := g) (by fun_prop) hg
    fun x => by rw [hgα, hgα, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  obtain ⟨k, hk⟩ := exists_eq_add_latticePoint hc.continuous (hγ.1.1.comp hφ)
    fun x => h x _ (hφα x)
  have hd (t : ℝ) : Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ t) := by
    rw [mfderiv_eq_fderiv]
    refine (injective_iff_map_eq_zero _).2 fun (v : ℝ) hv => ?_
    have h1 : v • deriv γ t = 0 := (fderiv_eq_smul_deriv v).symm.trans hv
    exact (smul_eq_zero.1 h1).resolve_right (hγ.2.2 t)
  have hs : ContDiff ℝ ∞ φ := contMDiff_iff_contDiff.1
    (contMDiff_of_comp_immersion hγ.2.1.contMDiff hd hφ (by
      rw [show γ ∘ φ = fun x => c x - latticePoint k from funext fun x => by simp [hk x]]
      exact (hc.sub contDiff_const).contMDiff))
  refine ⟨φ, m.1, k, hs, fun hm0 => ?_, fun x => congrArg Prod.fst (hm x), hk⟩
  obtain ⟨x, -, hx⟩ := exists_deriv_eq_zero (f := φ) zero_lt_one hφ.continuousOn (by
    have := congrArg Prod.fst (hm 0)
    simpa [φ, latticePoint, hm0] using this.symm)
  refine hc0 x ?_
  have h1 : HasDerivAt c (deriv φ x • deriv γ (φ x)) x := by
    rw [show c = fun x => γ (φ x) + latticePoint k from funext hk]
    exact (((hγ.2.1.differentiable (by simp)) (φ x)).hasDerivAt.scomp x
      ((hs.differentiable (by simp)) x).hasDerivAt).add_const _
  rw [h1.deriv, hx, zero_smul]

/-- The linear maps of the plane with non-zero determinant are the injective ones. -/
theorem cross_ne_zero_iff {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} :
    cross (L (1, 0)) (L (0, 1)) ≠ 0 ↔ Injective L := by
  have hL (v : ℝ × ℝ) : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  refine ⟨fun h => (injective_iff_map_eq_zero L).2 fun v hv => ?_, fun h h0 => ?_⟩
  · rw [hL, Prod.ext_iff] at hv
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.fst_zero,
      Prod.snd_zero] at hv
    have h1 : v.1 * cross (L (1, 0)) (L (0, 1)) = 0 := by
      simp only [cross]
      linear_combination (L (0, 1)).2 * hv.1 - (L (0, 1)).1 * hv.2
    have h2 : v.2 * cross (L (1, 0)) (L (0, 1)) = 0 := by
      simp only [cross]
      linear_combination (L (1, 0)).1 * hv.2 - (L (1, 0)).2 * hv.1
    exact Prod.ext ((mul_eq_zero.1 h1).resolve_right h) ((mul_eq_zero.1 h2).resolve_right h)
  · simp only [cross] at h0
    have h1 := h (a₁ := ((L (0, 1)).2, -(L (1, 0)).2)) (a₂ := 0) (by
      rw [hL, map_zero]
      ext <;> simp <;> linarith)
    have h2 := h (a₁ := ((L (0, 1)).1, -(L (1, 0)).1)) (a₂ := 0) (by
      rw [hL, map_zero]
      ext <;> simp <;> linarith)
    have h3 := h (a₁ := (1, 0)) (a₂ := 0) (by
      rw [map_zero]
      exact Prod.ext (neg_eq_zero.1 (congrArg Prod.snd h2)) (neg_eq_zero.1 (congrArg Prod.snd h1)))
    exact one_ne_zero (congrArg Prod.fst h3)

/-- A periodic strip in the plane gives an immersed annulus in the punctured torus. -/
theorem exists_annulus_of_strip {γ γ' : ℝ → ℝ × ℝ} (hγ : IsClosedCurve γ) (hγ' : IsClosedCurve γ')
    (h : BoundsImmersedAnnulus γ γ') :
    ∃ (F : Circle × unitInterval → Circle × Circle) (α β : Circle → Circle),
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) ∞ F ∧ Continuous α ∧ Continuous β ∧
      (∀ y, Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) F y) ∧ F y ≠ 1) ∧
      ∀ z t, (α z = Circle.exp (2 * π * t) → F (z, 0) = torusPoint (γ t)) ∧
        (β z = Circle.exp (2 * π * t) → F (z, 1) = torusPoint (γ' t)) := by
  obtain ⟨f, φ, ψ, p, q, e, e', hf, hφ, hψ, -, -, hper, him, hside⟩ := h
  have hexp (s : ℝ) (m : ℤ) : Circle.exp (2 * π * (s + m)) = Circle.exp (2 * π * s) :=
    exp_eq_iff.2 ⟨m, rfl⟩
  obtain ⟨F', hF'⟩ := exists_circleMap (fun x (u : unitInterval) => torusPoint (f (x, u))) fun x =>
    funext fun u => by rw [(hper x u).1]; exact torusPoint_eq_iff.2 ⟨q, rfl⟩
  obtain ⟨α, hα⟩ := exists_circleMap (fun x => Circle.exp (2 * π * φ x)) fun x => by
    rw [(hper x 0).2.1, hexp]
  obtain ⟨β, hβ⟩ := exists_circleMap (fun x => Circle.exp (2 * π * ψ x)) fun x => by
    rw [(hper x 0).2.2, hexp]
  have hF (x : ℝ) (u : unitInterval) :
      uncurry F' (Circle.exp (2 * π * x), u) = torusPoint (f (x, u)) := congrFun (hF' x) u
  have hc {δ : Circle → Circle} {θ : ℝ → ℝ} (hθ : Continuous θ)
      (hδ : ∀ x, δ (Circle.exp (2 * π * x)) = Circle.exp (2 * π * θ x)) : Continuous δ := by
    have hq : Topology.IsQuotientMap fun t : ℝ => Circle.exp (2 * π * t) :=
      ((isLocalDiffeomorph_circleExp_mul (n := ∞) Real.two_pi_pos.ne').isOpenMap).isQuotientMap
        (by fun_prop) fun z => ⟨_, exp_arg_div z⟩
    rw [hq.continuous_iff, show δ ∘ (fun t : ℝ => Circle.exp (2 * π * t)) =
      fun x => Circle.exp (2 * π * θ x) from funext hδ]
    fun_prop
  refine ⟨uncurry F', α, β, contMDiff_of_lift hf hF, hc hφ.continuous hα, hc hψ.continuous hβ,
    fun y => ?_, fun z t => ?_⟩
  · obtain ⟨⟨x, u⟩, rfl⟩ := strip_surjective y
    obtain ⟨h1, h2⟩ := him x u u.2
    refine ⟨(injective_mfderiv_iff hf hF x u).2 (cross_ne_zero_iff.1 h1), fun h => ?_⟩
    obtain ⟨k, hk⟩ := torusPoint_eq_one_iff.1 ((hF x u).symm.trans h)
    exact h2 k hk
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ, Circle.exp (2 * π * x) = z := ⟨_, exp_arg_div z⟩
    have hγe {δ : ℝ → ℝ × ℝ} (hδ : IsClosedCurve δ) {s : ℝ}
        (h : Circle.exp (2 * π * s) = Circle.exp (2 * π * t)) :
        torusPoint (δ s) = torusPoint (δ t) := by
      obtain ⟨m, rfl⟩ := exp_eq_iff.1 h
      obtain ⟨p, hp⟩ := hδ.2.1
      exact torusPoint_eq_iff.2 ⟨m • p, by rw [apply_add_intCast hp, latticePoint_zsmul]⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hF x 0]
      rw [hα] at h
      exact (congrArg torusPoint (hside x).1).trans (hγe hγ h)
    · rw [hF x 1]
      rw [hβ] at h
      exact (torusPoint_eq_iff.2 ⟨p, (hside x).2⟩).trans (hγe hγ' h)

end TorusAnnulus

open TorusAnnulus

/-- **Immersed annuli in the punctured torus.**  Two immersed closed curves cobound an immersed
annulus exactly when there is a smooth immersion of `S¹ × [0, 1]` in the torus that misses the
puncture and whose two sides run along the two curves. -/
theorem boundsImmersedAnnulus_iff {γ γ' : ℝ → ℝ × ℝ} (hγ : IsImmersedCurve γ)
    (hγ' : IsImmersedCurve γ') :
    BoundsImmersedAnnulus γ γ' ↔
      ∃ (F : Circle × unitInterval → Circle × Circle) (α β : Circle → Circle),
        ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) ∞ F ∧ Continuous α ∧ Continuous β ∧
        (∀ y, Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) F y) ∧ F y ≠ 1) ∧
        ∀ z t, (α z = Circle.exp (2 * π * t) → F (z, 0) = torusPoint (γ t)) ∧
          (β z = Circle.exp (2 * π * t) → F (z, 1) = torusPoint (γ' t)) := by
  refine ⟨exists_annulus_of_strip hγ.1 hγ'.1, ?_⟩
  rintro ⟨F, α, β, hF, hα, hβ, him, hside⟩
  obtain ⟨g, hg, hgF'⟩ := exists_lift (G := fun y : ℝ × ℝ =>
    F (Circle.exp (2 * π * y.1), projIcc 0 1 zero_le_one y.2))
    (hF.continuous.comp (by fun_prop))
  have hgF (x : ℝ) (u : unitInterval) : torusPoint (g (x, u)) = F (Circle.exp (2 * π * x), u) := by
    rw [hgF', projIcc_val]
  obtain ⟨q, hq⟩ := exists_eq_add_latticePoint (r := fun y => g (y.1 + 1, y.2)) (r' := g)
    (by fun_prop) hg fun y => by
      rw [hgF', hgF', mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  obtain ⟨f, hf, hper, hfg⟩ := exists_contDiff_extension (contDiffOn_lift hg hF hgF)
    fun x u => hq (x, u)
  have hfF (x : ℝ) (u : unitInterval) : F (Circle.exp (2 * π * x), u) = torusPoint (f (x, u)) := by
    rw [hfg x u u.2, hgF]
  have hc (x u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      cross (fderiv ℝ f (x, u) (1, 0)) (fderiv ℝ f (x, u) (0, 1)) ≠ 0 :=
    cross_ne_zero_iff.2 ((injective_mfderiv_iff hf hfF x ⟨u, hu⟩).1 (him _).1)
  have hd (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (x : ℝ) : deriv (fun x => f (x, u)) x ≠ 0 := by
    have h1 : HasDerivAt (fun x => f (x, u)) (fderiv ℝ f (x, u) (1, 0)) x :=
      ((hf.differentiable (by simp)) (x, u)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x u))
    rw [h1.deriv]
    intro h0
    exact hc x u hu (by simp [h0, cross])
  have hs (u : ℝ) : ContDiff ℝ ∞ fun x => f (x, u) := hf.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨φ, e, k, hφ, he, hφe, hk⟩ := exists_side hγ hα (hs 0) (hd 0 (by simp)) fun x t h =>
    (hfF x 0).symm.trans ((hside _ t).1 h)
  obtain ⟨ψ, e', k', hψ, he', hψe, hk'⟩ := exists_side hγ' hβ (hs 1) (hd 1 (by simp)) fun x t h =>
    (hfF x 1).symm.trans ((hside _ t).2 h)
  refine ⟨fun y => f y - latticePoint k, φ, ψ, k' - k, q, e, e', hf.sub contDiff_const, hφ, hψ, he,
    he', fun x u => ⟨?_, hφe x, hψe x⟩, fun x u hu => ⟨?_, fun n hn => ?_⟩, fun x => ⟨?_, ?_⟩⟩
  · simp only [hper]
    abel
  · simpa only [fderiv_sub_const] using hc x u hu
  · refine (him (Circle.exp (2 * π * x), ⟨u, hu⟩)).2 ?_
    rw [hfF]
    exact torusPoint_eq_one_iff.2 ⟨n + k, by rw [latticePoint_add, ← hn, sub_add_cancel]⟩
  · simp only [hk, add_sub_cancel_right]
  · simp only [hk', sub_eq_add_neg, latticePoint_add, latticePoint_neg, add_assoc]

end BorderedFloer
