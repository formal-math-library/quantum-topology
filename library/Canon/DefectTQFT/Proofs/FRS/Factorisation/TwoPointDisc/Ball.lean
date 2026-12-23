/-
The round ball as the connecting manifold of a two-point disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Chart
import Canon.DefectTQFT.Proofs.FRS.Filling.Carried
import Canon.Lemmas.DefectTQFT.FRS.FlatDouble
import Canon.Lemmas.DefectTQFT.Manifold.BoundaryRatio
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# The ball over a two-point disc

For a double of a two-point disc there is a positive function `g` with `h = g² (1 - x² - y²)` in
the coordinates, and the round ball is carried to the connecting manifold by sending `(x, y, z)`
to the point over `(x, z)` at the height `y g`.  So a manifold read as the round ball, with the
coordinates of the double on its end, is the connecting manifold.

## Main definitions

* `DefectTQFT.FRS.TwoPointDisc.spread`, `DefectTQFT.FRS.TwoPointDisc.flatten`: the two maps.

## Main results

* `DefectTQFT.FRS.TwoPointDisc.exists_ratio`: the function.
* `DefectTQFT.FRS.TwoPointDisc.isConnectingManifold_spread`: the connecting manifold.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set Filter Function DGGPR
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.TwoPointDisc

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U}
  {ψ' : boundaryFields k N M U'} (T : TwoPointDisc A M N U U' ψ ψ')

/-- The height over the unit circle. -/
def discHeight (x : T.sheet.carrier) : ℝ :=
  1 - (T.coord x).1 ^ 2 - (T.coord x).2 ^ 2

theorem contMDiff_discHeight : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ T.discHeight :=
  (show ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 - p.1 ^ 2 - p.2 ^ 2 by fun_prop).contMDiff.comp
    T.coord_smooth

/-- The equation of a double is a square times that of the circle. -/
theorem exists_ratio (D : Double T.sheet) :
    ∃ g : T.sheet.carrier → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g ∧ (∀ x, 0 < g x) ∧
      ∀ x, D.height x = g x ^ 2 * T.discHeight x := by
  obtain ⟨φ, hφ⟩ := T.exists_diffeomorph
  have e : T.discHeight = FlatDisc.flatHeight ∘ φ.symm := funext fun x => by
    show T.discHeight x = FlatDisc.flatHeight (φ.symm x)
    rw [FlatDisc.flatHeight, ← hφ, φ.apply_symm_apply]
    rfl
  have hd := FlatDisc.isBoundaryDefining_flatHeight
  obtain ⟨hz, hr⟩ := Manifold.HalfSpace.regularEquation_comp φ.symm hd.contMDiff hd.eq_zero_iff
    hd.mfderiv_ne_zero
  obtain ⟨q, hq, hqpos, hqe⟩ := Manifold.HalfSpace.exists_contMDiff_pos_eq_mul
    (h := T.discHeight) (h' := D.height) T.contMDiff_discHeight
    (fun x => by rw [e]; exact hd.nonneg _) (fun x => by rw [e]; exact hz x)
    (fun x hx => by rw [e]; exact hr x hx) D.isBoundaryDefining.contMDiff
    D.isBoundaryDefining.nonneg D.isBoundaryDefining.eq_zero_iff
    D.isBoundaryDefining.mfderiv_ne_zero
  refine ⟨fun x => √(q x), fun x => (Real.contDiffAt_sqrt (hqpos x).ne').comp_contMDiffAt (hq x),
    fun x => Real.sqrt_pos.2 (hqpos x), fun x => ?_⟩
  rw [Real.sq_sqrt (hqpos x).le]
  exact hqe x

variable (g : T.sheet.carrier → ℝ)

/-- The point `(x, y, z)` of space to the point over `(x, z)` at height `y g`. -/
def spread (p : ℝ × ℝ × ℝ) : T.sheet.carrier × ℝ :=
  (T.pt (p.1, p.2.2), p.2.1 * g (T.pt (p.1, p.2.2)))

/-- The inverse of `spread`. -/
def flatten (z : T.sheet.carrier × ℝ) : ℝ × ℝ × ℝ :=
  ((T.coord z.1).1, z.2 / g z.1, (T.coord z.1).2)

theorem plane_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ roundBall) : (p.1, p.2.2) ∈ unitDisc := by
  have h : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1 := hp
  show p.1 ^ 2 + p.2.2 ^ 2 ≤ 1
  nlinarith [sq_nonneg p.2.1]

variable {T g}

theorem spread_flatten (hg : ∀ x, 0 < g x) (z : T.sheet.carrier × ℝ) :
    T.spread g (T.flatten g z) = z := by
  have e : T.pt ((T.coord z.1).1, (T.coord z.1).2) = z.1 := T.pt_coord z.1
  refine Prod.ext e ?_
  show z.2 / g z.1 * g (T.pt ((T.coord z.1).1, (T.coord z.1).2)) = z.2
  rw [e, div_mul_cancel₀ _ (hg _).ne']

theorem flatten_spread (hg : ∀ x, 0 < g x) {p : ℝ × ℝ × ℝ} (hp : (p.1, p.2.2) ∈ unitDisc) :
    T.flatten g (T.spread g p) = p := by
  have e := T.coord_pt hp
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (T.coord (T.pt (p.1, p.2.2))).1 = p.1
    rw [e]
  rotate_left
  · show (T.coord (T.pt (p.1, p.2.2))).2 = p.2.2
    rw [e]
  show p.2.1 * g (T.pt (p.1, p.2.2)) / g (T.pt (p.1, p.2.2)) = p.2.1
  rw [mul_div_cancel_right₀ _ (hg _).ne']

theorem contMDiffOn_spread (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (T.spread g)
      {p | (p.1, p.2.2) ∈ unitDisc} := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ × ℝ => T.pt (p.1, p.2.2))
      {p | (p.1, p.2.2) ∈ unitDisc} :=
    T.contMDiffOn_pt.comp (show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1, p.2.2) by
      fun_prop).contMDiff.contMDiffOn fun p hp => hp
  exact h1.prodMk ((show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 by
    fun_prop).contMDiff.contMDiffOn.mul (hg.comp_contMDiffOn h1))

theorem contMDiff_flatten (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g) (hpos : ∀ x, 0 < g x) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (T.flatten g) := by
  have hc := T.coord_smooth.comp
    (contMDiff_fst (I := 𝓡∂ 2) (J := 𝓘(ℝ, ℝ)) (M := T.sheet.carrier) (N := ℝ))
  have hi : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun x => (g x)⁻¹ := fun x =>
    (contDiffAt_inv ℝ (hpos x).ne').comp_contMDiffAt (hg x)
  have h2 : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun z : T.sheet.carrier × ℝ => z.2 / g z.1 :=
    (contMDiff_snd.mul (hi.comp contMDiff_fst)).congr fun z => div_eq_mul_inv _ _
  exact ((show ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 by fun_prop).contMDiff.comp hc).prodMk_space
    (h2.prodMk_space ((show ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 by fun_prop).contMDiff.comp hc))

theorem mdifferentiableAt_spread (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g) {p : ℝ × ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2.2 ^ 2 < 1) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T.spread g) p := by
  refine (((contMDiffOn_spread hg) p hp.le).contMDiffAt ?_).mdifferentiableAt (by simp)
  exact mem_of_superset ((isOpen_lt (f := fun q : ℝ × ℝ × ℝ => q.1 ^ 2 + q.2.2 ^ 2)
    (g := fun _ => (1 : ℝ)) (by fun_prop) continuous_const).mem_nhds hp)
    fun q hq => le_of_lt (α := ℝ) hq

theorem bijective_mfderiv_flatten (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g) (hpos : ∀ x, 0 < g x)
    (z : T.sheet.carrier × ℝ) :
    Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) (T.flatten g) z) := by
  set L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) (T.flatten g) z with hL
  have hi : Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
    have hd := ((contMDiff_flatten hg hpos).mdifferentiable (by simp) z)
    let P : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    have hP := mfderiv_comp_apply z (P.differentiableAt.mdifferentiableAt) hd v
    rw [mfderiv_eq_fderiv, P.fderiv] at hP
    have hc := mfderiv_comp_apply z (f := Prod.fst) (T.coord_smooth.mdifferentiableAt (by simp))
      (mdifferentiableAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ))) v
    rw [mfderiv_fst] at hc
    have h1 : T.rate (show TangentSpace (𝓡∂ 2) z.1 from v.1) = 0 :=
      (hc.symm.trans hP).trans ((congrArg P (show L v = 0 from hv)).trans (map_zero P))
    have hv1 : v.1 = 0 := T.eq_zero_of_rate h1
    have hm := mfderiv_comp_apply z (g := fun q : ℝ × ℝ × ℝ => q.2.1) (by fun_prop :
      DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ => q.2.1) (T.flatten g z)).mdifferentiableAt hd v
    have hvert : mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
        (fun q : T.sheet.carrier × ℝ => q.2 / g q.1) z
          ((0, v.2) : EuclideanSpace ℝ (Fin 2) × ℝ) = (g z.1)⁻¹ * v.2 := by
      have hs : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
          (fun q : T.sheet.carrier × ℝ => q.2 / g q.1) z := by
        have hi : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun x => (g x)⁻¹ := fun x =>
          (contDiffAt_inv ℝ (hpos x).ne').comp_contMDiffAt (hg x)
        exact (((contMDiff_snd.mul (hi.comp contMDiff_fst)).congr
          fun q => div_eq_mul_inv _ _) z).mdifferentiableAt (by simp)
      have hcol := mfderiv_comp_apply z.2 (f := fun t : ℝ => ((z.1, t) : T.sheet.carrier × ℝ))
        hs (mdifferentiableAt_const.prodMk mdifferentiableAt_id) v.2
      rw [mfderiv_prod_right] at hcol
      refine hcol.symm.trans ?_
      have e : (fun q : T.sheet.carrier × ℝ => q.2 / g q.1) ∘
          (fun t : ℝ => ((z.1, t) : T.sheet.carrier × ℝ)) = fun t : ℝ => (g z.1)⁻¹ * t :=
        funext fun t => div_eq_inv_mul t (g z.1)
      rw [e, mfderiv_eq_fderiv]
      exact (congrArg (fun F : ℝ →L[ℝ] ℝ => F v.2)
        ((hasFDerivAt_id z.2).const_mul (g z.1)⁻¹).fderiv).trans rfl
    refine Prod.ext hv1 ?_
    have ev : (v : EuclideanSpace ℝ (Fin 2) × ℝ) = (0, v.2) := Prod.ext hv1 rfl
    have h0 : ((g z.1)⁻¹ * v.2 : ℝ) = 0 := by
      rw [← hvert, ← ev]
      refine hm.trans ?_
      rw [show mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) (T.flatten g) z v = 0 from hv]
      exact map_zero _
    exact (mul_eq_zero.1 h0).resolve_left (inv_ne_zero (hpos _).ne')
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
    (by simp)).1 hi⟩

/-- The differential of `spread` over the plane `y = 0`. -/
theorem mfderiv_spread_mid (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g) {p : ℝ × ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2.2 ^ 2 < 1) (h0 : p.2.1 = 0) (w : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T.spread g) p w :
        EuclideanSpace ℝ (Fin 2) × ℝ) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) T.pt (p.1, p.2.2) (w.1, w.2.2),
        w.2.1 * g (T.pt (p.1, p.2.2))) := by
  let P : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hpt : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) T.pt (P p) :=
    ((T.contMDiffOn_pt (p.1, p.2.2) hp.le).contMDiffAt (mem_of_superset
      ((isOpen_lt (f := fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) (g := fun _ => (1 : ℝ))
        (by fun_prop) continuous_const).mem_nhds hp)
      fun q hq => le_of_lt (α := ℝ) hq)).mdifferentiableAt (by simp)
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (T.pt ∘ P) p :=
    hpt.comp p P.differentiableAt.mdifferentiableAt
  have hG : DifferentiableAt ℝ (g ∘ T.pt ∘ P) p :=
    mdifferentiableAt_iff_differentiableAt.1 ((hg.mdifferentiable (by simp) _).comp p h1)
  let Y : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have h2 : DifferentiableAt ℝ (fun q => Y q * (g ∘ T.pt ∘ P) q) p := Y.differentiableAt.mul hG
  have e1 := mfderiv_comp_apply p hpt P.differentiableAt.mdifferentiableAt w
  rw [mfderiv_eq_fderiv, P.fderiv] at e1
  have e := DFunLike.congr_fun (mfderiv_prodMk h1 h2.mdifferentiableAt) w
  rw [mfderiv_eq_fderiv, fderiv_fun_mul Y.differentiableAt hG] at e
  refine e.trans (Prod.ext e1 ?_)
  show Y p * fderiv ℝ (g ∘ T.pt ∘ P) p w + g (T.pt (p.1, p.2.2)) * fderiv ℝ Y p w = _
  rw [Y.fderiv, show Y p = 0 from h0, zero_mul, zero_add, mul_comm]
  rfl

/-- The flattening preserves orientation. -/
theorem preserves_flatten (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g) (hpos : ∀ x, 0 < g x) :
    (T.sheet.orientation.prod realLine).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (T.flatten g) := by
  intro z
  have hpre : IsPreconnected (univ : Set (T.sheet.carrier × ℝ)) := by
    have h1 : IsPreconnected (univ : Set T.sheet.carrier) := by
      have hstar : StarConvex ℝ (0 : ℝ × ℝ) unitDisc := fun q hq a b ha hb hab => by
        have hq' : q.1 ^ 2 + q.2 ^ 2 ≤ 1 := hq
        show (a • (0 : ℝ × ℝ) + b • q).1 ^ 2 + (a • (0 : ℝ × ℝ) + b • q).2 ^ 2 ≤ 1
        simp only [smul_zero, zero_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow]
        nlinarith [sq_nonneg q.1, sq_nonneg q.2]
      have e : T.pt '' unitDisc = univ :=
        eq_univ_of_forall fun x => ⟨_, T.coord_mem x, T.pt_coord x⟩
      rw [← e]
      exact (hstar.isPathConnected (by simp [unitDisc])).isConnected.isPreconnected.image _
        T.contMDiffOn_pt.continuousOn
    rw [← univ_prod_univ]
    exact h1.prod isPreconnected_univ
  have hflat := contMDiff_flatten hg hpos
  refine Manifold.Orientation.PreservesAt.of_isPreconnected hpre
    (fun y _ => (hflat y).of_le (by simp)) (fun y _ => bijective_mfderiv_flatten hg hpos y)
    (x₀ := T.spread g 0) trivial ?_ trivial
  let turnCyclic : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := frameMap (0, 0, 1) (1, 0, 0) (0, 1, 0)
  have h00 : turnCyclic 0 = 0 := map_zero _
  have hturn := preservesAt_space_of_det3_pos (f := turnCyclic) (q := 0) (by
    rw [turnCyclic.fderiv]
    simp [turnCyclic, frameMap_apply, det3])
  have hint : (0 : ℝ × ℝ × ℝ).1 ^ 2 + (0 : ℝ × ℝ × ℝ).2.2 ^ 2 < 1 := by simp
  have hsd := mdifferentiableAt_spread (T := T) hg hint
  have hcomp : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (T.spread g ∘ turnCyclic) 0 :=
    (h00.symm ▸ hsd : MDifferentiableAt _ _ (T.spread g) (turnCyclic 0)).comp 0
      turnCyclic.differentiableAt.mdifferentiableAt
  have hid : T.flatten g ∘ (T.spread g ∘ turnCyclic) =ᶠ[𝓝 0] turnCyclic := by
    filter_upwards [((isOpen_lt (g := fun _ => (1 : ℝ))
      (f := fun q : ℝ × ℝ × ℝ => (turnCyclic q).1 ^ 2 + (turnCyclic q).2.2 ^ 2)
      (by fun_prop) continuous_const).mem_nhds (by simp [h00]))] with q hq
    exact flatten_spread hpos (le_of_lt (α := ℝ) hq)
  have key : (T.spread g ∘ turnCyclic) 0 = T.spread g 0 := congrArg (T.spread g) h00
  rw [← key]
  refine Manifold.Orientation.PreservesAt.of_comp_right ?_
    (hturn.congr_of_eventuallyEq hid.symm) (hflat.mdifferentiableAt (by simp)) hcomp
  set u : EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) T.pt (0, 0) (0, 1) with hu
  set v : EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) T.pt (0, 0) (1, 0) with hv
  have hcol := mfderiv_comp 0 (h00.symm ▸ hsd : MDifferentiableAt _ _ (T.spread g) (turnCyclic 0))
    turnCyclic.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, turnCyclic.fderiv] at hcol
  have ha : ∀ w : ℝ × ℝ × ℝ,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T.spread g ∘ turnCyclic) 0 w =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T.spread g) 0 (turnCyclic w) := fun w => by
    rw [hcol, h00]
    rfl
  refine preservesAt_slab (u := u) (v := v) (a := 0) (b := 0) (β := g (T.pt (0, 0))) ?_ (hpos _)
    ?_ ?_ ?_
  · rw [key]
    refine (T.isPositivePair_iff _ _).2 ?_
    rw [hu, hv]
    have k : (0 : ℝ × ℝ).1 ^ 2 + (0 : ℝ × ℝ).2 ^ 2 < 1 := by simp
    erw [T.rate_mfderiv_pt k, T.rate_mfderiv_pt k]
    norm_num
  · refine (ha _).trans ?_
    erw [frameMap_apply]
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, _root_.mul_one, Prod.mk_add_mk, add_zero]
    exact (mfderiv_spread_mid hg (p := 0) hint rfl _).trans (Prod.ext rfl (by simp))
  · refine (ha _).trans ?_
    erw [frameMap_apply]
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, _root_.mul_one, Prod.mk_add_mk, add_zero,
      zero_add]
    exact (mfderiv_spread_mid hg (p := 0) hint rfl _).trans (Prod.ext rfl (by simp))
  · refine (ha _).trans ?_
    erw [frameMap_apply]
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, _root_.mul_one, Prod.mk_add_mk, add_zero,
      zero_add]
    refine (mfderiv_spread_mid hg (p := 0) hint rfl _).trans (Prod.ext ?_ (by simp))
    simp only [zero_smul, add_zero]
    exact map_zero _

/-- A manifold read as the round ball, with the coordinates of the double on its end, is the
connecting manifold. -/
theorem isConnectingManifold_spread [RightRigidCategory C] {D : Double T.sheet}
    (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g) (hpos : ∀ x, 0 < g x)
    (hh : ∀ x, D.height x = g x ^ 2 * T.discHeight x)
    {coord : D.surface.surface.carrier → Fin 1 × (ℝ × ℝ × ℝ)} (hco : IsDiscDoubleCoord T D coord)
    {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
    {Ψ : W.carrier → Fin 1 × (ℝ × ℝ × ℝ)} (hinj : Function.Injective Ψ)
    (hrange : range Ψ = univ ×ˢ roundBall)
    (hs : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun z => (Ψ z).2)
    (hor : W.orientation.Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) fun z => (Ψ z).2)
    (hout : ∀ s, Ψ (W.outEnd s) = coord s) :
    D.IsConnectingManifold W (fun z => T.spread g (Ψ z).2) := by
  have hmem : ∀ z, (Ψ z).2 ∈ roundBall := fun z =>
    (hrange ▸ mem_range_self z : Ψ z ∈ univ ×ˢ roundBall).2
  have hplane : ∀ z, ((Ψ z).2.1, (Ψ z).2.2.2) ∈ unitDisc := fun z => plane_mem (hmem z)
  have hflat : ∀ z, T.flatten g (T.spread g (Ψ z).2) = (Ψ z).2 := fun z =>
    flatten_spread hpos (hplane z)
  have he : ContMDiff (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ fun z => T.spread g (Ψ z).2 :=
    (contMDiffOn_spread hg).comp_contMDiff hs hplane
  have hG := contMDiff_flatten (T := T) hg hpos
  refine ⟨he, fun a b h => hinj (Prod.ext (Subsingleton.elim _ _)
    ((hflat a).symm.trans ((congrArg (T.flatten g) h).trans (hflat b)))), fun z => ?_, ?_,
    fun s => ?_⟩
  · refine Manifold.Orientation.PreservesAt.of_comp_left (preserves_flatten hg hpos _) ?_
      (hG.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))
    exact (hor z).congr_of_eventuallyEq (Eventually.of_forall fun y => (hflat y).symm)
  · refine Subset.antisymm (range_subset_iff.2 fun z => ?_) fun p hp => ?_
    · show ((Ψ z).2.2.1 * g _) ^ 2 ≤ D.height (T.pt ((Ψ z).2.1, (Ψ z).2.2.2))
      rw [hh, discHeight, T.coord_pt (hplane z), mul_pow, mul_comm]
      have h : (Ψ z).2.1 ^ 2 + (Ψ z).2.2.1 ^ 2 + (Ψ z).2.2.2 ^ 2 ≤ 1 := hmem z
      exact mul_le_mul_of_nonneg_left (by dsimp only; linarith) (sq_nonneg _)
    · have hball : T.flatten g p ∈ roundBall := by
        have h : p.2 ^ 2 ≤ g p.1 ^ 2 * T.discHeight p.1 := (hh p.1) ▸ hp
        show (T.coord p.1).1 ^ 2 + (p.2 / g p.1) ^ 2 + (T.coord p.1).2 ^ 2 ≤ 1
        have h2 : (p.2 / g p.1) ^ 2 ≤ T.discHeight p.1 := by
          rw [div_pow, div_le_iff₀ (pow_pos (hpos _) 2), mul_comm]
          exact h
        rw [discHeight] at h2
        linarith
      obtain ⟨z, hz⟩ : ((0 : Fin 1), T.flatten g p) ∈ range Ψ := hrange ▸ ⟨trivial, hball⟩
      exact ⟨z, by simp only [hz]; exact spread_flatten hpos p⟩
  · show T.spread g (Ψ (W.outEnd s)).2 = D.incl s
    rw [hout, hco s]
    set x := (D.incl s).1
    set t := (D.incl s).2
    have e : T.pt ((T.coord x).1, (T.coord x).2) = x := T.pt_coord x
    refine Prod.ext e ?_
    show (if 0 ≤ t then (1 : ℝ) else -1) * √(1 - (T.coord x).1 ^ 2 - (T.coord x).2 ^ 2) *
      g (T.pt ((T.coord x).1, (T.coord x).2)) = t
    rw [e]
    have hl : t ^ 2 = g x ^ 2 * T.discHeight x :=
      (show D.incl s ∈ {q : T.sheet.carrier × ℝ | q.2 ^ 2 = D.height q.1} from
        D.range_incl ▸ mem_range_self s).trans (hh x)
    have habs : |t| = g x * √(T.discHeight x) := by
      rw [← Real.sqrt_sq_eq_abs, hl, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hpos x).le]
    rw [show √(1 - (T.coord x).1 ^ 2 - (T.coord x).2 ^ 2) = √(T.discHeight x) from rfl]
    split_ifs with h
    · rw [_root_.one_mul, mul_comm, ← habs, abs_of_nonneg h]
    · rw [neg_mul, _root_.one_mul, neg_mul, mul_comm, ← habs, abs_of_neg (not_le.1 h), neg_neg]

end DefectTQFT.FRS.TwoPointDisc

end
