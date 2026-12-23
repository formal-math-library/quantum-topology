/-
The folded map is a local diffeomorphism inside and across the identified discs.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.Fibres
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapCoord
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CircleBand

/-!
# The folded map is a local diffeomorphism

Inside the filling of the cut sheet the folded map is a local diffeomorphism.  If the collar of the
filling is vertical over the caps, it is one across the glued discs near their centres too: the
signed depth goes to the angle along the new core and the disc, linearly, to the disc about it.

## Main results

* `DefectTQFT.FRS.CircleColumn.isLocalDiffeomorphAt_foldGlue`: inside.
* `DefectTQFT.FRS.CircleColumn.exists_foldGlue_signed`: across a glued disc near its centre.
-/

open CategoryTheory MonoidalCategory Set Filter Function DGGPR
open DefectTQFT.RoundSphere (S2 ofSpace)
open DefectTQFT.RoundSheets (spacePoint)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.CircleColumn

open CircleFold

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ} {i j i' j' : C} {φ : bulkFields k A i j}
  {φ' : bulkFields k A i' j'} {Y : CircleCut X f r i j i' j' φ φ'} {D : Double X}
  {D' : Double Y.sheet}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {eX : W.carrier → X.carrier × ℝ} {τ : Circle × ℂ → W.carrier} {S : RT.TubeSurgery W τ}
  {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
  {eY : W'.carrier → Y.sheet.carrier × ℝ}
  {b : Bool} {p : ℝ × ℝ × ℝ}

/-- Relative levels and levels are coordinates of one another where `h` is positive. -/
theorem isLocalDiffeomorphAt_level {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace 2) Z] {h : Z → ℝ} (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ h)
    {a : Z × ℝ} (ha : 0 < h a.1) :
    IsLocalDiffeomorphAt ((𝓡∂ 2).prod 𝓘(ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞
      (fun y : Z × ℝ => (y.1, y.2 * √(h y.1))) a := by
  have ho : IsOpen {y : Z × ℝ | 0 < h y.1} :=
    isOpen_lt continuous_const (hs.continuous.comp continuous_fst)
  have hsqrt : ∀ y : Z × ℝ, 0 < h y.1 →
      ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun c : Z × ℝ => √(h c.1)) y := fun y hy =>
    ((contDiffAt_id.sqrt hy.ne').contMDiffAt).comp y ((hs _).comp y contMDiffAt_fst)
  refine isLocalDiffeomorphAt_of_inverseOn (f := fun y : Z × ℝ => (y.1, y.2 * √(h y.1)))
    (g := fun y : Z × ℝ => (y.1, y.2 / √(h y.1))) ho ho
    (fun y hy => ⟨hy, Prod.ext rfl (mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hy).ne'),
      contMDiffAt_fst.prodMk (contMDiffAt_snd.mul (hsqrt y hy))⟩)
    (fun y hy => ⟨hy, Prod.ext rfl (show y.2 / √(h y.1) * √(h y.1) = y.2 from
        div_mul_cancel₀ _ (Real.sqrt_pos.2 hy).ne'),
      contMDiffAt_fst.prodMk (contMDiffAt_snd.div₀ (hsqrt y hy) (Real.sqrt_pos.2 hy).ne')⟩) ha

/-- A collar of a circle, read on the round sphere, is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_collar (hf : IsCircleCollar X f r) {y : S2}
    (hy : spacePoint y ∈ equatorialAnnulus r) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡∂ 2) ∞ (f ∘ spacePoint) y := by
  obtain ⟨hr, hr1⟩ := hf.width
  obtain ⟨φ₀, hφ₀⟩ := exists_annulusPoint_eq hy.1 (hy.2.trans hr1)
  obtain ⟨O, hO, hsub, hs⟩ := hf.contMDiffOn
  have ho : IsOpen {s : S2 | |(spacePoint s).2.2| < r} :=
    isOpen_lt contMDiff_spacePoint.continuous.snd.snd.abs continuous_const
  have hsm : ∀ s : S2, |(spacePoint s).2.2| < r →
      ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ (f ∘ spacePoint) s := fun s hs' =>
    (hs.contMDiffAt (hO.mem_nhds (hsub ⟨spacePoint_mem_roundSphere s, hs'⟩))).comp s
      (contMDiff_spacePoint s)
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ((ho.eventually_mem hy.2).mono hsm) ?_
  set J : ℝ × ℝ → S2 := fun q => ofSpace (annulusPoint q.1 q.2) with hJ
  have hJy : J (φ₀, (spacePoint y).2.2) = y := by
    rw [hJ]
    show ofSpace (annulusPoint φ₀ (spacePoint y).2.2) = y
    rw [hφ₀, RoundSheets.ofSpace_spacePoint]
  set q₀ : ℝ × ℝ := (φ₀, (spacePoint y).2.2 / (r / 2)) with hq₀
  have hmul : r / 2 * q₀.2 = (spacePoint y).2.2 := mul_div_cancel₀ _ (by linarith)
  have hq : r * |q₀.2| < 2 * r := by
    have := hy.2
    rw [← hmul, abs_mul, abs_of_pos (half_pos hr)] at this
    linarith
  set m : ℝ × ℝ → S2 := fun q => J (q.1, r / 2 * q.2) with hm
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) m q₀ := by
    have hA : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => annulusPoint q.1 (r / 2 * q.2)) q₀ := by
      have hS : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => √(1 - (r / 2 * q.2) ^ 2)) q₀ :=
        (by fun_prop : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => 1 - (r / 2 * q.2) ^ 2) q₀).sqrt
          (by rw [hmul]; exact (one_sub_sq_pos (hy.2.trans hr1)).ne')
      exact (hS.mul (Real.contDiff_cos.comp contDiff_fst).contDiffAt).prodMk
        ((hS.mul (Real.contDiff_sin.comp contDiff_fst).contDiffAt).prodMk (by fun_prop))
    refine (ContMDiffAt.comp (g := ofSpace) q₀ (RoundSphere.contMDiffAt_ofSpace
      (sqLength_pos_of_mem_roundSphere (annulusPoint_mem_roundSphere ?_))) hA.contMDiffAt
      ).mdifferentiableAt (by simp)
    rw [hmul]
    exact (hy.2.trans hr1).le
  have hmy : m q₀ = y := by
    rw [hm]
    show J (q₀.1, r / 2 * q₀.2) = y
    rw [hmul]
    exact hJy
  have hev : (f ∘ spacePoint) ∘ m =ᶠ[𝓝 q₀] bandMap f r := by
    filter_upwards [(isOpen_lt (f := fun q : ℝ × ℝ => |r / 2 * q.2|) (by fun_prop)
      continuous_const).mem_nhds (show |r / 2 * q₀.2| < 1 by rw [hmul]; exact hy.2.trans hr1)]
      with q hq
    show f (spacePoint (ofSpace (annulusPoint q.1 (r / 2 * q.2)))) = _
    rw [spacePoint_ofSpace (annulusPoint_mem_roundSphere hq.le)]
    rfl
  have hbij := (hf.isLocalDiffeomorphAt_bandMap hr hq).bijective_mfderiv (by simp)
  rw [← hev.mfderiv_eq, mfderiv_comp q₀
    ((hsm _ (hmy.symm ▸ hy.2)).mdifferentiableAt (by simp)) hmd] at hbij
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡∂ 2) (f ∘ spacePoint) (m q₀)
  have hsurj : Surjective L :=
    (show Surjective (L ∘ mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) m q₀) from hbij.2).of_comp
  rw [← hmy]
  exact ⟨(LinearMap.injective_iff_surjective (f := L.toLinearMap)).2 hsurj, hsurj⟩

section Interior

variable (hf : IsCircleCollar X f r) (he : D.IsConnectingManifold W eX)
  (hτ : ∀ p, eX (τ p) = circlePoint f r D.height p)
  (hh : ∀ x ∉ f '' equator, D'.height (Y.rest x) = D.height x)
  (he' : D'.IsConnectingManifold W' eY)

include he in
/-- Carrying is a local diffeomorphism at an inner point off the tube. -/
theorem isLocalDiffeomorphAt_liftCarry {w : W.carrier} (hw : (𝓡∂ (2 + 1)).IsInteriorPoint w)
    (hcore : w ∉ Canon.coreCircle τ) :
    IsLocalDiffeomorphAt ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ (liftCarry D eX S) (eX w) := by
  refine Manifold.isLocalDiffeomorphAt_of_comp_right
    (IsFitted.isLocalDiffeomorphAt_of_interior he hw) ?_
  rw [show liftCarry D eX S ∘ eX = S.carry from funext (liftCarry_apply he)]
  exact S.isLocalDiffeomorphAt_carry w hcore

include he' in
/-- An inner point of the filling has a level strictly between `-1` and `1`. -/
theorem sq_lt_of_isInteriorPoint {z : W'.carrier} (hz : (𝓡∂ (2 + 1)).IsInteriorPoint z) :
    (eY z).2 ^ 2 < D'.height (eY z).1 := by
  have h : (eY z).2 ^ 2 ≤ D'.height (eY z).1 :=
    (he'.range_eq ▸ mem_range_self z : eY z ∈ {a : Y.sheet.carrier × ℝ | a.2 ^ 2 ≤ D'.height a.1})
  refine h.lt_of_ne fun e => ?_
  obtain ⟨s, hs⟩ : eY z ∈ range D'.incl := D'.range_incl.symm ▸ e
  obtain rfl := he'.injective ((he'.outEnd s).trans hs)
  exact Double.IsConnectingManifold.not_isInteriorPoint_outEnd s hz

include hf he hτ hh he'

/-- **Inside, the map is a local diffeomorphism.** -/
theorem isLocalDiffeomorphAt_foldGlue {z : W'.carrier}
    (hz : (𝓡∂ (2 + 1)).IsInteriorPoint z) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (foldGlue Y D D' eX S eY) z := by
  obtain ⟨hr, hr1⟩ := hf.width
  have hlt := sq_lt_of_isInteriorPoint he' hz
  have hloc := IsFitted.isLocalDiffeomorphAt_of_interior he' hz
  have hli := hloc.localInverse_isLocalDiffeomorphAt
  have hri := hloc.localInverse_eventuallyEq_right
  have hlz : hloc.localInverse (eY z) = z :=
    hloc.localInverse_left_inv hloc.localInverse_mem_target
  by_cases hex : ∃ a : Bool × (ℝ × ℝ × ℝ), a.2 ∈ sphereCap r a.1 ∧ Y.cap a.1 a.2 = (eY z).1
  · obtain ⟨⟨b, p⟩, hp, hpy⟩ := hex
    have hpos : 0 < D'.height (Y.cap b p) := D'.height_pos (Y.cap_positive b p hp).1
    set u := levelOf Y D' (eY z) with hu
    have hu1 : |u| < 1 := by
      rw [hu, levelOf, ← hpy, abs_div, abs_of_pos (Real.sqrt_pos.2 hpos),
        div_lt_one (Real.sqrt_pos.2 hpos), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (hpy ▸ hlt)
    have huI : u ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 hu1
    set x₀ : S2 × ℝ := (ofSpace p, u)
    have hx₀ : spacePoint x₀.1 = p := spacePoint_ofSpace hp.1
    set κ : S2 × ℝ → Y.sheet.carrier × ℝ :=
      fun x => (Y.cap b (spacePoint x.1), x.2 * √(D'.height (Y.cap b (spacePoint x.1)))) with hκ
    have hκ0 : κ x₀ = eY z := by
      rw [eq_levelOf hp hpy.symm, hκ]
      simp only [hx₀]
      rfl
    have hκl : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞ κ x₀ :=
      IsLocalDiffeomorphAt.comp (g := fun y : Y.sheet.carrier × ℝ => (y.1, y.2 * √(D'.height y.1)))
        ((𝓡∂ 2).prod 𝓘(ℝ)) (Y.sheet.carrier × ℝ)
        ((Y.isLocalDiffeomorphAt_cap b hp).prodMap
          ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph u))
        (isLocalDiffeomorphAt_level D'.isBoundaryDefining.contMDiff (by
          show 0 < D'.height (Y.cap b (spacePoint (ofSpace p)))
          rwa [spacePoint_ofSpace hp.1]))
    set j : S2 × ℝ → W'.carrier := hloc.localInverse ∘ κ with hj
    have hjl : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ j x₀ :=
      IsLocalDiffeomorphAt.comp (g := hloc.localInverse) (𝓡∂ (2 + 1)) W'.carrier hκl
        (hκ0.symm ▸ hli)
    have hj0 : j x₀ = z := by rw [hj, Function.comp_apply, hκ0, hlz]
    have hfwd : ∀ᶠ x in 𝓝 x₀, spacePoint x.1 ∈ sphereCap r b ∧
        foldGlue Y D D' eX S eY (j x) = columnMap D eX S f r b (spacePoint x.1, x.2) := by
      have h1 : ∀ᶠ x in 𝓝 x₀, spacePoint x.1 ∈ sphereCap r b :=
        ((continuous_fst : Continuous fun x : S2 × ℝ => x.1).continuousAt (x := x₀)).eventually
          (p := fun y : S2 => spacePoint y ∈ sphereCap r b)
          (CircleCut.eventually_mem_sphereCap b hp)
      have hκc : ContinuousAt κ x₀ := hκl.contMDiffAt.continuousAt
      have h2 : ∀ᶠ x in 𝓝 x₀, eY (j x) = κ x := hκc.eventually (hκ0.symm ▸ hri)
      filter_upwards [h1, h2] with x hx hx'
      refine ⟨hx, ?_⟩
      rw [foldGlue_of_cap hx (by rw [hx']), levelOf_cap hx hx']
    rw [← hj0]
    refine Manifold.isLocalDiffeomorphAt_of_comp_right hjl
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ?_
        (hfwd.mono fun x hx => hx.2.symm))
    by_cases hζ : 1 / 2 < side b * p.2.2
    · -- near the pole: the new tube
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (g := S.newTube) (𝓡∂ (2 + 1)) S.manifold.carrier
          (isLocalDiffeomorphAt_axisCoord (b := b) (x := x₀) (by rw [hx₀]; exact hζ))
          (S.isLocalDiffeomorph_newTube _)) ?_
      have h1 : ∀ᶠ x in 𝓝 x₀, 1 / 2 < side b * (spacePoint x.1).2.2 ∧ |x.2| < 1 :=
        ((continuous_const.mul (contMDiff_spacePoint.continuous.comp
          continuous_fst).snd.snd).continuousAt.eventually
          (lt_mem_nhds (show 1 / 2 < side b * (spacePoint x₀.1).2.2 by rw [hx₀]; exact hζ))).and
          (continuous_snd.abs.continuousAt.eventually (gt_mem_nhds hu1))
      filter_upwards [h1, hfwd] with x hx hx'
      exact (columnMap_eq_newTube he hτ hf hx'.1.1 hx.1.le (abs_le.1 hx.2.le)).symm
    · have hne : p ≠ pole b := fun e => hζ (by subst e; cases b <;> norm_num [pole, side])
      have hne₀ : spacePoint x₀.1 ≠ pole b := by rwa [hx₀]
      obtain ⟨hmem, -, -, hoff⟩ := bandFold_mem hr hr1.le hp hne (Ioo_subset_Icc_self huI)
      set q₁ : S2 × ℝ := sphereFold r b x₀ with hq₁
      have hq₁p : spacePoint q₁.1 = (bandFold r b (p, u)).1 := by
        rw [hq₁, sphereFold, hx₀]
        exact spacePoint_ofSpace hmem.1
      have hq₁u : q₁.2 = (bandFold r b (p, u)).2 := by rw [hq₁, sphereFold, hx₀]
      have hU : |(bandFold r b (p, u)).2| < 1 := by
        have hc := mem_column hp hne hr1.le (Ioo_subset_Icc_self huI)
        refine lt_of_le_of_ne ((abs_fold_snd_le hc).trans (rise_le_one (by linarith [hc.1.1])))
          fun e => hu1.ne ((abs_fold_snd_eq_one_iff hr1.le hc).1 e).2
      obtain ⟨w, hw⟩ := exists_eq_of_mem_region he (regionPoint_mem (f := f)
        (q := (bandFold r b (p, u)).1) (abs_le.1 hU.le) (D := D))
      have hposX : 0 < D.height (f (bandFold r b (p, u)).1) :=
        D.height_pos (hf.interior ⟨_, hmem, rfl⟩)
      have hwint : (𝓡∂ (2 + 1)).IsInteriorPoint w := he.isInteriorPoint_of_sq_lt (by
        rw [hw]
        show ((bandFold r b (p, u)).2 * √(D.height (f (bandFold r b (p, u)).1))) ^ 2 <
          D.height (f (bandFold r b (p, u)).1)
        rw [mul_pow, Real.sq_sqrt hposX.le]
        exact mul_lt_of_lt_one_left hposX ((sq_lt_one_iff_abs_lt_one _).2 hU))
      have hwcore : w ∉ Canon.coreCircle τ := fun hc => by
        obtain ⟨e1, e2⟩ := (mem_coreCircle_iff he hτ hf hmem hw).1 hc
        exact hoff.elim (fun h => h e1) fun h => h e2
      set κX : S2 × ℝ → X.carrier × ℝ := fun x => regionPoint f D.height (spacePoint x.1, x.2)
      have hκX0 : κX q₁ = eX w := by rw [hw]; simp only [κX, hq₁p, hq₁u]
      have hκXl : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞ κX q₁ :=
        IsLocalDiffeomorphAt.comp (g := fun y : X.carrier × ℝ => (y.1, y.2 * √(D.height y.1)))
          ((𝓡∂ 2).prod 𝓘(ℝ)) (X.carrier × ℝ)
          ((isLocalDiffeomorphAt_collar hf (y := q₁.1) (hq₁p ▸ hmem)).prodMap
            ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph q₁.2))
          (isLocalDiffeomorphAt_level D.isBoundaryDefining.contMDiff (by
            show 0 < D.height (f (spacePoint q₁.1))
            rwa [hq₁p]))
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (g := liftCarry D eX S ∘ κX) (𝓡∂ (2 + 1)) S.manifold.carrier
          (isLocalDiffeomorphAt_sphereFold (b := b) hr hr1.le (by rw [hx₀]; exact hp) hne₀ huI)
          (IsLocalDiffeomorphAt.comp (g := liftCarry D eX S) (𝓡∂ (2 + 1)) S.manifold.carrier hκXl
            (hκX0.symm ▸ isLocalDiffeomorphAt_liftCarry he hwint hwcore))) ?_
      have h1 : ∀ᶠ x in 𝓝 x₀, spacePoint x.1 ≠ pole b ∧ |x.2| < 1 :=
        ((contMDiff_spacePoint.continuous.comp continuous_fst).continuousAt.eventually
          ((isOpen_ne (x := pole b)).eventually_mem (x := spacePoint x₀.1) hne₀)).and
          (continuous_snd.abs.continuousAt.eventually (gt_mem_nhds hu1))
      filter_upwards [h1, hfwd] with x hx hx'
      show liftCarry D eX S (regionPoint f D.height
        (spacePoint (sphereFold r b x).1, (sphereFold r b x).2)) = _
      rw [columnMap, if_neg hx.1, sphereFold,
        spacePoint_ofSpace (bandFold_mem hr hr1.le hx'.1 hx.1 (abs_le.1 hx.2.le)).1.1]
  · obtain ⟨x, hx, hxe, hxy⟩ := exists_rest_of_notMem_cap hex
    have hrl : IsLocalDiffeomorphAt ((𝓡∂ 2).prod 𝓘(ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞
        (Prod.map Y.rest (id : ℝ → ℝ)) (x, (eY z).2) :=
      (Y.isLocalDiffeomorphAt_rest hf hxe).prodMap
        ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph _)
    have h0 : Prod.map Y.rest id (x, (eY z).2) = eY z := Prod.ext hxy rfl
    set j : X.carrier × ℝ → W'.carrier := hloc.localInverse ∘ Prod.map Y.rest id with hj
    have hjl : IsLocalDiffeomorphAt ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ j (x, (eY z).2) :=
      IsLocalDiffeomorphAt.comp (g := hloc.localInverse) (𝓡∂ (2 + 1)) W'.carrier hrl
        (h0.symm ▸ hli)
    have hj0 : j (x, (eY z).2) = z := by rw [hj, Function.comp_apply, h0, hlz]
    set K : Set (ℝ × ℝ × ℝ) := {q | q ∈ roundSphere ∧ |q.2.2| ≤ r / 2} with hK
    have hKsub : K ⊆ equatorialAnnulus r := fun q hq => ⟨hq.1, hq.2.trans_lt (by linarith)⟩
    have hKc : IsClosed (f '' K) := by
      obtain ⟨O, -, hsub, hs⟩ := hf.contMDiffOn
      exact (isCompact_narrowBand r).image_of_continuousOn
        (hs.continuousOn.mono (hKsub.trans hsub)) |>.isClosed
    have hwlift : ∃ w, eX w = (x, (eY z).2) ∧ (𝓡∂ (2 + 1)).IsInteriorPoint w ∧
        w ∉ Canon.coreCircle τ := by
      obtain ⟨w, hw, hwx, -⟩ := exists_carry_of_rest hf he hτ hh he' (S := S)
        (fun h => hx (image_mono (equatorialAnnulus_mono (by linarith)) h)) hxy.symm
      refine ⟨w, hwx, he.isInteriorPoint_of_sq_lt ?_, hw⟩
      rw [hwx]
      show (eY z).2 ^ 2 < D.height x
      rw [← hh x hxe, hxy]
      exact hlt
    obtain ⟨w, hwx, hwint, hwcore⟩ := hwlift
    rw [← hj0]
    refine Manifold.isLocalDiffeomorphAt_of_comp_right hjl
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hwx ▸ isLocalDiffeomorphAt_liftCarry he hwint hwcore) ?_)
    have h1 : ∀ᶠ a in 𝓝 (x, (eY z).2), a.1 ∉ f '' equatorialAnnulus (r / 8) :=
      (continuous_fst.continuousAt.eventually (hKc.isOpen_compl.mem_nhds
        fun h => hx (image_mono hKsub h))).mono fun a ha h => ha (image_mono
          (fun q (hq : q ∈ equatorialAnnulus (r / 8)) =>
            (⟨hq.1, by linarith [hq.2]⟩ : q ∈ roundSphere ∧ |q.2.2| ≤ r / 2)) h)
    have h2 : ∀ᶠ a in 𝓝 (x, (eY z).2), eY (j a) = Prod.map Y.rest id a :=
      hrl.contMDiffAt.continuousAt.eventually (h0.symm ▸ hri)
    filter_upwards [h1, h2] with a ha ha'
    show liftCarry D eX S a = foldGlue Y D D' eX S eY (j a)
    rw [foldGlue_of_rest hf hh ha (by rw [ha']; rfl), ha']
    rfl

end Interior

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {e₁ : i ≅ i'ᘁ} {e₂ : j ≅ j'ᘁ}
  {P : ArcPairs D'.surface} {glue : D'.surface.surface.carrier → D.surface.surface.carrier}
  (hf : IsCircleCollar X f r) (he : D.IsConnectingManifold W eX)
  (hτ : ∀ p, eX (τ p) = circlePoint f r D.height p)
  (hH : Y.IsFoldedData θ e₁ e₂ D D' P glue) {d : ℝ}
  (hv : ∀ σ ∈ Icc 0 d, ∀ y, (∃ b, ∃ p ∈ hemisphere b, (D'.incl y).1 = Y.cap b p) →
    eY (W'.outCollar (Manifold.halfLineMk σ, y)) = ((D'.incl y).1, (1 - σ) * (D'.incl y).2))

include hf he hτ hH hv

/-- **Across a glued disc, near its centre, the map runs through the new tube**: the signed depth
goes to the angle along the new core and the disc, linearly, to the disc about it. -/
theorem exists_foldGlue_signed (n : Fin P.num) :
    ∃ ι : Bool, ∀ σ : ℝ, |σ| ≤ d → |σ| ≤ 1 → ∀ w : EuclideanSpace ℝ (Fin 2),
      w 0 ^ 2 + w 1 ^ 2 ≤ 3 / 4 →
      foldGlue Y D D' eX S eY
          (W'.outCollar (Manifold.halfLineMk |σ|, P.capCoord n (decide (0 ≤ σ)) w)) =
        S.newTube (Circle.exp (side ι * (Real.pi / 2 * (1 + σ))),
          ((w 0 : ℂ) + (side ι * w 1 : ℝ) * Complex.I) / 16) := by
  obtain ⟨h2, hcap, -⟩ := hH
  obtain ⟨ι, hι⟩ : ∃ ι : Bool, ∀ b, ∀ q ∈ hemisphere b, D'.incl (P.cap n b q) =
      (Y.cap b (q.1, side ι * q.2.1, q.2.2),
        side ι * √(D'.height (Y.cap b (q.1, side ι * q.2.1, q.2.2)))) := by
    obtain ⟨n, rfl⟩ : ∃ n' : Fin 2, Fin.cast h2.symm n' = n := ⟨Fin.cast h2 n, by simp⟩
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · exact ⟨true, fun b q hq => by rw [(hcap b q hq).1]; simp [side]⟩
    · exact ⟨false, fun b q hq => by rw [(hcap b q hq).2]; simp [side]⟩
  refine ⟨ι, fun σ hσd hσ1 w hw => ?_⟩
  set b := decide (0 ≤ σ) with hb
  have hab : side b * |σ| = σ := by
    rcases le_or_gt 0 σ with h | h
    · simp [hb, side, h, abs_of_nonneg h]
    · simp [hb, side, not_le.2 h, abs_of_neg h]
  set t := √(1 - (w 0 ^ 2 + w 1 ^ 2)) with ht
  have ht2 : 1 / 2 ≤ t := Real.le_sqrt_of_sq_le (by nlinarith)
  set q : ℝ × ℝ × ℝ := (w 0, side ι * w 1, side b * t) with hqdef
  have hts : t ^ 2 = 1 - (w 0 ^ 2 + w 1 ^ 2) := Real.sq_sqrt (by linarith)
  have hside : ∀ c : Bool, side c ^ 2 = 1 := fun c => by rw [sq, side_mul_side]
  have hζ : side b * q.2.2 = t := side_mul_side_mul' b t
  have hq : q ∈ hemisphere b := by
    refine (hemisphere_eq b q).2 ⟨?_, by rw [hζ]; linarith⟩
    show w 0 ^ 2 + (side ι * w 1) ^ 2 + (side b * t) ^ 2 = 1
    rw [mul_pow, mul_pow, hside, hside, hts]
    ring
  have hcapq : (capPoint b w).1 = w 0 ∧ (capPoint b w).2.1 = w 1 ∧
      (capPoint b w).2.2 = side b * t := ⟨rfl, rfl, rfl⟩
  have hm : capPoint b w ∈ hemisphere b := by
    refine (hemisphere_eq b _).2 ⟨?_, by rw [hcapq.2.2, side_mul_side_mul']; linarith⟩
    show (capPoint b w).1 ^ 2 + (capPoint b w).2.1 ^ 2 + (capPoint b w).2.2 ^ 2 = 1
    rw [hcapq.1, hcapq.2.1, hcapq.2.2, mul_pow, hside, hts]
    ring
  have hincl : D'.incl (P.capCoord n b w) = (Y.cap b q, side ι * √(D'.height (Y.cap b q))) :=
    hι b _ hm
  have hz : eY (W'.outCollar (Manifold.halfLineMk |σ|, P.capCoord n b w)) =
      (Y.cap b q, (side ι * (1 - |σ|)) * √(D'.height (Y.cap b q))) := by
    rw [hv |σ| ⟨abs_nonneg σ, hσd⟩ _ ⟨b, q, hq, by rw [hincl]⟩, hincl]
    refine Prod.ext rfl ?_
    show (1 - |σ|) * (side ι * √(D'.height (Y.cap b q))) = _
    ring
  have hc := mem_sphereCap_of_hemisphere hf hq
  have hlev : side ι * (1 - |σ|) ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le, abs_side_mul', abs_of_nonneg (by linarith)]
    linarith [abs_nonneg σ]
  rw [foldGlue_of_cap hc (by rw [hz]), levelOf_cap hc hz,
    columnMap_eq_newTube he hτ hf hq.1 (by rw [hζ]; exact ht2) hlev]
  refine congrArg S.newTube (Prod.ext ?_ ?_)
  · conv_rhs => rw [← hab]
    rw [axisTurn, Circle.exp_eq_exp]
    cases ι <;> cases b <;> simp only [side, if_true, if_false, Bool.false_eq_true]
    exacts [⟨0, by push_cast; ring⟩, ⟨1, by push_cast; ring⟩, ⟨0, by push_cast; ring⟩,
      ⟨0, by push_cast; ring⟩]
  · simp [poleDisc, hqdef]

/-- **Across a glued disc, near its centre, the map is a local diffeomorphism.** -/
theorem isLocalDiffeomorphAt_foldGlue_signed (n : Fin P.num) {x : ℝ × EuclideanSpace ℝ (Fin 2)}
    (hx : |x.1| < d) (hx1 : |x.1| < 1) (hxw : x.2 0 ^ 2 + x.2 1 ^ 2 < 3 / 4) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1)) ∞
      (fun z => foldGlue Y D D' eX S eY
        (W'.outCollar (Manifold.halfLineMk |z.1|, P.capCoord n (decide (0 ≤ z.1)) z.2))) x := by
  obtain ⟨ι, hι⟩ := exists_foldGlue_signed hf he hτ hH hv n
  have hι2 : side ι * side ι = 1 := side_mul_side ι
  set g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × ℂ := fun z =>
    (side ι * (Real.pi / 2 * (1 + z.1)), ((z.2 0 : ℂ) + (side ι * z.2 1 : ℝ) * Complex.I) / 16)
    with hg
  have hre : ∀ a : ℂ, (((16 * a.re : ℝ) : ℂ) + (side ι * (16 * (side ι * a.im)) : ℝ) * Complex.I)
      / 16 = a := fun a => by
    rw [show side ι * (16 * (side ι * a.im)) = 16 * a.im by linear_combination 16 * a.im * hι2]
    refine Complex.ext ?_ ?_ <;> simp
  have hgl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) ∞ g x := by
    refine isLocalDiffeomorphAt_of_inverseOn (g := fun a : ℝ × ℂ =>
        (side ι * (a.1 * 2 / Real.pi) - 1, WithLp.toLp 2 ![16 * a.2.re, 16 * (side ι * a.2.im)]))
      isOpen_univ isOpen_univ (fun z _ => ⟨trivial, ?_, ?_⟩) (fun a _ => ⟨trivial, ?_, ?_⟩)
      (mem_univ x)
    · refine Prod.ext ?_ (PiLp.ext fun l => ?_)
      · show side ι * (side ι * (Real.pi / 2 * (1 + z.1)) * 2 / Real.pi) - 1 = z.1
        field_simp
        linear_combination (1 + z.1) * hι2
      · fin_cases l
        · simp [hg]
          ring
        · simp [hg]
          linear_combination z.2 1 * hι2
    · have hp : ∀ l : Fin 2, ContDiffAt ℝ ∞ (fun w : ℝ × EuclideanSpace ℝ (Fin 2) => w.2 l) z :=
        fun l => (((EuclideanSpace.proj (𝕜 := ℝ) l).contDiff).comp contDiff_snd).contDiffAt
      exact (show ContDiffAt ℝ ∞
        (fun w : ℝ × EuclideanSpace ℝ (Fin 2) => side ι * (Real.pi / 2 * (1 + w.1))) z by
          fun_prop).contMDiffAt.prodMk (((Complex.ofRealCLM.contDiff.contDiffAt.comp z (hp 0)).add
          ((Complex.ofRealCLM.contDiff.contDiffAt.comp z
            (contDiffAt_const.mul (hp 1))).mul contDiffAt_const)).div_const _).contMDiffAt
    · refine Prod.ext ?_ ?_
      · show side ι * (Real.pi / 2 * (1 + (side ι * (a.1 * 2 / Real.pi) - 1))) = a.1
        field_simp
        linear_combination (2 * a.1) * hι2
      · simpa [hg] using hre a.2
    · refine ContMDiffAt.prodMk_space ((show ContDiffAt ℝ ∞
        (fun t : ℝ => side ι * (t * 2 / Real.pi) - 1) a.1 by fun_prop).contMDiffAt.comp a
          contMDiffAt_fst) ?_
      have hq : ContDiffAt ℝ ∞
          (fun c : ℂ => WithLp.toLp 2 ![16 * c.re, 16 * (side ι * c.im)]) a.2 := by
        refine contDiffAt_euclidean.2 fun l => ?_
        fin_cases l
        · exact contDiffAt_const.mul Complex.reCLM.contDiff.contDiffAt
        · exact contDiffAt_const.mul (contDiffAt_const.mul Complex.imCLM.contDiff.contDiffAt)
      exact hq.contMDiffAt.comp a contMDiffAt_snd
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp (g := S.newTube ∘ Prod.map Circle.exp id) (𝓡∂ (2 + 1))
      S.manifold.carrier hgl
      (IsLocalDiffeomorphAt.comp (g := S.newTube) (𝓡∂ (2 + 1)) S.manifold.carrier
        ((Manifold.isLocalDiffeomorph_circleExp _).prodMap
          ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph _))
        (S.isLocalDiffeomorph_newTube _))) ?_
  have hp : ∀ l : Fin 2, Continuous fun z : ℝ × EuclideanSpace ℝ (Fin 2) => z.2 l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp continuous_snd
  filter_upwards [continuous_fst.abs.continuousAt.eventually (gt_mem_nhds hx),
    continuous_fst.abs.continuousAt.eventually (gt_mem_nhds hx1),
    (((hp 0).pow 2).add ((hp 1).pow 2)).continuousAt.eventually (gt_mem_nhds hxw)] with z hz hz1 hzw
  exact (hι z.1 hz.le hz1.le z.2 hzw.le).symm

end DefectTQFT.FRS.CircleColumn

end
