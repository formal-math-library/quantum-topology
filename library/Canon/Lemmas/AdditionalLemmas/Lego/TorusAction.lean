/-
The action of homeomorphisms of the torus with one hole on its fundamental group.
-/
import Canon.Lemmas.BordismPresentation.Markings.Lego.TwistSupport
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Action
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Seams
import Canon.Lemmas.AdditionalLemmas.Lego.TorusStrips
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.StableMappingClass.Holed.Marking

/-!
# Homeomorphisms of the torus with one hole on loops

Homeomorphisms which fix the boundary act on the fundamental group, which is free on two loops.  The
left-handed twists about the curve and the seam change one loop by the other.

## Main definitions

* `AdditionalLemmas.Lego.loopAction`: the action on the fundamental group.

## Main results

* `AdditionalLemmas.Lego.loopAction_curve`, `AdditionalLemmas.Lego.loopAction_seam`: the two twists.
-/

open scoped Manifold ContDiff unitInterval Real
open Set Function Surface Surface.Planar
open BordismPresentation BordismPresentation.OneHoledTorus
open StableMappingClass (mapClass mapClass_trans mapClass_symm mapClass_eq_self)
open Path.Homotopic.Quotient (trans_assoc trans_symm_trans symm_trans_trans symm_trans_eq)

noncomputable section

namespace AdditionalLemmas.Lego

section ImageClass

variable {X : Type*} [TopologicalSpace X]

/-- Points of a segment. -/
theorem segment_mem {s : Set (ℝ × ℝ)} (hs : Convex ℝ s) {a b : ℝ × ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (t : I) : Path.segment a b t ∈ s :=
  hs.segment_subset ha hb (Path.range_segment a b ▸ mem_range_self t)

/-- The class of a path which the map fixes. -/
theorem mapClass_imageClass {f : C(ℝ × ℝ, X)} {F : C(X, X)} {s : Set (ℝ × ℝ)} (hs : Convex ℝ s)
    (h : ∀ p ∈ s, F (f p) = f p) {a b : ℝ × ℝ} (has : a ∈ s) (hbs : b ∈ s) {x y : X} (ha : f a = x)
    (hb : f b = y) (hx : F x = x) (hy : F y = y) :
    mapClass F hx hy (imageClass f ha hb) = imageClass f ha hb := by
  rw [← mk_eq_imageClass ha hb (((Path.segment a b).map f.continuous).cast ha.symm hb.symm)
    (Path.segment a b) fun t => rfl]
  exact mapClass_eq_self _ _ (fun t => h _ (segment_mem hs has hbs t)) _ _

/-- Repeated turns. -/
theorem imageClass_zpow {f : C(ℝ × ℝ, X)} {v : ℝ × ℝ} (hf : ∀ (k : ℤ) p, f (p + k • v) = f p)
    {a : ℝ × ℝ} {x : X} (ha : f a = x) (h1 : f (a + v) = x) (k : ℤ) (hk : f (a + k • v) = x) :
    (imageClass f ha hk : FundamentalGroup X x) =
      (show FundamentalGroup X x from imageClass f ha h1) ^ k := by
  let φ : Multiplicative ℤ →* FundamentalGroup X x :=
    MonoidHom.mk' (fun m => imageClass f ha ((hf m.toAdd a).trans ha)) fun m n => by
      rw [FundamentalGroup.mul_def, ← imageClass_trans ha ((hf n.toAdd a).trans ha)]
      refine congrArg _ (imageClass_comp ⟨fun p => p + n.toAdd • v, by fun_prop⟩ (fun p => hf _ _)
        rfl ?_ _ _ _ _).symm
      show a + m.toAdd • v + n.toAdd • v = a + (m * n).toAdd • v
      rw [toAdd_mul, add_smul, add_assoc]
  have := map_zpow φ (Multiplicative.ofAdd 1) k
  rw [← ofAdd_zsmul] at this
  simpa [φ] using this

/-- Carrying loops along a path. -/
theorem carry_zpow {x y : X} (P : Path.Homotopic.Quotient x y) (L : FundamentalGroup X y) (k : ℤ) :
    P.trans (Path.Homotopic.Quotient.trans (L ^ k) P.symm) =
      (show FundamentalGroup X x from P.trans (Path.Homotopic.Quotient.trans L P.symm)) ^ k :=
  map_zpow (MonoidHom.mk' (fun L : FundamentalGroup X y => (show FundamentalGroup X x from
    P.trans (Path.Homotopic.Quotient.trans L P.symm))) fun L M => by
      simp only [FundamentalGroup.mul_def, trans_assoc, symm_trans_trans]) L k

end ImageClass

/-! ### The action on loops -/

open FundamentalGroup in
/-- Homeomorphisms which fix the boundary act on the loops at the marked point. -/
def loopAction : homeoGroup eSurface.orientation (∅ : Set Body) →*
    MulAut (FundamentalGroup Body (chart outerPoint)) where
  toFun f :=
    { toFun := mapOfEq ((f : Body ≃ₜ Body) : C(Body, Body)) apply_outer
      invFun := mapOfEq (((f⁻¹ : homeoGroup eSurface.orientation (∅ : Set Body)) : Body ≃ₜ Body) :
        C(Body, Body)) apply_outer
      left_inv := fun a => by
        refine (DFunLike.congr_fun (mapOfEq_comp _ _ apply_outer apply_outer (by
          show (f : Body ≃ₜ Body).symm ((f : Body ≃ₜ Body) _) = _
          simp)) a).trans ?_
        simp only [show (((f⁻¹ : homeoGroup eSurface.orientation (∅ : Set Body)) : Body ≃ₜ Body) :
          C(Body, Body)).comp ((f : Body ≃ₜ Body) : C(Body, Body)) = ContinuousMap.id Body from
            ContinuousMap.ext (f : Body ≃ₜ Body).symm_apply_apply]
        exact Surface.MapOfEq.mapOfEq_id a
      right_inv := fun a => by
        refine (DFunLike.congr_fun (mapOfEq_comp _ _ apply_outer apply_outer (by
          show (f : Body ≃ₜ Body) ((f : Body ≃ₜ Body).symm _) = _
          simp)) a).trans ?_
        simp only [show ((f : Body ≃ₜ Body) : C(Body, Body)).comp
          (((f⁻¹ : homeoGroup eSurface.orientation (∅ : Set Body)) : Body ≃ₜ Body) :
            C(Body, Body)) = ContinuousMap.id Body from
              ContinuousMap.ext (f : Body ≃ₜ Body).apply_symm_apply]
        exact Surface.MapOfEq.mapOfEq_id a
      map_mul' := fun a b => map_mul _ a b }
  map_one' := MulEquiv.ext fun a => Surface.MapOfEq.mapOfEq_id a
  map_mul' f g := MulEquiv.ext fun a => (Surface.MapOfEq.mapOfEq_comp_self
    ((f : Body ≃ₜ Body) : C(Body, Body)) ((g : Body ≃ₜ Body) : C(Body, Body)) apply_outer
      apply_outer a)

variable {h k t : homeoGroup eSurface.orientation (∅ : Set Body)}

/-- The action is that on classes of paths. -/
theorem loopAction_apply (a : FundamentalGroup Body (chart outerPoint)) :
    loopAction h a = mapClass ((h : Body ≃ₜ Body) : C(Body, Body)) apply_outer apply_outer a :=
  StableMappingClass.mapOfEq_eq_mapClass _ _ a

/-- The action depends on the mapping class only. -/
theorem loopAction_eq_of_mk_eq (e : HomeoMod.mk h = HomeoMod.mk k) :
    loopAction h = loopAction k := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 (HomeoMod.mk_eq_mk_iff.1 e)
  refine MulEquiv.ext fun a => DFunLike.congr_fun (FundamentalGroup.mapOfEq_eq_of_homotopicRel
    ⟨⟨⟨F, h0, h1⟩, fun t x hx => ?_⟩⟩ apply_outer apply_outer) a
  obtain ⟨m, hm, hmF⟩ := hF t
  rw [mem_singleton_iff.1 hx]
  exact (hmF _).symm.trans ((apply_outer (g := ⟨m, hm⟩)).trans apply_outer.symm)

/-! ### Twists -/

theorem re_fst_wide {s t : ℝ} (ht : t ∈ Icc height (2 * π - height)) :
    ((toTorus (wide (s, t))).1 : ℂ).re = Real.cos s := by
  rw [toTorus_wide ht, Circle.re_exp]

theorem re_fst_tall {s t : ℝ} (hs : s ∈ Icc (π / 2) (3 * π / 2)) :
    ((toTorus (tall (s, t))).1 : ℂ).re = Real.cos s := by
  rw [toTorus_tall hs, Circle.re_exp]

/-- Repeated turns beside the hole. -/
theorem tall_zpow {s t : ℝ} {x : Body} (hx : tall (s, t) = x) (h1 : tall (s, t + 2 * π) = x) (k : ℤ)
    (hk : tall (s, t + k * (2 * π)) = x) : (imageClass tall hx hk : FundamentalGroup Body x) =
      (show FundamentalGroup Body x from imageClass tall hx h1) ^ k := by
  have e : (s, t) + k • ((0, 2 * π) : ℝ × ℝ) = (s, t + k * (2 * π)) := by simp
  have e1 : (s, t) + ((0, 2 * π) : ℝ × ℝ) = (s, t + 2 * π) := by simp
  have := imageClass_zpow (f := tall) (v := (0, 2 * π)) (fun k p =>
    (congrArg tall (Prod.ext (by simp) (by simp))).trans (tall_add_int p.1 p.2 k)) hx (e1 ▸ h1) k
    (e ▸ hk)
  simpa only [e, e1] using this

/-- Turned paths beside the hole. -/
theorem tall_shift {a b : ℝ × ℝ} {x y : Body} (hx : tall a = x) (hy : tall b = y) (k : ℤ)
    (hx' : tall (a.1, a.2 + k * (2 * π)) = x) (hy' : tall (b.1, b.2 + k * (2 * π)) = y) :
    imageClass tall hx' hy' = imageClass tall hx hy :=
  (imageClass_comp ⟨fun p : ℝ × ℝ => (p.1, p.2 + k * (2 * π)), by fun_prop⟩
    (fun p => tall_add_int _ _ _) rfl rfl _ _ _ _).symm

/-- The image of a path beside the hole. -/
theorem exists_mapClass_tall {G : C(Body, Body)}
    (hG : ∀ x, ((toTorus x).1 : ℂ).re ≤ 0 → ((toTorus (G x)).1 : ℂ).re ≤ 0) {a b : ℝ × ℝ}
    (ha : a.1 ∈ Icc (π / 2) (3 * π / 2)) (hb : b.1 ∈ Icc (π / 2) (3 * π / 2)) {x y : Body}
    (hx : tall a = x) (hy : tall b = y) (hGx : G x = x) (hGy : G y = y) :
    ∃ k : ℤ, mapClass G hGx hGy (imageClass tall hx hy) =
      imageClass tall hx (b := (b.1, b.2 + k * (2 * π))) ((tall_add_int _ _ _).trans hy) := by
  rw [← mk_eq_imageClass hx hy (((Path.segment a b).map tall.continuous).cast hx.symm hy.symm)
    (Path.segment a b) fun t => rfl]
  refine exists_mk_eq_tall ((((((Path.segment a b).map tall.continuous).cast hx.symm
    hy.symm)).map G.continuous).cast hGx.symm hGy.symm) (fun t => hG _ ?_) ha hb hx hy
  have h := segment_mem ((convex_Icc (π / 2) (3 * π / 2)).prod convex_univ) (a := a) (b := b)
    ⟨ha, mem_univ _⟩ ⟨hb, mem_univ _⟩ t
  refine (re_fst_tall h.1).trans_le (Real.cos_nonpos_of_pi_div_two_le_of_le h.1.1 ?_)
  linarith [h.1.2]

/-- A left-handed twist about the curve adds loops along the curve to the loop along the seam. -/
theorem exists_loopAction_curve (ht : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk t)) :
    loopAction t curveClass = curveClass ∧
      ∃ k : ℤ, loopAction t seamClass = seamClass * curveClass ^ k := by
  have hπ := Real.pi_pos
  have hh := height_mem
  obtain ⟨F, hF, hfix⟩ := Markings.exists_rep_supported (U := {x | ((toTorus x).1 : ℂ).re < 0}) ht
    (isOpen_lt (by fun_prop) continuous_const) fun x hx => by
      change ((toTorus x).1 : ℂ).re < 0
      rw [coe_toTorus_fst, show (x : ℂ × ℂ).1 = -1 from hx]
      norm_num
  rw [← loopAction_eq_of_mk_eq hF]
  obtain ⟨G, hG⟩ : ∃ G : C(Body, Body), G = ((F : Body ≃ₜ Body) : C(Body, Body)) := ⟨_, rfl⟩
  have hfix' (x : Body) (hx : ¬ ((toTorus x).1 : ℂ).re < 0) : G x = x := hG ▸ hfix x hx
  have hw : ∀ p ∈ Icc 0 (π / 2) ×ˢ {height}, G (wide p) = wide p := by
    rintro ⟨s, t⟩ ⟨hs, rfl⟩
    refine hfix' _ (not_lt.2 ((Real.cos_nonneg_of_mem_Icc ⟨?_, hs.2⟩).trans_eq
      (re_fst_wide height_mem_Icc).symm))
    linarith [hs.1]
  have hl : ∀ p ∈ {π / 2} ×ˢ (univ : Set ℝ), G (tall p) = tall p := by
    rintro ⟨s, t⟩ ⟨rfl, -⟩
    exact hfix' _ (not_lt.2 (Real.cos_pi_div_two.symm.trans (re_fst_tall pi_div_two_mem).symm).le)
  have hm := hl (π / 2, height) ⟨rfl, mem_univ _⟩
  have hq : G (chart outerPoint) = chart outerPoint := hG ▸ apply_outer
  have hside : mapClass G hq hm sidePath = sidePath :=
    mapClass_imageClass (a := (0, height)) (b := (π / 2, height))
      ((convex_Icc _ _).prod (convex_singleton _)) hw ⟨⟨le_rfl, by positivity⟩, rfl⟩
      ⟨⟨by positivity, le_rfl⟩, rfl⟩ _ _ _ _
  have hloop : mapClass G hm hm
      (imageClass tall (x := tall (π / 2, height)) rfl (tall_add (π / 2) height)) =
      imageClass tall (x := tall (π / 2, height)) rfl (tall_add (π / 2) height) :=
    mapClass_imageClass (a := (π / 2, height)) (b := (π / 2, height + 2 * π))
      ((convex_singleton _).prod convex_univ) hl ⟨rfl, mem_univ _⟩ ⟨rfl, mem_univ _⟩ _ _ _ _
  have hact (a : FundamentalGroup Body (chart outerPoint)) :
      loopAction F a = mapClass G hq hq a := by
    subst hG
    exact loopAction_apply a
  refine ⟨?_, ?_⟩
  · rw [hact, curveClass, mapClass_trans _ _ hm, mapClass_trans _ _ hm, mapClass_symm, hside, hloop]
  have h3 : 3 * π / 2 ∈ Icc (π / 2) (3 * π / 2) := ⟨by linarith, le_rfl⟩
  have hcos : Real.cos (3 * π / 2) = 0 := by
    rw [three_pi, Real.cos_two_pi_sub, Real.cos_pi_div_two]
  have hm' : G (tall (3 * π / 2, height)) = tall (3 * π / 2, height) :=
    hfix' _ (not_lt.2 (hcos.symm.trans (re_fst_tall h3).symm).le)
  have hneg (x : Body) (hx : ((toTorus x).1 : ℂ).re ≤ 0) : ((toTorus (G x)).1 : ℂ).re ≤ 0 := by
    by_contra h
    have h1 := hfix' (G x) (fun h' => h h'.le)
    rw [hG] at h1 h
    exact h (by rwa [(F : Body ≃ₜ Body).injective h1])
  have h1 := wide_eq_tall pi_div_two_mem height_mem_Icc
  have h2 := wide_eq_tall h3 height_mem_Icc
  have hw' : ∀ p ∈ Icc (3 * π / 2) (2 * π) ×ˢ {height}, G (wide p) = wide p := by
    rintro ⟨s, t⟩ ⟨hs, rfl⟩
    refine hfix' _ (not_lt.2 (Eq.trans_ge (re_fst_wide height_mem_Icc) ?_))
    rw [← Real.cos_two_pi_sub]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hN : mapClass G hm' hq (imageClass wide h2 wide_two_pi) = imageClass wide h2 wide_two_pi :=
    mapClass_imageClass (a := (3 * π / 2, height)) (b := (2 * π, height))
      ((convex_Icc _ _).prod (convex_singleton _)) hw' ⟨⟨le_rfl, by linarith⟩, rfl⟩
      ⟨⟨by linarith, le_rfl⟩, rfl⟩ _ _ _ _
  obtain ⟨k, hk⟩ := exists_mapClass_tall hneg pi_div_two_mem h3 rfl rfl hm hm'
  have hseam : seamClass = sidePath.trans ((imageClass tall rfl rfl).trans
      (imageClass wide h2 wide_two_pi)) := by
    rw [← imageClass_wide ⟨pi_div_two_mem, height_mem_Icc⟩ ⟨h3, height_mem_Icc⟩ h1 h2,
      imageClass_trans, sidePath, imageClass_trans, seamClass]
  refine ⟨k, ?_⟩
  rw [hact, hseam, mapClass_trans _ _ hm, mapClass_trans _ _ hm', hside, hk, hN,
    ← imageClass_trans rfl (b := (π / 2, height + k * (2 * π))) (tall_add_int _ _ _),
    tall_shift (a := (π / 2, height)) (b := (3 * π / 2, height)) rfl rfl]
  erw [tall_zpow rfl (tall_add _ _) k]
  rw [FundamentalGroup.mul_def, curveClass, ← carry_zpow]
  simp only [trans_assoc, symm_trans_trans]

/-- Repeated turns below the hole. -/
theorem wide_zpow {s t : ℝ} {x : Body} (hx : wide (s, t) = x) (h1 : wide (s + 2 * π, t) = x) (k : ℤ)
    (hk : wide (s + k * (2 * π), t) = x) : (imageClass wide hx hk : FundamentalGroup Body x) =
      (show FundamentalGroup Body x from imageClass wide hx h1) ^ k := by
  have e : (s, t) + k • ((2 * π, 0) : ℝ × ℝ) = (s + k * (2 * π), t) := by simp
  have e1 : (s, t) + ((2 * π, 0) : ℝ × ℝ) = (s + 2 * π, t) := by simp
  have := imageClass_zpow (f := wide) (v := (2 * π, 0)) (fun k p =>
    (congrArg wide (Prod.ext (by simp) (by simp))).trans (wide_add_int p.1 p.2 k)) hx (e1 ▸ h1) k
    (e ▸ hk)
  simpa only [e, e1] using this

/-- Turned paths below the hole. -/
theorem wide_shift {a b : ℝ × ℝ} {x y : Body} (hx : wide a = x) (hy : wide b = y) (k : ℤ)
    (hx' : wide (a.1 + k * (2 * π), a.2) = x) (hy' : wide (b.1 + k * (2 * π), b.2) = y) :
    imageClass wide hx' hy' = imageClass wide hx hy :=
  (imageClass_comp ⟨fun p : ℝ × ℝ => (p.1 + k * (2 * π), p.2), by fun_prop⟩
    (fun p => wide_add_int _ _ _) rfl rfl _ _ _ _).symm

theorem re_snd_wide {s t : ℝ} (ht : t ∈ Icc height (2 * π - height)) :
    ((toTorus (wide (s, t))).2 : ℂ).re = Real.cos t := by
  rw [toTorus_wide ht, Circle.re_exp]

theorem re_snd_tall {s t : ℝ} (hs : s ∈ Icc (π / 2) (3 * π / 2)) :
    ((toTorus (tall (s, t))).2 : ℂ).re = Real.cos t := by
  rw [toTorus_tall hs, Circle.re_exp]

/-- The image of a path below the hole. -/
theorem exists_mapClass_wide {G : C(Body, Body)}
    (hG : ∀ x, ((toTorus x).2 : ℂ).re ≤ 13 / 19 → ((toTorus (G x)).2 : ℂ).re ≤ 13 / 19)
    {a b : ℝ × ℝ} (ha : a.2 ∈ Icc height (2 * π - height)) (hb : b.2 ∈ Icc height (2 * π - height))
    {x y : Body} (hx : wide a = x) (hy : wide b = y) (hGx : G x = x) (hGy : G y = y) :
    ∃ k : ℤ, mapClass G hGx hGy (imageClass wide hx hy) =
      imageClass wide hx (b := (b.1 + k * (2 * π), b.2)) ((wide_add_int _ _ _).trans hy) := by
  rw [← mk_eq_imageClass hx hy (((Path.segment a b).map wide.continuous).cast hx.symm hy.symm)
    (Path.segment a b) fun t => rfl]
  refine exists_mk_eq_wide ((((((Path.segment a b).map wide.continuous).cast hx.symm
    hy.symm)).map G.continuous).cast hGx.symm hGy.symm) (fun t => hG _ ?_) ha hb hx hy
  have h := segment_mem (convex_univ.prod (convex_Icc height (2 * π - height))) (a := a) (b := b)
    ⟨mem_univ _, ha⟩ ⟨mem_univ _, hb⟩ t
  refine (re_snd_wide h.2).trans_le ?_
  have := cos_clamp_le (Path.segment a b t).2
  rwa [min_eq_right h.2.2, max_eq_right h.2.1] at this

/-- A left-handed twist about the seam adds loops along the seam to the loop along the curve. -/
theorem exists_loopAction_seam (ht : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk t)) :
    loopAction t seamClass = seamClass ∧
      ∃ k : ℤ, loopAction t curveClass = curveClass * seamClass ^ k := by
  have hπ := Real.pi_pos
  have hh := height_mem
  obtain ⟨F, hF, hfix⟩ := Markings.exists_rep_supported
    (U := {x | ((toTorus x).2 : ℂ).re < 13 / 19}) ht
    (isOpen_lt (by fun_prop) continuous_const) fun x hx => by
      change ((toTorus x).2 : ℂ).re < 13 / 19
      rw [coe_toTorus_snd, show (x : ℂ × ℂ).2 = Complex.I from hx]
      norm_num
  rw [← loopAction_eq_of_mk_eq hF]
  obtain ⟨G, hG⟩ : ∃ G : C(Body, Body), G = ((F : Body ≃ₜ Body) : C(Body, Body)) := ⟨_, rfl⟩
  have hfix' (x : Body) (hx : ¬ ((toTorus x).2 : ℂ).re < 13 / 19) : G x = x := hG ▸ hfix x hx
  have hw : ∀ p ∈ (univ : Set ℝ) ×ˢ {height}, G (wide p) = wide p := by
    rintro ⟨s, t⟩ ⟨-, rfl⟩
    exact hfix' _ (not_lt.2 (cos_height.symm.trans (re_snd_wide height_mem_Icc).symm).le)
  have h1 := wide_eq_tall pi_div_two_mem height_mem_Icc
  have hm : G (tall (π / 2, height)) = tall (π / 2, height) := h1 ▸ hw _ ⟨mem_univ _, rfl⟩
  have hq : G (chart outerPoint) = chart outerPoint := hG ▸ apply_outer
  have hside : mapClass G hq hm sidePath = sidePath :=
    mapClass_imageClass (a := (0, height)) (b := (π / 2, height))
      (convex_univ.prod (convex_singleton _)) hw ⟨mem_univ _, rfl⟩ ⟨mem_univ _, rfl⟩ _ _ _ _
  have hseam : mapClass G hq hq seamClass = seamClass :=
    mapClass_imageClass (a := (0, height)) (b := (2 * π, height))
      (convex_univ.prod (convex_singleton _)) hw ⟨mem_univ _, rfl⟩ ⟨mem_univ _, rfl⟩ _ _ _ _
  have hact (a : FundamentalGroup Body (chart outerPoint)) :
      loopAction F a = mapClass G hq hq a := by
    subst hG
    exact loopAction_apply a
  refine ⟨(hact _).trans hseam, ?_⟩
  have hh' : 2 * π - height ∈ Icc height (2 * π - height) := ⟨by linarith [hh.2], le_rfl⟩
  have h2 := wide_eq_tall pi_div_two_mem hh'
  have hl : ∀ p ∈ {π / 2} ×ˢ Icc (2 * π - height) (height + 2 * π), G (tall p) = tall p := by
    rintro ⟨s, t⟩ ⟨rfl, ht⟩
    refine hfix' _ (not_lt.2 (Eq.trans_ge (re_snd_tall pi_div_two_mem) ?_))
    rw [← cos_height, ← Real.cos_sub_two_pi t, ← Real.cos_abs (t - 2 * π)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [hh.2]) ?_
    exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hm' : G (tall (π / 2, 2 * π - height)) = tall (π / 2, 2 * π - height) :=
    hl _ ⟨rfl, le_rfl, by linarith [hh.1]⟩
  have hneg (x : Body) (hx : ((toTorus x).2 : ℂ).re ≤ 13 / 19) :
      ((toTorus (G x)).2 : ℂ).re ≤ 13 / 19 := by
    by_contra h
    have h1 := hfix' (G x) (fun h' => h h'.le)
    rw [hG] at h1 h
    exact h (by rwa [(F : Body ≃ₜ Body).injective h1])
  have hN : mapClass G hm' hm (imageClass tall rfl (tall_add (π / 2) height)) =
      imageClass tall rfl (tall_add (π / 2) height) :=
    mapClass_imageClass (a := (π / 2, 2 * π - height)) (b := (π / 2, height + 2 * π))
      ((convex_singleton _).prod (convex_Icc _ _)) hl ⟨rfl, le_rfl, by linarith [hh.1]⟩
      ⟨rfl, by linarith [hh.1], le_rfl⟩ _ _ _ _
  obtain ⟨k, hk⟩ := exists_mapClass_wide hneg height_mem_Icc hh' h1 h2 hm hm'
  have hcurve : curveClass = sidePath.trans ((imageClass wide h1 h2).trans
      ((imageClass tall rfl (tall_add (π / 2) height)).trans sidePath.symm)) := by
    rw [imageClass_wide ⟨pi_div_two_mem, height_mem_Icc⟩ ⟨pi_div_two_mem, hh'⟩ h1 h2 rfl rfl,
      ← trans_assoc (imageClass tall _ _), imageClass_trans, curveClass]
  refine ⟨k, ?_⟩
  rw [hact, hcurve, mapClass_trans _ _ hm, mapClass_trans _ _ hm', mapClass_trans _ _ hm,
    mapClass_symm, hside, hk, hN,
    ← imageClass_trans h1 (b := (π / 2 + k * (2 * π), height)) ((wide_add_int _ _ _).trans h1),
    wide_shift (a := (π / 2, height)) (b := (π / 2, 2 * π - height)) h1 h2]
  have hz : seamClass ^ k = imageClass wide wide_height (b := (0 + k * (2 * π), height))
      ((wide_add_int _ _ _).trans wide_height) := by
    rw [wide_zpow wide_height ((wide_add _ _).trans wide_height) k]
    simp only [zero_add]
    rfl
  have hs : Path.Homotopic.Quotient.trans (seamClass ^ k) sidePath = sidePath.trans (imageClass wide
      h1 (b := (π / 2 + k * (2 * π), height)) ((wide_add_int _ _ _).trans h1)) := by
    rw [hz, sidePath, ← wide_shift (a := (0, height)) (b := (π / 2, height)) wide_height h1 k
      ((wide_add_int _ _ _).trans wide_height) ((wide_add_int _ _ _).trans h1), imageClass_trans,
      wide_shift (a := (0, height)) (b := (π / 2, height)) wide_height h1, imageClass_trans]
  rw [FundamentalGroup.mul_def, ← trans_assoc _ sidePath, hs]
  simp only [trans_assoc]

/-! ### The twists exactly -/

open FundamentalGroup

/-- The class in the torus of a loop is additive. -/
theorem exists_torusHom :
    ∃ D : FundamentalGroup Body (chart outerPoint) →* Multiplicative (Fin 2 → ℤ),
      ∀ g γ, RepresentsLoop g γ → D g = .ofAdd (torusClass γ) := by
  let v (i : Fin 2) : C(Circle × Circle, Circle) := ![ContinuousMap.fst, ContinuousMap.snd] i
  refine ⟨MonoidHom.mk' (fun g => .ofAdd fun i =>
    (Circle.fundamentalGroupEquiv _ (map ((v i).comp inclusion) _ g)).toAdd) fun g h => ?_,
    fun g γ h => ?_⟩
  · simp only [map_mul, toAdd_mul]
    rfl
  · refine congrArg Multiplicative.ofAdd (funext fun i => ?_)
    rw [(Circle.representsLoop_iff (((v i).comp inclusion).comp γ) _).1 (h.map _), toAdd_ofAdd]
    fin_cases i <;> rfl

/-- A loop which a path carries to a map of the circle. -/
theorem representsLoop_of_trans {X : Type*} [TopologicalSpace X] {x : X} {g : FundamentalGroup X x}
    {γ : C(Circle, X)} (P : Path.Homotopic.Quotient x (γ 1))
    (h : P.symm.trans (Path.Homotopic.Quotient.trans g P) = circleClass γ) :
    RepresentsLoop g γ := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective P
  refine ⟨p, ?_⟩
  rw [fundamentalGroupMulEquivOfPath_apply]
  exact h

/-- The seam as a loop. -/
theorem representsLoop_seamClass :
    RepresentsLoop seamClass ⟨seamLoop, isEmbedding_seamLoop.continuous⟩ := by
  have hh := height_mem
  have hm : π / 2 ∈ Icc height (2 * π - height) := ⟨hh.2.le, by linarith [hh.2, Real.pi_pos]⟩
  have h0 : wide (0, π / 2) = seamLoop 1 := injective_toTorus (by
    rw [toTorus_wide hm, toTorus_seamLoop, Circle.exp_zero])
  have h1 : wide (2 * π, π / 2) = seamLoop 1 := by rw [← h0, ← wide_add 0, zero_add]
  refine representsLoop_of_trans (imageClass wide wide_height h0) ?_
  rw [imageClass_symm, seamClass, imageClass_comp (f := wide) (f' := wide) (a := (0, height))
    (b := (0, π / 2)) (a' := (2 * π, height)) (b' := (2 * π, π / 2))
    ⟨fun p : ℝ × ℝ => (p.1 + 2 * π, p.2), by fun_prop⟩ (fun p => wide_add _ _)
    (Prod.ext (zero_add _) rfl) (Prod.ext (zero_add _) rfl) wide_height h0
    wide_two_pi h1, imageClass_trans, imageClass_trans]
  refine (mk_eq_imageClass _ _ _ (Path.segment (0, π / 2) (2 * π, π / 2)) fun t =>
    injective_toTorus ?_).symm
  rw [show Path.segment (0, π / 2) (2 * π, π / 2) t = (2 * π * t, π / 2) from
    Prod.ext (by simp [AffineMap.lineMap_apply, mul_comm]) (by simp [AffineMap.lineMap_apply]),
    toTorus_wide hm]
  exact toTorus_seamLoop _

/-- The curve as a loop. -/
theorem representsLoop_curveClass :
    RepresentsLoop curveClass ⟨curveLoop, isEmbedding_curveLoop.continuous⟩ := by
  have hπ := Real.pi_pos
  have hm : π ∈ Icc (π / 2) (3 * π / 2) := ⟨by linarith, by linarith⟩
  have h0 : tall (π, 0) = curveLoop 1 := injective_toTorus (by
    rw [toTorus_tall hm, toTorus_curveLoop, Circle.exp_zero, negOne_eq_exp])
  have h1 : tall (π, 2 * π) = curveLoop 1 := by rw [← h0, ← tall_add _ 0, zero_add]
  refine representsLoop_of_trans (sidePath.trans (imageClass tall rfl h0)) ?_
  have hs : (sidePath.trans (imageClass tall rfl h0)).symm =
      (imageClass tall h0 rfl).trans sidePath.symm := by
    rw [symm_trans_eq, imageClass_symm]
  rw [hs, curveClass]
  simp only [trans_assoc, symm_trans_trans]
  rw [imageClass_comp (f := tall) (f' := tall) (a := (π / 2, height))
    (b := (π, 0)) (a' := (π / 2, height + 2 * π)) (b' := (π, 2 * π))
    ⟨fun p : ℝ × ℝ => (p.1, p.2 + 2 * π), by fun_prop⟩
    (fun p => tall_add _ _) rfl (Prod.ext rfl (zero_add _)) rfl h0
    (tall_add _ _) h1, imageClass_trans, imageClass_trans]
  refine (mk_eq_imageClass _ _ _ (Path.segment (π, 0) (π, 2 * π)) fun t =>
    injective_toTorus ?_).symm
  rw [show Path.segment (π, 0) (π, 2 * π) t = (π, 2 * π * t) from
    Prod.ext (by simp [AffineMap.lineMap_apply]) (by simp [AffineMap.lineMap_apply, mul_comm]),
    toTorus_tall hm, ← negOne_eq_exp]
  exact toTorus_curveLoop _

/-- **The twist about the curve** acts on loops. -/
theorem loopAction_curve (ht : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk t)) :
    loopAction t curveClass = curveClass ∧ loopAction t seamClass = seamClass * curveClass := by
  obtain ⟨h, k, hk⟩ := exists_loopAction_curve ht
  obtain ⟨D, hD⟩ := exists_torusHom
  have h1 : D (loopAction t seamClass) = _ :=
    hD _ _ (representsLoop_seamClass.map_of_eq ((t : Body ≃ₜ Body) : C(Body, Body)) apply_outer)
  rw [torusClass_twist_curve ht, torusClass_seamLoop, hk, map_mul, map_zpow,
    hD _ _ representsLoop_seamClass, hD _ _ representsLoop_curveClass, torusClass_seamLoop,
    torusClass_curveLoop] at h1
  have h2 : k = 1 := by simpa using congrFun (congrArg Multiplicative.toAdd h1) 1
  exact ⟨h, by rw [hk, h2, zpow_one]⟩

/-- **The twist about the seam** acts on loops. -/
theorem loopAction_seam (ht : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk t)) :
    loopAction t seamClass = seamClass ∧ loopAction t curveClass = curveClass * seamClass⁻¹ := by
  obtain ⟨h, k, hk⟩ := exists_loopAction_seam ht
  obtain ⟨D, hD⟩ := exists_torusHom
  have h1 : D (loopAction t curveClass) = _ :=
    hD _ _ (representsLoop_curveClass.map_of_eq ((t : Body ≃ₜ Body) : C(Body, Body)) apply_outer)
  rw [torusClass_twist_seam ht, torusClass_curveLoop, hk, map_mul, map_zpow,
    hD _ _ representsLoop_seamClass, hD _ _ representsLoop_curveClass, torusClass_seamLoop,
    torusClass_curveLoop] at h1
  have h2 : k = -1 := by simpa using congrFun (congrArg Multiplicative.toAdd h1) 0
  exact ⟨h, by rw [hk, h2, zpow_neg_one]⟩

end AdditionalLemmas.Lego
