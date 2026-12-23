/-
A double of a cut sheet whose equation is that of the sheet off the interval.
-/
import Canon.DefectTQFT.Proofs.FRS.DoubleExists
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.RestPatch
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandleData.Interval
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Squash.Region

/-!
# Matched doubles

A double may be rescaled along the fibres by the square root of a positive smooth function.  With
the ratio of the two equations on the rest, continued over the half-discs by the ratio of their
factors and blended to `1` there, this gives a double of a sheet cut along an interval with the
equation of a given double of the sheet off the interval.  Its handle data carry the marks over the
old bulk insertions with their vectors.

## Main definitions

* `DefectTQFT.FRS.Double.rescale`: the rescaled double.

## Main results

* `DefectTQFT.FRS.IntervalCut.exists_matchedDouble`: the matched double.
* `DefectTQFT.FRS.IntervalCut.IsFoldedData.matches`: handle data over equal equations match the
  doubles over the rest.
* `DefectTQFT.FRS.IntervalCut.exists_matched_handleData`: handle data whose doubles match.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter Function
open DefectTQFT.FlatDisc
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section Surface

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {ht q : X → ℝ}

/-- The fibres scaled by a function. -/
def scaleFibres (c : X → ℝ) (p : X × ℝ) : X × ℝ :=
  (p.1, c p.1 * p.2)

theorem contMDiff_scaleFibres {c : X → ℝ} (hc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ c) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (scaleFibres c) :=
  contMDiff_fst.prodMk ((hc.comp contMDiff_fst).mul contMDiff_snd)

/-- A positive multiple of an equation of the boundary is one. -/
theorem IsBoundaryDefining.mul_pos (hh : IsBoundaryDefining ht)
    (hq : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ q) (hq0 : ∀ x, 0 < q x) :
    IsBoundaryDefining fun x => q x * ht x where
  contMDiff := hq.mul hh.contMDiff
  nonneg x := mul_nonneg (hq0 x).le (hh.nonneg x)
  eq_zero_iff x := by rw [mul_eq_zero_iff_left (hq0 x).ne', hh.eq_zero_iff]
  mfderiv_ne_zero x hx h0 := hh.mfderiv_ne_zero x hx (by
    have h1 := ((hq.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt.mul
      (hh.contMDiff.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt).mfderiv
    rw [show q * ht = fun y => q y * ht y from rfl, h0] at h1
    let dh : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) ht x
    let dq : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) q x
    show dh = 0
    ext v
    have h2 : (0 : ℝ) = q x * dh v + ht x * dq v :=
      congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) h1
    rw [(hh.eq_zero_iff x).2 hx, zero_mul, add_zero] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (hq0 x).ne')

end Surface

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A}

/-- The region over a rescaled equation is the rescaled region. -/
def regionScale (D : Double X) {q : X.carrier → ℝ} (hq : Continuous q) (hq0 : ∀ x, 0 < q x) :
    {p : X.carrier × ℝ // p.2 ^ 2 ≤ D.height p.1} ≃ₜ
      {p : X.carrier × ℝ // p.2 ^ 2 ≤ q p.1 * D.height p.1} where
  toFun p := ⟨scaleFibres (fun x => Real.sqrt (q x)) p.1, by
    show (Real.sqrt (q p.1.1) * p.1.2) ^ 2 ≤ q p.1.1 * D.height p.1.1
    rw [mul_pow, Real.sq_sqrt (hq0 _).le]
    exact mul_le_mul_of_nonneg_left p.2 (hq0 _).le⟩
  invFun p := ⟨scaleFibres (fun x => (Real.sqrt (q x))⁻¹) p.1, by
    show ((Real.sqrt (q p.1.1))⁻¹ * p.1.2) ^ 2 ≤ D.height p.1.1
    rw [mul_pow, inv_pow, Real.sq_sqrt (hq0 _).le, inv_mul_le_iff₀ (hq0 _)]
    exact p.2⟩
  left_inv p := Subtype.ext (Prod.ext rfl
    (inv_mul_cancel_left₀ (Real.sqrt_pos.2 (hq0 _)).ne' _))
  right_inv p := Subtype.ext (Prod.ext rfl
    (mul_inv_cancel_left₀ (Real.sqrt_pos.2 (hq0 _)).ne' _))
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold scaleFibres
    fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have h : Continuous fun x => (Real.sqrt (q x))⁻¹ :=
      (Real.continuous_sqrt.comp hq).inv₀ fun x => (Real.sqrt_pos.2 (hq0 x)).ne'
    exact (continuous_fst.prodMk ((h.comp continuous_fst).mul continuous_snd)).comp
      continuous_subtype_val

/-- **The double rescaled along the fibres** by the square root of a positive function. -/
def Double.rescale (D : Double X) (q : X.carrier → ℝ) (hq : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ q)
    (hq0 : ∀ x, 0 < q x) : Double X :=
  haveI hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun x => Real.sqrt (q x) := fun x =>
    (Real.contDiffAt_sqrt (hq0 x).ne').comp_contMDiffAt (hq x)
  { height := fun x => q x * D.height x
    isBoundaryDefining := D.isBoundaryDefining.mul_pos hq hq0
    surface := D.surface
    incl := ⟨fun s => scaleFibres (fun x => Real.sqrt (q x)) (D.incl s),
      (contMDiff_scaleFibres hs).continuous.comp D.incl.continuous⟩
    contMDiff_incl := (contMDiff_scaleFibres hs).comp D.contMDiff_incl
    injective_incl := fun a b h => D.injective_incl (by
      have h1 : (D.incl a).1 = (D.incl b).1 := (congrArg Prod.fst h :)
      refine Prod.ext h1 ?_
      have h2 : Real.sqrt (q (D.incl a).1) * (D.incl a).2 =
          Real.sqrt (q (D.incl b).1) * (D.incl b).2 := (congrArg Prod.snd h :)
      rw [h1] at h2
      exact mul_left_cancel₀ (Real.sqrt_pos.2 (hq0 _)).ne' h2)
    injective_mfderiv_incl := fun s => by
      set G := scaleFibres fun x => (Real.sqrt (q x))⁻¹
      set F := scaleFibres fun x => Real.sqrt (q x)
      have hF := (contMDiff_scaleFibres hs).comp D.contMDiff_incl
      have hi : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun x => (Real.sqrt (q x))⁻¹ :=
        hs.inv₀ fun x => (Real.sqrt_pos.2 (hq0 x)).ne'
      have hid : G ∘ (F ∘ D.incl) = D.incl := funext fun y =>
        Prod.ext rfl (inv_mul_cancel_left₀ (Real.sqrt_pos.2 (hq0 _)).ne' _)
      have h := mfderiv_comp s ((contMDiff_scaleFibres hi).mdifferentiableAt (by simp))
        (hF.mdifferentiableAt (by simp))
      rw [hid] at h
      have hinj := D.injective_mfderiv_incl s
      rw [h] at hinj
      exact fun a b e => hinj (congrArg (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) G ((F ∘ D.incl) s)) e)
    range_incl := by
      ext p
      constructor
      · rintro ⟨s, rfl⟩
        show (Real.sqrt _ * (D.incl s).2) ^ 2 = _ * D.height (D.incl s).1
        rw [mul_pow, Real.sq_sqrt (hq0 _).le,
          show (D.incl s).2 ^ 2 = D.height (D.incl s).1 from
            (D.range_incl ▸ mem_range_self s : _ ∈ {p : X.carrier × ℝ | _})]
        rfl
      · intro hp
        have hp' : p.2 ^ 2 = q p.1 * D.height p.1 := hp
        obtain ⟨s, hs'⟩ := D.range_incl.superset
          (show (p.1, (Real.sqrt (q p.1))⁻¹ * p.2) ∈ {p : X.carrier × ℝ | p.2 ^ 2 = D.height p.1}
            by
              show ((Real.sqrt (q p.1))⁻¹ * p.2) ^ 2 = D.height p.1
              rw [mul_pow, inv_pow, Real.sq_sqrt (hq0 _).le, hp', inv_mul_cancel_left₀ (hq0 _).ne'])
        refine ⟨s, ?_⟩
        show scaleFibres (fun x => Real.sqrt (q x)) (D.incl s) = p
        rw [hs']
        exact Prod.ext rfl (mul_inv_cancel_left₀ (Real.sqrt_pos.2 (hq0 _)).ne' _)
    upper_orientation := fun s h =>
      D.upper_orientation s ((mul_pos_iff_of_pos_left (Real.sqrt_pos.2 (hq0 _))).1 h)
    lower_orientation := fun s h =>
      D.lower_orientation s ((pos_iff_neg_of_mul_neg h).1 (Real.sqrt_pos.2 (hq0 _)))
    lagrangian_eq := by
      rw [D.lagrangian_eq]
      let j : C(D.surface.surface.carrier, {p : X.carrier × ℝ // p.2 ^ 2 ≤ D.height p.1}) :=
        ⟨fun s => ⟨D.incl s, (D.range_incl ▸ mem_range_self s :
          D.incl s ∈ {p : X.carrier × ℝ | _}).le⟩,
          D.incl.continuous.subtype_mk fun s => (D.range_incl ▸ mem_range_self s :
            D.incl s ∈ {p : X.carrier × ℝ | _}).le⟩
      let Φ := regionScale D hq.continuous hq0
      have h := AlgebraicTopology.singularCohomologyB.map_range_eq_of_homeomorph (K := ℝ)
        (ContinuousMap.id D.surface.surface.carrier) j ((Φ : C(_, _)).comp j) Φ rfl ℝ 1
      rw [AlgebraicTopology.singularCohomologyB.map_id, Submodule.map_id] at h
      exact h.symm
    marks_bulk := fun b above => by
      obtain ⟨m, hm, hpt, hpos, hcol, hor⟩ := D.marks_bulk b above
      refine ⟨m, hm, ?_, hpos, hcol, hor⟩
      show scaleFibres (fun x => Real.sqrt (q x)) (D.incl m.pt) = _
      rw [hpt]
      refine Prod.ext rfl ?_
      show Real.sqrt _ * (_ * Real.sqrt _) = _ * Real.sqrt _
      rw [Real.sqrt_mul (hq0 _).le]
      ring
    marks_bulk_opposite := fun b m hm m' hm' e e' h h' =>
      D.marks_bulk_opposite b m hm m' hm' e e'
        ((mul_pos_iff_of_pos_left (Real.sqrt_pos.2 (hq0 _))).1 h)
        ((pos_iff_neg_of_mul_neg h').1 (Real.sqrt_pos.2 (hq0 _)))
    marks_bdry := fun b => by
      obtain ⟨m, hm, hpt, hpos, hcol, hv, h1, h2⟩ := D.marks_bdry b
      have hrate : rateAlong (fun y => Real.sqrt (q (D.incl y).1) * (D.incl y).2) m.pt m.vec =
          Real.sqrt (q (X.bdryPt b)) * rateAlong (fun y => (D.incl y).2) m.pt m.vec := by
        have ha : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (fun y => Real.sqrt (q (D.incl y).1)) m.pt :=
          (hs.comp (contMDiff_fst.comp D.contMDiff_incl)).mdifferentiableAt (by simp)
        have hb : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (fun y => (D.incl y).2) m.pt :=
          (contMDiff_snd.comp D.contMDiff_incl).mdifferentiableAt (by simp)
        have h4 := (ha.hasMFDerivAt.mul hb.hasMFDerivAt).mfderiv
        refine (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L m.vec) h4).trans ?_
        show Real.sqrt (q (D.incl m.pt).1) • rateAlong (fun y => (D.incl y).2) m.pt m.vec +
          (D.incl m.pt).2 • rateAlong (fun y => Real.sqrt (q (D.incl y).1)) m.pt m.vec = _
        rw [hpt, zero_smul, add_zero, smul_eq_mul]
      refine ⟨m, hm, ?_, hpos, hcol, hv, fun h => lt_of_lt_of_eq
        (mul_pos (Real.sqrt_pos.2 (hq0 _)) (h1 h)) hrate.symm, fun h => lt_of_eq_of_lt hrate
        (mul_neg_of_pos_of_neg (Real.sqrt_pos.2 (hq0 _)) (h2 h))⟩
      show scaleFibres (fun x => Real.sqrt (q x)) (D.incl m.pt) = _
      rw [hpt]
      exact Prod.ext rfl (mul_zero _)
    marks_over := D.marks_over }

variable {f : ℝ × ℝ → X.carrier} {r : ℝ} {M N : Mod C A} {U U' : C}
  {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}

omit [MonObj A] in
/-- The ratio of two equations of the boundary is unique. -/
theorem eqOn_of_mul_eq {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {h a a' : S → ℝ} {W : Set S} (hh : IsBoundaryDefining h)
    (hW : IsOpen W) (ha : ContinuousOn a W) (ha' : ContinuousOn a' W)
    (he : ∀ y ∈ W, a y * h y = a' y * h y) : EqOn a a' W := by
  refine EqOn.of_subset_closure (s := W ∩ (𝓡∂ 2).interior S) (fun y hy => ?_) ha ha'
    inter_subset_left fun y hy => hW.inter_closure ⟨hy, (𝓡∂ 2).dense_interior (M := S) y⟩
  exact mul_right_cancel₀ (fun h0 => Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hy.2
    ((hh.eq_zero_iff y).1 h0)) (he y hy.1)

/-- A double of the cut sheet with the equation of `D` off the interval. -/
theorem IntervalCut.exists_matchedDouble (hf : IsIntervalCollar X f r M N)
    (Y : IntervalCut X f r M N U U' ψ ψ') (D : Double X) :
    ∃ E : Double Y.sheet, ∀ x ∉ f '' chord, E.height (Y.rest x) = D.height x := by
  classical
  obtain ⟨E⟩ := Double.nonempty Y.sheet
  have hr := hf.width.1
  obtain ⟨_, _, _, m, hd, -⟩ := Y.exists_isSquashData hf D.isBoundaryDefining E.isBoundaryDefining
    (half_pos hr) (half_lt_self hr)
  obtain ⟨κ, hκ, hκh⟩ := hf.exists_stripFactor D.isBoundaryDefining
  choose κ' hκ' hκh' using fun b => Y.exists_capFactor E.isBoundaryDefining b
  obtain ⟨P, hPs, -, hP, -⟩ := Y.exists_restPatch hf
  set R : Set Y.sheet.carrier := (⋃ b, Y.capRegion 0 b)ᶜ with hR
  have hRo : IsOpen R := hPs ▸ P.toPart.open_source
  have hRrest : R = Y.rest '' (f '' chord)ᶜ := (Y.image_rest_eq hf).symm
  -- the half-discs
  set V : Bool → Set Carrier := fun b => {x | -r < side b * (flatCoord x).2} with hV
  have hVo : ∀ b, IsOpen (V b) := fun b => isOpen_lt continuous_const
    (continuous_const.mul (continuous_snd.comp contMDiff_flatCoord.continuous))
  choose Φ hΦs hΦt hΦ _ hΦi using fun b =>
    DefectTQFT.exists_openPartialHomeomorph_of_injOn (I := 𝓡∂ 2) (J := 𝓡∂ 2) (n := ∞) (hVo b)
      (f := Y.cap b ∘ flatCoord)
      (fun x hx => flatPt_flatCoord x ▸ Y.isLocalDiffeomorphAt_cap b ⟨flatCoord_mem x, hx⟩)
      fun x hx y hy e => flatCoord_injective
        (Y.cap_injective b b _ _ ⟨flatCoord_mem x, hx⟩ ⟨flatCoord_mem y, hy⟩ e).2
  have hdisj : ∀ {b b' y}, y ∈ (Φ b).target → y ∈ (Φ b').target → b = b' := by
    intro b b' y hy hy'
    rw [hΦt] at hy hy'
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨u', hu', e⟩ := hy'
    exact (Y.cap_injective b' b _ _ ⟨flatCoord_mem u', hu'⟩ ⟨flatCoord_mem u, hu⟩ e).1.symm
  -- the continued ratio
  let s : Bool → Carrier → ℝ := fun b x =>
    Real.smoothTransition (2 - 3 / r * (side b * (flatCoord x).2))
  let e : Bool → Carrier → ℝ := fun b x => Real.exp (s b x * Real.log (κ x / κ' b x))
  let ρ : Bool → Y.sheet.carrier → ℝ := fun b y => e b ((Φ b).symm y)
  have he : ∀ b, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (e b) (V b) := fun b x hx => by
    refine ContMDiffAt.contMDiffWithinAt ?_
    refine Real.contDiff_exp.contDiffAt.comp_contMDiffAt ?_
    have hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (s b) :=
      Real.smoothTransition.contDiff.comp_contMDiff
        ((contDiff_const.sub (contDiff_const.mul (contDiff_const.mul contDiff_snd))).comp_contMDiff
          contMDiff_flatCoord)
    rcases lt_or_ge (side b * (flatCoord x).2) r with hlt | hge
    · have habs : |(flatCoord x).2| < r := by
        have h : |side b * (flatCoord x).2| < r := abs_lt.2 ⟨hx, hlt⟩
        cases b <;> simpa [side] using h
      refine hs.contMDiffAt.mul (ContDiffAt.comp_contMDiffAt (g := Real.log)
        (Real.contDiffAt_log.2 (div_pos (hκh x habs).1 (hκh' b x hx).1).ne') ?_)
      exact (hκ.contMDiffAt ((isOpen_lt (continuous_abs.comp (continuous_snd.comp
        contMDiff_flatCoord.continuous)) continuous_const).mem_nhds habs)).div₀
        ((hκ' b).contMDiffAt ((hVo b).mem_nhds hx)) (hκh' b x hx).1.ne'
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have ho : IsOpen {z : Carrier | 2 * r / 3 < side b * (flatCoord z).2} :=
        isOpen_lt continuous_const
          (continuous_const.mul (continuous_snd.comp contMDiff_flatCoord.continuous))
      filter_upwards [ho.mem_nhds (show 2 * r / 3 < side b * (flatCoord x).2 by linarith)] with z hz
      have h2 : 2 - 3 / r * (side b * (flatCoord z).2) ≤ 0 := by
        have hz' : 2 * r / 3 < side b * (flatCoord z).2 := hz
        rw [sub_nonpos, div_mul_eq_mul_div, le_div_iff₀ hr]
        linarith
      show s b z * _ = 0
      rw [show s b z = 0 from Real.smoothTransition.zero_of_nonpos h2, zero_mul]
  have hρ : ∀ b, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (ρ b) (Φ b).target := fun b =>
    (he b).comp (hΦi b) fun y hy => hΦs b ▸ (Φ b).map_target hy
  have hmP : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun y => m (P.toPart y)) R :=
    hd.ratio_smooth.comp (hPs ▸ P.isSmoothPart.smooth) fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hRrest ▸ hy
      rw [mem_preimage, hP x hx]
      exact hx
  have hsame : ∀ b, EqOn (fun y => m (P.toPart y)) (ρ b) (R ∩ (Φ b).target) := by
    intro b
    refine eqOn_of_mul_eq E.isBoundaryDefining (hRo.inter (Φ b).open_target)
      (hmP.continuousOn.mono inter_subset_left) ((hρ b).continuousOn.mono inter_subset_right) ?_
    rintro y ⟨hy, hyt⟩
    obtain ⟨x, hx, rfl⟩ := hRrest ▸ hy
    obtain ⟨u, hu, hue⟩ := hΦt b ▸ hyt
    obtain ⟨hneg, rfl⟩ := (Y.overlap x hx b _ ⟨flatCoord_mem u, hu⟩).1 hue.symm
    have habs : |(flatCoord u).2| < r := by
      have h : |side b * (flatCoord u).2| < r := abs_lt.2 ⟨hu, hneg.trans hr⟩
      cases b <;> simpa [side] using h
    have hsym : (Φ b).symm (Y.rest (f (flatCoord u))) = u := by
      rw [← hue, ← hΦ b]
      exact (Φ b).left_inv (hΦs b ▸ hu)
    obtain ⟨hk, hkD⟩ := hκh u habs
    obtain ⟨hk', hkE⟩ := hκh' b u hu
    have h1 : s b u = 1 := Real.smoothTransition.one_of_one_le (by
      have h : 3 / r * (side b * (flatCoord u).2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le
      linarith)
    show m (P.toPart _) * _ = ρ b _ * _
    rw [hP _ hx, ← (hd.ratio _ hx).2, hkD]
    show _ = Real.exp (s b _ * Real.log (κ _ / κ' b _)) * _
    rw [hsym, h1, _root_.one_mul, Real.exp_log (div_pos hk hk'),
      show E.height (Y.rest (f (flatCoord u))) = κ' b u * flatHeight u from hue ▸ hkE,
      ← _root_.mul_assoc, div_mul_cancel₀ _ hk'.ne']
  let q : Y.sheet.carrier → ℝ := fun y =>
    if y ∈ R then m (P.toPart y) else if y ∈ (Φ true).target then ρ true y else ρ false y
  have hcover : ∀ y ∉ R, ∃ b, y ∈ (Φ b).target := fun y hy => by
    obtain ⟨b, p, hp, rfl⟩ := mem_iUnion.1 (not_not.1 hy)
    refine ⟨b, hΦt b ▸ ⟨flatPt p, ?_, congrArg (Y.cap b) (flatCoord_flatPt hp.1)⟩⟩
    show -r < side b * (flatCoord (flatPt p)).2
    rw [flatCoord_flatPt hp.1]
    linarith [hp.2]
  have hqρ : ∀ b, EqOn q (ρ b) (Φ b).target := fun b y hy => by
    by_cases hyR : y ∈ R
    · exact (if_pos hyR).trans (hsame b ⟨hyR, hy⟩)
    refine (if_neg hyR).trans ?_
    cases b
    · exact if_neg fun h => absurd (hdisj hy h) Bool.false_ne_true
    · exact if_pos hy
  have hq : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ q := fun y => by
    by_cases hy : y ∈ R
    · exact (hmP.contMDiffAt (hRo.mem_nhds hy)).congr_of_eventuallyEq
        (eventually_of_mem (hRo.mem_nhds hy) fun z hz => if_pos hz)
    · obtain ⟨b, hb⟩ := hcover y hy
      exact ((hρ b).contMDiffAt ((Φ b).open_target.mem_nhds hb)).congr_of_eventuallyEq
        (eventually_of_mem ((Φ b).open_target.mem_nhds hb) (hqρ b))
  have hq0 : ∀ y, 0 < q y := fun y => by
    by_cases hy : y ∈ R
    · obtain ⟨x, hx, rfl⟩ := hRrest ▸ hy
      show 0 < ite _ _ _
      rw [if_pos hy, hP x hx]
      exact (hd.ratio x hx).1
    · obtain ⟨b, hb⟩ := hcover y hy
      rw [hqρ b hb]
      exact Real.exp_pos _
  refine ⟨E.rescale q hq hq0, fun x hx => ?_⟩
  show ite _ _ _ * E.height (Y.rest x) = _
  rw [if_pos (hRrest ▸ mem_image_of_mem _ hx), hP x hx]
  exact (hd.ratio x hx).2.symm

section Handle

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {r : ℝ}
  {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  {θ : 𝟭 C ≅ 𝟭 C} {e : U ≅ U'ᘁ} {D : Double X}

/-- Handle data over equal equations match the doubles over the rest. -/
theorem IntervalCut.IsFoldedData.matches {Y : IntervalCut X f r M N U U' ψ ψ'}
    {D' : Double Y.sheet} {Pc : ArcPairs D'.surface}
    {glue : D'.surface.surface.carrier → D.surface.surface.carrier}
    (hH : Y.IsFoldedData θ e D D' Pc glue) (hF : IsFolded (T := D.surface) Pc glue)
    (hf : IsIntervalCollar X f r M N)
    (hh : ∀ x ∉ f '' chord, D'.height (Y.rest x) = D.height x) (P : SheetPatch Y.sheet X)
    (hPs : P.toPart.source = (⋃ b, Y.capRegion 0 b)ᶜ)
    (hP : ∀ x ∉ f '' chord, P.toPart (Y.rest x) = x)
    (hPb : ∀ b, P.bulk (Y.bulkEquiv b) = b) : P.Matches D' D := by
  obtain ⟨hnum, hcap, -, -, hglue⟩ := hH
  have hR : P.toPart.source = Y.rest '' (f '' chord)ᶜ := hPs.trans (Y.image_rest_eq hf).symm
  refine ⟨fun y hy => ?_, fun b' m' hm' hpt => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hR ▸ hy
    rw [hP x hx, hh x hx]
  obtain ⟨b, rfl⟩ := Y.bulkEquiv.surjective b'
  rw [hPb] at hpt
  have hxb := hf.bulk_notMem b
  obtain ⟨m, hm, hmc, hg⟩ := hF.marks_surj m' hm'
  obtain ⟨hclosed, m'', hm'', hpt'', -, -, hvec⟩ := hF.marks m hm hmc
  obtain rfl : m' = m'' := (D.surface.injOn_pt hm'' hm' (hpt''.trans hg)).symm
  -- points over the rest are on no cap
  have hoff : ∀ z, (D'.incl z).1 ∈ Y.rest '' (f '' chord)ᶜ → z ∉ Pc.openCaps := by
    rintro z ⟨x, hx, hzx⟩ hz
    obtain ⟨l, hz⟩ := mem_iUnion.1 hz
    obtain ⟨c, p, ⟨hp, -⟩, rfl⟩ := mem_iUnion.1 hz
    have hl : l = Fin.cast hnum.symm 0 := Fin.ext (by
      have := l.isLt
      simp only [Fin.val_cast, Fin.val_zero]
      omega)
    subst hl
    rw [hcap c p hp] at hzx
    have hmem : (p.1, p.2.2) ∈ discCap r c :=
      ⟨show p.1 ^ 2 + p.2.2 ^ 2 ≤ 1 by
        have h : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := hp.1
        nlinarith [sq_nonneg p.2.1],
        lt_of_lt_of_le (neg_neg_of_pos hf.width.1) hp.2⟩
    exact absurd ((Y.overlap x hx c _ hmem).1 hzx).1 (not_lt.2 hp.2)
  have hx : ∃ x ∉ f '' chord, (D'.incl m.pt).1 = Y.rest x := by
    rcases D'.marks_over m hm with ⟨c, hc⟩ | ⟨c, hc⟩
    · obtain ⟨c, rfl⟩ := Y.bulkEquiv.surjective c
      exact ⟨_, hf.bulk_notMem c, hc.symm.trans (Y.bulk_old c).1⟩
    obtain ⟨c | c, rfl⟩ := Y.bdryEquiv.surjective c
    · exact ⟨_, hf.bdry_notMem c, hc.symm.trans (Y.bdry_old c).1⟩
    refine absurd (show m.pt ∈ Pc.closedCaps from mem_iUnion.2 ⟨Fin.cast hnum.symm 0,
      mem_iUnion.2 ⟨c, ((0 : ℝ), (0 : ℝ), side c), ?_, ?_⟩⟩) hclosed
    · exact ⟨show (0 : ℝ) ^ 2 + 0 ^ 2 + side c ^ 2 = 1 by cases c <;> norm_num [side],
        show 0 ≤ side c * side c from mul_self_nonneg _⟩
    have h0 : D'.height (D'.incl m.pt).1 = 0 := by
      rw [← hc, D'.isBoundaryDefining.eq_zero_iff]
      exact Y.sheet.bdryPt_boundary _
    refine D'.injective_incl ((hcap c _ ?_).trans (Prod.ext ?_ ?_))
    · exact ⟨show (0 : ℝ) ^ 2 + 0 ^ 2 + side c ^ 2 = 1 by cases c <;> norm_num [side],
        show 0 ≤ side c * side c from mul_self_nonneg _⟩
    · exact (Y.bdry_new c).1.symm.trans hc
    · rw [Real.sign_zero, zero_mul]
      exact (sq_eq_zero_iff.1 ((D'.incl_level m.pt).trans h0)).symm
  obtain ⟨x, hx, hmx⟩ := hx
  obtain ⟨hgx, hgs⟩ := hglue m.pt (hoff _ ⟨x, hx, hmx.symm⟩) x hx hmx
  obtain rfl : x = X.bulkPt b := hgx.symm.trans ((congrArg (fun z => (D.incl z).1) hg).trans hpt)
  rw [hg] at hgs
  refine ⟨m, hm, Prod.ext (hmx.trans (Y.bulk_old b).1.symm) ?_, 1, one_pos, ?_⟩
  · show (D'.incl m.pt).2 = (D.incl m'.pt).2
    rw [← sign_mul_abs (D'.incl m.pt).2, ← sign_mul_abs (D.incl m'.pt).2, ← hgs,
      ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, D'.incl_level, D.incl_level, hmx,
      hh _ hxb, hpt]
  rw [one_smul]
  -- the vectors
  set φ := fun z => (D'.incl z).1
  set ψ₀ := fun z => (D.incl z).1
  have hPd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) P.toPart (φ m.pt) :=
    (P.isSmoothPart.smooth.contMDiffAt (P.toPart.open_source.mem_nhds
      (hR.symm ▸ ⟨_, hx, hmx.symm⟩))).mdifferentiableAt (by simp)
  have hφ : MDifferentiableAt (𝓡 2) (𝓡∂ 2) φ m.pt :=
    (contMDiff_fst.comp D'.contMDiff_incl).mdifferentiableAt (by simp)
  have heq : ψ₀ ∘ glue =ᶠ[𝓝 m.pt] P.toPart ∘ φ := by
    filter_upwards [(P.toPart.open_source.preimage
      (continuous_fst.comp D'.incl.continuous)).mem_nhds
      (show φ m.pt ∈ P.toPart.source from hR.symm ▸ ⟨_, hx, hmx.symm⟩)] with z hz
    obtain ⟨y, hy, hyz⟩ := hR ▸ (hz : φ z ∈ P.toPart.source)
    show (D.incl (glue z)).1 = P.toPart (φ z)
    rw [(hglue z (hoff z ⟨y, hy, hyz⟩) y hy hyz.symm).1,
      show φ z = Y.rest y from hyz.symm, hP y hy]
  have h1 := mfderiv_comp_apply (g := ψ₀) m.pt
    ((contMDiff_fst.comp D.contMDiff_incl).mdifferentiableAt (by simp))
    ((hF.smooth _ hclosed).1.mdifferentiableAt (by simp)) m.vec
  rw [heq.mfderiv_eq] at h1
  replace h1 := (mfderiv_comp_apply m.pt hPd hφ m.vec).symm.trans h1
  have hφb : φ m.pt = Y.sheet.bulkPt (Y.bulkEquiv b) := hmx.trans (Y.bulk_old b).1.symm
  rw [hφb] at h1
  have key : ∀ s₁ (w : EuclideanSpace ℝ (Fin 2)), s₁ = m'.pt → w = m'.vec →
      (mfderiv (𝓡 2) (𝓡∂ 2) ψ₀ m'.pt m'.vec : EuclideanSpace ℝ (Fin 2)) =
        mfderiv (𝓡 2) (𝓡∂ 2) ψ₀ s₁ w := by
    rintro _ _ rfl rfl
    rfl
  exact (key _ _ hg hvec).trans h1.symm

/-- **Matched handle data**: the equation of `D` off the interval and its marks over the bulk. -/
theorem IntervalCut.exists_matched_handleData (hf : IsIntervalCollar X f r M N)
    (Y : IntervalCut X f r M N U U' ψ ψ') (θ : 𝟭 C ≅ 𝟭 C) (e : U ≅ U'ᘁ) (D : Double X)
    (P : SheetPatch Y.sheet X) (hPs : P.toPart.source = (⋃ b, Y.capRegion 0 b)ᶜ)
    (hP : ∀ x ∉ f '' chord, P.toPart (Y.rest x) = x)
    (hPb : ∀ b, P.bulk (Y.bulkEquiv b) = b) :
    ∃ (D' : Double Y.sheet) (Pc : ArcPairs D'.surface) (glue : _),
      Y.IsFoldedData θ e D D' Pc glue ∧ IsFolded (T := D.surface) Pc glue ∧
        (∀ x ∉ f '' chord, D'.height (Y.rest x) = D.height x) ∧ P.Matches D' D := by
  obtain ⟨E, hE⟩ := Y.exists_matchedDouble hf D
  obtain ⟨D', Pc, glue, hH, hF, heq⟩ := Y.exists_isFoldedData_height hf θ e D E
  have hh : ∀ x ∉ f '' chord, D'.height (Y.rest x) = D.height x := fun x hx => by
    rw [heq]
    exact hE x hx
  exact ⟨D', Pc, glue, hH, hF, hh, hH.matches hF hf hh P hPs hP hPb⟩

end Handle

end DefectTQFT.FRS

end
