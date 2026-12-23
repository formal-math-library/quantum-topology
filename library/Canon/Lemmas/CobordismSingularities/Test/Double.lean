import Canon.Lemmas.CobordismSingularities.Reduction.Width
import Canon.Lemmas.CobordismSingularities.Test.Collared
import Canon.Lemmas.CobordismSingularities.Test.Reflect

/-!
# The symmetric double of a collared family

A family framed on its half with an exact collar along the hyperplane `x₀ = 0` has a symmetric
double: its pullback along a smoothing of the absolute value of `x₀` within the collar.  It is the
family itself on the half-space, with the same vertical spaces, so it carries the same framing
there.

## Main results

* `CobordismSingularities.Test.wall_of_isCollared`: the frame of a collared family at the
  hyperplane.
* `CobordismSingularities.Test.exists_double`: the double.
* `CobordismSingularities.Test.halfGraph_halfFraming`: the half of a framed family.
-/

open Bundle HigherBord
open scoped ContDiff

namespace CobordismSingularities.Test

open CobordismProgram.Fold (FrGraph vecCoord vecUnit foldPoint multiplier vertMap slope frameCoord
  vecCoord_vecUnit)

noncomputable section

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The point with its first coordinate replaced by the absolute value. -/
def absPoint (x : Total (r + 1) d l) : Total (r + 1) d l :=
  (Function.update x.1 0 |x.1 0|, x.2)

/-- The first coordinate of the point with absolute first coordinate. -/
theorem absPoint_fst_zero (x : Total (r + 1) d l) : (absPoint x).1 0 = |x.1 0| := by
  simp [absPoint]

/-- A point with nonnegative first coordinate is its absolute point. -/
theorem absPoint_of_nonneg {x : Total (r + 1) d l} (h : 0 ≤ x.1 0) : absPoint x = x := by
  refine Prod.ext ?_ rfl
  show Function.update x.1 0 |x.1 0| = x.1
  rw [abs_of_nonneg h, Function.update_eq_self]

/-- The framing at each point of the half is a linear equivalence. -/
def IsLinearHalf {σ : PBordSimplex (r + 1) (n + 1) d k l}
    (F : halfBundle σ.M → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  ∀ x ∈ σ.M, 0 ≤ x.1 0 →
    ∃ e : verticalSpace σ.M x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      ∀ q : halfBundle σ.M, ∀ hq : q.1.1 = x, F q = e ⟨q.1.2, hq ▸ q.2.1.2⟩

variable {σ : PBordSimplex (r + 1) (n + 1) d k l}
  {F : halfBundle σ.M → EuclideanSpace ℝ (Fin (n + 1))}

/-- The triple of a point, a vector and a value. -/
def pointTriple (x : Total (r + 1) d l) (u : (Fin (r + 1) → ℝ) × (Fin d → ℝ))
    (a : EuclideanSpace ℝ (Fin (n + 1))) : FrGraph n d l :=
  ((x.toInf, (extendZero (r + 1) u.1, u.2)), TotalSpace.mk' _ PUnit.unit a)

/-- The triples of the half-framed family over a given point. -/
theorem pointTriple_mem_halfGraph (hlin : IsLinearHalf F) {x : Total (r + 1) d l}
    {u : (Fin (r + 1) → ℝ) × (Fin d → ℝ)} {a : EuclideanSpace ℝ (Fin (n + 1))}
    (h : pointTriple x u a ∈ halfGraph F) :
    ∃ q : halfBundle σ.M, q.1 = (x, u) ∧ F q = a ∧ ∃ e :
      verticalSpace σ.M x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
        ∀ q' : halfBundle σ.M, ∀ hq : q'.1.1 = x, F q' = e ⟨q'.1.2, hq ▸ q'.2.1.2⟩ := by
  obtain ⟨q, hq⟩ := h
  have h1 : q.1.1 = x := Prod.ext (extendZero_injective _ (congrArg (fun y => y.1.1.1) hq :))
    (congrArg (fun y => y.1.1.2) hq :)
  have h2 : q.1.2 = u := Prod.ext (extendZero_injective _ (congrArg (fun y => y.1.2.1) hq :))
    (congrArg (fun y => y.1.2.2) hq :)
  refine ⟨q, Prod.ext h1 h2, ?_, hlin x (h1 ▸ q.2.1.1) (h1 ▸ q.2.2)⟩
  exact congrArg (fun y : FrGraph n d l => frameCoord y) hq

/-- A triple of a point of the half with the zero vector. -/
theorem pointTriple_zero_mem (hlin : IsLinearHalf F) {x : Total (r + 1) d l} (hx : x ∈ σ.M)
    (h0 : 0 ≤ x.1 0) : pointTriple x 0 0 ∈ halfGraph F := by
  obtain ⟨e, he⟩ := hlin x hx h0
  refine ⟨⟨(x, 0), ⟨hx, Submodule.zero_mem _⟩, h0⟩, ?_⟩
  refine Prod.ext rfl (TotalSpace.ext rfl (heq_of_eq ?_))
  exact (he _ rfl).trans (map_zero e)

/-- The boundary triple of a triple of a point. -/
theorem wallTriple_pointTriple (x : Total (r + 1) d l) (u : (Fin (r + 1) → ℝ) × (Fin d → ℝ))
    (a : EuclideanSpace ℝ (Fin (n + 1))) :
    wallTriple (pointTriple x u a) =
      pointTriple (Function.update x.1 0 0, x.2) (Function.update u.1 0 0, u.2)
        (a - EuclideanSpace.single (Fin.last n) (a (Fin.last n))) := by
  unfold wallTriple pointTriple
  simp only [Total.toInf, CobordismProgram.Fold.extendZero_update]
  rfl

/-- The boundary triple of a triple with the zero vector. -/
theorem wallTriple_pointTriple_zero (x : Total (r + 1) d l) :
    wallTriple (pointTriple (n := n) x 0 0) = pointTriple (Function.update x.1 0 0, x.2) 0 0 := by
  rw [wallTriple_pointTriple]
  congr 1
  · refine Prod.ext (funext fun i => ?_) rfl
    rcases eq_or_ne i 0 with rfl | hi <;> simp [*]
  · simp

/-- The first coordinate of the point of a triple. -/
theorem pointTriple_fst (x : Total (r + 1) d l) (u : (Fin (r + 1) → ℝ) × (Fin d → ℝ))
    (a : EuclideanSpace ℝ (Fin (n + 1))) :
    (pointTriple x u a).1.1.1 0 = x.1 0 ∧ (pointTriple x u a).1.2.1 0 = vecCoord r d u := by
  constructor <;> simp [pointTriple, Total.toInf, extendZero, vecCoord]

section Band

variable {ε : (Fin d → ℝ) × ExtSimplex l → ℝ}
  (hε : ∀ z : FrGraph n d l, z.1.1.2 ∈ boxFamily σ.I → z.1.1.1 0 < ε z.1.1.2 →
    (z ∈ halfGraph F ↔
      0 ≤ z.1.1.1 0 ∧ z.1.2.1 0 = frameCoord z (Fin.last n) ∧ wallTriple z ∈ halfGraph F))

include hε

/-- In the band a point of the half lies over its point on the hyperplane. -/
theorem mem_iff_flat (hlin : IsLinearHalf F) {x : Total (r + 1) d l} (hb : x.2 ∈ boxFamily σ.I)
    (h0 : 0 ≤ x.1 0) (hlt : x.1 0 < ε x.2) :
    x ∈ σ.M ↔ ((Function.update x.1 0 0, x.2) : Total (r + 1) d l) ∈ σ.M := by
  have key := hε (pointTriple x 0 0) hb ((pointTriple_fst x 0 0).1.symm ▸ hlt)
  rw [wallTriple_pointTriple_zero] at key
  constructor
  · intro hx
    obtain ⟨q, hq, -⟩ := pointTriple_mem_halfGraph hlin
      (key.1 (pointTriple_zero_mem hlin hx h0)).2.2
    have hq1 : q.1.1 = ((Function.update x.1 0 0, x.2) : Total (r + 1) d l) := congrArg Prod.fst hq
    exact hq1 ▸ q.2.1.1
  · intro hx
    have hz : pointTriple (n := n) (x := ((Function.update x.1 0 0, x.2) : Total (r + 1) d l))
        0 0 ∈ halfGraph F := pointTriple_zero_mem hlin hx (by simp)
    obtain ⟨q, hq, -⟩ := pointTriple_mem_halfGraph hlin (key.2 ⟨(pointTriple_fst x 0 0).1.symm ▸ h0,
      by simp [pointTriple, extendZero, frameCoord], hz⟩)
    have hq1 : q.1.1 = x := congrArg Prod.fst hq
    exact hq1 ▸ q.2.1.1

/-- In the band the unit vector of the first coordinate is the last vector of the frame, and the
others are tangent to the hyperplane. -/
theorem frame_band (hlin : IsLinearHalf F) (q : halfBundle σ.M) (hlt : q.1.1.1 0 < ε q.1.1.2) :
    F q (Fin.last n) = vecCoord r d q.1.2 ∧ vecUnit r d ∈ verticalSpace σ.M q.1.1 ∧
      (q.1.2 = vecUnit r d → F q = EuclideanSpace.single (Fin.last n) 1) := by
  have hb := σ.subset_box _ q.2.1.1
  have hfst := fun u a => pointTriple_fst (n := n) q.1.1 u a
  have h1 : pointTriple q.1.1 q.1.2 (F q) ∈ halfGraph F := ⟨q, rfl⟩
  have hlast := ((hε _ hb ((hfst _ _).1.symm ▸ hlt)).1 h1).2.1
  rw [(hfst _ _).2] at hlast
  have hflat : ((Function.update q.1.1.1 0 0, q.1.1.2) : Total (r + 1) d l) ∈ σ.M :=
    (mem_iff_flat hε hlin hb q.2.2 hlt).1 q.2.1.1
  have h2 : pointTriple q.1.1 (vecUnit r d) (EuclideanSpace.single (Fin.last n) 1) ∈
      halfGraph F := by
    refine (hε _ hb ((hfst _ _).1.symm ▸ hlt)).2 ⟨(hfst _ _).1.symm ▸ q.2.2, ?_, ?_⟩
    · rw [(hfst _ _).2, vecCoord_vecUnit]
      simp [pointTriple, frameCoord]
    · rw [wallTriple_pointTriple]
      have hu : ((Function.update (vecUnit r d).1 0 0, (vecUnit r d).2) :
          (Fin (r + 1) → ℝ) × (Fin d → ℝ)) = 0 := by
        simp [vecUnit, Pi.single, Function.update_idem]
      rw [hu]
      simpa [PiLp.single_apply] using pointTriple_zero_mem hlin hflat (by simp)
  obtain ⟨q', hq', hF', e, he⟩ := pointTriple_mem_halfGraph hlin h2
  have hu1 : q'.1.1 = q.1.1 := (congrArg Prod.fst hq' :)
  have hu2 : q'.1.2 = vecUnit r d := congrArg Prod.snd hq'
  refine ⟨hlast.symm, hu2 ▸ hu1 ▸ q'.2.1.2, fun h => ?_⟩
  rw [he q rfl, ← hF', he q' hu1]
  exact congrArg e (Subtype.ext (h.trans hu2.symm))

/-- Points of the half in the band over one point of the hyperplane have one vertical space. -/
theorem verticalSpace_band (hlin : IsLinearHalf F) {x x' : Total (r + 1) d l} (hx : x ∈ σ.M)
    (h0 : 0 ≤ x.1 0) (hlt : x.1 0 < ε x.2) (h0' : 0 ≤ x'.1 0) (hlt' : x'.1 0 < ε x'.2)
    (heq : ((Function.update x.1 0 0, x.2) : Total (r + 1) d l) =
      (Function.update x'.1 0 0, x'.2)) {u : (Fin (r + 1) → ℝ) × (Fin d → ℝ)}
    (hu : u ∈ verticalSpace σ.M x) : u ∈ verticalSpace σ.M x' := by
  have hb := σ.subset_box _ hx
  have hq : ((x, u) : _ × _) ∈ halfBundle σ.M := ⟨⟨hx, hu⟩, h0⟩
  have h1 : pointTriple x u (F ⟨_, hq⟩) ∈ halfGraph F := ⟨⟨_, hq⟩, rfl⟩
  obtain ⟨-, hv, hw⟩ := (hε _ hb ((pointTriple_fst x u _).1.symm ▸ hlt)).1 h1
  have hb' : x'.2 ∈ boxFamily σ.I := (congrArg Prod.snd heq :) ▸ hb
  have h2 : pointTriple x' u (F ⟨_, hq⟩) ∈ halfGraph F := by
    refine (hε _ hb' ((pointTriple_fst x' u _).1.symm ▸ hlt')).2
      ⟨(pointTriple_fst x' u _).1.symm ▸ h0', ?_, ?_⟩
    · rw [(pointTriple_fst x' u _).2, ← (pointTriple_fst x u (F ⟨_, hq⟩)).2]
      exact hv
    · rw [wallTriple_pointTriple] at hw ⊢
      rwa [← heq]
  obtain ⟨q', hq', -⟩ := pointTriple_mem_halfGraph hlin h2
  have hu1 : q'.1.1 = x' := congrArg Prod.fst hq'
  have hu2 : q'.1.2 = u := congrArg Prod.snd hq'
  exact hu2 ▸ hu1 ▸ q'.2.1.2

end Band

/-- At the hyperplane the frame of a collared half-framed family is its wall's followed by the unit
vector of the first coordinate. -/
theorem wall_of_isCollared (hlin : IsLinearHalf F) (hc : IsCollared σ.I (halfGraph F))
    (q : halfBundle σ.M) (h0 : q.1.1.1 0 = 0) :
    F q (Fin.last n) = vecCoord r d q.1.2 ∧ vecUnit r d ∈ verticalSpace σ.M q.1.1 ∧
      (q.1.2 = vecUnit r d → F q = EuclideanSpace.single (Fin.last n) 1) := by
  obtain ⟨ε, -, hpos, hε⟩ := hc
  exact frame_band hε hlin q (h0 ▸ hpos _ (σ.subset_box _ q.2.1.1))

/-- The switch between the two signs: one from `1` on and zero up to one half. -/
def absSwitch (u : ℝ) : ℝ := Real.smoothTransition (2 * u - 1)

/-- A smoothing of the absolute value within a width. -/
def smoothAbs (η : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
    (p : ℝ × (Fin d → ℝ) × (Fin (l + 1) → ℝ)) : ℝ :=
  p.1 * (absSwitch (p.1 / η p.2) - absSwitch (-(p.1 / η p.2)))

/-- The smoothing is smooth where the width is positive. -/
theorem contDiffOn_smoothAbs {η : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η)
    {W : Set ((Fin d → ℝ) × (Fin (l + 1) → ℝ))} (hpos : ∀ q ∈ W, 0 < η q) :
    ContDiffOn ℝ ∞ (smoothAbs η) (Set.univ ×ˢ W) := by
  have hu : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin d → ℝ) × (Fin (l + 1) → ℝ) => p.1 / η p.2)
      (Set.univ ×ˢ W) :=
    contDiff_fst.contDiffOn.div (hη.comp contDiff_snd).contDiffOn fun p hp => (hpos _ hp.2).ne'
  have hs : ContDiff ℝ ∞ absSwitch :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact contDiff_fst.contDiffOn.mul ((hs.comp_contDiffOn hu).sub (hs.comp_contDiffOn hu.neg))

/-- Outside the width the smoothing is the absolute value; inside it lies between zero and the
width. -/
theorem smoothAbs_spec {η : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ} {y : ℝ}
    {q : (Fin d → ℝ) × (Fin (l + 1) → ℝ)} (hη : 0 < η q) :
    (η q ≤ |y| → smoothAbs η (y, q) = |y|) ∧
      (|y| ≤ η q → 0 ≤ smoothAbs η (y, q) ∧ smoothAbs η (y, q) ≤ η q) := by
  have h1 : ∀ u : ℝ, 1 ≤ u → absSwitch u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have h0 : ∀ u : ℝ, u ≤ 1 / 2 → absSwitch u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hI : ∀ u, absSwitch u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have key : 0 ≤ smoothAbs η (y, q) ∧ smoothAbs η (y, q) ≤ |y| := by
    show 0 ≤ y * (absSwitch (y / η q) - absSwitch (-(y / η q))) ∧ _
    rcases le_total 0 y with hy | hy
    · have hz : absSwitch (-(y / η q)) = 0 := h0 _ (by linarith [div_nonneg hy hη.le])
      rw [smoothAbs, hz, abs_of_nonneg hy, sub_zero]
      exact ⟨mul_nonneg hy (hI _).1, mul_le_of_le_one_right hy (hI _).2⟩
    · have hz : absSwitch (y / η q) = 0 :=
        h0 _ (by linarith [div_nonpos_of_nonpos_of_nonneg hy hη.le])
      rw [smoothAbs, hz, abs_of_nonpos hy, zero_sub]
      exact ⟨mul_nonneg_of_nonpos_of_nonpos hy (neg_nonpos.2 (hI _).1),
        by nlinarith [(hI (-(y / η q))).2]⟩
  refine ⟨fun h => ?_, fun h => ⟨key.1, key.2.trans h⟩⟩
  rw [smoothAbs]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy] at h ⊢
    have hle : 1 ≤ y / η q := (one_le_div hη).2 h
    rw [h1 _ hle, h0 _ (by linarith), sub_zero, mul_one]
  · rw [abs_of_nonpos hy] at h ⊢
    have hle : 1 ≤ -(y / η q) := by
      rw [← neg_div]
      exact (one_le_div hη).2 h
    rw [h1 _ hle, h0 _ (by linarith), zero_sub, mul_neg, mul_one]

/-- Outside the width, on the positive side, the derivative of the smoothing is the first
coordinate. -/
theorem fderiv_smoothAbs_pos {η : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ} (hη : Continuous η)
    {p : ℝ × (Fin d → ℝ) × (Fin (l + 1) → ℝ)} (hpos : 0 < η p.2) (h : η p.2 < |p.1|) :
    fderiv ℝ (smoothAbs η) p = (SignType.sign p.1 : ℝ) •
      ContinuousLinearMap.fst ℝ ℝ ((Fin d → ℝ) × (Fin (l + 1) → ℝ)) := by
  have hev : ∀ᶠ p' in nhds p, 0 < η p'.2 ∧ η p'.2 < |p'.1| :=
    ((hη.comp continuous_snd).continuousAt.eventually (lt_mem_nhds hpos)).and
      ((hη.comp continuous_snd).continuousAt.eventually_lt
        (continuous_abs.comp continuous_fst).continuousAt h)
  rcases lt_trichotomy p.1 0 with hy | hy | hy
  · rw [Filter.EventuallyEq.fderiv_eq (f := fun p' => -p'.1) ((hev.and
      (continuous_fst.continuousAt.eventually (gt_mem_nhds hy))).mono fun p' hp' => by
        show smoothAbs η (p'.1, p'.2) = -p'.1
        rw [(smoothAbs_spec hp'.1.1).1 hp'.1.2.le, abs_of_neg hp'.2]),
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).fun_neg).fderiv, sign_neg hy]
    ext v <;> simp
  · rw [hy, abs_zero] at h
    exact absurd h (not_lt.2 hpos.le)
  · rw [Filter.EventuallyEq.fderiv_eq (f := fun p' => p'.1) ((hev.and
      (continuous_fst.continuousAt.eventually (lt_mem_nhds hy))).mono fun p' hp' => by
        show smoothAbs η (p'.1, p'.2) = p'.1
        rw [(smoothAbs_spec hp'.1.1).1 hp'.1.2.le, abs_of_pos hp'.2]),
      hasFDerivAt_fst.fderiv, sign_pos hy]
    simp

/-- **The symmetric double** of a half-framed family with an exact collar: a symmetric family
whose points are those with absolute point in the family and which is framed on its half as the
family is. -/
theorem exists_double (hlin : IsLinearHalf F) (hF : Continuous F)
    (hc : IsCollared σ.I (halfGraph F)) :
    ∃ (δ : PBordSimplex (r + 1) (n + 1) d k l)
      (F' : halfBundle δ.M → EuclideanSpace ℝ (Fin (n + 1))),
      δ.I = σ.I ∧ δ.M = absPoint ⁻¹' σ.M ∧ (∀ x ∈ δ.M, reflPoint x ∈ δ.M) ∧
        Continuous F' ∧ IsLinearHalf F' ∧ halfGraph F' = halfGraph F := by
  obtain ⟨ε, hεc, hεpos, hε⟩ := hc
  obtain ⟨δ₀, hδ, hδ0, hδle⟩ :=
    CobordismSingularities.Reduction.exists_smooth_width σ.I hεc hεpos
  let W := CobordismSingularities.Reduction.boxNhd σ.I
  let η : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ := fun q => δ₀ q / 2
  have hW : ∀ q ∈ boxFamily σ.I, (q.1, q.2.1) ∈ W := fun q hq =>
    (CobordismSingularities.Reduction.mem_boxNhd_coe q).2 hq
  have hη0 : ∀ q ∈ W, 0 < η q := fun q hq => half_pos (hδ0 q hq).1
  have hηε : ∀ q ∈ boxFamily σ.I, η (q.1, q.2.1) < ε q := fun q hq =>
    (half_lt_self (hδ0 _ (hW q hq)).1).trans_le (hδle q hq)
  have hX : ContDiffOn ℝ ∞ (smoothAbs η) (Set.univ ×ˢ W) :=
    contDiffOn_smoothAbs (hδ.div_const 2) hη0
  have hfp : ∀ x : Total (r + 1) d l, foldPoint (smoothAbs η) x =
      (Function.update x.1 0 (smoothAbs η (x.1 0, x.2.1, x.2.2.1)), x.2) :=
    fun x => CobordismProgram.Fold.foldPoint_eq _ x
  have hfp0 : ∀ x : Total (r + 1) d l,
      (foldPoint (smoothAbs η) x).1 0 = smoothAbs η (x.1 0, x.2.1, x.2.2.1) := fun x => by
    rw [hfp]; simp
  have hin : ∀ x : Total (r + 1) d l, x.2 ∈ boxFamily σ.I → |x.1 0| ≤ η (x.2.1, x.2.2.1) →
      0 ≤ (foldPoint (smoothAbs η) x).1 0 ∧ (foldPoint (smoothAbs η) x).1 0 < ε x.2 :=
    fun x hb hy => by
      rw [hfp0]
      obtain ⟨h1, h2⟩ := (smoothAbs_spec (hη0 _ (hW _ hb))).2 hy
      exact ⟨h1, h2.trans_lt (hηε _ hb)⟩
  have hout : ∀ x : Total (r + 1) d l, x.2 ∈ boxFamily σ.I → η (x.2.1, x.2.2.1) ≤ |x.1 0| →
      foldPoint (smoothAbs η) x = absPoint x := fun x hb hy => by
    rw [hfp, (smoothAbs_spec (hη0 _ (hW _ hb))).1 hy]
    rfl
  have hflat : ∀ x : Total (r + 1) d l,
      ((Function.update (foldPoint (smoothAbs η) x).1 0 0,
        (foldPoint (smoothAbs η) x).2) : Total (r + 1) d l) = (Function.update x.1 0 0, x.2) :=
    fun x => by simp [hfp, Function.update_idem]
  have hM : foldPoint (smoothAbs η) ⁻¹' σ.M = absPoint ⁻¹' σ.M := by
    ext x
    by_cases hb : x.2 ∈ boxFamily σ.I
    · rcases le_total |x.1 0| (η (x.2.1, x.2.2.1)) with hy | hy
      · obtain ⟨h1, h2⟩ := hin x hb hy
        show foldPoint (smoothAbs η) x ∈ σ.M ↔ absPoint x ∈ σ.M
        rw [mem_iff_flat hε hlin (show (foldPoint (smoothAbs η) x).2 ∈ _ from hb) h1 h2, hflat,
          mem_iff_flat hε hlin (show (absPoint x).2 ∈ _ from hb)
            (absPoint_fst_zero x ▸ abs_nonneg _)
            (absPoint_fst_zero x ▸ hy.trans_lt (hηε _ hb))]
        simp [absPoint, Function.update_idem]
      · show foldPoint (smoothAbs η) x ∈ σ.M ↔ absPoint x ∈ σ.M
        rw [hout x hb hy]
    · exact iff_of_false (fun h => hb (σ.subset_box (foldPoint (smoothAbs η) x) h))
        fun h => hb (σ.subset_box (absPoint x) h)
  have hbd : Bornology.IsBounded (Prod.fst '' (foldPoint (smoothAbs η) ⁻¹' σ.M)) := by
    rw [hM]
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
    refine isBounded_iff_forall_norm_le.2 ⟨R, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine le_trans ?_ (hR _ ⟨_, hx, rfl⟩)
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => le_trans ?_ (norm_le_pi_norm _ i)
    rcases eq_or_ne i 0 with rfl | hi
    · simp [absPoint]
    · simp [absPoint, hi]
  have hsmall : ∀ x ∈ foldPoint (smoothAbs η) ⁻¹' σ.M, |x.1 0| ≤ η (x.2.1, x.2.2.1) →
      vecUnit r d ∈ verticalSpace σ.M (foldPoint (smoothAbs η) x) := fun x hx hy => by
    obtain ⟨h1, h2⟩ := hin x (σ.subset_box (foldPoint (smoothAbs η) x) hx) hy
    exact (frame_band hε hlin ⟨(_, 0), ⟨hx, Submodule.zero_mem _⟩, h1⟩ h2).2.1
  have hlarge : ∀ x ∈ foldPoint (smoothAbs η) ⁻¹' σ.M, η (x.2.1, x.2.2.1) < |x.1 0| →
      fderiv ℝ (smoothAbs η) (x.1 0, x.2.1, x.2.2.1) = (SignType.sign (x.1 0) : ℝ) •
        ContinuousLinearMap.fst ℝ ℝ ((Fin d → ℝ) × (Fin (l + 1) → ℝ)) := fun x hx hy =>
    fderiv_smoothAbs_pos (hδ.continuous.div_const 2)
      (p := (x.1 0, x.2.1, x.2.2.1)) (hη0 _ (hW _ (σ.subset_box (foldPoint (smoothAbs η) x) hx))) hy
  have hcrossed : ∀ x ∈ foldPoint (smoothAbs η) ⁻¹' σ.M, multiplier (smoothAbs η) x ≠ 0 ∨
      vecUnit r d ∈ verticalSpace σ.M (foldPoint (smoothAbs η) x) := fun x hx => by
    rcases le_or_gt |x.1 0| (η (x.2.1, x.2.2.1)) with hy | hy
    · exact Or.inr (hsmall x hx hy)
    · refine Or.inl ?_
      rw [show multiplier (smoothAbs η) x = fderiv ℝ (smoothAbs η) (x.1 0, x.2.1, x.2.2.1)
        (1, 0, 0) from rfl, hlarge x hx hy]
      have hne : x.1 0 ≠ 0 := fun h => by
        rw [h, abs_zero] at hy
        exact not_le.2 hy (hη0 _ (hW _ (σ.subset_box (foldPoint (smoothAbs η) x) hx))).le
      rcases lt_or_gt_of_ne hne with h | h <;> simp [sign_neg, sign_pos, h]
  let δ := CobordismProgram.Fold.preimage σ
    (CobordismSingularities.Reduction.isOpen_boxNhd σ.I) hX hW hbd
    (fun x hx => (hcrossed x hx).imp_right fun h => ⟨_, h, by simp [vecUnit]⟩)
    (fun i j x hx _ _ => (hcrossed x hx).imp_right fun h =>
      ⟨_, h, fun _ _ => rfl, by simp [vecUnit]⟩)
  have hmem : ∀ x ∈ δ.M, 0 ≤ x.1 0 → x ∈ σ.M := fun x hx h0 => by
    have h : x ∈ absPoint ⁻¹' σ.M := hM ▸ hx
    exact absPoint_of_nonneg h0 ▸ (h : absPoint x ∈ σ.M)
  have hspace : ∀ x ∈ δ.M, 0 ≤ x.1 0 → verticalSpace δ.M x = verticalSpace σ.M x := by
    intro x hx h0
    ext u
    rw [show δ.M = foldPoint (smoothAbs η) ⁻¹' σ.M from rfl,
      CobordismProgram.Fold.mem_verticalSpace_foldPoint_preimage σ
        (CobordismSingularities.Reduction.isOpen_boxNhd σ.I) hX hW hx
        ((hcrossed x hx).imp_right fun h => ⟨_, h, by simp [vecUnit]⟩) u]
    have hdiff : ∃ c : ℝ, vertMap (smoothAbs η) x u = u + c • vecUnit r d :=
      ⟨slope (smoothAbs η) x u.2 + (multiplier (smoothAbs η) x - 1) * vecCoord r d u, by
        simp only [vertMap, LinearMap.comp_apply, CobordismProgram.Fold.shear_apply,
          LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
          smul_eq_mul]
        simp [vecUnit]
        ring_nf
        simp [add_smul, add_assoc]⟩
    have hb := σ.subset_box (foldPoint (smoothAbs η) x) hx
    rcases le_or_gt |x.1 0| (η (x.2.1, x.2.2.1)) with hy | hy
    · obtain ⟨c, hc'⟩ := hdiff
      obtain ⟨h1, h2⟩ := hin x hb hy
      have hlt : x.1 0 < ε x.2 := ((le_abs_self _).trans hy).trans_lt (hηε _ hb)
      rw [hc', Submodule.add_mem_iff_left _ (Submodule.smul_mem _ c (hsmall x hx hy))]
      exact ⟨fun h => verticalSpace_band hε hlin hx h1 h2 h0 hlt (hflat x) h,
        fun h => verticalSpace_band hε hlin (hmem x hx h0) h0 hlt h1 h2 (hflat x).symm h⟩
    · rw [hout x hb hy.le, absPoint_of_nonneg h0]
      have hfd := hlarge x hx hy
      rw [sign_pos (show 0 < x.1 0 by
        rw [abs_of_nonneg h0] at hy
        exact lt_trans (hη0 _ (hW _ hb)) hy)] at hfd
      have hv : vertMap (smoothAbs η) x u = u := by
        have hm : multiplier (smoothAbs η) x = 1 := by
          show fderiv ℝ (smoothAbs η) (x.1 0, x.2.1, x.2.2.1) (1, 0, 0) = 1
          rw [hfd]
          simp
        have hs : slope (smoothAbs η) x u.2 = 0 := by
          show fderiv ℝ (smoothAbs η) (x.1 0, x.2.1, x.2.2.1) (0, u.2, 0) = 0
          rw [hfd]
          simp
        simp [vertMap, CobordismProgram.Fold.shear_apply, hm, hs]
      rw [hv]
  let φ : halfBundle δ.M → halfBundle σ.M := fun q =>
    ⟨q.1, ⟨hmem _ q.2.1.1 q.2.2, hspace _ q.2.1.1 q.2.2 ▸ q.2.1.2⟩, q.2.2⟩
  refine ⟨δ, F ∘ φ, rfl, hM, fun x hx => ?_,
    hF.comp (Continuous.subtype_mk continuous_subtype_val _), fun x hx h0 => ?_, ?_⟩
  · have h : x ∈ absPoint ⁻¹' σ.M := hM ▸ hx
    show reflPoint x ∈ foldPoint (smoothAbs η) ⁻¹' σ.M
    rw [hM]
    show absPoint (reflPoint x) ∈ σ.M
    rwa [show absPoint (reflPoint x) = absPoint x by
      simp [absPoint, reflPoint, Function.update_idem]]
  · obtain ⟨e, he⟩ := hlin x (hmem x hx h0) h0
    exact ⟨(LinearEquiv.ofEq _ _ (hspace x hx h0)).trans e, fun q hq => he (φ q) hq⟩
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨q, rfl⟩
      exact ⟨φ q, rfl⟩
    · rintro _ ⟨q, rfl⟩
      have hxδ : q.1.1 ∈ δ.M := by
        show q.1.1 ∈ foldPoint (smoothAbs η) ⁻¹' σ.M
        rw [hM]
        show absPoint q.1.1 ∈ σ.M
        rw [absPoint_of_nonneg q.2.2]
        exact q.2.1.1
      exact ⟨⟨q.1, ⟨hxδ, (hspace _ hxδ q.2.2).symm ▸ q.2.1.2⟩, q.2.2⟩, rfl⟩

/-- The framing of the half of a framed family. -/
def halfFraming (τ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) d k l)
    (q : halfBundle τ.M) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (τ.total ⟨q.1, q.2.1⟩).2

/-- The half of a framed family is a continuously half-framed family with the part of the graph
over the half-space as its graph. -/
theorem halfGraph_halfFraming (τ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) d k l) :
    Continuous (halfFraming τ) ∧ IsLinearHalf (halfFraming τ) ∧
      halfGraph (halfFraming τ) = τ.graphInf ∩ GraphInf.halfSpace
        (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d l := by
  refine ⟨(continuous_snd.comp ((Bundle.Trivial.isInducing_toProd PUnit
    (EuclideanSpace ℝ (Fin (n + 1)))).continuous)).comp
      (τ.continuous_total.comp (Continuous.subtype_mk continuous_subtype_val _)),
    fun x hx h0 => ⟨τ.triv ⟨x, hx⟩, fun q hq => ?_⟩, ?_⟩
  · obtain ⟨⟨x', u⟩, hq'⟩ := q
    obtain rfl : x' = x := hq
    rfl
  · have hz : ∀ q : verticalBundle τ.M, q.1.1.toInf.1 0 = q.1.1.1 0 := fun q => by
      simp [Total.toInf, extendZero]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨q, rfl⟩
      exact ⟨⟨⟨q.1, q.2.1⟩, rfl⟩, q.2.2.trans (hz ⟨q.1, q.2.1⟩).ge⟩
    · rintro _ ⟨⟨q, rfl⟩, h0⟩
      exact ⟨⟨q.1, q.2, (hz q).le.trans' h0⟩, rfl⟩

end

end CobordismSingularities.Test
