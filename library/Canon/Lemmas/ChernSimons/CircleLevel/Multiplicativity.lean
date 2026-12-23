/-
The square of an exact two-form on the simplex of dimension four.
-/
import Canon.Lemmas.ChernSimons.CircleLevel.ConeGauge
import Canon.Lemmas.ChernSimons.CircleLevel.SimplexDivergence

/-!
# The square of a flux as a cup product

For a one-form `a` on `ℝ⁴` the integral of `da ∧ da` over the simplex is the flux of `da` through
the front triangle times the flux through the back triangle, corrected by the coboundaries of two
cochains of tetrahedra that depend only on the radial gauge of `a` on them.

## Main definitions

* `CircleLevel.triangleFlux`, `CircleLevel.squareIntegral`, `CircleLevel.coneTerm`,
  `CircleLevel.backTerm`.

## Main results

* `CircleLevel.triangleFlux_pullForm`: Stokes' formula on the triangle.
* `CircleLevel.squareIntegral_eq`: the formula on the simplex of dimension four.
-/

open MeasureTheory Set Manifold
open scoped ContDiff Topology

noncomputable section

namespace CircleLevel

variable {m k n : ℕ}

/-- A coordinate unit vector. -/
abbrev unitVec (l : Fin k) : Fin k → ℝ := Pi.single l 1

/-- The flux of `da` through the simplex of dimension two. -/
def triangleFlux (a : OneForm 2) : ℝ :=
  ∫ x in affineSimplex 2, curl a x (unitVec 0) (unitVec 1)

/-- The product `p ∧ dp` on three vectors. -/
def selfWedge (p : OneForm k) (x u v w : Fin k → ℝ) : ℝ :=
  p x u * curl p x v w - p x v * curl p x u w + p x w * curl p x u v

/-- The integral of `da ∧ da` over the simplex of dimension four. -/
def squareIntegral (a : OneForm 4) : ℝ :=
  ∫ x in affineSimplex 4,
    2 * (curl a x (unitVec 0) (unitVec 1) * curl a x (unitVec 2) (unitVec 3) -
      curl a x (unitVec 0) (unitVec 2) * curl a x (unitVec 1) (unitVec 3) +
        curl a x (unitVec 0) (unitVec 3) * curl a x (unitVec 1) (unitVec 2))

/-- The integral of `p ∧ dp` over the tetrahedron for the radial gauge `p` about its first
vertex. -/
def coneTerm (a : OneForm 3) : ℝ :=
  ∫ x in affineSimplex 3, selfWedge (radial a 0) x (unitVec 0) (unitVec 1) (unitVec 2)

/-- The integral over the back triangle of the circulation over the first edge times the flux. -/
def backTerm (a : OneForm 3) : ℝ :=
  ∫ x in affineSimplex 2,
    circ a (vertexPoint 0) (vertexPoint 1) (affMap (0 : Fin 4).succAbove x) *
      curl (pullForm (0 : Fin 4).succAbove a) x (unitVec 0) (unitVec 1)

/-- The linear part of a composite of maps of vertices. -/
theorem affLin_affLin (g : Fin (k + 1) → Fin (n + 1)) (f : Fin (m + 1) → Fin (k + 1))
    (v : Fin m → ℝ) : affLin g (affLin f v) = affLin (g ∘ f) v := by
  have h1 := affMap_affMap g f v
  have h2 := affMap_affMap g f 0
  rw [affMap_eq g (affMap f v), affMap_eq f v, map_add, affMap_eq (g ∘ f) v, ← h2,
    affMap_eq g (affMap f 0), ← add_assoc] at h1
  exact add_left_cancel h1

/-- Pull-backs along maps of vertices compose. -/
theorem pullForm_pullForm (g : Fin (k + 1) → Fin (n + 1)) (f : Fin (m + 1) → Fin (k + 1))
    (a : OneForm n) : pullForm f (pullForm g a) = pullForm (g ∘ f) a := by
  funext x
  refine ContinuousLinearMap.ext fun v => ?_
  show a (affMap g (affMap f x)) (affLin g (affLin f v)) = _
  rw [affMap_affMap, affLin_affLin]
  rfl

/-- The slanted face on a unit vector. -/
theorem affLin_succAbove_zero (l : Fin m) :
    affLin (0 : Fin (m + 2)).succAbove (unitVec l) = unitVec l.succ - unitVec 0 := by
  rw [affLin_single, Fin.succAbove_zero, vertexPoint_succ, vertexPoint_succ]

/-- A coordinate face on a unit vector. -/
theorem affLin_succAbove_succ (j : Fin (m + 1)) (l : Fin m) :
    affLin j.succ.succAbove (unitVec l) = unitVec (j.succAbove l) := by
  rw [affLin_single, Fin.succ_succAbove_succ, vertexPoint_succ, Fin.succ_succAbove_zero,
    vertexPoint_zero, sub_zero]

/-- A continuous function is integrable over the simplex. -/
theorem integrableOn_simplex {F : (Fin k → ℝ) → ℝ} (hF : Continuous F) :
    IntegrableOn F (affineSimplex k) :=
  hF.continuousOn.integrableOn_compact (AffineSimplex.isCompact k)

/-- A segment between two vertices as an integral over the simplex of dimension one. -/
theorem segInt_vertexPoint (a : OneForm k) (f : Fin 2 → Fin (k + 1)) :
    segInt a (vertexPoint (f 0)) (vertexPoint (f 1)) =
      ∫ x in affineSimplex 1, a (affMap f x) (affLin f (unitVec 0)) := by
  have h1 : vertexPoint (1 : Fin 2) = fun _ => 1 := by
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, vertexPoint_succ]
    funext l
    rw [Subsingleton.elim l 0, Pi.single_eq_same]
  rw [← affMap_vertexPoint f 0, ← affMap_vertexPoint f 1, ← segInt_pullForm, vertexPoint_zero, h1,
    show affineSimplex 1 = {x : Fin 1 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} from rfl,
    AffineSimplex.setIntegral_fin_one]
  refine intervalIntegral.integral_congr fun t _ => ?_
  show a _ (affLin f _) = a _ (affLin f _)
  have e0 : ((fun _ => (1 : ℝ)) - 0 : Fin 1 → ℝ) = unitVec 0 := by
    funext l
    rw [Subsingleton.elim l 0]
    simp
  have et : (0 : Fin 1 → ℝ) + t • ((fun _ => (1 : ℝ)) - 0) = fun _ => t := by
    funext l
    simp
  rw [et, e0]

variable {a : OneForm k} (ha : ContDiff ℝ ∞ a)

include ha in
/-- The derivative of the exterior derivative on fixed vectors. -/
theorem fderiv_curl (x u v w : Fin k → ℝ) :
    fderiv ℝ (fun y => curl a y v w) x u =
      fderiv ℝ (fderiv ℝ a) x u v w - fderiv ℝ (fderiv ℝ a) x u w v := by
  have hd := (ha.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.2 le_top)).differentiable
    one_ne_zero x
  have h : ∀ p q : Fin k → ℝ, fderiv ℝ (fun y => fderiv ℝ a y p q) x u =
      fderiv ℝ (fderiv ℝ a) x u p q := fun p q => by
    rw [fderiv_clm_apply (hd.clm_apply (differentiableAt_const p)) (differentiableAt_const q)]
    simp [fderiv_clm_apply hd (differentiableAt_const p)]
  have hc : ∀ p q : Fin k → ℝ, DifferentiableAt ℝ (fun y => fderiv ℝ a y p q) x := fun p q =>
    (hd.clm_apply (differentiableAt_const p)).clm_apply (differentiableAt_const q)
  simp only [curl]
  rw [fderiv_fun_sub (hc v w) (hc w v), sub_apply, h, h]

include ha in
/-- Second derivatives of a form commute. -/
theorem fderiv_fderiv_symm (x u v : Fin k → ℝ) :
    fderiv ℝ (fderiv ℝ a) x u v = fderiv ℝ (fderiv ℝ a) x v u :=
  ha.contDiffAt.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) u v

include ha in
/-- The flux through the triangle is the circulation around it. -/
theorem triangleFlux_pullForm (f : Fin 3 → Fin (k + 1)) :
    triangleFlux (pullForm f a) =
      circ a (vertexPoint (f 0)) (vertexPoint (f 1)) (vertexPoint (f 2)) := by
  have hb := contDiff_pullForm ha f
  rw [← affMap_vertexPoint f 0, ← affMap_vertexPoint f 1, ← affMap_vertexPoint f 2,
    ← circ_pullForm]
  generalize pullForm f a = b at hb
  have hap : ∀ l : Fin 2, ContDiff ℝ ∞ fun x => b x (unitVec l) := fun l =>
    hb.clm_apply contDiff_const
  have hd : ∀ (x : Fin 2 → ℝ) (i l : Fin 2),
      fderiv ℝ b x (unitVec i) (unitVec l) = fderiv ℝ (fun y => b y (unitVec l)) x (unitVec i) :=
    fun x i l => by
      rw [fderiv_clm_apply ((hb.differentiable (by simp)) x) (differentiableAt_const _)]
      simp
  have hone : ∀ l, ContDiff ℝ 1 fun x => b x (unitVec l) := fun l =>
    (hap l).of_le (by exact WithTop.coe_le_coe.2 le_top)
  have hcont : ∀ i l : Fin 2, Continuous fun x => fderiv ℝ (fun y =>
      b y (unitVec l)) x (unitVec i) :=
    fun i l => ((hone l).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint : ∀ (g : Fin 2 → Fin 3) (l : Fin 2),
      IntegrableOn (fun x => b (affMap g x) (unitVec l)) (affineSimplex 1) := fun g l =>
    integrableOn_simplex ((hap l).continuous.comp (contDiff_affMap g).continuous)
  simp only [triangleFlux, curl, hd]
  rw [integral_sub (integrableOn_simplex (hcont _ _)) (integrableOn_simplex (hcont _ _)),
    setIntegral_fderiv 0 (hone 1), setIntegral_fderiv 1 (hone 0), circ,
    show vertexPoint (1 : Fin 3) = vertexPoint ((0 : Fin 3).succAbove 0) from rfl,
    show vertexPoint (2 : Fin 3) = vertexPoint ((0 : Fin 3).succAbove 1) from rfl,
    segInt_vertexPoint]
  conv_rhs =>
    rw [show vertexPoint ((0 : Fin 3).succAbove 0) = vertexPoint ((2 : Fin 3).succAbove 1) from rfl,
      show vertexPoint ((0 : Fin 3).succAbove 1) = vertexPoint ((1 : Fin 3).succAbove 1) from rfl,
      show vertexPoint (0 : Fin 3) = vertexPoint ((2 : Fin 3).succAbove 0) from rfl,
      segInt_vertexPoint,
      show vertexPoint ((2 : Fin 3).succAbove 0) = vertexPoint ((1 : Fin 3).succAbove 0) from rfl,
      segInt_vertexPoint]
  rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, show (2 : Fin 3) = (1 : Fin 2).succ from rfl]
  simp only [affLin_succAbove_zero, affLin_succAbove_succ, map_sub]
  rw [integral_sub (hint _ _) (hint _ _), show (0 : Fin 2).succAbove 0 = 1 from rfl,
    show (1 : Fin 2).succAbove 0 = 0 from rfl, show (0 : Fin 1).succ = (1 : Fin 2) from rfl]
  ring

/-- **Stokes' formula** for `h da` on the simplex of dimension three. -/
theorem setIntegral_differential_mul_curl {a : OneForm 3} (ha : ContDiff ℝ ∞ a)
    {h : (Fin 3 → ℝ) → ℝ} (hh : ContDiff ℝ ∞ h) :
    ∫ x in affineSimplex 3,
        (fderiv ℝ h x (unitVec 0) * curl a x (unitVec 1) (unitVec 2) -
          fderiv ℝ h x (unitVec 1) * curl a x (unitVec 0) (unitVec 2) +
            fderiv ℝ h x (unitVec 2) * curl a x (unitVec 0) (unitVec 1)) =
      ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * ∫ x in affineSimplex 2,
        h (affMap i.succAbove x) * curl (pullForm i.succAbove a) x (unitVec 0) (unitVec 1) := by
  set g : Fin 3 → (Fin 3 → ℝ) → ℝ := fun j y =>
    h y * curl a y (unitVec (j.succAbove 0)) (unitVec (j.succAbove 1))
  have hg : ∀ j, ContDiff ℝ 1 (g j) := fun j =>
    (hh.mul (contDiff_curl ha _ _)).of_le (by exact WithTop.coe_le_coe.2 le_top)
  have hgc : ∀ j, Continuous fun y => fderiv ℝ (g j) y (unitVec j) := fun j =>
    ((hg j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hd : ∀ x, fderiv ℝ h x (unitVec 0) * curl a x (unitVec 1) (unitVec 2) -
      fderiv ℝ h x (unitVec 1) * curl a x (unitVec 0) (unitVec 2) +
        fderiv ℝ h x (unitVec 2) * curl a x (unitVec 0) (unitVec 1) =
      fderiv ℝ (g 0) x (unitVec 0) - fderiv ℝ (g 1) x (unitVec 1) +
        fderiv ℝ (g 2) x (unitVec 2) := by
    intro x
    have hp : ∀ v w u : Fin 3 → ℝ, fderiv ℝ (fun y => h y * curl a y v w) x u =
        h x * fderiv ℝ (fun y => curl a y v w) x u + curl a x v w * fderiv ℝ h x u := by
      intro v w u
      rw [fderiv_fun_mul (hh.differentiable (by simp) x)
        ((contDiff_curl ha v w).differentiable (by simp) x)]
      simp
    simp only [g, hp, fderiv_curl ha, show (0 : Fin 3).succAbove 0 = 1 from rfl,
      show (0 : Fin 3).succAbove 1 = 2 from rfl, show (1 : Fin 3).succAbove 0 = 0 from rfl,
      show (1 : Fin 3).succAbove 1 = 2 from rfl, show (2 : Fin 3).succAbove 0 = 0 from rfl,
      show (2 : Fin 3).succAbove 1 = 1 from rfl]
    rw [fderiv_fderiv_symm ha x (unitVec 1) (unitVec 0), fderiv_fderiv_symm ha x (unitVec 2)
      (unitVec 0), fderiv_fderiv_symm ha x (unitVec 2) (unitVec 1)]
    ring
  have hint : ∀ (f : Fin 3 → Fin 4) (j : Fin 3),
      IntegrableOn (fun x => g j (affMap f x)) (affineSimplex 2) := fun f j =>
    integrableOn_simplex ((hg j).continuous.comp (contDiff_affMap f).continuous)
  have i01 : IntegrableOn (fun x => fderiv ℝ (g 0) x (unitVec 0) - fderiv ℝ (g 1) x (unitVec 1))
      (affineSimplex 3) := (integrableOn_simplex (hgc 0)).sub (integrableOn_simplex (hgc 1))
  simp only [hd]
  rw [integral_add i01 (integrableOn_simplex (hgc 2)),
    integral_sub (integrableOn_simplex (hgc 0)) (integrableOn_simplex (hgc 1)),
    setIntegral_fderiv 0 (hg 0), setIntegral_fderiv 1 (hg 1), setIntegral_fderiv 2 (hg 2),
    Fin.sum_univ_succ (n := 3)]
  have h0 : ∀ x : Fin 2 → ℝ, h (affMap (0 : Fin 4).succAbove x) *
      curl (pullForm (0 : Fin 4).succAbove a) x (unitVec 0) (unitVec 1) =
        g 0 (affMap (0 : Fin 4).succAbove x) - g 1 (affMap (0 : Fin 4).succAbove x) +
          g 2 (affMap (0 : Fin 4).succAbove x) := fun x => by
    rw [curl_pullForm ha, affLin_succAbove_zero, affLin_succAbove_zero]
    simp only [g, curl, map_sub, sub_apply, show (0 : Fin 3).succAbove 0 = 1 from rfl,
      show (0 : Fin 3).succAbove 1 = 2 from rfl, show (1 : Fin 3).succAbove 0 = 0 from rfl,
      show (1 : Fin 3).succAbove 1 = 2 from rfl, show (2 : Fin 3).succAbove 0 = 0 from rfl,
      show (2 : Fin 3).succAbove 1 = 1 from rfl, show (0 : Fin 2).succ = (1 : Fin 3) from rfl,
      show (1 : Fin 2).succ = (2 : Fin 3) from rfl]
    ring
  have hj : ∀ (j : Fin 3) (x : Fin 2 → ℝ), h (affMap j.succ.succAbove x) *
      curl (pullForm j.succ.succAbove a) x (unitVec 0) (unitVec 1) =
        g j (affMap j.succ.succAbove x) := fun j x => by
    rw [curl_pullForm ha, affLin_succAbove_succ, affLin_succAbove_succ]
  have j01 : IntegrableOn (fun x => g 0 (affMap (0 : Fin 4).succAbove x) -
      g 1 (affMap (0 : Fin 4).succAbove x)) (affineSimplex 2) := (hint _ 0).sub (hint _ 1)
  simp only [h0, hj, Fin.sum_univ_three]
  rw [integral_add j01 (hint _ 2), integral_sub (hint _ 0) (hint _ 1)]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, Fin.val_one, Fin.val_two]
  ring

/-- The product `p ∧ dp` is natural in maps of vertices. -/
theorem selfWedge_pullForm {p : OneForm k} (hp : ContDiff ℝ ∞ p)
    (f : Fin (m + 1) → Fin (k + 1)) (x u v w : Fin m → ℝ) :
    selfWedge (pullForm f p) x u v w =
      selfWedge p (affMap f x) (affLin f u) (affLin f v) (affLin f w) := by
  simp only [selfWedge, curl_pullForm hp, pullForm, ContinuousLinearMap.comp_apply]

/-- **Stokes' formula** for `p ∧ dp` on the simplex of dimension four. -/
theorem squareIntegral_eq_sum {p : OneForm 4} (hp : ContDiff ℝ ∞ p) :
    squareIntegral p = ∑ i : Fin 5, (-1 : ℝ) ^ (i : ℕ) * ∫ x in affineSimplex 3,
      selfWedge (pullForm i.succAbove p) x (unitVec 0) (unitVec 1) (unitVec 2) := by
  set g : Fin 4 → (Fin 4 → ℝ) → ℝ := fun j y =>
    selfWedge p y (unitVec (j.succAbove 0)) (unitVec (j.succAbove 1)) (unitVec (j.succAbove 2))
  have hg : ∀ j, ContDiff ℝ 1 (g j) := fun j =>
    (((((hp.clm_apply contDiff_const).mul (contDiff_curl hp _ _)).sub
      ((hp.clm_apply contDiff_const).mul (contDiff_curl hp _ _))).add
        ((hp.clm_apply contDiff_const).mul (contDiff_curl hp _ _))) : ContDiff ℝ ∞ (g j)).of_le
          (by exact WithTop.coe_le_coe.2 le_top)
  have hgc : ∀ j, Continuous fun y => fderiv ℝ (g j) y (unitVec j) := fun j =>
    ((hg j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ev : ((0 : Fin 4).succAbove (0 : Fin 3) = 1 ∧ (0 : Fin 4).succAbove (1 : Fin 3) = 2 ∧
      (0 : Fin 4).succAbove (2 : Fin 3) = 3) ∧ ((1 : Fin 4).succAbove (0 : Fin 3) = 0 ∧
      (1 : Fin 4).succAbove (1 : Fin 3) = 2 ∧ (1 : Fin 4).succAbove (2 : Fin 3) = 3) ∧
      ((2 : Fin 4).succAbove (0 : Fin 3) = 0 ∧ (2 : Fin 4).succAbove (1 : Fin 3) = 1 ∧
      (2 : Fin 4).succAbove (2 : Fin 3) = 3) ∧ ((3 : Fin 4).succAbove (0 : Fin 3) = 0 ∧
      (3 : Fin 4).succAbove (1 : Fin 3) = 1 ∧ (3 : Fin 4).succAbove (2 : Fin 3) = 2) := by decide
  obtain ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, ⟨c0, c1, c2⟩, d0, d1, d2⟩ := ev
  have hd : ∀ x, 2 * (curl p x (unitVec 0) (unitVec 1) * curl p x (unitVec 2) (unitVec 3) -
      curl p x (unitVec 0) (unitVec 2) * curl p x (unitVec 1) (unitVec 3) +
        curl p x (unitVec 0) (unitVec 3) * curl p x (unitVec 1) (unitVec 2)) =
      fderiv ℝ (g 0) x (unitVec 0) - fderiv ℝ (g 1) x (unitVec 1) +
        fderiv ℝ (g 2) x (unitVec 2) - fderiv ℝ (g 3) x (unitVec 3) := by
    intro x
    have dm : ∀ u v w : Fin 4 → ℝ, DifferentiableAt ℝ (fun y => p y u * curl p y v w) x :=
      fun u v w => ((hp.clm_apply contDiff_const).mul (contDiff_curl hp v w)).differentiable
        (by simp) x
    have dprod : ∀ u v w z : Fin 4 → ℝ, fderiv ℝ (fun y => p y u * curl p y v w) x z =
        p x u * fderiv ℝ (fun y => curl p y v w) x z + curl p x v w * fderiv ℝ p x z u := by
      intro u v w z
      rw [fderiv_fun_mul ((hp.clm_apply contDiff_const).differentiable (by simp) x)
        ((contDiff_curl hp v w).differentiable (by simp) x),
        fderiv_clm_apply (hp.differentiable (by simp) x) (differentiableAt_const _)]
      simp
    have dwedge : ∀ u v w z : Fin 4 → ℝ, fderiv ℝ (fun y => selfWedge p y u v w) x z =
        (p x u * fderiv ℝ (fun y => curl p y v w) x z + curl p x v w * fderiv ℝ p x z u) -
          (p x v * fderiv ℝ (fun y => curl p y u w) x z + curl p x u w * fderiv ℝ p x z v) +
            (p x w * fderiv ℝ (fun y => curl p y u v) x z + curl p x u v * fderiv ℝ p x z w) := by
      intro u v w z
      show fderiv ℝ (fun y => p y u * curl p y v w - p y v * curl p y u w +
        p y w * curl p y u v) x z = _
      have := (((dm u v w).hasFDerivAt.sub (dm v u w).hasFDerivAt).add (dm w u v).hasFDerivAt)
      rw [show fderiv ℝ (fun y => p y u * curl p y v w - p y v * curl p y u w +
        p y w * curl p y u v) x = _ from this.fderiv]
      simp only [add_apply, sub_apply, dprod]
    simp only [g, dwedge, fderiv_curl hp, a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2]
    rw [fderiv_fderiv_symm hp x (unitVec 1) (unitVec 0), fderiv_fderiv_symm hp x (unitVec 2)
      (unitVec 0), fderiv_fderiv_symm hp x (unitVec 2) (unitVec 1), fderiv_fderiv_symm hp x
        (unitVec 3) (unitVec 0), fderiv_fderiv_symm hp x (unitVec 3) (unitVec 1),
      fderiv_fderiv_symm hp x (unitVec 3) (unitVec 2)]
    simp only [curl]
    ring
  have hint : ∀ (f : Fin 4 → Fin 5) (j : Fin 4),
      IntegrableOn (fun x => g j (affMap f x)) (affineSimplex 3) := fun f j =>
    integrableOn_simplex ((hg j).continuous.comp (contDiff_affMap f).continuous)
  have i01 : IntegrableOn (fun x => fderiv ℝ (g 0) x (unitVec 0) - fderiv ℝ (g 1) x (unitVec 1))
      (affineSimplex 4) := (integrableOn_simplex (hgc 0)).sub (integrableOn_simplex (hgc 1))
  have i012 : IntegrableOn (fun x => fderiv ℝ (g 0) x (unitVec 0) - fderiv ℝ (g 1) x (unitVec 1) +
      fderiv ℝ (g 2) x (unitVec 2)) (affineSimplex 4) := i01.add (integrableOn_simplex (hgc 2))
  simp only [squareIntegral, hd]
  rw [integral_sub i012 (integrableOn_simplex (hgc 3)),
    integral_add i01 (integrableOn_simplex (hgc 2)),
    integral_sub (integrableOn_simplex (hgc 0)) (integrableOn_simplex (hgc 1)),
    setIntegral_fderiv 0 (hg 0), setIntegral_fderiv 1 (hg 1), setIntegral_fderiv 2 (hg 2),
    setIntegral_fderiv 3 (hg 3), Fin.sum_univ_succ (n := 4)]
  have h0 : ∀ x : Fin 3 → ℝ,
      selfWedge (pullForm (0 : Fin 5).succAbove p) x (unitVec 0) (unitVec 1) (unitVec 2) =
        g 0 (affMap (0 : Fin 5).succAbove x) - g 1 (affMap (0 : Fin 5).succAbove x) +
          g 2 (affMap (0 : Fin 5).succAbove x) - g 3 (affMap (0 : Fin 5).succAbove x) := fun x => by
    rw [selfWedge_pullForm hp, affLin_succAbove_zero, affLin_succAbove_zero,
      affLin_succAbove_zero]
    simp only [g, selfWedge, curl, map_sub, sub_apply, a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1,
      d2, show (0 : Fin 3).succ = (1 : Fin 4) from rfl, show (1 : Fin 3).succ =
          (2 : Fin 4) from rfl,
      show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
    ring
  have hj : ∀ (j : Fin 4) (x : Fin 3 → ℝ),
      selfWedge (pullForm j.succ.succAbove p) x (unitVec 0) (unitVec 1) (unitVec 2) =
        g j (affMap j.succ.succAbove x) := fun j x => by
    rw [selfWedge_pullForm hp, affLin_succAbove_succ, affLin_succAbove_succ, affLin_succAbove_succ]
  have j01 : IntegrableOn (fun x => g 0 (affMap (0 : Fin 5).succAbove x) -
      g 1 (affMap (0 : Fin 5).succAbove x)) (affineSimplex 3) := (hint _ 0).sub (hint _ 1)
  have j012 : IntegrableOn (fun x => g 0 (affMap (0 : Fin 5).succAbove x) -
      g 1 (affMap (0 : Fin 5).succAbove x) + g 2 (affMap (0 : Fin 5).succAbove x))
      (affineSimplex 3) := j01.add (hint _ 2)
  simp only [h0, hj, Fin.sum_univ_four]
  rw [integral_sub j012 (hint _ 3), integral_add j01 (hint _ 2),
    integral_sub (hint _ 0) (hint _ 1)]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl]
  ring

/-- **The square of the flux is the cup product** up to the coboundaries of the cone and back
terms. -/
theorem squareIntegral_eq {a : OneForm 4} (ha : ContDiff ℝ ∞ a) :
    squareIntegral a =
      ((∑ i : Fin 5, (-1 : ℝ) ^ (i : ℕ) * coneTerm (pullForm i.succAbove a)) -
          ∑ i : Fin 5, (-1 : ℝ) ^ (i : ℕ) * backTerm (pullForm i.succAbove a)) +
        triangleFlux (pullForm ![0, 1, 2] a) * triangleFlux (pullForm ![2, 3, 4] a) := by
  set p : OneForm 4 := radial a 0
  have hp : ContDiff ℝ ∞ p := contDiff_radial ha 0
  have hsq : squareIntegral a = squareIntegral p := by
    simp only [squareIntegral, p, curl_radial ha]
  -- the faces through the first vertex
  have hsucc : ∀ j : Fin 4, (∫ x in affineSimplex 3,
      selfWedge (pullForm j.succ.succAbove p) x (unitVec 0) (unitVec 1) (unitVec 2)) =
        coneTerm (pullForm j.succ.succAbove a) := fun j => by
    rw [coneTerm, radial_pullForm ha, ← vertexPoint_zero, affMap_vertexPoint,
      Fin.succ_succAbove_zero, vertexPoint_zero]
  -- the face opposite the first vertex
  set f₀ : Fin 4 → Fin 5 := (0 : Fin 5).succAbove
  set h : (Fin 3 → ℝ) → ℝ := fun x => circ a (vertexPoint 0) (vertexPoint 1) (affMap f₀ x)
  have hh : ContDiff ℝ ∞ h := (contDiff_circ ha _ _).comp (contDiff_affMap f₀)
  have hb : ContDiff ℝ ∞ (pullForm f₀ a) := contDiff_pullForm ha f₀
  have hq : ∀ x, pullForm f₀ p x = radial (pullForm f₀ a) 0 x + fderiv ℝ h x := by
    intro x
    have hd : fderiv ℝ h x =
        (fderiv ℝ (circ a (vertexPoint 0) (vertexPoint 1)) (affMap f₀ x)).comp (affLin f₀) :=
      (((contDiff_circ ha _ _).differentiable (by simp) _).hasFDerivAt.comp x
        (hasFDerivAt_affMap f₀ x)).fderiv
    rw [radial_pullForm ha, ← vertexPoint_zero (m := 3), affMap_vertexPoint, hd, pullForm,
      pullForm, ← ContinuousLinearMap.add_comp,
      show f₀ 0 = 1 from rfl, ← radial_eq_add ha]
    rw [vertexPoint_zero]
  have hzero : ∀ x, selfWedge (pullForm f₀ p) x (unitVec 0) (unitVec 1) (unitVec 2) =
      selfWedge (radial (pullForm f₀ a) 0) x (unitVec 0) (unitVec 1) (unitVec 2) +
        (fderiv ℝ h x (unitVec 0) * curl (pullForm f₀ a) x (unitVec 1) (unitVec 2) -
          fderiv ℝ h x (unitVec 1) * curl (pullForm f₀ a) x (unitVec 0) (unitVec 2) +
            fderiv ℝ h x (unitVec 2) * curl (pullForm f₀ a) x (unitVec 0) (unitVec 1)) := by
    intro x
    have hc : ∀ v w, curl (pullForm f₀ p) x v w = curl (pullForm f₀ a) x v w := fun v w => by
      rw [curl_pullForm hp, curl_pullForm ha, curl_radial ha]
    simp only [selfWedge, hc, curl_radial hb, hq, add_apply]
    ring
  have hi1 : IntegrableOn (fun x => selfWedge (radial (pullForm f₀ a) 0) x (unitVec 0) (unitVec 1)
      (unitVec 2)) (affineSimplex 3) := by
    have hr := contDiff_radial hb 0
    exact integrableOn_simplex ((((hr.clm_apply contDiff_const).mul (contDiff_curl hr _ _)).sub
      ((hr.clm_apply contDiff_const).mul (contDiff_curl hr _ _))).add
        ((hr.clm_apply contDiff_const).mul (contDiff_curl hr _ _))).continuous
  have hi2 : IntegrableOn (fun x =>
      fderiv ℝ h x (unitVec 0) * curl (pullForm f₀ a) x (unitVec 1) (unitVec 2) -
        fderiv ℝ h x (unitVec 1) * curl (pullForm f₀ a) x (unitVec 0) (unitVec 2) +
          fderiv ℝ h x (unitVec 2) * curl (pullForm f₀ a) x (unitVec 0) (unitVec 1))
      (affineSimplex 3) := by
    have hdh := hh.fderiv_right (m := ∞) (by simp)
    exact integrableOn_simplex ((((hdh.clm_apply contDiff_const).mul (contDiff_curl hb _ _)).sub
      ((hdh.clm_apply contDiff_const).mul (contDiff_curl hb _ _))).add
        ((hdh.clm_apply contDiff_const).mul (contDiff_curl hb _ _))).continuous
  have hfirst : (∫ x in affineSimplex 3,
      selfWedge (pullForm f₀ p) x (unitVec 0) (unitVec 1) (unitVec 2)) =
        coneTerm (pullForm f₀ a) + ∑ j : Fin 4, (-1 : ℝ) ^ (j : ℕ) * ∫ x in affineSimplex 2,
          circ a (vertexPoint 0) (vertexPoint 1) (affMap (f₀ ∘ j.succAbove) x) *
            curl (pullForm (f₀ ∘ j.succAbove) a) x (unitVec 0) (unitVec 1) := by
    simp only [hzero]
    rw [integral_add hi1 hi2, setIntegral_differential_mul_curl hb hh, coneTerm]
    simp only [h, affMap_affMap, pullForm_pullForm]
  -- the back terms
  have hback : ∀ i : Fin 5, backTerm (pullForm i.succAbove a) = ∫ x in affineSimplex 2,
      circ a (vertexPoint (i.succAbove 0)) (vertexPoint (i.succAbove 1))
          (affMap (i.succAbove ∘ (0 : Fin 4).succAbove) x) *
        curl (pullForm (i.succAbove ∘ (0 : Fin 4).succAbove) a) x (unitVec 0) (unitVec 1) := by
    intro i
    simp only [backTerm, circ_pullForm, affMap_affMap, affMap_vertexPoint, pullForm_pullForm]
  have ht0 : f₀ ∘ (0 : Fin 4).succAbove = ![2, 3, 4] := by decide
  have ht1 : (1 : Fin 5).succAbove ∘ (0 : Fin 4).succAbove = ![2, 3, 4] := by decide
  have ht2 : f₀ ∘ (1 : Fin 4).succAbove = (2 : Fin 5).succAbove ∘ (0 : Fin 4).succAbove := by decide
  have ht3 : f₀ ∘ (2 : Fin 4).succAbove = (3 : Fin 5).succAbove ∘ (0 : Fin 4).succAbove := by decide
  have ht4 : f₀ ∘ (3 : Fin 4).succAbove = (4 : Fin 5).succAbove ∘ (0 : Fin 4).succAbove := by decide
  set T : Fin 3 → Fin 5 := ![2, 3, 4]
  have hc : ∀ u v, IntegrableOn (fun x => circ a u v (affMap T x) *
      curl (pullForm T a) x (unitVec 0) (unitVec 1)) (affineSimplex 2) := fun u v =>
    integrableOn_simplex (((contDiff_circ ha u v).comp (contDiff_affMap T)).continuous.mul
      (contDiff_curl (contDiff_pullForm ha T) _ _).continuous)
  have hsum : (∫ x in affineSimplex 2, circ a (vertexPoint 0) (vertexPoint 1) (affMap T x) *
        curl (pullForm T a) x (unitVec 0) (unitVec 1)) +
      (∫ x in affineSimplex 2, circ a (vertexPoint 1) (vertexPoint 2) (affMap T x) *
        curl (pullForm T a) x (unitVec 0) (unitVec 1)) -
      (∫ x in affineSimplex 2, circ a (vertexPoint 0) (vertexPoint 2) (affMap T x) *
        curl (pullForm T a) x (unitVec 0) (unitVec 1)) =
      circ a (vertexPoint 0) (vertexPoint 1) (vertexPoint 2) * triangleFlux (pullForm T a) := by
    have hc12 : IntegrableOn (fun x => circ a (vertexPoint 0) (vertexPoint 1) (affMap T x) *
        curl (pullForm T a) x (unitVec 0) (unitVec 1) +
          circ a (vertexPoint 1) (vertexPoint 2) (affMap T x) *
            curl (pullForm T a) x (unitVec 0) (unitVec 1)) (affineSimplex 2) :=
      (hc _ _).add (hc _ _)
    rw [triangleFlux, ← integral_add (hc _ _) (hc _ _), ← integral_sub hc12 (hc _ _),
      ← integral_const_mul]
    refine setIntegral_congr_fun (AffineSimplex.isClosed 2).measurableSet fun x _ => ?_
    show _ - _ = _
    rw [← circ_add a (vertexPoint 0) (vertexPoint 1) (vertexPoint 2) (affMap T x)]
    ring
  rw [hsq, squareIntegral_eq_sum hp, triangleFlux_pullForm ha,
    show (![0, 1, 2] : Fin 3 → Fin 5) 0 = 0 from rfl,
    show (![0, 1, 2] : Fin 3 → Fin 5) 1 = 1 from rfl,
    show (![0, 1, 2] : Fin 3 → Fin 5) 2 = 2 from rfl, ← hsum, Fin.sum_univ_succ (n := 4), hfirst]
  simp only [hsucc]
  rw [Fin.sum_univ_succ (n := 4) (f := fun i : Fin 5 => (-1 : ℝ) ^ (i : ℕ) *
    coneTerm (pullForm i.succAbove a))]
  simp only [hback, Fin.sum_univ_four, Fin.sum_univ_five, ht0, ht1, ht2, ht3, ht4]
  rw [show (0 : Fin 5).succAbove ∘ (0 : Fin 4).succAbove = T from ht0]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, Fin.val_two, Fin.val_succ,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, show ((3 : Fin 5) : ℕ) = 3 from rfl,
    show ((4 : Fin 5) : ℕ) = 4 from rfl, show (0 : Fin 5).succAbove 0 = 1 from rfl,
    show (0 : Fin 5).succAbove 1 = 2 from rfl, show (1 : Fin 5).succAbove 0 = 0 from rfl,
    show (1 : Fin 5).succAbove 1 = 2 from rfl, show (2 : Fin 5).succAbove 0 = 0 from rfl,
    show (2 : Fin 5).succAbove 1 = 1 from rfl, show (3 : Fin 5).succAbove 0 = 0 from rfl,
    show (3 : Fin 5).succAbove 1 = 1 from rfl, show (4 : Fin 5).succAbove 0 = 0 from rfl,
    show (4 : Fin 5).succAbove 1 = 1 from rfl]
  ring

end CircleLevel
