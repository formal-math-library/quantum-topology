/-
Holomorphic charts for the planar pants.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.Basic.Widening.PantsGenus
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# A smooth structure on the planar pants

We equip the planar pants of `PantsGenus` with the structure of a smooth surface with boundary,
the model being the upper half-plane.  Our charts are holomorphic maps, defined near a point of the
plane, that send the pants into the closed upper half-plane and have a holomorphic inverse, so the
transition maps are automatically smooth.  To straighten a boundary circle we first move it to the
unit circle, using `z ↦ s z` for the outer circle and `z ↦ s / (4 (z - c))` for the circle of
radius `1 / 4` centred at `c`, where `s = ±1`; then we apply the Cayley transform, which takes the
unit disc to the upper half-plane.  That transform is undefined at `1`, and changing the sign `s`
changes which point of the circle is lost, so that two charts suffice for each circle.

## Main definitions

* `OpenClosedPants.cay`, `OpenClosedPants.cayInv`: the Cayley transform, and the map undoing it.
* `OpenClosedPants.PChart`: the holomorphic charts of the pants.
* `OpenClosedPants.PChart.cayley`: the chart obtained from a map into the disc by composing with
  the Cayley transform.
* `OpenClosedPants.chartAtP`: a choice of chart around every point.

## Main results

* `OpenClosedPants.isManifold_pants`: with these charts the pants is a smooth manifold with
  boundary.
-/

open Set Topology Function WithLp
open scoped Manifold ContDiff

noncomputable section

universe u

namespace OpenClosedPants

/-- The Cayley transform, taking the closed unit disc minus the point `1` onto the closed upper
half-plane. -/
def cay (p : ℂ) : ℂ :=
  Complex.I * (1 + p) / (1 - p)

/-- The map undoing the Cayley transform. -/
def cayInv (q : ℂ) : ℂ :=
  (q - Complex.I) / (q + Complex.I)

/-- The identification of `ℂ` with the Euclidean plane that lists the imaginary part first; in this
way the upper half-plane corresponds to the model half-space. -/
def toE (p : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![p.im, p.re]

/-- The identification of the Euclidean plane with `ℂ` that undoes `toE`. -/
def ofE (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (v 1 : ℂ) + (v 0 : ℂ) * Complex.I

/-- Coordinate `0` of `toE p` is the imaginary part of `p`. -/
@[simp]
theorem toE_zero (p : ℂ) : toE p 0 = p.im := rfl

/-- Coordinate `1` of `toE p` is the real part of `p`. -/
@[simp]
theorem toE_one (p : ℂ) : toE p 1 = p.re := rfl

/-- Coordinate `1` of `x` is the real part of `ofE x`. -/
@[simp]
theorem ofE_re (x : EuclideanSpace ℝ (Fin 2)) :
    (ofE x).re = x 1 := by
  unfold ofE
  simp

/-- Coordinate `0` of `x` is the imaginary part of `ofE x`. -/
@[simp]
theorem ofE_im (x : EuclideanSpace ℝ (Fin 2)) :
    (ofE x).im = x 0 := by
  unfold ofE
  simp

/-- Going to the Euclidean plane and back is the identity of `ℂ`. -/
theorem ofE_toE (w : ℂ) :
    ofE (toE w) = w := by
  apply Complex.ext
  · rw [ofE_re, toE_one]
  · rw [ofE_im, toE_zero]

/-- Going to `ℂ` and back is the identity of the Euclidean plane. -/
theorem toE_ofE (v : EuclideanSpace ℝ (Fin 2)) :
    toE (ofE v) = v := by
  ext i
  revert i
  exact Fin.forall_fin_two.2 ⟨by simp, by simp⟩

/-- The map `toE` is smooth, since its coordinates are. -/
theorem contDiff_toE :
    ContDiff ℝ ∞ toE := by
  have rePart : ContDiff ℝ ∞ fun p : ℂ => toE p 1 := Complex.reCLM.contDiff
  have imPart : ContDiff ℝ ∞ fun p : ℂ => toE p 0 := Complex.imCLM.contDiff
  have both : ∀ j : Fin 2, ContDiff ℝ ∞ fun p : ℂ => toE p j :=
    Fin.forall_fin_two.2 ⟨imPart, rePart⟩
  exact contDiff_piLp' 2 both

/-- The map `ofE` is smooth. -/
theorem contDiff_ofE :
    ContDiff ℝ ∞ ofE := by
  have incl : ContDiff ℝ ∞ fun s : ℝ => (s : ℂ) := Complex.ofRealCLM.contDiff
  have imPart : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => (v 0 : ℂ) :=
    incl.comp (contDiff_piLp_apply 2)
  have rePart : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => (v 1 : ℂ) :=
    incl.comp (contDiff_piLp_apply 2)
  exact rePart.add (imPart.mul contDiff_const)

/-- A formula for the imaginary part of `cay p`. -/
theorem cay_im (p : ℂ) :
    (cay p).im = (1 - Complex.normSq p) / Complex.normSq (1 - p) := by
  simp [Complex.normSq_apply, Complex.div_im, cay]
  ring

/-- Points of the closed disc have Cayley transform in the closed upper half-plane. -/
theorem cay_im_nonneg {p : ℂ} (hp : ‖p‖ ≤ 1) :
    0 ≤ (cay p).im := by
  have hsq : Complex.normSq p ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) hp
  rw [cay_im]
  exact div_nonneg (sub_nonneg.2 hsq) (Complex.normSq_nonneg _)

/-- No point of the closed upper half-plane is the pole `-i` of `cayInv`. -/
theorem add_I_ne_zero {w : ℂ} (hw : 0 ≤ w.im) :
    w + Complex.I ≠ 0 := by
  have above : 0 < (w + Complex.I).im := by
    rw [Complex.add_im, Complex.I_im]
    linarith
  intro e
  rw [e, Complex.zero_im] at above
  exact lt_irrefl _ above

/-- Points of the closed upper half-plane are sent by `cayInv` to the closed disc. -/
theorem norm_cayInv_le {q : ℂ} (hq : 0 ≤ q.im) :
    ‖cayInv q‖ ≤ 1 := by
  have closer : ‖q - Complex.I‖ ≤ ‖q + Complex.I‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_le_sqrt ?_
    simp [Complex.normSq_apply]
    nlinarith
  rw [cayInv, norm_div]
  exact (div_le_one (norm_pos_iff.2 (add_I_ne_zero hq))).2 closer

/-- The value `1` is never taken by `cayInv`. -/
theorem cayInv_ne_one (w : ℂ) :
    cayInv w ≠ 1 := by
  intro hone
  have den : w + Complex.I ≠ 0 := by
    intro e
    rw [cayInv, e, div_zero] at hone
    exact zero_ne_one hone
  rw [cayInv, div_eq_one_iff_eq den] at hone
  have heights := congrArg Complex.im hone
  rw [Complex.sub_im, Complex.add_im, Complex.I_im] at heights
  linarith

/-- Away from `1`, applying `cay` and then `cayInv` changes nothing. -/
theorem cayInv_cay {p : ℂ} (hp : p ≠ 1) :
    cayInv (cay p) = p := by
  have den : 1 - p ≠ 0 := sub_ne_zero.2 hp.symm
  have cleared : cay p * (1 - p) = Complex.I * (1 + p) := div_mul_cancel₀ _ den
  have pole : cay p + Complex.I ≠ 0 := by
    intro e
    have twice : (2 : ℂ) * Complex.I = 0 := by
      linear_combination (1 - p) * e - cleared
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero twice
  rw [cayInv, div_eq_iff pole]
  linear_combination cleared

/-- Away from `-i`, applying `cayInv` and then `cay` changes nothing. -/
theorem cay_cayInv {q : ℂ} (hq : q + Complex.I ≠ 0) :
    cay (cayInv q) = q := by
  have cleared : cayInv q * (q + Complex.I) = q - Complex.I := div_mul_cancel₀ _ hq
  have pole : 1 - cayInv q ≠ 0 := sub_ne_zero.2 (cayInv_ne_one q).symm
  rw [cay, div_eq_iff pole]
  linear_combination cleared

/-- The Cayley transform is complex differentiable at every point other than `1`. -/
theorem differentiableAt_cay {z : ℂ} (hz : z ≠ 1) :
    DifferentiableAt ℂ cay z := by
  have nonzero : 1 - z ≠ 0 := sub_ne_zero.2 hz.symm
  have bottom : DifferentiableAt ℂ (fun p : ℂ => 1 - p) z := by fun_prop
  have top : DifferentiableAt ℂ (fun p : ℂ => Complex.I * (1 + p)) z := by fun_prop
  exact top.div bottom nonzero

/-- The map `cayInv` is complex differentiable at every point other than `-i`. -/
theorem differentiableAt_cayInv {q : ℂ}
    (hq : q + Complex.I ≠ 0) : DifferentiableAt ℂ cayInv q := by
  have num : DifferentiableAt ℂ (fun y : ℂ => y - Complex.I) q :=
    differentiableAt_id.sub_const Complex.I
  have den : DifferentiableAt ℂ (fun y : ℂ => y + Complex.I) q :=
    differentiableAt_id.add_const Complex.I
  exact num.div den hq

/-- Away from `-i`, the function `‖cayInv q‖` is continuous in `q`. -/
theorem continuousOn_norm_cayInv :
    ContinuousOn (fun q => ‖cayInv q‖) {q | q + Complex.I ≠ 0} :=
  fun _ hv => (differentiableAt_cayInv hv).continuousAt.norm.continuousWithinAt

/-- The planar pants, lifted to any universe. -/
abbrev PantsU : Type u :=
  ULift.{u} Pants

/-- The pants contains the origin. -/
theorem zero_mem_pants :
    (0 : ℂ) ∈ Pants := by
  change ‖(0 : ℂ)‖ ≤ 1 ∧ _
  norm_num

/-- The data of a holomorphic chart of the pants.  It consists of open sets `U` and `V` of the plane
and holomorphic maps `f` on `U` and `g` on `V`, which are mutually inverse between the part of the
pants in `U` and the part of the closed upper half-plane in `V`. -/
structure PChart where
  /-- The coordinate map. -/
  f : ℂ → ℂ
  /-- The map inverse to the coordinate. -/
  g : ℂ → ℂ
  /-- An open set whose intersection with the pants is the domain. -/
  U : Set ℂ
  /-- An open set whose intersection with the closed upper half-plane is the image. -/
  V : Set ℂ
  isOpen_U : IsOpen U
  isOpen_V : IsOpen V
  im_nonneg : ∀ p ∈ Pants, 0 ≤ (f p).im
  mem_V : ∀ p ∈ Pants, p ∈ U → f p ∈ V
  mem_pants : ∀ q ∈ V, 0 ≤ q.im → g q ∈ Pants
  mem_U : ∀ q ∈ V, 0 ≤ q.im → g q ∈ U
  left : ∀ p ∈ Pants, p ∈ U → g (f p) = p
  right : ∀ q ∈ V, 0 ≤ q.im → f (g q) = q
  diff_f : ∀ p ∈ U, DifferentiableAt ℂ f p
  diff_g : ∀ q ∈ V, DifferentiableAt ℂ g q

namespace PChart

variable (A : PChart)

/-- The map `g` of a chart regarded as a map to the pants; wherever `g` takes a value outside the
pants, the origin is used instead. -/
def inv (v : EuclideanSpace ℝ (Fin 2)) : PantsU.{u} :=
  if hv : A.g (ofE v) ∈ Pants then ⟨⟨_, hv⟩⟩
  else ⟨⟨0, zero_mem_pants⟩⟩

/-- At a point which `g` sends into the pants, `inv` agrees with `g`. -/
theorem inv_down {v : EuclideanSpace ℝ (Fin 2)}
    (hv : A.g (ofE v) ∈ Pants) : ((A.inv.{u} v).down : ℂ) = A.g (ofE v) := by
  simp only [inv, dif_pos hv]

/-- The coordinate of a chart is smooth over the reals on `U`. -/
theorem contDiffAt_f {p : ℂ} (hp : p ∈ A.U) :
    ContDiffAt ℝ ∞ A.f p := by
  have hol : DifferentiableOn ℂ A.f A.U := fun x hx => (A.diff_f x hx).differentiableWithinAt
  have an : AnalyticAt ℂ A.f p := hol.analyticAt (A.isOpen_U.mem_nhds hp)
  exact an.contDiffAt.restrict_scalars ℝ

/-- The inverse coordinate of a chart is smooth over the reals on `V`. -/
theorem contDiffAt_g {q : ℂ} (hq : q ∈ A.V) :
    ContDiffAt ℝ ∞ A.g q := by
  have hol : DifferentiableOn ℂ A.g A.V := fun x hx => (A.diff_g x hx).differentiableWithinAt
  have an : AnalyticAt ℂ A.g q := hol.analyticAt (A.isOpen_V.mem_nhds hq)
  exact an.contDiffAt.restrict_scalars ℝ

/-- The inclusion of the pants in the plane is a topological embedding. -/
theorem isEmbedding_val :
    IsEmbedding fun x : PantsU.{u} => (x.down : ℂ) := by
  have hdown : IsEmbedding (ULift.down : PantsU.{u} → Pants) := IsEmbedding.uliftDown
  exact IsEmbedding.subtypeVal.comp hdown

/-- The partial homeomorphism from the pants to the model half-plane given by a chart. -/
def toOPH :
    OpenPartialHomeomorph PantsU.{u} (EuclideanHalfSpace 2) where
  toFun p := ⟨toE (A.f p.down), A.im_nonneg _ p.down.2⟩
  invFun q := A.inv q.1
  source := (fun p : PantsU.{u} => (p.down : ℂ)) ⁻¹' A.U
  target := (fun q : EuclideanHalfSpace 2 => ofE q.1) ⁻¹' A.V
  map_source' p hp := by simpa [ofE_toE] using A.mem_V _ p.down.2 hp
  map_target' q hq := by
    have him : 0 ≤ (ofE q.1).im := by
      rw [ofE_im]
      exact q.2
    simpa [A.inv_down (A.mem_pants _ hq him)] using A.mem_U _ hq him
  left_inv' p hp := by
    have e : A.g (ofE (toE (A.f p.down))) = p.down := by
      rw [ofE_toE]
      exact A.left _ p.down.2 hp
    exact ULift.ext _ _ (Subtype.ext ((A.inv_down (e.symm ▸ p.down.2)).trans e))
  right_inv' q hq := by
    have him : 0 ≤ (ofE q.1).im := by
      rw [ofE_im]
      exact q.2
    apply Subtype.ext
    simp only [A.inv_down (A.mem_pants _ hq him), A.right _ hq him, toE_ofE]
  open_source := isEmbedding_val.continuous.isOpen_preimage _ A.isOpen_U
  open_target := by
    have cts : Continuous fun q : EuclideanHalfSpace 2 => ofE q.1 :=
      contDiff_ofE.continuous.comp continuous_subtype_val
    exact A.isOpen_V.preimage cts
  continuousOn_toFun := by
    have hf : ContinuousOn A.f A.U :=
      continuousOn_of_forall_continuousAt fun y hy => (A.diff_f y hy).continuousAt
    refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    exact contDiff_toE.continuous.comp_continuousOn
      (hf.comp isEmbedding_val.continuous.continuousOn fun _ hp => hp)
  continuousOn_invFun := by
    have hg : ContinuousOn A.g A.V :=
      continuousOn_of_forall_continuousAt fun y hy => (A.diff_g y hy).continuousAt
    have cts : Continuous fun q : EuclideanHalfSpace 2 => ofE q.1 :=
      contDiff_ofE.continuous.comp continuous_subtype_val
    have main : ContinuousOn (fun q : EuclideanHalfSpace 2 => A.g (ofE q.1))
        ((fun q : EuclideanHalfSpace 2 => ofE q.1) ⁻¹' A.V) :=
      hg.comp cts.continuousOn fun _ hq => hq
    refine isEmbedding_val.isInducing.continuousOn_iff.2 ?_
    refine main.congr fun q hq => ?_
    exact A.inv_down (A.mem_pants _ hq ((ofE_im q.1).symm ▸ q.2))

/-- A point is in the source of `toOPH` exactly when it lies in `U`. -/
theorem mem_source {x : PantsU.{u}} :
    x ∈ A.toOPH.source ↔ (x.down : ℂ) ∈ A.U :=
  Iff.rfl

/-- The map `toOPH` is the coordinate `f`, read in the Euclidean plane. -/
theorem toOPH_apply (x : PantsU.{u}) :
    (A.toOPH x).1 = toE (A.f x.down) := rfl

/-- The chart of the pants made from a map `φ` to the closed disc by composing with the Cayley
transform.  Here `φ` is holomorphic on `U`, and `ψ` inverts it on the points of modulus greater
than `r`. -/
def cayley (φ : ℂ → ℂ) (ψ : ℂ → ℂ)
    (U : Set ℂ) (r : ℝ) (hU : IsOpen U)
    (disc : ∀ p ∈ Pants, ‖φ p‖ ≤ 1)
    (ne_one : ∀ p ∈ U, φ p ≠ 1)
    (big : ∀ p ∈ Pants, p ∈ U → r < ‖φ p‖)
    (back : ∀ v : ℂ, r < ‖v‖ → ‖v‖ ≤ 1 → v ≠ 1 → ψ v ∈ Pants ∧ ψ v ∈ U)
    (psi_phi : ∀ p ∈ U, ψ (φ p) = p)
    (phi_psi : ∀ v : ℂ, r < ‖v‖ → φ (ψ v) = v)
    (dphi : ∀ p ∈ U, DifferentiableAt ℂ φ p)
    (dpsi : ∀ v : ℂ, r < ‖v‖ → DifferentiableAt ℂ ψ v) :
    PChart where
  f z := cay (φ z)
  g w := ψ (cayInv w)
  U := U
  V := {q | q + Complex.I ≠ 0 ∧ r < ‖cayInv q‖}
  isOpen_U := hU
  isOpen_V := by
    have poleFree : IsOpen {q : ℂ | q + Complex.I ≠ 0} :=
      isOpen_ne_fun (continuous_id.add continuous_const) continuous_const
    exact continuousOn_norm_cayInv.isOpen_inter_preimage poleFree isOpen_Ioi
  im_nonneg p hp := cay_im_nonneg (disc p hp)
  mem_V p hp hpU := by
    refine ⟨add_I_ne_zero (cay_im_nonneg (disc p hp)), ?_⟩
    rw [cayInv_cay (ne_one p hpU)]
    exact big p hp hpU
  mem_pants q hq him := (back _ hq.2 (norm_cayInv_le him) (cayInv_ne_one q)).1
  mem_U q hq him := (back _ hq.2 (norm_cayInv_le him) (cayInv_ne_one q)).2
  left p _ hpU := (congrArg ψ (cayInv_cay (ne_one p hpU))).trans (psi_phi p hpU)
  right _ hq _ := (congrArg cay (phi_psi _ hq.2)).trans (cay_cayInv hq.1)
  diff_f p hpU := (differentiableAt_cay (ne_one p hpU)).comp p (dphi p hpU)
  diff_g q hq := (dpsi _ hq.2).comp q (differentiableAt_cayInv hq.1)

end PChart

/-- On the interior of the pants, translating by `2i` gives a chart. -/
def interiorChart : PChart where
  f z := z + 2 * Complex.I
  g w := w - 2 * Complex.I
  U := interior Pants
  V := (fun q => q - 2 * Complex.I) ⁻¹' interior Pants
  isOpen_U := isOpen_interior
  isOpen_V := by
    have shift : Continuous fun q : ℂ => q - 2 * Complex.I := by fun_prop
    exact isOpen_interior.preimage shift
  im_nonneg p hp := by
    have bound : |p.im| ≤ 1 := (Complex.abs_im_le_norm p).trans hp.1
    have shift : (p + 2 * Complex.I).im = p.im + 2 := by simp
    change 0 ≤ (p + 2 * Complex.I).im
    rw [shift]
    linarith [(abs_le.1 bound).1]
  mem_V p _ hp := by simpa using hp
  mem_pants _ hq _ := interior_subset hq
  mem_U _ hq _ := hq
  left p _ _ := add_sub_cancel_right p _
  right q _ _ := sub_add_cancel q _
  diff_f _ _ := differentiableAt_id.add_const (2 * Complex.I)
  diff_g _ _ := differentiableAt_id.sub_const (2 * Complex.I)

/-- For a sign `t` we have `t * t = 1` and `‖t‖ = 1`, and `t` does not vanish. -/
theorem sign_facts {t : ℂ} (ht : t = 1 ∨ t = -1) :
    t * t = 1 ∧ ‖t‖ = 1 ∧ t ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rcases ht with rfl | rfl <;> simp

/-- The chart at the outer circle: multiply by the sign `t`, then apply the Cayley transform. -/
def outerChart (t : ℂ)
    (ht : t = 1 ∨ t = -1) : PChart :=
  have unit := (sign_facts ht).2.1
  have square := (sign_facts ht).1
  PChart.cayley
    (fun p => t * p)
    (fun v => t * v)
    {p | 7 / 8 < ‖p‖ ∧ p ≠ t}
    (7 / 8)
    (by
      have far : IsOpen {p : ℂ | 7 / 8 < ‖p‖} := isOpen_lt continuous_const continuous_norm
      exact far.inter isOpen_ne)
    (fun p hp => by
      have same : ‖t * p‖ = ‖p‖ := by rw [norm_mul, unit, one_mul]
      exact same.trans_le hp.1)
    (fun p hp e => hp.2 (by linear_combination t * e - p * square))
    (fun p _ hp => by
      have same : ‖t * p‖ = ‖p‖ := by rw [norm_mul, unit, one_mul]
      exact lt_of_lt_of_eq hp.1 same.symm)
    (fun v large small other => by
      have same : ‖t * v‖ = ‖v‖ := by rw [norm_mul, unit, one_mul]
      have halfNorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      have farRight : 1 / 4 ≤ ‖t * v - 1 / 2‖ := by
        have tri := norm_sub_norm_le (t * v) (1 / 2)
        rw [halfNorm] at tri
        linarith
      have farLeft : 1 / 4 ≤ ‖t * v + 1 / 2‖ := by
        have tri := norm_sub_le (t * v + 1 / 2) (1 / 2)
        rw [add_sub_cancel_right, halfNorm] at tri
        linarith
      refine ⟨⟨same.trans_le small, farRight, farLeft⟩, lt_of_lt_of_eq large same.symm,
        fun (e : t * v = t) => other ?_⟩
      refine mul_left_cancel₀ (sign_facts ht).2.2 ?_
      rw [e, mul_one])
    (fun p _ => by linear_combination p * square)
    (fun v _ => by linear_combination v * square)
    (fun p _ => differentiableAt_id.const_mul t)
    (fun v _ => differentiableAt_id.const_mul t)

/-- Both centres keep a distance of at least `1 / 4` from every point of the pants. -/
theorem centre_far {a : ℂ} (ha : a = 1 / 2 ∨ a = -(1 / 2))
    {p : ℂ} (hp : p ∈ Pants) : 1 / 4 ≤ ‖p - a‖ := by
  obtain rfl | rfl := ha
  · exact hp.2.1
  · have far : 1 / 4 ≤ ‖p + 1 / 2‖ := hp.2.2
    rwa [sub_neg_eq_add]

/-- A point whose distance from a centre is at least `1 / 4` and below `3 / 8` belongs to the
pants. -/
theorem mem_pants_of_centre {a : ℂ}
    (ha : a = 1 / 2 ∨ a = -(1 / 2)) {p : ℂ} (lo : 1 / 4 ≤ ‖p - a‖)
    (hi : ‖p - a‖ < 3 / 8) : p ∈ Pants := by
  have size : ‖a‖ = 1 / 2 := by
    rcases ha with rfl | rfl <;> norm_num
  have inDisc : ‖p‖ ≤ 1 := by
    calc
      ‖p‖ = ‖p - a + a‖ := by rw [sub_add_cancel]
      _ ≤ ‖p - a‖ + ‖a‖ := norm_add_le _ _
      _ ≤ 1 := by linarith
  -- the other centre is `-a`, at distance one from `a`
  have other : 1 / 4 ≤ ‖p + a‖ := by
    have span : ‖2 * a‖ = 1 := by
      rw [norm_mul, size]
      norm_num
    have gap : p + a - (p - a) = 2 * a := by ring
    have tri := norm_sub_le (p + a) (p - a)
    rw [gap, span] at tri
    linarith
  rcases ha with rfl | rfl
  · exact ⟨inDisc, lo, other⟩
  · have farRight : 1 / 4 ≤ ‖p - 1 / 2‖ := by rwa [sub_eq_add_neg]
    have farLeft : 1 / 4 ≤ ‖p + 1 / 2‖ := by rwa [← sub_neg_eq_add]
    exact ⟨inDisc, farRight, farLeft⟩

/-- The complex number `4` does not vanish. -/
theorem four_ne :
    (4 : ℂ) ≠ 0 := by norm_num

/-- For a sign `t`, the modulus of `t / (4 v)` depends only on that of `v`. -/
theorem norm_inner {t : ℂ} (ht : t = 1 ∨ t = -1)
    (v : ℂ) : ‖t / (4 * v)‖ = 1 / (4 * ‖v‖) := by
  have fourNorm : ‖(4 : ℂ)‖ = 4 := by norm_num
  calc
    ‖t / (4 * v)‖ = ‖t‖ / (‖(4 : ℂ)‖ * ‖v‖) := by rw [norm_div, norm_mul]
    _ = 1 / (4 * ‖v‖) := by rw [(sign_facts ht).2.1, fourNorm]

/-- The chart at the boundary circle with centre `a` and radius `1 / 4`: the inversion
`z ↦ t / (4 (z - a))`, followed by the Cayley transform. -/
def innerChart (a : ℂ) (ha : a = 1 / 2 ∨ a = -(1 / 2))
    (t : ℂ) (ht : t = 1 ∨ t = -1) : PChart :=
  have tne := (sign_facts ht).2.2
  have nz (v : ℂ) (hv : 2 / 3 < ‖v‖) : v ≠ 0 :=
    norm_pos_iff.1 (lt_trans (by norm_num) hv)
  PChart.cayley
    (fun p => t / (4 * (p - a)))
    (fun v => a + t / (4 * v))
    {p | ‖p - a‖ < 3 / 8 ∧ p ≠ a ∧ p ≠ a + t / 4}
    (2 / 3)
    (by
      have near : IsOpen {p : ℂ | ‖p - a‖ < 3 / 8} :=
        isOpen_lt (by fun_prop) continuous_const
      have off : ∀ b : ℂ, IsOpen {p : ℂ | p ≠ b} := fun b => isOpen_ne
      exact near.inter ((off a).inter (off (a + t / 4))))
    (fun p hp => by
      have far := centre_far ha hp
      have pos : 0 < 4 * ‖p - a‖ := by linarith
      rw [norm_inner ht, div_le_one pos]
      linarith)
    (fun p hp e => hp.2.2 (by
      have solved : t = 4 * (p - a) :=
        (div_eq_one_iff_eq (mul_ne_zero four_ne (sub_ne_zero.2 hp.2.1))).1 e
      linear_combination (-1 / 4) * solved))
    (fun p hp hpU => by
      have far := centre_far ha hp
      have near : ‖p - a‖ < 3 / 8 := hpU.1
      have pos : 0 < 4 * ‖p - a‖ := by linarith
      rw [norm_inner ht, lt_div_iff₀ pos]
      linarith)
    (fun v large small other => by
      have pos : 0 < 4 * ‖v‖ := by linarith
      have away : ‖a + t / (4 * v) - a‖ = 1 / (4 * ‖v‖) := by
        rw [add_sub_cancel_left, norm_inner ht]
      have lo : 1 / 4 ≤ ‖a + t / (4 * v) - a‖ := by
        rw [away]
        exact (le_div_iff₀ pos).2 (by linarith)
      have hi : ‖a + t / (4 * v) - a‖ < 3 / 8 := by
        rw [away]
        exact (div_lt_iff₀ pos).2 (by linarith)
      refine ⟨mem_pants_of_centre ha lo hi, hi, ?_, ?_⟩
      · intro (e : a + t / (4 * v) = a)
        rw [e, sub_self, norm_zero] at lo
        linarith
      · intro (e : a + t / (4 * v) = a + t / 4)
        have solved : t = t / 4 * (4 * v) :=
          (div_eq_iff (mul_ne_zero four_ne (nz v large))).1 (add_left_cancel e)
        refine other (mul_left_cancel₀ tne ?_)
        linear_combination -solved)
    (fun p hp => by
      have apart := sub_ne_zero.2 hp.2.1
      field_simp
      ring)
    (fun v hv => by
      have vne := nz v hv
      rw [add_sub_cancel_left]
      field_simp)
    (fun p hp => by
      have top : DifferentiableAt ℂ (fun _ : ℂ => t) p := differentiableAt_const t
      have bottom : DifferentiableAt ℂ (fun x : ℂ => 4 * (x - a)) p :=
        (differentiableAt_id.sub_const a).const_mul 4
      exact top.div bottom (mul_ne_zero four_ne (sub_ne_zero.2 hp.2.1)))
    (fun v hv => by
      have top : DifferentiableAt ℂ (fun _ : ℂ => t) v := differentiableAt_const t
      have bottom : DifferentiableAt ℂ (fun x : ℂ => 4 * x) v :=
        differentiableAt_id.const_mul 4
      have frac : DifferentiableAt ℂ (fun x : ℂ => t / (4 * x)) v :=
        top.div bottom (mul_ne_zero four_ne (nz v hv))
      exact frac.const_add a)

open Classical in
/-- The chart chosen at a point. Near a boundary circle it is a chart of that circle, with the sign
taken so that the point is not the excluded one; elsewhere it is the chart of the interior. -/
def chartAtP (p : ℂ) : PChart :=
  if 7 / 8 < ‖p‖ then
    if p = 1 then outerChart (-1) (.inr rfl)
    else outerChart 1 (.inl rfl)
  else if ‖p - 1 / 2‖ < 3 / 8 then
    if p = 1 / 2 + 1 / 4 then
      innerChart (1 / 2) (.inl rfl) (-1) (.inr rfl)
    else
      innerChart (1 / 2) (.inl rfl) 1 (.inl rfl)
  else if ‖p - -(1 / 2)‖ < 3 / 8 then
    if p = -(1 / 2) + 1 / 4 then
      innerChart (-(1 / 2)) (.inr rfl) (-1) (.inr rfl)
    else
      innerChart (-(1 / 2)) (.inr rfl) 1 (.inl rfl)
  else interiorChart

/-- The chart chosen at a point of the pants is defined at that point. -/
theorem mem_chartAtP {p : ℂ}
    (hp : p ∈ Pants) : p ∈ (chartAtP p).U := by
  have off (a : ℂ) (ha : a = 1 / 2 ∨ a = -(1 / 2)) : p ≠ a := by
    intro e
    have far := centre_far ha hp
    rw [e, sub_self, norm_zero] at far
    linarith
  unfold chartAtP
  split_ifs with rim atRim nearR atR nearL atL
  · exact ⟨rim, by subst atRim; norm_num⟩
  · exact ⟨rim, atRim⟩
  · exact ⟨nearR, off _ (Or.inl rfl), by subst atR; norm_num⟩
  · exact ⟨nearR, off _ (Or.inl rfl), atR⟩
  · exact ⟨nearL, off _ (Or.inr rfl), by subst atL; norm_num⟩
  · exact ⟨nearL, off _ (Or.inr rfl), atL⟩
  · -- away from the circles, the strict inequalities cut out an open set inside the pants
    have b₁ : ‖p‖ ≤ 7 / 8 := not_lt.1 rim
    have b₂ : 3 / 8 ≤ ‖p - 1 / 2‖ := not_lt.1 nearR
    have b₃ : 3 / 8 ≤ ‖p - -(1 / 2)‖ := not_lt.1 nearL
    rw [sub_neg_eq_add] at b₃
    have m₁ : ‖p‖ < 1 := by linarith
    have m₂ : 1 / 4 < ‖p - 1 / 2‖ := by linarith
    have m₃ : 1 / 4 < ‖p + 1 / 2‖ := by linarith
    refine mem_interior.2 ⟨{y : ℂ | ‖y‖ < 1} ∩
      ({y : ℂ | 1 / 4 < ‖y - 1 / 2‖} ∩ {y : ℂ | 1 / 4 < ‖y + 1 / 2‖}), ?_, ?_, ?_⟩
    · exact fun y hy => ⟨le_of_lt hy.1, le_of_lt hy.2.1, le_of_lt hy.2.2⟩
    · refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_) <;>
        exact isOpen_lt (by fun_prop) (by fun_prop)
    · exact ⟨m₁, m₂, m₃⟩

/-- The charted structure of the pants. The instance is local to this file, which keeps types of
Mathlib from acquiring a charted structure anywhere else. -/
local instance pantsChartedSpace :
    ChartedSpace (EuclideanHalfSpace 2) PantsU.{u} where
  atlas := Set.range PChart.toOPH
  chartAt p := PChart.toOPH (chartAtP p.down)
  mem_chart_source p := mem_chartAtP p.down.property
  chart_mem_atlas p := ⟨chartAtP p.down, rfl⟩

/-- The preferred chart of the charted structure is the one given by `chartAtP`. -/
theorem chartAt_pants (p : PantsU.{u}) :
    chartAt (EuclideanHalfSpace 2) p =
      PChart.toOPH (chartAtP p.down) :=
  rfl

/-- In coordinates, passing from the chart `C` to the chart `D` is the inverse of `C` followed by
the map of `D`. -/
theorem transition_eq (C D : PChart)
    {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ (𝓡∂ 2).symm ⁻¹' (C.toOPH.{u}.symm ≫ₕ D.toOPH.{u}).source ∩
      range (𝓡∂ 2)) :
    ((𝓡∂ 2) ∘ (C.toOPH.{u}.symm ≫ₕ D.toOPH.{u}) ∘ (𝓡∂ 2).symm) v =
      toE (D.f (C.g (ofE v))) := by
  obtain ⟨⟨hC, -⟩, q, rfl⟩ := hv
  have back := ModelWithCorners.left_inv (𝓡∂ 2) q
  rw [back] at hC
  have hV : ofE q.1 ∈ C.V := hC
  have him : 0 ≤ (ofE q.1).im := by
    rw [ofE_im]
    exact q.2
  rw [Function.comp_apply, Function.comp_apply, back]
  exact congrArg (fun y => toE (D.f y)) (C.inv_down (C.mem_pants _ hV him))

/-- With these charts the pants is a smooth manifold with boundary. -/
instance isManifold_pants :
    IsManifold (𝓡∂ 2) ∞ PantsU.{u} := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨C, rfl⟩ ⟨D, rfl⟩ v hv
  have copy := hv
  obtain ⟨⟨hC, hD⟩, q, rfl⟩ := copy
  have back := ModelWithCorners.left_inv (𝓡∂ 2) q
  rw [back] at hC hD
  have hV : ofE q.1 ∈ C.V := hC
  have him : 0 ≤ (ofE q.1).im := by
    rw [ofE_im]
    exact q.2
  have land : ((C.inv.{u} q.1).down : ℂ) = C.g (ofE q.1) :=
    C.inv_down (C.mem_pants _ hV him)
  have hit : C.g (ofE q.1) ∈ D.U := by
    rw [← land]
    exact hD
  have smoothG : ContDiffAt ℝ ∞ C.g (ofE ((𝓡∂ 2) q)) := C.contDiffAt_g hV
  have first : ContDiffAt ℝ ∞ (C.g ∘ ofE) ((𝓡∂ 2) q) :=
    smoothG.comp ((𝓡∂ 2) q) (f := ofE) contDiff_ofE.contDiffAt
  have smoothF : ContDiffAt ℝ ∞ D.f ((C.g ∘ ofE) ((𝓡∂ 2) q)) := D.contDiffAt_f hit
  have second : ContDiffAt ℝ ∞ (D.f ∘ C.g ∘ ofE) ((𝓡∂ 2) q) :=
    smoothF.comp ((𝓡∂ 2) q) (f := C.g ∘ ofE) first
  have total : ContDiffAt ℝ ∞ (toE ∘ D.f ∘ C.g ∘ ofE) ((𝓡∂ 2) q) :=
    contDiff_toE.contDiffAt.comp _ second
  exact total.contDiffWithinAt.congr
    (fun w hw => transition_eq C D hw)
    (transition_eq C D hv)

end OpenClosedPants
