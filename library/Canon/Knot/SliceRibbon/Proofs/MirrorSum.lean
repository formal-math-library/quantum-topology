/-
The sum of a knot with its reversed mirror image is ribbon.
-/
import Canon.Knot.SliceRibbon.Statements
import Canon.Lemmas.Knot.ConnectedSumUnique
import Canon.Lemmas.Knot.RibbonDisc.Invariance
import Canon.Lemmas.Knot.RibbonDisc.SpunDisc
import Canon.Lemmas.Knot.SpunAnnulusSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The sum of a knot with its reversed mirror image is ribbon

Every connected sum of a knot `K` of `ℝ³` with its reversed mirror image is ribbon, so the
slice-ribbon conjecture holds for this class of slice knots.  The sum of a knot in top-standard
position and its reflection is a symmetric curve.  Multiplying its distance from the plane of
symmetry by `exp (β y + γ z)` is an isotopy, and for almost all `(β, γ)` the squared distance
becomes a Morse function, so that the shrunk spun disc of the curve is a ribbon disc.

## Main results

* `ConjectureProofs.SliceRibbon.isRibbonKnot_toSphere_of_isConnectedSum_mirror_reverse`.
-/

open scoped Manifold ContDiff Topology
open Metric Knot Set MeasureTheory

noncomputable section

namespace ConjectureProofs.SliceRibbon

/-- The squared distance of the arc from its plane of symmetry. -/
def sqOff (X : ℝ → ℝ) (a : ℝ) : ℝ := X a ^ 2 * (1 - a ^ 2)

/-- Half the logarithmic derivative of `sqOff X`. -/
def halfLogDeriv (X : ℝ → ℝ) (a : ℝ) : ℝ := deriv (sqOff X) a / (2 * sqOff X a)

/-- The set of interior parameters at which `Y` has non-zero derivative, times the line. -/
def chartSet (X Y Z : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Ioo (-1 : ℝ) 1 ∧ deriv Y x.1 ≠ 0 ∧
    deriv (fun a => -(halfLogDeriv X a + x.2 * deriv Z a) / deriv Y a) x.1 = 0}

/-- The map whose critical values on `chartSet` are the bad pairs. -/
def chartMap (X Y Z : ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (-(halfLogDeriv X x.1 + x.2 * deriv Z x.1) / deriv Y x.1, x.2)

variable {X Y Z : ℝ → ℝ}

theorem sqOff_pos (hpos : ∀ a, 0 < X a) {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) : 0 < sqOff X a :=
  mul_pos (pow_pos (hpos a) 2) (by nlinarith [ha.1, ha.2])

theorem contDiff_sqOff (hX : ContDiff ℝ ∞ X) : ContDiff ℝ ∞ (sqOff X) :=
  (hX.pow 2).mul (contDiff_const.sub (contDiff_id.pow 2))

theorem hasDerivAt_sqOff (hX : ContDiff ℝ ∞ X) (a : ℝ) :
    HasDerivAt (sqOff X) (2 * X a * deriv X a * (1 - a ^ 2) - 2 * a * X a ^ 2) a := by
  refine (((hX.differentiable (by simp) a).hasDerivAt.pow 2).mul
    ((hasDerivAt_id a).pow 2 |>.const_sub 1)).congr_deriv ?_
  simp
  ring

theorem differentiableAt_halfLogDeriv (hX : ContDiff ℝ ∞ X) {a : ℝ} (ha : sqOff X a ≠ 0) :
    DifferentiableAt ℝ (halfLogDeriv X) a :=
  ((contDiff_infty_iff_deriv.1 (contDiff_sqOff hX)).2.differentiable (by simp) a).div
    ((contDiff_sqOff hX).differentiable (by simp) a |>.const_mul 2) (mul_ne_zero two_ne_zero ha)

theorem differentiableAt_deriv (hY : ContDiff ℝ ∞ Y) (a : ℝ) : DifferentiableAt ℝ (deriv Y) a :=
  (contDiff_infty_iff_deriv.1 hY).2.differentiable (by simp) a

/-- The bad pairs that come from one chart form a null set. -/
theorem volume_chartMap_image (hX : ContDiff ℝ ∞ X) (hpos : ∀ a, 0 < X a) (hY : ContDiff ℝ ∞ Y)
    (hZ : ContDiff ℝ ∞ Z) :
    volume (chartMap X Y Z '' chartSet X Y Z) = 0 := by
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fderiv ℝ (chartMap X Y Z)) (fun x hx => ?_) (fun x hx => ?_)
  all_goals
    obtain ⟨ha, hne, hd⟩ := hx
    have hL := (differentiableAt_halfLogDeriv hX (sqOff_pos hpos ha).ne').comp x
      differentiableAt_fst
    have hY' := (differentiableAt_deriv hY x.1).comp x differentiableAt_fst
    have hZ' := (differentiableAt_deriv hZ x.1).comp x differentiableAt_fst
    have hF : DifferentiableAt ℝ (chartMap X Y Z) x := by
      unfold chartMap
      simp only [div_eq_mul_inv]
      exact ((hL.fun_add (differentiableAt_snd.fun_mul hZ')).fun_neg.fun_mul
        (hY'.fun_inv hne)).prodMk differentiableAt_snd
  · exact hF.hasFDerivAt.hasFDerivWithinAt
  · obtain ⟨a, c⟩ := x
    have hline : HasDerivAt (fun t : ℝ => (t, c)) ((1 : ℝ), (0 : ℝ)) a :=
      (hasDerivAt_id a).prodMk (hasDerivAt_const a c)
    have hcomp := hF.hasFDerivAt.comp_hasDerivAt a hline
    have hβ : DifferentiableAt ℝ (fun t => -(halfLogDeriv X t + c * deriv Z t) / deriv Y t) a :=
      ((differentiableAt_halfLogDeriv hX (sqOff_pos hpos ha).ne').fun_add
        ((differentiableAt_deriv hZ a).const_mul c)).fun_neg.fun_div
          (differentiableAt_deriv hY a) hne
    have hdir : HasDerivAt (chartMap X Y Z ∘ fun t : ℝ => (t, c)) (0, 0) a :=
      (hβ.hasDerivAt.congr_deriv hd).prodMk (hasDerivAt_const a c)
    have hker : fderiv ℝ (chartMap X Y Z) (a, c) (1, 0) = 0 := hcomp.unique hdir
    by_contra hdet
    have := ((fderiv ℝ (chartMap X Y Z) (a, c)).toLinearMap.equivOfDetNeZero hdet).injective
      (show fderiv ℝ (chartMap X Y Z) (a, c) (1, 0) = fderiv ℝ (chartMap X Y Z) (a, c) 0 by
        rw [hker, map_zero])
    simpa using congrArg Prod.fst this

/-- The pair solves the chart equations when the perturbed function has a degenerate critical
point. -/
theorem mem_image_chartSet (hX : ContDiff ℝ ∞ X) (hpos : ∀ a, 0 < X a) (hY : ContDiff ℝ ∞ Y)
    (hZ : ContDiff ℝ ∞ Z) {a b c : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hne : deriv Y a ≠ 0)
    (h0 : halfLogDeriv X a + b * deriv Y a + c * deriv Z a = 0)
    (h1 : deriv (halfLogDeriv X) a + b * deriv (deriv Y) a + c * deriv (deriv Z) a = 0) :
    (b, c) ∈ chartMap X Y Z '' chartSet X Y Z := by
  refine ⟨(a, c), ⟨ha, hne, ?_⟩, ?_⟩
  · have h := (((differentiableAt_halfLogDeriv hX (sqOff_pos hpos ha).ne').hasDerivAt.fun_add
      ((differentiableAt_deriv hZ a).hasDerivAt.const_mul c)).fun_neg.fun_div
        (differentiableAt_deriv hY a).hasDerivAt hne).deriv
    rw [h, div_eq_zero_iff]
    left
    linear_combination (-deriv Y a) * h1 + deriv (deriv Y) a * h0
  · refine Prod.ext ?_ rfl
    show -(halfLogDeriv X a + c * deriv Z a) / deriv Y a = b
    rw [div_eq_iff hne]
    linear_combination -h0

/-- **Morse after a twist.**  Some factor `exp (β Y + γ Z)` makes the squared distance from the
plane of symmetry a Morse function on `[-1, 1]`. -/
theorem exists_morse_twist (hX : ContDiff ℝ ∞ X) (hpos : ∀ a, 0 < X a) (hY : ContDiff ℝ ∞ Y)
    (hZ : ContDiff ℝ ∞ Z)
    (hreg : ∀ a, |a| ≤ 1 → deriv Y a = 0 → deriv Z a = 0 →
      X a * a - deriv X a * (1 - a ^ 2) ≠ 0) :
    ∃ b c : ℝ, ∀ a ∈ Icc (-1 : ℝ) 1,
      deriv (sqOff fun t => X t * Real.exp (b * Y t + c * Z t)) a ≠ 0 ∨
        deriv (deriv (sqOff fun t => X t * Real.exp (b * Y t + c * Z t))) a ≠ 0 := by
  have hswap : volume (Prod.swap '' (chartMap X Z Y '' chartSet X Z Y) : Set (ℝ × ℝ)) = 0 := by
    rw [image_swap_eq_preimage_swap]
    exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).quasiMeasurePreserving.preimage_null
        (volume_chartMap_image hX hpos hZ hY)
  obtain ⟨⟨b, c⟩, hq⟩ : (chartMap X Y Z '' chartSet X Y Z ∪
      Prod.swap '' (chartMap X Z Y '' chartSet X Z Y))ᶜ.Nonempty := by
    refine nonempty_compl.2 fun h => (isOpen_univ (X := ℝ × ℝ)).measure_ne_zero volume
      univ_nonempty ?_
    rw [← h]
    exact measure_union_null (volume_chartMap_image hX hpos hY hZ) hswap
  refine ⟨b, c, fun a ha => ?_⟩
  set E : ℝ → ℝ := fun t => Real.exp (2 * (b * Y t + c * Z t)) with hE
  have hM := contDiff_sqOff hX
  have hmeq : (sqOff fun t => X t * Real.exp (b * Y t + c * Z t)) = fun t => E t * sqOff X t := by
    funext t
    simp only [E, sqOff]
    rw [show Real.exp (2 * (b * Y t + c * Z t)) = Real.exp (b * Y t + c * Z t) ^ 2 by
      rw [sq, ← Real.exp_add, two_mul]]
    ring
  have hEd : ∀ t, HasDerivAt E (E t * (2 * (b * deriv Y t + c * deriv Z t))) t := fun t =>
    ((((hY.differentiable (by simp) t).hasDerivAt.const_mul b).fun_add
      ((hZ.differentiable (by simp) t).hasDerivAt.const_mul c)).const_mul 2).exp
  have hm : ∀ t, deriv (fun t => E t * sqOff X t) t =
      E t * (2 * (b * deriv Y t + c * deriv Z t)) * sqOff X t + E t * deriv (sqOff X) t := fun t =>
    ((hEd t).fun_mul (hM.differentiable (by simp) t).hasDerivAt).deriv
  rw [hmeq]
  rcases ha.1.eq_or_lt with h | hlt
  · subst h
    left
    rw [hm, (hasDerivAt_sqOff hX _).deriv]
    have h1 := hpos (-1)
    have h2 : 0 < E (-1) := Real.exp_pos _
    simp [sqOff, h1.ne', h2.ne']
  rcases ha.2.eq_or_lt with h | hgt
  · subst h
    left
    rw [hm, (hasDerivAt_sqOff hX _).deriv]
    have h1 := hpos 1
    have h2 : 0 < E 1 := Real.exp_pos _
    simp [sqOff, h1.ne', h2.ne']
  by_contra hcon
  push Not at hcon
  obtain ⟨hd1, hd2⟩ := hcon
  have hI : a ∈ Ioo (-1 : ℝ) 1 := ⟨hlt, hgt⟩
  have hMpos := sqOff_pos hpos hI
  set g : ℝ → ℝ := fun t => halfLogDeriv X t + b * deriv Y t + c * deriv Z t with hg
  have hev : deriv (fun t => E t * sqOff X t) =ᶠ[𝓝 a] fun t => 2 * E t * sqOff X t * g t := by
    filter_upwards [isOpen_Ioo.mem_nhds hI] with t ht
    have := (sqOff_pos hpos ht).ne'
    rw [hm]
    simp only [g, halfLogDeriv]
    field_simp
    ring
  have hEpos : 0 < E a := Real.exp_pos _
  have hga : g a = 0 := by
    have := hev.eq_of_nhds
    rw [hd1] at this
    simpa [hEpos.ne', hMpos.ne'] using this.symm
  have hgd : HasDerivAt g
      (deriv (halfLogDeriv X) a + b * deriv (deriv Y) a + c * deriv (deriv Z) a) a :=
    ((differentiableAt_halfLogDeriv hX hMpos.ne').hasDerivAt.fun_add
      ((differentiableAt_deriv hY a).hasDerivAt.const_mul b)).fun_add
        ((differentiableAt_deriv hZ a).hasDerivAt.const_mul c)
  have hg1 : deriv (halfLogDeriv X) a + b * deriv (deriv Y) a + c * deriv (deriv Z) a = 0 := by
    have h := ((((hEd a).const_mul 2).fun_mul (hM.differentiable (by simp) a).hasDerivAt).fun_mul
      hgd).deriv
    rw [← hev.deriv_eq, hd2, hga, mul_zero, zero_add] at h
    simpa [hEpos.ne', hMpos.ne'] using h.symm
  simp only [mem_compl_iff, mem_union, not_or] at hq
  by_cases hy : deriv Y a = 0
  · by_cases hz : deriv Z a = 0
    · have h0 : halfLogDeriv X a = 0 := by simpa [g, hy, hz] using hga
      refine hreg a (abs_le.2 ⟨hlt.le, hgt.le⟩) hy hz ?_
      simp only [halfLogDeriv, (hasDerivAt_sqOff hX a).deriv, div_eq_zero_iff,
        mul_eq_zero, OfNat.ofNat_ne_zero, hMpos.ne', or_self, or_false] at h0
      have := hpos a
      nlinarith
    · exact hq.2 ⟨(c, b), mem_image_chartSet hX hpos hZ hY hI hz (by linear_combination hga)
        (by linear_combination hg1), rfl⟩
  · exact hq.1 (mem_image_chartSet hX hpos hY hZ hI hy hga hg1)

/-- Knots with the same points are ribbon together. -/
theorem isRibbonKnot_of_carrier_eq
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hc : K.carrier = K'.carrier) (h : IsRibbonKnot K) : IsRibbonKnot K' := by
  simp only [IsRibbonKnot, IsRibbonDisc, IsSlice.IsSurface] at h ⊢
  rwa [← hc]

/-- The dilation of the first coordinate by `exp (b y + c z)`. -/
def twist (b c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.exp (b * p 1 + c * p 2) * p 0, p 1, p 2]

theorem contDiff_twist (b c : ℝ) : ContDiff ℝ ∞ (twist b c) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [twist] <;> fun_prop

theorem twist_neg_twist (b c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    twist (-b) (-c) (twist b c p) = p := by
  ext i
  fin_cases i <;> simp [twist]
  rw [← mul_assoc, ← Real.exp_add, show -(b * p 1) + -(c * p 2) + (b * p 1 + c * p 2) = 0 by ring,
    Real.exp_zero, one_mul]

theorem twist_zero (p : EuclideanSpace ℝ (Fin 3)) : twist 0 0 p = p := by
  ext i
  fin_cases i <;> simp [twist]

/-- The dilation of the first coordinate is an isotopy of every knot. -/
theorem exists_isotopic_twist (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (b c : ℝ) :
    ∃ L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      L.IsotopicB L' ∧ ∀ t, L' 0 t = twist b c (L 0 t) := by
  have hder : ∀ (b c : ℝ) (i : Fin 1) (t : ℝ), deriv (fun t => twist b c (L i t)) t ≠ 0 := by
    intro b c i t h
    refine Link.deriv_ne_zero L i t ?_
    have h2 := (((contDiff_twist (-b) (-c)).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      t (((contDiff_twist b c).comp (Link.contDiff L i)).differentiable (by simp) t).hasDerivAt)
    simp only [Function.comp_def, twist_neg_twist] at h2
    rw [h2.deriv, h, map_zero]
  have hinj : ∀ (b c : ℝ) (i j : Fin 1) (s t : ℝ), twist b c (L i s) = twist b c (L j t) →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun b c i j s t h =>
    L.injective (Function.LeftInverse.injective (twist_neg_twist b c) h)
  set L' := Link.ofContDiff (fun i t => twist b c (L i t))
    (fun i => (contDiff_twist b c).comp (Link.contDiff L i))
    (fun i t => congrArg (twist b c) (L.periodic i t)) (hder b c) (hinj b c)
  refine ⟨L', Link.isotopic_of_curveFamily L L' (fun u i t => twist (u * b) (u * c) (L i t))
    (fun i => ?_) (fun u _ i t => congrArg _ (L.periodic i t)) (fun u _ => hder _ _)
    (fun u _ => hinj _ _)
    (fun i t => by simp [twist_zero]) (fun i t => by rw [one_mul, one_mul]; rfl), fun t => rfl⟩
  have hL : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => L i p.2 j := fun j =>
    (contDiff_euclidean.1 (Link.contDiff L i) j).comp contDiff_snd
  have h0 := hL 0
  have h1 := hL 1
  have h2 := hL 2
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [twist] <;> fun_prop

/-- A symmetric knot with profile `(X, Y, Z)` whose squared distance from the plane of symmetry is
Morse is ribbon. -/
theorem isRibbonKnot_toSphere_of_profile (hX : ContDiff ℝ ∞ X) (hpos : ∀ a, 0 < X a)
    (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : ∀ t, L 0 t = !₂[X (Real.sin t) * Real.cos t, Y (Real.sin t), Z (Real.sin t)])
    (hm : ∀ a ∈ Icc (-1 : ℝ) 1,
      deriv (sqOff X) a ≠ 0 ∨ deriv (deriv (sqOff X)) a ≠ 0) :
    IsRibbonKnot L.toSphere := by
  -- the same points, run through with the cosine as parameter of the profile
  set σ : ℝ → ℝ := fun s => Real.pi / 2 - s
  have hσd : ∀ (i : Fin 1) (s : ℝ), deriv (fun s => L i (σ s)) s ≠ 0 := fun i s => by
    simp only [σ]
    rw [deriv_comp_const_sub]
    exact neg_ne_zero.2 (Link.deriv_ne_zero L i _)
  set K₂ := Link.ofContDiff (fun i s => L i (σ s))
    (fun i => (Link.contDiff L i).comp (contDiff_const.sub contDiff_id))
    (fun i s => by
      show L i (Real.pi / 2 - (s + 2 * Real.pi)) = L i (Real.pi / 2 - s)
      rw [← sub_sub]
      exact (L.periodic i).sub_eq _)
    hσd (fun i j s t h => by
      obtain ⟨hij, k, hk⟩ := L.injective h
      refine ⟨hij, -k, ?_⟩
      push_cast
      simp only [σ] at hk
      linarith) with hK₂
  set P : ℝ → EuclideanSpace ℝ (Fin 3) := fun a => !₂[X a, Y a, Z a]
  have hP : ContDiff ℝ ∞ P := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simpa [P] using ‹_›
  have hoff : RibbonSpun.offPlane P = sqOff X := by
    funext a
    simp [RibbonSpun.offPlane, sqOff, P]
  obtain ⟨K', S, hiso, hS⟩ := exists_small_spunDisc (P := P) (r := 2) (K := K₂) one_lt_two
    hP.contDiffOn (fun a _ => by simpa [P] using hpos a)
    (fun s => by
      show L 0 (σ s) = _
      simp [hL, σ, P, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub])
    (by rwa [hoff])
  have h₂ : IsRibbonKnot K₂.toSphere :=
    IsRibbonKnot.of_isotopicB ⟨S, hS⟩ (Link.isotopic_toSphere_iff.2 hiso.symm)
  refine isRibbonKnot_of_carrier_eq ?_ h₂
  ext x
  simp only [Link.mem_carrier, Link.toSphere_apply]
  refine ⟨fun ⟨i, s, h⟩ => ⟨i, σ s, h⟩, fun ⟨i, t, h⟩ => ⟨i, σ t, ?_⟩⟩
  show stereoInv (L i (σ (σ t))) = x
  simpa [σ] using h

/-- **The conjecture for the sums of a knot with its reversed mirror image**: every such sum is
ribbon. -/
theorem isRibbonKnot_toSphere_of_isConnectedSum_mirror_reverse
    {K S : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K K.mirror.reverse S) : IsRibbonKnot S.toSphere := by
  obtain ⟨k, b₁, b₂, r₀, hk, hb₁, hb, hb₂, hr₀, hr₁, hstd, hslab⟩ := exists_isotopic_topStandard K
  obtain ⟨X, Y, Z, hA, key⟩ := Annulus.exists_spinArc k hb₁ hb hb₂ hr₀ hr₁ hstd hslab
  obtain ⟨S₀, hsum, hform⟩ := exists_isSumPosition_of_topStandard k hb₁ hb hb₂ hstd hslab key
  have hS₀ := (IsConnectedSum.of_isSumPosition hsum).congr hk
    ((SliceSum.reflect_isotopic k).trans hk.mirror.reverse) (Link.IsotopicB.refl S₀)
  obtain ⟨b, c, hm⟩ := exists_morse_twist hA.smoothΞ hA.pos hA.smoothY hA.smoothZ hA.reg
  obtain ⟨S₁, hiso, hS₁⟩ := exists_isotopic_twist S₀ b c
  have h₁ : IsRibbonKnot S₁.toSphere := by
    refine isRibbonKnot_toSphere_of_profile
      (hA.smoothΞ.mul (Real.contDiff_exp.comp
        ((contDiff_const.mul hA.smoothY).add (contDiff_const.mul hA.smoothZ))))
      (fun a => mul_pos (hA.pos a) (Real.exp_pos _)) hA.smoothY hA.smoothZ (fun t => ?_) hm
    rw [hS₁, hform]
    simp [twist]
    ring
  exact h₁.of_isotopicB (Link.isotopic_toSphere_iff.2 (hiso.symm.trans (hS₀.isotopic h)))

end ConjectureProofs.SliceRibbon
