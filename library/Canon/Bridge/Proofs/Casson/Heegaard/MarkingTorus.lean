/-
The punctured torus decides the sense of the product of the commutators.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingPuncture
import Canon.Lemmas.FundamentalGroup.PuncturedTorus
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Standard
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnNielsenBaer
import Canon.Other.Proofs.Lemmas.Topology.PuncturedDiscRetraction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The sense of the commutator word on the torus

In the torus less the point `(1, 1)`, let a homomorphism from the free group on pairs send the
first pair, after inclusion in the torus, to the two coordinate circles and all other pairs to the
identity. The word of the surface then does not go to a loop that runs once counterclockwise about
the puncture: in the Heisenberg group the commutator of the two circles is central and is not its
own inverse.

## Main definitions

* `Bridge.pinch`: a map of degree one of the circle to itself which squares near `-1`, up to the
  half turn, and is constant on the right half.
* `Bridge.torusPlane`: the plane about `(1, 1)` with the tangents of the half angles as
  coordinates.

## Main results

* `Bridge.homotopic_pinch`
* `Bridge.not_representsLoop_torusPlane`
-/

noncomputable section

open Set Filter Topology Metric Function Matrix
open scoped unitInterval ComplexConjugate commutatorElement
open FundamentalGroup (RepresentsLoop puncturedTorus)

namespace Bridge

/-- A point `z` of the circle turned by half a turn and then on by the angle whose sine is that of
`-z`. -/
def pinch : C(Circle, Circle) :=
  ⟨fun w => Circle.exp Real.pi * w *
    Circle.exp (Real.arcsin ((Circle.exp Real.pi * w : Circle) : ℂ).im), by fun_prop⟩

/-- Half a turn takes a point to its negative. -/
theorem coe_exp_pi_mul (w : Circle) : ((Circle.exp Real.pi * w : Circle) : ℂ) = -(w : ℂ) := by
  simp [Circle.coe_exp, Complex.exp_pi_mul_I]

/-- Twice half a turn is a whole turn. -/
theorem exp_pi_mul_exp_pi : Circle.exp Real.pi * Circle.exp Real.pi = 1 :=
  Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])

/-- A point of the circle is the turn by the angle of its sine, if that is right of the axis. -/
theorem exp_arcsin_im {z : Circle} (hz : 0 ≤ (z : ℂ).re) :
    Circle.exp (Real.arcsin (z : ℂ).im) = z := by
  have h := Circle.re_sq_add_im_sq z
  refine Circle.ext (Complex.ext ?_ ?_)
  · rw [Circle.re_exp, Real.cos_arcsin, ← h, add_sub_cancel_right, Real.sqrt_sq hz]
  · rw [Circle.im_exp, Real.sin_arcsin (by nlinarith [sq_nonneg (z : ℂ).re])
      (by nlinarith [sq_nonneg (z : ℂ).re])]

/-- The right half goes to `-1`. -/
theorem pinch_eq_of_re_nonneg {w : Circle} (hw : 0 ≤ (w : ℂ).re) :
    pinch w = Circle.exp Real.pi := by
  show Circle.exp Real.pi * w * Circle.exp (Real.arcsin _) = _
  rw [coe_exp_pi_mul, Complex.neg_im, Real.arcsin_neg, Circle.exp_neg, exp_arcsin_im hw,
    mul_inv_cancel_right]

/-- Only `-1` goes to `1`. -/
theorem pinch_eq_one_iff {w : Circle} : pinch w = 1 ↔ w = Circle.exp Real.pi := by
  set z := Circle.exp Real.pi * w with hz
  have hpinch : pinch w = z * Circle.exp (Real.arcsin (z : ℂ).im) := rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hpinch, mul_eq_one_iff_eq_inv, ← Circle.exp_neg] at h
    have him : (z : ℂ).im = 0 := by
      have h1 := congrArg (fun u : Circle => (u : ℂ).im) h
      rw [Circle.im_exp, Real.sin_neg, Real.sin_arcsin
        (by nlinarith [Circle.re_sq_add_im_sq z]) (by nlinarith [Circle.re_sq_add_im_sq z])] at h1
      linarith
    rw [him, Real.arcsin_zero, neg_zero, Circle.exp_zero, hz] at h
    rw [← one_mul w, ← exp_pi_mul_exp_pi, mul_assoc, h, mul_one]
  · rw [hpinch, hz, h, exp_pi_mul_exp_pi, Circle.coe_one, Complex.one_im, Real.arcsin_zero,
      Circle.exp_zero, mul_one]

/-- The chart about `-1` by the tangent of the angle goes to that about `1` by the tangent of the
half angle. -/
theorem pinch_exp_pi_add_arctan (x : ℝ) :
    pinch (Circle.exp (Real.pi + Real.arctan x)) = Circle.ofTan x := by
  have hθ : Circle.exp Real.pi * Circle.exp (Real.pi + Real.arctan x) =
      Circle.exp (Real.arctan x) := by
    rw [Circle.exp_add, ← mul_assoc, exp_pi_mul_exp_pi, one_mul]
  show Circle.exp Real.pi * _ * Circle.exp (Real.arcsin _) = _
  rw [hθ, Circle.im_exp, Real.arcsin_sin (Real.neg_pi_div_two_lt_arctan x).le
    (Real.arctan_lt_pi_div_two x).le, ← Circle.exp_add]
  have h : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hs := Real.mul_self_sqrt h.le
  refine Circle.ext (Complex.ext ?_ ?_)
  · rw [Circle.re_exp, Circle.re_ofTan, Real.cos_add, Real.cos_arctan, Real.sin_arctan]
    field_simp
    nlinarith
  · rw [Circle.im_exp, Circle.im_ofTan, Real.sin_add, Real.cos_arctan, Real.sin_arctan]
    field_simp
    rw [Real.sq_sqrt h.le]
    ring

/-- The map is homotopic to the identity, so that the circle from `-1` is carried to a loop
homotopic to the circle from `-1`. -/
theorem homotopic_pinch : (pinch.comp ⟨fun z => Circle.exp Real.pi * z, by fun_prop⟩).Homotopic
    (⟨fun z => Circle.exp Real.pi * z, by fun_prop⟩ : C(Circle, Circle)) := by
  refine ⟨{
    toFun := fun p => Circle.exp ((1 - (p.1 : ℝ)) * Real.arcsin (p.2 : ℂ).im + p.1 * Real.pi) * p.2
    continuous_toFun := by fun_prop
    map_zero_left := fun z => ?_
    map_one_left := fun z => ?_ }⟩
  · show Circle.exp _ * z = Circle.exp Real.pi * (Circle.exp Real.pi * z) *
      Circle.exp (Real.arcsin ((Circle.exp Real.pi * (Circle.exp Real.pi * z) : Circle) : ℂ).im)
    rw [← mul_assoc, exp_pi_mul_exp_pi, one_mul, mul_comm z]
    simp
  · show Circle.exp _ * z = Circle.exp Real.pi * z
    simp

/-- The plane about `(1, 1)` in the torus, by the tangents of the half angles. -/
def torusPlane (z : ℂ) : Circle × Circle :=
  (Circle.ofTan z.re, Circle.ofTan z.im)

/-- The chart by the tangent of the half angle is an open embedding of the line. -/
theorem isOpenEmbedding_ofTan : IsOpenEmbedding Circle.ofTan := by
  have hgt : ∀ x, -1 < ((Circle.ofTan x : Circle) : ℂ).re := fun x => by
    have h : (0 : ℝ) < 1 + x ^ 2 := by positivity
    rw [Circle.re_ofTan, lt_div_iff₀ h]
    linarith
  let e : OpenPartialHomeomorph ℝ Circle :=
    { toFun := Circle.ofTan
      invFun := Circle.tanHalf
      source := univ
      target := {a | -1 < (a : ℂ).re}
      map_source' := fun x _ => hgt x
      map_target' := fun _ _ => trivial
      left_inv' := fun x _ => by
        have h : (0 : ℝ) < 1 + x ^ 2 := by positivity
        rw [Circle.tanHalf, Circle.re_ofTan, Circle.im_ofTan]
        field_simp
        ring
      right_inv' := fun a ha => Circle.ofTan_tanHalf ha
      open_source := isOpen_univ
      open_target := isOpen_lt continuous_const (by fun_prop)
      continuousOn_toFun := Circle.continuous_ofTan.continuousOn
      continuousOn_invFun := Circle.continuousOn_tanHalf }
  exact e.isOpenEmbedding rfl

/-- It is an open embedding. -/
theorem isOpenEmbedding_torusPlane : IsOpenEmbedding torusPlane :=
  (isOpenEmbedding_ofTan.prodMap isOpenEmbedding_ofTan).comp
    Complex.equivRealProdCLM.toHomeomorph.isOpenEmbedding

/-- Its centre is `(1, 1)`. -/
theorem torusPlane_conj_zero : (torusPlane ∘ conj) 0 = (1 : Circle × Circle) := by
  have : Circle.ofTan 0 = 1 := Circle.ext (Complex.ext (by simp [Circle.re_ofTan])
    (by simp [Circle.im_ofTan]))
  simp [torusPlane, this, Prod.mk_one_one]

/-- The punctured torus is the complement of the unit disc of the plane after conjugation. -/
theorem puncturedTorus_eq : puncturedTorus = ((torusPlane ∘ conj) '' ball 0 1)ᶜ := by
  ext ⟨a, b⟩
  rw [mem_compl_iff]
  constructor
  · rintro hp ⟨z, hz, he⟩
    simp only [Function.comp_apply, torusPlane, Complex.conj_re, Complex.conj_im] at he
    rw [← he, FundamentalGroup.ofTan_mem_puncturedTorus_iff, neg_sq] at hp
    have := mem_ball_zero_iff.1 hz
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' one_pos] at this
    linarith
  · intro hp
    rcases eq_or_lt_of_le (Circle.re_mem_Icc a).1 with ha | ha
    · show (1 + 3 * (a : ℂ).re) * (1 + 3 * (b : ℂ).re) ≤ 4
      rw [← ha]
      linarith [(Circle.re_mem_Icc b).1]
    rcases eq_or_lt_of_le (Circle.re_mem_Icc b).1 with hb | hb
    · show (1 + 3 * (a : ℂ).re) * (1 + 3 * (b : ℂ).re) ≤ 4
      rw [← hb]
      linarith [(Circle.re_mem_Icc a).1]
    rw [← Circle.ofTan_tanHalf ha, ← Circle.ofTan_tanHalf hb,
      FundamentalGroup.ofTan_mem_puncturedTorus_iff]
    by_contra hlt
    refine hp ⟨⟨Circle.tanHalf a, -Circle.tanHalf b⟩, mem_ball_zero_iff.2 ?_, ?_⟩
    · rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' one_pos]
      simpa using lt_of_not_ge hlt
    · simp [torusPlane, Circle.ofTan_tanHalf ha, Circle.ofTan_tanHalf hb]

/-- Half a turn in both coordinates is not `(1, 1)`. -/
theorem exp_pi_ne_one : ((Circle.exp Real.pi, Circle.exp Real.pi) : Circle × Circle) ≠ 1 :=
  fun h => Circle.exp_pi_ne_one (Prod.ext_iff.1 h).1

/-- Two loops in the torus that represent one free loop are the same element. -/
theorem torus_eq_of_representsLoop {p : Circle × Circle}
    {u v : FundamentalGroup (Circle × Circle) p}
    {γ : C(Circle, Circle × Circle)} (hu : RepresentsLoop u γ) (hv : RepresentsLoop v γ) :
    u = v := by
  obtain ⟨a, rfl⟩ := isConj_iff.1 (hu.isConj hv)
  refine (FundamentalGroup.torusEquiv p.1 p.2).injective ?_
  rw [map_mul, map_mul, map_inv, mul_comm _ (FundamentalGroup.torusEquiv p.1 p.2 u),
    mul_inv_cancel_right]

/-- The inclusion of the torus less `(1, 1)`. -/
def torusIncl : C(({1}ᶜ : Set (Circle × Circle)), Circle × Circle) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The base point. -/
def torusPoint : ({1}ᶜ : Set (Circle × Circle)) :=
  ⟨(Circle.exp Real.pi, Circle.exp Real.pi), exp_pi_ne_one⟩

/-- The torus is a surface. -/
theorem hasPlaneCharts_torus : Canon.HasPlaneCharts (Circle × Circle) := fun p => by
  let f : ℂ → Circle × Circle := fun z => p * torusPlane z
  have hf : IsOpenEmbedding f :=
    (Homeomorph.mulLeft p).isOpenEmbedding.comp isOpenEmbedding_torusPlane
  refine ⟨(hf.toOpenPartialHomeomorph f).symm, ?_⟩
  rw [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
  refine ⟨0, ?_⟩
  show p * torusPlane 0 = p
  rw [show torusPlane 0 = (torusPlane ∘ conj) 0 by simp, torusPlane_conj_zero, mul_one]

/-- The torus less a point is path connected. -/
theorem pathConnectedSpace_compl_torus :
    PathConnectedSpace ({1}ᶜ : Set (Circle × Circle)) := by
  have := hasPlaneCharts_torus.locallyPathConnectedSpace
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  obtain ⟨e, he⟩ := hasPlaneCharts_torus 1
  refine isPathConnected_iff_pathConnectedSpace.1
    (Canon.isPathConnected_compl_point_and_surjective
      ⟨e.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph,
        by simpa using he⟩).1

/-- The punctured torus into the torus less the centre of the disc. -/
def puncturedToTorus : C(puncturedTorus, ({1}ᶜ : Set (Circle × Circle))) :=
  ⟨fun x => ⟨x, fun h => (puncturedTorus_eq ▸ x.2 :
      (x : Circle × Circle) ∈ ((torusPlane ∘ conj) '' ball 0 1)ᶜ)
    ⟨0, mem_ball_self one_pos, torusPlane_conj_zero.trans (mem_singleton_iff.1 h).symm⟩⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- It is bijective on fundamental groups. -/
theorem bijective_map_puncturedToTorus {x : puncturedTorus} :
    Bijective (FundamentalGroup.map puncturedToTorus x) := by
  let e := Homeomorph.setCongr puncturedTorus_eq
  let e' : ({(torusPlane ∘ conj) 0}ᶜ : Set (Circle × Circle)) ≃ₜ
      ({1}ᶜ : Set (Circle × Circle)) :=
    Homeomorph.setCongr (by rw [torusPlane_conj_zero])
  let k := Canon.complBallToPunctured (torusPlane ∘ conj)
  have hb := (Canon.fundamentalGroup_map_bijective_of_homeomorph e' (k (e x))).comp
    ((Canon.bijective_map_compl_image_ball
      (isOpenEmbedding_torusPlane.comp Complex.conjLIE.toHomeomorph.isOpenEmbedding) (e x)).comp
      (Canon.fundamentalGroup_map_bijective_of_homeomorph e x))
  refine (congrArg Bijective (funext fun z => ?_)).mp hb
  exact ((Canon.fundamentalGroup_map_comp ⟨e', e'.continuous⟩ (k.comp ⟨e, e.continuous⟩) z).trans
    (congrArg _ (Canon.fundamentalGroup_map_comp k ⟨e, e.continuous⟩ z))).symm

/-- The first matrix of the Heisenberg group of order twenty-seven. -/
def heisenbergX : (Matrix (Fin 3) (Fin 3) (ZMod 3))ˣ :=
  ⟨!![1, 1, 0; 0, 1, 0; 0, 0, 1], !![1, 2, 0; 0, 1, 0; 0, 0, 1], by decide, by decide⟩

/-- The second matrix of the Heisenberg group of order twenty-seven. -/
def heisenbergY : (Matrix (Fin 3) (Fin 3) (ZMod 3))ˣ :=
  ⟨!![1, 0, 0; 0, 1, 1; 0, 0, 1], !![1, 0, 0; 0, 1, 2; 0, 0, 1], by decide, by decide⟩

/-- A central factor does not change a commutator. -/
theorem commutatorElement_mul_zpow {G : Type*} [Group G] {a b z : G} (ha : Commute z a)
    (hb : Commute z b) (m n : ℤ) : ⁅a * z ^ m, b * z ^ n⁆ = ⁅a, b⁆ := by
  have h1 : Commute (z ^ m) (b * z ^ n) :=
    (hb.zpow_left m).mul_right ((Commute.refl z).zpow_zpow m n)
  have h2 : Commute (z ^ n) a⁻¹ := (ha.zpow_left n).inv_right
  rw [commutatorElement_def, commutatorElement_def, _root_.mul_inv_rev, _root_.mul_inv_rev,
    mul_assoc a (z ^ m), h1.eq]
  calc a * (b * z ^ n * z ^ m) * ((z ^ m)⁻¹ * a⁻¹) * ((z ^ n)⁻¹ * b⁻¹)
      = a * b * (z ^ n * a⁻¹) * ((z ^ n)⁻¹ * b⁻¹) := by group
    _ = a * b * (a⁻¹ * z ^ n) * ((z ^ n)⁻¹ * b⁻¹) := by rw [h2.eq]
    _ = a * b * a⁻¹ * b⁻¹ := by group

variable {g : ℕ}

/-- Where the first pair goes to the two coordinate circles and the others to the identity, the
word of the surface does not go to the circle of the plane about the puncture. -/
theorem not_representsLoop_torusPlane (hg : 0 < g)
    (h0 : torusPlane 0 = (1 : Circle × Circle))
    (χ : FreeGroup (Fin g × Fin 2) →* FundamentalGroup ({1}ᶜ : Set (Circle × Circle)) torusPoint)
    (hA : RepresentsLoop (FundamentalGroup.map torusIncl _ (χ (FreeGroup.of (⟨0, hg⟩, 0))))
      ⟨fun z => (Circle.exp Real.pi * z, Circle.exp Real.pi), by fun_prop⟩)
    (hB : RepresentsLoop (FundamentalGroup.map torusIncl _ (χ (FreeGroup.of (⟨0, hg⟩, 1))))
      ⟨fun z => (Circle.exp Real.pi, Circle.exp Real.pi * z), by fun_prop⟩)
    (hrest : ∀ i : Fin g, (i : ℕ) ≠ 0 → ∀ k,
      FundamentalGroup.map torusIncl _ (χ (FreeGroup.of (i, k))) = 1) :
    ¬ RepresentsLoop (χ (Canon.SurfaceWord.orientableWord g))
      (planeCircle isOpenEmbedding_torusPlane h0) := by
  intro hR
  obtain ⟨c, hc0, hc1, hcb⟩ := FundamentalGroup.exists_freeGroupBasis_puncturedTorus
  -- carry the basis into the torus less the centre
  let x₀ := puncturedToTorus
    (FundamentalGroup.holedTorusLoopFst FundamentalGroup.mem_puncturedTorus_left 1)
  have hconj : IsOpenEmbedding (torusPlane ∘ conj) :=
    isOpenEmbedding_torusPlane.comp Complex.conjLIE.toHomeomorph.isOpenEmbedding
  let Ψ := c.repr.symm.trans (MulEquiv.ofBijective _ bijective_map_puncturedToTorus)
  have hΨ : ∀ k, Ψ (FreeGroup.of k) = FundamentalGroup.map puncturedToTorus _ (c k) := fun k => by
    show FundamentalGroup.map puncturedToTorus _ (c.repr.symm (FreeGroup.of k)) = _
    rw [← c.repr_apply_coe k, MulEquiv.symm_apply_apply]
  have hx : x₀ = torusPoint := Subtype.ext (Prod.ext (mul_one _) (mul_one _))
  -- both homomorphisms at the one base point
  obtain ⟨χ', hχ⟩ : ∃ χ' : FreeGroup (Fin g × Fin 2) →*
      FundamentalGroup ({1}ᶜ : Set (Circle × Circle)) x₀,
      RepresentsLoop (χ' (Canon.SurfaceWord.orientableWord g))
          (planeCircle isOpenEmbedding_torusPlane h0) ∧
        RepresentsLoop (FundamentalGroup.map torusIncl _ (χ' (FreeGroup.of (⟨0, hg⟩, 0))))
          ⟨fun z => (Circle.exp Real.pi * z, Circle.exp Real.pi), by fun_prop⟩ ∧
        RepresentsLoop (FundamentalGroup.map torusIncl _ (χ' (FreeGroup.of (⟨0, hg⟩, 1))))
          ⟨fun z => (Circle.exp Real.pi, Circle.exp Real.pi * z), by fun_prop⟩ ∧
        ∀ i : Fin g, (i : ℕ) ≠ 0 → ∀ k,
          FundamentalGroup.map torusIncl _ (χ' (FreeGroup.of (i, k))) = 1 := by
    rw [hx]; exact ⟨χ, hR, hA, hB, hrest⟩
  obtain ⟨hR', hA', hB', hrest'⟩ := hχ
  set G := (Matrix (Fin 3) (Fin 3) (ZMod 3))ˣ
  set F : FreeGroup (Fin 2) →* G := FreeGroup.lift ![heisenbergX, heisenbergY]
  set ρ := F.comp Ψ.symm.toMonoidHom
  set z := ⁅heisenbergX, heisenbergY⁆
  have hz2 : z * z ≠ 1 := by decide
  have hzX : Commute z heisenbergX := (by decide : z * heisenbergX = heisenbergX * z)
  have hzY : Commute z heisenbergY := (by decide : z * heisenbergY = heisenbergY * z)
  have hzc : ∀ w, Commute z (ρ w) := by
    intro w
    show Commute z (F (Ψ.symm w))
    induction Ψ.symm w using FreeGroup.induction_on with
    | C1 => simp
    | of k => fin_cases k <;> simp [F, hzX, hzY]
    | inv_of k h => rw [map_inv]; exact h.inv_right
    | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
  -- the circle after conjugation is the commutator
  set u := ⁅Ψ (FreeGroup.of 0), Ψ (FreeGroup.of 1)⁆
  have hρ : ∀ k, ρ (Ψ (FreeGroup.of k)) = ![heisenbergX, heisenbergY] k := fun k => by
    simp [ρ, F]
  have hρu : ρ u = z := by
    simp only [u, map_commutatorElement, hρ]
    rfl
  have hu : RepresentsLoop u (planeCircle hconj torusPlane_conj_zero) := by
    have h := hcb.map puncturedToTorus
    rw [show u = FundamentalGroup.map puncturedToTorus _ (c 0 * c 1 * (c 0)⁻¹ * (c 1)⁻¹) by
      simp only [u, hΨ, map_mul, map_inv, commutatorElement_def]]
    refine (congrArg (RepresentsLoop _) ?_).mp h
    exact ContinuousMap.ext fun z => Subtype.ext (Prod.ext rfl rfl)
  have hu' : RepresentsLoop u⁻¹ (planeCircle isOpenEmbedding_torusPlane h0) := by
    refine hu.inv fun z => Subtype.ext ?_
    show torusPlane (z : ℂ) = torusPlane (conj ((z⁻¹ : Circle) : ℂ))
    rw [Circle.coe_inv_eq_conj, Complex.conj_conj]
  have hRz : ρ (χ' (Canon.SurfaceWord.orientableWord g)) = z⁻¹ := by
    obtain ⟨a, ha⟩ := isConj_iff.1 (hu'.isConj hR')
    rw [← ha, map_mul, map_mul, map_inv, map_inv, hρu, ← ((hzc a).inv_left).eq,
      mul_inv_cancel_right]
  -- what dies in the torus goes into the centre
  have hkerz : ∀ w, FundamentalGroup.map torusIncl x₀ w = 1 → ρ w ∈ Subgroup.zpowers z := by
    intro w hw
    have := pathConnectedSpace_compl_torus
    have hk : w ∈ Subgroup.normalClosure {u} := by
      rw [← ker_map_compl_eq_normalClosure hasPlaneCharts_torus hconj torusPlane_conj_zero hu]
      exact hw
    have hle : Subgroup.normalClosure {u} ≤ (Subgroup.zpowers z).comap ρ := by
      have : ((Subgroup.zpowers z).comap ρ).Normal := ⟨fun v hv b => by
        rw [Subgroup.mem_comap] at hv ⊢
        obtain ⟨n, hn⟩ := hv
        refine ⟨n, ?_⟩
        simp only [map_mul, map_inv, ← hn]
        rw [← ((hzc b).zpow_left n).eq, mul_inv_cancel_right]⟩
      exact Subgroup.normalClosure_le_normal (singleton_subset_iff.2
        (show ρ u ∈ Subgroup.zpowers z from hρu.symm ▸ Subgroup.mem_zpowers z))
    exact hle hk
  have hclass : ∀ w v : FundamentalGroup ({1}ᶜ : Set (Circle × Circle)) x₀,
      FundamentalGroup.map torusIncl x₀ w = FundamentalGroup.map torusIncl x₀ v →
        ∃ n : ℤ, ρ w = ρ v * z ^ n := fun w v h => by
    obtain ⟨n, hn⟩ := hkerz (v⁻¹ * w) (by rw [map_mul, map_inv, h, inv_mul_cancel])
    exact ⟨n, by rw [show z ^ n = _ from hn, map_mul, map_inv, mul_inv_cancel_left]⟩
  -- the images of the generators
  have hc1' : FundamentalGroup.map torusIncl x₀ (Ψ (FreeGroup.of 1)) =
      FundamentalGroup.map torusIncl x₀ (χ' (FreeGroup.of (⟨0, hg⟩, 0))) := by
    refine torus_eq_of_representsLoop ?_ hA'
    have h := ((FundamentalGroup.representsLoop_circleClass
      (FundamentalGroup.holedTorusLoopFst FundamentalGroup.mem_puncturedTorus_left)).map
        puncturedToTorus).map
        torusIncl
    rw [hΨ, hc1]
    refine (congrArg (RepresentsLoop _) ?_).mp h
    exact ContinuousMap.ext fun z => Prod.ext rfl (mul_one _)
  have hc0' : FundamentalGroup.map torusIncl x₀ (Ψ (FreeGroup.of 0))⁻¹ =
      FundamentalGroup.map torusIncl x₀ (χ' (FreeGroup.of (⟨0, hg⟩, 1))) := by
    refine torus_eq_of_representsLoop ?_ hB'
    have h := ((FundamentalGroup.representsLoop_holedTorusClassSnd
      FundamentalGroup.mem_puncturedTorus_left FundamentalGroup.mem_puncturedTorus_right).map
        puncturedToTorus).map torusIncl
    rw [hΨ, hc0]
    simp only [map_inv, inv_inv]
    refine (congrArg (RepresentsLoop _) ?_).mp h
    exact ContinuousMap.ext fun z => Prod.ext (mul_one _) rfl
  obtain ⟨n0, hn0⟩ := hclass _ _ hc1'.symm
  obtain ⟨n1, hn1⟩ := hclass _ _ hc0'.symm
  rw [map_inv, hρ] at hn1
  rw [hρ] at hn0
  have hzero : ∀ i : Fin g, (i : ℕ) ≠ 0 → ∀ k, ∃ n : ℤ, ρ (χ' (FreeGroup.of (i, k))) = z ^ n :=
    fun i hi k => by
      obtain ⟨n, hn⟩ := hclass _ 1 (by rw [hrest' i hi k, map_one])
      exact ⟨n, by rw [hn, map_one, one_mul]⟩
  have hword : ρ (χ' (Canon.SurfaceWord.orientableWord g)) = z := by
    obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
    simp only [Canon.SurfaceWord.orientableWord, map_list_prod, List.map_ofFn, List.ofFn_succ,
      List.prod_cons, map_mul]
    rw [List.prod_eq_one (fun y hy => ?_), mul_one]
    · simp only [map_commutatorElement]
      rw [show (0 : Fin (m + 1)) = ⟨0, hg⟩ from rfl, hn0, hn1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [commutatorElement_mul_zpow hzY hzX.inv_right]
      decide
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
      obtain ⟨a, ha⟩ := hzero i.succ (by simp) 0
      obtain ⟨b, hb⟩ := hzero i.succ (by simp) 1
      simp only [Function.comp_apply, map_commutatorElement, ha, hb]
      exact commutatorElement_eq_one_iff_mul_comm.2
        ((Commute.refl z).zpow_zpow a b)
  exact hz2 (mul_eq_one_iff_eq_inv.2 (hword.symm.trans hRz))

end Bridge
