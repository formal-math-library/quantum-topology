import Canon.Other.Proofs.Knot.KnotType
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Knot.Basic
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Reparam
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Links of period `2π` and links of period one

A link `Knot.Link` of `ℝ³`, with components of period `2π`, is the same as a link `Canon.Link`,
with components of period one, after the change of parameter `t ↦ 2πt`. Under it isotopy of
parametrized links with numbered components and ambient isotopy with unnumbered components
correspond: `Knot.Link.isIsotopic_toPeriodOne` and
`Knot.Link.equivalent_of_isIsotopic_toPeriodOne`.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function

namespace Knot

namespace Link

variable {n : ℕ}

/-- The velocity of a curve after the change of parameter `t ↦ c t`. -/
theorem deriv_curve_comp_const_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (γ : ℝ → F) (c t : ℝ) :
    deriv (fun s => γ (c * s)) t = c • deriv γ (c * t) :=
  deriv_comp_mul_left c γ t

/-- A link of period `2π` as a link of period one, by the change of parameter `t ↦ 2πt`. -/
def toPeriodOne (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : Canon.Link where
  numComponents := n
  curve i t := L i (2 * π * t)
  smooth i := (L.contDiff i).comp (contDiff_const.mul contDiff_id)
  periodic i t := by
    simp only [mul_add, mul_one]
    exact L.periodic i _
  deriv_ne_zero i t := by
    rw [deriv_curve_comp_const_mul]
    exact smul_ne_zero (by positivity) (L.deriv_ne_zero i _)
  eq_imp i j s t h := by
    obtain ⟨hij, k, hk⟩ := L.injective h
    refine ⟨hij, -k, ?_⟩
    have hp : (2 * π) ≠ 0 := by positivity
    apply mul_left_cancel₀ hp
    push_cast
    linear_combination -hk

/-- The curves of a link of period one. -/
@[simp] theorem toPeriodOne_curve (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (t
    : ℝ) :
    L.toPeriodOne.curve i t = L i (2 * π * t) := rfl

/-- The components are kept. -/
@[simp] theorem toPeriodOne_numComponents (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.toPeriodOne.numComponents = n := rfl

/-- The change of parameter does not change the image of a link. -/
theorem image_toPeriodOne (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    : L.toPeriodOne.image = L.carrier := by
  have hp : Function.Surjective fun t : ℝ => 2 * π * t :=
    fun y => ⟨y / (2 * π), mul_div_cancel₀ y (by positivity)⟩
  exact iUnion_congr fun i => hp.range_comp (L i)

/-- A link of period one with `n` components as a link of period `2π`, by the change of parameter
`t ↦ t / 2π`, its components numbered by an equivalence. -/
def ofPeriodOne (M : Canon.Link) (e : Fin n ≃ Fin M.numComponents) :
    Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n :=
  ofContDiff (fun i t => M.curve (e i) ((2 * π)⁻¹ * t))
    (fun i => (M.smooth (e i)).comp (contDiff_const.mul contDiff_id))
    (fun i t => by
      simp only [mul_add]
      rw [inv_mul_cancel₀ (by positivity : (2 * π) ≠ 0)]
      exact M.periodic (e i) _)
    (fun i t => by
      rw [deriv_curve_comp_const_mul]
      exact smul_ne_zero (by positivity) (M.deriv_ne_zero (e i) _))
    fun i j s t h => by
      obtain ⟨hij, k, hk⟩ := M.eq_imp _ _ _ _ h
      refine ⟨e.injective hij, -k, ?_⟩
      field_simp at hk
      push_cast
      linear_combination -hk

/-- The curves of a link read off one of period one. -/
@[simp] theorem ofPeriodOne_apply (M : Canon.Link) (e : Fin n ≃ Fin M.numComponents) (i : Fin n)
    (t : ℝ) : ofPeriodOne M e i t = M.curve (e i) ((2 * π)⁻¹ * t) := rfl

/-- Passing to period one and back gives the same link. -/
theorem ofPeriodOne_toPeriodOne (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ofPeriodOne L.toPeriodOne (Equiv.refl _) = L := by
  refine Link.ext fun i t => ?_
  change L i (2 * π * ((2 * π)⁻¹ * t)) = L i t
  rw [mul_inv_cancel_left₀ (by positivity)]

/-- Links isotopic through a smooth family are ambient isotopic after passing to period one. -/
theorem isIsotopic_toPeriodOne {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') : L.toPeriodOne.IsIsotopic L'.toPeriodOne := by
  obtain ⟨F, hF, h0, h1⟩ := h
  refine Canon.Link.isIsotopic_of_family (H := fun i u t => F u i (2 * π * t)) (a := 0) (b := 1)
    (fun i => ?_) (fun u _ => ⟨(F u).toPeriodOne, Equiv.refl _, fun i => rfl⟩)
    (Equiv.refl _) (fun i => by subst h0; rfl) (Equiv.refl _) (fun i => by subst h1; rfl)
  have h := hF i
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiff.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))

/-- A stage of an ambient isotopy is an immersion. -/
theorem injective_mfderiv_ambientIsotopy (ψ : Canon.AmbientIsotopy) (u : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) (ψ.toFun u) x) := by
  have h₁ : HasFDerivAt (ψ.toFun u) (fderiv ℝ (ψ.toFun u) x) x :=
    ((ψ.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x).hasFDerivAt
  have h₂ : HasFDerivAt (ψ.invFun u) (fderiv ℝ (ψ.invFun u) (ψ.toFun u x)) (ψ.toFun u x) :=
    ((ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      _).hasFDerivAt
  have h₃ := h₂.comp x h₁
  rw [show ψ.invFun u ∘ ψ.toFun u = id from funext (ψ.left_inv u)] at h₃
  have h₄ := h₃.unique (hasFDerivAt_id x)
  rw [mfderiv_eq_fderiv]
  exact Function.LeftInverse.injective (g := fderiv ℝ (ψ.invFun u) (ψ.toFun u x))
    fun v => DFunLike.congr_fun h₄ v

/-- The stages of an ambient isotopy applied to a link form an isotopy of links. -/
theorem exists_isotopicB_ambientIsotopy (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (ψ : Canon.AmbientIsotopy) : ∃ L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L' ∧ ∀ i t, L' i t = ψ.toFun 1 (L i t) := by
  let F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n := fun u => L.map (ψ.toFun u)
    (ψ.smooth.comp (contDiff_const.prodMk contDiff_id)).contMDiff
    (Function.LeftInverse.injective (ψ.left_inv u)) (injective_mfderiv_ambientIsotopy ψ u)
  refine ⟨F 1, ⟨F, fun i => ?_, ?_, rfl⟩, fun i t => rfl⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (ψ.smooth.comp (contDiff_fst.prodMk ((L.contDiff i).comp contDiff_snd))).contMDiff
  · exact Link.ext fun i t => ψ.map_zero (L i t)

/-- An ambient isotopy that carries the form of period one of `L` onto `M`, the component `i` onto
the component `e i`, gives an isotopy of `L` onto the form of period `2π` of `M` numbered by
`e`. -/
theorem isotopicB_ofPeriodOne {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {M : Canon.Link}
    (e : Fin n ≃ Fin M.numComponents) (ψ : Canon.AmbientIsotopy) (r : Fin n → Canon.CircleReparam)
    (H : ∀ i t, ψ.toFun 1 (L.toPeriodOne.curve i t) = M.curve (e i) ((r i).toFun t)) :
    L.IsotopicB (ofPeriodOne M e) := by
  obtain ⟨L', hL', happ⟩ := exists_isotopicB_ambientIsotopy L ψ
  let φ : Fin n → ℝ → ℝ := fun i t => 2 * π * (r i).toFun ((2 * π)⁻¹ * t)
  have hφ : ∀ i, ContDiff ℝ ∞ (φ i) := fun i =>
    contDiff_const.mul ((r i).smooth.comp (contDiff_const.mul contDiff_id))
  have hpos : ∀ i t, 0 < deriv (φ i) t := fun i t => by
    have hd := (((r i).differentiable _).hasDerivAt.comp t
      ((hasDerivAt_id t).const_mul ((2 * π)⁻¹))).const_mul (2 * π)
    have he : deriv (φ i) t = _ := hd.deriv
    rw [he]
    exact mul_pos (by positivity) (mul_pos ((r i).deriv_pos _) (by positivity))
  have hper : ∀ i t, φ i (t + 2 * π) = φ i t + 2 * π := fun i t => by
    simp only [φ]
    rw [mul_add, inv_mul_cancel₀ (by positivity : (2 * π) ≠ 0), (r i).map_add_one, mul_add,
      mul_one]
  have hrep : L' = (ofPeriodOne M e).reparam φ hφ hpos hper := by
    refine Link.ext fun i t => ?_
    rw [happ, reparam_apply, ofPeriodOne_apply]
    have := H i ((2 * π)⁻¹ * t)
    rw [toPeriodOne_curve, mul_inv_cancel_left₀ (by positivity)] at this
    simp only [φ]
    rw [inv_mul_cancel_left₀ (by positivity)]
    exact this
  exact hL'.trans (hrep ▸ (isotopic_reparam (ofPeriodOne M e) φ hφ hpos hper).symm)

/-- A link whose form of period one is ambient isotopic to `M` is isotopic to the form of period
`2π` of `M`, for a suitable numbering of the components. -/
theorem exists_isotopicB_ofPeriodOne {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {M : Canon.Link}
    (h : L.toPeriodOne.IsIsotopic M) :
    ∃ e : Fin n ≃ Fin M.numComponents, L.IsotopicB (ofPeriodOne M e) :=
  let ⟨e, ψ, r, H⟩ := h
  ⟨e, isotopicB_ofPeriodOne e ψ r H⟩

/-- Links that are ambient isotopic after passing to period one are equivalent. -/
theorem equivalent_of_isIsotopic_toPeriodOne {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.toPeriodOne.IsIsotopic L'.toPeriodOne) : L.Equivalent L' := by
  obtain ⟨e, he⟩ := exists_isotopicB_ofPeriodOne h
  refine Equivalent.symm ⟨e, ?_⟩
  convert he.symm using 1
  refine Link.ext fun i t => ?_
  change L' (e i) t = L' (e i) (2 * π * ((2 * π)⁻¹ * t))
  rw [mul_inv_cancel_left₀ (by positivity)]

/-- For one component, isotopy of parametrized knots is ambient isotopy after passing to period
one. -/
theorem isIsotopic_toPeriodOne_iff {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    K.toPeriodOne.IsIsotopic K'.toPeriodOne ↔ K.IsotopicB K' :=
  ⟨fun h => equivalent_iff_isotopic.1 (equivalent_of_isIsotopic_toPeriodOne h),
    isIsotopic_toPeriodOne⟩

/-- A knot of period `2π` as a knot of period one. -/
def toPeriodOneKnot (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    : Canon.Knot := ⟨K.toPeriodOne, rfl⟩

/-- The curve of a knot of period one. -/
@[simp] theorem toPeriodOneKnot_curve (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) :
    K.toPeriodOneKnot.curve t = K 0 (2 * π * t) := rfl

/-- Knots have one type in period one exactly when they are isotopic. -/
theorem type_toPeriodOneKnot_eq_iff {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    K.toPeriodOneKnot.type = K'.toPeriodOneKnot.type ↔ K.IsotopicB K' :=
  Canon.Knot.type_eq_iff.trans isIsotopic_toPeriodOne_iff

end Link

end Knot
