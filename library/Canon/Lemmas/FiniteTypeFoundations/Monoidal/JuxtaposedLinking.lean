/-
Linking matrices of juxtaposed surgery presentations.
-/
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.JuxtaposedSurgery
import Canon.Lemmas.Analysis.GaussLinking.CubeLinking
import Canon.Lemmas.Tangle.Ext
import Canon.Lemmas.Tangle.SelfLinking
import Mathlib.Data.Matrix.Block
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The linking matrix of juxtaposed surgery presentations

Smooth horizontal maps increasing in the first coordinate keep linking numbers and framings, and
curves on the two sides of the seam do not link: so the links of two surgery presentations put
side by side have the block diagonal linking matrix.

## Main results

* `FiniteTypeFoundations.eventually_gaussLinking_placed`.
* `FiniteTypeFoundations.BottomTopTangle.IsJuxtaposition.exists_surgeryPresentation_linking`.
-/

open Set Filter Topology GaussLinking
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f h k c c' : ℕ}

/-- The linking number of two curves in a box by the Gauss integral with period one. -/
theorem curveLinkingNumber_toSpace (γ δ : ℝ → ℝ × ℝ × ℝ) :
    Knot.curveLinkingNumber (fun s => TangleB.toSpace (γ (s / (2 * Real.pi))))
        (fun s => TangleB.toSpace (δ (s / (2 * Real.pi)))) =
      round (gaussLinking 1 γ δ / (4 * Real.pi)) := by
  have e := gaussLinking_comp_mul_left
    (show (2 * Real.pi)⁻¹ ≠ 0 by positivity) 1 γ δ
  rw [one_div, inv_inv] at e
  rw [← e]
  simp only [Knot.curveLinkingNumber, Knot.linkingIntegral, ← div_eq_inv_mul]
  rfl

/-- Curves on the two sides of an affine plane do not link: the first shrinks to one of its
points on its side. -/
theorem gaussLinking_eq_zero_of_sides {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} (h₁ : ContDiff ℝ 2 c₁)
    (h₂ : ContDiff ℝ 2 c₂) (hp₁ : ∀ s, c₁ (s + 1) = c₁ s) (hp₂ : ∀ t, c₂ (t + 1) = c₂ t)
    (ℓ : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ) {a : ℝ} (hlt₁ : ∀ s, ℓ (c₁ s) < a) (hlt₂ : ∀ t, a < ℓ (c₂ t)) :
    gaussLinking 1 c₁ c₂ = 0 := by
  have key := gaussLinking_eq_of_disjoint_on_uIcc (T := 1)
    (c₁ := fun u s => (1 - u) • c₁ s + u • c₁ 0) (c₂ := fun _ t => c₂ t)
    (((contDiff_const.sub contDiff_fst).smul (h₁.comp contDiff_snd)).add
      (contDiff_fst.smul contDiff_const))
    (h₂.comp contDiff_snd) (fun u s => by simp only [hp₁]) (fun _ => hp₂) (u := 0) (u' := 1)
    (fun v hv s t e => by
      rw [uIcc_of_le zero_le_one] at hv
      have e' := congrArg ℓ e
      simp only [map_add, map_smul, smul_eq_mul] at e'
      have h3 : ℓ (c₂ t) ≤ max (ℓ (c₁ s)) (ℓ (c₁ 0)) := by
        rw [← e']
        nlinarith [mul_le_mul_of_nonneg_left (le_max_left (ℓ (c₁ s)) (ℓ (c₁ 0)))
            (sub_nonneg.2 hv.2),
          mul_le_mul_of_nonneg_left (le_max_right (ℓ (c₁ s)) (ℓ (c₁ 0))) hv.1]
      exact absurd (h3.trans (max_lt (hlt₁ s) (hlt₁ 0)).le) (not_le.2 (hlt₂ t)))
  simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at key
  rw [key]
  exact gaussLinking_const_left 1 c₂ (c₁ 0)

/-- Disjoint curves in a family stay disjoint when one is pushed a little. -/
theorem eventually_forall_push_ne {γ γ' ν : ℝ → ℝ → ℝ × ℝ × ℝ}
    (hγ : Continuous fun p : ℝ × ℝ => γ p.1 p.2) (hγ' : Continuous fun p : ℝ × ℝ => γ' p.1 p.2)
    (hν : Continuous fun p : ℝ × ℝ => ν p.1 p.2) (hp : ∀ u, Function.Periodic (γ u) 1)
    (hp' : ∀ u, Function.Periodic (γ' u) 1) (hpν : ∀ u, Function.Periodic (ν u) 1)
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, γ u s ≠ γ' u t) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, γ u s ≠ γ' u t + ε • ν u t := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
      γ p.1 p.2.1 - (γ' p.1 p.2.2 + ε • ν p.1 p.2.2) ≠ 0 := by
    refine hK.eventually_forall_of_forall_eventually fun p hp0 => ?_
    have hc : Continuous fun q : ℝ × ℝ × ℝ × ℝ =>
        γ q.2.1 q.2.2.1 - (γ' q.2.1 q.2.2.2 + q.1 • ν q.2.1 q.2.2.2) := by fun_prop
    exact hc.continuousAt.eventually_ne (by
      simp only [zero_smul, add_zero, sub_ne_zero]
      exact hne _ hp0.1 _ _)
  filter_upwards [nhdsWithin_le_nhds hev] with ε hε u hu s t e
  have hfr : ∀ {F : ℝ → ℝ × ℝ × ℝ}, Function.Periodic F 1 → ∀ x, F (Int.fract x) = F x :=
    fun {F} hF x => by
      have := hF.sub_int_mul_eq (x := x) ⌊x⌋
      rwa [mul_one] at this
  refine hε (u, Int.fract s, Int.fract t)
    ⟨hu, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩⟩ (sub_eq_zero.2 ?_)
  rw [hfr (hp u), hfr (hp' u), hfr (hpν u)]
  exact e

/-- The coordinates of a point of the cube for a point of a box. -/
theorem coords3_boxToCube (T : TangleB (g + f) c) (q : ℝ × ℝ × ℝ) :
    Knot.coords3 (boxToCube T q) = (2 * q.1 / T.width - 1, q.2.1, 2 * q.2.2 / T.height - 1) := rfl

/-- **Smooth placement keeps linking and framing.**  For small pushes, the linking of a circle of a
framed tangle with a pushed one is that of their images in the cube, moved by an increasing
horizontal map. -/
theorem eventually_gaussLinking_placed (S : FramedTangleB (g + f) c) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ)
    (hd : ∀ x, ∀ z ∈ Icc (-1 : ℝ) 1, 0 < deriv (fun t => φ (t, z)) x) (i j : Fin c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      gaussLinking 1
          (fun t => Knot.coords3 (horizontalMap φ (boxToCube S.toTangleB (S.circle i t))))
          (fun t => Knot.coords3 (horizontalMap φ (boxToCube S.toTangleB (S.circle j t))) +
            ε • Knot.coords3 (fderiv ℝ (horizontalMap φ) (boxToCube S.toTangleB (S.circle j t))
              (boxToCubeLinear S.toTangleB (S.circleFrame j t)))) =
        gaussLinking 1 (S.circle i) (fun t => S.circle j t + ε • S.circleFrame j t) := by
  set δ := fun l t => boxToCube S.toTangleB (S.circle l t) with hδdef
  set v := fun l t => boxToCubeLinear S.toTangleB (S.circleFrame l t) with hvdef
  have hδ : ∀ l, ContDiff ℝ ∞ (δ l) := fun l => contDiff_boxToCube_comp _ (S.circle_contDiff l)
  have hv : ∀ l, ContDiff ℝ ∞ (v l) := fun l =>
    (boxLinear S.toTangleB).contDiff.comp (S.circleFrame_contDiff l)
  have hδp : ∀ l, Function.Periodic (δ l) 1 := fun l t => by
    simp only [hδdef, (S.circle_periodic l) t]
  have hvp : ∀ l, Function.Periodic (v l) 1 := fun l t => by
    simp only [hvdef, (S.circleFrame_periodic l) t]
  have hΦ := contDiff_horizontalMap hφ
  have hz : ∀ l t, δ l t 2 ∈ Icc (-1 : ℝ) 1 := fun l t => by
    obtain ⟨-, -, -, -, h0, h1⟩ := S.circle_mem_openBox l t
    have hh := S.height_pos
    show 2 * (S.circle l t).2.2 / S.height - 1 ∈ Icc (-1 : ℝ) 1
    rw [mem_Icc, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hh, div_le_iff₀ hh]
    constructor <;> linarith
  -- the family from the cube to its image
  let γ : Fin c → ℝ → ℝ → ℝ × ℝ × ℝ := fun l u t =>
    Knot.coords3 ((1 - u) • δ l t + u • horizontalMap φ (δ l t))
  let ν : Fin c → ℝ → ℝ → ℝ × ℝ × ℝ := fun l u t =>
    Knot.coords3 ((1 - u) • v l t + u • fderiv ℝ (horizontalMap φ) (δ l t) (v l t))
  have hγc : ∀ l, ContDiff ℝ 2 fun p : ℝ × ℝ => γ l p.1 p.2 := fun l => by
    have h1 : ContDiff ℝ 2 (δ l) := contDiff_infty.1 (hδ l) 2
    have h2 : ContDiff ℝ 2 fun t => horizontalMap φ (δ l t) :=
      contDiff_infty.1 (hΦ.comp (hδ l)) 2
    exact Knot.coords3.contDiff.comp (((contDiff_const.sub contDiff_fst).smul
      (h1.comp contDiff_snd)).add (contDiff_fst.smul (h2.comp contDiff_snd)))
  have hνc : ∀ l, ContDiff ℝ 2 fun p : ℝ × ℝ => ν l p.1 p.2 := fun l => by
    have h1 : ContDiff ℝ 2 (v l) := contDiff_infty.1 (hv l) 2
    have h2 : ContDiff ℝ 2 fun t => fderiv ℝ (horizontalMap φ) (δ l t) (v l t) :=
      contDiff_infty.1 (((hΦ.fderiv_right le_rfl).comp (hδ l)).clm_apply (hv l)) 2
    exact Knot.coords3.contDiff.comp (((contDiff_const.sub contDiff_fst).smul
      (h1.comp contDiff_snd)).add (contDiff_fst.smul (h2.comp contDiff_snd)))
  have hγp : ∀ l u, Function.Periodic (γ l u) 1 := fun l u t => by simp only [γ, hδp l t]
  have hνp : ∀ l u, Function.Periodic (ν l u) 1 := fun l u t => by
    simp only [ν, hδp l t, hvp l t]
  -- the members of the family are images by increasing horizontal maps
  let φu : ℝ → ℝ × ℝ → ℝ := fun u p => (1 - u) * p.1 + u * φ p
  have hφu : ∀ u, ContDiff ℝ ∞ (φu u) := fun u =>
    (contDiff_const.mul contDiff_fst).add (contDiff_const.mul hφ)
  have hmap : ∀ u q, horizontalMap (φu u) q = (1 - u) • q + u • horizontalMap φ q := fun u q =>
    space_ext rfl (show q 1 = (1 - u) * q 1 + u * q 1 by ring)
      (show q 2 = (1 - u) * q 2 + u * q 2 by ring)
  have hdu : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, ∀ z ∈ Icc (-1 : ℝ) 1,
      0 < deriv (fun t => φu u (t, z)) x := fun u hu x z hz => by
    have h1 : HasDerivAt (fun t => φ (t, z)) (deriv (fun t => φ (t, z)) x) x :=
      ((hφ.comp (contDiff_id.prodMk contDiff_const : ContDiff ℝ ∞ fun t : ℝ => (t, z))
        ).differentiable (by norm_num) x).hasDerivAt
    have h2 : HasDerivAt (fun t => φu u (t, z))
        ((1 - u) * 1 + u * deriv (fun t => φ (t, z)) x) x :=
      ((hasDerivAt_id' x).const_mul (1 - u)).fun_add (h1.const_mul u)
    rw [h2.deriv]
    rcases hu.1.eq_or_lt with rfl | hlt
    · norm_num
    · have := mul_pos hlt (hd x z hz)
      nlinarith [hu.2]
  have hfd : ∀ u q w, fderiv ℝ (horizontalMap (φu u)) q w =
      (1 - u) • w + u • fderiv ℝ (horizontalMap φ) q w := fun u q w => by
    have h1 : HasFDerivAt (horizontalMap (φu u))
        ((1 - u) • ContinuousLinearMap.id ℝ Space + u • fderiv ℝ (horizontalMap φ) q) q := by
      rw [funext (hmap u)]
      exact ((hasFDerivAt_id q).const_smul (1 - u)).fun_add
        ((hΦ.differentiable (by norm_num) q).hasFDerivAt.const_smul u)
    rw [h1.fderiv]
    rfl
  have hγeq : ∀ l u t, γ l u t = Knot.coords3 (horizontalMap (φu u) (δ l t)) := fun l u t => by
    rw [hmap]
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l l' t t', γ l u t = γ l' u t' →
      S.circle l t = S.circle l' t' := fun u hu l l' t t' e => by
    rw [hγeq, hγeq] at e
    have e' := Knot.coords3_injective e
    have e1 : δ l t 1 = δ l' t' 1 :=
      (congrArg (fun p : Space => p 1) e' : horizontalMap (φu u) (δ l t) 1 = _)
    have e2 : δ l t 2 = δ l' t' 2 :=
      (congrArg (fun p : Space => p 2) e' : horizontalMap (φu u) (δ l t) 2 = _)
    have e0 : φu u (δ l t 0, δ l t 2) = φu u (δ l' t' 0, δ l t 2) := by
      rw [show φu u (δ l' t' 0, δ l t 2) = φu u (δ l' t' 0, δ l' t' 2) by rw [e2]]
      exact congrArg (fun p : Space => p 0) e'
    have hpt : δ l t = δ l' t' := space_ext
      ((strictMono_of_deriv_pos fun x => hdu u hu x _ (hz l t)).injective e0) e1 e2
    exact boxLinear_injective S.toTangleB
      (add_right_cancel ((boxToCube_eq _ _).symm.trans (hpt.trans (boxToCube_eq _ _))))
  have hderiv : ∀ l u t, deriv (γ l u) t =
      Knot.coords3 (fderiv ℝ (horizontalMap (φu u)) (δ l t) (deriv (δ l) t)) := fun l u t => by
    rw [show γ l u = fun t => Knot.coords3 (horizontalMap (φu u) (δ l t)) from funext (hγeq l u),
      ← fderiv_comp_deriv t ((contDiff_horizontalMap (hφu u)).differentiable (by norm_num) _)
        ((hδ l).differentiable (by norm_num) t)]
    exact (Knot.coords3.hasFDerivAt.comp_hasDerivAt t
      ((((contDiff_horizontalMap (hφu u)).comp (hδ l)).differentiable (by norm_num) t
        ).hasDerivAt)).deriv
  -- small pushes along the family, and in the box
  have hpush : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ u ∈ Icc (0 : ℝ) 1, ∀ s t,
      γ i u s ≠ γ j u t + ε • ν j u t) ∧
      ∀ s t, S.circle i s ≠ S.circle j t + ε • S.circleFrame j t := by
    refine Eventually.and ?_ ?_
    · by_cases hij : i = j
      · subst hij
        obtain ⟨ε₀, hε₀, H⟩ := FramedTangleB.exists_forall_pushOff_ne (γ := γ i) (ν := ν i)
          (a := 0) (b := 1) (hγc i) (hνc i).continuous (hγp i) (hνp i)
          (fun u hu t e => by
            have hne := fderiv_horizontalMap_injective (hφu u) (q := δ i t)
              (hdu u hu _ _ (hz i t)).ne'
            rw [hderiv] at e
            have := hne ((Knot.coords3_injective (e.trans (map_zero _).symm)).trans
              (map_zero _).symm)
            rw [deriv_boxToCube_comp _ (S.circle_contDiff i)] at this
            exact S.circle_deriv_ne_zero i t
              (boxLinear_injective _ (this.trans (map_zero _).symm)))
          (fun u hu t t' e => by
            obtain ⟨n, hn⟩ := (S.circle_eq_imp (hinj u hu i i t t' e)).2
            exact ⟨-n, by push_cast; linarith⟩)
          (fun u hu t r e => by
            have hne := fderiv_horizontalMap_injective (hφu u) (q := δ i t)
              (hdu u hu _ _ (hz i t)).ne'
            rw [hderiv, ← map_smul, ← map_smul] at e
            have hw : Knot.coords3 (fderiv ℝ (horizontalMap (φu u)) (δ i t) (v i t)) =
                ν i u t := by rw [hfd]
            rw [← hw] at e
            have := hne (Knot.coords3_injective e)
            rw [deriv_boxToCube_comp _ (S.circle_contDiff i), ← map_smul] at this
            exact S.circleFrame_not_tangent i t r (boxLinear_injective _ this))
        filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε u hu s t e
        exact H u hu ε hε t s e.symm
      · exact eventually_forall_push_ne (hγc i).continuous (hγc j).continuous (hνc j).continuous
          (hγp i) (hγp j) (hνp j) fun u hu s t e => hij (S.circle_eq_imp (hinj u hu i j s t e)).1
    · by_cases hij : i = j
      · subst hij
        obtain ⟨ε₀, hε₀, H⟩ := FramedTangleB.exists_forall_circle_ne_pushOff S i
        filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε using H ε hε
      · have hc := (S.circle_contDiff i).continuous
        have hc' := (S.circle_contDiff j).continuous
        have hv' := (S.circleFrame_contDiff j).continuous
        filter_upwards [eventually_forall_push_ne (γ := fun _ => S.circle i)
          (γ' := fun _ => S.circle j) (ν := fun _ => S.circleFrame j) (by fun_prop) (by fun_prop)
          (by fun_prop) (fun _ => S.circle_periodic i) (fun _ => S.circle_periodic j)
          (fun _ => S.circleFrame_periodic j)
          (fun _ _ s t e => hij (S.circle_eq_imp e).1)] with ε hε using hε 0 ⟨le_rfl, zero_le_one⟩
  filter_upwards [hpush] with ε hε
  obtain ⟨hcube, hbox⟩ := hε
  have key := gaussLinking_eq_of_disjoint_on_uIcc (T := 1) (c₁ := γ i)
    (c₂ := fun u t => γ j u t + ε • ν j u t) (hγc i) ((hγc j).add ((hνc j).const_smul ε))
    (hγp i) (fun u t => by simp only [hγp j u t, hνp j u t]) (u := 1) (u' := 0)
    (fun u hu => hcube u (by rwa [uIcc_of_ge zero_le_one] at hu))
  simp only [γ, ν, sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero] at key
  refine key.trans ?_
  have hw := S.width_pos
  have hh := S.height_pos
  have hlin : ∀ {a : ℝ}, 0 < a → StrictMono fun x : ℝ => 2 * x / a - 1 := fun ha x y hxy =>
    sub_lt_sub_right ((div_lt_div_iff_of_pos_right ha).2 (by linarith)) 1
  have hre := gaussLinking_rescale (f := fun x => 2 * x / S.width - 1)
    (g := fun z => 2 * z / S.height - 1)
    (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)
    (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const) (hlin hw) (hlin hh)
    (c₁ := S.circle i) (c₂ := fun t => S.circle j t + ε • S.circleFrame j t) (T := 1)
    (contDiff_infty.1 (S.circle_contDiff i) 2)
    ((contDiff_infty.1 (S.circle_contDiff j) 2).add
      ((contDiff_infty.1 (S.circleFrame_contDiff j) 2).const_smul ε))
    (S.circle_periodic i)
    (fun t => by rw [S.circle_periodic j t, S.circleFrame_periodic j t]) hbox
  refine Eq.trans ?_ hre
  congr 1
  funext t
  simp only [hδdef, hvdef, coords3_boxToCube]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · show 2 * (S.circle j t).1 / S.width - 1 + ε * (2 * (S.circleFrame j t).1 / S.width) =
      2 * ((S.circle j t).1 + ε * (S.circleFrame j t).1) / S.width - 1
    ring
  · show 2 * (S.circle j t).2.2 / S.height - 1 + ε * (2 * (S.circleFrame j t).2.2 / S.height) =
      2 * ((S.circle j t).2.2 + ε * (S.circleFrame j t).2.2) / S.height - 1
    ring

/-- A linear form that is constant on the seam: there it takes the value
`(leftCoord g h 1 + leftCoord f k 1) / 2` (`seamForm_coords3`). -/
def seamForm (g f h k : ℕ) : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ :=
  LinearMap.fst ℝ ℝ (ℝ × ℝ) - ((leftCoord g h 1 - leftCoord f k 1) / 2) •
    ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ)))

theorem seamForm_coords3 (q : Space) :
    seamForm g f h k (Knot.coords3 q) =
      q 0 - sideLeftCoord g f h k 1 (q 2) + (leftCoord g h 1 + leftCoord f k 1) / 2 := by
  show q 0 - (leftCoord g h 1 - leftCoord f k 1) / 2 * q 2 = _
  rw [sideLeftCoord]
  ring

namespace BottomTopTangle

variable {T : BottomTopTangle g f} {T' : BottomTopTangle h k}
  {R : BottomTopTangle (g + h) (f + k)} {ι : C(T.carrier, R.carrier)}
  {κ : C(T'.carrier, R.carrier)}

/-- **Two surgery presentations give one of the juxtaposed tangle with the block diagonal
linking matrix.** -/
theorem IsJuxtaposition.exists_surgeryPresentation_linking (hJux : IsJuxtaposition T T' R ι κ)
    {S : FramedTangleB (g + f) c} {S' : FramedTangleB (h + k) c'}
    {M : Matrix (Fin c) (Fin c) ℤ} {M' : Matrix (Fin c') (Fin c') ℤ}
    (hS : IsSurgeryOn S T) (hS' : IsSurgeryOn S' T')
    (hM : IsCircleLinkingMatrix S M) (hM' : IsCircleLinkingMatrix S' M') :
    ∃ (S'' : FramedTangleB ((g + h) + (f + k)) (c + c')) (φ φ' : ℝ × ℝ → ℝ),
      IsSurgeryOn S'' R ∧ IsPlacedBeside S S' φ φ' S'' ∧
      IsCircleLinkingMatrix S''
        ((Matrix.fromBlocks M 0 0 M').reindex finSumFinEquiv finSumFinEquiv) := by
  obtain ⟨S'', φ, φ', hpres, hplaced⟩ := hJux.exists_isSurgeryPresentation hS hS'
  refine ⟨S'', φ, φ', hpres, hplaced, ?_⟩
  obtain ⟨hφ, hφ', hd, hd', hl, hr, -, -, -, -, hsl, hsr⟩ := hplaced
  -- the circles of the summands, in the cube
  set γ := fun j t => Knot.coords3 (horizontalMap φ (boxToCube S.toTangleB (S.circle j t)))
    with hγ
  set γ' := fun j t => Knot.coords3 (horizontalMap φ' (boxToCube S'.toTangleB (S'.circle j t)))
    with hγ'
  set ν := fun j t => Knot.coords3 (fderiv ℝ (horizontalMap φ)
    (boxToCube S.toTangleB (S.circle j t)) (boxToCubeLinear S.toTangleB (S.circleFrame j t)))
    with hν
  set ν' := fun j t => Knot.coords3 (fderiv ℝ (horizontalMap φ')
    (boxToCube S'.toTangleB (S'.circle j t)) (boxToCubeLinear S'.toTangleB (S'.circleFrame j t)))
    with hν'
  have hcl : ∀ j, S''.circle (j.castAdd c') = fun t => γ j t + (1, 0, 1) := fun j =>
    funext fun t => (hl j t).1
  have hcr : ∀ j, S''.circle (j.natAdd c) = fun t => γ' j t + (1, 0, 1) := fun j =>
    funext fun t => (hr j t).1
  have hfl : ∀ j, S''.circleFrame (j.castAdd c') = ν j := fun j => funext fun t => (hl j t).2
  have hfr : ∀ j, S''.circleFrame (j.natAdd c) = ν' j := fun j => funext fun t => (hr j t).2
  have hval : ∀ (i j : Fin (c + c')) (ε : ℝ) (a b w : ℝ → ℝ × ℝ × ℝ),
      S''.circle i = (fun t => a t + (1, 0, 1)) → S''.circle j = (fun t => b t + (1, 0, 1)) →
      S''.circleFrame j = w →
      gaussLinking 1 (S''.circle i) (fun t => S''.circle j t + ε • S''.circleFrame j t) =
        gaussLinking 1 a (fun t => b t + ε • w t) := fun i j ε a b w ha hb hw => by
    rw [ha, hb, hw]
    simp only [add_right_comm _ ((1, 0, 1) : ℝ × ℝ × ℝ)]
    exact gaussLinking_add_const 1 a _ _
  -- different sides do not link
  have hzero : ∀ i j, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      gaussLinking 1 (γ i) (fun t => γ' j t + ε • ν' j t) = 0 ∧
        gaussLinking 1 (γ' j) (fun t => γ i t + ε • ν i t) = 0 := fun i j => by
    have hsm : ∀ {φ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ φ → ∀ {a b n : ℕ} (U : FramedTangleB (a + b) n) l,
        ContDiff ℝ 2
          (fun t => Knot.coords3 (horizontalMap φ (boxToCube U.toTangleB (U.circle l t)))) ∧
        ContDiff ℝ 2 (fun t => Knot.coords3 (fderiv ℝ (horizontalMap φ)
          (boxToCube U.toTangleB (U.circle l t))
            (boxToCubeLinear U.toTangleB (U.circleFrame l t)))) := fun {_} hφ {_ _ _} U l =>
      have h1 := contDiff_boxToCube_comp U.toTangleB (U.circle_contDiff l)
      ⟨contDiff_infty.1 (Knot.coords3.contDiff.comp ((contDiff_horizontalMap hφ).comp h1)) 2,
        contDiff_infty.1 (Knot.coords3.contDiff.comp
          ((((contDiff_horizontalMap hφ).fderiv_right le_rfl).comp h1).clm_apply
            ((boxLinear U.toTangleB).contDiff.comp (U.circleFrame_contDiff l)))) 2⟩
    obtain ⟨hγc, hνc⟩ := hsm hφ S i
    obtain ⟨hγc', hνc'⟩ := hsm hφ' S' j
    have hγp : Function.Periodic (γ i) 1 := fun t => by simp only [hγ, (S.circle_periodic i) t]
    have hγp' : Function.Periodic (γ' j) 1 := fun t => by
      simp only [hγ', (S'.circle_periodic j) t]
    have hνp : Function.Periodic (ν i) 1 := fun t => by
      simp only [hν, (S.circle_periodic i) t, (S.circleFrame_periodic i) t]
    have hνp' : Function.Periodic (ν' j) 1 := fun t => by
      simp only [hν', (S'.circle_periodic j) t, (S'.circleFrame_periodic j) t]
    set ℓ := seamForm g f h k
    set a₀ := (leftCoord g h 1 + leftCoord f k 1) / 2
    have hlo : ∀ s, ℓ (γ i s) < a₀ := fun s => by
      rw [seamForm_coords3]
      show horizontalMap φ (boxToCube S.toTangleB (S.circle i s)) 0 -
        sideLeftCoord g f h k 1 (boxToCube S.toTangleB (S.circle i s) 2) + a₀ < a₀
      linarith [hsl _ (Or.inr (mem_iUnion.2 ⟨i, s, rfl⟩))]
    have hhi : ∀ t, a₀ < ℓ (γ' j t) := fun t => by
      rw [seamForm_coords3]
      show a₀ < horizontalMap φ' (boxToCube S'.toTangleB (S'.circle j t)) 0 -
        sideLeftCoord g f h k 1 (boxToCube S'.toTangleB (S'.circle j t) 2) + a₀
      linarith [hsr _ (Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩))]
    have hev : ∀ {c₀ w : ℝ → ℝ × ℝ × ℝ}, Continuous c₀ → Continuous w →
        Function.Periodic c₀ 1 → Function.Periodic w 1 → (∀ t, ℓ (c₀ t) ≠ a₀) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t, ℓ (c₀ t + ε • w t) ≠ a₀ := fun {c₀ w} hc hw hcp hwp hne => by
      have hℓ : Continuous ℓ := LinearMap.continuous_of_finiteDimensional ℓ
      have h' := isCompact_Icc.eventually_forall_of_forall_eventually
        (x₀ := (0 : ℝ)) (K := Icc (0 : ℝ) 1)
        (P := fun ε t => ℓ (c₀ t + ε • w t) ≠ a₀)
        fun t _ => (hℓ.comp (f := fun q : ℝ × ℝ => c₀ q.2 + q.1 • w q.2) (by fun_prop)
          ).continuousAt.eventually_ne (by simpa using hne t)
      filter_upwards [nhdsWithin_le_nhds h'] with ε hε t
      have e1 := hcp.sub_int_mul_eq (x := t) ⌊t⌋
      have e2 := hwp.sub_int_mul_eq (x := t) ⌊t⌋
      rw [mul_one] at e1 e2
      rw [← e1, ← e2]
      exact hε _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    -- a continuous periodic function keeps its side
    have hside : ∀ {c₀ w : ℝ → ℝ × ℝ × ℝ} (ε : ℝ),
        (∀ e ∈ Icc (0 : ℝ) ε, ∀ t, ℓ (c₀ t + e • w t) ≠ a₀) → 0 ≤ ε → ∀ t,
        (ℓ (c₀ t) < a₀ → ℓ (c₀ t + ε • w t) < a₀) ∧ (a₀ < ℓ (c₀ t) → a₀ < ℓ (c₀ t + ε • w t)) := by
      intro c₀ w ε hne h0 t
      have hc : ContinuousOn (fun e : ℝ => ℓ (c₀ t + e • w t)) (Icc 0 ε) := by
        simp only [map_add, map_smul]; fun_prop
      refine ⟨fun hl => lt_of_not_ge fun hg => ?_, fun hl => lt_of_not_ge fun hg => ?_⟩
      · obtain ⟨e, he, ee⟩ := intermediate_value_Icc h0 hc
          (show a₀ ∈ Icc _ _ from ⟨by simpa using hl.le, hg⟩)
        exact hne e he t ee
      · obtain ⟨e, he, ee⟩ := intermediate_value_Icc' h0 hc
          (show a₀ ∈ Icc _ _ from ⟨hg, by simpa using hl.le⟩)
        exact hne e he t ee
    obtain ⟨ε₁, hε₁, hs₁⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1
      ((hev hγc'.continuous hνc'.continuous hγp' hνp' fun t => (hhi t).ne').and
        (hev hγc.continuous hνc.continuous hγp hνp fun t => (hlo t).ne))
    filter_upwards [Ioo_mem_nhdsGT hε₁] with ε hε
    have hall : ∀ e ∈ Icc (0 : ℝ) ε, (∀ t, ℓ (γ' j t + e • ν' j t) ≠ a₀) ∧
        ∀ t, ℓ (γ i t + e • ν i t) ≠ a₀ := fun e he => by
      rcases he.1.eq_or_lt with rfl | h0
      · simp only [zero_smul, add_zero]
        exact ⟨fun t => (hhi t).ne', fun t => (hlo t).ne⟩
      · exact hs₁ ⟨h0, he.2.trans_lt hε.2⟩
    have hp1 := fun t => (hside ε (fun e he => (hall e he).1)
      hε.1.le t).2 (hhi t)
    have hp2 := fun t => (hside ε (fun e he => (hall e he).2)
      hε.1.le t).1 (hlo t)
    refine ⟨gaussLinking_eq_zero_of_sides hγc (hγc'.add (hνc'.const_smul ε)) hγp
      (fun t => by simp only [hγp' t, hνp' t]) ℓ hlo hp1, ?_⟩
    refine gaussLinking_eq_zero_of_sides hγc' (hγc.add (hνc.const_smul ε)) hγp'
      (fun t => by simp only [hγp t, hνp t]) (-ℓ) (a := -a₀) (fun t => ?_) (fun t => ?_)
    · exact neg_lt_neg (hhi t)
    · exact neg_lt_neg (hp2 t)
  obtain ⟨ε₁, hε₁, h₁⟩ := hM
  obtain ⟨ε₂, hε₂, h₂⟩ := hM'
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ i j, gaussLinking 1 (γ i) (fun t => γ j t + ε • ν j t) =
        gaussLinking 1 (S.circle i) (fun t => S.circle j t + ε • S.circleFrame j t)) ∧
      (∀ i j, gaussLinking 1 (γ' i) (fun t => γ' j t + ε • ν' j t) =
        gaussLinking 1 (S'.circle i) (fun t => S'.circle j t + ε • S'.circleFrame j t)) ∧
      (∀ i j, gaussLinking 1 (γ i) (fun t => γ' j t + ε • ν' j t) = 0 ∧
        gaussLinking 1 (γ' j) (fun t => γ i t + ε • ν i t) = 0) ∧
      ε ∈ Ioo 0 ε₁ ∧ ε ∈ Ioo 0 ε₂ :=
    (eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_gaussLinking_placed S hφ hd i j).and
    ((eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_gaussLinking_placed S' hφ' hd' i j).and
    ((eventually_all.2 fun i => eventually_all.2 (hzero i)).and
    (Filter.Eventually.and (Ioo_mem_nhdsGT hε₁) (Ioo_mem_nhdsGT hε₂))))
  obtain ⟨ε₀, hε₀, H⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 hall
  refine ⟨ε₀, hε₀, fun ε hε i j => ?_⟩
  obtain ⟨hd₁, hd₂, hz, he₁, he₂⟩ := H hε
  refine Eq.trans ?_ (curveLinkingNumber_toSpace (S''.circle i)
    (fun t => S''.circle j t + ε • S''.circleFrame j t)).symm
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [hval _ _ ε _ _ _ (hcl i) (hcl j) (hfl j), hd₁, ← curveLinkingNumber_toSpace,
        ← h₁ ε he₁ i j]
      simp
    | right j =>
      rw [hval _ _ ε _ _ _ (hcl i) (hcr j) (hfr j), (hz i j).1]
      simp
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [hval _ _ ε _ _ _ (hcr i) (hcl j) (hfl j), (hz j i).2]
      simp
    | right j =>
      rw [hval _ _ ε _ _ _ (hcr i) (hcr j) (hfr j), hd₂, ← curveLinkingNumber_toSpace,
        ← h₂ ε he₂ i j]
      simp

end BottomTopTangle

end FiniteTypeFoundations

end
