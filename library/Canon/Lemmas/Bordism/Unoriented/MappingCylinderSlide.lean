/-
The mapping cylinder of a slide along the lines of a chart is equivalent to the cylinder.
-/
import Canon.Bordism.Unoriented.TwoMappingCylinder
import Canon.Bordism.Unoriented.TwoClass
import Canon.Lemmas.Analysis.InterpolationInverse
import Canon.Lemmas.Manifold.CollarConj
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# The mapping cylinder of a slide

Let `X` be a bordism and let `c : ℝ × N → X` be an injective local diffeomorphism, where `N` is
a closed manifold: a family of disjoint lines in `X`, for instance the lines of a collar of an
end of `X`, away from the end, or the lines of the two-sided collar of a seam.  A *slide* along
these lines is a diffeomorphism `q` of `X` which moves every line within itself, all of them in
the same way, `q (c (r, y)) = c (L r, y)`, where `L r = r` outside a bounded interval, and which
fixes the points off the lines.

A slide is isotopic to the identity through slides: the functions `r ↦ r + ρ * (L r - r)`,
`0 ≤ ρ ≤ 1`, join the identity to `L`.  So the mapping cylinder of a slide which agrees with the
collars of the ends of `X` is equivalent to the cylinder over `X`: the isotopy, run along the
segment, is a diffeomorphism of `[0, 1] × X` which is the identity near `{0} × X` and the slide
near `{1} × X`.

## Main results

* `Manifold.contMDiff_collarConj_of_isClosed_image`: the map `Manifold.collarConj c Θ` is smooth
  when `Θ` is smooth and fixes the points outside a set whose image under `c` is closed.
* `Manifold.contDiff_and_deriv_pos_of_slide`: the function `L` of a slide is smooth with positive
  derivative.
* `Manifold.exists_diffeomorph_segment_prod_of_slide`: the isotopy from the identity to a slide,
  as a diffeomorphism of `[0, 1] × X`.
* `Unoriented.BordismB.TwoBordism.cylinder_equiv_mappingCylinder_of_slide`: the cylinder is
  equivalent to the mapping cylinder of a slide.
* `Unoriented.BordismB.TwoBordism.Class.mk_mappingCylinder_of_slide`: the class of the mapping
  cylinder of a slide is the class of the cylinder.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

namespace Manifold

section Slide

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- The map `collarConj c Θ` is smooth when `Θ` is smooth and fixes every point outside a set
`K` whose image under `c` is closed. -/
theorem contMDiff_collarConj_of_isClosed_image {c : N → X} {Θ : N → N}
    (hc : IsLocalDiffeomorph J I ∞ c) (hinj : Injective c) (hΘ : ContMDiff J J ∞ Θ) {K : Set N}
    (hK : IsClosed (c '' K)) (hfix : ∀ q, q ∉ K → Θ q = q) :
    ContMDiff I I ∞ (collarConj c Θ) := by
  intro w
  by_cases hw : w ∈ range c
  · -- near a point of the image the map is `c ∘ Θ ∘ c⁻¹`
    obtain ⟨q, rfl⟩ := hw
    have hq := hc q
    have h1 : ContMDiffAt I J ∞ hq.localInverse (c q) := hq.localInverse_contMDiffAt
    have h3 : ContMDiffAt I I ∞ (c ∘ Θ ∘ hq.localInverse) (c q) :=
      hc.contMDiff.contMDiffAt.comp (c q) (hΘ.contMDiffAt.comp (c q) h1)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hq.localInverse.open_source.mem_nhds hq.localInverse_mem_source] with w' hw'
    have h4 : c (hq.localInverse w') = w' := hq.localInverse_right_inv hw'
    conv_lhs => rw [← h4]
    rw [collarConj_apply hinj]
    rfl
  · -- away from the image of `K` the map is the identity
    have hw' : w ∉ c '' K := fun ⟨q, _, h⟩ => hw ⟨q, h⟩
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hw'] with w'' hw''
    by_cases h : w'' ∈ range c
    · obtain ⟨q, rfl⟩ := h
      exact collarConj_apply_of_eq hinj (hfix q fun hq => hw'' ⟨q, hq, rfl⟩)
    · exact collarConj_of_notMem_range h Θ

/-- If a smooth map `q` moves a line `r ↦ c (r, y)` of an injective local diffeomorphism `c`
within itself, `q (c (r, y)) = c (L r, y)`, then the function `L` is smooth. -/
theorem contDiff_of_comp_line_eq {c : ℝ × N → X}
    (hc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) I ∞ c) (hinj : Injective c) {q : X → X}
    (hq : ContMDiff I I ∞ q) {L : ℝ → ℝ} {y : N} (h : ∀ r, q (c (r, y)) = c (L r, y)) :
    ContDiff ℝ ∞ L := by
  rw [contDiff_iff_contDiffAt]
  intro r₀
  -- near `r₀` the function is the line coordinate of `c⁻¹ (q (c (r, y)))`
  have hp := hc (L r₀, y)
  have h1 : ContMDiffAt I (𝓘(ℝ, ℝ).prod J) ∞ hp.localInverse (q (c (r₀, y))) := by
    rw [h r₀]
    exact hp.localInverse_contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun r : ℝ => q (c (r, y))) r₀ :=
    hq.contMDiffAt.comp r₀
      (hc.contMDiff.contMDiffAt.comp r₀ (contMDiffAt_id.prodMk contMDiffAt_const))
  have h3 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r : ℝ => (hp.localInverse (q (c (r, y)))).1) r₀ :=
    contMDiffAt_fst.comp r₀ (h1.comp r₀ h2)
  have hmem : hp.localInverse.source ∈ 𝓝 (q (c (r₀, y))) := by
    rw [h r₀]
    exact hp.localInverse.open_source.mem_nhds hp.localInverse_mem_source
  have h4 : ∀ᶠ r in 𝓝 r₀, L r = (hp.localInverse (q (c (r, y)))).1 := by
    filter_upwards [h2.continuousAt hmem] with r hr
    have h5 : c (hp.localInverse (q (c (r, y)))) = c (L r, y) :=
      (hp.localInverse_right_inv hr).trans (h r)
    exact (congrArg Prod.fst (hinj h5)).symm
  exact (contMDiffAt_iff_contDiffAt.1 h3).congr_of_eventuallyEq h4

/-- **The function of a slide.**  Let `c : ℝ × N → X` be an injective local diffeomorphism and
let `q` be a diffeomorphism of `X` which moves the lines of `c` by `q (c (r, y)) = c (L r, y)`,
where `L r = r` for `r ≤ a`, and which fixes the points outside the image of `c`.  If there is
a line at all, then `L` is smooth and its derivative is positive. -/
theorem contDiff_and_deriv_pos_of_slide {c : ℝ × N → X}
    (hc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) I ∞ c) (hinj : Injective c) {L : ℝ → ℝ} {a : ℝ}
    (ha : ∀ r, r ≤ a → L r = r) (q : X ≃ₘ^∞⟮I, I⟯ X) (hq : ∀ r y, q (c (r, y)) = c (L r, y))
    (hq' : ∀ w, w ∉ range c → q w = w) (y₀ : N) : ContDiff ℝ ∞ L ∧ ∀ r, 0 < deriv L r := by
  have hL : ContDiff ℝ ∞ L := contDiff_of_comp_line_eq hc hinj q.contMDiff fun r => hq r y₀
  -- the inverse of `q` moves the line by a function `K`, inverse to `L`
  have hsymm : ∀ r, ∃ r', L r' = r ∧ q.symm (c (r, y₀)) = c (r', y₀) := by
    intro r
    have hmem : q.symm (c (r, y₀)) ∈ range c := by
      by_contra hcon
      have h1 := hq' _ hcon
      rw [q.apply_symm_apply] at h1
      exact hcon ⟨(r, y₀), h1⟩
    obtain ⟨⟨r', y'⟩, hp⟩ := hmem
    have h2 : c (L r', y') = c (r, y₀) := by
      rw [← hq r' y', hp, q.apply_symm_apply]
    have h3 := hinj h2
    rw [Prod.mk.injEq] at h3
    exact ⟨r', h3.1, by rw [← hp, h3.2]⟩
  have hLinj : Injective L := by
    intro r r' hrr
    have h1 : q (c (r, y₀)) = q (c (r', y₀)) := by rw [hq, hq, hrr]
    exact (Prod.mk.inj (hinj (q.injective h1))).1
  choose K hK hK' using hsymm
  have hKs : ContDiff ℝ ∞ K := contDiff_of_comp_line_eq hc hinj q.symm.contMDiff hK'
  have hKL : K ∘ L = id := funext fun r => hLinj (hK (L r))
  -- so the derivative of `L` does not vanish
  have hne : ∀ r, deriv L r ≠ 0 := by
    intro r h0
    have h1 : HasDerivAt (K ∘ L) (deriv K (L r) * deriv L r) r :=
      ((hKs.differentiable (by simp)) (L r)).hasDerivAt.comp r
        ((hL.differentiable (by simp)) r).hasDerivAt
    rw [hKL, h0, mul_zero] at h1
    exact one_ne_zero ((hasDerivAt_id r).unique h1)
  -- and it is `1` far to the left
  have h1 : deriv L (a - 1) = 1 := by
    have h : L =ᶠ[𝓝 (a - 1)] id := by
      filter_upwards [Iio_mem_nhds (show a - 1 < a by linarith)] with r hr
      exact ha r hr.le
    rw [h.deriv_eq, deriv_id]
  refine ⟨hL, fun r => ?_⟩
  by_contra hr
  obtain ⟨r₀, hr₀⟩ := mem_range_of_exists_le_of_exists_ge (hL.continuous_deriv (by simp))
    ⟨r, not_lt.1 hr⟩ ⟨a - 1, h1.symm ▸ zero_le_one⟩
  exact hne r₀ hr₀

/-- **The isotopy of a slide.**  Let `c : ℝ × N → X` be an injective local diffeomorphism, `N`
compact, and let `q` be a diffeomorphism of `X` which moves the lines of `c` by
`q (c (r, y)) = c (L r, y)`, where `L r = r` for `r ≤ a` and for `b ≤ r`, and which fixes the
points outside the image of `c`.  Then there is a diffeomorphism of `[0, 1] × X` over `[0, 1]`
which is the identity on `[0, 1/3] × X`, the map `(v, w) ↦ (v, q⁻¹ w)` on `[2/3, 1] × X`, and
which fixes `(v, w)` whenever `q` fixes `w`. -/
theorem exists_diffeomorph_segment_prod_of_slide [T2Space X] [CompactSpace N] {c : ℝ × N → X}
    (hc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) I ∞ c) (hinj : Injective c) {L : ℝ → ℝ} {a b : ℝ}
    (ha : ∀ r, r ≤ a → L r = r) (hb : ∀ r, b ≤ r → L r = r) (q : X ≃ₘ^∞⟮I, I⟯ X)
    (hq : ∀ r y, q (c (r, y)) = c (L r, y)) (hq' : ∀ w, w ∉ range c → q w = w) :
    ∃ ψ : (Icc (0 : ℝ) 1 × X) ≃ₘ^∞⟮(𝓡∂ 1).prod I, (𝓡∂ 1).prod I⟯ (Icc (0 : ℝ) 1 × X),
      (∀ p : Icc (0 : ℝ) 1 × X, (p.1 : ℝ) ≤ 1 / 3 → ψ p = p) ∧
      (∀ p : Icc (0 : ℝ) 1 × X, 2 / 3 ≤ (p.1 : ℝ) → ψ p = (p.1, q.symm p.2)) ∧
      ∀ p : Icc (0 : ℝ) 1 × X, q p.2 = p.2 → ψ p = p := by
  rcases isEmpty_or_nonempty N with hN | ⟨⟨y₀⟩⟩
  · -- there are no lines: `q` fixes every point
    have hid : ∀ w, q w = w := fun w => hq' w (by rintro ⟨p, -⟩; exact hN.elim p.2)
    refine ⟨Diffeomorph.refl _ _ _, fun _ _ => rfl, fun p _ => ?_, fun _ _ => rfl⟩
    have h1 : q.symm p.2 = p.2 := by
      conv_lhs => rw [← hid p.2]
      exact q.symm_apply_apply _
    exact Prod.ext rfl h1.symm
  obtain ⟨hL, hL'⟩ := contDiff_and_deriv_pos_of_slide hc hinj ha q hq hq' y₀
  -- the step function: `0` on `(-∞, 1/3]`, `1` on `[2/3, ∞)`
  set ρ : ℝ → ℝ := fun v => Real.smoothTransition (3 * v - 1) with hρdef
  have hρ : ContDiff ℝ ∞ ρ := by
    have h : ContDiff ℝ ∞ (fun v : ℝ => 3 * v - 1) := by fun_prop
    exact Real.smoothTransition.contDiff.comp h
  have hρ0 : ∀ v, 0 ≤ ρ v := fun v => Real.smoothTransition.nonneg _
  have hρ1 : ∀ v, ρ v ≤ 1 := fun v => Real.smoothTransition.le_one _
  have hρzero : ∀ v, v ≤ 1 / 3 → ρ v = 0 := fun v hv =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hρone : ∀ v, 2 / 3 ≤ v → ρ v = 1 := fun v hv =>
    Real.smoothTransition.one_of_one_le (by linarith)
  -- the path from the identity to `L` and its inverses
  set Φ : ℝ × ℝ → ℝ := fun p => p.2 + ρ p.1 * (L p.2 - p.2) with hΦdef
  have hΦ : ContDiff ℝ ∞ Φ := by fun_prop
  obtain ⟨Γ, hΓ, hΓΦ, hΦΓ⟩ :=
    Real.exists_contDiff_inverse_interpolation hL hρ hL' hρ0 hρ1 ha hb
  have hΦfix : ∀ v r, L r = r → Φ (v, r) = r := fun v r h => by simp [hΦdef, h]
  have hΓfix : ∀ v r, L r = r → Γ (v, r) = r := by
    intro v r h
    have h1 := hΓΦ v r
    rwa [h, sub_self, mul_zero, add_zero] at h1
  have hLfix : ∀ r, r ∉ Icc a b → L r = r := by
    intro r hr
    by_contra hcon
    exact hr ⟨not_lt.1 fun h' => hcon (ha r h'.le), not_lt.1 fun h' => hcon (hb r h'.le)⟩
  -- the two self-maps of `ℝ × ([0, 1] × N)`
  set Θ : ℝ × (Icc (0 : ℝ) 1 × N) → ℝ × (Icc (0 : ℝ) 1 × N) :=
    fun p => (Φ ((p.2.1 : ℝ), p.1), p.2) with hΘdef
  set Θ' : ℝ × (Icc (0 : ℝ) 1 × N) → ℝ × (Icc (0 : ℝ) 1 × N) :=
    fun p => (Γ ((p.2.1 : ℝ), p.1), p.2) with hΘ'def
  have hcoord : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod J)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : ℝ × (Icc (0 : ℝ) 1 × N) => (((p.2.1 : Icc (0 : ℝ) 1) : ℝ), p.1)) :=
    (contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp contMDiff_snd)).prodMk_space contMDiff_fst
  have hΘ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod J)) (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod J)) ∞ Θ :=
    (hΦ.comp_contMDiff hcoord).prodMk contMDiff_snd
  have hΘ' : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod J)) (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod J)) ∞ Θ' :=
    (hΓ.comp_contMDiff hcoord).prodMk contMDiff_snd
  have h₁ : ∀ p, Θ (Θ' p) = p := fun p => Prod.ext (hΦΓ _ _) rfl
  have h₂ : ∀ p, Θ' (Θ p) = p := fun p => Prod.ext (hΓΦ _ _) rfl
  have hfix : ∀ p, p ∉ Icc a b ×ˢ (univ : Set (Icc (0 : ℝ) 1 × N)) → Θ p = p := fun p hp =>
    Prod.ext (hΦfix _ _ (hLfix _ fun h => hp ⟨h, mem_univ _⟩)) rfl
  have hfix' : ∀ p, p ∉ Icc a b ×ˢ (univ : Set (Icc (0 : ℝ) 1 × N)) → Θ' p = p := fun p hp =>
    Prod.ext (hΓfix _ _ (hLfix _ fun h => hp ⟨h, mem_univ _⟩)) rfl
  -- the lines of `[0, 1] × X`
  set c' : ℝ × (Icc (0 : ℝ) 1 × N) → Icc (0 : ℝ) 1 × X := fun p => (p.2.1, c (p.1, p.2.2))
    with hc'def
  have hc' : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod J)) ((𝓡∂ 1).prod I) ∞ c' := by
    have h : c' = Prod.map (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) c ∘
        _root_.BordismB.prodLeftComm 𝓘(ℝ, ℝ) ℝ (𝓡∂ 1) (Icc (0 : ℝ) 1) J N := rfl
    rw [h, Diffeomorph.isLocalDiffeomorph_comp_diffeomorph_iff]
    exact IsLocalDiffeomorph.prodMap
      (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph hc
  have hinj' : Injective c' := by
    rintro ⟨r, v, y⟩ ⟨r', v', y'⟩ h
    have h1 : v = v' := congrArg Prod.fst h
    have h2 : (r, y) = (r', y') := hinj (congrArg Prod.snd h)
    rw [Prod.mk.injEq] at h2
    rw [h1, h2.1, h2.2]
  have hcl : IsClosed (c' '' (Icc a b ×ˢ (univ : Set (Icc (0 : ℝ) 1 × N)))) :=
    ((isCompact_Icc.prod isCompact_univ).image hc'.contMDiff.continuous).isClosed
  -- the diffeomorphism of `[0, 1] × X`
  let ψ : (Icc (0 : ℝ) 1 × X) ≃ₘ^∞⟮(𝓡∂ 1).prod I, (𝓡∂ 1).prod I⟯ (Icc (0 : ℝ) 1 × X) :=
    { toFun := collarConj c' Θ'
      invFun := collarConj c' Θ
      left_inv := fun w => by
        rw [collarConj_collarConj hinj']
        exact collarConj_of_forall_eq hinj' h₁ w
      right_inv := fun w => by
        rw [collarConj_collarConj hinj']
        exact collarConj_of_forall_eq hinj' h₂ w
      contMDiff_toFun := contMDiff_collarConj_of_isClosed_image hc' hinj' hΘ' hcl hfix'
      contMDiff_invFun := contMDiff_collarConj_of_isClosed_image hc' hinj' hΘ hcl hfix }
  have hval : ∀ (v : Icc (0 : ℝ) 1) (r : ℝ) (y : N),
      ψ (v, c (r, y)) = (v, c (Γ ((v : ℝ), r), y)) := fun v r y =>
    collarConj_apply hinj' Θ' (r, (v, y))
  have hoff : ∀ p : Icc (0 : ℝ) 1 × X, p.2 ∉ range c → ψ p = p := fun p hp =>
    collarConj_of_notMem_range (fun ⟨p', h⟩ => hp ⟨(p'.1, p'.2.2), congrArg Prod.snd h⟩) Θ'
  refine ⟨ψ, ?_, ?_, ?_⟩
  · rintro ⟨v, w⟩ hv
    by_cases h : w ∈ range c
    · obtain ⟨⟨r, y⟩, rfl⟩ := h
      have h1 := hΓΦ v r
      rw [hρzero v hv, zero_mul, add_zero] at h1
      rw [hval, h1]
    · exact hoff _ h
  · rintro ⟨v, w⟩ hv
    by_cases h : w ∈ range c
    · obtain ⟨⟨r, y⟩, rfl⟩ := h
      have h1 := hΦΓ v r
      rw [hρone v hv, one_mul, add_sub_cancel] at h1
      have h2 : q (c (Γ ((v : ℝ), r), y)) = c (r, y) := by rw [hq, h1]
      rw [hval]
      exact Prod.ext rfl (by rw [← h2, q.symm_apply_apply])
    · have h1 : q.symm w = w := by
        conv_lhs => rw [← hq' w h]
        exact q.symm_apply_apply _
      rw [hoff _ h]
      exact Prod.ext rfl h1.symm
  · rintro ⟨v, w⟩ hw
    by_cases h : w ∈ range c
    · obtain ⟨⟨r, y⟩, rfl⟩ := h
      have h1 : L r = r := by
        have h2 : c (L r, y) = c (r, y) := (hq r y).symm.trans hw
        exact (Prod.mk.inj (hinj h2)).1
      rw [hval, hΓfix v r h1]
    · exact hoff _ h

end Slide

end Manifold

namespace Unoriented

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M P : ClosedManifold m} {X : BordismB M P}

/-- **The mapping cylinder of a slide.**  Let `c : ℝ × N → X` be an injective local
diffeomorphism and let `q` be a diffeomorphism of `X` which agrees with the collars of the two
ends near the boundary, moves the lines of `c` by `q (c (r, y)) = c (L r, y)`, where `L r = r`
for `r ≤ a` and for `b ≤ r`, and fixes the points outside the image of `c`.  Then the cylinder
over `X` is equivalent to the mapping cylinder of `q`. -/
theorem cylinder_equiv_mappingCylinder_of_slide {N : ClosedManifold m}
    {c : ℝ × N.carrier → X.carrier}
    (hc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hinj : Injective c)
    {L : ℝ → ℝ} {a b : ℝ} (ha : ∀ r, r ≤ a → L r = r) (hb : ∀ r, b ≤ r → L r = r)
    (q : X.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X.carrier)
    (hq : ∀ r y, q (c (r, y)) = c (L r, y)) (hq' : ∀ w, w ∉ range c → q w = w)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      q (X.inCollar p) = X.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
      q (X.outCollar p) = X.outCollar p) :
    (TwoBordism.cylinder X).Equiv (TwoBordism.mappingCylinder q hin hout) := by
  obtain ⟨ψ, h0, h1, hfix⟩ :=
    Manifold.exists_diffeomorph_segment_prod_of_slide hc hinj ha hb q hq hq'
  obtain ⟨ε₁, hε₁, hin'⟩ := hin
  obtain ⟨ε₂, hε₂, hout'⟩ := hout
  -- the collars of the two ends of the cylinder, for `t < 1`, stay in the outer thirds
  have hprofile : ∀ t : EuclideanHalfSpace 1, t.1 0 < min 1 (min ε₁ ε₂) →
      _root_.BordismB.collarProfile (halfLineCoord t) ≤ 1 / 3 := by
    intro t ht
    have h0 : 0 ≤ halfLineCoord t := halfLineCoord_nonneg t
    have h1 : halfLineCoord t < 1 := lt_of_lt_of_le ht (min_le_left _ _)
    unfold _root_.BordismB.collarProfile
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine ⟨ψ, min 1 (min ε₁ ε₂), lt_min one_pos (lt_min hε₁ hε₂), fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_, fun p hp => ?_⟩
  · refine h0 (_root_.BordismB.cylinderInCollar X.carrier p) ?_
    rw [_root_.BordismB.cylinderInCollar_fst]
    exact hprofile p.1 hp
  · refine h1 (_root_.BordismB.cylinderOutCollar X.carrier p) ?_
    rw [_root_.BordismB.cylinderOutCollar_fst]
    linarith [hprofile p.1 hp]
  · exact hfix _ (hin' (p.1, (cylinderDiffeomorph M p.2).2)
      (lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _))))
  · exact hfix _ (hout' (p.1, (cylinderDiffeomorph P p.2).2)
      (lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _))))

/-- The class of the mapping cylinder of a slide is the class of the cylinder. -/
theorem Class.mk_mappingCylinder_of_slide {N : ClosedManifold m}
    {c : ℝ × N.carrier → X.carrier}
    (hc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hinj : Injective c)
    {L : ℝ → ℝ} {a b : ℝ} (ha : ∀ r, r ≤ a → L r = r) (hb : ∀ r, b ≤ r → L r = r)
    (q : X.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X.carrier)
    (hq : ∀ r y, q (c (r, y)) = c (L r, y)) (hq' : ∀ w, w ∉ range c → q w = w)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      q (X.inCollar p) = X.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
      q (X.outCollar p) = X.outCollar p) :
    Class.mk (TwoBordism.mappingCylinder q hin hout) = Class.id X :=
  (Class.mk_eq_mk_iff.2
    (cylinder_equiv_mappingCylinder_of_slide hc hinj ha hb q hq hq' hin hout)).symm

end TwoBordism

end BordismB

end

end Unoriented
