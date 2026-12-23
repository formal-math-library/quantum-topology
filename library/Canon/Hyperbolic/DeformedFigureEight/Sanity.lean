/-
Tests for the deformed hyperbolic structures of the figure-eight knot and their completions.
-/
import Canon.Hyperbolic.Completion.Sanity
import Canon.Hyperbolic.DeformedFigureEight
import Canon.Hyperbolic.DevelopingPair.Sanity
import Canon.Hyperbolic.GeneralizedDehnSurgery.Sanity
import Canon.Lemmas.Hyperbolic.CuspBranch
import Canon.Lemmas.Hyperbolic.CuspDeformationPaths
import Canon.Lemmas.Hyperbolic.CuspLift
import Canon.Lemmas.Hyperbolic.CuspShapeModel

/-!
# Tests for the deformed hyperbolic structures of the figure-eight knot

The space `E_u` is defined over a complete hyperbolic structure on the complement of the
figure-eight knot together with a deformation of its holonomy; their existence is Thurston's
theorem, which is not proved here, so no space `E_u` is built. The helper notions are tested on
the model of a rank two cusp, the orbit space of `H³` by the translations by `a` and `b`, where
everything is explicit, and the notion itself by its consequences.

* `IsDeformedFigureEight.deck`: the inverse of the covering transformation of a loop carries the
  base point to the end of the lift of the loop (`deck_inv_smul`).
* Deformations of the holonomy: the matrices of `m` and `l` have the diagonal entries
  `exp (w / 2)`, `exp (-w / 2)` and `exp (v w / 2)`, `exp (-v w / 2)`
  (`IsHolonomyDeformation.apply_one_one`); at `w = 0` the eigenvalues are `1` and `-1`
  (`IsHolonomyDeformation.apply_zero`); the function `v` is determined by the family
  (`IsHolonomyDeformation.eqOn`); the family is analytic in the sense of `HolonomyAnalyticAt`
  (`IsHolonomyDeformation.holonomyAnalyticAt`); a constant family is not a deformation
  (`not_isHolonomyDeformation_const`); the lifts of the holonomies of the model deformations of
  a cusp with `b / a` in the upper half plane form one, with `v w = (b / a) w + 2 π i`
  (`isHolonomyDeformation_cuspLift`).
* The star-shaped domain: the function `v` and the family at a parameter `w` depend only on the
  germ of the family at `0` (`IsHolonomyDeformation.eqOn_inter`,
  `IsHolonomyDeformation.apply_eq_of_eventuallyEq`); a deformation restricts to star-shaped
  open subsets (`IsHolonomyDeformation.mono`) and joins `ρ 0` to `ρ w` through the parameters
  `t w` (`IsHolonomyDeformation.smul_mem`); in the model of the square cusp every analytic
  function `k` on a star-shaped domain with `k 0 = i` gives a deformation with
  `v w = w k(w) + 2 π i` (`isHolonomyDeformation_cuspBranchLift`), and the continuation of such
  a deformation around a singular parameter, on a domain that is only connected, reaches a
  parameter of the first domain with another value of `v` and is not a deformation
  (`exists_isPreconnected_ne`).
* The orientation: in a deformation `m` and `l` are horizontal translations
  (`IsHolonomyDeformation.isTranslationBy`), the upper right entries of their matrices at `0`
  have the ratio `-v'(0)` (`IsHolonomyDeformation.apply_zero_one`), so that for translations by
  `a` and `b` the derivative of `v` at `0` is the shape `b / a` of the cusp
  (`IsHolonomyDeformation.deriv_eq_div`), which lies in the upper half plane
  (`IsHolonomyDeformation.im_div_pos`); with `l` replaced by its inverse there is no deformation
  (`IsHolonomyDeformation.not_inv_right`).
* Deformed structures: in the model of a rank two cusp with `b / a` in the upper half plane the
  model deformation with parameter `u / a` is the deformed structure with parameter `u`
  (`isDeformedStructure_cuspDeformation`), for `u ≠ 0` only with `v = (b / a) u + 2 π i`
  (`isDeformedStructure_cuspDeformation_iff`); for
  `u = 0` it is the complete structure (`isDeformedStructure_developingPair`), which is not a
  deformed structure for `u ≠ 0` (`not_isDeformedStructure_developingPair`); the collar of the
  model deformation has the holonomy `ρ_u` but is not a deformed structure
  (`not_isDeformedStructure_cuspCollar`). The deformed rank two cusp has a completion, which has
  new points exactly for `u ≠ 0` (`exists_isDeformedStructure_isMetricCompletion_cuspModel`).
  In general a deformed structure with `u = 0` is complete with `v = 2 π i` and coefficient `∞`
  (`IsDeformedStructure.of_zero`), and it is isometric to the complete structure, so that its
  choice is harmless (`IsDeformedStructure.exists_homeomorph_of_zero`). A deformed structure has
  the generalized Dehn surgery coefficient `(p, q)` with `p u + q (v - 2 π i) = 2 π i`
  (`IsDeformedStructure.hasDehnSurgeryCoefficient`); it is joined to the complete structure by a
  path on which `m` has the eigenvalue `exp (t u / 2)` at the time `t`
  (`IsDeformedStructure.exists_path`); its holonomy on `m` and `l` is given by upper triangular
  matrices with the eigenvalues of the source (`IsDeformedStructure.exists_hol_eq`); with the
  inverses of `m` and `l` it is the deformed structure with parameter `-u`
  (`IsDeformedStructure.inv`).
* The spaces `E_u`: complete metric spaces in which the complement is dense, with finite
  distances on the complement (`IsDeformedFigureEight.exists_emetricSpace`); `E_0` is the
  complement itself with the distance of a complete hyperbolic structure
  (`IsDeformedFigureEight.bijective_of_zero`), and conversely the complement with a complete
  structure whose holonomy has a deformation is `E_0` (`isDeformedFigureEight_zero_id`); the
  notion is invariant under distance-preserving bijections (`IsDeformedFigureEight.of_equiv`);
  the constant `∞` is not the distance of any `E_u` (`not_isDeformedFigureEight_top`).
-/

noncomputable section

namespace Hyperbolic

open Complex Matrix Topology DevelopingPair
open scoped ENNReal

namespace IsDeformedFigureEight

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-! ### The covering transformation of a loop -/

/-- **The convention of `deck`.** The inverse of the covering transformation `deck S p x` of the
class `x` of a loop carries the point `p` to the end of the lift of the loop that starts at
`p`, which is the image of `p` under the monodromy of `x`. -/
theorem deck_inv_smul (S : CompleteStructure X) (p : UpperHalfSpace)
    (x : FundamentalGroup X (S.proj p)) :
    (deck S p x)⁻¹ • p =
      (S.proj_isQuotientCoveringMap.isCoveringMap.monodromy x ⟨p, rfl⟩ : UpperHalfSpace) :=
  S.proj_isQuotientCoveringMap.unop_fundamentalGroupToMulOpposite_smul

/-! ### Deformations of the holonomy -/

/-- The second diagonal entries: in a deformation of the holonomy the matrices of `m` and `l`
are upper triangular with the diagonal entries `exp (w / 2)`, `exp (-w / 2)` and
`exp (v w / 2)`, `exp (-v w / 2)`. -/
theorem IsHolonomyDeformation.apply_one_one {m l : S.Γ} {U : Set ℂ}
    {ρ : ℂ → S.Γ →* SpecialLinearGroup (Fin 2) ℂ} {v : ℂ → ℂ}
    (h : IsHolonomyDeformation S m l U ρ v) {w : ℂ} (hw : w ∈ U) :
    ρ w m 1 1 = exp (-(w / 2)) ∧ ρ w l 1 1 = exp (-(v w / 2)) := by
  obtain ⟨-, -, -, -, -, hm, -, -, -, hl⟩ := h
  have key : ∀ (A : SpecialLinearGroup (Fin 2) ℂ) (x : ℂ), A 1 0 = 0 → A 0 0 = exp (x / 2) →
      A 1 1 = exp (-(x / 2)) := by
    intro A x h10 h00
    have hdet := A.det_coe
    rw [Matrix.det_fin_two, h10, h00, mul_zero, sub_zero] at hdet
    rw [Complex.exp_neg]
    exact eq_inv_of_mul_eq_one_right hdet
  exact ⟨key _ _ (hm w hw).1 (hm w hw).2, key _ _ (hl w hw).1 (hl w hw).2⟩

/-- **The eigenvalues at the complete structure.** At the parameter `0` the matrix of `m` has
the diagonal entries `1`, `1` and the matrix of `l` has the diagonal entries `-1`, `-1`: the
longitude has the eigenvalue `-1`. -/
theorem IsHolonomyDeformation.apply_zero {m l : S.Γ} {U : Set ℂ}
    {ρ : ℂ → S.Γ →* SpecialLinearGroup (Fin 2) ℂ} {v : ℂ → ℂ}
    (h : IsHolonomyDeformation S m l U ρ v) : ρ 0 m 0 0 = 1 ∧ ρ 0 l 0 0 = -1 := by
  obtain ⟨-, -, h0, -, -, hm, -, hv, -, hl⟩ := h
  refine ⟨?_, ?_⟩
  · rw [(hm 0 h0).2, zero_div, Complex.exp_zero]
  · rw [(hl 0 h0).2, hv]
    have : (2 * Real.pi * I / 2 : ℂ) = Real.pi * I := by ring
    rw [this, Complex.exp_pi_mul_I]

/-- **No other branch.** The function `v` of a deformation of the holonomy depends only on the
germ of the family at `0`: if the matrices of `l` in two deformations agree for the parameters
near `0`, the two functions agree at every parameter that lies in both domains. The functions
are analytic on the intersection of the domains, which is star-shaped about `0`, hence
connected, and near `0` they are equal, having the value `2 π i` at `0` and halves with the same
exponential. For domains that are only connected this fails (`exists_isPreconnected_ne`). -/
theorem IsHolonomyDeformation.eqOn_inter {m l : S.Γ} {U U' : Set ℂ}
    {ρ ρ' : ℂ → S.Γ →* SpecialLinearGroup (Fin 2) ℂ} {v v' : ℂ → ℂ}
    (h : IsHolonomyDeformation S m l U ρ v) (h' : IsHolonomyDeformation S m l U' ρ' v')
    (hev : ∀ᶠ w in 𝓝 (0 : ℂ), ρ w l = ρ' w l) : Set.EqOn v v' (U ∩ U') := by
  obtain ⟨hU, hstar, h0, -, -, -, hva, hv0, -, hl⟩ := h
  obtain ⟨hU', hstar', h0', -, -, -, hva', hv0', -, hl'⟩ := h'
  have hconn : IsPreconnected (U ∩ U') :=
    ((hstar.inter hstar').isPathConnected ⟨h0, h0'⟩).isConnected.isPreconnected
  refine (hva.mono Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (hva'.mono Set.inter_subset_right) hconn ⟨h0, h0'⟩ ?_
  have hcont : ContinuousAt (fun w => v w - v' w) 0 :=
    (hva 0 h0).continuousAt.sub (hva' 0 h0').continuousAt
  have hsmall : ∀ᶠ w in 𝓝 (0 : ℂ), ‖v w - v' w‖ < 1 := by
    have h1 := hcont.norm
    have h2 : ‖v 0 - v' 0‖ < 1 := by rw [hv0, hv0', sub_self, norm_zero]; exact one_pos
    exact h1.eventually (gt_mem_nhds h2)
  filter_upwards [hsmall, hU.mem_nhds h0, hU'.mem_nhds h0', hev] with w hw hwU hwU' hρ
  have hexp : exp (v w / 2) = exp (v' w / 2) := by
    rw [← (hl w hwU).2, ← (hl' w hwU').2, hρ]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have hd : v w - v' w = n * (4 * Real.pi * I) := by linear_combination 2 * hn
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [Int.cast_zero, zero_mul] at hd
    exact sub_eq_zero.1 hd
  · exfalso
    rw [hd, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hw
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have h2 : ‖(4 : ℂ)‖ = 4 := by simp
    rw [h2] at hw
    nlinarith [Real.two_le_pi, abs_nonneg (n : ℝ)]

/-- **The function for the longitude is unique.** A deformation of the holonomy determines its
function `v` on the domain `U`: two analytic functions with the value `2 π i` at `0` whose
halves have the same exponential agree on `U`. -/
theorem IsHolonomyDeformation.eqOn {m l : S.Γ} {U : Set ℂ}
    {ρ : ℂ → S.Γ →* SpecialLinearGroup (Fin 2) ℂ} {v v' : ℂ → ℂ}
    (h : IsHolonomyDeformation S m l U ρ v) (h' : IsHolonomyDeformation S m l U ρ v') :
    Set.EqOn v v' U := by
  have key := h.eqOn_inter h' (Filter.Eventually.of_forall fun _ => rfl)
  rwa [Set.inter_self] at key

/-- **The family is determined by its germ at `0`.** If the matrices of an element `γ` in two
deformations of the holonomy agree for the parameters near `0`, they agree at every parameter
that lies in both domains: the matrix at `w` is the analytic continuation of the germ at `0`
along the segment from `0` to `w`. -/
theorem IsHolonomyDeformation.apply_eq_of_eventuallyEq {m l : S.Γ} {U U' : Set ℂ}
    {ρ ρ' : ℂ → S.Γ →* SpecialLinearGroup (Fin 2) ℂ} {v v' : ℂ → ℂ}
    (h : IsHolonomyDeformation S m l U ρ v) (h' : IsHolonomyDeformation S m l U' ρ' v')
    {γ : S.Γ} (hev : ∀ᶠ w in 𝓝 (0 : ℂ), ρ w γ = ρ' w γ) {w : ℂ} (hw : w ∈ U ∩ U') :
    ρ w γ = ρ' w γ := by
  obtain ⟨-, hstar, h0, -, han, -⟩ := h
  obtain ⟨-, hstar', h0', -, han', -⟩ := h'
  have hconn : IsPreconnected (U ∩ U') :=
    ((hstar.inter hstar').isPathConnected ⟨h0, h0'⟩).isConnected.isPreconnected
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  exact ((han γ i j).mono Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    ((han' γ i j).mono Set.inter_subset_right) hconn ⟨h0, h0'⟩
    (hev.mono fun z hz => by simp only [hz]) hw

/-- **Restriction.** A deformation of the holonomy restricts to every open subset of its domain
that is star-shaped about `0`. -/
theorem IsHolonomyDeformation.mono {m l : S.Γ} {U V : Set ℂ}
    {ρ : ℂ → S.Γ →* SpecialLinearGroup (Fin 2) ℂ} {v : ℂ → ℂ}
    (h : IsHolonomyDeformation S m l U ρ v) (hV : IsOpen V) (hstar : StarConvex ℝ (0 : ℂ) V)
    (h0 : (0 : ℂ) ∈ V) (hVU : V ⊆ U) : IsHolonomyDeformation S m l V ρ v := by
  obtain ⟨-, -, -, hlift, han, hm, hva, hv0, hpos, hl⟩ := h
  exact ⟨hV, hstar, h0, hlift, fun γ i j => (han γ i j).mono hVU, fun w hw => hm w (hVU hw),
    hva.mono hVU, hv0, hpos, fun w hw => hl w (hVU hw)⟩

/-- **The parameters between `0` and `w`.** The domain of a deformation of the holonomy contains
the parameter `t w` for every `w` in it and every `t` in `[0, 1]`: the family joins the lift of
the holonomy of the complete structure to `ρ w` through the homomorphisms `ρ (t w)`, in which
`m` has the eigenvalue `exp (t w / 2)`. -/
theorem IsHolonomyDeformation.smul_mem {m l : S.Γ} {U : Set ℂ}
    {ρ : ℂ → S.Γ →* SpecialLinearGroup (Fin 2) ℂ} {v : ℂ → ℂ}
    (h : IsHolonomyDeformation S m l U ρ v) {w : ℂ} (hw : w ∈ U) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : (t : ℂ) * w ∈ U ∧ ρ ((t : ℂ) * w) m 0 0 = exp ((t : ℂ) * w / 2) := by
  have hmem : (t : ℂ) * w ∈ U := by
    have key := h.2.1 hw (sub_nonneg.2 ht1) ht0 (sub_add_cancel 1 t)
    rwa [smul_zero, zero_add, Complex.real_smul] at key
  exact ⟨hmem, (h.2.2.2.2.2.1 _ hmem).2⟩

/-- **The family of holonomies is analytic in the sense of `HolonomyAnalyticAt`.** The Möbius
transformations of a deformation of the holonomy form a family of homomorphisms to the
isometries of `H³` that depends analytically on the parameter at each point of the domain. -/
theorem IsHolonomyDeformation.holonomyAnalyticAt {m l : S.Γ} {U : Set ℂ}
    {ρ : ℂ → S.Γ →* SpecialLinearGroup (Fin 2) ℂ} {v : ℂ → ℂ}
    (h : IsHolonomyDeformation S m l U ρ v) {w₀ : ℂ} (hw₀ : w₀ ∈ U) :
    HolonomyAnalyticAt ℂ (fun w => moebius.comp (ρ w)) w₀ := fun γ =>
  ⟨fun w => ρ w γ, fun i j => h.2.2.2.2.1 γ i j w₀ hw₀, Filter.Eventually.of_forall fun _ => rfl⟩

/-- **Non-example: a constant family.** A family that does not depend on the parameter is not a
deformation of the holonomy: the eigenvalue `exp (w / 2)` of `m` varies with `w`. -/
theorem not_isHolonomyDeformation_const (m l : S.Γ) (U : Set ℂ)
    (ρ₀ : S.Γ →* SpecialLinearGroup (Fin 2) ℂ) (v : ℂ → ℂ) :
    ¬ IsHolonomyDeformation S m l U (fun _ => ρ₀) v := by
  rintro ⟨hU, -, h0, -, -, hm, -⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 h0
  have hmem : ((ε / 2 : ℝ) : ℂ) ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have h1 := (hm _ hmem).2
  rw [(hm 0 h0).2, zero_div, Complex.exp_zero] at h1
  have h2 : Real.exp (ε / 2 / 2) = 1 := by
    have := congrArg Complex.re h1
    rw [Complex.one_re] at this
    rw [this]
    have h3 : (((ε / 2 : ℝ) : ℂ) / 2) = ((ε / 2 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h3, Complex.exp_ofReal_re]
  have h4 : (0 : ℝ) < ε / 2 / 2 := by linarith
  linarith [Real.add_one_lt_exp h4.ne']


/-- **The cusp is at `∞`.** In a deformation of the holonomy the elements `m` and `l` are
horizontal translations, by the upper right entry of the matrix of `m` at the parameter `0` and
by the negative of that of `l`: the matrices at `0` are upper triangular with the diagonal
entries `1`, `1` and `-1`, `-1`, and they lift `m` and `l`. -/
theorem IsHolonomyDeformation.isTranslationBy {m l : S.Γ} {U : Set ℂ}
    {ρ : ℂ → S.Γ →* SpecialLinearGroup (Fin 2) ℂ} {v : ℂ → ℂ}
    (h : IsHolonomyDeformation S m l U ρ v) :
    IsTranslationBy m (ρ 0 m 0 1) ∧ IsTranslationBy l (-(ρ 0 l 0 1)) := by
  have hz := h.apply_zero
  obtain ⟨-, -, h0, hlift, -, hm, -, -, -, hl⟩ := h
  have key : ∀ (A : SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace), A 1 0 = 0 →
      (A 0 0 = 1 ∨ A 0 0 = -1) →
      moebius A p = UpperHalfSpace.mk (p.z + A 0 0 * A 0 1) p.t p.t_pos := by
    intro A p h10 h00
    refine UpperHalfSpace.ext ?_ ?_
    · rw [moebius_apply, smul_z_of_lower_left_eq_zero A h10]
      rcases h00 with h00 | h00 <;> rw [h00] <;> simp
    · rw [moebius_apply, smul_t_of_lower_left_eq_zero A h10]
      rcases h00 with h00 | h00 <;> rw [h00] <;> simp
  refine ⟨fun p => ?_, fun p => ?_⟩
  · rw [← hlift m, key _ p (hm 0 h0).1 (Or.inl hz.1), hz.1, one_mul]
  · rw [← hlift l, key _ p (hl 0 h0).1 (Or.inr hz.2), hz.2, neg_one_mul]

/-- **The upper right entries at the complete structure.** In a deformation of the holonomy
the upper right entries of the matrices of `l` and `m` at the parameter `0` have the ratio
`-v'(0)`: the matrices of `m` and `l` commute for every parameter, which gives an identity
between their upper right entries and their eigenvalues, and this identity is differentiated
at `0`. -/
theorem IsHolonomyDeformation.apply_zero_one {m l : S.Γ} {U : Set ℂ}
    {ρ : ℂ → S.Γ →* SpecialLinearGroup (Fin 2) ℂ} {v : ℂ → ℂ}
    (h : IsHolonomyDeformation S m l U ρ v) : ρ 0 l 0 1 = -(deriv v 0 * ρ 0 m 0 1) := by
  have h11 : ∀ w ∈ U, ρ w m 1 1 = exp (-(w / 2)) ∧ ρ w l 1 1 = exp (-(v w / 2)) :=
    fun w hw => h.apply_one_one hw
  have hc : m * l = l * m := by
    obtain ⟨htm, htl⟩ := h.isTranslationBy
    refine Subtype.ext (IsometryEquiv.ext fun p => ?_)
    show (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) ((l : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) =
      (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) ((m : UpperHalfSpace ≃ᵢ UpperHalfSpace) p)
    rw [htl p, htm p, htm, htl]
    exact UpperHalfSpace.ext (add_right_comm _ _ _) rfl
  obtain ⟨hU, -, h0, -, han, hm, hva, hv0, -, hl⟩ := h
  have hid : ∀ w ∈ U, ρ w l 0 1 * (exp (w / 2) - exp (-(w / 2))) =
      ρ w m 0 1 * (exp (v w / 2) - exp (-(v w / 2))) := by
    intro w hw
    have hcomm : ρ w m * ρ w l = ρ w l * ρ w m := by rw [← map_mul, ← map_mul, hc]
    have h01 := congrArg (fun A : SpecialLinearGroup (Fin 2) ℂ => A 0 1) hcomm
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at h01
    rw [(hm w hw).2, (hl w hw).2, (h11 w hw).1, (h11 w hw).2] at h01
    linear_combination h01
  have hB : HasDerivAt (fun w => ρ w l 0 1) (deriv (fun w => ρ w l 0 1) 0) 0 :=
    (han l 0 1 0 h0).differentiableAt.hasDerivAt
  have hA : HasDerivAt (fun w => ρ w m 0 1) (deriv (fun w => ρ w m 0 1) 0) 0 :=
    (han m 0 1 0 h0).differentiableAt.hasDerivAt
  have hv : HasDerivAt v (deriv v 0) 0 := (hva 0 h0).differentiableAt.hasDerivAt
  have hs := (((hasDerivAt_id (0 : ℂ)).div_const 2).cexp).sub
    (((hasDerivAt_id (0 : ℂ)).div_const 2).neg.cexp)
  have hcv := ((hv.div_const 2).cexp).sub ((hv.div_const 2).neg.cexp)
  have hF := hB.mul hs
  have hG := hA.mul hcv
  have hEq : (fun w => ρ w l 0 1 * (exp (w / 2) - exp (-(w / 2)))) =ᶠ[𝓝 0]
      fun w => ρ w m 0 1 * (exp (v w / 2) - exp (-(v w / 2))) := by
    filter_upwards [hU.mem_nhds h0] with w hw using hid w hw
  have key := hF.unique (hG.congr_of_eventuallyEq hEq)
  have e3 : exp (v 0 / 2) = -1 := by
    rw [hv0]
    have : (2 * Real.pi * I / 2 : ℂ) = Real.pi * I := by ring
    rw [this, Complex.exp_pi_mul_I]
  have e4 : exp (-(v 0 / 2)) = -1 := by rw [Complex.exp_neg, e3]; norm_num
  simp only [id, zero_div, neg_zero, Complex.exp_zero, e3, e4, Pi.sub_apply, Pi.neg_apply]
    at key
  linear_combination key

/-- **The derivative of `v` at `0` is the shape of the cusp.** If `m` and `l` are the horizontal
translations by `a ≠ 0` and `b`, then in every deformation of the holonomy normalised at `m`
and `l` the derivative of `v` at `0` is the ratio `b / a`. -/
theorem IsHolonomyDeformation.deriv_eq_div {m l : S.Γ} {U : Set ℂ}
    {ρ : ℂ → S.Γ →* SpecialLinearGroup (Fin 2) ℂ} {v : ℂ → ℂ}
    (h : IsHolonomyDeformation S m l U ρ v) {a b : ℂ} (hm : IsTranslationBy m a)
    (hl : IsTranslationBy l b) (ha : a ≠ 0) : deriv v 0 = b / a := by
  have h01 := h.apply_zero_one
  obtain ⟨htm, htl⟩ := h.isTranslationBy
  have hma : ρ 0 m 0 1 = a := by
    have := congrArg UpperHalfSpace.z ((htm (UpperHalfSpace.mk 0 1 one_pos)).symm.trans
      (hm (UpperHalfSpace.mk 0 1 one_pos)))
    simpa using this
  have hlb : -(ρ 0 l 0 1) = b := by
    have := congrArg UpperHalfSpace.z ((htl (UpperHalfSpace.mk 0 1 one_pos)).symm.trans
      (hl (UpperHalfSpace.mk 0 1 one_pos)))
    simpa using this
  rw [hma] at h01
  rw [eq_div_iff ha]
  linear_combination h01 + hlb

/-- **The orientation.** If `m` and `l` are the horizontal translations by `a ≠ 0` and `b` and
the holonomy has a deformation normalised at `m` and `l`, then `b / a` lies in the upper half
plane. The mirror image of such a cusp, with the translations by the complex conjugates of `a`
and `b`, has no deformation of its holonomy. -/
theorem IsHolonomyDeformation.im_div_pos {m l : S.Γ} {U : Set ℂ}
    {ρ : ℂ → S.Γ →* SpecialLinearGroup (Fin 2) ℂ} {v : ℂ → ℂ}
    (h : IsHolonomyDeformation S m l U ρ v) {a b : ℂ} (hm : IsTranslationBy m a)
    (hl : IsTranslationBy l b) (ha : a ≠ 0) : 0 < (b / a).im := by
  rw [← h.deriv_eq_div hm hl ha]
  exact h.2.2.2.2.2.2.2.2.1

/-- **Non-example: the longitude reversed.** If the holonomy has a deformation normalised at
`m ≠ 1` and `l`, it has none normalised at `m` and the inverse of `l`, whatever the domain, the
family and the function: the direction of `l` with respect to `m` is determined. -/
theorem IsHolonomyDeformation.not_inv_right {m l : S.Γ} {U : Set ℂ}
    {ρ : ℂ → S.Γ →* SpecialLinearGroup (Fin 2) ℂ} {v : ℂ → ℂ}
    (h : IsHolonomyDeformation S m l U ρ v) (hm1 : m ≠ 1) (U' : Set ℂ)
    (ρ' : ℂ → S.Γ →* SpecialLinearGroup (Fin 2) ℂ) (v' : ℂ → ℂ) :
    ¬ IsHolonomyDeformation S m l⁻¹ U' ρ' v' := by
  intro h'
  obtain ⟨htm, htl⟩ := h.isTranslationBy
  have ha : ρ 0 m 0 1 ≠ 0 := by
    intro h0
    apply hm1
    refine Subtype.ext (IsometryEquiv.ext fun p => ?_)
    rw [htm p, h0, add_zero]
    rfl
  have htl' : IsTranslationBy (l⁻¹ : S.Γ) (-(-(ρ 0 l 0 1))) := by
    intro p
    have hq : (l : UpperHalfSpace ≃ᵢ UpperHalfSpace)
        (UpperHalfSpace.mk (p.z + -(-(ρ 0 l 0 1))) p.t p.t_pos) = p := by
      rw [htl]
      exact UpperHalfSpace.ext (by simp) rfl
    show (l : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ p = _
    conv_lhs => rw [← hq]
    exact IsometryEquiv.inv_apply_self _ _
  have h1 := h.im_div_pos htm htl ha
  have h2 := h'.im_div_pos htm htl' ha
  rw [neg_div, Complex.neg_im] at h2
  linarith

section Model

/-- **Example: the model family.** Let the group of `S` consist of horizontal translations and
be generated by the translations `m` by `a` and `l` by `b`, with `b / a` in the upper half
plane: the model of a rank two cusp. The lifts `cuspLift hΓ _ (w / a)` of the holonomies of the
model deformations, defined for all complex `w`, form a deformation of the holonomy, with the
function `v w = (b / a) w + 2 π i`. -/
theorem isHolonomyDeformation_cuspLift (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, IsTranslationBy γ c) {a b : ℂ}
    {m l : S.Γ} (hm : IsTranslationBy m a) (hl : IsTranslationBy l b)
    (hab : LinearIndependent ℝ ![a, b]) (hpos : 0 < (b / a).im)
    (hgen : ∀ γ ∈ S.Γ, γ ∈ Subgroup.closure
      {(m : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l : UpperHalfSpace ≃ᵢ UpperHalfSpace)}) :
    IsHolonomyDeformation S m l Set.univ
      (fun w => cuspLift hΓ (exists_int_latticeIndex_shiftOf hm hl hab hgen) (w / a))
      (fun w => b / a * w + 2 * Real.pi * I) := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [LinearIndependent.pair_iff] at hab
    exact one_ne_zero (hab 1 0 (by simp)).1
  set hint := exists_int_latticeIndex_shiftOf hm hl hab hgen
  have hderiv : deriv (fun w : ℂ => b / a * w + 2 * Real.pi * I) 0 = b / a := by
    rw [deriv_add_const, deriv_const_mul_field, deriv_id'', mul_one]
  refine ⟨isOpen_univ, starConvex_univ 0, Set.mem_univ _, fun γ => ?_, fun γ i j w₀ _ => ?_,
    fun w _ => ⟨?_, ?_⟩, fun w₀ _ => by fun_prop, by simp, by rw [hderiv]; exact hpos,
    fun w _ => ⟨?_, ?_⟩⟩
  · show moebius (cuspLift hΓ hint (0 / a) γ) = _
    rw [zero_div]
    exact moebius_cuspLift_zero hΓ hint γ
  · exact (analyticAt_cuspLiftMatrix a b (shiftOf γ) (w₀ / a) i j).comp
      (f := fun w : ℂ => w / a) (by fun_prop)
  · rw [cuspLift_apply hΓ hint _ m hm]
    rfl
  · rw [cuspLift_apply hΓ hint _ m hm, cuspLiftMatrix_upper_left, latticeIndex_left hab]
    congr 1
    field_simp
    simp
  · rw [cuspLift_apply hΓ hint _ l hl]
    rfl
  · rw [cuspLift_apply hΓ hint _ l hl, cuspLiftMatrix_upper_left, latticeIndex_right hab]
    congr 1
    field_simp
    simp

/-- **Example: the model deformations are the deformed structures.** In the model of a rank two
cusp with `b / a` in the upper half plane, for every complex number `u` the model deformation
with parameter `u / a` is the deformed structure with parameter `u`, and the parameter of `l` is
`v = (b / a) u + 2 π i`: the holonomy of `m` has the eigenvalue `exp (u / 2)`, and the end has
the complex lengths `u` and `v - 2 π i = (b / a) u`. -/
theorem isDeformedStructure_cuspDeformation (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, IsTranslationBy γ c)
    {a b : ℂ} {m l : S.Γ} (hm : IsTranslationBy m a) (hl : IsTranslationBy l b)
    (hab : LinearIndependent ℝ ![a, b]) (hpos : 0 < (b / a).im)
    (hgen : ∀ γ ∈ S.Γ, γ ∈ Subgroup.closure
      {(m : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l : UpperHalfSpace ≃ᵢ UpperHalfSpace)}) (u : ℂ) :
    IsDeformedStructure S m l u (b / a * u + 2 * Real.pi * I) (cuspDeformation hΓ (u / a)) := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [LinearIndependent.pair_iff] at hab
    exact one_ne_zero (hab 1 0 (by simp)).1
  refine ⟨⟨Set.univ, _, _, cuspDeformationPath hΓ (u / a),
    isHolonomyDeformation_cuspLift hΓ hm hl hab hpos hgen, Set.mem_univ _, rfl, fun t γ => ?_⟩,
    ?_, ?_⟩
  · rw [cuspDeformationPath_apply, ← mul_div_assoc]
    exact (moebius_cuspLift hΓ _ _ γ).symm
  · have h1 : u / a * a = u := by field_simp
    have h2 : u / a * b = b / a * u + 2 * Real.pi * I - 2 * Real.pi * I := by
      field_simp
      ring
    obtain ⟨L, hL⟩ := exists_linearMap_apply_eq (u / a * a) (u / a * b)
    have e : ∀ x y : ℝ, L (x, y) = u / a * (x * a + y * b) := fun x y => by
      rw [hL]
      ring
    refine ⟨_, L, isComplexLength_cuspDeformation hΓ hm hl hab hgen (u / a) e, ?_, ?_, ?_⟩
    · rcases eq_or_ne (u / a) 0 with h0 | h0
      · rw [h0, cuspDeformation_zero]
        exact Or.inl (isCuspEnd_developingPair hm hl)
      · exact Or.inr (isTubeEndAlong_cuspDeformation hΓ hm hl h0 e)
    · rw [← h1]
      simpa using hL 1 0
    · rw [← h2]
      simpa using hL 0 1
  · rintro rfl
    rw [zero_div, cuspDeformation_zero]
    exact isComplete_developingPair S

/-- **The case `u = 0` of the model.** In the model of a rank two cusp with `b / a` in the upper
half plane the complete structure is the deformed structure with parameter `0`, and the
parameter of `l` is `2 π i`. -/
theorem isDeformedStructure_developingPair (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, IsTranslationBy γ c)
    {a b : ℂ} {m l : S.Γ} (hm : IsTranslationBy m a) (hl : IsTranslationBy l b)
    (hab : LinearIndependent ℝ ![a, b]) (hpos : 0 < (b / a).im)
    (hgen : ∀ γ ∈ S.Γ, γ ∈ Subgroup.closure
      {(m : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l : UpperHalfSpace ≃ᵢ UpperHalfSpace)}) :
    IsDeformedStructure S m l 0 (2 * Real.pi * I) S.developingPair := by
  have h := isDeformedStructure_cuspDeformation hΓ hm hl hab hpos hgen 0
  rwa [zero_div, cuspDeformation_zero, mul_zero, zero_add] at h

/-- **The value of `v` in the model.** For `u ≠ 0`, and `b / a` in the upper half plane, the
model deformation with parameter `u / a` is the deformed structure with parameter `u` only with
`v = (b / a) u + 2 π i` for `l`: the complex length `v - 2 π i` of `l` is determined by the
structure, so the shift by `2 π i` matters. -/
theorem isDeformedStructure_cuspDeformation_iff (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, IsTranslationBy γ c)
    {a b : ℂ} {m l : S.Γ} (hm : IsTranslationBy m a) (hl : IsTranslationBy l b)
    (hab : LinearIndependent ℝ ![a, b]) (hpos : 0 < (b / a).im)
    (hgen : ∀ γ ∈ S.Γ, γ ∈ Subgroup.closure
      {(m : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l : UpperHalfSpace ≃ᵢ UpperHalfSpace)})
    {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    IsDeformedStructure S m l u v (cuspDeformation hΓ (u / a)) ↔
      v = b / a * u + 2 * Real.pi * I := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [LinearIndependent.pair_iff] at hab
    exact one_ne_zero (hab 1 0 (by simp)).1
  refine ⟨fun h => ?_, fun h => h ▸ isDeformedStructure_cuspDeformation hΓ hm hl hab hpos hgen u⟩
  have h1 : u / a * a = u := by field_simp
  obtain ⟨g, L, hL, -, e1, e2⟩ := h.2.1
  rcases hL.eq_or_eq_neg_of_cuspDeformation hΓ hm hl (div_ne_zero hu ha) hab with e | e
  · have h2 := e 0 1
    rw [e2] at h2
    rw [sub_eq_iff_eq_add] at h2
    rw [h2]
    push_cast
    field_simp
    ring
  · have h2 := e 1 0
    rw [e1] at h2
    push_cast at h2
    rw [zero_mul, add_zero, one_mul, h1] at h2
    exact absurd (by linear_combination h2 / 2 : u = 0) hu

/-- **Non-example: the complete structure for `u ≠ 0`.** In the model of a rank two cusp the
complete structure is not a deformed structure with parameter `u ≠ 0`, whatever `v`: its end is
a cusp, with the complex lengths `0` and `0` only. -/
theorem not_isDeformedStructure_developingPair {a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b) {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    ¬ IsDeformedStructure S m l u v S.developingPair := fun h => by
  obtain ⟨g, L, hL, -, e1, -⟩ := h.2.1
  rw [((isComplexLength_developingPair_iff hm hl).1 hL).2, LinearMap.zero_apply] at e1
  exact hu e1.symm

/-- **Non-example: the holonomy alone does not make a deformed structure.** The collar of the
model deformation with parameter `u / a`, for `u ≠ 0`, has the holonomy of the model
deformation, which is the holonomy `ρ_u` of the model family, but it is not a deformed
structure, whatever `v`: its end is not developed onto a deleted neighbourhood of a geodesic,
and it is no cusp either, although it has a complex length. -/
theorem not_isDeformedStructure_cuspCollar (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, IsTranslationBy γ c)
    {a b : ℂ} {m l : S.Γ} (hm : IsTranslationBy m a) (hl : IsTranslationBy l b)
    (hab : LinearIndependent ℝ ![a, b]) {u : ℂ} (hu : u ≠ 0) {σ : ℝ} (hσ : σ ≠ 0) (v : ℂ) :
    (cuspCollar hΓ (u / a) σ).hol = (cuspDeformation hΓ (u / a)).hol ∧
      ¬ IsDeformedStructure S m l u v (cuspCollar hΓ (u / a) σ) := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [LinearIndependent.pair_iff] at hab
    exact one_ne_zero (hab 1 0 (by simp)).1
  refine ⟨rfl, fun h => ?_⟩
  have hw := div_ne_zero hu ha
  obtain ⟨g, L, -, hc | ht, -⟩ := h.2.1
  · rcases re_ne_zero_or_of_linearIndependent (linearIndependent_mul_left hw hab) with h1 | h1
    · exact not_isCuspEnd_cuspCollar hΓ l hm h1 hc
    · exact not_isCuspEnd_cuspCollar hΓ m hl h1 hc.symm
  · exact not_isTubeEnd_cuspCollar hΓ hm hl hw hab hσ _ _ ht.isTubeEnd

end Model

/-! ### The star-shaped domain -/

section Branch

/-- **Example: a deformation with a prescribed function.** Let the group of `S` consist of
horizontal translations by complex numbers with integral imaginary part, and let `m` and `l` be
the translations by `1` and `i`, as in the model of the square cusp. For every function `k`
that is analytic on an open set `U`, star-shaped about `0`, with `k 0 = i`, the family
`w ↦ cuspBranchLift hΓ him w (k w)` is a deformation of the holonomy, with the function
`v w = w k(w) + 2 π i`. So in the model of a cusp alone the function `v` is arbitrary, apart
from its value and its derivative at `0`: the relation between the eigenvalues of the meridian
and the longitude comes from the knot group. -/
theorem isHolonomyDeformation_cuspBranchLift (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, IsTranslationBy γ c)
    (him : ∀ γ ∈ S.Γ, ∃ n : ℤ, (shiftOf γ).im = n) {m l : S.Γ} (hm : IsTranslationBy m 1)
    (hl : IsTranslationBy l I) {U : Set ℂ} (hU : IsOpen U) (hstar : StarConvex ℝ (0 : ℂ) U)
    (h0 : (0 : ℂ) ∈ U) {k : ℂ → ℂ} (hk : AnalyticOnNhd ℂ k U) (hk0 : k 0 = I) :
    IsHolonomyDeformation S m l U (fun w => cuspBranchLift hΓ him w (k w))
      (fun w => w * k w + 2 * Real.pi * I) :=
  ⟨hU, hstar, h0, cuspBranchLift_spec hΓ him h0 hk hk0 hm hl⟩

/-- **Why the domain is star-shaped.** In the model of the square cusp, the orbit space of `H³`
by the translations by `1` and `i`, there are a deformation of the holonomy `ρ`, with the
function `v`, on the plane slit along `(-∞, -1]`, which is star-shaped about `0`, and a second
family `ρ'` with a function `v'` on the plane slit along `-1 + i [0, ∞)`, which is open and
connected and contains `0` but is not star-shaped about `0`, such that: the family `ρ'` with
`v'` is a deformation of the holonomy on every open subset of its domain that is star-shaped
about `0`; the two families
agree for the parameters near `0`; and at the parameter `-2 + i`, which lies in both domains,
the functions `v` and `v'` have different values. The family `ρ'` continues `ρ` analytically
around the singular parameter `-1` and reaches the parameter `-2 + i` on another branch; on its
connected domain it is not a deformation of the holonomy. -/
theorem exists_isPreconnected_ne :
    ∃ (U U' : Set ℂ)
      (ρ ρ' : ℂ → (cuspModel 1 I linearIndependent_one_I).Γ →* SpecialLinearGroup (Fin 2) ℂ)
      (v v' : ℂ → ℂ),
      IsHolonomyDeformation (cuspModel 1 I linearIndependent_one_I)
        (cuspModelMeridian 1 I linearIndependent_one_I)
        (cuspModelLongitude 1 I linearIndependent_one_I) U ρ v ∧
      IsOpen U' ∧ IsPreconnected U' ∧ ¬ StarConvex ℝ (0 : ℂ) U' ∧
      (∀ V : Set ℂ, IsOpen V → StarConvex ℝ (0 : ℂ) V → (0 : ℂ) ∈ V → V ⊆ U' →
        IsHolonomyDeformation (cuspModel 1 I linearIndependent_one_I)
          (cuspModelMeridian 1 I linearIndependent_one_I)
          (cuspModelLongitude 1 I linearIndependent_one_I) V ρ' v') ∧
      (∀ᶠ w in 𝓝 (0 : ℂ), ρ' w = ρ w) ∧ (-2 + I : ℂ) ∈ U ∩ U' ∧ v' (-2 + I) ≠ v (-2 + I) ∧
      ¬ IsHolonomyDeformation (cuspModel 1 I linearIndependent_one_I)
        (cuspModelMeridian 1 I linearIndependent_one_I)
        (cuspModelLongitude 1 I linearIndependent_one_I) U' ρ' v' := by
  have hΓ := exists_forall_apply_eq_of_mem_cuspModel 1 I linearIndependent_one_I
  have him : ∀ γ ∈ (cuspModel 1 I linearIndependent_one_I).Γ, ∃ n : ℤ, (shiftOf γ).im = n :=
    fun γ hγ => exists_int_im_shiftOf hγ
  have hm : IsTranslationBy (cuspModelMeridian 1 I linearIndependent_one_I) 1 :=
    fun p => translation_apply 1 p
  have hl : IsTranslationBy (cuspModelLongitude 1 I linearIndependent_one_I) I :=
    fun p => translation_apply I p
  have h1 := isHolonomyDeformation_cuspBranchLift hΓ him hm hl isOpen_branchDomain
    starConvex_branchDomain zero_mem_branchDomain analyticOnNhd_branchSlope branchSlope_zero
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), cuspBranchLift hΓ him w (branchSlope' w) =
      cuspBranchLift hΓ him w (branchSlope w) := by
    filter_upwards [eventually_branchSlope'_eq] with w hw
    rw [hw]
  have hne : (-2 + I : ℂ) * branchSlope' (-2 + I) + 2 * Real.pi * I ≠
      (-2 + I) * branchSlope (-2 + I) + 2 * Real.pi * I :=
    fun h => branchSlope_ne (add_right_cancel h).symm
  refine ⟨branchDomain, branchDomain', _, fun w => cuspBranchLift hΓ him w (branchSlope' w), _,
    fun w => w * branchSlope' w + 2 * Real.pi * I, h1, isOpen_branchDomain',
    isPreconnected_branchDomain', not_starConvex_branchDomain', fun V hV hstar h0 hVU => ?_, hev,
    ⟨mem_branchDomain, mem_branchDomain'⟩, hne, fun h2 => ?_⟩
  · exact isHolonomyDeformation_cuspBranchLift hΓ him hm hl hV hstar h0
      (analyticOnNhd_branchSlope'.mono hVU) branchSlope'_zero
  · exact hne (h2.eqOn_inter h1 (hev.mono fun w hw => by rw [hw])
      ⟨mem_branchDomain', mem_branchDomain⟩)

end Branch

/-! ### Properties of the deformed structures -/

/-- **The case `u = 0`.** A deformed structure with parameter `0` has `v = 2 π i`, it is
complete, and its end is a cusp, with the generalized Dehn surgery coefficient `∞`. -/
theorem IsDeformedStructure.of_zero {m l : S.Γ} {v : ℂ} {P : DevelopingPair S.homeomorph}
    (h : IsDeformedStructure S m l 0 v P) :
    v = 2 * Real.pi * I ∧ P.IsComplete ∧ P.IsCuspEnd m l ∧
      P.HasDehnSurgeryCoefficient m l OnePoint.infty := by
  obtain ⟨⟨U, ρ, vf, -, hρ, -, hv, -⟩, hlen, hc⟩ := h
  have hv' : v = 2 * Real.pi * I := by rw [← hv, hρ.2.2.2.2.2.2.2.1]
  obtain ⟨g, L, hL, -, e1, e2⟩ := hlen
  rw [hv', sub_self] at e2
  have h0 : L = 0 := LinearMap.ext fun ⟨x, y⟩ => by
    rw [apply_eq_mul_add_mul, e1, e2, mul_zero, mul_zero, add_zero]
    rfl
  rw [h0] at hL
  have hcusp := isComplexLength_zero_iff.1 hL
  exact ⟨hv', hc rfl, hcusp.2, hcusp.2.hasDehnSurgeryCoefficient hcusp.1⟩

/-- **The case `u = 0`: the choice of the structure is harmless.** Every deformed structure `P`
with parameter `0` is isometric to the complete structure `S`: a homeomorphism of `X` onto
itself carries the distance of `P` to the distance of `S`. It is covered by the developing map of
`P`, which commutes with the covering transformations. -/
theorem IsDeformedStructure.exists_homeomorph_of_zero {m l : S.Γ} {v : ℂ}
    {P : DevelopingPair S.homeomorph} (h : IsDeformedStructure S m l 0 v P) :
    ∃ φ : X ≃ₜ X, (∀ p, φ (S.proj p) = S.proj (P.dev p)) ∧
      ∀ x y, S.developingPair.hyperbolicEDist (φ x) (φ y) = P.hyperbolicEDist x y := by
  have hc : P.IsComplete := h.2.2 rfl
  obtain ⟨⟨U, ρ, vf, c, hρ, -, -, hhol⟩, -, -⟩ := h
  have hP : ∀ γ : S.Γ, P.hol γ = γ := fun γ => by
    rw [← hρ.2.2.2.1 γ]
    simpa using hhol 1 γ
  have hdev : ∀ (γ : S.Γ) (p : UpperHalfSpace), P.dev (γ • p) = γ • P.dev p := fun γ p => by
    rw [P.dev_apply, hP]
    rfl
  have hrel : ∀ p q : UpperHalfSpace, MulAction.orbitRel S.Γ UpperHalfSpace p q ↔
      MulAction.orbitRel S.Γ UpperHalfSpace (hc.devHomeomorph p) (hc.devHomeomorph q) := by
    intro p q
    rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply]
    constructor
    · rintro ⟨γ, rfl⟩
      exact ⟨γ, (hdev γ q).symm⟩
    · rintro ⟨γ, hγ⟩
      exact ⟨γ, hc.bijective_dev.1 ((hdev γ q).trans hγ)⟩
  let φ : X ≃ₜ X := (S.homeomorph.trans
    (Homeomorph.Quotient.congr hc.devHomeomorph hrel)).trans S.homeomorph.symm
  have hφ : ∀ p, φ (S.proj p) = S.proj (P.dev p) := fun p => by
    change S.homeomorph.symm (Homeomorph.Quotient.congr hc.devHomeomorph hrel
      (S.homeomorph (S.homeomorph.symm (Quotient.mk _ p)))) = _
    rw [S.homeomorph.apply_symm_apply]
    rfl
  refine ⟨φ, hφ, fun x y => le_antisymm ?_ ?_⟩
  · refine le_iInf fun a => le_iInf fun h0 => le_iInf fun h1 => ?_
    refine iInf_le_of_le ⟨fun t => P.dev (a t), P.continuous_dev.comp a.continuous⟩
      (iInf_le_of_le ?_ (iInf_le_of_le ?_ le_rfl))
    · exact (hφ (a 0)).symm.trans (congrArg φ h0)
    · exact (hφ (a 1)).symm.trans (congrArg φ h1)
  · refine le_iInf fun b => le_iInf fun h0 => le_iInf fun h1 => ?_
    have hb : ∀ t, P.dev (hc.devHomeomorph.symm (b t)) = b t := fun t =>
      hc.devHomeomorph.apply_symm_apply (b t)
    refine iInf_le_of_le ⟨fun t => hc.devHomeomorph.symm (b t),
      hc.devHomeomorph.symm.continuous.comp b.continuous⟩
      (iInf_le_of_le ?_ (iInf_le_of_le ?_ ?_))
    · refine φ.injective ((hφ _).trans ?_)
      exact (congrArg S.proj (hb 0)).trans h0
    · refine φ.injective ((hφ _).trans ?_)
      exact (congrArg S.proj (hb 1)).trans h1
    · exact le_of_eq (congrArg (eVariationOn · Set.univ) (funext hb))

/-- **The coefficient of the filling.** A deformed structure with parameter `u`, with `v` for
`l`, has the generalized Dehn surgery coefficient `(p, q)` for the real numbers `p`, `q` with
`p u + q (v - 2 π i) = 2 π i`. -/
theorem IsDeformedStructure.hasDehnSurgeryCoefficient {m l : S.Γ} {u v : ℂ}
    {P : DevelopingPair S.homeomorph} (h : IsDeformedStructure S m l u v P) {p q : ℝ}
    (hpq : (p : ℂ) * u + q * (v - 2 * Real.pi * I) = 2 * Real.pi * I) :
    P.HasDehnSurgeryCoefficient m l ((p, q) : ℝ × ℝ) :=
  by
  obtain ⟨g, L, hL, hend, e1, e2⟩ := h.2.1
  have heq : L (p, q) = 2 * Real.pi * I := by
    rw [apply_eq_mul_add_mul, e1, e2]
    exact hpq
  rcases hend with hc | ht
  · rcases hL.2 with ⟨rfl, -⟩ | ⟨-, hax⟩
    · exact absurd (heq.symm.trans (LinearMap.zero_apply _)) Complex.two_pi_I_ne_zero
    · exact absurd hax (hc.not_isAxialEndAlong hL.1)
  · exact hasDehnSurgeryCoefficient_coe_iff.2 ⟨g, L, hL, ht, heq⟩

/-- **The path from the complete structure.** A deformed structure `P` with parameter `u` is
reached from the complete structure along a path of hyperbolic structures; at the time `t` the
holonomy of `m` is the Möbius transformation of an upper triangular matrix with the diagonal
entries `exp (t u / 2)` and `exp (-t u / 2)`. -/
theorem IsDeformedStructure.exists_path {m l : S.Γ} {u v : ℂ} {P : DevelopingPair S.homeomorph}
    (h : IsDeformedStructure S m l u v P) :
    ∃ c : Path S.developingPair P, ∀ t : unitInterval, ∃ A : SpecialLinearGroup (Fin 2) ℂ,
      (c t).hol m = moebius A ∧ A 1 0 = 0 ∧ A 0 0 = exp ((t : ℝ) * u / 2) ∧
        A 1 1 = exp (-((t : ℝ) * u / 2)) := by
  obtain ⟨⟨U, ρ, vf, c, hρ, hu, -, hhol⟩, -, -⟩ := h
  refine ⟨c, fun t => ⟨ρ ((t : ℝ) * u) m, hhol t m, ?_⟩⟩
  have hmem := (hρ.smul_mem hu t.2.1 t.2.2).1
  exact ⟨(hρ.2.2.2.2.2.1 _ hmem).1, (hρ.2.2.2.2.2.1 _ hmem).2, (hρ.apply_one_one hmem).1⟩

/-- **The holonomy is `ρ_u`.** In a deformed structure with parameter `u`, with `v` for `l`, the
holonomies of `m` and `l` are the Möbius transformations of upper triangular matrices with the
diagonal entries `exp (u / 2)`, `exp (-u / 2)` and `exp (v / 2)`, `exp (-v / 2)`. -/
theorem IsDeformedStructure.exists_hol_eq {m l : S.Γ} {u v : ℂ}
    {P : DevelopingPair S.homeomorph} (h : IsDeformedStructure S m l u v P) :
    ∃ A B : SpecialLinearGroup (Fin 2) ℂ, P.hol m = moebius A ∧ P.hol l = moebius B ∧
      A 1 0 = 0 ∧ A 0 0 = exp (u / 2) ∧ A 1 1 = exp (-(u / 2)) ∧
      B 1 0 = 0 ∧ B 0 0 = exp (v / 2) ∧ B 1 1 = exp (-(v / 2)) := by
  obtain ⟨⟨U, ρ, vf, c, hρ, hu, rfl, hhol⟩, -, -⟩ := h
  have h11 := hρ.apply_one_one hu
  have hP : ∀ γ : S.Γ, P.hol γ = moebius (ρ u γ) := by simpa using hhol 1
  obtain ⟨-, -, -, -, -, hm, -, -, -, hl⟩ := hρ
  exact ⟨ρ u m, ρ u l, hP m, hP l, (hm u hu).1, (hm u hu).2, h11.1, (hl u hu).1,
    (hl u hu).2, h11.2⟩

/-- **Reversing the direction of the knot.** With the inverses of `m` and `l` in the places of
`m` and `l`, the deformed structure with parameter `u` is the deformed structure with parameter
`-u`, and the parameter `v` of `l` is reflected in `2 π i`: the family `ρ_{-w}` is normalised at
the inverses, with the same derivative of its function at `0`, and the complex lengths `u` and
`v - 2 π i` both change their signs. -/
theorem IsDeformedStructure.inv {m l : S.Γ} {u v : ℂ} {P : DevelopingPair S.homeomorph}
    (h : IsDeformedStructure S m l u v P) :
    IsDeformedStructure S m⁻¹ l⁻¹ (-u) (4 * Real.pi * I - v) P := by
  obtain ⟨⟨U, ρ, vf, c, hρ, huU, hvf, hhol⟩, hlen, hcomp⟩ := h
  have h11 : ∀ w ∈ U, ρ w m 1 1 = exp (-(w / 2)) ∧ ρ w l 1 1 = exp (-(vf w / 2)) :=
    fun w hw => hρ.apply_one_one hw
  obtain ⟨hopen, hstar, h0, hlift, han, hm, hvan, hv0, hpos, hl⟩ := hρ
  have hinv : ∀ A : SpecialLinearGroup (Fin 2) ℂ,
      (A⁻¹ : SpecialLinearGroup (Fin 2) ℂ) 1 0 = -A 1 0 ∧
        (A⁻¹ : SpecialLinearGroup (Fin 2) ℂ) 0 0 = A 1 1 := by
    intro A
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp
  have hmaps : Set.MapsTo (fun w : ℂ => -w) ((fun w : ℂ => -w) ⁻¹' U) U := fun w hw => hw
  have hneg : AnalyticOnNhd ℂ (fun w : ℂ => -w) ((fun w : ℂ => -w) ⁻¹' U) :=
    analyticOnNhd_id.neg
  have hderiv : deriv (fun w : ℂ => 4 * Real.pi * I - vf (-w)) 0 = deriv vf 0 := by
    have hv : HasDerivAt vf (deriv vf 0) (-(0 : ℂ)) := by
      rw [neg_zero]
      exact (hvan 0 h0).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun w : ℂ => vf (-w)) (deriv vf 0 * -1) 0 :=
      hv.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).neg)
    have h2 := (h1.const_sub (4 * Real.pi * I)).deriv
    rw [h2]
    ring
  refine ⟨⟨(fun w : ℂ => -w) ⁻¹' U, fun w => ρ (-w), fun w => 4 * Real.pi * I - vf (-w), c,
    ⟨hopen.preimage continuous_neg, ?_, by simpa using h0, by simpa using hlift, ?_, ?_, ?_, ?_,
      by rw [hderiv]; exact hpos, ?_⟩, by simpa using huU, by simp [hvf], by simpa using hhol⟩, ?_,
    fun hu => hcomp (neg_eq_zero.mp hu)⟩
  · have hneg := hstar.neg
    rwa [neg_zero] at hneg
  · intro γ i j
    exact (han γ i j).comp hneg hmaps
  · intro w hw
    rw [map_inv, (hinv _).1, (hinv _).2, (hm _ hw).1, (h11 _ hw).1]
    refine ⟨neg_zero, ?_⟩
    congr 1
    ring
  · exact analyticOnNhd_const.sub (hvan.comp hneg hmaps)
  · simp only [neg_zero, hv0]
    ring
  · intro w hw
    rw [map_inv, (hinv _).1, (hinv _).2, (hl _ hw).1, (h11 _ hw).2]
    refine ⟨neg_zero, ?_⟩
    have : (4 * Real.pi * I - vf (-w)) / 2 = -(vf (-w) / 2) + 2 * Real.pi * I := by ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · obtain ⟨g, L, hL, hend, e1, e2⟩ := hlen
    have := hL.zpow_mul_zpow (p := -1) (q := 0) (r := 0) (s := -1) (Or.inl (by norm_num))
      (L' := -L) fun x y => by
        rw [LinearMap.neg_apply, ← map_neg]
        congr 1
        ext <;> simp
    simp only [_root_.zpow_neg, zpow_one, zpow_zero, mul_one, one_mul] at this
    refine ⟨g, -L, this, ?_, by rw [LinearMap.neg_apply, e1], ?_⟩
    · rcases hend with hc | ⟨g₁, g₂, r, N, ζ, h1, h2, h3, h4, h5, h6, hc, he, hs⟩
      · left
        have := hc.zpow_mul_zpow (-1) 0 0 (-1)
        simpa only [_root_.zpow_neg, zpow_one, zpow_zero, mul_one, one_mul] using this
      · have hm' := hs 1 0
        have hl' := hs 0 1
        simp only [zpow_one, zpow_zero, mul_one, one_mul, Int.cast_one, Int.cast_zero] at hm' hl'
        exact Or.inr (isTubeEndAlong_of_isTubeShift h1 h2 h5 h6 hc he
          (DevelopingPair.IsTubeShift.inv (γ := m) ⟨h3, hm'.1, hm'.2⟩)
          (DevelopingPair.IsTubeShift.inv (γ := l) ⟨h4, hl'.1, hl'.2⟩))
    rw [LinearMap.neg_apply, e2]
    ring

/-- **Example: the deformed rank two cusp and its completion.** The model of a rank two cusp,
the orbit space of `H³` by the translations by `a` and `b`, with `b / a` in the upper half
plane, has for every complex `u` a deformed structure with parameter `u`, with
`v = (b / a) u + 2 π i` for the translation by `b`, and this structure has a metric completion.
The structure is complete, and the space is all of its completion, exactly for `u = 0`: for
`u ≠ 0` the completion has new points. -/
theorem exists_isDeformedStructure_isMetricCompletion_cuspModel (a b : ℂ)
    (h : LinearIndependent ℝ ![a, b]) (hpos : 0 < (b / a).im) (u : ℂ) :
    ∃ (P : DevelopingPair (cuspModel a b h).homeomorph) (Z : Type) (d : Z → Z → ℝ≥0∞)
      (f : MulAction.orbitRel.Quotient (cuspModel a b h).Γ UpperHalfSpace → Z),
      IsDeformedStructure (cuspModel a b h) (cuspModelMeridian a b h) (cuspModelLongitude a b h)
        u (b / a * u + 2 * Real.pi * I) P ∧
      IsMetricCompletion P.hyperbolicEDist d f ∧ (P.IsComplete ↔ u = 0) ∧
        (Function.Surjective f ↔ u = 0) := by
  have hΓ := exists_forall_apply_eq_of_mem_cuspModel a b h
  have hm : IsTranslationBy (cuspModelMeridian a b h) a := fun p => translation_apply a p
  have hl : IsTranslationBy (cuspModelLongitude a b h) b := fun p => translation_apply b p
  have hgen := mem_closure_cuspModelMeridian_cuspModelLongitude a b h
  have ha : a ≠ 0 := by
    rintro rfl
    have hab := h
    rw [LinearIndependent.pair_iff] at hab
    exact one_ne_zero (hab 1 0 (by simp)).1
  rcases eq_or_ne u 0 with rfl | hu
  · obtain ⟨Z, d, f, hf⟩ := (cuspModel a b h).developingPair.exists_isMetricCompletion
    refine ⟨(cuspModel a b h).developingPair, Z, d, f, ?_, hf,
      ⟨fun _ => rfl, fun _ => isComplete_developingPair _⟩, ⟨fun _ => rfl, fun _ z => ?_⟩⟩
    · rw [mul_zero, zero_add]
      exact isDeformedStructure_developingPair hΓ hm hl h hpos hgen
    · obtain ⟨φ, ⟨-, hφ⟩, -⟩ := ((cuspModel a b h).isMetricCompletion_id).existsUnique_equiv hf
      exact ⟨φ.symm z, by rw [← hφ, id, Equiv.apply_symm_apply]⟩
  · obtain ⟨Z, d, f, hf⟩ := (cuspDeformation hΓ (u / a)).exists_isMetricCompletion
    exact ⟨_, Z, d, f, isDeformedStructure_cuspDeformation hΓ hm hl h hpos hgen u, hf,
      ⟨fun hc => absurd hc (not_isComplete_cuspPair _ hΓ (div_ne_zero hu ha)),
        fun h0 => absurd h0 hu⟩,
      ⟨fun hs => absurd hs (hf.not_surjective_of_cuspDeformation (div_ne_zero hu ha)),
        fun h0 => absurd h0 hu⟩⟩

end IsDeformedFigureEight

/-! ### A complete structure is its own completion -/

section Complete

variable {X : Type*} [TopologicalSpace X] {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ]
  [MulAction Γ E] {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}

/-- The distance of a complete hyperbolic structure with developing pair `P` is the distance of
the complete hyperbolic structure on the orbit space of the holonomy group of `P`. -/
theorem DevelopingPair.IsComplete.hyperbolicEDist_eq {P : DevelopingPair e} (h : P.IsComplete)
    (x y : X) :
    P.hyperbolicEDist x y = h.completeStructure.developingPair.hyperbolicEDist x y := by
  apply le_antisymm
  · refine le_iInf fun c => le_iInf fun h0 => le_iInf fun h1 => ?_
    let a : C(unitInterval, E) :=
      ⟨fun t => h.devHomeomorph.symm (c t), h.devHomeomorph.symm.continuous.comp c.continuous⟩
    have ha : ∀ t, P.dev (a t) = c t := fun t => h.devHomeomorph.apply_symm_apply (c t)
    refine iInf_le_of_le a (iInf_le_of_le ?_ (iInf_le_of_le ?_ ?_))
    · rw [← h.proj_completeStructure_dev, ha]
      exact h0
    · rw [← h.proj_completeStructure_dev, ha]
      exact h1
    · simp only [ha]
      exact le_rfl
  · refine le_iInf fun a => le_iInf fun h0 => le_iInf fun h1 => ?_
    let c : C(unitInterval, UpperHalfSpace) :=
      ⟨fun t => P.dev (a t), P.continuous_dev.comp a.continuous⟩
    exact iInf_le_of_le c (iInf_le_of_le ((h.proj_completeStructure_dev (a 0)).trans h0)
      (iInf_le_of_le ((h.proj_completeStructure_dev (a 1)).trans h1) le_rfl))

/-- A complete hyperbolic structure, given by a developing pair, is its own metric completion:
its distance makes the space a complete metric space. -/
theorem DevelopingPair.IsComplete.isMetricCompletion_id {P : DevelopingPair e}
    (h : P.IsComplete) :
    IsMetricCompletion P.hyperbolicEDist (fun x y => P.hyperbolicEDist x y) id := by
  obtain ⟨m, hm, hc, hd, -⟩ := h.completeStructure.isMetricCompletion_id
  exact ⟨m, fun z w => (hm z w).trans (h.hyperbolicEDist_eq z w).symm, hc, hd, fun _ _ => rfl⟩

end Complete

/-! ### The spaces `E_u` -/

section FigureEight

variable {u : ℂ} {Z : Type*} {d : Z → Z → ℝ≥0∞} {f : ↥Knot.figureEight.toSphere.complement → Z}

/-- **`E_u` is a completion of the complement.** The distance function of `E_u` is the distance
of a complete metric space, the image of the complement of the knot is dense in it, and two
points of the complement are at a finite distance in `E_u`. -/
theorem IsDeformedFigureEight.exists_emetricSpace (h : IsDeformedFigureEight u d f) :
    ∃ _ : EMetricSpace Z, (∀ z w, edist z w = d z w) ∧ CompleteSpace Z ∧ DenseRange f ∧
      ∀ x y, d (f x) (f y) < ⊤ := by
  obtain ⟨S, p, μ, l, v, P, -, -, m, hm, hc, hd, hi⟩ := h
  exact ⟨m, hm, hc, hd, fun x y => by rw [hi]; exact P.hyperbolicEDist_lt_top x y⟩

/-- **`E_0` is the complement itself with a complete hyperbolic structure.** For `u = 0` the
map from the complement of the knot to `E_0` is a bijection, and the distance of `E_0` is the
distance of a complete hyperbolic structure on the complement. -/
theorem IsDeformedFigureEight.bijective_of_zero (h : IsDeformedFigureEight 0 d f) :
    Function.Bijective f ∧ ∃ S : CompleteStructure ↥Knot.figureEight.toSphere.complement,
      ∀ x y, d (f x) (f y) = S.developingPair.hyperbolicEDist x y := by
  obtain ⟨S, p, μ, l, v, P, -, hP, hf⟩ := h
  have hc := hP.of_zero.2.1
  obtain ⟨φ, ⟨-, hφ⟩, -⟩ := hc.isMetricCompletion_id.existsUnique_equiv hf
  have hfφ : f = φ := funext fun x => (hφ x).symm
  refine ⟨hfφ ▸ φ.bijective, hc.completeStructure, fun x y => ?_⟩
  obtain ⟨-, -, -, -, hi⟩ := hf
  rw [hi, hc.hyperbolicEDist_eq]

/-- **The complement with its complete structure is `E_0`**, once the complete structure has a
deformation of its holonomy: if `S` is a complete hyperbolic structure on the complement of the
figure-eight knot, with a cusp at the end, whose holonomy has a deformation normalised at a
meridian and the longitude, then the complement itself, with the distance of `S`, is `E_0`. The
existence of such a structure and deformation is a theorem of Thurston that is not proved here. -/
theorem isDeformedFigureEight_zero_id
    {S : CompleteStructure ↥Knot.figureEight.toSphere.complement} {p : UpperHalfSpace}
    {μ l : FundamentalGroup ↥Knot.figureEight.toSphere.complement (S.proj p)}
    (hμl : Knot.IsPeripheralPair Knot.figureEight.toSphere μ l) {U : Set ℂ}
    {ρ : ℂ → S.Γ →* SpecialLinearGroup (Fin 2) ℂ} {v : ℂ → ℂ}
    (hρ : IsDeformedFigureEight.IsHolonomyDeformation S (IsDeformedFigureEight.deck S p μ)
      (IsDeformedFigureEight.deck S p l) U ρ v)
    (hend : S.developingPair.IsComplexLength (IsDeformedFigureEight.deck S p μ)
      (IsDeformedFigureEight.deck S p l) 1 0) :
    IsDeformedFigureEight 0 (fun x y => S.developingPair.hyperbolicEDist x y) id := by
  refine ⟨S, p, μ, l, 2 * Real.pi * I, S.developingPair, hμl,
    ⟨⟨U, ρ, v, Path.refl _, hρ, hρ.2.2.1, hρ.2.2.2.2.2.2.2.1, fun t γ => ?_⟩, ?_,
      fun _ => isComplete_developingPair S⟩, S.isMetricCompletion_id⟩
  · rw [mul_zero, hρ.2.2.2.1 γ]
    rfl
  · exact ⟨1, 0, hend, Or.inl (isComplexLength_zero_iff.1 hend).2, rfl, by rw [sub_self]; rfl⟩

/-- **`E_u` is defined up to isometry.** A set in distance-preserving bijection with `E_u`,
with the composed map from the complement, is `E_u` as well. -/
theorem IsDeformedFigureEight.of_equiv (h : IsDeformedFigureEight u d f) {Z' : Type*}
    {d' : Z' → Z' → ℝ≥0∞} (φ : Z ≃ Z') (hφ : ∀ z w, d' (φ z) (φ w) = d z w) :
    IsDeformedFigureEight u d' (φ ∘ f) := by
  obtain ⟨S, p, μ, l, v, P, hμl, hP, m, hm, hc, hd, hi⟩ := h
  refine ⟨S, p, μ, l, v, P, hμl, hP, EMetricSpace.induced φ.symm φ.symm.injective m, ?_, ?_, ?_,
    fun x y => ?_⟩
  · intro z w
    show edist (φ.symm z) (φ.symm w) = d' z w
    rw [hm, ← hφ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · let _ : EMetricSpace Z' := EMetricSpace.induced φ.symm φ.symm.injective m
    have hiso : Isometry φ.symm := fun z w => rfl
    exact (IsometryEquiv.mk φ.symm hiso).completeSpace
  · let _ : EMetricSpace Z' := EMetricSpace.induced φ.symm φ.symm.injective m
    have hiso : Isometry φ := fun z w => by
      show edist (φ.symm (φ z)) (φ.symm (φ w)) = edist z w
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact φ.surjective.denseRange.comp hd hiso.continuous
  · show d' (φ (f x)) (φ (f y)) = _
    rw [hφ, hi]

/-- **Non-example.** The function with the constant value `∞` is not the distance of `E_u`: the
distance from a point to itself is `0`. -/
theorem not_isDeformedFigureEight_top :
    ¬ IsDeformedFigureEight u (fun _ _ : Z => (⊤ : ℝ≥0∞)) f := by
  rintro ⟨S, p, μ, l, v, P, -, -, m, hm, -⟩
  have h := hm (f (S.proj p)) (f (S.proj p))
  rw [edist_self] at h
  exact ENNReal.top_ne_zero h.symm

end FigureEight

end Hyperbolic

end
