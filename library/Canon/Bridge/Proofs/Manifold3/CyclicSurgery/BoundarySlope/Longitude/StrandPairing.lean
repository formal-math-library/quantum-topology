/-
Paired circles that are conjugate in the first piece bound a strand.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Peripheral.Arcs
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.Strands
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Pairs of circles are strands

Let a map to the circle miss one value on the first piece of a split and take one value on all
circles, and let its lift along the torus take different values at the even circles of the plane.
A vertical segment of the plane that comes from the first piece is then a point or a strand of
that piece.  So, with malnormal periods, circles that are paired by conjugation along the surface
in the first piece bound a strand, and that strand comes from the surface.  No strand is assumed
to be outside the surface and the surface need not be injective.

## Main results

* `CyclicSurgery.Split.eq_or_strand_of_pieceHomOne`: vertical segments from the first piece.
* `CyclicSurgery.Split.idx_and_strand_of_pairing`: pairs are strands.
-/

open Set Topology Real FundamentalGroup
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery.Split

/-- The branch of the logarithm on the circle without one. -/
private def branch (z : Circle) : ℝ := Complex.arg (-(z : ℂ)) + π

private theorem exp_branch (z : Circle) : Circle.exp (branch z) = z := by
  refine Circle.ext ?_
  rw [branch, Circle.exp_add, Circle.coe_mul, Circle.coe_exp, Circle.coe_exp,
    Complex.exp_pi_mul_I]
  have h := Complex.norm_mul_exp_arg_mul_I (-(z : ℂ))
  rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  rw [h]
  simp

private theorem continuousOn_branch : ContinuousOn branch {z | z ≠ 1} := fun z hz => by
  refine ((Complex.continuousAt_arg ?_).comp continuous_subtype_val.neg.continuousAt).add
    continuousAt_const |>.continuousWithinAt
  show -(z : ℂ) ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff]
  by_contra! h
  have him : (z : ℂ).im = 0 := by simpa using h.2
  have hre : 0 ≤ (z : ℂ).re := by simpa using h.1
  refine hz (Circle.ext (Complex.ext ?_ (by simpa using him)))
  have hn := z.norm_coe
  rw [← Complex.re_add_im (z : ℂ), him] at hn
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hre] at hn
  simpa using hn

variable {M : Type*} [TopologicalSpace M] (S : Split M)
  (θ : C(M, Circle)) {f : ℝ → ℝ} (hf : Continuous f)
  (hfθ : ∀ t, θ (S.plane (0, t)) = Circle.exp (f t)) {c : Circle}
  (hc : ∀ p : ℤ, θ (S.plane (0, p)) = c) (hpiece : ∀ z ∈ S.pieceOne, θ z ≠ 1)

include hf hfθ hc hpiece in
/-- No step across an annulus of the first piece. -/
theorem step_odd_eq_zero (j : ℤ) :
    f ((2 * j + 2 : ℤ) : ℝ) = f ((2 * j + 1 : ℤ) : ℝ) := by
  set a : ℝ := ((2 * j + 1 : ℤ) : ℝ)
  set b : ℝ := ((2 * j + 2 : ℤ) : ℝ)
  have hab : a ≤ b := by simp [a, b]
  have hmem : ∀ t ∈ Icc a b, θ (S.plane (0, t)) ≠ 1 := fun t ht => by
    refine hpiece _ ((S.collar_mem_pieceOne _).2 ?_)
    rw [S.im_exp_pow_num]
    have h : sin (π * t) = -sin (π * (t - a)) := by
      rw [show π * t = π * (t - a) + (2 * j + 1 : ℤ) * π by simp [a]; ring, sin_add_int_mul_pi,
        Odd.neg_one_zpow ⟨j, rfl⟩, neg_one_mul]
    rw [h, neg_nonpos]
    refine sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le (by linarith [ht.1]))
      (mul_le_of_le_one_right pi_pos.le ?_)
    have : b = a + 1 := by simp [a, b]; ring
    linarith [ht.2]
  have he := Circle.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_Icc
    (g₁ := fun t => branch (θ (S.plane (0, t)))) (g₂ := fun t => f t - f a + branch c)
    (continuousOn_branch.comp (θ.continuous.comp (S.plane.continuous.comp
      (continuous_const.prodMk continuous_id))).continuousOn hmem)
    ((hf.sub continuous_const).add continuous_const).continuousOn
    (fun t _ => by
      simp only [Function.comp_apply, exp_branch, Circle.exp_add, Circle.exp_sub, hfθ]
      rw [← hfθ a, hc, div_mul_cancel])
    (left_mem_Icc.2 hab) (by simp only [a, hc, sub_self, zero_add])
  have h := he (right_mem_Icc.2 hab)
  simp only [a, b, hc] at h ⊢
  linarith

variable [PathConnectedSpace S.surface] (x₀ : S.surface)

include hf hfθ hc hpiece in
/-- A vertical segment from the first piece has no step. -/
theorem eq_of_pieceHomOne {g : FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀)}
    {p q : ℤ} (hg : S.pieceHomOne x₀ g = S.globalClass x₀ (0, p) (0, q)) : f p = f q := by
  obtain ⟨ω, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  let G : C(S.pieceOne, ℝ) := ⟨fun z => branch (θ z),
    continuousOn_branch.comp_continuous (θ.continuous.comp continuous_subtype_val) fun z =>
      hpiece _ z.2⟩
  let inc : C(S.surface, S.pieceOne) := ⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩
  set y := S.mark (0, p)
  set y' := S.mark (0, q)
  have hG : ∀ r : ℤ, G (inc (S.mark (0, r))) = branch c := fun r => by
    refine congrArg branch (Eq.trans ?_ (hc r))
    show θ (S.plane (lattice (0, r))) = _
    simp [lattice]
  -- the lift of the segment closed up along the surface
  let seg : Path (G (inc y)) (G (inc y') + (f q - f p)) :=
    { toFun := fun t => f (Path.segment (p : ℝ) q t) - f p + branch c
      continuous_toFun := ((hf.comp (Path.continuous _)).sub continuous_const).add continuous_const
      source' := by rw [Path.source, hG]; ring
      target' := by rw [Path.target, hG]; ring }
  let a := PathConnectedSpace.somePath x₀ y
  let b := PathConnectedSpace.somePath x₀ y'
  let R : Path (G (inc x₀)) (G (inc x₀) + (f q - f p)) :=
    (((a.map inc.continuous).map G.continuous).trans seg).trans
      (((b.map inc.continuous).map G.continuous).map (f := fun r => r + (f q - f p))
        (by fun_prop)).symm
  let R' : Path (G (inc x₀)) (G (inc x₀)) := ω.map G.continuous
  have hR' : ∀ t, Circle.exp (R' t) = θ (ω t) := fun t => exp_branch _
  let mid : Path (y : M) (y' : M) :=
    { toFun := fun t => S.plane (Path.segment (lattice (0, p)) (lattice (0, q)) t)
      continuous_toFun := S.plane.continuous.comp (Path.continuous _)
      source' := congrArg S.plane (Path.source _)
      target' := congrArg S.plane (Path.target _) }
  let W : Path (x₀ : M) x₀ :=
    ((a.map continuous_subtype_val).trans mid).trans (b.map continuous_subtype_val).symm
  have hR : ∀ t, Circle.exp (R t) = θ (W t) := fun t => by
    simp only [R, W, G, Path.trans_apply, Path.symm_apply, Path.map_coe, Function.comp_apply,
      ContinuousMap.coe_mk]
    split_ifs
    · exact exp_branch _
    · simp only [seg, mid, Path.coe_mk_mk]
      rw [Circle.exp_add, Circle.exp_sub, exp_branch, ← hfθ, ← hfθ, hc, div_mul_cancel]
      refine congrArg θ (congrArg S.plane ?_)
      rw [segment_apply_eq, Path.segment_apply, AffineMap.lineMap_apply_module]
      simp [lattice]
    · show Circle.exp (branch (θ _) + (f q - f p)) = θ _
      rw [Circle.exp_add, exp_branch, Circle.exp_sub, ← hfθ, ← hfθ, hc, hc, div_self', mul_one]
      rfl
  have hclass : S.globalClass x₀ (0, p) (0, q) = fromPath (qmk W) := by
    refine congrArg fromPath (congrArg qmk (Path.ext (funext fun t => ?_)))
    simp only [W, Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply]
    split_ifs <;> rfl
  have hW : (ω.map continuous_subtype_val).Homotopic W :=
    Path.Homotopic.Quotient.exact (hg.trans hclass)
  have hh := hW.map θ
  let γ₀ : C(I, Circle) := (ω.map continuous_subtype_val).map θ.continuous
  let γ₁ : C(I, Circle) := W.map θ.continuous
  have hγ₀ : γ₀ 0 = Circle.exp (G (inc x₀)) := by simp [γ₀, G, inc, exp_branch]
  have hγ₁ : γ₁ 0 = Circle.exp (G (inc x₀)) := by simp [γ₁, G, inc, exp_branch]
  have e := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel hh (G (inc x₀)) hγ₀ hγ₁
  change Circle.isCoveringMap_exp.liftPath γ₀ (G (inc x₀)) hγ₀ 1 =
    Circle.isCoveringMap_exp.liftPath γ₁ (G (inc x₀)) hγ₁ 1 at e
  rw [← (Circle.isCoveringMap_exp.eq_liftPath_iff' hγ₀ (Γ := R'.toContinuousMap)).2
      ⟨funext hR', R'.source⟩,
    ← (Circle.isCoveringMap_exp.eq_liftPath_iff' hγ₁ (Γ := R.toContinuousMap)).2
      ⟨funext hR, R.source⟩] at e
  simp only [Path.coe_toContinuousMap, Path.target] at e
  linarith

variable (hinj : ∀ j k : ℤ, f ((2 * j : ℤ) : ℝ) = f ((2 * k : ℤ) : ℝ) → j = k)

include hf hfθ hc hpiece hinj in
/-- **Vertical segments from the first piece** are points or its strands. -/
theorem eq_or_strand_of_pieceHomOne
    {g : FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀)} {p q : ℤ}
    (hg : S.pieceHomOne x₀ g = S.globalClass x₀ (0, p) (0, q)) :
    p = q ∨ (Odd p ∧ q = p + 1) ∨ (Odd q ∧ p = q + 1) := by
  have heven : ∀ r : ℤ, f r = f ((2 * ((r + 1) / 2) : ℤ) : ℝ) := fun r => by
    rcases Int.even_or_odd' r with ⟨m, rfl | rfl⟩
    · rw [show (2 * m + 1) / 2 = m by omega]
    · rw [show 2 * ((2 * m + 1 + 1) / 2) = 2 * m + 2 by omega,
        S.step_odd_eq_zero θ hf hfθ hc hpiece]
  have h := S.eq_of_pieceHomOne θ hf hfθ hc hpiece x₀ hg
  rw [heven p, heven q] at h
  have h' := hinj _ _ h
  simp only [Int.odd_iff]
  omega

variable (hmal : ∀ h, h * S.periodHom x₀ (.ofAdd (1, 0)) * h⁻¹ ∈ (S.periodHom x₀).range →
    h ∈ (S.periodHom x₀).range)
  (hi : Function.Injective (S.pieceHomOne x₀))

include hf hfθ hc hpiece hinj hmal hi in
/-- **Pairs are strands.**  If each circle is paired with another, and the circles of a pair go
to conjugates by the surface of one element of the first piece or its inverse, then the two ends
of a strand of that piece form a pair and the strand comes from the surface. -/
theorem idx_and_strand_of_pairing {U : Type} {idx : ↥(univ : Set ℕ) → U}
    (hmod : ∀ k k' : (univ : Set ℕ), (k : ℕ) ≡ k' [MOD 2 * S.num] → idx k = idx k')
    (hpair : ∀ k, ∃ k', idx k' = idx k ∧ ¬ (k' : ℕ) ≡ k [MOD 2 * S.num])
    (gen : U → FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀))
    (hcirc : ∀ (k : (univ : Set ℕ)) (f : C(Circle, S.surface)),
      (∀ u, (f u : M) = S.circle k u) → ∀ y, RepresentsLoop y f →
        ∃ d ∈ (S.surfaceHomOne x₀).range, S.surfaceHomOne x₀ y = d * gen (idx k) * d⁻¹ ∨
          S.surfaceHomOne x₀ y = d * (gen (idx k))⁻¹ * d⁻¹) :
    (∀ k k' : (univ : Set ℕ), Odd (k : ℕ) → (k' : ℕ) ≡ k + 1 [MOD 2 * S.num] →
      idx k' = idx k) ∧
    ∀ j, S.strandOne x₀ j ∈ (S.surfaceHomOne x₀).range := by
  set κ := S.surfaceHomOne x₀
  set e := S.pieceHomOne x₀
  have heκ : ∀ d, e (κ d) =
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀ d :=
    fun d => by
      obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective d
      rfl
  have key : ∀ j : ℕ, ∃ k' : (univ : Set ℕ), idx k' = idx ⟨2 * j + 1, mem_univ _⟩ ∧
      (k' : ℕ) ≡ 2 * j + 1 + 1 [MOD 2 * S.num] ∧ S.strandOne x₀ j ∈ κ.range := by
    intro j
    obtain ⟨⟨k', _⟩, hidx, hne⟩ := hpair ⟨2 * j + 1, mem_univ _⟩
    have hn := S.num_pos
    obtain ⟨i', hi'⟩ : ∃ i', i' + 1 = k' + 2 * S.num := ⟨k' + 2 * S.num - 1, by omega⟩
    obtain ⟨d, hd, hy⟩ := hcirc ⟨2 * j + 1, mem_univ _⟩ (S.circleMap (2 * j)) (fun _ => rfl) _
      (S.representsLoop_loop x₀ (2 * j))
    obtain ⟨d', hd', hy'⟩ := hcirc ⟨k', mem_univ _⟩ (S.circleMap i') (fun u => by
        show S.circle (i' + 1) u = S.circle k' u
        rw [hi', S.circle_add_two_mul_num]) _ (S.representsLoop_loop x₀ i')
    rw [hidx] at hy'
    obtain ⟨h, ⟨g, rfl⟩, ε, heq⟩ : ∃ h ∈ κ.range, ∃ ε : ℤ,
        h * κ (S.loop x₀ (2 * j)) * h⁻¹ = κ (S.loop x₀ i') ^ ε := by
      refine ⟨d' * d⁻¹, mul_mem hd' (inv_mem hd), ?_⟩
      rcases hy with hy | hy <;> rcases hy' with hy' | hy'
      · exact ⟨1, by rw [hy, hy']; group⟩
      · exact ⟨-1, by rw [hy, hy']; group⟩
      · exact ⟨-1, by rw [hy, hy']; group⟩
      · exact ⟨1, by rw [hy, hy']; group⟩
    replace heq := congrArg e heq
    simp only [map_mul, map_inv, map_zpow, heκ, S.map_val_loop x₀, conj_zpow] at heq
    rw [← heκ] at heq
    set t := S.periodHom x₀ (.ofAdd (1, 0))
    set a := S.globalClass x₀ (0, 1) (0, ((2 * j + 1 : ℕ) : ℤ))
    set a' := S.globalClass x₀ (0, 1) (0, ((i' + 1 : ℕ) : ℤ))
    have hh : (a'⁻¹ * e (κ g) * a) * t * (a'⁻¹ * e (κ g) * a)⁻¹ = t ^ ε := by
      calc (a'⁻¹ * e (κ g) * a) * t * (a'⁻¹ * e (κ g) * a)⁻¹
          = a'⁻¹ * (e (κ g) * (a * t * a⁻¹) * (e (κ g))⁻¹) * a' := by group
        _ = t ^ ε := by rw [heq]; group
    obtain ⟨v, hv⟩ := hmal _ (hh ▸ zpow_mem (MonoidHom.mem_range.2 ⟨_, rfl⟩) ε)
    obtain ⟨⟨m, n⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
    have hG : e (κ g) = a' * S.periodHom x₀ (.ofAdd (m, n)) * a⁻¹ := by rw [hv]; group
    rw [S.globalClass_mul_periodHom_mul x₀] at hG
    have hvert : e (κ (g * (S.loop x₀ (2 * j) ^ m)⁻¹)) =
        S.globalClass x₀ (0, ((2 * j + 1 : ℕ) : ℤ)) (0, ((i' + 1 : ℕ) : ℤ) + 2 * S.num * n) := by
      rw [map_mul, map_mul, map_inv, map_inv, map_zpow, map_zpow, heκ (S.loop x₀ (2 * j)),
        S.map_val_loop x₀, conj_zpow]
      exact mul_inv_eq_iff_eq_mul.2 hG
    obtain hq | ⟨-, hq⟩ | ⟨hq', hq⟩ :=
      S.eq_or_strand_of_pieceHomOne θ hf hfθ hc hpiece x₀ hinj hvert
    · refine absurd (Nat.modEq_iff_dvd.2 ⟨n + 1, ?_⟩) hne
      push_cast at hq ⊢
      linarith [congrArg (fun z : ℕ => (z : ℤ)) hi']
    · refine ⟨⟨k', mem_univ _⟩, hidx, (Nat.modEq_iff_dvd.2 ⟨n + 1, ?_⟩),
        g * (S.loop x₀ (2 * j) ^ m)⁻¹, hi ?_⟩
      · push_cast at hq ⊢
        linarith [congrArg (fun z : ℕ => (z : ℤ)) hi']
      rw [hvert, hq]
      refine Eq.trans ?_ (S.map_planeClass x₀ inter_subset_left _ _ fun _ hz =>
        S.annulus_subset_pieceOne (odd_two_mul_add_one j) (S.mapsTo_segment_strand _ hz)).symm
      congr 2
    · exfalso
      rw [Int.odd_iff] at hq'
      push_cast at hq hq'
      omega
  refine ⟨fun k k' hk hk' => ?_, fun j => (key j).choose_spec.2.2⟩
  obtain ⟨j, hj⟩ := hk
  obtain ⟨k'', hidx, hk'', -⟩ := key j
  rw [hj] at hk'
  exact ((hmod k' k'' (hk'.trans hk''.symm)).trans hidx).trans
    (hmod _ _ (hj ▸ Nat.ModEq.refl _))

end CyclicSurgery.Split

end
