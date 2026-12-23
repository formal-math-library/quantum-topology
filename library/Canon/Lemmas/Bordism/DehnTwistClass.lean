/-
The class of the positive Dehn twist of a cylinder is unique.
-/
import Canon.Bordism.CircleCells.PlanarModels
import Canon.Lemmas.Bordism.Oriented.TwoClassForget
import Canon.Lemmas.Bordism.ProductChart
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The class of the Dehn twist

Two profiles of a positive Dehn twist differ by a function which vanishes near both ends, and
the rotations by its multiples join the two twists by an isotopy which fixes the collars.  So
the class of the Dehn twist of a cylinder over the circle does not depend on the profile.

## Main results

* `BordismB.IsProduct.surjective_map`: the identification of the outgoing end of a product is
  surjective.
* `BordismB.CollarDiffeo.ofDiffeo_eq_id_of_rotation`: a rotation of the levels by a function
  which vanishes near both ends has the class of the cylinder.
* `BordismB.TwoBordism.Class.IsDehnTwist.unique`: the class of the Dehn twist is unique.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

/-- The identification of the outgoing end of a product is surjective. -/
theorem IsProduct.surjective_map {m : ℕ} {M N : ClosedOrientedManifold m} {S : BordismB M N}
    {f : M.carrier → N.carrier}
    {c : (Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S.carrier}
    (h : IsProduct S f c) : Function.Surjective f := fun y => by
  obtain ⟨⟨u, x⟩, hux⟩ : ∃ p, c p = S.outCollar (Manifold.halfLineMk 0, y) := c.surjective _
  have hin : ∀ v : Icc (0 : ℝ) 1, (v : ℝ) < 1 / 2 → c (v, x) ∉ range S.outCollar :=
    fun v hv hmem => by
      obtain ⟨t, ht⟩ := h.apply_of_lt hv x
      exact Set.disjoint_left.1 S.disjoint_range ⟨_, rfl⟩ (ht ▸ hmem)
  rcases lt_trichotomy (u : ℝ) (1 / 2) with hu | hu | hu
  · exact absurd ⟨_, hux.symm⟩ (hin u hu)
  · obtain ⟨a, ha, hlim⟩ := exists_seq_lt_half
    obtain rfl : u = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext hu
    have hc : Tendsto (fun n => c (a n, x)) atTop
        (𝓝 (c (⟨1 / 2, by norm_num, by norm_num⟩, x))) :=
      (c.continuous.tendsto _).comp (hlim.prodMk_nhds tendsto_const_nhds)
    obtain ⟨n, hn⟩ := (hc.eventually
      (S.isLocalDiffeomorph_outCollar.isOpen_range.mem_nhds ⟨_, hux.symm⟩)).exists
    exact absurd hn (hin _ (ha n))
  · obtain ⟨t, -, ht⟩ := h.apply_of_gt hu x
    exact ⟨x, congrArg Prod.snd (S.injective_outCollar (ht.symm.trans hux))⟩

/-- The rotation of the circles at height `u` of `[0, 1] × ([0, 1] × S¹)` by the angle
`h (v, u)` at the time `v`. -/
def rotationFamily (h : ℝ × ℝ → ℝ) (p : Icc (0 : ℝ) 1 × (Icc (0 : ℝ) 1 × Circle)) :
    Icc (0 : ℝ) 1 × (Icc (0 : ℝ) 1 × Circle) :=
  (p.1, p.2.1, Circle.exp (h ((p.1 : ℝ), (p.2.1 : ℝ))) * p.2.2)

/-- The rotation by a smooth family of angles, as a diffeomorphism. -/
def rotationFamilyDiffeomorph {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    (Icc (0 : ℝ) 1 × (Icc (0 : ℝ) 1 × Circle)) ≃ₘ^∞⟮(𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 1)),
      (𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 1))⟯ (Icc (0 : ℝ) 1 × (Icc (0 : ℝ) 1 × Circle)) where
  toFun := rotationFamily h
  invFun := rotationFamily fun p => -h p
  left_inv p := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change Circle.exp (-h ((p.1 : ℝ), (p.2.1 : ℝ))) *
      (Circle.exp (h ((p.1 : ℝ), (p.2.1 : ℝ))) * p.2.2) = p.2.2
    rw [← mul_assoc, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, one_mul]
  right_inv p := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change Circle.exp (h ((p.1 : ℝ), (p.2.1 : ℝ))) *
      (Circle.exp (-h ((p.1 : ℝ), (p.2.1 : ℝ))) * p.2.2) = p.2.2
    rw [← mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, one_mul]
  contMDiff_toFun :=
    contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
      ((contMDiff_circleExp.comp (hh.comp_contMDiff
        ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space
          (contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp contMDiff_snd))))).mul
        (contMDiff_snd.comp contMDiff_snd)))
  contMDiff_invFun :=
    contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
      ((contMDiff_circleExp.comp (hh.neg.comp_contMDiff
        ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space
          (contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp contMDiff_snd))))).mul
        (contMDiff_snd.comp contMDiff_snd)))

open TwoBordism (Class) in
/-- An isomorphism of a cylinder over the circle which rotates the circle at height `u` by the
angle `d u`, for a smooth `d` which vanishes near both ends, has the class of the cylinder: the
rotations by multiples of `d` are an isotopy which fixes the collars. -/
theorem CollarDiffeo.ofDiffeo_eq_id_of_rotation {S : BordismB circle circle} {f : Circle → Circle}
    {c : (Icc (0 : ℝ) 1 × circle.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ S.carrier}
    (hc : IsProduct S f c) {d : ℝ → ℝ} (hd : ContDiff ℝ ∞ d) (h0 : ∀ᶠ t in 𝓝 0, d t = 0)
    (h1 : ∀ᶠ t in 𝓝 1, d t = 0) (q : CollarDiffeo S S)
    (hq : ∀ (u : Icc (0 : ℝ) 1) (w : Circle), q (c (u, w)) = c (u, Circle.exp (d u) * w)) :
    Class.ofDiffeo q = Class.id S := by
  let ρ : ℝ → ℝ := fun v => Real.smoothTransition (3 * v - 1)
  have hρ0 : ∀ v, v ≤ 1 / 3 → ρ v = 0 := fun v hv =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hρ1 : ∀ v, 2 / 3 ≤ v → ρ v = 1 := fun v hv =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hh : ContDiff ℝ ∞ fun p : ℝ × ℝ => -(ρ p.1 * d p.2) :=
    ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub
      contDiff_const)).mul (hd.comp contDiff_snd)).neg
  let c' : (Icc (0 : ℝ) 1 × Circle) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ S.carrier := c
  let C : (Icc (0 : ℝ) 1 × (Icc (0 : ℝ) 1 × Circle)) ≃ₘ^∞⟮(𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ (Icc (0 : ℝ) 1 × S.carrier) :=
    { toEquiv := (_root_.Equiv.refl _).prodCongr c'.toEquiv
      contMDiff_toFun := contMDiff_fst.prodMk (c'.contMDiff.comp contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk (c'.symm.contMDiff.comp contMDiff_snd) }
  let Ψ : (Icc (0 : ℝ) 1 × S.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      (Icc (0 : ℝ) 1 × S.carrier) :=
    C.symm.trans ((rotationFamilyDiffeomorph hh).trans C)
  have hval : ∀ v u (w : Circle),
      Ψ (v, c (u, w)) = (v, c (u, Circle.exp (-(ρ (v : ℝ) * d (u : ℝ))) * w)) :=
    fun v u w => congrArg (fun z => (v, c (rotationFamily (fun p => -(ρ p.1 * d p.2)) (v, z)).2))
      (c.symm_apply_apply (u, w))
  have hfix : ∀ (v u : Icc (0 : ℝ) 1) (w : Circle), d (u : ℝ) = 0 →
      Ψ (v, c (u, w)) = (v, c (u, w)) :=
    fun v u w h => by rw [hval, h, mul_zero, neg_zero, Circle.exp_zero, one_mul]
  have hlow : ∀ (v : Icc (0 : ℝ) 1) p, (v : ℝ) ≤ 1 / 3 → Ψ (v, p) = (v, p) := fun v p hv => by
    obtain ⟨⟨u, w⟩, rfl⟩ : ∃ x : Icc (0 : ℝ) 1 × Circle, c x = p := c'.surjective p
    refine (hval v u w).trans ?_
    rw [hρ0 _ hv, zero_mul, neg_zero, Circle.exp_zero, one_mul]
    rfl
  have hhigh : ∀ (v : Icc (0 : ℝ) 1) p, 2 / 3 ≤ (v : ℝ) → Ψ (v, p) = (v, q.symm p) :=
    fun v p hv => by
      obtain ⟨⟨u, w⟩, rfl⟩ : ∃ x : Icc (0 : ℝ) 1 × Circle, c x = p := c'.surjective p
      have e : q (c (u, Circle.exp (-(d (u : ℝ))) * w)) = c (u, w) := by
        rw [hq, ← mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, one_mul]
      refine (hval v u w).trans (congrArg (Prod.mk v) ?_)
      rw [hρ1 _ hv, one_mul]
      exact (q.symm_apply_apply _).symm.trans (congrArg q.symm e)
  obtain ⟨δ₀, hδ₀, hd0⟩ := Metric.eventually_nhds_iff.1 h0
  obtain ⟨δ₁, hδ₁, hd1⟩ := Metric.eventually_nhds_iff.1 h1
  let ε := min (min δ₀ δ₁) 1
  have hε : 0 < ε := lt_min (lt_min hδ₀ hδ₁) one_pos
  have hprof : ∀ t : EuclideanHalfSpace 1, t.1 0 < ε →
      0 ≤ collarProfile (Manifold.halfLineCoord t) ∧
      collarProfile (Manifold.halfLineCoord t) ≤ 1 / 3 ∧
      collarProfile (Manifold.halfLineCoord t) < δ₀ ∧
      collarProfile (Manifold.halfLineCoord t) < δ₁ := fun t ht => by
    have h0 : 0 ≤ Manifold.halfLineCoord t := Manifold.halfLineCoord_nonneg t
    have ht' : Manifold.halfLineCoord t < ε := ht
    simp only [ε, lt_min_iff] at ht'
    have hle : collarProfile (Manifold.halfLineCoord t) ≤ Manifold.halfLineCoord t := by
      unfold collarProfile
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    refine ⟨div_nonneg h0 (by linarith), ?_, by linarith, by linarith⟩
    unfold collarProfile
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [← Class.ofDiffeo_refl]
  refine Class.ofDiffeo_eq_of_forget (Eq.symm
    (Unoriented.BordismB.TwoBordism.Class.mk_eq_mk_iff.2
      ⟨Ψ, ε, hε, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩))
  · exact hlow _ _ ((cylinderInCollar_fst p).le.trans (hprof p.1 hp).2.1)
  · refine hhigh _ _ (le_trans ?_ (cylinderOutCollar_fst p).ge)
    linarith [(hprof p.1 hp).2.1]
  · obtain ⟨k0, k1, k2, -⟩ := hprof p.1 hp
    have hmem : collarProfile (Manifold.halfLineCoord p.1) ∈ Icc (0 : ℝ) 1 := ⟨k0, by linarith⟩
    have key : ∀ (v : Icc (0 : ℝ) 1) y, Ψ (v, S.inCollar (p.1, y)) = (v, S.inCollar (p.1, y)) :=
      fun v y => by
        rw [hc.2.1 p.1 y ⟨_, hmem⟩ rfl]
        exact hfix _ _ _ (hd0 (by simpa [Real.dist_eq, abs_of_nonneg k0] using k2))
    exact key _ _
  · obtain ⟨k0, k1, -, k3⟩ := hprof p.1 hp
    have hmem : 1 - collarProfile (Manifold.halfLineCoord p.1) ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith, by linarith⟩
    have key : ∀ (v : Icc (0 : ℝ) 1) y, Ψ (v, S.outCollar (p.1, y)) = (v, S.outCollar (p.1, y)) :=
      fun v y => by
        obtain ⟨x, rfl⟩ := hc.surjective_map y
        rw [hc.2.2 p.1 _ ⟨_, hmem⟩ rfl]
        exact hfix _ _ _ (hd1 (by simpa [Real.dist_eq, abs_of_nonneg k0] using k3))
    exact key _ _

namespace TwoBordism.Class

/-- **The class of the positive Dehn twist is unique**: it does not depend on the profile. -/
theorem IsDehnTwist.unique {M : ClosedOrientedManifold 1} {S : BordismB M M} {a b : Class S S}
    (ha : a.IsDehnTwist) (hb : b.IsDehnTwist) : a = b := by
  obtain ⟨ψ, ⟨P, hP, hPi, hPo, hPψ, rfl⟩, r, f, c, g, ⟨rfl, hr⟩, hc, hg, g0, g1, hψ⟩ := ha
  obtain ⟨φ, ⟨Q, hQ, hQi, hQo, hQφ, rfl⟩, r', f', c', g', ⟨-, hr'⟩, hc', hg', g0', g1', hφ⟩ := hb
  obtain rfl := eq_of_heq hr
  obtain rfl := eq_of_heq hr'
  obtain rfl := hc.map_eq hc'
  obtain rfl := hc.chart_eq hc'
  let P' : CollarDiffeo S S := ⟨P, hP, hPi, hPo⟩
  let Q' : CollarDiffeo S S := ⟨Q, hQ, hQi, hQo⟩
  refine (ofDiffeo_eq_of_symm_trans (p := P') (q := Q') ?_).symm
  refine CollarDiffeo.ofDiffeo_eq_id_of_rotation hc
    (d := fun t => 2 * Real.pi * g' t - 2 * Real.pi * g t)
    ((contDiff_const.mul hg').sub (contDiff_const.mul hg)) ?_ ?_ _ fun u w => ?_
  · filter_upwards [g0, g0'] with t e e'
    rw [e, e', sub_self]
  · filter_upwards [g1, g1'] with t e e'
    rw [e, e', sub_self]
  · let w₀ : Circle := Circle.exp (-(2 * Real.pi * g u)) * w
    have e : P' (c (u, w₀)) = c (u, w) := by
      refine ((hPψ _).trans (hψ u w₀)).trans (congrArg (fun z => c (u, z)) ?_)
      change Circle.exp (2 * Real.pi * g u) * (Circle.exp (-(2 * Real.pi * g u)) * w) = w
      rw [← mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, one_mul]
    conv_lhs => rw [CollarDiffeo.trans_apply, ← e, CollarDiffeo.symm_apply_apply]
    refine ((hQφ _).trans (hφ u w₀)).trans (congrArg (fun z => c (u, z)) ?_)
    change Circle.exp (2 * Real.pi * g' u) * (Circle.exp (-(2 * Real.pi * g u)) * w) =
      Circle.exp (2 * Real.pi * g' u - 2 * Real.pi * g u) * w
    rw [← mul_assoc, ← Circle.exp_add, ← sub_eq_add_neg]

end TwoBordism.Class

end BordismB
