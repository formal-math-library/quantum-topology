/-
The half turn about the crossing of two curves that cross once.
-/
import Canon.Bridge.Proofs.Waldhausen.DiagonalPairs
import Canon.Surface.CutSystem.Action.Proofs.Transitive
import Canon.Trisection.Proofs.Loose.SlideBand

/-!
# The half turn about a crossing

Two curves that cross once are exchanged by an orientation preserving diffeomorphism which moves
no point outside a given connected open set about them.  Its square keeps both curves and, since
the exchange reverses the frames of the two curves at the crossing, it runs each of them
backwards.

## Main results

* `HandleCalculus.exists_preserves_carry_pair_of_isPreconnected`: pairs of curves crossing once
  are carried to one another inside a connected open set.
* `HandleCalculus.exists_halfTurn`: the half turn.
-/

open Set Function Module Canon
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {F : Type} [TopologicalSpace F] [T2Space F] [ConnectedSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]

/-- Pairs of curves that cross once in a connected open set are carried to one another by an
orientation preserving diffeomorphism which moves no point outside the set. -/
theorem exists_preserves_carry_pair_of_isPreconnected (o : Manifold.Orientation (𝓡 2) F)
    {U : Set F} (hU : IsOpen U) (hc : IsPreconnected U) {x y x₀ y₀ : SimpleClosedCurve (𝓡 2) F}
    (h : x.MeetsOnce y) (h₀ : x₀.MeetsOnce y₀) (hx : x.range ⊆ U) (hy : y.range ⊆ U)
    (hx₀ : x₀.range ⊆ U) (hy₀ : y₀.range ⊆ U) :
    ∃ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, o.Preserves o φ ∧ EqOn φ id Uᶜ ∧ φ '' x.range = x₀.range ∧
      φ '' y.range = y₀.range := by
  have hodd : ∀ {u v : SimpleClosedCurve (𝓡 2) F}, u.MeetsOnce v → u.range ⊆ U → v.range ⊆ U →
      IsPreconnected (U \ v.range) := fun huv hu hv =>
    isPreconnected_diff_of_odd o.toOther hU hc hv hu huv.symm.1 (huv.symm.2 ▸ odd_one)
  obtain ⟨_, hT, hTU, hTy⟩ := isTwistEquivalentIn_of_isPreconnected_diff o.toOther hU hc hy hy₀
    (hodd h hx hy) (hodd h₀ hx₀ hy₀)
  obtain ⟨s, rfl, -⟩ := Surface.CutSystem.exists_diffeomorph_eq_of_isTwistGenerated o hT
  have hxs : (x.mapDiffeomorph s).range = s '' x.range := x.range_mapDiffeomorph s
  obtain ⟨u, hu, k, hk, hky, hkx⟩ := CarriedKeeping.of_meetsOnce o.toOther hU hy₀
    (hxs ▸ (image_mono hx).trans (image_eq_of_eqOn_compl s.bijective hTU).subset) hx₀
    (SimpleClosedCurve.MeetsOnce.of_image h s hxs hTy.symm) h₀
  obtain ⟨φ, hφ, hφo⟩ := Surface.CutSystem.exists_diffeomorph_eq_of_isTwistGenerated o
    ((IsTwistGenerated.of_isotopy hk.isCompactlyIsotopicToId).comp
      ((TwistWord.isTwistGenerated_toDiffeomorph u).comp hT))
  obtain ⟨huU, huy⟩ := toDiffeomorph_keeps hu
  refine ⟨φ, hφo, fun p hp => ?_, ?_, ?_⟩
  · show φ p = p
    rw [hφ, comp_apply, comp_apply, hTU hp, id, huU hp, id, hk.apply_of_notMem hp]
  · rw [hφ, image_comp, image_comp, ← hxs, hkx]
  · rw [hφ, image_comp, image_comp, hTy, huy, hky]

omit [T2Space F] [ConnectedSpace F] in
/-- An orientation preserving diffeomorphism keeps the frames of two curves at a common point. -/
theorem isPositivePair_mapDiffeomorph_iff {o : ManifoldOrientation (𝓡 2) F}
    {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F} (hφ : IsOrientationPreserving o o φ) {a b : SimpleClosedCurve (𝓡 2) F}
    {s t : ℝ} {p : F} (hs : a s = p) (ht : b t = p) :
    IsPositivePair o (φ p) ((a.mapDiffeomorph φ).velocity s) ((b.mapDiffeomorph φ).velocity t) ↔
      IsPositivePair o p (a.velocity s) (b.velocity t) := by
  have hv : ∀ (c : SimpleClosedCurve (𝓡 2) F) u, (c.mapDiffeomorph φ).velocity u =
      differential (𝓡 2) (𝓡 2) φ (c u) (c.velocity u) := fun c u =>
    congrArg (· (1 : ℝ)) (mfderiv_comp (f := c.toFun) u (φ.mdifferentiable (by simp) _)
      (c.contMDiff_toFun.mdifferentiableAt (by simp)))
  rw [IsPositivePair, IsPositivePair, hv, hv, hs, ht]
  obtain ⟨e, he⟩ := hφ p
  rw [he]
  refine iff_of_eq (congrArg _ (funext fun r => ?_))
  simp only [frameMap, comp_apply]
  rw [show Fin.cast finrank_euclideanSpace_fin (Fin.cast e r) =
    Fin.cast finrank_euclideanSpace_fin r from Fin.ext rfl]
  generalize Fin.cast finrank_euclideanSpace_fin r = u
  fin_cases u <;> rfl

omit [T2Space F] [ConnectedSpace F] [IsManifold (𝓡 2) ∞ F] in
/-- The velocity after a change of parameter. -/
theorem velocity_eq_deriv_smul {a b : SimpleClosedCurve (𝓡 2) F} {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (h : ∀ t, b (f t) = a t) (t : ℝ) :
    a.velocity t = deriv f t • b.velocity (f t) := by
  have hc := mfderiv_comp (f := f) (g := b.toFun) t
    (b.contMDiff_toFun.mdifferentiableAt (by simp)) (hf t).mdifferentiableAt
  rw [show b.toFun ∘ f = a.toFun from funext h] at hc
  have hd : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f t : ℝ →L[ℝ] ℝ) 1 = deriv f t • (1 : ℝ) := by
    rw [mfderiv_eq_fderiv, smul_eq_mul, mul_one]
    rfl
  exact (congrArg (· (1 : ℝ)) hc).trans ((congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) b.toFun (f t)) hd).trans
    (map_smul (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) b.toFun (f t)) _ _))

omit [T2Space F] [ConnectedSpace F] in
/-- Multiples of a positive pair by factors with positive product. -/
theorem isPositivePair_smul {o : ManifoldOrientation (𝓡 2) F} {z : F}
    {v w : EuclideanSpace ℝ (Fin 2)} (h : IsPositivePair o z v w) {m n : ℝ} (hmn : 0 < m * n) :
    IsPositivePair o z (m • v) (n • w) := by
  obtain ⟨f, hf, ho, hv⟩ := h
  refine ⟨f, hf, ho, ?_⟩
  have hs := f.map_smul_univ (![m, n] ∘ Fin.cast finrank_euclideanSpace_fin)
    (![v, w] ∘ Fin.cast finrank_euclideanSpace_fin)
  have hp : ∏ i, (![m, n] ∘ Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) i = m * n :=
    (Fintype.prod_equiv (finCongr finrank_euclideanSpace_fin) _ ![m, n] fun _ => rfl).trans
      (Fin.prod_univ_two _)
  rw [hp, smul_eq_mul] at hs
  refine lt_of_lt_of_eq (mul_pos hmn hv) (hs.symm.trans (congrArg f (funext fun i => ?_)))
  simp only [comp_apply]
  generalize Fin.cast finrank_euclideanSpace_fin i = u
  fin_cases u <;> rfl

omit [ConnectedSpace F] in
/-- Two parametrisations of one curve differ by a differentiable change of parameter, and its
derivative has one sign. -/
theorem exists_parameter {a b : SimpleClosedCurve (𝓡 2) F} (h : a.range ⊆ b.range) :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ (∀ t, b (f t) = a t) ∧
      ((∀ t, 0 < deriv f t) ∨ ∀ t, deriv f t < 0) := by
  obtain ⟨f, hf, hfe, hd⟩ := exists_lift_of_range_subset (I := 𝓡 2) a.contMDiff_toFun
    b.contMDiff_toFun b.periodic a.immersion b.immersion b.injective_mod h
  refine ⟨f, hf.differentiable (by simp), hfe, ?_⟩
  by_contra! hne
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (hf.continuous_deriv (by simp)) hne.1 hne.2
  exact hd t ht

/-- **The half turn.**  Two curves that cross once are each run backwards by an orientation
preserving diffeomorphism which moves no point outside a connected open set about them. -/
theorem exists_halfTurn (o : Manifold.Orientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    (hc : IsPreconnected U) {a b : SimpleClosedCurve (𝓡 2) F} (h : a.MeetsOnce b)
    (ha : a.range ⊆ U) (hb : b.range ⊆ U) :
    ∃ (ρ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (f : ℝ → ℝ), o.Preserves o ρ ∧ EqOn ρ id Uᶜ ∧
      ρ '' a.range = a.range ∧ ρ '' b.range = b.range ∧ Continuous f ∧ StrictAnti f ∧
      ∀ t, ρ (a t) = a (f t) := by
  obtain ⟨k, hk, hkU, hka, hkb⟩ :=
    exists_preserves_carry_pair_of_isPreconnected o hU hc h h.symm ha hb hb ha
  obtain ⟨f, hfd, hf, hf0⟩ := exists_parameter ((a.range_mapDiffeomorph k).trans hka).le
  obtain ⟨g, hgd, hg, hg0⟩ := exists_parameter ((b.range_mapDiffeomorph k).trans hkb).le
  have hf' : ∀ t, k (a t) = b (f t) := fun t => (hf t).symm
  have hg' : ∀ t, k (b t) = a (g t) := fun t => (hg t).symm
  -- the crossing is fixed
  obtain ⟨p, hp⟩ := ncard_eq_one.1 h.2
  obtain ⟨⟨s, hs⟩, t, ht⟩ : p ∈ a.range ∩ b.range := hp ▸ rfl
  have hkp : k p = p := by
    have : k p ∈ a.range ∩ b.range := ⟨by rw [← ht, hg']; exact ⟨_, rfl⟩,
      by rw [← hs, hf']; exact ⟨_, rfl⟩⟩
    rwa [hp] at this
  have hfv : (a.mapDiffeomorph k).velocity s = deriv f s • b.velocity t := by
    obtain ⟨m, hm⟩ := b.injective_mod t (f s) (by rw [ht, hf, ← hkp, ← hs]; rfl)
    rw [velocity_eq_deriv_smul hfd hf, hm, b.velocity_add_int]
  have hgv : (b.mapDiffeomorph k).velocity t = deriv g t • a.velocity s := by
    obtain ⟨m, hm⟩ := a.injective_mod s (g t) (by rw [hs, hg, ← hkp, ← ht]; rfl)
    rw [velocity_eq_deriv_smul hgd hg, hm, a.velocity_add_int]
  -- one of the two curves is reversed
  have hle : ¬0 < deriv f s * deriv g t := fun hpos => by
    have h₁ := isPositivePair_mapDiffeomorph_iff ((o.preserves_toOther_iff o k).2 hk) hs ht
    rw [hkp, hfv, hgv] at h₁
    have h₂ := isPositivePair_swap o.toOther p (h.1 s t (hs.trans ht.symm))
    by_cases h₃ : IsPositivePair o.toOther p (a.velocity s) (b.velocity t)
    · refine h₂.1 ?_ h₃
      have hm := left_ne_zero_of_mul hpos.ne'
      have hn := right_ne_zero_of_mul hpos.ne'
      have := isPositivePair_smul (h₁.2 h₃) (m := (deriv f s)⁻¹) (n := (deriv g t)⁻¹)
        (by rw [← mul_inv]; exact inv_pos.2 hpos)
      rwa [inv_smul_smul₀ hm, inv_smul_smul₀ hn] at this
    · exact h₃ (h₁.1 (isPositivePair_smul (h₂.2 h₃) hpos))
  have hanti : StrictAnti (g ∘ f) := by
    rcases hf0 with h3 | h3 <;> rcases hg0 with h4 | h4
    · exact absurd (mul_pos (h3 s) (h4 t)) hle
    · exact (strictAnti_of_deriv_neg h4).comp_strictMono (strictMono_of_deriv_pos h3)
    · exact (strictMono_of_deriv_pos h4).comp_strictAnti (strictAnti_of_deriv_neg h3)
    · exact absurd (mul_pos_of_neg_of_neg (h3 s) (h4 t)) hle
  have hkd := k.mdifferentiable (by simp)
  refine ⟨k.trans k, g ∘ f, hk.comp hk hkd hkd, fun z hz => ?_, ?_, ?_,
    hgd.continuous.comp hfd.continuous, hanti, fun x => ?_⟩
  · show k (k z) = z
    rw [hkU hz, id, hkU hz, id]
  · show (k ∘ k) '' a.range = a.range
    rw [image_comp, hka, hkb]
  · show (k ∘ k) '' b.range = b.range
    rw [image_comp, hkb, hka]
  · show k (k (a x)) = a (g (f x))
    rw [hf', hg']

end HandleCalculus

end
