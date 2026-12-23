import Canon.Topology.Knot.Braid.LawrenceKrammer.Fork

/-!
# Computing loop degrees and the winding homomorphism by lifts through the exponential

The loop degree `BraidGroup.loopDegree` of a loop in the punctured plane is read off any
continuous logarithm of the loop: the two ends of the logarithm differ by `2πi` times the degree.
This file collects that criterion, ways to produce logarithms (of circles, of products, of
concatenated paths, of any path), and the resulting criterion for the winding homomorphism
`BraidGroup.windingHom` of a loop of pairs of points.
-/

namespace BraidGroup

open unitInterval

/-- A lift `Γ` through `exp` of a loop `γ` at `w` in `ℂ ∖ {0}` with `Γ 1 = Γ 0 + 2πim` shows that
`γ` has loop degree `m`. -/
theorem loopDegree_eq_ofAdd_of_exp_lift {w : {z : ℂ // z ≠ 0}} (γ : Path w w) (Γ : C(I, ℂ))
    (hΓ : ∀ s, Complex.exp (Γ s) = γ s) (m : ℤ) (h : Γ 1 = Γ 0 + 2 * Real.pi * Complex.I * m) :
    loopDegree w (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd m := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Γ 0 = Complex.log w + k * (2 * Real.pi * Complex.I) :=
    Complex.exp_eq_exp_iff_exists_int.1 (by rw [hΓ 0, γ.source, Complex.exp_log w.2])
  let Γ' : C(I, ℂ) := ⟨fun s => Γ s - k * (2 * Real.pi * Complex.I), by fun_prop⟩
  let e : (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) ⁻¹' {w} :=
    ⟨Complex.log w, Set.mem_preimage.2 (Set.mem_singleton_iff.2
      (Subtype.ext (Complex.exp_log w.2)))⟩
  have hmem : 2 * Real.pi * Complex.I * m ∈ AddSubgroup.zmultiples (2 * Real.pi * Complex.I) :=
    AddSubgroup.mem_zmultiples_iff.2 ⟨m, by rw [zsmul_eq_mul, mul_comm]⟩
  have hl : Complex.isAddQuotientCoveringMap_exp.isCoveringMap.liftPath γ.toContinuousMap
      e (γ.source.trans e.2.symm) = Γ' := by
    symm
    rw [IsCoveringMap.eq_liftPath_iff']
    refine ⟨funext fun s => Subtype.ext ?_, ?_⟩
    · simp only [Γ', Function.comp_apply, ContinuousMap.coe_mk, Complex.exp_sub, hΓ s,
        Complex.exp_int_mul_two_pi_mul_I, div_one, Path.coe_toContinuousMap]
    · simp only [Γ', e, ContinuousMap.coe_mk, hk, add_sub_cancel_right]
  have hmono : (Complex.isAddQuotientCoveringMap_exp.isCoveringMap.monodromy
      (Path.Homotopic.Quotient.mk γ) e : ℂ) = Complex.log w + 2 * Real.pi * Complex.I * m :=
    (congrArg (fun f : C(I, ℂ) => f 1) hl).trans (by
      simp only [Γ', ContinuousMap.coe_mk, h, hk]
      ring)
  have hg : Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite e
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      MulOpposite.op (Multiplicative.ofAdd ⟨2 * Real.pi * Complex.I * m, hmem⟩) := by
    rw [IsAddQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_Iff, MulOpposite.unop_op]
    refine Eq.trans ?_ hmono.symm
    exact add_comm _ _
  have h1 : twoPiIMultiplesEquiv ⟨2 * Real.pi * Complex.I * m, hmem⟩ = m := by
    rw [twoPiIMultiplesEquiv, AddEquiv.symm_apply_eq]
    ext
    exact (zsmul_eq_mul _ _).trans (mul_comm _ _) |>.symm
  show (AddEquiv.toMultiplicative twoPiIMultiplesEquiv) (MulOpposite.opMulEquiv.symm
    (Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite e
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) = _
  rw [hg]
  exact congrArg Multiplicative.ofAdd h1

/-- The function `s ↦ e^{2πis}` takes values on the unit circle. -/
theorem norm_exp_two_pi_I_mul (s : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * s)‖ = 1 := by
  have : 2 * Real.pi * Complex.I * s = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- A loop `s ↦ u + c e^{2πis}` with `‖c‖ < ‖u‖` has a lift through `exp` that closes up. -/
theorem exists_lift_of_norm_lt (u c : ℂ) (h : ‖c‖ < ‖u‖) :
    ∃ L : C(I, ℂ), (∀ s : I, Complex.exp (L s) =
      u + c * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ))) ∧ L 1 = L 0 := by
  have hu : u ≠ 0 := fun h0 => by simp [h0] at h; exact (norm_nonneg c).not_gt h
  have hre : ∀ s : ℝ, 0 < (1 + c * Complex.exp (2 * Real.pi * Complex.I * s) / u).re := by
    intro s
    have hn : ‖c * Complex.exp (2 * Real.pi * Complex.I * s) / u‖ < 1 := by
      rw [norm_div, norm_mul, norm_exp_two_pi_I_mul, mul_one,
        div_lt_one (norm_pos_iff.2 hu)]
      exact h
    have := Complex.abs_re_le_norm (c * Complex.exp (2 * Real.pi * Complex.I * s) / u)
    rw [Complex.add_re, Complex.one_re]
    linarith [neg_abs_le (c * Complex.exp (2 * Real.pi * Complex.I * s) / u).re]
  refine ⟨⟨fun s => Complex.log u +
    Complex.log (1 + c * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) / u),
    continuous_const.add (Continuous.clog (by fun_prop) fun s =>
      Complex.mem_slitPlane_iff.2 (Or.inl (hre s)))⟩, ?_, ?_⟩
  · intro s
    simp only [ContinuousMap.coe_mk, Complex.exp_add, Complex.exp_log hu]
    rw [Complex.exp_log (fun h0 => by have := hre s; rw [h0] at this; simp at this)]
    field_simp
  · simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, Complex.ofReal_one,
      Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_two_pi_mul_I, Complex.exp_zero]

/-- The loop `s ↦ w e^{2πis}` with `w ≠ 0` has a lift through `exp` whose ends differ by
`2πi`. -/
theorem exists_lift_of_circle (w : ℂ) (hw : w ≠ 0) :
    ∃ L : C(I, ℂ), (∀ s : I, Complex.exp (L s) =
      w * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ))) ∧
      L 1 = L 0 + 2 * Real.pi * Complex.I * (1 : ℤ) := by
  refine ⟨⟨fun s => Complex.log w + 2 * Real.pi * Complex.I * (s : ℝ), by fun_prop⟩, ?_, ?_⟩
  · intro s
    simp only [ContinuousMap.coe_mk, Complex.exp_add, Complex.exp_log hw]
  · simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, Complex.ofReal_one,
      Complex.ofReal_zero, mul_zero, add_zero, mul_one, Int.cast_one]

/-- Lifts through `exp` of finitely many loops add up to a lift of their product, and the
numbers of turns add up. -/
theorem exists_lift_prod (P : Finset ℂ) (f : ℂ → I → ℂ) (n : ℂ → ℤ)
    (h : ∀ p ∈ P, ∃ L : C(I, ℂ), (∀ s, Complex.exp (L s) = f p s) ∧
      L 1 = L 0 + 2 * Real.pi * Complex.I * (n p : ℤ)) :
    ∃ L : C(I, ℂ), (∀ s, Complex.exp (L s) = ∏ p ∈ P, f p s) ∧
      L 1 = L 0 + 2 * Real.pi * Complex.I * ((∑ p ∈ P, n p : ℤ) : ℤ) := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨⟨fun _ => 0, continuous_const⟩, fun s => by simp, by simp⟩
  | insert a P ha ih =>
    obtain ⟨La, hLa, hLa1⟩ := h a (Finset.mem_insert_self a P)
    obtain ⟨L, hL, hL1⟩ := ih fun p hp => h p (Finset.mem_insert_of_mem hp)
    refine ⟨⟨fun s => La s + L s, La.continuous.add L.continuous⟩, fun s => ?_, ?_⟩
    · rw [ContinuousMap.coe_mk, Complex.exp_add, hLa, hL, Finset.prod_insert ha]
    · simp only [ContinuousMap.coe_mk]
      rw [hLa1, hL1, Finset.sum_insert ha]
      push_cast
      ring

/-- A loop `s ↦ u + c e^{2πis}` with `‖u‖ < ‖c‖` has a lift through `exp` whose ends differ by
`2πi`. -/
theorem exists_lift_of_lt_norm (u c : ℂ) (h : ‖u‖ < ‖c‖) :
    ∃ L : C(I, ℂ), (∀ s : I, Complex.exp (L s) =
      u + c * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ))) ∧
      L 1 = L 0 + 2 * Real.pi * Complex.I * (1 : ℤ) := by
  have hc : c ≠ 0 := fun h0 => by simp [h0] at h; exact (norm_nonneg u).not_gt h
  have hre : ∀ s : ℝ, 0 < (1 + u * Complex.exp (-(2 * Real.pi * Complex.I * s)) / c).re := by
    intro s
    have hn : ‖u * Complex.exp (-(2 * Real.pi * Complex.I * s)) / c‖ < 1 := by
      have h1 : ‖Complex.exp (-(2 * Real.pi * Complex.I * s))‖ = 1 := by
        rw [Complex.exp_neg, norm_inv, norm_exp_two_pi_I_mul, inv_one]
      rw [norm_div, norm_mul, h1, mul_one, div_lt_one (norm_pos_iff.2 hc)]
      exact h
    have := Complex.abs_re_le_norm (u * Complex.exp (-(2 * Real.pi * Complex.I * s)) / c)
    rw [Complex.add_re, Complex.one_re]
    linarith [neg_abs_le (u * Complex.exp (-(2 * Real.pi * Complex.I * s)) / c).re]
  refine ⟨⟨fun s => Complex.log c + 2 * Real.pi * Complex.I * (s : ℝ) +
    Complex.log (1 + u * Complex.exp (-(2 * Real.pi * Complex.I * (s : ℝ))) / c),
    (by fun_prop : Continuous fun s : I => Complex.log c + 2 * Real.pi * Complex.I * (s : ℝ)).add
      (Continuous.clog (by fun_prop) fun s => Complex.mem_slitPlane_iff.2 (Or.inl (hre s)))⟩,
    ?_, ?_⟩
  · intro s
    simp only [ContinuousMap.coe_mk, Complex.exp_add, Complex.exp_log hc]
    rw [Complex.exp_log (fun h0 => by have := hre s; rw [h0] at this; simp at this),
      Complex.exp_neg]
    have he : Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) ≠ 0 := Complex.exp_ne_zero _
    field_simp
    ring
  · simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, Complex.ofReal_one,
      Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero, Complex.exp_neg,
      Complex.exp_two_pi_mul_I, Int.cast_one, add_zero]
    ring

/-- Every path in the punctured plane has a continuous logarithm. -/
theorem exists_lift_of_continuous (F : C(I, {z : ℂ // z ≠ 0})) :
    ∃ L : C(I, ℂ), ∀ s, Complex.exp (L s) = F s := by
  have h0 : F 0 = (⟨Complex.exp (Complex.log (F 0)), Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) :=
    Subtype.ext (Complex.exp_log (F 0).2).symm
  refine ⟨Complex.isAddQuotientCoveringMap_exp.isCoveringMap.liftPath F (Complex.log (F 0)) h0,
    fun s => ?_⟩
  have h := congrFun (Complex.isAddQuotientCoveringMap_exp.isCoveringMap.liftPath_lifts F
    (Complex.log (F 0)) h0) s
  exact congrArg Subtype.val h

/-- Logarithms along a loop conjugated by a path: if `f ∘ β` has a logarithm along the path `β`
from `a` to `b`, and `f ∘ lam` has one along the loop `lam` at `b` whose ends differ by `2πim`,
then `f` has a logarithm along the loop `β · lam · β⁻¹` at `a` whose ends differ by `2πim`. -/
theorem exists_lift_conj {X : Type*} [TopologicalSpace X] (f : X → ℂ)
    {a b : X} (β : Path a b) (lam : Path b b) (m : ℤ)
    (hβ : ∃ L : C(I, ℂ), ∀ s, Complex.exp (L s) = f (β s))
    (hl : ∃ L : C(I, ℂ), (∀ s, Complex.exp (L s) = f (lam s)) ∧
      L 1 = L 0 + 2 * Real.pi * Complex.I * m) :
    ∃ L : C(I, ℂ), (∀ s, Complex.exp (L s) = f (((β.trans lam).trans β.symm) s)) ∧
      L 1 = L 0 + 2 * Real.pi * Complex.I * m := by
  obtain ⟨Ll, hLl, hLl1⟩ := hl
  obtain ⟨Lb, hLb⟩ := hβ
  have hfb : f b ≠ 0 := by
    rw [← β.target, ← hLb 1]
    exact Complex.exp_ne_zero _
  have hper : Complex.exp (2 * Real.pi * Complex.I * m) = 1 := by
    rw [mul_comm]
    exact Complex.exp_int_mul_two_pi_mul_I m
  let A : Path (Lb 0) (Lb 1) := ⟨Lb, rfl, rfl⟩
  let B : Path (Lb 1) (Lb 1 + 2 * Real.pi * Complex.I * m) :=
    ⟨⟨fun s => Ll s - Ll 0 + Lb 1, by fun_prop⟩, by simp, by
      show Ll 1 - Ll 0 + Lb 1 = _
      rw [hLl1]
      ring⟩
  let C : Path (Lb 1 + 2 * Real.pi * Complex.I * m) (Lb 0 + 2 * Real.pi * Complex.I * m) :=
    ⟨⟨fun s => Lb (σ s) + 2 * Real.pi * Complex.I * m, by fun_prop⟩, by simp, by simp⟩
  have hA : ∀ s, Complex.exp (A s) = f (β s) := hLb
  have hB : ∀ s, Complex.exp (B s) = f (lam s) := by
    intro s
    show Complex.exp (Ll s - Ll 0 + Lb 1) = _
    rw [Complex.exp_add, Complex.exp_sub, hLl s, hLl 0, hLb 1, lam.source, β.target]
    exact div_mul_cancel₀ _ hfb
  have hC : ∀ s, Complex.exp (C s) = f (β.symm s) := by
    intro s
    show Complex.exp (Lb (σ s) + 2 * Real.pi * Complex.I * m) = _
    rw [Complex.exp_add, hper, mul_one, hLb (σ s)]
    rfl
  refine ⟨((A.trans B).trans C).toContinuousMap, fun s => ?_, ?_⟩
  · show Complex.exp (((A.trans B).trans C) s) = _
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with h1
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs with h2
      · exact hA _
      · exact hB _
    · exact hC _
  · show ((A.trans B).trans C) 1 = ((A.trans B).trans C) 0 + _
    rw [Path.target, Path.source]

/-- The winding homomorphism of a loop of pairs `{x(s), y(s)}`, read off logarithms: if `U` is a
continuous logarithm of `∏ (x - p) (y - p)` over the punctures `p` whose ends differ by `2πia`,
and `V` one of `(x - y) ^ 2` whose ends differ by `2πib`, the loop is sent to `q ^ a * t ^ b`. -/
theorem windingHom_eq_ofAdd_of_lifts {D : Set ℂ} (P : Finset ℂ)
    (c₀ : UnorderedConfigTwo ↥(D \ (P : Set ℂ))) (γ : Path c₀ c₀)
    (x y : C(I, ↥(D \ (P : Set ℂ)))) (h : ∀ s, x s ≠ y s)
    (hγ : ∀ s, γ s = pairPath x y h s) (U V : C(I, ℂ)) (a b : ℤ)
    (hU : ∀ s, Complex.exp (U s) = ∏ p ∈ P, ((x s : ℂ) - p) * ((y s : ℂ) - p))
    (hU1 : U 1 = U 0 + 2 * Real.pi * Complex.I * a)
    (hV : ∀ s, Complex.exp (V s) = ((x s : ℂ) - y s) ^ 2)
    (hV1 : V 1 = V 0 + 2 * Real.pi * Complex.I * b) :
    windingHom P c₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (a, b) := by
  have ha : loopDegree _ (FundamentalGroup.map (punctureProduct P) c₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = Multiplicative.ofAdd a := by
    refine loopDegree_eq_ofAdd_of_exp_lift (γ.map (punctureProduct P).continuous) U
      (fun s => ?_) a hU1
    rw [hU s]
    show _ = (punctureProduct P (γ s) : ℂ)
    rw [hγ s]
    rfl
  have hb : loopDegree _ (FundamentalGroup.map (discriminant P) c₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = Multiplicative.ofAdd b := by
    refine loopDegree_eq_ofAdd_of_exp_lift (γ.map (discriminant P).continuous) V
      (fun s => ?_) b hV1
    rw [hV s]
    show _ = (discriminant P (γ s) : ℂ)
    rw [hγ s]
    rfl
  show Multiplicative.ofAdd ((loopDegree _ (FundamentalGroup.map (punctureProduct P) c₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))).toAdd,
    (loopDegree _ (FundamentalGroup.map (discriminant P) c₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))).toAdd) = _
  rw [ha, hb]
  rfl

end BraidGroup
