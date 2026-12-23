/-
Sides of bigons, and annuli between curves that are not parallel.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LiftedPair.Crossings
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Parallel
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Sides of bigons, and annuli between curves that are not parallel

The lower side of a bigon does not turn back.  If two curves cobound an immersed annulus, powers
of their periods are conjugate, so two curves whose classes are no proper powers then are parallel.

## Main results

* `BorderedFloer.CurvePosition.ne_of_isBigon`: a bigon ends at another parameter.
* `BorderedFloer.CurvePosition.not_boundsImmersedAnnulus`: curves that are neither proper powers nor
  parallel cobound no annulus.
-/

open Set

noncomputable section

namespace BorderedFloer.CurvePosition

open PuncturedTorus CurveFloer

variable {γ γ' : ℝ → ℝ × ℝ}

/-- The lower side of a bigon does not come back to its first parameter. -/
theorem ne_of_isBigon (hγ : IsImmersedCurve γ) {s s' t t' : ℝ} (h : IsBigon γ γ' s s' t t') :
    s ≠ s' := by
  obtain ⟨f, φ, ψ, p, hf, hφ, -, hφ₀, hφ₁, -, -, himm, hside⟩ := h
  intro e
  obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_zero (show (-1 : ℝ) < 1 by norm_num)
    hφ.continuous.continuousOn (by rw [hφ₀, hφ₁, e])
  have hlow : HasDerivAt (fun u : ℝ => f (u, -lensHeight u))
      (fderiv ℝ f (c, -lensHeight c) (1, c)) c := by
    have hh : HasDerivAt (fun u : ℝ => -lensHeight u) c c := by
      have := (((hasDerivAt_pow 2 c).const_sub (1 : ℝ)).div_const 2).neg
      exact this.congr_deriv (by simp; ring)
    exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt c
      ((hasDerivAt_id c).prodMk hh)
  have hcurve : HasDerivAt (fun u => γ (φ u)) (0 : ℝ × ℝ) c := by
    have hd := (hγ.2.1.differentiable (by simp) (φ c)).hasDerivAt.scomp c
      (hc' ▸ (hφ.differentiable (by simp) c).hasDerivAt)
    rwa [zero_smul] at hd
  have hev : (fun u => γ (φ u)) =ᶠ[nhds c] fun u => f (u, -lensHeight u) := by
    filter_upwards [Ioo_mem_nhds hc.1 hc.2] with u hu
    exact (hside u (Ioo_subset_Icc_self hu)).1.symm
  have h0 : fderiv ℝ f (c, -lensHeight c) (1, c) = 0 :=
    (hlow.congr_of_eventuallyEq hev).unique hcurve
  have hz : ((c, -lensHeight c) : ℝ × ℝ) ∈ lens := by
    have h0 : 0 ≤ lensHeight c := by rw [lensHeight]; nlinarith [hc.1, hc.2]
    show |-lensHeight c| ≤ _
    rw [abs_neg, abs_of_nonneg h0]
  have hx : fderiv ℝ f (c, -lensHeight c) (1, 0) =
      -(c • fderiv ℝ f (c, -lensHeight c) (0, 1)) := by
    rw [eq_neg_iff_add_eq_zero, ← map_smul, ← map_add]
    simpa using h0
  have hpos := (himm _ hz).1
  rw [hx] at hpos
  simp [cross] at hpos
  linarith

/-- The value of the clamp to the unit interval. -/
private def clamp (u : ℝ) : ℝ :=
  Set.projIcc (0 : ℝ) 1 zero_le_one u

/-- Powers of the periods of two curves that cobound an annulus are conjugate. -/
theorem exists_isConj_period_of_boundsImmersedAnnulus (L : LiftedPair γ γ')
    (h : BoundsImmersedAnnulus γ γ') :
    ∃ e e' : ℤ, e ≠ 0 ∧ e' ≠ 0 ∧ IsConj (L.period₁ ^ e) (L.period₂ ^ e') := by
  obtain ⟨f, φ, ψ, p, q, e, e', hf, hφ, hψ, he, he', hper, himm, hside⟩ := h
  have hmem : ∀ u, clamp u ∈ Icc (0 : ℝ) 1 := fun u => (Set.projIcc _ _ _ u).2
  have hcl : Continuous clamp := continuous_subtype_val.comp continuous_projIcc
  have h0 : clamp 0 = 0 := by simp [clamp]
  have h1 : clamp 1 = 1 := by simp [clamp]
  let G : ℝ × ℝ → ℝ × ℝ := fun z => f (z.1, clamp z.2)
  have hG : Continuous G :=
    hf.continuous.comp (continuous_fst.prodMk (hcl.comp continuous_snd))
  have hoff : ∀ z k, G z ≠ latticePoint k := fun z => (himm _ _ (hmem z.2)).2
  obtain ⟨v, hv⟩ := exists_isSheet hG hoff
  -- one period of the strip
  have hshift : IsSheet (fun z => G z + latticePoint q) fun z => v (z.1 + 1, z.2) := by
    have e : (fun z => G z + latticePoint q) = fun z => G (z.1 + 1, z.2) :=
      funext fun z => ((hper z.1 (clamp z.2)).1).symm
    rw [e]
    exact hv.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)
  have hc := hv.mul_inv_eq hshift (q := q) (fun z => rfl) hoff (0, 0) (0, 1)
  -- the two sides
  have hlow : IsSheet (fun x : ℝ => γ (φ x)) fun x => v (x, 0) := by
    have e : (fun x : ℝ => γ (φ x)) = fun x => G (x, 0) := funext fun x => by
      show _ = f _
      rw [h0, (hside x).1]
    rw [e]
    exact hv.comp (continuous_id.prodMk continuous_const)
  have hupp : IsSheet (fun x : ℝ => γ' (ψ x) + latticePoint p) fun x => v (x, 1) := by
    have e : (fun x : ℝ => γ' (ψ x) + latticePoint p) = fun x => G (x, 1) := funext fun x => by
      show _ = f _
      rw [h1, (hside x).2]
    rw [e]
    exact hv.comp (continuous_id.prodMk continuous_const)
  have hw : IsSheet (fun x : ℝ => γ (φ x)) fun x => L.sheet₁ (φ x) :=
    L.isSheet₁.comp hφ.continuous
  have hw' : IsSheet (fun x : ℝ => γ' (ψ x) + latticePoint p) fun x => L.sheet₂ (ψ x) :=
    isSheet_add_latticePoint (L.isSheet₂.comp hψ.continuous) p
  have e₁ := hw.mul_inv_eq hlow (q := 0) (fun x => by simp) (fun x => L.closed₁.2.2 _) 1 0
  have e₂ := hw'.mul_inv_eq hupp (q := 0) (fun x => by simp)
    (fun x k hk => L.closed₂.2.2 (ψ x) (k - p) (by
      rw [sub_eq_add_neg, PuncturedTorus.latticePoint_add, PuncturedTorus.latticePoint_neg, ← hk]
      abel)) 1 0
  have d₁ : L.sheet₁ (φ 1) = L.period₁ ^ e * L.sheet₁ (φ 0) := by
    rw [← L.sheet₁_add_int, ← (hper 0 0).2.1, zero_add]
  have d₂ : L.sheet₂ (ψ 1) = L.period₂ ^ e' * L.sheet₂ (ψ 0) := by
    rw [← L.sheet₂_add_int, ← (hper 0 0).2.2, zero_add]
  simp only [zero_add] at hc
  rw [d₁] at e₁
  rw [d₂] at e₂
  refine ⟨e, e', he, he', isConj_iff.2
    ⟨(v (0, 1) * (L.sheet₂ (ψ 0))⁻¹)⁻¹ * (v (0, 0) * (L.sheet₁ (φ 0))⁻¹), ?_⟩⟩
  have k₁ : v (1, 0) * (v (0, 0))⁻¹ =
      (v (0, 0) * (L.sheet₁ (φ 0))⁻¹) * L.period₁ ^ e * (v (0, 0) * (L.sheet₁ (φ 0))⁻¹)⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul] at e₁; rw [e₁]; group
  have k₂ : v (1, 1) * (v (0, 1))⁻¹ =
      (v (0, 1) * (L.sheet₂ (ψ 0))⁻¹) * L.period₂ ^ e' * (v (0, 1) * (L.sheet₂ (ψ 0))⁻¹)⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul] at e₂; rw [e₂]; group
  generalize v (0, 0) * (L.sheet₁ (φ 0))⁻¹ = a at k₁ ⊢
  generalize v (0, 1) * (L.sheet₂ (ψ 0))⁻¹ = b at k₂ ⊢
  rw [hc, k₂] at k₁
  calc b⁻¹ * a * L.period₁ ^ e * (b⁻¹ * a)⁻¹ = b⁻¹ * (a * L.period₁ ^ e * a⁻¹) * b := by group
    _ = L.period₂ ^ e' := by rw [← k₁]; group

/-- The subgroup of two commuting elements of a free group is cyclic: it is free and
commutative, so it has one free generator at most. -/
theorem exists_common_root {α : Type*} {P Q : FreeGroup α} (h : Commute P Q) :
    ∃ (c : FreeGroup α) (i j : ℤ), P = c ^ i ∧ Q = c ^ j := by
  classical
  set H := Subgroup.closure ({P, Q} : Set (FreeGroup α))
  have hcomm : ∀ x y : H, x * y = y * x := fun x y => Subtype.ext (by
    have hx : (x : FreeGroup α) ∈ Subgroup.centralizer {P, Q} := by
      refine (Subgroup.closure_le _).2 ?_ x.2
      rintro z (rfl | rfl) w (rfl | rfl)
      exacts [rfl, h.symm.eq, h.eq, rfl]
    have hy : (y : FreeGroup α) ∈ Subgroup.centralizer {(x : FreeGroup α)} := by
      refine (Subgroup.closure_le _).2 ?_ y.2
      rintro z hz w rfl
      exact ((Subgroup.mem_centralizer_iff.1 hx) z hz).symm
    exact Subgroup.mem_centralizer_iff.1 hy _ rfl)
  let E := IsFreeGroup.mulEquiv H
  have : Subsingleton (IsFreeGroup.Generators H) := ⟨fun a b => by
    by_contra hab
    have hswap : FreeGroup.of a * FreeGroup.of b = FreeGroup.of b * FreeGroup.of a :=
      E.injective (by rw [map_mul, map_mul, hcomm])
    have himage := congrArg (FreeGroup.lift fun z =>
      if z = a then Equiv.swap (0 : Fin 3) 1 else Equiv.swap 1 2) hswap
    simp [Ne.symm hab] at himage
    exact absurd himage (by decide)⟩
  have key : ∃ c, ∀ x : FreeGroup (IsFreeGroup.Generators H), ∃ n : ℤ, c ^ n = x := by
    rcases isEmpty_or_nonempty (IsFreeGroup.Generators H) with h0 | h0
    · exact ⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩
    · have := uniqueOfSubsingleton (Classical.arbitrary (IsFreeGroup.Generators H))
      obtain ⟨c, hc⟩ := IsCyclic.exists_generator (α := FreeGroup (IsFreeGroup.Generators H))
      exact ⟨c, fun x => Subgroup.mem_zpowers_iff.1 (hc x)⟩
  obtain ⟨c, hc⟩ := key
  obtain ⟨i, hi⟩ := hc (E.symm ⟨P, Subgroup.subset_closure (by simp)⟩)
  obtain ⟨j, hj⟩ := hc (E.symm ⟨Q, Subgroup.subset_closure (by simp)⟩)
  exact ⟨(E c : H), i, j,
    by rw [← SubgroupClass.coe_zpow, ← map_zpow, hi, E.apply_symm_apply],
    by rw [← SubgroupClass.coe_zpow, ← map_zpow, hj, E.apply_symm_apply]⟩

/-- Elements of a free group that are no proper powers and have a common power are equal up to
inversion. -/
theorem eq_or_eq_inv_of_zpow_eq {α : Type*} {P Q : FreeGroup α}
    (hP : ∀ g, ∀ n : ℕ, 2 ≤ n → P ≠ g ^ n) (hQ : ∀ g, ∀ n : ℕ, 2 ≤ n → Q ≠ g ^ n) {e e' : ℤ}
    (he : e ≠ 0) (h : P ^ e = Q ^ e') : P = Q ∨ P = Q⁻¹ := by
  have hcomm : Commute Q P := by
    refine mul_inv_eq_iff_eq_mul.1 ?_
    refine zpow_left_injective he ?_
    show (Q * P * Q⁻¹) ^ e = P ^ e
    rw [conj_zpow, h, ← zpow_one_add, ← zpow_neg_one, ← zpow_add]
    simp
  obtain ⟨c, i, j, hi, hj⟩ := exists_common_root hcomm
  have key : ∀ {R : FreeGroup α} {k : ℤ}, (∀ g, ∀ n : ℕ, 2 ≤ n → R ≠ g ^ n) → R = c ^ k →
      k = 1 ∨ k = -1 := by
    intro R k hR hk
    have h2 : k.natAbs < 2 := by
      by_contra hlt
      rw [not_lt] at hlt
      rcases Int.natAbs_eq k with hk' | hk'
      · exact hR c _ hlt (by rw [hk, hk', zpow_natCast, Int.natAbs_natCast])
      · exact hR c⁻¹ _ hlt (by rw [hk, hk', zpow_neg, zpow_natCast, inv_pow, Int.natAbs_neg,
          Int.natAbs_natCast])
    have h0 : k ≠ 0 := fun h0 => hR 1 2 le_rfl (by rw [hk, h0, zpow_zero, one_pow])
    omega
  rcases key hQ hi with rfl | rfl <;> rcases key hP hj with rfl | rfl <;>
    simp [hi, hj]

/-- Curves that are neither proper powers nor parallel cobound no immersed annulus. -/
theorem not_boundsImmersedAnnulus {c d : DecoratedCurve} (hc : ¬ c.IsProperPower)
    (hd : ¬ d.IsProperPower) (h : ¬ CurveUniqueness.IsParallel c.curve d.curve) :
    ¬ BoundsImmersedAnnulus c.curve d.curve := by
  intro hb
  obtain ⟨L⟩ := nonempty_liftedPair c.isImmersed.1 d.isImmersed.1
  obtain ⟨e, e', he, -, hconj⟩ := exists_isConj_period_of_boundsImmersedAnnulus L hb
  obtain ⟨g, hg⟩ := isConj_iff.1 hconj
  rw [← conj_zpow] at hg
  have h₁ : holonomy c.curve = ConjClasses.mk (g * L.period₁ * g⁻¹) := by
    rw [holonomy_eq L.isSheet₁ L.closed₁, ConjClasses.mk_eq_mk_iff_isConj]
    exact isConj_iff.2 ⟨g, rfl⟩
  have h₂ : holonomy d.curve = ConjClasses.mk L.period₂ := holonomy_eq L.isSheet₂ L.closed₂
  refine h ?_
  rcases eq_or_eq_inv_of_zpow_eq
      (fun a n hn e => hc ((isProperPower_iff c).2 ⟨a, n, hn, by rw [h₁, e]⟩))
      (fun a n hn e => hd ((isProperPower_iff d).2 ⟨a, n, hn, by rw [h₂, e]⟩)) he hg with e | e
  · exact Or.inl ((isFreelyHomotopic_iff_holonomy_eq L.closed₁ L.closed₂).2 (by rw [h₁, h₂, e]))
  · exact Or.inr ((isFreelyHomotopic_iff_holonomy_eq L.closed₁ (isClosedCurve_reverse L.closed₂)).2
      (by rw [holonomy_reverse L.isSheet₂ L.closed₂, h₁, e]; rfl))

end BorderedFloer.CurvePosition
