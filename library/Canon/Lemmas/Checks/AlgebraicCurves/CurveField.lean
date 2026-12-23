/-
The meromorphic functions on a compact Riemann surface as a function field.
-/
import Canon.Lemmas.Checks.AlgebraicCurves.FunctionField
import Canon.Lemmas.Links3.FunctionField.Finiteness

/-!
# The meromorphic functions form a function field of one variable

Let `X` be a compact connected Riemann surface.  By Riemann–Roch there is, for every large `n`, a
function with one pole, of order `n`, at a given point `Q`.  Let `t` be such a function.  After
multiplication with a polynomial in `t` every function has its poles at `Q`, and the functions with
poles at `Q` only are combinations, over the polynomials in `t`, of those whose order there is
bounded.

## Main results

* `Checks.AlgebraicCurves.FunctionField.exists_order_eq`: functions with one pole.
* `Checks.AlgebraicCurves.FunctionField.isFunctionField`: the field is finite over `ℂ(t)`.
-/

open Filter Set StableMappingClass.Moduli Polynomial IntermediateField
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.AlgebraicCurves.FunctionField

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [ConnectedSpace X]

/-- The orders are integers. -/
theorem lt_iff_add_one_le {m : ℤ} {a : WithTop ℤ} :
    (m : WithTop ℤ) < a ↔ ((m + 1 : ℤ) : WithTop ℤ) ≤ a := by
  cases a with
  | top => simp [WithTop.coe_lt_top]
  | coe k => norm_cast

/-- The order at a point as a valuation. -/
def valuation (x : X) : AddValuation (FunctionField X) (WithTop ℤ) :=
  AddValuation.of (fun φ => φ.order x) (order_eq_top_iff.2 rfl)
    (by simpa using order_algebraMap one_ne_zero x) (fun φ ψ => le_order_add φ ψ x)
    fun φ ψ => order_mul φ ψ x

/-- The valuation is the order. -/
theorem valuation_apply (x : X) (φ : FunctionField X) : valuation x φ = φ.order x :=
  rfl

/-- A multiple of a function with the same order removes the leading term. -/
theorem exists_lt_order_sub {φ ψ : FunctionField X} {x : X} {m : ℤ} (hφ : φ.order x = m)
    (hψ : (m : WithTop ℤ) ≤ ψ.order x) : ∃ a : ℂ, (m : WithTop ℤ) < (ψ - a • φ).order x := by
  obtain ⟨a, ha⟩ := exists_lt_meromorphicOrderAt_sub (φ.toFun.2 x trivial) (ψ.toFun.2 x trivial)
    hφ hψ
  refine ⟨a, ha.trans_eq ?_⟩
  conv_rhs => rw [← toField_toFun φ, ← toField_toFun ψ, ← map_smul, ← map_sub, order_toField]
  rfl

/-- A constant has no pole. -/
theorem order_algebraMap_nonneg (c : ℂ) (x : X) :
    0 ≤ (algebraMap ℂ (FunctionField X) c).order x := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact le_top.trans_eq (order_eq_top_iff.2 (map_zero _)).symm
  · exact (order_algebraMap hc x).ge

/-- A combination of functions without pole has no pole. -/
theorem order_sub_smul_nonneg {φ ψ : FunctionField X} {x : X} (hφ : 0 ≤ φ.order x)
    (hψ : 0 ≤ ψ.order x) (a : ℂ) : 0 ≤ (ψ - a • φ).order x := by
  refine (le_min hψ ?_).trans ((valuation x).map_sub ψ (a • φ))
  rw [Algebra.smul_def, AddValuation.map_mul]
  exact add_nonneg (order_algebraMap_nonneg a x) hφ

/-- A function minus its value vanishes. -/
theorem order_sub_pos {φ : FunctionField X} {x : X} (h : 0 ≤ φ.order x) :
    0 < (φ - algebraMap ℂ _ ((φ.toFun : X → ℂ) x)).order x := by
  set c := (φ.toFun : X → ℂ) x with hc
  have h1 : φ - algebraMap ℂ _ c = toField (φ.toFun - algebraMap ℂ _ c) := by
    rw [map_sub, toField_toFun, AlgHom.commutes]
  have h2 : ContinuousAt ((φ.toFun : X → ℂ) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
    refine ContinuousAt.comp ?_ ((chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x))
    rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
    exact (mdifferentiableAt_toFun h).continuousAt
  rw [h1, order_toField]
  refine (tendsto_zero_iff_meromorphicOrderAt_pos ((φ.toFun - algebraMap ℂ _ c).2 x trivial)).1 ?_
  have h3 := (h2.tendsto.mono_left (nhdsWithin_le_nhds (s := {chartAt ℂ x x}ᶜ))).sub_const c
  rwa [Function.comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x), ← hc, sub_self] at h3

variable [CompactSpace X]

/-- A function without poles is constant. -/
theorem exists_eq_algebraMap {φ : FunctionField X} (h : ∀ x, 0 ≤ φ.order x) :
    ∃ c, φ = algebraMap ℂ _ c := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  refine ⟨(φ.toFun : X → ℂ) x, ?_⟩
  have h1 : φ.toFun = algebraMap ℂ (meromorphicFunctions X) ((φ.toFun : X → ℂ) x) :=
    Subtype.ext (funext fun y => MDifferentiable.apply_eq_of_compactSpace
      (fun z => mdifferentiableAt_toFun (h z)) y x)
  rw [← toField.commutes, ← h1, toField_toFun]

variable (X) in
/-- Functions with one pole of a given large order. -/
theorem exists_order_eq : ∃ c : ℕ, ∀ (x : X) (n : ℕ), c ≤ n → ∃ φ : FunctionField X,
    φ.order x = ((-n : ℤ) : WithTop ℤ) ∧ ∀ y ≠ x, 0 ≤ φ.order y := by
  classical
  obtain ⟨c, hc⟩ : ∃ c, HasSharpSeries X c := ⟨_, hasSharpSeries⟩
  refine ⟨c.toNat, fun x n hn => ?_⟩
  obtain ⟨f, hf, h1, h2⟩ := hc x (Finsupp.single x n) (by
    rw [RiemannSurface.componentDegree_eq_degree, Finsupp.degree_single]; omega)
  refine ⟨toField ⟨f, hf⟩, ?_, fun y hy => ?_⟩
  · rw [order_toField, h2, Finsupp.single_eq_same]
  · rw [order_toField]
    simpa [Finsupp.single_eq_of_ne hy] using h1 y

/-- The functions with one pole of bounded order form a space of finite dimension. -/
theorem exists_finite_span (Q : X) (m : ℕ) : ∃ G : Set (FunctionField X), G.Finite ∧
    ∀ φ : FunctionField X, (∀ y ≠ Q, 0 ≤ φ.order y) → ((-m : ℤ) : WithTop ℤ) ≤ φ.order Q →
      φ ∈ Submodule.span ℂ G := by
  induction m with
  | zero =>
    refine ⟨{1}, finite_singleton _, fun φ h h' => ?_⟩
    obtain ⟨c, rfl⟩ := exists_eq_algebraMap (φ := φ) fun x => by
      rcases eq_or_ne x Q with rfl | hx
      · simpa using h'
      · exact h x hx
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  | succ m ih =>
    obtain ⟨G, hG, h⟩ := ih
    by_cases hψ : ∃ ψ : FunctionField X, (∀ y ≠ Q, 0 ≤ ψ.order y) ∧
      ψ.order Q = ((-(m + 1 : ℕ) : ℤ) : WithTop ℤ)
    · obtain ⟨ψ, hψ, hψQ⟩ := hψ
      refine ⟨insert ψ G, hG.insert ψ, fun φ hφ hφQ => ?_⟩
      obtain ⟨a, ha⟩ := exists_lt_order_sub hψQ hφQ
      have h1 := h (φ - a • ψ) (fun y hy => order_sub_smul_nonneg (hψ y hy) (hφ y hy) a)
        (by
          rw [lt_iff_add_one_le] at ha
          convert ha using 2
          push_cast
          ring)
      rw [← sub_add_cancel φ (a • ψ)]
      exact add_mem (Submodule.span_mono (subset_insert _ _) h1)
        (Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert _ _)))
    · refine ⟨G, hG, fun φ hφ hφQ => h φ hφ ?_⟩
      have h1 := lt_iff_add_one_le.1 (lt_of_le_of_ne hφQ fun h => hψ ⟨φ, hφ, h.symm⟩)
      convert h1 using 2
      push_cast
      ring

omit [CompactSpace X] in
/-- A power does not lower the orders where there is no pole. -/
theorem order_le_order_pow_mul {s φ : FunctionField X} {x : X} (hs : 0 ≤ s.order x) (k : ℕ) :
    φ.order x ≤ (s ^ k * φ).order x := by
  have h : 0 ≤ (s ^ k).order x := by
    rw [← valuation_apply, AddValuation.map_pow]
    exact nsmul_nonneg hs k
  rw [order_mul]
  exact le_add_of_nonneg_left h

omit [CompactSpace X] in
/-- A power of a function that vanishes at a point removes the pole there. -/
theorem exists_order_pow_mul_nonneg {s φ : FunctionField X} {x : X} (hs : 0 < s.order x) :
    ∃ k : ℕ, 0 ≤ (s ^ k * φ).order x := by
  cases h : φ.order x with
  | top => exact ⟨0, by rw [order_mul, h, add_top]; exact le_top⟩
  | coe m =>
    refine ⟨(-m).toNat, ?_⟩
    have h1 : (((-m).toNat : ℤ) : WithTop ℤ) ≤ (s ^ (-m).toNat).order x := by
      rw [← valuation_apply, AddValuation.map_pow, valuation_apply]
      have h2 := nsmul_le_nsmul_right (lt_iff_add_one_le (m := 0).1 hs) (-m).toNat
      refine le_trans (le_of_eq ?_) h2
      rw [← WithTop.coe_nsmul]
      simp
    rw [order_mul, h]
    refine le_trans ?_ (add_le_add_left h1 _)
    rw [← WithTop.coe_add]
    exact WithTop.coe_le_coe.2 (by have := Int.self_le_toNat (-m); omega)

/-- A function with poles becomes one with poles at a given point only, after multiplication with a
polynomial in a function `t` with no pole elsewhere. -/
theorem exists_aeval_mul {Q : X} {t : FunctionField X} (ht : ∀ y ≠ Q, 0 ≤ t.order y)
    (φ : FunctionField X) :
    ∃ p : ℂ[X], p ≠ 0 ∧ ∀ y ≠ Q, 0 ≤ (aeval t p * φ).order y := by
  classical
  have key : ∀ (S : Finset X) (φ : FunctionField X), (∀ y ≠ Q, y ∉ S → 0 ≤ φ.order y) →
      ∃ p : ℂ[X], p ≠ 0 ∧ ∀ y ≠ Q, 0 ≤ (aeval t p * φ).order y := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun φ h => ⟨1, one_ne_zero, fun y hy => by simpa using h y hy (by simp)⟩
    | insert x S _ ih =>
      intro φ h
      rcases eq_or_ne x Q with rfl | hx
      · exact ih φ fun y hy hyS => h y hy (by simp [hy, hyS])
      set c := (t.toFun : X → ℂ) x
      obtain ⟨k, hk⟩ := exists_order_pow_mul_nonneg (φ := φ) (order_sub_pos (ht x hx))
      obtain ⟨p, hp, h'⟩ := ih ((t - algebraMap ℂ _ c) ^ k * φ) fun y hy hyS => by
        rcases eq_or_ne y x with rfl | hyx
        · exact hk
        · refine (h y hy (by simp [hyx, hyS])).trans (order_le_order_pow_mul ?_ k)
          simpa [Algebra.algebraMap_eq_smul_one] using
            order_sub_smul_nonneg (φ := 1) (valuation y).map_one.ge (ht y hy) c
      refine ⟨p * (Polynomial.X - C c) ^ k, mul_ne_zero hp (pow_ne_zero _ (X_sub_C_ne_zero c)),
        fun y hy => ?_⟩
      simpa [mul_assoc] using h' y hy
  rcases eq_or_ne φ 0 with rfl | hφ
  · exact ⟨1, one_ne_zero, fun y _ => by rw [mul_zero, order_eq_top_iff.2 rfl]; exact le_top⟩
  have hfin := finite_setOf_order_ne_zero φ.toFun.2 fun x hx => hφ (order_eq_top_iff.1 hx)
  exact key hfin.toFinset φ fun y _ hy => (not_not.1 fun h => hy (hfin.mem_toFinset.2 h)).ge

/-- **The field has finite degree over the rational functions** in a function with one pole. -/
theorem finiteDimensional_adjoin {c : ℕ} (hc : ∀ (x : X) (n : ℕ), c ≤ n → ∃ φ : FunctionField X,
    φ.order x = ((-n : ℤ) : WithTop ℤ) ∧ ∀ y ≠ x, 0 ≤ φ.order y) {Q : X} {t : FunctionField X}
    {n : ℕ} (hn : 0 < n) (hcn : c ≤ n) (htQ : t.order Q = ((-n : ℤ) : WithTop ℤ))
    (ht : ∀ y ≠ Q, 0 ≤ t.order y) (htr : Transcendental ℂ t) :
    FiniteDimensional ℂ⟮t⟯ (FunctionField X) := by
  obtain ⟨G, hG, h⟩ := exists_finite_span Q (2 * n)
  set V := Submodule.span ℂ⟮t⟯ G
  have h1 (φ : FunctionField X) (hφ : φ ∈ Submodule.span ℂ G) : φ ∈ V :=
    Submodule.span_subset_span ℂ ℂ⟮t⟯ G hφ
  have ht' : t ∈ ℂ⟮t⟯ := mem_adjoin_simple_self ℂ t
  have h2 : ∀ (m : ℕ) (φ : FunctionField X), (∀ y ≠ Q, 0 ≤ φ.order y) →
      ((-m : ℤ) : WithTop ℤ) ≤ φ.order Q → φ ∈ V := by
    intro m
    induction m with
    | zero => exact fun φ hφ hφQ => h1 φ (h φ hφ (le_trans (by norm_cast; omega) hφQ))
    | succ m ih =>
      intro φ hφ hφQ
      by_cases hm : m + 1 ≤ 2 * n
      · exact h1 φ (h φ hφ (le_trans (by norm_cast; omega) hφQ))
      obtain ⟨j, r, hr, hr', hjr⟩ : ∃ j r, n ≤ r ∧ r ≤ 2 * n ∧ m + 1 = n * j + r := by
        refine ⟨(m + 1) / n - 1, (m + 1) % n + n, by omega, ?_, ?_⟩
        · have := Nat.mod_lt (m + 1) hn
          omega
        · have h3 := Nat.div_add_mod (m + 1) n
          have h4 : 1 ≤ (m + 1) / n := (Nat.le_div_iff_mul_le hn).2 (by omega)
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' h4
          rw [hd] at h3 ⊢
          rw [Nat.add_sub_cancel]
          linarith
      obtain ⟨g, hgQ, hg⟩ := hc Q r (hcn.trans hr)
      have hgV : g ∈ V := h1 g (h g hg (by rw [hgQ]; norm_cast; omega))
      have hQ : (t ^ j * g).order Q = ((-(m + 1 : ℕ) : ℤ) : WithTop ℤ) := by
        rw [order_mul, ← valuation_apply, AddValuation.map_pow, valuation_apply, htQ, hgQ,
          ← WithTop.coe_nsmul, ← WithTop.coe_add, hjr]
        congr 1
        push_cast
        ring
      obtain ⟨a, ha⟩ := exists_lt_order_sub hQ hφQ
      have h3 := ih (φ - a • (t ^ j * g)) (fun y hy => order_sub_smul_nonneg
        ((hg y hy).trans (order_le_order_pow_mul (ht y hy) j)) (hφ y hy) a) (by
          rw [lt_iff_add_one_le] at ha
          convert ha using 2
          push_cast
          ring)
      have h4 : t ^ j * g ∈ V := V.smul_mem (⟨t, ht'⟩ ^ j : ℂ⟮t⟯) hgV
      rw [← sub_add_cancel φ (a • (t ^ j * g))]
      exact add_mem h3 (V.smul_of_tower_mem a h4)
  refine ⟨⟨hG.toFinset, ?_⟩⟩
  rw [hG.coe_toFinset, eq_top_iff]
  intro φ _
  obtain ⟨p, hp, hφ⟩ := exists_aeval_mul ht φ
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((-m : ℤ) : WithTop ℤ) ≤ (aeval t p * φ).order Q := by
    cases (aeval t p * φ).order Q with
    | top => exact ⟨0, le_top⟩
    | coe m => exact ⟨m.natAbs, WithTop.coe_le_coe.2 (by omega)⟩
  have h3 : aeval t p ≠ 0 := fun h => hp ((transcendental_iff.1 htr) p h)
  have h4 : aeval t p ∈ ℂ⟮t⟯ := algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton ℂ t)
  have h5 := V.smul_mem (⟨aeval t p, h4⟩⁻¹ : ℂ⟮t⟯) (h2 m _ hφ hm)
  convert h5 using 1
  exact (inv_mul_cancel_left₀ h3 φ).symm

omit [CompactSpace X] in
/-- A function with a pole is transcendental. -/
theorem transcendental_of_order_neg {t : FunctionField X} {Q : X} (ht : t.order Q < 0) :
    Transcendental ℂ t := fun h => by
  obtain ⟨c, rfl⟩ := IsIntegral.mem_range_algebraMap_of_minpoly_splits (K := ℂ)
    (IsAlgebraic.isIntegral h) (IsAlgClosed.splits _)
  exact ht.not_ge (order_algebraMap_nonneg c Q)

/-- **The meromorphic functions form a function field of one variable.** -/
instance isFunctionField : Published3.IsFunctionField ℂ (FunctionField X) := by
  obtain ⟨c, hc⟩ := exists_order_eq X
  obtain ⟨Q⟩ : Nonempty X := inferInstance
  obtain ⟨t, htQ, ht⟩ := hc Q (c + 1) (by omega)
  have htr : Transcendental ℂ t := transcendental_of_order_neg (Q := Q) (by
    rw [htQ]
    exact WithTop.coe_lt_coe.2 (by push_cast; omega))
  exact ⟨t, htr, finiteDimensional_adjoin hc (by omega) (by omega) htQ ht htr⟩

end Checks.AlgebraicCurves.FunctionField
