/-
Curves of genus zero are covered by two affine lines.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.TwoChart
import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Scalar
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists

/-!
# Curves of genus zero

By the Riemann-Roch theorem a curve of genus zero has a rational function with one simple pole. The
functions with poles only there are its polynomials, so the curve is covered by two affine lines.

## Main results

* `CurveField.exists_forall_exists_aeval_eq`: the rational function.
* `ClassicalLanglands.Picard.TwoChartCover.exists_affineLines`: the two lines.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicSet Polynomial Module
open ClassicalLanglands.CurveBridge

namespace CurveField

variable {k K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [IsCurveField k K]

/-- If `t` has one pole and this is simple then the functions with no other pole are the polynomials
in `t`. -/
theorem exists_aeval_eq_of_simplePole {t : K} {x : Place k K} (hx : ord x t = -1)
    (ht : ∀ y ≠ x, t ∈ y.ring) (n : ℕ) {g : K} (hg : ∀ y ≠ x, g ∈ y.ring)
    (hn : -(n : ℤ) ≤ ord x g) : ∃ p : k[X], aeval t p = g := by
  have ht0 : t ≠ 0 := fun h ↦ by simp [h] at hx
  induction n generalizing g with
  | zero =>
    obtain ⟨c, rfl⟩ := exists_eq_algebraMap_of_forall_mem (k := k) (f := g) fun y ↦ by
      by_cases hy : y = x
      · exact hy ▸ mem_ring_of_ord_nonneg x (by simpa using hn)
      · exact hg y hy
    exact ⟨C c, aeval_C t c⟩
  | succ n ih =>
    rcases eq_or_ne g 0 with rfl | hg0
    · exact ⟨0, map_zero _⟩
    have hz : t ^ (n + 1) ≠ 0 := pow_ne_zero _ ht0
    have e : ord x (t ^ (n + 1)) = -(n + 1) := by
      rw [← zpow_natCast, ord_zpow, hx]
      push_cast
      ring
    obtain ⟨c, hc⟩ := exists_sub_algebraMap_ord_pos x (f := g * (t ^ (n + 1))⁻¹)
      (mem_ring_of_ord_nonneg x (by
        rw [ord_mul x hg0 (inv_ne_zero hz), ord_inv, e]
        push_cast at hn
        omega))
    obtain ⟨p, hp⟩ := ih (g := g - algebraMap k K c * t ^ (n + 1)) (fun y hy ↦
      sub_mem (hg y hy) (mul_mem (y.algebraMap_mem c) (pow_mem (ht y hy) _))) (by
        rcases hc with h | h
        · rw [← h, inv_mul_cancel_right₀ hz, sub_self, ord_zero]
          omega
        · have h0 : g * (t ^ (n + 1))⁻¹ - algebraMap k K c ≠ 0 := fun h' ↦ by simp [h'] at h
          rw [show g - algebraMap k K c * t ^ (n + 1) =
            (g * (t ^ (n + 1))⁻¹ - algebraMap k K c) * t ^ (n + 1) by
              rw [sub_mul, inv_mul_cancel_right₀ hz], ord_mul x h0 hz, e]
          omega)
    exact ⟨p + C c * X ^ (n + 1), by simp [hp]⟩

/-- **A curve of genus zero is rational**: it has a function `t` such that the functions regular
where `t` is are the polynomials in `t`, and the same holds for the inverse of `t`. -/
theorem exists_forall_exists_aeval_eq (h : genus k K = 0) :
    ∃ t : K, Transcendental k t ∧ (∀ g, IsRegularAway k t g → ∃ p : k[X], aeval t p = g) ∧
      ∀ g, IsRegularAway k t⁻¹ g → ∃ p : k[X], aeval t⁻¹ p = g := by
  obtain ⟨u, hu⟩ := exists_transcendental (k := k) (K := K)
  obtain ⟨x, -⟩ := exists_notMem_ring hu
  have key {t : K} {x : Place k K} (hx : ord x t = -1) (ht : ∀ y ≠ x, t ∈ y.ring) (g : K)
      (hg : IsRegularAway k t g) : ∃ p : k[X], aeval t p = g :=
    exists_aeval_eq_of_simplePole hx ht (-ord x g).toNat (fun y hy ↦ hg y (ht y hy)) (by omega)
  -- a function with one simple pole
  obtain ⟨t, ht, ht'⟩ : ∃ t ∈ H0 (divisorLattice (Finsupp.single x 1)),
      t ∉ H0 (regular : Place k K → Submodule k K) := by
    refine SetLike.not_le_iff_exists.1 fun hle ↦ ?_
    have h1 := chi_divisorLattice (k := k) (K := K) (Finsupp.single x 1)
    rw [h, degree, Finsupp.sum_single_index rfl, chi] at h1
    have := (isFiniteFamily_regular (k := k) (K := K)).1
    have h2 := Submodule.finrank_mono hle
    rw [finrank_H0_regular] at h2
    omega
  have ht0 : t ≠ 0 := fun h0 ↦ ht' (h0 ▸ zero_mem _)
  have hord (y : Place k K) : -Finsupp.single x (1 : ℤ) y ≤ ord y t :=
    (mem_H0.1 ht y).resolve_left ht0
  have hreg (y : Place k K) (hy : y ≠ x) : t ∈ y.ring := mem_ring_of_ord_nonneg y (by
    simpa [Finsupp.single_apply, hy.symm] using hord y)
  have hx : ord x t = -1 := by
    have h1 := hord x
    rw [Finsupp.single_eq_same] at h1
    refine h1.antisymm' (Int.le_of_lt_add_one (not_le.1 fun h2 ↦ ht' (mem_H0.2 fun y ↦ ?_)))
    by_cases hy : y = x
    · exact hy ▸ mem_ring_of_ord_nonneg x (by omega)
    · exact hreg y hy
  have htr : Transcendental k t :=
    exists_eq_algebraMap_of_forall_mem.transcendental_of_forall_ne fun c hc ↦ by simp [hc] at hx
  -- it has one simple zero
  obtain ⟨y, hy⟩ := exists_notMem_ring (t := t⁻¹) fun h ↦ htr (inv_inv t ▸ h.inv)
  have hy' : 0 < ord y t := by
    rw [mem_ring_iff y (inv_ne_zero ht0), ord_inv] at hy
    omega
  have hzero (z : Place k K) (hz : 0 < ord z t) : z = y ∧ ord y t = 1 := by
    by_contra hne
    refine ht0 ((Submodule.mem_bot k).1 (H0_divisorLattice_eq_bot
      (D := Finsupp.single x 1 - Finsupp.single y 1 - Finsupp.single z 1) ?_ ▸
        mem_H0.2 fun w ↦ mem_ordGE.2 (.inr ?_)))
    · rw [degree_sub, degree_sub]
      simp [degree]
    · have h1 := hord w
      have h2 : z = y → ord y t ≠ 1 := fun h e ↦ hne ⟨h, e⟩
      have hxy : x ≠ y := fun h ↦ by rw [← h] at hy'; omega
      have hxz : x ≠ z := fun h ↦ by rw [← h] at hz; omega
      classical
      simp only [Finsupp.sub_apply, Finsupp.single_apply] at h1 ⊢
      rcases eq_or_ne y w with rfl | hyw
      · rcases eq_or_ne z y with rfl | hzy
        · have := h2 rfl
          simp only [if_neg hxz, if_true]
          omega
        · simp only [if_neg hxy, if_neg hzy, if_true]
          omega
      · rcases eq_or_ne z w with rfl | hzw
        · simp only [if_neg hxz, if_neg hyw, if_true]
          omega
        · simpa only [if_neg hyw, if_neg hzw, sub_zero] using h1
  refine ⟨t, htr, key hx hreg, key (x := y) (by rw [ord_inv, (hzero y hy').2]) fun z hz ↦ ?_⟩
  refine mem_ring_of_ord_nonneg z ?_
  rw [ord_inv]
  exact neg_nonneg.2 (not_lt.1 fun h ↦ hz (hzero z h).1)

end CurveField

namespace ClassicalLanglands.Picard

open CurveField

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  [IsSmoothProjectiveCurve f]

variable (f) in
/-- The regular locus of `t` is an affine line if the rational functions regular there are the
polynomials in `t`. -/
theorem exists_algEquiv_sections [AlgebraicGeometry.IsIntegral X] {U : X.Opens} [Nonempty U]
    {t : X.functionField} (ht : letI := functionFieldAlgebra f; Transcendental k t)
    (hU : letI := functionFieldAlgebra f; ∀ x : closedPoints X, x.1 ∈ U ↔ t ∈ (toPlace f x).ring)
    (h : letI := functionFieldAlgebra f; ∀ g, IsRegularAway k t g → ∃ p : k[X], aeval t p = g) :
    letI := (constants f U).toAlgebra
    ∃ φ : k[X] ≃ₐ[k] Γ(X, U), X.germToFunctionField U (φ Polynomial.X) = t := by
  let _ := functionFieldAlgebra f
  let _ := (constants f U).toAlgebra
  obtain ⟨s, hs⟩ := exists_germToFunctionField_eq (U := U) t fun x hx ↦ by
    rcases eq_genericPoint_or_isClosed f x with h' | hcl
    · exact mem_range_algebraMap_stalk_genericPoint h' t
    · exact (mem_toPlace_ring_iff f ⟨x, hcl⟩ t).1 ((hU ⟨x, hcl⟩).1 hx)
  let g : Γ(X, U) →ₐ[k] X.functionField :=
    { (X.germToFunctionField U).hom with commutes' := germToFunctionField_constants f U }
  have hgs (p : k[X]) : g (aeval s p) = aeval t p :=
    (aeval_algHom_apply g s p).symm.trans (congrArg (aeval · p) hs)
  refine ⟨AlgEquiv.ofBijective (aeval s) ⟨fun p q e ↦ ?_, fun a ↦ ?_⟩,
    (congrArg (X.germToFunctionField U) (aeval_X s)).trans hs⟩
  · exact transcendental_iff_injective.1 ht ((hgs p).symm.trans ((congrArg g e).trans (hgs q)))
  · obtain ⟨p, hp⟩ := h (g a) fun P hP ↦ by
      obtain ⟨x, rfl⟩ := (placeEquiv f).surjective P
      exact (mem_toPlace_ring_iff f x _).2 ⟨X.presheaf.germ U x.1 ((hU x).2 hP) a,
        TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf _ (genericPoint_specializes x.1) a⟩
    exact ⟨p, X.germToFunctionField_injective U ((hgs p).trans hp)⟩

/-- **A curve of genus zero is the union of two affine lines** with inverse coordinates. -/
theorem TwoChartCover.exists_affineLines (C : TwoChartCover f)
    (hg : finrank k (C.toTwoChartCurve.A ⧸ (LinearMap.range C.toTwoChartCurve.i₀.toLinearMap ⊔
      LinearMap.range C.toTwoChartCurve.i₁.toLinearMap)) = 0) :
    ∃ (D : TwoChartCover f) (φ₀ : k[X] ≃ₐ[k] D.toTwoChartCurve.A₀)
      (φ₁ : k[X] ≃ₐ[k] D.toTwoChartCurve.A₁),
      D.toTwoChartCurve.i₀ (φ₀ Polynomial.X) * D.toTwoChartCurve.i₁ (φ₁ Polynomial.X) = 1 := by
  have := CurveBridge.isIntegral f
  let _ := functionFieldAlgebra f
  have := isCurveField f
  have := C.nonempty_inf
  let _ : Algebra C.toTwoChartCurve.A X.functionField :=
    (X.germToFunctionField (C.U₀ ⊓ C.U₁)).hom.toAlgebra
  have : IsScalarTower k C.toTwoChartCurve.A X.functionField :=
    .of_algebraMap_eq fun c ↦ (germToFunctionField_constants f (C.U₀ ⊓ C.U₁) c).symm
  have : IsFractionRing C.toTwoChartCurve.A X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X (C.U₀ ⊓ C.U₁)
      (C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t)
  rw [← C.toTwoChartCurve.genus_eq_finrank_quotient X.functionField] at hg
  obtain ⟨t, ht, h₀, h₁⟩ := exists_forall_exists_aeval_eq hg
  obtain ⟨D, hU₀, hU₁⟩ := exists_twoChartCover_regular_iff f ht
  have := D.nonempty_inf
  have : Nonempty D.U₀ := D.nonempty_inf.map fun x ↦ ⟨x.1, x.2.1⟩
  have : Nonempty D.U₁ := D.nonempty_inf.map fun x ↦ ⟨x.1, x.2.2⟩
  obtain ⟨φ₀, e₀⟩ := exists_algEquiv_sections f ht hU₀ h₀
  obtain ⟨φ₁, e₁⟩ := exists_algEquiv_sections f (fun h ↦ ht (inv_inv t ▸ h.inv)) hU₁ h₁
  have ht0 : t ≠ 0 := fun h ↦ ht (h ▸ isAlgebraic_zero)
  have e (a : Γ(X, D.U₀)) (b : Γ(X, D.U₁)) (ha : X.germToFunctionField D.U₀ a = t)
      (hb : X.germToFunctionField D.U₁ b = t⁻¹) : X.germToFunctionField (D.U₀ ⊓ D.U₁)
        (X.presheaf.map (homOfLE inf_le_left).op a * X.presheaf.map (homOfLE inf_le_right).op b) =
          X.germToFunctionField (D.U₀ ⊓ D.U₁) 1 := by
    simp only [map_mul, map_one, Scheme.germToFunctionField, TopCat.Presheaf.germ_res_apply]
    simp only [Scheme.germToFunctionField] at ha hb
    rw [ha, hb, mul_inv_cancel₀ ht0]
  exact ⟨D, φ₀, φ₁, X.germToFunctionField_injective (D.U₀ ⊓ D.U₁) (e _ _ e₀ e₁)⟩

end ClassicalLanglands.Picard
