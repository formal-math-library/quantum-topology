/-
The dimensions of the residual fields of abelian BF theory.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ResidualPairing
import Canon.Lemmas.Manifold.DeRhamPeriods.Dirichlet
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.RelativeCohomology.VectorSpace

/-!
# The dimensions of the residual fields

By Poincaré–Lefschetz duality the residual fields of a polarised manifold `M` of dimension
`d = n + 1` are counted by the classes relative to one part of the boundary: a class of
`H^q(M, ∂₂M)` counts in degree `d - 2 - q` and, by its dual class, in degree `q - n`.

## Main results

* `Checks.finrank_residualFields_eq_B`, `Checks.finrank_residualFields_eq_A`: the dimensions.
* `Checks.finrank_cohomology_contractible`: a contractible manifold has one class relative to
  nothing.
* `Checks.finrank_relativeCohomology_cylinder`: a cylinder has the cohomology of its base.
-/

open Module Set Manifold AlgebraicTopology BVBFV
open scoped Manifold ContDiff unitInterval

set_option maxSynthPendingDepth 3

noncomputable section

namespace Checks

/-- A family over the numbers equal to one integer is its only member. -/
theorem finrank_pi_natCast_eq (a : ℤ) (F : ℕ → Type) [∀ k, AddCommGroup (F k)]
    [∀ k, Module ℝ (F k)] :
    finrank ℝ ((k : {k : ℕ // (k : ℤ) = a}) → F k.1) =
      if 0 ≤ a then finrank ℝ (F a.toNat) else 0 := by
  split_ifs with h
  · lift a to ℕ using h
    rw [Int.toNat_natCast]
    refine (LinearEquiv.ofBijective (LinearMap.proj (R := ℝ)
      (φ := fun k : {k : ℕ // (k : ℤ) = a} => F k.1) ⟨a, rfl⟩)
      ⟨fun u v e => ?_, fun x => ?_⟩).finrank_eq
    · funext k
      obtain rfl : k = ⟨a, rfl⟩ := Subsingleton.elim _ _
      exact e
    · classical exact ⟨Pi.single ⟨a, rfl⟩ x, Pi.single_eq_same _ _⟩
  · have : IsEmpty {k : ℕ // (k : ℤ) = a} := ⟨fun k => h (k.2 ▸ Int.natCast_nonneg _)⟩
    exact finrank_zero_of_subsingleton

variable {n : ℕ} (P : PolarisedManifold n)

/-- **Poincaré–Lefschetz duality**: the classes relative to the two parts are dual in
complementary degrees. -/
theorem finrank_cohomologyA {p q : ℕ} (h : q + p = n + 1) :
    finrank ℝ (P.cohomologyA p) = finrank ℝ (P.cohomologyB q) := by
  have := P.finiteDimensional_cohomologyA p
  have := P.finiteDimensional_cohomologyB q
  refine le_antisymm ?_ ?_
  · rw [← Subspace.dual_finrank_eq (K := ℝ) (V := P.cohomologyB q)]
    exact LinearMap.finrank_le_finrank_of_injective (f := (classPairing P p q).flip)
      ((injective_iff_map_eq_zero _).2 fun x hx =>
        eq_zero_of_classPairing_left P h x (LinearMap.congr_fun hx))
  · rw [← Subspace.dual_finrank_eq (K := ℝ) (V := P.cohomologyA p)]
    exact LinearMap.finrank_le_finrank_of_injective (f := classPairing P p q)
      ((injective_iff_map_eq_zero _).2 fun y hy =>
        eq_zero_of_classPairing_right P h y (LinearMap.congr_fun hy))

/-- Duality for all integers as degrees. -/
theorem finrank_cohomologyA_toNat {a b : ℤ} (h : a + b = n + 1) :
    (if 0 ≤ a then finrank ℝ (P.cohomologyA a.toNat) else 0) =
      if 0 ≤ b then finrank ℝ (P.cohomologyB b.toNat) else 0 := by
  split_ifs with ha hb hb
  · exact finrank_cohomologyA P (by omega)
  · have : Subsingleton (P.cohomologyA a.toNat) :=
      subsingleton_of_forall_eq 0 fun _ => P.cohomologyA_eq_zero (by omega) _
    exact finrank_zero_of_subsingleton
  · have : Subsingleton (P.cohomologyB b.toNat) :=
      subsingleton_of_forall_eq 0 fun _ => P.cohomologyB_eq_zero (by omega) _
    exact finrank_zero_of_subsingleton.symm
  · rfl

/-- The residual fields are classes relative to the two parts. -/
theorem finrank_residualFields (g : ℤ) :
    finrank ℝ (ResidualFields P g) =
      (if 0 ≤ 1 - g then finrank ℝ (P.cohomologyA (1 - g).toNat) else 0) +
        if 0 ≤ (n : ℤ) - 1 - g then finrank ℝ (P.cohomologyB ((n : ℤ) - 1 - g).toNat) else 0 := by
  have := P.finiteDimensional_cohomologyA
  have := P.finiteDimensional_cohomologyB
  refine (finrank_prod (R := ℝ) (M := (k : {k : ℕ // (k : ℤ) = 1 - g}) → P.cohomologyA k.1)
    (M' := (k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - g}) → P.cohomologyB k.1)).trans ?_
  rw [finrank_pi_natCast_eq _ P.cohomologyA, finrank_pi_natCast_eq _ P.cohomologyB]

/-- **The residual fields counted by the classes relative to `∂₂M`.** -/
theorem finrank_residualFields_eq_B (g : ℤ) :
    finrank ℝ (ResidualFields P g) =
      (if 0 ≤ (n : ℤ) - 1 - g then finrank ℝ (P.cohomologyB ((n : ℤ) - 1 - g).toNat) else 0) +
        if 0 ≤ (n : ℤ) + g then finrank ℝ (P.cohomologyB ((n : ℤ) + g).toNat) else 0 := by
  rw [finrank_residualFields, finrank_cohomologyA_toNat P (b := (n : ℤ) + g) (by ring), add_comm]

/-- **The residual fields counted by the classes relative to `∂₁M`.** -/
theorem finrank_residualFields_eq_A (g : ℤ) :
    finrank ℝ (ResidualFields P g) =
      (if 0 ≤ 1 - g then finrank ℝ (P.cohomologyA (1 - g).toNat) else 0) +
        if 0 ≤ 2 + g then finrank ℝ (P.cohomologyA (2 + g).toNat) else 0 := by
  rw [finrank_residualFields, finrank_cohomologyA_toNat P (a := 2 + g)
    (b := (n : ℤ) - 1 - g) (by ring)]

/-- **A contractible manifold has one class relative to nothing**, the constant one. -/
theorem finrank_cohomology_contractible [ContractibleSpace P.M] {s : Set P.N} {hso : IsOpen s}
    (hs : s = ∅) (q : ℕ) :
    finrank ℝ (P.dirichletCohomology ⟨s, hso⟩ q) =
      if q = 0 then 1 else 0 := by
  subst hs
  obtain ⟨x₀, ⟨H⟩⟩ := id_nullhomotopic P.M
  split_ifs with hq
  · subst hq
    let one : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl ∅ 0) :=
      ⟨⟨fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ (n + 1)) x) (Fin 0)
        (1 : ℝ), isSmoothForm_constOfIsEmpty_const 1, fun _ h => h.elim⟩,
        LinearMap.mem_ker.2 (extDeriv_constOfIsEmpty_const 1)⟩
    refine finrank_eq_one (P.dirichletClass ⟨∅, hso⟩ 0 one) (fun h => ?_)
      fun a => ?_
    · have h1 : one.1.1 = 0 := (Submodule.Quotient.mk_eq_zero _ (x := one)).1 h
      have h2 : one.1.1 x₀ ![] = 0 := by rw [h1]; rfl
      exact one_ne_zero (α := ℝ) h2
    · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      refine ⟨a.1.1 x₀ ![], (map_smul _ _ _).symm.trans (congrArg _ (Subtype.ext (Subtype.ext
        (funext fun z => ?_))))⟩
      ext v
      rw [Subsingleton.elim v ![],
        eq_of_extDeriv_eq_zero a.1.2.1 (LinearMap.mem_ker.1 a.2) z x₀]
      exact mul_one _
  · have hj : DeRhamPeriods.IsBoundaryEmbedding n P.incl :=
      .of_isBoundary P.smooth_incl P.isBoundary
    have := relativeCohomology.subsingleton_of_contraction ℝ ℝ (image_empty P.incl)
      H.toContinuousMap x₀ H.apply_zero H.apply_one hq
    have := (hj.deRhamEquiv isClopen_empty q).toEquiv.subsingleton
    exact finrank_zero_of_subsingleton

/-- **A cylinder has the cohomology of its base.** -/
theorem finrank_relativeCohomology_cylinder (X : Type) [TopologicalSpace X] {S : Set (I × X)}
    (hS : S = ∅) (q : ℕ) :
    finrank ℝ (relativeCohomology ℝ (I × X) ℝ S q) = finrank ℝ (relativeCohomology ℝ X ℝ ∅ q) := by
  subst hS
  let p : C(I × X, X) := .snd
  let i : C(X, I × X) := ⟨fun x => (0, x), by fun_prop⟩
  have hp : MapsTo p ∅ ∅ := mapsTo_empty _ _
  have hi : MapsTo i ∅ ∅ := mapsTo_empty _ _
  refine LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap (relativeCohomology.map ℝ ℝ q i hi)
    (relativeCohomology.map ℝ ℝ q p hp) ?_ ?_)
  · rw [← relativeCohomology.map_comp ℝ ℝ q p i hp hi (mapsTo_empty _ _)]
    exact relativeCohomology.map_id ..
  · rw [← relativeCohomology.map_comp ℝ ℝ q i p hi hp (mapsTo_empty _ _),
      relativeCohomology.map_eq_of_homotopy ℝ ℝ q (f := i.comp p) (g := .id _) (mapsTo_empty _ _)
        (mapsTo_empty _ _) ⟨fun z => (z.1 * z.2.1, z.2.2), by fun_prop⟩ (fun x => by simp [i, p])
        (fun x => by simp) fun _ _ h => h.elim]
    exact relativeCohomology.map_id ..

end Checks
