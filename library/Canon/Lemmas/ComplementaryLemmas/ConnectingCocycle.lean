import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Continuity of the connecting map from `PGL_r` to the multiplicative group

Let `K` be an algebraic extension of a field `k`, with the Krull topology on its group of
automorphisms.  A locally constant map to `PGL_r(K)` has a locally constant lift `g` to `GL_r(K)`,
and the scalars `g(σ) σ(g(τ)) g(στ)⁻¹` of such a lift are then a locally constant cochain.  A lift
that is not locally constant can have a cochain that is not locally constant.

## Main results

* `ComplementaryLemmas.ConnectingCocycle.exists_isLocallyConstant_lift`: a locally constant lift.
* `ComplementaryLemmas.ConnectingCocycle.isLocallyConstant_of_lift`: the cochain is locally constant.
* `ComplementaryLemmas.ConnectingCocycle.exists_of_isCocycle`: for a cocycle the products are scalars.
* `ComplementaryLemmas.ConnectingCocycle.cocycle_rule`: the scalars are a cocycle.
* `ComplementaryLemmas.ConnectingCocycle.exists_coboundary_of_lifts`: another lift changes the cochain by a
  coboundary.
* `ComplementaryLemmas.ConnectingCocycle.exists_lift_not_isLocallyConstant`: a lift of the trivial map whose
  cochain is not continuous, and
  `ComplementaryLemmas.ConnectingCocycle.exists_lift_not_isLocallyConstant_rat` is an example over `ℚ`.
-/

open Matrix
open scoped MatrixGroups

namespace ComplementaryLemmas.ConnectingCocycle

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {r : ℕ}

/-- A locally constant map to `PGL_r` has a locally constant lift to `GL_r`. -/
theorem exists_isLocallyConstant_lift {X : Type*} [TopologicalSpace X] {f : X → PGL(r, K)}
    (hf : IsLocallyConstant f) :
    ∃ g : X → GL (Fin r) K, IsLocallyConstant g ∧ ∀ x, ProjGenLinGroup.mk (g x) = f x := by
  obtain ⟨s, hs⟩ := (ProjGenLinGroup.mk_surjective (n := Fin r) (R := K)).hasRightInverse
  exact ⟨s ∘ f, hf.comp s, fun x => hs (f x)⟩

/-- Scalar matrices determine the scalar. -/
theorem scalar_injective [NeZero r] :
    Function.Injective (GeneralLinearGroup.scalar (R := K) (Fin r)) := fun a b h => by
  have h' := congrArg (fun A : GL (Fin r) K => A 0 0) h
  refine Units.ext ?_
  simpa using h'

/-- Scalar matrices commute with all matrices. -/
theorem scalar_mul_comm (a : Kˣ) (A : GL (Fin r) K) :
    GeneralLinearGroup.scalar (Fin r) a * A = A * GeneralLinearGroup.scalar (Fin r) a :=
  GeneralLinearGroup.ext fun i j => by simp [mul_comm]

/-- An automorphism acts on scalar matrices through the scalar. -/
theorem map_scalar (σ : K ≃ₐ[k] K) (a : Kˣ) :
    GeneralLinearGroup.map σ.toRingEquiv.toRingHom (GeneralLinearGroup.scalar (Fin r) a) =
      GeneralLinearGroup.scalar (Fin r) (Units.map (σ : K →* K) a) :=
  GeneralLinearGroup.ext fun i j => by
    by_cases h : i = j <;> simp [h]

/-- Automorphisms act on matrices as a group. -/
theorem map_mul_apply (σ τ : K ≃ₐ[k] K) (A : GL (Fin r) K) :
    GeneralLinearGroup.map (σ * τ).toRingEquiv.toRingHom A =
      GeneralLinearGroup.map σ.toRingEquiv.toRingHom
        (GeneralLinearGroup.map τ.toRingEquiv.toRingHom A) :=
  GeneralLinearGroup.ext fun _ _ => rfl

/-- The automorphisms of an algebraic extension act continuously on the extension with its discrete
topology. -/
theorem isLocallyConstant_apply [Algebra.IsAlgebraic k K] (x : K) :
    IsLocallyConstant fun σ : K ≃ₐ[k] K => σ x := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun σ => ?_
  refine ⟨(fun τ => σ⁻¹ * τ) ⁻¹' (MulAction.stabilizer (K ≃ₐ[k] K) x),
    (stabilizer_isOpen_of_isIntegral x).preimage (continuous_const_mul _), by simp, fun τ hτ => ?_⟩
  have h : σ (σ⁻¹ (τ x)) = σ x := congrArg σ hτ
  simpa using h

/-- The automorphisms of an algebraic extension act continuously on matrices. -/
theorem isLocallyConstant_map [Algebra.IsAlgebraic k K] (A : GL (Fin r) K) :
    IsLocallyConstant fun σ : K ≃ₐ[k] K =>
      GeneralLinearGroup.map σ.toRingEquiv.toRingHom A := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ => ?_
  have h : ∀ᶠ τ in nhds σ, ∀ i j : Fin r, τ (A i j) = σ (A i j) :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      (isLocallyConstant_apply (k := k) (A i j)).eventually_eq σ
  exact h.mono fun τ hτ => GeneralLinearGroup.ext fun i j => hτ i j

variable {g g' : (K ≃ₐ[k] K) → GL (Fin r) K} {c c' : (K ≃ₐ[k] K) × (K ≃ₐ[k] K) → Kˣ}

/-- **The connecting cochain of a locally constant lift is locally constant.** -/
theorem isLocallyConstant_of_lift [NeZero r] [Algebra.IsAlgebraic k K] (hg : IsLocallyConstant g)
    (hc : ∀ σ τ : K ≃ₐ[k] K, GeneralLinearGroup.scalar (Fin r) (c (σ, τ)) =
      g σ * GeneralLinearGroup.map σ.toRingEquiv.toRingHom (g τ) * (g (σ * τ))⁻¹) :
    IsLocallyConstant c := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun ⟨σ, τ⟩ => ?_
  filter_upwards [(continuous_fst.tendsto (σ, τ)).eventually (hg.eventually_eq σ),
    (continuous_snd.tendsto (σ, τ)).eventually (hg.eventually_eq τ),
    (continuous_mul.tendsto (σ, τ)).eventually (hg.eventually_eq (σ * τ)),
    (continuous_fst.tendsto (σ, τ)).eventually ((isLocallyConstant_map (g τ)).eventually_eq σ)]
    with p e1 e2 e3 e4
  refine scalar_injective (r := r) ?_
  rw [hc σ τ, show c p = c (p.1, p.2) from rfl, hc p.1 p.2, e1, e2, e3, e4]

/-- **For a lift of a cocycle the products are scalars.** The cocycle condition
`f(στ) = f(σ) σ(f(τ))` is read on the lift. -/
theorem exists_of_isCocycle (hf : ∀ σ τ : K ≃ₐ[k] K, ProjGenLinGroup.mk (g (σ * τ)) =
      ProjGenLinGroup.mk (g σ * GeneralLinearGroup.map σ.toRingEquiv.toRingHom (g τ))) :
    ∃ c : (K ≃ₐ[k] K) × (K ≃ₐ[k] K) → Kˣ, ∀ σ τ : K ≃ₐ[k] K,
      GeneralLinearGroup.scalar (Fin r) (c (σ, τ)) =
        g σ * GeneralLinearGroup.map σ.toRingEquiv.toRingHom (g τ) * (g (σ * τ))⁻¹ := by
  choose u hu using fun p : (K ≃ₐ[k] K) × (K ≃ₐ[k] K) =>
    ProjGenLinGroup.mk_eq_mk_iff.1 (hf p.1 p.2)
  refine ⟨u, fun σ τ => ?_⟩
  rw [← hu (σ, τ), ← scalar_mul_comm, mul_inv_cancel_right]

/-- **The connecting cochain is a cocycle**: `c(σ, τ) c(στ, ρ) = σ(c(τ, ρ)) c(σ, τρ)`. -/
theorem cocycle_rule [NeZero r]
    (hc : ∀ σ τ : K ≃ₐ[k] K, GeneralLinearGroup.scalar (Fin r) (c (σ, τ)) =
      g σ * GeneralLinearGroup.map σ.toRingEquiv.toRingHom (g τ) * (g (σ * τ))⁻¹)
    (σ τ ρ : K ≃ₐ[k] K) :
    c (σ, τ) * c (σ * τ, ρ) = Units.map (σ : K →* K) (c (τ, ρ)) * c (σ, τ * ρ) := by
  have h (σ τ : K ≃ₐ[k] K) : g σ * GeneralLinearGroup.map σ.toRingEquiv.toRingHom (g τ) =
      GeneralLinearGroup.scalar (Fin r) (c (σ, τ)) * g (σ * τ) := by
    rw [hc, inv_mul_cancel_right]
  refine scalar_injective (r := r) (mul_right_cancel (b := g (σ * τ * ρ)) ?_)
  rw [map_mul, map_mul, mul_assoc, ← h, map_mul_apply, ← mul_assoc, ← h, mul_assoc, ← map_mul, h,
    map_mul, map_scalar, ← mul_assoc, ← scalar_mul_comm, mul_assoc, h, mul_assoc, mul_assoc]

/-- Central factors of a product can be collected. -/
theorem mul_central_rearrange {M : Type*} [Group M] (A B D : M) {s t w : M}
    (hs : ∀ x, s * x = x * s) (ht : ∀ x, t * x = x * t) (hw : ∀ x, w * x = x * w) :
    A * s * (B * t) * (D * w)⁻¹ = A * B * D⁻¹ * (s * t * w⁻¹) := by
  calc A * s * (B * t) * (D * w)⁻¹ = A * (s * B) * (t * (D * w)⁻¹) := by group
    _ = A * B * (s * (D * w)⁻¹) * t := by rw [hs B, ht]; group
    _ = A * B * (w * D)⁻¹ * (s * t) := by rw [hs (D * w)⁻¹, hw D]; group
    _ = A * B * D⁻¹ * (w⁻¹ * (s * t) * w) * w⁻¹ := by group
    _ = A * B * D⁻¹ * (s * t * w⁻¹) := by rw [mul_assoc w⁻¹, ← hw (s * t)]; group

/-- **Another lift changes the connecting cochain by a coboundary**, of a locally constant cochain
if both lifts are locally constant. -/
theorem exists_coboundary_of_lifts [NeZero r]
    (hgg' : ∀ σ, ProjGenLinGroup.mk (g σ) = ProjGenLinGroup.mk (g' σ))
    (hc : ∀ σ τ : K ≃ₐ[k] K, GeneralLinearGroup.scalar (Fin r) (c (σ, τ)) =
      g σ * GeneralLinearGroup.map σ.toRingEquiv.toRingHom (g τ) * (g (σ * τ))⁻¹)
    (hc' : ∀ σ τ : K ≃ₐ[k] K, GeneralLinearGroup.scalar (Fin r) (c' (σ, τ)) =
      g' σ * GeneralLinearGroup.map σ.toRingEquiv.toRingHom (g' τ) * (g' (σ * τ))⁻¹) :
    ∃ u : (K ≃ₐ[k] K) → Kˣ, (IsLocallyConstant g → IsLocallyConstant g' → IsLocallyConstant u) ∧
      ∀ σ τ, c' (σ, τ) = c (σ, τ) * (u σ * Units.map (σ : K →* K) (u τ) * (u (σ * τ))⁻¹) := by
  choose u hu using fun σ => ProjGenLinGroup.mk_eq_mk_iff.1 (hgg' σ)
  refine ⟨u, fun hg hg' => (IsLocallyConstant.iff_eventually_eq _).2 fun σ => ?_, fun σ τ => ?_⟩
  · filter_upwards [hg.eventually_eq σ, hg'.eventually_eq σ] with τ h1 h2
    refine scalar_injective (r := r) (mul_left_cancel (a := g σ) ?_)
    rw [hu σ, ← h1, hu τ, h2]
  · refine scalar_injective (r := r) ?_
    rw [hc', map_mul, hc, ← hu σ, ← hu τ, ← hu (σ * τ), map_mul, map_mul, map_mul, map_scalar,
      map_inv]
    exact mul_central_rearrange _ _ _ (scalar_mul_comm _) (scalar_mul_comm _) (scalar_mul_comm _)

/-- **A lift that is not continuous.** If the group of automorphisms is not discrete, then the
trivial map to `PGL_r` has a lift whose connecting cochain is not locally constant: the lift is the
identity except at the automorphism `1`, where it is a scalar `a ≠ 1` of the ground field. -/
theorem exists_lift_not_isLocallyConstant [Algebra.IsAlgebraic k K]
    (hd : ¬ DiscreteTopology (K ≃ₐ[k] K)) {a : kˣ} (ha : a ≠ 1) (r : ℕ) :
    ∃ (g : (K ≃ₐ[k] K) → GL (Fin r) K) (c : (K ≃ₐ[k] K) × (K ≃ₐ[k] K) → Kˣ),
      (∀ σ, ProjGenLinGroup.mk (g σ) = 1) ∧
      (∀ σ τ : K ≃ₐ[k] K, GeneralLinearGroup.scalar (Fin r) (c (σ, τ)) =
        g σ * GeneralLinearGroup.map σ.toRingEquiv.toRingHom (g τ) * (g (σ * τ))⁻¹) ∧
      ¬ IsLocallyConstant c := by
  classical
  have : T2Space (K ≃ₐ[k] K) := krullTopology_t2
  let b : Kˣ := Units.map (algebraMap k K : k →* K) a
  have hb : b ≠ 1 := fun h => ha (Units.map_injective (algebraMap k K).injective
    (h.trans (map_one _).symm))
  let u : (K ≃ₐ[k] K) → Kˣ := fun σ => if σ = 1 then b else 1
  have hu (σ τ : K ≃ₐ[k] K) : Units.map (σ : K →* K) (u τ) = u τ := by
    by_cases h : τ = 1
    · refine Units.ext ?_
      simp [u, h, b]
    · simp [u, h]
  refine ⟨fun σ => GeneralLinearGroup.scalar (Fin r) (u σ),
    fun p => u p.1 * u p.2 * (u (p.1 * p.2))⁻¹, fun σ => by simp, fun σ τ => ?_, fun hc => hd ?_⟩
  · rw [map_scalar, hu, map_mul, map_mul, map_inv]
  · -- near `(1, τ)` with `τ ≠ 1` the cochain would be constant
    by_contra hd'
    obtain ⟨τ, hτ⟩ : ∃ τ : K ≃ₐ[k] K, τ ≠ 1 := by
      by_contra h
      push Not at h
      have : Subsingleton (K ≃ₐ[k] K) := ⟨fun x y => (h x).trans (h y).symm⟩
      exact hd' inferInstance
    have h1 : ∀ᶠ σ in nhds (1 : K ≃ₐ[k] K), u σ * u τ * (u (σ * τ))⁻¹ = b :=
      (((Continuous.prodMk_left τ).tendsto (1 : K ≃ₐ[k] K)).eventually
        (hc.eventually_eq (1, τ))).mono fun σ hσ => hσ.trans (by simp [u, hτ])
    have h2 : ∀ᶠ σ in nhds (1 : K ≃ₐ[k] K), σ ≠ τ⁻¹ :=
      isOpen_ne.eventually_mem (inv_ne_one.2 hτ).symm
    refine hd' (discreteTopology_of_isOpen_singleton_one (isOpen_singleton_iff_nhds_eq_pure _ |>.2
      (le_antisymm (Filter.le_pure_iff.2 ?_) (pure_le_nhds _))))
    filter_upwards [h1, h2] with σ e1 e2
    by_contra h
    have h3 : σ ≠ 1 := h
    have h4 : σ * τ ≠ 1 := fun h => e2 (eq_inv_of_mul_eq_one_left h)
    refine hb (e1.symm.trans ?_)
    simp [u, h3, h4, hτ]

/-- The absolute Galois group of the rational numbers is not discrete. -/
theorem not_discreteTopology_rat (K : Type*) [Field K] [Algebra ℚ K] [IsGalois ℚ K]
    [IsSepClosed K] : ¬ DiscreteTopology (K ≃ₐ[ℚ] K) := fun h => by
  have h1 : FiniteDimensional ℚ (⊤ : IntermediateField ℚ K) :=
    (InfiniteGalois.isOpen_iff_finite _).1 (isOpen_discrete _)
  have h2 : FiniteDimensional ℚ K :=
    LinearEquiv.finiteDimensional (IntermediateField.topEquiv (F := ℚ) (E := K)).toLinearEquiv
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (Module.finrank ℚ K + 1)
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C (2 : ℚ)) :=
    X_pow_sub_C_irreducible_of_prime hprime fun b hb => by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have h3 := congrArg (padicValRat 2) hb
      rw [padicValRat.pow, show padicValRat 2 (2 : ℚ) = 1 from padicValRat.self (by norm_num)]
        at h3
      have h4 : (p : ℤ) ∣ 1 := ⟨_, h3.symm⟩
      exact hprime.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h4)
  obtain ⟨x, hx⟩ := IsSepClosed.exists_aeval_eq_zero K _ hirr.degree_pos.ne' hirr.separable
  have h5 := minpoly.eq_of_irreducible_of_monic hirr hx (Polynomial.monic_X_pow_sub_C _
    hprime.ne_zero)
  have h6 := minpoly.natDegree_le (A := ℚ) x
  rw [← h5, Polynomial.natDegree_X_pow_sub_C] at h6
  omega

/-- **The example over the separable closure of `ℚ`**: the trivial map to `PGL_r` has a lift whose
connecting cochain is not continuous. -/
theorem exists_lift_not_isLocallyConstant_rat (r : ℕ) :
    ∃ (g : (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) → GL (Fin r) (SeparableClosure ℚ))
      (c : (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) ×
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) → (SeparableClosure ℚ)ˣ),
      (∀ σ, ProjGenLinGroup.mk (g σ) = 1) ∧
      (∀ σ τ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ,
        GeneralLinearGroup.scalar (Fin r) (c (σ, τ)) =
          g σ * GeneralLinearGroup.map σ.toRingEquiv.toRingHom (g τ) * (g (σ * τ))⁻¹) ∧
      ¬ IsLocallyConstant c :=
  exists_lift_not_isLocallyConstant (not_discreteTopology_rat _)
    (a := Units.mk0 2 two_ne_zero) (fun h => by simpa using congrArg Units.val h) r

end ComplementaryLemmas.ConnectingCocycle
