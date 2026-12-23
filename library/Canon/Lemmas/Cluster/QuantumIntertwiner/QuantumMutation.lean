import Canon.Lemmas.Cluster.QuantumIntertwiner.DilogFamily
import Canon.Lemmas.FurtherTheorems.QuantumDouble.FlipUnique
import Canon.Lemmas.Published5.SchwartzAction.Continuation
import Canon.Lemmas.Published5.SchwartzAction.Intertwiner
import Canon.Lemmas.Published5.SchwartzAction.Phase

/-!
# The intertwiner of a mutation and the quantum mutation

The intertwiner of a mutation of a feed carries the action of every Laurent polynomial in the
coordinates of the mutated double to the action of its image under the quantum mutation, if this
image is a Laurent polynomial again.

## Main results

* `Cluster.IsQuantumDouble.inner_mutationIntertwiner`
-/

open Complex FurtherTheory.WeylOrbit QuantumTeichmuller Published5.SchwartzAction
open FurtherTheorems.QuantumModularAction
open scoped BoundedContinuousFunction InnerProductSpace LaurentPolynomial Real

noncomputable section

namespace Cluster.IsQuantumDouble

open Feed.QuantumTorus Skein Skein.QuantumTorus Skein.QuantumTorus.FractionField

section Intertwiner

universe u

variable {I J : Type u} [Fintype I] [DecidableEq I] [Fintype J] {f : Feed I} {g : Feed J} {k : I}
  {μ : I ≃ J}

/-- The pull-back along the monomial part of a mutation carries the Laurent polynomials of the
mutated feed to their images under the monomial map. -/
theorem carries_mutationPullback (h : f.toRationalFeed.IsMutation g.toRationalFeed k μ)
    (ħ : ℝ) {A : Skein.QuantumTorus _ Feed.laurentRoot (doubleFeed f).torusForm}
    {A' : Skein.QuantumTorus _ Feed.laurentRoot (doubleFeed g).torusForm}
    (hA : (basis _ _).repr A = ((basis _ _).repr A').mapDomain fun y =>
      latticeMap f.ε k (relabelLattice (Equiv.sumCongr μ μ) y)) :
    Carries (ħ / lcmD f) (torusSystem f ħ) (torusSystem g ħ)
      (fun _ => f.toRationalFeed.mutationPullback k μ) A A' := by
  refine Carries.of_intertwiner (Q := (coordPair J).symm.toLinearMap ∘ₗ
    ((LinearMap.funLeft ℝ ℝ μ.symm).prodMap (LinearMap.funLeft ℝ ℝ μ.symm)) ∘ₗ
      doubleMap f.ε k ∘ₗ (coordPair I).toLinearMap) (fun v x => ?_) (fun m i => ?_) hA _
  · have h2 : (f.toRationalFeed.mutationPullback k μ : Schrodinger.L2 J →L[ℂ] Schrodinger.L2 I) =
        f.toRationalFeed.mutationPullback k (Equiv.refl I) ∘L relabelling μ := by
      simp [RationalFeed.mutationPullback, relabelling_refl]
    rw [h2, ContinuousLinearMap.comp_apply, torusSystem, RationalFeed.relabelling_doubleSystem μ
      h.exchange_eq h.1, f.toRationalFeed.intertwines_mutationPullback ħ k, torusSystem,
      ContinuousLinearMap.comp_apply]
    refine congrArg (fun w => f.toRationalFeed.doubleSystem ħ w _) ?_
    refine Eq.trans (congrArg (doubleMap f.ε k) ?_) (doubleMap_doubleMap f k (coordPair I v))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.prodMap_apply]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [LinearMap.funLeft_apply]
  · have h1 : latticeMap f.ε k (latticeMap f.ε k (relabelLattice (Equiv.sumCongr μ μ) m)) =
        relabelLattice (Equiv.sumCongr μ μ) m := latticeFun_latticeFun ..
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, doubleMap_intCast, h1]
    rcases i with i | i <;>
      simp [coordPair, LinearMap.funLeft_apply, relabelLattice_sumCongr_inl,
        relabelLattice_sumCongr_inr]

/-- **The intertwiner of a mutation** is a value of an analytic family of operators that for small
scales carry the Laurent polynomials to each other which are exchanged by the quantum mutation. -/
theorem exists_family_mutationIntertwiner
    (h1 : f.toRationalFeed.IsMutation g.toRationalFeed k μ) (hd : ∀ a, g.d (μ a) = f.d a)
    (hε : ∀ a b, g.ε (μ a) (μ b) = matrixMutation id f.ε k a b) {ħ : ℝ} (hħ : 0 < ħ) :
    ∃ Z : ℂ → Schrodinger.L2 J →L[ℂ] Schrodinger.L2 I, DifferentiableOn ℂ Z {s | 0 < s.re} ∧
      Z 1 = f.toRationalFeed.mutationIntertwiner ħ k μ ∧
      ∀ {A : Skein.QuantumTorus _ Feed.laurentRoot (doubleFeed f).torusForm}
        {A' : Skein.QuantumTorus _ Feed.laurentRoot (doubleFeed g).torusForm},
        relabelMutation f g k μ hd hε (toFractionField _ _ A') = toFractionField _ _ A →
          Carries (ħ / lcmD f) (torusSystem f ħ) (torusSystem g ħ) (fun s => Z s) A A' := by
  obtain ⟨Z, hZ, hZ1, h⟩ := exists_family_dilogFactor f hħ k
  refine ⟨fun s => Z s ∘L f.toRationalFeed.mutationPullback k μ,
    hZ.clm_comp (differentiableOn_const _), ?_, fun {A A'} hA => ?_⟩
  · simp only [hZ1]
    rfl
  rw [map_toFractionField_eq_sum] at hA
  refine (h (hA.symm.trans ?_)).comp (carries_mutationPullback h1 ħ (repr_sum_smul_e _ A'))
  refine Finset.sum_congr rfl fun m _ => congrArg _ ?_
  refine (relabelMutation_gen f g k μ hd hε m).trans ?_
  rw [mutationImageGen, expT_latticeMap, expX_latticeMap]

end Intertwiner

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {f : Feed I} {g : Feed J} {k : I}
  {μ : I ≃ J} {φ : QuantumMap f g}

/-- The quantum mutation of the double is a relabelling, a monomial map and the conjugation by the
quantum dilogarithms. -/
theorem pullbackD_eq (hφ : IsQuantumMutation f g k μ φ) (hd : ∀ a, g.d (μ a) = f.d a)
    (hε : ∀ a b, g.ε (μ a) (μ b) = matrixMutation id f.ε k a b)
    (z : (doubleFeed g).SkewField) : pullbackD φ z = relabelMutation f g k μ hd hε z := by
  let ν : QuantumTorusCat.of (doubleFeed g) ⟶ QuantumTorusCat.of (doubleFeed f) :=
    ⟨(relabelMutation f g k μ hd hε : (doubleFeed g).SkewField →+* (doubleFeed f).SkewField),
      star_relabelMutation f g k μ hd hε, mapsTo_relabelMutation f g k μ hd hε⟩
  have e : φ.2 = ν.op := FurtherTheorems.QuantumDouble.quantumTorus_hom_ext (fun j => by
    rcases j with j | j <;> obtain ⟨j, rfl⟩ := μ.surjective j
    · exact (hφ.2.2.2 j).2.2.trans (relabelMutation_B f g k μ hd hε j).symm
    · exact (hφ.2.2.2 j).2.1.trans (relabelMutation_X f g k μ hd hε j).symm)
    (hφ.2.2.1.trans (relabelMutation_qRoot f g k μ hd hε).symm)
  exact congrArg (fun t => Feed.TorusHom.toRingHom t.unop z) e

/-- **The intertwiner of a mutation and the quantum mutation.**  Let the quantum mutation send the
Laurent polynomial `A'` in the coordinates of the mutated double to the Laurent polynomial `A`, with
the conjugate `B`.  On the vectors with an entire orbit the intertwiner carries the operator of `A'`
to the operator of `A`, as forms. -/
theorem inner_mutationIntertwiner (hφ : IsQuantumMutation f g k μ φ) {ħ : ℝ} (hħ : 0 < ħ)
    {χ : ℚ[T;T⁻¹] →+* ℂ} (hχ : χ (LaurentPolynomial.T 1) = cexp (π * (ħ / lcmD f : ℝ) * Complex.I))
    {A B : Skein.QuantumTorus _ Feed.laurentRoot (doubleFeed f).torusForm}
    {A' : Skein.QuantumTorus _ Feed.laurentRoot (doubleFeed g).torusForm}
    (hA : pullbackD φ (toFractionField _ _ A') = toFractionField _ _ A)
    (hB : ∀ m, (basis _ _).repr B m = LaurentPolynomial.invert ((basis _ _).repr A m))
    {x : Schrodinger.L2 I} {F : (I ⊕ I → ℂ) → Schrodinger.L2 I}
    (hF : IsEntireOrbit (torusSystem f ħ) x F) {y : Schrodinger.L2 J}
    {F' : (J ⊕ J → ℂ) → Schrodinger.L2 J} (hF' : IsEntireOrbit (torusSystem g ħ) y F') :
    ⟪torusValue χ F B, f.toRationalFeed.mutationIntertwiner ħ k μ y⟫_ℂ =
      ⟪x, f.toRationalFeed.mutationIntertwiner ħ k μ (torusValue χ F' A')⟫_ℂ := by
  have hd : ∀ a, g.d (μ a) = f.d a := fun a => Nat.cast_injective (R := ℚ) (hφ.1.1 a)
  have hε : ∀ a b, g.ε (μ a) (μ b) = matrixMutation id f.ε k a b := fun a b => by
    have := hφ.1.exchange_eq a b
    rwa [RationalFeed.mutation_ε] at this
  obtain ⟨Z, hZ, hZ1, h⟩ := exists_family_mutationIntertwiner hφ.1 hd hε hħ
  rw [pullbackD_eq hφ hd hε] at hA
  let u : ℂ → ℂˣ := fun s =>
    Units.mk0 (cexp (π * (s ^ 2 * (ħ / lcmD f : ℝ)) * Complex.I)) (exp_ne_zero _)
  have hu : χ = LaurentPolynomial.eval₂ (algebraMap ℚ ℂ) (u 1) := by
    refine AddMonoidAlgebra.ringHom_ext' (Subsingleton.elim _ _) (MonoidHom.ext_mint ?_)
    refine hχ.trans (Eq.trans ?_ (LaurentPolynomial.eval₂_T _ _ 1).symm)
    simp [u]
  have key := (h hA).inner_eq hZ (fun v x y => ?_)
    (χ := fun s => LaurentPolynomial.eval₂ (algebraMap ℚ ℂ) (u s)) (fun s => ?_)
    (LaurentPolynomial.differentiable_eval₂ (by simp only [u, Units.val_mk0]; fun_prop))
    (τ := (LaurentPolynomial.invert (R := ℚ)).toRingHom)
    (fun s => LaurentPolynomial.eval₂_invert_eq_conj (by simp)
      (by simp [u, ← exp_conj, ← Complex.exp_neg])) hB hF hF' one_pos
  · simpa [hZ1, hu] using key
  · have h1 := ((f.toRationalFeed.weylSystem_doubleSystem ħ).group
      (coordPair I v)).inner_apply_apply (-1) 0 x y
    simpa [torusSystem, (f.toRationalFeed.weylSystem_doubleSystem ħ).map_zero] using h1
  · refine (LaurentPolynomial.eval₂_T _ _ 1).trans ?_
    simp [u]

end Cluster.IsQuantumDouble
