/-
The skein algebra of a collar acts onto the endomorphisms of the state space, over any field.
-/
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SurjectiveQuotient
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Skeins of a collar act onto all endomorphisms, over any field

A representation with a cyclic vector and an element acting into its line contains all maps of
rank one into each vector whose functional lies in the span of the translates of one functional;
when these translates separate vectors they span the dual, so the representation is onto.  No
algebraic closure is used.  Applied to the meridians and longitudes of the holes this gives the
surjectivity of the action of a collar on the state space of the standard handlebodies.

## Main results

* `Export.surjective_of_cyclic_rankOne`: the criterion.
* `Export.surjective_of_meridians_vacuum`: its use for a polynomial in the meridians.
* `Export.exists_surjective_algHom_collar`: the skeins of a collar act onto the endomorphisms.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Export

open Module (End)

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]
  {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- If `v₀` is cyclic, `ρ π` maps into the line of `v₀`, and every non-zero vector is moved by
some `ρ a` out of the kernel of `ρ π`, then `ρ` is surjective, over any field. -/
theorem surjective_of_cyclic_rankOne {ρ : A →ₐ[k] End k V} {v₀ : V} {π : A}
    (hcyc : ∀ v, ∃ a, ρ a v₀ = v) (hπ : ∀ v, ρ π v ∈ k ∙ v₀)
    (hsep : ∀ v ≠ 0, ∃ a, ρ π (ρ a v) ≠ 0) : Function.Surjective ρ := by
  rcases eq_or_ne v₀ 0 with rfl | hv₀
  · have : Subsingleton V := subsingleton_of_forall_eq 0 fun v => by
      obtain ⟨a, rfl⟩ := hcyc v
      exact map_zero _
    exact fun f => ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one k hv₀
  set φ : Module.Dual k V := l.comp (ρ π)
  have hφ : ∀ v, φ v • v₀ = ρ π v := fun v => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hπ v)
    simp [φ, ← hc, hl]
  -- the functionals whose products with all vectors are operators
  let T : Submodule k (Module.Dual k V) :=
    ⨅ w : V, (LinearMap.range ρ.toLinearMap).comap ((LinearMap.smulRightₗ : Module.Dual k V →ₗ[k] V →ₗ[k] End k V).flip w)
  have hmem : ∀ a, φ.comp (ρ a) ∈ T := fun a => by
    refine Submodule.mem_iInf _ |>.2 fun w => ?_
    obtain ⟨b, rfl⟩ := hcyc w
    refine ⟨b * π * a, LinearMap.ext fun v => ?_⟩
    simp [← hφ]
  have hT : T = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := T),
      show T.dualCoannihilator = ⊥ from (Submodule.eq_bot_iff _).2 fun v hv => ?_,
      Submodule.dualAnnihilator_bot]
    by_contra h
    obtain ⟨a, ha⟩ := hsep v h
    refine ha ?_
    rw [← hφ, show φ (ρ a v) = 0 from (Submodule.mem_dualCoannihilator _).1 hv _ (hmem a), zero_smul]
  intro f
  have hb := Module.Free.chooseBasis k V
  have hf : f ∈ LinearMap.range ρ.toLinearMap := by
    rw [show f = ∑ i, (hb.coord i).smulRight (f (hb i)) from hb.ext fun j => by
      simp [Finsupp.single_apply]]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.mem_iInf _ |>.1 (show hb.coord i ∈ T by rw [hT]; exact Submodule.mem_top) (f (hb i))
  exact hf


open Canon Canon.BHMVPlanar

variable {genera : List ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  [CompactSpace F] {o : ManifoldOrientation I F} {𝕜 : Type*} [Field 𝕜] {A : 𝕜ˣ}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}

/-- If a polynomial in the meridians projects onto the vacuum line and has a nonzero value on the
core and a meridian, the operators of skeins of a collar are all endomorphisms, over any field. -/
theorem surjective_of_meridians_vacuum [Module.Finite 𝕜 (bhmvStateSpace 𝕜 A genera)]
    {hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation o)
      (standardHandlebodyOrientation genera) c}
    {Φ : Canon.SkeinAlgebra o 𝕜 A →ₐ[𝕜] Module.End 𝕜 (bhmvStateSpace 𝕜 A genera)}
    (hΦ : ∀ L, IsTQFTOperator hc L (Φ (Canon.SkeinAlgebra.mk o 𝕜 A L))) {P : Polynomial 𝕜} {t : 𝕜}
    (ht : t ≠ 0) (hP : Canon.SkeinModule.threadEach SolidTorus.orientation A
      (SolidTorus.coreMeridian 1 one_pos) (fun _ => P) =
        t • Canon.SkeinModule.mk _ 𝕜 A (Canon.FramedLink.emptyLink _ _))
    {l : List ((k : Fin genera.length) × Fin genera[k])} (hl : l.Nodup)
    (hvac : ∀ T : (q : (k : Fin genera.length) × Fin genera[k]) →
        Module.End 𝕜 (bhmvStateSpace 𝕜 A genera),
      (∀ q, (meridianKind q.1 q.2).Adds (T q)) → ∀ v,
        (l.map fun q => Polynomial.aeval (T q) P).prod v ∈
          𝕜 ∙ bhmvStateSpace.vector 𝕜 A (Canon.FramedLink.emptyLink (𝓡 3) _)) :
    Function.Surjective Φ := by
  obtain ⟨x, z, hx, hz⟩ := exists_adds_meridians_longitudes hΦ
  refine surjective_of_cyclic_rankOne
    (v₀ := bhmvStateSpace.vector 𝕜 A (Canon.FramedLink.emptyLink (𝓡 3) _))
    (π := (l.map fun q => Polynomial.aeval (x q) P).prod) (exists_apply_vector_empty_eq hΦ)
    (fun v => by rw [map_prod_map_aeval]; exact hvac _ hx v) fun v hv => ?_
  by_contra! h
  refine hv (eq_zero_of_forall_emptyPairing_eq_zero (spanSpace 𝕜 A) hΦ fun b => ?_)
  have h' := h ((l.reverse.map fun q => Polynomial.aeval (z q) P).prod * b)
  rw [map_mul, map_prod_map_aeval, map_prod_map_aeval, Module.End.mul_apply] at h'
  have e := emptyPairing_prod_meridians_longitudes hx hz hP hl (Φ b v)
  rw [h', map_zero] at e
  exact (smul_eq_zero.1 e.symm).resolve_left (pow_ne_zero _ ht)

/-- At a primitive `2p`-th root of unity of any field the skein algebra of a collared surface
maps onto the endomorphisms of a finite-dimensional state space. -/
theorem exists_surjective_algHom_collar {p : ℕ} (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : 𝕜) (2 * p)) [Module.Finite 𝕜 (bhmvStateSpace 𝕜 A genera)]
    (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation o)
      (standardHandlebodyOrientation genera) c) :
    ∃ Φ : Canon.SkeinAlgebra o 𝕜 A →ₐ[𝕜] Module.End 𝕜 (bhmvStateSpace 𝕜 A genera),
      Function.Surjective Φ ∧ ∀ L, IsTQFTOperator hc L (Φ (Canon.SkeinAlgebra.mk o 𝕜 A L)) := by
  obtain ⟨Φ, hΦ⟩ := exists_algHom_isTQFTOperator (R := 𝕜) (A := A) hc
  set M := (p - 1) / 2 with hMdef
  have h2 : orderOf (A ^ 2) = p := by
    rw [orderOf_pow' A two_ne_zero, ← (IsPrimitiveRoot.coe_units_iff.1 hA).eq_orderOf,
      Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ two_pos]
  have hM : 1 ≤ M := by omega
  have hq : orderOf (A ^ 2) = 2 * M + 1 ∨ orderOf (A ^ 2) = 2 * M + 2 := by
    rw [h2]; omega
  obtain ⟨t, ht, hP⟩ := SolidTorus.exists_threadEach_coreMeridian_vacuum hM hq
  obtain ⟨-, z, -, hz⟩ := exists_adds_meridians_longitudes hΦ
  refine ⟨Φ, surjective_of_meridians_vacuum hΦ ht hP
    (Finset.nodup_toList Finset.univ) fun T hT v =>
    prod_meridians_mem_vacuum_line hM hq (fun ho q => ⟨Φ (z q), hz q, ?_⟩)
      (Finset.nodup_toList Finset.univ) (fun q => Finset.mem_toList.2 (Finset.mem_univ q)) hT v, hΦ⟩
  rw [← ho, h2]
  exact aeval_longitude_eq_one ⟨M, by omega⟩ hp hA (hz q)

end Export
