/-
The graded standard bimodules and their maps of degree zero.
-/
import Canon.Lemmas.ComplementaryLemmas.Soergel.RankOneFamily
import Canon.Lemmas.Coxeter.SymmetricGroup
import Canon.Lemmas.RepresentationTheory.Soergel.RankTwo

/-!
# The graded standard bimodules

For an element `x` of the Coxeter group let `R_x` be the functions on the graph of `x`.  Over a
domain, and for a faithful realization, the maps of degree zero `R_x → R_y` are the scalars for
`x = y`, and zero otherwise: the value at `1` of such a map is a constant `c` with
`c x(g) = c y(g)` for all functions `g`.

## Main results

* `ComplementaryLemmas.StandardFamily.isHomOrthonormal`: the maps of degree zero.
* `ComplementaryLemmas.StandardFamily.isEmpty_iso`: the bimodules `R_x` are not isomorphic to each other.
* `ComplementaryLemmas.StandardFamily.isFaithful_rankTwo`: the realization of `A₂` on `ℚ³` is faithful.
-/

open CategoryTheory Module TensorProduct
open scoped GradedBimodule

namespace ComplementaryLemmas

namespace StandardFamily

section General

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

/-- A faithful realization acts faithfully on the polynomial functions. -/
theorem polyAction_injective (hP : P.IsFaithful cs) : Function.Injective (P.polyAction cs) := by
  intro x y hxy
  refine inv_injective (hP (LinearMap.ext fun v => ?_))
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  have h := congrArg (SymmetricAlgebra.lift (LinearMap.applyₗ v : Dual k h →ₗ[k] k))
    (DFunLike.congr_fun hxy (SymmetricAlgebra.ι k (Dual k h) φ))
  simp only [CoxeterMatrix.Realization.polyAction, SymmetricAlgebra.lift_ι_apply,
    LinearMap.comp_apply] at h
  rw [map_sub]
  exact sub_eq_zero.2 h

variable {P cs}

/-- The graded standard bimodules are Hom-orthonormal. -/
theorem isHomOrthonormal [IsDomain k] (hP : Function.Injective (P.polyAction cs)) :
    Soergel.IsHomOrthonormal (fun x => P.gradedGraphBimodule cs {x}) k where
  bijective_smul_id x := (GraphBimodule.isLineGenerator_one P cs
    (Set.singleton_nonempty x)).bijective_smul_id
  subsingleton_hom x y hxy := by
    have hx := GraphBimodule.isLineGenerator_one P cs (Set.singleton_nonempty x)
    have hy := GraphBimodule.isLineGenerator_one P cs (Set.singleton_nonempty y)
    suffices h : ∀ f : P.gradedGraphBimodule cs {x} ⟶ P.gradedGraphBimodule cs {y},
        f.hom.hom (GraphBimodule.one P cs {x}) = 0 from
      ⟨fun f g => hx.hom_ext ((h f).trans (h g).symm)⟩
    intro f
    obtain ⟨c, hc⟩ := hy.exists_eq_smul (f.map_mem hx.mem)
    suffices h0 : c = 0 by
      rw [hc, h0, map_zero]
      exact zero_smul (SymmetricAlgebra k (Dual k h) ⊗[k] (SymmetricAlgebra k (Dual k h))ᵐᵒᵖ)
        (GraphBimodule.one P cs {y})
    by_contra h0
    refine hxy (hP (AlgHom.ext fun g => ?_))
    let t : SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h) :=
      P.polyAction cs x g ⊗ₜ 1 - 1 ⊗ₜ g
    let T := Algebra.TensorProduct.map (AlgHom.id k (SymmetricAlgebra k (Dual k h)))
      (AlgEquiv.toOpposite k (SymmetricAlgebra k (Dual k h))).toAlgHom
    have h1 : T t • GraphBimodule.one P cs {x} = 0 := by
      refine (GraphBimodule.map_smul_one P cs {x} t).trans (Ideal.Quotient.eq_zero_iff_mem.2 ?_)
      simp [CoxeterMatrix.Realization.graphIdeal, t]
    have h2 : T (t * algebraMap k _ c) • GraphBimodule.one P cs {y} = 0 := by
      rw [map_mul, AlgHom.commutes, mul_smul, ← hc, ← map_smul, h1, map_zero]
    have h3 : P.polyAction cs x g - P.polyAction cs y g = 0 ∨ c = 0 := by
      simpa [CoxeterMatrix.Realization.graphIdeal, t] using Ideal.Quotient.eq_zero_iff_mem.1
        ((GraphBimodule.map_smul_one P cs {y} (t * algebraMap k _ c)).symm.trans h2)
    exact sub_eq_zero.1 (h3.resolve_right h0)

/-- Different elements of the group have standard bimodules that are not isomorphic. -/
theorem isEmpty_iso [IsDomain k] (hP : Function.Injective (P.polyAction cs)) {x y : W}
    (hxy : x ≠ y) : IsEmpty (P.gradedGraphBimodule cs {x} ≅ P.gradedGraphBimodule cs {y}) := by
  refine ⟨fun e => one_ne_zero (α := k) (((isHomOrthonormal hP).bijective_smul_id x).1 ?_)⟩
  have := (isHomOrthonormal hP).subsingleton_hom x y hxy
  have h : 𝟙 (P.gradedGraphBimodule cs {x}) = 0 := by
    rw [← e.hom_inv_id, Subsingleton.elim e.hom 0, Limits.zero_comp]
  dsimp only
  rw [h, smul_zero, smul_zero]

end General

open Equiv CoxeterMatrix.Realization

/-- A permutation acts on `ℚ³` by permuting the coordinates. -/
theorem representation_rankTwo (σ : Perm (Fin 3)) (v : Fin 3 → ℚ) :
    rankTwo.representation (Perm.coxeterSystem 2) σ v = v ∘ ⇑σ⁻¹ := by
  let ψ : Representation ℚ (Perm (Fin 3)) (Fin 3 → ℚ) :=
    { toFun σ := LinearMap.funLeft ℚ ℚ ⇑σ⁻¹
      map_one' := LinearMap.ext fun _ => rfl
      map_mul' σ τ := LinearMap.ext fun v => funext fun i => by
        rw [mul_inv_rev]
        rfl }
  suffices h : rankTwo.representation (Perm.coxeterSystem 2) = ψ by rw [h]; rfl
  refine (Perm.coxeterSystem 2).ext_simple fun i => LinearMap.ext fun v => ?_
  rw [representation_simple, Perm.coxeterSystem_simple]
  change _ = v ∘ ⇑(swap i.castSucc i.succ)⁻¹
  funext j
  fin_cases i <;> fin_cases j <;> simp [rankTwo, preReflection_apply, swap_apply_def]

/-- The realization of `A₂` on `ℚ³` is faithful. -/
theorem isFaithful_rankTwo : rankTwo.IsFaithful (Perm.coxeterSystem 2) := by
  intro σ τ h
  have h1 := (representation_rankTwo σ fun i => (i : ℚ)).symm.trans
    ((DFunLike.congr_fun h _).trans (representation_rankTwo τ fun i => (i : ℚ)))
  refine inv_injective (Equiv.ext fun i => Fin.ext ?_)
  exact Nat.cast_injective (R := ℚ) (congrFun h1 i)

end StandardFamily

end ComplementaryLemmas
