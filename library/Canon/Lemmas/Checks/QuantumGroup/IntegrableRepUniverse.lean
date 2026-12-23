/-
Representations of a quantum group in other universes and the completion of the quantum group.
-/
import Canon.QuantumGroup.IntegrableRep
import Mathlib.Algebra.Algebra.Equiv

/-!
# The completion of a quantum group and the universes

The completion `𝒰` of a quantum group is made of the natural endomorphisms on the representations
of `O_int` whose spaces lie in the universe of the ground field.  Every finite-dimensional
representation of type 1, in any universe, is isomorphic to one of these
(`Checks.IntegrableRepUniverse.exists_isRepHom`), and every element of `𝒰` acts on it in exactly one
way that agrees with all homomorphisms to objects
(`Checks.IntegrableRepUniverse.existsUnique_action`).
-/

universe u

namespace Checks.IntegrableRepUniverse

open QuantumGroup OIntRep

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type u} [Field k] {q : kˣ}
  [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]
  {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k V}

/-- A finite-dimensional representation of type 1 on a space in any universe is isomorphic to an
object of `O_int`. -/
theorem exists_isRepHom
    (hV : ⨆ x : I → ℤ, weightSpace q (RootDatum.rootLattice C) (RepModule ρ) (C.weight x) = ⊤) :
    ∃ (M : OIntRep C q) (e : V ≃ₗ[k] M.V), Hopf.IsRepHom ρ M.ρ e.toLinearMap := by
  let e : V ≃ₗ[k] (Fin (Module.finrank k V) → k) := (Module.finBasis k V).equivFun
  let σ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k (Fin (Module.finrank k V) → k) :=
    ((e.conjAlgEquiv k).toAlgHom).comp ρ
  have hσ : Hopf.IsRepHom ρ σ e.toLinearMap := fun a => LinearMap.ext fun v =>
    congrArg (fun w => e (ρ a w)) (e.symm_apply_apply v).symm
  refine ⟨OIntRep.mk _ σ (eq_top_iff.2 fun w _ => ?_) inferInstance, e, hσ⟩
  let f : RepModule ρ ≃ₗ[k] RepModule σ := (RepModule.of ρ).symm ≪≫ₗ e ≪≫ₗ RepModule.of σ
  have h : f.symm w ∈ ⨆ x : I → ℤ, weightSpace q (RootDatum.rootLattice C) (RepModule ρ)
    (C.weight x) := hV ▸ Submodule.mem_top
  have h' := Submodule.mem_map_of_mem (f := f.toLinearMap) h
  rw [Submodule.map_iSup] at h'
  refine SetLike.le_def.1 (iSup_mono fun x => ?_) ((f.apply_symm_apply w) ▸ h')
  rintro _ ⟨v, hv, rfl⟩ μ
  exact (LinearMap.congr_fun (hσ (Uq.K k q (RootDatum.rootLattice C) μ)) v).symm.trans
    ((congrArg f (hv μ)).trans (map_smul f _ _))

/-- An element of the completion acts on such a representation in exactly one way that agrees with
the homomorphisms to the objects of `O_int`. -/
theorem existsUnique_action
    (hV : ⨆ x : I → ℤ, weightSpace q (RootDatum.rootLattice C) (RepModule ρ) (C.weight x) = ⊤)
    (X : completion C q) :
    ∃! A : Module.End k V, ∀ (M : OIntRep C q) (f : V →ₗ[k] M.V), Hopf.IsRepHom ρ M.ρ f →
      f ∘ₗ A = X.1 M ∘ₗ f := by
  obtain ⟨N, e, he⟩ := exists_isRepHom hV
  refine ⟨e.symm.toLinearMap ∘ₗ X.1 N ∘ₗ e.toLinearMap, fun M f hf => ?_, fun A hA => ?_⟩
  · have hfe : Hopf.IsRepHom N.ρ M.ρ (f ∘ₗ e.symm.toLinearMap) := fun a => by
      refine LinearMap.ext fun w => ?_
      obtain ⟨v, rfl⟩ := e.surjective w
      have h1 : N.ρ a (e v) = e (ρ a v) := (LinearMap.congr_fun (he a) v).symm
      have h2 : f (ρ a v) = M.ρ a (f v) := LinearMap.congr_fun (hf a) v
      simp [h1, h2]
    refine LinearMap.ext fun v => ?_
    simpa using LinearMap.congr_fun (X.2 N M _ hfe) (e v)
  · refine LinearMap.ext fun v => e.injective ?_
    simpa using LinearMap.congr_fun (hA N e.toLinearMap he) v

end Checks.IntegrableRepUniverse
