/-
On-site actions of a group on the algebra of a region.
-/
import Canon.Lemmas.Checks.Quantum.Region
import Canon.Lemmas.Quantum.Lattice.TwoDim.Blocks

/-!
# The on-site action of a region

For a unitary representation `U` there is exactly one homomorphism `τ` from the group to the
automorphisms of the algebra of `Γ` that conjugates every finite volume in `Γ` by the tensor product
of the matrices `U g`.  The automorphisms `τ g ⊗ id` of the whole algebra are the on-site action.

* `Checks.Quantum.existsUnique_onSiteHom`: the homomorphism.
* `Checks.Quantum.isOnSiteAction_iff`: the on-site action extends it by the identity.
-/

open Quantum.Lattice

namespace Checks.Quantum

variable {V : Type*} [DecidableEq V] {n : ℕ} {A : Type*} [CStarAlgebra A]
  {κ : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A} {G : Type*} [Group G]

/-- An on-site action restricts to a homomorphism that conjugates by the tensor products. -/
theorem exists_onSiteHom {hκ : IsQuasiLocalAlgebra (fun _ => n) κ}
    {U : G →* Matrix.unitaryGroup (Fin n) ℂ} {Γ : Set V} {β : G → A ≃⋆ₐ[ℂ] A}
    (hβ : hκ.IsOnSiteAction U Γ β) :
    ∃ τ : G →* (hκ.regionAlgebra Γ ≃⋆ₐ[ℂ] hκ.regionAlgebra Γ),
      (∀ g (I : Finset V) (hI : (I : Set V) ⊆ Γ) (a : VolumeOp (fun _ => n) I),
        (τ g ⟨κ I a, hκ.apply_mem_regionAlgebra hI a⟩ : A) =
          κ I (productOp (fun _ => (U g : Matrix (Fin n) (Fin n) ℂ)) * a *
            star (productOp fun _ => (U g : Matrix (Fin n) (Fin n) ℂ)))) ∧
      ∀ g, (∀ a : hκ.regionAlgebra Γ, β g a = τ g a) ∧ ∀ a ∈ hκ.regionAlgebra Γᶜ, β g a = a := by
  choose f hf using fun g => IsQuasiLocalAlgebra.exists_restrictAut (hκ.regionAlgebra Γ) (β g)
    (hβ.image_regionAlgebra g Γ)
  refine ⟨MonoidHom.mk' f fun g h => StarAlgEquiv.ext fun a => Subtype.ext ?_, fun g I hI a => ?_,
    fun g => ⟨fun a => (hf g a).symm, fun a => hβ.apply_eq_self disjoint_compl_right g⟩⟩
  · show (f (g * h) a : A) = f g (f h a)
    rw [hf, hf, hf, hβ.apply_apply]
  · show (f g _ : A) = _
    rw [hf]
    refine (hβ g I a).trans ?_
    simp only [show ∀ x : I, ((x : V) ∈ Γ) = True from fun x => eq_true (hI x.2), if_true]

/-- **The on-site action on the algebra of a region.** Exactly one homomorphism from the group to
the automorphisms of the algebra of `Γ` conjugates the finite volumes in `Γ` by the tensor
products. -/
theorem existsUnique_onSiteHom (hκ : IsQuasiLocalAlgebra (fun _ => n) κ)
    (U : G →* Matrix.unitaryGroup (Fin n) ℂ) (Γ : Set V) :
    ∃! τ : G →* (hκ.regionAlgebra Γ ≃⋆ₐ[ℂ] hκ.regionAlgebra Γ),
      ∀ g (I : Finset V) (hI : (I : Set V) ⊆ Γ) (a : VolumeOp (fun _ => n) I),
        (τ g ⟨κ I a, hκ.apply_mem_regionAlgebra hI a⟩ : A) =
          κ I (productOp (fun _ => (U g : Matrix (Fin n) (Fin n) ℂ)) * a *
            star (productOp fun _ => (U g : Matrix (Fin n) (Fin n) ℂ))) := by
  obtain ⟨β, hβ, -⟩ := hκ.existsUnique_isOnSiteAction U Γ
  obtain ⟨τ, hτ, -⟩ := exists_onSiteHom hβ
  refine ⟨τ, hτ, fun τ' hτ' => MonoidHom.ext fun g => StarAlgEquiv.ext fun a => Subtype.ext ?_⟩
  have h : (hκ.regionAlgebra Γ).subtype.comp (τ' g : hκ.regionAlgebra Γ →⋆ₐ[ℂ] _) =
      (hκ.regionAlgebra Γ).subtype.comp (τ g : hκ.regionAlgebra Γ →⋆ₐ[ℂ] _) :=
    regionHom_ext hκ fun I hI a => (hτ' g I hI a).trans (hτ g I hI a).symm
  exact DFunLike.congr_fun h a

/-- **On-site actions.** Automorphisms `β g` of the whole algebra are the on-site action on the
sites of `Γ` exactly when they extend by the identity of the other sites a homomorphism `τ` from the
group to the automorphisms of the algebra of `Γ` that conjugates the finite volumes in `Γ` by the
tensor products of the matrices `U g`. -/
theorem isOnSiteAction_iff (hκ : IsQuasiLocalAlgebra (fun _ => n) κ)
    (U : G →* Matrix.unitaryGroup (Fin n) ℂ) (Γ : Set V) (β : G → A ≃⋆ₐ[ℂ] A) :
    hκ.IsOnSiteAction U Γ β ↔ ∃ τ : G →* (hκ.regionAlgebra Γ ≃⋆ₐ[ℂ] hκ.regionAlgebra Γ),
      (∀ g (I : Finset V) (hI : (I : Set V) ⊆ Γ) (a : VolumeOp (fun _ => n) I),
        (τ g ⟨κ I a, hκ.apply_mem_regionAlgebra hI a⟩ : A) =
          κ I (productOp (fun _ => (U g : Matrix (Fin n) (Fin n) ℂ)) * a *
            star (productOp fun _ => (U g : Matrix (Fin n) (Fin n) ℂ)))) ∧
      ∀ g, (∀ a : hκ.regionAlgebra Γ, β g a = τ g a) ∧
        ∀ a ∈ hκ.regionAlgebra Γᶜ, β g a = a := by
  refine ⟨exists_onSiteHom, fun ⟨τ, hτ, hβ⟩ => ?_⟩
  obtain ⟨β', hβ', -⟩ := hκ.existsUnique_isOnSiteAction U Γ
  obtain ⟨τ', hτ', hβ''⟩ := exists_onSiteHom hβ'
  obtain rfl := (existsUnique_onSiteHom hκ U Γ).unique hτ hτ'
  rwa [show β = β' from funext fun g =>
    (existsUnique_tensorIdentity hκ Γ (τ g)).unique (hβ g) (hβ'' g)]

end Checks.Quantum
