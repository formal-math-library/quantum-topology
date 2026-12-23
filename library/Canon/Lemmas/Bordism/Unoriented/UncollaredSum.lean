/-
Disjoint unions of unoriented bordisms without collars, and the symmetric monoidal structure.
-/
import Canon.Bordism.Unoriented.Monoidal
import Canon.Lemmas.Bordism.Unoriented.Uncollared

/-!
# Disjoint unions of bordisms without collars

The category of bordisms of Calaque and Scheimbauer (Definition 8.18) is symmetric monoidal by
disjoint union of objects and morphisms.  A morphism is given by a bordism without collars.  The
tensor product of two morphisms is given by the disjoint unions of their bordisms, and the symmetry
by the cylinders which exchange the two summands.

## Main results

* `Unoriented.UncollaredBordism.toHom_tensor_toHom_eq_iff`: the tensor product of morphisms.
* `Unoriented.UncollaredBordism.toHom_eq_isoOfDiffeo_iff`: the isomorphism attached to a
  diffeomorphism.
* `Unoriented.UncollaredBordism.toHom_eq_braiding_iff`: the symmetry.
-/

open scoped Manifold ContDiff
open CategoryTheory Manifold Set

namespace Unoriented.UncollaredBordism

open _root_.Unoriented.BordismB (ClosedManifold)

variable {m : ℕ} {M N M' N' : ClosedManifold m}

/-- **The tensor product of morphisms is the disjoint union of bordisms**: the morphism of the
bordism `X` is the product of those of `V` and `V'` exactly when a diffeomorphism of `V ⊔ V'` with
`X` respects the identifications of the boundaries. -/
theorem toHom_tensor_toHom_eq_iff {V : UncollaredBordism M N} {V' : UncollaredBordism M' N'}
    {X : UncollaredBordism (M.sum M') (N.sum N')} :
    ClosedManifold.monoidalCategory.tensorHom V.toHom V'.toHom = X.toHom ↔
      ∃ ψ : (V.carrier ⊕ V'.carrier) ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X.carrier,
        (∀ x, ψ (.inl (V.boundaryDiffeo (.inl x))) = X.boundaryDiffeo (.inl (.inl x))) ∧
        (∀ x, ψ (.inr (V'.boundaryDiffeo (.inl x))) = X.boundaryDiffeo (.inl (.inr x))) ∧
        (∀ y, ψ (.inl (V.boundaryDiffeo (.inr y))) = X.boundaryDiffeo (.inr (.inl y))) ∧
          ∀ y, ψ (.inr (V'.boundaryDiffeo (.inr y))) = X.boundaryDiffeo (.inr (.inr y)) := by
  obtain ⟨W, φ, hφ⟩ := V.exists_isUnderlying
  obtain ⟨W', φ', hφ'⟩ := V'.exists_isUnderlying
  rw [toHom_eq_mk_iff.2 (⟨φ, hφ⟩ : V.IsUnderlying W),
    toHom_eq_mk_iff.2 (⟨φ', hφ'⟩ : V'.IsUnderlying W')]
  refine (eq_comm.trans (toHom_eq_mk_iff (W := W.sum W'))).trans ⟨fun ⟨ψ, hψ⟩ =>
    ⟨(Diffeomorph.sumCongr φ φ').symm.trans ψ, fun x => ?_, fun x => ?_, fun y => ?_, fun y => ?_⟩,
    fun ⟨ψ, h₁, h₂, h₃, h₄⟩ => ⟨(Diffeomorph.sumCongr φ φ').trans ψ, ?_⟩⟩
  · exact (congrArg (fun v => ψ (.inl v)) (φ.symm_apply_eq.2 (hφ (.inl x)).symm)).trans
      (hψ (.inl (.inl x)))
  · exact (congrArg (fun v => ψ (.inr v)) (φ'.symm_apply_eq.2 (hφ' (.inl x)).symm)).trans
      (hψ (.inl (.inr x)))
  · exact (congrArg (fun v => ψ (.inl v)) (φ.symm_apply_eq.2 (hφ (.inr y)).symm)).trans
      (hψ (.inr (.inl y)))
  · exact (congrArg (fun v => ψ (.inr v)) (φ'.symm_apply_eq.2 (hφ' (.inr y)).symm)).trans
      (hψ (.inr (.inr y)))
  · rintro ((x | x) | (y | y))
    · exact (congrArg (fun v => ψ (.inl v)) (hφ (.inl x))).trans (h₁ x)
    · exact (congrArg (fun v => ψ (.inr v)) (hφ' (.inl x))).trans (h₂ x)
    · exact (congrArg (fun v => ψ (.inl v)) (hφ (.inr y))).trans (h₃ y)
    · exact (congrArg (fun v => ψ (.inr v)) (hφ' (.inr y))).trans (h₄ y)

/-- The isomorphism attached to a diffeomorphism `f` is given by the cylinder whose outgoing end is
identified by `f`. -/
theorem toHom_eq_isoOfDiffeo_iff {V : UncollaredBordism M N}
    {f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier} : V.toHom = (ClosedManifold.isoOfDiffeo f).hom ↔
      ∃ ψ : (M.carrier × Icc (0 : ℝ) 1) ≃ₘ^∞⟮(𝓡 m).prod (𝓡∂ 1), 𝓡∂ (m + 1)⟯ V.carrier,
        (∀ x, ψ (x, 0) = V.boundaryDiffeo (.inl x)) ∧
          ∀ x, ψ (x, 1) = V.boundaryDiffeo (.inr (f x)) := by
  set D := BordismB.cylinderDiffeomorph M
  have h₀ : ∀ x, D ((BordismB.ofDiffeo f).inCollar (halfLineMk 0, x)) = (0, x) :=
    BordismB.cylinderDiffeomorph_inCollar_zero
  have h₁ : ∀ x, D ((BordismB.ofDiffeo f).outCollar (halfLineMk 0, f x)) = (1, x) := fun x =>
    (BordismB.cylinderDiffeomorph_outCollar_zero _).trans
      (congrArg (Prod.mk 1) (f.symm_apply_apply x))
  refine (toHom_eq_mk_iff (W := BordismB.ofDiffeo f)).trans ⟨fun ⟨φ, hφ⟩ =>
    ⟨((Diffeomorph.prodComm (𝓡 m) (𝓡∂ 1) M.carrier (Icc (0 : ℝ) 1) ∞).trans D.symm).trans φ,
      fun x => ?_, fun x => ?_⟩, fun ⟨φ, hφ₀, hφ₁⟩ =>
    ⟨(D.trans (Diffeomorph.prodComm (𝓡∂ 1) (𝓡 m) (Icc (0 : ℝ) 1) M.carrier ∞)).trans φ, ?_⟩⟩
  · exact (congrArg φ (D.symm_apply_eq.2 (h₀ x).symm)).trans (hφ (.inl x))
  · exact (congrArg φ (D.symm_apply_eq.2 (h₁ x).symm)).trans (hφ (.inr (f x)))
  · rintro (x | y)
    · exact (congrArg (fun q => φ (Prod.swap q)) (h₀ x)).trans (hφ₀ x)
    · obtain ⟨x, rfl⟩ := f.surjective y
      exact (congrArg (fun q => φ (Prod.swap q)) (h₁ x)).trans (hφ₁ x)

/-- **The symmetry exchanges the summands**: it is given by the cylinder `(M ⊔ N) × [0, 1]`, whose
outgoing end is identified with `N ⊔ M` by the exchange. -/
theorem toHom_eq_braiding_iff {V : UncollaredBordism (M.sum N) (N.sum M)} :
    V.toHom = (ClosedManifold.symmetricCategory.braiding M N).hom ↔
      ∃ ψ : ((M.carrier ⊕ N.carrier) × Icc (0 : ℝ) 1) ≃ₘ^∞⟮(𝓡 m).prod (𝓡∂ 1), 𝓡∂ (m + 1)⟯
          V.carrier,
        (∀ x, ψ (x, 0) = V.boundaryDiffeo (.inl x)) ∧
          ∀ x, ψ (x, 1) = V.boundaryDiffeo (.inr x.swap) :=
  toHom_eq_isoOfDiffeo_iff (f := ClosedManifold.sumComm M N)

end Unoriented.UncollaredBordism
