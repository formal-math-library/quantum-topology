import Canon.Lemmas.ClassicalLanglands.BunG.Family

/-!
# The associated bundle of a torsor over a larger base

An equivariant map of torsor algebras over a map of the bases exhibits the sections of an associated
bundle of the target as extended from those of the source.
-/

noncomputable section

open TensorProduct

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
  {n : ℕ} {c : Fin n → Fin n → H}

/-- The sections of an associated bundle of the target of a map of torsors are the extension of
scalars of those of the source. -/
theorem Hom.bijective_liftBaseChange_rows [Algebra B B'] [Algebra B P'] [IsScalarTower B B' P']
    {φ : B →ₐ[k] B'} (f : Hom φ P P') (hφ : ∀ b, φ b = algebraMap B B' b)
    (hc : FDComod.IsComatrix (k := k) c) (g : P.rows c →ₗ[B] P'.rows c)
    (hg : ∀ v, g v = f.mapRows v) : Function.Bijective (g.liftBaseChange B') := by
  let : Algebra P P' := f.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower B P P' := IsScalarTower.of_algebraMap_eq fun b ↦ by
    rw [IsScalarTower.algebraMap_apply B B' P', ← hφ]
    exact (f.map_algebraMap b).symm
  let e : P' ⊗[B] P.rows c ≃ₗ[P'] Fin n → P' :=
    (AlgebraTensorModule.cancelBaseChange B P P' P' (P.rows c)).symm ≪≫ₗ
      AlgebraTensorModule.congr (LinearEquiv.refl P' P')
        (LinearEquiv.ofBijective _ (P.isTorsor.bijective_rowsMap hc)) ≪≫ₗ
      TensorProduct.piScalarRight P P' P' (Fin n)
  have he : ∀ (a : P') v, e (a ⊗ₜ v) = a • (f.mapRows v : Fin n → P') := fun a v ↦
    funext fun j ↦ by
      simp [e, RingHom.algebraMap_toAlgebra, Algebra.smul_def, mul_comm a]
      exact congrArg (fun x ↦ f.toAlgHom (x j) * a)
        ((P.isTorsor.rowsMap_tmul 1 v).trans (one_smul P _))
  let γ := (P'.isTorsor.rowsMap c).comp
    (AlgebraTensorModule.lTensor P' P' (g.liftBaseChange B'))
  have hγ : ∀ z, γ z = e (AlgebraTensorModule.cancelBaseChange B B' P' P' (P.rows c) z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul a w =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [tmul_add, map_add, map_add, map_add, hx, hy]
      | tmul b v =>
        rw [AlgebraTensorModule.cancelBaseChange_tmul, he]
        show P'.isTorsor.rowsMap c (a ⊗ₜ[B'] (g.liftBaseChange B' (b ⊗ₜ[B] v))) = _
        refine (P'.isTorsor.rowsMap_tmul a _).trans (funext fun j ↦ ?_)
        rw [LinearMap.liftBaseChange_tmul, hg]
        simp [Algebra.smul_def, mul_comm, mul_left_comm]
  have hbij : Function.Bijective γ := by
    rw [show ⇑γ = _ ∘ _ from funext hγ]
    exact e.bijective.comp (LinearEquiv.bijective _)
  have := P'.isTorsor.faithfullyFlat
  exact (Module.FaithfullyFlat.lTensor_bijective_iff_bijective (R := B') (M := P')
    (g.liftBaseChange B')).1
      ((Function.Bijective.of_comp_iff' (P'.isTorsor.bijective_rowsMap hc) _).1 hbij)

end HopfAlgebra.AffineTorsor
