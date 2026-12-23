import Canon.Lemmas.SharedLemmasB.HamiltonianReduction.Classical

/-!
# An algebra of invariants along a map that is no moment map

The functions on a finite group act on the matrices indexed by the group through diagonal matrices.
This is a map of algebras in the representations of the group, but no quantum moment map unless the
group is trivial, as diagonal matrices do not commute with all others.  Invariants along it may form
an algebra all the same; such an algebra is no Hamiltonian reduction.

## Main statements

* `Checks.NoncentralMoment.not_isQuantumMomentMap_diagonalHom`.
* `Checks.NoncentralMoment.exists_isInvariantAlgebra_not_isHamiltonianReduction`.
-/

open CategoryTheory Limits MonoidalCategory MonObj CoendAlgebraLemmas
  SharedLemmasB.HamiltonianReduction
open scoped TensorProduct

noncomputable section

namespace Checks.NoncentralMoment

variable (k : Type) [Field k] (G : Type) [Group G] [Fintype G] [DecidableEq G]

variable {G} in
/-- The substitution `x ↦ g⁻¹ x g`. -/
abbrev turn (g : G) : G ≃ G := (Equiv.mulLeft g⁻¹).trans (Equiv.mulRight g)

/-- The matrices indexed by a finite group, with conjugation of the indices, as an algebra in the
representations of the group. -/
def matrixRep : Mon (Action (ModuleCat.{0} k) G) where
  X :=
    { V := ModuleCat.of k (Matrix G G k)
      ρ :=
        { toFun := fun g => ModuleCat.ofHom
            { toFun := fun a => a.submatrix (turn g) (turn g)
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          map_one' := ModuleCat.hom_ext (LinearMap.ext fun a => Matrix.ext fun x y => by
            change a (1⁻¹ * x * 1) (1⁻¹ * y * 1) = a x y
            simp)
          map_mul' := fun g h => ModuleCat.hom_ext (LinearMap.ext fun a =>
            Matrix.ext fun x y => by
              change a ((g * h)⁻¹ * x * (g * h)) ((g * h)⁻¹ * y * (g * h)) =
                a (h⁻¹ * (g⁻¹ * x * g) * h) (h⁻¹ * (g⁻¹ * y * g) * h)
              simp [_root_.mul_assoc]) } }
  mon :=
    { one := ⟨ModuleCat.ofHom (Algebra.linearMap k (Matrix G G k)), fun g => ModuleCat.hom_ext
        (LinearMap.ext_ring (by
          change algebraMap k (Matrix G G k) 1 = (algebraMap k (Matrix G G k) 1).submatrix _ _
          rw [map_one, Matrix.submatrix_one_equiv (turn g)]))⟩
      mul := ⟨ModuleCat.ofHom (LinearMap.mul' k (Matrix G G k)), fun g => ModuleCat.hom_ext
        (TensorProduct.ext' fun a b => Matrix.submatrix_mul_equiv (M := a) (N := b)
          (turn g) (turn g) (turn g))⟩
      one_mul := Action.Hom.ext (ModuleCat.hom_ext (TensorProduct.ext'
        fun (a : k) (b : Matrix G G k) => (Algebra.smul_def a b).symm))
      mul_one := Action.Hom.ext (ModuleCat.hom_ext (TensorProduct.ext'
        fun (b : Matrix G G k) (a : k) => by
          change b * algebraMap k (Matrix G G k) a = a • b
          rw [Algebra.smul_def, Algebra.commutes]))
      mul_assoc := Action.Hom.ext (ModuleCat.hom_ext
        (TensorProduct.ext_threefold fun a b c => _root_.mul_assoc (a : Matrix G G k) b c)) }

/-- Functions act through diagonal matrices. -/
def diagonalHom : (groupCoend k G).toMon ⟶ matrixRep k G :=
  let f : functionRep k G ⟶ (matrixRep k G).X :=
    ⟨ModuleCat.ofHom (Matrix.diagonalLinearMap G k k), fun g => ModuleCat.hom_ext
      (LinearMap.ext fun a => (Matrix.submatrix_diagonal_equiv a (turn g)).symm)⟩
  Mon.Hom.mk' (M := (groupCoend k G).toMon) f
    (Action.Hom.ext (ModuleCat.hom_ext (LinearMap.ext_ring (by
      change Matrix.diagonal ((1 : k) • (1 : G → k)) = algebraMap k (Matrix G G k) 1
      rw [one_smul, map_one, ← Matrix.diagonal_one]
      rfl))))
    (Action.Hom.ext (ModuleCat.hom_ext (TensorProduct.ext'
      fun a b : G → k => (Matrix.diagonal_mul_diagonal a b).symm)))

/-- This map is no quantum moment map, as diagonal matrices are not central. -/
theorem not_isQuantumMomentMap_diagonalHom [Nontrivial G] :
    ¬ (groupCoend k G).IsQuantumMomentMap (diagonalHom k G).hom := fun h => by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne G
  let R := (fdInclusion k G).obj (regularRep k G)
  have h1 : ∀ (a : Matrix G G k) (ζ : (Rᘁ : Action (ModuleCat.{0} k) G).V) (v : R.V),
      a * Matrix.diagonal ((coefficient R).hom.hom (ζ ⊗ₜ[k] v)) =
        Matrix.diagonal ((coefficient R).hom.hom (ζ ⊗ₜ[k] v)) * a := fun a ζ v =>
    congrArg (fun t => t.hom.hom ((show (matrixRep k G).X.V from a) ⊗ₜ[k] (ζ ⊗ₜ[k] v))) (h.2.2 R)
  have h2 := h1 (Matrix.single y x 1) (pairing k G (Pi.single x 1)) (unitVector k)
  rw [coefficient_pairing] at h2
  have h3 := congrFun (congrFun h2 y) x
  simp [Matrix.mul_diagonal, hxy.symm] at h3

/-- The invariants along that map and a moment map of the zero algebra form an algebra, but it is no
Hamiltonian reduction. -/
theorem exists_isInvariantAlgebra_not_isHamiltonianReduction [Nontrivial G] :
    ∃ (C : Mon (Action (ModuleCat.{0} k) G)) (ψ : (groupCoend k G).toMon ⟶ C),
      (groupCoend k G).IsQuantumMomentMap ψ.hom ∧
        Bimod.IsInvariantAlgebra k PUnit.{1} (diagonalHom k G) ψ ∧
          ¬ Bimod.IsHamiltonianReduction k PUnit.{1} (diagonalHom k G) ψ := by
  let _ : MulSemiringAction G PUnit.{1} :=
    { PUnit.distribMulAction, PUnit.mulDistribMulAction with }
  let m : (G → k) →ₐ[k] PUnit.{1} :=
    { toFun := fun _ => 0
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let ψ := momentHom m fun _ _ => rfl
  refine ⟨_, ψ, isQuantumMomentMap ψ, ?_, fun h => not_isQuantumMomentMap_diagonalHom k G h.1⟩
  have h0 : 𝟙 (Bimod.relTensor (diagonalHom k G) ψ).X = 0 := coequalizer.hom_ext
    (Action.Hom.ext (ModuleCat.hom_ext (TensorProduct.ext' fun a b => by
      rw [show a ⊗ₜ[k] b = 0 from TensorProduct.tmul_zero _ a, map_zero, map_zero])))
  have h1 (f g : 𝟙_ (Action (ModuleCat.{0} k) G) ⟶ (Bimod.relTensor (diagonalHom k G) ψ).X) :
      f = g := by
    rw [← Category.comp_id f, ← Category.comp_id g, h0, comp_zero, comp_zero]
  exact ⟨⟨⟨⟨fun _ => 0, fun _ _ => (add_zero 0).symm⟩, fun _ _ => (smul_zero _).symm⟩, fun _ => 0,
    fun _ => rfl, fun _ => h1 _ _⟩, fun a b h => ⟨fun _ => h1 _ _, fun _ =>
      ⟨𝟙 _, h1 _ _, h1 _ _⟩⟩⟩

end Checks.NoncentralMoment
