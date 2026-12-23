import Canon.Lemmas.ClassicalLanglands.GroupDifferentials.Frame
import Canon.Lemmas.ClassicalLanglands.VectorField.Frame

/-!
# Combinations of tangent vectors

Tangent vectors at the identity of a group scheme locally of finite type over a field are the
derivations at the identity, so combinations with constant coefficients of their invariant
derivations are again invariant derivations of tangent vectors.

## Main results

* `AlgebraicGeometry.exists_invariantDerivation_eq_sum`
-/

noncomputable section

open CategoryTheory Opposite CartesianMonoidalCategory MonObj TrivSqZeroExt TensorProduct

universe u

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

open ClassicalLanglands DerivedGeometry in
attribute [local instance] sectionsAlgebra in
/-- A combination with constant coefficients of invariant derivations is invariant. -/
theorem exists_invariantDerivation_eq_sum [LocallyOfFiniteType G.hom] {n : ℕ}
    (w : Fin n → TangentVector k G) (c : Fin n → k) :
    ∃ v : TangentVector k G, ∀ {B : Type u} [CommRing B] [Algebra k B]
      (j : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B)) ⟶ G) [IsOpenImmersion j.left]
      (b : B), invariantDerivation j v b = ∑ i, c i • invariantDerivation j (w i) b := by
  obtain ⟨U₀, hU₀, ε, m, -, hε⟩ := exists_cotangentChart (G := G)
  let := ε.toRingHom.toAlgebra
  have : IsScalarTower k Γ(G.left, U₀) k := IsScalarTower.of_algebraMap_eq' ε.comp_algebraMap.symm
  let j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(G.left, U₀))) ⟶ G :=
    affineChart hU₀
  have : IsOpenImmersion j₀.left := isOpenImmersion_affineChart hU₀
  have h₀ : chartPoint k Γ(G.left, U₀) j₀ = 1 := hε
  let δ : Fin n → Derivation k Γ(G.left, U₀) k := fun i =>
    (sqZeroLiftEquiv (A := k) j₀).symm ⟨(w i).1, (w i).2.trans h₀.symm⟩
  have hδ : ∀ i, tangentOfDerivation j₀ h₀ (δ i) = w i := fun i => Subtype.ext <| by
    change ((sqZeroLiftEquiv (A := k) j₀) (δ i)).1 = _
    rw [Equiv.apply_symm_apply]
  refine ⟨tangentOfDerivation j₀ h₀ (∑ i, c i • δ i), fun {B} _ _ j _ b => ?_⟩
  let : Algebra Γ(G.left, U₀) B := ((algebraMap k B).comp ε.toRingHom).toAlgebra
  have : IsScalarTower Γ(G.left, U₀) k B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k Γ(G.left, U₀) B := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap k B r = algebraMap k B (ε (algebraMap k _ r))
    rw [ε.commutes]
    rfl
  let E := groupDerivationEquiv B B j j₀
  let D : Derivation k B (Fin n → B) :=
    ∑ i, (LinearMap.single B (fun _ => B) i).compDer (invariantDerivation j (w i))
  let f : (Fin n → B) →ₗ[B] B :=
    Fintype.linearCombination B fun i => algebraMap k B (c i)
  have hproj : ∀ i, (LinearMap.proj i : (Fin n → B) →ₗ[B] B).compDer D =
      invariantDerivation j (w i) := fun i => Derivation.ext fun x => by
    change D x i = _
    simp [D, derivation_sum_apply, Finset.sum_apply, Pi.single_apply]
  have hED : ∀ x i, groupDerivationEquiv B (Fin n → B) j j₀ D x i = algebraMap k B (δ i x) :=
    fun x i => by
    have h := groupDerivationEquiv_map j j₀ (LinearMap.proj i : (Fin n → B) →ₗ[B] B) D
    rw [show (((LinearMap.proj i : (Fin n → B) →ₗ[B] B).restrictScalars B).compDer D) =
      invariantDerivation j (w i) from hproj i, ← hδ i,
      groupDerivationEquiv_invariantDerivation] at h
    exact (DFunLike.congr_fun h x).symm
  have key : invariantDerivation j (tangentOfDerivation j₀ h₀ (∑ i, c i • δ i)) = f.compDer D :=
    E.injective <| Derivation.ext fun x => by
      rw [groupDerivationEquiv_invariantDerivation, show E (f.compDer D) =
        (f.restrictScalars Γ(G.left, U₀)).compDer (groupDerivationEquiv B (Fin n → B) j j₀ D)
        from groupDerivationEquiv_map j j₀ f D]
      change algebraMap k B ((∑ i, c i • δ i) x) = f (groupDerivationEquiv B (Fin n → B) j j₀ D x)
      simp [f, Fintype.linearCombination_apply, hED, derivation_sum_apply, mul_comm]
  rw [key]
  change f (D b) = _
  simp only [f, Fintype.linearCombination_apply, ← hproj]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  exact (Algebra.smul_def (c i) (D b i)).symm

end AlgebraicGeometry
