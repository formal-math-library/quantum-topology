/-
The field theory of a modular category with a unitary model, restricted from its graph theory.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.LevelModel
import Canon.Bridge.Proofs.ReshetikhinTuraev.Phase
import Canon.Bridge.Proofs.ReshetikhinTuraev.TimesCircle.Sum
import Canon.Homfly.SUNTQFT.Proofs.RestrictedTheory
import Canon.Lemmas.Bordism.BentCylinderTrace
import Canon.Lemmas.ReshetikhinTuraev.Diffeomorphic
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.VerlindeGenus
import Canon.ReshetikhinTuraev.StateSpace

/-!
# The field theory restricted from the graph theory

The graph theory of a modular category over `ℂ`, restricted to surfaces without points and
bordisms without ribbons, is a field theory whose numbers are the invariants of Reshetikhin and
Turaev.  With a unitary model its phase has absolute value one, so the numbers of a surface times
the circle give the dimensions of its spaces.

## Main results

* `SkeinStructure.SUNTQFT.norm_phase_eq_one`
* `SkeinStructure.SUNTQFT.exists_restrictedTheory_of_unitaryModel`
-/

open CategoryTheory MonoidalCategory BordismB DGGPR TensorCat
open ReshetikhinTuraev (IsGraphTQFT IsInvariant stateSpace)
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u

namespace SkeinStructure.SUNTQFT

variable {Q : Type u} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [BraidedCategory Q] [RightRigidCategory Q] {θ : 𝟭 Q ≅ 𝟭 Q}
  {U : Type 1} [Category.{0} U] [Abelian U] [Linear ℂ U] [MonoidalCategory U]
  [MonoidalPreadditive U] [MonoidalLinear ℂ U] [RigidCategory U] [BraidedCategory U]
  [Canon.RibbonCategory U] [Canon.IsModularCategory ℂ U]

omit [Abelian U] in
open ReshetikhinTuraev.IsInvariant in
/-- The invariant of a closed bordism that is a surface times the circle. -/
private theorem eq_sum_of_prod_circle [Fintype (TensorCat.SimpleClass Q)] {D z : ℂ}
    {X : ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.ExtendedSurface.empty}
    (hz : IsInvariant ℂ θ D X.toBordismB.carrier X.toBordismB.orientation z) {g : ℕ} {T : Type}
    [TopologicalSpace T] (hT : Surface.IsOfType T g 0 0)
    (h : Nonempty (X.toBordismB.carrier ≃ₜ T × Circle)) :
    z = ∑ s : TensorCat.SimpleClass Q,
      (D / ribbonScalarDim ℂ θ s.out) ^ (2 * (g : ℤ) - 2) := by
  have : IsEmpty BordismB.ExtendedSurface.empty.surface.carrier := inferInstanceAs (IsEmpty Empty)
  obtain ⟨N, f, hf⟩ := DGGPR.Spanning.exists_closedModel X.toBordismB
  obtain ⟨e⟩ := h
  exact eq_sum_of_homeomorph_prod_circle (M := N)
    (hz.map_diffeomorph f hf finrank_euclideanSpace_fin) hT ⟨f.symm.toHomeomorph.trans e⟩

/-- The phase `D / Δ` of a modular category with a unitary model has absolute value one. -/
theorem norm_phase_eq_one [Finite (TensorCat.SimpleClass Q)] (hmod : IsModular ℂ θ)
    (hU : Canon.IsUnitary U) (hpU : Canon.HasPositiveDimensions U)
    (F : U ⥤ Q) [F.Braided] [F.IsEquivalence] [F.Additive] [F.Linear ℂ]
    (hpos : ∀ X : Q, Simple X → ∃ r : ℝ, 0 < r ∧ ribbonScalarDim ℂ θ X = r)
    {D : ℂ} (hD : D ^ 2 = premodularDim ℂ θ) :
    ‖D / gaussSum ℂ θ (-1)‖ = 1 := by
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := U)
  obtain ⟨hdim, -⟩ := ReshetikhinTuraev.isInvariant_iff_of_equivalence hmod hpos hpU F
  have htw : PreservesTwist F (otherTwist U) θ := fun Y =>
    ReshetikhinTuraev.map_twist_of_isModular hmod hpos hpU F Y
  have hg := otherGaussSumInv_eq ℂ (isRibbon_otherTwist U)
    ((isPremodular_iff_of_preservesTwist ℂ F htw).2 hmod.1)
  rw [toOtherRibbonCategory_otherTwist] at hg
  rw [gaussSum_map ℂ F htw, ← hg,
    ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_injective (by
    rw [← Complex.mul_conj, hpU.mul_conj_phase hU (hD.trans hdim.symm), Complex.ofReal_one])

/-- **The field theory restricted from the graph theory.**  The graph theory of a modular
category with a unitary model exists, and its restriction to surfaces without points and bordisms
without ribbons is a field theory with finite-dimensional spaces, those of Reshetikhin and Turaev
for connected surfaces, whose numbers are the invariants times powers of the anomaly. -/
theorem exists_restrictedTheory_of_unitaryModel [Finite (TensorCat.SimpleClass Q)]
    [Limits.HasFiniteBiproducts Q] (hmod : IsModular ℂ θ)
    (hU : Canon.IsUnitary U) (hpU : Canon.HasPositiveDimensions U)
    (F : U ⥤ Q) [F.Braided] [F.IsEquivalence] [F.Additive] [F.Linear ℂ]
    (hpos : ∀ X : Q, Simple X → ∃ r : ℝ, 0 < r ∧ ribbonScalarDim ℂ θ X = r)
    {D : ℂ} (hD : D ^ 2 = premodularDim ℂ θ) :
    ∃ (obj : DecoratedSurface Q → ModuleCat.{0} ℂ)
      (map : ∀ {S T : DecoratedSurface Q}, DecoratedCobordism S T → (obj S ⟶ obj T))
      (μ : ∀ S T : DecoratedSurface Q, obj S ⊗ obj T ≅ obj (S.sum T))
      (u : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty),
      IsGraphTQFT ℂ θ D obj map μ u ∧
      let V : BordismB.ExtendedSurface → ModuleCat.{0} ℂ := fun S =>
        obj ⟨S, ∅, Set.finite_empty, Set.injOn_empty _⟩
      ∃ Z : ExtendedTQFTB fun S => V S,
        Z.unit.symm 1 = u.hom.hom (1 : ℂ) ∧
        (∀ (S S' : BordismB.ExtendedSurface) (X : ExtendedBordismB S S'),
          ∃ M : DecoratedCobordism (C := Q) ⟨S, ∅, Set.finite_empty, Set.injOn_empty _⟩
              ⟨S', ∅, Set.finite_empty, Set.injOn_empty _⟩,
            M.toBordismB = X.toBordismB ∧ M.weight = X.weight ∧ M.graph.nhd = ∅ ∧
            Z.map X = (map M).hom) ∧
        (∀ (S S' : BordismB.ExtendedSurface)
          (M : DecoratedCobordism (C := Q)
            (DecoratedSurface.sum ⟨S, ∅, Set.finite_empty, Set.injOn_empty _⟩
              ⟨S', ∅, Set.finite_empty, Set.injOn_empty _⟩)
            ⟨S.sum S', ∅, Set.finite_empty, Set.injOn_empty _⟩),
          M.IsMappingCylinder (Diffeomorph.refl _ (S.sum S').surface.carrier _) →
          ∀ (v : V S) (w : V S'),
            Z.tensor S S' (v ⊗ₜ[ℂ] w) = (map M).hom ((μ _ _).hom.hom (v ⊗ₜ[ℂ] w))) ∧
        (∀ S : BordismB.ExtendedSurface, Module.Finite ℂ (V S)) ∧
        (∀ (g : ℕ) (S : BordismB.ExtendedSurface), Surface.IsOfType S.surface.carrier g 0 0 →
          Nonempty (V S ≃ₗ[ℂ] stateSpace ℂ Q g)) ∧
        ∀ X : ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.ExtendedSurface.empty,
          ∃ z : ℂ,
          IsInvariant ℂ θ D X.toBordismB.carrier X.toBordismB.orientation z ∧
          Z.unit (Z.map X (Z.unit.symm 1)) = (D / gaussSum ℂ θ (-1)) ^ X.weight * z := by
  have : IsFusion ℂ Q := hmod.1.1
  obtain ⟨obj, map, μ, u, hT, Z, hunit, hmap, htensor, hfin, hnum⟩ :=
    exists_restrictedTheory hmod hD
  refine ⟨obj, map, μ, u, hT, Z, hunit, hmap, htensor, fun S => hfin _, fun g S hg => ?_, hnum⟩
  let _ : Fintype (TensorCat.SimpleClass Q) := Fintype.ofFinite _
  have := IsLocallyFinite.finite_hom (k := ℂ) (C := Q)
  have : Module.Finite ℂ (stateSpace ℂ Q g) :=
    inferInstanceAs (Module.Finite ℂ
      (𝟙_ Q ⟶ BraidRep.tensorPow (ReshetikhinTuraev.handleObject Q) g))
  obtain ⟨B, hB, hv⟩ := Z.exists_closed_prod_circle_eq_finrank S
  obtain ⟨z, hz, he⟩ := hnum B
  have h := congrArg (‖·‖) (hv.symm.trans (he.trans (congrArg (_ * ·)
    ((eq_sum_of_prod_circle hz hg hB).trans
      (hmod.natCast_finrank_unit_hom_tensorPow ℂ hD g).symm))))
  simp only [norm_mul, norm_zpow, norm_phase_eq_one hmod hU hpU F hpos hD, one_zpow, one_mul,
    Complex.norm_natCast, Nat.cast_inj] at h
  have := hfin ⟨S, ∅, Set.finite_empty, Set.injOn_empty _⟩
  exact ⟨LinearEquiv.ofFinrankEq _ _ h⟩

end SkeinStructure.SUNTQFT

end
