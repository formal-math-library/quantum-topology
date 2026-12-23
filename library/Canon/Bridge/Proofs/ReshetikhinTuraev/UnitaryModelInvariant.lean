/-
The invariants of closed oriented three-manifolds of a modular category with a unitary model.
-/
import Canon.Bordism.Basic
import Canon.Bridge.Proofs.ReshetikhinTuraev.Components
import Canon.Bridge.Proofs.ReshetikhinTuraev.UnitaryValue
import Canon.Bridge.Proofs.StateSum.ManifoldInvariantEuclidean
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Bridge.Proofs.TensorCat.SphericalFusion
import Canon.Lemmas.ReshetikhinTuraev.SphereValue
import Canon.Manifold.OrientedDiffeomorphic

/-!
# The invariants of a modular category with a unitary model

Let `Q` be a modular category with the twist of its spherical structure, in which all simple
objects have positive dimensions, and which is braided linear equivalent to a unitary modular
category with positive dimensions.  With the positive square root of its dimension, every closed
oriented 3-manifold has exactly one invariant, oriented diffeomorphic manifolds have the same, the
3-sphere has the inverse of the root, and the state sum invariant of a manifold is the square of
the absolute value of its invariant.

## Main results

* `ReshetikhinTuraev.exists_invariant_and_stateSum_of_unitaryModel`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open scoped Manifold ContDiff

universe v₁ v₂ u₁ u₂

namespace ReshetikhinTuraev

variable {U : Type u₁} [Category.{v₁} U] [Abelian U] [Linear ℂ U] [MonoidalCategory U]
  [MonoidalPreadditive U] [MonoidalLinear ℂ U] [RigidCategory U] [BraidedCategory U]
  [Canon.RibbonCategory U] [Canon.IsModularCategory ℂ U]

/-- The invariant and state sum clauses for a category with a unitary model, whose linear structure
is that of an abelian category. -/
theorem exists_invariant_and_stateSum_of_unitaryModel_abelian {Q : Type u₂} [Category.{v₂} Q]
    [Abelian Q] [Linear ℂ Q] [MonoidalCategory Q] [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]
    [BraidedCategory Q] [RigidCategory Q] [PivotalCategoryB Q] [CategoryTheory.IsSpherical Q]
    {θ : 𝟭 Q ≅ 𝟭 Q} (hθ : θ = TensorCat.pivotalTwist Q pivotalIso pivotalIso_naturality)
    (hmod : TensorCat.IsModular ℂ θ)
    (hpos : ∀ X : Q, Simple X → ∃ r : ℝ, 0 < r ∧ TensorCat.ribbonScalarDim ℂ θ X = r)
    (hpU : Canon.HasPositiveDimensions U) (hU : Canon.IsUnitary U)
    (F : U ⥤ Q) [F.Braided] [F.IsEquivalence] [F.Additive] [F.Linear ℂ] :
    ∃ w : ℝ, 0 < w ∧ (w : ℂ) = TensorCat.premodularDim ℂ θ ∧
      (∀ z : ℂ, IsInvariant ℂ θ ((√w : ℝ) : ℂ) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (Manifold.sphereOrientation 3) z ↔ z = (((√w)⁻¹ : ℝ) : ℂ)) ∧
      ∀ M : BordismB.ClosedOrientedManifold 3,
        ∃ τ : ℂ,
          (∀ z : ℂ, IsInvariant ℂ θ ((√w : ℝ) : ℂ) M.carrier M.orientation z ↔ z = τ) ∧
          (∀ M' : BordismB.ClosedOrientedManifold 3,
            M.orientation.Diffeomorphic M'.orientation →
              ∀ z : ℂ, IsInvariant ℂ θ ((√w : ℝ) : ℂ) M'.carrier M'.orientation z ↔ z = τ) ∧
          ∀ z : ℂ, StateSum.IsManifoldInvariant ℂ Q M.carrier M.orientation z ↔
            z = ((‖τ‖ ^ 2 : ℝ) : ℂ) := by
  classical
  subst hθ
  have hrib := hmod.1.2
  have hF : TensorCat.IsFusion ℂ Q := hmod.1.1
  let R := TensorCat.toOtherRibbonCategory _ hrib
  have : Canon.IsModularCategory ℂ Q := hmod.toOtherModular ℂ
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := Q)
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := U)
  have : Fintype (Canon.SimpleClass Q) := Fintype.ofFinite _
  have : Fintype (Canon.SimpleClass U) := Fintype.ofFinite _
  have htw : TensorCat.otherTwist Q =
      TensorCat.pivotalTwist Q pivotalIso pivotalIso_naturality := Iso.ext (NatTrans.ext rfl)
  have hp : ∀ X : Q, Canon.PivotalCategory.pivotalIso X = pivotalIso X := fun X => by
    rw [TensorCat.pivotalCategory_toOtherRibbonCategory hrib]
    rfl
  have hsimple : ∀ X : Q, Simple X → IsSimpleObject ℂ X := fun X hX =>
    (isSimpleObject_iff_simple_of_isSemisimple ℂ X).2 hX
  have hpQ : Canon.HasPositiveDimensions Q := fun X hX => by
    obtain ⟨r, hr, hd⟩ := hpos X hX
    refine ⟨r, hr, ?_⟩
    rw [TensorCat.catDim_toOtherRibbonCategory _ hrib X, ← hd]
    exact (TensorCat.endScalar_smul_id_eq hF.unit_end (TensorCat.ribbonDim _ X)).symm
  choose r hr0 hr using fun s : Canon.SimpleClass Q => hpos s.rep inferInstance
  set w : ℝ := ∑ s : Canon.SimpleClass Q, r s ^ 2 with hw
  have hw0 : 0 < w :=
    Finset.sum_pos (fun s _ => pow_pos (hr0 s) 2)
      ⟨Canon.unitClass ℂ Q, Finset.mem_univ _⟩
  have hdimO : Canon.sphericalDim ℂ Q = (w : ℂ) := by
    rw [Canon.sphericalDim, hw, Complex.ofReal_sum]
    refine Finset.sum_congr (Finset.ext fun _ => by simp) fun s _ => ?_
    rw [TensorCat.qdim_eq_ribbonScalarDim ℂ hrib, hr s, Complex.ofReal_pow]
  have hpre : TensorCat.premodularDim ℂ
      (TensorCat.pivotalTwist Q pivotalIso pivotalIso_naturality) = (w : ℂ) := by
    rw [← hdimO, TensorCat.otherSphericalDim_eq ℂ hrib hmod.1]
  have hD : (((√w : ℝ) : ℂ)) ^ 2 = Canon.sphericalDim ℂ Q := by
    rw [hdimO, ← Complex.ofReal_pow, Real.sq_sqrt hw0.le]
  have := CategoryTheory.IsAdditiveSpherical.of_isFusion ℂ (C := Q)
  have hfs := TensorCat.isFiniteSemisimpleSpherical_of_isFusion ℂ hsimple
  have := Canon.isFiniteSemisimpleSpherical_of_isFusionCategory ℂ (C := Q)
  have hcat : IsAdditiveSpherical.categoryDim ℂ Q ≠ 0 := by
    have hS := CategoryTheory.IsSplittingFamily.of_otherComplete
      (Canon.isCompleteSimpleFamily_rep ℂ (C := Q))
    have h : IsAdditiveSpherical.categoryDim ℂ Q = (w : ℂ) := by
      rw [CategoryTheory.IsAdditiveSpherical.categoryDim_eq_finsum hS.isSimpleObject hS.2.1
        fun X hX => hS.exists_iso hX, finsum_eq_sum_of_fintype, ← hdimO, Canon.sphericalDim]
      refine Finset.sum_congr (Finset.ext fun _ => by simp) fun s _ => ?_
      rw [← StateSum.sphericalTrace_id, ← StateSum.qdim_eq_sphericalTrace hp]
    rw [h]
    exact_mod_cast hw0.ne'
  have hinv : ∀ (M : BordismB.ClosedOrientedManifold 3) (z : ℂ),
      IsInvariant ℂ (TensorCat.pivotalTwist Q pivotalIso pivotalIso_naturality)
          ((√w : ℝ) : ℂ) M.carrier M.orientation z ↔
        Canon.IsMultiplicativeReshetikhinTuraevValue ℂ Q ((√w : ℝ) : ℂ) M.toOther z :=
    fun M z => by
      rw [← htw]
      exact isInvariant_iff_multiplicativeValue hD (htw.symm ▸ hmod) hsimple M z
  have hmain := fun N : Canon.ClosedOrientedManifold 3 =>
    Canon.exists_norm_sq_eq_stateSum_of_unitaryModel F hpU hU hpQ hD N
  refine ⟨w, hw0, hpre.symm, fun z => ?_, fun M => ?_⟩
  · let S : BordismB.ClosedOrientedManifold 3 :=
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
        orientation := Manifold.sphereOrientation 3 }
    obtain ⟨x, -, hu, -⟩ := hmain S.toOther
    have huniq : ∀ z : ℂ, IsInvariant ℂ (TensorCat.pivotalTwist Q pivotalIso
        pivotalIso_naturality) ((√w : ℝ) : ℂ) S.carrier S.orientation z ↔ z = x := fun z =>
      (hinv S z).trans (hu S.toOther (.refl _) z)
    have h := (huniq _).1 (isInvariant_sphere_inv ℂ _ ((√w : ℝ) : ℂ) hmod hsimple
      (by rw [hpre, ← hdimO, hD]))
    rw [huniq z, ← h, Complex.ofReal_inv]
  · obtain ⟨x, hx, hu, hs⟩ := hmain M.toOther
    refine ⟨x, fun z => (hinv M z).trans (hu M.toOther (.refl _) z), fun M' ⟨f, hf⟩ z => ?_,
      fun z => ?_⟩
    · refine (hinv M' z).trans (hu M'.toOther ⟨f.toHomeomorph, ?_⟩ z)
      exact Canon.isTopologicallyOrientationPreserving_of_mdifferentiable
        (f.mdifferentiable (by simp)) ((M.orientation.preserves_toOther_iff _ _).2 hf)
    · refine StateSum.isManifoldInvariant_iff_eq_of_forall_other_stateSum_euclidean hp
        (Canon.isCompleteSimpleFamily_rep ℂ (C := Q)) hfs hcat M.orientation (fun n T e hT => ?_) z
      obtain ⟨hJ, h⟩ := hs n T e hT
      exact h

/-- The invariant and state sum clauses for a modular category with the twist of its spherical
structure, positive dimensions and a unitary model. -/
theorem exists_invariant_and_stateSum_of_unitaryModel {Q : Type u₂} [Category.{v₂} Q]
    [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q] [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]
    [BraidedCategory Q] [RigidCategory Q] [PivotalCategoryB Q] [CategoryTheory.IsSpherical Q]
    {θ : 𝟭 Q ≅ 𝟭 Q} (hθ : θ = TensorCat.pivotalTwist Q pivotalIso pivotalIso_naturality)
    (hmod : TensorCat.IsModular ℂ θ)
    (hpos : ∀ X : Q, Simple X → ∃ r : ℝ, 0 < r ∧ TensorCat.ribbonScalarDim ℂ θ X = r)
    (hpU : Canon.HasPositiveDimensions U) (hU : Canon.IsUnitary U)
    (F : U ⥤ Q) [F.Braided] [F.IsEquivalence] [F.Additive] [F.Linear ℂ] :
    ∃ w : ℝ, 0 < w ∧ (w : ℂ) = TensorCat.premodularDim ℂ θ ∧
      (∀ z : ℂ, IsInvariant ℂ θ ((√w : ℝ) : ℂ) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (Manifold.sphereOrientation 3) z ↔ z = (((√w)⁻¹ : ℝ) : ℂ)) ∧
      ∀ M : BordismB.ClosedOrientedManifold 3,
        ∃ τ : ℂ,
          (∀ z : ℂ, IsInvariant ℂ θ ((√w : ℝ) : ℂ) M.carrier M.orientation z ↔ z = τ) ∧
          (∀ M' : BordismB.ClosedOrientedManifold 3,
            M.orientation.Diffeomorphic M'.orientation →
              ∀ z : ℂ, IsInvariant ℂ θ ((√w : ℝ) : ℂ) M'.carrier M'.orientation z ↔ z = τ) ∧
          ∀ z : ℂ, StateSum.IsManifoldInvariant ℂ Q M.carrier M.orientation z ↔
            z = ((‖τ‖ ^ 2 : ℝ) : ℂ) := by
  have hF : TensorCat.IsFusion ℂ Q := hmod.1.1
  obtain ⟨a, rfl⟩ := TensorCat.IsLocallyFinite.abelian (k := ℂ) (C := Q)
  exact exists_invariant_and_stateSum_of_unitaryModel_abelian hθ hmod hpos hpU hU F

end ReshetikhinTuraev

end
