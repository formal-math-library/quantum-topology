/-
The theory on extended surfaces of a modular category with a unitary model.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleWeight.ConnectedPositivity
import Canon.Bridge.Proofs.ReshetikhinTuraev.ClassValue
import Canon.Bridge.Proofs.ReshetikhinTuraev.JoinValue
import Canon.Bridge.Proofs.ReshetikhinTuraev.LevelModel
import Canon.Bridge.Proofs.ReshetikhinTuraev.PositivityDescent
import Canon.Bridge.Proofs.ReshetikhinTuraev.TimesCircle.Level
import Canon.Bridge.Proofs.TQFT.Reconstruction.Classification
import Canon.Bridge.Proofs.TQFT.Reconstruction.Generator
import Canon.Bridge.Proofs.TQFT.Reconstruction.SurfaceTheory
import Canon.Lemmas.Bordism.BentCylinderTrace
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.VerlindeGenus
import Canon.ReshetikhinTuraev.StateSpace
import Canon.TensorCat.GaussSum

/-!
# The theory of a modular category with a unitary model

A modular category that is braided linear equivalent to a unitary modular category, both with
positive dimensions, has a theory on extended surfaces with its state spaces.  The number of a
closed bordism of weight `n` is the invariant times `(D / Δ) ^ n`, for the positive root `D` of
the dimension and the Gauss sum `Δ` of the inverse twists.

The theory is reconstructed from the phased values of the model on closed classes, which are
reflection positive; its spaces are identified by their dimensions, the values on products with
the circle.

## Main results

* `ReshetikhinTuraev.IsInvariant.eq_sum_of_closedBordism_prod_circle`: products with the circle.
* `ReshetikhinTuraev.gaussSum_neg_one_eq_of_equivalence`: the Gauss sum in a model.
* `ReshetikhinTuraev.exists_extendedTQFT_of_unitaryModel`: the theory.
-/

noncomputable section

open CategoryTheory MonoidalCategory BordismB
open scoped Manifold ContDiff ComplexConjugate

universe v u

namespace ReshetikhinTuraev

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [BraidedCategory Q] [RightRigidCategory Q] {θ : 𝟭 Q ≅ 𝟭 Q}

/-- The invariant of a closed bordism that is a surface of genus `g` times the circle. -/
theorem IsInvariant.eq_sum_of_closedBordism_prod_circle [Fintype (TensorCat.SimpleClass Q)]
    {D z : ℂ} {X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty}
    (hz : IsInvariant ℂ θ D X.toBordismB.carrier X.toBordismB.orientation z) {g : ℕ} {T : Type}
    [TopologicalSpace T] (hT : Surface.IsOfType T g 0 0)
    (h : Nonempty (X.toBordismB.carrier ≃ₜ T × Circle)) :
    z = ∑ s : TensorCat.SimpleClass Q,
      (D / TensorCat.ribbonScalarDim ℂ θ s.out) ^ (2 * (g : ℤ) - 2) := by
  have : IsEmpty ExtendedSurface.empty.surface.toOther.carrier := inferInstanceAs (IsEmpty Empty)
  obtain ⟨M, κ, hκ⟩ := X.toBordismB.toOther.exists_closedOrientedManifold_diffeomorph
  have hψ : (Manifold.Orientation.ofOther M.orientation).Preserves X.toBordismB.orientation
      (κ.trans X.toBordismB.toOtherDiffeomorph.symm) := fun x =>
    (Manifold.ModelChange.preserves_equiv_symm _ _ X.toBordismB.orientation (κ x)).comp
      (((Manifold.Orientation.ofOther M.orientation).preserves_toOther_iff
        (OverCollarModel.orientation X.toBordismB.carrier X.toBordismB.orientation) κ).1 hκ x)
      (X.toBordismB.toOtherDiffeomorph.symm.mdifferentiable (by simp) _)
      (κ.mdifferentiable (by simp) _)
  obtain ⟨f⟩ := h
  exact IsInvariant.eq_sum_of_homeomorph_prod_circle (M := ClosedOrientedManifold.ofOther M)
    (hz.map_diffeomorph _ hψ.diffeomorph_symm finrank_euclideanSpace_fin) hT
    ⟨(κ.trans X.toBordismB.toOtherDiffeomorph.symm).toHomeomorph.trans f⟩

variable {U : Type 1} [Category.{0} U] [Abelian U] [Linear ℂ U] [MonoidalCategory U]
  [MonoidalPreadditive U] [MonoidalLinear ℂ U] [RigidCategory U] [BraidedCategory U]
  [Canon.RibbonCategory U] [Canon.IsModularCategory ℂ U]

/-- The Gauss sum of the inverse twists of a category is that of a model of it. -/
theorem gaussSum_neg_one_eq_of_equivalence (hmod : TensorCat.IsModular ℂ θ)
    (hpos : ∀ X : Q, Simple X → ∃ r : ℝ, 0 < r ∧ TensorCat.ribbonScalarDim ℂ θ X = r)
    (hpU : Canon.HasPositiveDimensions U) (F : U ⥤ Q) [F.Braided] [F.IsEquivalence] [F.Additive]
    [F.Linear ℂ] [Finite (Canon.SimpleClass U)] :
    TensorCat.gaussSum ℂ θ (-1) = Canon.gaussSumInv ℂ U := by
  have htw : TensorCat.PreservesTwist F (TensorCat.otherTwist U) θ := fun Y =>
    map_twist_of_isModular hmod hpos hpU F Y
  have hprem := (TensorCat.isPremodular_iff_of_preservesTwist ℂ F htw).2 hmod.1
  have h := TensorCat.otherGaussSumInv_eq ℂ (TensorCat.isRibbon_otherTwist U) hprem
  rw [TensorCat.toOtherRibbonCategory_otherTwist] at h
  rw [TensorCat.gaussSum_map ℂ F htw, h]

/-- **The theory of a modular category with a unitary model.**  The spaces are the state spaces
and the number of a closed bordism of weight `n` is the invariant times `(D / Δ) ^ n`. -/
theorem exists_extendedTQFT_of_unitaryModel [Limits.HasFiniteBiproducts Q]
    [Finite (TensorCat.SimpleClass Q)] (hmod : TensorCat.IsModular ℂ θ)
    (hU : Canon.IsUnitary U) (hpU : Canon.HasPositiveDimensions U)
    (F : U ⥤ Q) [F.Braided] [F.IsEquivalence] [F.Additive] [F.Linear ℂ]
    (hpos : ∀ X : Q, Simple X → ∃ r : ℝ, 0 < r ∧ TensorCat.ribbonScalarDim ℂ θ X = r)
    {D : ℝ} (hD0 : 0 < D) (hD : (D : ℂ) ^ 2 = TensorCat.premodularDim ℂ θ) :
    ∃ (V : ExtendedSurface → ModuleCat.{0} ℂ) (Z : ExtendedTQFTB fun S => V S),
      (∀ S : ExtendedSurface, Module.Finite ℂ (V S)) ∧
      (∀ (g : ℕ) (S : ExtendedSurface), Surface.IsOfType S.surface.carrier g 0 0 →
        Nonempty (V S ≃ₗ[ℂ] ReshetikhinTuraev.stateSpace ℂ Q g)) ∧
      ∀ X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty, ∃ z : ℂ,
        IsInvariant ℂ θ (D : ℂ) X.toBordismB.carrier X.toBordismB.orientation z ∧
          Z.unit (Z.map X (Z.unit.symm 1)) =
            ((D : ℂ) / TensorCat.gaussSum ℂ θ (-1)) ^ X.weight * z := by
  classical
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := U)
  let _ : Fintype (TensorCat.SimpleClass Q) := Fintype.ofFinite _
  have := hmod.1.1
  obtain ⟨hdim, hval⟩ := isInvariant_iff_of_equivalence hmod hpos hpU F
  have hgauss := gaussSum_neg_one_eq_of_equivalence hmod hpos hpU F
  obtain ⟨c, τ, hc, hcc, hτ, hphase, hid, hcomp, hdag, hinv⟩ :=
    exists_closedClassValue_of_unitaryModel hmod hU hpU hdim hval hD
  have hpositive : ∀ A, Canon.ExtendedSurface.reversal.IsPositive τ A :=
    Canon.ExtendedSurface.isPositive_of_join hcomp hdag
      (fun A _ => Canon.ExtendedSurface.isPositive_of_connectedSpace hU hpU hD0
        (hD.trans hdim.symm) hc hcc hτ hcomp hdag A)
      fun S S' _ _ => by
        obtain ⟨A, J, -, hcard, hJ⟩ := Canon.BoundaryJoin.exists_join (hD.trans hdim.symm) hτ S S'
        exact ⟨A, J, hcard, D, hD0, hJ⟩
  obtain ⟨X, cup, hX⟩ := Canon.ExtendedSurface.exists_generators
  choose hconn htype heuler hbraid hzig W hW0 hWclass hWprod using hX
  let n : ℕ → ℕ := fun g => Module.finrank ℂ (stateSpace ℂ Q g)
  have hn : ∀ g, (n g : ℂ) = ∑ a : TensorCat.SimpleClass Q,
      ((D : ℂ) / TensorCat.ribbonScalarDim ℂ θ a.out) ^ (2 * (g : ℤ) - 2) := fun g =>
    hmod.natCast_finrank_unit_hom_tensorPow ℂ hD g
  obtain ⟨V, Z, hfin, hZ⟩ := Canon.ExtendedSurface.exists_extendedTQFT X cup
    (fun g => ⟨hbraid g, hzig g⟩)
    (fun A => by
      obtain ⟨L, e, -⟩ := Canon.ExtendedSurface.exists_unitary_iso_nest X
        (fun g => ⟨hconn g, heuler g⟩) A
      exact ⟨L, ⟨e⟩⟩)
    τ hid hcomp hdag n (fun g => by
      rw [← hWclass g, hn g]
      exact (hinv (W g) (hW0 g)).eq_sum_of_closedBordism_prod_circle (htype g) (hWprod g))
    hpositive
  have hnum : ∀ B : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty,
      Z.unit (Z.map B (Z.unit.symm 1)) = c ^ B.weight *
        τ (⟨B.toBordismB, 0⟩ :
          ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty).closedClass := fun B => by
    rw [hZ, ExtendedBordismB.closedClass_eq, ExtendedBordismB.closedClass_eq]
    exact hphase B.toBordismB.toOther B.weight
  have hnorm : ‖c‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg c) zero_le_one, one_pow, ← Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_injective (by rw [← Complex.mul_conj, hcc, Complex.ofReal_one])
  have := TensorCat.IsLocallyFinite.finite_hom (k := ℂ) (C := Q)
  refine ⟨V, Z, hfin, fun g S hS => ?_, fun B => ⟨_, hinv ⟨B.toBordismB, 0⟩ rfl, ?_⟩⟩
  · have : Module.Finite ℂ (stateSpace ℂ Q g) :=
      inferInstanceAs (Module.Finite ℂ (𝟙_ Q ⟶ BraidRep.tensorPow (handleObject Q) g))
    obtain ⟨B, hB, hv⟩ := Z.exists_closed_prod_circle_eq_finrank S
    have h := congrArg (‖·‖) ((hv.symm.trans (hnum B)).trans (congrArg (c ^ B.weight * ·)
      (((hinv ⟨B.toBordismB, 0⟩ rfl).eq_sum_of_closedBordism_prod_circle hS hB).trans
        (hn g).symm)))
    simp only [norm_mul, norm_zpow, hnorm, one_zpow, one_mul, Complex.norm_natCast,
      Nat.cast_inj] at h
    exact ⟨LinearEquiv.ofFinrankEq _ _ h⟩
  · rw [hnum, hc, hgauss]

end ReshetikhinTuraev

end
