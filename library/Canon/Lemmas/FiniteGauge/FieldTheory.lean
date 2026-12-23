/-
Dijkgraaf–Witten theory as a symmetric monoidal functor on the bordism category.
-/
import Canon.Bordism.TQFT
import Canon.Bordism.Tensor
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.FiniteGauge.AmplitudeGluing
import Canon.Lemmas.FiniteGauge.AmplitudeSum
import Canon.Lemmas.FiniteGauge.StateSpaceCoherence
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Dijkgraaf–Witten theory as a functor

The state spaces and the amplitudes of the gauge theory with a finite gauge group twisted by a
group `3`-cocycle form a functor from the category of closed oriented surfaces and classes of
oriented bordisms to the complex vector spaces: equivalent bordisms have the same amplitude, the
amplitude of a cylinder is the identity and the amplitude of a gluing is the composite.  With
the tensor comparison of the state spaces of a disjoint union the functor is symmetric
monoidal.

## Main definitions

* `FiniteGauge.dwFunctor α hα`: the functor.
* `FiniteGauge.dwCore α hα`: its monoidal structure.
* `FiniteGauge.dwTQFT α hα`: the topological quantum field theory.
-/

open AlgebraicTopology BordismB CategoryTheory MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace FiniteGauge

variable {G : Type} [Group G] [Finite G] (α : G → G → G → Circle)
  (hα : groupCohomology.IsMulCocycle₃B α)

/-- The functor of Dijkgraaf–Witten theory: a closed oriented surface goes to its state space
and the class of a bordism to its amplitude. -/
def dwFunctor : ClosedOrientedManifold 2 ⥤ ModuleCat.{0} ℂ where
  obj S := ModuleCat.of ℂ (StateSpace₃ α hα S)
  map {S S'} f := Quotient.lift (fun W : BordismB S S' => ModuleCat.ofHom (amplitude α hα W))
    (fun _ _ h => congrArg ModuleCat.ofHom (amplitude_eq_of_equiv h)) f
  map_id S := by
    change ModuleCat.ofHom (amplitude α hα (cylinder S)) = _
    rw [amplitude_cylinder]
    rfl
  map_comp {S S' S''} f g := by
    obtain ⟨W₁, rfl⟩ := Hom.exists_rep f
    obtain ⟨W₂, rfl⟩ := Hom.exists_rep g
    have hX : ((Hom.mk W₁ : S ⟶ S') ≫ (Hom.mk W₂ : S' ⟶ S'') : S ⟶ S'') =
        (Hom.mk (glue W₁ W₂) : S ⟶ S'') := Hom.mk_comp_mk W₁ W₂
    rw [hX]
    change ModuleCat.ofHom (amplitude α hα (glue W₁ W₂)) =
      ModuleCat.ofHom (amplitude α hα W₁) ≫ ModuleCat.ofHom (amplitude α hα W₂)
    rw [← amplitude_comp (isGluing_glue W₁ W₂)]
    rfl

/-- The functor of Dijkgraaf–Witten theory sends the class of a bordism to its amplitude. -/
theorem dwFunctor_map_mk {S S' : ClosedOrientedManifold 2} (W : BordismB S S') :
    (dwFunctor α hα).map (Hom.mk W) = ModuleCat.ofHom (amplitude α hα W) :=
  rfl

/-- The unit comparison of Dijkgraaf–Witten theory: the complex numbers are the state space of
the empty surface. -/
def dwUnitIso :
    𝟙_ (ModuleCat.{0} ℂ) ≅ (dwFunctor α hα).obj (𝟙_ (ClosedOrientedManifold 2)) :=
  (StateSpace₃.unitEquiv α hα).toModuleIso

/-- The tensor comparison of Dijkgraaf–Witten theory: the tensor product of the state spaces of
two surfaces is the state space of their disjoint union. -/
def dwTensorIso (S₁ S₂ : ClosedOrientedManifold 2) :
    (dwFunctor α hα).obj S₁ ⊗ (dwFunctor α hα).obj S₂ ≅ (dwFunctor α hα).obj (S₁ ⊗ S₂) :=
  (StateSpace₃.tensorEquiv α hα S₁ S₂).toModuleIso

/-- The unit comparison is the map `StateSpace₃.unitEquiv`. -/
theorem dwUnitIso_hom :
    (dwUnitIso α hα).hom = ModuleCat.ofHom (StateSpace₃.unitEquiv α hα).toLinearMap :=
  rfl

/-- The tensor comparison is the map `StateSpace₃.tensorEquiv`. -/
theorem dwTensorIso_hom (S₁ S₂ : ClosedOrientedManifold 2) :
    (dwTensorIso α hα S₁ S₂).hom =
      ModuleCat.ofHom (StateSpace₃.tensorEquiv α hα S₁ S₂).toLinearMap :=
  rfl

/-- The monoidal structure of the functor of Dijkgraaf–Witten theory. -/
def dwCore : (dwFunctor α hα).CoreMonoidal where
  εIso := dwUnitIso α hα
  μIso S₁ S₂ := dwTensorIso α hα S₁ S₂
  μIso_hom_natural_left {S S'} f X := by
    obtain ⟨W, rfl⟩ := Hom.exists_rep f
    change (dwFunctor α hα).map (Hom.mk W) ▷ _ ≫ _ =
      _ ≫ (dwFunctor α hα).map (Hom.mk (W.sum (cylinder X)))
    rw [dwFunctor_map_mk, dwFunctor_map_mk, dwTensorIso_hom, dwTensorIso_hom]
    refine ModuleCat.hom_ext ?_
    have h := amplitude_sum (α := α) (hα := hα) W (cylinder X)
    rw [amplitude_cylinder] at h
    exact h.symm
  μIso_hom_natural_right {S S'} X f := by
    obtain ⟨W, rfl⟩ := Hom.exists_rep f
    change _ ◁ (dwFunctor α hα).map (Hom.mk W) ≫ _ =
      _ ≫ (dwFunctor α hα).map (Hom.mk ((cylinder X).sum W))
    rw [dwFunctor_map_mk, dwFunctor_map_mk, dwTensorIso_hom, dwTensorIso_hom]
    refine ModuleCat.hom_ext ?_
    have h := amplitude_sum (α := α) (hα := hα) (cylinder X) W
    rw [amplitude_cylinder] at h
    exact h.symm
  associativity S₁ S₂ S₃ := by
    change _ ≫ _ ≫ (dwFunctor α hα).map (Hom.mk (ofDiffeo
      (ClosedOrientedManifold.sumAssoc S₁ S₂ S₃)
      (ClosedOrientedManifold.preserves_sumAssoc S₁ S₂ S₃))) = _
    rw [dwFunctor_map_mk, amplitude_ofDiffeo, dwTensorIso_hom, dwTensorIso_hom,
      dwTensorIso_hom, dwTensorIso_hom]
    refine ModuleCat.hom_ext ?_
    exact StateSpace₃.map_sumAssoc_comp_tensorEquiv S₁ S₂ S₃
  left_unitality S := by
    change _ = _ ≫ _ ≫ (dwFunctor α hα).map (Hom.mk (ofDiffeo
      (ClosedOrientedManifold.emptySum S) (ClosedOrientedManifold.preserves_emptySum S)))
    rw [dwFunctor_map_mk, amplitude_ofDiffeo, dwTensorIso_hom, dwUnitIso_hom]
    refine ModuleCat.hom_ext ?_
    exact (StateSpace₃.map_emptySum_comp_tensorEquiv S).symm
  right_unitality S := by
    change _ = _ ≫ _ ≫ (dwFunctor α hα).map (Hom.mk (ofDiffeo
      (ClosedOrientedManifold.sumEmpty S) (ClosedOrientedManifold.preserves_sumEmpty S)))
    rw [dwFunctor_map_mk, amplitude_ofDiffeo, dwTensorIso_hom, dwUnitIso_hom]
    refine ModuleCat.hom_ext ?_
    exact (StateSpace₃.map_sumEmpty_comp_tensorEquiv S).symm

/-- Dijkgraaf–Witten theory as a topological quantum field theory: the symmetric monoidal
functor which sends a closed oriented surface to its state space and the class of a bordism to
its amplitude. -/
def dwTQFT : TQFT 2 (ModuleCat.{0} ℂ) :=
  .ofBraided (dwFunctor α hα)
    { (dwCore α hα).toMonoidal with
      braided := fun S₁ S₂ => by
        change (dwTensorIso α hα S₁ S₂).hom ≫ (dwFunctor α hα).map (Hom.mk (ofDiffeo
          (ClosedOrientedManifold.sumComm S₁ S₂)
          (ClosedOrientedManifold.preserves_sumComm S₁ S₂))) =
            _ ≫ (dwTensorIso α hα S₂ S₁).hom
        rw [dwFunctor_map_mk, amplitude_ofDiffeo, dwTensorIso_hom, dwTensorIso_hom]
        refine ModuleCat.hom_ext ?_
        exact StateSpace₃.map_sumComm_comp_tensorEquiv S₁ S₂ }

end FiniteGauge
