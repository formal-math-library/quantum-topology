/-
Exactness of the pullback tensored with a fixed module.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BarExact
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullTensorSections
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Exactness of the pullback tensored with a fixed module

The functor `M ↦ φ⁺ M ⊗ P` is right exact, and it keeps the short exact sequences whose last term
is flat on every open.  If `M` is flat, a function on `Z` whose kernel on `P` is its image has the
same property on `φ⁺ M ⊗ P`: tensor products with flat modules keep flatness over dual numbers.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.IsOpenwiseFlat`
* `AlgebraicGeometry.GradedRingDiagram.Map.shortExact_map_pullTensor`
* `AlgebraicGeometry.GradedRingDiagram.Map.smulExact_tot_pullTensor`
-/

open CategoryTheory CategoryTheory.Linear Limits MonoidalCategory TensorProduct ZeroObject

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P' Q' : Type} [Preorder P'] [Preorder Q'] {Z : GradedRingDiagram P'}
  {X : GradedRingDiagram Q'}

/-- The sums of weights are flat on every open. -/
def IsOpenwiseFlat (M : X.Modules) : Prop :=
  ∀ U, Module.Flat (X.ring U) (Tot M U)

/-- A sequence is exact if the sums of weights are on every open. -/
theorem exact_of_totFunctor {S : ShortComplex X.Modules}
    (h : ∀ U, (S.map (totFunctor U)).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  exact isZero_of_totFunctor fun U =>
    ((ShortComplex.exact_iff_isZero_homology _).1 (h U)).of_iso
      (S.mapHomologyIso (totFunctor U)).symm

namespace Map

variable (φ : Map Z X) (P : Z.Modules)

/-- A map is mono if the sums of weights are on every open. -/
theorem mono_of_totFunctor {M N : X.Modules} (f : M ⟶ N)
    (h : ∀ U, Mono ((totFunctor U).map f)) : Mono f := by
  let S := ShortComplex.mk (0 : (0 : X.Modules) ⟶ M) f zero_comp
  refine (S.exact_iff_mono rfl).1 (exact_of_totFunctor fun U => ?_)
  exact ((S.map (totFunctor U)).exact_iff_mono ((totFunctor U).map_zero _ _)).2 (h U)

instance : (φ.pullTensor P).Additive :=
  inferInstanceAs (RightModule.tensorWith (φ.tensorBimodule P)).Additive

/-- **`M ↦ φ⁺ M ⊗ P` is right exact.** -/
instance : PreservesFiniteColimits (φ.pullTensor P) := by
  refine ((Functor.preservesFiniteColimits_tfae (φ.pullTensor P)).out 0 3 :).1 fun S hS => ?_
  have key (U : P') : ((S.map (φ.pullTensor P)).map (totFunctor U)).Exact ∧
      Epi ((totFunctor U).map ((φ.pullTensor P).map S.g)) := by
    let T := totFunctor (φ.base U) ⋙ tensorRight (φ.openFactor P U)
    let r := ModuleCat.restrictScalars (φ.app U).toRingHom
    have h₀ : (S.map (totFunctor (φ.base U))).ShortExact := hS.map_of_exact _
    have h₁ : (S.map T).Exact ∧ Epi (S.map T).g :=
      ((Functor.preservesFiniteColimits_tfae (tensorRight (φ.openFactor P U))).out 3 0 :).1
        inferInstance _ h₀
    let e := S.mapNatIso (φ.pullTensorTotIso P U)
    refine ⟨(((S.map (φ.pullTensor P)).map (totFunctor U)).exact_map_iff_of_faithful r).1
      (ShortComplex.exact_of_iso e h₁.1), ?_⟩
    exact r.epi_of_epi_map ((MorphismProperty.epimorphisms _).arrow_mk_iso_iff
      (Arrow.isoMk ((φ.pullTensorTotIso P U).app _) ((φ.pullTensorTotIso P U).app _)
        ((φ.pullTensorTotIso P U).hom.naturality S.g).symm) |>.1 h₁.2)
  refine ⟨exact_of_totFunctor fun U => (key U).1, ?_⟩
  let S' := ShortComplex.mk ((φ.pullTensor P).map S.g)
    (0 : (φ.pullTensor P).obj S.X₃ ⟶ (0 : Z.Modules)) comp_zero
  refine (S'.exact_iff_epi rfl).1 (exact_of_totFunctor fun U => ?_)
  exact ((S'.map (totFunctor U)).exact_iff_epi ((totFunctor U).map_zero _ _)).2 (key U).2

variable {S : ShortComplex X.Modules}

/-- **It keeps short exact sequences with flat last term.** -/
theorem shortExact_map_pullTensor (hS : S.ShortExact) (h : IsOpenwiseFlat S.X₃) :
    (S.map (φ.pullTensor P)).ShortExact := by
  have hr : (S.map (φ.pullTensor P)).Exact ∧ Epi (S.map (φ.pullTensor P)).g :=
    ((Functor.preservesFiniteColimits_tfae (φ.pullTensor P)).out 3 0 :).1 inferInstance _ hS
  have : Mono (S.map (φ.pullTensor P)).f := mono_of_totFunctor _ fun U => by
    let r := ModuleCat.restrictScalars (φ.app U).toRingHom
    have h₀ : (S.map (totFunctor (φ.base U))).ShortExact := hS.map_of_exact _
    have := h (φ.base U)
    have hinj : Function.Injective
        ((totMap (φ.base U) S.f).rTensor (φ.openFactor P U)) :=
      (LinearMap.lTensor_inj_iff_rTensor_inj _ _).1 <|
        LinearMap.lTensor_injective_of_exact_of_flat (totMap (φ.base U) S.g)
          h₀.moduleCat_surjective_g (totMap (φ.base U) S.f) h₀.moduleCat_injective_f
          ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h₀.exact) _
    have hm : Mono ((totFunctor (φ.base U) ⋙ tensorRight (φ.openFactor P U)).map S.f) :=
      (ModuleCat.mono_iff_injective _).2 hinj
    exact r.mono_of_mono_map ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff
      (Arrow.isoMk ((φ.pullTensorTotIso P U).app _) ((φ.pullTensorTotIso P U).app _)
        ((φ.pullTensorTotIso P U).hom.naturality S.f).symm) |>.1 hm)
  exact { exact := hr.1, mono_f := this, epi_g := hr.2 }

/-- **A function whose kernel on `P` is its image has this property on `φ⁺ M ⊗ P`** for `M` flat. -/
theorem smulExact_tot_pullTensor {M : X.Modules} (U : P')
    (hM : Module.Flat (X.ring (φ.base U)) (Tot M (φ.base U))) (a : Z.ring U)
    (hP : Function.Exact (fun w : Tot P U => a • w) fun w => a • w) :
    Function.Exact (fun z : Tot ((φ.pullTensor P).obj M) U => a • z) fun z => a • z := by
  let μ : φ.openFactor P U →ₗ[X.ring (φ.base U)] φ.openFactor P U :=
    { toFun := fun w => φ.factorOf P U (a • (φ.factorOf P U).symm w)
      map_add' := fun w w' => by simp only [map_add, smul_add]
      map_smul' := fun r w => by
        show φ.factorOf P U (a • (φ.app U r • (φ.factorOf P U).symm w)) =
          r • φ.factorOf P U (a • (φ.factorOf P U).symm w)
        rw [smul_comm, factorOf_smul] }
  have hμ : Function.Exact μ μ := hP
  have hl : Function.Exact (μ.lTensor (Tot M (φ.base U))) (μ.lTensor (Tot M (φ.base U))) :=
    Module.Flat.lTensor_exact _ hμ
  let e := φ.tensorToPull P U M
  have hb : Function.Bijective e := (φ.pullTensorTotEquiv P U M).bijective
  have he (t : Tot M (φ.base U) ⊗[X.ring (φ.base U)] φ.openFactor P U) :
      e (μ.lTensor (Tot M (φ.base U)) t) = a • e t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, smul_add, ht, ht']
    | tmul z w =>
      obtain ⟨w, rfl⟩ := (φ.factorOf P U).surjective w
      exact φ.pairTot_smul_right P U M a z w
  intro z
  obtain ⟨t, rfl⟩ := hb.2 z
  show a • e t = 0 ↔ _
  rw [← he, map_eq_zero_iff e hb.1, hl t]
  refine ⟨fun ⟨s, hs⟩ => ⟨e s, ?_⟩, fun ⟨y, hy⟩ => ?_⟩
  · show a • e s = e t
    rw [← he, hs]
  · obtain ⟨s, rfl⟩ := hb.2 y
    exact ⟨s, hb.1 ((he s).trans hy)⟩

end Map

end AlgebraicGeometry.GradedRingDiagram

end
