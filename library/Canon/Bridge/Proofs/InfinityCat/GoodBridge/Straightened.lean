import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Good
import Canon.Bridge.Proofs.InfinityCat.Rectification.Diagram
import Canon.Bridge.Proofs.InfinityCat.SiftedColimits

/-!
# The straightened symmetric monoidal quasicategory

The rectification of a symmetric monoidal infinity-category, restricted to Segal's category, is a
symmetric monoidal quasicategory; it is good when the infinity-category is.

## Main results

* `InfinityCat.Rectification.symmetricMonoidal`
* `InfinityCat.Rectification.exists_isColimitCylinder_straighten`
* `InfinityCat.Rectification.preservesColimitOf_straighten_map`
* `InfinityCat.IsGood.isGood_straighten`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

/-- Segal's category as the skeleton of finite pointed sets. -/
def FinPtd.ofSegal : Canon.SegalGamma ⥤ FinPtd.{u} where
  obj X := FinPtd.of X.card
  map f := f.toFun

namespace Rectification

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- The rectified diagram of a symmetric monoidal infinity-category satisfies the Segal
condition. -/
theorem isCategoricalEquivalence_segal_gamma (hq : IsSymmetricMonoidal q) (m : ℕ) :
    IsCategoricalEquivalence_o (Pi.lift fun β : Fin m =>
      (FinPtd.ofSegal.{u} ⋙ straighten q).map (Canon.SegalGamma.proj m β)) := by
  obtain ⟨F, hF, hE⟩ := hq.segal m
  have hc := hq.isCoCartesianFibration
  have := hc.1
  exact @isCategoricalEquivalence_lift_of_square (straightenObj q (FinPtd.of.{u} m))
    (straightenObj q (FinPtd.of.{u} 1)) (fibre q (NFin.pt m)) (fibre q (NFin.pt 1)) _ inferInstance
    (quasicategory_straightenObj hc _) (quasicategory_straightenObj hc _)
    (quasicategory_fibre q _) (quasicategory_fibre q _) _ _ _ _
    (isCategoricalEquivalence_of_rlp (rlp_evalFibre hc (FinPtd.of.{u} m)))
    (isCategoricalEquivalence_of_rlp (rlp_evalFibre hc (FinPtd.of.{u} 1))) hE
    fun c => areNaturallyEquivalent_map_evalFibre hc (FinPtd.rho.{u} m c) (hF c)

/-- The symmetric monoidal quasicategory given by a symmetric monoidal infinity-category. -/
noncomputable def symmetricMonoidal (hq : IsSymmetricMonoidal q) :
    Canon.SymmetricMonoidalQuasicategory.{u} where
  diagram := FinPtd.ofSegal.{u} ⋙ straighten q
  isQuasicategory _ := quasicategory_straightenObj hq.isCoCartesianFibration _
  segal := isCategoricalEquivalence_segal_gamma hq

/-- Evaluation at the identity compares the straightened values with the fibres, compatibly with
the associated functors. -/
theorem comparison_straighten (hq : IsSymmetricMonoidal q) :
    (∀ m, IsCategoricalEquivalence_o (evalFibre q (FinPtd.of.{u} m))) ∧
      ∀ {m k : ℕ} (g : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk k)
        (F : (fibre q (NFin.pt m) : SSet.{u}) ⟶ fibre q (NFin.pt k)),
        IsAssociatedFunctor q (nerve.edgeMk (g.toFun : FinPtd.of m ⟶ FinPtd.of k)) F →
          AreNaturallyEquivalent ((symmetricMonoidal hq).diagram.map g ≫
            evalFibre q (FinPtd.of.{u} k)) (evalFibre q (FinPtd.of.{u} m) ≫ F) := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : ∀ i, Quasicategory (straightenObj q i) := quasicategory_straightenObj hc
  have : ∀ m, Quasicategory (fibre q (NFin.pt m) : SSet.{u}) := fun _ => quasicategory_fibre q _
  exact ⟨fun m => isCategoricalEquivalence_of_rlp (rlp_evalFibre hc (FinPtd.of.{u} m)),
    fun g F hF => areNaturallyEquivalent_map_evalFibre hc
      (g.toFun : FinPtd.of.{u} _ ⟶ FinPtd.of _) hF⟩

section Colimits

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} (hq : IsSymmetricMonoidal q)
  {K : SSet.{u + 1}} (hcomp : IsCompatibleWithColimitsOfShape K (𝟙 _) q)

include hcomp in
/-- Diagrams in every straightened value have colimits if their shape is one with which the
infinity-category is compatible. -/
theorem exists_isColimitCylinder_straighten {m : ℕ}
    (d : K ⟶ (symmetricMonoidal hq).diagram.obj (Canon.SegalGamma.mk m)) :
    ∃ k z, ι₀ ≫ k = d ∧ IsColimitCylinder k z :=
  (symmetricMonoidal hq).exists_isColimitCylinder_of_proj d fun i => by
    obtain ⟨k, z, h₀, hk⟩ := exists_isColimitCylinder_of_comparison hq (symmetricMonoidal hq)
      (fun m => evalFibre q (FinPtd.of.{u + 1} m)) (comparison_straighten hq).1 hcomp
      (d ≫ (symmetricMonoidal hq).projMap i)
    obtain ⟨H, -, hH⟩ := hk.exists_homotopy
    exact h₀ ▸ ⟨_, hH⟩

include hcomp in
/-- All maps of the straightened diagram keep colimits over a sifted shape with which the
infinity-category is compatible. -/
theorem preservesColimitOf_straighten_map (hK : SSet.IsSifted_o K) {X Y : Canon.SegalGamma}
    (f : X ⟶ Y) (d : K ⟶ (symmetricMonoidal hq).diagram.obj X) :
    PreservesColimitOf ((symmetricMonoidal hq).diagram.map f) d := by
  have := (symmetricMonoidal hq).isQuasicategory
  exact (symmetricMonoidal hq).preservesColimitOf_map_of_tensor hK.1
    (fun _ => hK.isColimitCylinder_const)
    (preservesColimitOf_tensor_of_comparison hq (symmetricMonoidal hq)
      (fun m => evalFibre q (FinPtd.of.{u + 1} m)) (comparison_straighten hq).1
      (comparison_straighten hq).2 hK hcomp) f d

end Colimits

end Rectification

open Rectification in
/-- The symmetric monoidal quasicategory of a good symmetric monoidal infinity-category is
good. -/
theorem IsGood.isGood_straighten {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} (hq : IsGood q) :
    (symmetricMonoidal hq.isSymmetricMonoidal).IsGood := by
  exact hq.isGood_of_comparison (symmetricMonoidal hq.isSymmetricMonoidal)
    (fun m => evalFibre q (FinPtd.of.{u + 1} m)) (comparison_straighten hq.isSymmetricMonoidal).1
    (comparison_straighten hq.isSymmetricMonoidal).2

end InfinityCat
