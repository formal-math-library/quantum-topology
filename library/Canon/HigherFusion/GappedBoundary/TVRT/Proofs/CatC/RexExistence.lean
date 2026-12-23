/-
Every family of finitely cocomplete linear categories gives a displayed category.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Cocart
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.KellyFibres
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.KellySteps
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.PushFamilies
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexReadings

/-!
# Existence of displayed categories of families of linear categories

The families of objects of the Kelly products over the fibres of maps of finite pointed sets form
the displayed category of a family of finitely cocomplete `ℂ`-linear categories.

## Main results

* `FurtherProofs.CatC.Displayed.exists_isRexFamily`
-/

open CategoryTheory CategoryTheory.Limits HigherCat HigherFusion TensorCat

namespace FurtherProofs.CatC

namespace FibreProducts

variable {m : SegalGamma} (A : Fin m → RexCat.{0, 0, 0} ℂ)

theorem nonempty : Nonempty (FibreProducts A) := by
  choose K _ _ _ _ q h using fun S : Set (Fin m) => exists_isKelly (fun i => A i) S
  exact ⟨⟨fun r j => ⟨⟨K {i | r.hom.toFun i.succ = j.succ}⟩⟩,
    fun r j => q {i | r.hom.toFun i.succ = j.succ}, fun r j => h _⟩⟩

variable {A}

/-- The products over the fibres, the products of objects and the functors that are right exact in
the variables over each point. -/
def steps (K : FibreProducts A) : Steps m (∀ i, A i) where
  Fam := K.Fam
  gen := K.gen
  IsStep := K.IsStep
  isStep_id := isStep_id
  isStep_comp := IsStep.comp
  existsUnique := IsStep.existsUnique
  exists_isStep := exists_isStep

attribute [local instance] PiAbelian.preadditive linear

/-- Small categories form the displayed category of their Kelly products. -/
theorem exists_isRexFamily (K : FibreProducts A) : ∃ V : Displayed m (Fin 1), V.IsRexFamily ∧
    ∀ j, ∃ e : A j ≌ V.Fib 0 (SegalGamma.segalMorphism m j), ∀ (x : A j) (z : ℂ),
      e.functor.map (z • 𝟙 x) = V.scal (e.functor.obj x) z := by
  let D := K.steps.pushDiagram
  let (s : m ⟶ (1 : ℕ)) : Preadditive (D.Fam s) := PiAbelian.preadditive (C := fun j => K.prod s j)
  let (s : m ⟶ (1 : ℕ)) : Linear ℂ (D.Fam s) := K.linear s
  have (s : m ⟶ (1 : ℕ)) : HasFiniteColimits (D.Fam s) := hasFiniteColimits (K := K) s
  refine ⟨D.displayed, D.isRexFamily_displayed (fun r => ?_) fun r g => ?_, fun j => ?_⟩
  · exact isEquivalence_of_isStep (fun j => K.steps.isStep_push r _) fun j => ⟨K.steps.pushGen r _⟩
  · exact exists_isKelly_of_isStep (fun j => K.steps.isStep_push r _)
      (fun j => ⟨K.steps.pushGen r _⟩) (K.steps.isStep_push r g) ⟨K.steps.pushGen r g⟩
  · obtain ⟨e, _, _⟩ := exists_equivalence (K := K) j
    obtain ⟨e', h⟩ := D.exists_equivalence_fib (SegalGamma.segalMorphism m j)
    refine ⟨e.trans e', fun x z => Eq.trans (congrArg e'.functor.map ?_) (h (e.functor.obj x) z)⟩
    exact (e.functor.map_smul z (𝟙 x)).trans (congrArg (z • ·) (e.functor.map_id x))

end FibreProducts

/-- **Existence**: a family of finitely cocomplete linear categories gives a displayed category,
whose categories of objects over the points are those of the family. -/
theorem Displayed.exists_isRexFamily (m : ℕ) (A : Fin m → CatCObj) :
    ∃ V : Displayed m (Fin 1), V.IsRexFamily ∧ ∀ j,
      ∃ ε : V.Fib 0 (SegalGamma.segalMorphism m j) ⥤ A j, IsReading ε := by
  choose S _ _ _ _ e _ he using fun j => TensorCat.exists_smallModel (k := ℂ) (A j)
  obtain ⟨K⟩ := FibreProducts.nonempty fun j => ⟨⟨S j⟩⟩
  obtain ⟨V, hV, h⟩ := K.exists_isRexFamily
  refine ⟨V, hV, fun j => ?_⟩
  obtain ⟨u, hu⟩ := h j
  refine ⟨u.inverse ⋙ (e j).functor, inferInstance, fun x z => ?_⟩
  have : u.inverse.map (V.scal x z) = z • 𝟙 (u.inverse.obj x) := u.functor.map_injective <| by
    have h₁ := u.counit.naturality (V.scal x z : x ⟶ x)
    have h₂ := hV.scal_comp (u.counit.app x) z
    refine (cancel_mono (u.counit.app x)).1 (h₁.trans (h₂.symm.trans ?_))
    exact congrArg (· ≫ u.counit.app x) (hu (u.inverse.obj x) z).symm
  have hz := he j
  exact (congrArg (e j).functor.map this).trans (((e j).functor.map_smul z _).trans
    (congrArg (z • ·) ((e j).functor.map_id _)))

end FurtherProofs.CatC
