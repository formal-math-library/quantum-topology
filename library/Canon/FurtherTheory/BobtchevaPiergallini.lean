/-
The functor from the free category on a BP Hopf algebra to 4-dimensional 2-handlebodies.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.FreeCategory
import Canon.Kirby.HandlebodyGenerators
import Canon.Lemmas.FurtherTheory.BPHopf.Handles
import Canon.Lemmas.HandleCalculus.FreeBPHopf.HandleFunctor

/-!
# The functor of Bobtcheva and Piergallini

The 2-handlebodies of the Kirby tangles of the structure morphisms satisfy the axioms of a BP Hopf
algebra.  So the free braided monoidal category on such an algebra has a functor to 4-dimensional
2-handlebodies, which reads a word in the structure morphisms as a Kirby tangle.

## Main definitions

* `FurtherNotions.BobtchevaPiergallini.functor`: the functor, with its braided monoidal structure.
* `FurtherTheory.IsBobtchevaPiergallini Φ`: the braided monoidal functor `Φ` is this one, up to a
  monoidal isomorphism.
-/

open CategoryTheory MonoidalCategory Kirby HandlebodyCat

namespace FurtherNotions.BobtchevaPiergallini

open HandleCalculus.FreeBP FurtherTheory

theorem isIso_antipodeHandle : IsIso antipodeHandle :=
  ⟨_, antipodeHandle_comp_inv⟩

theorem isIso_ribbonHandle : IsIso ribbonHandle := by
  rw [ribbonHandle_eq]
  exact ⟨_, ribbonHandleSigned_comp true, ribbonHandleSigned_comp false⟩

attribute [local instance] isIso_antipodeHandle isIso_ribbonHandle

/-- The 2-handlebody of each structure morphism of a BP Hopf algebra, that of its Kirby tangle.  The
inverses of the antipode and of the ribbon morphism go to inverses, and the copairing to the
composite to which the axiom `(r6)` equates it. -/
noncomputable def structureHandle :
    {a b : ℕ} → FreeBPHopfCat.Op a b → ((HandlebodyCat.mk a) ⟶ ⟨b⟩)
  | _, _, .mul => mulHandle
  | _, _, .unit => unitHandle
  | _, _, .comul => comulHandle
  | _, _, .counit => counitHandle
  | _, _, .antipode => antipodeHandle
  | _, _, .antipodeInv => inv antipodeHandle
  | _, _, .integral => integralHandle
  | _, _, .cointegral => cointegralHandle
  | _, _, .ribbon => ribbonHandle
  | _, _, .ribbonInv => inv ribbonHandle
  | _, _, .copairing =>
      unitHandle ≫ inv ribbonHandle ≫ comulHandle ≫ (ribbonHandle ⊗ₘ ribbonHandle)

/-- These are the structure morphisms of every BP Hopf algebra with the handles among them. -/
theorem structureHandle_eq {H : BPHopfObj one}
    (hH : H.HasStructureMaps mulHandle unitHandle comulHandle counitHandle antipodeHandle
      ribbonHandle integralHandle cointegralHandle) : @structureHandle = @opValue H := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hH
  have h : inv ribbonHandle = H.ribbon.inv :=
    IsIso.inv_eq_of_hom_inv_id (by rw [← h₆, Iso.hom_inv_id])
  funext a b g
  cases g with
  | mul => exact h₁.symm
  | unit => exact h₂.symm
  | comul => exact h₃.symm
  | counit => exact h₄.symm
  | antipode => exact h₅.symm
  | antipodeInv => exact IsIso.inv_eq_of_hom_inv_id (h₅ ▸ H.antipode_antipodeInv)
  | integral => exact h₇.symm
  | cointegral => exact h₈.symm
  | ribbon => exact h₆.symm
  | ribbonInv => exact h
  | copairing =>
    refine Eq.trans ?_ H.copairing_eq.symm
    simp only [structureHandle]
    rw [← h₂, ← h₃, h, ← h₆]

/-- The 2-handlebodies of the structure morphisms satisfy the axioms of a BP Hopf algebra. -/
theorem structureHandle_relation {a b : ℕ} {f g : PROB.Word FreeBPHopfCat.Op a b}
    (h : FreeBPHopfCat.Relation a b f g) :
    evalWord structureHandle f = evalWord structureHandle g := by
  rw [structureHandle_eq BP.handleAlgebra_hasStructureMaps]
  exact opValue_relation _ h

/-- The **functor of Bobtcheva and Piergallini**, with its braided monoidal structure, from the free
category on a BP Hopf algebra to 4-dimensional 2-handlebodies.  It carries the `n`-th power of the
generating object to the handlebody of genus `n`, so the generating object to the solid torus, and
each structure morphism to the 2-handlebody of its Kirby tangle.

See more: bbrp-algebraic-presentation-4 p.44
Convention: the copairing and the inverses of the antipode and of the ribbon morphism go to the values that the axioms determine from the other eight morphisms. -/
noncomputable def functor : Σ' Φ : FreeBPHopfCat ⥤ HandlebodyCat, Φ.Braided :=
  ⟨evalFunctor structureHandle structureHandle_relation, evalFunctorBraided _ _⟩

noncomputable instance : functor.1.Braided :=
  functor.2

end FurtherNotions.BobtchevaPiergallini

namespace FurtherTheory

/-- The braided monoidal functor `Φ` from the free category on a BP Hopf algebra to 4-dimensional
2-handlebodies is the **functor of Bobtcheva and Piergallini**, up to a monoidal isomorphism.

See more: bbrp-algebraic-presentation-4 p.44
Convention: the generator goes to `1` up to an isomorphism, along which the structure morphisms correspond, so any two such functors are monoidally isomorphic; the copairing and the inverses of the antipode and of the ribbon morphism follow from the eight morphisms. -/
def IsBobtchevaPiergallini (Φ : FreeBPHopfCat ⥤ HandlebodyCat) [Φ.Braided] : Prop :=
  ∃ e : Φ ≅ FurtherNotions.BobtchevaPiergallini.functor.1, NatTrans.IsMonoidal e.hom

end FurtherTheory
