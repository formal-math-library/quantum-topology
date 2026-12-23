import Canon.DerivedGeometry.DerivedQCohTensor
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.SectionsEquivalence

/-!
# Symmetric monoidal derived pullbacks exist

In a coCartesian family over schemes and pointed finite sets, coCartesian transport of the
simplices over a scheme along the edge of a morphism of schemes, with the pointed sets fixed, is a
symmetric monoidal derived pullback.

## Main results

* `AlgebraicGeometry.Scheme.exists_isSymMonPullback`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {q : E ⟶ operatorBase P}

/-- A morphism of schemes has a symmetric monoidal derived pullback in a coCartesian family. -/
theorem exists_isSymMonPullback (hq : IsCoCartesianFibration q) {X Y : P.FullSubcategory}
    (f : Y ⟶ X) : ∃ G, IsSymMonPullback q f G := by
  let pair : nerve P.FullSubcategoryᵒᵖ ⊗ NFin.{u + 1} ⟶ operatorBase P :=
    { app := fun _ => ↾fun x => Functor.prod' x.1 x.2
      naturality := fun _ _ _ => rfl }
  let e : Δ[1] ⟶ nerve P.FullSubcategoryᵒᵖ :=
    yonedaEquiv.symm (nerve.edgeMk (C := P.FullSubcategoryᵒᵖ) f.op).edge
  let H : (schemeFibre q X : SSet.{u + 1}) ⊗ Δ[1] ⟶ operatorBase P :=
    lift (snd _ _ ≫ e) (fst _ _ ≫ schemeFibreProj q X) ≫ pair
  have hH₁ : H ≫ operatorBase.toSchemes = snd _ _ ≫ e := rfl
  have hH₂ : H ≫ operatorBase.toFinPointed = fst _ _ ≫ schemeFibreProj q X := rfl
  have hs : (schemeFibre q X).ι ≫ q ≫ operatorBase.toSchemes =
      SSet.const (nerveEquiv.symm (op X)) :=
    fibre_ι_comp (q ≫ operatorBase.toSchemes) _
  have h₀ : ι₀ ≫ H = (schemeFibre q X).ι ≫ q := by
    have e₀ : ι₀ ≫ snd (schemeFibre q X : SSet.{u + 1}) Δ[1] ≫ e =
        SSet.const (nerveEquiv.symm (op X)) := by
      rw [ι₀_snd_assoc, SSet.const_comp]
      congr 1
    ext d x
    refine Eq.trans (b := Functor.prod'
      ((ι₀ ≫ snd (schemeFibre q X : SSet.{u + 1}) Δ[1] ≫ e).app d x)
      ((schemeFibreProj q X).app d x)) rfl ?_
    rw [e₀, ← hs]
    exact CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)
  obtain ⟨h, hhq, hh₀, hhe⟩ := hq.exists_transport_cylinder (schemeFibre q X).ι H h₀
  have hY : (ι₁ ≫ h) ≫ q ≫ operatorBase.toSchemes = SSet.const (nerveEquiv.symm (op Y)) := by
    rw [Category.assoc, ← Category.assoc h, hhq, hH₁, ι₁_snd_assoc, SSet.const_comp]
    congr 1
  let G : (schemeFibre q X : SSet.{u + 1}) ⟶ schemeFibre q Y :=
    Subcomplex.lift (ι₁ ≫ h) (range_le_fibre _ _ _ hY)
  refine ⟨G, ?_, h, hh₀, (Subcomplex.lift_ι _ _).symm, ?_, ?_, hhe⟩
  · change G ≫ (schemeFibre q Y).ι ≫ q ≫ operatorBase.toFinPointed = _
    rw [← Category.assoc G, Subcomplex.lift_ι, Category.assoc, ← Category.assoc h, hhq, hH₂,
      ι₁_fst_assoc]
  · rw [← Category.assoc h, hhq, hH₁]
  · rw [← Category.assoc h, hhq, hH₂]

end AlgebraicGeometry.Scheme
