import Canon.Lemmas.EtaleDuality.DualPull
import Canon.Lemmas.EtaleDuality.Integral.Complement

/-!
# Biduality on a projective line

Let `f : P ⟶ Y` be a projective line, `Z` a closed subscheme of `P` that is finite over `Y`, and `V`
its complement. We show that a constructible complex on `P` is reflexive if it is on `V`, and if all
constructible complexes on `Y` are reflexive.

## Main results

* `EtaleDuality.isReflexive_of_projectiveLine`: the statement above. The duality of the projective
  line is a hypothesis: the direct image of the dual of a constructible complex is the dual of the
  direct image, up to a shift.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Pretriangulated Opposite DerivedCategory
open ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory EtaleDuality.derivedMonoidal

namespace EtaleDuality

/-- A constructible complex is not a direct summand of itself with a complement other than zero. -/
theorem EtaleComplex.IsConstructible.isZero_of_iso_biprod {κ : Type u} [CommRing κ] {X : Scheme.{u}}
    {A C : EtaleComplex κ X} (hA : EtaleComplex.IsConstructible A) (e : A ≅ A ⊞ C) : IsZero C := by
  refine (plus_isZero_iff _).2 fun n ↦ ?_
  have : IsNoetherianObject ((Plus.homologyFunctor _ n).obj A) := ⟨hA.2 n⟩
  have := preservesBinaryBiproduct_of_preservesBiproduct (Plus.homologyFunctor (EtaleSheaf κ X) n)
    A C
  exact CategoryTheory.isZero_of_iso_biprod ((Plus.homologyFunctor _ n).mapIso e ≪≫
    (Plus.homologyFunctor _ n).mapBiprod A C)

attribute [local instance 2000] CommRing.toRing

variable {κ : Type u} [Field κ] [Finite κ] {P V Y Z : Scheme.{u}} {f : P ⟶ Y} {i : Z ⟶ P}
  [IsClosedImmersion i] [IsFinite (i ≫ f)] {v : V ⟶ P} [IsOpenImmersion v]

/-- A constructible complex on a projective line `P` over `Y` is reflexive if it is so outside a
closed subscheme that is finite over `Y`, and all constructible complexes on `Y` are reflexive. -/
theorem isReflexive_of_projectiveLine [IsLocallyNoetherian P]
    (hiv : IsCompl (Set.range i) (Set.range v))
    (hfD : ∀ K : EtaleComplex κ P, K.IsConstructible → ∃ L : EtaleComplex κ P,
      Nonempty (Plus.ι.obj L ≅ (dual κ P).obj (op (Plus.ι.obj K))) ∧
      Nonempty (Plus.ι.obj ((EtaleComplex.push κ f).obj L) ≅
        ((dual κ Y).obj (op (Plus.ι.obj ((EtaleComplex.push κ f).obj K))))⟦(-2 : ℤ)⟧))
    (hf : ∀ K : EtaleComplex κ P, K.IsConstructible →
      ((EtaleComplex.push κ f).obj K).IsConstructible)
    (hY : ∀ K : EtaleComplex κ Y, K.IsConstructible →
      isReflexive isConstructible (toBidual κ Y) (Plus.ι.obj K))
    {K : EtaleComplex κ P} (hK : K.IsConstructible)
    (hVK : isReflexive isConstructible (toBidual κ V)
      (Plus.ι.obj ((EtaleComplex.pull κ v).obj K))) :
    isReflexive isConstructible (toBidual κ P) (Plus.ι.obj K) := by
  let cY : ObjectProperty (DerivedCategory (EtaleSheaf κ Y)) := isConstructible
  let cP : ObjectProperty (DerivedCategory (EtaleSheaf κ P)) := isConstructible
  have hY' (K : cY.FullSubcategory) : isReflexive isConstructible (toBidual κ Y) K.obj := by
    obtain ⟨L, hL, ⟨e⟩⟩ := K.2
    exact ObjectProperty.prop_of_iso _ e (hY L hL)
  have hp (K : cP.FullSubcategory) : TStructure.t.plus K.obj := plus_of_isConstructible K.2
  have hc (K : cP.FullSubcategory) :
      EtaleComplex.IsConstructible (κ := κ) (X := P) ⟨K.obj, hp K⟩ := isConstructible_ι_iff.1 K.2
  let E : cY.FullSubcategoryᵒᵖ ⥤ cY.FullSubcategory :=
    cY.lift (cY.ι.op ⋙ dual κ Y) fun K ↦ (hY' K.unop).1.2
  have : (E ⋙ cY.ι).IsOpExact := inferInstanceAs (cY.ι.op ⋙ dual κ Y).IsOpExact
  have : E.IsOpExact := E.isOpExact_of_comp cY.ι
  let R : cP.FullSubcategory ⥤ cY.FullSubcategory :=
    cY.lift (TStructure.t.plus.lift cP.ι hp ⋙ EtaleComplex.push κ f ⋙ Plus.ι) fun K ↦
      isConstructible_ι_iff.2 (hf _ (hc K))
  have hS (K : cY.FullSubcategory) : TStructure.t.plus K.obj := plus_of_isConstructible K.2
  have hS' (K : cY.FullSubcategory) :
      EtaleComplex.IsConstructible (κ := κ) (X := Y) ⟨K.obj, hS K⟩ := isConstructible_ι_iff.1 K.2
  refine isReflexive_of_dual (E := E) (EtaleSheaf.pull κ v).mapDerivedCategory R (-2)
    (MonoidalClosed.bidualUnit_app_comp _) (MonoidalClosed.bidualUnit_app_comp _)
    (fun K ↦ ⟨(pullDualIso v).app (op K)⟩) (fun K ↦ (isIso_map_toBidual_iff v K).2)
    ?_ (fun N ↦ ?_) ?_ (fun K hK hVK ↦ ?_) (fun K h₁ h₂ ↦ ?_)
    (isConstructible_ι_iff.2 hK) hVK
  · rintro K L ⟨e⟩
    obtain ⟨L', ⟨e₁⟩, ⟨e₂⟩⟩ := hfD ⟨K.obj, hp K⟩ (hc K)
    let e₃ : (⟨L.obj, hp L⟩ : EtaleComplex κ P) ≅ L' := Plus.ι.preimageIso (e ≪≫ e₁.symm)
    exact ⟨cY.ι.preimageIso ((EtaleComplex.push κ f ⋙ Plus.ι).mapIso e₃ ≪≫ e₂ ≪≫
      ((cY.ι.commShiftIso (-2 : ℤ)).app (E.obj (op (R.obj K)))).symm)⟩
  · have := isIso_of_isReflexive (hY' N)
    exact ⟨ObjectProperty.isoMk _ (asIso ((toBidual κ Y).app N.obj))⟩
  · rintro A C ⟨e⟩
    let G : cY.FullSubcategory ⥤ EtaleComplex κ Y := TStructure.t.plus.lift cY.ι hS
    have := preservesBinaryBiproduct_of_preservesBiproduct G A C
    exact .of_full_of_faithful_of_isZero G _
      ((hS' A).isZero_of_iso_biprod (G.mapIso e ≪≫ G.mapBiprod A C))
  · obtain ⟨K₀, hK₀, ⟨e⟩⟩ := hK
    obtain ⟨L, ⟨e₁⟩, ⟨e₂⟩⟩ := hfD K₀ hK₀
    let e₃ : Plus.ι.obj L ≅ (dual κ P).obj (op K) := e₁ ≪≫ (dual κ P).mapIso e.symm.op
    refine ⟨L, EtaleComplex.isConstructible_of_push_of_pull (f := f) hiv hf ?_ ?_, ⟨e₃⟩⟩
    · exact isConstructible_ι_iff.1 (cY.prop_of_iso e₂.symm
        (cY.le_shift (-2) _ (hY _ (hf _ hK₀)).1.2))
    · exact isConstructible_ι_iff.1 (isConstructible.prop_of_iso
        ((EtaleSheaf.pull κ v).mapDerivedCategory.mapIso e₃ ≪≫ (pullDualIso v).app (op K)).symm
        hVK.1.2)
  · refine Plus.ι.map_isZero (EtaleComplex.isZero_of_push_of_pull (f := f) hiv
      (K := ⟨K.obj, hp K⟩) ?_ ?_)
    · exact .of_full_of_faithful_of_isZero Plus.ι _ (cY.ι.map_isZero h₂)
    · exact .of_full_of_faithful_of_isZero Plus.ι _ h₁

end EtaleDuality
