import Canon.Lemmas.IntegralTransform.KunnethProjection
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Projection maps of universal counits

Let `F` be a strong monoidal left adjoint, and let `c : F R ⟶ A` and `c' : F R' ⟶ A ⊗ F B` be
universal among maps out of values of `F`.  A map `R ⊗ B ⟶ R'` whose adjunct is `c` tensored
with `F B` is invertible if `B` is the second member of an exact pairing.  This is the projection
formula for a right adjoint of which only some values are named.

## Main results

* `CategoryTheory.isIso_of_universal_counit`: the invertibility.
* `CategoryTheory.bijective_transport_counit`: universal counits from equivalent adjunctions.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D}

/-- A universal map to `A` out of a value of `F` identifies its source with the value at `A` of
a right adjoint, compatibly with the counit. -/
theorem exists_iso_of_universal_counit {G : D ⥤ C} (adj : F ⊣ G) {A : D} {R : C}
    (c : F.obj R ⟶ A) (hc : ∀ V, Function.Bijective fun x : V ⟶ R => F.map x ≫ c) :
    ∃ φ : R ≅ G.obj A, F.map φ.hom ≫ adj.counit.app A = c := by
  obtain ⟨ψ, hψ⟩ := (hc (G.obj A)).2 (adj.counit.app A)
  refine ⟨⟨adj.homEquiv _ _ c, ψ, (hc R).1 ?_, ?_⟩, ?_⟩
  · simp [hψ, adj.homEquiv_unit]
  · exact (adj.homEquiv _ _).symm.injective (by simp [adj.homEquiv_counit, adj.homEquiv_unit, hψ])
  · simp [adj.homEquiv_unit]

section Transport

variable {A B : Type*} [Category* A] [Category* B] {U : A ⥤ C} [U.IsEquivalence] {U' : B ⥤ D}
  {F₀ : A ⥤ B} {G₀ : B ⥤ A} (adj : F₀ ⊣ G₀) (α : U ⋙ F ≅ F₀ ⋙ U')

/-- A counit, carried along equivalences of the sources and the targets, is universal. -/
theorem bijective_transport_counit [U'.Full] [U'.Faithful] (M : B) (V : C) :
    Function.Bijective fun x : V ⟶ U.obj (G₀.obj M) =>
      F.map x ≫ α.hom.app _ ≫ U'.map (adj.counit.app M) := by
  let i := U.objObjPreimageIso V
  let e : (V ⟶ U.obj (G₀.obj M)) ≃ (F.obj V ⟶ U'.obj M) :=
    i.symm.homFromEquiv.trans <| (Functor.FullyFaithful.ofFullyFaithful U).homEquiv.symm.trans <|
      (adj.homEquiv (U.objPreimage V) M).symm.trans <|
      (Functor.FullyFaithful.ofFullyFaithful U').homEquiv.trans
        ((α.app (U.objPreimage V)).symm.homFromEquiv.trans (F.mapIso i).homFromEquiv)
  suffices h : (fun x : V ⟶ U.obj (G₀.obj M) =>
      F.map x ≫ α.hom.app _ ≫ U'.map (adj.counit.app M)) = e from h ▸ e.bijective
  funext x
  obtain ⟨g, hg⟩ := U.map_surjective (i.hom ≫ x)
  have hn := α.hom.naturality_assoc g (U'.map (adj.counit.app M))
  obtain rfl : x = i.inv ≫ U.map g := by rw [hg, Iso.inv_hom_id_assoc]
  simp only [Functor.comp_map] at hn
  simp [e, hn, adj.homEquiv_counit]

include adj α in
/-- A functor that corresponds to a left adjoint under equivalences is a left adjoint. -/
theorem isLeftAdjoint_of_transport [U'.IsEquivalence] : F.IsLeftAdjoint :=
  have := adj.isLeftAdjoint
  have : (U.asEquivalence.inverse ⋙ F₀ ⋙ U').IsLeftAdjoint := inferInstance
  Functor.isLeftAdjoint_of_iso ((Functor.isoWhiskerLeft U.asEquivalence.inverse α).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight U.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _)

end Transport

variable [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal]

/-- A projection map at an object with a dual is invertible, the values of the right adjoint
being given by universal maps. -/
theorem isIso_of_universal_counit [F.IsLeftAdjoint] {A : D} {R R' : C} (B B' : C)
    [ExactPairing B' B] (c : F.obj R ⟶ A) (c' : F.obj R' ⟶ A ⊗ F.obj B)
    (hc : ∀ V, Function.Bijective fun x : V ⟶ R => F.map x ≫ c)
    (hc' : ∀ V, Function.Bijective fun x : V ⟶ R' => F.map x ≫ c') (d : R ⊗ B ⟶ R')
    (hd : F.map d ≫ c' = δ F R B ≫ c ▷ F.obj B) : IsIso d := by
  let adj := Adjunction.ofIsLeftAdjoint F
  obtain ⟨φ, hφ⟩ := exists_iso_of_universal_counit adj c hc
  obtain ⟨φ', hφ'⟩ := exists_iso_of_universal_counit adj c' hc'
  have := IntegralTransform.isIso_projectionMapRight adj A B' B
  have key : d ≫ φ'.hom = φ.hom ▷ B ≫ adj.projectionMapRight A B := by
    apply (adj.homEquiv _ _).symm.injective
    rw [Adjunction.projectionMapRight, ← adj.homEquiv_naturality_left, Equiv.symm_apply_apply,
      adj.homEquiv_counit, F.map_comp, Category.assoc, hφ', hd, ← δ_natural_left_assoc,
      ← MonoidalCategory.comp_whiskerRight, hφ]
  exact IsIso.of_isIso_fac_right key

end CategoryTheory
