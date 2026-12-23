import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.DerivedCoherence
import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.DerivedCompMonoidal

/-!
# The derived inverse image along the identity, as a monoidal functor
-/

universe w u

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.Monoidal

noncomputable section

namespace ComplementaryLemmas.TensorComplexes

/-- A natural transformation is monoidal if a faithful monoidal functor makes it monoidal. -/
lemma isMonoidal_of_whiskerRight {C D E : Type*} [Category* C] [MonoidalCategory C] [Category* D]
    [MonoidalCategory D] [Category* E] [MonoidalCategory E] {F F' : C ⥤ D} [F.LaxMonoidal]
    [F'.LaxMonoidal] (τ : F ⟶ F') (G : D ⥤ E) [G.Monoidal] [G.Faithful]
    (h : (Functor.whiskerRight τ G).IsMonoidal) : τ.IsMonoidal where
  unit := G.map_injective <| by
    have h₁ := h.unit
    simp only [comp_ε, Functor.whiskerRight_app, Category.assoc, ← Functor.map_comp] at h₁
    exact (cancel_epi _).1 h₁
  tensor X Y := G.map_injective <| by
    have h₁ := h.tensor X Y
    simp only [comp_μ, Functor.whiskerRight_app, Category.assoc, ← Functor.map_comp] at h₁
    rw [μ_natural_assoc, ← Functor.map_comp] at h₁
    exact (cancel_epi _).1 h₁

variable (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

attribute [local instance] derivedMonoidal derivedSymmetric derivedPullBraided

/-- The derived inverse image along the identity is the identity, as a monoidal functor. -/
instance : (derivedPullId R).hom.IsMonoidal := by
  have : (derivedPull (RingHom.id R)).Faithful := Functor.Faithful.of_iso (derivedPullId R).symm
  refine isMonoidal_of_whiskerRight _ (derivedPull (RingHom.id R)) ?_
  have h : Functor.whiskerRight (derivedPullId R).hom (derivedPull (RingHom.id R)) =
      (derivedPullComp (RingHom.id R) (RingHom.id R)).inv ≫ (Functor.leftUnitor _).inv := by
    ext A
    rw [← cancel_epi ((derivedPullComp (RingHom.id R) (RingHom.id R)).hom.app A)]
    exact (derivedPullComp_id_left (RingHom.id R) A).trans
      ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Iso.hom_inv_id_app _ A)).symm
  rw [h]
  exact isMonoidal_comp (τ := (derivedPullComp (RingHom.id R) (RingHom.id R)).inv) inferInstance
    (inferInstance : (Functor.leftUnitor (derivedPull (RingHom.id R))).inv.IsMonoidal)

end ComplementaryLemmas.TensorComplexes
