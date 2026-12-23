import Canon.Lemmas.ComplementaryLemmas.Torsor.Descent
import Mathlib.CategoryTheory.Yoneda

/-!
# Functors on algebras whose points glue along faithfully flat maps

## Main results

* `ComplementaryLemmas.Torsor.gluesPoints_of_isCorepresentable`: affine schemes glue.
* `ComplementaryLemmas.Torsor.GluesPoints.glues`: any map of functors whose points glue does so.
* `ComplementaryLemmas.Torsor.Glues.gluesPoints`: a total space over a base whose points glue.
-/

universe u

open CategoryTheory AlgebraicGeometry.Prestack TensorProduct Opposite

namespace ComplementaryLemmas.Torsor

variable {k : Type u} [CommRing k]

/-- An element of a faithfully flat algebra that does not tell apart maps agreeing on the base
comes from the base. -/
theorem mem_range_of_forall_eq {R S : CommAlgCat.{u} k} {φ : R ⟶ S}
    (hφ : φ.hom.toRingHom.FaithfullyFlat) {s : S}
    (hs : ∀ ⦃T : CommAlgCat.{u} k⦄ (a b : S ⟶ T), φ ≫ a = φ ≫ b → a.hom s = b.hom s) :
    s ∈ φ.hom.range := by
  algebraize [φ.hom.toRingHom]
  have : IsScalarTower k R S := .of_algebraMap_eq fun c ↦ (φ.hom.commutes c).symm
  let i : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeLeft
  let j : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeRight
  have h := hs (CommAlgCat.ofHom (i.restrictScalars k)) (CommAlgCat.ofHom (j.restrictScalars k)) <|
    CommAlgCat.hom_ext <| AlgHom.ext fun r ↦ (i.commutes r).trans (j.commutes r).symm
  have hr := (Algebra.IsEffective.of_faithfullyFlat R S).eqLocus_includeLeft_includeRight
  exact (Set.ext_iff.1 hr s).1 h

/-- The points of an affine scheme glue along faithfully flat maps. -/
theorem gluesPoints_coyoneda (A : CommAlgCat.{u} k) : GluesPoints (coyoneda.obj (op A)) := by
  intro R S φ hφ e he
  have hinj : Function.Injective φ.hom := RingHom.FaithfullyFlat.injective hφ
  have hr : ∀ x, e.hom x ∈ φ.hom.range := fun x ↦ mem_range_of_forall_eq hφ fun T a b hab ↦
    congrArg (fun f : A ⟶ T ↦ f.hom x) (he a b hab)
  refine ⟨CommAlgCat.ofHom ((AlgEquiv.ofInjective φ.hom hinj).symm.toAlgHom.comp
    (e.hom.codRestrict φ.hom.range hr)), ?_, fun f hf ↦ ?_⟩
  · refine CommAlgCat.hom_ext (AlgHom.ext fun x ↦ ?_)
    exact congrArg Subtype.val
      ((AlgEquiv.ofInjective φ.hom hinj).apply_symm_apply ⟨e.hom x, hr x⟩)
  · refine CommAlgCat.hom_ext (AlgHom.ext fun x ↦ hinj ?_)
    refine (congrArg (fun f : A ⟶ S ↦ f.hom x) hf).trans ?_
    exact (congrArg Subtype.val
      ((AlgEquiv.ofInjective φ.hom hinj).apply_symm_apply ⟨e.hom x, hr x⟩)).symm

variable {E X F : CommAlgCat.{u} k ⥤ Type u}

/-- Gluing of points is invariant under isomorphism. -/
theorem GluesPoints.of_iso (hF : GluesPoints F) (i : F ≅ E) : GluesPoints E := by
  intro R S φ hφ e he
  have hi : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (p : E.obj R),
      i.inv.app S (E.map φ p) = F.map φ (i.inv.app R p) := fun φ p ↦
    NatTrans.naturality_apply i.inv φ p
  have hinj : ∀ R, Function.Injective (i.inv.app R) := fun R ↦ (i.symm.app R).toEquiv.injective
  obtain ⟨e₀, he₀, hu⟩ := hF φ hφ (i.inv.app S e) fun T a b hab ↦ by rw [← hi, ← hi, he a b hab]
  refine ⟨i.hom.app R e₀, hinj S ?_, fun e' he' ↦ hinj R ?_⟩
  · rw [hi, Iso.hom_inv_id_app_apply]
    exact he₀
  · rw [Iso.hom_inv_id_app_apply]
    exact hu _ (by rw [← he', hi])

/-- The points of a corepresentable functor glue. -/
theorem gluesPoints_of_isCorepresentable [F.IsCorepresentable] : GluesPoints F :=
  (gluesPoints_coyoneda F.coreprX).of_iso F.coreprW

/-- A map of functors whose points glue has fibres whose points glue. -/
theorem GluesPoints.glues (hE : GluesPoints E) (hX : GluesPoints X) (π : E ⟶ X) : Glues π := by
  intro R S φ hφ x e hx he
  obtain ⟨e₀, he₀, hu⟩ := hE φ hφ e he
  refine ⟨e₀, ⟨?_, he₀⟩, fun e' he' ↦ hu e' he'.2⟩
  refine (hX φ hφ (X.map φ x) fun T a b hab ↦ ?_).unique ?_ rfl
  · rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, hab]
  · rw [← hx, ← he₀]
    exact (NatTrans.naturality_apply π φ e₀).symm

/-- If the points of the base glue and those of the fibres do, so do those of the total space. -/
theorem Glues.gluesPoints {π : E ⟶ X} (hπ : Glues π) (hX : GluesPoints X) : GluesPoints E := by
  intro R S φ hφ e he
  have hn : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (p : E.obj R),
      π.app S (E.map φ p) = X.map φ (π.app R p) := fun φ p ↦ NatTrans.naturality_apply π φ p
  obtain ⟨x, hx, hu⟩ := hX φ hφ (π.app S e) fun T a b hab ↦ by rw [← hn, ← hn, he a b hab]
  obtain ⟨e₀, he₀, hu'⟩ := hπ φ hφ x e hx.symm he
  exact ⟨e₀, he₀.2, fun e' he' ↦ hu' e' ⟨hu _ ((hn φ e').symm.trans (congrArg _ he')), he'⟩⟩

end ComplementaryLemmas.Torsor
