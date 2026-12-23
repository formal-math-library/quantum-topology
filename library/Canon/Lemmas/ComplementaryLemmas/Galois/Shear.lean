import Canon.Lemmas.ComplementaryLemmas.Galois.SheetPermutation
import Canon.Lemmas.ComplementaryLemmas.Galois.Tensor
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Etale.Field

/-!
# The shear of a field extension

The automorphisms of a scheme `X` over `S` give a map from one copy of `X` for each automorphism `g`
to `X ×_S X`, by `x ↦ (x, g(x))`. For the spectrum of a finite field extension this map is an
isomorphism exactly when the extension is Galois.

## Main results

* `ComplementaryLemmas.Galois.isIso_shear_iff`
-/

universe u

noncomputable section

open CategoryTheory Limits AlgebraicGeometry CommRingCat Function
open scoped TensorProduct

namespace ComplementaryLemmas.Galois

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

/-- The morphism of spectra of a field extension. -/
abbrev specMap : Spec (.of L) ⟶ Spec (.of K) := Spec.map (ofHom (algebraMap K L))

/-- An endomorphism of the spectrum of an extension over the ground field comes from an endomorphism
of the extension. -/
def algHomOfHom (g : Over.mk (specMap K L) ⟶ Over.mk (specMap K L)) : L →ₐ[K] L where
  toRingHom := (Spec.preimage g.left).hom
  commutes' a := by
    have h : ofHom (algebraMap K L) ≫ Spec.preimage g.left = ofHom (algebraMap K L) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage]
      exact Over.w g
    exact DFunLike.congr_fun (congrArg Hom.hom h) a

/-- The endomorphism of the spectrum that belongs to `algHomOfHom K L g` is `g`. -/
theorem map_algHomOfHom (g : Over.mk (specMap K L) ⟶ Over.mk (specMap K L)) :
    Spec.map (ofHom (algHomOfHom K L g).toRingHom) = g.left :=
  Spec.map_preimage g.left

/-- The automorphisms of the spectrum of an algebraic extension are the endomorphisms of the
extension. -/
def autEquiv [Algebra.IsAlgebraic K L] : Aut (Over.mk (specMap K L)) ≃ (L →ₐ[K] L) :=
  Equiv.ofBijective (fun g => algHomOfHom K L g.hom) <| by
    constructor
    · intro g g' h
      refine Iso.ext (Over.OverMorphism.ext ?_)
      rw [← map_algHomOfHom, ← map_algHomOfHom K L g'.hom]
      exact congrArg (fun σ : L →ₐ[K] L => Spec.map (ofHom σ.toRingHom)) h
    · intro σ
      let τ : L ≃ₐ[K] L := (Algebra.IsAlgebraic.algEquivEquivAlgHom K L).symm σ
      have hτ : (ofHom (algebraMap K L)) ≫ τ.toRingEquiv.toCommRingCatIso.hom =
          ofHom (algebraMap K L) := by
        ext a
        exact τ.commutes a
      refine ⟨Over.isoMk (Scheme.Spec.mapIso τ.toRingEquiv.toCommRingCatIso.op) ?_, ?_⟩
      · change Spec.map τ.toRingEquiv.toCommRingCatIso.hom ≫ specMap K L = specMap K L
        rw [← Spec.map_comp, hτ]
      · refine AlgHom.ext fun a => ?_
        change (Spec.preimage (Spec.map τ.toRingEquiv.toCommRingCatIso.hom)).hom a = σ a
        rw [Spec.preimage_map]
        exact DFunLike.congr_fun
          ((Algebra.IsAlgebraic.algEquivEquivAlgHom K L).apply_symm_apply σ) a

variable [FiniteDimensional K L]

/-- For the spectrum of a finite extension, the shear is the map of spectra of `tensorToPi`. -/
theorem shear_eq : Sigma.desc (graphMap (specMap K L)) =
    (Sigma.whiskerEquiv (autEquiv K L) (fun _ => Iso.refl (Spec (.of L)))).hom ≫
      sigmaSpec (fun _ : L →ₐ[K] L => .of L) ≫
        Spec.map (ofHom (tensorToPi K L).toRingHom) ≫ (pullbackSpecIso K L L).inv := by
  refine Sigma.hom_ext _ _ fun g => ?_
  have hι : Sigma.ι (fun _ : Aut (Over.mk (specMap K L)) => Spec (.of L)) g ≫
      (Sigma.whiskerEquiv (autEquiv K L) (fun _ => Iso.refl (Spec (.of L)))).hom =
        Sigma.ι (fun _ : L →ₐ[K] L => Spec (.of L)) (autEquiv K L g) := by
    simp [Sigma.whiskerEquiv]
  rw [Sigma.ι_desc, reassoc_of% hι]
  rw [ι_sigmaSpec_assoc]
  refine pullback.hom_ext ?_ ?_
  · rw [pullback.lift_fst, Category.assoc, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp,
      ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext a
    simp
  · rw [pullback.lift_snd, Category.assoc, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp,
      ← Spec.map_comp, ← map_algHomOfHom]
    congr 1
    ext a
    simp
    rfl

/-- The shear of a finite extension is an isomorphism exactly for the Galois extensions. -/
theorem isIso_shear_iff : IsIso (Sigma.desc (graphMap (specMap K L))) ↔ IsGalois K L := by
  rw [shear_eq, isIso_comp_left_iff, isIso_comp_left_iff, isIso_comp_right_iff,
    ← tensorToPi_bijective_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : IsIso (Scheme.Spec.map (ofHom (tensorToPi K L).toRingHom).op) := h
    have : IsIso (ofHom (tensorToPi K L).toRingHom) :=
      (isIso_op_iff _).1 (isIso_of_reflects_iso _ Scheme.Spec)
    exact ConcreteCategory.bijective_of_isIso (ofHom (tensorToPi K L).toRingHom)
  · have : IsIso (ofHom (tensorToPi K L).toRingHom) :=
      (ConcreteCategory.isIso_iff_bijective _).2 h
    infer_instance

/-- The spectrum of a finite extension is finite over the ground field. -/
theorem isFinite_specMap : IsFinite (specMap K L) :=
  (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)

/-- The spectrum of a finite separable extension is étale over the ground field. -/
theorem etale_specMap [Algebra.IsSeparable K L] : Etale (specMap K L) := by
  refine (HasRingHomProperty.Spec_iff (P := @Etale)).2 (RingHom.etale_algebraMap.2 ?_)
  have := Algebra.FormallyEtale.of_isSeparable K L
  exact { finitePresentation := Algebra.FinitePresentation.of_finiteType.1 inferInstance }

end ComplementaryLemmas.Galois
