import Canon.Lemmas.EtaleDuality.Engine.AffineLine
import Canon.Lemmas.EtaleDuality.Engine.AffineReduction
import Canon.Lemmas.EtaleDuality.Engine.SmoothBaseChange
import Canon.Lemmas.EtaleDuality.Engine.UnitBaseChange

/-!
# Smooth base change over an algebraically closed field

Let `κ` be a finite field of characteristic `ℓ`. We prove smooth base change and the invariance
under affine lines for the complexes of étale sheaves of vector spaces over `κ` on the noetherian
schemes over an algebraically closed field in which `ℓ` is invertible.

## Main results

* `EtaleComplex.isIso_baseChange_smooth`: direct images commute with smooth base change.
* `EtaleComplex.isIso_unit_line`: every complex is the direct image of its inverse image on the
  affine line.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct
open StatementNotions StatementNotions.EtaleCohomology

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

/-- The spectrum of a tensor product is a fibre product. -/
theorem isPullback_specMap (A A' C : Type u) [CommRing A] [CommRing A'] [CommRing C] [Algebra A A']
    [Algebra A C] : IsPullback (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : C →ₐ[A] A' ⊗[A] C).toRingHom))
        (specMap A' (A' ⊗[A] C)) (specMap A C) (specMap A A') :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A A' C)).flip

namespace EtaleComplex

/-- Base change maps for isomorphic cartesian squares. -/
theorem isIso_baseChange_of_isPullback {κ : Type u} [CommRing κ] {X X' Y Y' Z : Scheme.{u}}
    {g' : Y' ⟶ Y} {f : Y ⟶ X} {f' : Y' ⟶ X'} {g : X' ⟶ X} (sq : IsPullback g' f' f g)
    {h : Z ⟶ Y} {q : Z ⟶ X'} (sq' : IsPullback h q f g) (K : EtaleComplex κ Y)
    [IsIso ((baseChange sq.w).app K)] : IsIso ((baseChange sq'.w).app K) := by
  let e := sq.isoIsPullback _ _ sq'
  have sq₂ : IsPullback e.hom f' q (𝟙 X') :=
    .of_horiz_isIso ⟨(sq.isoIsPullback_hom_snd _ _ sq').trans (Category.comp_id _).symm⟩
  have := isIso_baseChange_of_etale sq₂ ((pull κ h).obj K)
  have key := (isIso_baseChange_trans_iff (sq.isoIsPullback_hom_fst _ _ sq') (Category.id_comp g)
    sq'.w sq₂.w sq.w K).1 ‹_›
  exact (jointlyReflectIsomorphisms_pull κ (fun _ : Unit ↦ 𝟙 X') fun x ↦ ⟨(), x, rfl⟩).isIso_iff _
    |>.2 fun _ ↦ key

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
  {κ : Type u} [Field κ] [Finite κ] [Algebra (ZMod ℓ) κ]

include hℓ

section Point

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- Smooth base change for geometric points of affine schemes. -/
theorem isIso_baseChange_tensorProduct {A A' : Type u} [CommRing A] [IsNoetherianRing A]
    [CommRing A'] [Algebra k A] [Algebra A A'] [Algebra.Smooth A A'] [Algebra A Ω]
    (K : EtaleComplex κ (Spec (.of Ω))) :
    IsIso ((baseChange (isPullback_specMap A A' Ω).w).app K) := by
  have : IsNoetherianRing A' := Algebra.FiniteType.isNoetherianRing A A'
  have : IsNoetherianRing (A' ⊗[A] Ω) :=
    have : IsNoetherianRing (Ω ⊗[A] A') := Algebra.FiniteType.isNoetherianRing Ω _
    isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm A Ω A').toRingEquiv
  refine isIso_baseChange_app _ _ isSeparating_affineFreeSheaves (fun I _ ↦ ?_) K
  obtain ⟨J, ⟨r⟩⟩ := exists_retract_sigma_of_isSepClosed
    (not_isZero_unitSheaf κ hℓ (specMap A Ω ≫ specMap k A)) I
  have := isIso_homEquiv_symm_unitRestriction κ hℓ (specMap A Ω ≫ specMap k A)
    (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : Ω →ₐ[A] A' ⊗[A] Ω).toRingHom))
  refine baseChangeProperty_of_retract _ _ r
    (baseChangeProperty_sigma _ _ (affineFreeSheaves_le κ _) fun j ↦
      ⟨(isPushAcyclic_unitSheaf_of_smooth hℓ κ Ω).of_iso (asIso
        (((EtaleSheaf.pullPushAdj κ _).homEquiv _ _).symm (unitRestriction κ _))).symm,
      isIso_baseChange_unitSheaf_of_smooth hℓ κ (isPullback_specMap A A' Ω)⟩)

/-- Smooth base change for geometric points of noetherian schemes. -/
theorem isIso_baseChange_point {X X' Z : Scheme.{u}} [IsLocallyNoetherian X]
    (s : X ⟶ Spec (.of k)) {x : Spec (.of Ω) ⟶ X} {g : X' ⟶ X} [Smooth g] {h : Z ⟶ Spec (.of Ω)}
    {q : Z ⟶ X'} (sq : IsPullback h q x g) (K : EtaleComplex κ (Spec (.of Ω))) :
    IsIso ((baseChange sq.w).app K) := by
  refine isIso_baseChange_of_affine (fun {A A'} _ a {x g} _ {Z h q} sq K ↦ ?_) s sq K
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective x
  let : Algebra k A := (Spec.preimage a).hom.toAlgebra
  let : Algebra A A' := φ.hom.toAlgebra
  let : Algebra A Ω := ψ.hom.toAlgebra
  have : Algebra.Smooth A A' := HasRingHomProperty.Spec_iff.1 ‹Smooth (Spec.map φ)›
  have := isIso_baseChange_tensorProduct hℓ (A := A) (A' := A') K
  exact isIso_baseChange_of_isPullback (isPullback_specMap A A' Ω) sq K

end Point

variable {X Y X' Y' : Scheme.{u}} [IsNoetherian X] (s : X ⟶ Spec (.of k))

include s

/-- **Smooth base change**: direct images commute with smooth base change. -/
theorem isIso_baseChange_smooth [IsNoetherian Y] [IsNoetherian X'] {g' : Y' ⟶ Y} {f : Y ⟶ X}
    {f' : Y' ⟶ X'} {g : X' ⟶ X} (sq : IsPullback g' f' f g) [Smooth g] (K : EtaleComplex κ Y) :
    IsIso ((baseChange sq.w).app K) :=
  isIso_baseChange_of_smooth (isIso_baseChange_point hℓ) s sq K

/-- Every complex is the direct image of its inverse image on the affine line. -/
theorem isIso_unit_line (K : EtaleComplex κ X) :
    IsIso ((pullPushAdj κ (𝔸(PUnit.{u + 1}; X) ↘ X)).unit.app K) :=
  isIso_unit_affineSpace (isIso_baseChange_point hℓ) (isIso_unit_affineSpace_of_isSepClosed hℓ) s K

end EtaleComplex

end EtaleDuality
