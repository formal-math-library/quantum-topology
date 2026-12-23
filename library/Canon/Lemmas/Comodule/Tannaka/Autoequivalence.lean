/-
Monoidal functors between representation categories of affine groups.
-/
import Canon.Lemmas.Comodule.Tannaka.FibreFunctor.Comparison

/-!
# Monoidal functors between comodule categories

Over an algebraically closed field, a monoidal linear functor from the finite-dimensional
comodules of a finitely generated commutative Hopf algebra `A` that respects the exchange of
factors and keeps monomorphisms and epimorphisms is monoidally isomorphic to corestriction along
a map of bialgebras. The identity functor is monoidally isomorphic to corestriction along an
endomorphism exactly when a point conjugates it to the identity, and the monoidal isomorphisms
between two functors one of which is isomorphic to the identity form a torsor under the central
points. This is the local content of the uniqueness of a Satake functor up to a local system for
the centre of the dual group.

* `FDComod.exists_monoidal_iso_corestrict`
* `FDComod.exists_monoidal_iso_id_corestrict_iff`
* `FDComod.existsUnique_centralPoint_comp`
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory WithConv Functor.LaxMonoidal

universe u v w

noncomputable section

namespace FDComod

variable {k : Type u} {A : Type v} [Field k] [CommRing A] [HopfAlgebra k A]

/-- A monoidal functor compatible with the exchange of factors out of the representations of an
affine algebraic group is restriction along a homomorphism of groups. -/
theorem exists_monoidal_iso_corestrict [IsAlgClosed k] [Algebra.FiniteType k A] {B : Type w}
    [CommRing B] [Bialgebra k B] (F : FDComod k A ⥤ FDComod k B) [F.Monoidal] [F.Additive]
    [F.Linear k] [(F ⋙ forgetModule).PreservesMonomorphisms]
    [(F ⋙ forgetModule).PreservesEpimorphisms]
    (hF : ∀ M N : FDComod k A, μ F M N ≫ F.map (flip M N) = flip (F.obj M) (F.obj N) ≫ μ F N M) :
    ∃ (f : A →ₐc[k] B) (e : F ≅ corestrict f.toCoalgHom), NatTrans.IsMonoidal e.hom := by
  have : ∀ M, Module.Finite k ((F ⋙ forgetModule).obj M) := fun M => (F.obj M).isFinite
  obtain ⟨e, he⟩ := exists_monoidal_iso_forgetModule (F ⋙ forgetModule) fun M N x y =>
    LinearMap.congr_fun (congrArg Hom.toLinearMap (hF M N)) (x ⊗ₜ[k] y)
  let eM : ∀ M, F.obj M ≃ₗ[k] M := fun M => (e.app M).toLinearEquiv
  obtain ⟨f, hf⟩ := exists_bialgHom_of_monoidal_functor F eM
    (fun {M N} g => congrArg ModuleCat.Hom.hom (e.hom.naturality g).symm)
    (fun M N => TensorProduct.ext' fun x y =>
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (he.tensor M N)) (x ⊗ₜ[k] y))
    (LinearMap.ext fun c => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he.unit) c)
  let app : ∀ M, F.obj M ⟶ (corestrict f.toCoalgHom).obj M := fun M =>
    ofHom (N := corestrictObj f.toCoalgHom M) (eM M).toLinearMap (hf M)
  have : ∀ M, IsIso (app M) := fun M =>
    (isIso_iff_bijective_toLinearMap (app M)).2 (eM M).bijective
  refine ⟨f, NatIso.ofComponents (fun M => asIso (app M)) fun {M N} g =>
    hom_ext (congrArg ModuleCat.Hom.hom (e.hom.naturality g)), ?_⟩
  exact { unit := hom_ext (LinearMap.ext fun c =>
            LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he.unit) c)
          tensor := fun M N => hom_ext (TensorProduct.ext' fun x y =>
            LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (he.tensor M N)) (x ⊗ₜ[k] y)) }

/-- The identity functor is monoidally isomorphic to restriction along an endomorphism `f` exactly
when a point conjugates `f` to the identity. -/
theorem exists_monoidal_iso_id_corestrict_iff (f : A →ₐc[k] A) :
    (∃ e : 𝟭 (FDComod k A) ≅ corestrict f.toCoalgHom, NatTrans.IsMonoidal e.hom) ↔
      ∃ g : A →ₐ[k] k, ∀ ψ : A →ₗ[k] k,
        toConv g.toLinearMap * toConv ψ =
          toConv (ψ ∘ₗ f.toCoalgHom.toLinearMap) * toConv g.toLinearMap := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨φ, hφ, hact⟩ := exists_point_of_natTrans f.toCoalgHom e.hom
    obtain ⟨g, hg⟩ := exists_algHom_of_monoidal
      (fun M => Hom.toLinearMap (M := M) (N := corestrictObj f.toCoalgHom M) (e.hom.app M))
      (fun {M N} m => (congrArg Hom.toLinearMap (e.hom.naturality m)).symm)
      (fun M N => TensorProduct.ext' fun x y =>
        LinearMap.congr_fun (congrArg Hom.toLinearMap (he.tensor M N)) (x ⊗ₜ[k] y))
      (LinearMap.ext fun c => LinearMap.congr_fun (congrArg Hom.toLinearMap he.unit) c)
    exact ⟨g, fun ψ => (act_injective fun M => (hact M).symm.trans (hg M)) ▸ hφ ψ⟩
  · rintro ⟨g, hg⟩
    let τ := conjTrans f.toCoalgHom g.toLinearMap hg
    have hτ : NatTrans.IsMonoidal τ :=
      { unit := hom_ext (act_unit g)
        tensor := fun M N => hom_ext (act_tensor g M N) }
    let _ : RightRigidCategory (FDComod k A) :=
      { rightDual := fun M => (nonempty_hasRightDual M).some }
    have := NatTrans.IsMonoidal.isIso_of_rightRigid τ
    exact ⟨asIso τ, hτ⟩

/-- Two monoidal isomorphisms from the identity functor to the same functor differ by exactly one
central point. -/
theorem existsUnique_centralPoint_comp {F : FDComod k A ⥤ FDComod k A} [F.Monoidal]
    (e e' : 𝟭 (FDComod k A) ≅ F) [NatTrans.IsMonoidal e.hom] [NatTrans.IsMonoidal e'.hom] :
    ∃! χ : {χ : A →ₐ[k] k // ∀ ψ : WithConv (A →ₗ[k] k), Commute (toConv χ.toLinearMap) ψ},
      e'.hom = (monoidalEndIdEquiv χ).1 ≫ e.hom := by
  refine ⟨monoidalEndIdEquiv.symm ⟨e'.hom ≫ e.inv, inferInstance⟩, ?_, fun χ hχ => ?_⟩
  · simp only [Equiv.apply_symm_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · apply monoidalEndIdEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext ((congrArg (· ≫ e.inv) hχ).trans (by simp)).symm

end FDComod
