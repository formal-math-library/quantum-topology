import Canon.Lemmas.EtaleDuality.Engine.AffineGenerators
import Canon.Lemmas.EtaleDuality.Engine.AffinePush
import Canon.Lemmas.EtaleDuality.Engine.UnitResolution
import Canon.Lemmas.StatementNotions.EtaleCohomology.GenericFibre
import Canon.Lemmas.StatementNotions.EtaleCohomology.PushAcyclic
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

/-!
# Vanishing of higher direct images

Let `C` be an algebra over `A`, and `ℓ` a prime that is invertible in `A`. The higher direct images
of the sheaf of the maps to the units along `Spec C ⟶ Spec A` vanish in the degrees where the
torsion complexes have no cohomology on `B ⊗ C`, for the strict localisations `B` of `A`.

## Main results

* `EtaleDuality.ext_pull_freeSheaf_eq_zero`: sheaves with natural retractions have no higher direct
  images.
* `EtaleDuality.isPushAcyclic_unitSheaf`: the vanishing of higher direct images.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TensorProduct StatementNotions.EtaleCohomology

noncomputable section

/-- The values of a flasque complex on the base changes of algebras. -/
def StatementNotions.EtaleCohomology.FlasqueComplex.tensorRight {A : Type u} [CommRing A]
    (J : FlasqueComplex.{u, u} A) (C : Type u) [CommRing C] [Algebra A C] :
    FlasqueComplex.{u, u} A where
  X n := MonoidalCategory.tensorRight (.of A C) ⋙ J.X n
  differential n := Functor.whiskerLeft _ (J.differential n)
  differential_comp n := by
    rw [← Functor.whiskerLeft_comp, J.differential_comp]
    rfl
  isFlasque n := (J.isFlasque n).tensorRight _

namespace EtaleDuality

open AffineEtale

variable {κ : Type u} [CommRing κ]

instance (Z : Scheme.{u}) :
    (Scheme.AffineEtale.sheafEquiv Z (ModuleCat.{u} κ)).inverse.Additive where

instance (Z : Scheme.{u}) : (Scheme.AffineEtale.sheafEquiv Z (ModuleCat.{u} κ)).functor.Additive :=
  have : (Scheme.AffineEtale.sheafEquiv Z (ModuleCat.{u} κ)).symm.functor.Additive :=
    inferInstanceAs (Scheme.AffineEtale.sheafEquiv Z (ModuleCat.{u} κ)).inverse.Additive
  (Scheme.AffineEtale.sheafEquiv Z (ModuleCat.{u} κ)).symm.inverse_additive

variable {A C : Type u} [CommRing A] [CommRing C] [Algebra A C]

/-- Sheaves with natural retractions have no higher direct images along a morphism of affine
schemes. -/
theorem ext_pull_freeSheaf_eq_zero (V : (Spec (.of A)).AffineEtale)
    {F : Sheaf (Scheme.AffineEtale.topology (Spec (.of C))) (ModuleCat.{u} κ)}
    (hF : HasRetractions etaleCovers F.obj) {n : ℕ}
    (x : Abelian.Ext.{u} ((EtaleSheaf.pull κ (specMap A C)).obj
      (freeSheaf κ ((Scheme.AffineEtale.Spec (Spec (.of A))).obj V)))
      ((Scheme.AffineEtale.sheafEquiv _ _).functor.obj F) (n + 1)) : x = 0 := by
  let e := Scheme.AffineEtale.sheafEquiv (Spec (.of C)) (ModuleCat.{u} κ)
  let adj := EtaleSheaf.pullPushAdj κ (specMap A C)
  let α := affinePushIso A C κ
  refine ext_eq_zero (enoughCovers_etaleCovers _ κ) e.functor (fun {G H} g hg f ↦ ?_) hF x
  let s := (adj.homEquiv _ _ f).hom.app _ (freeSection _)
  obtain ⟨t, ht⟩ := hg _ ((α.hom.app H).app (op V) s)
  let t' : ((EtaleSheaf.push κ (specMap A C)).obj (e.functor.obj G)).obj.obj
    (op ((Scheme.AffineEtale.Spec _).obj V)) := (α.inv.app G).app (op V) t
  refine ⟨(adj.homEquiv _ _).symm (sectionHom t'), (adj.homEquiv _ _).injective ?_⟩
  rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
  refine freeSheaf_hom_ext ?_
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (α.inv.naturality g) (op V)) t
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (α.hom_inv_id_app H) (op V)) s
  have h₃ : (sectionHom t').hom.app _ (freeSection _) = t' := sectionHom_app_freeSection t'
  refine (congrArg (((EtaleSheaf.push κ (specMap A C)).map (e.functor.map g)).hom.app _)
    h₃).trans (h₁.symm.trans (Eq.trans ?_ h₂))
  exact congrArg ((α.inv.app H).app (op V)) ht

variable (κ)

section Flasque

variable (J : FlasqueComplex.{u, u} A) (C)

/-- The direct images of the sheaves of a flasque complex. -/
def pushFlasqueIso (n : ℕ) : (Scheme.AffineEtale.sheafEquiv _ _).inverse.obj
    ((EtaleSheaf.push κ (specMap A C)).obj ((Scheme.AffineEtale.sheafEquiv _ _).functor.obj
      (flasqueSheaf (specMap A C) κ J n))) ≅
        flasqueSheaf (𝟙 (Spec (.of A))) κ (J.tensorRight C) n :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso ((affinePushIso A C κ).app _ ≪≫
    Functor.isoWhiskerRight (functionsIso A C) (J.X n ⋙ homFunctor κ))

theorem map_flasqueDifferential_comp_pushFlasqueIso (n : ℕ) :
    (Scheme.AffineEtale.sheafEquiv _ _).inverse.map ((EtaleSheaf.push κ (specMap A C)).map
      ((Scheme.AffineEtale.sheafEquiv _ _).functor.map
        (flasqueDifferential (specMap A C) κ J n))) ≫ (pushFlasqueIso κ C J (n + 1)).hom =
      (pushFlasqueIso κ C J n).hom ≫
        flasqueDifferential (𝟙 (Spec (.of A))) κ (J.tensorRight C) n := by
  refine Sheaf.hom_ext ?_
  have h₁ := (affinePushIso A C κ).hom.naturality (flasqueDifferential (specMap A C) κ J n)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) (NatTrans.ext (funext fun V ↦ ?_))
  exact ((homFunctor κ).map_comp _ _).symm.trans ((congrArg (homFunctor κ).map
    ((J.differential n).naturality ((functionsIso A C).hom.app V)).symm).trans
      ((homFunctor κ).map_comp _ _))

end Flasque

variable {ℓ : ℕ} [Fact ℓ.Prime] [Finite κ] [Algebra (ZMod ℓ) κ]

/-- The direct images of the sheaves of a flasque complex form an exact sequence in the degrees
where the torsion complex has no cohomology on the base changes to strict localisations. -/
theorem exact_push_flasqueDifferential (J : FlasqueComplex.{u, u} A) {n : ℕ}
    (h : ∀ (B : Type u) [CommRing B] [Algebra A B], IsStrictLocalization A B →
      ∀ x : J.obj (n + 1) (B ⊗[A] C), ℓ • x = 0 → J.d (n + 1) _ x = 0 →
        J.IsTorsionBoundary ℓ (n + 1) x) :
    (((ShortComplex.mk _ _ (flasqueDifferential_comp (specMap A C) κ J n)).map
      (Scheme.AffineEtale.sheafEquiv _ _).functor).map
        (EtaleSheaf.push κ (specMap A C))).Exact := by
  let e := Scheme.AffineEtale.sheafEquiv (Spec (.of A)) (ModuleCat.{u} κ)
  rw [← ShortComplex.exact_map_iff_of_faithful _ e.inverse]
  refine ShortComplex.exact_of_iso (ShortComplex.isoMk (pushFlasqueIso κ C J n)
    (pushFlasqueIso κ C J (n + 1)) (pushFlasqueIso κ C J (n + 2))
    (map_flasqueDifferential_comp_pushFlasqueIso κ C J n).symm
    (map_flasqueDifferential_comp_pushFlasqueIso κ C J (n + 1)).symm).symm
    (exact_flasqueDifferential (ℓ := ℓ) (𝟙 _) (J.tensorRight C) κ fun U B _ _ _ _ hB x hx hx' ↦ ?_)
  let := functionAlgebra (𝟙 _) U
  have := etale_functionAlgebra U
  exact h B (.of_etale A hB) x hx hx'

/-- **Vanishing of higher direct images.** The higher direct images of the sheaf of the maps to the
units along `Spec C ⟶ Spec A` vanish in the degrees after `d`, if the torsion complex has no
cohomology there on `B ⊗ C`, for the strict localisations `B` of `A`. -/
theorem isPushAcyclic_unitSheaf (hA : IsUnit (ℓ : A)) (J : UnitsResolution.{u, u} A) {d : ℕ}
    (h : ∀ (n : ℕ) (B : Type u) [CommRing B] [Algebra A B], IsStrictLocalization A B →
      ∀ x : J.obj (n + d + 1) (B ⊗[A] C), ℓ • x = 0 → J.d (n + d + 1) _ x = 0 →
        J.IsTorsionBoundary ℓ (n + d + 1) x) :
    IsPushAcyclic (EtaleSheaf.pull κ (specMap A C)) (affineFreeSheaves κ _) d
      (unitSheaf κ (Spec (.of C))) := by
  let e := Scheme.AffineEtale.sheafEquiv (Spec (.of C)) (ModuleCat.{u} κ)
  let K := (affineResolution (specMap A C) κ J hA).map e.functor
  refine (isPushAcyclic_of_exact (EtaleSheaf.pullPushAdj κ (specMap A C))
    liftsLocally_affineFreeSheaves K ?_ fun n ↦ ?_).of_iso (e.counitIso.app _)
  · rintro _ ⟨V⟩ m n x
    exact ext_pull_freeSheaf_eq_zero V (hasRetractions_flasqueSheaf _ κ J.toFlasqueComplex m) x
  · exact exact_push_flasqueDifferential κ J.toFlasqueComplex (h n)

end EtaleDuality
