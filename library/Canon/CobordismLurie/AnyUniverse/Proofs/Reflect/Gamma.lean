import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismLurie.AnyUniverse.Proofs.Reflect.Adjoints
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.DualizableCore
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# Symmetric monoidal categories with small sets of simplices in a larger universe

A `Γ`-object of a larger universe with small sets of simplices is the lift of one of the smallest
universe, which is symmetric monoidal, complete or has duals exactly when the lift is. Full
dualizability passes to lifts, and back from them when it has a witness with small sets of
simplices.

## Main results

* `CobordismLurie.AnyUniverse.exists_iso_liftGamma`
* `CobordismLurie.AnyUniverse.isSymmetricMonoidalComplete_liftGamma_iff`
* `CobordismLurie.AnyUniverse.hasDuals_liftGamma_iff`
* `CobordismLurie.AnyUniverse.isFullyDualizable_of_small_witness`
-/

universe u w

open CategoryTheory Simplicial Opposite Limits HigherCat

noncomputable section

namespace CobordismLurie.AnyUniverse

variable {n : ℕ}

/-- Lifting `Γ`-objects to a larger universe is fully faithful. -/
def liftGammaFullyFaithful :
    ((Functor.whiskeringRight SegalGamma _ _).obj
      ((Functor.whiskeringRight (Fin n → SimplexCategory)ᵒᵖ _ _).obj
        SSet.uliftFunctor.{u, 0})).FullyFaithful :=
  ((uliftFunctorFullyFaithful.{u}).whiskeringRight _).whiskeringRight _

/-- Lifting to a larger universe keeps small limits. -/
instance preservesLimits_sSetUliftFunctor :
    PreservesLimitsOfSize.{0, 0} SSet.uliftFunctor.{u, 0} :=
  inferInstanceAs (PreservesLimitsOfSize.{0, 0}
    ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj CategoryTheory.uliftFunctor.{u, 0}))

/-- A `Γ`-object with small sets of simplices is a lifted one. -/
theorem exists_iso_liftGamma (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (hC : ∀ m k l, Small.{0} (((C.obj m).obj k).obj l)) :
    ∃ Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, Nonempty (liftGamma.{u} Z ≅ C) := by
  obtain ⟨Z₀, ⟨e⟩⟩ := exists_iso_comp_uliftFunctor (Functor.uncurry.obj C)
    fun c l ↦ hC c.1 c.2 l
  refine ⟨Functor.curry.obj Z₀, ⟨?_⟩⟩
  unfold liftGamma
  exact NatIso.ofComponents
    (fun m ↦ NatIso.ofComponents (fun k ↦ e.app (m, k)) fun {k k'} f ↦ by
      have h := e.hom.naturality (X := (m, k)) (Y := (m, k')) (𝟙 m, f)
      simpa using h)
    fun {m m'} f ↦ by
      ext k : 2
      have h := e.hom.naturality (X := (m, k)) (Y := (m', k)) (f, 𝟙 k)
      simpa using h

section Iso

variable {A B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (e : A ≅ B)

include e

/-- The Segal maps of isomorphic `Γ`-objects are weak equivalences together. -/
theorem isSymmetricMonoidal_of_iso (h : IsSymmetricMonoidal A) : IsSymmetricMonoidal B := by
  refine ⟨fun m ↦ (h.1 m).of_iso (e.app m), fun m k ↦ ?_⟩
  let P := Limits.Pi.map (f := fun _ : Fin m ↦ (A.obj (1 : ℕ)).obj k)
    (g := fun _ : Fin m ↦ (B.obj (1 : ℕ)).obj k) fun _ ↦ (e.hom.app (1 : ℕ)).app k
  let q : (A.obj m).obj k ⟶ (B.obj m).obj k := (e.hom.app m).app k
  have hq : q ≫ Pi.lift (fun β : Fin m ↦ (B.map (SegalGamma.segalMorphism m β)).app k) =
      Pi.lift (fun β : Fin m ↦ (A.map (SegalGamma.segalMorphism m β)).app k) ≫ P := by
    refine Pi.hom_ext _ _ fun β ↦ ?_
    simp only [P, q, Category.assoc, Pi.lift_π, Limits.Pi.map_π, Pi.lift_π_assoc]
    exact (congr_app (e.hom.naturality (SegalGamma.segalMorphism m β)) k).symm
  exact IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso q)
    (hq ▸ (h.2 m k).comp (isWeakEquivalence_of_isIso P))

/-- A `Γ`-object isomorphic to a symmetric monoidal complete one is one. -/
theorem isSymmetricMonoidalComplete_of_iso (h : IsSymmetricMonoidalComplete A) :
    IsSymmetricMonoidalComplete B :=
  ⟨isSymmetricMonoidal_of_iso e h.1, fun m ↦ (h.2 m).of_iso (e.app m)⟩

/-- Duals pass to isomorphic `Γ`-objects. -/
theorem hasDuals_of_iso (h : HasDuals A) : HasDuals B :=
  ⟨admitsAdjoints_of_iso ((deloopingSpaceFunctor n).mapIso e) h.1,
    fun j hj hjn ↦ admitsAdjoints_of_iso (e.app (1 : ℕ)) (h.2 j hj hjn)⟩

end Iso

section Lift

variable {Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- The Segal map of a lift is the lifted Segal map followed by the comparison of products. -/
theorem map_piLift_segalMorphism (m : ℕ) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.uliftFunctor.{u, 0}.map
        (Pi.lift fun β : Fin m ↦ (Z.map (SegalGamma.segalMorphism m β)).app k) ≫
      piComparison SSet.uliftFunctor.{u, 0} (fun _ : Fin m ↦ (Z.obj (1 : ℕ)).obj k) =
    Pi.lift fun β : Fin m ↦ ((liftGamma.{u} Z).map (SegalGamma.segalMorphism m β)).app k :=
  map_lift_piComparison _ _ _ _

/-- The lift keeps symmetric monoidal objects. -/
theorem isSymmetricMonoidal_liftGamma (h : IsSymmetricMonoidal Z) :
    IsSymmetricMonoidal (liftGamma.{u} Z) := by
  refine ⟨fun m ↦ isNFoldSegal_uliftFunctor (h.1 m), fun m k ↦ ?_⟩
  rw [← map_piLift_segalMorphism]
  exact (CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map (h.2 m k)).comp
    (isWeakEquivalence_of_isIso
      (piComparison SSet.uliftFunctor.{u, 0} (fun _ : Fin m ↦ (Z.obj (1 : ℕ)).obj k)))

/-- The lift reflects symmetric monoidal objects. -/
theorem isSymmetricMonoidal_of_liftGamma (h : IsSymmetricMonoidal (liftGamma.{u} Z)) :
    IsSymmetricMonoidal Z := by
  refine ⟨fun m ↦ isNFoldSegal_of_uliftFunctor.{u} (h.1 m), fun m k ↦ ?_⟩
  refine isWeakEquivalence_of_uliftFunctor_map.{u}
    (IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso
      (piComparison SSet.uliftFunctor.{u, 0} (fun _ : Fin m ↦ (Z.obj (1 : ℕ)).obj k))) ?_)
  rw [map_piLift_segalMorphism]
  exact h.2 m k

/-- A small `Γ`-object is symmetric monoidal complete exactly when its lift is. -/
theorem isSymmetricMonoidalComplete_liftGamma_iff :
    IsSymmetricMonoidalComplete (liftGamma.{u} Z) ↔ IsSymmetricMonoidalComplete Z :=
  ⟨fun h ↦ ⟨isSymmetricMonoidal_of_liftGamma h.1,
      fun m ↦ isCompleteNFoldSegal_of_uliftFunctor.{u} (h.2 m)⟩,
    fun h ↦
      ⟨isSymmetricMonoidal_liftGamma h.1, fun m ↦ isCompleteNFoldSegal_uliftFunctor (h.2 m)⟩⟩

/-- A small `Γ`-object has duals exactly when its lift has. -/
theorem hasDuals_liftGamma_iff : HasDuals (liftGamma.{u} Z) ↔ HasDuals Z :=
  ⟨fun h ↦ ⟨admitsAdjoints_of_uliftFunctor h.1,
      fun j hj hjn ↦ admitsAdjoints_of_uliftFunctor (h.2 j hj hjn)⟩,
    fun h ↦ ⟨admitsAdjoints_uliftFunctor h.1,
      fun j hj hjn ↦ admitsAdjoints_uliftFunctor (h.2 j hj hjn)⟩⟩

/-- A symmetric monoidal complete `Γ`-object with small sets of simplices is the lift of a
symmetric monoidal complete one, which has duals if it has. -/
theorem exists_target_iso_liftGamma (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (hC : ∀ m k l, Small.{0} (((C.obj m).obj k).obj l)) (h : IsSymmetricMonoidalComplete C) :
    ∃ Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, Nonempty (liftGamma.{u} Z ≅ C) ∧
      IsSymmetricMonoidalComplete Z ∧ (HasDuals C → HasDuals Z) := by
  obtain ⟨Z, ⟨e⟩⟩ := exists_iso_liftGamma C hC
  exact ⟨Z, ⟨e⟩,
    isSymmetricMonoidalComplete_liftGamma_iff.1 (isSymmetricMonoidalComplete_of_iso e.symm h),
    fun hd ↦ hasDuals_liftGamma_iff.1 (hasDuals_of_iso e.symm hd)⟩

end Lift

section FullyDualizable

/-- The object that a natural map of `Γ`-objects assigns to an object. -/
abbrev gammaObjMap {A B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (G : A ⟶ B)
    (x : (A.obj (1 : ℕ)).Obj) : (B.obj (1 : ℕ)).Obj :=
  ((G.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) x

variable {Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- Objects of a small complete target are equivalent exactly when they are after lifting. -/
theorem isEquivalentObj_liftGamma_iff (hZ : IsCompleteNFoldSegal (Z.obj (1 : ℕ)))
    (x y : (Z.obj (1 : ℕ)).Obj) :
    IsEquivalentObj ((liftGamma.{u} Z).obj (1 : ℕ)) (ULift.up x) (ULift.up y) ↔
      IsEquivalentObj (Z.obj (1 : ℕ)) x y :=
  (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_uliftFunctor hZ) _ _).trans
    (Iff.trans ⟨fun h ↦ (bijective_uliftπ₀.{u} _).1 (a₁ := SSet.π₀.mk x) (a₂ := SSet.π₀.mk y) h,
      congrArg (uliftπ₀.{u} (K := (Z.obj (1 : ℕ)).core))⟩
      (isEquivalentObj_iff_of_isCompleteNFoldSegal hZ x y).symm)

/-- The lift keeps full dualizability. -/
theorem isFullyDualizable_liftGamma (hZ : IsSymmetricMonoidalComplete Z)
    {x : (Z.obj (1 : ℕ)).Obj} (h : IsFullyDualizable Z x) :
    IsFullyDualizable (liftGamma.{u} Z) (ULift.up x) := by
  obtain ⟨D, F, d, hD, hd, he⟩ := h
  exact ⟨liftGamma.{u} D, Functor.whiskerRight F _, ULift.up d,
    isSymmetricMonoidal_liftGamma hD, hasDuals_liftGamma_iff.2 hd,
    (isEquivalentObj_liftGamma_iff (hZ.2 _) _ _).2 he⟩

/-- **The lift reflects full dualizability with a small witness**: an object of a small target is
fully dualizable when its lift is the image, up to equivalence, of an object of a symmetric
monoidal `Γ`-object, complete or not, with duals and small sets of simplices. -/
theorem isFullyDualizable_of_small_witness (hZ : IsSymmetricMonoidalComplete Z)
    {x : (Z.obj (1 : ℕ)).Obj} (D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (hDs : ∀ m k l, Small.{0} (((D.obj m).obj k).obj l)) (hD : IsSymmetricMonoidal D)
    (hd : HasDuals D) (F : D ⟶ liftGamma.{u} Z) (d : (D.obj (1 : ℕ)).Obj)
    (he : IsEquivalentObj ((liftGamma.{u} Z).obj (1 : ℕ)) (gammaObjMap F d) (ULift.up x)) :
    IsFullyDualizable Z x := by
  obtain ⟨D₀, ⟨e⟩⟩ := exists_iso_liftGamma D hDs
  have hD₀ := isSymmetricMonoidal_of_liftGamma.{u} (isSymmetricMonoidal_of_iso e.symm hD)
  obtain ⟨F₀, hF₀⟩ := (liftGammaFullyFaithful.{u} (n := n)).map_surjective (e.hom ≫ F)
  let d₀ : (D₀.obj (1 : ℕ)).Obj := (gammaObjMap e.inv d).down
  refine ⟨D₀, F₀, d₀, hD₀, hasDuals_liftGamma_iff.1 (hasDuals_of_iso e.symm hd),
    (isEquivalentObj_liftGamma_iff (hZ.2 _) _ _).1 ?_⟩
  have h : (ULift.up (gammaObjMap F₀ d₀) : ((liftGamma.{u} Z).obj (1 : ℕ)).Obj) =
      gammaObjMap F d := by
    refine Eq.trans (b := gammaObjMap (e.hom ≫ F) (gammaObjMap e.inv d)) ?_ ?_
    · exact (congrArg (fun G ↦ gammaObjMap G (gammaObjMap e.inv d)) hF₀ :)
    · change gammaObjMap (e.inv ≫ e.hom ≫ F) d = gammaObjMap F d
      rw [Iso.inv_hom_id_assoc]
  exact h.symm ▸ he

/-- A map into the space of objects of a lift whose vertices have small witnesses of full
dualizability factors through the lifted space of fully dualizable objects. -/
theorem exists_fac_fullyDualizableCore (hZ : IsSymmetricMonoidalComplete Z) {K : SSet.{u}}
    (τ : K ⟶ SSet.uliftFunctor.{u, 0}.obj (Z.obj (1 : ℕ)).core)
    (h : ∀ v : K _⦋0⦌, IsFullyDualizable Z (τ.app (op ⦋0⦌) v).down) :
    ∃ τ' : K ⟶ SSet.uliftFunctor.{u, 0}.obj (fullyDualizableCore Z hZ : SSet.{0}),
      τ' ≫ SSet.uliftFunctor.{u, 0}.map (fullyDualizableCore Z hZ).ι = τ := by
  refine ⟨{ app := fun l ↦ ↾fun a ↦ ULift.up ⟨(τ.app l a).down, fun v ↦ ?_⟩
            naturality := fun l l' f ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_ }, rfl⟩
  · have hn := congrArg ULift.down (NatTrans.naturality_apply τ v.op a)
    convert h (K.map v.op a) using 1
    exact iff_of_eq (congrArg (IsFullyDualizable Z) hn.symm)
  · exact ULift.ext _ _ (Subtype.ext (congrArg ULift.down (NatTrans.naturality_apply τ f a)))

end FullyDualizable

end CobordismLurie.AnyUniverse

end
