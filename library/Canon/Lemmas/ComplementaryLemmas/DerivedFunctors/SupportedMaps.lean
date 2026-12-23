import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.Points
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Maps to direct images with supports

Let `j` be the inclusion of a full subgroupoid of `X` and `β : X ⥤ Y` a functor. Maps from a functor
on `Y` to the derived direct image along `β` of `j_! j^* a` are maps of functors on the subgroupoid.
If this is discrete and `a` is the indicator of a set of objects, they are functions on this set.
-/

open CategoryTheory Limits Opposite

universe w w'

noncomputable section

namespace ComplementaryLemmas.DerivedFunctors

/-- On a discrete category every family of maps is natural. -/
def homEquivOfIsDiscrete {X D : Type*} [Category* X] [IsDiscrete X] [Category* D] (p q : X ⥤ D) :
    (p ⟶ q) ≃ ∀ x, p.obj x ⟶ q.obj x where
  toFun t := t.app
  invFun t :=
    { app := t
      naturality x y f := by
        obtain rfl := IsDiscrete.eq_of_hom f
        obtain rfl : f = 𝟙 x := (IsDiscrete.subsingleton x x).elim _ _
        simp }
  left_inv _ := rfl
  right_inv _ := rfl

/-- There are uncountably many functions on an infinite set. -/
theorem uncountable_fun (ι k : Type*) [Infinite ι] [Nontrivial k] : Uncountable (ι → k) := by
  classical
  refine not_countable_iff.1 fun h => ?_
  obtain ⟨f, hf⟩ := exists_injective_nat (ι → k)
  obtain ⟨a, b, hab⟩ := exists_pair_ne k
  refine Function.cantor_injective (fun s : Set ι => Infinite.natEmbedding ι
    (f fun i => if i ∈ s then a else b)) fun s t hst => Set.ext fun i => ?_
  have h := congrFun (hf ((Infinite.natEmbedding ι).injective hst)) i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all

section Indicator

variable (k : Type w) [Field k] {X : Type*} [Category* X] [IsDiscrete X] (Z : Set X)

/-- The functor on a discrete category with value `k` on a set of objects and zero elsewhere. -/
def indicator : X ⥤ ModuleCat.{w} k where
  obj x := ModuleCat.of k (PLift (x ∈ Z) → k)
  map f := ModuleCat.ofHom (LinearMap.funLeft k k fun h => ⟨(IsDiscrete.eq_of_hom f).symm ▸ h.down⟩)

/-- Maps from a constant functor to the indicator of a set. -/
def constHomEquiv {U : Type*} [Category* U] [IsDiscrete U] (j : U ⥤ X) {b : U ⥤ ModuleCat.{w} k}
    (e : b ≅ (Functor.const U).obj (ModuleCat.of k k)) :
    (b ⟶ j ⋙ indicator k Z) ≃ ((Σ u, PLift (j.obj u ∈ Z)) → k) :=
  (e.homCongr (Iso.refl _)).trans <| (homEquivOfIsDiscrete _ _).trans <|
    (Equiv.piCongrRight fun u => ModuleCat.homEquiv.trans
      (LinearMap.ringLmapEquivSelf k k (PLift (j.obj u ∈ Z) → k)).toEquiv).trans
        (Equiv.piCurry _).symm

end Indicator

variable (k : Type w) [Field k] [∀ X : Cat.{w, w}, HasDerivedCategory.{w'} (X ⥤ ModuleCat.{w} k)]
  {U X Y : Cat.{w, w}}

/-- A functor, as an object of the derived category. -/
abbrev inDegreeZero {X : Cat.{w, w}} (a : X ⥤ ModuleCat.{w} k) : Sheaves k X :=
  (DerivedCategory.singleFunctor _ 0).obj a

/-- The restriction of a functor. -/
def restrictInDegreeZero (φ : X ⥤ Y) (a : Y ⥤ ModuleCat.{w} k) :
    (restrict k φ).obj (inDegreeZero k a) ≅ inDegreeZero k (φ ⋙ a) :=
  (((Functor.whiskeringLeft X Y (ModuleCat.{w} k)).obj φ).mapDerivedCategorySingleFunctor 0).app a

/-- Maps to the direct image of the extension by zero. -/
def supportedHomEquiv [IsGroupoid U] [IsGroupoid X] (j : U ⥤ X) [j.Full] [j.Faithful]
    [PreservesFiniteLimits (j.lan : (U ⥤ ModuleCat.{w} k) ⥤ _)] (β : X ⥤ Y)
    (b : Y ⥤ ModuleCat.{w} k) (a : X ⥤ ModuleCat.{w} k) :
    (inDegreeZero k b ⟶ (lowerStar k β).obj
      ((lowerShriek k j).obj ((restrict k j).obj (inDegreeZero k a)))) ≃ (j ⋙ β ⋙ b ⟶ j ⋙ a) :=
  have h (x : X) : Finite (Fibre j x) := @Finite.of_subsingleton _ ⟨by
    rintro ⟨u, h⟩ ⟨u', h'⟩
    obtain ⟨f, hf⟩ := j.map_surjective (inv h ≫ h')
    exact Quotient.sound ⟨f, by rw [hf, IsIso.hom_inv_id_assoc]⟩⟩
  let ψ := (lowerShriekAdj k j).leftAdjointUniq (lowerStarAdj' k j h)
  ((lowerStarAdj k β).homEquiv _ _).symm.trans <|
    ((restrictInDegreeZero k β b).homCongr (ψ.app _)).trans <|
      ((lowerStarAdj k j).homEquiv _ _).symm.trans <|
        ((restrictInDegreeZero k j _).homCongr (restrictInDegreeZero k j a)).trans <|
          (Functor.FullyFaithful.ofFullyFaithful
            (DerivedCategory.singleFunctor (U ⥤ ModuleCat.{w} k) 0)).homEquiv.symm

section Counit

variable (j : U ⥤ X) [j.Full] [j.Faithful] (hj : ∀ {u : U} {x : X}, (j.obj u ⟶ x) → j.essImage x)
  {a : X ⥤ ModuleCat.{w} k} (ha : ∀ x, ¬ j.essImage x → IsZero (a.obj x))

include hj ha in
omit [∀ X : Cat.{w, w}, HasDerivedCategory.{w'} (X ⥤ ModuleCat.{w} k)] in
/-- A functor with support in a full subcategory is the extension by zero of its restriction. -/
theorem isIso_lanAdjunction_counit : IsIso ((j.lanAdjunction (ModuleCat.{w} k)).counit.app a) := by
  let c := (j.lanAdjunction (ModuleCat.{w} k)).counit.app a
  have : IsIso (((Functor.whiskeringLeft _ _ _).obj j).map c) :=
    IsIso.of_isIso_fac_left ((j.lanAdjunction _).right_triangle_components a)
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun x => ?_
  by_cases hx : j.essImage x
  · obtain ⟨u, ⟨e⟩⟩ := hx
    exact (NatTrans.isIso_app_iff_of_iso _ e).1
      (NatIso.isIso_app_of_isIso (((Functor.whiskeringLeft _ _ _).obj j).map c) u)
  · have : IsEmpty (CostructuredArrow j x) := ⟨fun f => hx (hj f.hom)⟩
    have h₀ : IsZero ((j.lan.obj (j ⋙ a)).obj x) := ((IsZero.iff_id_eq_zero _).2
      (colimit.hom_ext fun i => isEmptyElim i)).of_iso (j.leftKanExtensionObjIsoColimit _ x)
    exact h₀.isIso (ha x hx) _

include hj ha in
/-- The same in the derived category. -/
theorem isIso_lowerShriekAdj_counit [PreservesFiniteLimits (j.lan : (U ⥤ ModuleCat.{w} k) ⥤ _)] :
    IsIso ((lowerShriekAdj k j).counit.app (inDegreeZero k a)) := by
  have := isIso_lanAdjunction_counit k j hj ha
  have := (lowerShriekAdj k j).fullyFaithfulLOfIsIsoUnit.full
  have := (lowerShriekAdj k j).fullyFaithfulLOfIsIsoUnit.faithful
  exact (lowerShriekAdj k j).isIso_counit_app_of_iso
    ((DerivedCategory.singleFunctor _ 0).mapIso
      (asIso ((j.lanAdjunction (ModuleCat.{w} k)).counit.app a)).symm ≪≫
        (j.lan.mapDerivedCategorySingleFunctor 0).symm.app (j ⋙ a))

end Counit

end ComplementaryLemmas.DerivedFunctors
