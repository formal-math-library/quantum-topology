import Canon.Bridge.Proofs.HigherCat.Morita.Fibrant
import Canon.HigherFusion.Condensation.Free
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ClosedComponents
import Canon.Lemmas.HigherFusion.Condensation.FullSubComplete

/-!
# Full subobjects as unions of components

A full subobject is the space formed by the components all whose objects lie in given ones. A
levelwise weak equivalence of diagrams of Kan complexes restricts to one between the full
subobjects on corresponding components.

## Main results

* `HigherFusion.Condensation.isWeakEquivalence_fullSubMap_of_kanComplex`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HomotopicalAlgebra
  SSet.modelCategoryQuillen
open Canon.MultiSimplicialSpace (ClosedComponents)

namespace HigherFusion.Condensation

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n}

/-- The components all whose objects lie in `S`, as components closed under restriction. -/
def fullSubComponents (X : NUpleSimplicialSpace.{u} n)
    (S : Set (SSet.π₀ (X.obj (op (zeroIndex n))))) : ClosedComponents X :=
  ClosedComponents.ofShapes (A := PUnit.{1}) (fun _ => zeroIndex n) fun _ => S

/-- The full subobject consists of these components. -/
theorem mem_fullSubLevel_iff {S : Set (SSet.π₀ (X.obj (op (zeroIndex n))))}
    {K : Fin n → SimplexCategory} {L : SimplexCategoryᵒᵖ} {x : (X.obj (op K)).obj L} :
    x ∈ (fullSubLevel X S K).obj L ↔
      x ∈ (Canon.componentsSubcomplex (X.obj (op K))
        ((fullSubComponents X S).carrier K)).obj L := by
  refine ⟨fun h i _ v => ?_, fun h v i => ?_⟩
  · rw [SSet.mapπ₀_mk, NatTrans.naturality_apply (X.map v.op)]
    exact h v i
  · have h' := h i PUnit.unit v
    rw [SSet.mapπ₀_mk, NatTrans.naturality_apply (X.map v.op)] at h'
    exact h'

/-- The comparison of the full subobject with the space formed by these components. -/
def toFullSubComponents (X : NUpleSimplicialSpace.{u} n)
    (S : Set (SSet.π₀ (X.obj (op (zeroIndex n))))) :
    fullSub X S ⟶ (fullSubComponents X S).space where
  app _ :=
    { app := fun _ => ↾fun x => ⟨x.1, mem_fullSubLevel_iff.1 x.2⟩
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

instance isIso_toFullSubComponents_app (S : Set (SSet.π₀ (X.obj (op (zeroIndex n)))))
    (K : (Fin n → SimplexCategory)ᵒᵖ) : IsIso ((toFullSubComponents X S).app K) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun L => (isIso_iff_bijective _).2
    ⟨fun x y h => Subtype.ext (congrArg (fun z => z.1) h),
      fun x => ⟨⟨x.1, mem_fullSubLevel_iff.2 x.2⟩, rfl⟩⟩

/-- A full subobject of a diagram of Kan complexes is one. -/
theorem kanComplex_fullSub (kX : ∀ K, SSet.KanComplex (X.obj K))
    (S : Set (SSet.π₀ (X.obj (op (zeroIndex n))))) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((fullSub X S).obj K) :=
  have := kX K
  have := Canon.fibration_componentsSubcomplex_ι (X.obj K)
    ((fullSubComponents X S).carrier K.unop)
  have : SSet.KanComplex (Canon.componentsSubcomplex (X.obj K)
      ((fullSubComponents X S).carrier K.unop) : SSet.{u}) := isFibrant_of_fibration
    (Canon.componentsSubcomplex (X.obj K) ((fullSubComponents X S).carrier K.unop)).ι
  have : SSet.KanComplex ((fullSubComponents X S).space.obj K) := this
  Canon.kanComplex_of_iso (asIso ((toFullSubComponents X S).app K)).symm

/-- A levelwise weak equivalence restricts to one between the full subobjects on corresponding
components. -/
theorem isWeakEquivalence_fullSubMap_of_kanComplex (g : X ⟶ Y) (kX : ∀ K, SSet.KanComplex (X.obj K))
    (kY : ∀ K, SSet.KanComplex (Y.obj K)) (hg : ∀ K, IsWeakEquivalence (g.app K))
    {S : Set (SSet.π₀ (X.obj (op (zeroIndex n))))} {T : Set (SSet.π₀ (Y.obj (op (zeroIndex n))))}
    (hS : ∀ c, c ∈ S ↔ SSet.mapπ₀ (g.app (op (zeroIndex n))) c ∈ T)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((fullSubMap g fun _ hx => (hS _).1 hx).app K : (fullSub X S).obj K ⟶ _) := by
  have := kX K
  have := kY K
  have nat (θ : zeroIndex n ⟶ K.unop) (c : SSet.π₀ (X.obj K)) :
      SSet.mapπ₀ (Y.map θ.op) (SSet.mapπ₀ (g.app K) c) =
        SSet.mapπ₀ (g.app (op (zeroIndex n))) (SSet.mapπ₀ (X.map θ.op) c) := by
    rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, g.naturality]
  have hc (c : SSet.π₀ (X.obj K)) : c ∈ (fullSubComponents X S).carrier K.unop ↔
      SSet.mapπ₀ (g.app K) c ∈ (fullSubComponents Y T).carrier K.unop :=
    ⟨fun h a θ => (nat θ c).symm ▸ (hS _).1 (h a θ), fun h a θ => (hS _).2 (nat θ c ▸ h a θ)⟩
  let a : (fullSubComponents X S).space.obj K ⟶ (fullSubComponents Y T).space.obj K :=
    Canon.componentsLift _ (((fullSubComponents X S).ι.app K) ≫ g.app K) fun x => by
      have h := (hc _).1 (Canon.π₀_mk_mem_of_componentsSubcomplex _ x)
      rwa [SSet.mapπ₀_mk] at h
  have ha : IsWeakEquivalence a := (Bridge.isWeakEquivalence_iff a).1
    (Canon.isWeakEquivalence_componentsLift ((Bridge.isWeakEquivalence_iff _).2 (hg K)) hc
      (Canon.componentsLift_ι _ _ _))
  have e : (fullSubMap g fun _ hx => (hS _).1 hx).app K ≫ (toFullSubComponents Y T).app K =
      (toFullSubComponents X S).app K ≫ a := by
    ext L x
    rfl
  refine IsWeakEquivalence.of_comp_right (g := (toFullSubComponents Y T).app K)
    (isWeakEquivalence_of_isIso _) ?_
  rw [e]
  exact (isWeakEquivalence_of_isIso _).comp ha

end HigherFusion.Condensation
