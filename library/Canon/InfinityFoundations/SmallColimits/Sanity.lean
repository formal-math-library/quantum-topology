import Canon.InfinityFoundations.SmallColimits
import Canon.InfinityCat.PresentableCategory.Sanity
import Canon.Lemmas.Quasicategory.NerveLimit
import Canon.AlgebraicTopology.Quasicategory.LimitOfDiagram.Sanity
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.SSet.ColimitCoconeNerveCat
import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Tests for small limits and colimits

A presentable infinity-category has all small colimits.  In the nerve of a preorder small
colimits are least upper bounds of small sets and small limits greatest lower bounds, so a
complete lattice has both and the ordinals of a universe have the colimits alone.  Outside the
preorders products and coproducts do not suffice: the nonempty types have all small products
and lack a pullback, and dually for their opposites.
-/

namespace InfinityCat.SmallColimitsSanity

universe w u

open CategoryTheory Simplicial SSet SSet.FoundationsSanity SSet.NerveColimit
  InfinityCat.DiscreteDiagram

/-- The notion is the cocompleteness in which presentability was first stated. -/
theorem hasSmallColimits_iff_isCocomplete (C : SSet.{u}) :
    HasSmallColimits.{w} C ↔ SSet.IsCocomplete.{w} C :=
  Iff.rfl

/-- A presentable infinity-category has all small colimits. -/
theorem hasSmallColimits_of_isPresentable {C : SSet.{u}} [C.Quasicategory]
    (h : InfinityCat.IsPresentable.{w} C) : HasSmallColimits.{w} C :=
  h.1

/-- In the nerve of a preorder: all small colimits exactly when all small sets have least upper
bounds. -/
theorem hasSmallColimits_nerve_iff (P : Type u) [Preorder P] :
    HasSmallColimits.{w} (nerve P) ↔ ∀ S : Set P, Small.{w} S → ∃ b, IsLUB S b :=
  isCocomplete_nerve_iff P

/-- In the nerve of a preorder: all small limits exactly when all small sets have greatest lower
bounds. -/
theorem hasSmallLimits_nerve_iff (P : Type u) [Preorder P] :
    HasSmallLimits.{w} (nerve P) ↔ ∀ S : Set P, Small.{w} S → ∃ b, IsGLB S b := by
  constructor
  · intro h S hS
    obtain ⟨c, hc⟩ := h (sset S) (fun _ => hS) (setDiagram S)
    exact ⟨_, range_setDiagram S ▸ (NerveLimit.isLimitCone_iff_isGLB _ c).1 hc⟩
  · intro h K hK p
    have : Small.{w} (K _⦋0⦌) := hK _
    obtain ⟨b, hb⟩ := h _ (small_range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k))
    obtain ⟨c, hc⟩ := (NerveLimit.exists_coneApex_eq_iff p (nerveEquiv.symm b)).2 fun k =>
      (Equiv.apply_symm_apply _ _).le.trans (hb.1 ⟨k, rfl⟩)
    refine ⟨c, (NerveLimit.isLimitCone_iff_isGLB p c).2 ?_⟩
    rwa [hc, Equiv.apply_symm_apply]

/-- Example: the nerve of a complete lattice has all small limits and colimits. -/
theorem hasSmallLimits_and_colimits_completeLattice (L : Type u) [CompleteLattice L] :
    HasSmallLimits.{w} (nerve L) ∧ HasSmallColimits.{w} (nerve L) :=
  ⟨(hasSmallLimits_nerve_iff L).2 fun S _ => ⟨sInf S, isGLB_sInf S⟩,
    (hasSmallColimits_nerve_iff L).2 fun S _ => ⟨sSup S, isLUB_sSup S⟩⟩

/-- Example that is not the nerve of a preorder: the category of the small types has all small
colimits. -/
theorem hasSmallColimits_nerve_type : HasSmallColimits.{u} (nerve (Type u)) :=
  hasSmallColimits_of_isPresentable PresentableCategorySanity.isPresentable_nerve_type

/-- Colimits alone: the ordinals of the first universe have all small colimits and lack the
limit of the empty diagram, a greatest ordinal. -/
theorem nerve_ordinal_colimits_not_limits :
    HasSmallColimits.{0} (nerve Ordinal.{0}) ∧ ¬ HasSmallLimits.{0} (nerve Ordinal.{0}) := by
  refine ⟨isCocomplete_nerve_ordinal, fun h => ?_⟩
  obtain ⟨b, hb⟩ := (hasSmallLimits_nerve_iff _).1 h ∅ inferInstance
  exact not_isMax b (isGLB_empty_iff.1 hb).isMax

/-- Smallness matters: relative to the next universe the ordinals lack colimits. -/
theorem not_hasSmallColimits_succ_nerve_ordinal : ¬ HasSmallColimits.{1} (nerve Ordinal.{0}) := by
  intro h
  obtain ⟨b, hb⟩ := (hasSmallColimits_nerve_iff _).1 h Set.univ inferInstance
  exact (Order.lt_succ b).not_ge (hb.1 (Set.mem_univ _))

/-- Limits alone: the reversed order of the ordinals. -/
theorem nerve_ordinal_dual_limits_not_colimits :
    HasSmallLimits.{0} (nerve Ordinal.{0}ᵒᵈ) ∧ ¬ HasSmallColimits.{0} (nerve Ordinal.{0}ᵒᵈ) := by
  constructor
  · refine (hasSmallLimits_nerve_iff _).2 fun S hS => ?_
    obtain ⟨b, hb⟩ := (hasSmallColimits_nerve_iff Ordinal.{0}).1 isCocomplete_nerve_ordinal
      (OrderDual.toDual ⁻¹' S)
      (small_of_injective (f := fun x : OrderDual.toDual ⁻¹' S => (⟨_, x.2⟩ : S))
        fun _ _ h => Subtype.ext (OrderDual.toDual.injective (congrArg Subtype.val h)))
    exact ⟨OrderDual.toDual b, hb⟩
  · intro h
    obtain ⟨b, hb⟩ := (hasSmallColimits_nerve_iff _).1 h ∅ inferInstance
    exact not_isMax (OrderDual.ofDual b) fun a _ =>
      (isLUB_empty_iff.1 hb (OrderDual.toDual a) : b ≤ OrderDual.toDual a)

/-- The natural numbers have neither: no least upper bound of all of them, no greatest lower
bound of none of them. -/
theorem nerve_nat_neither : ¬ HasSmallLimits.{0} (nerve ℕ) ∧ ¬ HasSmallColimits.{0} (nerve ℕ) := by
  refine ⟨fun h => ?_, not_isCocomplete_nerve_nat⟩
  obtain ⟨b, hb⟩ := (hasSmallLimits_nerve_iff _).1 h ∅ inferInstance
  exact Nat.not_succ_le_self b (isGLB_empty_iff.1 hb (b + 1))

section NonThin

open Limits Opposite HT.Witnesses.AlgebraicTopology.Quasicategory.FormalModuli.Basic

/-- The category of the nonempty small types. -/
abbrev NonemptyTypes : Type (w + 1) :=
  ObjectProperty.FullSubcategory fun X : Type w => Nonempty X

/-- The nerve of a small thin category is small. -/
theorem small_nerve_of_isThin {J : Type u} [SmallCategory J] [Quiver.IsThin J] [Small.{w} J]
    (n : SimplexCategoryᵒᵖ) : Small.{w} ((nerve J).obj n) :=
  small_of_injective (f := fun F : ComposableArrows J n.unop.len => F.obj) fun _ _ h =>
    CategoryTheory.Functor.ext (fun i => congrFun h i) fun _ _ _ => Subsingleton.elim _ _

/-- The two maps from a point to a set with two elements. -/
def pointMap (b : Bool) :
    (⟨PUnit.{w + 1}, ⟨PUnit.unit⟩⟩ : NonemptyTypes.{w}) ⟶ ⟨ULift.{w} Bool, ⟨⟨true⟩⟩⟩ :=
  ObjectProperty.homMk (↾fun _ => ULift.up b)

/-- Products alone are not all limits: the category of the nonempty small types has all small
products, and its nerve does not have all small limits, as two different maps from a point to a set
with two elements have no pullback in it. -/
theorem nonemptyTypes_products_and_not_hasSmallLimits :
    (∀ (ι : Type w) (F : ι → NonemptyTypes.{w}), HasLimit (Discrete.functor F)) ∧
      ¬ HasSmallLimits.{w} (nerve (AsSmall.{w + 1} NonemptyTypes.{w})) := by
  refine ⟨fun ι F => HasLimit.mk ⟨Fan.mk ⟨∀ i, (F i).obj, ⟨fun i => (F i).property.some⟩⟩
    (fun i => ObjectProperty.homMk (↾fun x => x i)), Fan.IsLimit.mk _
      (fun s => ObjectProperty.homMk (↾fun y i => (s.proj i).hom y))
      (fun s i => rfl) (fun s m hm => ObjectProperty.hom_ext _ ?_)⟩, fun h => ?_⟩
  · ext y
    funext i
    exact congrArg (fun f => f.hom y) (hm i)
  · let P : AsSmall.{w + 1} WalkingCospan ⥤ AsSmall.{w + 1} NonemptyTypes.{w} :=
      AsSmall.down ⋙ cospan (pointMap.{w} true) (pointMap.{w} false) ⋙ AsSmall.up
    have : Small.{w} (AsSmall.{w + 1} WalkingCospan) := 
      inferInstanceAs (Small.{w} (ULift WalkingCospan))
    have : Quiver.IsThin (AsSmall.{w + 1} WalkingCospan) := fun _ _ =>
      ⟨fun f g => ULift.ext _ _ (Subsingleton.elim _ _)⟩
    obtain ⟨c, -⟩ := h _ (fun n => small_nerve_of_isThin n) (nerveMap P)
    let s := coneOf c
    obtain ⟨x⟩ := (AsSmall.down.obj s.pt).property
    have hl := s.w (AsSmall.up.map WalkingCospan.Hom.inl)
    have hr := s.w (AsSmall.up.map WalkingCospan.Hom.inr)
    have := congrArg
      (fun f : s.pt ⟶ P.obj (AsSmall.up.obj WalkingCospan.one) =>
        ((AsSmall.down.map f).hom x)) (hl.trans hr.symm)
    exact Bool.noConfusion (congrArg ULift.down this)

/-- Coproducts alone are not all colimits: the opposite category has all small coproducts, and
its nerve does not have all small colimits, lacking a pushout. -/
theorem nonemptyTypesOp_coproducts_and_not_hasSmallColimits :
    (∀ (ι : Type w) (F : ι → NonemptyTypes.{w}ᵒᵖ), HasColimit (Discrete.functor F)) ∧
      ¬ HasSmallColimits.{w} (nerve (AsSmall.{w + 1} NonemptyTypes.{w}ᵒᵖ)) := by
  refine ⟨fun ι F => ?_, fun h => ?_⟩
  · have : HasProducts.{w} NonemptyTypes.{w} := fun J =>
      { has_limit := fun G =>
          @hasLimit_of_iso _ _ _ _ _ _
            (nonemptyTypes_products_and_not_hasSmallLimits.{w}.1 J fun j => G.obj ⟨j⟩)
            Discrete.natIsoFunctor.symm }
    infer_instance
  · let P : AsSmall.{w + 1} WalkingSpan ⥤ AsSmall.{w + 1} NonemptyTypes.{w}ᵒᵖ :=
      AsSmall.down ⋙ span (pointMap.{w} true).op (pointMap.{w} false).op ⋙ AsSmall.up
    have : Small.{w} (AsSmall.{w + 1} WalkingSpan) := 
      inferInstanceAs (Small.{w} (ULift WalkingSpan))
    have : Quiver.IsThin (AsSmall.{w + 1} WalkingSpan) := fun _ _ =>
      ⟨fun f g => ULift.ext _ _ (Subsingleton.elim _ _)⟩
    obtain ⟨c, -⟩ := h _ (fun n => small_nerve_of_isThin n) (nerveMap P)
    obtain ⟨a, α, -, -, hα⟩ := exists_legs_of_cocone.{w + 1, w + 1} (SSet.coconeCylinder c)
      (SSet.ι₀_coconeCylinder c) (SSet.coconeApex c) (SSet.ι₁_coconeCylinder c)
    obtain ⟨x⟩ := (AsSmall.down.obj a).unop.property
    have key : ∀ {j k : AsSmall.{w + 1} WalkingSpan} (f : j ⟶ k),
        P.map f ≫ α (nerveEquiv.symm k) = α (nerveEquiv.symm j) := by
      intro j k f
      refine Eq.trans ?_ (hα (nerve.edgeMk f))
      rw [homEquiv_map_nerveMap, nerve.homEquiv_edgeMk]
      rfl
    have hl := key (AsSmall.up.map WalkingSpan.Hom.fst)
    have hr := key (AsSmall.up.map WalkingSpan.Hom.snd)
    have := congrArg
      (fun f : P.obj (AsSmall.up.obj WalkingSpan.zero) ⟶ a =>
        ((AsSmall.down.map f).unop.hom x)) (hl.trans hr.symm)
    exact Bool.noConfusion (congrArg ULift.down this)

end NonThin

end InfinityCat.SmallColimitsSanity
