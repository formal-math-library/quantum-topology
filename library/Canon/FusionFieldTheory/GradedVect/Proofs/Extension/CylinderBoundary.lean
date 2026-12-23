/-
Boundaries moved along levelwise weak equivalences of diagrams of curves.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.HeadedLift
import Canon.FusionFieldTheory.Proofs.Extension.RowCells
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Boundaries on equivalent diagrams of curves

Boundaries with head at a point and tail a theory on a diagram of curves extend to the mapping
cylinder of a levelwise weak equivalence out of it, the theory first and the boundaries over it
then. So they are joined to the restriction of boundaries on the other diagram by boundaries on
the cylinder, all three strict for their theories.

## Main results

* `FusionFieldTheory.Extension.exists_cylinder_boundary`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits HigherCat
open CobordismLow
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels joinIndex joinRight)
open FusionFieldTheory.CircleValue (headRestrict tailRestrict pointFrom)

noncomputable section

namespace FusionFieldTheory.Extension

variable {F L : Local.Diagram 1}

/-- The ends of a cylinder. -/
def cylinderEnd (F : Local.Diagram 1) (v : Fin 2) : F ⟶ F ⋙ tensorRight (Δ[1] : SSet.{0}) where
  app _ := ![SSet.ι₀, SSet.ι₁] v
  naturality d d' a := by
    fin_cases v <;> exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

/-- A levelwise weak equivalence factors up to a cylinder through trivial cofibrations. -/
theorem exists_mappingCylinder (q : F ⟶ L) (hq : Canon.IsLevelwiseWeakEquivalence q) :
    ∃ (G : Local.Diagram 1) (H : F ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ G) (j : L ⟶ G),
      cylinderEnd F 1 ≫ H = q ≫ j ∧ Mono (cylinderEnd F 0 ≫ H) ∧
        Canon.IsLevelwiseWeakEquivalence (cylinderEnd F 0 ≫ H) := by
  let H := pushout.inl (cylinderEnd F 1) q
  let j := pushout.inr (cylinderEnd F 1) q
  have hp : ∀ d, IsPushout ((cylinderEnd F 1).app d) (q.app d) (H.app d) (j.app d) := fun d ↦
    (IsPushout.of_hasPushout (cylinderEnd F 1) q).map ((evaluation _ SSet.{0}).obj d)
  refine ⟨_, H, j, pushout.condition, ?_, fun d ↦ ?_⟩
  · classical
    have : ∀ d, Mono ((cylinderEnd F 0 ≫ H).app d) := fun d ↦ by
      have : ∀ l, Mono (((cylinderEnd F 0 ≫ H).app d).app l) := fun l ↦ by
        rw [mono_iff_injective]
        intro x y h
        let s : ((F ⋙ tensorRight (Δ[1] : SSet.{0})).obj d).obj l ⟶
            Option ((F.obj d).obj l) :=
          ↾fun p ↦ if ∃ k, SSet.stdSimplex.asOrderHom p.2 k = 1 then none else some p.1
        have hs : ((cylinderEnd F 1).app d).app l ≫ s = (q.app d).app l ≫ ↾fun _ ↦ none :=
          ConcreteCategory.hom_ext _ _ fun z ↦ if_pos ⟨0, rfl⟩
        have hd := (hp d).map ((evaluation SimplexCategoryᵒᵖ (Type 0)).obj l)
        have hx : ∀ z, hd.desc s (↾fun _ ↦ none) hs
            (((cylinderEnd F 0 ≫ H).app d).app l z) = some z := fun z ↦
          (ConcreteCategory.congr_hom (hd.inl_desc s _ hs) _).trans
            (if_neg fun ⟨_, hk⟩ ↦ Fin.zero_ne_one hk)
        exact Option.some_injective _ ((hx x).symm.trans ((congrArg _ h).trans (hx y)))
      exact NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  · have h₁ : Mono ((cylinderEnd F 1).app d) :=
      have : IsSplitMono ((cylinderEnd F 1).app d) := ⟨⟨⟨fst _ _, SSet.ι₁_fst _⟩⟩⟩
      inferInstance
    have hj : Canon.IsWeakEquivalence (j.app d) :=
      Canon.IsWeakEquivalence.of_isPushout (hp d).flip (Canon.isWeakEquivalence_ι _).2
    have hH : Canon.IsWeakEquivalence (H.app d) :=
      (Canon.IsWeakEquivalence.comp_iff_right (Canon.isWeakEquivalence_ι _).2).1
        ((hp d).w ▸ (hq d).comp hj)
    exact (Canon.isWeakEquivalence_ι _).1.comp hH

/-- **Boundaries move along levelwise weak equivalences**: boundaries with head at `z₀` and tail
`φ` are one end of boundaries on the cylinder whose other end is the restriction of boundaries on
the other diagram, all with head at `z₀` and tails theories. -/
theorem exists_cylinder_boundary {M : Local.Diagram 2} (hM : Canon.IsInjectivelyFibrant M)
    (z₀ : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶ onLevels colLevels ⋙ M)
    (q : F ⟶ L) (hq : Canon.IsLevelwiseWeakEquivalence q) (φ : forgetLast ⋙ F ⟶ M)
    (W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M)
    (hh : W ≫ headRestrict M = pointFrom _ ≫ z₀)
    (ht : W ≫ tailRestrict M = Functor.whiskerRight joinRight F ≫ φ) :
    ∃ (φ' : forgetLast ⋙ F ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ M)
      (W' : joinIndex ⋙ F ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ M)
      (φ₁ : forgetLast ⋙ L ⟶ M) (W₁ : joinIndex ⋙ L ⟶ onLevels shiftLevels ⋙ M),
      W' ≫ headRestrict M = pointFrom _ ≫ z₀ ∧
      W' ≫ tailRestrict M =
        Functor.whiskerRight joinRight (F ⋙ tensorRight (Δ[1] : SSet.{0})) ≫ φ' ∧
      W₁ ≫ headRestrict M = pointFrom _ ≫ z₀ ∧
      W₁ ≫ tailRestrict M = Functor.whiskerRight joinRight L ≫ φ₁ ∧
      Functor.whiskerLeft forgetLast (cylinderEnd F 0) ≫ φ' = φ ∧
      Functor.whiskerLeft joinIndex (cylinderEnd F 0) ≫ W' = W ∧
      Functor.whiskerLeft forgetLast (cylinderEnd F 1) ≫ φ' =
        Functor.whiskerLeft forgetLast q ≫ φ₁ ∧
      Functor.whiskerLeft joinIndex (cylinderEnd F 1) ≫ W' =
        Functor.whiskerLeft joinIndex q ≫ W₁ := by
  obtain ⟨G, H, j, hw, hm, he⟩ := exists_mappingCylinder q hq
  set i := cylinderEnd F 0 ≫ H with hi
  have : ∀ d, Mono (i.app d) := inferInstance
  have hmφ : Mono (Functor.whiskerLeft forgetLast i) :=
    have : ∀ d, Mono ((Functor.whiskerLeft forgetLast i).app d) := fun _ ↦ this _
    NatTrans.mono_of_mono_app _
  have hmW : Mono (Functor.whiskerLeft joinIndex i) :=
    have : ∀ d, Mono ((Functor.whiskerLeft joinIndex i).app d) := fun _ ↦ this _
    NatTrans.mono_of_mono_app _
  obtain ⟨ψ, hψ⟩ := hM (Functor.whiskerLeft forgetLast i) hmφ (fun d ↦ he _) φ
  obtain ⟨V, hV, hVh, hVt⟩ := Codiagonal.exists_headed_tail_extension hM z₀
    (Functor.whiskerLeft joinIndex i) (fun d ↦ he _) W
    (fun d ↦ congrArg (fun t ↦ NatTrans.app t d) hh)
    (Functor.whiskerRight joinRight G ≫ ψ) (by
      refine ht.trans ?_
      rw [← hψ]
      exact NatTrans.ext (funext fun d ↦ (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ψ.app d) (i.naturality _)).trans (Category.assoc _ _ _))))
  have head : ∀ {A : Local.Diagram 1} (a : A ⟶ G),
      (Functor.whiskerLeft joinIndex a ≫ V) ≫ headRestrict M = pointFrom _ ≫ z₀ := fun a ↦
    NatTrans.ext (funext fun d ↦ (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hVh d)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ z₀.app d) (toUnit_unique _ _)))))
  have tail : ∀ {A : Local.Diagram 1} (a : A ⟶ G),
      (Functor.whiskerLeft joinIndex a ≫ V) ≫ tailRestrict M =
        Functor.whiskerRight joinRight A ≫ Functor.whiskerLeft forgetLast a ≫ ψ := fun a ↦ by
    rw [Category.assoc]
    refine (congrArg (_ ≫ ·) hVt).trans (NatTrans.ext (funext fun d ↦ ?_))
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ψ.app d) (a.naturality _).symm).trans (Category.assoc _ _ _))
  exact ⟨Functor.whiskerLeft forgetLast H ≫ ψ, Functor.whiskerLeft joinIndex H ≫ V,
    Functor.whiskerLeft forgetLast j ≫ ψ, Functor.whiskerLeft joinIndex j ≫ V, head H, tail H,
    head j, tail j, hψ, hV,
    (congrArg (fun t ↦ Functor.whiskerLeft forgetLast t ≫ ψ) hw :),
    (congrArg (fun t ↦ Functor.whiskerLeft joinIndex t ≫ V) hw :)⟩

end FusionFieldTheory.Extension
