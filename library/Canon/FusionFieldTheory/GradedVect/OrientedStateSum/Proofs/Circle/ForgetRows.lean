/-
Boundaries on coloured curves moved to ones whose rows forget the colours.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ForgetColours
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.MovedTail
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.UniversalBoundary

/-!
# Rows which forget the colours

The rows under shifted cells are determined by them, as the right side of a join is a retract, so
the ends of a chain of cells joined over rows have their rows in one component.  Hence boundaries on
coloured curves whose rows are constant over a weak equivalence into the colours are joined over
rows to boundaries whose rows forget the colours.

## Main results

* `FusionFieldTheory.CircleValue.π₀_mk_rows_of_eqvGen`: **rows along joined cells.**
* `FusionFieldTheory.CircleValue.exists_forgetRows`: **rows which forget the colours.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  CobordismLow
open CobordismLow.Local (Index IsTarget model)
open CobordismLow.Slices (forgetLast recolour colouredFrameType curveTensor toFields)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels join joinIndex joinRight inRight)

noncomputable section

namespace FusionFieldTheory.CircleValue

/-- The right side of a join is a retract of it. -/
theorem exists_retraction_inRight (a b : SimplexCategory) :
    ∃ r : join a b ⟶ a, inRight a b ≫ r = 𝟙 a := by
  refine ⟨SimplexCategory.Hom.mk ⟨fun i ↦ ⟨i.val - (b.len + 1), ?_⟩,
    fun i j h ↦ Nat.sub_le_sub_right h _⟩, ?_⟩
  · have := i.isLt
    change i.val < b.len + a.len + 1 + 1 at this
    omega
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ Fin.ext ?_))
    exact Nat.add_sub_cancel_left _ _

/-- Rows are determined by their reading at the right sides of the joins. -/
theorem eq_of_whiskerRight_joinRight {X : Local.Diagram 1} {M : Local.Diagram 2}
    {φ φ' : forgetLast ⋙ X ⟶ M}
    (h : Functor.whiskerRight joinRight X ≫ φ = Functor.whiskerRight joinRight X ≫ φ') :
    φ = φ' := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  obtain ⟨r, hr⟩ := exists_retraction_inRight (d.2.unop 0) (d.2.unop 1)
  let s : forgetLast.obj d ⟶ joinIndex.obj d := (𝟙 _, Quiver.Hom.op fun i ↦ match i with
    | 0 => r)
  have hs : s ≫ joinRight.app d = 𝟙 _ :=
    Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun i ↦ match i with
      | 0 => hr))
  have : IsSplitEpi (X.map (joinRight.app d)) :=
    ⟨⟨⟨X.map s, (X.map_comp _ _).symm.trans ((congrArg X.map hs).trans (X.map_id _))⟩⟩⟩
  exact (cancel_epi (X.map (joinRight.app d))).1 (NatTrans.congr_app h d)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **Rows along joined cells.** If one of two cells at the ends of a chain joined over rows has
rows at the outer faces then so has the other, and these rows are in one component. -/
theorem π₀_mk_rows_of_eqvGen {p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
    {X : Local.Diagram 1} {A B : joinIndex ⋙ X ⟶ onLevels shiftLevels ⋙ model C}
    (h : Relation.EqvGen (IsJoinedOverRows p) A B) :
    ((∃ φ, A ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ) ↔
      ∃ φ, B ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ) ∧
    ∀ φ φ' : forgetLast ⋙ X ⟶ model C,
      A ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ →
      B ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ' →
      SSet.π₀.mk (Canon.mapSpace.ofHom φ) = SSet.π₀.mk (Canon.mapSpace.ofHom φ') := by
  induction h with
  | rel A B h =>
    obtain ⟨Φ, H, h₀, h₁, -, ht⟩ := h
    let j₀ : X ⟶ X ⋙ tensorRight (Δ[1] : SSet.{0}) := { app _ := SSet.ι₀ }
    let j₁ : X ⟶ X ⋙ tensorRight (Δ[1] : SSet.{0}) := { app _ := SSet.ι₁ }
    have hends : ∀ (j : X ⟶ X ⋙ tensorRight (Δ[1] : SSet.{0}))
        {V : joinIndex ⋙ X ⟶ onLevels shiftLevels ⋙ model C},
        (∀ d, j.app (joinIndex.obj d) ≫ H.app d = V.app d) →
        V ≫ tailRestrict (model C) =
          Functor.whiskerRight joinRight X ≫ Functor.whiskerLeft forgetLast j ≫ Φ := by
      intro j V e
      refine NatTrans.ext (funext fun d ↦ ?_)
      refine (congrArg (· ≫ _) (e d).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (NatTrans.congr_app ht d)).trans ?_))
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Φ.app d) (j.naturality _).symm).trans
        (Category.assoc _ _ _))
    have e₀ := hends j₀ h₀
    have e₁ := hends j₁ h₁
    refine ⟨⟨fun _ ↦ ⟨_, e₁⟩, fun _ ↦ ⟨_, e₀⟩⟩, fun φ φ' hφ hφ' ↦ ?_⟩
    rw [eq_of_whiskerRight_joinRight (hφ.symm.trans e₀),
      eq_of_whiskerRight_joinRight (hφ'.symm.trans e₁)]
    exact Canon.mapSpace.π₀_mk_ofHom_of_homotopy Φ (fun _ ↦ rfl) fun _ ↦ rfl
  | refl A =>
    exact ⟨Iff.rfl, fun φ φ' hφ hφ' ↦
      congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t))
        (eq_of_whiskerRight_joinRight (hφ.symm.trans hφ'))⟩
  | symm A B _ ih => exact ⟨ih.1.symm, fun φ φ' hφ hφ' ↦ (ih.2 φ' φ hφ' hφ).symm⟩
  | trans A B D _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun φ φ' hφ hφ' ↦ ?_⟩
    obtain ⟨ψ, hψ⟩ := ih.1.1 ⟨φ, hφ⟩
    exact (ih.2 φ ψ hφ hψ).trans (ih'.2 ψ φ' hψ hφ')

variable {Y : Type} [TopologicalSpace Y] [T1Space Y]

/-- **Rows which forget the colours.** Boundaries on coloured curves whose rows are, over a weak
equivalence into the colours, in the component of those at one colour are joined over rows to
boundaries whose rows forget the colours. -/
theorem exists_forgetRows (hC : IsSymmetricMonoidalComplete C)
    (p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌)
    (W : joinIndex ⋙ Opens.fieldBord (colouredFrameType Y) ⟶ onLevels shiftLevels ⋙ model C)
    (hW : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    {φ : forgetLast ⋙ Opens.fieldBord (colouredFrameType Y) ⟶ model C}
    (ht : W ≫ tailRestrict (model C) = Functor.whiskerRight joinRight _ ≫ φ)
    {K : SSet.{0}} {k : K ⟶ extComplex Y} (hk : Canon.IsWeakEquivalence k) (b₀ : Y)
    (h : SSet.π₀.mk (Canon.mapSpace.ofHom (curveTensor.map k ≫ toFields Y ≫ φ)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (curveTensor.map
        (k ≫ extSing.map (ContinuousMap.const Y b₀)) ≫ toFields Y ≫ φ))) :
    ∃ (W' : joinIndex ⋙ Opens.fieldBord (colouredFrameType Y) ⟶ onLevels shiftLevels ⋙ model C)
      (φ₀ : forgetLast ⋙ Opens.fieldBord (colouredFrameType PUnit.{1}) ⟶ model C),
      IsJoinedOverRows p W W' ∧
        W' ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
        W' ≫ tailRestrict (model C) = Functor.whiskerRight joinRight _ ≫
          Functor.whiskerLeft forgetLast (recolour (ContinuousMap.const Y PUnit.unit)) ≫ φ₀ := by
  let φ₀ := Functor.whiskerLeft forgetLast
    (recolour (ContinuousMap.const PUnit.{1} b₀)) ≫ φ
  have e : recolour (ContinuousMap.const Y PUnit.unit) ≫
      recolour (ContinuousMap.const PUnit.{1} b₀) = recolour (ContinuousMap.const Y b₀) := by
    ext d L z
    exact Canon.Bordism.StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl
  have hφ : Functor.whiskerLeft forgetLast (recolour (ContinuousMap.const Y PUnit.unit)) ≫ φ₀ =
      Functor.whiskerLeft forgetLast (recolour (ContinuousMap.const Y b₀)) ≫ φ := by
    rw [← e, Functor.whiskerLeft_comp, Category.assoc]
  obtain ⟨W', Φ, H, hh', ht', hHh, hHt, h₀, h₁⟩ := exists_movedRows
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC) p W hW ht
    ((CobordismLow.Slices.π₀_mk_eq_recolour_const hC hk b₀ h).trans
      (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) hφ.symm))
  exact ⟨W', φ₀, ⟨Φ, H, h₀, h₁, hHh, hHt⟩, hh', ht'⟩

end FusionFieldTheory.CircleValue
