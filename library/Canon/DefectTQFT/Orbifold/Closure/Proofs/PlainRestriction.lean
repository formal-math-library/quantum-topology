/-
The restriction of a Reshetikhin–Turaev theory to bordisms without graphs.
-/
import Canon.DefectTQFT.Orbifold.ReshetikhinTuraev
import Canon.Homfly.GraphBasis.Proofs.Interface.PlainCobordism
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Comparison
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Duality.Rank

/-!
# A theory on bordisms without graphs

On surfaces without marked points and bordisms without graphs a Reshetikhin–Turaev theory
satisfies the laws that dimension counts need.

## Main results

* `FieldTheoryResults.Orbifold.isPlainTheory_plainBordism`: the restriction satisfies the laws.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DGGPR DefectTQFT SkeinStructure.GraphBasis
open BordismB.ClosedOrientedManifold

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}

/-- Bordisms without graphs between equal surfaces have corresponding maps. -/
theorem map_plain_heq (Z : RTTheory k θ r) {X X' Y Y' : DecoratedSurface C} (hX : X = X')
    (hY : Y = Y') (mX : X.marks = ∅) (mY : Y.marks = ∅) (mX' : X'.marks = ∅) (mY' : Y'.marks = ∅)
    (W : BordismB X.surface Y.surface) (W' : BordismB X'.surface Y'.surface) (hW : HEq W W')
    (n : ℤ) :
    Z.map (DecoratedCobordism.plain mX mY W n) ≫ eqToHom (congrArg Z.obj hY) =
      eqToHom (congrArg Z.obj hX) ≫ Z.map (DecoratedCobordism.plain mX' mY' W' n) := by
  subst hX hY
  obtain rfl := eq_of_heq hW
  simp

/-- Equalities of surfaces pass through the product of spaces on the left. -/
theorem eqToHom_whiskerRight_μ (Z : RTTheory k θ r) {A A' : DecoratedSurface C} (h : A = A')
    (B : DecoratedSurface C) :
    (eqToHom (congrArg Z.obj h) ▷ Z.obj B) ≫ (Z.μ A' B).hom =
      (Z.μ A B).hom ≫ eqToHom (congrArg (fun X => Z.obj (X.sum B)) h) := by
  subst h
  simp

/-- Equalities of surfaces pass through the product of spaces on the right. -/
theorem whiskerLeft_eqToHom_μ (Z : RTTheory k θ r) (A : DecoratedSurface C)
    {B B' : DecoratedSurface C} (h : B = B') :
    (Z.obj A ◁ eqToHom (congrArg Z.obj h)) ≫ (Z.μ A B').hom =
      (Z.μ A B).hom ≫ eqToHom (congrArg (fun X => Z.obj (A.sum X)) h) := by
  subst h
  simp

/-- **A theory restricted to bordisms without graphs satisfies the laws of a plain theory.** -/
theorem isPlainTheory_plainBordism (Z : RTTheory k θ r) :
    IsPlainTheory (fun S => Z.obj (DecoratedSurface.ofExtended S))
      (fun {_ _} W => Z.map (plainBordism W))
      (fun S T => Z.μ _ _ ≪≫ eqToIso (congrArg Z.obj (ofExtended_sum S T))) Z.unit where
  map_class W W' h hn := by
    obtain ⟨ψ, hψ, hi, ho⟩ := Hom.mk_eq_mk_iff.1 h
    exact Z.isGraphTQFT.1.map_congr _ _ (isDiffeomorphic_plain_plain rfl rfl ψ ⟨hψ, hi, ho⟩ hn)
  map_gluing W₁ W₂ X j₁ j₂ h :=
    Z.isGraphTQFT.1.map_comp _ _ _ (isGluing_plain rfl rfl rfl h)
  map_cylinder S :=
    Z.isGraphTQFT.1.map_id _ _ (isMappingCylinder_plain_cylinder rfl)
  map_sum {S S' T T'} W W' := by
    have h := Z.isGraphTQFT.1.μ_natural _ _ _
      (isDisjointUnion_plain (C := C) (A := DecoratedSurface.ofExtended S)
        (B := DecoratedSurface.ofExtended T) (A' := DecoratedSurface.ofExtended S')
        (B' := DecoratedSurface.ofExtended T') rfl rfl rfl rfl W W')
    have e := map_plain_heq Z (ofExtended_sum S S') (ofExtended_sum T T')
      (marks_sum_eq_empty rfl rfl) (marks_sum_eq_empty rfl rfl) rfl rfl (W.sum W').toBordismB
      (W.sum W').toBordismB HEq.rfl (W.sum W').weight
    simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
    beta_reduce at h
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans rfl)
    refine Eq.trans ?_ (congrArg (· ≫ eqToHom (congrArg Z.obj (ofExtended_sum T T'))) h.symm)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg ((Z.μ (DecoratedSurface.ofExtended S) (DecoratedSurface.ofExtended S')).hom ≫ ·)
      e.symm
  map_associator S T U := by
    have h := Z.isGraphTQFT.1.associativity (DecoratedSurface.ofExtended S)
      (DecoratedSurface.ofExtended T) (DecoratedSurface.ofExtended U) _
      (isMappingCylinder_plain
        (A := ((DecoratedSurface.ofExtended S).sum (DecoratedSurface.ofExtended T)).sum
          (DecoratedSurface.ofExtended U))
        (B := (DecoratedSurface.ofExtended S).sum
          ((DecoratedSurface.ofExtended T).sum (DecoratedSurface.ofExtended U)))
        (marks_sum_eq_empty (marks_sum_eq_empty rfl rfl) rfl)
        (marks_sum_eq_empty rfl (marks_sum_eq_empty rfl rfl))
        (sumAssoc S.surface T.surface U.surface)
        (preserves_sumAssoc S.surface T.surface U.surface))
    have e := map_plain_heq Z
      (X := ((DecoratedSurface.ofExtended S).sum (DecoratedSurface.ofExtended T)).sum
        (DecoratedSurface.ofExtended U))
      (Y := (DecoratedSurface.ofExtended S).sum
        ((DecoratedSurface.ofExtended T).sum (DecoratedSurface.ofExtended U)))
      (X' := DecoratedSurface.ofExtended ((S.sum T).sum U))
      (Y' := DecoratedSurface.ofExtended (S.sum (T.sum U)))
      ((congrArg (fun X : DecoratedSurface C => X.sum (DecoratedSurface.ofExtended U))
        (ofExtended_sum S T)).trans (ofExtended_sum _ U))
      ((congrArg ((DecoratedSurface.ofExtended (C := C) S).sum) (ofExtended_sum T U)).trans
        (ofExtended_sum S _))
      (marks_sum_eq_empty (marks_sum_eq_empty rfl rfl) rfl)
      (marks_sum_eq_empty rfl (marks_sum_eq_empty rfl rfl)) rfl rfl
      ((BordismB.cylinder (S.sum (T.sum U)).surface).relabelIn
        (sumAssoc S.surface T.surface U.surface)
        (preserves_sumAssoc S.surface T.surface U.surface)) _ HEq.rfl 0
    simp only [Iso.trans_hom, eqToIso.hom, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [reassoc_of% (eqToHom_whiskerRight_μ Z (ofExtended_sum S T)
        (DecoratedSurface.ofExtended U)),
      reassoc_of% (whiskerLeft_eqToHom_μ Z (DecoratedSurface.ofExtended S) (ofExtended_sum T U))]
    rw [eqToHom_trans_assoc, eqToHom_trans]
    beta_reduce at h
    refine (whisker_eq _ (whisker_eq _ e)).symm.trans ?_
    simp only [← Category.assoc]
    refine eq_whisker ?_ _
    simp only [Category.assoc]
    exact h
  map_leftUnitor S := by
    have h := Z.isGraphTQFT.1.left_unitality (DecoratedSurface.ofExtended S) _
      (isMappingCylinder_plain (A := DecoratedSurface.empty.sum (DecoratedSurface.ofExtended S))
        (B := DecoratedSurface.ofExtended S) (marks_sum_eq_empty rfl rfl) rfl
        (emptySum S.surface) (preserves_emptySum S.surface))
    have e := map_plain_heq Z (X := DecoratedSurface.empty.sum (DecoratedSurface.ofExtended S))
      (Y := DecoratedSurface.ofExtended (C := C) S)
      (X' := DecoratedSurface.ofExtended (ExtendedSurface.empty.sum S))
      (ofExtended_sum ExtendedSurface.empty S) rfl (marks_sum_eq_empty rfl rfl) rfl rfl rfl
      ((BordismB.cylinder S.surface).relabelIn (emptySum S.surface)
        (preserves_emptySum S.surface)) _ HEq.rfl 0
    simp only [eqToHom_refl, Category.comp_id] at e
    beta_reduce at h
    simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
    exact h.trans (congrArg (fun f => (Z.unit.hom ▷ Z.obj (DecoratedSurface.ofExtended S)) ≫
      (Z.μ DecoratedSurface.empty (DecoratedSurface.ofExtended S)).hom ≫ f) e)
  map_rightUnitor S := by
    have h := Z.isGraphTQFT.1.right_unitality (DecoratedSurface.ofExtended S) _
      (isMappingCylinder_plain (A := (DecoratedSurface.ofExtended S).sum DecoratedSurface.empty)
        (B := DecoratedSurface.ofExtended S) (marks_sum_eq_empty rfl rfl) rfl
        (sumEmpty S.surface) (preserves_sumEmpty S.surface))
    have e := map_plain_heq Z (X := (DecoratedSurface.ofExtended S).sum DecoratedSurface.empty)
      (Y := DecoratedSurface.ofExtended (C := C) S)
      (X' := DecoratedSurface.ofExtended (S.sum ExtendedSurface.empty))
      (ofExtended_sum S ExtendedSurface.empty) rfl (marks_sum_eq_empty rfl rfl) rfl rfl rfl
      ((BordismB.cylinder S.surface).relabelIn (sumEmpty S.surface)
        (preserves_sumEmpty S.surface)) _ HEq.rfl 0
    simp only [eqToHom_refl, Category.comp_id] at e
    beta_reduce at h
    simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
    exact h.trans (congrArg (fun f => (Z.obj (DecoratedSurface.ofExtended S) ◁ Z.unit.hom) ≫
      (Z.μ (DecoratedSurface.ofExtended S) DecoratedSurface.empty).hom ≫ f) e)
  map_braiding S T := by
    have h := Z.isGraphTQFT.1.braided (DecoratedSurface.ofExtended S)
      (DecoratedSurface.ofExtended T) _
      (isMappingCylinder_plain
        (A := (DecoratedSurface.ofExtended S).sum (DecoratedSurface.ofExtended T))
        (B := (DecoratedSurface.ofExtended T).sum (DecoratedSurface.ofExtended S))
        (marks_sum_eq_empty rfl rfl) (marks_sum_eq_empty rfl rfl)
        (sumComm S.surface T.surface) (preserves_sumComm S.surface T.surface))
    have e := map_plain_heq Z
      (X := (DecoratedSurface.ofExtended S).sum (DecoratedSurface.ofExtended T))
      (Y := (DecoratedSurface.ofExtended T).sum (DecoratedSurface.ofExtended S))
      (ofExtended_sum S T) (ofExtended_sum T S) (marks_sum_eq_empty rfl rfl)
      (marks_sum_eq_empty rfl rfl) rfl rfl
      ((BordismB.cylinder (T.sum S).surface).relabelIn
        (sumComm S.surface T.surface) (preserves_sumComm S.surface T.surface)) _ HEq.rfl 0
    simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
    beta_reduce at h
    refine (whisker_eq _ e).symm.trans ?_
    rw [← Category.assoc, ← Category.assoc]
    exact eq_whisker h _

end FieldTheoryResults.Orbifold

end
