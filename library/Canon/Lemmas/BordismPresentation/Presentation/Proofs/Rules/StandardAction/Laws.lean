/-
Laws of the values of diffeomorphisms between standard surfaces.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardAction
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.UnitEndomorphisms

/-!
# Laws of the values of diffeomorphisms

The value of a diffeomorphism between standard surfaces lifts its mapping cylinder, depends only
on its homotopy class, and is the product of the action on the first component and the value of
the rest for a diffeomorphism which keeps the first component in front.

## Main results

* `BordismPresentation.StandardAction.isLifted_map_ofDiffeo`: the lift.
* `StandardAction.map_eq_of_homotopic`: homotopy invariance.
* `StandardAction.map_glue`: diffeomorphisms keeping the first component in front.
-/

open CategoryTheory BordismB Bicategory

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardAction

open Generation Componentwise
open TwoBordism (Class)

attribute [local instance] Canon.Bridge.symMon unitEndSymmetric

variable {φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}
  {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {ρ : ∀ h, componentMod φ₀ h →* Aut (φ.sentence (closedComponentSentence h))}
  (H : IsComponentAction φ₀ φ ρ)
include H

/-- Data which lift homotopic isomorphisms name one cell. -/
theorem moveValue_eq_of_homotopic {A B : List ℕ} {m m' : Move (componentMod φ₀) A B}
    {q q' : CollarDiffeo (standardBordism φ₀ A) (standardBordism φ₀ B)}
    (hm : IsLifted φ₀ φ (closedStandard A) (closedStandard B) (moveValue φ₀ φ ρ m) q)
    (hm' : IsLifted φ₀ φ (closedStandard A) (closedStandard B) (moveValue φ₀ φ ρ m') q')
    (h : (q.toDiffeomorph.toHomeomorph :
      C((standardBordism φ₀ A).carrier, (standardBordism φ₀ B).carrier)).Homotopic
        q'.toDiffeomorph.toHomeomorph) : moveValue φ₀ φ ρ m = moveValue φ₀ φ ρ m' := by
  obtain ⟨n, hn⟩ := exists_move φ₀ φ ρ H.surjective H.isLift H.isOfType q.symm
  have h₁ : moveValue φ₀ φ ρ m ≫ moveValue φ₀ φ ρ n = 𝟙 _ := by
    rw [← moveValue_comp]
    refine moveValue_eq_id φ₀ φ ρ H.le H.isLift H.isOfType H.surjective _
      (moveValue_comp (ρ := ρ) m n ▸ hm.comp hn) ?_
    rw [q.trans_symm]
    exact ContinuousMap.Homotopic.refl _
  have h₂ : moveValue φ₀ φ ρ n ≫ moveValue φ₀ φ ρ m' = 𝟙 _ := by
    rw [← moveValue_comp]
    refine moveValue_eq_id φ₀ φ ρ H.le H.isLift H.isOfType H.surjective _
      (moveValue_comp (ρ := ρ) n m' ▸ hn.comp hm') ?_
    have := (h.comp (ContinuousMap.Homotopic.refl (q.symm.toDiffeomorph.toHomeomorph :
      C((standardBordism φ₀ B).carrier, (standardBordism φ₀ A).carrier)))).symm
    exact (congrArg₂ ContinuousMap.Homotopic (ContinuousMap.ext fun x => rfl)
      (ContinuousMap.ext fun x => (q.apply_symm_apply x).symm)).mpr this
  rw [← Category.comp_id (moveValue φ₀ φ ρ m), ← h₂, ← Category.assoc, h₁, Category.id_comp]

open scoped Manifold ContDiff in
/-- The value of a diffeomorphism lifts its mapping cylinder. -/
theorem isLifted_map_ofDiffeo {A B : List ℕ}
    (f : (standardSurface φ₀ A).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface φ₀ B).carrier)
    (hf : (standardSurface φ₀ A).orientation.Preserves (standardSurface φ₀ B).orientation f) :
    IsLifted φ₀ φ (closedStandard A) (closedStandard B)
      (map H _ (diffeoClasses.ofDiffeo f hf)) (collarDiffeo f hf) := by
  obtain ⟨q, hq, p, hp, hp₀⟩ := isLifted_map H (diffeoClasses.ofDiffeo f hf)
  exact ⟨p, hp, hp₀.trans (hq.symm.trans (toClass_ofDiffeo f hf))⟩

/-- Diffeomorphisms with homotopic maps have one value. -/
theorem map_eq_of_homotopic {A B : List ℕ}
    {x y : standardSurface φ₀ A ⟶ standardSurface φ₀ B} (hx : diffeoClasses 2 x)
    (hy : diffeoClasses 2 y) {q q' : CollarDiffeo (standardBordism φ₀ A) (standardBordism φ₀ B)}
    (hq : toClass x = Class.ofDiffeo q) (hq' : toClass y = Class.ofDiffeo q')
    (h : (q.toDiffeomorph.toHomeomorph :
      C((standardBordism φ₀ A).carrier, (standardBordism φ₀ B).carrier)).Homotopic
        q'.toDiffeomorph.toHomeomorph) : map H x hx = map H y hy := by
  obtain ⟨r, hr, p, hp, hp₀⟩ := isLifted_map H hx
  obtain ⟨r', hr', p', hp', hp₀'⟩ := isLifted_map H hy
  exact moveValue_eq_of_homotopic H (q := q) (q' := q') ⟨p, hp, hp₀.trans (hr.symm.trans hq)⟩
    ⟨p', hp', hp₀'.trans (hr'.symm.trans hq')⟩ h

/-- **A diffeomorphism which keeps the first component in front** has for value the action of
its first part beside the value of the rest. -/
theorem map_glue {h : ℕ} {A B : List ℕ}
    {x : standardSurface φ₀ (h :: A) ⟶ standardSurface φ₀ (h :: B)} (hx : diffeoClasses 2 x)
    {r : standardSurface φ₀ A ⟶ standardSurface φ₀ B} (hr : diffeoClasses 2 r)
    (a : CollarDiffeo (valueBordism φ₀.obj φ₀.hom (closedComponentSentence h))
      (valueBordism φ₀.obj φ₀.hom (closedComponentSentence h)))
    {b : CollarDiffeo (standardBordism φ₀ A) (standardBordism φ₀ B)}
    (hxq : toClass x = Class.ofDiffeo (glueDiffeo a b)) (hrq : toClass r = Class.ofDiffeo b) :
    map H x hx = (ρ h (QuotientGroup.mk (toMember a))).hom ▷ φ.sentence (closedStandard A) ≫
      φ.sentence (closedComponentSentence h) ◁ map H r hr := by
  obtain ⟨n, hn⟩ := exists_move φ₀ φ ρ H.surjective H.isLift H.isOfType b
  rw [map_eq_of_isLifted H hr hn hrq]
  have hi : IsLifted φ₀ φ (closedStandard (h :: B)) (closedStandard (h :: B))
      (between φ ((Ins.head : Ins h B (h :: B)).value (componentValue φ)))
      (CollarDiffeo.refl _) := by
    exact Eq.mp (congrArg (IsLifted φ₀ φ _ _ · _)
      ((congrArg _ (Category.id_comp _)).trans (Iso.inv_hom_id _)).symm)
      (IsLifted.refl (closedStandard (h :: B)))
  have hl := isLifted_cons φ₀ φ ρ H.surjective H.isLift Ins.head n a hn hi
  rw [map_eq_of_isLifted H hx hl
    (hxq.trans (congrArg Class.ofDiffeo (CollarDiffeo.ext fun _ => rfl)))]
  refine (tensor_conj (ρ h (QuotientGroup.mk (toMember a))).hom
    (n.value (componentValue φ) fun h g => (ρ h g).hom)
    ((Ins.head : Ins h B (h :: B)).value (componentValue φ))
    (prodIso φ A) (prodIso φ B) (prodIso φ (h :: B))).trans ?_
  refine (congrArg _ ((congrArg ((prodIso φ (h :: B)).inv ≫ ·)
    (Category.id_comp (prodIso φ (h :: B)).hom)).trans (Iso.inv_hom_id _))).trans ?_
  exact Category.comp_id _

end BordismPresentation.StandardAction
