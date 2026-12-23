/-
A section inverts the last component of a transformation with cofinal ends.
-/
import Canon.Bridge.Proofs.InfinityCat.TopCylinders
import Canon.HomologyTheories.Proofs.Monoidal.DiscCylinder

/-!
# Sections invert the last components of transformations

Let `η` be a transformation between two diagrams on an ordered set with a greatest element
adjoined, whose values below the greatest element have a property `P` and are cofinal, at both
ends, in the vertices with this property over the values at the greatest element.  A section with
colimit cocones at these two values which inverts the components of `η` below the greatest
element inverts the last component.

See more: Lurie, *Higher algebra*, the proof of Theorem 5.5.2.5.

## Main results

* `HomologyTheories.isEquivalenceEdge_val_of_transformation`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite
open Canon.RelativeExtension (PartialSection sliceCocone vertexValue vertexObj baseChain slice
  toSlice vertexMap)
open FactorizationHomology.Mfld2Op (endToCylinder topToCylinder doubleTopToCylinder)

noncomputable section

namespace HomologyTheories

variable {I : Type} [SmallCategory I] {D : Type (u + 1)} [Category.{u} D] {X : SSet.{u + 1}}
  (p : X ⟶ SSet.uliftFunctor.{u + 1, 0}.obj (nerve I)) {F : I ⥤ SSet.{u + 1}}
  {P : X _⦋0⦌ → Prop} (Φ : PartialSection p F fun {_} _ ↦ True) (N : nerve D ⟶ X)

/-- A section with colimit cocones at the ends of the last component of a transformation inverts
this component as soon as it inverts the others and both diagrams are cofinal in the slices over
these ends. -/
theorem isEquivalenceEdge_val_of_transformation {T : Type (u + 1)} [Preorder T]
    {G₀ G₁ : WithTop T ⥤ D} (η : G₀ ⟶ G₁) {e : X _⦋1⦌}
    (he : N.app (op ⦋1⦌) (ComposableArrows.mk₁ (η.app ⊤)) = e)
    {c : I} [SSet.Quasicategory (F.obj c)] (h : (baseChain p e).obj (Fin.last 1) ⟶ c)
    (hcol : ∀ (x : X _⦋0⦌) (k : vertexObj p x ⟶ c),
      SSet.IsColimitCylinder (sliceCocone p (P := P) Φ x k) (vertexValue p Φ x k))
    (hG₀ : ∀ t : T, P (N.app (op ⦋0⦌) (ComposableArrows.mk₀ (G₀.obj (t : WithTop T)))))
    (hG₁ : ∀ t : T, P (N.app (op ⦋0⦌) (ComposableArrows.mk₀ (G₁.obj (t : WithTop T)))))
    (hinv : ∀ (t : T) (e' : X _⦋1⦌),
      N.app (op ⦋1⦌) (ComposableArrows.mk₁ (η.app (t : WithTop T))) = e' →
      ∀ k : (baseChain p e').obj (Fin.last 1) ⟶ c,
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.val c
          (Canon.RelativeExtension.mk p (m := op ⦋1⦌) e' k) trivial)))
    {ρ₀ : nerve T ⟶
      (slice P (N.app (op ⦋0⦌) (ComposableArrows.mk₀ (G₀.obj ⊤))) : SSet.{u + 1})}
    (hρ₀ : SSet.IsCofinal ρ₀)
    (hρ₀N : ∀ (m : SimplexCategoryᵒᵖ) (t : (nerve T).obj m), (ρ₀.app m t).1.1 =
      N.app (op ⦋m.unop.len + 1⦌) (SSet.topChain t ⋙ G₀))
    {ρ₁ : nerve T ⟶
      (slice P (N.app (op ⦋0⦌) (ComposableArrows.mk₀ (G₁.obj ⊤))) : SSet.{u + 1})}
    (hρ₁ : SSet.IsCofinal ρ₁)
    (hρ₁N : ∀ (m : SimplexCategoryᵒᵖ) (t : (nerve T).obj m), (ρ₁.app m t).1.1 =
      N.app (op ⦋m.unop.len + 1⦌) (SSet.topChain t ⋙ G₁)) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.val c
      (Canon.RelativeExtension.mk p (m := op ⦋1⦌) e h) trivial)) := by
  subst he
  let M₀ := transformationNerve N η
  let M₂ := nerveMap (doubleTopToCylinder (T := T)) ≫ M₀
  have he₂ : M₂.app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE (le_top :
      ((⊤ : WithTop T) : WithTop (WithTop T)) ≤ ⊤))) =
      N.app (op ⦋1⦌) (ComposableArrows.mk₁ (η.app ⊤)) :=
    transformationNerve_app_mk₁ N η (a := ⊤) rfl rfl
  have hP : ∀ t : T, P (M₂.app (op ⦋0⦌) (ComposableArrows.mk₀
      ((t : WithTop T) : WithTop (WithTop T)))) := fun t => by
    have e : M₂.app (op ⦋0⦌) (ComposableArrows.mk₀ ((t : WithTop T) : WithTop (WithTop T))) =
        N.app (op ⦋0⦌) (ComposableArrows.mk₀ (G₀.obj (t : WithTop T))) :=
      (congrArg (M₀.app (op ⦋0⦌)) (ComposableArrows.ext₀
        (rfl : _ = ((0 : Fin 2), (t : WithTop T))) :
          _ = ComposableArrows.mk₀ ((0 : Fin 2), (t : WithTop T)))).trans
        (transformationNerve_app_mk₀ N η 0 _)
    rw [e]
    exact hG₀ t
  let τ := Canon.RelativeExtension.ofDoubleTopChains M₂ he₂ hP
  have hv₀ : ∀ (m : SimplexCategoryᵒᵖ) (t : (nerve T).obj m),
      ((τ ≫ toSlice P _ 0).app m t).1.1 =
        N.app (op ⦋m.unop.len + 1⦌) (SSet.topChain t ⋙ G₀) := fun m t =>
    (Canon.RelativeExtension.ofDoubleTopChains_toSlice M₂ he₂ hP 0 WithTop.coe_mono
      (fun _ => rfl) rfl t).trans ((congrArg (M₀.app _)
        (SSet.cylinderChain_ext fun _ => rfl)).trans
        (transformationNerve_app_end_zero N η (SSet.topChain t)))
  have hv₁ : ∀ (m : SimplexCategoryᵒᵖ) (t : (nerve T).obj m),
      ((τ ≫ toSlice P _ 1).app m t).1.1 =
        M₀.app (op ⦋m.unop.len + 1⦌) (SSet.topChain t ⋙ topToCylinder) := fun m t =>
    (Canon.RelativeExtension.ofDoubleTopChains_toSlice M₂ he₂ hP 1
      (WithTop.coe_mono (α := T)).withTop_map (fun _ => rfl) rfl t).trans
      (congrArg (M₀.app _) (SSet.cylinderChain_ext fun j => by
        show doubleTopToCylinder.obj (WithTop.map WithTop.some ((SSet.topChain t).obj j)) =
          topToCylinder.obj ((SSet.topChain t).obj j)
        generalize (SSet.topChain t).obj j = a
        induction a using WithTop.recTopCoe <;> rfl))
  have hy₀ : X.map (vertexMap (0 : Fin 2)).op (N.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (η.app ⊤))) = N.app (op ⦋0⦌) (ComposableArrows.mk₀ (G₀.obj ⊤)) :=
    (NatTrans.naturality_apply N _ _).symm.trans
      (congrArg (N.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  have hy₁ : X.map (vertexMap (1 : Fin 2)).op (N.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (η.app ⊤))) = N.app (op ⦋0⦌) (ComposableArrows.mk₀ (G₁.obj ⊤)) :=
    (NatTrans.naturality_apply N _ _).symm.trans
      (congrArg (N.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  have key₀ : ∀ (y : X _⦋0⦌), y = N.app (op ⦋0⦌) (ComposableArrows.mk₀ (G₀.obj ⊤)) →
      ∀ (τ : nerve T ⟶ (slice P y : SSet.{u + 1})),
      (∀ (m : SimplexCategoryᵒᵖ) (t : (nerve T).obj m), (τ.app m t).1.1 =
        N.app (op ⦋m.unop.len + 1⦌) (SSet.topChain t ⋙ G₀)) →
      ∀ k : vertexObj p y ⟶ c,
        SSet.IsColimitCylinder (τ ▷ Δ[1] ≫ sliceCocone p Φ y k) (vertexValue p Φ y k) := by
    rintro _ rfl τ hτ k
    exact isColimitCylinder_of_isCofinal p Φ k (hcol _ k) hρ₀
      fun m t => (hτ m t).trans (hρ₀N m t).symm
  have key₁ : ∀ (y : X _⦋0⦌), y = N.app (op ⦋0⦌) (ComposableArrows.mk₀ (G₁.obj ⊤)) →
      ∀ (τ : nerve T ⟶ (slice P y : SSet.{u + 1})),
      (∀ (m : SimplexCategoryᵒᵖ) (t : (nerve T).obj m), (τ.app m t).1.1 =
        M₀.app (op ⦋m.unop.len + 1⦌) (SSet.topChain t ⋙ topToCylinder)) →
      ∀ k : vertexObj p y ⟶ c,
        SSet.IsColimitCylinder (τ ▷ Δ[1] ≫ sliceCocone p Φ y k) (vertexValue p Φ y k) := by
    rintro _ rfl τ hτ k
    exact isColimitCylinder_of_transformation N η p Φ k (hcol _ k) rfl hG₀ hG₁ hinv hρ₁ hρ₁N τ hτ
  exact Canon.RelativeExtension.isEquivalenceEdge_val P Φ _ h τ
    (key₀ _ hy₀ _ hv₀ _) (key₁ _ hy₁ _ hv₁ _)

end HomologyTheories
