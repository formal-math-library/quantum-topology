/-
Two sections agreeing on some vertices, along a span, in any universe.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Span.Along
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Existence
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan

/-!
# Two sections agreeing on some vertices of a large simplicial set, along a span

For two total sections over a simplicial set of any size which agree on the simplices with all
vertices having a property, the product with the nerve of a span carries a section on the
simplices whose vertices have the property or lie at an end of the span: the first section
towards one end, the second one towards the other.

## Main definitions

* `Canon.RelativeExtension.Span.upSpan`
* `Canon.RelativeExtension.Span.IsFixed`
* `Canon.RelativeExtension.Span.startSection`

## Main results

* `Canon.RelativeExtension.Span.isIso_toFirst`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst)

universe u

namespace Canon.RelativeExtension.Span

open RelativeJoin

/-- The nerve of the span in the universe of the simplicial sets. -/
abbrev upSpan : SSet.{u} := SSet.uliftFunctor.{u, 0}.obj (nerve WalkingSpan)

/-- An arrow of the span is an identity or starts at the middle. -/
theorem eq_or_eq_zero {a b : WalkingSpan} (f : a ⟶ b) : a = b ∨ a = WalkingSpan.zero := by
  cases f with
  | id => exact Or.inl rfl
  | init j => exact Or.inr rfl

/-- Chains in the span are determined by their objects. -/
theorem spanChain_ext {m : ℕ} {s t : ComposableArrows WalkingSpan m}
    (h : ∀ i, s.obj i = t.obj i) : s = t :=
  CategoryTheory.Functor.ext h fun _ _ _ ↦ Subsingleton.elim _ _

/-- A chain of the span ending in the middle stays there. -/
theorem spanChain_eq_zero {m : ℕ} {s : ComposableArrows WalkingSpan m}
    (h : s.obj (Fin.last m) = WalkingSpan.zero) (i : Fin (m + 1)) :
    s.obj i = WalkingSpan.zero :=
  (eq_or_eq_zero (s.map (homOfLE (Fin.le_last i)))).elim (fun e ↦ e.trans h) id

variable {X : SSet.{u}}

/-- The last object of the part of a simplex in the span. -/
abbrev lastPlace {m : SimplexCategoryᵒᵖ} (σ : (X ⊗ upSpan.{u}).obj m) : WalkingSpan :=
  σ.2.down.obj (Fin.last m.unop.len)

variable (P : X _⦋0⦌ → Prop)

/-- The vertices with the property at any place of the span, and all vertices at its two ends. -/
def IsFixed (v : (X ⊗ upSpan.{u}) _⦋0⦌) : Prop :=
  P v.1 ∨ v.2.down.obj 0 ≠ WalkingSpan.zero

variable {P}

/-- A simplex fixed in the span whose part in it stays in the middle has the property. -/
theorem mem_of_lastPlace_eq_middle {m : SimplexCategoryᵒᵖ} {σ : (X ⊗ upSpan.{u}).obj m}
    (h : σ ∈ ((X ⊗ upSpan.{u}).fullSubcomplex_o (IsFixed P)).obj m)
    (h₀ : lastPlace σ = WalkingSpan.zero) :
    σ.1 ∈ (X.fullSubcomplex_o P).obj m := fun i ↦
  (h i).resolve_right fun hn ↦ hn (spanChain_eq_zero h₀ i)

variable {I : Type} [SmallCategory I] {p : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I)}
  {F : I ⥤ SSet.{u}}

section Section

variable (Φs Φt : PartialSection p F fun {_} _ ↦ True)
  (hagree : ∀ {c : I} {m : SimplexCategoryᵒᵖ} (x : (over p c : SSet.{u}).obj m),
    under x ∈ (X.fullSubcomplex_o P).obj m → Φs.val c x trivial = Φt.val c x trivial)

open Classical in
/-- The first section except towards the right end of the span, where it is the second one. -/
noncomputable def startSection : PartialSection (fst X upSpan.{u} ≫ p) F
    fun {m} σ ↦ σ ∈ ((X ⊗ upSpan.{u}).fullSubcomplex_o (IsFixed P)).obj m where
  val c {_} x _ := if lastPlace (under x) = WalkingSpan.right then
      (Φt.pullTotal (fst _ _)).val c x trivial
    else (Φs.pullTotal (fst _ _)).val c x trivial
  val_map {c m m'} g x h h' := by
    set y := (over (fst X upSpan.{u} ≫ p) c : SSet.{u}).map g x
    have e : lastPlace (under y) =
        (under x).2.down.obj (g.unop.toOrderHom (Fin.last m'.unop.len)) := rfl
    have f : lastPlace (under y) ⟶ lastPlace (under x) :=
      eqToHom e ≫ (under x).2.down.map (homOfLE (Fin.le_last _))
    by_cases hx : lastPlace (under x) = WalkingSpan.right
    · rw [if_pos hx]
      by_cases hy : lastPlace (under y) = WalkingSpan.right
      · rw [if_pos hy]
        exact (Φt.pullTotal (fst _ _)).val_map g x trivial trivial
      · rw [if_neg hy]
        have h₀ := (eq_or_eq_zero f).resolve_left fun e ↦ hy (e.trans hx)
        exact (hagree _ (mem_of_lastPlace_eq_middle h' h₀)).trans
          ((Φt.pullTotal (fst _ _)).val_map g x trivial trivial)
    · rw [if_neg hx, if_neg fun hy ↦ hx (((eq_or_eq_zero f).resolve_right fun h₀ ↦
        nomatch hy.symm.trans h₀).symm.trans hy)]
      exact (Φs.pullTotal (fst _ _)).val_map g x trivial trivial
  val_push a _ x _ := by
    split_ifs with h₁ h₂ h₂
    exacts [(Φt.pullTotal (fst _ _)).val_push a x trivial, absurd h₁ h₂, absurd h₂ h₁,
      (Φs.pullTotal (fst _ _)).val_push a x trivial]

include hagree in
/-- Where the section is fixed and ends at the right or in the middle, it is the second one. -/
theorem startSection_val_right {c : I} {m : SimplexCategoryᵒᵖ}
    (x : (over (fst X upSpan.{u} ≫ p) c : SSet.{u}).obj m) (h)
    (hx : lastPlace (under x) = WalkingSpan.right ∨ lastPlace (under x) = WalkingSpan.zero) :
    (startSection Φs Φt hagree).val c x h = (Φt.pullTotal (fst _ _)).val c x trivial := by
  rcases hx with hx | hx
  · exact if_pos hx
  · exact (if_neg fun hr ↦ nomatch hr.symm.trans hx).trans
      (hagree _ (mem_of_lastPlace_eq_middle h hx))

include hagree in
/-- Where the section is fixed and does not end at the right, it is the first one. -/
theorem startSection_val_left {c : I} {m : SimplexCategoryᵒᵖ}
    (x : (over (fst X upSpan.{u} ≫ p) c : SSet.{u}).obj m) (h)
    (hx : lastPlace (under x) ≠ WalkingSpan.right) :
    (startSection Φs Φt hagree).val c x h = (Φs.pullTotal (fst _ _)).val c x trivial :=
  if_neg hx

end Section

variable {y : (X ⊗ upSpan.{u}) _⦋0⦌}

/-- Over a vertex in the middle of the span the part of a simplex of the slice stays there. -/
theorem lastPlace_slice {Q : _ → Prop} {m : SimplexCategoryᵒᵖ}
    (σ : (slice Q y : SSet.{u}).obj m) (hy : y.2.down.obj 0 = WalkingSpan.zero) :
    σ.1.1.2.down.obj (Fin.last (m.unop.len + 1)) = WalkingSpan.zero :=
  (congrArg (fun z : (X ⊗ upSpan.{u}) _⦋0⦌ ↦ z.2.down.obj 0) σ.1.2).trans hy

variable (P) (hy : y.2.down.obj 0 = WalkingSpan.zero)

include hy in
theorem mem_property_of_slice (v : (slice (IsFixed P) y : SSet.{u}) _⦋0⦌) :
    P ((fst X upSpan.{u}).app _ ((SSet.overVertex.forget y).app _ v.1)) := by
  have h := forget_mem (IsFixed P) v 0
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
    Functor.map_id_apply] at h
  exact h.resolve_right fun hn ↦ hn (spanChain_eq_zero (lastPlace_slice v hy) _)

/-- The slice over a vertex in the middle of the span, in the slice over its component. -/
abbrev toFirst : (slice (IsFixed P) y : SSet.{u}) ⟶ slice P ((fst X upSpan.{u}).app _ y) :=
  slicePull (fst _ _) (IsFixed P) P y (mem_property_of_slice P hy)

/-- Over a vertex in the middle of the span the slice is that over its component. -/
theorem isIso_toFirst : IsIso (toFirst P hy) := by
  have : ∀ m, IsIso ((toFirst P hy).app m) := fun m ↦ by
    refine (isIso_iff_bijective _).2 ⟨fun σ τ h ↦ ?_, fun τ ↦ ?_⟩
    · have h₁ : σ.1.1.1 = τ.1.1.1 := congrArg (fun z ↦ z.1.1) h
      refine Subtype.ext (Subtype.ext (Prod.ext h₁ (ULift.ext _ _ (spanChain_ext fun i ↦ ?_))))
      exact (spanChain_eq_zero (lastPlace_slice σ hy) i).trans
        (spanChain_eq_zero (lastPlace_slice τ hy) i).symm
    · let z : (nerve WalkingSpan).obj (op ⦋m.unop.len + 1⦌) :=
        (Functor.const _).obj WalkingSpan.zero
      refine ⟨⟨⟨(τ.1.1, ⟨z⟩), Prod.ext τ.1.2 (ULift.ext _ _ (spanChain_ext fun i ↦ ?_))⟩,
        fun i ↦ Or.inl (τ.2 i)⟩, rfl⟩
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact hy.symm
  exact NatIso.isIso_of_isIso_app _

end Canon.RelativeExtension.Span
