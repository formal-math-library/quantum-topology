import Canon.AlgebraicTopology.Spectrum.SModule.QCofibration
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

universe w w' v u

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace CategoryTheory.Monad

variable {C : Type u} [Category.{v} C] (T : Monad C) {ι : Type w'} {A B : ι → C}

attribute [local instance] IsFiltered.isConnected

/-- The cell `T`-algebra with no cells on an initial `T`-algebra `X`: the constant sequence at `X`,
each stage attaching the empty family of cells. -/
noncomputable def relativeCellAlgebraOfIsInitial (i : ∀ k, A k ⟶ B k) {X : T.Algebra}
    (hX : IsInitial X) :
    T.RelativeCellAlgebra.{w} i (hX.to X) where
  F := (Functor.const ℕ).obj X
  isoBot := Iso.refl _
  incl := 𝟙 _
  isColimit := isColimitConstCocone ℕ X
  fac := hX.hom_ext _ _
  attachCells _ _ :=
    { ι := PEmpty
      π := fun k => k.elim
      cofan₁ := Cofan.mk X (fun k => k.elim)
      cofan₂ := Cofan.mk X (fun k => k.elim)
      isColimit₁ := Cofan.IsColimit.mk _ (fun s => hX.to s.pt) (fun _ k => k.elim)
        (fun _ _ _ => hX.hom_ext _ _)
      isColimit₂ := Cofan.IsColimit.mk _ (fun s => hX.to s.pt) (fun _ k => k.elim)
        (fun _ _ _ => hX.hom_ext _ _)
      m := 𝟙 X
      hm := fun k => k.elim
      g₁ := 𝟙 X
      g₂ := 𝟙 X
      isPushout := IsPushout.of_id_fst (f := 𝟙 X) }

/-- Test (EKMM: `S` is q-cofibrant): the free `T`-algebra `T(⊥)` on the initial object, the
initial `T`-algebra (EKMM's `S = 𝕋(∗)`), is q-cofibrant, being the cell algebra with no cells. -/
theorem isQCofibrant_free_initial [HasInitial C] (i : ∀ k, A k ⟶ B k) :
    T.IsQCofibrant.{w} i (T.free.obj (⊥_ C)) := by
  have : T.free.IsLeftAdjoint := ⟨_, ⟨T.adj⟩⟩
  let hX : IsInitial (T.free.obj (⊥_ C)) := IsInitial.isInitialObj T.free (⊥_ C) initialIsInitial
  exact ⟨_, _, hX, ⟨T.relativeCellAlgebraOfIsInitial i hX⟩, ⟨Retract.refl _⟩⟩

/-- A retract (in `T`-algebras) of a q-cofibrant `T`-algebra is q-cofibrant. -/
theorem IsQCofibrant.of_retract {i : ∀ k, A k ⟶ B k} {Y Y' : T.Algebra} (h : Retract Y Y')
    (hY' : T.IsQCofibrant.{w} i Y') : T.IsQCofibrant.{w} i Y := by
  obtain ⟨X, Z, hX, c, ⟨r⟩⟩ := hY'
  exact ⟨X, Z, hX, c, ⟨h.trans r⟩⟩

/-- In any model structure on `T`-algebras in which the free cells `T (i k)` are cofibrations, a
q-cofibrant `T`-algebra is cofibrant (`HomotopicalAlgebra.IsCofibrant`). -/
theorem IsQCofibrant.isCofibrant [ModelCategory T.Algebra] {i : ∀ k, A k ⟶ B k}
    (hi : ∀ k, Cofibration (T.free.map (i k))) {Y : T.Algebra} (hY : T.IsQCofibrant.{w} i Y) :
    IsCofibrant Y := by
  obtain ⟨X, Z, hX, ⟨c⟩, ⟨r⟩⟩ := hY
  have hW : ofHoms (fun k => T.free.map (i k)) ≤ (trivialFibrations T.Algebra).llp := by
    rw [trivialFibrations_llp]
    rintro _ _ _ ⟨k⟩
    exact (hi k).mem
  have hZ : (trivialFibrations T.Algebra).llp (hX.to Z) :=
    antitone_llp ((le_llp_iff_le_rlp _ _).1 hW) _
      (transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp _ ℕ _
        ⟨RelativeCellComplex.transfiniteCompositionOfShape (fun k => T.free.map (i k)) c⟩)
  rw [trivialFibrations_llp] at hZ
  rw [isCofibrant_iff, cofibration_iff]
  refine MorphismProperty.of_retract (f := initial.to Y) (g := hX.to Z) ?_ hZ
  exact
    { i := Arrow.homMk (initial.to X) r.i (initial.hom_ext _ _)
      r := Arrow.homMk (hX.to (⊥_ T.Algebra)) r.r (hX.hom_ext _ _)
      retract := Arrow.hom_ext _ _ (initial.hom_ext (C := T.Algebra) _ _) (by simp) }

/-- With no cells (`ι` empty) a q-cofibrant `T`-algebra is initial: every cell algebra is then an
isomorphism out of an initial algebra. So a non-initial algebra is not q-cofibrant. -/
theorem IsQCofibrant.isInitial_of_isEmpty [IsEmpty ι] {i : ∀ k, A k ⟶ B k} {Y : T.Algebra}
    (hY : T.IsQCofibrant.{w} i Y) : Nonempty (IsInitial Y) := by
  obtain ⟨X, Z, hX, ⟨c⟩, ⟨r⟩⟩ := hY
  have h₁ : coproducts.{w} (ofHoms fun k => T.free.map (i k)) ≤ isomorphisms _ := by
    intro _ _ g hg
    rw [coproducts_iff] at hg
    obtain ⟨J, hg⟩ := hg
    have := colimitsOfShape_monotone (W₂ := isomorphisms T.Algebra)
      (fun _ _ _ h => by cases h; exact isEmptyElim ‹ι›) _ _ hg
    exact (isomorphisms T.Algebra).colimitsOfShape_le _ this
  have h₂ := (transfiniteCompositionsOfShape_monotone ℕ
    ((pushouts_monotone h₁).trans (pushouts_le (P := isomorphisms T.Algebra)))) _
    ⟨RelativeCellComplex.transfiniteCompositionOfShape (fun k => T.free.map (i k)) c⟩
  have : IsIso (hX.to Z) := transfiniteCompositionsOfShape_le (isomorphisms _) ℕ _ h₂
  let hZ : IsInitial Z := hX.ofIso (asIso (hX.to Z))
  exact ⟨IsInitial.ofUniqueHom (fun W => r.i ≫ hZ.to W) (fun W m => by
    rw [← Category.id_comp m, ← r.retract, Category.assoc]
    exact congrArg (r.i ≫ ·) (hZ.hom_ext _ _))⟩

end CategoryTheory.Monad
