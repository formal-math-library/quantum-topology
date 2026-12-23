/-
Disjoint unions of finitely many extended surfaces and the spaces of a modular functor.
-/
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Surfaces put together from finitely many surfaces

The axioms of a modular functor speak of the disjoint union of two surfaces.  Here finitely many
surfaces are put together, one after the other, and the space of the whole is the tensor product of
their spaces.

## Main definitions

* `ComplementaryLemmas.SurfaceUnion`: a disjoint union of two extended surfaces.
* `ComplementaryLemmas.SurfaceSum`: a surface put together from finitely many ones.
* `ComplementaryLemmas.SurfaceSum.label`, `ComplementaryLemmas.SurfaceSum.iso`: its labellings and its space.
-/

open ModularFunctor.LabelSet TensorProduct

noncomputable section

namespace ComplementaryLemmas

/-- A tensor product of finitely many modules as that of the first module and of all others. -/
def unconsTensor {n : ℕ} (M : Fin (n + 1) → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℂ (M i)] : (⨂[ℂ] i, M i) ≃ₗ[ℂ] M 0 ⊗[ℂ] (⨂[ℂ] i : Fin n, M i.succ) :=
  let e : Fin (n + 1) ≃ Unit ⊕ Fin n := ⟨Fin.cases (.inl ()) .inr, Sum.elim (fun _ => 0) Fin.succ,
    by intro i; cases i using Fin.cases <;> simp, by rintro (_ | i) <;> simp⟩
  PiTensorProduct.reindex ℂ M e ≪≫ₗ
    (PiTensorProduct.tmulEquivDep ℂ fun j => M (e.symm j)).symm ≪≫ₗ
      TensorProduct.congr (PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ => M 0) ())
        (.refl ℂ _)

theorem unconsTensor_tprod {n : ℕ} (M : Fin (n + 1) → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℂ (M i)] (x : ∀ i, M i) :
    unconsTensor M (⨂ₜ[ℂ] i, x i) = x 0 ⊗ₜ[ℂ] (⨂ₜ[ℂ] i : Fin n, x i.succ) := by
  let e : Fin (n + 1) ≃ Unit ⊕ Fin n := ⟨Fin.cases (.inl ()) .inr, Sum.elim (fun _ => 0) Fin.succ,
    by intro i; cases i using Fin.cases <;> simp, by rintro (_ | i) <;> simp⟩
  exact congrArg (TensorProduct.congr (PiTensorProduct.subsingletonEquiv (R := ℂ)
    (s := fun _ => M 0) ()) (.refl ℂ (⨂[ℂ] i : Fin n, M i.succ)))
      ((congrArg (PiTensorProduct.tmulEquivDep ℂ fun j => M (e.symm j)).symm
        (PiTensorProduct.reindex_tprod e x)).trans
          (PiTensorProduct.tmulEquivDep_symm_apply ..)) |>.trans
            (congrArg (· ⊗ₜ[ℂ] _) (PiTensorProduct.subsingletonEquiv_apply_tprod ..))

/-- A disjoint union of two extended surfaces, whose boundary circles are those of the two. -/
structure SurfaceUnion (Y₁ Y₂ : ExtendedSurface) where
  /-- The union. -/
  surface : ExtendedSurface
  /-- The boundary circles of the union. -/
  circle : Y₁.boundaryIndex ⊕ Y₂.boundaryIndex ≃ surface.boundaryIndex
  /-- The points of the union. -/
  split : surface.carrier ≃ₜ Y₁.carrier ⊕ Y₂.carrier
  /-- The circles of the union are parametrised as those of the two surfaces. -/
  split_param (i) (t : stdPLCircle) :
    split (surface.param (circle i) t) = Sum.map (Y₁.param · t) (Y₂.param · t) i
  /-- The union is a disjoint union, whatever the labels of the circles. -/
  isDisjointUnionVia {L : Type} [ModularFunctor.LabelSet L] (l₁ : Y₁.boundaryIndex → L)
    (l₂ : Y₂.boundaryIndex → L) : LabeledExtendedSurface.IsDisjointUnionVia ⟨Y₁, l₁⟩ ⟨Y₂, l₂⟩
      ⟨surface, Sum.elim l₁ l₂ ∘ circle.symm⟩ split

/-- The space of a disjoint union as the tensor product of the two spaces. -/
def SurfaceUnion.iso {Y₁ Y₂ : ExtendedSurface} (U : SurfaceUnion Y₁ Y₂) {L : Type}
    [ModularFunctor.LabelSet L] [Finite L] (V : ModularFunctor L) (l₁ : Y₁.boundaryIndex → L)
    (l₂ : Y₂.boundaryIndex → L) : V.space ⟨U.surface, Sum.elim l₁ l₂ ∘ U.circle.symm⟩ ≃ₗ[ℂ]
      V.space ⟨Y₁, l₁⟩ ⊗[ℂ] V.space ⟨Y₂, l₂⟩ :=
  V.disjointUnion.iso U.split (U.isDisjointUnionVia l₁ l₂)

theorem SurfaceUnion.subsingleton_left {Y₁ Y₂ : ExtendedSurface} (U : SurfaceUnion Y₁ Y₂) {L : Type}
    [ModularFunctor.LabelSet L] [Finite L] (V : ModularFunctor L) (l₁ : Y₁.boundaryIndex → L)
    (l₂ : Y₂.boundaryIndex → L) (h : Subsingleton (V.space ⟨Y₁, l₁⟩)) :
    Subsingleton (V.space ⟨U.surface, Sum.elim l₁ l₂ ∘ U.circle.symm⟩) :=
  have : Subsingleton (V.space ⟨Y₁, l₁⟩ ⊗[ℂ] V.space ⟨Y₂, l₂⟩) := inferInstance
  (U.iso V l₁ l₂).toEquiv.subsingleton

theorem SurfaceUnion.subsingleton_right {Y₁ Y₂ : ExtendedSurface} (U : SurfaceUnion Y₁ Y₂)
    {L : Type} [ModularFunctor.LabelSet L] [Finite L] (V : ModularFunctor L)
    (l₁ : Y₁.boundaryIndex → L) (l₂ : Y₂.boundaryIndex → L) (h : Subsingleton (V.space ⟨Y₂, l₂⟩)) :
    Subsingleton (V.space ⟨U.surface, Sum.elim l₁ l₂ ∘ U.circle.symm⟩) :=
  have : Subsingleton (V.space ⟨Y₁, l₁⟩ ⊗[ℂ] V.space ⟨Y₂, l₂⟩) := inferInstance
  (U.iso V l₁ l₂).toEquiv.subsingleton

/-- The surface `Z` is put together from the surfaces `Y 0, …, Y n` by disjoint unions, one surface
after the other. -/
inductive SurfaceSum : {n : ℕ} → (Fin (n + 1) → ExtendedSurface) → ExtendedSurface → Type 1
  /-- One surface. -/
  | single (Y : Fin 1 → ExtendedSurface) : SurfaceSum Y (Y 0)
  /-- The disjoint union of the first surface and of what the others are put together to. -/
  | cons {n : ℕ} {Y : Fin (n + 2) → ExtendedSurface} {Z : ExtendedSurface} :
      SurfaceSum (fun i => Y i.succ) Z → (U : SurfaceUnion (Y 0) Z) → SurfaceSum Y U.surface

namespace SurfaceSum

/-- The boundary circle `k` of the surface `Y i` in `Z`. -/
def circle : {n : ℕ} → {Y : Fin (n + 1) → ExtendedSurface} → {Z : ExtendedSurface} →
    SurfaceSum Y Z → (i : Fin (n + 1)) → (Y i).boundaryIndex → Z.boundaryIndex
  | _, _, _, .single _, 0 => id
  | _, _, _, .cons s U, i => Fin.cases (fun k => U.circle (.inl k))
      (fun i k => U.circle (.inr (s.circle i k))) i

variable {L : Type}

/-- The labelling of `Z` made up of labellings of the surfaces `Y i`. -/
def label : {n : ℕ} → {Y : Fin (n + 1) → ExtendedSurface} → {Z : ExtendedSurface} →
    SurfaceSum Y Z → (∀ i, (Y i).boundaryIndex → L) → Z.boundaryIndex → L
  | _, _, _, .single _, l => l 0
  | _, _, _, .cons s U, l => Sum.elim (l 0) (s.label fun i => l i.succ) ∘ U.circle.symm

theorem label_circle {n : ℕ} {Y : Fin (n + 1) → ExtendedSurface} {Z : ExtendedSurface}
    (s : SurfaceSum Y Z) (l : ∀ i, (Y i).boundaryIndex → L) (i : Fin (n + 1))
    (k : (Y i).boundaryIndex) : s.label l (s.circle i k) = l i k := by
  induction s with
  | single Y => obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0; rfl
  | cons s U ih => cases i using Fin.cases <;> simp [label, circle, ih]

/-- Every boundary circle comes from one of the surfaces. -/
theorem exists_circle {n : ℕ} {Y : Fin (n + 1) → ExtendedSurface} {Z : ExtendedSurface}
    (s : SurfaceSum Y Z) (k : Z.boundaryIndex) : ∃ i j, s.circle i j = k := by
  induction s with
  | single Y => exact ⟨0, k, rfl⟩
  | cons s U ih =>
    obtain ⟨k | k, rfl⟩ := U.circle.surjective k
    · exact ⟨0, k, rfl⟩
    · obtain ⟨i, j, rfl⟩ := ih k
      exact ⟨i.succ, j, rfl⟩

/-- Every labelling of `Z` is made up of its restrictions to the surfaces `Y i`. -/
theorem label_restrict {n : ℕ} {Y : Fin (n + 1) → ExtendedSurface} {Z : ExtendedSurface}
    (s : SurfaceSum Y Z) (l : Z.boundaryIndex → L) : s.label (fun i k => l (s.circle i k)) = l := by
  funext k
  obtain ⟨i, j, rfl⟩ := s.exists_circle k
  exact s.label_circle _ i j

variable [ModularFunctor.LabelSet L] [Finite L]

/-- The space of `Z` as the tensor product of the spaces of the surfaces `Y i`. -/
def iso (V : ModularFunctor L) : {n : ℕ} → {Y : Fin (n + 1) → ExtendedSurface} →
    {Z : ExtendedSurface} → (s : SurfaceSum Y Z) → (l : ∀ i, (Y i).boundaryIndex → L) →
      V.space ⟨Z, s.label l⟩ ≃ₗ[ℂ] ⨂[ℂ] i, (V.space ⟨Y i, l i⟩ : Type)
  | _, Y, _, .single _, l => (PiTensorProduct.subsingletonEquiv (R := ℂ)
      (s := fun i : Fin 1 => (V.space ⟨Y i, l i⟩ : Type)) 0).symm
  | _, Y, _, .cons s U, l => U.iso V (l 0) (s.label fun i => l i.succ) ≪≫ₗ
      TensorProduct.congr (.refl ℂ _) (s.iso V fun i => l i.succ) ≪≫ₗ
        (unconsTensor fun i => (V.space ⟨Y i, l i⟩ : Type)).symm

/-- If one of the surfaces has the zero space then so has `Z`. -/
theorem subsingleton (V : ModularFunctor L) {n : ℕ} {Y : Fin (n + 1) → ExtendedSurface}
    {Z : ExtendedSurface} (s : SurfaceSum Y Z) (l : ∀ i, (Y i).boundaryIndex → L) (i : Fin (n + 1))
    (h : Subsingleton (V.space ⟨Y i, l i⟩)) : Subsingleton (V.space ⟨Z, s.label l⟩) := by
  induction s with
  | single Y =>
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    exact h
  | cons s U ih =>
    cases i using Fin.cases with
    | zero => exact U.subsingleton_left V _ _ h
    | succ i => exact U.subsingleton_right V _ _ (ih (fun i => l i.succ) i h)

end SurfaceSum

end ComplementaryLemmas
