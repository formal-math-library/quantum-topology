import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# The ghost lemma

A map of a triangulated category is a ghost for an object `U` if it is killed by all maps from its
target to translates of `U`. Composites of many ghosts to an object built from `U` are zero.

## Main definition

* `CategoryTheory.Triangulated.IsGhost`: composites of ghosts.

## Main result

* `CategoryTheory.Triangulated.exists_forall_isGhost`: **the ghost lemma**.
-/

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated ZeroObject

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] (U : C)

/-- Composites of `n` maps that are killed by all maps from their targets to translates of `U`. -/
def IsGhost : ℕ → ∀ {X Y : C}, (X ⟶ Y) → Prop
  | 0, _, _, _ => True
  | n + 1, X, Y, f => ∃ (Z : C) (g : X ⟶ Z) (h : Z ⟶ Y), IsGhost n g ∧
      (∀ (j : ℤ) (v : Y ⟶ U⟦j⟧), h ≫ v = 0) ∧ g ≫ h = f

variable {U} {X Y Z : C} {f : X ⟶ Y} {m n : ℕ}

/-- A ghost followed by any map is a ghost. -/
theorem IsGhost.comp (hf : IsGhost U n f) (g : Y ⟶ Z) : IsGhost U n (f ≫ g) := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨T, a, b, ha, hb, rfl⟩ := hf
    exact ⟨T, a, b ≫ g, ha, fun j v => by rw [assoc, hb], (assoc _ _ _).symm⟩

/-- A composite of ghosts can be cut at any place. -/
theorem IsGhost.exists_comp (hf : IsGhost U (m + n) f) :
    ∃ (T : C) (g : X ⟶ T) (h : T ⟶ Y), IsGhost U m g ∧ IsGhost U n h ∧ g ≫ h = f := by
  induction n generalizing Y with
  | zero => exact ⟨Y, f, 𝟙 Y, hf, trivial, comp_id f⟩
  | succ n ih =>
    obtain ⟨T, a, b, ha, hb, rfl⟩ := hf
    obtain ⟨T', g, h, hg, hh, rfl⟩ := ih ha
    exact ⟨T', g, h ≫ b, hg, ⟨T, h, b, hh, hb, rfl⟩, (assoc _ _ _).symm⟩

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The numbers of ghosts whose composites vanish add up in distinguished triangles. -/
theorem IsGhost.eq_zero_of_distTriang {T : Triangle C} (hT : T ∈ distTriang C)
    (hm : ∀ (X : C) (f : X ⟶ T.obj₁), IsGhost U m f → f = 0)
    (hn : ∀ (X : C) (f : X ⟶ T.obj₃), IsGhost U n f → f = 0) {f : X ⟶ T.obj₂}
    (hf : IsGhost U (m + n) f) : f = 0 := by
  obtain ⟨Y, g, h, hg, hh, rfl⟩ := hf.exists_comp
  obtain ⟨k, rfl⟩ := T.coyoneda_exact₂ hT h (hn _ _ (hh.comp _))
  rw [← assoc, hm _ _ (hg.comp k), zero_comp]

/-- **The ghost lemma.** For an object built from `U`, composites of many ghosts to it are zero. -/
theorem exists_forall_isGhost {S : C} (hS : ∀ (P : ObjectProperty C) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts], P U → P S) :
    ∃ n, ∀ (X : C) (f : X ⟶ S), IsGhost U n f → f = 0 := by
  let P : ObjectProperty C := fun S => ∃ n, ∀ (a : ℤ) (X : C) (f : X ⟶ S⟦a⟧), IsGhost U n f → f = 0
  have hret : P.IsStableUnderRetracts := ⟨fun {X Y} r ⟨n, hn⟩ => ⟨n, fun a T f hf => by
    have h := hn a T (f ≫ r.i⟦a⟧' ) (hf.comp _)
    rw [← comp_id f, ← Functor.map_id, ← r.retract, Functor.map_comp, ← assoc, h, zero_comp]⟩⟩
  have : P.IsClosedUnderIsomorphisms := inferInstance
  have h₂ : P.IsTriangulatedClosed₂ := .mk' fun T hT ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, fun a _ _ =>
    IsGhost.eq_zero_of_distTriang (Triangle.shift_distinguished _ hT a) (hm a) (hn a)⟩
  have h₃ : P.IsStableUnderShift ℤ := ⟨fun b => ⟨fun S ⟨n, hn⟩ => ⟨n, fun a X f hf => by
    rw [← cancel_mono ((shiftFunctorAdd C b a).inv.app S), zero_comp]
    exact hn _ X _ (hf.comp _)⟩⟩⟩
  have : P.IsTriangulated := { exists_zero := ⟨0, isZero_zero C, 0, fun a X f _ =>
    ((shiftFunctor C a).map_isZero (isZero_zero C)).eq_of_tgt _ _⟩ }
  obtain ⟨n, hn⟩ := hS P ⟨1, fun a X f ⟨Z, g, h, _, hh, e⟩ => by
    rw [← e, ← comp_id h, hh, comp_zero]⟩
  refine ⟨n, fun X f hf => ?_⟩
  rw [← cancel_mono ((shiftFunctorZero C ℤ).inv.app S), zero_comp]
  exact hn 0 X _ (hf.comp _)

end CategoryTheory.Triangulated
