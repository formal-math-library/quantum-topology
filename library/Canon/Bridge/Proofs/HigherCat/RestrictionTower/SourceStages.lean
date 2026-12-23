import Canon.Bridge.Proofs.HigherCat.RestrictionTower.Sources

/-!
# The stages of the iterated restrictions

The `j`-th iterated restriction at the stage `m` is the restriction of the source of one further
stage along one functor of indices: first along the functor of the stage `m`, then of the next
ones, or, the same, along the iterate built by composing on the other side.

## Main results

* `HigherCat.Bridge.stageEnd_eq_of_append`, `stage_eq`, `stageStep_heq`, `stageLeg_heq`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite

namespace HigherCat.Bridge

variable {E : Type} [SmallCategory E] {D : ℕ → Type} [∀ m, SmallCategory (D m)]
  (Φ : ∀ m, D m ⥤ E) (ι : ∀ m, D m ⥤ D (m + 1)) (hι : ∀ m, ι m ⋙ Φ (m + 1) = Φ m)
  (F : E ⥤ SSet.{u}) (T : ∀ m, D m ⥤ SSet.{u}) (s : ∀ m, T m ⟶ ι m ⋙ T (m + 1))
  (a : ∀ m, T m ⟶ Φ m ⋙ F)

/-- The stage at which the iterated restriction starts, with the functor to its indices. -/
def stageEnd : ∀ (_ m : ℕ), Σ N, D m ⥤ D N
  | 0, m => ⟨m, 𝟭 _⟩
  | j + 1, m => ⟨(stageEnd j (m + 1)).1, ι m ⋙ (stageEnd j (m + 1)).2⟩

/-- The iterated restriction as one restriction. -/
theorem stage_eq : ∀ j m, stage ι T j m = (stageEnd ι j m).2 ⋙ T (stageEnd ι j m).1
  | 0, _ => rfl
  | j + 1, m => congrArg (ι m ⋙ ·) (stage_eq j (m + 1))

/-- Restrictions of equal maps are equal. -/
theorem whiskerLeft_heq {A B : Type} [SmallCategory A] [SmallCategory B] (Ψ : A ⥤ B)
    {X X' Y Y' : B ⥤ SSet.{u}} (hX : X = X') (hY : Y = Y') {f : X ⟶ Y} {g : X' ⟶ Y'} (h : f ≍ g) :
    Functor.whiskerLeft Ψ f ≍ Functor.whiskerLeft Ψ g := by
  subst hX hY h
  rfl

/-- A composite with an equality is the map itself. -/
theorem comp_eqToHom_heq_of_heq {C : Type*} [Category C] {X Y Y' X' Y'' : C} {f : X ⟶ Y}
    (e : Y = Y') {g : X' ⟶ Y''} (h : f ≍ g) : f ≫ eqToHom e ≍ g := by
  subst e
  rwa [eqToHom_refl, Category.comp_id]

/-- The map between iterated restrictions as a restriction. -/
theorem stageStep_heq : ∀ j m,
    stageStep ι T s j m ≍ Functor.whiskerLeft (stageEnd ι j m).2 (s (stageEnd ι j m).1)
  | 0, m => HEq.rfl
  | j + 1, m => by
    refine whiskerLeft_heq (ι m) (stage_eq ι T j (m + 1)) ?_ (stageStep_heq j (m + 1))
    have : ∀ j m, stage ι T (j + 1) m =
        (stageEnd ι j m).2 ⋙ ι (stageEnd ι j m).1 ⋙ T ((stageEnd ι j m).1 + 1) := by
      intro j
      induction j with
      | zero => exact fun m => rfl
      | succ j ih => exact fun m => congrArg (ι m ⋙ ·) (ih (m + 1))
    exact this j (m + 1)

/-- The map to the restriction of `F` as a restriction. -/
theorem stageLeg_heq : ∀ j m,
    stageLeg Φ ι hι F T a j m ≍ Functor.whiskerLeft (stageEnd ι j m).2 (a (stageEnd ι j m).1)
  | 0, m => HEq.rfl
  | j + 1, m => by
    refine comp_eqToHom_heq_of_heq _
      (whiskerLeft_heq (ι m) (stage_eq ι T j (m + 1)) ?_ (stageLeg_heq j (m + 1)))
    have : ∀ j m, Φ m ⋙ F = (stageEnd ι j m).2 ⋙ Φ (stageEnd ι j m).1 ⋙ F := by
      intro j
      induction j with
      | zero => exact fun m => rfl
      | succ j ih =>
        exact fun m => (congrArg (· ⋙ F) (hι m)).symm.trans (congrArg (ι m ⋙ ·) (ih (m + 1)))
    exact this j (m + 1)

/-- One more step at the beginning is one more at the end. -/
theorem stageEnd_succ : ∀ j m,
    stageEnd ι (j + 1) m = ⟨(stageEnd ι j m).1 + 1, (stageEnd ι j m).2 ⋙ ι (stageEnd ι j m).1⟩
  | 0, _ => rfl
  | j + 1, m =>
    congrArg (fun e : Σ N, D (m + 1) ⥤ D N => (⟨e.1, ι m ⋙ e.2⟩ : Σ N, D m ⥤ D N))
      (stageEnd_succ j (m + 1))

/-- The iterate built by composing on the other side is the same. -/
theorem stageEnd_eq_of_append (A : ∀ m j, D m ⥤ D (m + j)) (h₀ : ∀ m, A m 0 = 𝟭 (D m))
    (h₁ : ∀ m j, A m (j + 1) = A m j ⋙ ι (m + j)) :
    ∀ m j, stageEnd ι j m = ⟨m + j, A m j⟩
  | m, 0 => (congrArg (fun Ψ => (⟨m, Ψ⟩ : Σ N, D m ⥤ D N)) (h₀ m)).symm
  | m, j + 1 => (stageEnd_succ ι j m).trans
      ((congrArg (fun e : Σ N, D m ⥤ D N => (⟨e.1 + 1, e.2 ⋙ ι e.1⟩ : Σ N, D m ⥤ D N))
        (stageEnd_eq_of_append A h₀ h₁ m j)).trans
          (congrArg (fun Ψ => (⟨m + (j + 1), Ψ⟩ : Σ N, D m ⥤ D N)) (h₁ m j)).symm)

/-- The iterated restriction, given the stage at which it starts. -/
theorem stage_eq_of_end {j m N : ℕ} {Ψ : D m ⥤ D N} (h : stageEnd ι j m = ⟨N, Ψ⟩) :
    stage ι T j m = Ψ ⋙ T N :=
  (stage_eq ι T j m).trans (congrArg (fun e : Σ N, D m ⥤ D N => e.2 ⋙ T e.1) h)

/-- The map between iterated restrictions, given the stage at which they start. -/
theorem stageStep_heq_of_end {j m N : ℕ} {Ψ : D m ⥤ D N} (h : stageEnd ι j m = ⟨N, Ψ⟩) :
    stageStep ι T s j m ≍ Functor.whiskerLeft Ψ (s N) := by
  refine (stageStep_heq ι T s j m).trans ?_
  rw [h]

/-- The map to the restriction of `F`, given the stage at which the iterated restriction starts. -/
theorem stageLeg_heq_of_end {j m N : ℕ} {Ψ : D m ⥤ D N} (h : stageEnd ι j m = ⟨N, Ψ⟩) :
    stageLeg Φ ι hι F T a j m ≍ Functor.whiskerLeft Ψ (a N) := by
  refine (stageLeg_heq Φ ι hι F T a j m).trans ?_
  rw [h]

end HigherCat.Bridge
