/-
States of spheres as morphisms to rows of objects.
-/
import Canon.DefectTQFT.RTDefect.Data.Invariance
import Canon.Lemmas.DefectTQFT.RTDefect.TwoEnds

/-!
# Rows of states

With ends for its strands a state is a morphism from the unit to a row of objects.  This row is
linear in the state, so that the invariant states are a linear subspace.

## Main results

* `DefectTQFT.RTDefect.PointLabel.row`: the row of a state.
* `DefectTQFT.RTDefect.isInvariant_smul_add`: sums of invariant states.
-/

open CategoryTheory MonoidalCategory TensorCat BraidRep Braid

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

section Ends

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {Z : B}

/-- A morphism between single objects as a row of two ends. -/
theorem bendLower_one_one {X Y : Fin 1 → B} (c : ∀ i, 𝟙_ B ⟶ Z ⊗ X i) (z : ∀ i, Y i ⟶ Z)
    (g : X 0 ⟶ Y 0) :
    bendLower (n := 1) (m := 1) (Nat.add_comm 1 1) c (g ▷ 𝟙_ B ≫ colourUpper z) =
      pairRow (c 0 ≫ Z ◁ (g ≫ z 0)) :=
  (Category.comp_id _).trans (bend_eq_pairRow (c 0) g (z 0))

/-- A row of two upper ends. -/
theorem bendLower_zero_two {X : Fin 0 → B} (c : ∀ i, 𝟙_ B ⟶ Z ⊗ X i)
    (g : 𝟙_ B ⟶ orderedTensor fun _ : Fin 2 => Z) {z : Fin 2 → (Z ⟶ Z)} (hz : ∀ i, z i = 𝟙 Z) :
    bendLower (n := 0) (m := 2) (Nat.zero_add 2) c (g ≫ colourUpper z) = g := by
  obtain rfl : z = fun _ => 𝟙 Z := funext hz
  refine (Category.comp_id _).trans ((congrArg (g ≫ ·) ?_).trans (Category.comp_id g))
  have h : 𝟙 Z ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 (𝟙_ B)) = 𝟙 (Z ⊗ Z ⊗ 𝟙_ B) := by simp
  exact h

variable {k : Type*} [CommRing k] [Preadditive B] [Linear k B] [MonoidalPreadditive B]
  [MonoidalLinear k B]

/-- A row is linear in its morphism. -/
theorem bendLower_smul_add {n m N : ℕ} (h : n + m = N) {X : Fin n → B} (c : ∀ i, 𝟙_ B ⟶ Z ⊗ X i)
    (a : k) (f g : orderedTensor X ⟶ tensorPow Z m) :
    bendLower h c (a • f + g) = a • bendLower h c f + bendLower h c g := by
  induction n generalizing m with
  | zero =>
    have key {Y Y' Y'' : B} (f g : Y ⟶ Y') (e : Y' ⟶ Y'') :
        (a • f + g) ≫ e = a • f ≫ e + g ≫ e := by
      rw [Preadditive.add_comp, Linear.smul_comp]
    exact key f g _
  | succ n ih =>
    have key {A A' A'' Y Y' : B} (p : A ⟶ A') (q : A' ⟶ A'') (r : A'' ⟶ Z ⊗ Y) (f g : Y ⟶ Y') :
        p ≫ q ≫ r ≫ Z ◁ (a • f + g) = a • (p ≫ q ≫ r ≫ Z ◁ f) + p ≫ q ≫ r ≫ Z ◁ g := by
      simp
    exact (congrArg (bendLower (n := n) (m := m + 1) (by omega) fun i => c i.succ)
      (key _ _ _ f g)).trans (ih (m := m + 1) (by omega) (fun i => c i.succ) _ _)

end Ends

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- A state as a morphism to a row of objects `Z`, with the ends `c` and `z` of its strands. -/
abbrev PointLabel.row {d : SphereDrawing P E} {left right : ℕ}
    {back : ∀ b, Fin (d.marks b).length → ℕ} {e : IsEquator d left right back} (x : PointLabel e)
    {Z : (regionProduct E d.regions).carrier} (c : ∀ i, 𝟙_ _ ⟶ Z ⊗ (d.strand false i).obj)
    (z : ∀ i, (d.strand true i).obj ⟶ Z) : 𝟙_ _ ⟶ tensorPow Z (size d.marks) :=
  bendLower rfl c (x.hom ≫ colourUpper z)

/-- The invariant states are a linear subspace. -/
theorem isInvariant_smul_add {d : SphereDrawing P E} {left right : ℕ}
    {back : ∀ b, Fin (d.marks b).length → ℕ} {e : IsEquator d left right back}
    {x y z : PointLabel e} {a : k} {like}
    (h : x.hom = a • y.hom + z.hom) (hy : y.IsInvariant like) (hz : z.IsInvariant like) :
    x.IsInvariant like := by
  intro β π r hs ρ hρ Z c z'
  have key (c : ∀ i, 𝟙_ _ ⟶ Z ⊗ (d.strand false i).obj) (z' : ∀ i, (d.strand true i).obj ⟶ Z) :
      x.row c z' = a • y.row c z' + z.row c z' := by
    refine (congrArg (bendLower rfl c) ?_).trans (bendLower_smul_add rfl c a _ _)
    rw [h, Preadditive.add_comp, Linear.smul_comp]
  refine (congrArg (· ≫ _) (key _ _)).trans (Eq.trans ?_ (key _ _).symm)
  refine (Preadditive.add_comp _ _ _ _ _ _).trans (congrArg₂ (· + ·)
    ((Linear.smul_comp _ _ _ _ _ _).trans (congrArg (a • ·) ?_)) ?_)
  · exact hy β π r hs ρ hρ Z c z'
  · exact hz β π r hs ρ hρ Z c z'

end DefectTQFT.RTDefect
