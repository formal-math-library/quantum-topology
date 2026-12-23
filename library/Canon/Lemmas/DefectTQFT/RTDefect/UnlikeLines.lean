/-
Points from which unlike lines leave.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.InvariantPoints
import Canon.Lemmas.FurtherTheory.RTDefect.ParallelLines
import Canon.Lemmas.FurtherNotions.RTDefect.LabelStrands

/-!
# Unlike lines at a point

The symmetries of the sphere around a point carry each line to a like one.  If two unlike lines
without walls leave a point, the symmetries only wind them around each other, and this changes no
state.

## Main results

* `DefectTQFT.RTDefect.isInvariant_of_unlike`: all states of two unlike lines are invariant.
-/

open CategoryTheory MonoidalCategory TensorCat BraidRep Braid
open DefectTQFT DefectTQFT.RTDefect DefectTQFT.StratifiedComplex FurtherTheory.RTDefect

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

section Row

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {Z : B}

/-- A row of two upper ends. -/
theorem bendLower_zero_pair {X : Fin 0 → B} (c : ∀ i, 𝟙_ B ⟶ Z ⊗ X i) {Y : Fin 2 → B}
    (g : 𝟙_ B ⟶ Y 0 ⊗ Y 1) (z : ∀ i, Y i ⟶ Z) :
    bendLower (n := 0) (m := 2) (Nat.zero_add 2) c ((g ≫ Y 0 ◁ (ρ_ (Y 1)).inv) ≫ colourUpper z) =
      pairRow (g ≫ (z 0 ⊗ₘ z 1)) := by
  refine (Category.comp_id _).trans ?_
  change (g ≫ Y 0 ◁ (ρ_ (Y 1)).inv) ≫ (z 0 ⊗ₘ (z 1 ⊗ₘ 𝟙 (𝟙_ B))) =
    (g ≫ (z 0 ⊗ₘ z 1)) ≫ Z ◁ (ρ_ Z).inv
  simp [MonoidalCategory.tensorHom_def]

variable [BraidedCategory B] {θ : 𝟭 B ≅ 𝟭 B}

/-- Winding two ends of objects of trivial twist around each other does not change their row. -/
theorem pairRow_comp_braidRow_of_twist (hθ : IsTwist θ) {X Y : B} (hX : θ.hom.app X = 𝟙 X)
    (hY : θ.hom.app Y = 𝟙 Y) (g : 𝟙_ B ⟶ X ⊗ Y) (x : X ⟶ Z) (y : Y ⟶ Z) (n : ℤ) :
    pairRow (g ≫ (x ⊗ₘ y)) ≫ braidRow Z 2 ((BraidGroup.σ (n := 2) (0 : Fin 1) ^ 2) ^ n) =
      pairRow (g ≫ (x ⊗ₘ y)) := by
  rw [pairRow_comp_braidRow hθ]
  congr 1
  have h {W : B} (hW : θ.hom.app W = 𝟙 W) (w : W ⟶ Z) : w ≫ (fullTurns θ (-n) Z).hom = w := by
    rw [comp_fullTurns, fullTurns_eq_refl hW]
    exact Category.id_comp w
  rw [bothTurns, ← tensorHom_def, Category.assoc, tensorHom_comp_tensorHom, h hX, h hY]

end Row

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- The end of a line without walls is not turned, and its object has trivial twist. -/
theorem eq_refl_of_isTurn {I : Finset ι} {X : StrandLabel P E I}
    {x : {x : LineLabel P E // loopRegions x.region ⊆ I}} (hX : X = .inl x) (hx : x.1.size = 0)
    {r : ℤ} {ρ : X.obj ≅ X.obj} (hρ : X.IsTurn r ρ) :
    ρ = CategoryTheory.Iso.refl _ ∧ (regionProduct E I).twist.hom.app X.obj = 𝟙 _ := by
  subst hX
  exact (isTurn_of_size_eq_zero hx x.2 hρ).2

/-- If two unlike lines without walls leave a point and no others meet there, all states are
invariant. -/
theorem isInvariant_of_unlike {d : SphereDrawing P E} {left right : ℕ}
    {back : ∀ b, Fin (d.marks b).length → ℕ} {hd : IsEquator d left right back}
    (hθ : IsTwist (regionProduct E d.regions).twist)
    (h₀ : (d.marks false).length = 0) (h₁ : (d.marks true).length = 2)
    {x y : {x : LineLabel P E // loopRegions x.region ⊆ d.regions}} (hxy : x ≠ y)
    (hx : x.1.size = 0) (hy : y.1.size = 0)
    (h : ∀ i : Fin (d.marks true).length, d.strand true i = .inl (if (i : ℕ) = 0 then x else y))
    (s : PointLabel hd) : ∃ like, s.IsInvariant like := by
  obtain ⟨sphere, h₁', regions, h₂', marks, h₃', h₄', h₅', strand, tangent, around, h₆'⟩ := d
  obtain ⟨a, b, hab⟩ := List.length_eq_two.1 h₁
  obtain rfl : marks = fun t => if t then [a, b] else [] :=
    funext (Bool.rec (List.length_eq_zero_iff.1 h₀) hab)
  have hx₀ : strand true (0 : Fin 2) = .inl x := h (0 : Fin 2)
  have hy₁ : strand true (1 : Fin 2) = .inl y := h (1 : Fin 2)
  refine ⟨hasLikeWalls_of_isLeft fun t i => ?_, fun β π r hs ρ hρ Z c z => ?_⟩
  · cases t
    · exact i.elim0
    · exact congrArg Sum.isLeft (h i)
  have hβ : BraidGroup.toPerm 2 β = 1 := by
    obtain ⟨hb, hl, hp⟩ := hs.1 ⟨true, (0 : Fin 2)⟩
    generalize π ⟨true, (0 : Fin 2)⟩ = q at hb hl hp
    obtain ⟨t, i⟩ := q
    obtain rfl : t = true := hb
    have key : ∀ i : Fin 2, strand true i = strand true (0 : Fin 2) → i = 0
      | 0, _ => rfl
      | 1, h => (hxy (Sum.inl_injective (hx₀.symm.trans (h.symm.trans hy₁)))).elim
    obtain rfl := key i hl
    have h0 : BraidGroup.toPerm 2 β 0 = 0 := hp.symm
    refine Equiv.ext fun
      | 0 => h0
      | 1 => ?_
    exact (by decide : ∀ i : Fin 2, i ≠ 0 → i = 1) _ fun h => absurd
      ((BraidGroup.toPerm 2 β).injective (h.trans h0.symm)) (by decide)
  obtain ⟨n, hn, -⟩ := exists_zpow_of_toPerm_eq_one hβ
  subst hn
  obtain ⟨e₀, t₀⟩ := eq_refl_of_isTurn hx₀ hx (hρ true (0 : Fin 2))
  obtain ⟨e₁, t₁⟩ := eq_refl_of_isTurn hy₁ hy (hρ true (1 : Fin 2))
  let X (i : Fin 2) := (strand true i).obj
  let g : 𝟙_ (regionProduct E regions).carrier ⟶ X 0 ⊗ X 1 := s.hom ≫ X 0 ◁ (ρ_ (X 1)).hom
  have hg : s.hom = g ≫ X 0 ◁ (ρ_ (X 1)).inv :=
    ((Category.assoc _ _ _).trans ((congrArg (s.hom ≫ ·) (whiskerLeft_hom_inv _ _)).trans
      (Category.comp_id _))).symm
  have key (z : ∀ i : Fin 2, X i ⟶ Z) (c : ∀ i : Fin 0, 𝟙_ _ ⟶ Z ⊗ (strand false i).obj) :
      bendLower (n := 0) (m := 2) (Nat.zero_add 2) c (s.hom ≫ colourUpper z) =
        pairRow (g ≫ (z 0 ⊗ₘ z 1)) := by
    rw [hg]
    exact bendLower_zero_pair c g z
  refine (congrArg (· ≫ _) (key (fun i => (ρ true i).hom ≫ z (strand true i)) _)).trans
    (Eq.trans ?_ (key (fun i => z (strand true i)) _).symm)
  have e {i : Fin 2} (h : ρ true i = CategoryTheory.Iso.refl _) :
      (ρ true i).hom ≫ z (strand true i) = z (strand true i) :=
    (congrArg (fun u => Iso.hom u ≫ z (strand true i)) h).trans (Category.id_comp _)
  refine (congrArg₂ (fun u v => pairRow (g ≫ (u ⊗ₘ v)) ≫ _) (e e₀) (e e₁)).trans ?_
  exact pairRow_comp_braidRow_of_twist hθ t₀ t₁ g _ _ n

end DefectTQFT.RTDefect
