import Canon.CategoryTheory.Monoidal.AlgebraObject.Bimodule.Bilinear
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.GroupTheory.Perm.Fin

namespace BimodBilinearSanity

open CategoryTheory MonoidalCategory MonObj

/-- `S₃` as a monoid object in the category of types. -/
local notation "𝕊" => MonTypeEquivalenceMon.inverse.obj (MonCat.of (Equiv.Perm (Fin 3)))

/-- The map `(m, n) ↦ g * m * n` of `S₃ × S₃` to `S₃`. -/
local notation "gLeft[" g "]" =>
  (TypeCat.ofHom fun p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) =>
      g * Prod.fst p * Prod.snd p :
    Bimod.X (Bimod.regular 𝕊) ⊗ Bimod.X (Bimod.regular 𝕊) ⟶ Bimod.X (Bimod.regular 𝕊))

/-- The map `(m, n) ↦ m * g * n` of `S₃ × S₃` to `S₃`. -/
local notation "gMid[" g "]" =>
  (TypeCat.ofHom fun p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) =>
      Prod.fst p * g * Prod.snd p :
    Bimod.X (Bimod.regular 𝕊) ⊗ Bimod.X (Bimod.regular 𝕊) ⟶ Bimod.X (Bimod.regular 𝕊))

/-- The map `(m, n) ↦ m * n * g` of `S₃ × S₃` to `S₃`. -/
local notation "gRight[" g "]" =>
  (TypeCat.ofHom fun p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) =>
      Prod.fst p * Prod.snd p * g :
    Bimod.X (Bimod.regular 𝕊) ⊗ Bimod.X (Bimod.regular 𝕊) ⟶ Bimod.X (Bimod.regular 𝕊))

/-- Multiplication `S₃ × S₃ → S₃`, `(m, n) ↦ m * n`, is a bilinear map of the regular
`S₃`-`S₃`-bimodules: each square is an instance of associativity in `S₃`.
See more: Lurie, Higher Algebra, §4.4, unnumbered, pdf pp. 556–557.
Catalogue: ht-def-bilinear-map-2. -/
theorem isBilinearMap_permMul :
    Bimod.IsBilinearMap (Bimod.regular 𝕊) (Bimod.regular 𝕊) (Bimod.regular 𝕊)
      (TypeCat.ofHom fun p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) =>
        Prod.fst p * Prod.snd p) where
  left := by
    ext ⟨a, m, n⟩
    exact (_root_.mul_assoc (G := Equiv.Perm (Fin 3)) a m n).symm
  middle := by
    ext ⟨⟨m, b⟩, n⟩
    exact _root_.mul_assoc (G := Equiv.Perm (Fin 3)) m b n
  right := by
    ext ⟨⟨m, n⟩, c⟩
    exact _root_.mul_assoc (G := Equiv.Perm (Fin 3)) m n c

/-- The left action of a bimodule is a bilinear map; at the regular `S₃`-bimodule this is the
multiplication of `S₃` once more, now obtained from the general statement.
See more: Lurie, Higher Algebra, §4.4, unnumbered, pdf pp. 556–557.
Catalogue: ht-def-bilinear-map-2. -/
theorem isBilinearMap_perm_mu :
    Bimod.IsBilinearMap (Bimod.regular 𝕊) (Bimod.regular 𝕊) (Bimod.regular 𝕊) μ[Mon.X 𝕊] :=
  Bimod.isBilinearMap_mul 𝕊

/-- `(m, n) ↦ m * (0 1) * n` satisfies the left and the right square, since the transposition
sits between the two arguments.
See more: Lurie, Higher Algebra, §4.4, unnumbered, pdf pp. 556–557.
Catalogue: ht-def-bilinear-map-2. -/
theorem gMid_outer_squares :
    (Mon.X 𝕊 ◁ gMid[Equiv.swap 0 1] ≫ (Bimod.regular 𝕊).actLeft =
      (α_ _ _ _).inv ≫ (Bimod.regular 𝕊).actLeft ▷ _ ≫ gMid[Equiv.swap 0 1]) ∧
    (gMid[Equiv.swap 0 1] ▷ Mon.X 𝕊 ≫ (Bimod.regular 𝕊).actRight =
      (α_ _ _ _).hom ≫ _ ◁ (Bimod.regular 𝕊).actRight ≫ gMid[Equiv.swap 0 1]) := by
  constructor
  · ext ⟨a, m, n⟩
    exact (by intro a m n; simp only [_root_.mul_assoc] : ∀ a m n : Equiv.Perm (Fin 3),
      a * (m * Equiv.swap 0 1 * n) = a * m * Equiv.swap 0 1 * n) a m n
  · ext ⟨⟨m, n⟩, c⟩
    exact (by intro m n c; simp only [_root_.mul_assoc] : ∀ m n c : Equiv.Perm (Fin 3),
      m * Equiv.swap 0 1 * n * c = m * Equiv.swap 0 1 * (n * c)) m n c

/-- ... but `(m, n) ↦ m * (0 1) * n` is not a bilinear map: the middle square fails at
`m = n = 1`, `b = (0 2)`, because `(0 2) (0 1) ≠ (0 1) (0 2)`. A reading of the passage that
keeps only the outer squares (the map is `A`-linear on the left and `C`-linear on the right)
would accept it.
See more: Lurie, Higher Algebra, §4.4, unnumbered, pdf pp. 556–557.
Catalogue: ht-def-bilinear-map-2. -/
theorem not_isBilinearMap_gMid :
    ¬ Bimod.IsBilinearMap (Bimod.regular 𝕊) (Bimod.regular 𝕊) (Bimod.regular 𝕊)
      gMid[Equiv.swap 0 1] := by
  intro h
  have h' : (1 : Equiv.Perm (Fin 3)) * Equiv.swap 0 2 * Equiv.swap 0 1 * 1 =
      1 * Equiv.swap 0 1 * (Equiv.swap 0 2 * 1) :=
    ConcreteCategory.congr_hom h.middle
      (((1, Equiv.swap 0 2), 1) : (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) × Equiv.Perm (Fin 3))
  revert h'
  decide

/-- `(m, n) ↦ (0 1) * m * n` satisfies the middle and the right square.
See more: Lurie, Higher Algebra, §4.4, unnumbered, pdf pp. 556–557.
Catalogue: ht-def-bilinear-map-2. -/
theorem gLeft_middle_right_squares :
    ((Bimod.regular 𝕊).actRight ▷ _ ≫ gLeft[Equiv.swap 0 1] =
      (α_ _ _ _).hom ≫ _ ◁ (Bimod.regular 𝕊).actLeft ≫ gLeft[Equiv.swap 0 1]) ∧
    (gLeft[Equiv.swap 0 1] ▷ Mon.X 𝕊 ≫ (Bimod.regular 𝕊).actRight =
      (α_ _ _ _).hom ≫ _ ◁ (Bimod.regular 𝕊).actRight ≫ gLeft[Equiv.swap 0 1]) := by
  constructor
  · ext ⟨⟨m, b⟩, n⟩
    exact (by intro m b n; simp only [_root_.mul_assoc] : ∀ m b n : Equiv.Perm (Fin 3),
      Equiv.swap 0 1 * (m * b) * n = Equiv.swap 0 1 * m * (b * n)) m b n
  · ext ⟨⟨m, n⟩, c⟩
    exact (by intro m n c; simp only [_root_.mul_assoc] : ∀ m n c : Equiv.Perm (Fin 3),
      Equiv.swap 0 1 * m * n * c = Equiv.swap 0 1 * m * (n * c)) m n c

/-- ... but `(m, n) ↦ (0 1) * m * n` is not a bilinear map: the left square fails at
`m = n = 1`, `a = (0 2)`. A reading that keeps only the balancing square (a ⸤balanced⸥ map, as
in the coequalizer `M ⊗ B ⊗ N ⇉ M ⊗ N` alone) would accept it.
See more: Lurie, Higher Algebra, §4.4, unnumbered, pdf pp. 556–557.
Catalogue: ht-def-bilinear-map-2. -/
theorem not_isBilinearMap_gLeft :
    ¬ Bimod.IsBilinearMap (Bimod.regular 𝕊) (Bimod.regular 𝕊) (Bimod.regular 𝕊)
      gLeft[Equiv.swap 0 1] := by
  intro h
  have h' : Equiv.swap (0 : Fin 3) 2 * (Equiv.swap 0 1 * 1 * 1) =
      Equiv.swap 0 1 * (Equiv.swap 0 2 * 1) * 1 :=
    ConcreteCategory.congr_hom h.left
      ((Equiv.swap 0 2, (1, 1)) : Equiv.Perm (Fin 3) × (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)))
  revert h'
  decide

/-- `(m, n) ↦ m * n * (0 1)` satisfies the left and the middle square, yet it is not a bilinear
map: the right square fails at `m = n = 1`, `c = (0 2)`. A reading that keeps only the left
and the balancing square would accept it.
See more: Lurie, Higher Algebra, §4.4, unnumbered, pdf pp. 556–557.
Catalogue: ht-def-bilinear-map-2. -/
theorem gRight_left_middle_not_right :
    (Mon.X 𝕊 ◁ gRight[Equiv.swap 0 1] ≫ (Bimod.regular 𝕊).actLeft =
      (α_ _ _ _).inv ≫ (Bimod.regular 𝕊).actLeft ▷ _ ≫ gRight[Equiv.swap 0 1]) ∧
    ((Bimod.regular 𝕊).actRight ▷ _ ≫ gRight[Equiv.swap 0 1] =
      (α_ _ _ _).hom ≫ _ ◁ (Bimod.regular 𝕊).actLeft ≫ gRight[Equiv.swap 0 1]) ∧
    ¬ Bimod.IsBilinearMap (Bimod.regular 𝕊) (Bimod.regular 𝕊) (Bimod.regular 𝕊)
      gRight[Equiv.swap 0 1] := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨a, m, n⟩
    exact (by intro a m n; simp only [_root_.mul_assoc] : ∀ a m n : Equiv.Perm (Fin 3),
      a * (m * n * Equiv.swap 0 1) = a * m * n * Equiv.swap 0 1) a m n
  · ext ⟨⟨m, b⟩, n⟩
    exact (by intro m b n; simp only [_root_.mul_assoc] : ∀ m b n : Equiv.Perm (Fin 3),
      m * b * n * Equiv.swap 0 1 = m * (b * n) * Equiv.swap 0 1) m b n
  · intro h
    have h' : (1 : Equiv.Perm (Fin 3)) * 1 * Equiv.swap 0 1 * Equiv.swap 0 2 =
        1 * (1 * Equiv.swap 0 2) * Equiv.swap 0 1 :=
      ConcreteCategory.congr_hom h.right
        (((1, 1), Equiv.swap 0 2) : (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) × Equiv.Perm (Fin 3))
    revert h'
    decide

end BimodBilinearSanity
