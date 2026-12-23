import Canon.AlgebraicTopology.Chromatic.FractureSquare
import Canon.AlgebraicTopology.Chromatic.Filtration
import Mathlib.CategoryTheory.Monoidal.Preadditive

universe v u

open CategoryTheory Limits MonoidalCategory Pretriangulated

namespace FractureSquareSanity

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- `A ⊗ W` is zero when `A` is, in a monoidal preadditive category. -/
theorem isZero_tensor_of_isZero [MonoidalPreadditive C] {A : C} (hA : IsZero A) (W : C) :
    IsZero (A ⊗ W) := by
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.id_whiskerRight, hA.eq_of_src (𝟙 A) 0,
    MonoidalPreadditive.zero_whiskerRight]

omit [Preadditive C] [MonoidalCategory C] in
/-- For a reflective full subcategory `P` and `g : A ⟶ B` with `P B`, the adjoint map
`ι (reflector A) ⟶ B` restricts along the unit to `g`. -/
theorem unit_comp_map_homEquiv_symm (P : ObjectProperty C) [Reflective P.ι] {A B : C} (hB : P B)
    (g : A ⟶ B) : (reflectorAdjunction P.ι).unit.app A ≫
      P.ι.map (((reflectorAdjunction P.ι).homEquiv A ⟨B, hB⟩).symm g) = g :=
  (Adjunction.homEquiv_unit ..).symm.trans (Equiv.apply_symm_apply _ g)

variable [HasShift C ℤ]

/-- For `n < 0` every object is `L_n`-acyclic, so the `L_n`-local objects are the zero objects. -/
theorem chromaticLocal_iff_isZero_of_neg (K : ℕ → C) {n : ℤ} (hn : n < 0) (Y : C) :
    chromaticLocal K n Y ↔ IsZero Y := by
  refine ⟨fun h => ?_, fun h W f _ => h.eq_of_tgt _ _⟩
  rw [IsZero.iff_id_eq_zero]
  exact h (𝟙 Y) fun i hi => absurd hi (by omega)

/-- `L_{-1} = 0`: the `L_{-1}`-local objects are exactly the zero objects. -/
theorem chromaticLocal_neg_one_iff (K : ℕ → C) (Y : C) : chromaticLocal K (-1) Y ↔ IsZero Y :=
  chromaticLocal_iff_isZero_of_neg K (by omega) Y

/-- `L_0` is Bousfield localization at `K(0)` alone: the `L_0`-local objects are the right
orthogonal of the `K(0)`-acyclics. -/
theorem chromaticLocal_zero_eq (K : ℕ → C) :
    chromaticLocal K 0 =
      ObjectProperty.rightOrthogonal fun W => ∀ (k : ℤ) (f : (𝟙_ C)⟦k⟧ ⟶ K 0 ⊗ W), f = 0 := by
  unfold chromaticLocal
  congr 1
  funext W
  apply propext
  constructor
  · intro h
    exact h 0 (by omega)
  · intro h i hi
    obtain rfl : i = 0 := by omega
    exact h

/-- If `K(n) = 0`, every object is `K(n)`-acyclic: the `K(n)`-local objects are the right
orthogonal of all objects. -/
theorem moravaLocal_eq_of_isZero [MonoidalPreadditive C] (K : ℕ → C) (n : ℕ) (hK : IsZero (K n)) :
    moravaLocal K n = ObjectProperty.rightOrthogonal fun _ => True := by
  unfold moravaLocal
  congr 1
  funext W
  exact propext ⟨fun _ => trivial, fun _ k f => (isZero_tensor_of_isZero hK W).eq_of_tgt _ _⟩

/-- `moravaLocal K n` is `Chromatic.Filtration`'s `K`-local class `isKLocal` at `K(n)`: the same
right orthogonal of the `K(n)`-acyclics, not a second carrier. -/
theorem moravaLocal_eq_isKLocal (K : ℕ → C) (n : ℕ) : moravaLocal K n = isKLocal (K n) := rfl

/-- If `K(n) = 0`, the `K(n)`-local objects are exactly the zero objects. -/
theorem moravaLocal_iff_isZero_of_isZero [MonoidalPreadditive C] (K : ℕ → C) (n : ℕ)
    (hK : IsZero (K n)) (Y : C) : moravaLocal K n Y ↔ IsZero Y := by
  rw [moravaLocal_eq_of_isZero K n hK]
  refine ⟨fun h => ?_, fun h W f _ => h.eq_of_tgt _ _⟩
  rw [IsZero.iff_id_eq_zero]
  exact h (𝟙 Y) trivial

/-- The tower map `L_n X → L_{n-1} X` restricts along the unit `X → L_n X` to the unit
`X → L_{n-1} X`. -/
theorem unit_comp_chromaticTowerMap (K : ℕ → C) (n : ℤ) [Reflective (chromaticLocal K n).ι]
    [Reflective (chromaticLocal K (n - 1)).ι] (X : C) :
    (reflectorAdjunction (chromaticLocal K n).ι).unit.app X ≫ chromaticTowerMap K n X =
      (reflectorAdjunction (chromaticLocal K (n - 1)).ι).unit.app X :=
  unit_comp_map_homEquiv_symm (chromaticLocal K n) _ _

/-- On an `L_{n-1}`-local `X` the tower map `L_n X → L_{n-1} X` is an isomorphism. -/
theorem isIso_chromaticTowerMap_of_local (K : ℕ → C) (n : ℤ) [Reflective (chromaticLocal K n).ι]
    [Reflective (chromaticLocal K (n - 1)).ι] (X : C) (hX : chromaticLocal K (n - 1) X) :
    IsIso (chromaticTowerMap K n X) := by
  have : IsIso ((reflectorAdjunction (chromaticLocal K n).ι).unit.app X) :=
    Functor.essImage.unit_isIso ((chromaticLocal K n).ι.obj_mem_essImage
      ⟨X, fun _ f hW => hX f fun i hi => hW i (by omega)⟩)
  have : IsIso ((reflectorAdjunction (chromaticLocal K n).ι).unit.app X ≫
      chromaticTowerMap K n X) := by
    rw [unit_comp_chromaticTowerMap]
    exact Functor.essImage.unit_isIso ((chromaticLocal K (n - 1)).ι.obj_mem_essImage ⟨X, hX⟩)
  exact IsIso.of_isIso_comp_left ((reflectorAdjunction (chromaticLocal K n).ι).unit.app X)
    (chromaticTowerMap K n X)

/-- The top map `L_n X → L_{K(n)} X` restricts along `X → L_n X` to the unit `X → L_{K(n)} X`. -/
theorem chromaticFractureSquare_unit_comp_f₁₂ (K : ℕ → C) (n : ℕ)
    [Reflective (chromaticLocal K n).ι] [Reflective (chromaticLocal K ((n : ℤ) - 1)).ι]
    [Reflective (moravaLocal K n).ι] (X : C) :
    (reflectorAdjunction (chromaticLocal K n).ι).unit.app X ≫
        (chromaticFractureSquare K n X).f₁₂ =
      (reflectorAdjunction (moravaLocal K n).ι).unit.app X :=
  unit_comp_map_homEquiv_symm (chromaticLocal K n) _ _

/-- The top-right corner `L_{K(n)} X` is `K(n)`-local. -/
theorem chromaticFractureSquare_X₂_moravaLocal (K : ℕ → C) (n : ℕ)
    [Reflective (chromaticLocal K n).ι] [Reflective (chromaticLocal K ((n : ℤ) - 1)).ι]
    [Reflective (moravaLocal K n).ι] (X : C) :
    moravaLocal K n (chromaticFractureSquare K n X).X₂ :=
  ((reflector (moravaLocal K n).ι).obj X).property

/-- The bottom-right corner is `L_{n-1} L_{K(n)} X` (not `L_{K(n)} L_{n-1} X`): it is
`L_{n-1}`-local. -/
theorem chromaticFractureSquare_X₄_chromaticLocal (K : ℕ → C) (n : ℕ)
    [Reflective (chromaticLocal K n).ι] [Reflective (chromaticLocal K ((n : ℤ) - 1)).ι]
    [Reflective (moravaLocal K n).ι] (X : C) :
    chromaticLocal K ((n : ℤ) - 1) (chromaticFractureSquare K n X).X₄ :=
  ((reflector (chromaticLocal K ((n : ℤ) - 1)).ι).obj
    ((moravaLocal K n).ι.obj ((reflector (moravaLocal K n).ι).obj X))).property

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Every `X` has an `n`-th monochromatic layer (a fibre of the tower map exists). -/
theorem monochromaticLayer_nonempty (K : ℕ → C) (n : ℕ) [Reflective (chromaticLocal K n).ι]
    [Reflective (chromaticLocal K ((n : ℤ) - 1)).ι] (X : C) :
    Nonempty (MonochromaticLayer K n X) := by
  obtain ⟨M, f, h, hT⟩ := distinguished_cocone_triangle₁ (chromaticTowerMap K n X)
  exact ⟨⟨M, f, h, hT⟩⟩

/-- `M_0 X = L_0 X`: since `L_{-1} = 0`, the map `M_0 X → L_0 X` is an isomorphism. -/
theorem monochromaticLayer_isIso_toLocalization_zero (K : ℕ → C)
    [Reflective (chromaticLocal K ((0 : ℕ) : ℤ)).ι]
    [Reflective (chromaticLocal K (((0 : ℕ) : ℤ) - 1)).ι] {X : C} (M : MonochromaticLayer K 0 X) :
    IsIso M.toLocalization :=
  (Triangle.isZero₃_iff_isIso₁ _ M.distinguished).1
    ((chromaticLocal_iff_isZero_of_neg K (by omega) _).1
      ((reflector (chromaticLocal K (((0 : ℕ) : ℤ) - 1)).ι).obj X).property)

/-- The monochromatic layer of an `L_{n-1}`-local object vanishes. -/
theorem monochromaticLayer_isZero_of_local (K : ℕ → C) (n : ℕ) [Reflective (chromaticLocal K n).ι]
    [Reflective (chromaticLocal K ((n : ℤ) - 1)).ι] {X : C} (hX : chromaticLocal K ((n : ℤ) - 1) X)
    (M : MonochromaticLayer K n X) : IsZero M.obj :=
  (Triangle.isZero₁_iff_isIso₂ _ M.distinguished).2 (isIso_chromaticTowerMap_of_local K n X hX)

/-- `L_0 X` lies in `M_0`. -/
theorem monochromaticSpectra_localization_zero (K : ℕ → C)
    [Reflective (chromaticLocal K ((0 : ℕ) : ℤ)).ι]
    [Reflective (chromaticLocal K (((0 : ℕ) : ℤ) - 1)).ι] (X : C) :
    monochromaticSpectra K 0 ((chromaticLocal K ((0 : ℕ) : ℤ)).ι.obj
      ((reflector (chromaticLocal K ((0 : ℕ) : ℤ)).ι).obj X)) := by
  obtain ⟨M⟩ := monochromaticLayer_nonempty K 0 X
  have := monochromaticLayer_isIso_toLocalization_zero K M
  unfold monochromaticSpectra
  exact ⟨X, M, ⟨asIso M.toLocalization⟩⟩

/-- The zero objects lie in `M_n` (`M_n 0 = 0`). -/
theorem monochromaticSpectra_of_isZero (K : ℕ → C) (n : ℕ) [Reflective (chromaticLocal K n).ι]
    [Reflective (chromaticLocal K ((n : ℤ) - 1)).ι] {Y : C} (hY : IsZero Y) :
    monochromaticSpectra K n Y := by
  obtain ⟨M⟩ := monochromaticLayer_nonempty K n Y
  unfold monochromaticSpectra
  exact ⟨Y, M, ⟨(monochromaticLayer_isZero_of_local K n (fun _ f _ => hY.eq_of_tgt _ _) M).iso hY⟩⟩

/-- `F_n` exists: the map `L_{n-1} S⁰ → L_{n-1} L_{K(n)} S⁰` has a fibre. -/
theorem chromaticSplittingFiber_nonempty (K : ℕ → C) (n : ℕ)
    [Reflective (chromaticLocal K ((n : ℤ) - 1)).ι] [Reflective (moravaLocal K n).ι] :
    Nonempty (ChromaticSplittingFiber K n) := by
  obtain ⟨F, f, h, hT⟩ := distinguished_cocone_triangle₁
    ((reflector (chromaticLocal K ((n : ℤ) - 1)).ι ⋙ (chromaticLocal K ((n : ℤ) - 1)).ι).map
      ((reflectorAdjunction (moravaLocal K n).ι).unit.app (𝟙_ C)))
  exact ⟨⟨F, f, h, hT⟩⟩

/-- `F_0 = 0`, since `L_{-1} = 0`. -/
theorem chromaticSplittingFiber_isZero_zero (K : ℕ → C)
    [Reflective (chromaticLocal K (((0 : ℕ) : ℤ) - 1)).ι] [Reflective (moravaLocal K 0).ι]
    (F : ChromaticSplittingFiber K 0) : IsZero F.obj := by
  have h : ∀ Z : C, IsZero ((chromaticLocal K (((0 : ℕ) : ℤ) - 1)).ι.obj
      ((reflector (chromaticLocal K (((0 : ℕ) : ℤ) - 1)).ι).obj Z)) := fun Z =>
    (chromaticLocal_iff_isZero_of_neg K (by omega) _).1
      ((reflector (chromaticLocal K (((0 : ℕ) : ℤ) - 1)).ι).obj Z).property
  exact (Triangle.isZero₁_iff _ F.distinguished).2 ⟨(h _).eq_of_tgt _ _, (h _).eq_of_src _ _⟩

/-- If the sphere is `K(n)`-local (its unit `S⁰ → L_{K(n)} S⁰` is invertible), `F_n = 0`. -/
theorem chromaticSplittingFiber_isZero_of_isIso (K : ℕ → C) (n : ℕ)
    [Reflective (chromaticLocal K ((n : ℤ) - 1)).ι] [Reflective (moravaLocal K n).ι]
    [IsIso ((reflectorAdjunction (moravaLocal K n).ι).unit.app (𝟙_ C))]
    (F : ChromaticSplittingFiber K n) : IsZero F.obj :=
  (Triangle.isZero₁_iff_isIso₂ _ F.distinguished).2 (inferInstance : IsIso
    ((reflector (chromaticLocal K ((n : ℤ) - 1)).ι ⋙ (chromaticLocal K ((n : ℤ) - 1)).ι).map
      ((reflectorAdjunction (moravaLocal K n).ι).unit.app (𝟙_ C))))

/-- Local duality gives `L_{K(n)} M_n Y ≅ Y` for `K(n)`-local `Y`. -/
theorem localDuality_localization_layer_iso (K : ℕ → C) (n : ℕ)
    [Reflective (chromaticLocal K n).ι] [Reflective (chromaticLocal K ((n : ℤ) - 1)).ι]
    [Reflective (moravaLocal K n).ι] (D : LocalDuality K n)
    (Y : (moravaLocal K n).FullSubcategory) :
    Nonempty ((moravaLocal K n).ι.obj ((reflector (moravaLocal K n).ι).obj (D.layer Y).obj) ≅
      Y.obj) :=
  ⟨((reflector (moravaLocal K n).ι ⋙ (moravaLocal K n).ι).mapIso (D.inverseIso Y)).symm ≪≫
    (D.functorIso.app (D.equivalence.inverse.obj Y)).symm ≪≫
    (moravaLocal K n).ι.mapIso (D.equivalence.counitIso.app Y)⟩

/-- Local duality gives `M_n L_{K(n)} Z ≅ Z` for `Z ∈ M_n`. -/
theorem localDuality_layer_localization_iso (K : ℕ → C) (n : ℕ)
    [Reflective (chromaticLocal K n).ι] [Reflective (chromaticLocal K ((n : ℤ) - 1)).ι]
    [Reflective (moravaLocal K n).ι] (D : LocalDuality K n)
    (Z : (monochromaticSpectra K n).FullSubcategory) :
    Nonempty (Z.obj ≅ (D.layer ((reflector (moravaLocal K n).ι).obj Z.obj)).obj) :=
  ⟨(monochromaticSpectra K n).ι.mapIso (D.equivalence.unitIso.app Z ≪≫
      D.equivalence.inverse.mapIso ((moravaLocal K n).ι.preimageIso (D.functorIso.app Z))) ≪≫
    D.inverseIso _⟩

/-- Degenerate case: if `K(n) = 0`, so that `Sp_{K(n)}` consists of the zero objects, local duality
forces every object of `M_n` to be zero. -/
theorem localDuality_of_isZero [MonoidalPreadditive C] (K : ℕ → C) (n : ℕ)
    [Reflective (chromaticLocal K n).ι] [Reflective (chromaticLocal K ((n : ℤ) - 1)).ι]
    [Reflective (moravaLocal K n).ι] (hK : IsZero (K n)) (D : LocalDuality K n) (Z : C)
    (hZ : monochromaticSpectra K n Z) : IsZero Z := by
  let Z' : (monochromaticSpectra K n).FullSubcategory := ⟨Z, hZ⟩
  let Y := D.equivalence.functor.obj Z'
  have hY : IsZero Y.obj := (moravaLocal_iff_isZero_of_isZero K n hK _).1 Y.property
  have hL : IsZero (D.layer Y).obj :=
    monochromaticLayer_isZero_of_local K n (fun _ f _ => hY.eq_of_tgt _ _) (D.layer Y)
  exact hL.of_iso ((monochromaticSpectra K n).ι.mapIso (D.equivalence.unitIso.app Z') ≪≫
    D.inverseIso Y)

end FractureSquareSanity

