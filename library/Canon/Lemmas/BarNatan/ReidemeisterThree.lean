import Canon.Lemmas.BarNatan.CubeZigzag
import Canon.Lemmas.BarNatan.PlanarCheckerboard
import Canon.Lemmas.BarNatan.PlanarCrossingless
import Canon.Lemmas.BarNatan.ReidemeisterThreeCompat
import Canon.Lemmas.BarNatan.ReidemeisterThreeCube
import Canon.Lemmas.BarNatan.ReidemeisterThreeSquaresLA
import Canon.Lemmas.BarNatan.ReidemeisterThreeSquaresLB
import Canon.Lemmas.BarNatan.ReidemeisterThreeSquaresRA
import Canon.Lemmas.BarNatan.ReidemeisterThreeSquaresRB
import Canon.Lemmas.BarNatan.TriangleNumNegative
import Canon.Lemmas.BarNatan.WireAct

/-!
# Invariance of the Khovanov bracket under the third Reidemeister move, locally

The formal complexes of the two sides of the third Reidemeister move, three strands around a
triangle before and after one of them is moved across the crossing of the other two, are
homotopy equivalent (Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Section 4.3,
Figures 7 and 8), for all heights and all directions of the three strands
(`BarNatan.nonempty_homotopyEquiv_bracket_triangle`).

As in the source, the move is reduced to the second Reidemeister move.  The cubes of the two
triangles have three coordinates.  For a suitable crossing, the face of each cube where this
crossing has one of its smoothings is a square of the second move, with a smoothing that has a
circle, and carries the data `BarNatan.CubeRetractTwo`; the opposite faces of the two cubes
are the same square of cobordisms, with two coordinates exchanged; and the cobordisms along the
edges between the faces are compatible with the inclusions, or the retractions, of the second
move.  The statement then follows from the pattern
`BarNatan.nonempty_homotopyEquiv_cubeComplex_of_retractTwo` for cones of morphisms of cubes.

The six orders of the heights of the strands give six cubes for each triangle.  They are all
read off the cube of the triangle whose odd strands are over, with some coordinates reversed
(`BarNatan.IsTriModel.exists_iso_cubeComplex`), so that every identity used is an identity
between the cobordisms of the two cubes of models of `BarNatan.triModelL` and
`BarNatan.triModelR`, checked by the kernel.
-/

open CategoryTheory

namespace BarNatan

open TangleDiagram

/-- **The third Reidemeister move for the heights `h 0 < h 1 < h 2`, for the cubes of models.**
The formal complexes of the cubes of models of the two triangles are homotopy equivalent, the
coordinates being renamed so that the square of the second Reidemeister move is the face where
the last coordinate is `0`. -/
theorem nonempty_homotopyEquiv_triModel_TTT
    (hL : IsCommCube (X := fun s : Fin 3 → Bool => Cob3l.of (triModelL (triState 0 1 2 true true
        true s)))
      (fun s s' => Cob3l.homMk (triModelL_isTriModel.cob (triState 0 1 2 true true true s)
        (triState 0 1 2 true true true s'))))
    (hR : IsCommCube (X := fun s : Fin 3 → Bool => Cob3l.of (triModelR (triState 1 0 2 true true
        true s)))
      (fun s s' => Cob3l.homMk (triModelR_isTriModel.cob (triState 1 0 2 true true true s)
        (triState 1 0 2 true true true s'))))
    (lo lo' : LinearOrder (Fin 3)) (so so' : LinearOrder (Fin 3 → Bool)) (shift : ℤ) :
    Nonempty (HomotopyEquiv (cubeComplex _ hL lo so shift) (cubeComplex _ hR lo' so' shift)) := by
  obtain ⟨hF, hG, h1, h2, h3, h4⟩ := (triSquareL_c2f _ _ _ _ triCobL_000_010 triCobL_000_100
    triCobL_010_110 triCobL_100_110).hom
  obtain ⟨hF', hG', h1', h2', h3', h4'⟩ := (triSquareR_c2f _ _ _ _ triCobR_000_010 triCobR_000_100
    triCobR_010_110 triCobR_100_110).hom
  have hX : ∀ t : Fin 2 → Bool,
      Cob3l.of (triModelL (triState 0 1 2 true true true (cubeSnoc t true))) =
        Cob3l.of (triModelR (triState 1 0 2 true true true (cubeSnoc t true))) :=
    forall_cube_two.2 ⟨rfl, rfl, rfl, rfl⟩
  refine nonempty_homotopyEquiv_cubeComplex_of_retractTwo hL hR
    (W := Cob3l.of (tableSmoothing ![3, 2, 1, 0, 5, 4] 0))
    (CubeRetractTwo.ofCircle₀₁ (Iso.refl _) _ _ _ _ hF hG h1 h2 h3 h4)
    (CubeRetractTwo.ofCircle₁₀ (Iso.refl _) _ _ _ _ hF' hG' h1' h2' h3' h4')
    (fun t => eqToIso (hX t)) ?_ ?_ ?_ lo lo' so so' shift
  · refine isCubeHom_cube_two ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans ((congrArg Cob3l.homMk
        (triCobL_001_011.trans triCobR_001_101.symm)).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((congrArg Cob3l.homMk
        (triCobL_001_101.trans triCobR_001_011.symm)).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((congrArg Cob3l.homMk
        (triCobL_011_111.trans triCobR_101_111.symm)).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((congrArg Cob3l.homMk
        (triCobL_101_111.trans triCobR_011_111.symm)).trans (Category.id_comp _).symm)
  · change (𝟙 _ ≫ Cob3l.homMk _) ≫ Cob3l.homMk (triModelL_isTriModel.cob ![false, true, false]
      ![false, true, true]) ≫ 𝟙 _ =
      𝟙 _ ≫ Cob3l.homMk (triModelR_isTriModel.cob ![true, false, false] ![true, false, true])
    rw [Category.comp_id, Category.id_comp, Category.id_comp]
    exact (Cob3l.homMk_comp _ _).trans (congrArg Cob3l.homMk
      (triCompat_TTT_01 _ _ triCobL_010_011 triCobR_100_101))
  · change 𝟙 _ ≫ Cob3l.homMk (triModelL_isTriModel.cob ![true, false, false] ![true, false, true]) ≫
      𝟙 _ =
      (𝟙 _ ≫ Cob3l.homMk _) ≫ Cob3l.homMk (triModelR_isTriModel.cob ![false, true, false] ![false,
          true, true])
    rw [Category.comp_id, Category.id_comp, Category.id_comp]
    exact (congrArg Cob3l.homMk
      (triCompat_TTT_10 _ _ triCobL_100_101 triCobR_010_011)).trans (Cob3l.homMk_comp _ _).symm

/-- **The third Reidemeister move for the heights `h 0 < h 2 < h 1`, for the cubes of models.**
The formal complexes of the cubes of models of the two triangles are homotopy equivalent, the
coordinates being renamed so that the square of the second Reidemeister move is the face where
the last coordinate is `1`. -/
theorem nonempty_homotopyEquiv_triModel_TTF
    (hL : IsCommCube (X := fun s : Fin 3 → Bool => Cob3l.of (triModelL (triState 0 1 2 true true
        false s)))
      (fun s s' => Cob3l.homMk (triModelL_isTriModel.cob (triState 0 1 2 true true false s)
        (triState 0 1 2 true true false s'))))
    (hR : IsCommCube (X := fun s : Fin 3 → Bool => Cob3l.of (triModelR (triState 1 0 2 true true
        false s)))
      (fun s s' => Cob3l.homMk (triModelR_isTriModel.cob (triState 1 0 2 true true false s)
        (triState 1 0 2 true true false s'))))
    (lo lo' : LinearOrder (Fin 3)) (so so' : LinearOrder (Fin 3 → Bool)) (shift : ℤ) :
    Nonempty (HomotopyEquiv (cubeComplex _ hL lo so shift) (cubeComplex _ hR lo' so' shift)) := by
  obtain ⟨hF, hG, h1, h2, h3, h4⟩ := (triSquareL_c2f _ _ _ _ triCobL_000_010 triCobL_000_100
    triCobL_010_110 triCobL_100_110).hom
  obtain ⟨hF', hG', h1', h2', h3', h4'⟩ := (triSquareR_c2f _ _ _ _ triCobR_000_010 triCobR_000_100
    triCobR_010_110 triCobR_100_110).hom
  have hX : ∀ t : Fin 2 → Bool,
      Cob3l.of (triModelL (triState 0 1 2 true true false (cubeSnoc t false))) =
        Cob3l.of (triModelR (triState 1 0 2 true true false (cubeSnoc t false))) :=
    forall_cube_two.2 ⟨rfl, rfl, rfl, rfl⟩
  refine nonempty_homotopyEquiv_cubeComplex_of_retractTwo' hL hR
    (W := Cob3l.of (tableSmoothing ![3, 2, 1, 0, 5, 4] 0))
    (CubeRetractTwo.ofCircle₀₁ (Iso.refl _) _ _ _ _ hF hG h1 h2 h3 h4)
    (CubeRetractTwo.ofCircle₁₀ (Iso.refl _) _ _ _ _ hF' hG' h1' h2' h3' h4').neg
    (fun t => eqToIso (hX t)) ?_ ?_ ?_ lo lo' so so' shift
  · refine isCubeHom_cube_two ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans ((congrArg Cob3l.homMk
        (triCobL_001_011.trans triCobR_001_101.symm)).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((congrArg Cob3l.homMk
        (triCobL_001_101.trans triCobR_001_011.symm)).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((congrArg Cob3l.homMk
        (triCobL_011_111.trans triCobR_101_111.symm)).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((congrArg Cob3l.homMk
        (triCobL_101_111.trans triCobR_011_111.symm)).trans (Category.id_comp _).symm)
  · change Cob3l.homMk (triModelL_isTriModel.cob ![false, true, true] ![false, true, false]) ≫
      (-(Cob3l.homMk _ ≫ 𝟙 _)) =
      𝟙 _ ≫ Cob3l.homMk (triModelR_isTriModel.cob ![true, false, true] ![true, false, false]) ≫ (-(𝟙
          _))
    rw [Category.comp_id, Category.id_comp, Preadditive.comp_neg, Preadditive.comp_neg,
      Category.comp_id]
    exact congrArg Neg.neg ((Cob3l.homMk_comp _ _).trans (congrArg Cob3l.homMk
      (triCompat_TTF_01 _ _ triCobL_011_010 triCobR_101_100)))
  · change Cob3l.homMk (triModelL_isTriModel.cob ![true, false, true] ![true, false, false]) ≫ 𝟙 _ =
      𝟙 _ ≫ Cob3l.homMk (triModelR_isTriModel.cob ![false, true, true] ![false, true, false]) ≫
          (-(-(Cob3l.homMk _ ≫ 𝟙 _)))
    rw [Category.comp_id, Category.id_comp, neg_neg, Category.comp_id]
    exact (congrArg Cob3l.homMk
      (triCompat_TTF_10 _ _ triCobL_101_100 triCobR_011_010)).trans (Cob3l.homMk_comp _ _).symm

/-- **The third Reidemeister move for the heights `h 1 < h 2 < h 0`, for the cubes of models.**
The formal complexes of the cubes of models of the two triangles are homotopy equivalent, the
coordinates being renamed so that the square of the second Reidemeister move is the face where
the last coordinate is `0`. -/
theorem nonempty_homotopyEquiv_triModel_FFT
    (hL : IsCommCube (X := fun s : Fin 3 → Bool => Cob3l.of (triModelL (triState 0 1 2 false false
        true s)))
      (fun s s' => Cob3l.homMk (triModelL_isTriModel.cob (triState 0 1 2 false false true s)
        (triState 0 1 2 false false true s'))))
    (hR : IsCommCube (X := fun s : Fin 3 → Bool => Cob3l.of (triModelR (triState 1 0 2 false false
        true s)))
      (fun s s' => Cob3l.homMk (triModelR_isTriModel.cob (triState 1 0 2 false false true s)
        (triState 1 0 2 false false true s'))))
    (lo lo' : LinearOrder (Fin 3)) (so so' : LinearOrder (Fin 3 → Bool)) (shift : ℤ) :
    Nonempty (HomotopyEquiv (cubeComplex _ hL lo so shift) (cubeComplex _ hR lo' so' shift)) := by
  obtain ⟨hF, hG, h1, h2, h3, h4⟩ := (triSquareL_c2b _ _ _ _ triCobL_110_010 triCobL_110_100
    triCobL_010_000 triCobL_100_000).hom
  obtain ⟨hF', hG', h1', h2', h3', h4'⟩ := (triSquareR_c2b _ _ _ _ triCobR_110_010 triCobR_110_100
    triCobR_010_000 triCobR_100_000).hom
  have hX : ∀ t : Fin 2 → Bool,
      Cob3l.of (triModelL (triState 0 1 2 false false true (cubeSnoc t true))) =
        Cob3l.of (triModelR (triState 1 0 2 false false true (cubeSnoc t true))) :=
    forall_cube_two.2 ⟨rfl, rfl, rfl, rfl⟩
  refine nonempty_homotopyEquiv_cubeComplex_of_retractTwo hL hR
    (W := Cob3l.of (tableSmoothing ![3, 2, 1, 0, 5, 4] 0))
    (CubeRetractTwo.ofCircle₁₀ (Iso.refl _) _ _ _ _ hF hG h1 h2 h3 h4)
    (CubeRetractTwo.ofCircle₀₁ (Iso.refl _) _ _ _ _ hF' hG' h1' h2' h3' h4')
    (fun t => eqToIso (hX t)) ?_ ?_ ?_ lo lo' so so' shift
  · refine isCubeHom_cube_two ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans ((congrArg Cob3l.homMk
        (triCobL_111_101.trans triCobR_111_011.symm)).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((congrArg Cob3l.homMk
        (triCobL_111_011.trans triCobR_111_101.symm)).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((congrArg Cob3l.homMk
        (triCobL_101_001.trans triCobR_011_001.symm)).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((congrArg Cob3l.homMk
        (triCobL_011_001.trans triCobR_101_001.symm)).trans (Category.id_comp _).symm)
  · change 𝟙 _ ≫ Cob3l.homMk (triModelL_isTriModel.cob ![true, false, false] ![true, false, true]) ≫
      𝟙 _ =
      (𝟙 _ ≫ Cob3l.homMk _) ≫ Cob3l.homMk (triModelR_isTriModel.cob ![false, true, false] ![false,
          true, true])
    rw [Category.comp_id, Category.id_comp, Category.id_comp]
    exact (congrArg Cob3l.homMk
      (triCompat_FFT_01 _ _ triCobL_100_101 triCobR_010_011)).trans (Cob3l.homMk_comp _ _).symm
  · change (𝟙 _ ≫ Cob3l.homMk _) ≫ Cob3l.homMk (triModelL_isTriModel.cob ![false, true, false]
      ![false, true, true]) ≫ 𝟙 _ =
      𝟙 _ ≫ Cob3l.homMk (triModelR_isTriModel.cob ![true, false, false] ![true, false, true])
    rw [Category.comp_id, Category.id_comp, Category.id_comp]
    exact (Cob3l.homMk_comp _ _).trans (congrArg Cob3l.homMk
      (triCompat_FFT_10 _ _ triCobL_010_011 triCobR_100_101))

/-- **The third Reidemeister move for the heights `h 2 < h 1 < h 0`, for the cubes of models.**
The formal complexes of the cubes of models of the two triangles are homotopy equivalent, the
coordinates being renamed so that the square of the second Reidemeister move is the face where
the last coordinate is `1`. -/
theorem nonempty_homotopyEquiv_triModel_FFF
    (hL : IsCommCube (X := fun s : Fin 3 → Bool => Cob3l.of (triModelL (triState 0 1 2 false false
        false s)))
      (fun s s' => Cob3l.homMk (triModelL_isTriModel.cob (triState 0 1 2 false false false s)
        (triState 0 1 2 false false false s'))))
    (hR : IsCommCube (X := fun s : Fin 3 → Bool => Cob3l.of (triModelR (triState 1 0 2 false false
        false s)))
      (fun s s' => Cob3l.homMk (triModelR_isTriModel.cob (triState 1 0 2 false false false s)
        (triState 1 0 2 false false false s'))))
    (lo lo' : LinearOrder (Fin 3)) (so so' : LinearOrder (Fin 3 → Bool)) (shift : ℤ) :
    Nonempty (HomotopyEquiv (cubeComplex _ hL lo so shift) (cubeComplex _ hR lo' so' shift)) := by
  obtain ⟨hF, hG, h1, h2, h3, h4⟩ := (triSquareL_c2b _ _ _ _ triCobL_110_010 triCobL_110_100
    triCobL_010_000 triCobL_100_000).hom
  obtain ⟨hF', hG', h1', h2', h3', h4'⟩ := (triSquareR_c2b _ _ _ _ triCobR_110_010 triCobR_110_100
    triCobR_010_000 triCobR_100_000).hom
  have hX : ∀ t : Fin 2 → Bool,
      Cob3l.of (triModelL (triState 0 1 2 false false false (cubeSnoc t false))) =
        Cob3l.of (triModelR (triState 1 0 2 false false false (cubeSnoc t false))) :=
    forall_cube_two.2 ⟨rfl, rfl, rfl, rfl⟩
  refine nonempty_homotopyEquiv_cubeComplex_of_retractTwo' hL hR
    (W := Cob3l.of (tableSmoothing ![3, 2, 1, 0, 5, 4] 0))
    (CubeRetractTwo.ofCircle₁₀ (Iso.refl _) _ _ _ _ hF hG h1 h2 h3 h4)
    (CubeRetractTwo.ofCircle₀₁ (Iso.refl _) _ _ _ _ hF' hG' h1' h2' h3' h4').neg
    (fun t => eqToIso (hX t)) ?_ ?_ ?_ lo lo' so so' shift
  · refine isCubeHom_cube_two ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans ((congrArg Cob3l.homMk
        (triCobL_111_101.trans triCobR_111_011.symm)).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((congrArg Cob3l.homMk
        (triCobL_111_011.trans triCobR_111_101.symm)).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((congrArg Cob3l.homMk
        (triCobL_101_001.trans triCobR_011_001.symm)).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((congrArg Cob3l.homMk
        (triCobL_011_001.trans triCobR_101_001.symm)).trans (Category.id_comp _).symm)
  · change Cob3l.homMk (triModelL_isTriModel.cob ![true, false, true] ![true, false, false]) ≫ 𝟙 _ =
      𝟙 _ ≫ Cob3l.homMk (triModelR_isTriModel.cob ![false, true, true] ![false, true, false]) ≫
          (-(-(Cob3l.homMk _ ≫ 𝟙 _)))
    rw [Category.comp_id, Category.id_comp, neg_neg, Category.comp_id]
    exact (congrArg Cob3l.homMk
      (triCompat_FFF_01 _ _ triCobL_101_100 triCobR_011_010)).trans (Cob3l.homMk_comp _ _).symm
  · change Cob3l.homMk (triModelL_isTriModel.cob ![false, true, true] ![false, true, false]) ≫
      (-(Cob3l.homMk _ ≫ 𝟙 _)) =
      𝟙 _ ≫ Cob3l.homMk (triModelR_isTriModel.cob ![true, false, true] ![true, false, false]) ≫ (-(𝟙
          _))
    rw [Category.comp_id, Category.id_comp, Preadditive.comp_neg, Preadditive.comp_neg,
      Category.comp_id]
    exact congrArg Neg.neg ((Cob3l.homMk_comp _ _).trans (congrArg Cob3l.homMk
      (triCompat_FFF_10 _ _ triCobL_011_010 triCobR_101_100)))

/-- **The third Reidemeister move for the heights `h 1 < h 0 < h 2`, for the cubes of models.**
The formal complexes of the cubes of models of the two triangles are homotopy equivalent, the
coordinates being renamed so that the square of the second Reidemeister move is the face where
the last coordinate is `1`. -/
theorem nonempty_homotopyEquiv_triModel_FTT
    (hL : IsCommCube (X := fun s : Fin 3 → Bool => Cob3l.of (triModelL (triState 0 2 1 false true
        true s)))
      (fun s s' => Cob3l.homMk (triModelL_isTriModel.cob (triState 0 2 1 false true true s)
        (triState 0 2 1 false true true s'))))
    (hR : IsCommCube (X := fun s : Fin 3 → Bool => Cob3l.of (triModelR (triState 1 2 0 false true
        true s)))
      (fun s s' => Cob3l.homMk (triModelR_isTriModel.cob (triState 1 2 0 false true true s)
        (triState 1 2 0 false true true s'))))
    (lo lo' : LinearOrder (Fin 3)) (so so' : LinearOrder (Fin 3 → Bool)) (shift : ℤ) :
    Nonempty (HomotopyEquiv (cubeComplex _ hL lo so shift) (cubeComplex _ hR lo' so' shift)) := by
  obtain ⟨hF, hG, h1, h2, h3, h4⟩ := (triSquareL_c1f _ _ _ _ triCobL_110_010 triCobL_110_111
    triCobL_010_011 triCobL_111_011).hom
  obtain ⟨hF', hG', h1', h2', h3', h4'⟩ := (triSquareR_c1f _ _ _ _ triCobR_110_010 triCobR_110_111
    triCobR_010_011 triCobR_111_011).hom
  have hX : ∀ t : Fin 2 → Bool,
      Cob3l.of (triModelL (triState 0 2 1 false true true (cubeSnoc t false))) =
        Cob3l.of (triModelR (triState 1 2 0 false true true (cubeSnoc t false))) :=
    forall_cube_two.2 ⟨rfl, rfl, rfl, rfl⟩
  refine nonempty_homotopyEquiv_cubeComplex_of_retractTwo' hL hR
    (W := Cob3l.of (tableSmoothing ![5, 4, 3, 2, 1, 0] 0))
    (CubeRetractTwo.ofCircle₁₀ (Iso.refl _) _ _ _ _ hF hG h1 h2 h3 h4)
    (CubeRetractTwo.ofCircle₀₁ (Iso.refl _) _ _ _ _ hF' hG' h1' h2' h3' h4').neg
    (fun t => eqToIso (hX t)) ?_ ?_ ?_ lo lo' so so' shift
  · refine isCubeHom_cube_two ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans ((congrArg Cob3l.homMk
        (triCobL_100_101.trans triCobR_100_000.symm)).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((congrArg Cob3l.homMk
        (triCobL_100_000.trans triCobR_100_101.symm)).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((congrArg Cob3l.homMk
        (triCobL_101_001.trans triCobR_000_001.symm)).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((congrArg Cob3l.homMk
        (triCobL_000_001.trans triCobR_101_001.symm)).trans (Category.id_comp _).symm)
  · change Cob3l.homMk (triModelL_isTriModel.cob ![true, false, true] ![true, true, true]) ≫ 𝟙 _ =
      𝟙 _ ≫ Cob3l.homMk (triModelR_isTriModel.cob ![false, false, false] ![false, true, false]) ≫
          (-(-(Cob3l.homMk _ ≫ 𝟙 _)))
    rw [Category.comp_id, Category.id_comp, neg_neg, Category.comp_id]
    exact (congrArg Cob3l.homMk
      (triCompat_FTT_01 _ _ triCobL_101_111 triCobR_000_010)).trans (Cob3l.homMk_comp _ _).symm
  · change Cob3l.homMk (triModelL_isTriModel.cob ![false, false, false] ![false, true, false]) ≫
      (-(Cob3l.homMk _ ≫ 𝟙 _)) =
      𝟙 _ ≫ Cob3l.homMk (triModelR_isTriModel.cob ![true, false, true] ![true, true, true]) ≫ (-(𝟙
          _))
    rw [Category.comp_id, Category.id_comp, Preadditive.comp_neg, Preadditive.comp_neg,
      Category.comp_id]
    exact congrArg Neg.neg ((Cob3l.homMk_comp _ _).trans (congrArg Cob3l.homMk
      (triCompat_FTT_10 _ _ triCobL_000_010 triCobR_101_111)))

/-- **The third Reidemeister move for the heights `h 2 < h 0 < h 1`, for the cubes of models.**
The formal complexes of the cubes of models of the two triangles are homotopy equivalent, the
coordinates being renamed so that the square of the second Reidemeister move is the face where
the last coordinate is `0`. -/
theorem nonempty_homotopyEquiv_triModel_TFF
    (hL : IsCommCube (X := fun s : Fin 3 → Bool => Cob3l.of (triModelL (triState 0 2 1 true false
        false s)))
      (fun s s' => Cob3l.homMk (triModelL_isTriModel.cob (triState 0 2 1 true false false s)
        (triState 0 2 1 true false false s'))))
    (hR : IsCommCube (X := fun s : Fin 3 → Bool => Cob3l.of (triModelR (triState 1 2 0 true false
        false s)))
      (fun s s' => Cob3l.homMk (triModelR_isTriModel.cob (triState 1 2 0 true false false s)
        (triState 1 2 0 true false false s'))))
    (lo lo' : LinearOrder (Fin 3)) (so so' : LinearOrder (Fin 3 → Bool)) (shift : ℤ) :
    Nonempty (HomotopyEquiv (cubeComplex _ hL lo so shift) (cubeComplex _ hR lo' so' shift)) := by
  obtain ⟨hF, hG, h1, h2, h3, h4⟩ := (triSquareL_c1b _ _ _ _ triCobL_011_010 triCobL_011_111
    triCobL_010_110 triCobL_111_110).hom
  obtain ⟨hF', hG', h1', h2', h3', h4'⟩ := (triSquareR_c1b _ _ _ _ triCobR_011_010 triCobR_011_111
    triCobR_010_110 triCobR_111_110).hom
  have hX : ∀ t : Fin 2 → Bool,
      Cob3l.of (triModelL (triState 0 2 1 true false false (cubeSnoc t true))) =
        Cob3l.of (triModelR (triState 1 2 0 true false false (cubeSnoc t true))) :=
    forall_cube_two.2 ⟨rfl, rfl, rfl, rfl⟩
  refine nonempty_homotopyEquiv_cubeComplex_of_retractTwo hL hR
    (W := Cob3l.of (tableSmoothing ![5, 4, 3, 2, 1, 0] 0))
    (CubeRetractTwo.ofCircle₀₁ (Iso.refl _) _ _ _ _ hF hG h1 h2 h3 h4)
    (CubeRetractTwo.ofCircle₁₀ (Iso.refl _) _ _ _ _ hF' hG' h1' h2' h3' h4')
    (fun t => eqToIso (hX t)) ?_ ?_ ?_ lo lo' so so' shift
  · refine isCubeHom_cube_two ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans ((congrArg Cob3l.homMk
        (triCobL_001_000.trans triCobR_001_101.symm)).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((congrArg Cob3l.homMk
        (triCobL_001_101.trans triCobR_001_000.symm)).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((congrArg Cob3l.homMk
        (triCobL_000_100.trans triCobR_101_100.symm)).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((congrArg Cob3l.homMk
        (triCobL_101_100.trans triCobR_000_100.symm)).trans (Category.id_comp _).symm)
  · change (𝟙 _ ≫ Cob3l.homMk _) ≫ Cob3l.homMk (triModelL_isTriModel.cob ![false, true, false]
      ![false, false, false]) ≫ 𝟙 _ =
      𝟙 _ ≫ Cob3l.homMk (triModelR_isTriModel.cob ![true, true, true] ![true, false, true])
    rw [Category.comp_id, Category.id_comp, Category.id_comp]
    exact (Cob3l.homMk_comp _ _).trans (congrArg Cob3l.homMk
      (triCompat_TFF_01 _ _ triCobL_010_000 triCobR_111_101))
  · change 𝟙 _ ≫ Cob3l.homMk (triModelL_isTriModel.cob ![true, true, true] ![true, false, true]) ≫ 𝟙
      _ =
      (𝟙 _ ≫ Cob3l.homMk _) ≫ Cob3l.homMk (triModelR_isTriModel.cob ![false, true, false] ![false,
          false, false])
    rw [Category.comp_id, Category.id_comp, Category.id_comp]
    exact (congrArg Cob3l.homMk
      (triCompat_TFF_10 _ _ triCobL_111_101 triCobR_010_000)).trans (Cob3l.homMk_comp _ _).symm

/-- **The third Reidemeister move for the cubes of the two triangles.**  For every order of the
heights of the three strands, recorded by the bits telling which strand is over at each
crossing, the formal complexes of the cubes of the two triangles are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_cubeComplex_triangle (o₀ o₁ o₂ : Bool)
    (ho : ¬ (o₀ = true ∧ o₁ = false ∧ o₂ = true) ∧ ¬ (o₀ = false ∧ o₁ = true ∧ o₂ = false))
    (hT : IsCommCube
      (triT ![o₀, o₁, o₂]).cubeEdgeMap)
    (hT' : IsCommCube
      (triT' ![o₀, o₁, o₂]).cubeEdgeMap)
    (lo lo' : LinearOrder (Fin 3)) (so so' : LinearOrder (Fin 3 → Bool)) (shift : ℤ) :
    Nonempty (HomotopyEquiv (cubeComplex _ hT lo so shift) (cubeComplex _ hT' lo' so' shift)) := by
  cases o₀ <;> cases o₁ <;> cases o₂
  · obtain ⟨hM, i⟩ := triModelL_isTriModel.exists_iso_cubeComplex triArcs_isRegions
      ![false, false, false] (Equiv.refl (Fin 3))
      (triState 0 1 2 false false false) (fun s => funext fun c => by fin_cases c <;> rfl) hT
    obtain ⟨hM', i'⟩ := triModelR_isTriModel.exists_iso_cubeComplex triArcs'_isRegions
      ![false, false, false] (⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩ : Fin 3 ≃ Fin 3)
      (triState 1 0 2 false false false) (fun s => funext fun c => by fin_cases c <;> rfl) hT'
    obtain ⟨E⟩ := nonempty_homotopyEquiv_triModel_FFF hM hM' lo lo' so so' shift
    obtain ⟨j⟩ := i lo so lo so shift
    obtain ⟨j'⟩ := i' lo' so' lo' so' shift
    exact ⟨(HomotopyEquiv.ofIso j).trans (E.trans (HomotopyEquiv.ofIso j'.symm))⟩
  · obtain ⟨hM, i⟩ := triModelL_isTriModel.exists_iso_cubeComplex triArcs_isRegions
      ![false, false, true] (Equiv.refl (Fin 3))
      (triState 0 1 2 false false true) (fun s => funext fun c => by fin_cases c <;> rfl) hT
    obtain ⟨hM', i'⟩ := triModelR_isTriModel.exists_iso_cubeComplex triArcs'_isRegions
      ![false, false, true] (⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩ : Fin 3 ≃ Fin 3)
      (triState 1 0 2 false false true) (fun s => funext fun c => by fin_cases c <;> rfl) hT'
    obtain ⟨E⟩ := nonempty_homotopyEquiv_triModel_FFT hM hM' lo lo' so so' shift
    obtain ⟨j⟩ := i lo so lo so shift
    obtain ⟨j'⟩ := i' lo' so' lo' so' shift
    exact ⟨(HomotopyEquiv.ofIso j).trans (E.trans (HomotopyEquiv.ofIso j'.symm))⟩
  · exact absurd ⟨rfl, rfl, rfl⟩ ho.2
  · obtain ⟨hM, i⟩ := triModelL_isTriModel.exists_iso_cubeComplex triArcs_isRegions
      ![false, true, true] (⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩ : Fin 3 ≃ Fin 3)
      (triState 0 2 1 false true true) (fun s => funext fun c => by fin_cases c <;> rfl) hT
    obtain ⟨hM', i'⟩ := triModelR_isTriModel.exists_iso_cubeComplex triArcs'_isRegions
      ![false, true, true] (⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩ : Fin 3 ≃ Fin 3)
      (triState 1 2 0 false true true) (fun s => funext fun c => by fin_cases c <;> rfl) hT'
    obtain ⟨E⟩ := nonempty_homotopyEquiv_triModel_FTT hM hM' lo lo' so so' shift
    obtain ⟨j⟩ := i lo so lo so shift
    obtain ⟨j'⟩ := i' lo' so' lo' so' shift
    exact ⟨(HomotopyEquiv.ofIso j).trans (E.trans (HomotopyEquiv.ofIso j'.symm))⟩
  · obtain ⟨hM, i⟩ := triModelL_isTriModel.exists_iso_cubeComplex triArcs_isRegions
      ![true, false, false] (⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩ : Fin 3 ≃ Fin 3)
      (triState 0 2 1 true false false) (fun s => funext fun c => by fin_cases c <;> rfl) hT
    obtain ⟨hM', i'⟩ := triModelR_isTriModel.exists_iso_cubeComplex triArcs'_isRegions
      ![true, false, false] (⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩ : Fin 3 ≃ Fin 3)
      (triState 1 2 0 true false false) (fun s => funext fun c => by fin_cases c <;> rfl) hT'
    obtain ⟨E⟩ := nonempty_homotopyEquiv_triModel_TFF hM hM' lo lo' so so' shift
    obtain ⟨j⟩ := i lo so lo so shift
    obtain ⟨j'⟩ := i' lo' so' lo' so' shift
    exact ⟨(HomotopyEquiv.ofIso j).trans (E.trans (HomotopyEquiv.ofIso j'.symm))⟩
  · exact absurd ⟨rfl, rfl, rfl⟩ ho.1
  · obtain ⟨hM, i⟩ := triModelL_isTriModel.exists_iso_cubeComplex triArcs_isRegions
      ![true, true, false] (Equiv.refl (Fin 3))
      (triState 0 1 2 true true false) (fun s => funext fun c => by fin_cases c <;> rfl) hT
    obtain ⟨hM', i'⟩ := triModelR_isTriModel.exists_iso_cubeComplex triArcs'_isRegions
      ![true, true, false] (⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩ : Fin 3 ≃ Fin 3)
      (triState 1 0 2 true true false) (fun s => funext fun c => by fin_cases c <;> rfl) hT'
    obtain ⟨E⟩ := nonempty_homotopyEquiv_triModel_TTF hM hM' lo lo' so so' shift
    obtain ⟨j⟩ := i lo so lo so shift
    obtain ⟨j'⟩ := i' lo' so' lo' so' shift
    exact ⟨(HomotopyEquiv.ofIso j).trans (E.trans (HomotopyEquiv.ofIso j'.symm))⟩
  · obtain ⟨hM, i⟩ := triModelL_isTriModel.exists_iso_cubeComplex triArcs_isRegions
      ![true, true, true] (Equiv.refl (Fin 3))
      (triState 0 1 2 true true true) (fun s => funext fun c => by fin_cases c <;> rfl) hT
    obtain ⟨hM', i'⟩ := triModelR_isTriModel.exists_iso_cubeComplex triArcs'_isRegions
      ![true, true, true] (⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩ : Fin 3 ≃ Fin 3)
      (triState 1 0 2 true true true) (fun s => funext fun c => by fin_cases c <;> rfl) hT'
    obtain ⟨E⟩ := nonempty_homotopyEquiv_triModel_TTT hM hM' lo lo' so so' shift
    obtain ⟨j⟩ := i lo so lo so shift
    obtain ⟨j'⟩ := i' lo' so' lo' so' shift
    exact ⟨(HomotopyEquiv.ofIso j).trans (E.trans (HomotopyEquiv.ofIso j'.symm))⟩

/-- **Invariance under the third Reidemeister move, locally.**  The formal complexes of the
two sides of the third Reidemeister move, three strands around a triangle before and after one
of them is moved across the crossing of the other two, are homotopy equivalent, for all heights
and all directions of the strands and all orders of the crossings and of the states. -/
theorem nonempty_homotopyEquiv_bracket_triangle {a b c d e f : Bool} (h : Equiv.Perm (Fin 3))
    (L L' : OrientedTangleDiagram [a, b, c, d, e, f]) (hL : L.toTangleDiagram = triangle h)
    (hL' : L'.toTangleDiagram = triangle' h) (lo : LinearOrder L.Crossing)
    (so : LinearOrder L.State) (lo' : LinearOrder L'.Crossing) (so' : LinearOrder L'.State) :
    Nonempty (HomotopyEquiv (bracket L lo so).obj (bracket L' lo' so').obj) := by
  have hn := OrientedTangleDiagram.numNegative_triangle_eq h L L' hL hL'
  have hP := L.toTangleDiagram.planar
  have hP' := L'.toTangleDiagram.planar
  obtain ⟨t, ht⟩ := ArcDiagram.IsDrawable.exists_isCheckerboard hP fun _ => ⟨2, rfl⟩
  obtain ⟨t', ht'⟩ := ArcDiagram.IsDrawable.exists_isCheckerboard hP' fun _ => ⟨2, rfl⟩
  have hc : IsCommCube L.cubeEdgeMap := L.toTangleDiagram.isCommCube_cubeEdgeMap ht
    fun s q => ArcDiagram.IsDrawable.smoothing_pair hP _ q
  have hc' : IsCommCube L'.cubeEdgeMap := L'.toTangleDiagram.isCommCube_cubeEdgeMap ht'
    fun s q => ArcDiagram.IsDrawable.smoothing_pair hP' _ q
  rw [bracket_obj_of_isCommCube L hc, bracket_obj_of_isCommCube L' hc', hn]
  obtain ⟨T, st, h1, h2, h3⟩ := L
  obtain ⟨T', st', h1', h2', h3'⟩ := L'
  subst hL hL'
  refine nonempty_homotopyEquiv_cubeComplex_triangle (decide (h 0 < h 1)) (decide (h 0 < h 2))
    (decide (h 1 < h 2)) ⟨?_, ?_⟩ hc hc' lo lo' so so' _
  · simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    exact fun ⟨h₁, h₂, h₃⟩ => h₂ (h₁.trans h₃)
  · simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    exact fun ⟨h₁, h₂, h₃⟩ => h₁ (lt_of_lt_of_le h₂ (not_lt.1 h₃))

end BarNatan
