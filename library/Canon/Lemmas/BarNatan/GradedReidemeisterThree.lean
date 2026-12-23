/-
The third Reidemeister move for the cubes of models with degree shifts.
-/
import Canon.Lemmas.BarNatan.GradedCube
import Canon.Lemmas.BarNatan.ReidemeisterThree
import Canon.Lemmas.BarNatan.WireAct

/-!
# The third Reidemeister move, with degree shifts

The homotopy equivalences between the formal complexes of the cubes of models of the two sides
of the third Reidemeister move (`Canon/Lemmas/BarNatan/ReidemeisterThree.lean`) are built from
cobordisms of the degrees that the heights of the vertices ask for.  This file repeats the six
cases of the proof in the category `BarNatan.GCob3l 6` of smoothings with degree shifts, where
the vertex of a cube in the state `s` is shifted by the height of `s`: the cobordisms that cap
off and create the circle of the second move have degree `1`, and every identity is the identity
between the underlying morphisms of `Cob3l 6` that the ungraded proof uses.

The six cases give a homotopy equivalence between the formal complexes of the cubes with
degree shifts of the two triangles, for all heights of the three strands
(`BarNatan.nonempty_homotopyEquiv_gradedCubeComplex_triangle`).  Read off its entries, it
consists of morphisms between the smoothings of the two triangles that are homogeneous of
degree the difference of the heights of the states (`BarNatan.exists_cubeEquivData_triangle`).
-/

open CategoryTheory

namespace BarNatan

open TangleDiagram

set_option maxRecDepth 100000 in
/-- **The third Reidemeister move for the heights `h 0 < h 1 < h 2`, for the cubes of models with
degree shifts.**  The formal complexes of the cubes of models of the two triangles, in the
category of smoothings with degree shifts, are homotopy equivalent; the proof is that of
`BarNatan.nonempty_homotopyEquiv_triModel_TTT`, all its morphisms being homogeneous of the
degrees that the shifts ask for. -/
theorem nonempty_homotopyEquiv_gradedTriModel_TTT
    (hdL : ∀ s s', IsCubeEdge s s' → (triModelL_isTriModel.cob (triState 0 1 2 true true true s)
      (triState 0 1 2 true true true s')).degree = triHeight s - triHeight s')
    (hdR : ∀ s s', IsCubeEdge s s' → (triModelR_isTriModel.cob (triState 1 0 2 true true true s)
      (triState 1 0 2 true true true s')).degree = triHeight s - triHeight s')
    (hL : IsCommCube (triModelL_isTriModel.gradedEdge (triState 0 1 2 true true true) hdL))
    (hR : IsCommCube (triModelR_isTriModel.gradedEdge (triState 1 0 2 true true true) hdR))
    (lo lo' : LinearOrder (Fin 3)) (so so' : LinearOrder (Fin 3 → Bool)) (shift : ℤ) :
    Nonempty (HomotopyEquiv (cubeComplex _ hL lo so shift) (cubeComplex _ hR lo' so' shift)) := by
  obtain ⟨hF, hG, h1, h2, h3, h4⟩ := (triSquareL_c2f _ _ _ _ triCobL_000_010 triCobL_000_100
    triCobL_010_110 triCobL_100_110).hom
  obtain ⟨hF', hG', h1', h2', h3', h4'⟩ := (triSquareR_c2f _ _ _ _ triCobR_000_010
    triCobR_000_100 triCobR_010_110 triCobR_100_110).hom
  have hX : ∀ t : Fin 2 → Bool,
      IsTriModel.gradedVertex triModelL (triState 0 1 2 true true true) (cubeSnoc t true) =
        IsTriModel.gradedVertex triModelR (triState 1 0 2 true true true) (cubeSnoc t true) :=
    forall_cube_two.2 ⟨rfl, rfl, rfl, rfl⟩
  let δL : IsTriModel.gradedVertex triModelL (triState 0 1 2 true true true)
        (cubeSnoc ![false, true] false) ⟶
      IsTriModel.gradedVertex triModelL (triState 0 1 2 true true true)
        (cubeSnoc ![false, false] false) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let βL : IsTriModel.gradedVertex triModelL (triState 0 1 2 true true true)
        (cubeSnoc ![true, true] false) ⟶
      IsTriModel.gradedVertex triModelL (triState 0 1 2 true true true)
        (cubeSnoc ![false, true] false) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let fL : IsTriModel.gradedVertex triModelL (triState 0 1 2 true true true)
        (cubeSnoc ![true, false] false) ⟶
      IsTriModel.gradedVertex triModelL (triState 0 1 2 true true true)
        (cubeSnoc ![false, true] false) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let gL : IsTriModel.gradedVertex triModelL (triState 0 1 2 true true true)
        (cubeSnoc ![false, true] false) ⟶
      IsTriModel.gradedVertex triModelL (triState 0 1 2 true true true)
        (cubeSnoc ![true, false] false) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let δR : IsTriModel.gradedVertex triModelR (triState 1 0 2 true true true)
        (cubeSnoc ![true, false] false) ⟶
      IsTriModel.gradedVertex triModelR (triState 1 0 2 true true true)
        (cubeSnoc ![false, false] false) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let βR : IsTriModel.gradedVertex triModelR (triState 1 0 2 true true true)
        (cubeSnoc ![true, true] false) ⟶
      IsTriModel.gradedVertex triModelR (triState 1 0 2 true true true)
        (cubeSnoc ![true, false] false) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let fR : IsTriModel.gradedVertex triModelR (triState 1 0 2 true true true)
        (cubeSnoc ![false, true] false) ⟶
      IsTriModel.gradedVertex triModelR (triState 1 0 2 true true true)
        (cubeSnoc ![true, false] false) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let gR : IsTriModel.gradedVertex triModelR (triState 1 0 2 true true true)
        (cubeSnoc ![true, false] false) ⟶
      IsTriModel.gradedVertex triModelR (triState 1 0 2 true true true)
        (cubeSnoc ![false, true] false) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  have eL : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' →
      GCob3l.Hom.val (triModelL_isTriModel.gradedEdge (triState 0 1 2 true true true) hdL s s') =
        Cob3l.homMk (triModelL_isTriModel.cob (triState 0 1 2 true true true s)
          (triState 0 1 2 true true true s')) :=
    fun s s' h => triModelL_isTriModel.val_gradedEdge _ hdL h
  have eR : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' →
      GCob3l.Hom.val (triModelR_isTriModel.gradedEdge (triState 1 0 2 true true true) hdR s s') =
        Cob3l.homMk (triModelR_isTriModel.cob (triState 1 0 2 true true true s)
          (triState 1 0 2 true true true s')) :=
    fun s s' h => triModelR_isTriModel.val_gradedEdge _ hdR h
  refine nonempty_homotopyEquiv_cubeComplex_of_retractTwo hL hR
    (W := ⟨tableSmoothing ![3, 2, 1, 0, 5, 4] 0, 1⟩)
    (CubeRetractTwo.ofCircle₀₁ (Iso.refl _) δL βL fL gL
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eL _ _ (by decide))).trans hF))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eL _ _ (by decide))).trans hG))
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eL _ _ (by decide))).trans h1))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eL _ _ (by decide))).trans h2))
      (GCob3l.hom_ext h3)
      (GCob3l.hom_ext ((congrArg₂ (fun x y => x ≫ _ + _ ≫ y - _) (eL _ _ (by decide))
        (eL _ _ (by decide))).trans h4)))
    (CubeRetractTwo.ofCircle₁₀ (Iso.refl _) δR βR fR gR
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eR _ _ (by decide))).trans hF'))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eR _ _ (by decide))).trans hG'))
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eR _ _ (by decide))).trans h1'))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eR _ _ (by decide))).trans h2'))
      (GCob3l.hom_ext h3')
      (GCob3l.hom_ext ((congrArg₂ (fun x y => x ≫ _ + _ ≫ y - _) (eR _ _ (by decide))
        (eR _ _ (by decide))).trans h4')))
    (fun t => eqToIso (hX t)) ?_ ?_ ?_ lo lo' so so' shift
  · refine isCubeHom_cube_two ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans ((GCob3l.hom_ext ((eL (cubeSnoc ![false, false] true)
        (cubeSnoc ![false, true] true) (by decide)).trans ((congrArg Cob3l.homMk
          (triCobL_001_011.trans triCobR_001_101.symm)).trans (eR (cubeSnoc ![false, false] true)
            (cubeSnoc ![false, true] true) (by decide)).symm))).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((GCob3l.hom_ext ((eL (cubeSnoc ![false, false] true)
        (cubeSnoc ![true, false] true) (by decide)).trans ((congrArg Cob3l.homMk
          (triCobL_001_101.trans triCobR_001_011.symm)).trans (eR (cubeSnoc ![false, false] true)
            (cubeSnoc ![true, false] true) (by decide)).symm))).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((GCob3l.hom_ext ((eL (cubeSnoc ![false, true] true)
        (cubeSnoc ![true, true] true) (by decide)).trans ((congrArg Cob3l.homMk
          (triCobL_011_111.trans triCobR_101_111.symm)).trans (eR (cubeSnoc ![false, true] true)
            (cubeSnoc ![true, true] true) (by decide)).symm))).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((GCob3l.hom_ext ((eL (cubeSnoc ![true, false] true)
        (cubeSnoc ![true, true] true) (by decide)).trans ((congrArg Cob3l.homMk
          (triCobL_101_111.trans triCobR_011_111.symm)).trans (eR (cubeSnoc ![true, false] true)
            (cubeSnoc ![true, true] true) (by decide)).symm))).trans (Category.id_comp _).symm)
  · refine GCob3l.hom_ext ?_
    change (𝟙 _ ≫ Cob3l.homMk _) ≫ GCob3l.Hom.val (triModelL_isTriModel.gradedEdge _ hdL
        (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true)) ≫ 𝟙 _ =
      𝟙 _ ≫ GCob3l.Hom.val (triModelR_isTriModel.gradedEdge _ hdR
        (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true))
    rw [eL (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true) (by decide),
      eR (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true) (by decide),
      Category.comp_id, Category.id_comp, Category.id_comp]
    exact (Cob3l.homMk_comp _ _).trans (congrArg Cob3l.homMk
      (triCompat_TTT_01 _ _ triCobL_010_011 triCobR_100_101))
  · refine GCob3l.hom_ext ?_
    change 𝟙 _ ≫ GCob3l.Hom.val (triModelL_isTriModel.gradedEdge _ hdL
        (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true)) ≫ 𝟙 _ =
      (𝟙 _ ≫ Cob3l.homMk _) ≫ GCob3l.Hom.val (triModelR_isTriModel.gradedEdge _ hdR
        (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true))
    rw [eL (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true) (by decide),
      eR (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true) (by decide),
      Category.comp_id, Category.id_comp, Category.id_comp]
    exact (congrArg Cob3l.homMk
      (triCompat_TTT_10 _ _ triCobL_100_101 triCobR_010_011)).trans (Cob3l.homMk_comp _ _).symm

set_option maxRecDepth 100000 in
/-- **The third Reidemeister move for the heights `h 0 < h 2 < h 1`, for the cubes of models with
degree shifts.**  The formal complexes of the cubes of models of the two triangles, in the
category of smoothings with degree shifts, are homotopy equivalent; the proof is that of
`BarNatan.nonempty_homotopyEquiv_triModel_TTF`, all its morphisms being homogeneous of the
degrees that the shifts ask for. -/
theorem nonempty_homotopyEquiv_gradedTriModel_TTF
    (hdL : ∀ s s', IsCubeEdge s s' → (triModelL_isTriModel.cob (triState 0 1 2 true true false s)
      (triState 0 1 2 true true false s')).degree = triHeight s - triHeight s')
    (hdR : ∀ s s', IsCubeEdge s s' → (triModelR_isTriModel.cob (triState 1 0 2 true true false s)
      (triState 1 0 2 true true false s')).degree = triHeight s - triHeight s')
    (hL : IsCommCube (triModelL_isTriModel.gradedEdge (triState 0 1 2 true true false) hdL))
    (hR : IsCommCube (triModelR_isTriModel.gradedEdge (triState 1 0 2 true true false) hdR))
    (lo lo' : LinearOrder (Fin 3)) (so so' : LinearOrder (Fin 3 → Bool)) (shift : ℤ) :
    Nonempty (HomotopyEquiv (cubeComplex _ hL lo so shift) (cubeComplex _ hR lo' so' shift)) := by
  obtain ⟨hF, hG, h1, h2, h3, h4⟩ := (triSquareL_c2f _ _ _ _ triCobL_000_010 triCobL_000_100
    triCobL_010_110 triCobL_100_110).hom
  obtain ⟨hF', hG', h1', h2', h3', h4'⟩ := (triSquareR_c2f _ _ _ _ triCobR_000_010
    triCobR_000_100 triCobR_010_110 triCobR_100_110).hom
  have hX : ∀ t : Fin 2 → Bool,
      IsTriModel.gradedVertex triModelL (triState 0 1 2 true true false) (cubeSnoc t false) =
        IsTriModel.gradedVertex triModelR (triState 1 0 2 true true false) (cubeSnoc t false) :=
    forall_cube_two.2 ⟨rfl, rfl, rfl, rfl⟩
  let δL : IsTriModel.gradedVertex triModelL (triState 0 1 2 true true false)
        (cubeSnoc ![false, true] true) ⟶
      IsTriModel.gradedVertex triModelL (triState 0 1 2 true true false)
        (cubeSnoc ![false, false] true) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let βL : IsTriModel.gradedVertex triModelL (triState 0 1 2 true true false)
        (cubeSnoc ![true, true] true) ⟶
      IsTriModel.gradedVertex triModelL (triState 0 1 2 true true false)
        (cubeSnoc ![false, true] true) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let fL : IsTriModel.gradedVertex triModelL (triState 0 1 2 true true false)
        (cubeSnoc ![true, false] true) ⟶
      IsTriModel.gradedVertex triModelL (triState 0 1 2 true true false)
        (cubeSnoc ![false, true] true) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let gL : IsTriModel.gradedVertex triModelL (triState 0 1 2 true true false)
        (cubeSnoc ![false, true] true) ⟶
      IsTriModel.gradedVertex triModelL (triState 0 1 2 true true false)
        (cubeSnoc ![true, false] true) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let δR : IsTriModel.gradedVertex triModelR (triState 1 0 2 true true false)
        (cubeSnoc ![true, false] true) ⟶
      IsTriModel.gradedVertex triModelR (triState 1 0 2 true true false)
        (cubeSnoc ![false, false] true) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let βR : IsTriModel.gradedVertex triModelR (triState 1 0 2 true true false)
        (cubeSnoc ![true, true] true) ⟶
      IsTriModel.gradedVertex triModelR (triState 1 0 2 true true false)
        (cubeSnoc ![true, false] true) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let fR : IsTriModel.gradedVertex triModelR (triState 1 0 2 true true false)
        (cubeSnoc ![false, true] true) ⟶
      IsTriModel.gradedVertex triModelR (triState 1 0 2 true true false)
        (cubeSnoc ![true, false] true) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let gR : IsTriModel.gradedVertex triModelR (triState 1 0 2 true true false)
        (cubeSnoc ![true, false] true) ⟶
      IsTriModel.gradedVertex triModelR (triState 1 0 2 true true false)
        (cubeSnoc ![false, true] true) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  have eL : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' →
      GCob3l.Hom.val (triModelL_isTriModel.gradedEdge (triState 0 1 2 true true false) hdL s s') =
        Cob3l.homMk (triModelL_isTriModel.cob (triState 0 1 2 true true false s)
          (triState 0 1 2 true true false s')) :=
    fun s s' h => triModelL_isTriModel.val_gradedEdge _ hdL h
  have eR : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' →
      GCob3l.Hom.val (triModelR_isTriModel.gradedEdge (triState 1 0 2 true true false) hdR s s') =
        Cob3l.homMk (triModelR_isTriModel.cob (triState 1 0 2 true true false s)
          (triState 1 0 2 true true false s')) :=
    fun s s' h => triModelR_isTriModel.val_gradedEdge _ hdR h
  refine nonempty_homotopyEquiv_cubeComplex_of_retractTwo' hL hR
    (W := ⟨tableSmoothing ![3, 2, 1, 0, 5, 4] 0, 2⟩)
    (CubeRetractTwo.ofCircle₀₁ (Iso.refl _) δL βL fL gL
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eL _ _ (by decide))).trans hF))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eL _ _ (by decide))).trans hG))
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eL _ _ (by decide))).trans h1))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eL _ _ (by decide))).trans h2))
      (GCob3l.hom_ext h3)
      (GCob3l.hom_ext ((congrArg₂ (fun x y => x ≫ _ + _ ≫ y - _) (eL _ _ (by decide))
        (eL _ _ (by decide))).trans h4)))
    (CubeRetractTwo.neg (CubeRetractTwo.ofCircle₁₀ (Iso.refl _) δR βR fR gR
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eR _ _ (by decide))).trans hF'))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eR _ _ (by decide))).trans hG'))
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eR _ _ (by decide))).trans h1'))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eR _ _ (by decide))).trans h2'))
      (GCob3l.hom_ext h3')
      (GCob3l.hom_ext ((congrArg₂ (fun x y => x ≫ _ + _ ≫ y - _) (eR _ _ (by decide))
        (eR _ _ (by decide))).trans h4'))))
    (fun t => eqToIso (hX t)) ?_ ?_ ?_ lo lo' so so' shift
  · refine isCubeHom_cube_two ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans ((GCob3l.hom_ext ((eL (cubeSnoc ![false, false] false)
        (cubeSnoc ![false, true] false) (by decide)).trans ((congrArg Cob3l.homMk
          (triCobL_001_011.trans triCobR_001_101.symm)).trans (eR (cubeSnoc ![false, false] false)
            (cubeSnoc ![false, true] false) (by decide)).symm))).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((GCob3l.hom_ext ((eL (cubeSnoc ![false, false] false)
        (cubeSnoc ![true, false] false) (by decide)).trans ((congrArg Cob3l.homMk
          (triCobL_001_101.trans triCobR_001_011.symm)).trans (eR (cubeSnoc ![false, false] false)
            (cubeSnoc ![true, false] false) (by decide)).symm))).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((GCob3l.hom_ext ((eL (cubeSnoc ![false, true] false)
        (cubeSnoc ![true, true] false) (by decide)).trans ((congrArg Cob3l.homMk
          (triCobL_011_111.trans triCobR_101_111.symm)).trans (eR (cubeSnoc ![false, true] false)
            (cubeSnoc ![true, true] false) (by decide)).symm))).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((GCob3l.hom_ext ((eL (cubeSnoc ![true, false] false)
        (cubeSnoc ![true, true] false) (by decide)).trans ((congrArg Cob3l.homMk
          (triCobL_101_111.trans triCobR_011_111.symm)).trans (eR (cubeSnoc ![true, false] false)
            (cubeSnoc ![true, true] false) (by decide)).symm))).trans (Category.id_comp _).symm)
  · refine GCob3l.hom_ext ?_
    change GCob3l.Hom.val (triModelL_isTriModel.gradedEdge _ hdL
        (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true)) ≫ (-(Cob3l.homMk _ ≫ 𝟙 _)) =
      𝟙 _ ≫ GCob3l.Hom.val (triModelR_isTriModel.gradedEdge _ hdR
        (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true)) ≫ (-(𝟙 _))
    rw [eL (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true) (by decide),
      eR (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true) (by decide),
      Category.comp_id, Category.id_comp, Preadditive.comp_neg, Preadditive.comp_neg,
      Category.comp_id]
    exact congrArg Neg.neg ((Cob3l.homMk_comp _ _).trans (congrArg Cob3l.homMk
      (triCompat_TTF_01 _ _ triCobL_011_010 triCobR_101_100)))
  · refine GCob3l.hom_ext ?_
    change GCob3l.Hom.val (triModelL_isTriModel.gradedEdge _ hdL
        (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true)) ≫ 𝟙 _ =
      𝟙 _ ≫ GCob3l.Hom.val (triModelR_isTriModel.gradedEdge _ hdR
        (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true)) ≫
          (-(-(Cob3l.homMk _ ≫ 𝟙 _)))
    rw [eL (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true) (by decide),
      eR (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true) (by decide),
      Category.comp_id, Category.id_comp, neg_neg, Category.comp_id]
    exact (congrArg Cob3l.homMk
      (triCompat_TTF_10 _ _ triCobL_101_100 triCobR_011_010)).trans (Cob3l.homMk_comp _ _).symm

set_option maxRecDepth 100000 in
/-- **The third Reidemeister move for the heights `h 1 < h 2 < h 0`, for the cubes of models with
degree shifts.**  The formal complexes of the cubes of models of the two triangles, in the
category of smoothings with degree shifts, are homotopy equivalent; the proof is that of
`BarNatan.nonempty_homotopyEquiv_triModel_FFT`, all its morphisms being homogeneous of the
degrees that the shifts ask for. -/
theorem nonempty_homotopyEquiv_gradedTriModel_FFT
    (hdL : ∀ s s', IsCubeEdge s s' → (triModelL_isTriModel.cob (triState 0 1 2 false false true s)
      (triState 0 1 2 false false true s')).degree = triHeight s - triHeight s')
    (hdR : ∀ s s', IsCubeEdge s s' → (triModelR_isTriModel.cob (triState 1 0 2 false false true s)
      (triState 1 0 2 false false true s')).degree = triHeight s - triHeight s')
    (hL : IsCommCube (triModelL_isTriModel.gradedEdge (triState 0 1 2 false false true) hdL))
    (hR : IsCommCube (triModelR_isTriModel.gradedEdge (triState 1 0 2 false false true) hdR))
    (lo lo' : LinearOrder (Fin 3)) (so so' : LinearOrder (Fin 3 → Bool)) (shift : ℤ) :
    Nonempty (HomotopyEquiv (cubeComplex _ hL lo so shift) (cubeComplex _ hR lo' so' shift)) := by
  obtain ⟨hF, hG, h1, h2, h3, h4⟩ := (triSquareL_c2b _ _ _ _ triCobL_110_010 triCobL_110_100
    triCobL_010_000 triCobL_100_000).hom
  obtain ⟨hF', hG', h1', h2', h3', h4'⟩ := (triSquareR_c2b _ _ _ _ triCobR_110_010
    triCobR_110_100 triCobR_010_000 triCobR_100_000).hom
  have hX : ∀ t : Fin 2 → Bool,
      IsTriModel.gradedVertex triModelL (triState 0 1 2 false false true) (cubeSnoc t true) =
        IsTriModel.gradedVertex triModelR (triState 1 0 2 false false true) (cubeSnoc t true) :=
    forall_cube_two.2 ⟨rfl, rfl, rfl, rfl⟩
  let δL : IsTriModel.gradedVertex triModelL (triState 0 1 2 false false true)
        (cubeSnoc ![true, false] false) ⟶
      IsTriModel.gradedVertex triModelL (triState 0 1 2 false false true)
        (cubeSnoc ![false, false] false) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let βL : IsTriModel.gradedVertex triModelL (triState 0 1 2 false false true)
        (cubeSnoc ![true, true] false) ⟶
      IsTriModel.gradedVertex triModelL (triState 0 1 2 false false true)
        (cubeSnoc ![true, false] false) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let fL : IsTriModel.gradedVertex triModelL (triState 0 1 2 false false true)
        (cubeSnoc ![false, true] false) ⟶
      IsTriModel.gradedVertex triModelL (triState 0 1 2 false false true)
        (cubeSnoc ![true, false] false) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let gL : IsTriModel.gradedVertex triModelL (triState 0 1 2 false false true)
        (cubeSnoc ![true, false] false) ⟶
      IsTriModel.gradedVertex triModelL (triState 0 1 2 false false true)
        (cubeSnoc ![false, true] false) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let δR : IsTriModel.gradedVertex triModelR (triState 1 0 2 false false true)
        (cubeSnoc ![false, true] false) ⟶
      IsTriModel.gradedVertex triModelR (triState 1 0 2 false false true)
        (cubeSnoc ![false, false] false) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let βR : IsTriModel.gradedVertex triModelR (triState 1 0 2 false false true)
        (cubeSnoc ![true, true] false) ⟶
      IsTriModel.gradedVertex triModelR (triState 1 0 2 false false true)
        (cubeSnoc ![false, true] false) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let fR : IsTriModel.gradedVertex triModelR (triState 1 0 2 false false true)
        (cubeSnoc ![true, false] false) ⟶
      IsTriModel.gradedVertex triModelR (triState 1 0 2 false false true)
        (cubeSnoc ![false, true] false) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let gR : IsTriModel.gradedVertex triModelR (triState 1 0 2 false false true)
        (cubeSnoc ![false, true] false) ⟶
      IsTriModel.gradedVertex triModelR (triState 1 0 2 false false true)
        (cubeSnoc ![true, false] false) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  have eL : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' →
      GCob3l.Hom.val (triModelL_isTriModel.gradedEdge (triState 0 1 2 false false true) hdL s s') =
        Cob3l.homMk (triModelL_isTriModel.cob (triState 0 1 2 false false true s)
          (triState 0 1 2 false false true s')) :=
    fun s s' h => triModelL_isTriModel.val_gradedEdge _ hdL h
  have eR : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' →
      GCob3l.Hom.val (triModelR_isTriModel.gradedEdge (triState 1 0 2 false false true) hdR s s') =
        Cob3l.homMk (triModelR_isTriModel.cob (triState 1 0 2 false false true s)
          (triState 1 0 2 false false true s')) :=
    fun s s' h => triModelR_isTriModel.val_gradedEdge _ hdR h
  refine nonempty_homotopyEquiv_cubeComplex_of_retractTwo hL hR
    (W := ⟨tableSmoothing ![3, 2, 1, 0, 5, 4] 0, 1⟩)
    (CubeRetractTwo.ofCircle₁₀ (Iso.refl _) δL βL fL gL
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eL _ _ (by decide))).trans hF))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eL _ _ (by decide))).trans hG))
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eL _ _ (by decide))).trans h1))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eL _ _ (by decide))).trans h2))
      (GCob3l.hom_ext h3)
      (GCob3l.hom_ext ((congrArg₂ (fun x y => x ≫ _ + _ ≫ y - _) (eL _ _ (by decide))
        (eL _ _ (by decide))).trans h4)))
    (CubeRetractTwo.ofCircle₀₁ (Iso.refl _) δR βR fR gR
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eR _ _ (by decide))).trans hF'))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eR _ _ (by decide))).trans hG'))
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eR _ _ (by decide))).trans h1'))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eR _ _ (by decide))).trans h2'))
      (GCob3l.hom_ext h3')
      (GCob3l.hom_ext ((congrArg₂ (fun x y => x ≫ _ + _ ≫ y - _) (eR _ _ (by decide))
        (eR _ _ (by decide))).trans h4')))
    (fun t => eqToIso (hX t)) ?_ ?_ ?_ lo lo' so so' shift
  · refine isCubeHom_cube_two ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans ((GCob3l.hom_ext ((eL (cubeSnoc ![false, false] true)
        (cubeSnoc ![false, true] true) (by decide)).trans ((congrArg Cob3l.homMk
          (triCobL_111_101.trans triCobR_111_011.symm)).trans (eR (cubeSnoc ![false, false] true)
            (cubeSnoc ![false, true] true) (by decide)).symm))).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((GCob3l.hom_ext ((eL (cubeSnoc ![false, false] true)
        (cubeSnoc ![true, false] true) (by decide)).trans ((congrArg Cob3l.homMk
          (triCobL_111_011.trans triCobR_111_101.symm)).trans (eR (cubeSnoc ![false, false] true)
            (cubeSnoc ![true, false] true) (by decide)).symm))).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((GCob3l.hom_ext ((eL (cubeSnoc ![false, true] true)
        (cubeSnoc ![true, true] true) (by decide)).trans ((congrArg Cob3l.homMk
          (triCobL_101_001.trans triCobR_011_001.symm)).trans (eR (cubeSnoc ![false, true] true)
            (cubeSnoc ![true, true] true) (by decide)).symm))).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((GCob3l.hom_ext ((eL (cubeSnoc ![true, false] true)
        (cubeSnoc ![true, true] true) (by decide)).trans ((congrArg Cob3l.homMk
          (triCobL_011_001.trans triCobR_101_001.symm)).trans (eR (cubeSnoc ![true, false] true)
            (cubeSnoc ![true, true] true) (by decide)).symm))).trans (Category.id_comp _).symm)
  · refine GCob3l.hom_ext ?_
    change 𝟙 _ ≫ GCob3l.Hom.val (triModelL_isTriModel.gradedEdge _ hdL
        (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true)) ≫ 𝟙 _ =
      (𝟙 _ ≫ Cob3l.homMk _) ≫ GCob3l.Hom.val (triModelR_isTriModel.gradedEdge _ hdR
        (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true))
    rw [eL (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true) (by decide),
      eR (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true) (by decide),
      Category.comp_id, Category.id_comp, Category.id_comp]
    exact (congrArg Cob3l.homMk
      (triCompat_FFT_01 _ _ triCobL_100_101 triCobR_010_011)).trans (Cob3l.homMk_comp _ _).symm
  · refine GCob3l.hom_ext ?_
    change (𝟙 _ ≫ Cob3l.homMk _) ≫ GCob3l.Hom.val (triModelL_isTriModel.gradedEdge _ hdL
        (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true)) ≫ 𝟙 _ =
      𝟙 _ ≫ GCob3l.Hom.val (triModelR_isTriModel.gradedEdge _ hdR
        (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true))
    rw [eL (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true) (by decide),
      eR (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true) (by decide),
      Category.comp_id, Category.id_comp, Category.id_comp]
    exact (Cob3l.homMk_comp _ _).trans (congrArg Cob3l.homMk
      (triCompat_FFT_10 _ _ triCobL_010_011 triCobR_100_101))

set_option maxRecDepth 100000 in
/-- **The third Reidemeister move for the heights `h 2 < h 1 < h 0`, for the cubes of models with
degree shifts.**  The formal complexes of the cubes of models of the two triangles, in the
category of smoothings with degree shifts, are homotopy equivalent; the proof is that of
`BarNatan.nonempty_homotopyEquiv_triModel_FFF`, all its morphisms being homogeneous of the
degrees that the shifts ask for. -/
theorem nonempty_homotopyEquiv_gradedTriModel_FFF
    (hdL : ∀ s s', IsCubeEdge s s' → (triModelL_isTriModel.cob (triState 0 1 2 false false false s)
      (triState 0 1 2 false false false s')).degree = triHeight s - triHeight s')
    (hdR : ∀ s s', IsCubeEdge s s' → (triModelR_isTriModel.cob (triState 1 0 2 false false false s)
      (triState 1 0 2 false false false s')).degree = triHeight s - triHeight s')
    (hL : IsCommCube (triModelL_isTriModel.gradedEdge (triState 0 1 2 false false false) hdL))
    (hR : IsCommCube (triModelR_isTriModel.gradedEdge (triState 1 0 2 false false false) hdR))
    (lo lo' : LinearOrder (Fin 3)) (so so' : LinearOrder (Fin 3 → Bool)) (shift : ℤ) :
    Nonempty (HomotopyEquiv (cubeComplex _ hL lo so shift) (cubeComplex _ hR lo' so' shift)) := by
  obtain ⟨hF, hG, h1, h2, h3, h4⟩ := (triSquareL_c2b _ _ _ _ triCobL_110_010 triCobL_110_100
    triCobL_010_000 triCobL_100_000).hom
  obtain ⟨hF', hG', h1', h2', h3', h4'⟩ := (triSquareR_c2b _ _ _ _ triCobR_110_010
    triCobR_110_100 triCobR_010_000 triCobR_100_000).hom
  have hX : ∀ t : Fin 2 → Bool,
      IsTriModel.gradedVertex triModelL (triState 0 1 2 false false false) (cubeSnoc t false) =
        IsTriModel.gradedVertex triModelR (triState 1 0 2 false false false) (cubeSnoc t false) :=
    forall_cube_two.2 ⟨rfl, rfl, rfl, rfl⟩
  let δL : IsTriModel.gradedVertex triModelL (triState 0 1 2 false false false)
        (cubeSnoc ![true, false] true) ⟶
      IsTriModel.gradedVertex triModelL (triState 0 1 2 false false false)
        (cubeSnoc ![false, false] true) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let βL : IsTriModel.gradedVertex triModelL (triState 0 1 2 false false false)
        (cubeSnoc ![true, true] true) ⟶
      IsTriModel.gradedVertex triModelL (triState 0 1 2 false false false)
        (cubeSnoc ![true, false] true) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let fL : IsTriModel.gradedVertex triModelL (triState 0 1 2 false false false)
        (cubeSnoc ![false, true] true) ⟶
      IsTriModel.gradedVertex triModelL (triState 0 1 2 false false false)
        (cubeSnoc ![true, false] true) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let gL : IsTriModel.gradedVertex triModelL (triState 0 1 2 false false false)
        (cubeSnoc ![true, false] true) ⟶
      IsTriModel.gradedVertex triModelL (triState 0 1 2 false false false)
        (cubeSnoc ![false, true] true) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let δR : IsTriModel.gradedVertex triModelR (triState 1 0 2 false false false)
        (cubeSnoc ![false, true] true) ⟶
      IsTriModel.gradedVertex triModelR (triState 1 0 2 false false false)
        (cubeSnoc ![false, false] true) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let βR : IsTriModel.gradedVertex triModelR (triState 1 0 2 false false false)
        (cubeSnoc ![true, true] true) ⟶
      IsTriModel.gradedVertex triModelR (triState 1 0 2 false false false)
        (cubeSnoc ![false, true] true) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let fR : IsTriModel.gradedVertex triModelR (triState 1 0 2 false false false)
        (cubeSnoc ![true, false] true) ⟶
      IsTriModel.gradedVertex triModelR (triState 1 0 2 false false false)
        (cubeSnoc ![false, true] true) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let gR : IsTriModel.gradedVertex triModelR (triState 1 0 2 false false false)
        (cubeSnoc ![false, true] true) ⟶
      IsTriModel.gradedVertex triModelR (triState 1 0 2 false false false)
        (cubeSnoc ![true, false] true) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  have eL : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' →
      GCob3l.Hom.val (triModelL_isTriModel.gradedEdge (triState 0 1 2 false false false) hdL s s') =
        Cob3l.homMk (triModelL_isTriModel.cob (triState 0 1 2 false false false s)
          (triState 0 1 2 false false false s')) :=
    fun s s' h => triModelL_isTriModel.val_gradedEdge _ hdL h
  have eR : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' →
      GCob3l.Hom.val (triModelR_isTriModel.gradedEdge (triState 1 0 2 false false false) hdR s s') =
        Cob3l.homMk (triModelR_isTriModel.cob (triState 1 0 2 false false false s)
          (triState 1 0 2 false false false s')) :=
    fun s s' h => triModelR_isTriModel.val_gradedEdge _ hdR h
  refine nonempty_homotopyEquiv_cubeComplex_of_retractTwo' hL hR
    (W := ⟨tableSmoothing ![3, 2, 1, 0, 5, 4] 0, 2⟩)
    (CubeRetractTwo.ofCircle₁₀ (Iso.refl _) δL βL fL gL
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eL _ _ (by decide))).trans hF))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eL _ _ (by decide))).trans hG))
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eL _ _ (by decide))).trans h1))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eL _ _ (by decide))).trans h2))
      (GCob3l.hom_ext h3)
      (GCob3l.hom_ext ((congrArg₂ (fun x y => x ≫ _ + _ ≫ y - _) (eL _ _ (by decide))
        (eL _ _ (by decide))).trans h4)))
    (CubeRetractTwo.neg (CubeRetractTwo.ofCircle₀₁ (Iso.refl _) δR βR fR gR
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eR _ _ (by decide))).trans hF'))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eR _ _ (by decide))).trans hG'))
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eR _ _ (by decide))).trans h1'))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eR _ _ (by decide))).trans h2'))
      (GCob3l.hom_ext h3')
      (GCob3l.hom_ext ((congrArg₂ (fun x y => x ≫ _ + _ ≫ y - _) (eR _ _ (by decide))
        (eR _ _ (by decide))).trans h4'))))
    (fun t => eqToIso (hX t)) ?_ ?_ ?_ lo lo' so so' shift
  · refine isCubeHom_cube_two ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans ((GCob3l.hom_ext ((eL (cubeSnoc ![false, false] false)
        (cubeSnoc ![false, true] false) (by decide)).trans ((congrArg Cob3l.homMk
          (triCobL_111_101.trans triCobR_111_011.symm)).trans (eR (cubeSnoc ![false, false] false)
            (cubeSnoc ![false, true] false) (by decide)).symm))).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((GCob3l.hom_ext ((eL (cubeSnoc ![false, false] false)
        (cubeSnoc ![true, false] false) (by decide)).trans ((congrArg Cob3l.homMk
          (triCobL_111_011.trans triCobR_111_101.symm)).trans (eR (cubeSnoc ![false, false] false)
            (cubeSnoc ![true, false] false) (by decide)).symm))).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((GCob3l.hom_ext ((eL (cubeSnoc ![false, true] false)
        (cubeSnoc ![true, true] false) (by decide)).trans ((congrArg Cob3l.homMk
          (triCobL_101_001.trans triCobR_011_001.symm)).trans (eR (cubeSnoc ![false, true] false)
            (cubeSnoc ![true, true] false) (by decide)).symm))).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((GCob3l.hom_ext ((eL (cubeSnoc ![true, false] false)
        (cubeSnoc ![true, true] false) (by decide)).trans ((congrArg Cob3l.homMk
          (triCobL_011_001.trans triCobR_101_001.symm)).trans (eR (cubeSnoc ![true, false] false)
            (cubeSnoc ![true, true] false) (by decide)).symm))).trans (Category.id_comp _).symm)
  · refine GCob3l.hom_ext ?_
    change GCob3l.Hom.val (triModelL_isTriModel.gradedEdge _ hdL
        (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true)) ≫ 𝟙 _ =
      𝟙 _ ≫ GCob3l.Hom.val (triModelR_isTriModel.gradedEdge _ hdR
        (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true)) ≫
          (-(-(Cob3l.homMk _ ≫ 𝟙 _)))
    rw [eL (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true) (by decide),
      eR (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true) (by decide),
      Category.comp_id, Category.id_comp, neg_neg, Category.comp_id]
    exact (congrArg Cob3l.homMk
      (triCompat_FFF_01 _ _ triCobL_101_100 triCobR_011_010)).trans (Cob3l.homMk_comp _ _).symm
  · refine GCob3l.hom_ext ?_
    change GCob3l.Hom.val (triModelL_isTriModel.gradedEdge _ hdL
        (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true)) ≫ (-(Cob3l.homMk _ ≫ 𝟙 _)) =
      𝟙 _ ≫ GCob3l.Hom.val (triModelR_isTriModel.gradedEdge _ hdR
        (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true)) ≫ (-(𝟙 _))
    rw [eL (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true) (by decide),
      eR (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true) (by decide),
      Category.comp_id, Category.id_comp, Preadditive.comp_neg, Preadditive.comp_neg,
      Category.comp_id]
    exact congrArg Neg.neg ((Cob3l.homMk_comp _ _).trans (congrArg Cob3l.homMk
      (triCompat_FFF_10 _ _ triCobL_011_010 triCobR_101_100)))

set_option maxRecDepth 100000 in
/-- **The third Reidemeister move for the heights `h 1 < h 0 < h 2`, for the cubes of models with
degree shifts.**  The formal complexes of the cubes of models of the two triangles, in the
category of smoothings with degree shifts, are homotopy equivalent; the proof is that of
`BarNatan.nonempty_homotopyEquiv_triModel_FTT`, all its morphisms being homogeneous of the
degrees that the shifts ask for. -/
theorem nonempty_homotopyEquiv_gradedTriModel_FTT
    (hdL : ∀ s s', IsCubeEdge s s' → (triModelL_isTriModel.cob (triState 0 2 1 false true true s)
      (triState 0 2 1 false true true s')).degree = triHeight s - triHeight s')
    (hdR : ∀ s s', IsCubeEdge s s' → (triModelR_isTriModel.cob (triState 1 2 0 false true true s)
      (triState 1 2 0 false true true s')).degree = triHeight s - triHeight s')
    (hL : IsCommCube (triModelL_isTriModel.gradedEdge (triState 0 2 1 false true true) hdL))
    (hR : IsCommCube (triModelR_isTriModel.gradedEdge (triState 1 2 0 false true true) hdR))
    (lo lo' : LinearOrder (Fin 3)) (so so' : LinearOrder (Fin 3 → Bool)) (shift : ℤ) :
    Nonempty (HomotopyEquiv (cubeComplex _ hL lo so shift) (cubeComplex _ hR lo' so' shift)) := by
  obtain ⟨hF, hG, h1, h2, h3, h4⟩ := (triSquareL_c1f _ _ _ _ triCobL_110_010 triCobL_110_111
    triCobL_010_011 triCobL_111_011).hom
  obtain ⟨hF', hG', h1', h2', h3', h4'⟩ := (triSquareR_c1f _ _ _ _ triCobR_110_010
    triCobR_110_111 triCobR_010_011 triCobR_111_011).hom
  have hX : ∀ t : Fin 2 → Bool,
      IsTriModel.gradedVertex triModelL (triState 0 2 1 false true true) (cubeSnoc t false) =
        IsTriModel.gradedVertex triModelR (triState 1 2 0 false true true) (cubeSnoc t false) :=
    forall_cube_two.2 ⟨rfl, rfl, rfl, rfl⟩
  let δL : IsTriModel.gradedVertex triModelL (triState 0 2 1 false true true)
        (cubeSnoc ![true, false] true) ⟶
      IsTriModel.gradedVertex triModelL (triState 0 2 1 false true true)
        (cubeSnoc ![false, false] true) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let βL : IsTriModel.gradedVertex triModelL (triState 0 2 1 false true true)
        (cubeSnoc ![true, true] true) ⟶
      IsTriModel.gradedVertex triModelL (triState 0 2 1 false true true)
        (cubeSnoc ![true, false] true) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let fL : IsTriModel.gradedVertex triModelL (triState 0 2 1 false true true)
        (cubeSnoc ![false, true] true) ⟶
      IsTriModel.gradedVertex triModelL (triState 0 2 1 false true true)
        (cubeSnoc ![true, false] true) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let gL : IsTriModel.gradedVertex triModelL (triState 0 2 1 false true true)
        (cubeSnoc ![true, false] true) ⟶
      IsTriModel.gradedVertex triModelL (triState 0 2 1 false true true)
        (cubeSnoc ![false, true] true) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let δR : IsTriModel.gradedVertex triModelR (triState 1 2 0 false true true)
        (cubeSnoc ![false, true] true) ⟶
      IsTriModel.gradedVertex triModelR (triState 1 2 0 false true true)
        (cubeSnoc ![false, false] true) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let βR : IsTriModel.gradedVertex triModelR (triState 1 2 0 false true true)
        (cubeSnoc ![true, true] true) ⟶
      IsTriModel.gradedVertex triModelR (triState 1 2 0 false true true)
        (cubeSnoc ![false, true] true) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let fR : IsTriModel.gradedVertex triModelR (triState 1 2 0 false true true)
        (cubeSnoc ![true, false] true) ⟶
      IsTriModel.gradedVertex triModelR (triState 1 2 0 false true true)
        (cubeSnoc ![false, true] true) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 0, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let gR : IsTriModel.gradedVertex triModelR (triState 1 2 0 false true true)
        (cubeSnoc ![false, true] true) ⟶
      IsTriModel.gradedVertex triModelR (triState 1 2 0 false true true)
        (cubeSnoc ![true, false] true) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 0, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  have eL : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' →
      GCob3l.Hom.val (triModelL_isTriModel.gradedEdge (triState 0 2 1 false true true) hdL s s') =
        Cob3l.homMk (triModelL_isTriModel.cob (triState 0 2 1 false true true s)
          (triState 0 2 1 false true true s')) :=
    fun s s' h => triModelL_isTriModel.val_gradedEdge _ hdL h
  have eR : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' →
      GCob3l.Hom.val (triModelR_isTriModel.gradedEdge (triState 1 2 0 false true true) hdR s s') =
        Cob3l.homMk (triModelR_isTriModel.cob (triState 1 2 0 false true true s)
          (triState 1 2 0 false true true s')) :=
    fun s s' h => triModelR_isTriModel.val_gradedEdge _ hdR h
  refine nonempty_homotopyEquiv_cubeComplex_of_retractTwo' hL hR
    (W := ⟨tableSmoothing ![5, 4, 3, 2, 1, 0] 0, 2⟩)
    (CubeRetractTwo.ofCircle₁₀ (Iso.refl _) δL βL fL gL
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eL _ _ (by decide))).trans hF))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eL _ _ (by decide))).trans hG))
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eL _ _ (by decide))).trans h1))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eL _ _ (by decide))).trans h2))
      (GCob3l.hom_ext h3)
      (GCob3l.hom_ext ((congrArg₂ (fun x y => x ≫ _ + _ ≫ y - _) (eL _ _ (by decide))
        (eL _ _ (by decide))).trans h4)))
    (CubeRetractTwo.neg (CubeRetractTwo.ofCircle₀₁ (Iso.refl _) δR βR fR gR
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eR _ _ (by decide))).trans hF'))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eR _ _ (by decide))).trans hG'))
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eR _ _ (by decide))).trans h1'))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eR _ _ (by decide))).trans h2'))
      (GCob3l.hom_ext h3')
      (GCob3l.hom_ext ((congrArg₂ (fun x y => x ≫ _ + _ ≫ y - _) (eR _ _ (by decide))
        (eR _ _ (by decide))).trans h4'))))
    (fun t => eqToIso (hX t)) ?_ ?_ ?_ lo lo' so so' shift
  · refine isCubeHom_cube_two ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans ((GCob3l.hom_ext ((eL (cubeSnoc ![false, false] false)
        (cubeSnoc ![false, true] false) (by decide)).trans ((congrArg Cob3l.homMk
          (triCobL_100_101.trans triCobR_100_000.symm)).trans (eR (cubeSnoc ![false, false] false)
            (cubeSnoc ![false, true] false) (by decide)).symm))).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((GCob3l.hom_ext ((eL (cubeSnoc ![false, false] false)
        (cubeSnoc ![true, false] false) (by decide)).trans ((congrArg Cob3l.homMk
          (triCobL_100_000.trans triCobR_100_101.symm)).trans (eR (cubeSnoc ![false, false] false)
            (cubeSnoc ![true, false] false) (by decide)).symm))).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((GCob3l.hom_ext ((eL (cubeSnoc ![false, true] false)
        (cubeSnoc ![true, true] false) (by decide)).trans ((congrArg Cob3l.homMk
          (triCobL_101_001.trans triCobR_000_001.symm)).trans (eR (cubeSnoc ![false, true] false)
            (cubeSnoc ![true, true] false) (by decide)).symm))).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((GCob3l.hom_ext ((eL (cubeSnoc ![true, false] false)
        (cubeSnoc ![true, true] false) (by decide)).trans ((congrArg Cob3l.homMk
          (triCobL_000_001.trans triCobR_101_001.symm)).trans (eR (cubeSnoc ![true, false] false)
            (cubeSnoc ![true, true] false) (by decide)).symm))).trans (Category.id_comp _).symm)
  · refine GCob3l.hom_ext ?_
    change GCob3l.Hom.val (triModelL_isTriModel.gradedEdge _ hdL
        (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true)) ≫ 𝟙 _ =
      𝟙 _ ≫ GCob3l.Hom.val (triModelR_isTriModel.gradedEdge _ hdR
        (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true)) ≫
          (-(-(Cob3l.homMk _ ≫ 𝟙 _)))
    rw [eL (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true) (by decide),
      eR (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true) (by decide),
      Category.comp_id, Category.id_comp, neg_neg, Category.comp_id]
    exact (congrArg Cob3l.homMk
      (triCompat_FTT_01 _ _ triCobL_101_111 triCobR_000_010)).trans (Cob3l.homMk_comp _ _).symm
  · refine GCob3l.hom_ext ?_
    change GCob3l.Hom.val (triModelL_isTriModel.gradedEdge _ hdL
        (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true)) ≫ (-(Cob3l.homMk _ ≫ 𝟙 _)) =
      𝟙 _ ≫ GCob3l.Hom.val (triModelR_isTriModel.gradedEdge _ hdR
        (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true)) ≫ (-(𝟙 _))
    rw [eL (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true) (by decide),
      eR (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true) (by decide),
      Category.comp_id, Category.id_comp, Preadditive.comp_neg, Preadditive.comp_neg,
      Category.comp_id]
    exact congrArg Neg.neg ((Cob3l.homMk_comp _ _).trans (congrArg Cob3l.homMk
      (triCompat_FTT_10 _ _ triCobL_000_010 triCobR_101_111)))

set_option maxRecDepth 100000 in
/-- **The third Reidemeister move for the heights `h 2 < h 0 < h 1`, for the cubes of models with
degree shifts.**  The formal complexes of the cubes of models of the two triangles, in the
category of smoothings with degree shifts, are homotopy equivalent; the proof is that of
`BarNatan.nonempty_homotopyEquiv_triModel_TFF`, all its morphisms being homogeneous of the
degrees that the shifts ask for. -/
theorem nonempty_homotopyEquiv_gradedTriModel_TFF
    (hdL : ∀ s s', IsCubeEdge s s' → (triModelL_isTriModel.cob (triState 0 2 1 true false false s)
      (triState 0 2 1 true false false s')).degree = triHeight s - triHeight s')
    (hdR : ∀ s s', IsCubeEdge s s' → (triModelR_isTriModel.cob (triState 1 2 0 true false false s)
      (triState 1 2 0 true false false s')).degree = triHeight s - triHeight s')
    (hL : IsCommCube (triModelL_isTriModel.gradedEdge (triState 0 2 1 true false false) hdL))
    (hR : IsCommCube (triModelR_isTriModel.gradedEdge (triState 1 2 0 true false false) hdR))
    (lo lo' : LinearOrder (Fin 3)) (so so' : LinearOrder (Fin 3 → Bool)) (shift : ℤ) :
    Nonempty (HomotopyEquiv (cubeComplex _ hL lo so shift) (cubeComplex _ hR lo' so' shift)) := by
  obtain ⟨hF, hG, h1, h2, h3, h4⟩ := (triSquareL_c1b _ _ _ _ triCobL_011_010 triCobL_011_111
    triCobL_010_110 triCobL_111_110).hom
  obtain ⟨hF', hG', h1', h2', h3', h4'⟩ := (triSquareR_c1b _ _ _ _ triCobR_011_010
    triCobR_011_111 triCobR_010_110 triCobR_111_110).hom
  have hX : ∀ t : Fin 2 → Bool,
      IsTriModel.gradedVertex triModelL (triState 0 2 1 true false false) (cubeSnoc t true) =
        IsTriModel.gradedVertex triModelR (triState 1 2 0 true false false) (cubeSnoc t true) :=
    forall_cube_two.2 ⟨rfl, rfl, rfl, rfl⟩
  let δL : IsTriModel.gradedVertex triModelL (triState 0 2 1 true false false)
        (cubeSnoc ![false, true] false) ⟶
      IsTriModel.gradedVertex triModelL (triState 0 2 1 true false false)
        (cubeSnoc ![false, false] false) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let βL : IsTriModel.gradedVertex triModelL (triState 0 2 1 true false false)
        (cubeSnoc ![true, true] false) ⟶
      IsTriModel.gradedVertex triModelL (triState 0 2 1 true false false)
        (cubeSnoc ![false, true] false) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let fL : IsTriModel.gradedVertex triModelL (triState 0 2 1 true false false)
        (cubeSnoc ![true, false] false) ⟶
      IsTriModel.gradedVertex triModelL (triState 0 2 1 true false false)
        (cubeSnoc ![false, true] false) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let gL : IsTriModel.gradedVertex triModelL (triState 0 2 1 true false false)
        (cubeSnoc ![false, true] false) ⟶
      IsTriModel.gradedVertex triModelL (triState 0 2 1 true false false)
        (cubeSnoc ![true, false] false) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let δR : IsTriModel.gradedVertex triModelR (triState 1 2 0 true false false)
        (cubeSnoc ![true, false] false) ⟶
      IsTriModel.gradedVertex triModelR (triState 1 2 0 true false false)
        (cubeSnoc ![false, false] false) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let βR : IsTriModel.gradedVertex triModelR (triState 1 2 0 true false false)
        (cubeSnoc ![true, true] false) ⟶
      IsTriModel.gradedVertex triModelR (triState 1 2 0 true false false)
        (cubeSnoc ![true, false] false) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let fR : IsTriModel.gradedVertex triModelR (triState 1 2 0 true false false)
        (cubeSnoc ![false, true] false) ⟶
      IsTriModel.gradedVertex triModelR (triState 1 2 0 true false false)
        (cubeSnoc ![true, false] false) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 0, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  let gR : IsTriModel.gradedVertex triModelR (triState 1 2 0 true false false)
        (cubeSnoc ![true, false] false) ⟶
      IsTriModel.gradedVertex triModelR (triState 1 2 0 true false false)
        (cubeSnoc ![false, true] false) :=
    GCob3l.homMk (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 0, 0] 3 3) (by decide) (by decide))
      _ _ (by decide +kernel)
  have eL : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' →
      GCob3l.Hom.val (triModelL_isTriModel.gradedEdge (triState 0 2 1 true false false) hdL s s') =
        Cob3l.homMk (triModelL_isTriModel.cob (triState 0 2 1 true false false s)
          (triState 0 2 1 true false false s')) :=
    fun s s' h => triModelL_isTriModel.val_gradedEdge _ hdL h
  have eR : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' →
      GCob3l.Hom.val (triModelR_isTriModel.gradedEdge (triState 1 2 0 true false false) hdR s s') =
        Cob3l.homMk (triModelR_isTriModel.cob (triState 1 2 0 true false false s)
          (triState 1 2 0 true false false s')) :=
    fun s s' h => triModelR_isTriModel.val_gradedEdge _ hdR h
  refine nonempty_homotopyEquiv_cubeComplex_of_retractTwo hL hR
    (W := ⟨tableSmoothing ![5, 4, 3, 2, 1, 0] 0, 1⟩)
    (CubeRetractTwo.ofCircle₀₁ (Iso.refl _) δL βL fL gL
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eL _ _ (by decide))).trans hF))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eL _ _ (by decide))).trans hG))
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eL _ _ (by decide))).trans h1))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eL _ _ (by decide))).trans h2))
      (GCob3l.hom_ext h3)
      (GCob3l.hom_ext ((congrArg₂ (fun x y => x ≫ _ + _ ≫ y - _) (eL _ _ (by decide))
        (eL _ _ (by decide))).trans h4)))
    (CubeRetractTwo.ofCircle₁₀ (Iso.refl _) δR βR fR gR
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eR _ _ (by decide))).trans hF'))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eR _ _ (by decide))).trans hG'))
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eR _ _ (by decide))).trans h1'))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eR _ _ (by decide))).trans h2'))
      (GCob3l.hom_ext h3')
      (GCob3l.hom_ext ((congrArg₂ (fun x y => x ≫ _ + _ ≫ y - _) (eR _ _ (by decide))
        (eR _ _ (by decide))).trans h4')))
    (fun t => eqToIso (hX t)) ?_ ?_ ?_ lo lo' so so' shift
  · refine isCubeHom_cube_two ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans ((GCob3l.hom_ext ((eL (cubeSnoc ![false, false] true)
        (cubeSnoc ![false, true] true) (by decide)).trans ((congrArg Cob3l.homMk
          (triCobL_001_000.trans triCobR_001_101.symm)).trans (eR (cubeSnoc ![false, false] true)
            (cubeSnoc ![false, true] true) (by decide)).symm))).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((GCob3l.hom_ext ((eL (cubeSnoc ![false, false] true)
        (cubeSnoc ![true, false] true) (by decide)).trans ((congrArg Cob3l.homMk
          (triCobL_001_101.trans triCobR_001_000.symm)).trans (eR (cubeSnoc ![false, false] true)
            (cubeSnoc ![true, false] true) (by decide)).symm))).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((GCob3l.hom_ext ((eL (cubeSnoc ![false, true] true)
        (cubeSnoc ![true, true] true) (by decide)).trans ((congrArg Cob3l.homMk
          (triCobL_000_100.trans triCobR_101_100.symm)).trans (eR (cubeSnoc ![false, true] true)
            (cubeSnoc ![true, true] true) (by decide)).symm))).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((GCob3l.hom_ext ((eL (cubeSnoc ![true, false] true)
        (cubeSnoc ![true, true] true) (by decide)).trans ((congrArg Cob3l.homMk
          (triCobL_101_100.trans triCobR_000_100.symm)).trans (eR (cubeSnoc ![true, false] true)
            (cubeSnoc ![true, true] true) (by decide)).symm))).trans (Category.id_comp _).symm)
  · refine GCob3l.hom_ext ?_
    change (𝟙 _ ≫ Cob3l.homMk _) ≫ GCob3l.Hom.val (triModelL_isTriModel.gradedEdge _ hdL
        (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true)) ≫ 𝟙 _ =
      𝟙 _ ≫ GCob3l.Hom.val (triModelR_isTriModel.gradedEdge _ hdR
        (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true))
    rw [eL (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true) (by decide),
      eR (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true) (by decide),
      Category.comp_id, Category.id_comp, Category.id_comp]
    exact (Cob3l.homMk_comp _ _).trans (congrArg Cob3l.homMk
      (triCompat_TFF_01 _ _ triCobL_010_000 triCobR_111_101))
  · refine GCob3l.hom_ext ?_
    change 𝟙 _ ≫ GCob3l.Hom.val (triModelL_isTriModel.gradedEdge _ hdL
        (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true)) ≫ 𝟙 _ =
      (𝟙 _ ≫ Cob3l.homMk _) ≫ GCob3l.Hom.val (triModelR_isTriModel.gradedEdge _ hdR
        (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true))
    rw [eL (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true) (by decide),
      eR (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true) (by decide),
      Category.comp_id, Category.id_comp, Category.id_comp]
    exact (congrArg Cob3l.homMk
      (triCompat_TFF_10 _ _ triCobL_111_101 triCobR_010_000)).trans (Cob3l.homMk_comp _ _).symm

/-- **The third Reidemeister move for the cubes of the two triangles, with degree shifts.**
For every order of the heights of the three strands, the formal complexes of the cubes with
degree shifts of the two triangles are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_gradedCubeComplex_triangle (o₀ o₁ o₂ : Bool)
    (ho : ¬ (o₀ = true ∧ o₁ = false ∧ o₂ = true) ∧ ¬ (o₀ = false ∧ o₁ = true ∧ o₂ = false))
    (hT : IsCommCube
      (triT ![o₀, o₁, o₂]).cubeEdgeMap)
    (hT' : IsCommCube
      (triT' ![o₀, o₁, o₂]).cubeEdgeMap)
    (lo lo' : LinearOrder (Fin 3)) (so so' : LinearOrder (Fin 3 → Bool)) (shift : ℤ) :
    Nonempty (HomotopyEquiv
      (cubeComplex (triT ![o₀, o₁, o₂]).gradedEdge
        ((triT ![o₀, o₁, o₂]).isCommCube_gradedEdge hT) lo so shift)
      (cubeComplex (triT' ![o₀, o₁, o₂]).gradedEdge
        ((triT' ![o₀, o₁, o₂]).isCommCube_gradedEdge hT') lo' so' shift)) := by
  cases o₀ <;> cases o₁ <;> cases o₂
  · obtain ⟨hM, i⟩ := triModelL_isTriModel.exists_iso_gradedCubeComplex triArcs_isRegions
      ![false, false, false] (Equiv.refl (Fin 3))
      (triState 0 1 2 false false false) (fun s => funext fun c => by fin_cases c <;> rfl) hT
    obtain ⟨hM', i'⟩ := triModelR_isTriModel.exists_iso_gradedCubeComplex triArcs'_isRegions
      ![false, false, false] (⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩ : Fin 3 ≃ Fin 3)
      (triState 1 0 2 false false false) (fun s => funext fun c => by fin_cases c <;> rfl) hT'
    obtain ⟨E⟩ := nonempty_homotopyEquiv_gradedTriModel_FFF _ _ hM hM' lo lo' so so' shift
    obtain ⟨j⟩ := i lo so lo so shift
    obtain ⟨j'⟩ := i' lo' so' lo' so' shift
    exact ⟨(HomotopyEquiv.ofIso j).trans (E.trans (HomotopyEquiv.ofIso j'.symm))⟩
  · obtain ⟨hM, i⟩ := triModelL_isTriModel.exists_iso_gradedCubeComplex triArcs_isRegions
      ![false, false, true] (Equiv.refl (Fin 3))
      (triState 0 1 2 false false true) (fun s => funext fun c => by fin_cases c <;> rfl) hT
    obtain ⟨hM', i'⟩ := triModelR_isTriModel.exists_iso_gradedCubeComplex triArcs'_isRegions
      ![false, false, true] (⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩ : Fin 3 ≃ Fin 3)
      (triState 1 0 2 false false true) (fun s => funext fun c => by fin_cases c <;> rfl) hT'
    obtain ⟨E⟩ := nonempty_homotopyEquiv_gradedTriModel_FFT _ _ hM hM' lo lo' so so' shift
    obtain ⟨j⟩ := i lo so lo so shift
    obtain ⟨j'⟩ := i' lo' so' lo' so' shift
    exact ⟨(HomotopyEquiv.ofIso j).trans (E.trans (HomotopyEquiv.ofIso j'.symm))⟩
  · exact absurd ⟨rfl, rfl, rfl⟩ ho.2
  · obtain ⟨hM, i⟩ := triModelL_isTriModel.exists_iso_gradedCubeComplex triArcs_isRegions
      ![false, true, true] (⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩ : Fin 3 ≃ Fin 3)
      (triState 0 2 1 false true true) (fun s => funext fun c => by fin_cases c <;> rfl) hT
    obtain ⟨hM', i'⟩ := triModelR_isTriModel.exists_iso_gradedCubeComplex triArcs'_isRegions
      ![false, true, true] (⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩ : Fin 3 ≃ Fin 3)
      (triState 1 2 0 false true true) (fun s => funext fun c => by fin_cases c <;> rfl) hT'
    obtain ⟨E⟩ := nonempty_homotopyEquiv_gradedTriModel_FTT _ _ hM hM' lo lo' so so' shift
    obtain ⟨j⟩ := i lo so lo so shift
    obtain ⟨j'⟩ := i' lo' so' lo' so' shift
    exact ⟨(HomotopyEquiv.ofIso j).trans (E.trans (HomotopyEquiv.ofIso j'.symm))⟩
  · obtain ⟨hM, i⟩ := triModelL_isTriModel.exists_iso_gradedCubeComplex triArcs_isRegions
      ![true, false, false] (⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩ : Fin 3 ≃ Fin 3)
      (triState 0 2 1 true false false) (fun s => funext fun c => by fin_cases c <;> rfl) hT
    obtain ⟨hM', i'⟩ := triModelR_isTriModel.exists_iso_gradedCubeComplex triArcs'_isRegions
      ![true, false, false] (⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩ : Fin 3 ≃ Fin 3)
      (triState 1 2 0 true false false) (fun s => funext fun c => by fin_cases c <;> rfl) hT'
    obtain ⟨E⟩ := nonempty_homotopyEquiv_gradedTriModel_TFF _ _ hM hM' lo lo' so so' shift
    obtain ⟨j⟩ := i lo so lo so shift
    obtain ⟨j'⟩ := i' lo' so' lo' so' shift
    exact ⟨(HomotopyEquiv.ofIso j).trans (E.trans (HomotopyEquiv.ofIso j'.symm))⟩
  · exact absurd ⟨rfl, rfl, rfl⟩ ho.1
  · obtain ⟨hM, i⟩ := triModelL_isTriModel.exists_iso_gradedCubeComplex triArcs_isRegions
      ![true, true, false] (Equiv.refl (Fin 3))
      (triState 0 1 2 true true false) (fun s => funext fun c => by fin_cases c <;> rfl) hT
    obtain ⟨hM', i'⟩ := triModelR_isTriModel.exists_iso_gradedCubeComplex triArcs'_isRegions
      ![true, true, false] (⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩ : Fin 3 ≃ Fin 3)
      (triState 1 0 2 true true false) (fun s => funext fun c => by fin_cases c <;> rfl) hT'
    obtain ⟨E⟩ := nonempty_homotopyEquiv_gradedTriModel_TTF _ _ hM hM' lo lo' so so' shift
    obtain ⟨j⟩ := i lo so lo so shift
    obtain ⟨j'⟩ := i' lo' so' lo' so' shift
    exact ⟨(HomotopyEquiv.ofIso j).trans (E.trans (HomotopyEquiv.ofIso j'.symm))⟩
  · obtain ⟨hM, i⟩ := triModelL_isTriModel.exists_iso_gradedCubeComplex triArcs_isRegions
      ![true, true, true] (Equiv.refl (Fin 3))
      (triState 0 1 2 true true true) (fun s => funext fun c => by fin_cases c <;> rfl) hT
    obtain ⟨hM', i'⟩ := triModelR_isTriModel.exists_iso_gradedCubeComplex triArcs'_isRegions
      ![true, true, true] (⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩ : Fin 3 ≃ Fin 3)
      (triState 1 0 2 true true true) (fun s => funext fun c => by fin_cases c <;> rfl) hT'
    obtain ⟨E⟩ := nonempty_homotopyEquiv_gradedTriModel_TTT _ _ hM hM' lo lo' so so' shift
    obtain ⟨j⟩ := i lo so lo so shift
    obtain ⟨j'⟩ := i' lo' so' lo' so' shift
    exact ⟨(HomotopyEquiv.ofIso j).trans (E.trans (HomotopyEquiv.ofIso j'.symm))⟩

/-- **The third Reidemeister move, by entries.**  For the two sides of the third Reidemeister
move, three strands around a triangle before and after one of them is moved across the crossing
of the other two, with any directions: the entries of a homotopy equivalence between the formal
complexes of the two cubes, the crossings being ordered by their numbers, such that the entries
of its two chain maps are homogeneous of degree the difference of the heights of the states. -/
theorem exists_cubeEquivData_triangle {a b c d e f : Bool} (h : Equiv.Perm (Fin 3))
    (L L' : OrientedTangleDiagram [a, b, c, d, e, f]) (hL : L.toTangleDiagram = triangle h)
    (hL' : L'.toTangleDiagram = triangle' h) :
    ∃ D : CubeEquivData L.cubeEdgeMap inferInstance L.numNegative L'.cubeEdgeMap inferInstance
        L'.numNegative,
      (∀ s t, D.hom s t ∈ Cob3l.homogeneous (L.smoothing s) (L'.smoothing t)
        ((cubeHeight s : ℤ) - cubeHeight t)) ∧
      ∀ t s, D.inv t s ∈ Cob3l.homogeneous (L'.smoothing t) (L.smoothing s)
        ((cubeHeight t : ℤ) - cubeHeight s) := by
  have hn := OrientedTangleDiagram.numNegative_triangle_eq h L L' hL hL'
  have hP := L.toTangleDiagram.planar
  have hP' := L'.toTangleDiagram.planar
  obtain ⟨t, ht⟩ := ArcDiagram.IsDrawable.exists_isCheckerboard hP fun _ => ⟨2, rfl⟩
  obtain ⟨t', ht'⟩ := ArcDiagram.IsDrawable.exists_isCheckerboard hP' fun _ => ⟨2, rfl⟩
  have hc : IsCommCube L.cubeEdgeMap := L.toTangleDiagram.isCommCube_cubeEdgeMap ht
    fun s q => ArcDiagram.IsDrawable.smoothing_pair hP _ q
  have hc' : IsCommCube L'.cubeEdgeMap := L'.toTangleDiagram.isCommCube_cubeEdgeMap ht'
    fun s q => ArcDiagram.IsDrawable.smoothing_pair hP' _ q
  rw [hn]
  obtain ⟨T, st, h1, h2, h3, lf, hlf⟩ := L
  obtain ⟨T', st', h1', h2', h3', lf', hlf'⟩ := L'
  subst hL hL'
  let so : LinearOrder (Fin 3 → Bool) :=
    LinearOrder.lift' (Fintype.equivFin (Fin 3 → Bool)) (Equiv.injective _)
  obtain ⟨E⟩ := nonempty_homotopyEquiv_gradedCubeComplex_triangle (decide (h 0 < h 1))
    (decide (h 0 < h 2)) (decide (h 1 < h 2)) ⟨by
      simp only [decide_eq_true_eq, decide_eq_false_iff_not]
      exact fun ⟨h₁, h₂, h₃⟩ => h₂ (h₁.trans h₃), by
      simp only [decide_eq_true_eq, decide_eq_false_iff_not]
      exact fun ⟨h₁, h₂, h₃⟩ => h₁ (lt_of_lt_of_le h₂ (not_lt.1 h₃))⟩ hc hc' inferInstance
    inferInstance so so
    ((⟨triangle' h, st', h1', h2', h3', lf', hlf'⟩ : OrientedTangleDiagram [a, b, c, d, e, f]).numNegative)
  exact TangleDiagram.exists_cubeEquivData_of_graded _ _ hc hc' E

end BarNatan
