/-
Chain endomorphisms of the cube of the triangle of the third Reidemeister move.
-/
import Canon.Lemmas.BarNatan.CubeRetractRigid
import Canon.Lemmas.BarNatan.GradedReidemeisterThree
import Canon.Lemmas.BarNatan.PairingDegree
import Canon.Lemmas.BarNatan.SaddleTorsion

/-!
# The cube of the triangle is rigid

In the category of smoothings with degree shifts, every chain endomorphism of the formal
complex of the cube of the triangle before the third Reidemeister move is homotopic to an
integer multiple of the identity (`BarNatan.exists_homotopy_zsmul_id_gradedCubeComplex_triangle`).
One face of the cube is the square of the second Reidemeister move; once it is retracted onto
a point, the complex is the cone on five smoothings without loops, with five different sets of
arcs and joined by saddles: a morphism of degree `0` from such a smoothing to itself is an
integer multiple of the identity, there is none between two different ones, and the saddles
have no torsion.  The proof follows the six cases of
`Canon/Lemmas/BarNatan/GradedReidemeisterThree.lean`, one for each order of the heights of the
three strands.
-/

open CategoryTheory

namespace BarNatan

open TangleDiagram

set_option maxRecDepth 100000 in
/-- **The cube of models of the triangle before the move is rigid, for the heights
`h 0 < h 1 < h 2`.**  In the category of smoothings with degree shifts, every chain
endomorphism of the formal complex of the cube of models is homotopic to an integer multiple
of the identity: the second Reidemeister move on one face leaves five different smoothings
without loops, joined by saddles. -/
theorem exists_homotopy_zsmul_id_gradedTriModelL_TTT
    (hdL : ∀ s s', IsCubeEdge s s' →
      (triModelL_isTriModel.cob (triState 0 1 2 true true true s)
        (triState 0 1 2 true true true s')).degree = triHeight s - triHeight s')
    (hL : IsCommCube (triModelL_isTriModel.gradedEdge (triState 0 1 2 true true true) hdL))
    (lo : LinearOrder (Fin 3)) (so : LinearOrder (Fin 3 → Bool)) (shift : ℤ)
    (φ : cubeComplex _ hL lo so shift ⟶ cubeComplex _ hL lo so shift) :
    ∃ n : ℤ, Nonempty (Homotopy φ (n • 𝟙 _)) := by
  obtain ⟨hF, hG, h1, h2, h3, h4⟩ := (triSquareL_c2f _ _ _ _ triCobL_000_010 triCobL_000_100
    triCobL_010_110 triCobL_100_110).hom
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
  have eL : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' →
      GCob3l.Hom.val (triModelL_isTriModel.gradedEdge (triState 0 1 2 true true true) hdL s s') =
        Cob3l.homMk (triModelL_isTriModel.cob (triState 0 1 2 true true true s)
          (triState 0 1 2 true true true s')) :=
    fun s s' h => triModelL_isTriModel.val_gradedEdge _ hdL h
  have keyT : ∀ t : Fin 2 → Bool, cubeSnoc t true ≠ cubeSnoc ![false, true] false := by decide
  have keyP : ∀ t t' : Fin 2 → Bool, t ≠ t' → cubeHeight t = cubeHeight t' →
      (triModelL (triState 0 1 2 true true true (cubeSnoc t true))).pair ≠
        (triModelL (triState 0 1 2 true true true (cubeSnoc t' true))).pair := by decide
  have keyS : ∀ t t' : Fin 2 → Bool, cubeHeight t = cubeHeight t' →
      triHeight (cubeSnoc t true) = triHeight (cubeSnoc t' true) := by decide
  have key1 : ∀ s : Fin 3 → Bool, s ≠ cubeSnoc ![false, true] false →
      triState 0 1 2 true true true s ≠ ![false, true, false] := by decide
  have key2 : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' →
      IsCubeEdge (triState 0 1 2 true true true s) (triState 0 1 2 true true true s') ∨
        IsCubeEdge (triState 0 1 2 true true true s') (triState 0 1 2 true true true s) := by
    decide
  have hW : IsEmpty (tableSmoothing ![3, 2, 1, 0, 5, 4] 0).Loop :=
    (inferInstance : IsEmpty (Fin 0))
  have hl : ∀ s : Fin 3 → Bool, s ≠ cubeSnoc ![false, true] false →
      IsEmpty (IsTriModel.gradedVertex triModelL (triState 0 1 2 true true true)
        s).smoothing.Loop :=
    fun s hs => isEmpty_loop_triModelL _ (key1 s hs)
  have hτ : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' → s ≠ cubeSnoc ![false, true] false →
      s' ≠ cubeSnoc ![false, true] false → ∀ n : ℤ,
      n • triModelL_isTriModel.gradedEdge (triState 0 1 2 true true true) hdL s s' = 0 →
        n = 0 :=
    fun s s' h hs hs' n hn => GCob3l.eq_zero_of_zsmul_eq_zero_of_val _ (fun n hn => by
      rw [eL s s' h] at hn
      exact triModelL_cob_torsionFree _ _ (key1 s hs) (key1 s' hs') (key2 s s' h) hn) hn
  refine exists_homotopy_zsmul_id_of_retractTwo hL
    (W := ⟨tableSmoothing ![3, 2, 1, 0, 5, 4] 0, 1⟩)
    (CubeRetractTwo.ofCircle₀₁ (Iso.refl _) δL βL fL gL
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eL _ _ (by decide))).trans hF))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eL _ _ (by decide))).trans hG))
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eL _ _ (by decide))).trans h1))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eL _ _ (by decide))).trans h2))
      (GCob3l.hom_ext h3)
      (GCob3l.hom_ext ((congrArg₂ (fun x y => x ≫ _ + _ ≫ y - _) (eL _ _ (by decide))
        (eL _ _ (by decide))).trans h4)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ lo so shift φ
  · exact fun f => GCob3l.exists_eq_zsmul_id _ hW f
  · exact fun t f => GCob3l.exists_eq_zsmul_id _ (hl _ (keyT t)) f
  · exact fun t t' htt hh f => GCob3l.eq_zero_of_pair_ne (hl _ (keyT t)) (hl _ (keyT t'))
      (keyS t t' hh) (keyP t t' htt hh) f
  · exact fun f => GCob3l.eq_zero_of_pair_ne hW (hl _ (keyT _)) (by decide) (by decide) f
  · exact fun f => GCob3l.eq_zero_of_pair_ne (hl _ (keyT _)) hW (by decide) (by decide) f
  · exact fun t t' htt n hn =>
      hτ _ _ ((isCubeEdge_cubeSnoc true).2 htt) (keyT t) (keyT t') n hn
  · exact Or.inr fun n hn => hτ (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true)
      (by decide) (by decide) (by decide) n
      ((congrArg (n • ·) (Category.id_comp _).symm).trans hn)

set_option maxRecDepth 100000 in
/-- **The cube of models of the triangle before the move is rigid, for the heights
`h 0 < h 2 < h 1`.**  In the category of smoothings with degree shifts, every chain
endomorphism of the formal complex of the cube of models is homotopic to an integer multiple
of the identity: the second Reidemeister move on one face leaves five different smoothings
without loops, joined by saddles. -/
theorem exists_homotopy_zsmul_id_gradedTriModelL_TTF
    (hdL : ∀ s s', IsCubeEdge s s' →
      (triModelL_isTriModel.cob (triState 0 1 2 true true false s)
        (triState 0 1 2 true true false s')).degree = triHeight s - triHeight s')
    (hL : IsCommCube (triModelL_isTriModel.gradedEdge (triState 0 1 2 true true false) hdL))
    (lo : LinearOrder (Fin 3)) (so : LinearOrder (Fin 3 → Bool)) (shift : ℤ)
    (φ : cubeComplex _ hL lo so shift ⟶ cubeComplex _ hL lo so shift) :
    ∃ n : ℤ, Nonempty (Homotopy φ (n • 𝟙 _)) := by
  obtain ⟨hF, hG, h1, h2, h3, h4⟩ := (triSquareL_c2f _ _ _ _ triCobL_000_010 triCobL_000_100
    triCobL_010_110 triCobL_100_110).hom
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
  have eL : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' →
      GCob3l.Hom.val (triModelL_isTriModel.gradedEdge (triState 0 1 2 true true false) hdL s s') =
        Cob3l.homMk (triModelL_isTriModel.cob (triState 0 1 2 true true false s)
          (triState 0 1 2 true true false s')) :=
    fun s s' h => triModelL_isTriModel.val_gradedEdge _ hdL h
  have keyT : ∀ t : Fin 2 → Bool, cubeSnoc t false ≠ cubeSnoc ![false, true] true := by decide
  have keyP : ∀ t t' : Fin 2 → Bool, t ≠ t' → cubeHeight t = cubeHeight t' →
      (triModelL (triState 0 1 2 true true false (cubeSnoc t false))).pair ≠
        (triModelL (triState 0 1 2 true true false (cubeSnoc t' false))).pair := by decide
  have keyS : ∀ t t' : Fin 2 → Bool, cubeHeight t = cubeHeight t' →
      triHeight (cubeSnoc t false) = triHeight (cubeSnoc t' false) := by decide
  have key1 : ∀ s : Fin 3 → Bool, s ≠ cubeSnoc ![false, true] true →
      triState 0 1 2 true true false s ≠ ![false, true, false] := by decide
  have key2 : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' →
      IsCubeEdge (triState 0 1 2 true true false s) (triState 0 1 2 true true false s') ∨
        IsCubeEdge (triState 0 1 2 true true false s') (triState 0 1 2 true true false s) := by
    decide
  have hW : IsEmpty (tableSmoothing ![3, 2, 1, 0, 5, 4] 0).Loop :=
    (inferInstance : IsEmpty (Fin 0))
  have hl : ∀ s : Fin 3 → Bool, s ≠ cubeSnoc ![false, true] true →
      IsEmpty (IsTriModel.gradedVertex triModelL (triState 0 1 2 true true false)
        s).smoothing.Loop :=
    fun s hs => isEmpty_loop_triModelL _ (key1 s hs)
  have hτ : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' → s ≠ cubeSnoc ![false, true] true →
      s' ≠ cubeSnoc ![false, true] true → ∀ n : ℤ,
      n • triModelL_isTriModel.gradedEdge (triState 0 1 2 true true false) hdL s s' = 0 →
        n = 0 :=
    fun s s' h hs hs' n hn => GCob3l.eq_zero_of_zsmul_eq_zero_of_val _ (fun n hn => by
      rw [eL s s' h] at hn
      exact triModelL_cob_torsionFree _ _ (key1 s hs) (key1 s' hs') (key2 s s' h) hn) hn
  refine exists_homotopy_zsmul_id_of_retractTwo' hL
    (W := ⟨tableSmoothing ![3, 2, 1, 0, 5, 4] 0, 2⟩)
    (CubeRetractTwo.ofCircle₀₁ (Iso.refl _) δL βL fL gL
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eL _ _ (by decide))).trans hF))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eL _ _ (by decide))).trans hG))
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eL _ _ (by decide))).trans h1))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eL _ _ (by decide))).trans h2))
      (GCob3l.hom_ext h3)
      (GCob3l.hom_ext ((congrArg₂ (fun x y => x ≫ _ + _ ≫ y - _) (eL _ _ (by decide))
        (eL _ _ (by decide))).trans h4)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ lo so shift φ
  · exact fun f => GCob3l.exists_eq_zsmul_id _ hW f
  · exact fun t f => GCob3l.exists_eq_zsmul_id _ (hl _ (keyT t)) f
  · exact fun t t' htt hh f => GCob3l.eq_zero_of_pair_ne (hl _ (keyT t)) (hl _ (keyT t'))
      (keyS t t' hh) (keyP t t' htt hh) f
  · exact fun f => GCob3l.eq_zero_of_pair_ne hW (hl _ (keyT _)) (by decide) (by decide) f
  · exact fun f => GCob3l.eq_zero_of_pair_ne (hl _ (keyT _)) hW (by decide) (by decide) f
  · exact fun t t' htt n hn =>
      hτ _ _ ((isCubeEdge_cubeSnoc false).2 htt) (keyT t) (keyT t') n hn
  · exact Or.inr fun n hn => hτ (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true)
      (by decide) (by decide) (by decide) n
      ((congrArg (n • ·) (Category.comp_id _).symm).trans hn)

set_option maxRecDepth 100000 in
/-- **The cube of models of the triangle before the move is rigid, for the heights
`h 1 < h 2 < h 0`.**  In the category of smoothings with degree shifts, every chain
endomorphism of the formal complex of the cube of models is homotopic to an integer multiple
of the identity: the second Reidemeister move on one face leaves five different smoothings
without loops, joined by saddles. -/
theorem exists_homotopy_zsmul_id_gradedTriModelL_FFT
    (hdL : ∀ s s', IsCubeEdge s s' →
      (triModelL_isTriModel.cob (triState 0 1 2 false false true s)
        (triState 0 1 2 false false true s')).degree = triHeight s - triHeight s')
    (hL : IsCommCube (triModelL_isTriModel.gradedEdge (triState 0 1 2 false false true) hdL))
    (lo : LinearOrder (Fin 3)) (so : LinearOrder (Fin 3 → Bool)) (shift : ℤ)
    (φ : cubeComplex _ hL lo so shift ⟶ cubeComplex _ hL lo so shift) :
    ∃ n : ℤ, Nonempty (Homotopy φ (n • 𝟙 _)) := by
  obtain ⟨hF, hG, h1, h2, h3, h4⟩ := (triSquareL_c2b _ _ _ _ triCobL_110_010 triCobL_110_100
    triCobL_010_000 triCobL_100_000).hom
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
  have eL : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' →
      GCob3l.Hom.val (triModelL_isTriModel.gradedEdge (triState 0 1 2 false false true) hdL s s') =
        Cob3l.homMk (triModelL_isTriModel.cob (triState 0 1 2 false false true s)
          (triState 0 1 2 false false true s')) :=
    fun s s' h => triModelL_isTriModel.val_gradedEdge _ hdL h
  have keyT : ∀ t : Fin 2 → Bool, cubeSnoc t true ≠ cubeSnoc ![true, false] false := by decide
  have keyP : ∀ t t' : Fin 2 → Bool, t ≠ t' → cubeHeight t = cubeHeight t' →
      (triModelL (triState 0 1 2 false false true (cubeSnoc t true))).pair ≠
        (triModelL (triState 0 1 2 false false true (cubeSnoc t' true))).pair := by decide
  have keyS : ∀ t t' : Fin 2 → Bool, cubeHeight t = cubeHeight t' →
      triHeight (cubeSnoc t true) = triHeight (cubeSnoc t' true) := by decide
  have key1 : ∀ s : Fin 3 → Bool, s ≠ cubeSnoc ![true, false] false →
      triState 0 1 2 false false true s ≠ ![false, true, false] := by decide
  have key2 : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' →
      IsCubeEdge (triState 0 1 2 false false true s) (triState 0 1 2 false false true s') ∨
        IsCubeEdge (triState 0 1 2 false false true s') (triState 0 1 2 false false true s) := by
    decide
  have hW : IsEmpty (tableSmoothing ![3, 2, 1, 0, 5, 4] 0).Loop :=
    (inferInstance : IsEmpty (Fin 0))
  have hl : ∀ s : Fin 3 → Bool, s ≠ cubeSnoc ![true, false] false →
      IsEmpty (IsTriModel.gradedVertex triModelL (triState 0 1 2 false false true)
        s).smoothing.Loop :=
    fun s hs => isEmpty_loop_triModelL _ (key1 s hs)
  have hτ : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' → s ≠ cubeSnoc ![true, false] false →
      s' ≠ cubeSnoc ![true, false] false → ∀ n : ℤ,
      n • triModelL_isTriModel.gradedEdge (triState 0 1 2 false false true) hdL s s' = 0 →
        n = 0 :=
    fun s s' h hs hs' n hn => GCob3l.eq_zero_of_zsmul_eq_zero_of_val _ (fun n hn => by
      rw [eL s s' h] at hn
      exact triModelL_cob_torsionFree _ _ (key1 s hs) (key1 s' hs') (key2 s s' h) hn) hn
  refine exists_homotopy_zsmul_id_of_retractTwo hL
    (W := ⟨tableSmoothing ![3, 2, 1, 0, 5, 4] 0, 1⟩)
    (CubeRetractTwo.ofCircle₁₀ (Iso.refl _) δL βL fL gL
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eL _ _ (by decide))).trans hF))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eL _ _ (by decide))).trans hG))
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eL _ _ (by decide))).trans h1))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eL _ _ (by decide))).trans h2))
      (GCob3l.hom_ext h3)
      (GCob3l.hom_ext ((congrArg₂ (fun x y => x ≫ _ + _ ≫ y - _) (eL _ _ (by decide))
        (eL _ _ (by decide))).trans h4)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ lo so shift φ
  · exact fun f => GCob3l.exists_eq_zsmul_id _ hW f
  · exact fun t f => GCob3l.exists_eq_zsmul_id _ (hl _ (keyT t)) f
  · exact fun t t' htt hh f => GCob3l.eq_zero_of_pair_ne (hl _ (keyT t)) (hl _ (keyT t'))
      (keyS t t' hh) (keyP t t' htt hh) f
  · exact fun f => GCob3l.eq_zero_of_pair_ne hW (hl _ (keyT _)) (by decide) (by decide) f
  · exact fun f => GCob3l.eq_zero_of_pair_ne (hl _ (keyT _)) hW (by decide) (by decide) f
  · exact fun t t' htt n hn =>
      hτ _ _ ((isCubeEdge_cubeSnoc true).2 htt) (keyT t) (keyT t') n hn
  · exact Or.inl fun n hn => hτ (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true)
      (by decide) (by decide) (by decide) n
      ((congrArg (n • ·) (Category.id_comp _).symm).trans hn)

set_option maxRecDepth 100000 in
/-- **The cube of models of the triangle before the move is rigid, for the heights
`h 2 < h 1 < h 0`.**  In the category of smoothings with degree shifts, every chain
endomorphism of the formal complex of the cube of models is homotopic to an integer multiple
of the identity: the second Reidemeister move on one face leaves five different smoothings
without loops, joined by saddles. -/
theorem exists_homotopy_zsmul_id_gradedTriModelL_FFF
    (hdL : ∀ s s', IsCubeEdge s s' →
      (triModelL_isTriModel.cob (triState 0 1 2 false false false s)
        (triState 0 1 2 false false false s')).degree = triHeight s - triHeight s')
    (hL : IsCommCube (triModelL_isTriModel.gradedEdge (triState 0 1 2 false false false) hdL))
    (lo : LinearOrder (Fin 3)) (so : LinearOrder (Fin 3 → Bool)) (shift : ℤ)
    (φ : cubeComplex _ hL lo so shift ⟶ cubeComplex _ hL lo so shift) :
    ∃ n : ℤ, Nonempty (Homotopy φ (n • 𝟙 _)) := by
  obtain ⟨hF, hG, h1, h2, h3, h4⟩ := (triSquareL_c2b _ _ _ _ triCobL_110_010 triCobL_110_100
    triCobL_010_000 triCobL_100_000).hom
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
  have eL : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' →
      GCob3l.Hom.val (triModelL_isTriModel.gradedEdge (triState 0 1 2 false false false) hdL s s') =
        Cob3l.homMk (triModelL_isTriModel.cob (triState 0 1 2 false false false s)
          (triState 0 1 2 false false false s')) :=
    fun s s' h => triModelL_isTriModel.val_gradedEdge _ hdL h
  have keyT : ∀ t : Fin 2 → Bool, cubeSnoc t false ≠ cubeSnoc ![true, false] true := by decide
  have keyP : ∀ t t' : Fin 2 → Bool, t ≠ t' → cubeHeight t = cubeHeight t' →
      (triModelL (triState 0 1 2 false false false (cubeSnoc t false))).pair ≠
        (triModelL (triState 0 1 2 false false false (cubeSnoc t' false))).pair := by decide
  have keyS : ∀ t t' : Fin 2 → Bool, cubeHeight t = cubeHeight t' →
      triHeight (cubeSnoc t false) = triHeight (cubeSnoc t' false) := by decide
  have key1 : ∀ s : Fin 3 → Bool, s ≠ cubeSnoc ![true, false] true →
      triState 0 1 2 false false false s ≠ ![false, true, false] := by decide
  have key2 : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' →
      IsCubeEdge (triState 0 1 2 false false false s) (triState 0 1 2 false false false s') ∨
        IsCubeEdge (triState 0 1 2 false false false s') (triState 0 1 2 false false false s) := by
    decide
  have hW : IsEmpty (tableSmoothing ![3, 2, 1, 0, 5, 4] 0).Loop :=
    (inferInstance : IsEmpty (Fin 0))
  have hl : ∀ s : Fin 3 → Bool, s ≠ cubeSnoc ![true, false] true →
      IsEmpty (IsTriModel.gradedVertex triModelL (triState 0 1 2 false false false)
        s).smoothing.Loop :=
    fun s hs => isEmpty_loop_triModelL _ (key1 s hs)
  have hτ : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' → s ≠ cubeSnoc ![true, false] true →
      s' ≠ cubeSnoc ![true, false] true → ∀ n : ℤ,
      n • triModelL_isTriModel.gradedEdge (triState 0 1 2 false false false) hdL s s' = 0 →
        n = 0 :=
    fun s s' h hs hs' n hn => GCob3l.eq_zero_of_zsmul_eq_zero_of_val _ (fun n hn => by
      rw [eL s s' h] at hn
      exact triModelL_cob_torsionFree _ _ (key1 s hs) (key1 s' hs') (key2 s s' h) hn) hn
  refine exists_homotopy_zsmul_id_of_retractTwo' hL
    (W := ⟨tableSmoothing ![3, 2, 1, 0, 5, 4] 0, 2⟩)
    (CubeRetractTwo.ofCircle₁₀ (Iso.refl _) δL βL fL gL
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eL _ _ (by decide))).trans hF))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eL _ _ (by decide))).trans hG))
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eL _ _ (by decide))).trans h1))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eL _ _ (by decide))).trans h2))
      (GCob3l.hom_ext h3)
      (GCob3l.hom_ext ((congrArg₂ (fun x y => x ≫ _ + _ ≫ y - _) (eL _ _ (by decide))
        (eL _ _ (by decide))).trans h4)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ lo so shift φ
  · exact fun f => GCob3l.exists_eq_zsmul_id _ hW f
  · exact fun t f => GCob3l.exists_eq_zsmul_id _ (hl _ (keyT t)) f
  · exact fun t t' htt hh f => GCob3l.eq_zero_of_pair_ne (hl _ (keyT t)) (hl _ (keyT t'))
      (keyS t t' hh) (keyP t t' htt hh) f
  · exact fun f => GCob3l.eq_zero_of_pair_ne hW (hl _ (keyT _)) (by decide) (by decide) f
  · exact fun f => GCob3l.eq_zero_of_pair_ne (hl _ (keyT _)) hW (by decide) (by decide) f
  · exact fun t t' htt n hn =>
      hτ _ _ ((isCubeEdge_cubeSnoc false).2 htt) (keyT t) (keyT t') n hn
  · exact Or.inl fun n hn => hτ (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true)
      (by decide) (by decide) (by decide) n
      ((congrArg (n • ·) (Category.comp_id _).symm).trans hn)

set_option maxRecDepth 100000 in
/-- **The cube of models of the triangle before the move is rigid, for the heights
`h 1 < h 0 < h 2`.**  In the category of smoothings with degree shifts, every chain
endomorphism of the formal complex of the cube of models is homotopic to an integer multiple
of the identity: the second Reidemeister move on one face leaves five different smoothings
without loops, joined by saddles. -/
theorem exists_homotopy_zsmul_id_gradedTriModelL_FTT
    (hdL : ∀ s s', IsCubeEdge s s' →
      (triModelL_isTriModel.cob (triState 0 2 1 false true true s)
        (triState 0 2 1 false true true s')).degree = triHeight s - triHeight s')
    (hL : IsCommCube (triModelL_isTriModel.gradedEdge (triState 0 2 1 false true true) hdL))
    (lo : LinearOrder (Fin 3)) (so : LinearOrder (Fin 3 → Bool)) (shift : ℤ)
    (φ : cubeComplex _ hL lo so shift ⟶ cubeComplex _ hL lo so shift) :
    ∃ n : ℤ, Nonempty (Homotopy φ (n • 𝟙 _)) := by
  obtain ⟨hF, hG, h1, h2, h3, h4⟩ := (triSquareL_c1f _ _ _ _ triCobL_110_010 triCobL_110_111
    triCobL_010_011 triCobL_111_011).hom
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
  have eL : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' →
      GCob3l.Hom.val (triModelL_isTriModel.gradedEdge (triState 0 2 1 false true true) hdL s s') =
        Cob3l.homMk (triModelL_isTriModel.cob (triState 0 2 1 false true true s)
          (triState 0 2 1 false true true s')) :=
    fun s s' h => triModelL_isTriModel.val_gradedEdge _ hdL h
  have keyT : ∀ t : Fin 2 → Bool, cubeSnoc t false ≠ cubeSnoc ![true, false] true := by decide
  have keyP : ∀ t t' : Fin 2 → Bool, t ≠ t' → cubeHeight t = cubeHeight t' →
      (triModelL (triState 0 2 1 false true true (cubeSnoc t false))).pair ≠
        (triModelL (triState 0 2 1 false true true (cubeSnoc t' false))).pair := by decide
  have keyS : ∀ t t' : Fin 2 → Bool, cubeHeight t = cubeHeight t' →
      triHeight (cubeSnoc t false) = triHeight (cubeSnoc t' false) := by decide
  have key1 : ∀ s : Fin 3 → Bool, s ≠ cubeSnoc ![true, false] true →
      triState 0 2 1 false true true s ≠ ![false, true, false] := by decide
  have key2 : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' →
      IsCubeEdge (triState 0 2 1 false true true s) (triState 0 2 1 false true true s') ∨
        IsCubeEdge (triState 0 2 1 false true true s') (triState 0 2 1 false true true s) := by
    decide
  have hW : IsEmpty (tableSmoothing ![5, 4, 3, 2, 1, 0] 0).Loop :=
    (inferInstance : IsEmpty (Fin 0))
  have hl : ∀ s : Fin 3 → Bool, s ≠ cubeSnoc ![true, false] true →
      IsEmpty (IsTriModel.gradedVertex triModelL (triState 0 2 1 false true true)
        s).smoothing.Loop :=
    fun s hs => isEmpty_loop_triModelL _ (key1 s hs)
  have hτ : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' → s ≠ cubeSnoc ![true, false] true →
      s' ≠ cubeSnoc ![true, false] true → ∀ n : ℤ,
      n • triModelL_isTriModel.gradedEdge (triState 0 2 1 false true true) hdL s s' = 0 →
        n = 0 :=
    fun s s' h hs hs' n hn => GCob3l.eq_zero_of_zsmul_eq_zero_of_val _ (fun n hn => by
      rw [eL s s' h] at hn
      exact triModelL_cob_torsionFree _ _ (key1 s hs) (key1 s' hs') (key2 s s' h) hn) hn
  refine exists_homotopy_zsmul_id_of_retractTwo' hL
    (W := ⟨tableSmoothing ![5, 4, 3, 2, 1, 0] 0, 2⟩)
    (CubeRetractTwo.ofCircle₁₀ (Iso.refl _) δL βL fL gL
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eL _ _ (by decide))).trans hF))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eL _ _ (by decide))).trans hG))
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eL _ _ (by decide))).trans h1))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eL _ _ (by decide))).trans h2))
      (GCob3l.hom_ext h3)
      (GCob3l.hom_ext ((congrArg₂ (fun x y => x ≫ _ + _ ≫ y - _) (eL _ _ (by decide))
        (eL _ _ (by decide))).trans h4)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ lo so shift φ
  · exact fun f => GCob3l.exists_eq_zsmul_id _ hW f
  · exact fun t f => GCob3l.exists_eq_zsmul_id _ (hl _ (keyT t)) f
  · exact fun t t' htt hh f => GCob3l.eq_zero_of_pair_ne (hl _ (keyT t)) (hl _ (keyT t'))
      (keyS t t' hh) (keyP t t' htt hh) f
  · exact fun f => GCob3l.eq_zero_of_pair_ne hW (hl _ (keyT _)) (by decide) (by decide) f
  · exact fun f => GCob3l.eq_zero_of_pair_ne (hl _ (keyT _)) hW (by decide) (by decide) f
  · exact fun t t' htt n hn =>
      hτ _ _ ((isCubeEdge_cubeSnoc false).2 htt) (keyT t) (keyT t') n hn
  · exact Or.inl fun n hn => hτ (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true)
      (by decide) (by decide) (by decide) n
      ((congrArg (n • ·) (Category.comp_id _).symm).trans hn)

set_option maxRecDepth 100000 in
/-- **The cube of models of the triangle before the move is rigid, for the heights
`h 2 < h 0 < h 1`.**  In the category of smoothings with degree shifts, every chain
endomorphism of the formal complex of the cube of models is homotopic to an integer multiple
of the identity: the second Reidemeister move on one face leaves five different smoothings
without loops, joined by saddles. -/
theorem exists_homotopy_zsmul_id_gradedTriModelL_TFF
    (hdL : ∀ s s', IsCubeEdge s s' →
      (triModelL_isTriModel.cob (triState 0 2 1 true false false s)
        (triState 0 2 1 true false false s')).degree = triHeight s - triHeight s')
    (hL : IsCommCube (triModelL_isTriModel.gradedEdge (triState 0 2 1 true false false) hdL))
    (lo : LinearOrder (Fin 3)) (so : LinearOrder (Fin 3 → Bool)) (shift : ℤ)
    (φ : cubeComplex _ hL lo so shift ⟶ cubeComplex _ hL lo so shift) :
    ∃ n : ℤ, Nonempty (Homotopy φ (n • 𝟙 _)) := by
  obtain ⟨hF, hG, h1, h2, h3, h4⟩ := (triSquareL_c1b _ _ _ _ triCobL_011_010 triCobL_011_111
    triCobL_010_110 triCobL_111_110).hom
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
  have eL : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' →
      GCob3l.Hom.val (triModelL_isTriModel.gradedEdge (triState 0 2 1 true false false) hdL s s') =
        Cob3l.homMk (triModelL_isTriModel.cob (triState 0 2 1 true false false s)
          (triState 0 2 1 true false false s')) :=
    fun s s' h => triModelL_isTriModel.val_gradedEdge _ hdL h
  have keyT : ∀ t : Fin 2 → Bool, cubeSnoc t true ≠ cubeSnoc ![false, true] false := by decide
  have keyP : ∀ t t' : Fin 2 → Bool, t ≠ t' → cubeHeight t = cubeHeight t' →
      (triModelL (triState 0 2 1 true false false (cubeSnoc t true))).pair ≠
        (triModelL (triState 0 2 1 true false false (cubeSnoc t' true))).pair := by decide
  have keyS : ∀ t t' : Fin 2 → Bool, cubeHeight t = cubeHeight t' →
      triHeight (cubeSnoc t true) = triHeight (cubeSnoc t' true) := by decide
  have key1 : ∀ s : Fin 3 → Bool, s ≠ cubeSnoc ![false, true] false →
      triState 0 2 1 true false false s ≠ ![false, true, false] := by decide
  have key2 : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' →
      IsCubeEdge (triState 0 2 1 true false false s) (triState 0 2 1 true false false s') ∨
        IsCubeEdge (triState 0 2 1 true false false s') (triState 0 2 1 true false false s) := by
    decide
  have hW : IsEmpty (tableSmoothing ![5, 4, 3, 2, 1, 0] 0).Loop :=
    (inferInstance : IsEmpty (Fin 0))
  have hl : ∀ s : Fin 3 → Bool, s ≠ cubeSnoc ![false, true] false →
      IsEmpty (IsTriModel.gradedVertex triModelL (triState 0 2 1 true false false)
        s).smoothing.Loop :=
    fun s hs => isEmpty_loop_triModelL _ (key1 s hs)
  have hτ : ∀ s s' : Fin 3 → Bool, IsCubeEdge s s' → s ≠ cubeSnoc ![false, true] false →
      s' ≠ cubeSnoc ![false, true] false → ∀ n : ℤ,
      n • triModelL_isTriModel.gradedEdge (triState 0 2 1 true false false) hdL s s' = 0 →
        n = 0 :=
    fun s s' h hs hs' n hn => GCob3l.eq_zero_of_zsmul_eq_zero_of_val _ (fun n hn => by
      rw [eL s s' h] at hn
      exact triModelL_cob_torsionFree _ _ (key1 s hs) (key1 s' hs') (key2 s s' h) hn) hn
  refine exists_homotopy_zsmul_id_of_retractTwo hL
    (W := ⟨tableSmoothing ![5, 4, 3, 2, 1, 0] 0, 1⟩)
    (CubeRetractTwo.ofCircle₀₁ (Iso.refl _) δL βL fL gL
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eL _ _ (by decide))).trans hF))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eL _ _ (by decide))).trans hG))
      (GCob3l.hom_ext ((congrArg (· ≫ _) (eL _ _ (by decide))).trans h1))
      (GCob3l.hom_ext ((congrArg (_ ≫ ·) (eL _ _ (by decide))).trans h2))
      (GCob3l.hom_ext h3)
      (GCob3l.hom_ext ((congrArg₂ (fun x y => x ≫ _ + _ ≫ y - _) (eL _ _ (by decide))
        (eL _ _ (by decide))).trans h4)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ lo so shift φ
  · exact fun f => GCob3l.exists_eq_zsmul_id _ hW f
  · exact fun t f => GCob3l.exists_eq_zsmul_id _ (hl _ (keyT t)) f
  · exact fun t t' htt hh f => GCob3l.eq_zero_of_pair_ne (hl _ (keyT t)) (hl _ (keyT t'))
      (keyS t t' hh) (keyP t t' htt hh) f
  · exact fun f => GCob3l.eq_zero_of_pair_ne hW (hl _ (keyT _)) (by decide) (by decide) f
  · exact fun f => GCob3l.eq_zero_of_pair_ne (hl _ (keyT _)) hW (by decide) (by decide) f
  · exact fun t t' htt n hn =>
      hτ _ _ ((isCubeEdge_cubeSnoc true).2 htt) (keyT t) (keyT t') n hn
  · exact Or.inr fun n hn => hτ (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true)
      (by decide) (by decide) (by decide) n
      ((congrArg (n • ·) (Category.id_comp _).symm).trans hn)

/-- **The cube of the triangle is rigid.**  For every order of the heights of the three strands
of the triangle before the third Reidemeister move, every chain endomorphism of the formal
complex of its cube, in the category of smoothings with degree shifts, is homotopic to an
integer multiple of the identity. -/
theorem exists_homotopy_zsmul_id_gradedCubeComplex_triangle (o₀ o₁ o₂ : Bool)
    (ho : ¬ (o₀ = true ∧ o₁ = false ∧ o₂ = true) ∧ ¬ (o₀ = false ∧ o₁ = true ∧ o₂ = false))
    (hT : IsCommCube
      (triT ![o₀, o₁, o₂]).cubeEdgeMap)
    (lo : LinearOrder (Fin 3)) (so : LinearOrder (Fin 3 → Bool)) (shift : ℤ)
    (φ : cubeComplex (triT ![o₀, o₁, o₂]).gradedEdge
        ((triT ![o₀, o₁, o₂]).isCommCube_gradedEdge hT) lo so shift ⟶
      cubeComplex (triT ![o₀, o₁, o₂]).gradedEdge
        ((triT ![o₀, o₁, o₂]).isCommCube_gradedEdge hT) lo so shift) :
    ∃ n : ℤ, Nonempty (Homotopy φ (n • 𝟙 _)) := by
  cases o₀ <;> cases o₁ <;> cases o₂
  · obtain ⟨hM, i⟩ := triModelL_isTriModel.exists_iso_gradedCubeComplex triArcs_isRegions
      ![false, false, false] (Equiv.refl (Fin 3))
      (triState 0 1 2 false false false) (fun s => funext fun c => by fin_cases c <;> rfl) hT
    obtain ⟨j⟩ := i lo so lo so shift
    exact CochainComplex.exists_homotopy_zsmul_id_of_homotopyEquiv (HomotopyEquiv.ofIso j)
      (exists_homotopy_zsmul_id_gradedTriModelL_FFF _ hM lo so shift) φ
  · obtain ⟨hM, i⟩ := triModelL_isTriModel.exists_iso_gradedCubeComplex triArcs_isRegions
      ![false, false, true] (Equiv.refl (Fin 3))
      (triState 0 1 2 false false true) (fun s => funext fun c => by fin_cases c <;> rfl) hT
    obtain ⟨j⟩ := i lo so lo so shift
    exact CochainComplex.exists_homotopy_zsmul_id_of_homotopyEquiv (HomotopyEquiv.ofIso j)
      (exists_homotopy_zsmul_id_gradedTriModelL_FFT _ hM lo so shift) φ
  · exact absurd ⟨rfl, rfl, rfl⟩ ho.2
  · obtain ⟨hM, i⟩ := triModelL_isTriModel.exists_iso_gradedCubeComplex triArcs_isRegions
      ![false, true, true] (⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩ : Fin 3 ≃ Fin 3)
      (triState 0 2 1 false true true) (fun s => funext fun c => by fin_cases c <;> rfl) hT
    obtain ⟨j⟩ := i lo so lo so shift
    exact CochainComplex.exists_homotopy_zsmul_id_of_homotopyEquiv (HomotopyEquiv.ofIso j)
      (exists_homotopy_zsmul_id_gradedTriModelL_FTT _ hM lo so shift) φ
  · obtain ⟨hM, i⟩ := triModelL_isTriModel.exists_iso_gradedCubeComplex triArcs_isRegions
      ![true, false, false] (⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩ : Fin 3 ≃ Fin 3)
      (triState 0 2 1 true false false) (fun s => funext fun c => by fin_cases c <;> rfl) hT
    obtain ⟨j⟩ := i lo so lo so shift
    exact CochainComplex.exists_homotopy_zsmul_id_of_homotopyEquiv (HomotopyEquiv.ofIso j)
      (exists_homotopy_zsmul_id_gradedTriModelL_TFF _ hM lo so shift) φ
  · exact absurd ⟨rfl, rfl, rfl⟩ ho.1
  · obtain ⟨hM, i⟩ := triModelL_isTriModel.exists_iso_gradedCubeComplex triArcs_isRegions
      ![true, true, false] (Equiv.refl (Fin 3))
      (triState 0 1 2 true true false) (fun s => funext fun c => by fin_cases c <;> rfl) hT
    obtain ⟨j⟩ := i lo so lo so shift
    exact CochainComplex.exists_homotopy_zsmul_id_of_homotopyEquiv (HomotopyEquiv.ofIso j)
      (exists_homotopy_zsmul_id_gradedTriModelL_TTF _ hM lo so shift) φ
  · obtain ⟨hM, i⟩ := triModelL_isTriModel.exists_iso_gradedCubeComplex triArcs_isRegions
      ![true, true, true] (Equiv.refl (Fin 3))
      (triState 0 1 2 true true true) (fun s => funext fun c => by fin_cases c <;> rfl) hT
    obtain ⟨j⟩ := i lo so lo so shift
    exact CochainComplex.exists_homotopy_zsmul_id_of_homotopyEquiv (HomotopyEquiv.ofIso j)
      (exists_homotopy_zsmul_id_gradedTriModelL_TTT _ hM lo so shift) φ

end BarNatan
