import Canon.Lemmas.BarNatan.CubeRetract
import Canon.Lemmas.BarNatan.ModelLabels
import Canon.Lemmas.BarNatan.ReidemeisterThreeVerticesL
import Canon.Lemmas.BarNatan.ReidemeisterThreeVerticesR

/-!
# The cubes of models of the third Reidemeister move

The smoothings of the two triangles of the third Reidemeister move, their odd strands being
over, have the models `BarNatan.triModelL` and `BarNatan.triModelR`
(`BarNatan.triModelL_isTriModel`, `BarNatan.triModelR_isTriModel`), and the cobordisms between
neighbouring models are given by labels of their ports, for both directions of the twelve edges
of each cube (`BarNatan.triCobL_000_001` and the following).
-/

namespace BarNatan

/-- The smoothings `BarNatan.triModelL` are models of the smoothings of the triangle before the
move. -/
theorem triModelL_isTriModel : IsTriModel triArcs triModelL :=
  forall_cube_three.2 ⟨triVertexL_000, triVertexL_001, triVertexL_010, triVertexL_011,
    triVertexL_100, triVertexL_101, triVertexL_110, triVertexL_111⟩

/-- The smoothings `BarNatan.triModelR` are models of the smoothings of the triangle after the
move. -/
theorem triModelR_isTriModel : IsTriModel triArcs' triModelR :=
  forall_cube_three.2 ⟨triVertexR_000, triVertexR_001, triVertexR_010, triVertexR_011,
    triVertexR_100, triVertexR_101, triVertexR_110, triVertexR_111⟩

/-- The cobordism from the model `010` of the triangle before the move that changes the crossing `c`
joins its loop to an end of the strands at `c`. -/
theorem triCobL_rel_bot {u u' : Fin 3 → Bool} (hu : u = ![false, true, false]) {c : Fin 3}
    (hc : u c ≠ u' c) (m : (triModelL u).Loop) :
    (triModelL_isTriModel.cob u u').rel.r (Sum.inr (Sum.inl m))
      (Sum.inl (![3, 0, 1] c : Fin 6)) := by
  subst hu
  exact triModelL_isTriModel.cob_rel_bot (p := (![0, 1, 2] : Fin 3 → Fin 4) c)
    (p' := (![2, 0, 0] : Fin 3 → Fin 4) c) val_triArcs_pair rfl hc (by decide +revert)
    (by decide +revert +kernel) triTableL_010 m

/-- The cobordism to the model `010` of the triangle before the move that changes the crossing `c`
joins its loop to an end of the strands at `c`. -/
theorem triCobL_rel_top {u u' : Fin 3 → Bool} (hu : u' = ![false, true, false]) {c : Fin 3}
    (hc : u c ≠ u' c) (m : (triModelL u').Loop) :
    (triModelL_isTriModel.cob u u').rel.r (Sum.inr (Sum.inr m))
      (Sum.inl (![3, 0, 1] c : Fin 6)) := by
  subst hu
  exact triModelL_isTriModel.cob_rel_top (p := (![0, 1, 2] : Fin 3 → Fin 4) c)
    (p' := (![2, 0, 0] : Fin 3 → Fin 4) c) val_triArcs_pair rfl hc (by decide +revert)
    (by decide +revert +kernel) triTableL_010 m

/-- The cobordism from the model `010` of the triangle after the move that changes the crossing `c`
joins its loop to an end of the strands at `c`. -/
theorem triCobR_rel_bot {u u' : Fin 3 → Bool} (hu : u = ![false, true, false]) {c : Fin 3}
    (hc : u c ≠ u' c) (m : (triModelR u).Loop) :
    (triModelR_isTriModel.cob u u').rel.r (Sum.inr (Sum.inl m))
      (Sum.inl (![0, 2, 4] c : Fin 6)) := by
  subst hu
  exact triModelR_isTriModel.cob_rel_bot (p := (![2, 0, 0] : Fin 3 → Fin 4) c)
    (p' := (![0, 1, 2] : Fin 3 → Fin 4) c) val_triArcs'_pair rfl hc (by decide +revert)
    (by decide +revert +kernel) triTableR_010 m

/-- The cobordism to the model `010` of the triangle after the move that changes the crossing `c`
joins its loop to an end of the strands at `c`. -/
theorem triCobR_rel_top {u u' : Fin 3 → Bool} (hu : u' = ![false, true, false]) {c : Fin 3}
    (hc : u c ≠ u' c) (m : (triModelR u').Loop) :
    (triModelR_isTriModel.cob u u').rel.r (Sum.inr (Sum.inr m))
      (Sum.inl (![0, 2, 4] c : Fin 6)) := by
  subst hu
  exact triModelR_isTriModel.cob_rel_top (p := (![2, 0, 0] : Fin 3 → Fin 4) c)
    (p' := (![0, 1, 2] : Fin 3 → Fin 4) c) val_triArcs'_pair rfl hc (by decide +revert)
    (by decide +revert +kernel) triTableR_010 m

/-- The cobordism from the model `000` to the model `001` of the triangle before the move, by
labels. -/
theorem triCobL_000_001 :
    triModelL_isTriModel.cob ![false, false, false] ![false, false, true] =
      Cobordism.ofLabel (portLabel ![0, 0, 0, 1, 1, 0] 0 0) (by decide) (by decide) :=
  triModelL_isTriModel.cob_eq_ofLabel triArcs_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `000` to the model `010` of the triangle before the move, by
labels. -/
theorem triCobL_000_010 :
    triModelL_isTriModel.cob ![false, false, false] ![false, true, false] =
      Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 0 0) (by decide) (by decide) :=
  triModelL_isTriModel.cob_eq_ofLabel_of_rel triArcs_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide) (triCobL_rel_top rfl (c := 1) (by decide) (0 : Fin 1)) rfl

/-- The cobordism from the model `000` to the model `100` of the triangle before the move, by
labels. -/
theorem triCobL_000_100 :
    triModelL_isTriModel.cob ![false, false, false] ![true, false, false] =
      Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 0 0) (by decide) (by decide) :=
  triModelL_isTriModel.cob_eq_ofLabel triArcs_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `001` to the model `000` of the triangle before the move, by
labels. -/
theorem triCobL_001_000 :
    triModelL_isTriModel.cob ![false, false, true] ![false, false, false] =
      Cobordism.ofLabel (portLabel ![0, 0, 0, 1, 1, 0] 0 0) (by decide) (by decide) :=
  triModelL_isTriModel.cob_eq_ofLabel triArcs_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `001` to the model `011` of the triangle before the move, by
labels. -/
theorem triCobL_001_011 :
    triModelL_isTriModel.cob ![false, false, true] ![false, true, true] =
      Cobordism.ofLabel (portLabel ![0, 0, 0, 1, 1, 0] 0 0) (by decide) (by decide) :=
  triModelL_isTriModel.cob_eq_ofLabel triArcs_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `001` to the model `101` of the triangle before the move, by
labels. -/
theorem triCobL_001_101 :
    triModelL_isTriModel.cob ![false, false, true] ![true, false, true] =
      Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 1, 1] 0 0) (by decide) (by decide) :=
  triModelL_isTriModel.cob_eq_ofLabel triArcs_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `010` to the model `000` of the triangle before the move, by
labels. -/
theorem triCobL_010_000 :
    triModelL_isTriModel.cob ![false, true, false] ![false, false, false] =
      Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 0 0) (by decide) (by decide) :=
  triModelL_isTriModel.cob_eq_ofLabel_of_rel triArcs_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide) (triCobL_rel_bot rfl (c := 1) (by decide) (0 : Fin 1)) rfl

/-- The cobordism from the model `010` to the model `011` of the triangle before the move, by
labels. -/
theorem triCobL_010_011 :
    triModelL_isTriModel.cob ![false, true, false] ![false, true, true] =
      Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 1 0) (by decide) (by decide) :=
  triModelL_isTriModel.cob_eq_ofLabel_of_rel triArcs_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide) (triCobL_rel_bot rfl (c := 2) (by decide) (0 : Fin 1)) rfl

/-- The cobordism from the model `010` to the model `110` of the triangle before the move, by
labels. -/
theorem triCobL_010_110 :
    triModelL_isTriModel.cob ![false, true, false] ![true, true, false] =
      Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 2 0) (by decide) (by decide) :=
  triModelL_isTriModel.cob_eq_ofLabel_of_rel triArcs_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide) (triCobL_rel_bot rfl (c := 0) (by decide) (0 : Fin 1)) rfl

/-- The cobordism from the model `011` to the model `001` of the triangle before the move, by
labels. -/
theorem triCobL_011_001 :
    triModelL_isTriModel.cob ![false, true, true] ![false, false, true] =
      Cobordism.ofLabel (portLabel ![0, 0, 0, 1, 1, 0] 0 0) (by decide) (by decide) :=
  triModelL_isTriModel.cob_eq_ofLabel triArcs_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `011` to the model `010` of the triangle before the move, by
labels. -/
theorem triCobL_011_010 :
    triModelL_isTriModel.cob ![false, true, true] ![false, true, false] =
      Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 0 1) (by decide) (by decide) :=
  triModelL_isTriModel.cob_eq_ofLabel_of_rel triArcs_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide) (triCobL_rel_top rfl (c := 2) (by decide) (0 : Fin 1)) rfl

/-- The cobordism from the model `011` to the model `111` of the triangle before the move, by
labels. -/
theorem triCobL_011_111 :
    triModelL_isTriModel.cob ![false, true, true] ![true, true, true] =
      Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 0 0) (by decide) (by decide) :=
  triModelL_isTriModel.cob_eq_ofLabel triArcs_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `100` to the model `000` of the triangle before the move, by
labels. -/
theorem triCobL_100_000 :
    triModelL_isTriModel.cob ![true, false, false] ![false, false, false] =
      Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 0 0) (by decide) (by decide) :=
  triModelL_isTriModel.cob_eq_ofLabel triArcs_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `100` to the model `101` of the triangle before the move, by
labels. -/
theorem triCobL_100_101 :
    triModelL_isTriModel.cob ![true, false, false] ![true, false, true] =
      Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 0 0) (by decide) (by decide) :=
  triModelL_isTriModel.cob_eq_ofLabel triArcs_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `100` to the model `110` of the triangle before the move, by
labels. -/
theorem triCobL_100_110 :
    triModelL_isTriModel.cob ![true, false, false] ![true, true, false] =
      Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 0 0) (by decide) (by decide) :=
  triModelL_isTriModel.cob_eq_ofLabel triArcs_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `101` to the model `001` of the triangle before the move, by
labels. -/
theorem triCobL_101_001 :
    triModelL_isTriModel.cob ![true, false, true] ![false, false, true] =
      Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 1, 1] 0 0) (by decide) (by decide) :=
  triModelL_isTriModel.cob_eq_ofLabel triArcs_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `101` to the model `100` of the triangle before the move, by
labels. -/
theorem triCobL_101_100 :
    triModelL_isTriModel.cob ![true, false, true] ![true, false, false] =
      Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 0 0) (by decide) (by decide) :=
  triModelL_isTriModel.cob_eq_ofLabel triArcs_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `101` to the model `111` of the triangle before the move, by
labels. -/
theorem triCobL_101_111 :
    triModelL_isTriModel.cob ![true, false, true] ![true, true, true] =
      Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 0, 0] 0 0) (by decide) (by decide) :=
  triModelL_isTriModel.cob_eq_ofLabel triArcs_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `110` to the model `010` of the triangle before the move, by
labels. -/
theorem triCobL_110_010 :
    triModelL_isTriModel.cob ![true, true, false] ![false, true, false] =
      Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 0 2) (by decide) (by decide) :=
  triModelL_isTriModel.cob_eq_ofLabel_of_rel triArcs_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide) (triCobL_rel_top rfl (c := 0) (by decide) (0 : Fin 1)) rfl

/-- The cobordism from the model `110` to the model `100` of the triangle before the move, by
labels. -/
theorem triCobL_110_100 :
    triModelL_isTriModel.cob ![true, true, false] ![true, false, false] =
      Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 0 0) (by decide) (by decide) :=
  triModelL_isTriModel.cob_eq_ofLabel triArcs_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `110` to the model `111` of the triangle before the move, by
labels. -/
theorem triCobL_110_111 :
    triModelL_isTriModel.cob ![true, true, false] ![true, true, true] =
      Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 0 0) (by decide) (by decide) :=
  triModelL_isTriModel.cob_eq_ofLabel triArcs_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `111` to the model `011` of the triangle before the move, by
labels. -/
theorem triCobL_111_011 :
    triModelL_isTriModel.cob ![true, true, true] ![false, true, true] =
      Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 0 0) (by decide) (by decide) :=
  triModelL_isTriModel.cob_eq_ofLabel triArcs_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `111` to the model `101` of the triangle before the move, by
labels. -/
theorem triCobL_111_101 :
    triModelL_isTriModel.cob ![true, true, true] ![true, false, true] =
      Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 0, 0] 0 0) (by decide) (by decide) :=
  triModelL_isTriModel.cob_eq_ofLabel triArcs_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `111` to the model `110` of the triangle before the move, by
labels. -/
theorem triCobL_111_110 :
    triModelL_isTriModel.cob ![true, true, true] ![true, true, false] =
      Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 0 0) (by decide) (by decide) :=
  triModelL_isTriModel.cob_eq_ofLabel triArcs_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `000` to the model `001` of the triangle after the move, by
labels. -/
theorem triCobR_000_001 :
    triModelR_isTriModel.cob ![false, false, false] ![false, false, true] =
      Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 1, 1] 0 0) (by decide) (by decide) :=
  triModelR_isTriModel.cob_eq_ofLabel triArcs'_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `000` to the model `010` of the triangle after the move, by
labels. -/
theorem triCobR_000_010 :
    triModelR_isTriModel.cob ![false, false, false] ![false, true, false] =
      Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 0 1) (by decide) (by decide) :=
  triModelR_isTriModel.cob_eq_ofLabel_of_rel triArcs'_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide) (triCobR_rel_top rfl (c := 1) (by decide) (0 : Fin 1)) rfl

/-- The cobordism from the model `000` to the model `100` of the triangle after the move, by
labels. -/
theorem triCobR_000_100 :
    triModelR_isTriModel.cob ![false, false, false] ![true, false, false] =
      Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 0 0) (by decide) (by decide) :=
  triModelR_isTriModel.cob_eq_ofLabel triArcs'_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `001` to the model `000` of the triangle after the move, by
labels. -/
theorem triCobR_001_000 :
    triModelR_isTriModel.cob ![false, false, true] ![false, false, false] =
      Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 1, 1] 0 0) (by decide) (by decide) :=
  triModelR_isTriModel.cob_eq_ofLabel triArcs'_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `001` to the model `011` of the triangle after the move, by
labels. -/
theorem triCobR_001_011 :
    triModelR_isTriModel.cob ![false, false, true] ![false, true, true] =
      Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 1, 1] 0 0) (by decide) (by decide) :=
  triModelR_isTriModel.cob_eq_ofLabel triArcs'_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `001` to the model `101` of the triangle after the move, by
labels. -/
theorem triCobR_001_101 :
    triModelR_isTriModel.cob ![false, false, true] ![true, false, true] =
      Cobordism.ofLabel (portLabel ![0, 0, 0, 1, 1, 0] 0 0) (by decide) (by decide) :=
  triModelR_isTriModel.cob_eq_ofLabel triArcs'_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `010` to the model `000` of the triangle after the move, by
labels. -/
theorem triCobR_010_000 :
    triModelR_isTriModel.cob ![false, true, false] ![false, false, false] =
      Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 1 0) (by decide) (by decide) :=
  triModelR_isTriModel.cob_eq_ofLabel_of_rel triArcs'_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide) (triCobR_rel_bot rfl (c := 1) (by decide) (0 : Fin 1)) rfl

/-- The cobordism from the model `010` to the model `011` of the triangle after the move, by
labels. -/
theorem triCobR_010_011 :
    triModelR_isTriModel.cob ![false, true, false] ![false, true, true] =
      Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 2 0) (by decide) (by decide) :=
  triModelR_isTriModel.cob_eq_ofLabel_of_rel triArcs'_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide) (triCobR_rel_bot rfl (c := 2) (by decide) (0 : Fin 1)) rfl

/-- The cobordism from the model `010` to the model `110` of the triangle after the move, by
labels. -/
theorem triCobR_010_110 :
    triModelR_isTriModel.cob ![false, true, false] ![true, true, false] =
      Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 0 0) (by decide) (by decide) :=
  triModelR_isTriModel.cob_eq_ofLabel_of_rel triArcs'_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide) (triCobR_rel_bot rfl (c := 0) (by decide) (0 : Fin 1)) rfl

/-- The cobordism from the model `011` to the model `001` of the triangle after the move, by
labels. -/
theorem triCobR_011_001 :
    triModelR_isTriModel.cob ![false, true, true] ![false, false, true] =
      Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 1, 1] 0 0) (by decide) (by decide) :=
  triModelR_isTriModel.cob_eq_ofLabel triArcs'_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `011` to the model `010` of the triangle after the move, by
labels. -/
theorem triCobR_011_010 :
    triModelR_isTriModel.cob ![false, true, true] ![false, true, false] =
      Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 0 2) (by decide) (by decide) :=
  triModelR_isTriModel.cob_eq_ofLabel_of_rel triArcs'_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide) (triCobR_rel_top rfl (c := 2) (by decide) (0 : Fin 1)) rfl

/-- The cobordism from the model `011` to the model `111` of the triangle after the move, by
labels. -/
theorem triCobR_011_111 :
    triModelR_isTriModel.cob ![false, true, true] ![true, true, true] =
      Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 0, 0] 0 0) (by decide) (by decide) :=
  triModelR_isTriModel.cob_eq_ofLabel triArcs'_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `100` to the model `000` of the triangle after the move, by
labels. -/
theorem triCobR_100_000 :
    triModelR_isTriModel.cob ![true, false, false] ![false, false, false] =
      Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 0 0) (by decide) (by decide) :=
  triModelR_isTriModel.cob_eq_ofLabel triArcs'_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `100` to the model `101` of the triangle after the move, by
labels. -/
theorem triCobR_100_101 :
    triModelR_isTriModel.cob ![true, false, false] ![true, false, true] =
      Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 0 0) (by decide) (by decide) :=
  triModelR_isTriModel.cob_eq_ofLabel triArcs'_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `100` to the model `110` of the triangle after the move, by
labels. -/
theorem triCobR_100_110 :
    triModelR_isTriModel.cob ![true, false, false] ![true, true, false] =
      Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 0 0) (by decide) (by decide) :=
  triModelR_isTriModel.cob_eq_ofLabel triArcs'_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `101` to the model `001` of the triangle after the move, by
labels. -/
theorem triCobR_101_001 :
    triModelR_isTriModel.cob ![true, false, true] ![false, false, true] =
      Cobordism.ofLabel (portLabel ![0, 0, 0, 1, 1, 0] 0 0) (by decide) (by decide) :=
  triModelR_isTriModel.cob_eq_ofLabel triArcs'_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `101` to the model `100` of the triangle after the move, by
labels. -/
theorem triCobR_101_100 :
    triModelR_isTriModel.cob ![true, false, true] ![true, false, false] =
      Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 0 0) (by decide) (by decide) :=
  triModelR_isTriModel.cob_eq_ofLabel triArcs'_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `101` to the model `111` of the triangle after the move, by
labels. -/
theorem triCobR_101_111 :
    triModelR_isTriModel.cob ![true, false, true] ![true, true, true] =
      Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 0 0) (by decide) (by decide) :=
  triModelR_isTriModel.cob_eq_ofLabel triArcs'_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `110` to the model `010` of the triangle after the move, by
labels. -/
theorem triCobR_110_010 :
    triModelR_isTriModel.cob ![true, true, false] ![false, true, false] =
      Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 0 0) (by decide) (by decide) :=
  triModelR_isTriModel.cob_eq_ofLabel_of_rel triArcs'_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide) (triCobR_rel_top rfl (c := 0) (by decide) (0 : Fin 1)) rfl

/-- The cobordism from the model `110` to the model `100` of the triangle after the move, by
labels. -/
theorem triCobR_110_100 :
    triModelR_isTriModel.cob ![true, true, false] ![true, false, false] =
      Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 0 0) (by decide) (by decide) :=
  triModelR_isTriModel.cob_eq_ofLabel triArcs'_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `110` to the model `111` of the triangle after the move, by
labels. -/
theorem triCobR_110_111 :
    triModelR_isTriModel.cob ![true, true, false] ![true, true, true] =
      Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 0, 0] 0 0) (by decide) (by decide) :=
  triModelR_isTriModel.cob_eq_ofLabel triArcs'_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `111` to the model `011` of the triangle after the move, by
labels. -/
theorem triCobR_111_011 :
    triModelR_isTriModel.cob ![true, true, true] ![false, true, true] =
      Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 0, 0] 0 0) (by decide) (by decide) :=
  triModelR_isTriModel.cob_eq_ofLabel triArcs'_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `111` to the model `101` of the triangle after the move, by
labels. -/
theorem triCobR_111_101 :
    triModelR_isTriModel.cob ![true, true, true] ![true, false, true] =
      Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 0 0) (by decide) (by decide) :=
  triModelR_isTriModel.cob_eq_ofLabel triArcs'_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

/-- The cobordism from the model `111` to the model `110` of the triangle after the move, by
labels. -/
theorem triCobR_111_110 :
    triModelR_isTriModel.cob ![true, true, true] ![true, true, false] =
      Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 0, 0] 0 0) (by decide) (by decide) :=
  triModelR_isTriModel.cob_eq_ofLabel triArcs'_isDrawable (by decide) _ _ _ _ _ rfl
    (by decide)

end BarNatan
