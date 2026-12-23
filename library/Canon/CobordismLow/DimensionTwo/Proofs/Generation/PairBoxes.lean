import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairConfiguration

/-!
# The boxes of the configuration of a cancelling pair

A box of a pair configuration is the image of the unit cell.  The configuration with the upper
left box, and that with the long box, are the cobase changes of the boundary of the unit cell in
the cell along that box.

## Main definitions

* `CobordismLow.Local.unitIndex`, `boxVertices`: the unit cell and the vertices of a box.
* `CobordismLow.Local.upperLeftBox`, `longBox`: the two boxes attached to the old data.

## Main results

* `CobordismLow.Local.exists_isPushout_pairCell`, `exists_isPushout_pairLong`.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat

namespace CobordismLow.Local

/-- One interval in each direction. -/
abbrev unitIndex : Fin 2 → SimplexCategory := fun _ ↦ ⦋1⦌

/-- The vertices of the box with given corners. -/
def boxVertices (a a' : Fin 4) (ha : a < a') (b b' : Fin 3) (hb : b < b') :
    ∀ i : Fin 2, Fin ((unitIndex i).len + 1) ↪o Fin ((pairIndex i).len + 1)
  | 0 => OrderEmbedding.ofStrictMono (β := Fin 4) (![a, a'] : Fin 2 → Fin 4) fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact ha | exact absurd hij (by decide)
  | 1 => OrderEmbedding.ofStrictMono (β := Fin 3) (![b, b'] : Fin 2 → Fin 3) fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact hb | exact absurd hij (by decide)

/-- The upper left box. -/
abbrev upperLeftVertices :
    ∀ i : Fin 2, Fin ((unitIndex i).len + 1) ↪o Fin ((pairIndex i).len + 1) :=
  boxVertices 0 2 (by decide) 1 2 (by decide)

/-- The long box. -/
abbrev longVertices : ∀ i : Fin 2, Fin ((unitIndex i).len + 1) ↪o Fin ((pairIndex i).len + 1) :=
  boxVertices 0 3 (by decide) 0 2 (by decide)

/-- The upper left box, as a map of diagrams. -/
noncomputable def upperLeftBox : corep (Index.mk 1 unitIndex) ⟶ corep (Index.mk 1 pairIndex) :=
  faceMap upperLeftVertices (Function.Embedding.refl (Fin 1))

/-- The long box, as a map of diagrams. -/
noncomputable def longBox : corep (Index.mk 1 unitIndex) ⟶ corep (Index.mk 1 pairIndex) :=
  faceMap longVertices (Function.Embedding.refl (Fin 1))

/-- The faces of the unit cell missing an end or the label are the proper ones. -/
theorem boundary_eq_hullBoundary : boundary 1 unitIndex = hullBoundary 1 unitIndex := by
  refine SetLike.ext fun G ↦ not_congr ⟨fun e ↦ ?_, fun h ↦ ?_⟩
  · rw [e]
    exact ⟨fun i ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
  · refine Prod.ext (funext fun i ↦ Finset.eq_univ_of_forall fun x ↦ ?_) h.2
    match (x : Fin 2) with
    | 0 => exact (h.1 i).1
    | 1 => exact (h.1 i).2

section

variable {v : ∀ i : Fin 2, Fin ((unitIndex i).len + 1) ↪o Fin ((pairIndex i).len + 1)}
  {a : Finset (Fin ((pairIndex 0).len + 1))} {b : Finset (Fin ((pairIndex 1).len + 1))}

/-- The faces of a box lie in every set of faces containing the box. -/
theorem embFace_mem {t : LowerSet (Face 1 pairIndex)}
    (h : embFace v (Function.Embedding.refl (Fin 1)) (topFace 1 unitIndex) ∈ t)
    (G : Face 1 unitIndex) : embFace v (Function.Embedding.refl (Fin 1)) G ∈ t :=
  t.lower (embFace_mono v _ (le_topFace G)) h

/-- A box attached to a set of faces which avoid it, as a cobase change of the boundary of the
unit cell. -/
theorem isPushout_box {s t : LowerSet (Face 1 pairIndex)} (hle : s ≤ t)
    (hs : s = t ⊓ avoiding (k := pairIndex) a b)
    (h : embFace v (Function.Embedding.refl (Fin 1)) (topFace 1 unitIndex) ∈ t)
    (ha : ({0, 1} : Finset (Fin 2)).map (v 0).toEmbedding = a)
    (hb : ({0, 1} : Finset (Fin 2)).map (v 1).toEmbedding = b)
    (hcover : ∀ G ∈ t, G ∉ avoiding (k := pairIndex) a b →
      ∀ i, G.1 i ⊆ (Finset.univ : Finset (Fin 2)).map (v i).toEmbedding) :
    ∃ w : (part (boundary 1 unitIndex)).toDiagram ⟶ (part s).toDiagram,
      w ≫ (part s).ι = (part (boundary 1 unitIndex)).ι ≫
          faceMap v (Function.Embedding.refl (Fin 1)) ∧
        IsPushout w (part (boundary 1 unitIndex)).ι (Sub.homOfLE (part_mono hle))
          (Sub.lift (faceMap v (Function.Embedding.refl (Fin 1))) (part t) fun {d _} z ↦
            (congrArg (· ∈ t) (face_faceHom_comp (d := d) v _ z)).mpr (embFace_mem h _)) := by
  have hpre : Sub.preimage (faceMap v (Function.Embedding.refl (Fin 1))) (part s) =
      part (boundary 1 unitIndex) := by
    rw [preimage_part]
    refine congrArg part (SetLike.ext fun G ↦ ?_)
    rw [boundary_eq_hullBoundary, hullBoundary_eq_avoiding, mem_pullFaces, hs]
    exact Iff.trans ⟨fun h ↦ h.2, fun h' ↦ ⟨embFace_mem h G, h'⟩⟩
      (embFace_mem_avoiding v (G := G) (a := a) (b := b) ha hb)
  have sq := Sub.isPushout_attach (faceMap v (Function.Embedding.refl (Fin 1))) (part_mono hle)
    (fun {d _} z ↦ (congrArg (· ∈ t) (face_faceHom_comp (d := d) v _ z)).mpr (embFace_mem h _))
    (fun {d _} z hz ↦ ?_)
    (fun {d _} y y' _ _ e ↦ faceHom_comp_injective (d := d) v _ e)
  · have key : ∀ (U : Sub (corep (Index.mk 1 unitIndex))) (_ : U = part (boundary 1 unitIndex))
        (w : U.toDiagram ⟶ (part s).toDiagram) {c : corep (Index.mk 1 unitIndex) ⟶ _},
        w ≫ (part s).ι = U.ι ≫ faceMap v (Function.Embedding.refl (Fin 1)) →
        IsPushout w U.ι (Sub.homOfLE (part_mono hle)) c →
        ∃ w' : (part (boundary 1 unitIndex)).toDiagram ⟶ (part s).toDiagram,
          w' ≫ (part s).ι = (part (boundary 1 unitIndex)).ι ≫
              faceMap v (Function.Embedding.refl (Fin 1)) ∧
            IsPushout w' (part (boundary 1 unitIndex)).ι (Sub.homOfLE (part_mono hle)) c := by
      rintro U rfl w c hw hc
      exact ⟨w, hw, hc⟩
    exact key _ hpre _ (Sub.lift_ι _ _ _) sq
  · by_cases h' : face (d := d) z ∈ avoiding (k := pairIndex) a b
    · exact Or.inl (show face (d := d) z ∈ s from hs ▸ ⟨hz, h'⟩)
    · exact Or.inr (exists_faceHom_comp (d := d) v _
        ⟨hcover _ hz h', fun β _ ↦ Finset.mem_map.2 ⟨β, Finset.mem_univ _, rfl⟩⟩)

end

/-- The data outside the upper left box with that box are their cobase change along the boundary
of the unit cell. -/
theorem exists_isPushout_pairCell :
    ∃ (w : (part (boundary 1 unitIndex)).toDiagram ⟶ (part pairOld).toDiagram)
      (c : corep (Index.mk 1 unitIndex) ⟶ (part pairCell).toDiagram),
      w ≫ (part pairOld).ι = (part (boundary 1 unitIndex)).ι ≫ upperLeftBox ∧
        c ≫ (part pairCell).ι = upperLeftBox ∧
          IsPushout w (part (boundary 1 unitIndex)).ι (Sub.homOfLE (part_mono pairOld_le)) c := by
  refine Exists.elim (isPushout_box (v := upperLeftVertices) (s := pairOld) (t := pairCell)
    (a := ({0, 2} : Finset (Fin 4))) (b := ({1, 2} : Finset (Fin 3))) pairOld_le rfl ?_ (by rfl)
    (by rfl) ?_) fun w hw ↦ ⟨w, _, hw.1, Sub.lift_ι _ _ _, hw.2⟩
  · refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> first
      | exact embFace_mem_avoiding_one _ _ (Finset.mem_insert_self _ _) fun y ↦
            (by decide : ∀ y : Fin 2, (![1, 2] : Fin 2 → Fin 3) y ≠ 0) y
      | exact embFace_mem_avoiding_zero _ _ (Finset.mem_singleton_self _) fun y ↦
            (by decide : ∀ y : Fin 2, (![0, 2] : Fin 2 → Fin 4) y ≠ 1) y
      | exact embFace_mem_avoiding_zero _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          fun y ↦
            (by decide : ∀ y : Fin 2, (![0, 2] : Fin 2 → Fin 4) y ≠ 3) y
  · intro G hG hna i x hx
    obtain ⟨hl, ha, hb⟩ := not_not.1 hna
    match i, x, hx with
    | 0, (0 : Fin 4), _ => exact Finset.mem_map.2 ⟨(0 : Fin 2), Finset.mem_univ _, rfl⟩
    | 0, (1 : Fin 4), hx => exact absurd ⟨hl, Finset.singleton_subset_iff.2 hx, hb⟩ hG.1.1.1.2
    | 0, (2 : Fin 4), _ => exact Finset.mem_map.2 ⟨(1 : Fin 2), Finset.mem_univ _, rfl⟩
    | 0, (3 : Fin 4), hx =>
      exact absurd ⟨hl, Finset.insert_subset (ha (Finset.mem_insert_self _ _))
        (Finset.singleton_subset_iff.2 hx), hb⟩ hG.1.2
    | 1, (0 : Fin 3), hx =>
      exact absurd ⟨hl, Finset.singleton_subset_iff.2 (ha (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))), Finset.insert_subset hx (Finset.singleton_subset_iff.2
          (hb (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))⟩ hG.1.1.1.1.2
    | 1, (1 : Fin 3), _ => exact Finset.mem_map.2 ⟨(0 : Fin 2), Finset.mem_univ _, rfl⟩
    | 1, (2 : Fin 3), _ => exact Finset.mem_map.2 ⟨(1 : Fin 2), Finset.mem_univ _, rfl⟩

/-- The data outside the upper left box with the long box are their cobase change along the
boundary of the unit cell. -/
theorem exists_isPushout_pairLong :
    ∃ (w : (part (boundary 1 unitIndex)).toDiagram ⟶ (part pairOld).toDiagram)
      (c : corep (Index.mk 1 unitIndex) ⟶ (part pairLong).toDiagram),
      w ≫ (part pairOld).ι = (part (boundary 1 unitIndex)).ι ≫ longBox ∧
        c ≫ (part pairLong).ι = longBox ∧
          IsPushout w (part (boundary 1 unitIndex)).ι
            (Sub.homOfLE (part_mono pairOld_le_long)) c := by
  have hs : pairOld = pairLong ⊓
      avoiding (k := pairIndex) ({0, 3} : Finset (Fin 4)) ({0, 2} : Finset (Fin 3)) := by
    simp only [pairOld, pairCell, pairLong, inf_comm, inf_left_comm]
  refine Exists.elim (isPushout_box (v := longVertices) (s := pairOld) (t := pairLong)
    (a := ({0, 3} : Finset (Fin 4))) (b := ({0, 2} : Finset (Fin 3))) pairOld_le_long hs ?_
    (by rfl) (by rfl) ?_) fun w hw ↦ ⟨w, _, hw.1, Sub.lift_ι _ _ _, hw.2⟩
  · refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> first
      | exact embFace_mem_avoiding_one _ _ (Finset.mem_insert_self _ _) fun y ↦
            (by decide : ∀ y : Fin 2, (![0, 2] : Fin 2 → Fin 3) y ≠ 1) y
      | exact embFace_mem_avoiding_zero _ _ (Finset.mem_singleton_self _) fun y ↦
            (by decide : ∀ y : Fin 2, (![0, 3] : Fin 2 → Fin 4) y ≠ 1) y
      | exact embFace_mem_avoiding_zero _ _ (Finset.mem_singleton_self _) fun y ↦
            (by decide : ∀ y : Fin 2, (![0, 3] : Fin 2 → Fin 4) y ≠ 2) y
  · intro G hG hna i x hx
    obtain ⟨hl, ha, hb⟩ := not_not.1 hna
    match i, x, hx with
    | 0, (0 : Fin 4), _ => exact Finset.mem_map.2 ⟨(0 : Fin 2), Finset.mem_univ _, rfl⟩
    | 0, (1 : Fin 4), hx => exact absurd ⟨hl, Finset.singleton_subset_iff.2 hx, hb⟩ hG.1.1.2
    | 0, (2 : Fin 4), hx => exact absurd ⟨hl, Finset.singleton_subset_iff.2 hx, hb⟩ hG.1.1.1.1.2
    | 0, (3 : Fin 4), _ => exact Finset.mem_map.2 ⟨(1 : Fin 2), Finset.mem_univ _, rfl⟩
    | 1, (0 : Fin 3), _ => exact Finset.mem_map.2 ⟨(0 : Fin 2), Finset.mem_univ _, rfl⟩
    | 1, (1 : Fin 3), hx =>
      exact absurd ⟨hl, ha, Finset.insert_subset hx (Finset.singleton_subset_iff.2
        (hb (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))⟩ hG.1.2
    | 1, (2 : Fin 3), _ => exact Finset.mem_map.2 ⟨(1 : Fin 2), Finset.mem_univ _, rfl⟩

end CobordismLow.Local
