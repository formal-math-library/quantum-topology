/-
Defect surfaces and cobordisms whose labels lie in a given set.
-/
import Canon.DefectTQFT.RTDefect.Theory
import Canon.Lemmas.DefectTQFT.Bord.Absorb
import Canon.DefectTQFT.Bord.Category
import Canon.Lemmas.DefectTQFT.Bord.Invariants
import Canon.Lemmas.DefectTQFT.Bord.SupportPoints
import Canon.Lemmas.DefectTQFT.Bord.TensorEnds
import Canon.Lemmas.FieldTheoryResults.RTDefect.RealisedSpace

/-!
# Surfaces and cobordisms with labels in a set

A defect cobordism uses only labels of a set when both pieces of a gluing, or of a disjoint
union, do, and conversely.  So outside such a set a defect theory can be extended by zero.

## Main definitions and results

* `FieldTheoryResults.RTDefect.UsesOnly`: all labels of a complex lie in the set.
* `FieldTheoryResults.RTDefect.usesOnly_ends`, `FieldTheoryResults.RTDefect.usesOnly_of_isEquivalent`,
  `FieldTheoryResults.RTDefect.usesOnly_isGluing_iff`, `FieldTheoryResults.RTDefect.usesOnly_isUnion_iff`,
  `FieldTheoryResults.RTDefect.usesOnly_isRenaming`, `FieldTheoryResults.RTDefect.usesOnly_isSum_iff`,
  `FieldTheoryResults.RTDefect.usesOnly_isEmptySurface`.
-/

open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect

noncomputable section

universe u

namespace FieldTheoryResults.RTDefect

section Complex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- All strata of the complex have labels in `Q`. -/
def UsesOnly (Q : (Σ i, L i) → Prop) (K : StratifiedComplex L c) : Prop :=
  ∀ s x, K.label s = some x → Q x

variable {Q : (Σ i, L i) → Prop} {K K' : StratifiedComplex L c}

/-- Isomorphic complexes use the same labels. -/
theorem usesOnly_iso_iff (e : Iso K K') : UsesOnly Q K ↔ UsesOnly Q K' :=
  ⟨fun h _ x hs => (e.symm.exists_label_eq hs).elim fun t ht => h t x ht,
    fun h _ x hs => (e.exists_label_eq hs).elim fun t ht => h t x ht⟩

/-- A renamed complex uses the same labels. -/
theorem usesOnly_map_iff {f : ℕ → ℕ} (hf : Set.InjOn f K.vertices) :
    UsesOnly Q (K.map f) ↔ UsesOnly Q K :=
  ⟨fun h s x hs => h (s.image f) x (by
      rwa [label_map_image hf (subset_vertexFinset (mem_faces.2 (by rw [hs]; rfl)))]),
    fun h _ x hs => (exists_label_of_map hf hs).elim fun t ht => h t x ht⟩

/-- A union of complexes with disjoint vertices uses the labels of both. -/
theorem usesOnly_union_iff (hd : Disjoint K.vertices K'.vertices) :
    UsesOnly Q (K.union K') ↔ UsesOnly Q K ∧ UsesOnly Q K' := by
  refine ⟨fun h => ⟨fun s x hs => h s x ?_, fun s x hs => h s x ?_⟩, fun h s x hs =>
    (exists_label_of_union hs).elim (h.1 s x) (h.2 s x)⟩
  · show (K.label s).or (K'.label s) = some x
    rw [hs, Option.some_or]
  · show (K.label s).or (K'.label s) = some x
    have hs' : s ∈ K'.faces := mem_faces.2 (by rw [hs]; rfl)
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces hs'
    cases hK : K.label s with
    | none => rw [Option.none_or, hs]
    | some y => exact (Set.disjoint_left.1 hd
        (mem_vertices_of_mem (mem_faces.2 (by rw [hK]; rfl)) hv) (mem_vertices_of_mem hs' hv)).elim

end Complex

variable {D : DefectData.{u} 3} {Q : (Σ i, D.Label i) → Prop}

section Prebordism

variable {M N K : DefectObj D} {W : Prebordism M N} {V : Prebordism N K}

/-- The ends of data with ends use only their labels. -/
theorem usesOnly_ends (hW : W.HasEnds) (h : UsesOnly Q W.complex) :
    UsesOnly Q M.complex ∧ UsesOnly Q N.complex :=
  ⟨fun s x hs => h (s.image W.inMap) x
      ((hW.label_in s (mem_faces.2 (by rw [hs]; rfl))).trans hs),
    fun s x hs => h (s.image W.outMap) x
      ((hW.label_out s (mem_faces.2 (by rw [hs]; rfl))).trans hs)⟩

/-- A composite uses only labels of `Q` exactly when both parts do. -/
theorem usesOnly_comp_iff (hW : W.HasEnds) (hV : V.HasEnds) :
    UsesOnly Q (W.comp V).complex ↔ UsesOnly Q W.complex ∧ UsesOnly Q V.complex := by
  refine ⟨fun h => ⟨fun s x hs => ?_, fun s x hs => ?_⟩, fun h s x hs => ?_⟩
  · exact h _ x ((Prebordism.label_comp_left hW hV (mem_faces.2 (by rw [hs]; rfl))).trans hs)
  · exact h _ x ((Prebordism.label_comp_right hW hV (mem_faces.2 (by rw [hs]; rfl))).trans hs)
  · rcases Prebordism.exists_label_of_comp hW hV hs with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
    exacts [h.1 t x ht, (usesOnly_ends hW h.1).2 t x ht, h.2 t x ht]

/-- The cylinder uses the labels of its surface. -/
theorem usesOnly_prism_iff : UsesOnly Q (Prebordism.prism M.complex) ↔ UsesOnly Q M.complex :=
  ⟨fun h => (usesOnly_ends (Prebordism.hasEnds_cylinder M) h).1,
    fun h _ x hs => h _ x (DefectTQFT.label_prism hs).2⟩

/-- Collars do not change the labels in use. -/
theorem usesOnly_collared_iff (hW : W.HasEnds) :
    UsesOnly Q W.collared.complex ↔ UsesOnly Q W.complex := by
  have hM := Prebordism.hasEnds_cylinder M
  have hN := Prebordism.hasEnds_cylinder N
  refine ((usesOnly_comp_iff (hM.comp hW) hN).trans
    (and_congr (usesOnly_comp_iff hM hW) Iff.rfl)).trans ⟨fun h => h.1.2, fun h => ?_⟩
  exact ⟨⟨usesOnly_prism_iff.2 (usesOnly_ends hW h).1, h⟩,
    usesOnly_prism_iff.2 (usesOnly_ends hW h).2⟩

/-- The image of a cylinder under any map of its vertices uses only the labels of its surface. -/
theorem usesOnly_prism_map (hM : UsesOnly Q M.complex) {g : ℕ → ℕ} {s : Finset ℕ}
    {x : Σ i, D.Label i} (hs : ((Prebordism.prism M.complex).map g).label s = some x) : Q x := by
  change (if _ then _ else none) = some x at hs
  split_ifs at hs
  exact hM _ x (DefectTQFT.label_prism hs).2

end Prebordism

section Cobordism

variable {S S' S'' T T' U U' : DefectSurface D}

/-- Equivalent cobordisms use the same labels. -/
theorem usesOnly_of_isEquivalent {M M' : DefectCobordism S S'} (h : M.IsEquivalent M') :
    UsesOnly Q M.shape.complex ↔ UsesOnly Q M'.shape.complex := by
  obtain ⟨e, -, -⟩ := DefectBordism.equivalent_iff_isoRelEnds.1 h.1
  exact usesOnly_iso_iff e

/-- A gluing uses only labels of `Q` exactly when both cobordisms do. -/
theorem usesOnly_isGluing_iff {M : DefectCobordism S S'} {M' : DefectCobordism S' S''}
    {X : DefectCobordism S S''} (h : DefectCobordism.IsGluing M M' X) :
    UsesOnly Q X.shape.complex ↔ UsesOnly Q M.shape.complex ∧ UsesOnly Q M'.shape.complex := by
  obtain ⟨e, -, -⟩ := h.2
  have hM := M.shape.hasEnds
  have hM' := M'.shape.hasEnds
  exact ((usesOnly_collared_iff X.shape.hasEnds).symm.trans (usesOnly_iso_iff e)).trans
    ((usesOnly_collared_iff (hM.comp hM')).trans (usesOnly_comp_iff hM hM'))

/-- A disjoint union of surfaces uses only labels of `Q` exactly when both do. -/
theorem usesOnly_isSum_iff (h : DefectSurface.IsSum S T U) :
    UsesOnly Q U.shape.complex ↔ UsesOnly Q S.shape.complex ∧ UsesOnly Q T.shape.complex := by
  obtain ⟨R, v, hR, rfl, -⟩ := h
  exact (usesOnly_union_iff (disjoint_map_two _ _)).trans (and_congr
    (usesOnly_map_iff (injOn_two_mul _)) (usesOnly_map_iff (injOn_two_mul_add_one _)))

/-- A disjoint union of cobordisms between disjoint unions uses only labels of `Q` exactly when
both do. -/
theorem usesOnly_isUnion_iff (hU : DefectSurface.IsSum S T U)
    (hU' : DefectSurface.IsSum S' T' U') {M : DefectCobordism S S'} {M' : DefectCobordism T T'}
    {X : DefectCobordism U U'} (h : DefectCobordism.IsUnion M M' X) :
    UsesOnly Q X.shape.complex ↔ UsesOnly Q M.shape.complex ∧ UsesOnly Q M'.shape.complex := by
  obtain ⟨e, -, -⟩ := h.2
  set V := Prebordism.mk (M := U.shape) (N := U'.shape)
    (M.shape.toPrebordism.tensor M'.shape.toPrebordism).complex
    (M.shape.toPrebordism.tensor M'.shape.toPrebordism).inMap
    (M.shape.toPrebordism.tensor M'.shape.toPrebordism).outMap
  have hV : UsesOnly Q V.complex ↔
      UsesOnly Q M.shape.complex ∧ UsesOnly Q M'.shape.complex :=
    (usesOnly_union_iff (disjoint_map_two _ _)).trans (and_congr
      (usesOnly_map_iff (injOn_two_mul _)) (usesOnly_map_iff (injOn_two_mul_add_one _)))
  refine ((usesOnly_collared_iff X.shape.hasEnds).symm.trans (usesOnly_iso_iff e)).trans ?_
  refine ⟨fun hc => hV.1 fun s x hs => ?_, fun hc s x hs => ?_⟩
  · obtain ⟨R, v, hR, rfl, -⟩ := hU
    obtain ⟨R', v', hR', rfl, -⟩ := hU'
    exact (usesOnly_collared_iff (Prebordism.HasEnds.tensor M.shape.hasEnds M'.shape.hasEnds)).1
      hc s x hs
  · obtain ⟨R, v, hR, rfl, -⟩ := hU
    obtain ⟨R', v', hR', rfl, -⟩ := hU'
    exact (usesOnly_collared_iff (Prebordism.HasEnds.tensor M.shape.hasEnds M'.shape.hasEnds)).2
      (hV.2 hc) s x hs

/-- A renaming cylinder uses only labels of `Q` when its incoming surface does, provided that
the renamed vertices give an end. -/
theorem usesOnly_isRenaming {f : ℕ → ℕ} {X : DefectCobordism S T} (h : X.IsRenaming f)
    (hS : UsesOnly Q S.shape.complex) (hT : UsesOnly Q T.shape.complex) :
    UsesOnly Q X.shape.complex := by
  obtain ⟨e, -, -⟩ := h.2
  have hc : UsesOnly Q (Prebordism.renumber S.shape T.shape f).collared.complex := fun s x hs => by
    rcases exists_label_of_union hs with h₁ | h₁
    · rcases exists_label_of_union h₁ with h₂ | h₂
      · obtain ⟨r, hr, rfl⟩ := exists_of_mem_faces_map (mem_faces.2 (by rw [h₂]; rfl))
        rw [label_map_image (Prebordism.injOn_three _) (subset_vertexFinset hr)] at h₂
        rcases exists_label_of_union h₂ with h₃ | h₃
        · rcases exists_label_of_union h₃ with h₄ | h₄
          · obtain ⟨t, ht⟩ := exists_label_of_map (Prebordism.injOn_three _) h₄
            exact hS _ x (DefectTQFT.label_prism ht).2
          · exact usesOnly_prism_map hS h₄
        · obtain ⟨t, ht⟩ := exists_label_of_map (Prebordism.injOn_three_add_two _) h₃
          exact hS _ x (DefectTQFT.label_prism ht).2
      · exact usesOnly_prism_map hT h₂
    · obtain ⟨t, ht⟩ := exists_label_of_map (Prebordism.injOn_three_add_two _) h₁
      exact hT _ x (DefectTQFT.label_prism ht).2
  exact (usesOnly_collared_iff X.shape.hasEnds).1 ((usesOnly_iso_iff e).2 hc)

/-- An empty surface uses only labels of `Q`. -/
theorem usesOnly_isEmptySurface (h : DefectSurface.IsEmptySurface U) :
    UsesOnly Q U.shape.complex := fun s x hs => by
  obtain ⟨w, -⟩ := exists_support_eq (mem_faces.2 (by rw [hs]; rfl) : s ∈ U.shape.complex.faces)
  have p := surfaceSpace U w
  rw [show U.toExtendedSurface = BordismB.ExtendedSurface.empty from h] at p
  exact isEmptyElim p

end Cobordism

end FieldTheoryResults.RTDefect

end
