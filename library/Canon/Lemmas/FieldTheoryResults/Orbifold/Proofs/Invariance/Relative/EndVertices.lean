/-
The vertices of both ends of a triangulated bordism.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.BordismUniqueness
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.RelativeChain

/-!
# The boundary of a topologically triangulated bordism

A triangulation of a bordism, of any class, that restricts at each end to a full subcomplex, with
no edge from one end to the other, carries the disjoint union of the ends as one full subcomplex.

## Main results

* `FieldTheoryResults.Orbifold.exists_endsVertex`: the vertices of both ends together.
-/

open Set Function Manifold AbstractSimplicialComplex TriangulationB DefectTQFT
open scoped Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {m : ℕ} {M N : BordismB.ClosedOrientedManifold m} {W : BordismB M N}
  {T₀ : TriangulationB M.carrier} {T₁ : TriangulationB N.carrier} {T : TriangulationB W.carrier}

open Classical in
/-- **Both ends as one full subcomplex**, with the values of its points. -/
theorem exists_endsVertex {ι₀ : Fin T₀.numVertices → Fin T.numVertices}
    {ι₁ : Fin T₁.numVertices → Fin T.numVertices} (hι₀ : Injective ι₀) (hι₁ : Injective ι₁)
    (mem_iff₀ : ∀ s, s.image ι₀ ∈ T.faces ↔ s ∈ T₀.faces)
    (mem_iff₁ : ∀ s, s.image ι₁ ∈ T.faces ↔ s ∈ T₁.faces)
    (hne : ∀ a b, ι₀ a ≠ ι₁ b) (hnot : ∀ a b, {ι₀ a, ι₁ b} ∉ T.faces)
    (apply₀ : ∀ (y : T₀.complex.stdRealization) (y' : T.complex.stdRealization),
      (∀ v, (y' : Fin T.numVertices → ℝ) (ι₀ v) = (y : Fin T₀.numVertices → ℝ) v) →
        T.toHomeomorph y' = W.inEnd (T₀.toHomeomorph y))
    (apply₁ : ∀ (y : T₁.complex.stdRealization) (y' : T.complex.stdRealization),
      (∀ v, (y' : Fin T.numVertices → ℝ) (ι₁ v) = (y : Fin T₁.numVertices → ℝ) v) →
        T.toHomeomorph y' = W.outEnd (T₁.toHomeomorph y)) :
    ∃ ι : Fin (T₀.sum T₁).numVertices → Fin T.numVertices, Injective ι ∧
      (∀ a, ι (Fin.castAdd T₁.numVertices a) = ι₀ a) ∧
      (∀ b, ι (Fin.natAdd T₀.numVertices b) = ι₁ b) ∧
      (∀ s, s.image ι ∈ T.faces ↔ s ∈ (T₀.sum T₁).faces) ∧
      ∀ (y : (T₀.sum T₁).complex.stdRealization) (z : T.complex.stdRealization),
        (∀ v, (z : Fin T.numVertices → ℝ) (ι v) = y.1 v) →
          T.toHomeomorph z =
            elimCollar W.inCollar W.outCollar (halfLineMk 0, (T₀.sum T₁).toHomeomorph y) := by
  let ι : Fin (T₀.numVertices + T₁.numVertices) → Fin T.numVertices :=
    Fin.addCases (motive := fun _ => Fin T.numVertices) ι₀ ι₁
  have hl : ∀ a, ι (Fin.castAdd T₁.numVertices a) = ι₀ a := fun a => Fin.addCases_left a
  have hr : ∀ b, ι (Fin.natAdd T₀.numVertices b) = ι₁ b := fun b => Fin.addCases_right b
  have hl' : ∀ t : Finset (Fin T₀.numVertices),
      (t.image (Fin.castAdd T₁.numVertices)).image ι = t.image ι₀ := fun t => by
    rw [Finset.image_image]
    exact Finset.image_congr fun a _ => hl a
  have hr' : ∀ t : Finset (Fin T₁.numVertices),
      (t.image (Fin.natAdd T₀.numVertices)).image ι = t.image ι₁ := fun t => by
    rw [Finset.image_image]
    exact Finset.image_congr fun b _ => hr b
  refine ⟨ι, ?_, hl, hr, fun s => ⟨fun hs => ?_, fun hs => ?_⟩, fun y z h => ?_⟩
  · intro a b h
    induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b => rw [hι₀ ((hl a).symm.trans (h.trans (hl b)))]
      | right b => exact absurd ((hl a).symm.trans (h.trans (hr b))) (hne a b)
    | right a =>
      induction b using Fin.addCases with
      | left b => exact absurd ((hl b).symm.trans (h.symm.trans (hr a))) (hne b a)
      | right b => rw [hι₁ ((hr a).symm.trans (h.trans (hr b)))]
  · -- a face of both ends lies in one
    obtain ⟨a, ha⟩ | ⟨b, hb⟩ :
        (∃ a, Fin.castAdd T₁.numVertices a ∈ s) ∨ ∃ b, Fin.natAdd T₀.numVertices b ∈ s := by
      obtain ⟨_, hx⟩ := T.nonempty_of_mem _ hs
      obtain ⟨x, hx, -⟩ := Finset.mem_image.1 hx
      induction x using Fin.addCases with
      | left a => exact Or.inl ⟨a, hx⟩
      | right b => exact Or.inr ⟨b, hx⟩
    all_goals
      have hcross : ∀ a b, Fin.castAdd T₁.numVertices a ∈ s → Fin.natAdd T₀.numVertices b ∉ s :=
        fun a b ha hb => hnot a b <| T.down_closed _ hs _ (Finset.insert_subset
          (hl a ▸ Finset.mem_image_of_mem ι ha)
          (Finset.singleton_subset_iff.2 (hr b ▸ Finset.mem_image_of_mem ι hb)))
          (Finset.insert_nonempty _ _)
    · obtain ⟨t, rfl⟩ : ∃ t, t.image (Fin.castAdd T₁.numVertices) = s :=
        ⟨Finset.univ.filter fun c => Fin.castAdd T₁.numVertices c ∈ s, Finset.ext fun x => by
          induction x using Fin.addCases with
          | left c => exact ⟨fun hx => by
              obtain ⟨c', hc', e⟩ := Finset.mem_image.1 hx
              exact e ▸ (Finset.mem_filter.1 hc').2, fun hx => Finset.mem_image.2
              ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ c, hx⟩, rfl⟩⟩
          | right c => exact iff_of_false (fun hx => by
              obtain ⟨c', hc', e⟩ := Finset.mem_image.1 hx
              exact hcross a c ha (e ▸ (Finset.mem_filter.1 hc').2)) (hcross a c ha)⟩
      exact (T₀.mem_sum_faces T₁).2 (Or.inl ⟨t, (mem_iff₀ t).1 (hl' t ▸ hs), rfl⟩)
    · obtain ⟨t, rfl⟩ : ∃ t, t.image (Fin.natAdd T₀.numVertices) = s :=
        ⟨Finset.univ.filter fun c => Fin.natAdd T₀.numVertices c ∈ s, Finset.ext fun x => by
          induction x using Fin.addCases with
          | left c => exact iff_of_false (fun hx => by
              obtain ⟨c', hc', e⟩ := Finset.mem_image.1 hx
              exact hcross c b (e ▸ (Finset.mem_filter.1 hc').2) hb) fun hx => hcross c b hx hb
          | right c => exact ⟨fun hx => by
              obtain ⟨c', hc', e⟩ := Finset.mem_image.1 hx
              exact e ▸ (Finset.mem_filter.1 hc').2, fun hx => Finset.mem_image.2
              ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ c, hx⟩, rfl⟩⟩⟩
      exact (T₀.mem_sum_faces T₁).2 (Or.inr ⟨t, (mem_iff₁ t).1 (hr' t ▸ hs), rfl⟩)
  · rcases (T₀.mem_sum_faces T₁).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact hl' t ▸ (mem_iff₀ t).2 ht
    · exact hr' t ▸ (mem_iff₁ t).2 ht
  · obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 y.2
    rcases (T₀.mem_sum_faces T₁).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · let x : T₀.complex.stdRealization :=
        ⟨_, mem_iUnion₂.2 ⟨t, ht, (comp_mem_closedFace_image (Fin.castAdd_injective _ _) hy).1⟩⟩
      rw [T₀.sum_toHomeomorph_of_castAdd T₁ x y fun v => rfl]
      exact apply₀ x z fun v => (congrArg z.1 (hl v).symm).trans (h _)
    · let x : T₁.complex.stdRealization :=
        ⟨_, mem_iUnion₂.2 ⟨t, ht, (comp_mem_closedFace_image (Fin.natAdd_injective _ _) hy).1⟩⟩
      rw [T₀.sum_toHomeomorph_of_natAdd T₁ x y fun v => rfl]
      exact apply₁ x z fun v => (congrArg z.1 (hr v).symm).trans (h _)

end FieldTheoryResults.Orbifold

end
