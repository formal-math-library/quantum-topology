/-
The traces of planar diagrams: the edges, finiteness, changes of coordinates.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Network

/-!
# Traces of planar diagrams

The trace of a diagram is compact, meets the two edges at the edge points only and has finitely
many colourings.  Colourings are carried along homeomorphisms of the plane.

## Main results

* `DefectTQFT.FrobeniusNetwork.planarTrace_inter_edge`: the trace on an edge.
* `DefectTQFT.FrobeniusNetwork.finite_colourings_planarTrace`: finitely many colourings.
* `DefectTQFT.FrobeniusNetwork.card_colourings_image`: homeomorphisms of the plane.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {α : Type*}

/-- **Colourings are carried along homeomorphisms of the plane.** -/
theorem card_colourings_image (φ : ℝ × ℝ ≃ₜ ℝ × ℝ) (T : Set (ℝ × ℝ)) (e : α → ℝ × ℝ)
    (g : α → Bool) :
    Nat.card (colourings (φ '' T) (φ ∘ e) g) = Nat.card (colourings T e g) := by
  refine Nat.card_congr (Equiv.subtypeEquiv
    (((φ.image T).toEquiv.arrowCongr (Equiv.refl Bool)).symm) fun f => ?_)
  simp only [colourings, mem_ofPred_eq, Equiv.arrowCongr_symm, Equiv.refl_symm]
  refine and_congr ⟨fun h => h.comp_continuous (φ.image T).continuous, fun h => ?_⟩
    (forall_congr' fun i => ⟨fun h hi => h (mem_image_of_mem φ hi), fun h hi => ?_⟩)
  · have h' := h.comp_continuous (φ.image T).symm.continuous
    have e' : (fun x => f ((φ.image T) x)) ∘ (φ.image T).symm = f :=
      funext fun x => congrArg f ((φ.image T).apply_symm_apply x)
    exact e' ▸ h'
  · exact h ((φ.injective.mem_set_image).1 hi)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : Boundary C}

/-- The trace is compact. -/
theorem isCompact_planarTrace (D : Diagram X Y) : IsCompact (planarTrace D) :=
  (isCompact_iUnion fun r => isCompact_Icc.image (D.strand_contDiff r).continuous.snd).union
    (isCompact_iUnion fun c => (isCompact_Icc.prod isCompact_Icc).image
      (D.plaque_contDiff c).continuous.snd)

/-- The trace has finitely many colourings. -/
theorem finite_colourings_planarTrace (D : Diagram X Y) (e : α → ℝ × ℝ) (g : α → Bool) :
    (colourings (planarTrace D) e g).Finite := by
  refine finite_colourings (ι := Fin D.graph.ribbons ⊕ Fin D.graph.coupons)
    (Sum.elim (fun r => (fun s => (D.strand r s).2) '' Icc 0 1)
      fun c => (fun q => (D.plaque c q).2) '' unitSquare) ?_ ?_ e g
  · rintro (r | c)
    · exact isPreconnected_Icc.image _ (D.strand_contDiff r).continuous.snd.continuousOn
    · exact (isPreconnected_Icc.prod isPreconnected_Icc).image _
        (D.plaque_contDiff c).continuous.snd.continuousOn
  · ext x
    simp [planarTrace]

/-- **The trace on an edge** consists of the edge points. -/
theorem planarTrace_inter_edge (D : Diagram X Y) (top : Bool) :
    planarTrace D ∩ {p | p.2 = level top} = range (edgePoints (if top then Y else X) top) := by
  obtain ⟨B, hB⟩ : ∃ B, B = if top then Y else X := ⟨_, rfl⟩
  rw [← hB]
  ext p
  constructor
  · rintro ⟨hp, hl⟩
    have hout : ∀ x : ℝ × ℝ × ℝ, x ∈ openCube → x.2.2 ≠ level top := fun x hx e => by
      have h2 := e ▸ hx.2
      cases top <;> simp [level] at h2
    rcases hp with hp | hp <;> obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hp
    · by_cases h : ∀ e, D.graph.IsFree (i, e) → q ≠ level e
      · exact absurd hl (hout _ (D.strand_mem_openCube i q hq h))
      push Not at h
      obtain ⟨e, he, rfl⟩ := h
      obtain ⟨top', a, ha, -, -, h1, -⟩ := D.free_end (i, e) he
      simp only [mem_ofPred_eq, h1] at hl
      obtain rfl : top' = top := by cases top <;> cases top' <;> simp [level] at hl ⊢
      obtain ⟨n, hn⟩ := List.mem_iff_get.1 (B.mem_pointList.2 (show a ∈ B.pts by rw [hB]; exact ha))
      refine ⟨n.cast (by rw [Boundary.colWord, List.length_map]), ?_⟩
      simp only [h1]
      exact congrArg (fun a => (a.1.2, level top')) hn
    · exact absurd hl (hout _ (D.plaque_mem_openCube i q hq))
  · rintro ⟨i, rfl⟩
    obtain ⟨b, -, hb⟩ := D.boundary_covered top
      (B.pointList.get (i.cast (by rw [Boundary.colWord, List.length_map])))
      (by rw [← hB]; exact B.mem_pointList.1 (List.get_mem _ _))
    refine ⟨Or.inl (mem_iUnion.2 ⟨b.1, level b.2, ?_, congrArg Prod.snd hb⟩), rfl⟩
    cases b.2 <;> simp [level]

/-- The edge points lie in the trace. -/
theorem edgePoints_mem_planarTrace (D : Diagram X Y) (top : Bool)
    (i : Fin (if top then Y else X).colWord.length) :
    edgePoints (if top then Y else X) top i ∈ planarTrace D :=
  (planarTrace_inter_edge D top ▸ mem_range_self i :
    _ ∈ planarTrace D ∩ {p | p.2 = level top}).1

end DefectTQFT.FrobeniusNetwork

end
