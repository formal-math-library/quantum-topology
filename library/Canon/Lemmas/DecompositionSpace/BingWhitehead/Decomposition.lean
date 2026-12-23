import Canon.Lemmas.DecompositionSpace.BingWhitehead.Levels
import Canon.Lemmas.DecompositionSpace.Quotient

/-!
# The decomposition spaces of Bing–Whitehead towers

The decomposition of `X × L` at the levels of a closed set `C` given by a tower is a closed
equivalence relation. For an exhausting tower its quotient is homeomorphic to `X × L` by a map
which is the projection off the first stage, and if `C` has empty interior then so has its image.
-/

open Set Function Metric Topology DecompositionSpace

namespace BingWhitehead

attribute [local instance] Tower.finite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {T : Tower E}

section Relation

variable {X : Type*} [TopologicalSpace X] [T2Space X] {L : Type*}
  {e : T.Index 0 → C(SolidTorus E, X)}

omit [NormedSpace ℝ E] in
/-- The tori of each stage are pairwise disjoint. -/
theorem Tower.IsEmbeddedFamily.disjoint_torus : ∀ (n : ℕ) {T : Tower E}
    {e : T.Index 0 → C(SolidTorus E, X)}, Tower.IsEmbeddedFamily e → ∀ i j, i ≠ j →
      Disjoint (range (T.torus e n i)) (range (T.torus e n j))
  | 0, T, e, he, i, j, hij => by
    refine Disjoint.mono ?_ ?_ (he.disjoint hij) <;> rintro _ ⟨p, rfl⟩ <;> exact ⟨p, rfl⟩
  | n + 1, T, e, he, i, j, hij => by
    rw [show T.torus e (n + 1) i = T.shift.torus (T.childTori e) n i from
      ContinuousMap.ext (T.torus_succ e n i),
      show T.torus e (n + 1) j = T.shift.torus (T.childTori e) n j from
      ContinuousMap.ext (T.torus_succ e n j)]
    exact disjoint_torus n he.childTori i j hij

omit [NormedSpace ℝ E] in
/-- The decomposition of `X × L` into the points and, at the levels in `C`, the sets of points
that stay in one torus at every stage. -/
def levelsSetoid (he : Tower.IsEmbeddedFamily e) (C : Set L) : Setoid (X × L) where
  r p q := p = q ∨ (p.2 = q.2 ∧ p.2 ∈ C ∧
    ∀ n, ∃ j, p.1 ∈ range (T.torus e n j) ∧ q.1 ∈ range (T.torus e n j))
  iseqv := by
    refine ⟨fun p => Or.inl rfl, fun {p q} h => ?_, fun {p q u} h h' => ?_⟩
    · exact h.imp Eq.symm fun ⟨h1, h2, h3⟩ =>
        ⟨h1.symm, h1 ▸ h2, fun n => (h3 n).imp fun j hj => hj.symm⟩
    · rcases h with rfl | ⟨h1, h2, h3⟩
      · exact h'
      rcases h' with rfl | ⟨g1, g2, g3⟩
      · exact Or.inr ⟨h1, h2, h3⟩
      refine Or.inr ⟨h1.trans g1, h2, fun n => ?_⟩
      obtain ⟨j, hj, hj'⟩ := h3 n
      obtain ⟨i, hi, hi'⟩ := g3 n
      have hij : j = i := by_contra fun hne =>
        disjoint_left.1 (Tower.IsEmbeddedFamily.disjoint_torus n he j i hne) hj' hi
      exact ⟨j, hj, hij ▸ hi'⟩

variable [TopologicalSpace L] [T2Space L]

omit [NormedSpace ℝ E] in
/-- The decomposition is a closed relation. -/
theorem isClosed_levelsSetoid (he : Tower.IsEmbeddedFamily e) {C : Set L} (hC : IsClosed C) :
    IsClosed {p : (X × L) × (X × L) | levelsSetoid he C p.1 p.2} := by
  have h : {p : (X × L) × (X × L) | levelsSetoid he C p.1 p.2} = diagonal (X × L) ∪
      ({p : (X × L) × (X × L) | p.1.2 = p.2.2} ∩ (fun p => p.1.2) ⁻¹' C ∩
        ⋂ n, ⋃ j, ((fun p => p.1.1) ⁻¹' range (T.torus e n j) ∩
          (fun p => p.2.1) ⁻¹' range (T.torus e n j))) := by
    ext p
    show (p.1 = p.2 ∨ _) ↔ _
    simp only [mem_union, mem_diagonal_iff, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_iInter,
      mem_iUnion, and_assoc]
  rw [h]
  refine isClosed_diagonal.union (((isClosed_eq continuous_fst.snd continuous_snd.snd).inter
    (hC.preimage continuous_fst.snd)).inter (isClosed_iInter fun n => isClosed_iUnion_of_finite
      fun j => ?_))
  exact ((isCompact_range (T.torus e n j).continuous).isClosed.preimage continuous_fst.fst).inter
    ((isCompact_range (T.torus e n j).continuous).isClosed.preimage continuous_snd.fst)

omit [NormedSpace ℝ E] [T2Space L] in
/-- If `C` has empty interior, so has the image of its levels in the decomposition space. -/
theorem interior_image_levels (he : Tower.IsEmbeddedFamily e) {C : Set L} (hC : IsClosed C)
    (hint : interior C = ∅) :
    interior (closure (Quotient.mk (levelsSetoid he C) '' univ ×ˢ C)) = ∅ := by
  let π : Quotient (levelsSetoid he C) → L :=
    Quotient.lift Prod.snd fun p q h => h.elim (congrArg Prod.snd) And.left
  have hπ : Continuous π := continuous_snd.quotient_lift _
  have hsub : closure (Quotient.mk (levelsSetoid he C) '' univ ×ˢ C) ⊆ π ⁻¹' C := by
    refine closure_minimal ?_ (hC.preimage hπ)
    rintro _ ⟨p, hp, rfl⟩
    exact hp.2
  refine eq_empty_of_forall_notMem fun q hq => ?_
  obtain ⟨p, rfl⟩ := Quotient.exists_rep q
  obtain ⟨V, hV, hVo, hpV⟩ := mem_interior.1 hq
  have ho : IsOpen (Prod.snd '' (Quotient.mk (levelsSetoid he C) ⁻¹' V)) :=
    isOpenMap_snd _ (hVo.preimage continuous_quotient_mk')
  have hmem : p.2 ∈ interior C := mem_interior.2
    ⟨_, by rintro _ ⟨r, hr, rfl⟩; exact hsub (hV hr), ho, p, hpV, rfl⟩
  rw [hint] at hmem
  exact hmem

end Relation

/-- **The decomposition space is `X × L` again.** -/
theorem exists_homeomorph_quotient {X L : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace L]
    [CompactSpace L] {e : T.Index 0 → C(SolidTorus E, X)} (hT : T.Exhausts)
    (he : Tower.IsEmbeddedFamily e) {C : Set L} (hC : IsClosed C) :
    ∃ g : X × L ≃ₜ Quotient (levelsSetoid he C),
      EqOn g (Quotient.mk _) ((⋃ i, e i '' torusInterior E)ᶜ ×ˢ univ) := by
  have := DecompositionSpace.metrizableSpace_quotient (isClosed_levelsSetoid he hC)
  let _ : MetricSpace (Quotient (levelsSetoid he C)) := TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨g, -, hg⟩ := exists_homeomorph_near_levels T hT he hC
    (f := Quotient.mk (levelsSetoid he C)) continuous_quotient_mk' Quotient.mk_surjective
    (fun n p q h => (Quotient.exact h).imp_right fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3 n⟩)
    (fun x y r hr h => Quotient.sound (Or.inr ⟨rfl, hr, h⟩)) one_pos
  exact ⟨g, hg⟩

end BingWhitehead
