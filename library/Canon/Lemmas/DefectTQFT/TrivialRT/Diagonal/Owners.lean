import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.Expansion
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.LineGauge

/-!
# Complexes with facets are diagonal

In a complex whose codimension one simplices have the cofaces of a manifold with ends every flag
of a surface is contracted at one place: along a line, between the two triangles at an edge
inside a surface, or at an end.

Everything here is a helper for the comparison of the Turaev–Viro theory with an orbifold.

## Main results

* `DefectTQFT.Diagonal.simplexWeight_interiorPair`: an edge inside a surface is outside the ends.
* `DefectTQFT.Diagonal.isDiagonal_of_hasFacets`: what the state sum in colours asks of a complex.
-/

universe u v₁ u₁

open Finset CategoryTheory MonoidalCategory

noncomputable section

namespace DefectTQFT.Diagonal

open GraphChoices StratifiedComplex

variable {k : Type u} [Field k] {K : StratifiedComplex (trivialRTLabel k) 0}
  {M N : StratifiedComplex (trivialRTLabel k) 1} {fi fo : ℕ → ℕ}

/-- The simplices of an end that go onto one simplex are one. -/
theorem eq_of_image_eq {O : StratifiedComplex (trivialRTLabel k) 1} {f : ℕ → ℕ}
    (hf : Set.InjOn f O.vertices) {s s' : Finset ℕ} (hs : s ∈ O.faces) (hs' : s' ∈ O.faces)
    (h : s.image f = s'.image f) : s = s' := by
  have key : ∀ {s s' : Finset ℕ}, s ∈ O.faces → s' ∈ O.faces → s.image f ⊆ s'.image f → s ⊆ s' :=
    fun {s s'} hs hs' h a ha => by
      obtain ⟨b, hb, hba⟩ := mem_image.1 (h (mem_image_of_mem f ha))
      exact hf (mem_vertices_of_mem hs' hb) (mem_vertices_of_mem hs ha) hba ▸ hb
  exact (key hs hs' h.subset).antisymm (key hs' hs h.symm.subset)

/-- The simplices of disjoint ends go onto different simplices. -/
theorem image_ne_image (hdisj : Disjoint (fi '' M.vertices) (fo '' N.vertices)) {s s' : Finset ℕ}
    (hs : s ∈ M.faces) (hs' : s' ∈ N.faces) : s.image fi ≠ s'.image fo := fun h => by
  obtain ⟨a, ha⟩ := nonempty_of_mem_faces hs
  obtain ⟨b, hb, hba⟩ := mem_image.1 (h.subset (mem_image_of_mem fi ha))
  exact Set.disjoint_left.1 hdisj ⟨a, mem_vertices_of_mem hs ha, rfl⟩
    ⟨b, mem_vertices_of_mem hs' hb, hba⟩

/-- A simplex of an end keeps its number of vertices. -/
theorem card_image_surfaceCell {O : StratifiedComplex (trivialRTLabel k) 1} {f : ℕ → ℕ}
    (hf : Set.InjOn f O.vertices) (s : SurfaceCell O) : (s.cell.image f).card = 2 := by
  rw [card_image_of_injOn (hf.mono fun a ha => mem_vertices_of_mem s.mem_faces ha)]
  have := s.card_eq
  omega

/-- The vertex that a triangle adds to one of its edges. -/
theorem exists_coface (hfr : K.Frontier) {t : SurfaceCell K} {e : Finset ℕ} (he : e ⊆ t.cell)
    (hc : e.card = 2) {y : SurfaceLabel k} (hy : K.label e = some ⟨2, y⟩) :
    ∃ a, t.cell = insert a e ∧ a ∉ e ∧ K.IsCoface e a ∧ (t.cell \ e).sum id = a := by
  obtain ⟨a, ha⟩ := card_eq_one.1 (show (t.cell \ e).card = 1 by
    rw [card_sdiff_of_subset he, show t.cell.card = 3 from t.card_eq, hc])
  have ha' : a ∈ t.cell \ e := ha ▸ mem_singleton_self a
  have hins : t.cell = insert a e := by
    rw [← union_sdiff_of_subset he, ha]
    ext x
    simp
  refine ⟨a, hins, (mem_sdiff.1 ha').2, ⟨(mem_sdiff.1 ha').2, ?_⟩, by rw [ha, sum_singleton]; rfl⟩
  rcases hfr t.label_eq he hy with h | h
  · rw [← hins, t.label_eq, hy, h]
  · exact absurd h (lt_irrefl _)

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {n : ℕ} {S : Fin n → C} {ψ : Fin n → kˣ} {φ : kˣ}

/-- **A complex with facets and the labels of the datum is diagonal.** -/
theorem isDiagonal_of_hasFacets
    (hfac : K.HasFacets ((·.image fi) '' M.faces ∪ (·.image fo) '' N.faces))
    (hin : ∀ s ∈ M.faces, K.label (s.image fi) = M.label s)
    (hout : ∀ s ∈ N.faces, K.label (s.image fo) = N.label s)
    (hfi : Set.InjOn fi M.vertices) (hfo : Set.InjOn fo N.vertices)
    (hdisj : Disjoint (fi '' M.vertices) (fo '' N.vertices)) (c : GraphChoices K)
    (hsurf : ∀ t : SurfaceCell K, t.label = sphericalSurface ψ φ)
    (hline : ∀ e : LineCell K, e.label = sphericalLine S ψ φ)
    (hM : ∀ p : LineCell M, p.label = sphericalLine S ψ φ)
    (hN : ∀ p : LineCell N, p.label = sphericalLine S ψ φ)
    (hsym : ∀ e : LineCell K, ∀ v ∈ e.cell, e.label.IsSymmetry (c.turn e v))
    (hone : c.IsContractedOnce fi fo M N) : IsDiagonal S ψ φ K c M N fi fo where
  surface_label := hsurf
  line_label := hline
  label_in := hM
  label_out := hN
  isSymmetry := hsym
  card_in := card_image_surfaceCell hfi
  card_out := card_image_surfaceCell hfo
  contractedOnce := hone
  exists_pair z := by
    obtain ⟨e₁, e₂, h₁, h₂, hne, hall, hh, ht, hl, -⟩ :=
      hfac.exists_line_edges z.2.1 fun h => h.elim z.2.2.1 z.2.2.2
    exact ⟨e₁, e₂, h₁, h₂, hne, hall, hh, ht, hl ▸ hline e₁⟩
  existsUnique_owner := by
    rintro ⟨t, e, he, hc⟩
    obtain ⟨⟨i, y⟩, hy⟩ := Option.isSome_iff_exists.1
      (K.isSome_of_subset (Option.isSome_iff_exists.2 ⟨_, t.label_eq⟩) he
        (card_pos.1 (by omega)))
    have h2i := K.card_le hy
    change e.card + 0 ≤ (i : ℕ) + 1 at h2i
    have endLabel : ∀ {O : StratifiedComplex (trivialRTLabel k) 1} {f : ℕ → ℕ},
        (∀ s ∈ O.faces, K.label (s.image f) = O.label s) → ∀ s : SurfaceCell O,
        K.label (s.cell.image f) = some ⟨2, s.label⟩ := fun hlab s =>
      (hlab s.cell s.mem_faces).trans s.label_eq
    rcases hfac.frontier t.label_eq he hy with h | h
    swap
    · -- along a line
      obtain rfl : i = 1 := Fin.ext (by
        have : (i : ℕ) < 2 := Fin.lt_def.1 h
        change (i : ℕ) = 1
        omega)
      have no : ∀ {z : SurfaceLabel k}, K.label e ≠ some ⟨2, z⟩ := fun {z} h => by
        rw [hy] at h
        exact absurd (Sigma.ext_iff.1 (Option.some.inj h)).1 (by simp)
      refine ⟨.inr (.inl (LineCell.mk e y hy (by omega))), rfl, ?_⟩
      rintro (q | l | q | q) hq
      · obtain ⟨z, hz⟩ := q.2.2.2.2.1
        exact absurd hz (by rw [← hq.1]; exact no)
      · exact congrArg (Sum.inr ∘ Sum.inl) (LineCell.ext_cell hq.symm)
      · exact absurd (endLabel hin q.1.1) (by rw [← hq.2]; exact no)
      · exact absurd (endLabel hout q.1.1) (by rw [← hq.2]; exact no)
    -- inside a surface
    obtain rfl : i = 2 := (Sigma.ext_iff.1 h).1
    have noLine : ∀ l : LineCell K, e ≠ l.cell := fun l hl => by
      rw [hl, l.label_eq] at hy
      exact absurd (Sigma.ext_iff.1 (Option.some.inj hy)).1 (by simp)
    obtain ⟨a, hta, hae, hca, hsa⟩ := exists_coface hfac.frontier he hc hy
    by_cases hE : e ∈ (·.image fi) '' M.faces ∪ (·.image fo) '' N.faces
    · obtain ⟨a₁, ha₁⟩ := hfac.exists_one e hE _ hy (by simpa using hc)
      have noPair : ∀ q : InteriorPair K, e ≠ q.1.2.2 := fun q hq => by
        obtain ⟨b, -, -, hb, hbs⟩ := exists_coface hfac.frontier (hq ▸ q.2.2.1) hc hy
        obtain ⟨b', -, -, hb', hbs'⟩ := exists_coface hfac.frontier (hq ▸ q.2.2.2.1) hc hy
        have hlt := q.2.2.2.2.2
        rw [← hq, hbs, hbs', (ha₁ b).1 hb, (ha₁ b').1 hb'] at hlt
        exact lt_irrefl _ hlt
      have mk : ∀ {O : StratifiedComplex (trivialRTLabel k) 1} {f : ℕ → ℕ},
          Set.InjOn f O.vertices → (∀ s ∈ O.faces, K.label (s.image f) = O.label s) →
          e ∈ (·.image f) '' O.faces → ∃ s : SurfaceCell O, e = s.cell.image f := by
        rintro O f hf hlab ⟨s, hs, rfl⟩
        refine ⟨SurfaceCell.mk s y ((hlab s hs).symm.trans hy) ?_, rfl⟩
        rw [← card_image_of_injOn (hf.mono fun v hv => mem_vertices_of_mem hs hv)]
        rw [hc]
      rcases hE with hE | hE
      · obtain ⟨s, hs⟩ := mk hfi hin hE
        refine ⟨.inr (.inr (.inl ⟨(s, t), hs ▸ he⟩)), ⟨rfl, hs⟩, ?_⟩
        rintro (q | l | q | q) hq
        · exact absurd hq.1 (noPair q)
        · exact absurd hq (noLine l)
        · obtain ⟨⟨s', t'⟩, hq'⟩ := q
          obtain ⟨rfl, h'⟩ := hq
          obtain rfl : s' = s := SurfaceCell.ext_cell
            (eq_of_image_eq hfi s'.mem_faces s.mem_faces (h'.symm.trans hs))
          rfl
        · exact absurd (hs.symm.trans hq.2)
            (image_ne_image hdisj s.mem_faces q.1.1.mem_faces)
      · obtain ⟨s, hs⟩ := mk hfo hout hE
        refine ⟨.inr (.inr (.inr ⟨(s, t), hs ▸ he⟩)), ⟨rfl, hs⟩, ?_⟩
        rintro (q | l | q | q) hq
        · exact absurd hq.1 (noPair q)
        · exact absurd hq (noLine l)
        · exact absurd (hq.2.symm.trans hs)
            (image_ne_image hdisj q.1.1.mem_faces s.mem_faces)
        · obtain ⟨⟨s', t'⟩, hq'⟩ := q
          obtain ⟨rfl, h'⟩ := hq
          obtain rfl : s' = s := SurfaceCell.ext_cell
            (eq_of_image_eq hfo s'.mem_faces s.mem_faces (h'.symm.trans hs))
          rfl
    obtain ⟨b₁, b₂, hne, hco, -⟩ := hfac.exists_two e hE _ hy (by simpa using hc)
    wlog hlt : b₁ < b₂ generalizing b₁ b₂
    · exact this b₂ b₁ hne.symm (fun d => (hco d).trans or_comm)
        (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
    have mkT : ∀ b, K.IsCoface e b → ∃ T : SurfaceCell K, T.cell = insert b e ∧
        e ⊆ T.cell ∧ (T.cell \ e).sum id = b := fun b hb => by
      refine ⟨SurfaceCell.mk (insert b e) y (hb.2.trans hy) ?_, rfl, subset_insert _ _, ?_⟩
      · rw [card_insert_of_notMem hb.1, hc]
      · change ((insert b e) \ e).sum id = b
        rw [insert_sdiff_of_notMem _ hb.1, Finset.sdiff_self, insert_empty_eq, sum_singleton]
        rfl
    obtain ⟨T₁, hT₁, he₁, hs₁⟩ := mkT b₁ ((hco b₁).2 (.inl rfl))
    obtain ⟨T₂, hT₂, he₂, hs₂⟩ := mkT b₂ ((hco b₂).2 (.inr rfl))
    refine ⟨.inl ⟨(T₁, T₂, e), hc, he₁, he₂, ⟨y, hy⟩, by rw [hs₁, hs₂]; exact hlt⟩, ⟨rfl, ?_⟩, ?_⟩
    · rcases (hco a).1 hca with rfl | rfl
      exacts [.inl (SurfaceCell.ext_cell (hta.trans hT₁.symm)),
        .inr (SurfaceCell.ext_cell (hta.trans hT₂.symm))]
    rintro (q | l | q | q) hq
    · obtain ⟨heq, -⟩ : e = q.1.2.2 ∧ _ := hq
      obtain ⟨⟨U₁, U₂, e'⟩, hq'⟩ := q
      obtain rfl : e = e' := heq
      obtain ⟨-, hU₁, hU₂, -, hlt'⟩ := hq'
      obtain ⟨c₁, hc₁, -, hco₁, hsum₁⟩ := exists_coface hfac.frontier hU₁ hc hy
      obtain ⟨c₂, hc₂, -, hco₂, hsum₂⟩ := exists_coface hfac.frontier hU₂ hc hy
      change (U₁.cell \ e).sum id < (U₂.cell \ e).sum id at hlt'
      rw [hsum₁, hsum₂] at hlt'
      have h₁ := (hco c₁).1 hco₁
      have h₂ := (hco c₂).1 hco₂
      obtain rfl : c₁ = b₁ := by omega
      obtain rfl : c₂ = b₂ := by omega
      obtain rfl : U₁ = T₁ := SurfaceCell.ext_cell (hc₁.trans hT₁.symm)
      obtain rfl : U₂ = T₂ := SurfaceCell.ext_cell (hc₂.trans hT₂.symm)
      rfl
    · exact absurd hq (noLine l)
    · exact absurd (Or.inl ⟨q.1.1.cell, q.1.1.mem_faces, hq.2.symm⟩) hE
    · exact absurd (Or.inr ⟨q.1.1.cell, q.1.1.mem_faces, hq.2.symm⟩) hE

/-- An edge between two triangles inside a surface is not in an end. -/
theorem simplexWeight_interiorPair
    (hfac : K.HasFacets ((·.image fi) '' M.faces ∪ (·.image fo) '' N.faces))
    (q : InteriorPair K) : simplexWeight M N fi fo q.1.2.2 = 2 := by
  obtain ⟨⟨t, t', e⟩, hc, he, he', ⟨y, hy⟩, hlt⟩ := q
  refine if_neg fun hend => ?_
  obtain ⟨a₁, ha₁⟩ := hfac.exists_one e hend _ hy (by simpa using hc)
  obtain ⟨b, -, -, hb, hbs⟩ := exists_coface hfac.frontier he hc hy
  obtain ⟨b', -, -, hb', hbs'⟩ := exists_coface hfac.frontier he' hc hy
  rw [hbs, hbs', (ha₁ b).1 hb, (ha₁ b').1 hb'] at hlt
  exact lt_irrefl _ hlt

end DefectTQFT.Diagonal
