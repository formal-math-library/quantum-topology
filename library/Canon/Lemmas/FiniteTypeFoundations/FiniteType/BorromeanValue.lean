import Canon.Lemmas.FiniteTypeFoundations.FiniteType.BorromeanArcs
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.BracketValue
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.CircleFreeValue
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.StrutValue
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.WordMoves
import Canon.Lemmas.FiniteTypeFoundations.Associator.DegreeOne
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianFamily
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.UnitTerms

/-!
# The value of the Borromean arcs in internal degree one

A series without struts between its colours has in internal degree one only tripods.  So only
the term of degree two counts, and there the values of two diagrams of Borromean arcs differ by
the commutator of two chords, whose part with one vertex is the tripod.

## Main results

* `FiniteTypeFoundations.iDegreePart_one_isLMOValue_sub_borromeanArcs`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi StrandChord Matrix

/-- An edge from a vertex to itself kills a graph, by AS. -/
theorem of_eq_zero_of_loop {C V L : Type} [Fintype V] [Fintype L] (G : Diagram V L)
    (col : L → C) {v : V} {i j : Fin 3} (h : G.pair (Sum.inl (v, i)) = Sum.inl (v, j)) :
    DiagramSpace.of ℚ G col = 0 := by
  classical
  have hij : i ≠ j := by
    rintro rfl
    exact G.pair_ne _ h
  have hj : G.pair (Sum.inl (v, j)) = Sum.inl (v, i) := by rw [← h, G.pair_pair]
  have e : G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))) = G := by
    refine Diagram.ext fun x => ?_
    rw [Diagram.map_pair, Equiv.symm_swap]
    by_cases hi : x = Sum.inl (v, i)
    · rw [hi, Equiv.swap_apply_left, hj, Equiv.swap_apply_left, h]
    by_cases hx : x = Sum.inl (v, j)
    · rw [hx, Equiv.swap_apply_right, h, Equiv.swap_apply_right, hj]
    rw [Equiv.swap_apply_of_ne_of_ne hi hx, Equiv.swap_apply_of_ne_of_ne
      (fun e => hx (by rw [← G.pair_pair x, e, h]))
      (fun e => hi (by rw [← G.pair_pair x, e, hj]))]
  have h2 := DiagramSpace.of_swap_slots (k := ℚ) G col v hij
  rw [e] at h2
  linear_combination (norm := module) (2⁻¹ : ℚ) • h2

/-- Without struts between the colours the diagrams with at most one vertex are the empty diagram
and the tripods. -/
theorem keep_eq_zero_of_substantial {C : Type} {m n : ℕ} (hm : m ≤ 1) (hn : n ≠ 2 * m)
    {x : DiagramSpace ℚ C} (hs : x ∈ DiagramSpace.substantialPart ℚ Set.univ)
    (hd : x ∈ DiagramSpace.degreePart ℚ C n) :
    DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable m) x = 0 := by
  rw [← DiagramSpace.degreeProj_eq_self hd]
  clear hd
  induction hs using Submodule.span_induction with
  | zero => rw [map_zero, map_zero]
  | add a b _ _ ha hb =>
    rw [map_add, map_add]
    rw [ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, map_smul, ha, smul_zero]
  | mem y hy =>
    obtain ⟨p, q, G, col, hG, rfl⟩ := hy
    rw [DiagramSpace.degreeProj_of]
    split_ifs with hdeg
    swap
    · exact map_zero _
    rw [DiagramSpace.keep_of]
    split_ifs with hp
    swap
    · rfl
    rw [Nat.card_fin] at hp
    subst hp
    by_cases hloop : ∃ v i j, G.pair (Sum.inl (v, i)) = Sum.inl (v, j)
    · obtain ⟨v, i, j, h⟩ := hloop
      exact of_eq_zero_of_loop G col h
    push Not at hloop
    have hleg : ∀ l, ∃ s, G.pair (Sum.inr l) = Sum.inl s := fun l => by
      rcases hl : G.pair (Sum.inr l) with s | l'
      · exact ⟨s, rfl⟩
      · exact absurd ⟨trivial, trivial⟩ (hG l l' hl)
    have hslot : ∀ s, ∃ l, G.pair (Sum.inl s) = Sum.inr l := fun s => by
      rcases hl : G.pair (Sum.inl s) with ⟨w, j⟩ | l
      · obtain rfl : w = s.1 := Fin.ext (by omega)
        exact absurd hl (hloop s.1 s.2 j)
      · exact ⟨l, rfl⟩
    choose f hf using hleg
    choose g hg using hslot
    have h1 := Fintype.card_le_of_injective f fun a b e =>
      Sum.inr_injective (G.pair.injective ((hf a).trans ((congrArg Sum.inl e).trans (hf b).symm)))
    have h2 := Fintype.card_le_of_injective g fun a b e =>
      Sum.inl_injective (G.pair.injective ((hg a).trans ((congrArg Sum.inr e).trans (hg b).symm)))
    simp only [Fintype.card_prod, Fintype.card_fin] at h1 h2 hdeg
    omega

/-- The number of minima does not know the signs of the crossings. -/
theorem numMinima_borromeanArcs (σ σ' : Fin 4 → Bool) :
    (borromeanArcs σ).numMinima = (borromeanArcs σ').numMinima := by
  have key : ∀ a b c d x, (borromeanArcs ![a, b, c, d]).numMinima x =
      (borromeanArcs ![true, true, true, true]).numMinima x := by
    decide +kernel
  funext x
  exact (key (σ 0) (σ 1) (σ 2) (σ 3) x).trans (key (σ' 0) (σ' 1) (σ' 2) (σ' 3) x).symm

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)} {σ σ' : Fin 4 → Bool}

/-- **The surgery values of the arcs** differ by a multiple of the tripod in internal degree
one, and not at all in internal degree zero. -/
theorem iDegreePart_surgeryValue_sub_borromeanArcs (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ)
    {Lk Lk' : Matrix (Fin 0) (Fin 0) ℤ} {u u' : TsA ℚ 3 0}
    (hu : IsSurgeryValue Φ (borromeanArcs σ) Lk u.1)
    (hu' : IsSurgeryValue Φ (borromeanArcs σ') Lk' u'.1) :
    (u - u').1 ∈ JacobiSeries.iFilter ℚ _ 1 ∧
      JacobiSeries.iDegreePart ℚ _ 1 (u - u').1 =
        (BorromeanArcs.weight σ' - BorromeanArcs.weight σ) • tripodTsA.1 := by
  have h0 := hΦ.component_zero
  have hsub : ∀ n, GradedCompletion.component _ n (u - u').1 ∈
      DiagramSpace.substantialPart ℚ (C := Fin 3 ⊕ Fin 0) Set.univ := fun n => by
    have hT : (Set.range Sum.inl : Set (Fin 3 ⊕ Fin 0)) = Set.univ :=
      Set.eq_univ_of_forall fun x => by
        rcases x with x | x
        exacts [⟨x, rfl⟩, x.elim0]
    exact hT ▸ JacobiSeries.mem_substantial.mp (u - u').2 n
  have hz : ∀ m n, m ≤ 1 → n ≠ 2 * m → DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable m)
      (GradedCompletion.component _ n (u - u').1) = 0 := fun m n hm hn =>
    keep_eq_zero_of_substantial hm hn (hsub n) (GradedCompletion.component_mem n _)
  refine ⟨?_, GradedCompletion.ext fun n => ?_⟩
  · simp only [JacobiSeries.iFilter, Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_range]
    intro m hm
    obtain rfl : m = 0 := by omega
    refine GradedCompletion.ext fun n => ?_
    rw [JacobiSeries.iDegreePart, GradedCompletion.component_mapL, map_zero]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [Submodule.coe_sub, map_sub, FirstTerms.component_zero_of_isSurgeryValue h0 hu,
        FirstTerms.component_zero_of_isSurgeryValue h0 hu', sub_self, map_zero]
    · exact hz 0 n zero_le_one (by simpa using hn)
  · rw [JacobiSeries.iDegreePart, GradedCompletion.component_mapL, map_smul]
    simp only [tripodTsA, GradedCompletion.component_ofHomogeneous]
    rcases eq_or_ne n 2 with rfl | hn
    swap
    · rw [if_neg hn, smul_zero, hz 1 n le_rfl hn]
    rw [if_pos rfl, Submodule.coe_sub, IsSurgeryValue.eq_openSeries rfl hu,
      IsSurgeryValue.eq_openSeries rfl hu', map_sub]
    simp only [JacobiSeries.recolour, GradedCompletion.component_map, component_ofOpenSeries,
      map_sub, keep_vertexCount_recolour]
    rw [← map_sub]
    have hkeep : ∀ a : CompletedChordAlgebra ℚ (ArcIndex 3 0 ⊕ Fin 0),
        DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable 1)
            (ofOpenSpace _ ((canonicalLift a).1 2)) =
          openVertexPart _ 1 (GradedCompletion.component (ChordAlgebra.degreePart ℚ _) 2 a) :=
        fun a => by
      rw [openVertexPart, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
      exact congrArg (fun w => DiagramSpace.keep ℚ _ (ofOpenSpace _ (intervalEquiv.symm w)))
        (completedChordsToJacobi_apply ℚ (fun _ => false) a 2)
    rw [hkeep, hkeep, ← map_sub, numMinima_borromeanArcs σ σ',
      QTangleDecomposition.component_two_withNu_sub _ _ h0 (component_one_of_isAssociator hA),
      component_two_compositeValue_borromeanArcs_sub h0 (component_one_of_isAssociator hA),
      map_smul,
      openVertexPart_chordCommutator, map_smul, map_neg, DiagramSpace.recolour_of,
      show Sum.elim id Fin.elim0 ∘ tripleArc = (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 0) from rfl]
    module

/-- **The normalised values of classes presented by the arcs** differ by the same multiple. -/
theorem iDegreePart_one_isLMOValue_sub_borromeanArcs (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ)
    (hlink : ReadsLinking Φ)
    (huniq : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ (c : LagrangianClass g f) (z z' : TsA ℚ g f),
        IsLMOValue Φ w v c.1 z → IsLMOValue Φ w v c.1 z' → z = z')
    {c c' : LagrangianClass 3 0} {S S' : FramedTangleB (3 + 0) 0}
    (hS : (borromeanArcs σ).Presents (presentationComponents 3 0 0) S)
    (hS' : (borromeanArcs σ').Presents (presentationComponents 3 0 0) S')
    (hc : IsPresentedClass S c.1) (hc' : IsPresentedClass S' c'.1)
    {z z' : TsA ℚ 3 0} (hz : IsLMOValue Φ tripleWord 1 c.1 z)
    (hz' : IsLMOValue Φ tripleWord 1 c'.1 z') :
    JacobiSeries.iDegreePart ℚ _ 1 (z.1 - z'.1) =
      (BorromeanArcs.weight σ' - BorromeanArcs.weight σ) • tripodTsA.1 := by
  let t : TsA ℚ 3 3 := ⟨_, TKernel.tGenus_mem_topSubstantial
    (TKernel.isGaussianAlong_claspSeries hA hΦ) 3⟩
  have hval : ∀ (τ : Fin 4 → Bool) (a : LagrangianClass 3 0) (R : FramedTangleB (3 + 0) 0),
      (borromeanArcs τ).Presents (presentationComponents 3 0 0) R → IsPresentedClass R a.1 →
      ∃ u : TsA ℚ 3 0, IsSurgeryValue Φ (borromeanArcs τ) 0 u.1 ∧
        IsLMOValue Φ tripleWord 1 a.1 (TsA.comp u t) := by
    rintro τ a R hR ⟨T, M, hRT, hTM, hMa⟩
    obtain ⟨M', hM'a, hM'⟩ := a.2
    have hTM' := hTM.of_equivalent (Cobordism.equivalent_of_mk_eq (hMa.trans hM'a.symm))
    have hcube := hTM'.isHomologyCube hM'
    have hLk : IsCircleLinkingMatrix R 0 := ⟨1, one_pos, fun _ _ i => i.elim0⟩
    obtain ⟨u, hu⟩ := exists_value_presentation hΦ hlink hM' hcube hTM' hRT hLk
      Matrix.isSymm_zero hR (by rw [Matrix.det_isEmpty]; exact one_ne_zero)
    exact ⟨u, hu, ⟨hA, hΦ, rfl, rfl, a.2⟩, M', u, t, hM'a, ⟨T, hTM', hcube, 0, R, 0, borromeanArcs τ, ⟨hcube, hRT⟩, hLk, hR,
      rfl,
      rfl, hu⟩, rfl, rfl⟩
  obtain ⟨u, hu, hzu⟩ := hval σ c S hS hc
  obtain ⟨u', hu', hzu'⟩ := hval σ' c' S' hS' hc'
  obtain rfl := huniq (w := tripleWord) (v := 1) rfl rfl c z _ hz hzu
  obtain rfl := huniq (w := tripleWord) (v := 1) rfl rfl c' z' _ hz' hzu'
  obtain ⟨hd, h1⟩ := iDegreePart_surgeryValue_sub_borromeanArcs hA hΦ hu hu'
  have hts : t.1 - (TsA.id ℚ 3).1 ∈ JacobiSeries.iFilter ℚ _ 1 := by
    refine sub_mem_iFilter_one ?_
    rw [sPart_tGenus hA hΦ, ← expStruts_swapMatrix, sPart_expStruts]
  obtain ⟨q, hq⟩ : ∃ q, t = TsA.id ℚ 3 + q := ⟨t - TsA.id ℚ 3, by abel⟩
  have hq' : q.1 ∈ JacobiSeries.iFilter ℚ _ 1 := by simpa [hq] using hts
  have hdq : (TsA.comp (u - u') q).1 ∈ JacobiSeries.iFilter ℚ (ArcIndex 3 0) 2 :=
    TsA.iFilter_comp (a := 1) (b := 1) hd hq'
  simp only [JacobiSeries.iFilter, Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_range] at hdq
  have hadd : TsA.comp (u - u') t + TsA.comp u' t = TsA.comp u t := by
    rw [← TsA.add_comp]
    exact congrArg (TsA.comp · t) (Subtype.ext (sub_add_cancel u.1 u'.1))
  rw [sub_eq_of_eq_add ((congrArg Subtype.val hadd).symm.trans (Submodule.coe_add _ _)),
    hq, TsA.comp_add, TsA.comp_id, Submodule.coe_add,
    map_add, hdq 1 (by norm_num), add_zero, h1]

end FiniteTypeFoundations

end
