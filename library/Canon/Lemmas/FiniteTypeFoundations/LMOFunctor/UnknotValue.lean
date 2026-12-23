import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.UnknotSign
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.TsAComp
import Canon.Lemmas.FiniteTypeFoundations.QTangle.GroupLike
import Canon.Lemmas.FiniteTypeFoundations.QTangle.OpenSeriesGaussian
import Canon.Lemmas.Jacobi.DegreeOnePart
import Canon.Lemmas.Jacobi.CodeDiagram.Pairing
import Canon.Lemmas.Jacobi.SymmetrizationLegCount
import Canon.Lemmas.StrandChord.DegreeTwo

/-!
# The first term of the integrals of the framed unknots

The inverse symmetrisation of two isolated chords on an interval has a sixth of the bubble among
its terms with two vertices: the average over the orders of four legs joined in pairs is two thirds
of the chords side by side and one third of the crossing chords.  With the value of `ν` in degree
two this gives the degree one term of the integral of the unknot with framing `±1`.

## Main results

* `LMOExamples.openTwo_sidePair`: that sixth.
* `LMOExamples.crossEval_unknotIntegral`: the degree one term.
-/

noncomputable section

namespace FiniteTypeFoundations.LMOExamples

open StrandChord Jacobi

/-- One chord inside another, as four points. -/
abbrev nestedPairing : Fin 4 → Fin 4 := ![3, 2, 1, 0]

theorem nestedPairing_involutive : Function.Involutive nestedPairing := by
  unfold Function.Involutive; decide

/-- The two nested chords, as four points. -/
abbrev nestedDiagram : TangleDiagram (Fin 1) :=
  fourPoints nestedPairing nestedPairing_involutive (by decide)

/-- The three words of two chords, the first letter being `0`. -/
abbrev sideWord : List ℕ := [0, 0, 1, 1]

/-- The word of the crossing chords. -/
abbrev crossWord : List ℕ := [0, 1, 0, 1]

/-- The word of the nested chords. -/
abbrev nestedWord : List ℕ := [0, 1, 1, 0]

/-- The letters of the ends of the chords `0—1`, `2—3` in the order `p`, the first one `0`. -/
def letters (p : List (Fin 4)) : Fin 4 → ℕ :=
  if p.head? = some 0 ∨ p.head? = some 1 then ![0, 0, 1, 1] else ![1, 1, 0, 0]

/-- The word of the side by side pairing read in the order `p`. -/
def wordOf (p : List (Fin 4)) : List ℕ := p.map (letters p)

/-- The class on the interval of a word of two chords. -/
def wordValue (w : List ℕ) : TangleSpace ℚ (skeletonKinds fun _ : Fin 1 => false) :=
  if w = sideWord then TangleSpace.of ℚ _ sideDiagram
  else if w = crossWord then TangleSpace.of ℚ _ crossDiagram
  else TangleSpace.of ℚ _ nestedDiagram

/-- **Nested chords are chords side by side.** -/
theorem of_nestedDiagram :
    TangleSpace.of ℚ (skeletonKinds fun _ : Fin 1 => false) nestedDiagram =
      TangleSpace.of ℚ _ sideDiagram := by
  have h := congrArg (chordsToJacobi ℚ (fun _ : Fin 1 => false))
    (ChordAlgebra.of_nested_eq (R := ℚ))
  rw [show StrandChord.Diagram.chord (0 : Fin 1) 0 * StrandChord.Diagram.chord 0 0 =
      sidePair by decide, chordsToJacobi_of, chordsToJacobi_of] at h
  rwa [of_chordTangle_fourPoints _ nestedPairing nestedPairing_involutive (by decide) (by decide)
      (by decide) (by decide),
    of_chordTangle_fourPoints _ sidePairing sidePairing_involutive (by decide) (by decide)
      (by decide) (by decide)] at h

/-- A reordering of the side by side chords has the class of its word. -/
theorem of_setLegs_sideDiagram (p : List (Fin 4)) (hp : p.Perm [0, 1, 2, 3])
    (hw : wordOf p ∈ [sideWord, crossWord, nestedWord]) :
    TangleSpace.of ℚ (skeletonKinds fun _ : Fin 1 => false) (sideDiagram.setLegs 0 p) =
      wordValue (wordOf p) := by
  have hall : ∀ a : Fin 4, a ∈ p := fun a => hp.mem_iff.2 (by revert a; decide)
  have hnd : p.Nodup := hp.nodup_iff.2 (by decide)
  have hd : ∀ s t : Fin 1, s ≠ t → p.Disjoint p := fun s t h => absurd (Subsingleton.elim s t) h
  have hE : TangleSpace.of ℚ (skeletonKinds fun _ : Fin 1 => false) (sideDiagram.setLegs 0 p) =
      TangleSpace.of ℚ _ (pairingFamily sidePairing sidePairing_involutive (by decide)
        (fun _ => p) (fun _ => hnd) hd fun a => ⟨0, hall a⟩) := by
    refine (TangleSpace.of_iso (k := ℚ) (TangleDiagram.Iso.of_pair
      (D := sideDiagram.setLegs 0 p) (E := pairingFamily sidePairing sidePairing_involutive
        (by decide) (fun _ => p) (fun _ => hnd) hd fun a => ⟨0, hall a⟩)
      (Equiv.refl _) (Equiv.refl _) ?_ fun s => ?_)).symm
    · rintro (⟨v, -⟩ | (a : Fin 4))
      · exact v.elim0
      · rfl
    · refine SiteKind.SameLegs.of_eq _ ?_
      obtain rfl : s = 0 := Subsingleton.elim _ _
      show p = List.map _ (Function.update sideDiagram.legs 0 (sideDiagram.reorder 0 p) 0)
      rw [Function.update_self]
      exact ((List.map_id (sideDiagram.reorder 0 p)).trans
        (TangleDiagram.reorder_of_perm (D := sideDiagram) (s := 0) hp)).symm
  have key : ∀ (τ : Fin 4 → Fin 4) (h : Function.Involutive τ) (h' : ∀ x, τ x ≠ x) (w : List ℕ)
      (c : Fin 4 → ℕ), (∀ x, c (τ x) = c x) → [0, 1, 2, 3].map c = w →
      ChordDiagram.IsCode (fun _ : Fin 1 => w) → wordOf p = w →
      TangleSpace.of ℚ (skeletonKinds fun _ : Fin 1 => false) (sideDiagram.setLegs 0 p) =
        TangleSpace.of ℚ _ (fourPoints τ h h') := by
    intro τ h h' w c hc hcw hcode hwp
    have e : (fun _ : Fin 1 => p.map (letters p)) = fun _ => [0, 1, 2, 3].map c :=
      funext fun _ => hwp.trans hcw.symm
    have hv : ChordDiagram.IsCode fun _ : Fin 1 => p.map (letters p) := by
      rw [e, hcw]; exact hcode
    have hl : ∀ x, letters p (sidePairing x) = letters p x := fun x => by
      unfold letters
      split_ifs <;> (revert x; decide)
    rw [hE, fourPoints,
      ← TangleSpace.of_iso (k := ℚ) (pairingFamily_iso_codeTangle sidePairing_involutive
        (by decide) (fun _ : Fin 1 => p) (fun _ => hnd) hd (fun a => ⟨0, hall a⟩) (letters p) hl
        hv _),
      ← TangleSpace.of_iso (k := ℚ) (pairingFamily_iso_codeTangle h h'
        (fun _ : Fin 1 => [0, 1, 2, 3]) _ _ _ c hc (hcw.symm ▸ hcode) _),
      codeTangle_congr e]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  unfold wordValue
  rcases hw with hw | hw | hw <;> rw [hw]
  · rw [if_pos rfl]
    exact key _ _ _ _ ![0, 0, 1, 1] (by decide) (by decide) (by decide) hw
  · rw [if_neg (by decide), if_pos rfl]
    exact key _ _ _ _ ![0, 1, 0, 1] (by decide) (by decide) (by decide) hw
  · rw [if_neg (by decide), if_neg (by decide)]
    exact key _ _ _ _ ![0, 1, 1, 0] (by decide) (by decide) (by decide) hw

/-- **Two isolated chords: a sixth of the bubble.** -/
theorem openTwo_sidePair :
    openTwo (Fin 1) (chordsToJacobi ℚ (fun _ => false) (ChordAlgebra.of ℚ (Fin 1) sidePair)) =
      (1 / 6 : ℚ) • bubbleValue := by
  set κ := skeletonKinds fun _ : Fin 1 => false
  have hl : (Finset.univ : Finset (Fin 1)).toList = [0] := by simp
  have h0 : openTwo (Fin 1) (intervalEquiv (TangleSpace.of ℚ _ sideDiagram)) = 0 := by
    rw [openTwo, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.comp_apply, ofOpenSpace_of, keepTwo_of, if_neg]
    decide
  have hperm : (([0, 1, 2, 3] : List (Fin 4)).permutations.map wordOf).Perm
      (List.replicate 8 sideWord ++ List.replicate 8 crossWord ++ List.replicate 8 nestedWord) :=
    ((List.permutations_perm_permutations' _).map wordOf).trans (by decide +kernel)
  have hχ : intervalEquiv (TangleSpace.of ℚ (fun _ : Fin 1 => SiteKind.asterisk) sideDiagram) =
      (24 : ℚ)⁻¹ • ((([0, 1, 2, 3] : List (Fin 4)).permutations.map wordOf).map wordValue).sum := by
    refine (symmetrization_of ℚ (Finset.univ : Finset (Fin 1)).toList
      (fun _ => SiteKind.asterisk) κ (Finset.nodup_toList _) (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (Finset.mem_toList.2 (Finset.mem_univ t)) ht) sideDiagram).trans ?_
    rw [hl]
    congr 1
    · rw [List.map_singleton, List.prod_singleton,
        show sideDiagram.numLegs 0 = 4 from rfl]
      norm_num [Nat.factorial]
    · rw [TangleDiagram.reorderings, List.foldr_cons, List.foldr_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.map_map, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      have hp' := List.mem_permutations.1 hp
      refine of_setLegs_sideDiagram p hp' ?_
      exact (show ∀ q ∈ ([0, 1, 2, 3] : List (Fin 4)).permutations',
        wordOf q ∈ [sideWord, crossWord, nestedWord] by decide +kernel) p
        (List.mem_permutations'.2 hp')
  rw [(hperm.map _).sum_eq, List.map_append, List.map_append, List.map_replicate,
    List.map_replicate, List.map_replicate, List.sum_append, List.sum_append, List.sum_replicate,
    List.sum_replicate, List.sum_replicate, wordValue, if_pos rfl, wordValue, if_neg (by decide),
    if_pos rfl, wordValue, if_neg (by decide), if_neg (by decide), of_nestedDiagram] at hχ
  rw [hχ, map_smul, map_add, map_add, map_nsmul, map_nsmul] at h0
  have hd := openTwo_crossMinusSide_mul 1
  rw [mul_one, crossMinusSide] at hd
  simp only [map_sub, chordsToJacobi_of] at hd
  rw [of_chordTangle_fourPoints κ crossPairing crossPairing_involutive (by decide) (by decide)
      (by decide) (by decide),
    of_chordTangle_fourPoints κ sidePairing sidePairing_involutive (by decide) (by decide)
      (by decide) (by decide), ← map_one (ChordAlgebra.of ℚ (Fin 1)), chordsToJacobi_of,
    strutPart_of, strutValue_of_isEmpty _ (inferInstanceAs (IsEmpty (Fin 0)))] at hd
  have h1 : DiagramSpace.of ℚ (chordTangle (1 : StrandChord.Diagram (Fin 1))).graph
      (chordTangle (1 : StrandChord.Diagram (Fin 1))).site = (1 : DiagramSpace ℚ (Fin 1)) := by
    have : IsEmpty (chordTangle (1 : StrandChord.Diagram (Fin 1))).V :=
      inferInstanceAs (IsEmpty (Fin 0))
    have : IsEmpty (chordTangle (1 : StrandChord.Diagram (Fin 1))).L :=
      ⟨fun z => by simpa [StrandChord.Raw.points] using z.2⟩
    exact SmallPairings.of_eq_one _ _
  rw [h1, one_mul] at hd
  rw [chordsToJacobi_of, of_chordTangle_fourPoints κ sidePairing sidePairing_involutive (by decide)
    (by decide) (by decide) (by decide)]
  rw [sub_eq_iff_eq_add] at hd
  rw [hd] at h0
  linear_combination (norm := module) h0

/-- **Two legs of one colour at one vertex kill a coloured graph**, by AS. -/
theorem of_eq_zero_of_two_legs {C V L : Type} [Fintype V] [Fintype L] (G : Jacobi.Diagram V L)
    (col : L → C) {l l' : L} (hl : l ≠ l') (hc : col l = col l') {v : V} {i j : Fin 3}
    (hi : G.pair (Sum.inr l) = Sum.inl (v, i)) (hj : G.pair (Sum.inr l') = Sum.inl (v, j)) :
    DiagramSpace.of ℚ G col = 0 := by
  classical
  have hij : i ≠ j := by
    rintro rfl
    exact hl (Sum.inr_injective (G.pair.injective (hi.trans hj.symm)))
  have hi' : G.pair (Sum.inl (v, i)) = Sum.inr l := by rw [← hi, G.pair_pair]
  have hj' : G.pair (Sum.inl (v, j)) = Sum.inr l' := by rw [← hj, G.pair_pair]
  have e : G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))) =
      G.map (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl V) (Equiv.refl (Fin 3)))
        (Equiv.swap l l')) := by
    set ρ := Equiv.sumCongr (Equiv.prodCongr (Equiv.refl V) (Equiv.refl (Fin 3))) (Equiv.swap l l')
      with hρdef
    set σ := Equiv.swap (Sum.inl (v, i) : Jacobi.HalfEdge V L) (Sum.inl (v, j))
    have hρ : ρ = Equiv.swap (Sum.inr l) (Sum.inr l') := by
      refine Equiv.ext ?_
      rintro (⟨w, a⟩ | m)
      · exact (Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr).symm
      · simp [hρdef, Equiv.swap_apply_def, apply_ite Sum.inr]
    have hconj : ∀ y, ρ y = G.pair (σ (G.pair y)) := fun y => by
      have e : (G.pair.symm.trans σ).trans G.pair = ρ := by
        rw [Equiv.symm_trans_swap_trans, hi', hj', hρ]
      rw [← e, Equiv.trans_apply, Equiv.trans_apply,
        show G.pair.symm y = G.pair y from G.pair.symm_apply_eq.2 (G.pair_pair y).symm]
    have hcomm : ∀ y, σ (ρ y) = ρ (σ y) := by
      rintro (q | m)
      · rw [show ρ (Sum.inl q) = Sum.inl q from rfl]
        rcases e : σ (Sum.inl q) with q' | m'
        · rfl
        · exact absurd ((Equiv.eq_symm_apply σ).2 e) (by
            rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl]
            exact Sum.inl_ne_inr)
      · rw [show σ (Sum.inr m) = Sum.inr m from
          Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl,
          show ρ (Sum.inr m) = Sum.inr (Equiv.swap l l' m) from rfl]
        exact Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl
    refine Jacobi.Diagram.ext fun x => ?_
    rw [Jacobi.Diagram.map_pair, Jacobi.Diagram.map_pair, Equiv.symm_swap,
      show ρ.symm x = ρ x by rw [hρ, Equiv.symm_swap]]
    calc σ (G.pair (σ x)) = σ (G.pair (σ (G.pair (G.pair x)))) := by rw [G.pair_pair]
      _ = σ (ρ (G.pair x)) := by rw [← hconj]
      _ = ρ (σ (G.pair x)) := hcomm _
      _ = ρ (G.pair (ρ x)) := by rw [hconj x, G.pair_pair]
  have h := DiagramSpace.of_swap_slots (k := ℚ) G col v hij
  rw [e, DiagramSpace.of_map G (Equiv.refl V) (Equiv.swap l l') col col fun m => by
    rcases eq_or_ne m l with rfl | h1
    · rw [Equiv.swap_apply_left, hc]
    · rcases eq_or_ne m l' with rfl | h2
      · rw [Equiv.swap_apply_right, hc]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]] at h
  have h2 : (2 : ℚ) • DiagramSpace.of ℚ G col = 0 := by
    rw [two_smul]
    nth_rw 1 [h]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **Without struts, in degree three and more nothing with two vertices is left** on one
colour. -/
theorem keepTwo_degreeProj_substantial {x : DiagramSpace ℚ (Empty ⊕ Fin 1)}
    (hx : x ∈ DiagramSpace.substantialPart ℚ (Set.range Sum.inr)) {i : ℕ} (hi : 3 ≤ i) :
    keepTwo (Fin 1) (DiagramSpace.recolour ℚ (Sum.elim Empty.elim id)
      (DiagramSpace.degreeProj i x)) = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, m, G, col, hG, rfl⟩ := hx
    rw [DiagramSpace.degreeProj_of]
    split_ifs with hd
    · rw [DiagramSpace.recolour_of, keepTwo_of]
      split_ifs with hn
      · have hv : ∀ l, ∃ q : Fin n × Fin 3, G.pair (Sum.inr l) = Sum.inl q := fun l => by
          rcases h : G.pair (Sum.inr l) with q | l'
          · exact ⟨q, rfl⟩
          · refine absurd ⟨?_, ?_⟩ (hG l l' h)
            · rcases col l with c | s
              exacts [c.elim, ⟨s, rfl⟩]
            · rcases col l' with c | s
              exacts [c.elim, ⟨s, rfl⟩]
        choose q hq using hv
        simp only [Fintype.card_fin] at hd hn
        obtain ⟨l, l', hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun l => (q l).1)
          (by simp only [Fintype.card_fin]; omega)
        refine of_eq_zero_of_two_legs G _ hne (Subsingleton.elim _ _) (i := (q l).2) (j := (q l').2)
          (v := (q l).1) ((hq l).trans rfl) ((hq l').trans ?_)
        rw [he]
      · rfl
    · rw [map_zero, map_zero]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, map_smul, map_smul, ha, smul_zero]

/-- In degree at most one the inverse symmetrisation has no term with two vertices. -/
theorem openTwo_eq_zero_of_le_one {d : ℕ} (hd : d ≤ 1)
    {x : TangleSpace ℚ (skeletonKinds fun _ : Fin 1 => false)}
    (hx : x ∈ TangleSpace.degreePart ℚ _ d) : openTwo (Fin 1) x = 0 := by
  rw [openTwo, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.comp_apply]
  have h := intervalEquiv_symm_mem_degreePart hx
  generalize intervalEquiv.symm x = y at h ⊢
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, hD, rfl⟩ := hy
    rw [ofOpenSpace_of, keepTwo_of, if_neg]
    intro hV
    obtain ⟨r, hr⟩ := D.even_card_halfEdge
    have hL : 0 < Fintype.card D.L := by
      obtain ⟨v⟩ := Fintype.card_pos_iff.1 (show 0 < Fintype.card D.V by omega)
      obtain ⟨l, -⟩ := D.linked_leg v
      exact Fintype.card_pos_iff.2 ⟨l⟩
    unfold TangleDiagram.degree at hD
    omega
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, map_smul, ha, smul_zero]

/-- **The degree one term of the integral of the framed unknot**: `6 ε (c + 1/48)` in the weight
system, for a group-like series whose `ν` begins with `1 + c` times the chords side by side less
the crossing ones. -/
theorem crossEval_unknotIntegral (Φ : CompletedChordAlgebra ℚ (Fin 3)) (c : ℚ)
    (hN : CompletedChordAlgebra.IsComulSquare ℚ (nu Φ))
    (hN0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) 0 (nu Φ) = 1)
    (hN1 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) 1 (nu Φ) = 0)
    (hN2 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) 2 (nu Φ) =
      (-c) • crossMinusSide.1)
    (ε : ℤ) (hε : ε * ε = 1) :
    DiagramSpace.crossEval ℚ (fun _ => 0)
        (GradedCompletion.component _ 1 (unknotIntegral Φ ε)) = 6 * ε * (c + 1 / 48) := by
  set L : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ => (ε : ℚ)
  have hεq : (ε : ℚ) * ε = 1 := by exact_mod_cast hε
  have hL : L⁻¹ = L := Matrix.inv_eq_right_inv (by
    ext i j
    fin_cases i
    fin_cases j
    simp only [L, Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, Matrix.one_apply_eq]
    exact hεq)
  set Em := JacobiSeries.expStruts ℚ ((-1 / 2 : ℚ) • L)
  set F := GradedCompletion.exp ((ε : ℚ) • CompletedChordAlgebra.halfChord ℚ (0 : Fin 1) 0) with hF
  set Z := nu Φ * (nu Φ * F) with hZdef
  set O := openSeries (framedSeries Φ ε)
  have hhalf : GradedCompletion.component _ 1
      ((ε : ℚ) • CompletedChordAlgebra.halfChord ℚ (0 : Fin 1) 0) =
      ((ε : ℚ) / 2) • ChordAlgebra.of ℚ (Fin 1) (StrandChord.Diagram.chord 0 0) := by
    rw [map_smul, CompletedChordAlgebra.component_halfChord, if_pos rfl, smul_smul]
    norm_num [div_eq_mul_inv]
  have hF0 : GradedCompletion.component _ 0 F = 1 := GradedCompletion.component_zero_exp _
  have hF1 : GradedCompletion.component _ 1 F =
      ((ε : ℚ) / 2) • ChordAlgebra.of ℚ (Fin 1) (StrandChord.Diagram.chord 0 0) := by
    rw [hF, GradedCompletion.component_one_exp, hhalf]
  have hF2 : GradedCompletion.component _ 2 F =
      (1 / 8 : ℚ) • ChordAlgebra.of ℚ (Fin 1) sidePair := by
    have hd : (StrandChord.Diagram.chord (0 : Fin 1) 0).degree = 1 :=
      StrandChord.Diagram.degree_chord 0 0
    have hh : (ε : ℚ) • CompletedChordAlgebra.halfChord ℚ (0 : Fin 1) 0 =
        GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart ℚ (Fin 1)) 1
          ⟨((ε : ℚ) / 2) • ChordAlgebra.of ℚ _ (StrandChord.Diagram.chord 0 0),
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hd, rfl⟩)⟩ := by
      refine GradedCompletion.ext fun d => ?_
      rw [map_smul, CompletedChordAlgebra.component_halfChord,
        GradedCompletion.component_ofHomogeneous]
      by_cases hd1 : d = 1
      · subst hd1
        rw [if_pos rfl, if_pos rfl, smul_smul]
        norm_num [div_eq_mul_inv]
      · rw [if_neg hd1, if_neg hd1, smul_zero]
    rw [hF, hh, GradedCompletion.component_exp_ofHomogeneous_one]
    simp only [pow_two, smul_mul_smul_comm, ← map_mul, smul_smul, Algebra.algebraMap_self,
      RingHom.id_apply]
    rw [show StrandChord.Diagram.chord (0 : Fin 1) 0 * StrandChord.Diagram.chord 0 0 = sidePair by
      decide]
    congr 1
    rw [Nat.factorial_two]
    linear_combination (1 / 8 : ℚ) * hεq
  have hNF0 : GradedCompletion.component _ 0 (nu Φ * F) = 1 := by
    rw [GradedCompletion.component_zero_mul, hN0, hF0, one_mul]
  have hZ1 : GradedCompletion.component _ 1 Z =
      ((ε : ℚ) / 2) • ChordAlgebra.of ℚ (Fin 1) (StrandChord.Diagram.chord 0 0) := by
    rw [hZdef, GradedCompletion.component_one_mul_eq_add hN0 hNF0,
      GradedCompletion.component_one_mul_eq_add hN0 hF0, hN1, zero_add, zero_add, hF1]
  have hZ2 : GradedCompletion.component _ 2 Z =
      (-2 * c) • crossMinusSide.1 + (1 / 8 : ℚ) • ChordAlgebra.of ℚ (Fin 1) sidePair := by
    have h2 : GradedCompletion.component _ 2 (nu Φ * F) =
        (-c) • crossMinusSide.1 + (1 / 8 : ℚ) • ChordAlgebra.of ℚ (Fin 1) sidePair := by
      rw [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.sub_zero, Nat.sub_self, hN0, hN1, hN2, hF0, hF2, one_mul, mul_one, zero_mul,
        add_zero]
      exact add_comm _ _
    rw [hZdef, GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, hN0, hN1, hN2, hNF0, h2, one_mul, mul_one, zero_mul,
      add_zero]
    module
  have hsq : CompletedChordAlgebra.IsComulSquare ℚ Z := hN.mul (hN.mul (by
    rw [hF, CompletedChordAlgebra.halfChord, smul_smul]
    exact CompletedChordAlgebra.isComulSquare_exp_smul_chord _ _ _))
  have hga : IsGaussianAlong L (JacobiSeries.recolour ℚ (Sum.inr : Fin 1 → Empty ⊕ Fin 1) O) := by
    refine isGaussianAlong_openSeries hsq (by ext a b; rfl) fun a b => ?_
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : b = 0 := Subsingleton.elim _ _
    rw [completedChordsToJacobi_apply, hZ1, map_smul, map_smul, chordsToJacobi_of,
      TangleSpace.chordCount_of]
    have hn : (chordTangle (StrandChord.Diagram.chord (0 : Fin 1) 0)).numLegs =
        TangleSpace.chordFeet (0 : Fin 1) 0 := funext fun x => by
      change (sortByHeight _ x).length = _
      unfold sortByHeight
      rw [List.length_mergeSort, Finset.length_toList]
      revert x
      decide
    have hV : Fintype.card (chordTangle (StrandChord.Diagram.chord (0 : Fin 1) 0)).V = 0 :=
      Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty (Fin 0)))
    rw [hn, if_pos ⟨hV, rfl⟩, Aarhus.strutScalar]
    simp [L, div_eq_inv_mul]
  have hrem : gaussianRemainder L (JacobiSeries.recolour ℚ (Sum.inr : Fin 1 → Empty ⊕ Fin 1) O) =
      JacobiSeries.recolour ℚ Sum.inr (Em * O) := by
    rw [gaussianRemainder, map_mul]
  have hOd : ∀ d, keepTwo (Fin 1) (GradedCompletion.component _ d O) =
      openTwo (Fin 1) (chordsToJacobi ℚ (fun _ => false) (GradedCompletion.component _ d Z)) :=
    fun d => by
      rw [← completedChordsToJacobi_apply]
      show keepTwo (Fin 1) (GradedCompletion.component _ d (openSeries _)) = _
      rw [openSeries, component_ofOpenSeries]
      rfl
  have hkeep : ∀ i, keepTwo (Fin 1) (GradedCompletion.component _ i (Em * O)) =
      if i = 2 then (c + 1 / 48) • bubbleValue else 0 := by
    intro i
    rcases Nat.lt_or_ge i 3 with hi | hi
    · rw [GradedCompletion.component_mul, map_sum,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ',
        Finset.sum_eq_zero (fun k hk => ?_), zero_add, Nat.sub_zero]
      · rw [show GradedCompletion.component _ 0 Em = 1 from GradedCompletion.component_zero_exp _,
          one_mul, hOd]
        split_ifs with h2
        · subst h2
          rw [hZ2, map_add, map_smul, map_smul, map_add, map_smul, map_smul, openTwo_sidePair]
          have h := openTwo_crossMinusSide_mul 1
          rw [mul_one, ← map_one (ChordAlgebra.of ℚ (Fin 1)), chordsToJacobi_of, strutPart_of,
            strutValue_of_isEmpty _ (inferInstanceAs (IsEmpty (Fin 0)))] at h
          have h1 : DiagramSpace.of ℚ (chordTangle (1 : StrandChord.Diagram (Fin 1))).graph
              (chordTangle (1 : StrandChord.Diagram (Fin 1))).site =
                (1 : DiagramSpace ℚ (Fin 1)) := by
            have : IsEmpty (chordTangle (1 : StrandChord.Diagram (Fin 1))).V :=
              inferInstanceAs (IsEmpty (Fin 0))
            have : IsEmpty (chordTangle (1 : StrandChord.Diagram (Fin 1))).L :=
              ⟨fun z => by simpa [StrandChord.Raw.points] using z.2⟩
            exact SmallPairings.of_eq_one _ _
          rw [h1, one_mul] at h
          rw [h]
          module
        · rw [← completedChordsToJacobi_apply]
          exact openTwo_eq_zero_of_le_one (by omega) ((completedChordsToJacobi ℚ _ Z).2 i)
      · have hk' := Finset.mem_range.1 hk
        rw [show GradedCompletion.component _ (k + 1) Em = _ from
          (congrArg (fun A => GradedCompletion.component _ (k + 1) (JacobiSeries.expStruts ℚ A))
            (show (-1 / 2 : ℚ) • L = Matrix.of fun _ _ : Fin 1 => (-1 / 2 : ℚ) * ε by
              ext a b; simp [L])).trans (component_expStruts_fin_one _ _),
          smul_mul_assoc, map_smul, keepTwo_strut_pow_mul, hOd, ← completedChordsToJacobi_apply,
          openTwo_eq_zero_of_le_one (show i - (k + 1) ≤ 1 by omega)
            ((completedChordsToJacobi ℚ _ Z).2 _), mul_zero, smul_zero]
    · rw [if_neg (by omega)]
      have hs := hga.2
      rw [hrem] at hs
      have h := keepTwo_degreeProj_substantial ((JacobiSeries.mem_substantial.1 hs) i) hi
      rw [DiagramSpace.degreeProj_eq_self (GradedCompletion.component_mem _ _),
        JacobiSeries.recolour, GradedCompletion.component_map] at h
      have hid : ∀ y : DiagramSpace ℚ (Fin 1), DiagramSpace.recolour ℚ (Sum.elim Empty.elim id)
          (DiagramSpace.recolour ℚ (Sum.inr : Fin 1 → Empty ⊕ Fin 1) y) = y := fun y => by
        refine LinearMap.congr_fun
          (f := (DiagramSpace.recolour ℚ (Sum.elim Empty.elim id)).toLinearMap.comp
            (DiagramSpace.recolour ℚ (Sum.inr : Fin 1 → Empty ⊕ Fin 1)).toLinearMap)
          (g := LinearMap.id) (DiagramSpace.hom_ext fun n L _ _ G col => ?_) y
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, DiagramSpace.recolour_of,
          LinearMap.id_apply]
        rfl
      exact (congrArg _ (hid _).symm).trans h
  have hlin : unknotIntegral Φ ε =
      JacobiSeries.recolour ℚ (Sum.elim id Empty.elim) (JacobiSeries.pairing ℚ Empty Empty (Fin 1)
        (JacobiSeries.recolour ℚ Sum.inr (Em * O))
        (JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ ((-1 / 2 : ℚ) • L⁻¹)))) := by
    rw [← hrem]
    rfl
  rw [hlin, JacobiSeries.recolour, GradedCompletion.component_map, JacobiSeries.component_pairing,
    map_sum, map_sum, hL]
  have hstep : ∀ i j, DiagramSpace.crossEval ℚ (fun _ => 0)
      (DiagramSpace.recolour ℚ (Sum.elim id Empty.elim) (DiagramSpace.degreeProj 1
        (DiagramSpace.pairing ℚ Empty Empty (Fin 1)
          (GradedCompletion.component _ i (JacobiSeries.recolour ℚ Sum.inr (Em * O)))
          (GradedCompletion.component _ j (JacobiSeries.recolour ℚ Sum.inr Em))))) =
      if i = 2 ∧ j = 1 then 6 * (ε : ℚ) * (c + 1 / 48) else 0 := by
    intro i j
    rw [JacobiSeries.recolour, GradedCompletion.component_map, GradedCompletion.component_map,
      show GradedCompletion.component _ j Em =
        ((j.factorial : ℚ)⁻¹ * ((-1 / 2 : ℚ) * ε) ^ j) • selfStrut ^ j from
      (congrArg (fun A => GradedCompletion.component _ j (JacobiSeries.expStruts ℚ A))
        (show (-1 / 2 : ℚ) • L = Matrix.of fun _ _ : Fin 1 => (-1 / 2 : ℚ) * ε by
          ext a b; simp [L])).trans (component_expStruts_fin_one _ _)]
    simp only [map_smul]
    rw [degreeProj_pairing_keepTwo, hkeep]
    by_cases hi : i = 2
    · rw [if_pos hi]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [crossEval_pairing_bubbleValue]
      by_cases hj : j = 1
      · subst hj
        simp [hi]
        ring
      · simp [hj]
    · simp [hi]
  simp only [map_sum]
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hstep i j).trans ?_
  rw [Finset.sum_eq_single 2]
  · rw [Finset.sum_eq_single 1]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  · intro i _ hi
    simp [hi]
  · simp

end FiniteTypeFoundations.LMOExamples

end
