/-
The tripod in the inverse symmetrisation of a commutator of two chords.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Cube
import Canon.FiniteTypeFoundations.JacobiCategory.Parts
import Canon.FiniteTypeFoundations.LMOFunctor.Symmetrized
import Canon.FiniteTypeFoundations.QTangleIntegral.ChordMap
import Canon.Lemmas.FiniteTypeFoundations.QTangle.HeightOrder

/-!
# The commutator of two chords and the tripod

Merging two legs adds a vertex, so on a diagram with at least `n` vertices the terms with exactly
`n` vertices of the inverse symmetrisation forget the orders of the legs.  By STU the commutator
of the chords of three strands is a diagram with one vertex, so it gives the tripod.

## Main results

* `FiniteTypeFoundations.keep_vertexCount_intervalEquiv_symm_of`.
* `FiniteTypeFoundations.openVertexPart_chordCommutator`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **On a diagram with at least `n` vertices, the terms with `n` vertices of the inverse
symmetrisation forget the orders of the legs.** -/
theorem keep_vertexCount_intervalEquiv_symm_of (n : ℕ) (D : TangleDiagram X)
    (h : n ≤ Fintype.card D.V) :
    DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable n)
        (ofOpenSpace X (intervalEquiv.symm (TangleSpace.of ℚ _ D))) =
      if Fintype.card D.V = n then DiagramSpace.of ℚ D.graph D.site else 0 := by
  classical
  let l := (Finset.univ : Finset X).toList
  let S := symmetrizationEquiv ℚ l (fun _ : X => SiteKind.asterisk)
    (skeletonKinds fun _ : X => false) (Finset.nodup_toList _) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (Finset.mem_toList.2 (Finset.mem_univ t)) ht) (fun _ h => nomatch h)
  have hS : intervalEquiv.symm (TangleSpace.of ℚ (skeletonKinds fun _ : X => false) D) =
      S.symm (TangleSpace.of ℚ _ D) :=
    intervalEquiv.symm_apply_eq.2 (S.apply_symm_apply _).symm
  have key : ∀ y ∈ TangleSpace.fusionSpan ℚ (fun _ : X => SiteKind.asterisk) l
      (fun E => n ≤ Fintype.card E.V),
      DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable n) (ofOpenSpace X y) = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨E, s, p, q, hpq, hE, -, -, -, rfl⟩ := hy
      rw [ofOpenSpace_of, DiagramSpace.keep_of, if_neg]
      have e : Fintype.card (E.fuse p q hpq).V = Fintype.card E.V + 1 :=
        (Fintype.card_congr (Equiv.refl (Option E.V))).trans Fintype.card_option
      rw [Nat.card_eq_fintype_card]
      omega
    | zero => rw [map_zero, map_zero]
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | smul r a _ ha => rw [map_smul, map_smul, ha, smul_zero]
  have hsub := key _ (symmetrizationEquiv_symm_of_sub_of_mem_fusionSpan (k := ℚ) (l := l)
    (κ := fun _ : X => SiteKind.asterisk) (κ' := skeletonKinds fun _ : X => false)
    (Finset.nodup_toList _) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (Finset.mem_toList.2 (Finset.mem_univ t)) ht) (fun _ h => nomatch h)
    (P := fun E => n ≤ Fintype.card E.V)
    (fun E s p q hpq hE _ _ _ => by
      have e : Fintype.card (E.fuse p q hpq).V = Fintype.card E.V + 1 :=
        (Fintype.card_congr (Equiv.refl (Option E.V))).trans Fintype.card_option
      omega) h)
  rw [map_sub, map_sub, sub_eq_zero, ofOpenSpace_of, DiagramSpace.keep_of] at hsub
  rw [hS, hsub]
  simp only [Nat.card_eq_fintype_card]

/-- The part with `n` vertices of the inverse symmetrisation of a combination of chord
diagrams. -/
def openVertexPart (X : Type) [Fintype X] [DecidableEq X] (n : ℕ) :
    StrandChord.ChordAlgebra ℚ X →ₗ[ℚ] DiagramSpace ℚ X :=
  (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable n)).comp ((ofOpenSpace X).comp
    (intervalEquiv.symm.toLinearMap.comp (chordsToJacobi ℚ fun _ => false)))

/-- The strand of the top arc number `i` of three, without circles. -/
abbrev tripleArc (i : Fin 3) : ArcIndex 3 0 ⊕ Fin 0 :=
  Sum.inl (Sum.inl i)

/-- The commutator of the chord between the first two arcs and the chord between the last
two. -/
abbrev chordCommutator : StrandChord.ChordAlgebra ℚ (ArcIndex 3 0 ⊕ Fin 0) :=
  StrandChord.ChordAlgebra.of ℚ _
      (StrandChord.Diagram.chord (tripleArc 0) (tripleArc 1) *
        StrandChord.Diagram.chord (tripleArc 1) (tripleArc 2)) -
    StrandChord.ChordAlgebra.of ℚ _
      (StrandChord.Diagram.chord (tripleArc 1) (tripleArc 2) *
        StrandChord.Diagram.chord (tripleArc 0) (tripleArc 1))

/-- A tripod may be turned. -/
theorem of_tripod_rotate {C : Type} (col : Fin 3 → C) :
    DiagramSpace.of ℚ Diagram.tripod (![col 1, col 2, col 0]) =
      DiagramSpace.of ℚ Diagram.tripod col := by
  have e : (Diagram.tripod.conj (Equiv.swap (Sum.inl (0, 0)) (Sum.inl (0, 1)))).conj
      (Equiv.swap (Sum.inl (0, 1)) (Sum.inl (0, 2))) =
      Diagram.tripod.map (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin 1))
        (Equiv.refl (Fin 3))) (finRotate 3)) := by
    refine Jacobi.Diagram.ext ?_
    decide
  have h := DiagramSpace.of_map Diagram.tripod (Equiv.refl (Fin 1)) (finRotate 3)
    ![col 1, col 2, col 0] col (by intro l; fin_cases l <;> rfl) (k := ℚ)
  rw [← e, DiagramSpace.of_swap_slots _ _ _ (by decide),
    DiagramSpace.of_swap_slots _ _ _ (by decide), neg_neg] at h
  exact h.symm

/-- **The commutator of two chords gives the tripod**, up to sign. -/
theorem openVertexPart_chordCommutator :
    openVertexPart (ArcIndex 3 0 ⊕ Fin 0) 1 chordCommutator =
      -DiagramSpace.of ℚ Diagram.tripod tripleArc := by
  classical
  set κ : ArcIndex 3 0 ⊕ Fin 0 → SiteKind := skeletonKinds fun _ => false
  let τ : Fin 4 → Fin 4 := ![1, 0, 3, 2]
  have hτ : Function.Involutive τ := by unfold Function.Involutive; decide
  have hτ' : ∀ l, τ l ≠ l := by decide
  let key₁ : Fin 4 → (ArcIndex 3 0 ⊕ Fin 0) × ℕ :=
    ![(tripleArc 0, 0), (tripleArc 1, 0), (tripleArc 1, 1), (tripleArc 2, 0)]
  let key₂ : Fin 4 → (ArcIndex 3 0 ⊕ Fin 0) × ℕ :=
    ![(tripleArc 0, 0), (tripleArc 1, 1), (tripleArc 1, 0), (tripleArc 2, 0)]
  have hk₁ : Function.Injective key₁ := by decide
  have hk₂ : Function.Injective key₂ := by decide
  have hiso : ∀ (D : StrandChord.Diagram (ArcIndex 3 0 ⊕ Fin 0))
      (key : Fin 4 → (ArcIndex 3 0 ⊕ Fin 0) × ℕ),
      Function.Injective key → (∀ a, s(key a, key (τ a)) ∈ D.chords) →
      (∀ z ∈ StrandChord.Raw.points D.chords, ∃ a, key a = z) →
      TangleSpace.of ℚ κ (chordTangle D) = TangleSpace.of ℚ κ (placedTangle key τ hτ hτ') := by
    intro D key hkey hmem hcov
    have h := chordTangle_ofRaw_iso hτ hτ' hkey D.isValid_chords hmem hcov κ
    rw [StrandChord.Diagram.ofRaw_chords] at h
    exact TangleSpace.of_iso h
  obtain ⟨l₁, l₂, hl⟩ := exists_sortByHeight_eq_append hk₁ (p := (1 : Fin 4)) (q := 2)
    (by decide) (by decide) (by decide)
  have hswap : ∀ x, sortByHeight key₂ x = (sortByHeight key₁ x).map (Equiv.swap 1 2) := fun x =>
    sortByHeight_map hk₁ hk₂ (Equiv.swap 1 2) (by decide) (by decide) x
  have hne : (1 : Fin 4) ≠ 2 := by decide
  have hstu := of_pairingFamily_sub hτ hτ' ℚ κ (s₀ := (key₁ 2).1) (Or.inl rfl) l₁ l₂ hne hl
    hswap (nodup_sortByHeight key₁) (fun _ _ => sortByHeight_disjoint key₁)
    (exists_mem_sortByHeight key₁) (nodup_sortByHeight key₂)
    (fun _ _ => sortByHeight_disjoint key₂) (exists_mem_sortByHeight key₂)
  rw [openVertexPart, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_sub,
    chordsToJacobi_of, chordsToJacobi_of, hiso _ key₂ hk₂ (by decide) (by decide),
    hiso _ key₁ hk₁ (by decide) (by decide), ← neg_sub, placedTangle, placedTangle, hstu,
    map_neg, map_neg, map_neg, LinearEquiv.coe_coe]
  set F := (pairingFamily τ hτ hτ' (sortByHeight key₁) (nodup_sortByHeight key₁)
    (fun _ _ => sortByHeight_disjoint key₁) (exists_mem_sortByHeight key₁)).fuse (1 : Fin 4)
    (2 : Fin 4) hne
  have hV : Fintype.card F.V = 1 :=
    (Fintype.card_congr (Equiv.refl (Option (Fin 0)))).trans Fintype.card_option
  refine (congrArg Neg.neg ((keep_vertexCount_intervalEquiv_symm_of 1 F hV.ge).trans
    (if_pos hV))).trans (congrArg Neg.neg ?_)
  have hsite : ∀ l : F.L, F.site l = (key₁ l.1).1 := fun l => by
    refine F.site_eq_of_mem (List.mem_filterMap.mpr ⟨l.1, ?_, ?_⟩)
    · exact (mem_sortByHeight key₁).mpr rfl
    · exact dif_pos l.2
  let fv : F.V ≃ Fin 1 :=
    ⟨fun _ => 0, fun _ => none, fun o => by rcases o with _ | v; exacts [rfl, v.elim0],
      fun i => (Subsingleton.elim _ _)⟩
  let gl : F.L ≃ Fin 3 := (⟨fun l => ![2, 0, 0, 1] l.1,
      ![⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩],
      by unfold Function.LeftInverse; decide,
      by unfold Function.RightInverse Function.LeftInverse; decide⟩ :
    {l : Fin 4 // l ≠ 2} ≃ Fin 3)
  have hG : F.graph.map (Equiv.sumCongr (Equiv.prodCongr fv (Equiv.refl (Fin 3))) gl) =
      Diagram.tripod := by
    refine Jacobi.Diagram.ext ?_
    rintro (⟨v, i⟩ | l)
    · fin_cases v
      fin_cases i <;> rfl
    · fin_cases l <;> rfl
  have hcol : ∀ l : F.L, (![tripleArc 1, tripleArc 2, tripleArc 0]) (gl l) = F.site l := fun l => by
    rw [hsite]
    obtain ⟨i, rfl⟩ := gl.symm.surjective l
    rw [Equiv.apply_symm_apply]
    fin_cases i <;> rfl
  rw [← DiagramSpace.of_map F.graph fv gl F.site ![tripleArc 1, tripleArc 2, tripleArc 0] hcol,
    hG]
  exact of_tripod_rotate tripleArc

end FiniteTypeFoundations

end
