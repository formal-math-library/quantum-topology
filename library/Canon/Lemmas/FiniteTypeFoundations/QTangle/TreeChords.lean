/-
Commutators of chords at one strand and trees.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ChordCabling
import Canon.Lemmas.FiniteTypeFoundations.QTangle.VertexFiltration
import Canon.Lemmas.Jacobi.Forest.RootedForest
import Canon.Lemmas.Jacobi.SymmetrizationLegCount
import Canon.Lemmas.Jacobi.Wheeling.Locality
import Canon.Lemmas.Jacobi.Wheeling.Tree

/-!
# Iterated commutators of chords and trees

By STU a bracketing of distinct strands, evaluated at the chords from a strand `z` to them with
the commutator as bracket, is up to sign the tree of the bracketing with these strands at its
leaves and `z` at its root.  So the word of a tree read from a leg, evaluated at the chords at
the strand of that leg, has as part with as many vertices as the tree the tree itself.

## Main results

* `FiniteTypeFoundations.exists_rootedTree`: the commutators of chords as a tree.
* `FiniteTypeFoundations.openVertexPart_lift_word`: the part with as many vertices as the tree.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace FiniteTypeFoundations

open Jacobi StrandChord

variable {X : Type} [DecidableEq X]

/-- One chord is one strut. -/
theorem chordTangle_chord_iso {z s : X} (h : z ≠ s) (κ : X → SiteKind) :
    TangleDiagram.Iso κ (chordTangle (StrandChord.Diagram.chord z s))
      (TangleDiagram.struts z s h 1) := by
  let τ : Fin 1 ⊕ Fin 1 → Fin 1 ⊕ Fin 1 := Sum.swap
  have hτ : Function.Involutive τ := Sum.swap_swap
  have hτ' : ∀ l, τ l ≠ l := fun l => by rcases l with l | l <;> simp [τ]
  let key : Fin 1 ⊕ Fin 1 → X × ℕ := Sum.elim (fun _ => (z, 0)) fun _ => (s, 1)
  have hkey : Function.Injective key := by
    rintro (a | a) (b | b) e <;> simp_all [key, Subsingleton.elim a b]
  have hval : Raw.IsValid ({s((z, 0), (s, 1))} : Finset (Sym2 (X × ℕ))) :=
    Raw.isValid_singleton (by simp [h])
  refine (chordTangle_ofRaw_iso (key := key) hτ hτ' hkey hval ?_ ?_ κ).symm.trans ?_
  · rintro (a | a) <;> simp [key, τ, Sym2.eq_swap]
  · intro x hx
    obtain ⟨e, he, hxe⟩ := Raw.mem_points.mp hx
    rw [Finset.mem_singleton.mp he, Sym2.mem_iff] at hxe
    rcases hxe with rfl | rfl
    exacts [⟨Sum.inl 0, rfl⟩, ⟨Sum.inr 0, rfl⟩]
  refine TangleDiagram.Iso.of_pair (D := placedTangle key τ hτ hτ')
    (E := TangleDiagram.struts z s h 1) (Equiv.equivOfIsEmpty (Fin 0) Empty) (Equiv.refl _) ?_ ?_
  · rintro (⟨v, -⟩ | (a | a))
    · exact v.elim0
    all_goals rfl
  · intro t
    refine SiteKind.SameLegs.of_eq _ ?_
    have hmem : ∀ a : Fin 1 ⊕ Fin 1, a ∈ sortByHeight key t ↔ (key a).1 = t :=
      fun a => mem_sortByHeight key
    refine Eq.trans ?_ (List.map_id _).symm
    show (TangleDiagram.struts z s h 1).legs t = sortByHeight key t
    refine (eq_of_increasing (key := key) (pairwise_sortByHeight hkey t) ?_ fun a => ?_).symm
    · by_cases hz : t = z
      · subst hz
        simp [TangleDiagram.struts, List.finRange_succ]
      · by_cases hs : t = s
        · subst hs
          simp [TangleDiagram.struts, hz, List.finRange_succ]
        · simp [TangleDiagram.struts, hz, hs]
    · rw [hmem]
      by_cases hz : t = z
      · subst hz
        rcases a with a | a <;> simp [TangleDiagram.struts, key, h.symm, Subsingleton.elim a 0]
      · by_cases hs : t = s
        · subst hs
          rcases a with a | a <;> simp [TangleDiagram.struts, key, hz, h, Subsingleton.elim a 0]
        · rcases a with a | a <;> simp [TangleDiagram.struts, key, hz, hs, Ne.symm hz, Ne.symm hs]

variable [Fintype X]

/-- An interval at one site and free legs at the others. -/
abbrev rootKindsAt (z : X) : X → SiteKind :=
  fun t => if t = z then .interval else .asterisk

instance rootKindsAt.fact (z : X) :
    Fact (∀ t, rootKindsAt z t = SiteKind.interval ∨ rootKindsAt z t = SiteKind.asterisk) :=
  ⟨fun t => (em (t = z)).imp (fun h => by simp [h]) fun h => by simp [h]⟩

/-- With one leg at most off the strand `z`, an identity of diagrams with free legs off `z`
holds on intervals. -/
theorem exists_toIntervals (z : X) :
    ∃ S : TangleSpace ℚ (rootKindsAt z) →ₗ[ℚ]
        TangleSpace ℚ (skeletonKinds fun _ : X => false),
      ∀ D : TangleDiagram X, (∀ t ≠ z, D.numLegs t ≤ 1) →
        S (TangleSpace.of ℚ _ D) = TangleSpace.of ℚ _ D := by
  let l := ((Finset.univ : Finset X).erase z).toList
  have hmem : ∀ t, t ∈ l ↔ t ≠ z := fun t => by simp [l]
  exact ⟨symmetrization ℚ l (rootKindsAt z) (skeletonKinds fun _ : X => false)
    (Finset.nodup_toList _) (fun t ht => ⟨by simp [(hmem t).1 ht], rfl⟩)
    fun t ht => by simp [not_not.1 ((hmem t).not.1 ht), skeletonKinds],
    fun D hD => symmetrization_of_of_numLegs_le_one ℚ l _ _ _ _ _ D
      fun t ht => hD t ((hmem t).1 ht)⟩

/-- The bracket of two trees with different colours is the commutator on intervals. -/
theorem of_place_bracket_interval (A B : RootedDiagram X) {z : X}
    (hA : A.diagram.legs (some z) = []) (hB : B.diagram.legs (some z) = [])
    (h : ∀ t, (A.diagram.legs (some t)).length + (B.diagram.legs (some t)).length ≤ 1) :
    TangleSpace.of ℚ (skeletonKinds fun _ : X => false) ((A.bracket B).place z) =
      TangleSpace.of ℚ _ ((A.place z).stack (B.place z)) -
        TangleSpace.of ℚ _ ((B.place z).stack (A.place z)) := by
  obtain ⟨S, hS⟩ := exists_toIntervals z
  have e := congrArg S (RootedDiagram.of_place_bracket (k := ℚ) (κ := rootKindsAt z) A B
    (if_pos rfl) (fun t ht => by
      obtain rfl : t = z := by_contra fun hn => by simp [hn] at ht
      exact hA) hB)
  rw [map_sub, TangleSpace.of_mul_of, TangleSpace.of_mul_of, hS, hS, hS] at e
  · exact e
  all_goals intro t ht
  · rw [TangleDiagram.numLegs_stack, TangleDiagram.numLegs, TangleDiagram.numLegs,
      RootedDiagram.place_legs_of_ne _ ht, RootedDiagram.place_legs_of_ne _ ht, add_comm]
    exact h t
  · rw [TangleDiagram.numLegs_stack, TangleDiagram.numLegs, TangleDiagram.numLegs,
      RootedDiagram.place_legs_of_ne _ ht, RootedDiagram.place_legs_of_ne _ ht]
    exact h t
  · rw [TangleDiagram.numLegs, RootedDiagram.place_legs_of_ne _ ht]
    refine (List.length_filterMap_le _ _).trans ((TangleDiagram.numLegs_stack _ _ _).trans_le ?_)
    exact h t

open ChordRoot in
/-- **A bracketing of distinct strands at the chords from `z` is a tree**, up to sign, and so is
its value at struts. -/
theorem exists_rootedTree {ι : Type*} [DecidableEq ι] {c : ι → X} {z : X}
    (hzc : ∀ i, z ≠ c i) {S : Finset ι} {K : FreeLieAlgebra ℚ ι} (hK : Bracketing S K)
    (hinj : Set.InjOn c S) :
    ∃ A : RootedDiagram X,
      (∀ t, (A.diagram.legs (some t)).length ≤ 1) ∧
      (∀ t, (∀ p ∈ S, c p ≠ t) → A.diagram.legs (some t) = []) ∧
      TangleSpace.strutLie ℚ (rootKindsAt z) c z hzc K =
        TangleSpace.of ℚ _ (A.place z) ∧
      chordsToJacobi ℚ (fun _ => false) (FreeLieAlgebra.lift ℚ
          (fun i => ChordAlgebra.of ℚ X (StrandChord.Diagram.chord z (c i))) K) =
        ((-1 : ℚ) ^ (S.card - 1)) •
          TangleSpace.of ℚ (skeletonKinds fun _ : X => false) (A.place z) := by
  induction hK with
  | of p =>
    refine ⟨RootedDiagram.leaf (c p), fun t => ?_,
      fun t ht => RootedDiagram.leaf_legs_some_of_ne (ht p (Finset.mem_singleton_self p)), ?_, ?_⟩
    · by_cases ht : c p = t
      · subst ht
        exact le_of_eq (by simp [RootedDiagram.leaf, TangleDiagram.struts])
      · simp [RootedDiagram.leaf_legs_some_of_ne ht]
    · rw [TangleSpace.strutLie_of, TangleSpace.of_iso (RootedDiagram.iso_place_leaf z _ (hzc p))]
    · rw [FreeLieAlgebra.lift_of_apply, Finset.card_singleton, Nat.sub_self, pow_zero, one_smul,
        chordsToJacobi_of, ← TangleSpace.of_iso (chordTangle_chord_iso (hzc p) _),
        TangleSpace.of_iso (RootedDiagram.iso_place_leaf z _ (hzc p))]
  | @lie S T J K hST hJ hK ihJ ihK =>
    obtain ⟨A, hA1, hA0, hAl, hAc⟩ := ihJ (hinj.mono (by simp))
    obtain ⟨B, hB1, hB0, hBl, hBc⟩ := ihK (hinj.mono (by simp))
    have hAz := hA0 z fun p _ => (hzc p).symm
    have hBz := hB0 z fun p _ => (hzc p).symm
    have hsum : ∀ t, (A.diagram.legs (some t)).length + (B.diagram.legs (some t)).length ≤ 1 :=
      fun t => by
        by_cases h : ∃ p ∈ S, c p = t
        · obtain ⟨p, hp, rfl⟩ := h
          rw [hB0 (c p) fun q hq e => Finset.disjoint_left.mp hST hp
            (hinj (Finset.mem_union_right _ hq) (Finset.mem_union_left _ hp) e ▸ hq)]
          simpa using hA1 (c p)
        · simp only [not_exists, not_and] at h
          rw [hA0 t h]
          simpa using hB1 t
    refine ⟨A.bracket B, fun t => ?_, fun t ht => RootedDiagram.bracket_legs_some_eq_nil _ _
      (hA0 t fun p hp => ht p (Finset.mem_union_left _ hp))
      (hB0 t fun p hp => ht p (Finset.mem_union_right _ hp)), ?_, ?_⟩
    · exact (List.length_filterMap_le _ _).trans
        ((TangleDiagram.numLegs_stack _ _ _).trans_le (hsum t))
    · rw [TangleSpace.strutLie_lie, hAl, hBl]
      refine (RootedDiagram.of_place_bracket (k := ℚ) A B (if_pos rfl) (fun t ht => ?_) hBz).symm
      obtain rfl : t = z := by_contra fun hn => by simp [hn] at ht
      exact hAz
    · have hcard : ∀ {U : Finset ι} {M : FreeLieAlgebra ℚ ι}, Bracketing U M → 0 < U.card := by
        intro U M hM
        induction hM with
        | of p => simp
        | lie hd _ _ i1 _ => rw [Finset.card_union_of_disjoint hd]; omega
      obtain ⟨a, ha⟩ : ∃ a, S.card = a + 1 := ⟨S.card - 1, by have := hcard hJ; omega⟩
      obtain ⟨b, hb⟩ : ∃ b, T.card = b + 1 := ⟨T.card - 1, by have := hcard hK; omega⟩
      rw [ha, Nat.add_sub_cancel] at hAc
      rw [hb, Nat.add_sub_cancel] at hBc
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub,
        chordsToJacobi_mul ℚ (skeletonKinds_false_interval X),
        chordsToJacobi_mul ℚ (skeletonKinds_false_interval X), hAc, hBc]
      simp only [map_smul, LinearMap.smul_apply, smul_smul]
      rw [mul_comm ((-1 : ℚ) ^ a), ← smul_sub, Finset.card_union_of_disjoint hST, ha, hb,
        of_place_bracket_interval A B hAz hBz hsum]
      simp only [TangleSpace.stack_of_of]
      rw [show a + 1 + (b + 1) - 1 = b + a + 1 by omega, pow_succ, pow_add, mul_neg_one, neg_smul,
        ← smul_neg, neg_sub]

/-- **The word of a tree at the chords of the strand of the leg it is read from has as part
with as many vertices as the tree the tree**, up to sign, if the legs lie on different strands. -/
theorem openVertexPart_lift_word (D : TangleDiagram X) (hD : D.IsTree)
    (hinj : Function.Injective D.site) (l : D.L) :
    openVertexPart X (Fintype.card D.V) (FreeLieAlgebra.lift ℚ
        (fun s => ChordAlgebra.of ℚ X (StrandChord.Diagram.chord (D.site l) s))
        (D.graph.word ℚ D.site (Sum.inr l))) =
      ((-1 : ℚ) ^ Fintype.card D.V) • DiagramSpace.of ℚ D.graph D.site := by
  have hcardL := Diagram.card_add_two_eq_card hD.1 hD.2
  obtain ⟨l', hl'⟩ := Fintype.exists_ne_of_one_lt_card (show 1 < Fintype.card D.L by omega) l
  let c : D.L → X := fun a => if a = l then D.site l' else D.site a
  have hc : ∀ a, a ≠ l → c a = D.site a := fun a ha => if_neg ha
  have hzc : ∀ a, D.site l ≠ c a := fun a h => by
    by_cases ha : a = l
    · exact hl' (hinj (h.trans (if_pos ha))).symm
    · exact ha (hinj (h.trans (hc a ha))).symm
  -- the word in the legs
  have hr := Diagram.reads_card hD.2 (Sum.inr l : HalfEdge D.V D.L)
  obtain ⟨hnd, hb⟩ := ChordRoot.bracketing_word (R := ℚ) (c := id) hD.1 hD.2
    Function.injective_id _ _ hr
  set S := ((D.graph.leaves (Fintype.card (HalfEdge D.V D.L)) (Sum.inr l)).map id).toFinset
    with hSdef
  have hS : ∀ a, a ∈ S ↔ a ≠ l := fun a => by
    rw [hSdef, Multiset.map_id, Multiset.mem_toFinset]
    refine ⟨fun h e => Diagram.notMem_leaves_inr hD.2 _ l (e ▸ h), fun h => ?_⟩
    have hm : a ∈ D.graph.edgeLeaves (Sum.inr l) := by
      rw [Diagram.edgeLeaves_eq_univ hD.1 hD.2 (Sum.inr l)]
      exact Finset.mem_univ a
    rw [Diagram.edgeLeaves, Multiset.mem_add,
      Diagram.card_halfEdge_eq_succ (Sum.inr l : HalfEdge D.V D.L),
      Diagram.leaves_succ_of_inr D.graph _ (D.graph.pair_pair (Sum.inr l)),
      Multiset.mem_singleton, or_iff_left h] at hm
    rwa [Diagram.card_halfEdge_eq_succ (Sum.inr l : HalfEdge D.V D.L)]
  have hScard : S.card - 1 = Fintype.card D.V := by
    rw [show S = Finset.univ.erase l from Finset.ext fun a => by simp [hS],
      Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ]
    omega
  have hlegs : ∀ a, a ∈ D.legs (D.site a) := fun a => D.mem_legs_site a
  have hone : ∀ t, D.numLegs t ≤ 1 := fun t => by
    rcases hl : D.legs t with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simp [TangleDiagram.numLegs, hl]
    · simp [TangleDiagram.numLegs, hl]
    · have hab : a ≠ b := fun e => by
        have h := D.legs_nodup t
        rw [hl, e] at h
        simp at h
      have hsite : ∀ x ∈ D.legs t, D.site x = t := fun x hx => by
        by_contra hne
        exact D.legs_disjoint _ _ hne (hlegs x) hx
      exact absurd (hinj ((hsite a (by simp [hl])).trans (hsite b (by simp [hl])).symm)) hab
  have hz : D.legs (D.site l) = [l] := by
    rcases hl : D.legs (D.site l) with _ | ⟨a, r⟩
    · simpa [hl] using hlegs l
    · have h := hone (D.site l)
      rw [TangleDiagram.numLegs, hl, List.length_cons] at h
      have h2 := hlegs l
      rw [List.eq_nil_of_length_eq_zero (show r.length = 0 by omega)] at hl ⊢
      rw [hl, List.mem_singleton] at h2
      rw [h2]
  have hF : D.IsRootedForest (D.site l) :=
    ⟨hD.2, fun r hr a hs ha => by
      rw [hz, List.mem_singleton] at hr ha
      subst hr
      subst ha
      obtain ⟨y, hy, hy'⟩ := hs
      exact hD.2 (Diagram.HasCycle.of_reflTransGen_of_pair_eq D.graph hy hy'),
    fun a => (hD.eq_or_sees l a).imp (fun h => by rw [hz, h]; exact List.mem_singleton_self _)
      fun h => ⟨l, by rw [hz]; exact List.mem_singleton_self _, h⟩⟩
  have hdiag := TangleSpace.of_eq_prod_strutLie (k := ℚ) (κ := rootKindsAt (D.site l)) c
    (if_pos rfl) (fun a => if_neg (hzc a).symm) hzc D hF id fun a ha => by
      rw [hz, List.mem_singleton] at ha
      rw [id_eq, hc a ha]
      exact hlegs a
  rw [hz, List.map_singleton, List.prod_singleton] at hdiag
  obtain ⟨A, hA1, -, hAl, hAc⟩ := exists_rootedTree hzc hb fun a ha b hb e => hinj (by
    rwa [hc a ((hS a).1 ha), hc b ((hS b).1 hb)] at e)
  obtain ⟨T, hT⟩ := exists_toIntervals (D.site l)
  have hint := congrArg T (hdiag.trans hAl)
  rw [hT D fun t _ => hone t, hT (A.place (D.site l)) fun t ht => by
    rw [TangleDiagram.numLegs, RootedDiagram.place_legs_of_ne _ ht]
    exact hA1 t] at hint
  -- the word in the colours
  have hword : FreeLieAlgebra.lift ℚ
      (fun s => ChordAlgebra.of ℚ X (StrandChord.Diagram.chord (D.site l) s))
        (D.graph.word ℚ D.site (Sum.inr l)) =
      FreeLieAlgebra.lift ℚ
        (fun a => ChordAlgebra.of ℚ X (StrandChord.Diagram.chord (D.site l) (c a)))
        (D.graph.word ℚ id (Sum.inr l)) := by
    let ψ : FreeLieAlgebra ℚ D.L →ₗ⁅ℚ⁆ FreeLieAlgebra ℚ X :=
      FreeLieAlgebra.lift ℚ fun a => FreeLieAlgebra.of ℚ (D.site a)
    rw [Diagram.word, Diagram.word, Diagram.lieWord_eq_lieHom_lieWord D.graph id D.site ψ
      (fun a => FreeLieAlgebra.lift_of_apply _ a), ← LieHom.comp_apply]
    rw [show (FreeLieAlgebra.lift ℚ
        fun s => ChordAlgebra.of ℚ X (StrandChord.Diagram.chord (D.site l) s)).comp ψ =
        FreeLieAlgebra.lift ℚ
          fun a => ChordAlgebra.of ℚ X (StrandChord.Diagram.chord (D.site l) (D.site a)) from
      FreeLieAlgebra.hom_ext fun a => by simp [ψ]]
    exact ChordRoot.lift_congr hb fun a ha => by rw [hc a ((hS a).1 ha)]
  rw [hword, openVertexPart, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    Diagram.word, hAc, hScard, ← hint, map_smul, map_smul,
    map_smul]
  exact congrArg _ ((keep_vertexCount_intervalEquiv_symm_of _ _ le_rfl).trans (if_pos rfl))

end FiniteTypeFoundations

end
