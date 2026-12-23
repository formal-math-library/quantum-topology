/-
The arcs of a closed marked graph can be removed one after the other.
-/
import Canon.Lemmas.KhovanovRozansky.ClosedGraphSequence
import Canon.Lemmas.KhovanovRozansky.Moves.Loop
import Canon.Lemmas.KhovanovRozansky.PlanarMarks
import Canon.Lemmas.KhovanovRozansky.SubdivisionWide

/-!
# Closed graphs without arcs

An arc between two different marks of a closed graph can be contracted, and an arc from a mark to
itself is a circle that needs no mark.  Neither changes the number of circles that gives the
parity, nor the cohomology of the factorization.  So every closed graph has the parity and the
cohomology of a closed graph with as many wide edges and no arcs.
-/

open CategoryTheory MatrixFactorization CombinatorialMapB KhovanovRozansky

namespace Checks.KhovanovRozansky

variable {M M' M'' : Type}

/-- Two closed graphs have the same parity and, for every `n`, factorizations with the same
cohomology in both parities and every degree. -/
def SameCohomology (Γ : ClosedGraph M) (Γ' : ClosedGraph M') : Prop :=
  Γ.parity = Γ'.parity ∧ ∀ (n : ℕ) (ε : ZMod 2) (j : ℤ),
    Nonempty ((Γ.factorization n).cohomology ε j ≃ₗ[ℚ] (Γ'.factorization n).cohomology ε j)

/-- The comparison is transitive. -/
theorem SameCohomology.trans {Γ : ClosedGraph M} {Γ' : ClosedGraph M'} {Γ'' : ClosedGraph M''}
    (h : SameCohomology Γ Γ') (h' : SameCohomology Γ' Γ'') : SameCohomology Γ Γ'' :=
  ⟨h.1.trans h'.1, fun n ε j => by
    obtain ⟨e⟩ := h.2 n ε j
    obtain ⟨e'⟩ := h'.2 n ε j
    exact ⟨e.trans e'⟩⟩

/-- Closed graphs whose lists of factors have equivalent complexes over the rational numbers have
the same cohomology. -/
theorem sameCohomology_of_complexEquiv {Γ : ClosedGraph M} {Γ' : ClosedGraph M'}
    (hp : Γ.parity = Γ'.parity)
    (h : ∀ n, ComplexEquiv (graphComplex n Γ.graphCodes (Empty.elim : Empty → M) 0)
      (graphComplex n Γ'.graphCodes (Empty.elim : Empty → M') 0)) : SameCohomology Γ Γ' := by
  refine ⟨hp, fun n ε j => ?_⟩
  obtain ⟨e₁⟩ := nonempty_homology_linearEquiv_cohomology_of_complexEquiv
    (Γ.complexEquiv_graphComplex_graphCodes n) ε j
  obtain ⟨e₂⟩ := nonempty_homology_linearEquiv_of_complexEquiv (h n) ε 0 j
  obtain ⟨e₃⟩ := nonempty_homology_linearEquiv_cohomology_of_complexEquiv
    (Γ'.complexEquiv_graphComplex_graphCodes n) ε j
  exact ⟨e₁.symm.trans (e₂.trans e₃)⟩

/-- The parity only depends on the pieces of the graph, up to their order and the names of the
marks. -/
theorem parity_eq_of_equiv {Γ : ClosedGraph M} {Γ' : ClosedGraph M'} (φ : M ≃ M')
    (hw : Γ'.wide.Perm (Γ.wide.map fun t => φ ∘ t))
    (ha : Γ'.arcs.Perm (Γ.arcs.map (Prod.map φ φ))) (hl : Γ'.loops = Γ.loops) :
    Γ.parity = Γ'.parity := by
  have h : ∀ m m', Γ.Follows m m' ↔ Γ'.Follows (φ m) (φ m') := by
    intro m m'
    unfold ClosedGraph.Follows
    rw [ha.mem_iff, show ((φ m', φ m) : M' × M') = Prod.map φ φ (m', m) from rfl,
      List.mem_map_of_injective (φ.injective.prodMap φ.injective)]
    simp only [hw.mem_iff, List.mem_map, exists_exists_and_eq_and, Function.comp_apply,
      φ.injective.eq_iff]
  unfold ClosedGraph.parity
  rw [hl, Nat.card_congr (Quot.congr φ h)]

/-- The order of the pieces and the names of the marks do not matter. -/
theorem sameCohomology_of_equiv {Γ : ClosedGraph M} {Γ' : ClosedGraph M'} (φ : M ≃ M')
    (hw : Γ'.wide.Perm (Γ.wide.map fun t => φ ∘ t))
    (ha : Γ'.arcs.Perm (Γ.arcs.map (Prod.map φ φ))) (hl : Γ'.loops = Γ.loops) :
    SameCohomology Γ Γ' := by
  refine sameCohomology_of_complexEquiv (parity_eq_of_equiv φ hw ha hl) fun n => ?_
  have hc : (Γ.graphCodes.map (GraphCode.map φ)).Perm Γ'.graphCodes := by
    have e : Γ.graphCodes.map (GraphCode.map φ) =
        (Γ.wide.map fun t => φ ∘ t).map (fun t => GraphCode.wide (t 0) (t 1) (t 2) (t 3)) ++
          ((Γ.arcs.map (Prod.map φ φ)).map (fun a => GraphCode.code (PieceCode.arc a.2 a.1)) ++
            List.replicate Γ.loops (GraphCode.code PieceCode.circle)) := by
      simp [ClosedGraph.graphCodes, ClosedGraph.arcCodes, GraphCode.map, PieceCode.map,
        Function.comp_def]
    have e' : Γ'.graphCodes = Γ'.wide.map (fun t => GraphCode.wide (t 0) (t 1) (t 2) (t 3)) ++
          (Γ'.arcs.map (fun a => GraphCode.code (PieceCode.arc a.2 a.1)) ++
            List.replicate Γ.loops (GraphCode.code PieceCode.circle)) := by
      simp [ClosedGraph.graphCodes, ClosedGraph.arcCodes, hl, Function.comp_def]
    rw [e, e']
    exact ((hw.map _).append ((ha.map _).append_right _)).symm
  have h := complexEquiv_graphComplex_map_equiv (n := n) φ Γ.graphCodes (Empty.elim : Empty → M) 0
  rw [show φ ∘ (Empty.elim : Empty → M) = Empty.elim from funext fun x => x.elim] at h
  exact h.trans (complexEquiv_graphComplex_of_perm hc _ 0)

section loop

variable {ι ι' κ : Type} {n : ℕ}

/-- The complex of a list of factors is glued from the complex of its first factor, a code of a
wiring, seen over the variables of the other factors, and the tensor product of the others. -/
theorem complexEquiv_graphComplex_cons_glue (e : ι' → ι) (he : Function.Injective e)
    (f' : κ → ι') (hf' : Function.Injective f') (p : PieceCode ι) (l : List (GraphCode ι'))
    (w₁ : MvPolynomial ι' ℚ) (w : MvPolynomial κ ℚ)
    (hw₁ : (wiringPiece n [p]).1 = MvPolynomial.rename e w₁)
    (hB : MvPolynomial.rename id w₁ + (graphPiece n l).1 = MvPolynomial.rename f' w) :
    ComplexEquiv (graphComplex n (GraphCode.code p :: l.map (GraphCode.map e)) (e ∘ f') w)
      (glueComplex id f' hf' (graphPiece n l).2 hB (wiringComplex n [p] e w₁)) := by
  have hA : MvPolynomial.rename id (wiringPiece n [p]).1 +
      MvPolynomial.rename e (graphPiece n l).1 = MvPolynomial.rename (e ∘ f') w := by
    rw [hw₁, ← MvPolynomial.rename_rename f' e, ← hB, map_add, MvPolynomial.rename_rename,
      MvPolynomial.rename_rename]
    rfl
  have h₁ : (wiringPiece n [p]).Equiv ((wiringPiece n [p]).rename id) := by
    have h := equiv_wiringPiece_map (n := n) (id : ι → ι) [p]
    rwa [show [p].map (PieceCode.map id) = [p] by rw [List.map_singleton, p.map_id]] at h
  obtain ⟨hE, h⟩ := ((complex.Piece.tensorList_append' [p.piece n]
    ((l.map (GraphCode.map e)).map (GraphCode.piece n))).equiv).trans
      (complex.Piece.Equiv.tensor h₁ (equiv_graphPiece_map e l))
  have hw : (graphPiece n (GraphCode.code p :: l.map (GraphCode.map e))).1 =
      MvPolynomial.rename (e ∘ f') w := hE.trans hA
  rw [graphComplex, complex.Piece.restrict_of _ _ w (he.comp hf') hw,
    wiringComplex_of [p] e w₁ he hw₁]
  exact (complexEquiv_restrict_ofEq hE h (e ∘ f') (he.comp hf') w hw hA).trans
    (complexEquiv_glueComplex_of_pushout e id e id f' he Function.injective_id he hf'
      (fun _ => rfl) (fun x => Or.inl ⟨x, rfl⟩) (fun x y hxy => ⟨y, hxy.symm⟩)
      (wiringPiece n [p]).2 (graphPiece n l).2 hw₁ hB hA)

/-- **The circle.**  In a list of factors with wide edges, an arc from a variable to itself, which
occurs in no other factor and is not on the boundary, may be replaced by a circle. -/
theorem complexEquiv_graphComplex_loop (e : ι' → ι) (he : Function.Injective e) {t : ι}
    (ht : ∀ x, x ∉ Set.range e ↔ x = t) (f' : κ → ι') (hf' : Function.Injective f')
    (w : MvPolynomial κ ℚ) (l : List (GraphCode ι'))
    (hw : (graphPiece n l).1 = MvPolynomial.rename f' w) :
    ComplexEquiv
      (graphComplex n (GraphCode.code (PieceCode.arc t t) :: l.map (GraphCode.map e)) (e ∘ f') w)
      (graphComplex n (GraphCode.code PieceCode.circle :: l) f' w) := by
  have hB : MvPolynomial.rename id (0 : MvPolynomial ι' ℚ) + (graphPiece n l).1 =
      MvPolynomial.rename f' w := by
    rw [map_zero, zero_add, hw]
  have h₁ := complexEquiv_graphComplex_cons_glue (n := n) e he f' hf' (PieceCode.arc t t) l 0 w
    (by rw [map_zero]; exact sub_self _) hB
  have h₂ := complexEquiv_graphComplex_cons_glue (n := n) id Function.injective_id f' hf'
    PieceCode.circle l 0 w (map_zero _).symm hB
  have hl : l.map (GraphCode.map id) = l := by
    conv_rhs => rw [← List.map_id l]
    refine List.map_congr_left fun p _ => ?_
    cases p with
    | code p => exact congrArg GraphCode.code p.map_id
    | wide => rfl
  rw [hl] at h₂
  exact (h₁.trans (ComplexEquiv.glueComplex id f' hf' (graphPiece n l).2 hB
    (complexEquiv_wiringComplex_arc_self he ht))).trans h₂.symm

end loop

section contract

variable (Γ : ClosedGraph M) {i j : M}

/-- **Contraction of an arc.**  An arc between two different marks of a closed graph can be
contracted. -/
theorem exists_sameCohomology_of_arc_ne (h : (i, j) ∈ Γ.arcs) (hij : j ≠ i) :
    ∃ Γ' : ClosedGraph {m // m ≠ i}, SameCohomology Γ Γ' ∧ Γ'.wide.length = Γ.wide.length ∧
      Γ'.arcs.length + 1 = Γ.arcs.length := by
  classical
  set rest := Γ.arcs.erase (i, j)
  have hp : Γ.arcs.Perm ((i, j) :: rest) := List.perm_cons_erase h
  have hmem : ∀ p, p ∈ Γ.arcs ↔ p = (i, j) ∨ p ∈ rest := fun p => by
    rw [hp.mem_iff, List.mem_cons]
  let σ : M → {m // m ≠ i} := fun m => if hm : m = i then ⟨j, hij⟩ else ⟨m, hm⟩
  have hσi : σ i = ⟨j, hij⟩ := dif_pos rfl
  have hσ : ∀ m (hm : m ≠ i), σ m = ⟨m, hm⟩ := fun m hm => dif_neg hm
  have hσv : ∀ m : {m // m ≠ i}, σ m = m := fun m => hσ m m.2
  have hσe : ∀ m m', σ m = σ m' → m = m' ∨ (m = i ∧ m' = j) ∨ (m = j ∧ m' = i) := by
    intro m m' e
    by_cases hm : m = i <;> by_cases hm' : m' = i
    · exact Or.inl (hm.trans hm'.symm)
    · rw [hm, hσi, hσ m' hm'] at e
      exact Or.inr (Or.inl ⟨hm, (congrArg Subtype.val e).symm⟩)
    · rw [hm', hσi, hσ m hm] at e
      exact Or.inr (Or.inr ⟨congrArg Subtype.val e, hm'⟩)
    · rw [hσ m hm, hσ m' hm'] at e
      exact Or.inl (congrArg Subtype.val e)
  have hhead : (headMarks Γ.wide Γ.arcs).Perm (i :: headMarks Γ.wide rest) :=
    ((hp.map Prod.fst).append_left _).trans List.perm_middle
  have htail : (tailMarks Γ.wide Γ.arcs).Perm (j :: tailMarks Γ.wide rest) :=
    ((hp.map Prod.snd).append_left _).trans List.perm_middle
  have hnh := List.nodup_cons.1 (hhead.nodup_iff.1 Γ.nodup_headMarks)
  have hnt := List.nodup_cons.1 (htail.nodup_iff.1 Γ.nodup_tailMarks)
  have hmh := fun m => List.mem_cons.1 (hhead.mem_iff.1 (Γ.mem_headMarks m))
  have hmt := fun m => List.mem_cons.1 (htail.mem_iff.1 (Γ.mem_tailMarks m))
  have eh : headMarks (Γ.wide.map fun t => σ ∘ t) (rest.map (Prod.map σ σ)) =
      (headMarks Γ.wide rest).map σ := by
    simp [headMarks, List.flatMap_map, List.map_flatMap, Function.comp_def]
  have et : tailMarks (Γ.wide.map fun t => σ ∘ t) (rest.map (Prod.map σ σ)) =
      (tailMarks Γ.wide rest).map σ := by
    simp [tailMarks, List.flatMap_map, List.map_flatMap, Function.comp_def]
  have hsurj : Function.Surjective σ := fun m => ⟨m, hσv m⟩
  -- the faces, the pieces and the circles are those of the given graph
  have hface : Nat.card (Quot (AlongFace Γ.wide Γ.arcs)) =
      Nat.card (Quot (AlongFace (Γ.wide.map fun t => σ ∘ t) (rest.map (Prod.map σ σ)))) := by
    refine natCard_quot_eq_of_surjective (Prod.map σ id)
      (hsurj.prodMap Function.surjective_id) ?_ ?_ ?_
    · rintro ⟨x, b⟩ ⟨y, c⟩ (⟨rfl, hxy⟩ | ⟨t, ht, hxy⟩)
      · rcases (hmem _).1 hxy with e | e
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          show Relation.EqvGen _ (σ x, b) (σ y, b)
          rw [hσi, hσ x hij]
          exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, List.mem_map.2 ⟨_, e, rfl⟩⟩)
      · refine Relation.EqvGen.rel _ _ (Or.inr ⟨σ ∘ t, List.mem_map.2 ⟨t, ht, rfl⟩, ?_⟩)
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp
    · rintro ⟨x, b⟩ ⟨y, c⟩ e
      obtain ⟨e1, rfl⟩ := Prod.mk.inj e
      rcases hσe x y e1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, h⟩))
      · exact Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, h⟩)
    · rintro ⟨x, b⟩ ⟨y, c⟩ (⟨rfl, hxy⟩ | ⟨t, ht, hxy⟩)
      · obtain ⟨⟨y', x'⟩, hp', e⟩ := List.mem_map.1 hxy
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ⟨(x', b), (y', b), rfl, rfl,
          Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, (hmem _).2 (Or.inr hp')⟩)⟩
      · obtain ⟨t, hw, rfl⟩ := List.mem_map.1 ht
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨(t 3, true), (t 0, true), h1.symm, h2.symm, Relation.EqvGen.rel _ _
            (Or.inr ⟨t, hw, Or.inl ⟨rfl, rfl⟩⟩)⟩
        · exact ⟨(t 2, false), (t 1, false), h1.symm, h2.symm, Relation.EqvGen.rel _ _
            (Or.inr ⟨t, hw, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)⟩
        · exact ⟨(t 0, false), (t 1, true), h1.symm, h2.symm, Relation.EqvGen.rel _ _
            (Or.inr ⟨t, hw, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)⟩
        · exact ⟨(t 3, false), (t 2, true), h1.symm, h2.symm, Relation.EqvGen.rel _ _
            (Or.inr ⟨t, hw, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩)⟩
  have hpiece : Nat.card (Quot (OnPiece Γ.wide Γ.arcs)) =
      Nat.card (Quot (OnPiece (Γ.wide.map fun t => σ ∘ t) (rest.map (Prod.map σ σ)))) := by
    refine natCard_quot_eq_of_surjective σ hsurj ?_ ?_ ?_
    · rintro x y (hxy | ⟨t, ht, a, b, rfl, rfl⟩)
      · rcases (hmem _).1 hxy with e | e
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          rw [hσi, hσ x hij]
          exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel _ _ (Or.inl (List.mem_map.2 ⟨_, e, rfl⟩))
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨σ ∘ t, List.mem_map.2 ⟨t, ht, rfl⟩, a, b, rfl, rfl⟩)
    · intro x y e
      rcases hσe x y e with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl h))
      · exact Relation.EqvGen.rel _ _ (Or.inl h)
    · rintro x y (hxy | ⟨t, ht, a, b, rfl, rfl⟩)
      · obtain ⟨⟨y', x'⟩, hp', e⟩ := List.mem_map.1 hxy
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ⟨x', y', rfl, rfl, Relation.EqvGen.rel _ _ (Or.inl ((hmem _).2 (Or.inr hp')))⟩
      · obtain ⟨t, hw, rfl⟩ := List.mem_map.1 ht
        exact ⟨t a, t b, rfl, rfl, Relation.EqvGen.rel _ _ (Or.inr ⟨t, hw, a, b, rfl, rfl⟩)⟩
  let Γ' : ClosedGraph {m // m ≠ i} :=
    ClosedGraph.mk (Γ.wide.map fun t => σ ∘ t) (rest.map (Prod.map σ σ)) Γ.loops
      (by
        rw [eh]
        refine hnh.2.map_on fun x hx y hy e => ?_
        rcases hσe x y e with e | ⟨e, -⟩ | ⟨-, e⟩
        · exact e
        · exact absurd (e ▸ hx) hnh.1
        · exact absurd (e ▸ hy) hnh.1)
      (fun m => by
        rw [eh]
        exact List.mem_map.2 ⟨m, (hmh m).resolve_left m.2, hσv m⟩)
      (by
        rw [et]
        refine hnt.2.map_on fun x hx y hy e => ?_
        rcases hσe x y e with e | ⟨-, e⟩ | ⟨e, -⟩
        · exact e
        · exact absurd (e ▸ hy) hnt.1
        · exact absurd (e ▸ hx) hnt.1)
      (fun m => by
        rw [et]
        by_cases hm : m.1 = j
        · exact List.mem_map.2 ⟨i, (hmt i).resolve_left hij.symm, hσi.trans (Subtype.ext hm.symm)⟩
        · exact List.mem_map.2 ⟨m, (hmt m).resolve_left hm, hσv m⟩)
      (by
        unfold IsPlanar
        rw [← hface, ← hpiece, List.length_map]
        exact Γ.isPlanar)
  have hfollow : Γ.parity = Γ'.parity := by
    refine congrArg (· + Γ.loops) (natCard_quot_eq_of_surjective σ hsurj ?_ ?_ ?_)
    · rintro x y (hxy | ⟨t, ht, hxy⟩)
      · rcases (hmem _).1 hxy with e | e
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          rw [hσi, hσ x hij]
          exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel _ _ (Or.inl (List.mem_map.2 ⟨_, e, rfl⟩))
      · refine Relation.EqvGen.rel _ _ (Or.inr ⟨σ ∘ t, List.mem_map.2 ⟨t, ht, rfl⟩, ?_⟩)
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]
    · intro x y e
      rcases hσe x y e with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl h))
      · exact Relation.EqvGen.rel _ _ (Or.inl h)
    · rintro x y (hxy | ⟨t, ht, hxy⟩)
      · obtain ⟨⟨y', x'⟩, hp', e⟩ := List.mem_map.1 hxy
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ⟨x', y', rfl, rfl, Relation.EqvGen.rel _ _ (Or.inl ((hmem _).2 (Or.inr hp')))⟩
      · obtain ⟨t, hw, rfl⟩ := List.mem_map.1 ht
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨t 3, t 0, h1, h2, Relation.EqvGen.rel _ _ (Or.inr ⟨t, hw, Or.inl ⟨rfl, rfl⟩⟩)⟩
        · exact ⟨t 2, t 1, h1, h2, Relation.EqvGen.rel _ _ (Or.inr ⟨t, hw, Or.inr ⟨rfl, rfl⟩⟩)⟩
  refine ⟨Γ', sameCohomology_of_complexEquiv hfollow fun n => ?_, List.length_map _, ?_⟩
  · set l : List (GraphCode M) :=
      Γ.wide.map (fun t => GraphCode.wide (t 0) (t 1) (t 2) (t 3)) ++
        (rest.map (fun a => GraphCode.code (PieceCode.arc a.2 a.1)) ++
          List.replicate Γ.loops (GraphCode.code PieceCode.circle)) with hl
    have hc : Γ.graphCodes.Perm (GraphCode.code (PieceCode.arc j i) :: l) := by
      have e : Γ.graphCodes = Γ.wide.map (fun t => GraphCode.wide (t 0) (t 1) (t 2) (t 3)) ++
          (Γ.arcs.map (fun a => GraphCode.code (PieceCode.arc a.2 a.1)) ++
            List.replicate Γ.loops (GraphCode.code PieceCode.circle)) := by
        simp [ClosedGraph.graphCodes, ClosedGraph.arcCodes, Function.comp_def]
      rw [e]
      exact ((((hp.map _).append_right _).append_left _)).trans List.perm_middle
    have hpot := (graphPiece_fst_of_perm (n := n) hc).symm.trans (Γ.graphPiece_graphCodes_fst n)
    have key := complexEquiv_graphComplex_contract (n := n) (Subtype.val : {m // m ≠ i} → M)
      Subtype.val_injective (fun x => by simp) hij σ hσv (by rw [hσi, hσ j hij])
      (Empty.elim : Empty → {m // m ≠ i}) (Function.injective_of_subsingleton _) 0 l
      (hpot.trans (map_zero _).symm)
    rw [show (Subtype.val : {m // m ≠ i} → M) ∘ Empty.elim = Empty.elim from
      funext fun x => x.elim] at key
    have e' : l.map (GraphCode.map σ) = Γ'.graphCodes := by
      simp [hl, Γ', ClosedGraph.graphCodes, ClosedGraph.arcCodes, GraphCode.map, PieceCode.map,
        Function.comp_def]
    rw [← e']
    exact (complexEquiv_graphComplex_of_perm hc _ 0).trans key
  · rw [hp.length_eq]
    exact congrArg (· + 1) (List.length_map _)

/-- **Removal of a mark from a loop.**  An arc from a mark of a closed graph to itself may be
replaced by a loop without marks. -/
theorem exists_sameCohomology_of_arc_self (h : (i, i) ∈ Γ.arcs) :
    ∃ Γ' : ClosedGraph {m // m ≠ i}, SameCohomology Γ Γ' ∧ Γ'.wide.length = Γ.wide.length ∧
      Γ'.arcs.length + 1 = Γ.arcs.length := by
  classical
  have : Finite M := Γ.finite
  set rest := Γ.arcs.erase (i, i)
  have hp : Γ.arcs.Perm ((i, i) :: rest) := List.perm_cons_erase h
  have hmem : ∀ p, p ∈ Γ.arcs ↔ p = (i, i) ∨ p ∈ rest := fun p => by
    rw [hp.mem_iff, List.mem_cons]
  have hhead : (headMarks Γ.wide Γ.arcs).Perm (i :: headMarks Γ.wide rest) :=
    ((hp.map Prod.fst).append_left _).trans List.perm_middle
  have htail : (tailMarks Γ.wide Γ.arcs).Perm (i :: tailMarks Γ.wide rest) :=
    ((hp.map Prod.snd).append_left _).trans List.perm_middle
  have hnh := List.nodup_cons.1 (hhead.nodup_iff.1 Γ.nodup_headMarks)
  have hnt := List.nodup_cons.1 (htail.nodup_iff.1 Γ.nodup_tailMarks)
  have hmh := fun m => List.mem_cons.1 (hhead.mem_iff.1 (Γ.mem_headMarks m))
  have hmt := fun m => List.mem_cons.1 (htail.mem_iff.1 (Γ.mem_tailMarks m))
  let v : {m // m ≠ i} → M := Subtype.val
  obtain ⟨W, hW⟩ : Γ.wide ∈ Set.range (List.map fun (t : Fin 4 → {m // m ≠ i}) => v ∘ t) := by
    rw [Set.range_list_map]
    refine fun t ht => ⟨fun a => ⟨t a, fun e => ?_⟩, rfl⟩
    fin_cases a
    · exact hnh.1 (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, ht, by simp [← e]⟩))
    · exact hnh.1 (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, ht, by simp [← e]⟩))
    · exact hnt.1 (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, ht, by simp [← e]⟩))
    · exact hnt.1 (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, ht, by simp [← e]⟩))
  obtain ⟨A, hA⟩ : rest ∈ Set.range (List.map (Prod.map v v)) := by
    rw [Set.range_list_map]
    exact fun p hp' => ⟨(⟨p.1, fun e => hnh.1 (List.mem_append_right _
      (List.mem_map.2 ⟨p, hp', e⟩))⟩, ⟨p.2, fun e => hnt.1 (List.mem_append_right _
      (List.mem_map.2 ⟨p, hp', e⟩))⟩), rfl⟩
  have eh : (headMarks W A).map v = headMarks Γ.wide rest := by
    rw [← hW, ← hA]
    simp [headMarks, List.flatMap_map, List.map_flatMap, Function.comp_def]
  have et : (tailMarks W A).map v = tailMarks Γ.wide rest := by
    rw [← hW, ← hA]
    simp [tailMarks, List.flatMap_map, List.map_flatMap, Function.comp_def]
  have hplanar : IsPlanar W A := by
    rw [← isPlanar_map_iff Subtype.val_injective W A]
    have hface : Nat.card (Quot (AlongFace Γ.wide Γ.arcs)) =
        Nat.card (Quot (AlongFace Γ.wide rest)) :=
      natCard_quot_eq_of_surjective id Function.surjective_id
        (by
          rintro ⟨x, b⟩ ⟨y, c⟩ (⟨rfl, hxy⟩ | ht)
          · rcases (hmem _).1 hxy with e | e
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
              exact Relation.EqvGen.refl _
            · exact Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, e⟩)
          · exact Relation.EqvGen.rel _ _ (Or.inr ht))
        (fun x y (e : x = y) => e ▸ Relation.EqvGen.refl _)
        (fun x y hxy => ⟨x, y, rfl, rfl, Relation.EqvGen.rel _ _
          (hxy.imp (And.imp_right fun e => (hmem _).2 (Or.inr e)) id)⟩)
    have hpiece : Nat.card (Quot (OnPiece Γ.wide Γ.arcs)) =
        Nat.card (Quot (OnPiece Γ.wide rest)) :=
      natCard_quot_eq_of_surjective id Function.surjective_id
        (by
          rintro x y (hxy | ht)
          · rcases (hmem _).1 hxy with e | e
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
              exact Relation.EqvGen.refl _
            · exact Relation.EqvGen.rel _ _ (Or.inl e)
          · exact Relation.EqvGen.rel _ _ (Or.inr ht))
        (fun x y (e : x = y) => e ▸ Relation.EqvGen.refl _)
        (fun x y hxy => ⟨x, y, rfl, rfl, Relation.EqvGen.rel _ _
          (hxy.imp (fun e => (hmem _).2 (Or.inr e)) id)⟩)
    have hΓ := Γ.isPlanar
    unfold IsPlanar at hΓ
    rw [hface, hpiece] at hΓ
    rwa [show (W.map fun t => Subtype.val ∘ t) = Γ.wide from hW,
      show A.map (Prod.map Subtype.val Subtype.val) = rest from hA]
  let Γ' : ClosedGraph {m // m ≠ i} := ClosedGraph.mk W A (Γ.loops + 1)
    (List.Nodup.of_map v (eh ▸ hnh.2))
    (fun m => (List.mem_map_of_injective Subtype.val_injective).1
      (eh ▸ (hmh m).resolve_left m.2))
    (List.Nodup.of_map v (et ▸ hnt.2))
    (fun m => (List.mem_map_of_injective Subtype.val_injective).1
      (et ▸ (hmt m).resolve_left m.2)) hplanar
  have hfollow : Γ.parity = Γ'.parity := by
    have key : Nat.card (Quot Γ.Follows) = Nat.card (Quot Γ'.Follows) +
        Nat.card {m : M // m ∉ Set.range v} := by
      refine natCard_quot_eq_add_of_injective v Subtype.val_injective ?_ ?_
      · rintro x y (hxy | ⟨t, ht, hxy⟩)
        · exact Or.inl ((hmem _).2 (Or.inr (hA ▸ List.mem_map.2 ⟨_, hxy, rfl⟩)))
        · refine Or.inr ⟨v ∘ t, hW ▸ List.mem_map.2 ⟨t, ht, rfl⟩, ?_⟩
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]
      · rintro x y (hxy | ⟨t, ht, hxy⟩)
        · rcases (hmem _).1 hxy with e | e
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
            exact Or.inl rfl
          · rw [← hA] at e
            obtain ⟨p, hp', e⟩ := List.mem_map.1 e
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
            exact Or.inr ⟨p.2, p.1, rfl, rfl, Or.inl hp'⟩
        · rw [← hW] at ht
          obtain ⟨t, hw, rfl⟩ := List.mem_map.1 ht
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨t 3, t 0, rfl, rfl, Or.inr ⟨t, hw, Or.inl ⟨rfl, rfl⟩⟩⟩
          · exact Or.inr ⟨t 2, t 1, rfl, rfl, Or.inr ⟨t, hw, Or.inr ⟨rfl, rfl⟩⟩⟩
    have hone : Nat.card {m : M // m ∉ Set.range v} = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      refine ⟨⟨i, fun ⟨m, hm⟩ => m.2 hm⟩, fun m => Subtype.ext ?_⟩
      by_contra hm
      exact m.2 ⟨⟨m, hm⟩, rfl⟩
    show Nat.card (Quot Γ.Follows) + Γ.loops = Nat.card (Quot Γ'.Follows) + (Γ.loops + 1)
    omega
  refine ⟨Γ', sameCohomology_of_complexEquiv hfollow fun n => ?_, ?_, ?_⟩
  · set l : List (GraphCode {m // m ≠ i}) :=
      W.map (fun t => GraphCode.wide (t 0) (t 1) (t 2) (t 3)) ++
        (A.map (fun a => GraphCode.code (PieceCode.arc a.2 a.1)) ++
          List.replicate Γ.loops (GraphCode.code PieceCode.circle)) with hl
    have hc : Γ.graphCodes.Perm
        (GraphCode.code (PieceCode.arc i i) :: l.map (GraphCode.map v)) := by
      have e : Γ.graphCodes = Γ.wide.map (fun t => GraphCode.wide (t 0) (t 1) (t 2) (t 3)) ++
          (Γ.arcs.map (fun a => GraphCode.code (PieceCode.arc a.2 a.1)) ++
            List.replicate Γ.loops (GraphCode.code PieceCode.circle)) := by
        simp [ClosedGraph.graphCodes, ClosedGraph.arcCodes, Function.comp_def]
      have e' : l.map (GraphCode.map v) =
          Γ.wide.map (fun t => GraphCode.wide (t 0) (t 1) (t 2) (t 3)) ++
          (rest.map (fun a => GraphCode.code (PieceCode.arc a.2 a.1)) ++
            List.replicate Γ.loops (GraphCode.code PieceCode.circle)) := by
        rw [← hW, ← hA]
        simp [hl, GraphCode.map, PieceCode.map, Function.comp_def]
      rw [e, e']
      exact ((((hp.map _).append_right _).append_left _)).trans List.perm_middle
    have hc' : (GraphCode.code PieceCode.circle :: l).Perm Γ'.graphCodes := by
      have e : Γ'.graphCodes = W.map (fun t => GraphCode.wide (t 0) (t 1) (t 2) (t 3)) ++
          (A.map (fun a => GraphCode.code (PieceCode.arc a.2 a.1)) ++
            (GraphCode.code PieceCode.circle ::
              List.replicate Γ.loops (GraphCode.code PieceCode.circle))) := by
        simp [Γ', ClosedGraph.graphCodes, ClosedGraph.arcCodes, Function.comp_def,
          List.replicate_succ]
      rw [e]
      exact List.perm_middle.symm.trans (List.perm_middle.symm.append_left _)
    have hpot : (graphPiece n l).1 = MvPolynomial.rename Empty.elim 0 := by
      have h₀ : (GraphCode.code PieceCode.circle : GraphCode {m // m ≠ i}).potential n = 0 := rfl
      rw [map_zero, ← Γ'.graphPiece_graphCodes_fst n, ← graphPiece_fst_of_perm hc',
        graphPiece_cons_fst, h₀, zero_add]
    have key := complexEquiv_graphComplex_loop (n := n) v Subtype.val_injective (t := i)
      (fun x => by simp [v]) (Empty.elim : Empty → {m // m ≠ i})
      (Function.injective_of_subsingleton _) 0 l hpot
    rw [show v ∘ Empty.elim = Empty.elim from funext fun x => x.elim] at key
    exact ((complexEquiv_graphComplex_of_perm hc _ 0).trans key).trans
      (complexEquiv_graphComplex_of_perm hc' _ 0)
  · rw [← hW]
    exact (List.length_map _).symm
  · rw [hp.length_eq, ← hA]
    exact congrArg (· + 1) (List.length_map _).symm

end contract

/-- **Closed graphs without arcs.**  Every closed graph has the parity and the cohomology of a
closed graph with as many wide edges and without arcs. -/
theorem exists_sameCohomology_arcs_eq_nil (Γ : ClosedGraph M) :
    ∃ (M' : Type) (Γ' : ClosedGraph M'),
      SameCohomology Γ Γ' ∧ Γ'.wide.length = Γ.wide.length ∧ Γ'.arcs = [] := by
  induction h : Γ.arcs.length generalizing M with
  | zero =>
    exact ⟨M, Γ, ⟨rfl, fun _ _ _ => ⟨LinearEquiv.refl _ _⟩⟩, rfl, List.length_eq_zero_iff.1 h⟩
  | succ k ih =>
    obtain ⟨⟨i, j⟩, hij⟩ := List.length_pos_iff_exists_mem.1 (h ▸ k.succ_pos : 0 < Γ.arcs.length)
    obtain ⟨Γ₁, h₁, hw₁, ha₁⟩ : ∃ Γ₁ : ClosedGraph {m // m ≠ i}, SameCohomology Γ Γ₁ ∧
        Γ₁.wide.length = Γ.wide.length ∧ Γ₁.arcs.length + 1 = Γ.arcs.length := by
      by_cases e : j = i
      · exact exists_sameCohomology_of_arc_self Γ (e ▸ hij)
      · exact exists_sameCohomology_of_arc_ne Γ hij e
    obtain ⟨M', Γ', h', hw', ha'⟩ := ih Γ₁ (by omega)
    exact ⟨M', Γ', h₁.trans h', hw'.trans hw₁, ha'⟩

end Checks.KhovanovRozansky
