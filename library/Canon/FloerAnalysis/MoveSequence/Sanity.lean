/-
Tests for diagrams joined by admissible moves.
-/
import Canon.FloerAnalysis.MoveSequence
import Canon.FloerAnalysis.Moves.Sanity
import Canon.Lemmas.FloerAnalysis.CLS.Bridge
import Canon.Lemmas.FloerAnalysis.Diagram.GenusOne
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.AdmissibleAll
import Canon.Lemmas.HomologySphere.ThreeSphere

/-!
# Tests for `AreJoinedByAdmissibleMoves`

* Properties: it is reflexive exactly on the admissible diagrams, both ends are admissible, it is
  transitive, symmetric and contains each single move between admissible diagrams; it keeps
  the number of basepoints and the number of further points.
* The condition: with none it is connection by pointed moves, and it grows with the condition.
  In a manifold, for a Spin^c structure with torsion Chern class the sequences of the default
  condition run through strongly admissible diagrams, and so they do in the three-sphere for
  every structure.
* Example: the doubly pointed diagram of genus one of the unknot in the three-sphere is
  admissible and is joined to the diagram with its upper circle translated.
* Non-examples: the same diagram is not joined to itself with the second basepoint forgotten;
  the diagram of two parallel circles of the torus is isotopic to an admissible one and is
  joined neither to nor from it, since every diagram in a sequence must be admissible.
-/

namespace FloerAnalysis.MoveSequenceSanity

open scoped Manifold ContDiff Real Topology
open Set PointedDiagram

variable {D D' D'' : PointedDiagram} {z : Set D.Surface} {z' : Set D'.Surface}
  {z'' : Set D''.Surface}

/-! ### Properties -/

/-- A diagram is joined to itself exactly when it is admissible. -/
theorem areJoined_self_iff : D.AreJoinedByAdmissibleMoves z D z ↔ D.IsAdmissible :=
  ⟨fun h => h.1, fun h => ⟨h, Relation.ReflTransGen.refl⟩⟩

/-- The last diagram of a sequence is admissible. -/
theorem isAdmissible_right (h : D.AreJoinedByAdmissibleMoves z D' z') : D'.IsAdmissible := by
  obtain ⟨hD, hc⟩ := h
  exact Relation.ReflTransGen.rec
    (motive := fun (P : Σ E : PointedDiagram, Set E.Surface) _ => P.1.IsAdmissible)
    hD (fun _ hstep _ => hstep.2) hc

/-- Sequences compose. -/
theorem areJoined_trans (h : D.AreJoinedByAdmissibleMoves z D' z')
    (h' : D'.AreJoinedByAdmissibleMoves z' D'' z'') :
    D.AreJoinedByAdmissibleMoves z D'' z'' :=
  ⟨h.1, h.2.trans h'.2⟩

/-- One move between two admissible diagrams joins them. -/
theorem areJoined_of_isMove (h : D.IsMove z D' z') (hD : D.IsAdmissible)
    (hD' : D'.IsAdmissible) : D.AreJoinedByAdmissibleMoves z D' z' :=
  ⟨hD, Relation.ReflTransGen.single ⟨h, hD'⟩⟩

/-- A sequence may be run backwards, every move being undone by a move. -/
theorem areJoined_symm (h : D.AreJoinedByAdmissibleMoves z D' z') :
    D'.AreJoinedByAdmissibleMoves z' D z := by
  obtain ⟨hD, hc⟩ := h
  exact (Relation.ReflTransGen.rec
    (motive := fun (P : Σ E : PointedDiagram, Set E.Surface) _ =>
      P.1.AreJoinedByAdmissibleMoves P.2 D z ∧ P.1.IsAdmissible)
    ⟨⟨hD, Relation.ReflTransGen.refl⟩, hD⟩
    (fun _ hstep ih =>
      ⟨areJoined_trans (areJoined_of_isMove (IsMove.symm _ _ _ _ hstep.1) hstep.2 ih.2) ih.1,
        hstep.2⟩) hc).1

/-- A property that passes along every move between two admissible diagrams passes along a
sequence, as each diagram in it is admissible. -/
theorem areJoined_induction (P : (E : PointedDiagram) → Set E.Surface → Prop) (h0 : P D z)
    (hmove : ∀ (A : PointedDiagram) (a : Set A.Surface) (B : PointedDiagram) (b : Set B.Surface),
      A.IsAdmissible → B.IsAdmissible → A.IsMove a B b → P A a → P B b)
    (h : D.AreJoinedByAdmissibleMoves z D' z') : P D' z' :=
  (Relation.ReflTransGen.rec
    (motive := fun (Q : Σ E : PointedDiagram, Set E.Surface) _ => Q.1.IsAdmissible ∧ P Q.1 Q.2)
    ⟨h.1, h0⟩ (fun {A B} _ hstep ih =>
      ⟨hstep.2, hmove A.1 A.2 B.1 B.2 ih.1 hstep.2 hstep.1 ih.2⟩) h.2).2

/-- An injective map that carries the basepoints to the basepoints keeps their number. -/
theorem k_eq_of_image {f : D.Surface → D'.Surface} (hf : InjOn f (range D.w))
    (h : f '' range D.w = range D'.w) : D.k = D'.k := by
  have h1 := hf.ncard_image
  rw [h, ncard_range_of_injective D.w_injective, ncard_range_of_injective D'.w_injective,
    Nat.card_fin, Nat.card_fin] at h1
  exact h1.symm

/-- A move keeps the number of basepoints and of further points. -/
theorem isMove_card (h : D.IsMove z D' z') : D.k = D'.k ∧ z.ncard = z'.ncard := by
  have key : ∀ (A : PointedDiagram) (a : Set A.Surface) (B : PointedDiagram) (b : Set B.Surface),
      A.IsStabilisation a B b → A.k = B.k ∧ a.ncard = b.ncard := by
    rintro A a B b ⟨p, i, j, c, f, hp, -, hsrc, -, -, -, -, -, -, hw, hb⟩
    have hsub : range A.w ∪ a ⊆ f.source := fun x hx => by
      rw [hsrc]
      intro hxp
      rw [mem_singleton_iff] at hxp
      subst hxp
      rcases hx with hx | hx
      · exact hp (Or.inl (Or.inr hx))
      · exact hp (Or.inr hx)
    refine ⟨k_eq_of_image (f.injOn.mono (subset_union_left.trans hsub)) hw, ?_⟩
    rw [← hb]
    exact ((f.injOn.mono (subset_union_right.trans hsub)).ncard_image).symm
  rcases h with ⟨e, he, hz⟩ | ⟨e, hw, hz, -⟩ | ⟨e, hw, hz, -⟩ | h | h
  · exact ⟨k_eq_of_image e.injective.injOn he.2.2.2,
      hz ▸ (e.injective.injOn.ncard_image).symm⟩
  · exact ⟨k_eq_of_image e.injective.injOn hw,
      hz ▸ (e.injective.injOn.ncard_image).symm⟩
  · exact ⟨k_eq_of_image e.injective.injOn hw,
      hz ▸ (e.injective.injOn.ncard_image).symm⟩
  · exact key _ _ _ _ h
  · exact ⟨(key _ _ _ _ h).1.symm, (key _ _ _ _ h).2.symm⟩

/-- A sequence of moves keeps the number of basepoints and of further points. -/
theorem areJoined_card (h : D.AreJoinedByAdmissibleMoves z D' z') :
    D.k = D'.k ∧ z.ncard = z'.ncard := by
  refine Relation.ReflTransGen.rec
    (motive := fun (P : Σ E : PointedDiagram, Set E.Surface) _ =>
      D.k = P.1.k ∧ z.ncard = P.2.ncard)
    ⟨rfl, rfl⟩ (fun _ hstep ih => ?_) h.2
  exact ⟨ih.1.trans (isMove_card hstep.1).1, ih.2.trans (isMove_card hstep.1).2⟩

/-! ### Diagrams of genus one -/

section Models

open GenusOneDiagrams TorusCircles TorusCross

/-- Example: the diagram of the unknot is an admissible doubly pointed diagram of it, so the
hypotheses of the theorem on moves hold for a real knot. -/
theorem isKnotDiagramOf_crossDiagram :
    (crossDiagram π exp_pi_ne_one).IsKnotDiagramOf (Manifold.sphereOrientation 3)
      (fun _ => secondPoint) Knot.cliffordUnknot :=
  isKnotDiagramOf_cliffordDiagram

/-- Example: the diagram of the unknot is joined to the one with the translated circle. -/
theorem areJoined_crossDiagram :
    (crossDiagram π exp_pi_ne_one).AreJoinedByAdmissibleMoves {secondPoint}
      (crossDiagram (3 * π / 4) exp_three_quarters_ne_one) {secondPoint} :=
  areJoined_of_isMove (Or.inr (Or.inl isIsotopic_crossDiagram)) (isAdmissible_crossDiagram _ _)
    (isAdmissible_crossDiagram _ _)

/-- Non-example: the second basepoint cannot be forgotten on the way. -/
theorem not_areJoined_forget :
    ¬ (crossDiagram π exp_pi_ne_one).AreJoinedByAdmissibleMoves {secondPoint}
      (crossDiagram π exp_pi_ne_one) ∅ := fun h => by
  have h' := (areJoined_card h).2
  rw [ncard_singleton, ncard_empty] at h'
  exact one_ne_zero h'

/-- Non-example: the admissible diagram is isotopic to the parallel one but is not joined to it,
since the end of a sequence must be admissible. -/
theorem not_areJoined_bigonDiagram :
    bigonDiagram.IsMove ∅ parallelDiagram ∅ ∧
      ¬ bigonDiagram.AreJoinedByAdmissibleMoves ∅ parallelDiagram ∅ :=
  ⟨Or.inr (Or.inl isIsotopic_bigonDiagram),
    fun h => not_isAdmissible_parallelDiagram (isAdmissible_right h)⟩

/-- Non-example: the parallel diagram starts no sequence, not even the empty one. -/
theorem not_areJoined_parallelDiagram :
    ¬ parallelDiagram.AreJoinedByAdmissibleMoves ∅ parallelDiagram ∅ := fun h =>
  not_isAdmissible_parallelDiagram h.1

end Models

/-! ### The admissibility condition -/

section Condition

open GenusOneDiagrams TorusCircles TorusCross

/-- Being joined means that a finite sequence of moves exists all of whose stages, the first and
the last included, satisfy the condition; for strong admissibility this is the sequence of
Proposition 7.2. -/
theorem areJoined_iff_exists_stages (p : PointedDiagram → Prop) :
    D.AreJoinedByAdmissibleMoves z D' z' p ↔
      ∃ (n : ℕ) (c : ℕ → Σ E : PointedDiagram, Set E.Surface),
        c 0 = ⟨D, z⟩ ∧ c n = ⟨D', z'⟩ ∧ (∀ i ≤ n, p (c i).1) ∧
          ∀ i < n, IsMove (c i).1 (c i).2 (c (i + 1)).1 (c (i + 1)).2 := by
  constructor
  · rintro ⟨hD, hc⟩
    exact Relation.ReflTransGen.rec
      (motive := fun (Q : Σ E : PointedDiagram, Set E.Surface) _ =>
        ∃ (n : ℕ) (c : ℕ → Σ E : PointedDiagram, Set E.Surface),
          c 0 = ⟨D, z⟩ ∧ c n = Q ∧ (∀ i ≤ n, p (c i).1) ∧
            ∀ i < n, IsMove (c i).1 (c i).2 (c (i + 1)).1 (c (i + 1)).2)
      ⟨0, fun _ => ⟨D, z⟩, rfl, rfl, fun _ _ => hD, fun _ h => absurd h (by omega)⟩
      (fun {A B} _ hstep ih => by
        obtain ⟨n, c, h0, hn, hP, hm⟩ := ih
        refine ⟨n + 1, fun i => if i ≤ n then c i else B, ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
        · simp [h0]
        · simp
        · by_cases h : i ≤ n
          · beta_reduce; rw [if_pos h]; exact hP i h
          · beta_reduce; rw [if_neg h]; exact hstep.2
        · rcases Nat.lt_or_ge i n with h | h
          · beta_reduce; rw [if_pos (show i ≤ n by omega), if_pos (show i + 1 ≤ n by omega)]
            exact hm i h
          · obtain rfl : i = n := by omega
            beta_reduce; rw [if_pos le_rfl, if_neg (show ¬ i + 1 ≤ i by omega), hn]
            exact hstep.1) hc
  · rintro ⟨n, c, h0, hn, hP, hm⟩
    refine ⟨?_, ?_⟩
    · have h := hP 0 (Nat.zero_le n)
      rw [h0] at h
      exact h
    · have key : ∀ i ≤ n, Relation.ReflTransGen
          (fun A B : Σ E : PointedDiagram, Set E.Surface =>
            IsMove A.1 A.2 B.1 B.2 ∧ p B.1) ⟨D, z⟩ (c i) := by
        intro i
        induction i with
        | zero => intro _; rw [h0]
        | succ i ih =>
          intro hi
          exact (ih (by omega)).tail ⟨hm i (by omega), hP (i + 1) hi⟩
      exact hn ▸ key n le_rfl

/-- A weaker condition allows every sequence that a stronger one allows. -/
theorem areJoined_mono {p q : PointedDiagram → Prop} (hpq : ∀ E, p E → q E)
    (h : D.AreJoinedByAdmissibleMoves z D' z' p) : D.AreJoinedByAdmissibleMoves z D' z' q :=
  ⟨hpq _ h.1, Relation.ReflTransGen.mono (fun _ _ hs => ⟨hs.1, hpq _ hs.2⟩) _ _ h.2⟩

/-- With no condition the relation is connection by pointed moves. -/
theorem areJoined_true_iff :
    D.AreJoinedByAdmissibleMoves z D' z' (fun _ => True) ↔
      Relation.ReflTransGen
        (fun P Q : Σ E : PointedDiagram, Set E.Surface => IsMove P.1 P.2 Q.1 Q.2)
        ⟨D, z⟩ ⟨D', z'⟩ :=
  ⟨fun h => Relation.ReflTransGen.mono (fun _ _ hs => hs.1) _ _ h.2,
    fun h => ⟨trivial, Relation.ReflTransGen.mono (fun _ _ hs => ⟨hs, trivial⟩) _ _ h⟩⟩

/-- Example and non-example: the parallel diagram can be reached from the admissible one by
pointed moves, though not through admissible diagrams. -/
theorem areJoined_true_bigonDiagram :
    bigonDiagram.AreJoinedByAdmissibleMoves ∅ parallelDiagram ∅ (fun _ => True) ∧
      ¬ bigonDiagram.AreJoinedByAdmissibleMoves ∅ parallelDiagram ∅ :=
  ⟨⟨trivial, Relation.ReflTransGen.single ⟨not_areJoined_bigonDiagram.1, trivial⟩⟩,
    not_areJoined_bigonDiagram.2⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- Every picture of the diagram as a singly pointed diagram of `(M, o)` is strongly admissible
for `s`. -/
def IsStronglyAdmissibleIn (o : Manifold.Orientation (𝓡 3) M)
    (s : Manifold.VectorFieldClass (𝓡 3) M) (E : PointedDiagram) : Prop :=
  ∀ (H₁ H₂ : Set M) (ι : E.Surface → M) (m : Fin E.k), (∀ m', m' = m) →
    HeegaardFloer.IsComplexHeegaardDiagram o E.genus E.k H₁ H₂
      (fun i => ι ∘ E.lower (Fin.cast E.genus_add_k_sub_one i))
      (fun i => ι ∘ E.upper (Fin.cast E.genus_add_k_sub_one i)) (ι ∘ E.w) ι →
    HeegaardFloer.IsStronglyAdmissible o H₁ H₂ (fun i => ι ∘ E.lower i) (fun i => ι ∘ E.upper i)
      (ι (E.w m)) s

/-- For a class with torsion first Chern class the sequences of the default condition run through
strongly admissible diagrams: they are sequences of the condition of Proposition 7.2. -/
theorem areJoined_stronglyAdmissible_of_torsion {o : Manifold.Orientation (𝓡 3) M}
    {s : Manifold.VectorFieldClass (𝓡 3) M}
    (ht : ∀ (g : ℕ) (H₁ H₂ : Set M) (α β : Fin g → Circle → M) (φ : M → ℤ) (a : ℤ),
      HeegaardFloer.HasChernPairing o H₁ H₂ α β φ s a → a = 0)
    (h : D.AreJoinedByAdmissibleMoves z D' z') :
    D.AreJoinedByAdmissibleMoves z D' z' (IsStronglyAdmissibleIn o s) := by
  refine areJoined_mono (fun E hE H₁ H₂ ι m hm hι => ?_) h
  have hb : ι '' range E.w = {ι (E.w m)} := by
    ext y
    constructor
    · rintro ⟨_, ⟨m', rfl⟩, rfl⟩
      rw [hm m']
      rfl
    · rintro rfl
      exact ⟨_, ⟨m, rfl⟩, rfl⟩
  have key := (Manifold3.isAdmissibleDiagram_image_iff hι.complexStructure.isEmbedding
    (S := univ) (b := range E.w) (α := E.lower) (β := E.upper)).2 hE
  rw [image_univ, hι.complexStructure.range_eq, hb] at key
  exact (FloerAnalysis.SpinAdmissible.isStronglyAdmissible_iff_isWeaklyAdmissible_torsion
      (ht _ _ _ _ _)).2
    (FloerAnalysis.SpinAdmissible.isWeaklyAdmissible_of_isAdmissibleDiagram key s)

/-- Example: in the three-sphere the diagram of the unknot is joined to its translate through
diagrams that are strongly admissible for every class, and it is itself such a diagram. -/
theorem areJoined_stronglyAdmissible_crossDiagram
    (s : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    (crossDiagram π exp_pi_ne_one).AreJoinedByAdmissibleMoves {secondPoint}
      (crossDiagram (3 * π / 4) exp_three_quarters_ne_one) {secondPoint}
      (IsStronglyAdmissibleIn (Manifold.sphereOrientation 3) s) := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact areJoined_stronglyAdmissible_of_torsion
    (fun _ _ _ _ _ _ _ h => h.eq_zero_of_simplyConnected) areJoined_crossDiagram

end Condition

end FloerAnalysis.MoveSequenceSanity
