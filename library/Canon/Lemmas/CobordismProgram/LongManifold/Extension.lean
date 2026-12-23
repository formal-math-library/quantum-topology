import Canon.Lemmas.CobordismProgram.LongManifold.Cylinder

/-!
# Long manifolds from morphisms of the cobordism category

A morphism of the cobordism category extends to a long manifold: before the incoming end it is
the product with the incoming manifold, after the outgoing end the product with the outgoing one.
For a composite the extension agrees, before the intermediate object, with the extension of the
first morphism and, after it, with that of the second, and near the intermediate object it is a
cylinder.

## Main definitions

* `CobordismProgram.LongManifold.longGraph f`: the extension of the morphism `f`.

## Main results

* `CobordismProgram.LongManifold.isStructuredFamily_longGraph`,
  `CobordismProgram.LongManifold.mem_longGraph_comp_of_le`,
  `CobordismProgram.LongManifold.mem_longGraph_comp_of_ge`,
  `CobordismProgram.LongManifold.isCylindricalAt_longGraph_comp`.
-/

open Bundle CategoryTheory HigherBord Set

namespace CobordismProgram

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d l m : ℕ} {A B C : CobObj F E d l}

namespace CobHom

/-- The graph of a composite is the union of the graphs. -/
theorem graph?_comp (f : A ⟶ B) (g : B ⟶ C) :
    graph? (f ≫ g) = Option.merge (· ∪ ·) (graph? f) (graph? g) := by
  cases f with
  | id => cases g <;> rfl
  | bordism W => cases g <;> rfl

/-- An identification of objects has no graph. -/
theorem graph?_of_eq (h : A = B) : graph? (eqToHom h) = none := by
  subst h
  rfl

/-- A morphism does not decrease the numbers. -/
theorem time_le (f : A ⟶ B) (s : ExtSimplex l) : A.time s ≤ B.time s := by
  cases f with
  | id => exact le_rfl
  | bordism W => exact (W.time_lt s).le

/-- A morphism is an identity or increases all the numbers. -/
theorem time_eq_or_lt (f : A ⟶ B) : A.time = B.time ∨ ∀ s, A.time s < B.time s := by
  cases f with
  | id => exact Or.inl rfl
  | bordism W => exact Or.inr W.time_lt

/-- A morphism between objects with equal numbers has no graph. -/
theorem graph?_eq_none (f : A ⟶ B) (h : A.time = B.time) : graph? f = none := by
  cases f with
  | id => rfl
  | bordism W => exact absurd (congrFun h (ExtSimplex.vertex 0)) (W.time_lt _).ne

/-- A morphism between objects with different numbers is a bordism. -/
theorem exists_bordism_of_time_ne (f : A ⟶ B) (h : A.time ≠ B.time) :
    ∃ W : Bordism A B, f = CobHom.bordism W := by
  cases f with
  | id => exact absurd rfl h
  | bordism W => exact ⟨W, rfl⟩

end CobHom

namespace LongManifold

/-- The long manifold of a morphism: the products with the two ends outside of it. -/
def longGraph (f : A ⟶ B) : Set (GraphInf F E 1 l) :=
  A.cylinder ∩ {z | graphTime z ≤ A.time (graphParam z)} ∪ (CobHom.graph? f).getD ∅ ∪
    B.cylinder ∩ {z | B.time (graphParam z) ≤ graphTime z}

/-- The long manifold of an identity is the product. -/
theorem longGraph_id (A : CobObj F E d l) :
    longGraph (CobHom.id A : A ⟶ A) = A.cylinder := by
  ext z
  simp only [longGraph, CobHom.graph?, Option.getD_none, union_empty, ← inter_union_distrib_left,
    mem_inter_iff, mem_union, mem_ofPred_eq, and_iff_left_iff_imp]
  exact fun _ => le_total _ _

/-- Between the ends the long manifold is the bordism. -/
theorem mem_longGraph_bordism (W : Bordism A B) {z : GraphInf F E 1 l}
    (ha : A.time (graphParam z) ≤ graphTime z) (hb : graphTime z ≤ B.time (graphParam z)) :
    z ∈ longGraph (CobHom.bordism W : A ⟶ B) ↔ z ∈ W.graph := by
  refine ⟨?_, fun h => Or.inl (Or.inr h)⟩
  rintro ((⟨h, h'⟩ | h) | ⟨h, h'⟩)
  · obtain ⟨ε, -, hpos, hε⟩ := W.collar_left
    exact (hε z ha (by linarith [mem_ofPred.1 h', hpos (graphParam z)])).2 h
  · exact h
  · obtain ⟨ε, -, hpos, hε⟩ := W.collar_right
    exact (hε z hb (by linarith [mem_ofPred.1 h', hpos (graphParam z)])).2 h

/-- Up to a collar after the incoming end the long manifold is the product with the incoming
manifold. -/
theorem exists_collar_longGraph_left (f : A ⟶ B) :
    ∃ ε : ExtSimplex l → ℝ, Continuous ε ∧ (∀ s, 0 < ε s) ∧ ∀ z : GraphInf F E 1 l,
      graphTime z < A.time (graphParam z) + ε (graphParam z) →
        (z ∈ longGraph f ↔ z ∈ A.cylinder) := by
  cases f with
  | id => exact ⟨fun _ => 1, continuous_const, fun _ => one_pos, fun z _ => by rw [longGraph_id]⟩
  | bordism W =>
    obtain ⟨ε, hεc, hpos, hε⟩ := W.collar_left
    refine ⟨fun s => min (ε s) (B.time s - A.time s),
      hεc.min (B.continuous_time.sub A.continuous_time),
      fun s => lt_min (hpos s) (sub_pos.2 (W.time_lt s)), fun z hz => ?_⟩
    have h1 := min_le_left (ε (graphParam z)) (B.time (graphParam z) - A.time (graphParam z))
    have h2 := min_le_right (ε (graphParam z)) (B.time (graphParam z) - A.time (graphParam z))
    rcases le_total (A.time (graphParam z)) (graphTime z) with h | h
    · rw [mem_longGraph_bordism W h (by linarith), hε z h (by linarith)]
    · refine ⟨?_, fun h' => Or.inl (Or.inl ⟨h', h⟩)⟩
      rintro ((⟨h', -⟩ | h') | ⟨-, h'⟩)
      · exact h'
      · exact (hε z (W.time_le_graphTime z h') (by linarith)).1 h'
      · linarith [mem_ofPred.1 h', hpos (graphParam z)]

/-- From a collar before the outgoing end on the long manifold is the product with the outgoing
manifold. -/
theorem exists_collar_longGraph_right (f : A ⟶ B) :
    ∃ ε : ExtSimplex l → ℝ, Continuous ε ∧ (∀ s, 0 < ε s) ∧ ∀ z : GraphInf F E 1 l,
      B.time (graphParam z) - ε (graphParam z) < graphTime z →
        (z ∈ longGraph f ↔ z ∈ B.cylinder) := by
  cases f with
  | id => exact ⟨fun _ => 1, continuous_const, fun _ => one_pos, fun z _ => by rw [longGraph_id]⟩
  | bordism W =>
    obtain ⟨ε, hεc, hpos, hε⟩ := W.collar_right
    refine ⟨fun s => min (ε s) (B.time s - A.time s),
      hεc.min (B.continuous_time.sub A.continuous_time),
      fun s => lt_min (hpos s) (sub_pos.2 (W.time_lt s)), fun z hz => ?_⟩
    have h1 := min_le_left (ε (graphParam z)) (B.time (graphParam z) - A.time (graphParam z))
    have h2 := min_le_right (ε (graphParam z)) (B.time (graphParam z) - A.time (graphParam z))
    rcases le_total (graphTime z) (B.time (graphParam z)) with h | h
    · rw [mem_longGraph_bordism W (by linarith) h, hε z h (by linarith)]
    · refine ⟨?_, fun h' => Or.inr ⟨h', h⟩⟩
      rintro ((⟨-, h'⟩ | h') | ⟨h', -⟩)
      · linarith [mem_ofPred.1 h', hpos (graphParam z)]
      · exact (hε z (W.graphTime_le_time z h') (by linarith)).1 h'
      · exact h'

/-- Up to the intermediate object the long manifold of a composite is that of the first
morphism. -/
theorem mem_longGraph_comp_of_le (f : A ⟶ C) (g : C ⟶ B) {z : GraphInf F E 1 l}
    (hz : graphTime z ≤ C.time (graphParam z)) :
    z ∈ longGraph (f ≫ g) ↔ z ∈ longGraph f := by
  cases f with
  | id =>
    obtain ⟨ε, -, hpos, hε⟩ := exists_collar_longGraph_left g
    rw [show (CobHom.id A : A ⟶ A) ≫ g = g from rfl,
      hε z (by linarith [hpos (graphParam z)]), longGraph_id]
  | bordism U =>
    cases g with
    | id => exact Iff.rfl
    | bordism V =>
      rcases lt_or_ge (graphTime z) (A.time (graphParam z)) with h | h
      · obtain ⟨ε, -, hpos, hε⟩ := exists_collar_longGraph_left (CobHom.bordism U : A ⟶ C)
        obtain ⟨δ, -, hδpos, hδ⟩ :=
          exists_collar_longGraph_left (CobHom.bordism (U.comp V) : A ⟶ B)
        exact (hδ z (by linarith [hδpos (graphParam z)])).trans
          (hε z (by linarith [hpos (graphParam z)])).symm
      · refine (mem_longGraph_bordism (U.comp V) h
          (hz.trans (V.time_lt (graphParam z)).le)).trans ?_
        rw [mem_longGraph_bordism U h hz]
        refine or_iff_left_of_imp fun h' => ?_
        obtain ⟨ε, -, hpos, hε⟩ := U.collar_right
        obtain ⟨δ, -, hδpos, hδ⟩ := V.collar_left
        have he := V.time_le_graphTime z h'
        rw [hε z hz (by linarith [hpos (graphParam z)]),
          ← hδ z he (by linarith [hδpos (graphParam z)])]
        exact h'

/-- From the intermediate object on the long manifold of a composite is that of the second
morphism. -/
theorem mem_longGraph_comp_of_ge (f : A ⟶ C) (g : C ⟶ B) {z : GraphInf F E 1 l}
    (hz : C.time (graphParam z) ≤ graphTime z) :
    z ∈ longGraph (f ≫ g) ↔ z ∈ longGraph g := by
  cases f with
  | id => exact Iff.rfl
  | bordism U =>
    cases g with
    | id =>
      obtain ⟨ε, -, hpos, hε⟩ := exists_collar_longGraph_right (CobHom.bordism U : A ⟶ B)
      rw [longGraph_id]
      exact hε z (by linarith [hpos (graphParam z)])
    | bordism V =>
      rcases lt_or_ge (B.time (graphParam z)) (graphTime z) with h | h
      · obtain ⟨ε, -, hpos, hε⟩ := exists_collar_longGraph_right (CobHom.bordism V : C ⟶ B)
        obtain ⟨δ, -, hδpos, hδ⟩ :=
          exists_collar_longGraph_right (CobHom.bordism (U.comp V) : A ⟶ B)
        exact (hδ z (by linarith [hδpos (graphParam z)])).trans
          (hε z (by linarith [hpos (graphParam z)])).symm
      · refine (mem_longGraph_bordism (U.comp V) ((U.time_lt (graphParam z)).le.trans hz) h).trans
          ?_
        rw [mem_longGraph_bordism V hz h]
        refine or_iff_right_of_imp fun h' => ?_
        obtain ⟨ε, -, hpos, hε⟩ := U.collar_right
        obtain ⟨δ, -, hδpos, hδ⟩ := V.collar_left
        have he := U.graphTime_le_time z h'
        rw [hδ z hz (by linarith [hδpos (graphParam z)]),
          ← hε z he (by linarith [hpos (graphParam z)])]
        exact h'

/-- Near the intermediate object the long manifold of a composite is the product with it. -/
theorem exists_collar_longGraph_comp (f : A ⟶ C) (g : C ⟶ B) :
    ∃ ε : ExtSimplex l → ℝ, Continuous ε ∧ (∀ s, 0 < ε s) ∧ ∀ z : GraphInf F E 1 l,
      |graphTime z - C.time (graphParam z)| < ε (graphParam z) →
        (z ∈ longGraph (f ≫ g) ↔ z ∈ C.cylinder) := by
  obtain ⟨ε, hεc, hpos, hε⟩ := exists_collar_longGraph_right f
  obtain ⟨δ, hδc, hδpos, hδ⟩ := exists_collar_longGraph_left g
  refine ⟨fun s => min (ε s) (δ s), hεc.min hδc, fun s => lt_min (hpos s) (hδpos s),
    fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := abs_lt.1 hz
  rcases le_total (graphTime z) (C.time (graphParam z)) with h | h
  · rw [mem_longGraph_comp_of_le f g h,
      hε z (by linarith [min_le_left (ε (graphParam z)) (δ (graphParam z))])]
  · rw [mem_longGraph_comp_of_ge f g h,
      hδ z (by linarith [min_le_right (ε (graphParam z)) (δ (graphParam z))])]

/-- At the intermediate object the long manifold of a composite is the product with it. -/
theorem setTime_mem_longGraph_comp (f : A ⟶ C) (g : C ⟶ B) (z : GraphInf F E 1 l) :
    setTime (C.time (graphParam z)) z ∈ longGraph (f ≫ g) ↔ z ∈ C.cylinder := by
  obtain ⟨ε, -, hpos, hε⟩ := exists_collar_longGraph_comp f g
  rw [hε _ (by simpa using hpos (graphParam z)), ← mem_iff_setTime_mem C.translate_mem]

/-- The long manifold of a composite is a cylinder near the intermediate object. -/
theorem isCylindricalAt_longGraph_comp (f : A ⟶ C) (g : C ⟶ B) :
    IsCylindricalAt (longGraph (f ≫ g)) C.time := by
  obtain ⟨ε, hεc, hpos, hε⟩ := exists_collar_longGraph_comp f g
  exact ⟨ε, hεc, hpos, fun z hz => (hε z hz).trans (setTime_mem_longGraph_comp f g z).symm⟩

/-- The long manifold of a morphism is a structured family. -/
theorem isStructuredFamily_longGraph (f : A ⟶ B) :
    IsStructuredFamily F E d univ (longGraph f) := by
  cases f with
  | id =>
    rw [longGraph_id]
    exact A.isFamily
  | bordism W =>
    obtain ⟨ε, hεc, hpos, hε⟩ := exists_collar_longGraph_left (CobHom.bordism W : A ⟶ B)
    obtain ⟨δ, hδc, hδpos, hδ⟩ := exists_collar_longGraph_right (CobHom.bordism W : A ⟶ B)
    let L : Set ((Fin 1 → ℝ) × ExtSimplex l) := {q | q.1 0 < A.time q.2 + ε q.2}
    let R : Set ((Fin 1 → ℝ) × ExtSimplex l) := {q | B.time q.2 - δ q.2 < q.1 0}
    have hL : IsOpen L := isOpen_lt ((continuous_apply 0).comp continuous_fst)
      ((A.continuous_time.add hεc).comp continuous_snd)
    have hR : IsOpen R := isOpen_lt ((B.continuous_time.sub hδc).comp continuous_snd)
      ((continuous_apply 0).comp continuous_fst)
    have hS := isOpen_timeSlab A.continuous_time B.continuous_time
    have h1 : IsStructuredFamily F E d L
        (longGraph (CobHom.bordism W : A ⟶ B) ∩ {z | z.1.1.2 ∈ L}) := by
      convert A.isFamily.restrict hL (subset_univ _) using 1
      ext z
      exact and_congr_left fun hz => hε z hz
    have h2 : IsStructuredFamily F E d (timeSlab A.time B.time)
        (longGraph (CobHom.bordism W : A ⟶ B) ∩ {z | z.1.1.2 ∈ timeSlab A.time B.time}) := by
      convert W.isFamily using 1
      ext z
      exact and_congr_left fun hz => mem_longGraph_bordism W hz.1.le hz.2.le
    have h3 : IsStructuredFamily F E d R
        (longGraph (CobHom.bordism W : A ⟶ B) ∩ {z | z.1.1.2 ∈ R}) := by
      convert B.isFamily.restrict hR (subset_univ _) using 1
      ext z
      exact and_congr_left fun hz => hδ z hz
    have hcov : (L ∪ timeSlab A.time B.time) ∪ R = univ := by
      refine eq_univ_of_forall fun q => ?_
      rcases lt_or_ge (q.1 0) (A.time q.2 + ε q.2) with h | h
      · exact Or.inl (Or.inl h)
      · rcases lt_or_ge (q.1 0) (B.time q.2) with h' | h'
        · exact Or.inl (Or.inr ⟨by linarith [hpos q.2], h'⟩)
        · exact Or.inr (show B.time q.2 - δ q.2 < q.1 0 by linarith [hδpos q.2])
    have h12 : IsStructuredFamily F E d (L ∪ timeSlab A.time B.time)
        (longGraph (CobHom.bordism W : A ⟶ B) ∩
          {z | z.1.1.2 ∈ L ∪ timeSlab A.time B.time}) := by
      refine IsStructuredFamily.union hL hS ?_ ?_ fun z hz => hz.2
      · convert h1 using 1
        ext z
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Or.inl h.2⟩, h.2⟩⟩
      · convert h2 using 1
        ext z
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Or.inr h.2⟩, h.2⟩⟩
    rw [← hcov]
    exact IsStructuredFamily.union (hL.union hS) hR h12 h3 fun z _ => hcov ▸ mem_univ _

/-- Pullback along a map of extended simplices commutes with the extension. -/
theorem longGraph_pullback (φ : Fin (m + 1) → Fin (l + 1)) (f : A ⟶ B) :
    GraphInf.map φ ⁻¹' longGraph f =
      longGraph (CobHom.pullback φ f : A.pullback φ ⟶ B.pullback φ) := by
  cases f with
  | id =>
    change GraphInf.map φ ⁻¹' longGraph (CobHom.id A : A ⟶ A) =
      longGraph (CobHom.id (A.pullback φ) : A.pullback φ ⟶ A.pullback φ)
    rw [longGraph_id, longGraph_id]
    rfl
  | bordism W => rfl

end LongManifold

end CobordismProgram
