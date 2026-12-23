import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.CobordismProgram.LongManifold.Extension

/-!
# Morphisms of the cobordism category as families of embedded manifolds with collars

Over a space of parameters `X` a morphism of the source's sheaf of categories consists of two
functions `a₀ ≤ a₁` on `X` which are equal on an open set of parameters, and of the germ, for small
`ε > 0`, of a family of manifolds in `X × (a₀ - ε, a₁ + ε) × ℝ^∞` that is a product near `a₀` and
near `a₁`.  Identities are the morphisms with `a₀ = a₁`, and composition is union.

Over the extended simplex these morphisms are those of the cobordism category of the library, in
which an identity is adjoined to the families of bordisms over `[a₀, a₁]`: the family belonging to
a morphism is its long manifold.

## Main definitions

* `Checks.IsCollaredFamily A B ε G`: the families with ends `A` and `B`.

## Main results

* `Checks.existsUnique_hom`: each of them is one morphism.
* `Checks.exists_isCollaredFamily`: each morphism is one of them.
* `Checks.longGraph_comp`: composition is union.
-/

open Bundle CategoryTheory HigherBord CobordismProgram CobordismProgram.LongManifold

namespace Checks

variable {X F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d l : ℕ} {A B C : CobObj F E d l}

/-- The part of `ℝ × |Δ^l|_e` from `ε` before the number of `A` to `ε` after that of `B`. -/
abbrev wideSlab (A B : CobObj F E d l) (ε : ExtSimplex l → ℝ) :
    Set ((Fin 1 → ℝ) × ExtSimplex l) :=
  timeSlab (fun s => A.time s - ε s) fun s => B.time s + ε s

/-- The triples over the wide slab. -/
theorem mem_wideSlab {ε : ExtSimplex l → ℝ} {z : GraphInf F E 1 l} :
    z.1.1.2 ∈ wideSlab A B ε ↔ A.time (graphParam z) - ε (graphParam z) < graphTime z ∧
      graphTime z < B.time (graphParam z) + ε (graphParam z) :=
  Iff.rfl

/-- The graph `G` is that of a family of structured manifolds between `ε` before the number of `A`
and `ε` after that of `B` which is the product with the manifold of `A`, or of `B`, at distance less
than `ε` of its number. -/
structure IsCollaredFamily (A B : CobObj F E d l) (ε : ExtSimplex l → ℝ)
    (G : Set (GraphInf F E 1 l)) : Prop where
  /-- The family of manifolds. -/
  isFamily : IsStructuredFamily F E d (wideSlab A B ε) G
  /-- Near the number of `A` it is the product with the manifold of `A`. -/
  mem_iff_left : ∀ z, |graphTime z - A.time (graphParam z)| < ε (graphParam z) →
    (z ∈ G ↔ z ∈ A.cylinder)
  /-- Near the number of `B` it is the product with the manifold of `B`. -/
  mem_iff_right : ∀ z, |graphTime z - B.time (graphParam z)| < ε (graphParam z) →
    (z ∈ G ↔ z ∈ B.cylinder)

/-- Two continuous functions on an extended simplex, the first at most the second, that are equal
on an open set are equal everywhere or nowhere. -/
theorem eq_or_forall_lt {a b : ExtSimplex l → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hle : ∀ s, a s ≤ b s) (hopen : IsOpen {s | a s = b s}) : a = b ∨ ∀ s, a s < b s := by
  have := ExtSimplex.pathConnectedSpace l
  rcases isClopen_iff.1 ⟨isClosed_eq ha hb, hopen⟩ with h | h
  · exact .inr fun s => lt_of_le_of_ne (hle s) fun hs => (h ▸ hs : s ∈ (∅ : Set (ExtSimplex l)))
  · exact .inl (funext fun s => (h ▸ Set.mem_univ s : s ∈ {s | a s = b s}))

/-- **A family of manifolds with collars is one morphism** of the cobordism category: the family is
the long manifold of the morphism. -/
theorem existsUnique_hom (hle : ∀ s, A.time s ≤ B.time s)
    (hopen : IsOpen {s | A.time s = B.time s}) {ε : ExtSimplex l → ℝ} (hε : Continuous ε)
    (hpos : ∀ s, 0 < ε s) {G : Set (GraphInf F E 1 l)} (hG : IsCollaredFamily A B ε G) :
    ∃! f : A ⟶ B, G = longGraph f ∩ {z | z.1.1.2 ∈ wideSlab A B ε} := by
  rcases eq_or_forall_lt A.continuous_time B.continuous_time hle hopen with h | h
  · obtain rfl : A = B := by
      refine CobObj.ext h (Set.ext fun z => ?_)
      have hz : |graphTime (setTime (A.time (graphParam z)) z) - A.time (graphParam z)| <
          ε (graphParam z) := by
        simpa using hpos (graphParam z)
      rw [mem_iff_setTime_mem A.translate_mem (A.time (graphParam z)) z,
        mem_iff_setTime_mem B.translate_mem (A.time (graphParam z)) z]
      exact (hG.mem_iff_left _ hz).symm.trans (hG.mem_iff_right _ (h ▸ hz))
    refine ⟨𝟙 A, ?_, fun f _ => ?_⟩
    · change G = longGraph (CobHom.id A : A ⟶ A) ∩ _
      rw [longGraph_id]
      have hz {z : GraphInf F E 1 l} (hz : z.1.1.2 ∈ wideSlab A A ε) : z ∈ G ↔ z ∈ A.cylinder := by
        rw [mem_wideSlab] at hz
        exact hG.mem_iff_left z (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩)
      exact Set.ext fun z => ⟨fun h => ⟨(hz (hG.isFamily.mem_domain h)).1 h,
        hG.isFamily.mem_domain h⟩, fun h => (hz h.2).2 h.1⟩
    · exact CobHom.ext_graph ((CobHom.graph?_eq_none f rfl).trans
        (CobHom.graph?_eq_none (𝟙 A) rfl).symm)
  · let W : Bordism A B :=
      { graph := G ∩ {z | A.time (graphParam z) ≤ graphTime z ∧ graphTime z ≤ B.time (graphParam z)}
        time_lt := h
        time_le_graphTime := fun z hz => hz.2.1
        graphTime_le_time := fun z hz => hz.2.2
        collar_left := by
          refine ⟨fun s => min (ε s) (B.time s - A.time s),
            hε.min (B.continuous_time.sub A.continuous_time),
            fun s => lt_min (hpos s) (sub_pos.2 (h s)), fun z h₁ h₂ => ?_⟩
          have h₃ := min_le_left (ε (graphParam z)) (B.time (graphParam z) - A.time (graphParam z))
          have h₄ := min_le_right (ε (graphParam z)) (B.time (graphParam z) - A.time (graphParam z))
          exact (and_iff_left ⟨h₁, by linarith⟩).trans (hG.mem_iff_left z
            (abs_sub_lt_iff.2 ⟨by linarith, by linarith [hpos (graphParam z)]⟩))
        collar_right := by
          refine ⟨fun s => min (ε s) (B.time s - A.time s),
            hε.min (B.continuous_time.sub A.continuous_time),
            fun s => lt_min (hpos s) (sub_pos.2 (h s)), fun z h₁ h₂ => ?_⟩
          have h₃ := min_le_left (ε (graphParam z)) (B.time (graphParam z) - A.time (graphParam z))
          have h₄ := min_le_right (ε (graphParam z)) (B.time (graphParam z) - A.time (graphParam z))
          exact (and_iff_left ⟨by linarith, h₁⟩).trans (hG.mem_iff_right z
            (abs_sub_lt_iff.2 ⟨by linarith [hpos (graphParam z)], by linarith⟩))
        isFamily := by
          convert hG.isFamily.restrict (isOpen_timeSlab A.continuous_time B.continuous_time)
            (fun q hq => ⟨by linarith [hq.1, hpos q.2], by linarith [hq.2, hpos q.2]⟩) using 1
          exact Set.ext fun z => ⟨fun hz => ⟨hz.1.1, hz.2⟩,
            fun hz => ⟨⟨hz.1, hz.2.1.le, hz.2.2.le⟩, hz.2⟩⟩ }
    have hW {W' : Bordism A B} {z : GraphInf F E 1 l} (h₁ : A.time (graphParam z) ≤ graphTime z)
        (h₂ : graphTime z ≤ B.time (graphParam z)) :
        z ∈ W'.graph ↔ z ∈ longGraph (CobHom.bordism W' : A ⟶ B) ∩
          {z | z.1.1.2 ∈ wideSlab A B ε} := by
      have h₃ : z.1.1.2 ∈ wideSlab A B ε :=
        mem_wideSlab.2 ⟨by linarith [hpos (graphParam z)], by linarith [hpos (graphParam z)]⟩
      exact (mem_longGraph_bordism W' h₁ h₂).symm.trans (and_iff_left h₃).symm
    refine ⟨CobHom.bordism W, ?_, fun f hf => ?_⟩
    · suffices H : ∀ z : GraphInf F E 1 l, z.1.1.2 ∈ wideSlab A B ε →
          (z ∈ G ↔ z ∈ longGraph (CobHom.bordism W : A ⟶ B)) from
        Set.ext fun z => ⟨fun hz => ⟨(H z (hG.isFamily.mem_domain hz)).1 hz,
          hG.isFamily.mem_domain hz⟩, fun hz => (H z hz.2).2 hz.1⟩
      intro z hz
      rw [mem_wideSlab] at hz
      rcases lt_or_ge (graphTime z) (A.time (graphParam z)) with h₁ | h₁
      · obtain ⟨δ, -, hδ, hδ'⟩ := exists_collar_longGraph_left (CobHom.bordism W : A ⟶ B)
        rw [hδ' z (by linarith [hδ (graphParam z)])]
        exact hG.mem_iff_left z (abs_sub_lt_iff.2 ⟨by linarith [hpos (graphParam z)], by linarith⟩)
      rcases lt_or_ge (B.time (graphParam z)) (graphTime z) with h₂ | h₂
      · obtain ⟨δ, -, hδ, hδ'⟩ := exists_collar_longGraph_right (CobHom.bordism W : A ⟶ B)
        rw [hδ' z (by linarith [hδ (graphParam z)])]
        exact hG.mem_iff_right z (abs_sub_lt_iff.2 ⟨by linarith, by linarith [hpos (graphParam z)]⟩)
      · rw [mem_longGraph_bordism W h₁ h₂]
        exact (and_iff_left ⟨h₁, h₂⟩).symm
    · obtain ⟨W', rfl⟩ := CobHom.exists_bordism_of_time_ne f fun h' =>
        (h (ExtSimplex.vertex 0)).ne (congrFun h' _)
      refine congrArg CobHom.bordism (Bordism.ext (Set.ext fun z => ?_))
      constructor
      · intro hz
        have h₁ := W'.time_le_graphTime z hz
        have h₂ := W'.graphTime_le_time z hz
        exact ⟨hf ▸ (hW h₁ h₂).1 hz, h₁, h₂⟩
      · rintro ⟨hz, h₁, h₂⟩
        exact (hW h₁ h₂).2 (hf ▸ hz)

/-- **Every morphism is a family of manifolds with collars** between functions that are equal on an
open set of parameters. -/
theorem exists_isCollaredFamily (f : A ⟶ B) :
    (∀ s, A.time s ≤ B.time s) ∧ IsOpen {s | A.time s = B.time s} ∧ ∃ ε : ExtSimplex l → ℝ,
      Continuous ε ∧ (∀ s, 0 < ε s) ∧
        IsCollaredFamily A B ε (longGraph f ∩ {z | z.1.1.2 ∈ wideSlab A B ε}) := by
  obtain ⟨ε, hε, hpos, hl⟩ := exists_collar_longGraph_left f
  obtain ⟨δ, hδ, hpos', hr⟩ := exists_collar_longGraph_right f
  have hle := CobHom.time_le f
  refine ⟨hle, ?_, fun s => min (ε s) (δ s), hε.min hδ, fun s => lt_min (hpos s) (hpos' s),
    (isStructuredFamily_longGraph f).restrict (isOpen_timeSlab (A.continuous_time.sub (hε.min hδ))
      (B.continuous_time.add (hε.min hδ))) (Set.subset_univ _), fun z hz => ?_, fun z hz => ?_⟩
  · rcases CobHom.time_eq_or_lt f with h | h
    · simp [h]
    · simp [(h _).ne]
  all_goals
    obtain ⟨h₁, h₂⟩ := abs_sub_lt_iff.1 hz
    have h₃ := min_le_left (ε (graphParam z)) (δ (graphParam z))
    have h₄ := min_le_right (ε (graphParam z)) (δ (graphParam z))
    have h₅ := hle (graphParam z)
    have h₆ : z.1.1.2 ∈ wideSlab A B fun s => min (ε s) (δ s) := by
      rw [mem_wideSlab]
      exact ⟨by linarith, by linarith⟩
  · exact (and_iff_left h₆).trans (hl z (by linarith))
  · exact (and_iff_left h₆).trans (hr z (by linarith))

/-- **Composition is union**: the long manifold of a composite is that of the first morphism up to
the intermediate object and that of the second from there on. -/
theorem longGraph_comp (f : A ⟶ B) (g : B ⟶ C) :
    longGraph (f ≫ g) = longGraph f ∩ {z | graphTime z ≤ B.time (graphParam z)} ∪
      longGraph g ∩ {z | B.time (graphParam z) ≤ graphTime z} := by
  ext z
  constructor
  · intro hz
    exact (le_total (graphTime z) (B.time (graphParam z))).imp
      (fun h => ⟨(mem_longGraph_comp_of_le f g h).1 hz, h⟩)
      fun h => ⟨(mem_longGraph_comp_of_ge f g h).1 hz, h⟩
  · rintro (⟨hz, h⟩ | ⟨hz, h⟩)
    · exact (mem_longGraph_comp_of_le f g h).2 hz
    · exact (mem_longGraph_comp_of_ge f g h).2 hz

end Checks
