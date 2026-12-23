import Canon.CobordismProgram.Realisation
import Canon.Lemmas.CobordismProgram.StructuredFamily
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# The cobordism category of Galatius, Madsen, Tillmann and Weiss

For a vector bundle `E` over a space `X` the cobordism category `Cob_E(d)` has as objects the
pairs of a real number `a` and a closed `(d-1)`-dimensional submanifold of `ℝ^∞` with an
`E`-structure on the sum of a line and its tangent bundle, and as morphisms other than identities
the compact `d`-dimensional submanifolds of `[a₀, a₁] × ℝ^∞`, `a₀ < a₁`, with an `E`-structure,
that are products near the two ends. Composition is union.

It is a topological category. The spaces of objects and of morphisms are presented by their
simplicial sets of smooth families over extended simplices, so that the category is a simplicial
object in small categories. Its classifying space is the diagonal of the bisimplicial set that
its nerves form.

With `E = θ*γ_d` for a tangential structure `θ : X → BO(d)` it presents the category `Cob_θ(d)`
up to homotopy. The bundle maps to `θ*γ_d` are the lifts of the Gauss map through a Serre fibration
that replaces `θ`: `CobordismProgram.StrictLifts.existsUnique_frameObject`,
`CobordismProgram.Topological.isSerreFibration_frames`. For `d ≥ 1` its classifying space is weakly
equivalent to that of the topological category of embedded cobordisms with lifts of their Gauss maps
through this fibration:
`ComparisonTheorems.CobordismCategory.thetaClassifyingSpace_areWeaklyEquivalent`.

## Main definitions

* `CobordismProgram.CobObj F E d l`, `CobordismProgram.Bordism A B`: families of objects and of
  bordisms over the extended simplex of dimension `l`.
* `CobordismProgram.cobordismCategory F E d`: the cobordism category.
* `CobordismProgram.cobordismNerve F E d`: its nerve, a simplicial space.
* `CobordismProgram.cobordismClassifyingSpace F E d`: its classifying space.
-/

namespace CobordismProgram

open CategoryTheory Bundle HigherBord

noncomputable section

variable {X : Type} {F : Type} {E : X → Type}

/-- The time coordinate of a triple of the graph space of bordisms in `ℝ^∞ × ℝ`. -/
def graphTime {l : ℕ} (z : GraphInf F E 1 l) : ℝ :=
  z.1.1.2.1 0

/-- The parameter of a triple of the graph space. -/
def graphParam {l : ℕ} (z : GraphInf F E 1 l) : ExtSimplex l :=
  z.1.1.2.2

/-- Translation of a triple of the graph space by `c` in time: the point moves, the vector and
its image stay. -/
def graphTranslate {l : ℕ} (c : ℝ) (z : GraphInf F E 1 l) : GraphInf F E 1 l :=
  (((z.1.1.1, (fun i => z.1.1.2.1 i + c), z.1.1.2.2), z.1.2), z.2)

/-- The family of open intervals between two functions on the extended simplex. -/
def timeSlab {l : ℕ} (a b : ExtSimplex l → ℝ) : Set ((Fin 1 → ℝ) × ExtSimplex l) :=
  {q | a q.2 < q.1 0 ∧ q.1 0 < b q.2}

/-- A family of open intervals with continuous end points is open. -/
theorem isOpen_timeSlab {l : ℕ} {a b : ExtSimplex l → ℝ} (ha : Continuous a) (hb : Continuous b) :
    IsOpen (timeSlab a b) :=
  (isOpen_lt (ha.comp continuous_snd) ((continuous_apply 0).comp continuous_fst)).inter
    (isOpen_lt ((continuous_apply 0).comp continuous_fst) (hb.comp continuous_snd))

variable (F E) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]

/-- A family over the extended simplex of **objects of the cobordism category**: a smooth
real-valued function `time` and a family of closed `(d-1)`-dimensional submanifolds `M` of `ℝ^∞`
with an `E`-structure on the sum of a line and their tangent bundles, recorded by the translation
invariant structured family `ℝ × M`, whose tangent bundle is that sum. Properness over
`ℝ × |Δ^l|_e` says that `M` is compact, uniformly over compact sets of parameters.

A structure is a bundle map to `E`, so that a manifold has a contractible space of structures in
`γ_d` rather than a single one. For `E = θ*γ_d` the structures are the lifts of the Gauss map
through a Serre fibration that replaces `θ : X → BO(d)` (`StrictLifts.existsUnique_frameObject`).
If `θ` is itself a Serre fibration, the space of objects is weakly equivalent to that of the
manifolds with lifts through `θ`:
`ComparisonTheorems.CobordismCategory.areWeaklyEquivalent_cobordismNerve`.

See more: gmtw-homotopy-type-cobordism p.5
See more: gmtw-homotopy-type-cobordism p.11
See more: gmtw-homotopy-type-cobordism p.20
Convention: d ≥ 1 as in the statement (for d = 0 only the empty manifold is left); M with its structure on ℝ ⊕ TM is stored as the product ℝ × M with the translation invariant structure, the line pointing in the direction of increasing time. -/
@[ext]
structure CobObj (d l : ℕ) where
  /-- The real number of each member. -/
  time : ExtSimplex l → ℝ
  /-- The numbers vary smoothly. -/
  isSmooth_time : ExtSimplex.IsSmooth time
  /-- The graph of the structure of `ℝ × M`. -/
  cylinder : Set (GraphInf F E 1 l)
  /-- The product is invariant under translation in time. -/
  translate_mem : ∀ (c : ℝ), ∀ z ∈ cylinder, graphTranslate c z ∈ cylinder
  /-- The product is a structured family. -/
  isFamily : IsStructuredFamily F E d Set.univ cylinder

variable {F E} {d l m : ℕ}

namespace CobObj

/-- The numbers of a family of objects vary continuously. -/
theorem continuous_time (A : CobObj F E d l) : Continuous A.time := by
  obtain ⟨G, hG, hGA⟩ := A.isSmooth_time
  exact (hG.continuous.comp continuous_subtype_val).congr hGA

/-- Pullback of a family of objects along the map of extended simplices of a map of vertex
sets. -/
def pullback (f : Fin (m + 1) → Fin (l + 1)) (A : CobObj F E d l) : CobObj F E d m where
  time s := A.time (ExtSimplex.map f s)
  isSmooth_time := by
    obtain ⟨G, hG, hGA⟩ := A.isSmooth_time
    exact ⟨G ∘ ExtSimplex.pushforward f, hG.comp (ExtSimplex.pushforward f).contDiff,
      fun s => hGA (ExtSimplex.map f s)⟩
  cylinder := GraphInf.map f ⁻¹' A.cylinder
  translate_mem c z hz := A.translate_mem c _ hz
  isFamily := A.isFamily.pullback f

end CobObj

/-- A family over the extended simplex of **non-identity morphisms of the cobordism category**
from `A` to `B`: the numbers of `A` are below those of `B`, and `graph` records a family of
compact `d`-dimensional submanifolds `W` of `[a₀, a₁] × ℝ^∞` with an `E`-structure, smooth
between the ends, which for some `ε > 0` agree together with their structure with `ℝ × M₀` over
`[a₀, a₀ + ε)` and with `ℝ × M₁` over `(a₁ - ε, a₁]`. In particular `W` has boundary
`{a₀} × M₀ ⊔ {a₁} × M₁` and is compact over compact sets of parameters.

The source's families of all morphisms may have `a₀ = a₁` on an open set of parameters, with an
identity there. The extended simplex is connected, so that these are the identities and the families
defined here, each exactly once: `CobordismCategorySanity.isMorphismFamily_iff`. The morphisms of
the category (`CobHom`) are both.

If the structure has to agree with those of the objects in the two walls only, and not near them,
the classifying space is weakly equivalent, for `E = θ*γ_d` and `d ≥ 1`:
`ComparisonTheorems.CobordismCategory.thetaClassifyingSpace_areWeaklyEquivalent_proved`.

See more: gmtw-homotopy-type-cobordism p.5
See more: gmtw-homotopy-type-cobordism p.11
See more: gmtw-homotopy-type-cobordism p.20
Convention: these are the non-identity morphisms that p. 5 defines by themselves, with a₀ < a₁, in families; the families of p. 10 with a₀ = a₁ are the identities, which `CobHom`, the notion of all morphisms, adjoins. Near the ends the structure is that of the objects, as on p. 21. It is recorded by its graph.
The collar width `ε` is a positive continuous function of the parameter. -/
@[ext]
structure Bordism (A B : CobObj F E d l) where
  /-- The graph of the structure of the submanifold. -/
  graph : Set (GraphInf F E 1 l)
  /-- The numbers increase strictly. -/
  time_lt : ∀ s, A.time s < B.time s
  /-- The submanifold lies after the incoming end. -/
  time_le_graphTime : ∀ z ∈ graph, A.time (graphParam z) ≤ graphTime z
  /-- The submanifold lies before the outgoing end. -/
  graphTime_le_time : ∀ z ∈ graph, graphTime z ≤ B.time (graphParam z)
  /-- Near the incoming end it is the product with the incoming manifold. -/
  collar_left : ∃ ε : ExtSimplex l → ℝ, Continuous ε ∧ (∀ s, 0 < ε s) ∧
    ∀ z, A.time (graphParam z) ≤ graphTime z →
      graphTime z < A.time (graphParam z) + ε (graphParam z) → (z ∈ graph ↔ z ∈ A.cylinder)
  /-- Near the outgoing end it is the product with the outgoing manifold. -/
  collar_right : ∃ ε : ExtSimplex l → ℝ, Continuous ε ∧ (∀ s, 0 < ε s) ∧
    ∀ z, graphTime z ≤ B.time (graphParam z) →
      B.time (graphParam z) - ε (graphParam z) < graphTime z → (z ∈ graph ↔ z ∈ B.cylinder)
  /-- Between the ends it is a structured family. -/
  isFamily : IsStructuredFamily F E d (timeSlab A.time B.time)
    (graph ∩ {z | z.1.1.2 ∈ timeSlab A.time B.time})

namespace Bordism

variable {A B C : CobObj F E d l}

/-- Pullback of a family of bordisms along a map of extended simplices. -/
def pullback (f : Fin (m + 1) → Fin (l + 1)) (W : Bordism A B) :
    Bordism (A.pullback f) (B.pullback f) where
  graph := GraphInf.map f ⁻¹' W.graph
  time_lt s := W.time_lt _
  time_le_graphTime z hz := W.time_le_graphTime _ hz
  graphTime_le_time z hz := W.graphTime_le_time _ hz
  collar_left := by
    obtain ⟨ε, hε, hpos, h⟩ := W.collar_left
    exact ⟨_, hε.comp (ExtSimplex.continuous_map f), fun s => hpos _,
      fun z h₁ h₂ => h (GraphInf.map f z) h₁ h₂⟩
  collar_right := by
    obtain ⟨ε, hε, hpos, h⟩ := W.collar_right
    exact ⟨_, hε.comp (ExtSimplex.continuous_map f), fun s => hpos _,
      fun z h₁ h₂ => h (GraphInf.map f z) h₁ h₂⟩
  isFamily := W.isFamily.pullback f

/-- The union of two composable families of bordisms is a structured family between the outer
ends: near the middle both are the product with the middle manifold. -/
theorem isStructuredFamily_union (W : Bordism A B) (W' : Bordism B C) :
    IsStructuredFamily F E d (timeSlab A.time C.time)
      ((W.graph ∪ W'.graph) ∩ {z | z.1.1.2 ∈ timeSlab A.time C.time}) := by
  obtain ⟨ε, hε, hpos, hl⟩ := W.collar_right
  obtain ⟨ε', hε', hpos', hr⟩ := W'.collar_left
  have hA := A.continuous_time
  have hB := B.continuous_time
  have hC := C.continuous_time
  set u : ExtSimplex l → ℝ := fun s => max (A.time s) (B.time s - ε s) with hu
  set v : ExtSimplex l → ℝ := fun s => min (C.time s) (B.time s + ε' s) with hv
  have hum : Continuous u := hA.max (hB.sub hε)
  have hvm : Continuous v := hC.min (hB.add hε')
  have hucov : ∀ s, u s < B.time s ∧ B.time s < v s := fun s =>
    ⟨max_lt (W.time_lt s) (by linarith [hpos s]), lt_min (W'.time_lt s) (by linarith [hpos' s])⟩
  have hcov : timeSlab A.time C.time =
      (timeSlab A.time B.time ∪ timeSlab u v) ∪ timeSlab B.time C.time := by
    ext q
    obtain ⟨h₁, h₂⟩ := hucov q.2
    have h₃ : A.time q.2 ≤ u q.2 := le_max_left _ _
    have h₄ : v q.2 ≤ C.time q.2 := min_le_left _ _
    constructor
    · rintro ⟨ha, hc⟩
      rcases lt_trichotomy (q.1 0) (B.time q.2) with hb | hb | hb
      · exact .inl (.inl ⟨ha, hb⟩)
      · exact .inl (.inr ⟨hb ▸ h₁, hb ▸ h₂⟩)
      · exact .inr ⟨hb, hc⟩
    · rintro ((⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩)
      · exact ⟨ha, hb.trans (W'.time_lt _)⟩
      · exact ⟨h₃.trans_lt ha, hb.trans_le h₄⟩
      · exact ⟨(W.time_lt _).trans ha, hb⟩
  have h₁ : (W.graph ∪ W'.graph) ∩ {z | z.1.1.2 ∈ timeSlab A.time B.time} =
      W.graph ∩ {z | z.1.1.2 ∈ timeSlab A.time B.time} := by
    ext z
    refine ⟨fun ⟨h, hz⟩ => ⟨h.resolve_right fun h' => (W'.time_le_graphTime z h').not_gt hz.2,
      hz⟩, fun ⟨h, hz⟩ => ⟨.inl h, hz⟩⟩
  have h₂ : (W.graph ∪ W'.graph) ∩ {z | z.1.1.2 ∈ timeSlab u v} =
      B.cylinder ∩ {z | z.1.1.2 ∈ timeSlab u v} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_union, and_congr_left_iff]
    intro (hz : z.1.1.2 ∈ timeSlab u v)
    have hzu : B.time (graphParam z) - ε (graphParam z) < graphTime z :=
      (le_max_right (A.time (graphParam z)) _).trans_lt hz.1
    have hzv : graphTime z < B.time (graphParam z) + ε' (graphParam z) :=
      hz.2.trans_le (min_le_right (C.time (graphParam z)) _)
    rcases le_or_gt (graphTime z) (B.time (graphParam z)) with hb | hb
    · rw [← hl z hb hzu]
      refine or_iff_left_of_imp fun h' => ?_
      rw [hl z hb hzu, ← hr z (W'.time_le_graphTime z h') hzv]
      exact h'
    · rw [← hr z hb.le hzv]
      exact or_iff_right fun h' => (W.graphTime_le_time z h').not_gt hb
  have h₃ : (W.graph ∪ W'.graph) ∩ {z | z.1.1.2 ∈ timeSlab B.time C.time} =
      W'.graph ∩ {z | z.1.1.2 ∈ timeSlab B.time C.time} := by
    ext z
    refine ⟨fun ⟨h, hz⟩ => ⟨h.resolve_left fun h' => (W.graphTime_le_time z h').not_gt hz.1,
      hz⟩, fun ⟨h, hz⟩ => ⟨.inr h, hz⟩⟩
  have cut : ∀ {Ω Ω' : Set ((Fin 1 → ℝ) × ExtSimplex l)}, Ω ⊆ Ω' →
      ∀ G : Set (GraphInf F E 1 l),
        G ∩ {z | z.1.1.2 ∈ Ω'} ∩ {z | z.1.1.2 ∈ Ω} = G ∩ {z | z.1.1.2 ∈ Ω} := by
    intro Ω Ω' h G
    ext z
    exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, h hz.2⟩, hz.2⟩⟩
  have hfam : IsStructuredFamily F E d (timeSlab A.time B.time ∪ timeSlab u v)
      ((W.graph ∪ W'.graph) ∩ {z | z.1.1.2 ∈ timeSlab A.time B.time ∪ timeSlab u v}) := by
    refine IsStructuredFamily.union (isOpen_timeSlab hA hB) (isOpen_timeSlab hum hvm) ?_ ?_
      fun z hz => hz.2
    · rw [cut Set.subset_union_left, h₁]
      exact W.isFamily
    · rw [cut Set.subset_union_right, h₂]
      exact B.isFamily.restrict (isOpen_timeSlab hum hvm) (Set.subset_univ _)
  rw [hcov]
  refine IsStructuredFamily.union ((isOpen_timeSlab hA hB).union (isOpen_timeSlab hum hvm))
    (isOpen_timeSlab hB hC) ?_ ?_ fun z hz => hz.2
  · rw [cut Set.subset_union_left]
    exact hfam
  · rw [cut Set.subset_union_right, h₃]
    exact W'.isFamily

/-- Composition of families of bordisms: union of embedded structured submanifolds. -/
def comp (W : Bordism A B) (W' : Bordism B C) : Bordism A C where
  graph := W.graph ∪ W'.graph
  time_lt s := (W.time_lt s).trans (W'.time_lt s)
  time_le_graphTime z hz := hz.elim (W.time_le_graphTime z)
    fun h => (W.time_lt _).le.trans (W'.time_le_graphTime z h)
  graphTime_le_time z hz := hz.elim
    (fun h => (W.graphTime_le_time z h).trans (W'.time_lt _).le) (W'.graphTime_le_time z)
  collar_left := by
    obtain ⟨ε, hε, hpos, h⟩ := W.collar_left
    refine ⟨fun s => min (ε s) (B.time s - A.time s),
      hε.min (B.continuous_time.sub A.continuous_time),
      fun s => lt_min (hpos s) (sub_pos.2 (W.time_lt s)), fun z h₁ h₂ => ?_⟩
    have hlt : graphTime z < B.time (graphParam z) := by
      linarith [min_le_right (ε (graphParam z)) (B.time (graphParam z) - A.time (graphParam z))]
    rw [Set.mem_union, h z h₁ (by
      linarith [min_le_left (ε (graphParam z)) (B.time (graphParam z) - A.time (graphParam z))])]
    exact or_iff_left fun h' => (W'.time_le_graphTime z h').not_gt hlt
  collar_right := by
    obtain ⟨ε, hε, hpos, h⟩ := W'.collar_right
    refine ⟨fun s => min (ε s) (C.time s - B.time s),
      hε.min (C.continuous_time.sub B.continuous_time),
      fun s => lt_min (hpos s) (sub_pos.2 (W'.time_lt s)), fun z h₁ h₂ => ?_⟩
    have hlt : B.time (graphParam z) < graphTime z := by
      linarith [min_le_right (ε (graphParam z)) (C.time (graphParam z) - B.time (graphParam z))]
    rw [Set.mem_union, h z h₁ (by
      linarith [min_le_left (ε (graphParam z)) (C.time (graphParam z) - B.time (graphParam z))])]
    exact or_iff_right fun h' => (W.graphTime_le_time z h').not_gt hlt
  isFamily := W.isStructuredFamily_union W'

end Bordism

/-- The morphisms of the cobordism category over the extended simplex: identities adjoined to
the families of bordisms. The extended simplex is connected, so that the source's condition that
the two numbers are equal on an open set of parameters, with an identity there, leaves these two
kinds.

See more: gmtw-homotopy-type-cobordism p.5
See more: gmtw-homotopy-type-cobordism p.10 -/
inductive CobHom : CobObj F E d l → CobObj F E d l → Type where
  /-- An identity. -/
  | id (A : CobObj F E d l) : CobHom A A
  /-- A family of bordisms. -/
  | bordism {A B : CobObj F E d l} (W : Bordism A B) : CobHom A B

namespace CobHom

variable {A B C : CobObj F E d l}

/-- The graph of a morphism, if it is a family of bordisms. -/
def graph? : CobHom A B → Option (Set (GraphInf F E 1 l))
  | .id _ => none
  | .bordism W => some W.graph

/-- Parallel morphisms with the same graph are equal. -/
theorem ext_graph {f g : CobHom A B} (h : f.graph? = g.graph?) : f = g := by
  cases f with
  | id =>
    cases g with
    | id => rfl
    | bordism W => simp [graph?] at h
  | bordism W =>
    cases g with
    | id => simp [graph?] at h
    | bordism W' => exact congrArg _ (Bordism.ext (Option.some.inj h))

/-- Composition: union, identities being neutral. -/
def comp : ∀ {A B C : CobObj F E d l}, CobHom A B → CobHom B C → CobHom A C
  | _, _, _, .id _, g => g
  | _, _, _, .bordism W, .id _ => .bordism W
  | _, _, _, .bordism W, .bordism W' => .bordism (W.comp W')

/-- Pullback of a morphism along a map of extended simplices. -/
def pullback (f : Fin (m + 1) → Fin (l + 1)) :
    CobHom A B → CobHom (A.pullback f) (B.pullback f)
  | .id _ => .id _
  | .bordism W => .bordism (W.pullback f)

theorem graph?_pullback (f : Fin (m + 1) → Fin (l + 1)) (g : CobHom A B) :
    (g.pullback f).graph? = g.graph?.map (GraphInf.map f ⁻¹' ·) := by
  cases g <;> rfl

end CobHom

instance : Category (CobObj F E d l) where
  Hom := CobHom
  id := CobHom.id
  comp := CobHom.comp
  id_comp _ := rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by
    cases f with
    | id => rfl
    | bordism U =>
      cases g with
      | id => rfl
      | bordism V =>
        cases h with
        | id => rfl
        | bordism W =>
          exact congrArg CobHom.bordism (Bordism.ext (by simp [Bordism.comp, Set.union_assoc]))

/-- Pullback along a map of extended simplices is a functor. -/
def pullbackFunctor (f : Fin (m + 1) → Fin (l + 1)) : CobObj F E d l ⥤ CobObj F E d m where
  obj := CobObj.pullback f
  map g := CobHom.pullback f g
  map_id _ := rfl
  map_comp g h := by
    cases g with
    | id => rfl
    | bordism U =>
      cases h with
      | id => rfl
      | bordism V => exact congrArg CobHom.bordism (Bordism.ext rfl)

/-- The graph is not changed by identifications of the objects. -/
theorem CobHom.graph?_eqToHom {A A' B B' : CobObj F E d l} (hA : A = A') (hB : B' = B)
    (g : A' ⟶ B') : CobHom.graph? (eqToHom hA ≫ g ≫ eqToHom hB) = CobHom.graph? g := by
  subst hA hB
  simp

variable (F E)

/-- The **cobordism category `Cob_E(d)`** of Galatius, Madsen, Tillmann and Weiss, as a
topological category whose spaces are presented by simplicial sets: its category of `l`-simplices
has as objects the families over `|Δ^l|_e` of pairs of a number and a closed structured
`(d-1)`-manifold in `ℝ^∞` (`CobObj`), and as morphisms the identities and the families of
structured bordisms in `[a₀, a₁] × ℝ^∞` (`Bordism`), composed by union; simplicial operators
act by pullback. For `E = θ*γ_d` it presents `Cob_θ(d)` up to homotopy, structures being bundle
maps rather than strict lifts of the Gauss map through `θ`; they are the strict lifts through a
Serre fibration that replaces `θ`.

See more: gmtw-homotopy-type-cobordism p.5
See more: gmtw-homotopy-type-cobordism p.11
See more: gmtw-homotopy-type-cobordism p.20
Convention: the topology of the source is presented by the simplicial sets of smooth families over extended simplices, the source's sheaf model (§2.2–2.3) of the same spaces; E is any family of vector spaces with a topology on its total space (the source's is θ*γ_d); a structure is a bundle map. -/
def cobordismCategory (d : ℕ) : SimplexCategoryᵒᵖ ⥤ Cat.{0, 0} where
  obj L := Cat.of (CobObj F E d L.unop.len)
  map f := (pullbackFunctor f.unop.toOrderHom).toCatHom
  map_id L := by
    have hobj : ∀ A : CobObj F E d L.unop.len, A.pullback (𝟙 L : L ⟶ L).unop.toOrderHom = A := by
      intro A
      refine CobObj.ext (funext fun s => congrArg A.time (ExtSimplex.map_id s)) ?_
      ext z
      exact Iff.of_eq (congrArg (· ∈ A.cylinder) (GraphInf.map_id z))
    refine Cat.Hom.ext (CategoryTheory.Functor.ext hobj fun A B g => CobHom.ext_graph ?_)
    refine Eq.trans ?_ (CobHom.graph?_eqToHom (hobj A) (hobj B).symm _).symm
    refine (CobHom.graph?_pullback _ g).trans ?_
    cases g with
    | id => rfl
    | bordism W =>
      exact congrArg some (Set.ext fun z => Iff.of_eq (congrArg (· ∈ W.graph) (GraphInf.map_id z)))
  map_comp {L L' L''} f g := by
    have hobj : ∀ A : CobObj F E d L.unop.len, A.pullback (f ≫ g).unop.toOrderHom =
        (A.pullback f.unop.toOrderHom).pullback g.unop.toOrderHom := by
      intro A
      refine CobObj.ext (funext fun s => congrArg A.time
        (ExtSimplex.map_comp (⇑g.unop.toOrderHom) (⇑f.unop.toOrderHom) s)) ?_
      ext z
      exact Iff.of_eq (congrArg (· ∈ A.cylinder)
        (GraphInf.map_comp (⇑g.unop.toOrderHom) (⇑f.unop.toOrderHom) z))
    refine Cat.Hom.ext (CategoryTheory.Functor.ext hobj fun A B h => CobHom.ext_graph ?_)
    refine Eq.trans ?_ (CobHom.graph?_eqToHom (hobj A) (hobj B).symm _).symm
    refine (CobHom.graph?_pullback _ h).trans ?_
    cases h with
    | id => rfl
    | bordism W =>
      exact congrArg some (Set.ext fun z => Iff.of_eq (congrArg (· ∈ W.graph)
        (GraphInf.map_comp (⇑g.unop.toOrderHom) (⇑f.unop.toOrderHom) z)))

/-- The **nerve** of the cobordism category, a simplicial space: at `[p]` the space of chains of
`p` composable morphisms, whose `l`-simplices are the `p`-simplices of the nerve of the category
of `l`-simplices.

If `E = θ*γ_d` for a Serre fibration `θ : B → BO(d)`, it is weakly equivalent, naturally in the
degree, to the nerve of the topological category `C_θ` of embedded cobordisms with lifts of their
Gauss maps, and its realisation to `BC_θ`:
`ComparisonTheorems.CobordismCategory.areWeaklyEquivalent_cobordismNerve`. Every vector bundle `E` of rank
`d` over a paracompact Hausdorff space has a map `θ : X → BO(d)` with `E ≅ θ*γ_d`, and then the same
holds with a Serre fibration that replaces `θ`:
`ComparisonTheorems.CobordismCategory.exists_areWeaklyEquivalent_vectorBundleNerve`.

See more: gmtw-homotopy-type-cobordism p.11
See more: gmtw-homotopy-type-cobordism p.7
Convention: spaces are simplicial sets, the space of p-chains having as l-simplices the p-chains of families over the extended l-simplex. -/
def cobordismNerve (d : ℕ) : HigherCat.NUpleSimplicialSpace.{0} 1 :=
  (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙
    (cobordismCategory F E d ⋙ nerveFunctor).flip

/-- The **classifying space `B Cob_E(d)`** of the cobordism category: the geometric realisation
of its nerve, in simplicial sets the diagonal of the bisimplicial set `([p], [l]) ↦` chains of
`p` composable families over the extended `l`-simplex.

The source's `BC_θ` realises a topological category, whose morphisms are embedded cobordisms with
lifts of their Gauss maps through a Serre fibration `θ`. The space defined here is the source's
second model `B|C_θ|`, from smooth families, with bundle maps to `E = θ*γ_d` in place of lifts. The
source proves that its two models are weakly equivalent (Proposition 2.9). For the space defined
here this is proved in `Canon/Lemmas/CobordismProgram/Proofs/ClassifyingSpace.lean`: it is weakly
equivalent to `BC_θ` for every Serre fibration `θ`
(`CobordismProgram.cobordismClassifyingSpace_areWeaklyEquivalent_embedded`), and for every other
continuous map `θ` to `BO(d)` to `BC_θ'`, where `θ'` is a Serre fibration that replaces `θ`
(`CobordismProgram.exists_isWeakEquivalence_cobordismClassifyingSpace`). Each vector bundle `E` of
rank `d` over a paracompact Hausdorff space is isomorphic to some `θ*γ_d`, and the same holds for it
(`ComparisonTheorems.CobordismCategory.exists_areWeaklyEquivalent_vectorBundleClassifyingSpace`).

See more: gmtw-homotopy-type-cobordism p.11
See more: gmtw-homotopy-type-cobordism p.4
Convention: the realisation is formed in simplicial sets, as the diagonal. -/
def cobordismClassifyingSpace (d : ℕ) : SSet.{0} :=
  (realisation 1).obj (cobordismNerve F E d)

end

end CobordismProgram
