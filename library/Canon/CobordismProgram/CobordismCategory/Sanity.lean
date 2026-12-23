import Canon.CobordismProgram.CobordismCategory
import Canon.CobordismProgram.CobordismCategory.Witnesses.StrictPoint
import Canon.CobordismProgram.CobordismCategory.Witnesses.TopologicalString
import Canon.CobordismProgram.StructuredFamily.Sanity
import Canon.CobordismProgram.TangentialStructure
import Canon.Lemmas.Bordism.Higher.CircleBordism
import Canon.Lemmas.Checks.CobordismProgram.ClassifyingSpace
import Canon.Lemmas.CobordismProgram.CapModel
import Canon.Lemmas.CobordismProgram.FramedCobordismCount
import Canon.Lemmas.CobordismProgram.IsomorphicBundles
import Canon.Lemmas.CobordismProgram.LongManifold.Extension
import Canon.Lemmas.CobordismProgram.ObjectModel
import Canon.Lemmas.CobordismProgram.StrictLifts.FrameLifts
import Canon.Lemmas.CobordismProgram.StrictLifts.FrameReplacement

/-!
# Tests for the cobordism category

Finitely many points and intervals with framings in the cobordism category of the bundle `ℝ` over
a point: composition of intervals, the conditions at the ends, compactness of bordisms, a path
between objects at different times, an arc as a bordism from nothing to two points, a closed
circle as an object and as a bordism, objects from closed manifolds, the empty background space,
and the values of nerve and classifying space in the lowest degrees, among them that a framed point
is not joined to the empty manifold and two opposite ones are. The strings of bordisms of the
topological cobordism category are points of the nerve. For a tangential structure `θ` the objects
and the morphisms are the manifolds with lifts of their Gauss maps through a Serre fibration that
replaces `θ`.
-/

namespace CobordismProgram.CobordismCategorySanity

open CategoryTheory Bundle HigherBord StructuredFamilySanity

noncomputable section

variable {l : ℕ}

/-- The graph space of framed one-dimensional families. -/
abbrev Graph (l : ℕ) : Type := GraphInf (Fin 1 → ℝ) (R 1) 1 l

/-- The line over the point `0` with its constant framing scaled by `u`. -/
def lineGraph (l : ℕ) (u : ℝˣ) : Set (Graph l) :=
  euclideanGraph l (LinearEquiv.smulOfUnit u)

theorem smulOfUnit_apply' (u : ℝˣ) (v : Fin 1 → ℝ) :
    LinearEquiv.smulOfUnit (R := ℝ) (M := Fin 1 → ℝ) u v = (u : ℝ) • v :=
  rfl

/-- A framed point at a smoothly varying time. -/
def point (u : ℝˣ) (a : ExtSimplex l → ℝ) (ha : ExtSimplex.IsSmooth a) :
    CobObj (Fin 1 → ℝ) (R 1) 1 l where
  time := a
  isSmooth_time := ha
  cylinder := lineGraph l u
  translate_mem _ _ hz := hz
  isFamily := isStructuredFamily_euclidean _

/-- The framed interval between two framed points with the same framing. -/
def interval (u : ℝˣ) {a b : ExtSimplex l → ℝ} (ha : ExtSimplex.IsSmooth a)
    (hb : ExtSimplex.IsSmooth b) (hab : ∀ s, a s < b s) :
    Bordism (point u a ha) (point u b hb) where
  graph := lineGraph l u ∩ {z | a (graphParam z) ≤ graphTime z ∧ graphTime z ≤ b (graphParam z)}
  time_lt := hab
  time_le_graphTime _ hz := hz.2.1
  graphTime_le_time _ hz := hz.2.2
  collar_left := ⟨fun s => b s - a s,
    (point u b hb).continuous_time.sub (point u a ha).continuous_time,
    fun s => sub_pos.2 (hab s), fun z (h₁ : a _ ≤ _) (h₂ : _ < a _ + _) =>
      ⟨fun h => h.1, fun h => ⟨h, h₁, by linarith⟩⟩⟩
  collar_right := ⟨fun s => b s - a s,
    (point u b hb).continuous_time.sub (point u a ha).continuous_time,
    fun s => sub_pos.2 (hab s), fun z (h₁ : _ ≤ b _) (h₂ : b _ - _ < _) =>
      ⟨fun h => h.1, fun h => ⟨h, by linarith, h₁⟩⟩⟩
  isFamily := by
    have h := (isStructuredFamily_euclidean (l := l) (LinearEquiv.smulOfUnit u)).restrict
      (isOpen_timeSlab (point u a ha).continuous_time (point u b hb).continuous_time)
      (Set.subset_univ _)
    convert h using 1
    ext z
    exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, hz.2.1.le, hz.2.2.le⟩, hz.2⟩⟩

/-- A constant time. -/
theorem isSmooth_const (c : ℝ) : ExtSimplex.IsSmooth fun _ : ExtSimplex l => c :=
  ⟨fun _ => c, contDiff_const, fun _ => rfl⟩

/-- The point of the framed line at time `t`, with the vector `0`. -/
def lineMem (s : ExtSimplex l) (t : ℝ) : Graph l :=
  (((0, fun _ => t, s), (0, 0)), pt 0)

theorem lineMem_mem (u : ℝˣ) (s : ExtSimplex l) (t : ℝ) : lineMem s t ∈ lineGraph l u :=
  ⟨rfl, rfl, by simp [lineMem, pt]⟩

/-- A framed point exists: the category of framed one-manifolds has a non-empty object. -/
theorem exists_nonempty_object :
    ∃ A : CobObj (Fin 1 → ℝ) (R 1) 1 0, A.cylinder.Nonempty :=
  ⟨point 1 _ (isSmooth_const 0), _, lineMem_mem 1 (ExtSimplex.vertex 0) 0⟩

/-- A framed interval is a morphism from a point at time `0` to one at time `1`, and the
identity is not a bordism. -/
theorem exists_bordism :
    ∃ (A B : CobObj (Fin 1 → ℝ) (R 1) 1 0) (W : Bordism A B),
      A.time (ExtSimplex.vertex 0) = 0 ∧ B.time (ExtSimplex.vertex 0) = 1 ∧ W.graph.Nonempty ∧
        (⟨A, A, 𝟙 A⟩ : Σ A B : CobObj (Fin 1 → ℝ) (R 1) 1 0, A ⟶ B) ≠ ⟨A, B, .bordism W⟩ := by
  refine ⟨_, _, interval 1 (isSmooth_const 0) (isSmooth_const 1) fun _ => one_pos, rfl, rfl,
    ⟨lineMem (ExtSimplex.vertex 0) 0, lineMem_mem _ _ _, le_rfl, zero_le_one⟩, fun h => ?_⟩
  have := congrArg (fun x => x.2.1.time (ExtSimplex.vertex 0)) h
  exact zero_ne_one (α := ℝ) this

/-- The composite of two adjacent intervals is the long interval. -/
theorem interval_comp (u : ℝˣ) {a b c : ExtSimplex l → ℝ} (ha : ExtSimplex.IsSmooth a)
    (hb : ExtSimplex.IsSmooth b) (hc : ExtSimplex.IsSmooth c) (hab : ∀ s, a s < b s)
    (hbc : ∀ s, b s < c s) :
    (CobHom.bordism (interval u ha hb hab) ≫ CobHom.bordism (interval u hb hc hbc) :
      point u a ha ⟶ point u c hc) =
      CobHom.bordism (interval u ha hc fun s => (hab s).trans (hbc s)) := by
  refine congrArg CobHom.bordism (Bordism.ext ?_)
  ext z
  constructor
  · rintro (⟨h, h₁, h₂⟩ | ⟨h, h₁, h₂⟩)
    · exact ⟨h, h₁, h₂.trans (hbc _).le⟩
    · exact ⟨h, (hab _).le.trans h₁, h₂⟩
  · rintro ⟨h, h₁, h₂⟩
    rcases le_total (graphTime z) (b (graphParam z)) with hz | hz
    · exact .inl ⟨h, h₁, hz⟩
    · exact .inr ⟨h, hz, h₂⟩

/-- Identities are neutral. -/
theorem id_comp_bordism {A B : CobObj (Fin 1 → ℝ) (R 1) 1 l} (W : Bordism A B) :
    𝟙 A ≫ (CobHom.bordism W : A ⟶ B) = CobHom.bordism W :=
  rfl

/-- The only endomorphism of an object is its identity: bordisms need strictly increasing
numbers. -/
theorem isEmpty_bordism_self (A : CobObj (Fin 1 → ℝ) (R 1) 1 l) : IsEmpty (Bordism A A) :=
  ⟨fun W => lt_irrefl _ (W.time_lt (ExtSimplex.vertex 0))⟩

/-- A bordism does not go back in time. -/
theorem isEmpty_bordism_backwards (u : ℝˣ) :
    IsEmpty (Bordism (point (l := l) u _ (isSmooth_const 1)) (point u _ (isSmooth_const 0))) :=
  ⟨fun W => absurd (W.time_lt (ExtSimplex.vertex 0)) (not_lt.2 (zero_le_one (α := ℝ)))⟩

/-- An object carries one structure: the line with framings growing in time is no object. -/
theorem cylinder_ne_varying (A : CobObj (Fin 1 → ℝ) (R 1) 1 0) :
    A.cylinder ≠ {z : Graph 0 | z.1.1.1 = 0 ∧ z.1.2.1 = 0 ∧
      z.2 = pt ((1 + (z.1.1.2.1 0) ^ 2) • z.1.2.2)} := by
  intro h
  let z₀ : Graph 0 := (((0, (fun _ => 0), ExtSimplex.vertex 0), (0, fun _ => 1)), pt fun _ => 1)
  have h0 : z₀ ∈ A.cylinder := h ▸ ⟨rfl, rfl, by simp [z₀]⟩
  have h1 := A.translate_mem 1 z₀ h0
  rw [h] at h1
  have h2 := congrArg (fun e : TotalSpace (Fin 1 → ℝ) (R 1) => e.2) h1.2.2
  have h3 := congrFun h2 0
  simp [graphTranslate, z₀, pt] at h3

/-- The structure of a bordism is that of the outgoing object near the end: the unit interval is
no bordism to the point with the framing doubled. -/
theorem not_interval_to_other_framing :
    ¬ ∃ W : Bordism (point (l := 0) 1 _ (isSmooth_const 0))
        (point (Units.mk0 2 two_ne_zero) _ (isSmooth_const 1)),
      W.graph = lineGraph 0 1 ∩ {z | 0 ≤ graphTime z ∧ graphTime z ≤ 1} := by
  rintro ⟨W, hW⟩
  obtain ⟨ε, -, hpos, h⟩ := W.collar_right
  let z : Graph 0 := (((0, (fun _ => 1), ExtSimplex.vertex 0), (0, fun _ => 1)), pt fun _ => 1)
  have hz : z ∈ W.graph := by
    rw [hW]
    exact ⟨⟨rfl, rfl, by simp [z, smulOfUnit_apply']⟩, zero_le_one, le_rfl⟩
  obtain ⟨-, -, he⟩ := (h z le_rfl (sub_lt_self _ (hpos _))).1 hz
  have h2 := congrFun (congrArg (fun e : TotalSpace (Fin 1 → ℝ) (R 1) => e.2) he) 0
  simp [z, pt, smulOfUnit_apply'] at h2

/-- The structure of a bordism is that of the incoming object near the start. -/
theorem not_interval_from_other_framing :
    ¬ ∃ W : Bordism (point (l := 0) (Units.mk0 2 two_ne_zero) _ (isSmooth_const 0))
        (point 1 _ (isSmooth_const 1)),
      W.graph = lineGraph 0 1 ∩ {z | 0 ≤ graphTime z ∧ graphTime z ≤ 1} := by
  rintro ⟨W, hW⟩
  obtain ⟨ε, -, hpos, h⟩ := W.collar_left
  let z : Graph 0 := (((0, (fun _ => 0), ExtSimplex.vertex 0), (0, fun _ => 1)), pt fun _ => 1)
  have hz : z ∈ W.graph := by
    rw [hW]
    exact ⟨⟨rfl, rfl, by simp [z, smulOfUnit_apply']⟩, le_rfl, zero_le_one⟩
  obtain ⟨-, -, he⟩ := (h z le_rfl (lt_add_of_pos_right _ (hpos _))).1 hz
  have h2 := congrFun (congrArg (fun e : TotalSpace (Fin 1 → ℝ) (R 1) => e.2) he) 0
  simp [z, pt, smulOfUnit_apply'] at h2

/-- Finitely many framed points of `ℝ^∞` at a constant time. -/
def pointsObject (l : ℕ) {r : ℕ} (S : Finset (Fin r → ℝ)) (c : ℝ) :
    CobObj (Fin 1 → ℝ) (R 1) 1 l where
  time _ := c
  isSmooth_time := isSmooth_const c
  cylinder := pointsGraph l S
  translate_mem _ _ hz := hz
  isFamily := isStructuredFamily_points S

/-- Objects need be neither connected nor on one axis of `ℝ^∞`: two framed points at the same
time may differ in any coordinate. -/
theorem exists_object_two_points (n : ℕ) :
    ∃ A : CobObj (Fin 1 → ℝ) (R 1) 1 0,
      ∃ z ∈ A.cylinder, ∃ z' ∈ A.cylinder, z.1.1.2 = z'.1.1.2 ∧ z.1.1.1 n ≠ z'.1.1.1 n := by
  let p : Fin (n + 1) → ℝ := Pi.single (Fin.last n) 1
  have hmem : ∀ v ∈ ({0, p} : Finset (Fin (n + 1) → ℝ)),
      (((extendZero (n + 1) v, 0, ExtSimplex.vertex 0), (0, 0)), pt 0) ∈
        pointsGraph (k := 1) 0 ({0, p} : Finset (Fin (n + 1) → ℝ)) :=
    fun v hv => ⟨⟨v, hv, rfl⟩, rfl, rfl⟩
  refine ⟨pointsObject 0 {0, p} 0, _, hmem 0 (by simp), _, hmem p (by simp), rfl, ?_⟩
  have : (⟨n, n.lt_succ_self⟩ : Fin (n + 1)) = Fin.last n := rfl
  simp [extendZero, p, this]

/-- The bordism carries a structure between its ends: the unit interval whose framing is doubled
at the middle time alone, in collars that of its ends, is the graph of no bordism. -/
theorem not_interval_jump :
    ¬ ∃ W : Bordism (point (l := 0) 1 _ (isSmooth_const 0)) (point 1 _ (isSmooth_const 1)),
      W.graph = {z : Graph 0 | z.1.1.1 = 0 ∧ z.1.2.1 = 0 ∧
        z.2 = pt ((if z.1.1.2.1 0 = 1 / 2 then (2 : ℝ) else 1) • z.1.2.2) ∧
        0 ≤ graphTime z ∧ graphTime z ≤ 1} := by
  rintro ⟨W, hW⟩
  obtain ⟨r, M, f, -, ⟨hf, -⟩, hG⟩ := W.isFamily.exists_isFamily_zero
  rw [hW] at hG
  have hex : ∀ t : Set.Ioo (0 : ℝ) 1,
      (((0, fun _ => (t : ℝ), ExtSimplex.vertex 0), (0, fun _ => 1)) :
        Total r 1 0 × ((Fin r → ℝ) × (Fin 1 → ℝ))) ∈ verticalBundle M := by
    intro t
    obtain ⟨q, hq⟩ := (Set.ext_iff.1 hG (((0, fun _ => (t : ℝ), ExtSimplex.vertex 0),
      (0, fun _ => 1)), pt ((if (t : ℝ) = 1 / 2 then (2 : ℝ) else 1) • fun _ => 1))).2
        ⟨⟨rfl, rfl, rfl, t.2.1.le, t.2.2.le⟩, t.2⟩
    have hz : ∀ v : Fin r → ℝ, extendZero r v = 0 → v = 0 := fun v hv =>
      extendZero_injective r (hv.trans (funext fun i => by simp [extendZero]).symm)
    have : q.1 = ((0, fun _ => (t : ℝ), ExtSimplex.vertex 0), (0, fun _ => 1)) :=
      Prod.ext (Prod.ext (hz _ (congrArg (fun y => y.1.1.1) hq))
        (congrArg (fun y => y.1.1.2) hq))
        (Prod.ext (hz _ (congrArg (fun y => y.1.2.1) hq)) (congrArg (fun y => y.1.2.2) hq))
    exact this ▸ q.2
  let g : Set.Ioo (0 : ℝ) 1 → ℝ := fun t =>
    (Bundle.Trivial.homeomorphProd PUnit (Fin 1 → ℝ) (f ⟨_, hex t⟩)).2 0
  have hg : Continuous g := by
    refine (continuous_apply 0).comp (continuous_snd.comp
      ((Homeomorph.continuous _).comp (hf.comp (Continuous.subtype_mk ?_ _))))
    exact (continuous_const.prodMk ((continuous_pi fun _ => continuous_subtype_val).prodMk
      continuous_const)).prodMk continuous_const
  have hval : ∀ t : Set.Ioo (0 : ℝ) 1, g t = if (t : ℝ) = 1 / 2 then 2 else 1 := by
    intro t
    obtain ⟨⟨-, -, he, -⟩, -⟩ := (Set.ext_iff.1 hG _).1 ⟨⟨_, hex t⟩, rfl⟩
    have he' : f ⟨_, hex t⟩ = pt ((if (t : ℝ) = 1 / 2 then (2 : ℝ) else 1) • fun _ => 1) := he
    change (Bundle.Trivial.homeomorphProd PUnit (Fin 1 → ℝ) (f ⟨_, hex t⟩)).2 0 = _
    rw [he']
    simp only [pt, Bundle.Trivial.homeomorphProd_apply]
    split_ifs <;> simp
  let m : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have hev : ∀ᶠ t in nhds m, 3 / 2 < g t := hg.continuousAt.eventually_const_lt (by
    rw [hval, if_pos rfl]
    norm_num)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨δ, hδ, hδε, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ δ < 1 / 2 :=
    ⟨min (ε / 2) (1 / 4), by positivity, by linarith [min_le_left (ε / 2) (1 / 4 : ℝ)],
      by linarith [min_le_right (ε / 2) (1 / 4 : ℝ)]⟩
  have h := hball (y := ⟨1 / 2 + δ, by constructor <;> linarith⟩) (by
    rw [Subtype.dist_eq, Real.dist_eq]
    simpa [m, abs_of_pos hδ] using hδε)
  rw [hval, if_neg (by intro h'; simp at h'; linarith)] at h
  norm_num at h

section General

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d : ℕ} {A B : CobObj F E d l}

/-- The ends of a bordism are its objects: over the incoming number it is the incoming
manifold with its structure, over the outgoing number the outgoing one. -/
theorem mem_graph_iff_of_end (W : Bordism A B) {z : GraphInf F E 1 l} :
    (graphTime z = A.time (graphParam z) → (z ∈ W.graph ↔ z ∈ A.cylinder)) ∧
      (graphTime z = B.time (graphParam z) → (z ∈ W.graph ↔ z ∈ B.cylinder)) := by
  obtain ⟨ε, -, hpos, h⟩ := W.collar_left
  obtain ⟨ε', -, hpos', h'⟩ := W.collar_right
  constructor
  · intro he
    exact h z he.ge (he.trans_lt (lt_add_of_pos_right _ (hpos _)))
  · intro he
    exact h' z he.le ((sub_lt_self _ (hpos' _)).trans_eq he.symm)

/-- The source's families of all morphisms from `A` to `B`, with numbers `a₀ ≤ a₁` that are equal
on an open set of parameters: structured submanifolds `G` over a neighbourhood of the interval from
`a₀` to `a₁` that are products near both ends. They are extended here by the products with the ends
to all times. -/
def IsMorphismFamily (A B : CobObj F E d l) (G : Set (GraphInf F E 1 l)) : Prop :=
  (∀ s, A.time s ≤ B.time s) ∧ IsOpen {s | A.time s = B.time s} ∧
    IsStructuredFamily F E d Set.univ G ∧
    (∃ ε : ExtSimplex l → ℝ, Continuous ε ∧ (∀ s, 0 < ε s) ∧ ∀ z : GraphInf F E 1 l,
      graphTime z < A.time (graphParam z) + ε (graphParam z) → (z ∈ G ↔ z ∈ A.cylinder)) ∧
    ∃ ε : ExtSimplex l → ℝ, Continuous ε ∧ (∀ s, 0 < ε s) ∧ ∀ z : GraphInf F E 1 l,
      B.time (graphParam z) - ε (graphParam z) < graphTime z → (z ∈ G ↔ z ∈ B.cylinder)

/-- A point lies in the product if its translate does. -/
theorem graphTranslate_mem_iff (A : CobObj F E d l) (c : ℝ) (z : GraphInf F E 1 l) :
    graphTranslate c z ∈ A.cylinder ↔ z ∈ A.cylinder := by
  refine ⟨fun h => ?_, A.translate_mem c z⟩
  have h' := A.translate_mem (-c) _ h
  have : graphTranslate (-c) (graphTranslate c z) = z := by
    simp [graphTranslate]
  rwa [this] at h'

/-- Objects that are equal at one time are equal. -/
theorem eq_of_mem_iff {A B : CobObj F E d l} (ht : A.time = B.time)
    (h : ∀ z, graphTime z = A.time (graphParam z) → (z ∈ A.cylinder ↔ z ∈ B.cylinder)) :
    A = B := by
  refine CobObj.ext ht (Set.ext fun z => ?_)
  rw [← graphTranslate_mem_iff A (A.time (graphParam z) - graphTime z) z,
    ← graphTranslate_mem_iff B (A.time (graphParam z) - graphTime z) z]
  exact h _ (add_sub_cancel _ _)

/-- **The morphisms are those of the source.** Its families with numbers `a₀ ≤ a₁`, equal on an
open set of parameters, are the identities and the bordisms: each is given by exactly one morphism,
continued by the products with the two ends. -/
theorem isMorphismFamily_iff {G : Set (GraphInf F E 1 l)} :
    IsMorphismFamily A B G ↔ ∃! f : A ⟶ B, LongManifold.longGraph f = G := by
  constructor
  · rintro ⟨hle, hopen, hG, ⟨ε, hε, hε0, hl⟩, δ, hδ, hδ0, hr⟩
    have : PreconnectedSpace (ExtSimplex l) :=
      Subtype.preconnectedSpace (convex_hyperplane (f := fun t : Fin (l + 1) → ℝ => ∑ i, t i)
        (IsLinearMap.mk (fun _ _ => Finset.sum_add_distrib) fun _ _ => (Finset.mul_sum ..).symm)
        1).isPreconnected
    rcases isClopen_iff.1 ⟨isClosed_eq A.continuous_time B.continuous_time, hopen⟩ with h | h
    · have hlt : ∀ s, A.time s < B.time s := fun s =>
        (hle s).lt_of_ne fun hs => (h ▸ hs : s ∈ (∅ : Set (ExtSimplex l)))
      let W : Bordism A B :=
        { graph := G ∩ {z | A.time (graphParam z) ≤ graphTime z ∧
            graphTime z ≤ B.time (graphParam z)}
          time_lt := hlt
          time_le_graphTime := fun z hz => hz.2.1
          graphTime_le_time := fun z hz => hz.2.2
          collar_left := by
            refine ⟨fun s => min (ε s) (B.time s - A.time s),
              hε.min (B.continuous_time.sub A.continuous_time),
              fun s => lt_min (hε0 s) (sub_pos.2 (hlt s)), fun z h₁ h₂ => ?_⟩
            have h₃ := lt_min_iff.1 (sub_lt_iff_lt_add'.2 h₂)
            exact (and_iff_left ⟨h₁, ((sub_lt_sub_iff_right _).1 h₃.2).le⟩).trans
              (hl z (sub_lt_iff_lt_add'.1 h₃.1))
          collar_right := by
            refine ⟨fun s => min (δ s) (B.time s - A.time s),
              hδ.min (B.continuous_time.sub A.continuous_time),
              fun s => lt_min (hδ0 s) (sub_pos.2 (hlt s)), fun z h₁ h₂ => ?_⟩
            have h₃ := lt_min_iff.1 (sub_lt_comm.1 h₂)
            exact (and_iff_left ⟨((sub_lt_sub_iff_left _).1 h₃.2).le, h₁⟩).trans
              (hr z (sub_lt_comm.1 h₃.1))
          isFamily := by
            convert hG.restrict (isOpen_timeSlab A.continuous_time B.continuous_time)
              (Set.subset_univ _) using 1
            ext z
            exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, hz.2.1.le, hz.2.2.le⟩, hz.2⟩⟩ }
      have hW : LongManifold.longGraph (CobHom.bordism W : A ⟶ B) = G := by
        ext z
        rcases lt_or_ge (graphTime z) (A.time (graphParam z)) with ha | ha
        · obtain ⟨η, -, hη, hz⟩ :=
            LongManifold.exists_collar_longGraph_left (CobHom.bordism W : A ⟶ B)
          rw [hz z (by linarith [hη (graphParam z)]), hl z (by linarith [hε0 (graphParam z)])]
        · rcases lt_or_ge (B.time (graphParam z)) (graphTime z) with hb | hb
          · obtain ⟨η, -, hη, hz⟩ :=
              LongManifold.exists_collar_longGraph_right (CobHom.bordism W : A ⟶ B)
            rw [hz z (by linarith [hη (graphParam z)]), hr z (by linarith [hδ0 (graphParam z)])]
          · rw [LongManifold.mem_longGraph_bordism W ha hb]
            exact and_iff_left ⟨ha, hb⟩
      refine ⟨CobHom.bordism W, hW, fun f hf => ?_⟩
      obtain ⟨W', rfl⟩ := CobHom.exists_bordism_of_time_ne f fun h' =>
        (hlt (ExtSimplex.vertex 0)).ne (congrFun h' _)
      refine congrArg CobHom.bordism (Bordism.ext (Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩))
      · have h₁ := W'.time_le_graphTime z hz
        have h₂ := W'.graphTime_le_time z hz
        exact ⟨hf ▸ (LongManifold.mem_longGraph_bordism W' h₁ h₂).2 hz, h₁, h₂⟩
      · exact (LongManifold.mem_longGraph_bordism W' hz.2.1 hz.2.2).1 (hf ▸ hz.1)
    · have ht : A.time = B.time := funext fun s => (h ▸ Set.mem_univ s : s ∈ {s | A.time s = B.time s})
      obtain rfl : A = B := eq_of_mem_iff ht fun z hz =>
        (hl z (by linarith [hε0 (graphParam z)])).symm.trans
          (hr z (by rw [← ht]; linarith [hδ0 (graphParam z)]))
      refine ⟨𝟙 A, (LongManifold.longGraph_id A).trans (Set.ext fun z => ?_), fun f _ => ?_⟩
      · rcases lt_or_ge (graphTime z) (A.time (graphParam z) + ε (graphParam z)) with hz | hz
        · exact (hl z hz).symm
        · exact (hr z (by linarith [hε0 (graphParam z), hδ0 (graphParam z)])).symm
      · exact CobHom.ext_graph (CobHom.graph?_eq_none f rfl)
  · rintro ⟨f, rfl, -⟩
    refine ⟨CobHom.time_le f, ?_, LongManifold.isStructuredFamily_longGraph f,
      LongManifold.exists_collar_longGraph_left f, LongManifold.exists_collar_longGraph_right f⟩
    rcases CobHom.time_eq_or_lt f with h | h
    · simp [h]
    · simp [fun s => (h s).ne]

/-- Adding zero coordinates is continuous. -/
theorem continuous_toInf (r k l : ℕ) :
    Continuous (Total.toInf : Total r k l → TotalInf k l) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_snd
  simp only [extendZero]
  split_ifs with h
  · exact (continuous_apply _).comp continuous_fst
  · exact continuous_const

/-- The points of a structured family over a compact part of its base form a compact set. -/
theorem isCompact_points {k : ℕ} {Ω K : Set ((Fin k → ℝ) × ExtSimplex l)}
    {G : Set (GraphInf F E k l)} (h : IsStructuredFamily F E d Ω G) (hK : K ⊆ Ω)
    (hKc : IsCompact K) :
    IsCompact (((fun z : GraphInf F E k l => z.1.1) '' G) ∩ Prod.snd ⁻¹' K) := by
  choose U hUo hsU r M f hM _ hG using h
  choose C hC hCc hCU using fun s => exists_mem_nhds_isClosed_subset ((hUo s).mem_nhds (hsU s))
  obtain ⟨t, -, ht⟩ := hKc.elim_nhds_subcover (fun q => Prod.snd ⁻¹' C q.2)
    fun q _ => continuous_snd.continuousAt.preimage_mem_nhds (hC q.2)
  have e : ((fun z : GraphInf F E k l => z.1.1) '' G) ∩ Prod.snd ⁻¹' K =
      ⋃ q ∈ t, Total.toInf '' (M q.2 ∩ Prod.snd ⁻¹' (K ∩ Prod.snd ⁻¹' C q.2)) := by
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      obtain ⟨q, hq, hyC⟩ := Set.mem_iUnion₂.1 (ht hy)
      obtain ⟨x, hx, hxz⟩ : z.1.1 ∈ Total.toInf '' M q.2 := by
        rw [← image_bundleGraph (f q.2), hG]
        exact ⟨z, ⟨hz, hCU _ hyC⟩, rfl⟩
      have hx2 : x.2 = z.1.1.2 := congrArg Prod.snd hxz
      exact ⟨q, hq, x, ⟨hx, show x.2 ∈ K ∩ Prod.snd ⁻¹' C q.2 from hx2 ▸ ⟨hy, hyC⟩⟩, hxz⟩
    · rintro ⟨q, hq, x, ⟨hx, hxK⟩, rfl⟩
      obtain ⟨z, hz, hzx⟩ :
          x.toInf ∈ (fun z : GraphInf F E k l => z.1.1) '' bundleGraph (f q.2) := by
        rw [image_bundleGraph]
        exact ⟨x, hx, rfl⟩
      rw [hG] at hz
      exact ⟨⟨z, hz.1, hzx⟩, hxK.1⟩
  rw [e]
  exact t.finite_toSet.isCompact_biUnion fun q _ => ((hM q.2).isCompact_inter _
    (fun p hp => ⟨hK hp.1, hCU _ hp.2⟩)
    (hKc.inter_right ((hCc q.2).preimage continuous_snd))).image (continuous_toInf _ _ _)

/-- Bordisms are compact: over a compact set of parameters the underlying submanifolds of a
family of bordisms form a compact set, ends included. -/
theorem isCompact_bordism (W : Bordism A B) {K : Set (ExtSimplex l)} (hK : IsCompact K) :
    IsCompact (((fun z : GraphInf F E 1 l => z.1.1) '' W.graph) ∩ {y | y.2.2 ∈ K}) := by
  obtain ⟨ε, hε, hpos, h⟩ := W.collar_left
  obtain ⟨ε', hε', hpos', h'⟩ := W.collar_right
  have hA := A.continuous_time
  have hB := B.continuous_time
  have hd : ∀ s, 0 < B.time s - A.time s := fun s => sub_pos.2 (W.time_lt s)
  -- three compact regions of the base
  let reg : (ExtSimplex l → ℝ) → (ExtSimplex l → ℝ) → Set ((Fin 1 → ℝ) × ExtSimplex l) :=
    fun u v => {q | q.2 ∈ K ∧ u q.2 ≤ q.1 0 ∧ q.1 0 ≤ v q.2}
  have hreg : ∀ u v, Continuous u → Continuous v → IsCompact (reg u v) := by
    intro u v hu hv
    obtain ⟨lo, hlo⟩ := (hK.image hu).bddBelow
    obtain ⟨hi, hhi⟩ := (hK.image hv).bddAbove
    refine ((isCompact_Icc (a := fun _ : Fin 1 => lo) (b := fun _ => hi)).prod hK).of_isClosed_subset
      ((hK.isClosed.preimage continuous_snd).inter
        ((isClosed_le (hu.comp continuous_snd) ((continuous_apply 0).comp continuous_fst)).inter
          (isClosed_le ((continuous_apply 0).comp continuous_fst) (hv.comp continuous_snd)))) ?_
    rintro q ⟨hq, h₁, h₂⟩
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, hq⟩ <;> rw [Subsingleton.elim i 0]
    · exact (hlo ⟨_, hq, rfl⟩).trans h₁
    · exact h₂.trans (hhi ⟨_, hq, rfl⟩)
  set u : ExtSimplex l → ℝ := fun s => A.time s + min (ε s) (B.time s - A.time s) / 2 with hu
  set v : ExtSimplex l → ℝ := fun s => B.time s - min (ε' s) (B.time s - A.time s) / 2 with hv
  have huc : Continuous u := hA.add ((hε.min (hB.sub hA)).div_const 2)
  have hvc : Continuous v := hB.sub ((hε'.min (hB.sub hA)).div_const 2)
  have hu' : ∀ s, A.time s < u s ∧ u s < A.time s + ε s ∧ u s < B.time s := fun s => by
    have := min_le_left (ε s) (B.time s - A.time s)
    have := min_le_right (ε s) (B.time s - A.time s)
    have := lt_min (hpos s) (hd s)
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hu] <;> linarith
  have hv' : ∀ s, v s < B.time s ∧ B.time s - ε' s < v s ∧ A.time s < v s := fun s => by
    have := min_le_left (ε' s) (B.time s - A.time s)
    have := min_le_right (ε' s) (B.time s - A.time s)
    have := lt_min (hpos' s) (hd s)
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hv] <;> linarith
  have e : ((fun z : GraphInf F E 1 l => z.1.1) '' W.graph) ∩ {y | y.2.2 ∈ K} =
      (((fun z : GraphInf F E 1 l => z.1.1) '' A.cylinder) ∩ Prod.snd ⁻¹' reg A.time u) ∪
      ((((fun z : GraphInf F E 1 l => z.1.1) ''
          (W.graph ∩ {z | z.1.1.2 ∈ timeSlab A.time B.time})) ∩ Prod.snd ⁻¹' reg u v) ∪
        (((fun z : GraphInf F E 1 l => z.1.1) '' B.cylinder) ∩ Prod.snd ⁻¹' reg v B.time)) := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hzK⟩
      rcases le_or_gt (graphTime z) (u (graphParam z)) with h1 | h1
      · exact .inl ⟨⟨z, (h z (W.time_le_graphTime z hz) (h1.trans_lt (hu' _).2.1)).1 hz, rfl⟩,
          hzK, W.time_le_graphTime z hz, h1⟩
      rcases le_or_gt (graphTime z) (v (graphParam z)) with h2 | h2
      · exact .inr (.inl ⟨⟨z, ⟨hz, (hu' _).1.trans h1, h2.trans_lt (hv' _).1⟩, rfl⟩, hzK, h1.le,
          h2⟩)
      · exact .inr (.inr ⟨⟨z, (h' z (W.graphTime_le_time z hz) ((hv' _).2.1.trans h2)).1 hz, rfl⟩,
          hzK, h2.le, W.graphTime_le_time z hz⟩)
    · rintro (⟨⟨z, hz, rfl⟩, hzK, h1, h2⟩ | ⟨⟨z, hz, rfl⟩, hzK, -, -⟩ | ⟨⟨z, hz, rfl⟩, hzK, h1, h2⟩)
      · exact ⟨⟨z, (h z h1 ((h2 : graphTime z ≤ _).trans_lt (hu' _).2.1)).2 hz, rfl⟩, hzK⟩
      · exact ⟨⟨z, hz.1, rfl⟩, hzK⟩
      · exact ⟨⟨z, (h' z h2 ((hv' _).2.1.trans_le h1)).2 hz, rfl⟩, hzK⟩
  rw [e]
  refine (isCompact_points A.isFamily (Set.subset_univ _) (hreg _ _ hA huc)).union
    ((isCompact_points W.isFamily ?_ (hreg _ _ huc hvc)).union
      (isCompact_points B.isFamily (Set.subset_univ _) (hreg _ _ hvc hB)))
  rintro q ⟨-, h1, h2⟩
  exact ⟨(hu' _).1.trans_le h1, h2.trans_lt (hv' _).1⟩

/-- The cylinder of an object is a product of a line with a manifold of dimension `d - 1`: near
each parameter it is the graph of a structure on a family `C` which is invariant under translation
in time, has the time direction as a tangent vector at every point, and whose tangent vectors with
zero time component make, with one more dimension, `d`. -/
theorem exists_cylinder_isProduct (A : CobObj F E d l) (s : ExtSimplex l) :
    ∃ (U : Set (ExtSimplex l)) (r : ℕ) (C : Set (Total r 1 l))
      (f : verticalBundle C → TotalSpace F E), IsOpen U ∧ s ∈ U ∧
      IsFamily d (Set.univ ∩ Prod.snd ⁻¹' U) C ∧
      bundleGraph f = A.cylinder ∩ {z | z.1.1.2.2 ∈ U} ∧
      ∀ x ∈ C, (∀ t : ℝ, (x.1, (fun i => x.2.1 i + t), x.2.2) ∈ C) ∧
        ((0 : Fin r → ℝ), fun _ : Fin 1 => (1 : ℝ)) ∈ verticalSpace C x ∧
        Module.finrank ℝ (LinearMap.ker (((LinearMap.proj 0).comp (LinearMap.snd ℝ (Fin r → ℝ)
          (Fin 1 → ℝ))).domRestrict (verticalSpace C x))) + 1 = d := by
  obtain ⟨U, hU, hs, r, C, f, hC, -, hG⟩ := A.isFamily s
  have hcurve : ∀ x ∈ C, ∀ t : ℝ, (x.1, (fun i => x.2.1 i + t), x.2.2) ∈ C := by
    intro x hx t
    obtain ⟨z, ⟨hz, hzU⟩, hzx⟩ : x.toInf ∈
        (fun z : GraphInf F E 1 l => z.1.1) '' (A.cylinder ∩ {z | z.1.1.2.2 ∈ U}) := by
      rw [← hG, image_bundleGraph]
      exact ⟨x, hx, rfl⟩
    have h : (fun z : GraphInf F E 1 l => z.1.1) (graphTranslate t z) ∈
        (fun z : GraphInf F E 1 l => z.1.1) '' (A.cylinder ∩ {z | z.1.1.2.2 ∈ U}) :=
      Set.mem_image_of_mem _ ⟨A.translate_mem t z hz, hzU⟩
    rw [← hG, image_bundleGraph] at h
    refine Total.toInf_injective.mem_set_image.1 ?_
    convert h using 1
    change (extendZero r x.1, (fun i => x.2.1 i + t), x.2.2) =
      (z.1.1.1, (fun i => z.1.1.2.1 i + t), z.1.1.2.2)
    rw [show z.1.1 = x.toInf from hzx]
    rfl
  refine ⟨U, r, C, f, hU, hs, hC, hG, fun x hx => ⟨hcurve x hx, ?_⟩⟩
  have hv : ((0 : Fin r → ℝ), fun _ : Fin 1 => (1 : ℝ)) ∈ verticalSpace C x := by
    change ((0, fun _ => 1, 0) : Ambient r 1 l) ∈ tangentSpace _ _
    refine mem_tangentSpace_of_hasDerivAt
      (γ := fun t : ℝ => ((x.1, (fun i => x.2.1 i + t), x.2.2.1) : Ambient r 1 l)) ?_ (by
        simp [Total.toAmbient]) (Filter.Eventually.of_forall fun t => ⟨_, hcurve x hx t, rfl⟩)
    exact (hasDerivAt_const 0 x.1).prodMk
      ((hasDerivAt_pi.2 fun i => (hasDerivAt_id 0).const_add (x.2.1 i)).prodMk
        (hasDerivAt_const 0 _))
  refine ⟨hv, ?_⟩
  set L := ((LinearMap.proj 0).comp (LinearMap.snd ℝ (Fin r → ℝ) (Fin 1 → ℝ))).domRestrict
    (verticalSpace C x) with hL
  have hsurj : Function.Surjective L := fun c =>
    ⟨c • ⟨_, hv⟩, by simp [hL]⟩
  have h := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self,
    finrank_verticalSpace hC hx] at h
  omega

/-- An object gives back the source's pair of a number and a closed manifold: the slice of its
cylinder at time zero is a compact submanifold of dimension `d - 1`. -/
theorem exists_slice_isSubmanifold (A : CobObj F E d 0) :
    ∃ (r : ℕ) (C : Set (Total r 1 0)) (f : verticalBundle C → TotalSpace F E),
      bundleGraph f = A.cylinder ∧ IsCompact {x ∈ C | x.2.1 0 = 0} ∧
        IsSubmanifold (d - 1) (Total.toAmbient '' {x ∈ C | x.2.1 0 = 0}) := by
  obtain ⟨U, r, C, f, -, hs, hC, hG, hprod⟩ :=
    exists_cylinder_isProduct A (ExtSimplex.vertex 0)
  obtain rfl : U = Set.univ :=
    Set.eq_univ_of_forall fun s => Subsingleton.elim (ExtSimplex.vertex 0) s ▸ hs
  rw [Set.preimage_univ, Set.inter_univ] at hC
  replace hG : bundleGraph f = A.cylinder := by simpa using hG
  refine ⟨r, C, f, hG, ?_, ?_⟩
  · have : {x ∈ C | x.2.1 0 = 0} = C ∩ Prod.snd ⁻¹' (({0} : Set (Fin 1 → ℝ)) ×ˢ Set.univ) := by
      ext x
      refine and_congr_right fun _ => ⟨fun h => ⟨funext fun i => ?_, trivial⟩, fun h => ?_⟩
      · exact Subsingleton.elim (0 : Fin 1) i ▸ h
      · exact congrFun h.1 0
    rw [this]
    refine hC.isCompact_inter _ (Set.subset_univ _) (isCompact_singleton.prod ?_)
    have : Subsingleton (ExtSimplex 0) := ⟨fun s t => Subtype.ext (funext fun i => by
      have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0
      subst hi
      simpa using s.2.trans t.2.symm)⟩
    exact Set.subsingleton_univ.isCompact
  · rintro e ⟨x, ⟨hx, hx0⟩, rfl⟩
    obtain ⟨-, hv, hker⟩ := hprod x hx
    obtain ⟨-, c, Φ, hc, hΦ, -⟩ := hC.submersion x hx
    have hx' : x.toAmbient ∈ Total.toAmbient '' C := ⟨x, hx, rfl⟩
    let w : Ambient r 1 0 := (0, fun _ => 1, 0)
    let τ : Ambient r 1 0 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ).comp
        ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ))))
    let Ψ : Ambient r 1 0 → Fin (c + 1) → ℝ := fun e => Fin.snoc (Φ e) (τ e)
    have hw : fderiv ℝ Φ x.toAmbient w = 0 := by
      have h : w ∈ tangentSpace (Total.toAmbient '' C) x.toAmbient := hv
      rw [tangentSpace_eq_ker hΦ hx'] at h
      exact h
    obtain ⟨hsm, hsur, U, hU, hxU, hMU⟩ := hΦ
    have hd : HasFDerivAt Ψ (ContinuousLinearMap.pi (Fin.lastCases τ fun i =>
        (ContinuousLinearMap.proj i).comp (fderiv ℝ Φ x.toAmbient))) x.toAmbient := by
      refine hasFDerivAt_pi.2 fun j => ?_
      induction j using Fin.lastCases with
      | last => simpa [Ψ] using τ.hasFDerivAt
      | cast i =>
        simpa [Ψ] using (hasFDerivAt_pi'.1 (hsm.differentiable (by simp)).differentiableAt.hasFDerivAt i)
    refine ⟨c + 1, Ψ, ?_, ?_, ?_, U, hU, hxU, ?_⟩
    · rw [finrank_ambient] at hc ⊢
      omega
    · refine contDiff_pi.2 fun j => ?_
      induction j using Fin.lastCases with
      | last => simpa [Ψ] using τ.contDiff
      | cast i => simpa [Ψ] using contDiff_pi.1 hsm i
    · intro y
      obtain ⟨e, he⟩ := hsur (Fin.init y)
      refine ⟨e + (y (Fin.last c) - τ e) • w, ?_⟩
      rw [hd.fderiv]
      ext j
      induction j using Fin.lastCases with
      | last => simp [τ, w]
      | cast i =>
        have hwi := congrFun hw i
        have hei := congrFun he i
        simp only [Pi.zero_apply] at hwi
        simp [Fin.init] at hei
        simp [hwi, hei]
    · ext e
      constructor
      · rintro ⟨⟨y, ⟨hy, hy0⟩, rfl⟩, heU⟩
        refine ⟨funext fun j => ?_, heU⟩
        have hΦ0 : Φ y.toAmbient = 0 :=
          ((Set.ext_iff.1 hMU _).1 ⟨⟨y, hy, rfl⟩, heU⟩).1
        induction j using Fin.lastCases with
        | last => simpa [Ψ, τ, Total.toAmbient] using hy0
        | cast i => simpa [Ψ] using congrFun hΦ0 i
      · rintro ⟨he, heU⟩
        have hΦ0 : Φ e = 0 := funext fun i => by simpa [Ψ] using congrFun he i.castSucc
        obtain ⟨⟨y, hy, rfl⟩, -⟩ := (Set.ext_iff.1 hMU e).2 ⟨hΦ0, heU⟩
        refine ⟨⟨y, ⟨hy, ?_⟩, rfl⟩, heU⟩
        simpa [Ψ, τ, Total.toAmbient] using congrFun he (Fin.last c)

/-- The time of an object varies continuously. -/
theorem continuous_time (A : CobObj F E d l) : Continuous A.time :=
  A.continuous_time

open scoped ContDiff in
/-- Along a path of objects the time is a smooth function of the real line, without corners. -/
theorem contDiff_time (A : CobObj F E d 1) :
    ContDiff ℝ ∞ fun t : ℝ => A.time ⟨![1 - t, t], by simp⟩ := by
  obtain ⟨G, hG, hGA⟩ := A.isSmooth_time
  simp only [← hGA]
  exact hG.comp (contDiff_pi.2 (Fin.forall_fin_two.2 ⟨contDiff_const.sub contDiff_id, contDiff_id⟩))

end General

/-- A path of objects joins points at different times: the numbers carry the usual topology of
the real line. -/
theorem exists_path_between_times (a b : ℝ) :
    ∃ A : CobObj (Fin 1 → ℝ) (R 1) 1 1, A.cylinder.Nonempty ∧
      A.time (ExtSimplex.vertex 0) = a ∧ A.time (ExtSimplex.vertex 1) = b := by
  refine ⟨point 1 (fun s => a * s.1 0 + b * s.1 1) ⟨fun x => a * x 0 + b * x 1, ?_, fun _ => rfl⟩,
    ⟨_, lineMem_mem 1 (ExtSimplex.vertex 0) 0⟩, ?_, ?_⟩
  · exact (contDiff_const.mul (contDiff_apply ℝ ℝ 0)).add (contDiff_const.mul (contDiff_apply ℝ ℝ 1))
  · simp [point, ExtSimplex.vertex]
  · simp [point, ExtSimplex.vertex]

/-- Pullback to a vertex takes the member there: the time at the second vertex of the pullback
along the last vertex is the time at that vertex. -/
theorem pullback_time {d : ℕ} (A : CobObj (Fin 1 → ℝ) (R 1) d 1) :
    (A.pullback (fun _ : Fin 1 => 1)).time (ExtSimplex.vertex 0) =
      A.time (ExtSimplex.vertex 1) := by
  refine congrArg A.time (Subtype.ext ?_)
  funext j
  fin_cases j <;> simp [ExtSimplex.map, ExtSimplex.pushforward, ExtSimplex.vertex]

/-- Over the empty space there are only empty manifolds. -/
theorem cylinder_eq_empty {d : ℕ}
    (A : CobObj (Fin 1 → ℝ) (Bundle.Trivial Empty (Fin 1 → ℝ)) d l) : A.cylinder = ∅ :=
  Set.eq_empty_of_forall_notMem fun z _ => z.2.proj.elim

/-- The bundle over the empty space. -/
abbrev Z : Empty → Type := Bundle.Trivial Empty (Fin 1 → ℝ)

/-- The family of empty objects with given numbers. -/
def emptyObject {d : ℕ} (a : ExtSimplex l → ℝ) (ha : ExtSimplex.IsSmooth a) :
    CobObj (Fin 1 → ℝ) Z d l where
  time := a
  isSmooth_time := ha
  cylinder := ∅
  translate_mem _ _ hz := hz
  isFamily := IsStructuredFamily.empty _

/-- The empty bordism between two empty objects at increasing times. -/
def emptyBordism {d : ℕ} {a b : ExtSimplex l → ℝ} (ha : ExtSimplex.IsSmooth a)
    (hb : ExtSimplex.IsSmooth b) (hab : ∀ s, a s < b s) :
    Bordism (emptyObject (d := d) a ha) (emptyObject b hb) where
  graph := ∅
  time_lt := hab
  time_le_graphTime _ h := h.elim
  graphTime_le_time _ h := h.elim
  collar_left := ⟨fun _ => 1, continuous_const, fun _ => one_pos, fun _ _ _ => Iff.rfl⟩
  collar_right := ⟨fun _ => 1, continuous_const, fun _ => one_pos, fun _ _ _ => Iff.rfl⟩
  isFamily := by
    rw [Set.empty_inter]
    exact IsStructuredFamily.empty _

/-- Morphisms need not be products: the framed circle is a bordism from the empty object to
itself at a later time. At its highest point the tangent vector is horizontal in time, so a
bordism need not submerse onto the time axis. -/
theorem exists_closed_bordism :
    ∃ (A B : CobObj (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1))) 1 0) (W : Bordism A B),
      A.cylinder = ∅ ∧ B.cylinder = ∅ ∧ ∃ z ∈ W.graph, z.1.2.2 = 0 ∧ z.1.2.1 0 = 1 := by
  let F := EuclideanSpace ℝ (Fin 1)
  let obj : ℝ → CobObj F (Bundle.Trivial PUnit.{1} F) 1 0 := fun c =>
    { time := fun _ => c
      isSmooth_time := isSmooth_const c
      cylinder := ∅
      translate_mem := fun _ _ hz => hz
      isFamily := IsStructuredFamily.empty _ }
  let f : verticalBundle circleSet → TotalSpace F (Bundle.Trivial PUnit.{1} F) :=
    fun q => ⟨PUnit.unit, circleFraming q.1.1 q.1.2⟩
  have height : ∀ z ∈ bundleGraph f, 3 / 8 ≤ graphTime z ∧ graphTime z ≤ 5 / 8 := by
    rintro _ ⟨q, rfl⟩
    exact circleSet_height q.2.1
  have hfam : IsFamily 1 (timeSlab (fun _ : ExtSimplex 0 => (0 : ℝ)) fun _ => 1) circleSet := by
    refine ⟨fun x hx => ?_, fun K _ hK =>
      isCompact_inter_preimage_of_isBounded isBounded_fst_circleSet
        (fun _ hx _ => isClosed_circleSet.closure_subset hx)
        (K := K) (fun q _ => Set.mem_univ q) hK, PBordSimplex.circle.submersion⟩
    obtain ⟨h₁, h₂⟩ := circleSet_height hx
    exact ⟨lt_of_lt_of_le (by norm_num) h₁, lt_of_le_of_lt h₂ (by norm_num)⟩
  have hbun : IsBundleMap F circleSet f :=
    ⟨(Bundle.Trivial.isInducing_toProd PUnit.{1} F).continuous_iff.2
      (continuous_const.prodMk (continuous_circleFraming.comp continuous_subtype_val)),
      fun x => ⟨PUnit.unit, circleTriv x, fun _ => rfl⟩⟩
  let W : Bordism (obj 0) (obj 1) :=
    { graph := bundleGraph f
      time_lt := fun _ => one_pos
      time_le_graphTime := fun z hz => le_trans (by norm_num) (height z hz).1
      graphTime_le_time := fun z hz => (height z hz).2.trans (by norm_num)
      collar_left := ⟨fun _ => 1 / 4, continuous_const, fun _ => by norm_num, fun z _ h₂ =>
        iff_of_false (fun h => by
          have := (height z h).1
          change graphTime z < 0 + 1 / 4 at h₂
          linarith) id⟩
      collar_right := ⟨fun _ => 1 / 4, continuous_const, fun _ => by norm_num, fun z _ h₂ =>
        iff_of_false (fun h => by
          have := (height z h).2
          change 1 - 1 / 4 < graphTime z at h₂
          linarith) id⟩
      isFamily := .of_isFamily hfam hbun (Set.inter_eq_left.2 fun z hz => by
        obtain ⟨q, rfl⟩ := hz
        exact hfam.mem_domain _ q.2.1).symm }
  refine ⟨obj 0, obj 1, W, rfl, rfl, _, ⟨⟨((fun _ => 0, (fun _ => 5 / 8, ExtSimplex.vertex 0)),
    (fun _ => 1, 0)), ?_, ?_⟩, rfl⟩, rfl, ?_⟩
  · change (0 : ℝ) ^ 2 + (5 / 8 - 1 / 2) ^ 2 = 1 / 64
    norm_num
  · exact (mem_verticalSpace_circleSet (by norm_num [circleSet]) _).2 (by norm_num)
  · simp [extendZero]

/-- The classifying space over the empty space is not empty: it has the empty objects. -/
theorem nonempty_classifyingSpace_empty (d : ℕ) :
    Nonempty ((cobordismClassifyingSpace (Fin 1 → ℝ) Z d).obj
      (Opposite.op (SimplexCategory.mk 0))) :=
  ⟨ComposableArrows.mk₀ (emptyObject (l := 0) _ (isSmooth_const 0))⟩

/-- Composition is the union of the structured submanifolds. -/
theorem graph_comp {d : ℕ} {A B C : CobObj (Fin 1 → ℝ) (R 1) d l} (U : Bordism A B)
    (V : Bordism B C) :
    CobHom.graph? (CategoryStruct.comp (X := A) (Y := B) (Z := C) (CobHom.bordism U)
      (CobHom.bordism V)) =
      some (U.graph ∪ V.graph) :=
  rfl

/-- A path of bordisms: intervals whose length varies. -/
theorem exists_path_of_bordisms :
    ∃ (A B : CobObj (Fin 1 → ℝ) (R 1) 1 1) (W : Bordism A B), W.graph.Nonempty ∧
      B.time (ExtSimplex.vertex 0) - A.time (ExtSimplex.vertex 0) = 1 ∧
      B.time (ExtSimplex.vertex 1) - A.time (ExtSimplex.vertex 1) = 2 := by
  have hb : ExtSimplex.IsSmooth fun s : ExtSimplex 1 => 1 + (s.1 1) ^ 2 :=
    ⟨fun x => 1 + (x 1) ^ 2, contDiff_const.add ((contDiff_apply ℝ ℝ 1).pow 2), fun _ => rfl⟩
  refine ⟨_, _, interval 1 (isSmooth_const 0) hb fun s => by positivity,
    ⟨lineMem (ExtSimplex.vertex 0) 0, lineMem_mem _ _ _, le_rfl, ?_⟩, ?_, ?_⟩
  · change (0 : ℝ) ≤ 1 + _
    positivity
  · simp [point, ExtSimplex.vertex]
  · norm_num [point, ExtSimplex.vertex]

/-- The manifolds of a family of objects are compact, uniformly over compact sets of
parameters. -/
theorem isCompact_object {d : ℕ} (A : CobObj (Fin 1 → ℝ) (R 1) d l) {K : Set (ExtSimplex l)}
    (hK : IsCompact K) (c : ℝ) :
    IsCompact (((fun z : Graph l => z.1.1) '' A.cylinder) ∩ Prod.snd ⁻¹' ({fun _ => c} ×ˢ K)) :=
  isCompact_points A.isFamily (Set.subset_univ _) (isCompact_singleton.prod hK)

/-- A line bundle gives structures to curves only: surfaces have none, so that in dimension two
every object is empty. -/
theorem cylinder_eq_empty_of_rank (A : CobObj (Fin 1 → ℝ) (R 1) 2 l) : A.cylinder = ∅ :=
  Set.eq_empty_of_forall_notMem fun z hz => by
    have h : Module.finrank ℝ (Fin 1 → ℝ) = 2 := finrank_fibre A.isFamily hz
    simp at h

/-- The linear equations of a point moving along the first axis with the barycentric coordinate of
the second vertex. -/
def movingEquation : Ambient 1 1 1 →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i => if i = 0 then
      (ContinuousLinearMap.proj 0).comp (Ambient.simplexSum 1 1 1)
    else (ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 2 → ℝ))) -
      (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
        ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 2 → ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 2 → ℝ))))

/-- Objects are submanifolds of `ℝ^∞` that move in a family: a framed point travels from the
origin to the first unit vector, so that a path of objects joins different positions. -/
theorem exists_path_between_positions :
    ∃ A : CobObj (Fin 1 → ℝ) (R 1) 1 1,
      (∃ z ∈ A.cylinder, graphParam z = ExtSimplex.vertex 0 ∧ z.1.1.1 0 = 0) ∧
      ∃ z ∈ A.cylinder, graphParam z = ExtSimplex.vertex 1 ∧ z.1.1.1 0 = 1 := by
  let L := movingEquation
  have hL : ∀ e : Ambient 1 1 1, L e = ![∑ i, e.2.2 i, e.1 0 - e.2.2 1] := fun e =>
    funext fun i => by fin_cases i <;> simp [L, movingEquation, Ambient.simplexSum_apply, Fin.sum_univ_two]
  have hsurj : Function.Surjective L := fun w =>
    ⟨((fun _ => w 1), 0, ![w 0, 0]), by rw [hL]; ext i; fin_cases i <;> simp⟩
  let C : Set (Total 1 1 1) := {x | x.1 0 = x.2.2.1 1}
  have hC : Total.toAmbient '' C = {e | L e = ![1, 0]} := by
    ext e
    simp only [Set.mem_ofPred_eq, hL]
    constructor
    · rintro ⟨x, hx, rfl⟩
      ext i
      fin_cases i
      · exact x.2.2.2
      · exact sub_eq_zero.2 hx
    · intro he
      exact ⟨(e.1, e.2.1, ⟨e.2.2, congrFun he 0⟩), sub_eq_zero.1 (congrFun he 1), rfl⟩
  have hU : Total.toAmbient '' C ∩ Set.univ = {e | L e = ![1, 0]} ∩ Set.univ := by rw [hC]
  have hfam : IsFamily 1 Set.univ C := by
    refine ⟨fun _ _ => trivial, fun K _ hK => ?_, fun x hx => ?_⟩
    · have hσ : C ∩ Prod.snd ⁻¹' K =
          (fun q : (Fin 1 → ℝ) × ExtSimplex 1 => ((fun _ => q.2.1 1, q) : Total 1 1 1)) '' K := by
        ext x
        constructor
        · rintro ⟨hx, hxK⟩
          exact ⟨x.2, hxK, Prod.ext (funext fun i => Subsingleton.elim 0 i ▸ hx.symm) rfl⟩
        · rintro ⟨q, hq, rfl⟩
          exact ⟨rfl, hq⟩
      rw [hσ]
      exact hK.image ((continuous_pi fun _ => (continuous_apply 1).comp
        (continuous_subtype_val.comp continuous_snd)).prodMk continuous_id)
    · refine isSubmersiveOnAt_affine L ![1, 0] hsurj ?_ isOpen_univ (Set.mem_univ _) hU _ _
        ?_ ?_ ?_
      · rw [finrank_ambient]
      · exact (Set.ext_iff.1 hC _).1 ⟨x, hx, rfl⟩
      · intro e he
        rw [hL] at he
        change e.2.2 ∈ simplexDirection 1
        rw [mem_simplexDirection]
        exact congrFun he 0
      · intro w hw
        refine ⟨((fun _ => w 1), 0, w), ?_, rfl⟩
        rw [mem_simplexDirection] at hw
        rw [hL]
        ext i
        fin_cases i
        · exact hw
        · exact sub_self _
  have hvert : ∀ x ∈ C, ∀ v : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      v ∈ verticalSpace C x ↔ v.1 = 0 := by
    intro x hx v
    change _ ∈ tangentSpace _ _ ↔ _
    rw [tangentSpace_eq_ker (isLocalEquation_affine L ![1, 0] hsurj isOpen_univ
      (Set.mem_univ _) hU) ⟨x, hx, rfl⟩, fderiv_clm_sub_const, LinearMap.mem_ker]
    change L ((v.1, v.2, 0) : Ambient 1 1 1) = 0 ↔ _
    rw [hL]
    constructor
    · intro h
      funext i
      rw [Subsingleton.elim i 0]
      simpa using congrFun h 1
    · intro h
      ext i
      fin_cases i <;> simp [h]
  let f : verticalBundle C → TotalSpace (Fin 1 → ℝ) (R 1) := fun q => pt q.1.2.2
  have hf : IsBundleMap (Fin 1 → ℝ) C f := by
    refine ⟨(Bundle.Trivial.homeomorphProd PUnit (Fin 1 → ℝ)).symm.continuous.comp
      (continuous_const.prodMk (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))),
      fun x => ?_⟩
    let U : verticalSpace C x.1 ≃ₗ[ℝ] (Fin 1 → ℝ) :=
      { toFun := fun v => v.1.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun w => ⟨(0, w), (hvert x.1 x.2 _).2 rfl⟩
        left_inv := fun v => Subtype.ext (Prod.ext ((hvert x.1 x.2 _).1 v.2).symm rfl)
        right_inv := fun _ => rfl }
    exact ⟨PUnit.unit, U, fun v => rfl⟩
  refine ⟨{ time := fun _ => 0
            isSmooth_time := isSmooth_const 0
            cylinder := bundleGraph f
            translate_mem := ?_
            isFamily := .of_isFamily hfam hf rfl },
    ⟨_, ⟨⟨((fun _ => 0, (0, ExtSimplex.vertex 0)), 0), ?_, Submodule.zero_mem _⟩, rfl⟩, rfl, ?_⟩,
    _, ⟨⟨((fun _ => 1, (0, ExtSimplex.vertex 1)), 0), ?_, Submodule.zero_mem _⟩, rfl⟩, rfl, ?_⟩
  · rintro c _ ⟨q, rfl⟩
    let x' : Total 1 1 1 := (q.1.1.1, fun i => q.1.1.2.1 i + c, q.1.1.2.2)
    have hx' : x' ∈ C := q.2.1
    exact ⟨⟨(x', q.1.2), hx', (hvert x' hx' _).2 ((hvert _ q.2.1 _).1 q.2.2)⟩, rfl⟩
  · simp [C, ExtSimplex.vertex]
  · simp [Total.toInf, extendZero]
  · simp [C, ExtSimplex.vertex]
  · simp [Total.toInf, extendZero]

/-- Morphisms go forward in time. -/
theorem time_le_of_hom {A B : CobObj (Fin 1 → ℝ) (R 1) 1 0} (f : A ⟶ B) (s : ExtSimplex 0) :
    A.time s ≤ B.time s := by
  cases (f : CobHom A B) with
  | id => rfl
  | bordism W => exact (W.time_lt s).le

/-- A morphism need not be a product and may have ends: two points of the first axis with
opposite framings bound an arc from the empty object, which turns back where its tangent line is
horizontal. -/
theorem exists_cap :
    ∃ (A B : CobObj (Fin 1 → ℝ) (R 1) 1 0) (W : Bordism A B),
      A.cylinder = ∅ ∧
      (∀ z, z ∈ B.cylinder ↔ ∃ v b : ℝ, (v = 1 ∨ v = -1) ∧
        z.1.1.1 = extendZero 1 (fun _ => v) ∧ z.1.2.1 = extendZero 1 (fun _ => (0 : ℝ)) ∧
        z.1.2.2 = (fun _ => b) ∧ z.2 = TotalSpace.mk PUnit.unit (fun _ => 2 * v * b)) ∧
      ∃ z ∈ W.graph, z.1.2.2 = 0 ∧ z.2.snd ≠ (0 : Fin 1 → ℝ) := by
  obtain ⟨A, B, W, -, -, h⟩ := CobordismProgram.exists_cap
  exact ⟨A, B, W, h⟩

/-- A closed manifold with a structure on the sum of a line and its tangent bundle gives an
object at every time, namely the product with the line: the source's pairs of a number and a
manifold are all objects. -/
theorem exists_object_of_isSubmanifold {X : Type} {F : Type} {E : X → Type}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] {r d : ℕ}
    {M : Set (Fin r → ℝ)} (hM : IsSubmanifold d M) (hc : IsCompact M)
    (σ : (Fin r → ℝ) × ((Fin r → ℝ) × ℝ) → TotalSpace F E)
    (hσ : ContinuousOn σ {q | q.1 ∈ M ∧ q.2.1 ∈ tangentSpace M q.1})
    (hlin : ∀ p ∈ M, ∃ (b : X) (L : (tangentSpace M p × ℝ) ≃ₗ[ℝ] E b),
      ∀ w : tangentSpace M p × ℝ, σ (p, ((w.1 : Fin r → ℝ), w.2)) = TotalSpace.mk' F b (L w))
    (a : ℝ) :
    ∃ A : CobObj F E (d + 1) 0, (∀ s, A.time s = a) ∧ ∀ z, z ∈ A.cylinder ↔
      ∃ p ∈ M, ∃ v ∈ tangentSpace M p, ∃ t b : ℝ,
        z = (((extendZero r p, fun _ => t, graphParam z), (extendZero r v, fun _ => b)),
          σ (p, (v, b))) :=
  exists_cobObj_of_isSubmanifold hM hc σ hσ hlin a

/-- A closed manifold of positive dimension is an object: the framed circle of the plane, in the
category of framed surfaces. -/
theorem exists_object_circle :
    ∃ A : CobObj (Fin 2 → ℝ) (R 2) 2 0,
      (∃ z ∈ A.cylinder, z.1.1.1 0 = 1) ∧ ∃ z ∈ A.cylinder, z.1.1.1 1 = 1 := by
  obtain ⟨A, -, hA⟩ := exists_cobObj_unitCircle 0
  have hp : ∀ u ∈ unitCircle, ∃ z ∈ A.cylinder, z.1.1.1 = extendZero 2 u := fun u hu =>
    ⟨(((extendZero 2 u, (fun _ => 0), ExtSimplex.vertex 0), (extendZero 2 0, fun _ => 0)),
      TotalSpace.mk PUnit.unit ![0, u 0 * (0 : Fin 2 → ℝ) 1 - u 1 * (0 : Fin 2 → ℝ) 0]),
      (hA _).2 ⟨u, hu, 0, by simp, 0, 0, rfl⟩, rfl⟩
  obtain ⟨z, hz, hz'⟩ := hp ![1, 0] (by simp [unitCircle])
  obtain ⟨z₁, hz₁, hz₁'⟩ := hp ![0, 1] (by simp [unitCircle])
  exact ⟨A, ⟨z, hz, by simp [hz', extendZero]⟩, z₁, hz₁, by simp [hz₁', extendZero]⟩

section Values

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d : ℕ}

/-- The vertices of the classifying space are the objects. -/
def classifyingSpaceVertices :
    (cobordismClassifyingSpace F E d).obj (Opposite.op (SimplexCategory.mk 0)) ≃
      CobObj F E d 0 where
  toFun x := x.obj 0
  invFun A := ComposableArrows.mk₀ A
  left_inv _ := ComposableArrows.ext₀ rfl
  right_inv _ := rfl

/-- The space of objects is the simplicial set of families of objects. -/
def nerveObjects (l : ℕ) :
    ((cobordismNerve F E d).obj (Opposite.op fun _ => SimplexCategory.mk 0)).obj
      (Opposite.op (SimplexCategory.mk l)) ≃ CobObj F E d l where
  toFun x := x.obj 0
  invFun A := ComposableArrows.mk₀ A
  left_inv _ := ComposableArrows.ext₀ rfl
  right_inv _ := rfl

/-- The space of one-step chains consists of the morphisms of the category of that level. -/
def nerveMorphisms (l : ℕ) :
    ((cobordismNerve F E d).obj (Opposite.op fun _ => SimplexCategory.mk 1)).obj
      (Opposite.op (SimplexCategory.mk l)) ≃ Σ A B : CobObj F E d l, A ⟶ B where
  toFun x := ⟨x.obj 0, x.obj 1, x.map' 0 1⟩
  invFun y := ComposableArrows.mk₁ y.2.2
  left_inv x := ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  right_inv _ := rfl

/-- The edges of the classifying space are the families over the extended one-simplex of
morphisms. -/
def classifyingSpaceEdges :
    (cobordismClassifyingSpace F E d).obj (Opposite.op (SimplexCategory.mk 1)) ≃
      Σ A B : CobObj F E d 1, A ⟶ B :=
  nerveMorphisms 1

/-- The ends of an edge of the classifying space are taken in both directions at once: the
source is the source family at the first vertex, the target the target family at the second. -/
theorem classifyingSpace_faces
    (x : (cobordismClassifyingSpace F E d).obj (Opposite.op (SimplexCategory.mk 1))) :
    classifyingSpaceVertices ((cobordismClassifyingSpace F E d).map
        (SimplexCategory.δ (1 : Fin 2)).op x) = (x.obj 0).pullback (fun _ : Fin 1 => 0) ∧
      classifyingSpaceVertices ((cobordismClassifyingSpace F E d).map
        (SimplexCategory.δ (0 : Fin 2)).op x) = (x.obj 1).pullback (fun _ : Fin 1 => 1) := by
  constructor <;>
  · refine congrArg (fun f => CobObj.pullback f _) (funext fun i => ?_)
    fin_cases i
    rfl

variable (F E d) in
/-- The nerve of the category of single manifolds and bordisms maps to the classifying space, by
constant families. -/
def constantFamilies : nerve (CobObj F E d 0) ⟶ cobordismClassifyingSpace F E d where
  app k := ((cobordismNerve F E d).obj (Opposite.op fun _ => k.unop)).map
    (SimplexCategory.const k.unop (SimplexCategory.mk 0) 0).op
  naturality k m f := by
    let N := cobordismNerve F E d
    let c k := SimplexCategory.const k (SimplexCategory.mk 0) 0
    let g : (fun _ : Fin 1 => m.unop) ⟶ fun _ => k.unop := fun _ => f.unop
    have h : (c k.unop).op ≫ f = (c m.unop).op := Quiver.Hom.unop_inj rfl
    change (N.map g.op).app _ ≫ (N.obj _).map (c m.unop).op =
      (N.obj _).map (c k.unop).op ≫ (N.obj _).map f ≫ (N.map g.op).app m
    rw [← Category.assoc, ← Functor.map_comp, h, NatTrans.naturality]

/-- Distinct strings of bordisms are distinct simplices. -/
theorem constantFamilies_injective (k : SimplexCategoryᵒᵖ) :
    Function.Injective ((constantFamilies F E d).app k) := by
  let N := (cobordismNerve F E d).obj (Opposite.op fun _ => k.unop)
  let c := SimplexCategory.const k.unop (SimplexCategory.mk 0) 0
  let v := SimplexCategory.const (SimplexCategory.mk 0) k.unop 0
  have h : N.map c.op ≫ N.map v.op = 𝟙 _ := by
    rw [← N.map_comp, ← op_comp, SimplexCategory.isTerminalZero.hom_ext (v ≫ c) (𝟙 _), op_id,
      N.map_id]
  exact Function.LeftInverse.injective (g := N.map v.op) (ConcreteCategory.congr_hom h)

/-- Two bordisms, one after the other, and their union are the sides of a triangle of the
classifying space. -/
theorem nonempty_triangle {A B C : CobObj F E d 0} (f : A ⟶ B) (g : B ⟶ C) :
    Nonempty (SSet.Edge.CompStruct ((nerve.edgeMk f).map (constantFamilies F E d))
      ((nerve.edgeMk g).map (constantFamilies F E d))
      ((nerve.edgeMk (f ≫ g)).map (constantFamilies F E d))) :=
  ((nerve.nonempty_compStruct_iff f g _).2 rfl).map (·.map _)

/-- The space of chains of `k + 1` morphisms is the fibre product of the space of morphisms and the
space of chains of `k` morphisms: the first morphism ends where the others begin. -/
theorem isPullback_chains (k : ℕ) :
    IsPullback (Checks.chainMap (F := F) (E := E) (d := d) (SimplexCategory.δ (n := k) 0))
      (Checks.chainMap (SimplexCategory.subinterval (n := k + 1) 0 1 (by omega)))
      (Checks.chainMap (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk k) 0))
      (Checks.chainMap (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 1) 1)) :=
  Checks.isPullback_cobordismNerve k

/-- The components of the classifying space are the objects up to paths of objects and
morphisms. -/
theorem mk_eq_mk_iff (A B : CobObj F E d 0) :
    SSet.π₀.mk (X := cobordismClassifyingSpace F E d) (ComposableArrows.mk₀ A) =
        SSet.π₀.mk (X := cobordismClassifyingSpace F E d) (ComposableArrows.mk₀ B) ↔
      Relation.EqvGen (fun A B => (∃ P : CobObj F E d 1, P.pullback (fun _ : Fin 1 => 0) = A ∧
        P.pullback (fun _ : Fin 1 => 1) = B) ∨ Nonempty (A ⟶ B)) A B :=
  Checks.π₀_mk_eq_iff A B

end Values

/-- The simplicial operators act by the maps of extended simplices that they induce: the first
vertex of a path of objects is its member at the first vertex. -/
theorem time_first_vertex (A : CobObj (Fin 1 → ℝ) Z 1 1) :
    (((cobordismCategory (Fin 1 → ℝ) Z 1).map
      (SimplexCategory.δ (1 : Fin 2)).op).toFunctor.obj A).time (ExtSimplex.vertex 0) =
      A.time (ExtSimplex.vertex 0) := by
  refine congrArg A.time (Subtype.ext ?_)
  funext j
  fin_cases j <;> simp [ExtSimplex.map, ExtSimplex.pushforward, ExtSimplex.vertex, SimplexCategory.δ]

/-- The two ends of a bordism span an edge of the classifying space. -/
theorem exists_edge_of_bordism {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] {d : ℕ} {A B : CobObj F E d 0}
    (W : Bordism A B) :
    ∃ e : (cobordismClassifyingSpace F E d).obj (Opposite.op (SimplexCategory.mk 1)),
      classifyingSpaceVertices ((cobordismClassifyingSpace F E d).map
          (SimplexCategory.δ (1 : Fin 2)).op e) = A ∧
        classifyingSpaceVertices ((cobordismClassifyingSpace F E d).map
          (SimplexCategory.δ (0 : Fin 2)).op e) = B := by
  let c : Fin 2 → Fin 1 := fun _ => 0
  have hid : ∀ (i : Fin 2) (C : CobObj F E d 0),
      (C.pullback c).pullback (fun _ : Fin 1 => i) = C := by
    intro i C
    have hc : c ∘ (fun _ : Fin 1 => i) = id := funext fun _ => Subsingleton.elim _ _
    refine CobObj.ext (funext fun s => congrArg C.time ?_) (Set.ext fun z => ?_)
    · rw [← ExtSimplex.map_comp, hc, ExtSimplex.map_id]
    · change GraphInf.map c (GraphInf.map (fun _ : Fin 1 => i) z) ∈ C.cylinder ↔ _
      rw [← GraphInf.map_comp, hc, GraphInf.map_id]
  let x : (cobordismClassifyingSpace F E d).obj (Opposite.op (SimplexCategory.mk 1)) :=
    ComposableArrows.mk₁ (CobHom.bordism (W.pullback c) : A.pullback c ⟶ B.pullback c)
  obtain ⟨h₁, h₀⟩ := classifyingSpace_faces x
  exact ⟨x, h₁.trans (hid 0 A), h₀.trans (hid 1 B)⟩

/-- The components of the classifying space are those of bordism: two oppositely framed points
are in the component of the empty manifold, an arc bounding them. -/
theorem exists_joined_cap :
    ∃ A B : CobObj (Fin 1 → ℝ) (R 1) 1 0, A.cylinder = ∅ ∧ B.cylinder.Nonempty ∧
      SSet.π₀.mk (X := cobordismClassifyingSpace (Fin 1 → ℝ) (R 1) 1) (ComposableArrows.mk₀ A) =
        SSet.π₀.mk (X := cobordismClassifyingSpace (Fin 1 → ℝ) (R 1) 1)
          (ComposableArrows.mk₀ B) := by
  obtain ⟨A, B, W, hA, hB, -⟩ := exists_cap
  obtain ⟨e, h₁, h₀⟩ := exists_edge_of_bordism W
  exact ⟨A, B, hA, ⟨(((extendZero 1 fun _ => 1, fun _ => 0, ExtSimplex.vertex 0),
      (extendZero 1 fun _ => 0, fun _ => 0)), TotalSpace.mk PUnit.unit fun _ => 2 * 1 * 0),
      (hB _).2 ⟨1, 0, .inl rfl, rfl, rfl, rfl, rfl⟩⟩,
    SSet.π₀.sound (SSet.Edge.mk e (classifyingSpaceVertices.injective h₁)
      (classifyingSpaceVertices.injective h₀))⟩

/-- The classifying space of framed one-manifolds is not connected: the signed number of points
is an invariant of components, so a framed point is not in the component of the empty
manifold. -/
theorem exists_not_joined_framed :
    ∃ P Q : CobObj (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1))) 1 0,
      P.cylinder.Nonempty ∧ Q.cylinder = ∅ ∧
      SSet.π₀.mk (X := cobordismClassifyingSpace (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1))) 1) (ComposableArrows.mk₀ P) ≠
        SSet.π₀.mk (X := cobordismClassifyingSpace (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1))) 1) (ComposableArrows.mk₀ Q) :=
  CobordismProgram.exists_mk_ne_mk_classifyingSpace

/-- The chains have a direction of their own: a one-step chain from a number to a larger one
is no degenerate chain. -/
theorem not_surjective_degeneracy :
    ¬ Function.Surjective (((cobordismNerve (Fin 1 → ℝ) Z 1).map
      (Quiver.Hom.op (fun _ => SimplexCategory.σ (0 : Fin 1) :
        (fun _ : Fin 1 => SimplexCategory.mk 1) ⟶ fun _ => SimplexCategory.mk 0))).app
          (Opposite.op (SimplexCategory.mk 0))) := by
  intro h
  obtain ⟨z, hz⟩ := h (ComposableArrows.mk₁
    (CobHom.bordism (emptyBordism (d := 1) (l := 0) (isSmooth_const 0) (isSmooth_const 1)
      fun _ => one_pos) : emptyObject _ _ ⟶ emptyObject _ _))
  have h0 := congrArg (fun x : ComposableArrows (CobObj (Fin 1 → ℝ) Z 1 0) 1 =>
    ((x.obj 0).time (ExtSimplex.vertex 0), (x.obj 1).time (ExtSimplex.vertex 0))) hz
  simp only [Prod.ext_iff] at h0
  exact zero_ne_one (α := ℝ) (h0.1.symm.trans h0.2)

/-- Over the empty space the classifying space is connected, any two of its vertices spanning an
edge: the objects are the numbers, with the topology of the line. -/
theorem exists_edge_empty
    (x y : (cobordismClassifyingSpace (Fin 1 → ℝ) Z 1).obj
      (Opposite.op (SimplexCategory.mk 0))) :
    ∃ e : (cobordismClassifyingSpace (Fin 1 → ℝ) Z 1).obj (Opposite.op (SimplexCategory.mk 1)),
      (cobordismClassifyingSpace (Fin 1 → ℝ) Z 1).map (SimplexCategory.δ (1 : Fin 2)).op e = x ∧
      (cobordismClassifyingSpace (Fin 1 → ℝ) Z 1).map (SimplexCategory.δ (0 : Fin 2)).op e = y := by
  let a := (x.obj 0).time (ExtSimplex.vertex 0)
  let b := (y.obj 0).time (ExtSimplex.vertex 0)
  have hsm : ExtSimplex.IsSmooth fun s : ExtSimplex 1 => a * s.1 0 + b * s.1 1 :=
    ⟨fun v => a * v 0 + b * v 1, (contDiff_const.mul (contDiff_apply ℝ ℝ 0)).add
      (contDiff_const.mul (contDiff_apply ℝ ℝ 1)), fun _ => rfl⟩
  let P : CobObj (Fin 1 → ℝ) Z 1 1 := emptyObject _ hsm
  have hext : ∀ A B : CobObj (Fin 1 → ℝ) Z 1 0,
      A.time (ExtSimplex.vertex 0) = B.time (ExtSimplex.vertex 0) → A = B := by
    intro A B h
    have : Subsingleton (ExtSimplex 0) := ⟨fun s t => Subtype.ext (funext fun i => by
      have hs := s.2
      have ht := t.2
      have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0
      subst hi
      simpa using hs.trans ht.symm)⟩
    exact CobObj.ext (funext fun s => Subsingleton.elim (ExtSimplex.vertex 0) s ▸ h)
      ((cylinder_eq_empty A).trans (cylinder_eq_empty B).symm)
  obtain ⟨h1, h0⟩ := classifyingSpace_faces (x := (ComposableArrows.mk₁ (𝟙 P) :
    (cobordismClassifyingSpace (Fin 1 → ℝ) Z 1).obj (Opposite.op (SimplexCategory.mk 1))))
  refine ⟨ComposableArrows.mk₁ (𝟙 P), classifyingSpaceVertices.injective (h1.trans ?_),
    classifyingSpaceVertices.injective (h0.trans ?_)⟩
  · refine hext _ _ ?_
    change a * (ExtSimplex.map _ (ExtSimplex.vertex (0 : Fin 1))).1 0 +
      b * (ExtSimplex.map _ (ExtSimplex.vertex (0 : Fin 1))).1 1 = a
    simp [ExtSimplex.map, ExtSimplex.pushforward, ExtSimplex.vertex]
  · refine hext _ _ ?_
    change a * (ExtSimplex.map _ (ExtSimplex.vertex (0 : Fin 1))).1 0 +
      b * (ExtSimplex.map _ (ExtSimplex.vertex (0 : Fin 1))).1 1 = b
    simp [ExtSimplex.map, ExtSimplex.pushforward, ExtSimplex.vertex]

/-- In the space of objects paths run both ways in time, unlike the chains: a path of objects
leads from a number to a smaller one. -/
theorem exists_backward_path_of_objects :
    ∃ x : ((cobordismNerve (Fin 1 → ℝ) Z 1).obj (Opposite.op fun _ => SimplexCategory.mk 0)).obj
        (Opposite.op (SimplexCategory.mk 1)),
      ((((cobordismNerve (Fin 1 → ℝ) Z 1).obj (Opposite.op fun _ => SimplexCategory.mk 0)).map
        (SimplexCategory.δ (1 : Fin 2)).op x).obj 0).time (ExtSimplex.vertex 0) = 1 ∧
      ((((cobordismNerve (Fin 1 → ℝ) Z 1).obj (Opposite.op fun _ => SimplexCategory.mk 0)).map
        (SimplexCategory.δ (0 : Fin 2)).op x).obj 0).time (ExtSimplex.vertex 0) = 0 := by
  refine ⟨ComposableArrows.mk₀ (emptyObject (d := 1) (fun s : ExtSimplex 1 => s.1 0)
    ⟨fun v => v 0, contDiff_apply ℝ ℝ 0, fun _ => rfl⟩), ?_, ?_⟩
  · change (ExtSimplex.map ((SimplexCategory.δ (1 : Fin 2)).toOrderHom)
      (ExtSimplex.vertex (0 : Fin 1))).1 0 = 1
    simp [ExtSimplex.map, ExtSimplex.pushforward, ExtSimplex.vertex, SimplexCategory.δ,
      Fin.succAboveOrderEmb]
  · change (ExtSimplex.map ((SimplexCategory.δ (0 : Fin 2)).toOrderHom)
      (ExtSimplex.vertex (0 : Fin 1))).1 0 = 0
    simp [ExtSimplex.map, ExtSimplex.pushforward, ExtSimplex.vertex, SimplexCategory.δ,
      Fin.succAboveOrderEmb]

/-- Two intervals make a two-step chain at level zero, whose long edge is the long interval. -/
theorem exists_two_chain :
    ∃ x : ((cobordismNerve (Fin 1 → ℝ) (R 1) 1).obj (Opposite.op fun _ => SimplexCategory.mk 2)).obj
      (Opposite.op (SimplexCategory.mk 0)),
      (x.obj 0).time (ExtSimplex.vertex 0) = 0 ∧ (x.obj 2).time (ExtSimplex.vertex 0) = 2 ∧
        CobHom.graph? (x.map' 0 2) = some (lineGraph 0 1 ∩
          {z | 0 ≤ graphTime z ∧ graphTime z ≤ 2}) := by
  refine ⟨ComposableArrows.mk₂
    (CobHom.bordism (interval (l := 0) 1 (isSmooth_const 0) (isSmooth_const 1) fun _ => one_pos) :
      point 1 _ _ ⟶ point 1 _ _)
    (CobHom.bordism (interval 1 (isSmooth_const 1) (isSmooth_const 2) fun _ => one_lt_two) :
      point 1 _ _ ⟶ point 1 _ _), rfl, rfl, ?_⟩
  refine Eq.trans (congrArg CobHom.graph? (interval_comp (l := 0) 1 (isSmooth_const 0)
    (isSmooth_const 1) (isSmooth_const 2) (fun _ => one_pos) fun _ => one_lt_two)) rfl

section Theta

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- For `E = θ^*γ_d` a bundle map covers a continuous map to `X`, and sends each vertical vector
to a vector of the plane of its point. -/
theorem theta_bundleMap {r k l : ℕ} {M : Set (Total r k l)}
    {f : verticalBundle M → TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)}
    (hf : IsBundleMap (EuclideanSpace ℝ (Fin d)) M f) :
    ∃ g : M → X, Continuous g ∧ ∀ q : verticalBundle M,
      (f q).proj = g ⟨q.1.1, q.2.1⟩ ∧
        TangentialFibre.vec (f q).snd ∈ (θ (g ⟨q.1.1, q.2.1⟩)).1 := by
  obtain ⟨g, hg, h⟩ := exists_continuous_base
    (continuous_fst.comp (continuous_induced_dom (f := TangentialFibre.incl))) hf
  exact ⟨g, hg, fun q => ⟨h q, h q ▸ TangentialFibre.vec_mem (f q).snd⟩⟩

/-- The rank of `θ^*γ_d` fixes the dimension: with it the category of dimension `d + 1` has only
empty objects. -/
theorem theta_finrank {l : ℕ} (A : CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) (d + 1) l) :
    A.cylinder = ∅ :=
  Set.eq_empty_of_forall_notMem fun z hz => by
    have h := (TangentialFibre.finrank_eq (θ := θ) z.2.proj).symm.trans (finrank_fibre A.isFamily hz)
    omega

/-- The first axis of `ℝ^∞`, a point of `BO(1)`. -/
def axisPlane : C(Unit, TopCat.infiniteGrassmannian 1) :=
  ContinuousMap.const _ (TopCat.infiniteGrassmannianSpan (n := 1) (q := 1)
    ⟨fun _ => EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
      ⟨fun _ => by simp, fun i j h => absurd (Subsingleton.elim i j) h⟩⟩ :
      TopCat.infiniteGrassmannian 1)

/-- The tangential structure of a single plane makes a framed point an object of
`Cob_θ(1)`, with a bundle map that is not zero. -/
theorem exists_theta_object :
    ∃ A : CobObj (EuclideanSpace ℝ (Fin 1)) (TangentialFibre axisPlane) 1 0,
      ∃ z ∈ A.cylinder, TangentialFibre.vec z.2.snd ≠ 0 := by
  let e : ℕ →₀ ℝ := TopCat.finiteCoordinates 1 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have he : e 0 = 1 := by simp [e, TopCat.finiteCoordinates_apply]
  have hmem : ∀ t : ℝ, t • e ∈ (axisPlane Unit.unit).1 := fun t =>
    Submodule.smul_mem _ t (Submodule.subset_span (s := Set.range fun _ : Fin 1 => e) ⟨0, rfl⟩)
  let val : ℝ → TotalSpace (EuclideanSpace ℝ (Fin 1)) (TangentialFibre axisPlane) :=
    fun t => ⟨Unit.unit, (⟨t • e, hmem t⟩ : ↥(axisPlane Unit.unit).1)⟩
  have hval : Continuous val := continuous_induced_rng.2 (continuous_const.prodMk
    (continuous_pi fun i => (continuous_id.mul continuous_const).congr fun t => rfl))
  let G : Set (GraphInf (EuclideanSpace ℝ (Fin 1)) (TangentialFibre axisPlane) 1 0) :=
    {z | z.1.1.1 = 0 ∧ z.1.2.1 = 0 ∧ z.2 = val (z.1.2.2 0)}
  have hG : IsStructuredFamily (EuclideanSpace ℝ (Fin 1)) (TangentialFibre axisPlane) 1
      Set.univ G := by
    refine .of_isFamily (f := fun q => val (q.1.2.2 0)) isFamily_univ ⟨hval.comp
      ((continuous_apply 0).comp (continuous_snd.comp (continuous_snd.comp
        continuous_subtype_val))), fun x => ?_⟩ ?_
    · let V : ((Fin 0 → ℝ) × (Fin 1 → ℝ)) →ₗ[ℝ] TangentialFibre axisPlane Unit.unit :=
        { toFun := fun v => (val (v.2 0)).snd
          map_add' := fun a b => TangentialFibre.vec_injective (add_smul (a.2 0) (b.2 0) e)
          map_smul' := fun c a => TangentialFibre.vec_injective (mul_smul c (a.2 0) e) }
      have hV : Function.Injective V := fun a b h => by
        have h0 := DFunLike.congr_fun (congrArg TangentialFibre.vec h) 0
        change a.2 0 * e 0 = b.2 0 * e 0 at h0
        rw [he, mul_one, mul_one] at h0
        exact Prod.ext (Subsingleton.elim _ _) (funext fun i => Subsingleton.elim i 0 ▸ h0)
      have hdim : Module.finrank ℝ ((Fin 0 → ℝ) × (Fin 1 → ℝ)) =
          Module.finrank ℝ (TangentialFibre axisPlane Unit.unit) := by
        rw [TangentialFibre.finrank_eq]; simp
      exact ⟨Unit.unit, (LinearEquiv.ofTop _ (verticalSpace_univ x.1)).trans
        (LinearEquiv.ofBijective V
          ⟨hV, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hV⟩),
        fun v => rfl⟩
    · ext z
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨extendZero_zero q.1.1.1, extendZero_zero q.1.2.1, rfl⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨((0, z.1.1.2), (0, z.1.2.2)), trivial, by rw [verticalSpace_univ]; trivial⟩, ?_⟩
        exact Prod.ext (Prod.ext (Prod.ext ((extendZero_zero (0 : Fin 0 → ℝ)).trans h1.symm) rfl)
          (Prod.ext ((extendZero_zero (0 : Fin 0 → ℝ)).trans h2.symm) rfl)) h3.symm
  refine ⟨⟨fun _ => 0, isSmooth_const 0, G, fun _ _ hz => hz, hG⟩,
    (((0, (fun _ => 0), ExtSimplex.vertex 0), (0, fun _ => 1)), val 1), ⟨rfl, rfl, rfl⟩, fun h => ?_⟩
  have h0 := DFunLike.congr_fun h 0
  change (1 : ℝ) * e 0 = 0 at h0
  rw [he, mul_one] at h0
  exact one_ne_zero h0

/-- **The nerve for a vector bundle is that of a tangential structure.** A vector bundle of rank `d`
over a paracompact Hausdorff space is `θ^*γ_d` for a map `θ` to `BO(d)`, up to isomorphism, and the
isomorphism identifies the two simplicial spaces. -/
theorem exists_nerve_iso_theta {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (ξ : VectorBundleOfRank ℝ X d) : ∃ θ : C(X, TopCat.infiniteGrassmannian d),
      Nonempty (cobordismNerve (EuclideanSpace ℝ (Fin d)) ξ.E d ≅
        cobordismNerve (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d) := by
  obtain ⟨θ, -, h⟩ := exists_cobordismNerve_iso ξ
  exact ⟨θ, h⟩

section Lifts

variable {l : ℕ}

/-- **A Serre fibration that replaces `θ`.** The isomorphisms from the planes of `θ` to planes of
`ℝ^∞` form a space that is mapped to `BO(d)` by a Serre fibration, and `X` is homotopy equivalent to
it over `BO(d)`, by the identities of the planes. -/
theorem isSerreFibration_frames : (Topological.frames θ).IsSerreFibration ∧
    (Topological.frames θ).comp (Topological.framesHomotopyEquiv θ).toFun = θ :=
  ⟨Topological.isSerreFibration_frames θ, rfl⟩

variable {θ} in
/-- The structure with the graph `G` is a lift of the Gauss map through `θ`: it sends each tangent
vector to itself, with the coordinate of time in front. -/
def IsGaussLift (G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) 1 l)) : Prop :=
  ∀ z ∈ G, TangentialFibre.vec z.2.snd 0 = z.1.2.2 0 ∧
    ∀ n, TangentialFibre.vec z.2.snd (n + 1) = z.1.2.1 n

variable {θ} in
theorem isGaussLift_iff (G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) 1 l)) :
    IsGaussLift G ↔ StrictLifts.IsLift G :=
  forall₂_congr fun z _ => ⟨fun h => funext fun n => by cases n with
    | zero => exact h.1
    | succ n => exact h.2 n, fun h => ⟨congrFun h 0, fun n => congrFun h (n + 1)⟩⟩

/-- **The objects are manifolds with lifts of their Gauss maps** through this fibration: each bundle
map to `θ^*γ_d` is one such lift, followed by the inverse isomorphisms of planes. -/
theorem existsUnique_lift_object
    (A : CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d l) :
    ∃! A' : CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre (Topological.frames θ)) d l,
      IsGaussLift A'.cylinder ∧ A'.changeBundle (StrictLifts.continuous_fromFrames θ)
        (StrictLifts.exists_fromFrames θ) = A := by
  simp only [isGaussLift_iff]
  exact StrictLifts.existsUnique_frameObject A

/-- **The morphisms are manifolds with lifts of their Gauss maps** in the same way. -/
theorem existsUnique_lift_bordism
    {A B : CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre (Topological.frames θ)) d l}
    (hA : IsGaussLift A.cylinder) (hB : IsGaussLift B.cylinder)
    (W : Bordism (A.changeBundle (StrictLifts.continuous_fromFrames θ)
        (StrictLifts.exists_fromFrames θ))
      (B.changeBundle (StrictLifts.continuous_fromFrames θ) (StrictLifts.exists_fromFrames θ))) :
    ∃! W' : Bordism A B, IsGaussLift W'.graph ∧ W'.changeBundle
      (StrictLifts.continuous_fromFrames θ) (StrictLifts.exists_fromFrames θ) = W := by
  simp only [isGaussLift_iff] at hA hB ⊢
  exact StrictLifts.existsUnique_frameBordism hA hB W

/-- **The objects without parameters are those of the topological cobordism category** of the
fibration: numbers and closed manifolds in `ℝ^∞` with lifts of their stabilised Gauss maps. -/
theorem existsUnique_objectSpace [NeZero d]
    (A : CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d 0) :
    ∃! o : GMTW.ObjectSpace (Topological.frames θ), (StrictLift.object o.2).changeBundle
      (StrictLifts.continuous_fromFrames θ) (StrictLifts.exists_fromFrames θ) = A := by
  obtain ⟨A', ⟨hA, h⟩, hu⟩ := existsUnique_lift_object θ A
  have hs : StrictLift.IsStrict A'.cylinder := fun z hz => funext fun n => by
    cases n with
    | zero => exact (hA z hz).1
    | succ n => exact (hA z hz).2 n
  have e := StrictLift.object_isObject_of_isStrict hs
  refine ⟨⟨_, StrictLift.isObject_of_isStrict hs (A'.time (ExtSimplex.vertex 0))⟩,
    (congrArg _ e).trans h, fun o ho => Subtype.ext (StrictLift.object_injective
      ((hu _ ⟨fun z hz => ?_, ho⟩).trans e.symm))⟩
  exact ⟨congrFun hz.2 0, fun n => congrFun hz.2 (n + 1)⟩

end Lifts

section Strings

variable [NeZero d] {k : ℕ}

/-- A string of morphisms of the topological cobordism category of `θ`, whose structures are strict
lifts of the Gauss map, is a point of the space of chains. -/
def stringPoint (x : GMTW.Chain θ k) :
    ((cobordismNerve (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d).obj
      (Opposite.op fun _ => SimplexCategory.mk k)).obj (Opposite.op (SimplexCategory.mk 0)) :=
  StrictLift.string x

/-- The point of a string has the times of the string. -/
theorem time_stringPoint (x : GMTW.Chain θ k) (i : Fin (k + 1)) (s : ExtSimplex 0) :
    ((stringPoint θ x).obj i).time s = x.1.1 i :=
  rfl

/-- The morphisms of the point of a string are the pieces of the string, with the structure that
sends each tangent vector to itself. -/
theorem graph?_stringPoint (x : GMTW.Chain θ k) {i j : Fin (k + 1)} (h : i < j) :
    CobHom.graph? ((stringPoint θ x).map (homOfLE h.le)) =
      some {z | (∃ p : ℕ →₀ ℝ, (p, z.2.proj) ∈ x.1.2 ∧ p 0 ∈ Set.Icc (x.1.1 i) (x.1.1 j) ∧
          p 0 = graphTime z ∧ ∀ n, p (n + 1) = z.1.1.1 n) ∧
        TangentialFibre.vec z.2.snd 0 = z.1.2.2 0 ∧
          ∀ n, TangentialFibre.vec z.2.snd (n + 1) = z.1.2.1 n} := by
  have ht : ∀ (p : ℕ →₀ ℝ) (v : (ℕ → ℝ) × (Fin 1 → ℝ)), ⇑p = StrictLift.timeFirst v ↔
      p 0 = v.2 0 ∧ ∀ n, p (n + 1) = v.1 n := fun p v =>
    ⟨fun h => ⟨congrFun h 0, fun n => congrFun h (n + 1)⟩, fun h => funext fun n => by
      cases n with
      | zero => exact h.1
      | succ n => exact h.2 n⟩
  refine (StrictLift.graph?_string x _).trans ((if_neg h.ne).trans (congrArg some ?_))
  ext z
  refine and_congr (exists_congr fun p => ?_) (ht _ _)
  exact (and_congr_right fun _ => ht p _).trans and_assoc

/-- Distinct strings are distinct points. -/
theorem stringPoint_injective : Function.Injective (stringPoint θ (k := k)) :=
  StrictLift.string_injective

/-- A point comes from a string of the topological cobordism category exactly if its times increase
strictly, so that no morphism is an identity, and its structures send each tangent vector to
itself. -/
theorem mem_range_stringPoint_iff
    (x : ((cobordismNerve (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d).obj
      (Opposite.op fun _ => SimplexCategory.mk k)).obj (Opposite.op (SimplexCategory.mk 0))) :
    x ∈ Set.range (stringPoint θ) ↔
      StrictMono (fun i => (x.obj i).time (ExtSimplex.vertex 0)) ∧ StrictLift.IsStrictString x :=
  StrictLift.mem_range_string_iff

/-- The faces of strings are those of the nerve. -/
theorem map_stringPoint {m : ℕ} (f : Fin (k + 1) ↪o Fin (m + 1)) (x : GMTW.Chain θ m) :
    (Checks.chainMap (SimplexCategory.Hom.mk f.toOrderHom)).app
      (Opposite.op (SimplexCategory.mk 0)) (stringPoint θ x) = stringPoint θ (x.face θ f) :=
  StrictLift.map_string f x

end Strings

end Theta

end

end CobordismProgram.CobordismCategorySanity
