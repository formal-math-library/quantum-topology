/-
Arcs on a Farey set: orbits of simple inner pairs of cusps.
-/
import Canon.Lemmas.FareySet.BoundaryLabels
import Canon.Lemmas.FareySet.CompatibleFamily
import Canon.Lemmas.FareySet.FlipInnerEdge
import Mathlib.Data.Setoid.Basic

/-!
# Arcs on a Farey set

An arc of a surface with marked points is, in the universal cover, an orbit of pairs of cusps
which cross none of their translates and have cusps on both sides; two arcs are compatible when no
pair of one crosses a pair of the other.  By combing, the maximal sets of pairwise compatible arcs
are exactly the sets of inner edges of the triangulations reached by diagonal exchanges.

* `FareySet.IsInnerPair`, `IsSimplePair`, `PairCompatible`, `ArcOrbit`, `ArcOrbit.Compatible`.
* `FareySet.IdealTriangulation.arcs`, `maximal_arcs`, `exists_arcs_eq_of_maximal`,
  `exists_subset_arcs`.
-/

open Set Relation

namespace FareySet

variable {C : Type*} [CircularOrder C] {G : Type*} [Group G] [MulAction G C]

/-- There are cusps on both sides of the pair. -/
def IsInnerPair (s : Sym2 C) : Prop :=
  ∀ a b, s = s(a, b) → ∃ c, sbtw a c b

variable (G) in
/-- No translate of the pair `s` crosses the pair `t`. -/
def PairCompatible (s t : Sym2 C) : Prop :=
  ∀ g : G, ¬ Crosses s (Sym2.map (fun c => g • c) t)

variable (G) in
/-- Two different cusps which cross none of their translates. -/
def IsSimplePair (s : Sym2 C) : Prop :=
  ¬ s.IsDiag ∧ PairCompatible G s s

omit [CircularOrder C] in
/-- Translating a pair twice is translating it by the product. -/
theorem map_smul_map_smul (g h : G) (s : Sym2 C) :
    Sym2.map (fun c => g • c) (Sym2.map (fun c => h • c) s) =
      Sym2.map (fun c => (g * h) • c) s := by
  rw [Sym2.map_map]
  exact congrArg (fun f => Sym2.map f s) (funext fun c => (mul_smul g h c).symm)

variable (G C) in
/-- Pairs of cusps are identified with their translates. -/
def pairSetoid : Setoid (Sym2 C) where
  r s t := ∃ g : G, Sym2.map (fun c => g • c) s = t
  iseqv :=
    { refl := fun s => ⟨1, by simp⟩
      symm := fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, map_smul_map_smul]; simp⟩
      trans := fun ⟨g, hg⟩ ⟨h, hh⟩ => ⟨h * g, by rw [← hh, ← hg, map_smul_map_smul]⟩ }

variable (G C) in
/-- An arc on the Farey set: an orbit of simple pairs of cusps with cusps on both sides. -/
def ArcOrbit : Type _ :=
  {q : Quotient (pairSetoid C G) //
    ∃ s, Quotient.mk _ s = q ∧ IsInnerPair s ∧ IsSimplePair G s}

section Action

variable [IsFareyAction G C]

/-- Crossing is unchanged when both pairs are translated. -/
theorem pairCompatible_map_left (g : G) {s t : Sym2 C} :
    PairCompatible G (Sym2.map (fun c => g • c) s) t ↔ PairCompatible G s t := by
  refine ⟨fun h k => ?_, fun h k => ?_⟩
  · have := h (g * k)
    rwa [← map_smul_map_smul, crosses_map_smul_iff] at this
  · have := h (g⁻¹ * k)
    rwa [← crosses_map_smul_iff g, map_smul_map_smul, mul_inv_cancel_left] at this

omit [IsFareyAction G C] in
/-- Moving the second pair by a deck transformation keeps compatibility. -/
theorem pairCompatible_map_right (g : G) {s t : Sym2 C} :
    PairCompatible G s (Sym2.map (fun c => g • c) t) ↔ PairCompatible G s t := by
  refine ⟨fun h k => ?_, fun h k => ?_⟩
  · have := h (k * g⁻¹)
    rwa [map_smul_map_smul, inv_mul_cancel_right] at this
  · rw [map_smul_map_smul]
    exact h _

/-- Compatibility of pairs is symmetric. -/
theorem PairCompatible.symm {s t : Sym2 C} (h : PairCompatible G s t) : PairCompatible G t s :=
  fun g hc => h g⁻¹ ((crosses_map_smul_iff g).1 (by
    rw [map_smul_map_smul, mul_inv_cancel]
    simpa using hc.symm))

/-- Translates of simple pairs are simple. -/
theorem IsSimplePair.map {s : Sym2 C} (h : IsSimplePair G s) (g : G) :
    IsSimplePair G (Sym2.map (fun c => g • c) s) :=
  ⟨by rw [Sym2.isDiag_map (MulAction.injective g)]; exact h.1,
    (pairCompatible_map_left g).2 ((pairCompatible_map_right g).2 h.2)⟩

/-- Translates of inner pairs are inner. -/
theorem IsInnerPair.map {s : Sym2 C} (h : IsInnerPair s) (g : G) :
    IsInnerPair (Sym2.map (fun c => g • c) s) := by
  intro a b e
  obtain ⟨c, hc⟩ := h (g⁻¹ • a) (g⁻¹ • b) (by
    have := congrArg (Sym2.map (fun c => g⁻¹ • c)) e
    simpa [map_smul_map_smul] using this)
  refine ⟨g • c, ?_⟩
  rw [← sbtw_smul_iff g⁻¹, inv_smul_smul]
  exact hc

omit [IsFareyAction G C] in
/-- A pair with no cusp on one side crosses nothing. -/
theorem not_crosses_of_not_isInnerPair {s : Sym2 C} (h : ¬ IsInnerPair s) (t : Sym2 C) :
    ¬ Crosses s t := by
  rintro ⟨a, b, c, d, rfl, rfl, h1, h2⟩
  refine h fun x y e => ?_
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨c, h1⟩
  · exact ⟨d, h2⟩

end Action

namespace ArcOrbit

/-- The arc of a simple inner pair. -/
def mk (s : Sym2 C) (hi : IsInnerPair s) (hs : IsSimplePair G s) : ArcOrbit C G :=
  ⟨Quotient.mk _ s, s, rfl, hi, hs⟩

/-- Every arc is the orbit of a simple inner pair. -/
theorem exists_mk (a : ArcOrbit C G) :
    ∃ s, ∃ (hi : IsInnerPair s) (hs : IsSimplePair G s), mk s hi hs = a := by
  obtain ⟨s, h, hi, hs⟩ := a.2
  exact ⟨s, hi, hs, Subtype.ext h⟩

/-- Two pairs give one arc iff a deck transformation carries one to the other. -/
theorem mk_eq_mk_iff {s t : Sym2 C} {hi : IsInnerPair s} {hs : IsSimplePair G s}
    {hi' : IsInnerPair t} {hs' : IsSimplePair G t} :
    mk s hi hs = mk t hi' hs' ↔ ∃ g : G, Sym2.map (fun c => g • c) s = t :=
  Subtype.ext_iff.trans Quotient.eq

/-- Compatibility of arcs: no pair of one crosses a pair of the other. -/
def Compatible (a b : ArcOrbit C G) : Prop :=
  ∀ s t, Quotient.mk _ s = a.1 → Quotient.mk _ t = b.1 → ¬ Crosses s t

/-- Two arcs are compatible iff their pairs are. -/
theorem compatible_mk_iff [IsFareyAction G C] {s t : Sym2 C} {hi : IsInnerPair s}
    {hs : IsSimplePair G s} {hi' : IsInnerPair t} {hs' : IsSimplePair G t} :
    Compatible (mk s hi hs) (mk t hi' hs') ↔ PairCompatible G s t := by
  refine ⟨fun h g => h _ _ rfl (Quotient.sound ⟨g⁻¹, ?_⟩), fun h s' t' hs'' ht'' => ?_⟩
  · rw [map_smul_map_smul]
    simp
  · obtain ⟨g, rfl⟩ := Quotient.exact hs''.symm
    obtain ⟨k, rfl⟩ := Quotient.exact ht''.symm
    exact (by simpa using (pairCompatible_map_left g).2 ((pairCompatible_map_right k).2 h) 1)

/-- An arc is compatible with itself. -/
theorem compatible_self [IsFareyAction G C] (a : ArcOrbit C G) : Compatible a a := by
  obtain ⟨s, hi, hs, rfl⟩ := exists_mk a
  exact compatible_mk_iff.2 hs.2

/-- Compatibility of arcs is symmetric. -/
theorem Compatible.symm {a b : ArcOrbit C G} (h : Compatible a b) : Compatible b a :=
  fun s t hs ht hc => h t s ht hs hc.symm

end ArcOrbit

namespace IdealTriangulation

variable {S E ι : Type*} [TopologicalSpace S] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}
  (T : IdealTriangulation G p cusp ι)

/-- The arcs of a triangulation: the orbits of its inner edges. -/
def arcs : Set (ArcOrbit C G) :=
  {a | ∃ s, Quotient.mk _ s = a.1 ∧ T.IsEdge s}

/-- A pair is a lift of an inner edge exactly when it is an edge with cusps on both sides. -/
theorem isInnerPair_iff {s : Sym2 C} {i : ι} (h : T.label s = some i) :
    IsInnerPair s ↔ T.IsInnerEdge i := by
  have := T.isFareyAction
  refine ⟨fun hs a b hab => ?_, fun hi a b e => hi a b (e ▸ h)⟩
  obtain ⟨g, hg⟩ := T.exists_smul_eq _ _ _ h hab
  exact (hs.map g) a b hg

/-- The edges of a triangulation are simple. -/
theorem isSimplePair_of_isEdge {s : Sym2 C} (h : T.IsEdge s) : IsSimplePair G s := by
  refine ⟨fun hd => ?_, fun g => h.not_crosses ((T.isEdge_map_smul_iff g).mpr h)⟩
  simp [IsEdge, T.label_eq_none_of_isDiag s hd] at h

/-- An arc belongs to a triangulation iff its pair is an edge. -/
theorem mk_mem_arcs_iff {s : Sym2 C} {hi : IsInnerPair s} {hs : IsSimplePair G s} :
    ArcOrbit.mk s hi hs ∈ T.arcs ↔ T.IsEdge s := by
  refine ⟨fun ⟨t, ht, he⟩ => ?_, fun h => ⟨s, rfl, h⟩⟩
  obtain ⟨g, rfl⟩ := Quotient.exact ht
  exact (T.isEdge_map_smul_iff g).mpr he

variable [IsFareyAction G C]

/-- The arcs of a triangulation form a maximal set of pairwise compatible arcs. -/
theorem maximal_arcs : T.arcs.Pairwise ArcOrbit.Compatible ∧
    ∀ a, (∀ b ∈ T.arcs, ArcOrbit.Compatible a b) → a ∈ T.arcs := by
  refine ⟨fun a ha b hb _ => ?_, fun a h => ?_⟩
  · obtain ⟨s, hi, hs, rfl⟩ := a.exists_mk
    obtain ⟨t, hi', hs', rfl⟩ := b.exists_mk
    rw [mk_mem_arcs_iff] at ha hb
    exact ArcOrbit.compatible_mk_iff.2 fun g => ha.not_crosses ((T.isEdge_map_smul_iff g).mpr hb)
  · obtain ⟨s, hi, hs, rfl⟩ := a.exists_mk
    rw [mk_mem_arcs_iff]
    by_contra hne
    obtain ⟨t, ht, hc⟩ : ∃ t, (T.label t).isSome ∧ Crosses s t :=
      T.exists_crosses s hs.1 (T.label_eq_none_of_not_isEdge hne)
    have hti : IsInnerPair t := by
      by_contra hti
      exact not_crosses_of_not_isInnerPair hti s hc.symm
    exact (ArcOrbit.compatible_mk_iff.1
      (h (ArcOrbit.mk t hti (T.isSimplePair_of_isEdge ht)) (T.mk_mem_arcs_iff.2 ht)) 1)
      (by simpa using hc)

/-- Pairwise compatible arcs are arcs of a triangulation reached by diagonal exchanges, a
triangulation with exactly these arcs when they are maximal. -/
theorem exists_subset_arcs {X : Set (ArcOrbit C G)} (hX : X.Pairwise ArcOrbit.Compatible) :
    ∃ U, ReflTransGen (fun U U' : IdealTriangulation G p cusp ι => ∃ i, U.IsFlip U' i) T U ∧
      X ⊆ U.arcs := by
  have hcomp : ∀ {a b}, a ∈ X → b ∈ X → ArcOrbit.Compatible a b := fun {a b} ha hb => by
    by_cases e : a = b
    · exact e ▸ ArcOrbit.compatible_self a
    · exact hX ha hb e
  let A : Set (Sym2 C) := {s | ∃ a ∈ X, Quotient.mk _ s = a.1}
  obtain ⟨U, hU, hUA⟩ := T.exists_reflTransGen_forall_isEdge_of_compatible (A := A)
    (fun s ⟨a, _, hs⟩ => by
      obtain ⟨t, hti, hts, rfl⟩ := a.exists_mk
      obtain ⟨g, rfl⟩ := Quotient.exact hs.symm
      exact (hts.map g).1)
    fun s ⟨a, ha, hs⟩ t ⟨b, hb, ht⟩ g => hcomp ha hb _ _ hs (by
      rw [← ht]
      exact Quotient.sound ⟨g⁻¹, by rw [map_smul_map_smul]; simp⟩)
  refine ⟨U, hU, fun a ha => ?_⟩
  obtain ⟨s, hs, _, _⟩ := a.2
  exact ⟨s, hs, hUA s ⟨a, ha, hs⟩⟩

/-- A maximal set of pairwise compatible arcs is the set of arcs of a triangulation reached by
diagonal exchanges. -/
theorem exists_arcs_eq_of_maximal {X : Set (ArcOrbit C G)} (hX : X.Pairwise ArcOrbit.Compatible)
    (hmax : ∀ a, (∀ b ∈ X, ArcOrbit.Compatible a b) → a ∈ X) :
    ∃ U, ReflTransGen (fun U U' : IdealTriangulation G p cusp ι => ∃ i, U.IsFlip U' i) T U ∧
      U.arcs = X := by
  obtain ⟨U, hU, hsub⟩ := T.exists_subset_arcs hX
  refine ⟨U, hU, Subset.antisymm (fun a ha => hmax a fun b hb => ?_) hsub⟩
  by_cases e : a = b
  · exact e ▸ ArcOrbit.compatible_self a
  · exact U.maximal_arcs.1 ha (hsub hb) e

end IdealTriangulation

end FareySet
