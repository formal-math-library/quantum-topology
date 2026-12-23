import Canon.Bordism.Higher.FramedBoundary
import Canon.Lemmas.Bordism.Higher.CutPoints.TimeChange

/-!
# Graphs pulled back along changes of the times

The graph of a structured family is pulled back along a change of the times and cut down to a part
of the times.  This keeps disjoint supports and the part over the half-space, and it keeps
transversality to the hyperplane and to the later times wherever these hold on the old graph.

## Main definitions

* `HigherBord.timePull φ φ' Ω G`: the pulled back graph over `Ω`.

## Main results

* `HigherBord.IsTimeChange.exists_timeGraph_eq`: over a point the vectors correspond.
* `CobordismProgram.IsStructuredFamily.timePull`: structured families are pulled back.
* `HigherBord.GraphInf.IsTransverse.timePull`: transversality to the hyperplane.
-/

open Bundle

namespace HigherBord

variable {d l : ℕ} {k : Fin d → ℕ} {X F : Type} {E : X → Type}

/-- The part over `Ω` of the graph `G` pulled back along a change of the times. -/
def timePull (φ φ' : Fin d → ℝ → ExtSimplex l → ℝ) (Ω : Set ((Fin d → ℝ) × ExtSimplex l))
    (G : Set (GraphInf F E d l)) : Set (GraphInf F E d l) :=
  {z | z.1.1.2 ∈ Ω ∧ timeGraph φ φ' z ∈ G}

variable {φ φ' : Fin d → ℝ → ExtSimplex l → ℝ} {Ω : Set ((Fin d → ℝ) × ExtSimplex l)}

/-- Pulling back commutes with taking the part over the half-space. -/
theorem timePull_inter_halfSpace (φ φ' : Fin d → ℝ → ExtSimplex l → ℝ)
    (Ω : Set ((Fin d → ℝ) × ExtSimplex l)) (G : Set (GraphInf F E d l)) :
    timePull φ φ' Ω (G ∩ GraphInf.halfSpace F E d l) =
      timePull φ φ' Ω G ∩ GraphInf.halfSpace F E d l :=
  Set.ext fun _ => and_assoc.symm

/-- Disjoint supports stay disjoint. -/
theorem disjoint_support_timePull {G G' : Set (GraphInf F E d l)}
    (h : Disjoint (GraphInf.support F E G) (GraphInf.support F E G')) :
    Disjoint (GraphInf.support F E (timePull φ φ' Ω G))
      (GraphInf.support F E (timePull φ φ' Ω G')) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
  have e' : z'.1.1 = z.1.1 := e
  refine Set.disjoint_left.1 h ⟨_, hz.2, rfl⟩ ⟨_, hz'.2, ?_⟩
  show ((z'.1.1.1, timeBase φ z'.1.1.2) : TotalInf d l) = (z.1.1.1, timeBase φ z.1.1.2)
  rw [e']

/-- **Over a point the vectors of the two graphs correspond**: they have the same coordinates in
`ℝ^∞`, and the same times vanish. -/
theorem IsTimeChange.exists_timeGraph_eq (h : IsTimeChange φ φ') (z : GraphInf F E d l)
    {w : GraphInf F E d l} (hw : w.1.1 = (timeGraph φ φ' z).1.1) :
    ∃ z' : GraphInf F E d l, z'.1.1 = z.1.1 ∧ timeGraph φ φ' z' = w ∧ z'.1.2.1 = w.1.2.1 ∧
      ∀ i, z'.1.2.2 i = (φ' i (z.1.1.2.1 i) z.1.1.2.2)⁻¹ * w.1.2.2 i :=
  ⟨((z.1.1, (w.1.2.1, fun i => (φ' i (z.1.1.2.1 i) z.1.1.2.2)⁻¹ * w.1.2.2 i)), w.2), rfl,
    Prod.ext (Prod.ext hw.symm (Prod.ext rfl (funext fun i =>
      mul_inv_cancel_left₀ (h.pos i _ _).ne' _))) rfl, rfl, fun _ => rfl⟩

/-- **Transversality to the hyperplane** is kept when the new intervals go into the old ones. -/
theorem GraphInf.IsTransverse.timePull {I : ∀ i : Fin d, IntSimplex (k i) l}
    {I' : ∀ i : Fin d, IntSimplex (k i) l} {G : Set (GraphInf F E d l)}
    (hG : GraphInf.IsTransverse I G) (h : IsTimeChange φ φ')
    (hI : ∀ i j t s, (I' i).a j s ≤ t → t ≤ (I' i).b j s →
      (I i).a j s ≤ φ i t s ∧ φ i t s ≤ (I i).b j s) :
    GraphInf.IsTransverse I' (HigherBord.timePull φ φ' Ω G) := by
  constructor
  · rintro z ⟨hz, hzG⟩ h0
    obtain ⟨w, hw, hp, hne⟩ := hG.1 _ hzG h0
    obtain ⟨z', hz', hzw, h1, -⟩ := h.exists_timeGraph_eq z hp
    exact ⟨z', ⟨by rwa [hz'], by rwa [hzw]⟩, hz', by rwa [h1]⟩
  · rintro i j z ⟨hz, hzG⟩ h0 ha hb
    obtain ⟨hA, hB⟩ := hI i j _ _ ha hb
    obtain ⟨w, hw, hp, hne, hbox⟩ := hG.2 i j _ hzG h0 hA hB
    obtain ⟨z', hz', hzw, h1, h2⟩ := h.exists_timeGraph_eq z hp
    exact ⟨z', ⟨by rwa [hz'], by rwa [hzw]⟩, hz', by rwa [h1],
      fun i' hi' => by rw [h2, hbox i' hi', mul_zero]⟩

/-- The constraint on framings along the hyperplane is kept. -/
theorem GraphInf.IsInwardFramed.timePull {n : ℕ}
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d l)}
    (hG : GraphInf.IsInwardFramed G) : GraphInf.IsInwardFramed (HigherBord.timePull φ φ' Ω G) :=
  fun z hz h0 => hG (timeGraph φ φ' z) hz.2 h0

/-- **A structured family is pulled back** along a change of the times, over any open set that the
change sends to the domain of the family. -/
theorem _root_.CobordismProgram.IsStructuredFamily.timePull {n : ℕ} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] {G : Set (GraphInf F E d l)}
    {Ω' : Set ((Fin d → ℝ) × ExtSimplex l)}
    (hG : CobordismProgram.IsStructuredFamily F E n Ω G) (h : IsTimeChange φ φ') (hΩ' : IsOpen Ω')
    (hsub : Ω' ⊆ timeBase φ ⁻¹' Ω) :
    CobordismProgram.IsStructuredFamily F E n Ω' (HigherBord.timePull φ φ' Ω' G) :=
  hG.of_forall_local fun U hU r M f hM hf hfG => by
    obtain ⟨M', f', hM', hf', hG'⟩ := h.exists_isFamily hM hf
      (hΩ'.inter (hU.preimage continuous_snd)) fun q hq => ⟨hsub hq.1, hq.2⟩
    refine ⟨r, M', f', hM', hf', hG'.trans ?_⟩
    rw [hfG]
    ext z
    exact ⟨fun hz => ⟨⟨hz.1.1, hz.2.1⟩, hz.1.2⟩, fun hz => ⟨⟨hz.1.1, hz.2⟩, hz.1.2, hz.2⟩⟩

end HigherBord
