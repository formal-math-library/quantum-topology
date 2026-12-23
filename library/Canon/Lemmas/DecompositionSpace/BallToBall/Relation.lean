import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Data.Set.Countable

/-!
# Relations that look locally like a given map

In the proof of the ball to ball theorem a surjection `f` of a compact metric space is improved
through closed relations. Such a relation may be many-valued in either direction, but around
each point where it is, it is carried by open partial homeomorphisms to the graph of `f` around
a singular value. We call such relations admissible, and record here what this gives at once.
-/

open Set Metric Topology

namespace DecompositionSpace.BallToBall

variable {X : Type*}

/-- The relation with the two factors exchanged. -/
abbrev transpose (A : Set (X × X)) : Set (X × X) := Prod.swap ⁻¹' A

/-- The points related to `y`. -/
def fibre (A : Set (X × X)) (y : X) : Set X := {x | (x, y) ∈ A}

/-- The points of the second factor that are related to two different points. -/
def singular (A : Set (X × X)) : Set X :=
  {y | ∃ x x', (x, y) ∈ A ∧ (x', y) ∈ A ∧ x ≠ x'}

/-- The values that a map takes twice. -/
def singularValues (f : X → X) : Set X := {y | ∃ x x', f x = y ∧ f x' = y ∧ x ≠ x'}

theorem singular_graph (f : X → X) : singular {p : X × X | f p.1 = p.2} = singularValues f :=
  rfl

/-- A point that is not singular is related to at most one point. -/
theorem eq_of_not_mem_singular {A : Set (X × X)} {x x' y : X} (hy : y ∉ singular A)
    (hx : (x, y) ∈ A) (hx' : (x', y) ∈ A) : x = x' :=
  by_contra fun h => hy ⟨x, x', hx, hx', h⟩

/-- A value that is not singular is taken once. -/
theorem eq_of_not_mem_singularValues {f : X → X} {x x' : X} (hx : f x ∉ singularValues f)
    (h : f x' = f x) : x' = x :=
  by_contra fun hne => hx ⟨x', x, h, rfl, hne⟩

section Model

variable [TopologicalSpace X]

/-- The open partial homeomorphisms `η` and `e` carry the graph of `f`, over the source of `e`, to
all of the relation `A` that lies over their targets. -/
structure IsModel (f : X → X) (A : Set (X × X)) (η e : OpenPartialHomeomorph X X) : Prop where
  source_eq : η.source = f ⁻¹' e.source
  mem : ∀ u ∈ η.source, (η u, e (f u)) ∈ A
  exists_eq : ∀ p ∈ A, p.1 ∈ η.target ∨ p.2 ∈ e.target → ∃ u ∈ η.source, p = (η u, e (f u))

/-- Around `y` the relation looks like `f` around one of its singular values. -/
def IsModelled (f : X → X) (A : Set (X × X)) (y : X) : Prop :=
  ∃ (η e : OpenPartialHomeomorph X X) (s : X),
    IsModel f A η e ∧ s ∈ singularValues f ∧ s ∈ e.source ∧ e s = y

variable {f : X → X} {A A' : Set (X × X)} {η e : OpenPartialHomeomorph X X}

/-- The fibres over the target of a model are images of point inverses of `f`. -/
theorem IsModel.fibre_eq (h : IsModel f A η e) {w : X} (hw : w ∈ e.source) :
    fibre A (e w) = η '' (f ⁻¹' {w}) := by
  ext x
  constructor
  · intro hx
    obtain ⟨u, hu, hp⟩ := h.exists_eq (x, e w) hx (Or.inr (e.map_source hw))
    have hu' : f u ∈ e.source := h.source_eq.subset hu
    refine ⟨u, ?_, (congrArg Prod.fst hp).symm⟩
    exact (e.injOn hw hu' (congrArg Prod.snd hp)).symm
  · rintro ⟨u, hu, rfl⟩
    have hu' : f u = w := hu
    have : u ∈ η.source := by rw [h.source_eq, mem_preimage, hu']; exact hw
    simpa [fibre, hu'] using h.mem u this

/-- The image of a singular value under a model is singular. -/
theorem IsModel.map_mem_singular (h : IsModel f A η e) {w : X} (hw : w ∈ e.source)
    (hs : w ∈ singularValues f) : e w ∈ singular A := by
  obtain ⟨u, u', hu, hu', hne⟩ := hs
  have hm : ∀ z, f z = w → z ∈ η.source := fun z hz => by
    rw [h.source_eq, mem_preimage, hz]; exact hw
  refine ⟨η u, η u', ?_, ?_, fun he => hne (η.injOn (hm u hu) (hm u' hu') he)⟩
  · simpa [hu] using h.mem u (hm u hu)
  · simpa [hu'] using h.mem u' (hm u' hu')

/-- A model survives a change of the relation away from an open set of the second factor. -/
theorem IsModelled.congr (hf : Continuous f) {y : X} (h : IsModelled f A y) {O : Set X}
    (hO : IsOpen O) (hy : y ∈ O) (hmem : ∀ p ∈ A, p.2 ∈ O → p ∈ A')
    (hmem' : ∀ p ∈ A', p.2 ∈ O → p ∈ A)
    (hrow : ∀ p ∈ A', p ∈ A ∨ ∀ z, (p.1, z) ∈ A → z ∉ O) : IsModelled f A' y := by
  obtain ⟨η, e, s, hM, hs, hse, rfl⟩ := h
  set W : Set X := e.source ∩ e ⁻¹' O with hW
  have hWo : IsOpen W := e.isOpen_inter_preimage hO
  refine ⟨η.restrOpen (f ⁻¹' W) (hWo.preimage hf), e.restrOpen W hWo, s, ?_, hs,
    ⟨hse, hse, hy⟩, rfl⟩
  refine ⟨?_, fun u hu => hmem _ (hM.mem u hu.1) hu.2.2, fun p hp hcase => ?_⟩
  · ext u
    simp only [OpenPartialHomeomorph.restrOpen_source, mem_inter_iff, mem_preimage, hW,
      hM.source_eq]
  have hpA : p ∈ A := by
    rcases hcase with h1 | h2
    · rcases hrow p hp with h | h
      · exact h
      · exfalso
        set u := η.symm p.1
        have hu : u ∈ η.source := η.map_target h1.1
        have hz := hM.mem u hu
        rw [η.right_inv h1.1] at hz
        exact h _ hz h1.2.2
    · refine hmem' p hp ?_
      have := h2.2.2
      rwa [mem_preimage, e.right_inv h2.1] at this
  obtain ⟨u, hu, hpu⟩ := hM.exists_eq p hpA (hcase.imp (·.1) (·.1))
  have hfu : f u ∈ e.source := hM.source_eq.subset hu
  refine ⟨u, ⟨hu, hfu, ?_⟩, hpu⟩
  rcases hcase with h1 | h2
  · have h := h1.2
    rw [mem_preimage, hpu, η.left_inv hu] at h
    exact h.2
  · have h := h2.2
    rw [mem_preimage, hpu, e.left_inv hfu] at h
    exact h.2

/-- Models compose with partial homeomorphisms that carry one relation into another. -/
theorem IsModelled.map {g : Set (X × X)} {α β : OpenPartialHomeomorph X X} {Ua Ub : Set X}
    (hUa : Ua ⊆ α.source) (hUb : Ub ⊆ β.source) (hg : ∀ p ∈ g, p.1 ∈ Ua ∧ p.2 ∈ Ub)
    (hmem : ∀ p ∈ g, (α p.1, β p.2) ∈ A)
    (hexists : ∀ p ∈ A, p.1 ∈ α '' Ua ∨ p.2 ∈ β '' Ub → ∃ q ∈ g, p = (α q.1, β q.2))
    {η e : OpenPartialHomeomorph X X} {s : X} (hM : IsModel f g η e)
    (hs : s ∈ singularValues f) (hse : s ∈ e.source) (hη : η.target ⊆ Ua)
    (he : e.target ⊆ Ub) : IsModelled f A (β (e s)) := by
  have hsrc : (e.trans β).source = e.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact inter_eq_left.2 fun z hz => hUb (he (e.map_source hz))
  have hsrc' : (η.trans α).source = η.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact inter_eq_left.2 fun z hz => hUa (hη (η.map_source hz))
  refine ⟨η.trans α, e.trans β, s, ⟨?_, ?_, ?_⟩, hs, hsrc ▸ hse, rfl⟩
  · rw [hsrc, hsrc', hM.source_eq]
  · intro u hu
    exact hmem _ (hM.mem u (hsrc' ▸ hu))
  intro p hp hcase
  have h1 : ∀ z ∈ (η.trans α).target, ∃ u ∈ η.source, z = α (η u) := fun z hz =>
    ⟨_, hsrc' ▸ (η.trans α).map_target hz, ((η.trans α).right_inv hz).symm⟩
  have h2 : ∀ z ∈ (e.trans β).target, ∃ w ∈ e.source, z = β (e w) := fun z hz =>
    ⟨_, hsrc ▸ (e.trans β).map_target hz, ((e.trans β).right_inv hz).symm⟩
  have hc : p.1 ∈ α '' Ua ∨ p.2 ∈ β '' Ub := by
    rcases hcase with h | h
    · obtain ⟨u, hu, huz⟩ := h1 _ h
      exact Or.inl ⟨η u, hη (η.map_source hu), huz.symm⟩
    · obtain ⟨w, hw, hwz⟩ := h2 _ h
      exact Or.inr ⟨e w, he (e.map_source hw), hwz.symm⟩
  obtain ⟨q, hq, hpq⟩ := hexists p hp hc
  have hq' : q.1 ∈ η.target ∨ q.2 ∈ e.target := by
    rcases hcase with h | h
    · obtain ⟨u, hu, huz⟩ := h1 _ h
      rw [hpq] at huz
      exact Or.inl ((α.injOn (hUa (hg q hq).1) (hUa (hη (η.map_source hu))) huz).symm ▸
        η.map_source hu)
    · obtain ⟨w, hw, hwz⟩ := h2 _ h
      rw [hpq] at hwz
      exact Or.inr ((β.injOn (hUb (hg q hq).2) (hUb (he (e.map_source hw))) hwz).symm ▸
        e.map_source hw)
  obtain ⟨u, hu, hqu⟩ := hM.exists_eq q hq hq'
  exact ⟨u, hsrc'.symm ▸ hu, by rw [hpq, hqu]; rfl⟩

/-- An injective part of a closed map is an open partial homeomorphism. -/
noncomputable def injectivePart [Nonempty X] [CompactSpace X] [T2Space X] (φ : X → X)
    (hφ : Continuous φ) (V : Set X) (hV : IsOpen V) (hVr : V ⊆ range φ)
    (hinj : ∀ a b, φ b ∈ V → φ a = φ b → a = b) : OpenPartialHomeomorph X X where
  toFun := φ
  invFun := Function.invFun φ
  source := φ ⁻¹' V
  target := V
  map_source' _ ha := ha
  map_target' _ hy := by
    rw [mem_preimage, Function.invFun_eq (hVr hy)]
    exact hy
  left_inv' a ha := hinj _ a ha (Function.invFun_eq ⟨a, rfl⟩)
  right_inv' _ hy := Function.invFun_eq (hVr hy)
  open_source := hV.preimage hφ
  open_target := hV
  continuousOn_toFun := hφ.continuousOn
  continuousOn_invFun := by
    rw [continuousOn_open_iff hV]
    intro t ht
    have heq : V ∩ Function.invFun φ ⁻¹' t = V \ φ '' tᶜ := by
      ext y
      constructor
      · rintro ⟨hy, hyt⟩
        refine ⟨hy, ?_⟩
        rintro ⟨a, ha, rfl⟩
        have hb : φ (Function.invFun φ (φ a)) = φ a := Function.invFun_eq ⟨a, rfl⟩
        rw [mem_preimage, hinj _ a hy hb] at hyt
        exact ha hyt
      · rintro ⟨hy, hyt⟩
        exact ⟨hy, by_contra fun h => hyt ⟨_, h, Function.invFun_eq (hVr hy)⟩⟩
    rw [heq]
    exact hV.sdiff (ht.isClosed_compl.isCompact.image hφ).isClosed

end Model

section Metric

variable [MetricSpace X]

/-- The singular points whose fibres have diameter at least `ε`. -/
def bigValues (A : Set (X × X)) (ε : ℝ) : Set X :=
  {y | y ∈ singular A ∧ ε ≤ diam (fibre A y)}

/-- The singular values whose point inverses have diameter at least `ε`. -/
theorem bigValues_graph (f : X → X) (ε : ℝ) :
    bigValues {p : X × X | f p.1 = p.2} ε =
      {y | y ∈ singularValues f ∧ ε ≤ diam (f ⁻¹' {y})} :=
  rfl

/-- A relation all whose singular values of size at least `ε` are finite in number, for every
positive `ε`, has countably many singular values. -/
theorem countable_singular [CompactSpace X] {A : Set (X × X)}
    (h : ∀ ε > (0 : ℝ), (bigValues A ε).Finite) : (singular A).Countable := by
  refine (countable_iUnion fun n : ℕ =>
    (h (1 / (n + 1)) (by positivity)).countable).mono fun y hy => ?_
  obtain ⟨x, x', hx, hx', hne⟩ := hy
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
  exact mem_iUnion.2 ⟨n, ⟨x, x', hx, hx', hne⟩, hn.le.trans
    (dist_le_diam_of_mem isBounded_of_compactSpace hx hx')⟩

/-- A continuous map of a compact set carries sets of small diameter to sets of small
diameter. -/
theorem exists_diam_image_lt {Z : Type*} [MetricSpace Z] {φ : X → Z} {K : Set X} (hK : IsCompact K) (hφ : ContinuousOn φ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ⊆ K, diam s < δ → diam (φ '' s) < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hφ) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun s hs hd => (diam_le_of_forall_dist_le (half_pos hε).le ?_).trans_lt
    (half_lt_self hε)⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact (h a (hs ha) b (hs hb)
    ((dist_le_diam_of_mem (hK.isBounded.subset hs) ha hb).trans_lt hd)).le

/-- An admissible relation: closed, surjective both ways, locally modelled on `f` where it is
many-valued, with finitely many large fibres of each kind, and single valued on the closed sets
`C₁` and `C₂`, which it matches. -/
structure Admissible (f : X → X) (C₁ C₂ : Set X) (A : Set (X × X)) : Prop where
  isClosed : IsClosed A
  exists_right : ∀ x, ∃ y, (x, y) ∈ A
  exists_left : ∀ y, ∃ x, (x, y) ∈ A
  model : ∀ y ∈ singular A, IsModelled f A y
  modelTranspose : ∀ x ∈ singular (transpose A), IsModelled f (transpose A) x
  null : ∀ ε > (0 : ℝ), (bigValues A ε).Finite
  nullTranspose : ∀ ε > (0 : ℝ), (bigValues (transpose A) ε).Finite
  mem_iff : ∀ p ∈ A, p.1 ∈ C₁ ↔ p.2 ∈ C₂
  not_singular : ∀ y ∈ C₂, y ∉ singular A
  not_singularTranspose : ∀ x ∈ C₁, x ∉ singular (transpose A)

/-- Exchanging the factors keeps a relation admissible. -/
theorem Admissible.transpose {f : X → X} {C₁ C₂ : Set X} {A : Set (X × X)}
    (h : Admissible f C₁ C₂ A) : Admissible f C₂ C₁ (BallToBall.transpose A) where
  isClosed := h.isClosed.preimage continuous_swap
  exists_right := h.exists_left
  exists_left := h.exists_right
  model := h.modelTranspose
  modelTranspose := h.model
  null := h.nullTranspose
  nullTranspose := h.null
  mem_iff p hp := (h.mem_iff p.swap hp).symm
  not_singular := h.not_singularTranspose
  not_singularTranspose := h.not_singular

end Metric

end DecompositionSpace.BallToBall
