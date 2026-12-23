import Canon.Lemmas.Bordism.Torus.ModelStr
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.Bordism.Higher.IntSimplex

/-!
# Tuples of bordisms given by models

The structured simplex of a model is a one-entry tuple of the structured bordisms.  It commutes
with the structure maps: a map of vertex sets is composed with the parameter, and a selection of
intervals keeps the model.  Two models with the same graph over the same intervals give the same
tuple.

## Main definitions

* `HigherBord.Model.single`: the tuple of one entry of a model.

## Main results

* `HigherBord.Model.single_eq_of_graph_eq`, `HigherBord.Model.spatial_single`,
  `HigherBord.Model.reindex_single`.
-/

open Bundle Set Function Filter
open scoped ContDiff Topology

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n r d l l' : ℕ} {k k' : Fin d → ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Model

section Fits

variable {m : Model F E n r d V} {I : ∀ i : Fin d, IntSimplex (k i) l}
  {μ : (Fin (l + 1) → ℝ) → ℝ}

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] in
theorem Fits.spatial (h : m.Fits I μ) (f : Fin (l' + 1) → Fin (l + 1)) :
    m.Fits (fun i => (I i).spatial f) (μ ∘ ExtSimplex.pushforward f) :=
  ⟨⟨h.1.choose, h.1.choose_spec.1, h.1.choose_spec.2.1,
      fun v hv s hs => h.1.choose_spec.2.2 v hv (ExtSimplex.map f s) hs⟩,
    fun i j v hv s hs ha hb => h.2 i j v hv (ExtSimplex.map f s) hs ha hb⟩

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] in
theorem Fits.reindex (h : m.Fits I μ) (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) :
    m.Fits (fun i => (I i).reindex (g i)) μ :=
  ⟨⟨h.1.choose, h.1.choose_spec.1, h.1.choose_spec.2.1,
      fun v hv s hs => h.1.choose_spec.2.2 v hv s (boxFamily_reindex_subset I g hs)⟩,
    fun i j v hv s hs ha hb => h.2 i (g i j) v hv s (boxFamily_reindex_subset I g hs) ha hb⟩

end Fits

variable [FiniteDimensional ℝ V] (m : Model F E n r d V)

/-- The tuple of one entry of the structured bordisms of a model. -/
noncomputable def single (I : ∀ i : Fin d, IntSimplex (k i) l) (μ : (Fin (l + 1) → ℝ) → ℝ)
    (hμ : ContDiff ℝ ∞ μ) (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1) (hfit : m.Fits I μ) :
    StableStrTuple F E n d 1 k l :=
  ⟨(I, fun _ => m.graph I μ hμI),
    ⟨r, fun _ => ⟨m.strSimplex I μ hμ hμI hfit, rfl, m.graphInf_strSimplex hμ hμI hfit⟩⟩,
    fun i j h => absurd (Subsingleton.elim i j) h⟩

/-- Models with the same graph over the same intervals give the same tuple. -/
theorem single_eq_of_graph_eq {r' : ℕ} {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [FiniteDimensional ℝ V'] (m' : Model F E n r' d V')
    {I I' : ∀ i : Fin d, IntSimplex (k i) l} {μ μ' : (Fin (l + 1) → ℝ) → ℝ}
    {hμ : ContDiff ℝ ∞ μ} {hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1} {hfit : m.Fits I μ}
    {hμ' : ContDiff ℝ ∞ μ'} {hμI' : ∀ x, μ' x ∈ Icc (0 : ℝ) 1} {hfit' : m'.Fits I' μ'}
    (hI : I = I') (hG : m.graph I μ hμI = m'.graph I' μ' hμI') :
    m.single I μ hμ hμI hfit = m'.single I' μ' hμ' hμI' hfit' :=
  Subtype.ext (Prod.ext hI (funext fun _ => hG))

omit [FiniteDimensional ℝ V] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] in
theorem graph_spatial {I : ∀ i : Fin d, IntSimplex (k i) l} {μ : (Fin (l + 1) → ℝ) → ℝ}
    (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1) (f : Fin (l' + 1) → Fin (l + 1)) :
    GraphInf.map f ⁻¹' m.graph I μ hμI =
      m.graph (fun i => (I i).spatial f) (μ ∘ ExtSimplex.pushforward f) (fun _ => hμI _) := by
  ext ⟨⟨⟨a, t, s⟩, w⟩, e⟩
  constructor
  · rintro ⟨v, s', u, hbox, h⟩
    obtain rfl : ExtSimplex.map f s = s' := congrArg (fun z : GraphInf F E d l => z.1.1.2.2) h
    refine ⟨v, s, u, hbox, Prod.ext (Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) ?_) ?_⟩
    · exact congrArg (fun z : GraphInf F E d l => z.1.1.1) h
    · exact congrArg (fun z : GraphInf F E d l => z.1.1.2.1) h
    · exact congrArg (fun z : GraphInf F E d l => z.1.2) h
    · exact congrArg (fun z : GraphInf F E d l => z.2) h
  · rintro ⟨v, s', u, hbox, h⟩
    rw [h]
    exact ⟨v, ExtSimplex.map f s', u, hbox, rfl⟩

/-- A map of vertex sets is composed with the parameter of a model. -/
theorem spatial_single {I : ∀ i : Fin d, IntSimplex (k i) l} {μ : (Fin (l + 1) → ℝ) → ℝ}
    (hμ : ContDiff ℝ ∞ μ) (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1) (hfit : m.Fits I μ)
    (f : Fin (l' + 1) → Fin (l + 1)) :
    (m.single I μ hμ hμI hfit).spatial f =
      m.single (fun i => (I i).spatial f) (μ ∘ ExtSimplex.pushforward f)
        (hμ.comp (ExtSimplex.pushforward f).contDiff) (fun _ => hμI _) (hfit.spatial f) :=
  Subtype.ext (Prod.ext rfl (funext fun _ => m.graph_spatial hμI f))

omit [FiniteDimensional ℝ V] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] in
theorem graph_reindex {I : ∀ i : Fin d, IntSimplex (k i) l} {μ : (Fin (l + 1) → ℝ) → ℝ}
    (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1) (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) :
    m.graph I μ hμI ∩ {z | z.1.1.2 ∈ boxFamily fun i => (I i).reindex (g i)} =
      m.graph (fun i => (I i).reindex (g i)) μ hμI := by
  ext z
  constructor
  · rintro ⟨⟨v, s, u, -, rfl⟩, hbox⟩
    exact ⟨v, s, u, hbox, rfl⟩
  · rintro ⟨v, s, u, hbox, rfl⟩
    exact ⟨⟨v, s, u, boxFamily_reindex_subset I g hbox, rfl⟩, hbox⟩

/-- Selecting intervals keeps the model. -/
theorem reindex_single {I : ∀ i : Fin d, IntSimplex (k i) l} {μ : (Fin (l + 1) → ℝ) → ℝ}
    (hμ : ContDiff ℝ ∞ μ) (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1) (hfit : m.Fits I μ)
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) :
    (m.single I μ hμ hμI hfit).reindex g =
      m.single (fun i => (I i).reindex (g i)) μ hμ hμI (hfit.reindex g) :=
  Subtype.ext (Prod.ext rfl (funext fun _ => m.graph_reindex hμI g))

end Model

end HigherBord
