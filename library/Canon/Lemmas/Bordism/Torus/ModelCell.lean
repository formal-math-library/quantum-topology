import Canon.Lemmas.Bordism.Torus.ModelTuple
import Canon.Lemmas.HigherCat.TwoFold.Values
import Canon.Lemmas.Tangle.Higher.PointIntervals

/-!
# Cells given by models

For two box directions a model gives vertices of the levels of the bisimplicial space of
structured bordisms, one for each parameter in `[0, 1]`.  The vertices at `0` and at `1`, over
intervals that may differ, are joined by an edge when the model fits the moving intervals.

## Main definitions

* `HigherBord.Model.cell`: the vertex of a model at a parameter.

## Main results

* `HigherBord.Model.exists_edge`, `HigherBord.Model.piZero_mk_cell_zero_eq`: the edge between the
  two end vertices of a model, and their equality as path components.
* `HigherBord.Model.reindex_cell`: the maps of levels select intervals.
-/

open Bundle Set Function Filter CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff Topology

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n r a b a' b' : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Intervals in the two box directions for the level `(a, b)`, with no parameter. -/
abbrev Cuts (a b : ℕ) : Type := ∀ i : Fin (1 + 1), IntSimplex (index a b i).len 0

namespace Model

variable (m : Model F E n r (1 + 1) V)

/-- The vertex of a model at the parameter `p`. -/
noncomputable def cell (I : Cuts a b) (p : Icc (0 : ℝ) 1) (hfit : m.Fits I fun _ => p.1) :
    Cell (PBordStrGamma F E n (1 + 1)) 1 a b :=
  m.single I (fun _ => p.1) contDiff_const (fun _ => p.2) hfit

/-- The maps of levels select intervals of the vertex of a model. -/
theorem reindex_cell {I : Cuts a b} {p : Icc (0 : ℝ) 1} (hfit : m.Fits I fun _ => p.1)
    (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) (g : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌) :
    (m.cell I p hfit).reindex f g =
      m.cell (fun i => (I i).reindex (((cellIndexFunctor 1 (1 + 1)).map (f, g)) i).toOrderHom) p
        (hfit.reindex _) :=
  m.reindex_single contDiff_const (fun _ => p.2) hfit _

/-- The parameter of the edge of a model: a smooth step of the second barycentric coordinate. -/
noncomputable def edgeParam (x : Fin (1 + 1) → ℝ) : ℝ := Real.smoothTransition (x 1)

theorem contDiff_edgeParam : ContDiff ℝ ∞ edgeParam :=
  Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ (1 : Fin (1 + 1)))

theorem edgeParam_mem (x : Fin (1 + 1) → ℝ) : edgeParam x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem edgeParam_vertex_zero (s : ExtSimplex 0) :
    edgeParam (ExtSimplex.pushforward (fun _ : Fin 1 => (0 : Fin 2)) s.1) = 0 := by
  simp [edgeParam, ExtSimplex.pushforward]

theorem edgeParam_vertex_one (s : ExtSimplex 0) :
    edgeParam (ExtSimplex.pushforward (fun _ : Fin 1 => (1 : Fin 2)) s.1) = 1 := by
  have hs : s.1 0 = 1 := by simpa [Fin.sum_univ_succ] using s.2
  simp [edgeParam, ExtSimplex.pushforward, hs]

omit [FiniteDimensional ℝ V] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] in
theorem graph_congr_param {k : Fin (1 + 1) → ℕ} {I : ∀ i, IntSimplex (k i) 0}
    {μ μ' : (Fin (0 + 1) → ℝ) → ℝ} (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1)
    (hμI' : ∀ x, μ' x ∈ Icc (0 : ℝ) 1) (h : ∀ s : ExtSimplex 0, μ s.1 = μ' s.1) :
    m.graph I μ hμI = m.graph I μ' hμI' := by
  have key : ∀ (v : m.M) (s : ExtSimplex 0) (u : tangentSpace m.M (v : V)) (q q' : Icc (0 : ℝ) 1),
      q = q' → ((((extendZero r (m.map ((v : V), q.1)).1, (m.map ((v : V), q.1)).2, s),
        (extendZero r (fderiv ℝ (fun w => m.map (w, q.1)) (v : V) u).1,
          (fderiv ℝ (fun w => m.map (w, q.1)) (v : V) u).2)),
        TotalSpace.mk' F (m.base (v, q)) (m.triv (v, q) u)) : GraphInf F E (1 + 1) 0) =
      (((extendZero r (m.map ((v : V), q'.1)).1, (m.map ((v : V), q'.1)).2, s),
        (extendZero r (fderiv ℝ (fun w => m.map (w, q'.1)) (v : V) u).1,
          (fderiv ℝ (fun w => m.map (w, q'.1)) (v : V) u).2)),
        TotalSpace.mk' F (m.base (v, q')) (m.triv (v, q') u)) := by
    rintro v s u q q' rfl
    rfl
  ext z
  constructor <;> rintro ⟨v, s, u, hbox, rfl⟩
  · exact ⟨v, s, u, by rwa [← h], key v s u ⟨μ s.1, hμI _⟩ ⟨μ' s.1, hμI' _⟩ (Subtype.ext (h s))⟩
  · exact ⟨v, s, u, by rwa [h], key v s u ⟨μ' s.1, hμI' _⟩ ⟨μ s.1, hμI _⟩ (Subtype.ext (h s).symm)⟩

/-- The edge of a model that fits moving intervals joins its two end vertices. -/
theorem exists_edge {I₀ I₁ : Cuts a b}
    (hfit : m.Fits (fun i => IntSimplex.segment (I₀ i) (I₁ i)) edgeParam)
    (h₀ : m.Fits I₀ fun _ => (0 : Icc (0 : ℝ) 1).1)
    (h₁ : m.Fits I₁ fun _ => (1 : Icc (0 : ℝ) 1).1) :
    ∃ e : (((PBordStrGamma F E n (1 + 1)).obj (1 : ℕ)).obj (op (index a b))) _⦋1⦌,
      (((PBordStrGamma F E n (1 + 1)).obj (1 : ℕ)).obj (op (index a b))).δ 1 e =
          m.cell I₀ 0 h₀ ∧
        (((PBordStrGamma F E n (1 + 1)).obj (1 : ℕ)).obj (op (index a b))).δ 0 e =
          m.cell I₁ 1 h₁ := by
  refine ⟨m.single _ edgeParam contDiff_edgeParam edgeParam_mem hfit, ?_, ?_⟩
  · change StableStrTuple.spatial (SimplexCategory.δ (1 : Fin 2)).toOrderHom _ = _
    have hf : ((SimplexCategory.δ (1 : Fin 2)).toOrderHom : Fin 1 → Fin 2) = fun _ => 0 := by
      funext j
      obtain rfl : j = 0 := Fin.fin_one_eq_zero j
      rfl
    rw [hf, m.spatial_single]
    refine m.single_eq_of_graph_eq m (funext fun i => IntSimplex.segment_spatial_zero _ _) ?_
    rw [funext fun i => IntSimplex.segment_spatial_zero (I₀ i) (I₁ i)]
    exact m.graph_congr_param _ _ edgeParam_vertex_zero
  · change StableStrTuple.spatial (SimplexCategory.δ (0 : Fin 2)).toOrderHom _ = _
    have hf : ((SimplexCategory.δ (0 : Fin 2)).toOrderHom : Fin 1 → Fin 2) = fun _ => 1 := by
      funext j
      obtain rfl : j = 0 := Fin.fin_one_eq_zero j
      rfl
    rw [hf, m.spatial_single]
    refine m.single_eq_of_graph_eq m (funext fun i => IntSimplex.segment_spatial_one _ _) ?_
    rw [funext fun i => IntSimplex.segment_spatial_one (I₀ i) (I₁ i)]
    exact m.graph_congr_param _ _ edgeParam_vertex_one

/-- The two end vertices of a model that fits moving intervals lie in one path component. -/
theorem piZero_mk_cell_zero_eq {I₀ I₁ : Cuts a b}
    (hfit : m.Fits (fun i => IntSimplex.segment (I₀ i) (I₁ i)) edgeParam)
    (h₀ : m.Fits I₀ fun _ => (0 : Icc (0 : ℝ) 1).1)
    (h₁ : m.Fits I₁ fun _ => (1 : Icc (0 : ℝ) 1).1) :
    SSet.π₀.mk (m.cell I₀ 0 h₀) = SSet.π₀.mk (m.cell I₁ 1 h₁) := by
  obtain ⟨e, he₀, he₁⟩ := m.exists_edge hfit h₀ h₁
  exact SSet.π₀.sound (SSet.Edge.mk e he₀ he₁)

end Model

end HigherBord
