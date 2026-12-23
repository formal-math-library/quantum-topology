import Canon.Lemmas.Bordism.Torus.StructuredTransport

/-!
# Restriction of a structured manifold to an open set, and tuples of pieces

The cell of a manifold with a structure only depends on the part over the box and on the
functions on the manifold: it is the cell of every restriction to an open set that contains this
part.  Finitely many manifolds in one vector space with disjoint images give a tuple of cells,
whose unions under maps of pointed sets are the cells of the unions.

## Main definitions

* `HigherBord.StructuredSubset.restrict`: the restriction to an open set.
* `HigherBord.StructuredSubset.tupleCell`: the tuple of finitely many pieces.

## Main results

* `HigherBord.StructuredSubset.cell_eq_of_eqOn`, `HigherBord.StructuredSubset.cell_restrict`.
* `HigherBord.StructuredSubset.push_tupleCell`: unions of pieces.
-/

open Bundle Set Function Filter CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff Topology

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]
  {n a b m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace StructuredSubset

/-- The points of the graph of a cell: a tangent vector of the manifold over the box, placed by
linear coordinates and the functions, with its image in the bundle. -/
noncomputable def graphPoint [FiniteDimensional ℝ V] (N : StructuredSubset F E n V)
    (f : V → Fin (1 + 1) → ℝ) (v : N.carrier) (s : ExtSimplex 0)
    (u : tangentSpace N.carrier (v : V)) : GraphInf F E (1 + 1) 0 :=
  (((extendZero (Module.finrank ℝ V) (coords V (v : V)), f v, s),
    (extendZero (Module.finrank ℝ V) (coords V (u : V)), fderiv ℝ f (v : V) u)), N.total v u)

/-- The restriction of a structured manifold to an open set. -/
noncomputable def restrict (N : StructuredSubset F E n V) (O : Set V) (hO : IsOpen O) :
    StructuredSubset F E n V where
  carrier := N.carrier ∩ O
  isSubmanifold v hv := by
    obtain ⟨c, G, hc, hG⟩ := N.isSubmanifold v hv.1
    exact ⟨c, G, hc, hG.inter_open hO hv.2⟩
  base v := N.base ⟨v, v.2.1⟩
  continuous_base := N.continuous_base.comp (continuous_subtype_val.subtype_mk _)
  triv v := (LinearEquiv.ofEq _ _ (tangentSpace_inter_of_isOpen hO v.2.2)).trans
    (N.triv ⟨v, v.2.1⟩)
  continuous_triv := by
    let φ : {w : V × V // w.1 ∈ N.carrier ∩ O ∧ w.2 ∈ tangentSpace (N.carrier ∩ O) w.1} →
        {w : V × V // w.1 ∈ N.carrier ∧ w.2 ∈ tangentSpace N.carrier w.1} :=
      fun q => ⟨q.1, q.2.1.1, tangentSpace_inter_of_isOpen hO q.2.1.2 ▸ q.2.2⟩
    have hφ : Continuous φ := continuous_subtype_val.subtype_mk _
    exact N.continuous_triv.comp hφ

theorem total_restrict (N : StructuredSubset F E n V) {O : Set V} (hO : IsOpen O)
    {v : (N.restrict O hO).carrier} {u : tangentSpace (N.restrict O hO).carrier (v : V)}
    {u' : tangentSpace N.carrier (v : V)} (hu : (u' : V) = u) :
    (N.restrict O hO).total v u = N.total ⟨v, v.2.1⟩ u' := by
  obtain ⟨u', h'⟩ := u'
  subst hu
  rfl

/-- A compact set containing the part over the box inside an open set makes the restriction to
that open set fit. -/
theorem Fits.restrict {N : StructuredSubset F E n V} {f : V → Fin (1 + 1) → ℝ} {I : Cuts a b}
    (h : N.Fits f I) {O : Set V} (hO : IsOpen O) {K : Set V} (hK : IsClosed K) (hKO : K ⊆ O)
    (hbox : ∀ v ∈ N.carrier, I.InBox (f v) → v ∈ K) : (N.restrict O hO).Fits f I := by
  obtain ⟨⟨C, hCM, hC, hC'⟩, ht⟩ := h
  refine ⟨⟨C ∩ K, fun v hv => ⟨hCM hv.1, hKO hv.2⟩, hC.inter_right hK,
    fun v hv hv' => ⟨hC' v hv.1 hv', hbox v hv.1 hv'⟩⟩, fun i j v hv hv' ha hb w => ?_⟩
  obtain ⟨u, hu, hui⟩ := ht i j v hv.1 hv' ha hb w
  exact ⟨u, (tangentSpace_inter_of_isOpen hO hv.2).symm ▸ hu, hui⟩

variable [FiniteDimensional ℝ V] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The graph of a cell consists of its graph points over the box. -/
theorem mem_graph_cell (N : StructuredSubset F E n V) {f : V → Fin (1 + 1) → ℝ}
    (hf : ContDiff ℝ ∞ f) {I : Cuts a b} (h : N.Fits f I) {z : GraphInf F E (1 + 1) 0}
    (β : Fin 1) :
    z ∈ (N.cell f hf I h).1.2 β ↔ ∃ (v : N.carrier) (s : ExtSimplex 0)
      (u : tangentSpace N.carrier (v : V)), I.InBox (f v) ∧ z = N.graphPoint f v s u := by
  constructor
  · rintro ⟨v, s, u, hbox, rfl⟩
    refine ⟨v, s, u, (I.mem_boxFamily_iff _ s).1 hbox, ?_⟩
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl
    · exact congrArg (extendZero _) (N.fderiv_model_map_fst _ _ _ _)
    · exact N.fderiv_model_map_snd (hf.comp contDiff_fst) (v : V) u 0
  · rintro ⟨v, s, u, hbox, rfl⟩
    refine ⟨v, s, u, (I.mem_boxFamily_iff _ s).2 hbox, ?_⟩
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl
    · exact (congrArg (extendZero _) (N.fderiv_model_map_fst _ _ _ _)).symm
    · exact (N.fderiv_model_map_snd (hf.comp contDiff_fst) (v : V) u 0).symm

/-- The cell only depends on the functions on the manifold. -/
theorem cell_eq_of_eqOn (N : StructuredSubset F E n V) {f f' : V → Fin (1 + 1) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f') (hff' : EqOn f f' N.carrier) {I : Cuts a b}
    (h : N.Fits f I) (h' : N.Fits f' I) : N.cell f hf I h = N.cell f' hf' I h' := by
  have key : ∀ (v : N.carrier) (s : ExtSimplex 0) (u : tangentSpace N.carrier (v : V)),
      N.graphPoint f v s u = N.graphPoint f' v s u := fun v s u => by
    simp only [graphPoint, hff' v.2, fderiv_apply_eq_of_eqOn N.isSubmanifold v.2
      (hf.differentiable (by simp) _) (hf'.differentiable (by simp) _) hff' u.2]
  refine Subtype.ext (Prod.ext rfl (funext fun β => Set.ext fun z => ?_))
  rw [N.mem_graph_cell hf h, N.mem_graph_cell hf' h']
  constructor <;> rintro ⟨v, s, u, hbox, rfl⟩
  · exact ⟨v, s, u, hff' v.2 ▸ hbox, key v s u⟩
  · exact ⟨v, s, u, by rwa [hff' v.2], (key v s u).symm⟩

/-- The cell of a restriction to an open set containing the part over the box is the cell. -/
theorem cell_restrict (N : StructuredSubset F E n V) {f : V → Fin (1 + 1) → ℝ}
    (hf : ContDiff ℝ ∞ f) {I : Cuts a b} {O : Set V} (hO : IsOpen O) (h : N.Fits f I)
    (h' : (N.restrict O hO).Fits f I) (hbox : ∀ v ∈ N.carrier, I.InBox (f v) → v ∈ O) :
    (N.restrict O hO).cell f hf I h' = N.cell f hf I h := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => Set.ext fun z => ?_))
  rw [mem_graph_cell _ hf h', N.mem_graph_cell hf h]
  constructor
  · rintro ⟨v, s, u, hb, rfl⟩
    have hu : (u : V) ∈ tangentSpace N.carrier (v : V) :=
      (tangentSpace_inter_of_isOpen hO v.2.2 :
        tangentSpace (N.carrier ∩ O) (v : V) = _) ▸ u.2
    exact ⟨⟨v, v.2.1⟩, s, ⟨u, hu⟩, hb, Prod.ext rfl (N.total_restrict hO rfl)⟩
  · rintro ⟨v, s, u, hb, rfl⟩
    have hv : (v : V) ∈ O := hbox v v.2 hb
    have hu : (u : V) ∈ tangentSpace (N.restrict O hO).carrier (v : V) :=
      (tangentSpace_inter_of_isOpen hO hv :
        tangentSpace (N.carrier ∩ O) (v : V) = _).symm ▸ u.2
    refine ⟨⟨v, v.2, hv⟩, s, ⟨u, hu⟩, hb, Prod.ext rfl (Eq.symm ?_)⟩
    exact N.total_restrict hO (v := ⟨v, v.2, hv⟩) (u := ⟨u, hu⟩) (u' := u) rfl

/-- Finitely many disjoint structured manifolds in one vector space, with the same functions and
intervals, give a tuple. -/
noncomputable def tupleCell (N : Fin m → StructuredSubset F E n V) (f : V → Fin (1 + 1) → ℝ)
    (hf : ContDiff ℝ ∞ f) (I : Cuts a b) (h : ∀ β, (N β).Fits f I)
    (hdisj : Pairwise (Disjoint on fun β => (N β).carrier)) :
    Cell (PBordStrGamma F E n (1 + 1)) m a b :=
  ⟨(I, fun β => ((N β).cell f hf I (h β)).1.2 0),
    ⟨Module.finrank ℝ V, fun β =>
      ⟨((N β).model _ (hf.comp contDiff_fst)).strSimplex I (fun _ => (0 : Icc (0 : ℝ) 1).1)
        contDiff_const (fun _ => (0 : Icc (0 : ℝ) 1).2) ((N β).fits_model hf (h β)), rfl,
        Model.graphInf_strSimplex _ _ _ _⟩⟩,
    by
      intro β β' hββ'
      change Disjoint (GraphInf.support F E _) (GraphInf.support F E _)
      refine Set.disjoint_left.2 ?_
      rintro y ⟨z, hz, rfl⟩ ⟨z', hz', hzz'⟩
      obtain ⟨v, s, u, -, rfl⟩ := ((N β).mem_graph_cell hf (h β) 0).1 hz
      obtain ⟨v', s', u', -, rfl⟩ := ((N β').mem_graph_cell hf (h β') 0).1 hz'
      have hvv : (v' : V) = v := (coords V).injective
        (extendZero_injective _ (congrArg Prod.fst hzz'))
      exact Set.disjoint_left.1 (hdisj hββ') v.2 (hvv ▸ v'.2)⟩

/-- The union of the pieces over a fibre of a map of pointed sets, the structure of each piece
being the restriction of that of the union, is the image of the tuple under the map. -/
theorem push_tupleCell (N : Fin m → StructuredSubset F E n V) {f : V → Fin (1 + 1) → ℝ}
    (hf : ContDiff ℝ ∞ f) {I : Cuts a b} (h : ∀ β, (N β).Fits f I)
    (hdisj : Pairwise (Disjoint on fun β => (N β).carrier))
    (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)) (N₀ : StructuredSubset F E n V) (h₀ : N₀.Fits f I)
    (hcover : ∀ v ∈ N₀.carrier, I.InBox (f v) →
      ∃ β, φ.hom.toFun β.succ = (0 : Fin 1).succ ∧ v ∈ (N β).carrier)
    (hpiece : ∀ β, φ.hom.toFun β.succ = (0 : Fin 1).succ → ∀ (v : (N β).carrier)
      (u : tangentSpace (N β).carrier (v : V)), ∃ (v₀ : N₀.carrier)
        (u₀ : tangentSpace N₀.carrier (v₀ : V)), (v₀ : V) = v ∧ (u₀ : V) = u ∧
          N₀.total v₀ u₀ = (N β).total v u) :
    (tupleCell N f hf I h hdisj).push φ = N₀.cell f hf I h₀ := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => Set.ext fun z => ?_))
  obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  change z ∈ (⋃ β : Fin m, ⋃ (_ : φ.hom.toFun β.succ = (0 : Fin 1).succ),
    ((N β).cell f hf I (h β)).1.2 0) ↔ _
  simp only [Set.mem_iUnion, mem_graph_cell]
  constructor
  · rintro ⟨β, hβ, v, s, u, hb, rfl⟩
    obtain ⟨v₀, u₀, hv, hu, ht⟩ := hpiece β hβ v u
    refine ⟨v₀, s, u₀, by rwa [hv], ?_⟩
    simp only [graphPoint, hv, hu, ht]
  · rintro ⟨v, s, u, hb, rfl⟩
    obtain ⟨β, hβ, hvβ⟩ := hcover v v.2 hb
    have hle : tangentSpace (N β).carrier (v : V) ≤ tangentSpace N₀.carrier (v : V) :=
      fun x hx => by
      obtain ⟨v₀, u₀, hv, hu, -⟩ := hpiece β hβ ⟨v, hvβ⟩ ⟨x, hx⟩
      have hx' : x ∈ tangentSpace N₀.carrier (v₀ : V) := (show (u₀ : V) = x from hu) ▸ u₀.2
      rwa [hv] at hx'
    have heq := Submodule.eq_of_le_of_finrank_eq hle
      ((finrank_tangentSpace (N β).isSubmanifold hvβ).trans
        (finrank_tangentSpace N₀.isSubmanifold v.2).symm)
    have hu : (u : V) ∈ tangentSpace (N β).carrier (v : V) := heq.symm ▸ u.2
    obtain ⟨v₀, u₀, hv, hu', ht⟩ := hpiece β hβ ⟨v, hvβ⟩ ⟨u, hu⟩
    refine ⟨β, hβ, ⟨v, hvβ⟩, s, ⟨u, hu⟩, hb, Prod.ext rfl ?_⟩
    exact (N₀.total_congr hv.symm hu'.symm).trans ht

end StructuredSubset

end HigherBord
