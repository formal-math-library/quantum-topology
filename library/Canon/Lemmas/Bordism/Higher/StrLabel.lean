import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Tangle.Higher.PointCount

/-!
# The labels of structured bordisms of dimension zero

A bordism of dimension zero with an `(X, E)`-structure is a finite set of points, each sent to
a point of `X`, its label. Along a family of such bordisms over the extended simplex points
neither appear nor disappear, and the label of a point moves continuously. So, for a subset `U`
of `X` that is open and closed, whether a family has a point with label in `U` over a parameter
does not depend on the parameter: the parameters over which it has one form an open and closed
subset of the extended simplex, which is connected.

For the `Γ`-object of structured bordisms this says that having a point with label in `U` in a
given entry is constant along edges, in every level: two tuples that differ in this lie in
different path components.

## Main results

* `HigherBord.StrSimplex.exists_base_mem_iff`: a family of structured points has a point with
  label in an open and closed set over one parameter exactly when it has one over another.
* `HigherBord.PBordStrGamma.mk_ne_mk_of_proj_mem`: a tuple whose entry `β` has a point with
  label in an open and closed set `U` and a tuple whose entry `β` has none lie in different
  path components.
-/

open CategoryTheory Opposite Simplicial Bundle Filter Topology

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {r n d l : ℕ} {k : Fin d → ℕ}

namespace StrSimplex

/-- The parameters over which a family of structured points has a point with label in an open
set form an open subset of the extended simplex: near a point the family is the graph of a map
from the simplex, and the label is continuous. -/
theorem isOpen_setOf_exists_base_mem (σ : StrSimplex F E r 0 d k l) {U : Set X}
    (hU : IsOpen U) : IsOpen {s : ExtSimplex l | ∃ x : σ.M, x.1.2.2 = s ∧ σ.base x ∈ U} := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, rfl, hxU⟩
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 (hU.preimage σ.continuous_base)
  have hxO : x.1 ∈ O := by
    have h : x ∈ Subtype.val ⁻¹' O := by
      rw [hOU]
      exact hxU
    exact h
  obtain ⟨V, -, -, hVO, hV⟩ := σ.toPBordSimplex.exists_isOpen_existsUnique x.2 hO hxO
  filter_upwards [hV] with s hs
  obtain ⟨y, ⟨hyM, hyV, hys⟩, -⟩ := hs
  refine ⟨⟨y, hyM⟩, hys, ?_⟩
  have h : (⟨y, hyM⟩ : σ.M) ∈ Subtype.val ⁻¹' O := hVO hyV
  rw [hOU] at h
  exact h

/-- The parameters over which a family of structured points has a point with label in a closed
set form a closed subset of the extended simplex: the family is compact over each compact set
of parameters. -/
theorem isClosed_setOf_exists_base_mem (σ : StrSimplex F E r 0 d k l) {U : Set X}
    (hU : IsClosed U) : IsClosed {s : ExtSimplex l | ∃ x : σ.M, x.1.2.2 = s ∧ σ.base x ∈ U} := by
  obtain ⟨C, hC, hCU⟩ := isClosed_induced_iff.1 (hU.preimage σ.continuous_base)
  refine isClosed_of_closure_subset fun s hs => ?_
  obtain ⟨u, hu, hus⟩ := mem_closure_iff_seq_limit.1 hs
  have hcl : IsClosed ((fun x : Total r d l => x.2.2) ''
      ((σ.M ∩ (fun x : Total r d l => x.2.2) ⁻¹' insert s (Set.range u)) ∩ C)) :=
    (((σ.toPBordSimplex.isCompact_inter_preimage_simplex hus.isCompact_insert_range).inter_right
      hC).image (continuous_snd.comp continuous_snd)).isClosed
  have hmem : ∀ j, u j ∈ (fun x : Total r d l => x.2.2) ''
      ((σ.M ∩ (fun x : Total r d l => x.2.2) ⁻¹' insert s (Set.range u)) ∩ C) := fun j => by
    obtain ⟨x, hxu, hxU⟩ := hu j
    have h : x ∈ Subtype.val ⁻¹' C := by
      rw [hCU]
      exact hxU
    exact ⟨x.1, ⟨⟨x.2, Or.inr ⟨j, hxu.symm⟩⟩, h⟩, hxu⟩
  obtain ⟨y, ⟨⟨hyM, -⟩, hyC⟩, hys⟩ := hcl.mem_of_tendsto hus (Filter.Eventually.of_forall hmem)
  refine ⟨⟨y, hyM⟩, hys, ?_⟩
  have h : (⟨y, hyM⟩ : σ.M) ∈ Subtype.val ⁻¹' C := hyC
  rw [hCU] at h
  exact h

/-- Along a family of structured points, having a point with label in an open and closed set
does not depend on the parameter: points do not appear or disappear and labels move
continuously. -/
theorem exists_base_mem_iff (σ : StrSimplex F E r 0 d k l) {U : Set X} (hU : IsClopen U)
    (s s' : ExtSimplex l) :
    (∃ x : σ.M, x.1.2.2 = s ∧ σ.base x ∈ U) ↔ ∃ x : σ.M, x.1.2.2 = s' ∧ σ.base x ∈ U := by
  have key : ∀ s s' : ExtSimplex l, (∃ x : σ.M, x.1.2.2 = s ∧ σ.base x ∈ U) →
      ∃ x : σ.M, x.1.2.2 = s' ∧ σ.base x ∈ U := by
    intro s s' hs
    have hclopen : IsClopen (ExtSimplex.lineTo s s' ⁻¹'
        {t | ∃ x : σ.M, x.1.2.2 = t ∧ σ.base x ∈ U}) :=
      ⟨(σ.isClosed_setOf_exists_base_mem hU.1).preimage (ExtSimplex.continuous_lineTo _ _),
        (σ.isOpen_setOf_exists_base_mem hU.2).preimage (ExtSimplex.continuous_lineTo _ _)⟩
    rcases isClopen_iff.1 hclopen with h | h
    · have h0 : (0 : ℝ) ∈ ExtSimplex.lineTo s s' ⁻¹'
          {t | ∃ x : σ.M, x.1.2.2 = t ∧ σ.base x ∈ U} := by
        obtain ⟨x, hx, hxU⟩ := hs
        exact ⟨x, hx.trans (ExtSimplex.lineTo_zero _ _).symm, hxU⟩
      rw [h] at h0
      exact h0.elim
    · have h1 : (1 : ℝ) ∈ ExtSimplex.lineTo s s' ⁻¹'
          {t | ∃ x : σ.M, x.1.2.2 = t ∧ σ.base x ∈ U} := by
        rw [h]
        exact Set.mem_univ _
      obtain ⟨x, hx, hxU⟩ := h1
      exact ⟨x, hx.trans (ExtSimplex.lineTo_one _ _), hxU⟩
  exact ⟨key s s', key s' s⟩

/-- The labels read off the graph: the graph of a structured simplex has a triple over the
parameter `s` whose point of the bundle lies over `U` exactly when the simplex has a point over
`s` with label in `U`. -/
theorem exists_mem_graphInf_iff (σ : StrSimplex F E r n d k l) (U : Set X) (s : ExtSimplex l) :
    (∃ z ∈ σ.graphInf, z.1.1.2.2 = s ∧ z.2.proj ∈ U) ↔
      ∃ x : σ.M, x.1.2.2 = s ∧ σ.base x ∈ U := by
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, hs, hU⟩
    exact ⟨⟨q.1.1, q.2.1⟩, hs, hU⟩
  · rintro ⟨x, hs, hU⟩
    exact ⟨_, ⟨⟨(x.1, 0), x.2, Submodule.zero_mem _⟩, rfl⟩, hs, hU⟩

end StrSimplex

namespace PBordStrGamma

variable {m : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ}

/-- A tuple of structured bordisms of dimension zero has, in its entry `β`, a point with label
in an open and closed set exactly when its pullback along a map of simplices has one. -/
theorem exists_proj_mem_map_iff {U : Set X} (hU : IsClopen U) (β : Fin m)
    {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (p : (((PBordStrGamma F E 0 d).obj m).obj K).obj L) :
    (∃ z ∈ ((((PBordStrGamma F E 0 d).obj m).obj K).map f p).1.2 β, z.2.proj ∈ U) ↔
      ∃ z ∈ p.1.2 β, z.2.proj ∈ U := by
  constructor
  · rintro ⟨z, hz, hzU⟩
    exact ⟨GraphInf.map f.unop.toOrderHom z, hz, hzU⟩
  · rintro ⟨w, hw, hwU⟩
    obtain ⟨⟨r, hσ⟩, -⟩ := p.2
    obtain ⟨σ, -, hG⟩ := hσ β
    rw [← hG] at hw
    obtain ⟨x, hx, hxU⟩ := (σ.exists_base_mem_iff hU w.1.1.2.2
      (ExtSimplex.map f.unop.toOrderHom (ExtSimplex.vertex 0))).1
      ((σ.exists_mem_graphInf_iff U _).1 ⟨w, hw, rfl, hwU⟩)
    refine ⟨(((extendZero r x.1.1, x.1.2.1, ExtSimplex.vertex 0),
      (extendZero r (0 : (Fin r → ℝ) × (Fin d → ℝ)).1, (0 : (Fin r → ℝ) × (Fin d → ℝ)).2)),
      σ.total ⟨(x.1, 0), x.2, Submodule.zero_mem _⟩), ?_, hxU⟩
    change GraphInf.map f.unop.toOrderHom _ ∈ p.1.2 β
    rw [← hG]
    refine ⟨⟨(x.1, 0), x.2, Submodule.zero_mem _⟩, ?_⟩
    exact Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl hx)) rfl) rfl

/-- In every level of a value of the `Γ`-object of structured bordisms of dimension zero, the
two ends of an edge both have, in their entry `β`, a point with label in an open and closed set,
or both have none. -/
theorem exists_proj_mem_iff_of_edge {U : Set X} (hU : IsClopen U) (β : Fin m)
    {x y : (((PBordStrGamma F E 0 d).obj m).obj K) _⦋0⦌} (e : SSet.Edge x y) :
    (∃ z ∈ x.1.2 β, z.2.proj ∈ U) ↔ ∃ z ∈ y.1.2 β, z.2.proj ∈ U := by
  have key : ∀ i : Fin 2,
      (∃ z ∈ ((((PBordStrGamma F E 0 d).obj m).obj K).δ i e.edge).1.2 β, z.2.proj ∈ U) ↔
        ∃ z ∈ e.edge.1.2 β, z.2.proj ∈ U :=
    fun i => exists_proj_mem_map_iff hU β _ e.edge
  have hx := key 1
  have hy := key 0
  rw [e.src_eq] at hx
  rw [e.tgt_eq] at hy
  rw [hx, hy]

/-- In every level of a value of the `Γ`-object of structured bordisms of dimension zero, a
tuple whose entry `β` has a point with label in an open and closed set `U` and a tuple whose
entry `β` has no such point lie in different path components. -/
theorem mk_ne_mk_of_proj_mem {U : Set X} (hU : IsClopen U) (β : Fin m)
    {x y : (((PBordStrGamma F E 0 d).obj m).obj K) _⦋0⦌} (hx : ∃ z ∈ x.1.2 β, z.2.proj ∈ U)
    (hy : ∀ z ∈ y.1.2 β, z.2.proj ∉ U) : SSet.π₀.mk x ≠ SSet.π₀.mk y := by
  intro h
  have h' := congrArg (SSet.π₀.lift
    (fun v : (((PBordStrGamma F E 0 d).obj m).obj K) _⦋0⦌ => ∃ z ∈ v.1.2 β, z.2.proj ∈ U)
    fun _ _ e => propext (exists_proj_mem_iff_of_edge hU β e)) h
  simp only [SSet.π₀.lift_mk] at h'
  obtain ⟨z, hz, hzU⟩ := h'.mp hx
  exact hy z hz hzU

end PBordStrGamma

end HigherBord
