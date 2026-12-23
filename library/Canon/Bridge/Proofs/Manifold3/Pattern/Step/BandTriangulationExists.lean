/-
A cut surface has a triangulation with a band.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.BandTriangulation
import Canon.Lemmas.Combinatorics.FinePattern.Drawing.Traces
import Canon.Lemmas.Combinatorics.FinePattern.StraightOrientation
import Canon.Lemmas.Combinatorics.FinePattern.SurfaceSubdivision

/-!
# A triangulation with a band exists

One fine subdivision of a triangulation of the surface of a cut makes the rim induced and keeps
the traces off the edges between two rim vertices.  In each fan the member chosen is the first
one at the end of a trace edge, so the band is fit for the traces.

## Main results

* `FinePattern.exists_fineHomeomorph`: the cliques of the subdivision realise the complex.
* `Manifold3.Pattern.Cut.exists_oriented_bandTriangulation`: over an oriented triangulation of
  the cut, oriented in step with it.
-/

noncomputable section

open Set Topology TopManifold
open AbstractSimplicialComplex (closedFace)

namespace FinePattern

variable {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)

/-- A complex of dimension two is the body of its edges and triangles. -/
theorem stdRealization_eq_body (hK : ∀ s ∈ K.faces, s.card ≤ 3) :
    K.stdRealization = body (smallFaces K) := by
  ext x
  simp only [AbstractSimplicialComplex.stdRealization, body, mem_iUnion, exists_prop,
    closedFace_eq_weights]
  refine ⟨fun ⟨s, hs, hx⟩ => ⟨s, ?_, hx⟩, fun ⟨s, hs, hx⟩ => ⟨s, ?_, hx⟩⟩
  · have := Finset.card_pos.2 (K.isRelLowerSet_faces hs).1
    have := hK s hs
    by_cases h : s.card = 1
    · exact .inr h
    · exact .inl ⟨hs, by omega⟩
  · rcases hs with hs | hs
    · exact hs.1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hs
      exact K.singleton_mem v

variable [DecidableEq V] [Fintype (FineVertex (smallFaces K))]

/-- **The cliques of the fine subdivision realise the complex**: a vertex is itself, and the
edges between trace vertices cover the trace. -/
theorem exists_fineHomeomorph (hK : ∀ s ∈ K.faces, s.card ≤ 3) :
    ∃ θ : (cliqueComplex (fineGraph (smallFaces K))).stdRealization ≃ₜ K.stdRealization,
      (∀ (y : (cliqueComplex (fineGraph (smallFaces K))).stdRealization) (v : V),
        (θ y : V → ℝ) v =
          ∑ o, (y : FineVertex (smallFaces K) → ℝ) o * nodeWeight o.1 v) ∧
      (∀ a : V, θ ((cliqueComplex (fineGraph (smallFaces K))).vertex ⟨.old a, trivial⟩) =
        K.vertex a) ∧
      ∀ Γ ⊆ smallFaces K, (∀ e ∈ Γ, e.card = 2) →
        θ '' {y | ∃ e ∈ edgesWithin (fineGraph (smallFaces K)) (traceVertices Γ),
            (y : FineVertex (smallFaces K) → ℝ) ∈ closedFace e} =
          {x : K.stdRealization | ∃ e ∈ Γ, (x : V → ℝ) ∈ closedFace e} := by
  classical
  set G := fineGraph (smallFaces K)
  have hL := stdRealization_cliqueComplex G
  have hB := stdRealization_eq_body K hK
  have hcard : ∀ t ∈ smallFaces K, t.card ≤ 3 := fun t ht => hK t ht.1
  have hclosed := isClosedComplex_smallFaces K
  have himage := image_fineWeights_body (K := smallFaces K) hclosed hcard
  have hc : Continuous fun x : FineVertex (smallFaces K) → ℝ => fineWeights x := by
    unfold fineWeights
    simp_rw [finsum_eq_sum_of_fintype]
    fun_prop
  let f : (cliqueComplex G).stdRealization → K.stdRealization := fun y =>
    ⟨fineWeights y.1, hB.ge (mapsTo_fineWeights_body (hL.le y.2))⟩
  have hf : Function.Bijective f := by
    refine ⟨fun y z h => Subtype.ext (injOn_fineWeights (hL.le y.2) (hL.le z.2)
      (congrArg Subtype.val h)), fun x => ?_⟩
    obtain ⟨y, hy, hyx⟩ := himage.ge (hB.le x.2)
    exact ⟨⟨y, hL.ge hy⟩, Subtype.ext hyx⟩
  have : CompactSpace (cliqueComplex G).stdRealization := isCompact_iff_compactSpace.1
    (AbstractSimplicialComplex.isCompact_realization _)
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((hc.comp continuous_subtype_val).subtype_mk _),
    fun y v => finsum_eq_sum_of_fintype _, fun a => Subtype.ext ?_, fun Γ hΓ hΓ2 => ?_⟩
  · show fineWeights ((cliqueComplex G).vertex ⟨.old a, trivial⟩).1 = (K.vertex a).1
    rw [AbstractSimplicialComplex.coe_vertex, AbstractSimplicialComplex.coe_vertex,
      fineWeights_eq_sum (τ := {⟨.old a, trivial⟩})
        ⟨fun m => by by_cases h : m = ⟨.old a, trivial⟩ <;> simp [h],
          fun m hm => Pi.single_eq_of_ne (by simpa using hm) _, by simp⟩]
    ext v
    by_cases h : v = a
    · subst h; simp [nodeWeight]
    · simp [nodeWeight, h]
  · let D : Drawing (smallFaces K) (V → ℝ) := ⟨id, fun _ _ => continuousOn_id, injOn_id _⟩
    have h := D.biUnion_cell_edgesWithin hclosed hcard hΓ hΓ2
    simp only [Drawing.cell, Drawing.subdivide, D, image_id, Function.id_comp] at h
    ext x
    constructor
    · rintro ⟨y, ⟨e, he, hye⟩, rfl⟩
      rw [closedFace_eq_weights] at hye
      obtain ⟨e', he', hx⟩ := mem_iUnion₂.1
        (h.subset (mem_biUnion he (mem_image_of_mem fineWeights hye)))
      exact ⟨e', he', (closedFace_eq_weights e').ge hx⟩
    · rintro ⟨e', he', hx⟩
      rw [closedFace_eq_weights] at hx
      obtain ⟨e, he, y, hy, hyx⟩ := mem_iUnion₂.1 (h.superset (mem_biUnion he' hx))
      have hyL : y ∈ (cliqueComplex G).stdRealization := hL.ge (weights_subset_body (.inl (by
        obtain ⟨a, -, c, -, hac, rfl⟩ := he
        exact pair_mem_cliques hac)) hy)
      exact ⟨⟨y, hyL⟩, ⟨e, he, (closedFace_eq_weights e).ge hy⟩, Subtype.ext hyx⟩

omit [Fintype V] [Fintype (FineVertex (smallFaces K))] in
/-- The trace vertices of the boundary edges are the subdivided boundary, and the edges between
them are its edges. -/
theorem edgesWithin_fineBoundary {X : Type*} {b : X → V} {σ : Equiv.Perm X}
    (h : IsBoundary (smallFaces K) b σ) :
    edgesWithin (fineGraph (smallFaces K)) (traceVertices (range fun x => {b x, b (σ x)})) =
      range fun p => {fineBoundary h p, fineBoundary h (doublePerm σ p)} := by
  have hS : (traceVertices (range fun x => {b x, b (σ x)}) : Set (FineVertex (smallFaces K))) =
      range (fineBoundary h) := by
    ext ⟨n, hn⟩
    constructor
    · rintro (⟨a, rfl, _, ⟨x, rfl⟩, ha⟩ | ⟨_, ⟨x, rfl⟩, rfl⟩)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        exacts [⟨(x, false), rfl⟩, ⟨(σ x, false), rfl⟩]
      · exact ⟨(x, true), rfl⟩
    · rintro ⟨⟨x, _ | _⟩, e⟩ <;> rw [← e]
      · exact .inl ⟨b x, rfl, _, ⟨x, rfl⟩, Finset.mem_insert_self _ _⟩
      · exact .inr ⟨_, ⟨x, rfl⟩, rfl⟩
  rw [hS]
  ext e
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, hpq, rfl⟩
    rcases ((isInducedBoundary_fine h).adj_iff p q).1 hpq with rfl | rfl
    exacts [⟨p, rfl⟩, ⟨q, Finset.pair_comm _ _⟩]
  · rintro ⟨p, rfl⟩
    exact ⟨_, mem_range_self p, _, mem_range_self _,
      ((isInducedBoundary_fine h).adj_iff _ _).2 (.inl rfl), rfl⟩

omit [Fintype V] [Fintype (FineVertex (smallFaces K))] in
/-- A trace edge of the subdivision has one end at most on the boundary, if no edge of the trace
is on it. -/
theorem eq_of_mem_edgesWithin_trace {X : Type*} {b : X → V} {σ : Equiv.Perm X}
    (h : IsBoundary (smallFaces K) b σ) {Γ : Set (Finset V)}
    (hΓ : ∀ x, {b x, b (σ x)} ∉ Γ) {e : Finset (FineVertex (smallFaces K))}
    (he : e ∈ edgesWithin (fineGraph (smallFaces K)) (traceVertices Γ)) {p q : X × Bool}
    (hp : fineBoundary h p ∈ e) (hq : fineBoundary h q ∈ e) : p = q := by
  obtain ⟨a, ha, c, hc, hac, rfl⟩ := he
  have hmid : ∀ r : X × Bool, fineBoundary h r ∈ traceVertices Γ → r.2 = false := by
    rintro ⟨x, _ | _⟩ hr
    · rfl
    · rcases hr with ⟨_, e, -⟩ | ⟨f, hf, e⟩
      · simp [fineBoundary] at e
      · simp only [fineBoundary, Node.mid.injEq] at e
        exact absurd (e ▸ hf) (hΓ x)
  have hmem : ∀ r : X × Bool, fineBoundary h r ∈ ({a, c} : Finset _) →
      fineBoundary h r ∈ traceVertices Γ := fun r hr => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with e | e <;> rw [e] <;> assumption
  by_contra hne
  have hadj : (fineGraph (smallFaces K)).Adj (fineBoundary h p) (fineBoundary h q) := by
    have hne' : fineBoundary h p ≠ fineBoundary h q := fun e => hne (fineBoundary_injective h e)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with e₁ | e₁ <;> rcases hq with e₂ | e₂ <;> rw [e₁, e₂] at hne' ⊢
    exacts [absurd rfl hne', hac, hac.symm, absurd rfl hne']
  obtain ⟨x, s⟩ := p
  obtain ⟨y, t⟩ := q
  obtain rfl : s = false := hmid _ (hmem _ hp)
  obtain rfl : t = false := hmid _ (hmem _ hq)
  simp [fineBoundary, fineGraph_adj, Node.Adjacent] at hadj

end FinePattern

namespace Manifold3.Pattern

open FinePattern

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {m : Marking X}
  {m' : Marking X'}

/-- **An oriented triangulation of a cut has a subdivision with a band** and with finitely many
given points of the rim among its vertices, oriented in step with it and forward along the band. -/
theorem Cut.exists_oriented_bandTriangulation (c : Cut m m') (hX : IsTopologicalManifold 3 X)
    [T2Space X] {P : Set X} (hP : (P ∩ (c.C.surface ∩ boundary 3 X)).Finite) {ι : Type}
    [Fintype ι] [DecidableEq ι] {L : AbstractSimplicialComplex ι}
    (e₀ : L.stdRealization ≃ₜ c.C.surface) {R₀ T₀ : Set (Finset ι)}
    (hRT : ∀ s ∈ R₀ ∪ T₀, s ∈ L.faces ∧ s.card = 2) (hd : Disjoint R₀ T₀)
    (hR : Subtype.val '' (e₀ '' complexPart R₀) = c.C.surface ∩ boundary 3 X)
    (hT : m'.traces = closure (c.q ⁻¹' (m.traces \ c.C.surface)) ∪
      c.q ⁻¹' (Subtype.val '' (e₀ '' complexPart T₀)))
    (hV : c.q '' (m'.vertices ∩ (c.A ∪ c.B)) ⊆ range fun i => (e₀ (L.vertex i) : X))
    {O : ι → ι → ι → Prop} (hO : FinePattern.IsOrientation L.faces O)
    (hco : ∀ a b d d', O a b d → O a b d' → d = d') :
    ∃ (M : c.BandTriangulation P) (Q : M.Base → M.Base → M.Base → Prop),
      FinePattern.IsOrientation (smallFaces (cliqueComplex M.graph)) Q ∧
      (∀ a b d d', Q a b d → Q a b d' → d = d') ∧
      (∀ x, ∃ w, Q (M.cornerVertex x) (M.cornerVertex (M.succ x)) w) ∧
      IsRefinedOrientation (fun y => e₀.symm (M.e y))
        (range fun x => {M.cornerVertex x, M.cornerVertex (M.succ x)}) M.T R₀ T₀ Q O := by
  classical
  obtain ⟨τ, P₁, hP₁, hco₁, hτref, htr, hvert⟩ :=
    c.exists_oriented_triangulation hX hP e₀ hRT hd hR hT hV hO hco
  obtain ⟨Pos, _, b, next, hb, hrim, -, -, hone⟩ := τ.exists_oriented_boundary hX hP₁ hco₁
  have hdim : ∀ s ∈ τ.K.faces, s.card ≤ 3 := fun s hs =>
    card_le_three_of_surface τ.K (τ.isTopologicalManifold hX) hs
  have hfin : Finite (FineVertex (smallFaces τ.K)) := finite_univ_iff.1
    ((Drawing.finite_setOf_nodes (K := smallFaces τ.K) Finset.univ).subset
      fun _ _ v _ => Finset.mem_univ v)
  let _ : Fintype (FineVertex (smallFaces τ.K)) := Fintype.ofFinite _
  set G := fineGraph (smallFaces τ.K)
  obtain ⟨θ, hθs, hθv, hθ⟩ := exists_fineHomeomorph τ.K hdim
  have hI : IsInducedBoundary G (fineBoundary hb) (doublePerm next) := isInducedBoundary_fine hb
  have hS : IsSurfaceComplex (cliques G) (fineBoundary hb) (doublePerm next) :=
    isSurfaceComplex_fine hb (τ.isSurfaceComplex hb hrim hX)
  let F : ∀ p, Fan G (fineBoundary hb) (doublePerm next) p := fun p => (nonempty_fan hI hS p).some
  have hmem : ∀ y, ({b y, b (next y)} : Finset τ.Vertex) ∈ τ.R := by
    intro y
    obtain ⟨s, hs, hsx⟩ := hrim.subset (show middle τ.K (hb.edge_mem y).1 ∈ _ from
      ⟨y, τ.K.realization_subset_stdSimplex (middle τ.K (hb.edge_mem y).1).2,
        fun i hi => if_neg hi⟩)
    have hne : b y ≠ b (next y) := fun e => hb.apply_ne y (hb.injective e).symm
    have hsub : ({b y, b (next y)} : Finset τ.Vertex) ⊆ s := fun i hi =>
      AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hsx
        (by simpa [middle, Finset.card_pair hne, or_iff_not_imp_left] using hi)
    rwa [Finset.eq_of_subset_of_card_le hsub
      (by rw [(τ.mem_faces s (.inl hs)).2, Finset.card_pair hne])]
  have hfree : ∀ y, ({b y, b (next y)} : Finset τ.Vertex) ∉ τ.T := fun y =>
    τ.disjoint.notMem_of_mem_left (hmem y)
  set T := edgesWithin G (traceVertices τ.T)
  -- the first step of a fan at the end of a trace edge, or one
  let good : ∀ p, ℕ → Prop := fun p i =>
    i ≤ (F p).len ∧ {fineBoundary hb p, (F p).vertex i} ∈ T
  let start : Pos × Bool → ℕ := fun p => if h : ∃ i, good p i then Nat.find h else 1
  have hstart : ∀ p, 0 < start p ∧ start p < (F p).len := by
    intro p
    have h2 := (F p).two_le_len hI
    simp only [start]
    split_ifs with h
    · obtain ⟨hle, hmem⟩ := Nat.find_spec h
      refine ⟨Nat.pos_of_ne_zero fun e => ?_, lt_of_le_of_ne hle fun e => ?_⟩
      · rw [e, (F p).first] at hmem
        have := eq_of_mem_edgesWithin_trace τ.K hb hfree hmem (p := p)
          (q := (doublePerm next).symm p) (Finset.mem_insert_self _ _) (by simp)
        exact hI.apply_ne p ((doublePerm next).eq_symm_apply.1 this)
      · rw [e, (F p).last] at hmem
        exact hI.apply_ne p (eq_of_mem_edgesWithin_trace τ.K hb hfree hmem (p := p)
          (q := doublePerm next p) (Finset.mem_insert_self _ _) (by simp)).symm
    · omega
  have hpart : ∀ {Γ : Set (Finset τ.Vertex)}, (∀ s ∈ Γ, s ∈ τ.K.faces ∧ s.card = 2) →
      θ '' {y | ∃ e ∈ edgesWithin G (traceVertices Γ),
        (y : FineVertex (smallFaces τ.K) → ℝ) ∈ closedFace e} = complexPart Γ :=
    fun {Γ} hΓ => hθ Γ (fun s hs => ⟨(hΓ s hs).1, .inl (hΓ s hs).2⟩) fun s hs => (hΓ s hs).2
  have hrim' : θ '' {y | ∃ p, (y : FineVertex (smallFaces τ.K) → ℝ) ∈
      closedFace {fineBoundary hb p, fineBoundary hb (doublePerm next p)}} = complexPart τ.R := by
    have h := hθ (range fun y => {b y, b (next y)})
      (by rintro _ ⟨y, rfl⟩; exact hb.edge_mem y)
      (by rintro _ ⟨y, rfl⟩; exact Finset.card_pair fun e => hb.apply_ne y (hb.injective e).symm)
    rw [edgesWithin_fineBoundary τ.K hb] at h
    simp only [exists_range_iff] at h
    exact h.trans hrim
  have hplace : ∀ o, ∀ v, (θ ((cliqueComplex G).vertex o) : τ.Vertex → ℝ) v = nodeWeight o.1 v :=
    fun o v => by simp [hθs, AbstractSimplicialComplex.coe_vertex, Pi.single_apply]
  have hnode : ∀ o (s : Finset τ.Vertex), (∀ v ∉ s, nodeWeight o.1 v = 0) →
      (θ ((cliqueComplex G).vertex o) : τ.Vertex → ℝ) ∈ closedFace s := fun o s h =>
    ⟨τ.K.realization_subset_stdSimplex (θ _).2, fun v hv => (hplace o v).trans (h v hv)⟩
  have hmid : ∀ (o : FineVertex (smallFaces τ.K)) (s : Finset τ.Vertex),
      (o.1 = .mid s ∨ ∃ a ∈ s, o.1 = .old a) →
        (θ ((cliqueComplex G).vertex o) : τ.Vertex → ℝ) ∈ closedFace s := by
    refine fun o s h => hnode o s fun v hv => ?_
    rcases h with h | ⟨a, ha, h⟩ <;> rw [h] <;> simp only [nodeWeight]
    exacts [if_neg hv, if_neg fun (e : v = a) => hv (e ▸ ha)]
  have hfb : ∀ x i, (fineBoundary hb (x, i)).1 = .mid {b x, b (next x)} ∨
      ∃ a ∈ ({b x, b (next x)} : Finset τ.Vertex), (fineBoundary hb (x, i)).1 = .old a := by
    rintro x (_ | _)
    exacts [.inr ⟨b x, by simp, rfl⟩, .inl rfl]
  have hstep : ∀ q, (θ ((cliqueComplex G).vertex (fineBoundary hb (doublePerm next q))) :
      τ.Vertex → ℝ) ∈ closedFace {b q.1, b (next q.1)} := by
    rintro ⟨x, _ | _⟩
    exacts [hmid _ _ (hfb x true), hmid _ _ (.inr ⟨b (next x), by simp, rfl⟩)]
  set Q := straightPositive θ P₁
  have hstr : ∀ (y : (cliqueComplex G).stdRealization) (v : τ.Vertex), (θ y : τ.Vertex → ℝ) v =
      ∑ o, (y : FineVertex (smallFaces τ.K) → ℝ) o *
        (θ ((cliqueComplex G).vertex o) : τ.Vertex → ℝ) v := fun y v => by
    simp only [hplace]
    exact hθs y v
  have hRef : IsRefinedOrientation θ
      (range fun q => {fineBoundary hb q, fineBoundary hb (doublePerm next q)}) T τ.R τ.T Q P₁ := by
    refine isRefinedOrientation_straightPositive θ.injective hstr hP₁ hdim ?_
      (fun U hU => (τ.mem_faces U hU).2) ?_ ?_
    · refine disjoint_left.2 fun _ ⟨q, hq⟩ hs => ?_
      have := eq_of_mem_edgesWithin_trace τ.K hb hfree (hq ▸ hs) (p := q) (q := doublePerm next q)
        (Finset.mem_insert_self _ _) (by simp)
      exact hI.apply_ne q this.symm
    · rintro _ ⟨q, rfl⟩
      refine ⟨_, hmem q.1, fun o ho => ?_⟩
      rcases Finset.mem_insert.1 ho with e | e
      · exact e ▸ hmid _ _ (hfb q.1 q.2)
      · exact Finset.mem_singleton.1 e ▸ hstep q
    · rintro _ ⟨a, ha, d, hd', had, rfl⟩
      obtain ⟨u, hu, i, hi, h⟩ := adj_traceVertices ha hd' had
      refine ⟨u, hu, fun o ho => hmid o u ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ho
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases ho with rfl | rfl
      exacts [.inr ⟨i, hi, h₁⟩, .inl h₂, .inl h₂, .inr ⟨i, hi, h₁⟩]
  have hfwd : ∀ q, ∃ w, Q (fineBoundary hb q) (fineBoundary hb (doublePerm next q)) w := by
    rintro ⟨x, i⟩
    have hne : b x ≠ b (next x) := fun e => hb.apply_ne x (hb.injective e).symm
    obtain ⟨w, hw⟩ := encard_eq_one.1 (hS.boundary (x, i))
    obtain ⟨hw₁, hw₂, hw₃⟩ := hw.symm.subset (mem_singleton w)
    have huv : fineBoundary hb (x, i) ≠ fineBoundary hb (doublePerm next (x, i)) := fun e =>
      hI.apply_ne (x, i) (hI.injective e).symm
    refine exists_straightPositive_forward θ.injective hstr hP₁ hdim hne (hone x) huv hw₁.symm
      hw₂.symm (mem_smallFaces_cliqueComplex.2 ⟨hw₃, by
        rw [Finset.card_eq_three.2 ⟨_, _, _, huv, hw₁.symm, hw₂.symm, rfl⟩]; omega⟩)
      (hmid _ _ (hfb x i)) (hstep (x, i)) ?_
    rw [hplace, hplace]
    cases i <;> norm_num [fineBoundary, nodeWeight, hne.symm]
  refine ⟨{
    Base := FineVertex (smallFaces τ.K), fintype := inferInstance, decEq := inferInstance
    graph := G, Corner := Pos × Bool, cornerFintype := inferInstance
    cornerVertex := fineBoundary hb, succ := doublePerm next
    collar := ⟨hI, hS, F, start, hstart⟩
    e := θ.trans τ.e
    rim_eq := ?_
    T := T
    mem_T := fun s ⟨a, _, d, _, had, hs⟩ => ⟨a, d, had, hs⟩
    corner_T := fun s hs p q hp hq => eq_of_mem_edgesWithin_trace τ.K hb hfree hs hp hq
    start_le := fun p i hi hmem => ?_
    traces_eq := ?_
    vertices_mem := fun x hx => ?_
    marks_mem := fun x hx => ?_ }, Q,
    isOrientation_straightPositive θ.injective hstr hP₁ hdim,
    fun _ _ _ _ => eq_of_straightPositive θ.injective hstr hP₁ hdim hco₁, hfwd,
    hRef.comp hτref⟩
  · show Subtype.val '' ((τ.e ∘ θ) '' _) = _
    rw [image_comp, hrim']
    exact τ.rim_eq
  · show start p ≤ i
    simp only [start]
    rw [dif_pos ⟨i, hi, hmem⟩]
    exact Nat.find_min' _ ⟨hi, hmem⟩
  · show _ = _ ∪ c.q ⁻¹' (Subtype.val '' ((τ.e ∘ θ) '' complexPart T))
    rw [image_comp]
    unfold complexPart
    rw [hpart fun s hs => τ.mem_faces s (.inr hs)]
    exact htr
  · obtain ⟨i, rfl⟩ := hvert hx
    exact ⟨⟨.old i, trivial⟩, congrArg (fun z => (τ.e z : X)) (hθv i)⟩
  · obtain ⟨i, rfl⟩ := τ.marks_mem hx
    exact ⟨⟨.old i, trivial⟩, congrArg (fun z => (τ.e z : X)) (hθv i)⟩

end Manifold3.Pattern

end
