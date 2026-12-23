import Canon.Bordism.Higher.ColouredBoundary
import Canon.Lemmas.Bordism.Higher.NonemptyFibreWall

/-!
# Families of closed manifolds with a non-empty fibre

A family of embedded bordisms with no box direction is a family of closed manifolds over the
extended simplex: it is compact over each compact set of parameters.  The parameters over which
its part in a closed subset is not empty then form a closed subset of the extended simplex.
The family being submersive over the simplex, the parameters over which it is not empty also
form an open subset; the same holds for its part in the closed half-space of the first
coordinate when the family crosses the bounding hyperplane transversally, since a vertical
tangent vector that is not tangent to the hyperplane lets the points of the family on the
hyperplane be followed along the simplex.  The extended simplex being connected, a family of
closed manifolds, or of closed manifolds with coloured boundary, that is not empty has a point
over every parameter.

## Main results

* `HigherBord.PBordSimplex.isClosed_setOf_exists_mem_inter`: with no box direction, the
  parameters over which the part of a family in a closed set is not empty form a closed set.
* `HigherBord.PBordSimplex.setOf_exists_mem_mem_nhds`: near a point of a family, its points in
  an open set lie over a neighbourhood of the parameter.
* `HigherBord.StableStrTuple.exists_mem_of_nonempty`,
  `HigherBord.StableBdryTuple.exists_mem_of_nonempty`: a non-empty entry of a simplex of tuples
  of closed structured manifolds, or of such manifolds with coloured boundary, has a point over
  every parameter.
-/

open Filter Topology Bundle

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- A family of embedded bordisms with no box direction is compact over each compact set of
parameters. -/
theorem PBordSimplex.isCompact_inter_preimage_simplex_of_fin_zero {k : Fin 0 → ℕ}
    (σ : PBordSimplex r n 0 k l) {N : Set (ExtSimplex l)} (hN : IsCompact N) :
    IsCompact (σ.M ∩ (fun x : Total r 0 l => x.2.2) ⁻¹' N) := by
  have hK : IsCompact ((Set.univ : Set (Fin 0 → ℝ)) ×ˢ N) := isCompact_univ.prod hN
  have heq : σ.M ∩ (fun x : Total r 0 l => x.2.2) ⁻¹' N =
      σ.M ∩ Prod.snd ⁻¹' ((Set.univ : Set (Fin 0 → ℝ)) ×ˢ N) := by
    ext x
    simp
  rw [heq]
  exact σ.proper _ (fun _ _ i => i.elim0) hK

/-- With no box direction, the parameters over which the part of a family of embedded bordisms
in a closed set is not empty form a closed subset of the extended simplex: the family is compact
over each compact set of parameters. -/
theorem PBordSimplex.isClosed_setOf_exists_mem_inter {k : Fin 0 → ℕ}
    (σ : PBordSimplex r n 0 k l) {C : Set (Total r 0 l)} (hC : IsClosed C) :
    IsClosed {s : ExtSimplex l | ∃ x ∈ σ.M ∩ C, x.2.2 = s} := by
  refine isClosed_of_closure_subset fun s hs => ?_
  obtain ⟨u, hu, hus⟩ := mem_closure_iff_seq_limit.1 hs
  have hcl : IsClosed ((fun x : Total r 0 l => x.2.2) ''
      (σ.M ∩ (fun x : Total r 0 l => x.2.2) ⁻¹' insert s (Set.range u) ∩ C)) :=
    (((σ.isCompact_inter_preimage_simplex_of_fin_zero hus.isCompact_insert_range).inter_right
      hC).image (continuous_snd.comp continuous_snd)).isClosed
  have hmem : ∀ j, u j ∈ (fun x : Total r 0 l => x.2.2) ''
      (σ.M ∩ (fun x : Total r 0 l => x.2.2) ⁻¹' insert s (Set.range u) ∩ C) := fun j => by
    obtain ⟨x, ⟨hx, hxC⟩, hxu⟩ := hu j
    exact ⟨x, ⟨⟨hx, Or.inr ⟨j, hxu.symm⟩⟩, hxC⟩, hxu⟩
  obtain ⟨x, ⟨⟨hx, -⟩, hxC⟩, hxs⟩ :=
    hcl.mem_of_tendsto hus (Filter.Eventually.of_forall hmem)
  exact ⟨x, ⟨hx, hxC⟩, hxs⟩

/-- Near a point `x` of a family of embedded bordisms, the points of the family in an open set
`W` containing `x` lie over a neighbourhood of the parameter of `x`: the family is submersive
over the simplex. -/
theorem PBordSimplex.setOf_exists_mem_mem_nhds (σ : PBordSimplex r n d k l) {x : Total r d l}
    (hx : x ∈ σ.M) {W : Set (Ambient r d l)} (hW : IsOpen W) (hxW : x.toAmbient ∈ W) :
    {s : ExtSimplex l | ∃ y ∈ σ.M, y.toAmbient ∈ W ∧ y.2.2 = s} ∈ 𝓝 x.2.2 := by
  obtain ⟨-, c, F, -, ⟨hFs, hsurj, U, hU, hxU, hMU⟩, -, hT⟩ := σ.submersion x hx
  have hΦ : HasStrictFDerivAt (fun e : Ambient r d l => (F e, Ambient.simplexChart r d l e))
      ((fderiv ℝ F x.toAmbient).prod (Ambient.simplexChart r d l)) x.toAmbient :=
    (hFs.contDiffAt.hasStrictFDerivAt (by simp)).prodMk
      (Ambient.simplexChart r d l).hasStrictFDerivAt
  have hFx : F x.toAmbient = 0 :=
    ((Set.ext_iff.1 hMU x.toAmbient).1 ⟨⟨x, hx, rfl⟩, hxU⟩).1
  have hU' : (fun e : Ambient r d l => (F e, Ambient.simplexChart r d l e)) '' (U ∩ W) ∈
      𝓝 ((fun e : Ambient r d l => (F e, Ambient.simplexChart r d l e)) x.toAmbient) := by
    rw [← hΦ.map_nhds_eq_of_surj (range_prod_simplexChart hsurj hT)]
    exact Filter.image_mem_map ((hU.inter hW).mem_nhds ⟨hxU, hxW⟩)
  have hg : Continuous fun s : ExtSimplex l =>
      ((0 : Fin c → ℝ), fun i : Fin l => s.1 (Fin.castSucc i)) :=
    continuous_const.prodMk (continuous_pi fun i =>
      (continuous_apply _).comp continuous_subtype_val)
  have hgx : ((0 : Fin c → ℝ), fun i : Fin l => x.2.2.1 (Fin.castSucc i)) =
      (F x.toAmbient, Ambient.simplexChart r d l x.toAmbient) :=
    Prod.ext hFx.symm rfl
  filter_upwards [hg.continuousAt.preimage_mem_nhds (x := x.2.2) (by rw [hgx]; exact hU')]
    with s hs
  obtain ⟨e, ⟨heU, heW⟩, hes⟩ := hs
  obtain ⟨y, hy, rfl⟩ : e ∈ Total.toAmbient '' σ.M :=
    ((Set.ext_iff.1 hMU e).2 ⟨congrArg Prod.fst hes, heU⟩).1
  exact ⟨y, hy, heW, ExtSimplex.ext_castSucc fun i => congrFun (congrArg Prod.snd hes) i⟩

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {m : ℕ} {k : Fin 0 → ℕ}

/-- The point of the graph of a structured simplex over a point `x` of its manifold given by the
zero tangent vector. -/
theorem StrSimplex.exists_mem_graphInf_of_mem {d : ℕ} {k : Fin d → ℕ}
    (σ : StrSimplex F E r n d k l) {x : Total r d l} (hx : x ∈ σ.M) :
    ∃ z ∈ σ.graphInf, z.1.1 = x.toInf :=
  ⟨_, ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩, rfl⟩

/-- A family of closed structured manifolds that is not empty has a point over every
parameter. -/
theorem StrSimplex.exists_mem_graphInf_of_nonempty (σ : StrSimplex F E r n 0 k l)
    (h : σ.graphInf.Nonempty) (s : ExtSimplex l) : ∃ z ∈ σ.graphInf, z.1.1.2.2 = s := by
  have := ExtSimplex.preconnectedSpace l
  have hclopen : IsClopen {s' : ExtSimplex l | ∃ x ∈ σ.M, x.2.2 = s'} := by
    refine ⟨?_, σ.toPBordSimplex.isOpen_setOf_exists_mem⟩
    have h1 := σ.toPBordSimplex.isClosed_setOf_exists_mem_inter isClosed_univ
    simpa using h1
  obtain ⟨z₀, q, rfl⟩ := h
  have hne : ({s' : ExtSimplex l | ∃ x ∈ σ.M, x.2.2 = s'}).Nonempty :=
    ⟨_, q.1.1, q.2.1, rfl⟩
  obtain ⟨x, hx, rfl⟩ : s ∈ {s' : ExtSimplex l | ∃ x ∈ σ.M, x.2.2 = s'} := by
    rw [hclopen.eq_univ hne]
    exact Set.mem_univ s
  obtain ⟨z, hz, hzx⟩ := σ.exists_mem_graphInf_of_mem hx
  exact ⟨z, hz, congrArg (fun y : TotalInf 0 l => y.2.2) hzx⟩

/-- A family of closed structured manifolds that crosses the hyperplane of `ℝ^∞` transversally
and whose part over the closed half-space is not empty has a point of that part over every
parameter. -/
theorem StrSimplex.exists_mem_graphInf_halfSpace_of_nonempty (σ : StrSimplex F E r n 0 k l)
    (htr : ∀ z ∈ σ.graphInf, z.1.1.1 0 = 0 →
      ∃ z' ∈ σ.graphInf, z'.1.1 = z.1.1 ∧ z'.1.2.1 0 ≠ 0)
    (h : (σ.graphInf ∩ GraphInf.halfSpace F E 0 l).Nonempty) (s : ExtSimplex l) :
    ∃ z ∈ σ.graphInf ∩ GraphInf.halfSpace F E 0 l, z.1.1.2.2 = s := by
  have := ExtSimplex.preconnectedSpace l
  have hcont : Continuous fun x : Total r 0 l => extendZero r x.1 0 := by
    unfold extendZero
    by_cases hr : 0 < r
    · simp only [hr, dite_true]
      exact (continuous_apply _).comp continuous_fst
    · simp only [hr, dite_false]
      exact continuous_const
  have hC : IsClosed {x : Total r 0 l | 0 ≤ extendZero r x.1 0} :=
    isClosed_le continuous_const hcont
  have hopen : IsOpen {s' : ExtSimplex l |
      ∃ x ∈ σ.M ∩ {x : Total r 0 l | 0 ≤ extendZero r x.1 0}, x.2.2 = s'} := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
    have hx0' : 0 ≤ extendZero r x.1 0 := hx0
    rcases hx0'.lt_or_eq with hpos | hzero
    · have hr : 0 < r := by
        by_contra hr
        simp [extendZero, hr] at hpos
      have hval : ∀ y : Total r 0 l, extendZero r y.1 0 = y.1 ⟨0, hr⟩ := fun y => by
        simp [extendZero, hr]
      have hW : IsOpen {e : Ambient r 0 l | 0 < e.1 ⟨0, hr⟩} :=
        isOpen_lt continuous_const ((continuous_apply _).comp continuous_fst)
      have hxW : x.toAmbient ∈ {e : Ambient r 0 l | 0 < e.1 ⟨0, hr⟩} := by
        have := hpos
        rw [hval] at this
        exact this
      filter_upwards [σ.toPBordSimplex.setOf_exists_mem_mem_nhds hx hW hxW] with s' hs'
      obtain ⟨y, hy, hyW, hys⟩ := hs'
      refine ⟨y, ⟨hy, ?_⟩, hys⟩
      change 0 ≤ extendZero r y.1 0
      rw [hval]
      exact le_of_lt hyW
    · obtain ⟨z, hz, hzx⟩ := σ.exists_mem_graphInf_of_mem hx
      have hz0 : z.1.1.1 0 = 0 := by
        rw [hzx]
        exact hzero.symm
      obtain ⟨z', ⟨q, rfl⟩, hz'x, hz'v⟩ := htr z hz hz0
      have hqx : q.1.1 = x := Total.toInf_injective (hz'x.trans hzx)
      have hv : extendZero r q.1.2.1 0 ≠ 0 := hz'v
      have hr : 0 < r := by
        by_contra hr
        exact hv (by simp [extendZero, hr])
      have hval : ∀ v : Fin r → ℝ, extendZero r v 0 = v ⟨0, hr⟩ := fun v => by
        simp [extendZero, hr]
      have hvert : q.1.2 ∈ verticalSpace σ.M x := hqx ▸ q.2.2
      filter_upwards [σ.toPBordSimplex.setOf_exists_mem_coord_mem_nhds hx ⟨0, hr⟩ hvert
        ((hval q.1.2.1).symm ▸ hv)] with s' hs'
      obtain ⟨y, hy, hy0, hys⟩ := hs'
      refine ⟨y, ⟨hy, ?_⟩, hys⟩
      change 0 ≤ extendZero r y.1 0
      rw [hval, hy0, ← hval x.1, ← hzero]
  have hclopen : IsClopen {s' : ExtSimplex l |
      ∃ x ∈ σ.M ∩ {x : Total r 0 l | 0 ≤ extendZero r x.1 0}, x.2.2 = s'} :=
    ⟨σ.toPBordSimplex.isClosed_setOf_exists_mem_inter hC, hopen⟩
  obtain ⟨z₀, ⟨q, rfl⟩, hz₀⟩ := h
  have hne : ({s' : ExtSimplex l |
      ∃ x ∈ σ.M ∩ {x : Total r 0 l | 0 ≤ extendZero r x.1 0}, x.2.2 = s'}).Nonempty :=
    ⟨_, q.1.1, ⟨q.2.1, hz₀⟩, rfl⟩
  obtain ⟨x, ⟨hx, hx0⟩, rfl⟩ : s ∈ {s' : ExtSimplex l |
      ∃ x ∈ σ.M ∩ {x : Total r 0 l | 0 ≤ extendZero r x.1 0}, x.2.2 = s'} := by
    rw [hclopen.eq_univ hne]
    exact Set.mem_univ s
  obtain ⟨z, hz, hzx⟩ := σ.exists_mem_graphInf_of_mem hx
  refine ⟨z, ⟨hz, ?_⟩, congrArg (fun y : TotalInf 0 l => y.2.2) hzx⟩
  change 0 ≤ z.1.1.1 0
  rw [hzx]
  exact hx0

/-- A non-empty entry of a simplex of tuples of closed structured manifolds has a point over
every parameter. -/
theorem StableStrTuple.exists_mem_of_nonempty (p : StableStrTuple F E n 0 m k l) (β : Fin m)
    (h : (p.1.2 β).Nonempty) (s : ExtSimplex l) : ∃ z ∈ p.1.2 β, z.1.1.2.2 = s := by
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, -, hG⟩ := hr β
  rw [← hG] at h ⊢
  exact σ.exists_mem_graphInf_of_nonempty h s

/-- A non-empty entry of a simplex of tuples of closed structured manifolds with coloured
boundary has a point over every parameter. -/
theorem StableBdryTuple.exists_mem_of_nonempty (p : StableBdryTuple F E n 0 m k l) (β : Fin m)
    (h : (p.1.2 β).Nonempty) (s : ExtSimplex l) : ∃ z ∈ p.1.2 β, z.1.1.2.2 = s := by
  obtain ⟨q, -, htr, hG⟩ := p.2
  obtain ⟨r, hr⟩ := q.2.1
  obtain ⟨σ, -, hσ⟩ := hr β
  rw [hG β, ← hσ] at h ⊢
  exact σ.exists_mem_graphInf_halfSpace_of_nonempty (hσ ▸ (htr β).1) h s

end HigherBord
