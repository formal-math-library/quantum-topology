import Canon.Bridge.Proofs.Stellar.LocalDegree
import Canon.Lemmas.AlgebraicTopology.LocalDetectionExcision
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Triangulation.FundamentalOrientation
import Canon.Lemmas.Triangulation.TopSimplices

/-!
# Transport of fundamental orientations between two triangulations

A cycle of a complex carried in two triangulations of one manifold, with a piecewise affine map
between them that is homotopic to the identity of the manifold, is pushed to the chain of a
fundamental orientation in the one triangulation if it is in the other.

## Main results

* `TriangulationB.apply_vertex_eq_sign_of_homologousRel`: signs are determined near inner
  points, also on a manifold with boundary.
* `TriangulationB.Orientation.IsFundamental.eq_topChain`: a cycle homologous to a fundamental
  chain of a second triangulation is the chain of the fundamental orientation.
* `TriangulationB.Orientation.IsFundamental.push_eq_topChain`: transport along a carried complex.
-/

open Function Set Topology Module AlgebraicTopology AbstractSimplicialComplex Canon.Stellar
open scoped Manifold

namespace TriangulationB

section Space

variable {X : Type} [TopologicalSpace X] {T : TriangulationB X} {n : ℕ}
  [Nonempty T.complex.stdRealization]

omit [Nonempty T.complex.stdRealization] in
/-- The point of a simplex with given barycentric coordinates in the standard realization. -/
theorem sum_smul_single_vertex (s : T.Simplex n) (x : stdSimplex ℝ (Fin (n + 1))) :
    ∑ i, x i • (Pi.single (s.vertex i) 1 : Fin T.numVertices → ℝ) =
      stdSimplex.map s.vertex x := by
  funext v
  rw [Finset.sum_apply, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp only [eq_comm]

/-- The affine simplex at the vertices of a simplex of a triangulation is that simplex. -/
theorem singularChainPush_affineSimplexIn_vertex (s : T.Simplex n) (a : ℤ) :
    singularChainPush n (T.toHomeomorph : C(T.complex.stdRealization, X))
        (Finsupp.single (affineSimplexIn T.complex (fun v => Pi.single v 1) s.vertex) a) =
      Finsupp.single s.toSSet a := by
  have hs := inFace_single (s := s.vertex) s.2.1 (Finset.orderEmbOfFin_mem _ _)
  rw [affineSimplexIn, dif_pos hs, singularChainPush_single_ofMap]
  refine congrArg (Finsupp.single · a) (SingularSimplex.ext_toMap fun x => ?_)
  rw [SingularSimplex.toMap_ofMap, Simplex.toMap_toSSet]
  exact congrArg T.toHomeomorph (Subtype.ext (sum_smul_single_vertex s x))

/-- The local degree of an alternating chain, in the space. -/
theorem homologousRel_push_affineChain_of_swap
    {z : (Fin (n + 1) → Fin T.numVertices) →₀ ℤ}
    (hz : ∀ i j, i ≠ j → z.mapDomain (· ∘ Equiv.swap i j) = -z)
    (hzT : ∀ s ∈ z.support, Finset.univ.image s ∈ T.complex.faces) (s : T.Simplex n)
    {b : stdSimplex ℝ (Fin (n + 1))} (hb : ∀ i, b i ≠ 0) :
    HomologousRel {s.toSingular b}ᶜ
      (singularChainPush n (T.toHomeomorph : C(T.complex.stdRealization, X))
        (affineChain T.complex (fun v => Pi.single v 1) z))
      (Finsupp.single s.toSSet ((n + 1).factorial * z s.vertex)) := by
  have h := (homologousRel_affineChain_single_of_swap hz hzT (s := s.vertex) s.2.1
    (Finset.orderEmbOfFin_mem _ _) s.vertex.injective (y := ⟨stdSimplex.map s.vertex b,
      T.complex.map_mem_realization s.vertex s.2.1 (Finset.orderEmbOfFin_mem _ _) b⟩)
    fun i h0 => hb i ((s.map_vertex_apply b i).symm.trans h0)).singularChainPush_compl
      (f := (T.toHomeomorph : C(T.complex.stdRealization, X))) T.toHomeomorph.injective
  rwa [Set.image_singleton, singularChainPush_affineSimplexIn_vertex] at h

end Space

section Signs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
  {o : Manifold.Orientation I W} {T T' : TriangulationB W} {d : ℕ}
  [Nonempty T.complex.stdRealization] [Nonempty T'.complex.stdRealization]

/-- **The value at a top simplex.**  A chain that is homologous near inner points to one with the
fundamental signs as values has the fundamental signs as values. -/
theorem apply_vertex_eq_sign_of_homologousRel (hd : finrank ℝ E = d + 1) {ε : T.Simplex (d + 1) → ℤˣ}
    {ε' : T'.Simplex (d + 1) → ℤˣ} 
    (hloc : ∀ (t : T.Simplex (d + 1)) (b : stdSimplex ℝ (Fin (d + 2))), (∀ i, b i ≠ 0) →
      I.IsInteriorPoint (t.toSingular b) →
        Manifold.IsLocalCycleAt o (Finsupp.single t.toSSet ((ε t : ℤˣ) : ℤ)) (t.toSingular b))
    (hloc' : ∀ (t : T'.Simplex (d + 1)) (b : stdSimplex ℝ (Fin (d + 2))), (∀ i, b i ≠ 0) →
      I.IsInteriorPoint (t.toSingular b) →
        Manifold.IsLocalCycleAt o (Finsupp.single t.toSSet ((ε' t : ℤˣ) : ℤ)) (t.toSingular b))
    {z : (Fin (d + 2) → Fin T.numVertices) →₀ ℤ}
    {z' : (Fin (d + 2) → Fin T'.numVertices) →₀ ℤ}
    (hz : ∀ i j, i ≠ j → z.mapDomain (· ∘ Equiv.swap i j) = -z)
    (hz' : ∀ i j, i ≠ j → z'.mapDomain (· ∘ Equiv.swap i j) = -z')
    (hzT : ∀ s ∈ z.support, Finset.univ.image s ∈ T.complex.faces)
    (hzT' : ∀ s ∈ z'.support, Finset.univ.image s ∈ T'.complex.faces)
    (hval : ∀ t' : T'.Simplex (d + 1), z' t'.vertex = (ε' t' : ℤ))
    (hhom : ∀ x : W, I.IsInteriorPoint x → HomologousRel {x}ᶜ
      (singularChainPush (d + 1) (T.toHomeomorph : C(T.complex.stdRealization, W))
        (affineChain T.complex (fun v => Pi.single v 1) z))
      (singularChainPush (d + 1) (T'.toHomeomorph : C(T'.complex.stdRealization, W))
        (affineChain T'.complex (fun v => Pi.single v 1) z')))
    (t : T.Simplex (d + 1)) : z t.vertex = (ε t : ℤ) := by
  classical
  have : T2Space W := T.toHomeomorph.t2Space
  have hmax : ∀ u ∈ T.complex.faces, t.1 ⊆ u → u = t.1 := fun u hu htu => by
    obtain ⟨k, hk⟩ : ∃ k, u.card = k + 1 :=
      ⟨u.card - 1, (Nat.sub_add_cancel (Finset.card_pos.2 (T.nonempty_of_mem u hu))).symm⟩
    have hkd : k ≤ d + 1 := hd ▸ Simplex.le_finrank I (T := T) ⟨u, hu, hk⟩
    exact (Finset.eq_of_subset_of_card_le htu (by rw [hk, t.2.2]; omega)).symm
  have hb₀ : ∀ i, (stdSimplex.barycenter : stdSimplex ℝ (Fin (d + 2))) i ≠ 0 := fun i =>
    inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hU : range t.toSingular ∩
      ⋂ v ∈ t.1, {x | (T.toHomeomorph.symm x : Fin T.numVertices → ℝ) v ≠ 0} ∈
        𝓝 (t.toSingular stdSimplex.barycenter) := by
    refine Filter.inter_mem (t.range_toSingular_mem_nhds hmax hb₀)
      ((Filter.biInter_finset_mem t.1).2 fun v hv => ?_)
    refine IsOpen.mem_nhds (isOpen_ne_fun ((continuous_apply v).comp
      (continuous_subtype_val.comp T.toHomeomorph.symm.continuous)) continuous_const) ?_
    obtain ⟨i, rfl⟩ : ∃ i, t.vertex i = v := by
      have := (Finset.range_orderEmbOfFin t.1 t.2.2) ▸ Finset.mem_coe.2 hv
      exact this
    show (T.toHomeomorph.symm (T.toHomeomorph _) : Fin T.numVertices → ℝ) _ ≠ 0
    rw [Homeomorph.symm_apply_apply]
    exact fun h0 => hb₀ i ((t.map_vertex_apply _ i).symm.trans h0)
  -- an inner point of the manifold that is inner to simplices of both triangulations
  obtain ⟨x, hxi, hxU⟩ : ∃ x, I.IsInteriorPoint x ∧ x ∈ interior (range t.toSingular ∩
      ⋂ v ∈ t.1, {x | (T.toHomeomorph.symm x : Fin T.numVertices → ℝ) v ≠ 0}) :=
    (I.dense_interior (M := W)).exists_mem_open isOpen_interior
      ⟨_, mem_interior_iff_mem_nhds.2 hU⟩
  obtain ⟨t', b', hb', ⟨⟨b, hb⟩, hxU⟩, hint⟩ : ∃ (t' : T'.Simplex (d + 1))
      (b' : stdSimplex ℝ (Fin (d + 2))), (∀ i, 0 < b' i) ∧ t'.toSingular b' ∈
        (range t.toSingular ∩ ⋂ v ∈ t.1,
          {x | (T.toHomeomorph.symm x : Fin T.numVertices → ℝ) v ≠ 0}) ∩ I.interior W := by
    have h := T'.exists_simplex_toSingular_mem hxi (Filter.inter_mem
      (mem_interior_iff_mem_nhds.1 hxU) ((Brouwer.isOpen_manifoldInterior I).mem_nhds hxi))
    rwa [hd] at h
  have hb0 : ∀ i, b i ≠ 0 := fun i h0 => by
    have := mem_iInter₂.1 hxU (t.vertex i) (Finset.orderEmbOfFin_mem _ _ i)
    rw [← hb] at this
    refine this ?_
    show (T.toHomeomorph.symm (T.toHomeomorph _) : Fin T.numVertices → ℝ) _ = 0
    rw [Homeomorph.symm_apply_apply]
    exact (t.map_vertex_apply b i).trans h0
  rw [← hb] at hint
  have hb'0 : ∀ i, b' i ≠ 0 := fun i => (hb' i).ne'
  have hloc1 := hloc t b hb0 hint
  have hloc2 := hloc' t' b' hb'0 (hb ▸ hint)
  have h1 := homologousRel_push_affineChain_of_swap hz hzT t hb0
  have h2 := homologousRel_push_affineChain_of_swap hz' hzT' t' hb'0
  rw [hval t'] at h2
  rw [← hb] at h2 hloc2
  have h4 := (Manifold.IsLocalCycleAt.homologousRel hd hint hloc2 hloc1).zsmul
    ((d + 2).factorial : ℤ)
  rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul] at h4
  obtain ⟨v, u, hu, hv⟩ := h1.symm.trans (((hhom _ hint).trans h2).trans h4)
  by_contra hne
  refine hloc1.zsmul_not_homologousRel_zero hd hint
    (N := ((d + 2).factorial : ℤ) * (z t.vertex * (ε t : ℤ) - 1)) ?_ ⟨v, u, hu, ?_⟩
  · refine mul_ne_zero (Int.natCast_ne_zero.2 (Nat.factorial_ne_zero _))
      (sub_ne_zero.2 fun h => hne ?_)
    have e : ((ε t : ℤ) * ε t) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    calc z t.vertex = z t.vertex * ((ε t : ℤ) * ε t) := by rw [e, mul_one]
      _ = ε t := by rw [← mul_assoc, h, one_mul]
  · rw [hv, Finsupp.smul_single, smul_eq_mul, mul_assoc, sub_mul, one_mul, mul_assoc,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one, mul_sub, Finsupp.single_sub]
    abel

end Signs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W] [T2Space W]
  [BoundarylessManifold I W] {o : Manifold.Orientation I W} {T T' : TriangulationB W} {d : ℕ}
  {oT : T.Orientation (d + 1)} {oT' : T'.Orientation (d + 1)}
  [Nonempty T.complex.stdRealization] [Nonempty T'.complex.stdRealization]

namespace Orientation.IsFundamental

omit [T2Space W] in
/-- **A cycle homologous to a fundamental chain is fundamental.**  A cycle of a triangulation
whose singular chain is homologous to that of a fundamental orientation of a second triangulation
is the chain of the fundamental orientation. -/
theorem eq_topChain (hT : oT.IsFundamental o) (hT' : oT'.IsFundamental o)
    {z : (Fin (d + 2) → Fin T.numVertices) →₀ ℤ}
    (hz : IsCycle (insert ∅ T.complex.faces) z) (w : AlgebraicTopology.singularChain W (d + 2))
    (hw : singularChainBoundary W (d + 2) w =
      singularChainPush (d + 1) (T.toHomeomorph : C(T.complex.stdRealization, W))
          (affineChain T.complex (fun v => Pi.single v 1) z) -
        singularChainPush (d + 1) (T'.toHomeomorph : C(T'.complex.stdRealization, W))
          (affineChain T'.complex (fun v => Pi.single v 1) (topChain oT'))) :
    z = topChain oT := by
  classical
  have hfaces : ∀ {N : ℕ} {F : Set (Finset (Fin N))} {c : (Fin (d + 2) → Fin N) →₀ ℤ},
      IsCycle (insert ∅ F) c → ∀ s ∈ c.support, Finset.univ.image s ∈ F := fun hc s hs =>
    (hc.image_mem s hs).resolve_left (Finset.univ_nonempty.image s).ne_empty
  have hz' := isCycle_topChain (Nat.succ_ne_zero d) oT'
  refine Canon.Stellar.eq_topChain (Nat.succ_ne_zero d) oT hz
    (TriangulationB.apply_vertex_eq_sign_of_homologousRel hT.1
      (fun t b hb _ => hT.2 t b fun i => (b.2.1 i).lt_of_ne' (hb i))
      (fun t b hb _ => hT'.2 t b fun i => (b.2.1 i).lt_of_ne' (hb i))
      hz.mapDomain_swap hz'.mapDomain_swap (hfaces hz) (hfaces hz')
      (fun t' => by simpa using topChain_vertex_comp oT' t' 1) fun x _ => ?_)
  exact ⟨-w, 0, Submodule.zero_mem _, by rw [map_neg, hw]; abel⟩

/-- **Transport of a fundamental orientation.**  A cycle with two simplicial placements `φ`, `ψ`
of its vertices in triangulations of one manifold, and positions `p`, `q` in the same simplices
which a piecewise affine map homotopic to the identity of the manifold takes to one another, is
pushed to the fundamental chain by `ψ` if it is by `φ`. -/
theorem push_eq_topChain (hT : oT.IsFundamental o) (hT' : oT'.IsFundamental o)
    {U : Type} [DecidableEq U] {A : Set (Finset U)} {c : (Fin (d + 2) → U) →₀ ℤ}
    (hc : IsCycle A c) {φ : U → Fin T'.numVertices} {ψ : U → Fin T.numVertices}
    {p : U → Fin T'.numVertices → ℝ} {q : U → Fin T.numVertices → ℝ}
    (hp : ∀ s ∈ c.support, ∃ M ∈ T'.complex.faces, ∀ i,
      φ (s i) ∈ M ∧ p (s i) ∈ closedFace M)
    (hq : ∀ s ∈ c.support, ∃ M ∈ T.complex.faces, ∀ i,
      ψ (s i) ∈ M ∧ q (s i) ∈ closedFace M)
    (G : C(T'.complex.stdRealization, T.complex.stdRealization))
    (hG : ∀ s ∈ c.support, ∀ (x : stdSimplex ℝ (Fin (d + 2))) (y : T'.complex.stdRealization),
      (y : Fin T'.numVertices → ℝ) = ∑ i, x i • p (s i) →
        (G y : Fin T.numVertices → ℝ) = ∑ i, x i • q (s i))
    (hH : ContinuousMap.Homotopic (T'.toHomeomorph : C(T'.complex.stdRealization, W))
      ((T.toHomeomorph : C(T.complex.stdRealization, W)).comp G))
    (hφ : push φ c = topChain oT') : push ψ c = topChain oT := by
  have hδ : ∀ {N : ℕ} {M : Finset (Fin N)} {v : Fin N}, v ∈ M →
      (Pi.single v 1 : Fin N → ℝ) ∈ closedFace M := fun hv =>
    ⟨single_mem_stdSimplex ℝ _, fun j hj =>
      Pi.single_eq_of_ne (by rintro rfl; exact hj hv) _⟩
  have hzψ : IsCycle (insert ∅ T.complex.faces) (push ψ c) := by
    refine (hc.push ψ (K := Set.univ) fun _ _ => trivial).mono fun t ht => ?_
    obtain ⟨s, hs, rfl⟩ := exists_of_mem_support_push ht
    obtain ⟨M, hM, hMs⟩ := hq s hs
    refine Set.mem_insert_of_mem _ ((T.complex.isRelLowerSet_faces hM).2 (fun v hv => ?_)
      (Finset.univ_nonempty.image _))
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact (hMs i).1
  -- the affine chains with the two positions, in each triangulation
  obtain ⟨w₁, hw₁⟩ := exists_boundary_affineChain_sub hc
    (p := fun x => Pi.single (φ x) 1) (p' := p) fun s hs => (hp s hs).imp fun M hM =>
      ⟨hM.1, fun i => ⟨hδ (hM.2 i).1, (hM.2 i).2⟩⟩
  obtain ⟨w₂, hw₂⟩ := exists_boundary_affineChain_sub hc
    (p := q) (p' := fun x => Pi.single (ψ x) 1) fun s hs => (hq s hs).imp fun M hM =>
      ⟨hM.1, fun i => ⟨(hM.2 i).2, hδ (hM.2 i).1⟩⟩
  have hG' : singularChainPush (d + 1) G (affineChain T'.complex p c) =
      affineChain T.complex q c :=
    singularChainPush_affineChain G (fun s hs => (hp s hs).imp fun M hM =>
      ⟨hM.1, fun i => (hM.2 i).2⟩) (fun s hs => (hq s hs).imp fun M hM =>
      ⟨hM.1, fun i => (hM.2 i).2⟩) hG
  have hp0 := singularChainBoundary_affineChain (p := p) hc fun s hs => (hp s hs).imp fun M hM =>
    ⟨hM.1, fun i => (hM.2 i).2⟩
  obtain ⟨F⟩ := hH
  refine hT.eq_topChain hT' hzψ
    (singularChainPush (d + 2) (T.toHomeomorph : C(T.complex.stdRealization, W)) w₂ +
      prismOperator F.toContinuousMap (d + 1) (affineChain T'.complex p c) +
      singularChainPush (d + 2) (T'.toHomeomorph : C(T'.complex.stdRealization, W)) w₁) ?_
  have e₀ : homotopySlice F.toContinuousMap 0 =
      (T'.toHomeomorph : C(T'.complex.stdRealization, W)) :=
    ContinuousMap.ext F.apply_zero
  have e₁ : homotopySlice F.toContinuousMap 1 =
      (T.toHomeomorph : C(T.complex.stdRealization, W)).comp G :=
    ContinuousMap.ext F.apply_one
  have hb : ∀ {N : ℕ} {K : AbstractSimplicialComplex (Fin N)} (f : C(K.stdRealization, W))
      (v : AlgebraicTopology.singularChain K.stdRealization (d + 2))
      (c' : AlgebraicTopology.singularChain K.stdRealization (d + 1)),
      singularChainBoundary K.stdRealization (d + 2) v = c' →
      singularChainBoundary W (d + 2) (singularChainPush (d + 2) f v) =
        singularChainPush (d + 1) f c' := fun f v c' h => by
    rw [singularChainBoundary_singularChainPush, h]
    rfl
  rw [map_add, map_add, hb _ _ _ hw₁, hb _ _ _ hw₂, singularChainBoundary_prismOperator_succ, hp0,
    map_zero, sub_zero, e₀, e₁, singularChainPush_comp, hG', ← hφ, affineChain_push,
    affineChain_push]
  simp only [map_sub]
  show _ = singularChainPush (d + 1) _ (affineChain T.complex (fun x => Pi.single (ψ x) 1) c) -
    singularChainPush (d + 1) _ (affineChain T'.complex (fun x => Pi.single (φ x) 1) c)
  abel

end Orientation.IsFundamental

end TriangulationB
