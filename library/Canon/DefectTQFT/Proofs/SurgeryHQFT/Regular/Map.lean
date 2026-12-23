/-
Systems of tetrahedra carried by homeomorphisms, and oriented systems.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Legs
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.Bordism.FundamentalCycleBoundary
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.Manifold.OrientationAlong
import Canon.Lemmas.Manifold.RealFundamentalClass
import Canon.Lemmas.Manifold.RealFundamentalClass.Basic
import Canon.Lemmas.Manifold.Orientation.Descent

/-!
# Systems carried by homeomorphisms, and oriented systems

A homeomorphism carries systems of tetrahedra to systems.  A system in an oriented manifold is
oriented when its tetrahedra, counted negatively when positive, form a fundamental cycle: the
frame of the edges from the first vertex is negative in the model.  This is kept by maps homotopic
to the identity through maps of the boundary into itself, and it fixes the sign with which a
smooth tetrahedron meets the orientation.

## Main definitions

* `DefectTQFT.TetraSystem.map`: the system carried by a homeomorphism.
* `DefectTQFT.TetraSystem.IsOriented`: oriented systems.

## Main results

* `DefectTQFT.TetraSystem.IsOriented.map_of_homotopy`
* `DefectTQFT.TetraSystem.IsOriented.preservesAt`: the sign of a smooth tetrahedron.
-/

open Set Function Filter AlgebraicTopology Module RibbonGraphB
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace DefectTQFT.TetraSystem

variable {W W' : Type} [TopologicalSpace W] [TopologicalSpace W'] {B : Set W} {B' : Set W'}

/-- The system carried by a homeomorphism which carries the free faces to free faces. -/
def map (T : TetraSystem W B) (h : W ≃ₜ W') (hB : h '' B = B') : TetraSystem W' B' where
  card := T.card
  cell t := (h : C(W, W')).comp (T.cell t)
  positive := T.positive
  mate := T.mate
  mate_symm := T.mate_symm
  mate_ne := T.mate_ne
  cell_face a b hab q := congrArg h (T.cell_face a b hab q)
  direction := T.direction
  cell_injective t t' y y' hy he := T.cell_injective t t' y y' hy (h.injective he)
  cell_surjective x := by
    obtain ⟨t, y, hy⟩ := T.cell_surjective (h.symm x)
    exact ⟨t, y, (congrArg h hy).trans (h.apply_symm_apply x)⟩
  mem_boundary t y hy := by
    rw [← hB]
    exact (h.injective.mem_set_image).trans (T.mem_boundary t y hy)

variable (T : TetraSystem W B) (h : W ≃ₜ W') (hB : h '' B = B')

@[simp]
theorem chart_map (t : Fin T.card) (p : ℝ × ℝ × ℝ) :
    (T.map h hB).chart t p = h (T.chart t p) := by
  unfold chart
  split <;> rfl

@[simp]
theorem sew_map (a b : Fin T.card × Fin 4) (w : ℝ × ℝ × ℝ) :
    (T.map h hB).sew a b w = h (T.sew a b w) := by
  simp only [sew]
  split <;> exact T.chart_map h hB _ _

@[simp]
theorem legPoint_map (a : Fin T.card × Fin 4) (t : ℝ) :
    (T.map h hB).legPoint a t = h (T.legPoint a t) :=
  T.chart_map h hB _ _

section Oriented

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {A : Set M}

/-- The tetrahedra as a chain, negative when of the orientation of the model. -/
def chain (T : TetraSystem M A) : singularChain M 3 :=
  ∑ t, Finsupp.single (SingularSimplex.ofMap (T.cell t)) (if T.positive t then (-1 : ℤ) else 1)

/-- A system is **oriented** when its tetrahedra form, with their signs, a fundamental cycle. -/
def IsOriented (T : TetraSystem M A) (o : Manifold.Orientation (𝓡∂ 3) M) : Prop :=
  Manifold.IsFundamentalCycle o T.chain

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem chain_map (T : TetraSystem M A) (h : M ≃ₜ M) (hA : h '' A = A) :
    (T.map h hA).chain = singularChainPush 3 (h : C(M, M)) T.chain := by
  simp [chain, map, map_sum, singularChainPush_single_ofMap]
  rfl

/-- Homeomorphisms homotopic to the identity through maps of the boundary into itself keep
systems oriented. -/
theorem IsOriented.map_of_homotopy {T : TetraSystem M A} {o : Manifold.Orientation (𝓡∂ 3) M}
    (hT : T.IsOriented o) (h : M ≃ₜ M) (hA : h '' A = A)
    (K : (ContinuousMap.id M).Homotopy (h : C(M, M)))
    (hK : ∀ t, ∀ x ∈ (𝓡∂ 3).boundary M, K (t, x) ∈ (𝓡∂ 3).boundary M) :
    (T.map h hA).IsOriented o := by
  have h0 : homotopySlice K.toContinuousMap 0 = ContinuousMap.id M :=
    ContinuousMap.ext fun x => K.apply_zero x
  have h1 : homotopySlice K.toContinuousMap 1 = (h : C(M, M)) :=
    ContinuousMap.ext fun x => K.apply_one x
  have key := singularChainBoundary_prismOperator_succ K.toContinuousMap 2 T.chain
  have hid : singularChainPush 3 (ContinuousMap.id M) T.chain = T.chain := by
    simp [chain, map_sum, singularChainPush_single_ofMap]
  rw [h0, h1] at key
  have hb := (Manifold.isFundamentalCycle_iff.1 hT).2.1
  have hP : prismOperator K.toContinuousMap 2 (singularChainBoundary M 3 T.chain) ∈
      singularChainsIn M ((𝓡∂ 3).boundary M) 3 :=
    prismOperator_mem_singularChainsIn _ _ (fun x hx t => hK t x hx) hb
  have e : (T.map h hA).chain = T.chain +
      singularChainBoundary M 4 (prismOperator K.toContinuousMap 3 T.chain) +
      prismOperator K.toContinuousMap 2 (singularChainBoundary M 3 T.chain) := by
    rw [chain_map, show singularChainBoundary M 4 (prismOperator K.toContinuousMap 3 T.chain) = _
      from key, hid]
    abel
  unfold IsOriented
  rw [e]
  exact (hT.add_singularChainBoundary _ rfl).add_of_mem_boundary hP

/-- The frame of the edges from the first vertex of the model tetrahedron. -/
theorem exists_basis_vertex : ∃ b : Basis (Fin (finrank ℝ (ℝ × ℝ × ℝ))) ℝ (ℝ × ℝ × ℝ),
    b.orientation = -spaceOrientation ∧ ∀ (i : Fin (finrank ℝ (ℝ × ℝ × ℝ))) (k : Fin 4),
      (k : ℕ) = i + 1 → b i = DualModel.vertex k - DualModel.vertex 0 := by
  set c := finCongr (finrank_space : finrank ℝ (ℝ × ℝ × ℝ) = 3)
  set v : Fin (finrank ℝ (ℝ × ℝ × ℝ)) → ℝ × ℝ × ℝ :=
    fun i => DualModel.vertex (c i).succ - DualModel.vertex 0 with hv
  set e := (Basis.ofEquivFun spaceCoord).reindex (finCongr finrank_space.symm)
  have hdet : e.det v = -8 := by
    rw [Basis.det_reindex, Basis.det_apply, Matrix.det_fin_three]
    simp [Basis.toMatrix_apply, Basis.ofEquivFun_repr_apply, hv, c, spaceCoord, DualModel.vertex]
    norm_num
  obtain ⟨hli, hspan⟩ := e.is_basis_iff_det.2
    (hdet ▸ (isUnit_iff_ne_zero.2 (by norm_num) : IsUnit (-8 : ℝ)))
  refine ⟨Basis.mk hli hspan.ge, ?_, fun i k hk => ?_⟩
  · refine (e.orientation_eq_or_eq_neg _).resolve_left fun h => ?_
    have hpos := (e.orientation_eq_iff_det_pos (Basis.mk hli hspan.ge)).1 h.symm
    rw [Basis.coe_mk, hdet] at hpos
    norm_num at hpos
  · rw [Basis.mk_apply, show k = (c i).succ from Fin.ext hk]

variable [T2Space M]

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] in
/-- An inner point of a tetrahedron is in no other one. -/
theorem eq_of_cell_eq_chart (T : TetraSystem M A) {t : Fin T.card} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ DualModel.openTetrahedron) {t' : Fin T.card} {w : stdSimplex ℝ (Fin 4)}
    (hw : T.cell t' w = T.chart t p) : t' = t ∧ (w : Fin 4 → ℝ) = DualModel.bary p := by
  rw [T.chart_of_mem (openTetrahedron_mem_stdSimplex hp)] at hw
  have hcard : (Finset.univ.filter fun i =>
      (⟨_, openTetrahedron_mem_stdSimplex hp⟩ : stdSimplex ℝ (Fin 4)) i = 0).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi => absurd (Finset.mem_filter.1 hi).2 (hp i).ne'
  rcases T.cell_injective t t' _ w hcard hw.symm with ⟨h₁, h₂⟩ | ⟨j, -, -, hj, -, -⟩
  · exact ⟨h₁.symm, congrArg Subtype.val h₂.symm⟩
  · exact absurd hj (hp j).ne'

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] in
/-- At an inner point of a tetrahedron the chain of a system is that tetrahedron with its sign. -/
theorem homologousRel_chain (T : TetraSystem M A) (t : Fin T.card) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ DualModel.openTetrahedron) :
    HomologousRel {T.chart t p}ᶜ T.chain (Finsupp.single (SingularSimplex.ofMap (T.cell t))
      (if T.positive t then (-1 : ℤ) else 1)) := by
  refine ⟨0, -∑ t' ∈ Finset.univ.erase t, Finsupp.single (SingularSimplex.ofMap (T.cell t'))
    (if T.positive t' then (-1 : ℤ) else 1), Submodule.neg_mem _ (Submodule.sum_mem _
      fun t' ht' => single_mem_singularChainsIn_of_forall_mem _ (fun w hw => ?_) _), ?_⟩
  · rw [SingularSimplex.toMap_ofMap] at hw
    exact (Finset.mem_erase.1 ht').1 (T.eq_of_cell_eq_chart hp hw).1
  · rw [map_zero, chain, ← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
    abel

omit [T2Space M] in
/-- A tetrahedron that carries the orientation of the model to `o` at an inner point is, negated,
a local cycle of `o` there. -/
theorem isLocalCycleAt_cell (T : TetraSystem M A) (t : Fin T.card) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ DualModel.openTetrahedron)
    (hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (T.chart t) p)
    {o : Manifold.Orientation (𝓡∂ 3) M}
    (ho : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o
      (T.chart t) p) :
    Manifold.IsLocalCycleAt o (Finsupp.single (SingularSimplex.ofMap (T.cell t)) (-1 : ℤ))
      (T.chart t p) := by
  set D : Set (ℝ × ℝ × ℝ) := {q | DualModel.bary q ∈ stdSimplex ℝ (Fin 4)}
  set y := T.chart t p
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hint : (𝓡∂ 3).IsInteriorPoint y :=
    (hd.isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  have hD : D ∈ 𝓝 p := mem_of_superset (DualModel.isOpen_openTetrahedron.mem_nhds hp)
    fun q hq => openTetrahedron_mem_stdSimplex hq
  have hg : ContinuousOn (T.chart t) D := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((T.cell t).continuous.comp (Continuous.subtype_mk
      (f := fun q : D => DualModel.bary q.1) ?_ fun q => q.2)).congr fun q => ?_
    · exact continuous_pi fun i => by fin_cases i <;> simp [DualModel.bary] <;> fun_prop
    · exact (T.chart_of_mem q.2).symm
  have haff : ∀ s : stdSimplex ℝ (Fin 4),
      DualModel.bary (SingularSimplex.affine DualModel.vertex s) = s :=
    fun s => DualModel.bary_combination _ s.2.2
  have ha : ∀ s : stdSimplex ℝ (Fin 4), SingularSimplex.affine DualModel.vertex s ∈ D := fun s => by
    show DualModel.bary (SingularSimplex.affine DualModel.vertex s) ∈ stdSimplex ℝ (Fin 4)
    rw [haff]
    exact s.2
  have hsx : affineSimplexOn hg DualModel.vertex ha = SingularSimplex.ofMap (T.cell t) := by
    refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun s => ?_)
    show T.chart t (SingularSimplex.affine DualModel.vertex s) = T.cell t s
    rw [T.chart_of_mem (ha s)]
    exact congrArg (T.cell t) (Subtype.ext (haff s))
  obtain ⟨bΔ, hbo, hbv⟩ := exists_basis_vertex
  obtain ⟨L, hL, hLo⟩ := ho
  let L' : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := L
  let bT : Basis (Fin (finrank ℝ (ℝ × ℝ × ℝ))) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) := bΔ
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) y) :=
    (bT.map L).reindex (finCongr L.finrank_eq)
  rw [← hsx]
  refine Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq hn hg hD rfl hint
    (fun q hq he => ?_) L'.toContinuousLinearEquiv ?_ DualModel.vertex ha
    ⟨DualModel.bary p, openTetrahedron_mem_stdSimplex hp⟩ hp
    (DualModel.sum_bary_smul_vertex p) b (fun i k hk => ?_) (-1) (Or.inr ⟨?_, rfl⟩)
  · rw [T.chart_of_mem hq] at he
    rw [← DualModel.sum_bary_smul_vertex q, ← DualModel.sum_bary_smul_vertex p,
      show DualModel.bary q = DualModel.bary p from (T.eq_of_cell_eq_chart hp he).2]
  · have h := (hd.mdifferentiableAt (by simp)).hasMFDerivAt.2.hasFDerivAt (by simp)
    have e : ((L'.toContinuousLinearEquiv : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) (T.chart t) p := ContinuousLinearMap.ext hL
    rw [e]
    exact h
  · have h₁ : b i = L (bT ((finCongr L.finrank_eq).symm i)) := by
      simp only [b, Basis.reindex_apply]
      rfl
    exact h₁.trans (congrArg L (hbv _ k hk))
  · simp only [b, Basis.orientation_reindex, Basis.orientation_map]
    rw [show bT.orientation = -spaceOrientation from hbo, ← hLo]
    exact (congrArg _ (_root_.Orientation.map_neg L _)).trans
      (_root_.Orientation.reindex_neg _ _)

/-- A tetrahedron of an oriented system that is smooth at an inner point meets the orientation
with its sign. -/
theorem IsOriented.preservesAt {T : TetraSystem M A} {o : Manifold.Orientation (𝓡∂ 3) M}
    (hT : T.IsOriented o) (t : Fin T.card) {p : ℝ × ℝ × ℝ} (hp : p ∈ DualModel.openTetrahedron)
    (hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (T.chart t) p) :
    (if T.positive t then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
      else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        o (T.chart t) p := by
  set sx := SingularSimplex.ofMap (T.cell t)
  set y := T.chart t p with hy
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hint : (𝓡∂ 3).IsInteriorPoint y :=
    (hd.isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  set κ : ℤ := if T.positive t then -1 else 1 with hκ
  have hσκ : Manifold.IsLocalCycleAt o (Finsupp.single sx κ) y :=
    ((Manifold.isFundamentalCycle_iff.1 hT).2.2 y hint).of_homologousRel
      (T.homologousRel_chain t hp)
  have hbij := (hd.mfderivToContinuousLinearEquiv (by simp)).bijective
  have hne : ∀ c : ℤ, Manifold.IsLocalCycleAt o (Finsupp.single sx c) y → c ^ 2 = 1 → κ = c := by
    intro c hc hc2
    by_contra hne
    have hκc : κ = -c := by
      have hc' : c = 1 ∨ c = -1 := sq_eq_one_iff.1 hc2
      cases ht : T.positive t <;> simp only [hκ, ht] at hne ⊢ <;> rcases hc' with rfl | rfl <;>
        simp_all
    obtain ⟨w, u, hu, hw⟩ := Manifold.IsLocalCycleAt.homologousRel hn hint hc hσκ
    refine hσκ.zsmul_not_homologousRel_zero hn hint (two_ne_zero (α := ℤ)) ⟨-w, -u,
      Submodule.neg_mem _ hu, ?_⟩
    rw [map_neg, hw, hκc, Finsupp.single_neg, two_zsmul]
    abel
  rcases Manifold.Orientation.preservesAt_or_neg
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) o hbij with h | h
  · have := hne _ (T.isLocalCycleAt_cell t hp hd h) (by norm_num)
    cases ht : T.positive t <;> simp [hκ, ht] at this ⊢
    exact h
  · have hc := (T.isLocalCycleAt_cell t hp hd (o := -o) h).neg_of_toFun_eq_neg (o' := o)
      (neg_neg (o.toFun y)).symm
    rw [← Finsupp.single_neg, neg_neg] at hc
    have := hne 1 hc (one_pow 2)
    cases ht : T.positive t <;> simp [hκ, ht] at this ⊢
    exact Manifold.Orientation.PreservesAt.of_neg_right h

end Oriented

end DefectTQFT.TetraSystem
