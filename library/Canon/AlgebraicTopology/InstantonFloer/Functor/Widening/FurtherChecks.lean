import Canon.AlgebraicTopology.InstantonFloer.Functor
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Star.Unitary

open Set Topology
open scoped Manifold ContDiff

namespace InstantonFloer

/-- The boundary orientation sign of the standard inclusion `eₖ ↦ eₖ₊₁` of `ℝⁿ` as the boundary
hyperplane `{x₀ = 0}` of the half-space is `-1`: with the outward normal `-e₀` first, the frame is
`(-e₀, e₁, …, eₙ)`. So in the module's convention (outward normal first) the standard inclusion
reverses orientation, which is the sign that `Cobordism.IsOrientedBy` asks over `Y₁`.
Module: `Canon.AlgebraicTopology.InstantonFloer.Functor`.
Catalogue: qt-def-oriented-cobordism. -/
theorem boundaryOrientationDet_succ {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hA : ∀ k, A (EuclideanSpace.single k 1) = EuclideanSpace.single k.succ 1) :
    HQFT.boundaryOrientationDet A = -1 := by
  have h : (Matrix.of fun i : Fin (n + 1) =>
      Fin.cons (-EuclideanSpace.single 0 1 i : ℝ) fun k => A (EuclideanSpace.single k 1) i :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      Matrix.diagonal (Fin.cons (-1) fun _ => 1) := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) j
    · by_cases hi : i = 0
      · subst hi
        simp only [PiLp.single_apply, Matrix.of_apply, ↓reduceIte, Fin.cons_zero,
          Matrix.diagonal_apply_eq]
      · simp only [PiLp.single_apply, Matrix.of_apply, hi, ↓reduceIte, neg_zero, Fin.cons_zero,
          ne_eq, not_false_eq_true, Matrix.diagonal_apply_ne]
    · by_cases hi : i = k.succ
      · subst hi
        simp only [PiLp.single_apply, hA, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte, neg_zero,
          Fin.succ_inj, Fin.cons_succ, Matrix.diagonal_apply_eq]
      · simp only [PiLp.single_apply, hA, Matrix.of_apply, Fin.cons_succ, hi, ↓reduceIte, ne_eq,
          not_false_eq_true, Matrix.diagonal_apply_ne]
  unfold HQFT.boundaryOrientationDet
  rw [h, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Finset.prod_const_one, mul_one]

/-- The boundary orientation sign of the standard inclusion, given by its matrix entries
(`A eₖ` has entry `1` at `k + 1` and `0` elsewhere), is `-1`.
Module: `Canon.AlgebraicTopology.InstantonFloer.Functor`.
Catalogue: qt-def-oriented-cobordism. -/
theorem boundaryOrientationDet_std {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hA : ∀ k i, A (EuclideanSpace.single k 1) i = if i = k.succ then 1 else 0) :
    HQFT.boundaryOrientationDet A = -1 :=
  boundaryOrientationDet_succ A fun k => by
    ext i
    rw [hA, PiLp.single_apply]

section Cobordism

variable {n : ℕ} {Y₁ Y₀ : Type} [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₁]
  [IsManifold (𝓡 n) ∞ Y₁] [TopologicalSpace Y₀] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₀]
  [IsManifold (𝓡 n) ∞ Y₀]

omit [IsManifold (𝓡 n) ∞ Y₁] [IsManifold (𝓡 n) ∞ Y₀] in
/-- The differential of `incl` at an end point lands in the boundary hyperplane: its zeroth
coordinate vanishes. In the chart of `W` at `incl y`, the zeroth coordinate of `incl` is `≥ 0`
everywhere and `0` at `y` (a boundary point), so it has a minimum there.
Module: `Canon.AlgebraicTopology.InstantonFloer.Functor`.
Catalogue: qt-def-cobordism-between-manifolds. -/
theorem Cobordism.mfderiv_incl_apply_zero (c : Cobordism n Y₁ Y₀) (y : Y₁ ⊕ Y₀)
    (v : TangentSpace (𝓡 n) y) :
    WithLp.ofLp (mfderiv (𝓡 n) (𝓡∂ (n + 1)) c.incl y v : EuclideanSpace ℝ (Fin (n + 1))) 0 = 0 := by
  have hd : MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1)) c.incl y :=
    c.contMDiff.mdifferentiableAt
      (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])
  set F := writtenInExtChartAt (𝓡 n) (𝓡∂ (n + 1)) y c.incl with hF
  set p := extChartAt (𝓡 n) y y with hp
  have hFd : DifferentiableAt ℝ F p := by
    have := ((mdifferentiableAt_iff _ _).1 hd).2
    rwa [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] at this
  have hpos : ∀ z, 0 ≤ F z 0 := fun z => by
    have : F z ∈ range (𝓡∂ (n + 1)) := by
      simp only [hF, writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
        PartialEquiv.coe_trans, Function.comp_apply]
      exact mem_range_self _
    rw [range_modelWithCornersEuclideanHalfSpace] at this
    exact this
  have hb : (𝓡∂ (n + 1)).IsBoundaryPoint (c.incl y) := by
    have : c.incl y ∈ (𝓡∂ (n + 1)).boundary c.W := c.range_incl ▸ mem_range_self y
    exact this
  have hzero : F p 0 = 0 := by
    have h1 : F p = extChartAt (𝓡∂ (n + 1)) (c.incl y) (c.incl y) := by
      simp only [hF, hp, writtenInExtChartAt, Function.comp_apply]
      rw [extChartAt_to_inv]
    have h2 := ModelWithCorners.isBoundaryPoint_iff.1 hb
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h2
    rw [h1]
    exact h2.symm
  let π : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (n + 1))
  have hmin : IsLocalMin (π ∘ F) p :=
    Filter.Eventually.of_forall fun z => by
      change F p 0 ≤ F z 0
      rw [hzero]
      exact hpos z
  have hder : HasFDerivAt (π ∘ F) (π.comp (fderiv ℝ F p)) p :=
    π.hasFDerivAt.comp p hFd.hasFDerivAt
  have h0 := hmin.hasFDerivAt_eq_zero hder
  have hv : π (fderiv ℝ F p v) = 0 := by
    exact ContinuousLinearMap.ext_iff.1 h0 v
  rw [hd.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  exact hv

omit [IsManifold (𝓡 n) ∞ Y₁] [IsManifold (𝓡 n) ∞ Y₀] in
/-- The differential of `incl` at an end point maps onto the boundary hyperplane
`{v | v 0 = 0}`: it lands there (`Cobordism.mfderiv_incl_apply_zero`) and is injective
(`Cobordism.injective_mfderiv`), and both spaces have dimension `n`. With the standing
homeomorphism `range_incl`, this is the diffeomorphism `∂W ≅ Y₁ ⊔ Y₀` chart by chart.
Module: `Canon.AlgebraicTopology.InstantonFloer.Functor`.
Catalogue: qt-def-cobordism-between-manifolds. -/
theorem Cobordism.range_mfderiv_incl (c : Cobordism n Y₁ Y₀) (y : Y₁ ⊕ Y₀) :
    Set.range (mfderiv (𝓡 n) (𝓡∂ (n + 1)) c.incl y) =
      {v : EuclideanSpace ℝ (Fin (n + 1)) | v 0 = 0} := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    mfderiv (𝓡 n) (𝓡∂ (n + 1)) c.incl y
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    LinearMap.ker (EuclideanSpace.proj (0 : Fin (n + 1)) :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).toLinearMap
  have hle : LinearMap.range L.toLinearMap ≤ K := by
    rintro _ ⟨v, rfl⟩
    exact c.mfderiv_incl_apply_zero y v
  have hL : Module.finrank ℝ (LinearMap.range L.toLinearMap) = n := by
    have := LinearMap.finrank_range_of_inj (f := L.toLinearMap) (c.injective_mfderiv y)
    rw [this, finrank_euclideanSpace_fin]
  have hK : Module.finrank ℝ K = n := by
    have hs : Function.Surjective (EuclideanSpace.proj (0 : Fin (n + 1)) :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) := fun r =>
      ⟨EuclideanSpace.single 0 r, by simp only [PiLp.proj_apply, PiLp.single_eq_same]⟩
    have := LinearMap.finrank_range_add_finrank_ker (EuclideanSpace.proj (0 : Fin (n + 1)) :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).toLinearMap
    rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_self,
      finrank_euclideanSpace_fin] at this
    change Module.finrank ℝ (LinearMap.ker (EuclideanSpace.proj (0 : Fin (n + 1)) :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).toLinearMap) = n
    omega
  have heq : LinearMap.range L.toLinearMap = K :=
    Submodule.eq_of_le_of_finrank_eq hle (hL.trans hK.symm)
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact c.mfderiv_incl_apply_zero y v
  · intro hw
    have hwK : w ∈ K := hw
    rw [← heq] at hwK
    obtain ⟨v, hv⟩ := hwK
    exact ⟨v, hv⟩

end Cobordism

section Bundled

open MulOpposite

namespace FurtherChecks

/-- `SO(3)` is compact: it is closed in the matrices and its entries lie in `[-1, 1]`. -/
theorem compactSpace_SO3 : CompactSpace SO3 := by
  refine isCompact_iff_compactSpace.mp (IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    (isClosed_unitary.inter (isClosed_eq (show Continuous
      (Matrix.detMonoidHom : Matrix (Fin 3) (Fin 3) ℝ →* ℝ) by
        rw [Matrix.coe_detMonoidHom]
        exact (continuous_id (X := Matrix (Fin 3) (Fin 3) ℝ)).matrix_det)
      continuous_const))
    fun A hA i _ j _ => ?_)
  have := entry_norm_bound_of_unitary (Matrix.mem_specialOrthogonalGroup_iff.1 hA).1 i j
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using this)

/-- Two points of one fibre of an `SO(3)` bundle differ by the action. -/
theorem exists_smul_eq_of_proj_eq {B : Type} [TopologicalSpace B] (P : SO3Bundle B)
    {p q : P.E} (h : P.proj p = P.proj q) : ∃ g : SO3, op g • p = q := by
  obtain ⟨e, hb, he⟩ := P.exists_trivialization (P.proj p)
  have hp : p ∈ e.source := e.mem_source.2 hb
  have hq : q ∈ e.source := e.mem_source.2 (h ▸ hb)
  have hs : op ((e p).2⁻¹ * (e q).2) • p ∈ e.source :=
    e.mem_source.2 (by rw [P.proj_smul]; exact hb)
  have : e (op ((e p).2⁻¹ * (e q).2) • p) = e q :=
    Prod.ext (by rw [e.coe_fst hs, e.coe_fst hq, P.proj_smul, h])
      (by rw [he p hp, mul_inv_cancel_left])
  exact ⟨_, e.toOpenPartialHomeomorph.injOn hs hq this⟩

/-- The action on an `SO(3)` bundle is free. -/
theorem eq_one_of_op_smul_eq {B : Type} [TopologicalSpace B] (P : SO3Bundle B) {g : SO3}
    {p : P.E} (h : op g • p = p) : g = 1 := by
  obtain ⟨e, hb, he⟩ := P.exists_trivialization (P.proj p)
  have := he p (e.mem_source.2 hb) g
  rw [h] at this
  exact left_eq_mul.1 this

/-- The projection of an `SO(3)` bundle is onto. -/
theorem surjective_proj {B : Type} [TopologicalSpace B] (P : SO3Bundle B) :
    Function.Surjective P.proj := fun b => by
  obtain ⟨e, hb, -⟩ := P.exists_trivialization b
  exact ⟨_, e.proj_symm_apply' (x := (1 : SO3)) hb⟩

/-- The total space of an `SO(3)` bundle over a compact Hausdorff space is compact. -/
theorem compactSpace_E {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    (P : SO3Bundle B) : CompactSpace P.E := by
  have := compactSpace_SO3
  have key : ∀ b : B, ∃ K : Set B, K ∈ 𝓝 b ∧ IsCompact (P.proj ⁻¹' K) := by
    intro b
    obtain ⟨e, hb, -⟩ := P.exists_trivialization b
    obtain ⟨K, hK, hbK, hKU⟩ := exists_compact_subset e.open_baseSet hb
    refine ⟨K, mem_interior_iff_mem_nhds.1 hbK, ?_⟩
    have : P.proj ⁻¹' K = e.toOpenPartialHomeomorph.symm '' (K ×ˢ univ) := by
      ext p
      constructor
      · intro hp
        have hps : p ∈ e.source := e.mem_source.2 (hKU hp)
        refine ⟨e p, ⟨?_, trivial⟩, e.toOpenPartialHomeomorph.left_inv hps⟩
        rw [e.coe_fst hps]
        exact hp
      · rintro ⟨x, ⟨hx, -⟩, rfl⟩
        have hxt : x ∈ e.target := e.mem_target.2 (hKU hx)
        show P.proj _ ∈ K
        rw [e.proj_symm_apply hxt]
        exact hx
    rw [this]
    exact (hK.prod isCompact_univ).image_of_continuousOn
      (e.toOpenPartialHomeomorph.continuousOn_symm.mono fun x hx => e.mem_target.2 (hKU hx.1))
  choose K hKn hKc using key
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover K fun b _ => hKn b
  refine ⟨?_⟩
  have : (univ : Set P.E) = ⋃ b ∈ t, P.proj ⁻¹' K b := by
    ext p
    simp only [mem_univ, mem_iUnion, mem_preimage, true_iff]
    have := ht (mem_univ (P.proj p))
    simpa only [mem_iUnion] using this
  rw [this]
  exact t.isCompact_biUnion fun b _ => hKc b

/-- The total space of an `SO(3)` bundle over a Hausdorff space is Hausdorff. -/
theorem t2Space_E {B : Type} [TopologicalSpace B] [T2Space B] (P : SO3Bundle B) :
    T2Space P.E := by
  have hcont : Continuous P.proj := continuous_iff_continuousAt.2 fun p => by
    obtain ⟨e, hb, -⟩ := P.exists_trivialization (P.proj p)
    exact e.continuousAt_proj (e.mem_source.2 hb)
  refine t2Space_iff_disjoint_nhds.2 fun p q hpq => ?_
  by_cases h : P.proj p = P.proj q
  · obtain ⟨e, hb, -⟩ := P.exists_trivialization (P.proj p)
    have hp : p ∈ e.source := e.mem_source.2 hb
    have hq : q ∈ e.source := e.mem_source.2 (h ▸ hb)
    have hne : e p ≠ e q := fun h' => hpq (e.toOpenPartialHomeomorph.injOn hp hq h')
    obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation hne
    rw [Filter.disjoint_iff]
    refine ⟨e.source ∩ e ⁻¹' U, ?_, e.source ∩ e ⁻¹' V, ?_, ?_⟩
    · exact (e.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage e.open_source
        hU).mem_nhds ⟨hp, hpU⟩
    · exact (e.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage e.open_source
        hV).mem_nhds ⟨hq, hqV⟩
    · exact Set.disjoint_left.2 fun z hz hz' => Set.disjoint_left.1 hUV hz.2 hz'.2
  · obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation h
    rw [Filter.disjoint_iff]
    exact ⟨P.proj ⁻¹' U, hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds hpU),
      P.proj ⁻¹' V, hcont.continuousAt.preimage_mem_nhds (hV.mem_nhds hqV), hUV.preimage _⟩

end FurtherChecks

variable {X₁ X₀ : BundledThreeManifold}

/-- `Φ : P₁ ⊔ P₀ → P` is a closed embedding onto `P|∂W`, the part of `P` over the boundary of
`W`: it is injective (it covers the injective `incl` and is equivariant between free actions),
its image is the whole of `P|∂W` (each fibre is one orbit), and it is a continuous injection of
a compact space (the end bundles over closed 3-manifolds, with compact fibre `SO(3)`) into a
Hausdorff one. So `Φ` is the inverse of the bundle isomorphism `P|∂W → P₁ ⊔ P₀`.
Module: `Canon.AlgebraicTopology.InstantonFloer.Functor`.
Catalogue: qt-def-the-category-b-of-3-manifolds-with-so-3-bundles. -/
theorem BundledCobordism.isClosedEmbedding_Φ (c : BundledCobordism X₁ X₀) :
    IsClosedEmbedding c.Φ ∧ Set.range c.Φ = c.P.proj ⁻¹' ((𝓡∂ (3 + 1)).boundary c.W) := by
  have := FurtherChecks.compactSpace_E X₁.P
  have := FurtherChecks.compactSpace_E X₀.P
  have := FurtherChecks.t2Space_E c.P
  have hinj : Function.Injective c.Φ := by
    intro q q' h
    have hpr := congrArg c.P.proj h
    rw [c.proj_Φ, c.proj_Φ] at hpr
    have hm := c.isClosedEmbedding.injective hpr
    rcases q with a | a <;> rcases q' with b | b
    · simp only [Sum.map_inl, Sum.inl.injEq] at hm
      obtain ⟨g, rfl⟩ := FurtherChecks.exists_smul_eq_of_proj_eq X₁.P hm
      have hs := c.Φ_smul g (.inl a)
      simp only [Sum.map_inl] at hs
      rw [hs] at h
      rw [FurtherChecks.eq_one_of_op_smul_eq c.P h.symm, op_one, one_smul]
    · simp only [Sum.map_inl, Sum.map_inr, reduceCtorEq] at hm
    · simp only [Sum.map_inr, Sum.map_inl, reduceCtorEq] at hm
    · simp only [Sum.map_inr, Sum.inr.injEq] at hm
      obtain ⟨g, rfl⟩ := FurtherChecks.exists_smul_eq_of_proj_eq X₀.P hm
      have hs := c.Φ_smul g (.inr a)
      simp only [Sum.map_inr] at hs
      rw [hs] at h
      rw [FurtherChecks.eq_one_of_op_smul_eq c.P h.symm, op_one, one_smul]
  have hrange : Set.range c.Φ = c.P.proj ⁻¹' ((𝓡∂ (3 + 1)).boundary c.W) := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      rw [mem_preimage, c.proj_Φ, ← c.range_incl]
      exact mem_range_self _
    · intro hp
      rw [mem_preimage, ← c.range_incl] at hp
      obtain ⟨s, hs⟩ := hp
      obtain ⟨q, hq⟩ : ∃ q, Sum.map X₁.P.proj X₀.P.proj q = s := by
        rcases s with s | s
        · obtain ⟨a, ha⟩ := FurtherChecks.surjective_proj X₁.P s
          exact ⟨.inl a, by rw [Sum.map_inl, ha]⟩
        · obtain ⟨a, ha⟩ := FurtherChecks.surjective_proj X₀.P s
          exact ⟨.inr a, by rw [Sum.map_inr, ha]⟩
      obtain ⟨g, hg⟩ := FurtherChecks.exists_smul_eq_of_proj_eq c.P
        (show c.P.proj (c.Φ q) = c.P.proj p by rw [c.proj_Φ, hq, hs])
      exact ⟨Sum.map (op g • ·) (op g • ·) q, by rw [c.Φ_smul, hg]⟩
  exact ⟨c.continuous_Φ.isClosedEmbedding hinj, hrange⟩

/-- `Φ` is a homeomorphism of `P₁ ⊔ P₀` onto `P|∂W`, the part of `P` over the boundary of `W`.
Module: `Canon.AlgebraicTopology.InstantonFloer.Functor`.
Catalogue: qt-def-the-category-b-of-3-manifolds-with-so-3-bundles. -/
theorem BundledCobordism.exists_homeomorph_Φ (c : BundledCobordism X₁ X₀) :
    ∃ e : X₁.P.E ⊕ X₀.P.E ≃ₜ c.P.proj ⁻¹' ((𝓡∂ (3 + 1)).boundary c.W),
      ∀ q, (e q : c.P.E) = c.Φ q := by
  obtain ⟨h, hr⟩ := c.isClosedEmbedding_Φ
  exact ⟨h.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr), fun q => rfl⟩

end Bundled

end InstantonFloer
