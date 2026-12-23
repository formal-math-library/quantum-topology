import Canon.AlgebraicTopology.HQFT.Skeleton
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section

open scoped Manifold TensorProduct
open Set Topology Topology.CWComplex

universe u v

local notation "cpx" => Complex.orthonormalBasisOneI.repr
local notation "𝔼" => EuclideanSpace ℝ (Fin (1 + 1))

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- Complex conjugation on the plane `ℝ² ≅ ℂ`, an orientation reversing linear isometry. -/
def conjPlane : 𝔼 ≃L[ℝ] 𝔼 :=
  ((cpx).symm.trans (Complex.conjLIE.trans (cpx))).toContinuousLinearEquiv

/-- `conjPlane` is complex conjugation read through `ℂ ≅ ℝ²`. -/
theorem conjPlane_cpx (z : ℂ) : conjPlane (cpx z) = cpx ((starRingEnd ℂ) z) := by
  simp [conjPlane]

/-- `conjPlane` has determinant `-1`. -/
theorem det_conjPlane : LinearMap.det conjPlane.toLinearEquiv.toLinearMap = -1 := by
  have : conjPlane.toLinearEquiv.toLinearMap = ((cpx).toLinearEquiv : ℂ →ₗ[ℝ] _) ∘ₗ
      Complex.conjAe.toLinearEquiv.toLinearMap ∘ₗ ((cpx).toLinearEquiv.symm : _ →ₗ[ℝ] ℂ) := by
    ext v : 1; rfl
  rw [this, LinearMap.det_conj, Complex.det_conjAe]

/-- `conjPlane` is an involution. -/
theorem conjPlane_conjPlane (y : 𝔼) : conjPlane (conjPlane y) = y := by
  change (cpx) ((starRingEnd ℂ) ((cpx).symm ((cpx) ((starRingEnd ℂ) ((cpx).symm y))))) = y
  rw [LinearIsometryEquiv.symm_apply_apply, Complex.conj_conj,
    LinearIsometryEquiv.apply_symm_apply]

/-- `conjPlane` preserves the norm. -/
theorem norm_conjPlane (y : 𝔼) : ‖conjPlane y‖ = ‖y‖ := by
  change ‖(cpx) ((starRingEnd ℂ) ((cpx).symm y))‖ = _
  rw [LinearIsometryEquiv.norm_map, Complex.norm_conj, LinearIsometryEquiv.norm_map]

/-- Precomposing with `conjPlane` changes the sign of a determinant. -/
theorem det_comp_conjPlane (A : 𝔼 →L[ℝ] 𝔼) :
    LinearMap.det (A.comp (conjPlane : 𝔼 →L[ℝ] 𝔼)).toLinearMap = -LinearMap.det A.toLinearMap := by
  change LinearMap.det ((A : 𝔼 →ₗ[ℝ] 𝔼) ∘ₗ conjPlane.toLinearEquiv.toLinearMap) = _
  rw [LinearMap.det_comp, det_conjPlane, mul_neg_one]

/-- Precomposing with `-1` does not change a determinant on the plane. -/
theorem det_comp_neg (A : 𝔼 →L[ℝ] 𝔼) :
    LinearMap.det (A.comp ((ContinuousLinearEquiv.neg ℝ : 𝔼 ≃L[ℝ] 𝔼) : 𝔼 →L[ℝ] 𝔼)).toLinearMap =
      LinearMap.det A.toLinearMap := by
  have hn : ((ContinuousLinearEquiv.neg ℝ : 𝔼 ≃L[ℝ] 𝔼) : 𝔼 →L[ℝ] 𝔼).toLinearMap =
      (-1 : ℝ) • LinearMap.id := by
    ext y : 1; simp
  change LinearMap.det ((A : 𝔼 →ₗ[ℝ] 𝔼) ∘ₗ
    ((ContinuousLinearEquiv.neg ℝ : 𝔼 ≃L[ℝ] 𝔼) : 𝔼 →L[ℝ] 𝔼).toLinearMap) = _
  rw [LinearMap.det_comp, hn, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
  norm_num

namespace Cobordism.Skeleton

variable {W : Cobordism.{u} 1} {Γ : W.Skeleton} {π : Type*} [Group π]

/-- At an interior vertex whose only incoming oriented edge is `ε` (a dead end), condition (ii)
forces `g_ε = 1`.
Catalogue: qt-def-system-on-a-skeleton-and-homotopy-of-systems-sanity-1. -/
theorem PiSystem.toFun_eq_one_of_tgt_unique (g : Γ.PiSystem π) (u : cell Γ.carrier 0)
    (hu : map 0 u ![] ∉ W.boundary) (ε : OrientedEdge Γ.carrier)
    (hε : ∀ ε' : OrientedEdge Γ.carrier, (ε'.tgt : W.W) = map 0 u ![] ↔ ε' = ε) :
    g.toFun ε = 1 := by
  obtain ⟨w, ⟨hnd, hmem, -⟩, hprod⟩ := g.prod_vertex u hu
  have hw : w = List.replicate w.length ε :=
    List.eq_replicate_iff.2 ⟨rfl, fun b hb => (hε b).1 ((hmem b).1 hb)⟩
  have hpos : 0 < w.length := List.length_pos_of_mem ((hmem ε).2 ((hε ε).2 rfl))
  have hle : w.length ≤ 1 := by
    rw [hw] at hnd
    exact List.nodup_replicate.1 hnd
  rw [hw, show w.length = 1 by omega] at hprod
  simpa using hprod

/-- Homotopy of π-systems on a skeleton is transitive (gauge functions multiply pointwise).
Catalogue: qt-def-system-on-a-skeleton-and-homotopy-of-systems-sanity-2. -/
theorem PiSystem.IsHomotopic.trans {g g' g'' : Γ.PiSystem π} (h₁ : g.IsHomotopic g')
    (h₂ : g'.IsHomotopic g'') : g.IsHomotopic g'' := by
  unfold PiSystem.IsHomotopic PiSystem.IsGaugeTransform at *
  obtain ⟨γ₁, hT, hb₁, he₁⟩ := h₁
  obtain ⟨γ₂, -, hb₂, he₂⟩ := h₂
  refine ⟨fun U => γ₂ U * γ₁ U, hT, fun y hy => by simp only [hb₁ y hy, hb₂ y hy, one_mul], ?_⟩
  intro ε U V hs
  rw [he₂ ε U V hs, he₁ ε U V hs]
  simp only [mul_inv_rev, mul_assoc]

/-- If every component of `W \ Γ` contains a base point of `∂W`, homotopic π-systems agree on
every edge with sides.
Catalogue: qt-def-system-on-a-skeleton-and-homotopy-of-systems-sanity-3. -/
theorem PiSystem.IsHomotopic.toFun_eq_of_basepoints
    (hb : ∀ U : ConnectedComponents ↥Γ.carrierᶜ, ∃ y : ↥Γ.carrierᶜ,
      (y : W.W) ∈ W.boundaryBasepoints ∧ ConnectedComponents.mk y = U)
    {g g' : Γ.PiSystem π} (h : g.IsHomotopic g') {ε : OrientedEdge Γ.carrier}
    {U V : ConnectedComponents ↥Γ.carrierᶜ} (hs : Γ.IsSides ε U V) : g'.toFun ε = g.toFun ε := by
  unfold PiSystem.IsHomotopic PiSystem.IsGaugeTransform at h
  obtain ⟨γ, -, hγb, hγe⟩ := h
  have hγ : ∀ U, γ U = 1 := fun U => by
    obtain ⟨y, hy, rfl⟩ := hb U
    exact hγb y hy
  rw [hγe ε U V hs, hγ U, hγ V, one_mul, inv_one, mul_one]

/-- A homotopy move at `U` does not change `g` on an edge neither of whose sides is `U`.
Catalogue: qt-def-system-on-a-skeleton-and-homotopy-of-systems-sanity-4. -/
theorem PiSystem.IsHomotopyMove.toFun_eq {U V V' : ConnectedComponents ↥Γ.carrierᶜ}
    {g g' : Γ.PiSystem π} (h : g.IsHomotopyMove U g') {ε : OrientedEdge Γ.carrier}
    (hs : Γ.IsSides ε V V') (hV : V ≠ U) (hV' : V' ≠ U) : g'.toFun ε = g.toFun ε := by
  unfold PiSystem.IsHomotopyMove PiSystem.IsGaugeTransform at h
  obtain ⟨γ, hγ, -, -, hγe⟩ := h
  rw [hγe ε V V' hs, hγ V hV, hγ V' hV', one_mul, inv_one, mul_one]

/-- The midpoint of the unit interval. -/
def midI : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The reversed edge is traversed at the reflected time. -/
theorem path_rev_apply (ε : OrientedEdge Γ.carrier) (s : unitInterval) :
    (ε.rev.path s : W.W) = ε.path (unitInterval.symm s) := by
  rcases ε with ⟨e, _ | _⟩
  · change (edgeTraversal e) s = (edgeTraversal e).symm (unitInterval.symm s)
    rw [Path.symm_apply, Function.comp_apply, unitInterval.symm_symm]
  · change (edgeTraversal e).symm s = (edgeTraversal e) (unitInterval.symm s)
    rfl

/-- The traversal of an oriented edge through the characteristic map of its edge. -/
theorem path_eq_map (ε : OrientedEdge Γ.carrier) (t : unitInterval) :
    (ε.path t : W.W) = map 1 ε.1 (fun _ => if ε.2 then 2 * (t : ℝ) - 1 else 1 - 2 * (t : ℝ)) := by
  rcases ε with ⟨e, _ | _⟩
  · change map 1 e (fun _ => 2 * ((unitInterval.symm t : unitInterval) : ℝ) - 1) = _
    simp only [unitInterval.coe_symm_eq, Bool.false_eq_true, ite_false]
    congr 1; funext; ring
  · rfl

/-- Every oriented edge passes through the centre of its edge at time `1/2`. -/
theorem path_midI (ε : OrientedEdge Γ.carrier) : (ε.path midI : W.W) = map 1 ε.1 0 := by
  rw [path_eq_map]
  congr 1; funext; simp [midI]

/-- At times `0` and `1` an oriented edge is at a vertex. -/
theorem path_mem_vertices_of_not_mem_Ioo (ε : OrientedEdge Γ.carrier) (t : unitInterval)
    (ht : ¬ (0 < t ∧ t < 1)) : (ε.path t : W.W) ∈ vertices Γ.carrier := by
  rcases eq_or_lt_of_le t.2.1 with h | h
  · have : t = 0 := Subtype.ext h.symm
    subst this; rw [Path.source]; exact ε.src.2
  · have h1 : t = 1 := by
      by_contra h1
      exact ht ⟨h, lt_of_le_of_ne (unitInterval.le_one t) h1⟩
    subst h1; rw [Path.target]; exact ε.tgt.2

/-- At times in `(0, 1)` an oriented edge is in its open edge. -/
theorem path_mem_openCell (ε : OrientedEdge Γ.carrier) (t : unitInterval) (h0 : 0 < t)
    (h1 : t < 1) : (ε.path t : W.W) ∈ openCell 1 ε.1 := by
  rw [path_eq_map]
  refine ⟨_, ?_, rfl⟩
  have h0' : (0 : ℝ) < t := h0
  have h1' : (t : ℝ) < 1 := h1
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
  intro
  split_ifs <;> rw [Real.norm_eq_abs, abs_lt] <;> constructor <;> linarith

/-- The traversal of an oriented edge is injective on `(0, 1)`. -/
theorem path_injOn (ε : OrientedEdge Γ.carrier) {t t' : unitInterval} (h0 : 0 < t) (h1 : t < 1)
    (h0' : 0 < t') (h1' : t' < 1) (h : (ε.path t : W.W) = ε.path t') : t = t' := by
  rw [path_eq_map, path_eq_map] at h
  have hb : ∀ s : unitInterval, 0 < s → s < 1 →
      (fun _ : Fin 1 => if ε.2 then 2 * (s : ℝ) - 1 else 1 - 2 * (s : ℝ)) ∈
        (map 1 ε.1).source := by
    intro s hs0 hs1
    rw [RelCWComplex.source_eq, mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    have hs0' : (0 : ℝ) < s := hs0
    have hs1' : (s : ℝ) < 1 := hs1
    intro
    split_ifs <;> rw [Real.norm_eq_abs, abs_lt] <;> constructor <;> linarith
  have := congrFun ((map 1 ε.1).injOn (hb t h0 h1) (hb t' h0' h1') h) 0
  apply Subtype.ext
  split_ifs at this <;> linarith

/-- Every interior vertex of a skeleton admits a clockwise vertex word, given an oriented chart at
it: the last entry points of the incoming edges into a small disc, sorted by decreasing argument.
Catalogue: qt-def-system-on-a-skeleton-and-homotopy-of-systems-sanity-5. -/
theorem exists_isVertexWord (u : cell Γ.carrier 0)
    (hu : ∃ ψ : C(EuclideanSpace ℝ (Fin (1 + 1)), W.W),
      IsOrientedChart (𝓡∂ (1 + 1)) W.orientation 1 ψ ∧ ψ 0 = map 0 u ![]) :
    ∃ w, Γ.IsVertexWord u w := by
  classical
  obtain ⟨ψ, hψ, h0⟩ := hu
  have : Finite (cell Γ.carrier 1) := RelCWComplex.FiniteType.finite_cell 1
  have : Finite (cell Γ.carrier 0) := RelCWComplex.FiniteType.finite_cell 0
  let : Fintype (OrientedEdge Γ.carrier) := Fintype.ofFinite _
  let K : Set W.W := range (fun e : cell Γ.carrier 1 => map 1 e 0) ∪
    (vertices Γ.carrier \ {map 0 u ![]})
  have hvfin : (vertices Γ.carrier).Finite := by
    unfold vertices
    refine finite_iUnion fun v => ?_
    rw [RelCWComplex.closedCell_zero_eq_singleton]
    exact finite_singleton _
  have hKfin : K.Finite := (finite_range _).union hvfin.sdiff
  have hu0 : (map 0 u ![] : W.W) ∈ openCell 0 u :=
    ⟨![], by simp, rfl⟩
  have hpK : (map 0 u ![] : W.W) ∉ K := by
    rintro (⟨e, he⟩ | ⟨-, hne⟩)
    · have hd := RelCWComplex.disjoint_openCell_of_ne (C := Γ.carrier) (D := ∅)
        (n := 1) (m := 0) (i := e) (j := u) (by simp)
      refine hd.ne_of_mem ?_ hu0 he
      exact ⟨0, by simp, rfl⟩
    · exact hne rfl
  have hopen : IsOpen (ψ ⁻¹' Kᶜ) := hKfin.isClosed.isOpen_compl.preimage ψ.continuous
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 (by simpa [h0] using hpK)
  set r := δ / 2 with hr_def
  have hr : 0 < r := by positivity
  have hcl : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (1 + 1))) r, ψ y ∉ K :=
    fun y hy => hball (Metric.closedBall_subset_ball (by linarith) hy)
  have hballK : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (1 + 1))) r, ψ y ∉ K :=
    fun y hy => hcl y (Metric.ball_subset_closedBall hy)
  have hmidK : ∀ ε : OrientedEdge Γ.carrier, (ε.path midI : W.W) ∈ K :=
    fun ε => Or.inl ⟨ε.1, (path_midI ε).symm⟩
  have hOpenB : IsOpen (ψ '' Metric.ball (0 : EuclideanSpace ℝ (Fin (1 + 1))) r) :=
    hψ.1.isOpenMap _ Metric.isOpen_ball
  have hClB : IsClosed (ψ '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin (1 + 1))) r) :=
    ((isCompact_closedBall _ _).image ψ.continuous).isClosed
  have hexit : ∀ ε : {ε : OrientedEdge Γ.carrier // (ε.tgt : W.W) = map 0 u ![]},
      ∃ (t : unitInterval) (α : ℝ), α ∈ Ioc (-Real.pi) Real.pi ∧
        (ε.1.path t : W.W) = ψ (cpx ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) ∧
        ∀ s, t < s → (ε.1.path s : W.W) ∈ ψ '' Metric.ball 0 r := by
    rintro ⟨ε, hε⟩
    let A : Set unitInterval := {t | (ε.path t : W.W) ∉ ψ '' Metric.ball 0 r}
    have hA : IsClosed A := (hOpenB.preimage ε.path.continuous).isClosed_compl
    have hmid : midI ∈ A := by
      rintro ⟨y, hy, hy'⟩
      exact hballK y hy (hy' ▸ hmidK ε)
    obtain ⟨τ, hτA, hτmax⟩ := hA.isCompact.exists_isGreatest ⟨midI, hmid⟩
    have htail : ∀ s, τ < s → (ε.path s : W.W) ∈ ψ '' Metric.ball 0 r := by
      intro s hs
      by_contra hns
      exact absurd (hτmax hns) (not_le.2 hs)
    have hτ1 : τ < 1 := by
      refine lt_of_le_of_ne (unitInterval.le_one τ) fun h => hτA ?_
      rw [h, Path.target, hε, ← h0]
      exact ⟨0, Metric.mem_ball_self hr, rfl⟩
    have hτC : (ε.path τ : W.W) ∈ ψ '' Metric.closedBall 0 r := by
      by_contra hn
      have hO : IsOpen (ε.path ⁻¹' (ψ '' Metric.closedBall 0 r)ᶜ) :=
        hClB.isOpen_compl.preimage ε.path.continuous
      obtain ⟨η, hη, hηO⟩ := Metric.isOpen_iff.1 hO τ hn
      have hτ1' : (τ : ℝ) < 1 := hτ1
      let s : unitInterval := ⟨min ((τ : ℝ) + η / 2) 1, le_trans τ.2.1
        (le_min (by linarith) (by linarith)), min_le_right _ _⟩
      have hs : τ < s := by
        change (τ : ℝ) < min ((τ : ℝ) + η / 2) 1
        exact lt_min (by linarith) hτ1'
      have hsO : s ∈ Metric.ball τ η := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        change |min ((τ : ℝ) + η / 2) 1 - τ| < η
        rw [abs_lt]
        constructor
        · have := lt_min (show (τ : ℝ) < τ + η / 2 by linarith) hτ1'
          linarith
        · have := min_le_left ((τ : ℝ) + η / 2) 1
          linarith
      obtain ⟨y, hy, hy'⟩ := htail s hs
      exact hηO hsO ⟨y, Metric.ball_subset_closedBall hy, hy'⟩
    obtain ⟨y, hy, hy'⟩ := hτC
    have hyr : ‖y‖ = r := by
      refine le_antisymm (mem_closedBall_zero_iff.1 hy) (not_lt.1 fun hlt => hτA ?_)
      exact ⟨y, mem_ball_zero_iff.2 hlt, hy'⟩
    refine ⟨τ, Complex.arg ((cpx).symm y), ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩,
      ?_, htail⟩
    rw [← hy']
    congr 1
    have hz : ‖(cpx).symm y‖ = r := by rw [LinearIsometryEquiv.norm_map, hyr]
    rw [← hz, Complex.norm_mul_exp_arg_mul_I, LinearIsometryEquiv.apply_symm_apply]
  choose τf αf hαf hτf htf using hexit
  let α : OrientedEdge Γ.carrier → ℝ := fun ε =>
    if h : (ε.tgt : W.W) = map 0 u ![] then αf ⟨ε, h⟩ else 0
  have hinj : ∀ ε ε' : OrientedEdge Γ.carrier, (ε.tgt : W.W) = map 0 u ![] →
      (ε'.tgt : W.W) = map 0 u ![] → α ε = α ε' → ε = ε' := by
    intro ε ε' hε hε' hα
    simp only [α, dif_pos hε, dif_pos hε'] at hα
    set x : W.W := ψ (cpx ((r : ℂ) * Complex.exp ((αf ⟨ε, hε⟩ : ℂ) * Complex.I))) with hx
    have hnx : ‖cpx ((r : ℂ) * Complex.exp ((αf ⟨ε, hε⟩ : ℂ) * Complex.I))‖ = r := by
      rw [LinearIsometryEquiv.norm_map, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    have hxK : x ∉ K := hcl _ (mem_closedBall_zero_iff.2 hnx.le)
    have hxp : x ≠ map 0 u ![] := by
      intro h
      have := hψ.1.injective (h.trans h0.symm)
      rw [this, norm_zero] at hnx
      exact hr.ne hnx
    have hxv : x ∉ vertices Γ.carrier := fun h => hxK (Or.inr ⟨h, hxp⟩)
    have h1 : (ε.path (τf ⟨ε, hε⟩) : W.W) = x := hτf ⟨ε, hε⟩
    have h2 : (ε'.path (τf ⟨ε', hε'⟩) : W.W) = x := by rw [hτf ⟨ε', hε'⟩, ← hα]
    have hI1 : 0 < τf ⟨ε, hε⟩ ∧ τf ⟨ε, hε⟩ < 1 := by
      by_contra h
      exact hxv (h1 ▸ path_mem_vertices_of_not_mem_Ioo ε _ h)
    have hI2 : 0 < τf ⟨ε', hε'⟩ ∧ τf ⟨ε', hε'⟩ < 1 := by
      by_contra h
      exact hxv (h2 ▸ path_mem_vertices_of_not_mem_Ioo ε' _ h)
    have he : ε.1 = ε'.1 := by
      have := RelCWComplex.eq_of_not_disjoint_openCell (C := Γ.carrier) (D := ∅)
        (Set.not_disjoint_iff.2 ⟨x, h1 ▸ path_mem_openCell ε _ hI1.1 hI1.2,
          h2 ▸ path_mem_openCell ε' _ hI2.1 hI2.2⟩)
      exact eq_of_heq (Sigma.mk.inj_iff.1 this).2
    by_cases hb : ε.2 = ε'.2
    · exact Prod.ext he hb
    exfalso
    have hrev : ε' = ε.rev := Prod.ext he.symm (by
      simp only [OrientedEdge.rev]; cases h : ε.2 <;> cases h' : ε'.2 <;> simp_all)
    subst hrev
    set τ := τf ⟨ε, hε⟩
    set τ' := τf ⟨ε.rev, hε'⟩
    rw [path_rev_apply] at h2
    have hσ : unitInterval.symm τ' = τ := by
      refine path_injOn ε ?_ ?_ hI1.1 hI1.2 (h2.trans h1.symm)
      · change (0 : ℝ) < 1 - τ'; linarith [(show (τ' : ℝ) < 1 from hI2.2)]
      · change 1 - (τ' : ℝ) < 1; linarith [(show (0 : ℝ) < τ' from hI2.1)]
    have hm := hmidK ε
    rcases lt_trichotomy τ midI with hlt | heq | hgt
    · obtain ⟨y, hy, hy'⟩ := htf ⟨ε, hε⟩ midI hlt
      exact hballK y hy (hy' ▸ hm)
    · rw [← heq, h1] at hm
      exact hxK hm
    · have : τ' < unitInterval.symm midI := by
        rw [← hσ] at hgt
        change (midI : ℝ) < 1 - τ' at hgt
        change (τ' : ℝ) < 1 - (midI : ℝ)
        linarith
      obtain ⟨y, hy, hy'⟩ := htf ⟨ε.rev, hε'⟩ _ this
      rw [path_rev_apply, unitInterval.symm_symm] at hy'
      exact hballK y hy (hy' ▸ hm)
  let S : Finset (OrientedEdge Γ.carrier) :=
    Finset.univ.filter fun ε => (ε.tgt : W.W) = map 0 u ![]
  let le : OrientedEdge Γ.carrier → OrientedEdge Γ.carrier → Bool := fun a b => decide (α b ≤ α a)
  let w := S.toList.mergeSort le
  have hperm : w.Perm S.toList := List.mergeSort_perm _ _
  have hsorted : w.Pairwise fun a b => le a b := List.pairwise_mergeSort
    (fun a b c hab hbc => by simp only [le, decide_eq_true_eq] at *; linarith)
    (fun a b => by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) _
  have hnd : w.Nodup := hperm.nodup_iff.2 S.nodup_toList
  have hmem : ∀ ε, ε ∈ w ↔ (ε.tgt : W.W) = map 0 u ![] := by
    intro ε; rw [hperm.mem_iff, Finset.mem_toList]; simp [S]
  have hstrict : w.Pairwise fun a b => α b < α a := by
    refine (hsorted.and hnd).imp_of_mem fun {a b} ha hb hab => ?_
    simp only [le, decide_eq_true_eq] at hab
    exact lt_of_le_of_ne hab.1 fun h =>
      hab.2 (hinj a b ((hmem a).1 ha) ((hmem b).1 hb) h.symm)
  refine ⟨w, hnd, hmem, ψ, fun k => α (w.get k), r, hψ, h0, fun k l hkl => ?_,
    fun k l => ?_, hr, fun k => ?_⟩
  · exact List.pairwise_iff_get.1 hstrict k l hkl
  · have hk := (hmem _).1 (List.get_mem w k)
    have hl := (hmem _).1 (List.get_mem w l)
    have h1 := (hαf ⟨_, hk⟩).2
    have h2 := (hαf ⟨_, hl⟩).1
    simp only [α, dif_pos hk, dif_pos hl]
    linarith
  · have hk := (hmem _).1 (List.get_mem w k)
    refine ⟨τf ⟨_, hk⟩, ?_, htf ⟨_, hk⟩⟩
    simp only [α, dif_pos hk]
    exact hτf ⟨_, hk⟩

/-- Every skeleton carries a π-system (the trivial one), given oriented charts at the interior
points of `W`, as every oriented surface has.
Catalogue: qt-def-system-on-a-skeleton-and-homotopy-of-systems-sanity-6. -/
theorem nonempty_piSystem
    (hψ : ∀ p ∉ W.boundary, ∃ ψ : C(EuclideanSpace ℝ (Fin (1 + 1)), W.W),
      IsOrientedChart (𝓡∂ (1 + 1)) W.orientation 1 ψ ∧ ψ 0 = p) :
    Nonempty (Γ.PiSystem π) := by
  refine ⟨⟨⟨fun _ => 1, fun _ => by simp, fun _ w _ => by simp⟩, fun u hu => ?_⟩⟩
  obtain ⟨w, hw⟩ := exists_isVertexWord u (hψ _ hu)
  exact ⟨w, hw, by simp⟩

/-- Precomposing an `ε`-oriented chart with `conjPlane` gives a `-ε`-oriented one. -/
theorem isOrientedChart_comp_conjPlane {ψ : C(EuclideanSpace ℝ (Fin (1 + 1)), W.W)} {ε : ℤˣ}
    (hψ : IsOrientedChart (𝓡∂ (1 + 1)) W.orientation ε ψ) :
    IsOrientedChart (𝓡∂ (1 + 1)) W.orientation (-ε)
      (ψ.comp ⟨conjPlane, conjPlane.continuous⟩) := by
  refine ⟨hψ.1.comp conjPlane.toHomeomorph.isOpenEmbedding, fun v => ?_⟩
  have h := hψ.2 (conjPlane v)
  have hd : MDifferentiableAt 𝓘(ℝ, 𝔼) (𝓡∂ (1 + 1)) ψ (conjPlane v) := by
    by_contra hnd
    have h0 : (show 𝔼 →L[ℝ] 𝔼 from mfderiv 𝓘(ℝ, 𝔼) (𝓡∂ (1 + 1)) ψ (conjPlane v)) = 0 :=
      mfderiv_zero_of_not_mdifferentiableAt hnd
    rw [h0, ContinuousLinearMap.toLinearMap_zero,
      LinearMap.det_zero' (EuclideanSpace.basisFun (Fin (1 + 1)) ℝ).toBasis, mul_zero] at h
    exact lt_irrefl _ h
  have hc : ⇑(ψ.comp ⟨conjPlane, conjPlane.continuous⟩) = ψ ∘ conjPlane := rfl
  rw [hc, mfderiv_comp v hd conjPlane.mdifferentiableAt, conjPlane.mfderiv_eq]
  have key := det_comp_conjPlane (mfderiv 𝓘(ℝ, 𝔼) (𝓡∂ (1 + 1)) ψ (conjPlane v))
  have goal : 0 < (((-ε * W.orientation.sign (ψ (conjPlane v)) : ℤˣ) : ℤ) : ℝ) *
      -LinearMap.det (show 𝔼 →L[ℝ] 𝔼 from
        mfderiv 𝓘(ℝ, 𝔼) (𝓡∂ (1 + 1)) ψ (conjPlane v)).toLinearMap := by
    push_cast at h ⊢
    nlinarith [h]
  convert goal using 2
  · rfl
  · exact key

/-- An edge chart precomposed with complex conjugation is an edge chart. -/
theorem IsEdgeChart.comp_conj {φ : ℂ → W.W} (h : Γ.IsEdgeChart φ) :
    Γ.IsEdgeChart (φ ∘ starRingEnd ℂ) := by
  obtain ⟨h₁, h₂, ⟨e, h₃⟩, h₄⟩ := h
  have hS : starRingEnd ℂ '' ((↑) '' Icc (-1 : ℝ) 1) = (↑) '' Icc (-1 : ℝ) 1 := by
    rw [Set.image_image]; simp only [Complex.conj_ofReal]
  have hB : starRingEnd ℂ '' Metric.closedBall 0 1 = Metric.closedBall 0 1 := by
    ext z
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hz
      exact ⟨starRingEnd ℂ z, by simpa using hz, by simp⟩
  refine ⟨h₁.comp (f := starRingEnd ℂ) Complex.conjLIE.toHomeomorph.isOpenEmbedding, ?_,
    ⟨e, ?_⟩, ?_⟩
  · rwa [Set.range_comp,
      (Function.Involutive.surjective (f := starRingEnd ℂ) Complex.conj_conj).range_eq,
      Set.image_univ]
  · rwa [Set.image_comp, hS]
  · rwa [Set.image_comp, Set.image_comp, hS, hB]

/-- The sides of an edge read in an orientation reversing chart: there the right side `U` contains
`χ(i/2)` and the left side `V` contains `χ(-i/2)`.
Catalogue: qt-def-system-on-a-skeleton-and-homotopy-of-systems-sanity-8. -/
theorem IsSides.exists_reversing {ε : OrientedEdge Γ.carrier}
    {U V : ConnectedComponents ↥Γ.carrierᶜ} (h : Γ.IsSides ε U V) :
    ∃ (χ : C(𝔼, W.W)) (s t : unitInterval),
      IsOrientedChart (𝓡∂ (1 + 1)) W.orientation (-1) χ ∧ Γ.IsEdgeChart (χ ∘ cpx) ∧ s < t ∧
      ε.path s = χ (cpx (-1)) ∧ ε.path t = χ (cpx 1) ∧ ∀ y : ↥Γ.carrierᶜ,
        ((y : W.W) = χ (cpx (Complex.I / 2)) → U = ConnectedComponents.mk y) ∧
        ((y : W.W) = χ (cpx (-Complex.I / 2)) → V = ConnectedComponents.mk y) := by
  obtain ⟨ψ, s, t, hψ, hE, hst, hs, ht, hUV⟩ := h
  have hχ : ∀ z, (ψ.comp ⟨conjPlane, conjPlane.continuous⟩) (cpx z) = ψ (cpx (starRingEnd ℂ z)) :=
    fun z => congrArg ψ (conjPlane_cpx z)
  refine ⟨ψ.comp ⟨conjPlane, conjPlane.continuous⟩, s, t, isOrientedChart_comp_conjPlane hψ,
    ?_, hst, ?_, ?_, fun y => ⟨fun hy => (hUV y).1 ?_, fun hy => (hUV y).2 ?_⟩⟩
  · have : (ψ.comp ⟨conjPlane, conjPlane.continuous⟩) ∘ cpx = (ψ ∘ cpx) ∘ starRingEnd ℂ :=
      funext hχ
    rw [this]
    exact hE.comp_conj
  · rw [hχ, hs]; simp
  · rw [hχ, ht]; simp
  · rw [hy, hχ]; simp [neg_div, map_ofNat]
  · rw [hy, hχ]; simp [neg_div, map_ofNat]

/-- A vertex word read in an orientation reversing chart at its vertex: there the last entry
arguments strictly increase (the word is counterclockwise against the reversed orientation).
Catalogue: qt-def-system-on-a-skeleton-and-homotopy-of-systems-sanity-7. -/
theorem IsVertexWord.exists_reversing {u : cell Γ.carrier 0} {w : List (OrientedEdge Γ.carrier)}
    (h : Γ.IsVertexWord u w) :
    ∃ (χ : C(𝔼, W.W)) (θ : Fin w.length → ℝ) (r : ℝ),
      IsOrientedChart (𝓡∂ (1 + 1)) W.orientation (-1) χ ∧ χ 0 = map 0 u ![] ∧ StrictMono θ ∧
      (∀ k l, θ k < θ l + 2 * Real.pi) ∧ 0 < r ∧ ∀ k, ∃ t : unitInterval,
        (w.get k).path t = χ (cpx ((r : ℂ) * Complex.exp ((θ k : ℂ) * Complex.I))) ∧
        ∀ s, t < s → (w.get k).path s ∈ χ '' Metric.ball 0 r := by
  obtain ⟨-, -, ψ, θ, r, hψ, h0, hθ, hturn, hr, hk⟩ := h
  refine ⟨ψ.comp ⟨conjPlane, conjPlane.continuous⟩, fun k => -θ k, r,
    isOrientedChart_comp_conjPlane hψ, ?_, hθ.neg, fun k l => by linarith [hturn l k], hr,
    fun k => ?_⟩
  · simpa using h0
  obtain ⟨t, ht, hs⟩ := hk k
  refine ⟨t, ?_, fun s hts => ?_⟩
  · rw [ht]
    change _ = ψ (conjPlane _)
    rw [conjPlane_cpx, show (starRingEnd ℂ) ((r : ℂ) * Complex.exp ((-θ k : ℝ) * Complex.I)) =
      (r : ℂ) * Complex.exp ((θ k : ℂ) * Complex.I) by
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; simp]
  · obtain ⟨y, hy, hy'⟩ := hs s hts
    refine ⟨conjPlane y, by simpa [norm_conjPlane] using hy, ?_⟩
    change ψ (conjPlane (conjPlane y)) = _
    rw [conjPlane_conjPlane, hy']

/-- Precomposing an `ε`-oriented chart with `-1`, a rotation by `π`, gives an `ε`-oriented one. -/
theorem isOrientedChart_comp_neg {ψ : C(𝔼, W.W)} {ε : ℤˣ}
    (hψ : IsOrientedChart (𝓡∂ (1 + 1)) W.orientation ε ψ) :
    IsOrientedChart (𝓡∂ (1 + 1)) W.orientation ε
      (ψ.comp ⟨ContinuousLinearEquiv.neg ℝ, (ContinuousLinearEquiv.neg ℝ).continuous⟩) := by
  refine ⟨hψ.1.comp (ContinuousLinearEquiv.neg ℝ : 𝔼 ≃L[ℝ] 𝔼).toHomeomorph.isOpenEmbedding,
    fun v => ?_⟩
  have h := hψ.2 (-v)
  have hd : MDifferentiableAt 𝓘(ℝ, 𝔼) (𝓡∂ (1 + 1)) ψ (-v) := by
    by_contra hnd
    have h0 : (show 𝔼 →L[ℝ] 𝔼 from mfderiv 𝓘(ℝ, 𝔼) (𝓡∂ (1 + 1)) ψ (-v)) = 0 :=
      mfderiv_zero_of_not_mdifferentiableAt hnd
    rw [h0, ContinuousLinearMap.toLinearMap_zero,
      LinearMap.det_zero' (EuclideanSpace.basisFun (Fin (1 + 1)) ℝ).toBasis, mul_zero] at h
    exact lt_irrefl _ h
  have hc : ⇑(ψ.comp ⟨ContinuousLinearEquiv.neg ℝ, (ContinuousLinearEquiv.neg ℝ).continuous⟩) =
      ψ ∘ (ContinuousLinearEquiv.neg ℝ : 𝔼 ≃L[ℝ] 𝔼) := rfl
  rw [hc, mfderiv_comp v (by simpa using hd) (ContinuousLinearEquiv.neg ℝ).mdifferentiableAt,
    (ContinuousLinearEquiv.neg ℝ).mfderiv_eq]
  have key := det_comp_neg (mfderiv 𝓘(ℝ, 𝔼) (𝓡∂ (1 + 1)) ψ (-v))
  convert h using 2
  all_goals first | rfl | exact key

/-- An edge chart precomposed with `-1` is an edge chart. -/
theorem IsEdgeChart.comp_neg {φ : ℂ → W.W} (h : Γ.IsEdgeChart φ) : Γ.IsEdgeChart (φ ∘ Neg.neg) := by
  obtain ⟨h₁, h₂, ⟨e, h₃⟩, h₄⟩ := h
  have hS : Neg.neg '' ((↑) '' Icc (-1 : ℝ) 1 : Set ℂ) = (↑) '' Icc (-1 : ℝ) 1 := by
    ext z
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨-r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, by push_cast; ring⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨((-r : ℝ) : ℂ), ⟨-r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, rfl⟩,
        by push_cast; ring⟩
  have hB : Neg.neg '' Metric.closedBall (0 : ℂ) 1 = Metric.closedBall 0 1 := by
    ext z
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hz
      exact ⟨-z, by simpa using hz, neg_neg z⟩
  refine ⟨h₁.comp (Homeomorph.neg ℂ).isOpenEmbedding, ?_, ⟨e, ?_⟩, ?_⟩
  · rwa [Set.range_comp, neg_surjective.range_eq, Set.image_univ]
  · rwa [Set.image_comp, hS]
  · rwa [Set.image_comp, Set.image_comp, hS, hB]

/-- Each traversal of an edge passes every point of the open edge at a time in `(0, 1)`. -/
theorem exists_path_eq_of_mem_openCell (ε : OrientedEdge Γ.carrier) {p : W.W}
    (hp : p ∈ openCell 1 ε.1) : ∃ t : unitInterval, 0 < t ∧ t < 1 ∧ (ε.path t : W.W) = p := by
  obtain ⟨y, hy, rfl⟩ := hp
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos] at hy
  have h0 := hy 0
  rw [Real.norm_eq_abs, abs_lt] at h0
  obtain ⟨e, _ | _⟩ := ε
  · refine ⟨⟨(1 - y 0) / 2, by linarith, by linarith⟩, ?_, ?_, ?_⟩
    · change (0 : ℝ) < (1 - y 0) / 2; linarith
    · change (1 - y 0) / 2 < (1 : ℝ); linarith
    · rw [path_eq_map]
      congr 1
      funext i
      rw [Subsingleton.elim i 0]
      simp only [Bool.false_eq_true, ite_false]
      ring
  · refine ⟨⟨(y 0 + 1) / 2, by linarith, by linarith⟩, ?_, ?_, ?_⟩
    · change (0 : ℝ) < (y 0 + 1) / 2; linarith
    · change (y 0 + 1) / 2 < (1 : ℝ); linarith
    · rw [path_eq_map]
      congr 1
      funext i
      rw [Subsingleton.elim i 0]
      simp only [ite_true]
      ring

/-- An oriented chart along `ε`, with `ψ ∘ cpx` an edge chart whose diameter `ε` runs from `ψ(-1)`
to `ψ(1)`, gives `ε` sides: the components of `ψ(-i/2)` and `ψ(i/2)`. -/
theorem exists_isSides_of_chart {ε : OrientedEdge Γ.carrier} {ψ : C(𝔼, W.W)}
    {s t : unitInterval} (hψ : IsOrientedChart (𝓡∂ (1 + 1)) W.orientation 1 ψ)
    (hE : Γ.IsEdgeChart (ψ ∘ cpx)) (hst : s < t) (hs : ε.path s = ψ (cpx (-1)))
    (ht : ε.path t = ψ (cpx 1)) : ∃ U V, Γ.IsSides ε U V := by
  have hoff : ∀ z : ℂ, z.im ≠ 0 → ‖z‖ ≤ 1 → ψ (cpx z) ∉ Γ.carrier := by
    intro z hz hn hmem
    have hz' : ψ (cpx z) ∈ Γ.carrier ∩ (ψ ∘ cpx) '' Metric.closedBall 0 1 :=
      ⟨hmem, z, mem_closedBall_zero_iff.2 hn, rfl⟩
    rw [hE.2.2.2] at hz'
    obtain ⟨_, ⟨r, -, rfl⟩, hr⟩ := hz'
    apply hz
    rw [← hE.1.injective hr, Complex.ofReal_im]
  have hI : ‖Complex.I / 2‖ ≤ 1 := by rw [norm_div, Complex.norm_I]; norm_num
  refine ⟨ConnectedComponents.mk ⟨ψ (cpx (-Complex.I / 2)), hoff _ (by simp)
      (by rwa [neg_div, norm_neg])⟩,
    ConnectedComponents.mk ⟨ψ (cpx (Complex.I / 2)), hoff _ (by simp) hI⟩,
    ψ, s, t, hψ, hE, hst, hs, ht, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · exact congrArg ConnectedComponents.mk (Subtype.ext hy.symm)
  · exact congrArg ConnectedComponents.mk (Subtype.ext hy.symm)

/-- Every oriented edge of a tame skeleton has sides: components `U`, `V` of `W \ Γ` right and
left of it, so the gauge law of a homotopy binds every oriented edge.
Catalogue: qt-def-system-on-a-skeleton-and-homotopy-of-systems-sanity-9. -/
theorem IsTame.exists_isSides (hΓ : Γ.IsTame) (ε : OrientedEdge Γ.carrier) :
    ∃ U V, Γ.IsSides ε U V := by
  have hc : (map 1 ε.1 0 : W.W) ∈ openCell 1 ε.1 := ⟨0, by simp, rfl⟩
  obtain ⟨ψ, hψ, hE, h0⟩ := hΓ ε.1 _ hc
  obtain ⟨e, he⟩ := hE.2.2.1
  have hee : e = ε.1 := by
    have hce : (map 1 ε.1 0 : W.W) ∈ openCell 1 e := by
      rw [← h0]
      exact he ⟨((0 : ℝ) : ℂ), ⟨0, by norm_num, rfl⟩, by simp⟩
    have := RelCWComplex.eq_of_not_disjoint_openCell (C := Γ.carrier) (D := ∅)
      (Set.not_disjoint_iff.2 ⟨_, hce, hc⟩)
    exact eq_of_heq (Sigma.mk.inj_iff.1 this).2
  have hmem : ∀ z : ℝ, z ∈ Icc (-1 : ℝ) 1 → ψ (cpx z) ∈ openCell 1 ε.1 := fun z hz =>
    hee ▸ he ⟨z, ⟨z, hz, rfl⟩, rfl⟩
  obtain ⟨s, -, -, hs⟩ := exists_path_eq_of_mem_openCell ε (hmem (-1) (by norm_num))
  obtain ⟨t, -, -, ht⟩ := exists_path_eq_of_mem_openCell ε (hmem 1 (by norm_num))
  push_cast at hs ht
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact exists_isSides_of_chart hψ hE hst hs ht
  · have := hE.1.injective (hs.symm.trans ht)
    norm_num at this
  · have hχ : ∀ z, (ψ.comp ⟨ContinuousLinearEquiv.neg ℝ, (ContinuousLinearEquiv.neg ℝ).continuous⟩)
        (cpx z) = ψ (cpx (-z)) := fun z => by simp [map_neg]
    refine exists_isSides_of_chart (isOrientedChart_comp_neg hψ) ?_ hts ?_ ?_
    · have : (ψ.comp ⟨ContinuousLinearEquiv.neg ℝ, (ContinuousLinearEquiv.neg ℝ).continuous⟩) ∘
          cpx = (ψ ∘ cpx) ∘ Neg.neg := funext hχ
      rw [this]
      exact hE.comp_neg
    · rw [hχ, ht, neg_neg]
    · rw [hχ, hs]

/-- Non-degeneracy: if every component of `W \ Γ` contains a base point of `∂W`, homotopic
π-systems are equal. The gauge function is then `1`, and the law binds every oriented edge.
Catalogue: qt-def-system-on-a-skeleton-and-homotopy-of-systems-sanity-10. -/
theorem PiSystem.IsHomotopic.toFun_eq_toFun_of_basepoints
    (hb : ∀ U : ConnectedComponents ↥Γ.carrierᶜ, ∃ y : ↥Γ.carrierᶜ,
      (y : W.W) ∈ W.boundaryBasepoints ∧ ConnectedComponents.mk y = U)
    {g g' : Γ.PiSystem π} (h : g.IsHomotopic g') : g'.toFun = g.toFun := by
  obtain ⟨γ, hΓ, -⟩ := id h
  funext ε
  obtain ⟨U, V, hs⟩ := hΓ.exists_isSides ε
  exact h.toFun_eq_of_basepoints hb hs

end Cobordism.Skeleton

section Splitting

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L] {𝒜 : π → Submodule K L}
  {M : XManifold.{u} X x 1}

/-- Every component of a split 1-manifold carries a split point.
Catalogue: qt-def-split-1-dimensional-x-manifold-and-its-module-a-m-sanity-1. -/
theorem XManifold.Splitting.exists_splitPoint (s : M.Splitting) (b : M.basepoints) :
    ∃ p : s.SplitPoint, p.1 = b :=
  ⟨⟨b, ⟨0, s.n_pos b⟩⟩, rfl⟩

/-- A single split circle with one split point carrying `h` has `A(M) ≅ L_h`.
Catalogue: qt-def-split-1-dimensional-x-manifold-and-its-module-a-m-sanity-2. -/
theorem XManifold.Splitting.nonempty_splitModule_equiv_of_single (s : M.Splitting)
    (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π) (b₀ : M.basepoints) (hb : ∀ b, b = b₀)
    (hn : s.n b₀ = 1) :
    Nonempty (s.splitModule 𝒜 φ ≃ₗ[K] 𝒜 (φ (s.label b₀ ⟨0, by omega⟩))) := by
  have : Subsingleton s.SplitPoint := ⟨fun p q => by
    obtain ⟨b, i⟩ := p
    obtain ⟨b', i'⟩ := q
    have hbb : b = b' := (hb b).trans (hb b').symm
    subst hbb
    have hn' : s.n b = 1 := by rw [hb b]; exact hn
    have hi := i.2
    have hi' := i'.2
    have hii : i = i' := Fin.ext (by omega)
    subst hii
    rfl⟩
  exact ⟨PiTensorProduct.subsingletonEquiv (⟨b₀, ⟨0, by omega⟩⟩ : s.SplitPoint)⟩

/-- Degenerate case: for `M = ∅`, `A(M) ≅ K`.
Catalogue: qt-def-split-1-dimensional-x-manifold-and-its-module-a-m-sanity-3. -/
theorem XManifold.Splitting.nonempty_splitModule_equiv_of_isEmpty (s : M.Splitting)
    (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π) (hM : IsEmpty M.M) :
    Nonempty (s.splitModule 𝒜 φ ≃ₗ[K] K) := by
  have : IsEmpty s.SplitPoint := ⟨fun p => hM.elim p.1.1⟩
  exact ⟨PiTensorProduct.isEmptyEquiv s.SplitPoint⟩

/-- In the splitting dual to a trivialization, the edge through a split point, traversed against
its canonical orientation, carries the inverse of the attached element.
Catalogue: qt-def-split-1-dimensional-x-manifold-and-its-module-a-m-sanity-4. -/
theorem XManifold.Trivialization.IsDualSplitting.system_rev [CWComplex (univ : Set M.M)]
    {t : M.Trivialization} {s : M.Splitting} (hd : t.IsDualSplitting s) (p : s.SplitPoint) :
    ∃ e : cell (univ : Set M.M) 1, s.point p.1 p.2 = Topology.CWComplex.map 1 e 0 ∧
      t.system (e, !t.positive e) = (s.label p.1 p.2)⁻¹ := by
  obtain ⟨e, he⟩ := hd
  refine ⟨e p, (he p).1, ?_⟩
  rw [(he p).2]
  exact t.system.map_rev (e p, t.positive (e p))

/-- If the characteristic map of `M` is constant, the ordered product `h₁ ⋯ hₙ` of the labels on
each component is `1`.
Catalogue: qt-def-split-1-dimensional-x-manifold-and-its-module-a-m-sanity-5. -/
theorem XManifold.Splitting.prod_label_eq_one_of_charMap_eq (s : M.Splitting)
    (hc : ∀ m, M.charMap m = x) (b : M.basepoints) : (List.ofFn (s.label b)).prod = 1 := by
  obtain ⟨ℓ, t, -, -, -, -, -, hprod⟩ := s.isSplit b
  rw [hprod]
  have : (ℓ.map M.charMap.continuous).cast (M.charMap_basepoint b b.2).symm
      (M.charMap_basepoint b b.2).symm = Path.refl x := by
    ext t
    simp [hc]
  rw [this]
  rfl

end Splitting

section Extends

variable {W : XSurface.{u} X x} {Γ : W.toCobordism.Skeleton}
  {g : Γ.PiSystem (FundamentalGroup X x)ᵐᵒᵖ} {s₀ : W.xBase₀.Splitting} {s₁ : W.xBase₁.Splitting}

/-- The leg at a split point of `M₀`, directed out of `W`, carries the inverse of its element.
Catalogue: qt-def-g-extends-the-splitting-of-w-sanity-1. -/
theorem Cobordism.Skeleton.PiSystem.Extends.toFun_eq_inv_of_tgt (hE : g.Extends s₀ s₁)
    (p : s₀.SplitPoint) (ε : OrientedEdge Γ.carrier)
    (hε : (ε.tgt : W.W) = W.incl₀ (s₀.point p.1 p.2)) : g.toFun ε = (s₀.label p.1 p.2)⁻¹ := by
  have h := hE.2.1 p ε.rev hε
  rw [g.map_rev] at h
  rw [← h, inv_inv]

/-- The leg at a split point of `M₁`, directed into `W`, carries the inverse of its element.
Catalogue: qt-def-g-extends-the-splitting-of-w-sanity-2. -/
theorem Cobordism.Skeleton.PiSystem.Extends.toFun_eq_inv_of_src (hE : g.Extends s₀ s₁)
    (p : s₁.SplitPoint) (ε : OrientedEdge Γ.carrier)
    (hε : (ε.src : W.W) = W.incl₁ (s₁.point p.1 p.2)) : g.toFun ε = (s₁.label p.1 p.2)⁻¹ := by
  have hrr : ε.rev.rev = ε := Prod.ext rfl (Bool.not_not _)
  have h := hE.2.2 p ε.rev (by rw [OrientedEdge.tgt, hrr]; exact hε)
  rw [g.map_rev] at h
  rw [← h, inv_inv]

/-- Every split point of `M₀` is a foot of `Γ`.
Catalogue: qt-def-g-extends-the-splitting-of-w-sanity-3. -/
theorem Cobordism.Skeleton.PiSystem.Extends.exists_foot (hE : g.Extends s₀ s₁)
    (p : s₀.SplitPoint) : ∃ v, Γ.IsFoot v ∧ map 0 v ![] = W.incl₀ (s₀.point p.1 p.2) := by
  have h : W.incl₀ (s₀.point p.1 p.2) ∈ {y | ∃ v, Γ.IsFoot v ∧ map 0 v ![] = y} := by
    rw [hE.1]
    exact Or.inl ⟨p, rfl⟩
  exact h

/-- Every foot of `Γ` is a split point of `M₀` or of `M₁`.
Catalogue: qt-def-g-extends-the-splitting-of-w-sanity-4. -/
theorem Cobordism.Skeleton.PiSystem.Extends.exists_splitPoint_of_isFoot (hE : g.Extends s₀ s₁)
    {v : cell Γ.carrier 0} (hv : Γ.IsFoot v) :
    (∃ p : s₀.SplitPoint, map 0 v ![] = W.incl₀ (s₀.point p.1 p.2)) ∨
      ∃ p : s₁.SplitPoint, map 0 v ![] = W.incl₁ (s₁.point p.1 p.2) := by
  have h : map 0 v ![] ∈ {y | ∃ v, Γ.IsFoot v ∧ map 0 v ![] = y} := ⟨v, hv, rfl⟩
  rw [hE.1] at h
  rcases h with ⟨p, hp⟩ | ⟨p, hp⟩
  · exact Or.inl ⟨p, hp.symm⟩
  · exact Or.inr ⟨p, hp.symm⟩

/-- Degenerate case: if both bases are empty, `(Γ, g)` extends the (empty) splittings iff `Γ` has
no feet.
Catalogue: qt-def-g-extends-the-splitting-of-w-sanity-5. -/
theorem Cobordism.Skeleton.PiSystem.extends_iff_of_isEmpty (h₀ : IsEmpty W.xBase₀.M)
    (h₁ : IsEmpty W.xBase₁.M) : g.Extends s₀ s₁ ↔ ∀ v, ¬ Γ.IsFoot v := by
  constructor
  · intro hE v hv
    rcases hE.exists_splitPoint_of_isFoot hv with ⟨p, -⟩ | ⟨p, -⟩
    · exact h₀.false p.1.1
    · exact h₁.false p.1.1
  · intro hΓ
    refine ⟨?_, fun p => (h₀.false p.1.1).elim, fun p => (h₁.false p.1.1).elim⟩
    ext y
    constructor
    · rintro ⟨v, hv, -⟩
      exact (hΓ v hv).elim
    · rintro (⟨p, -⟩ | ⟨p, -⟩)
      · exact (h₀.false p.1.1).elim
      · exact (h₁.false p.1.1).elim

end Extends

namespace XSurface.SkeletonPresentation

variable {W : XSurface.{u} X x} {s₀ : W.xBase₀.Splitting} {s₁ : W.xBase₁.Splitting}
  {k₀ m k₁ : ℕ}

/-- An input slot (a leg from `M₀`) carries the element attached to its split point.
Catalogue: qt-con-cobordism-homomorphism-w-g-a-m0-a-m1-via-a-skeleton-extendin-sanity-1. -/
theorem toFun_edge_inl (P : W.SkeletonPresentation s₀ s₁ k₀ m k₁) (i : Fin k₀) :
    P.system.toFun (P.edge (.inl i)) = s₀.label (P.point₀ i).1 (P.point₀ i).2 :=
  P.extends_splitting.2.1 _ _ (P.src_incoming i)

/-- An output slot (a leg from `M₁`, directed into `W`) carries the inverse element `h⁻¹`.
Catalogue: qt-con-cobordism-homomorphism-w-g-a-m0-a-m1-via-a-skeleton-extendin-sanity-2. -/
theorem toFun_edge_inr_inr (P : W.SkeletonPresentation s₀ s₁ k₀ m k₁) (i : Fin k₁) :
    P.system.toFun (P.edge (.inr (.inr i))) = (s₁.label (P.point₁ i).1 (P.point₁ i).2)⁻¹ :=
  P.extends_splitting.toFun_eq_inv_of_src _ _ (P.src_outgoing i)

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L] {𝒜 : π → Submodule K L}
  [DecidableEq π]

/-- For a closed X-surface (no split points) `⟨g⟩ : K → K` is multiplication by the skeleton
state sum `D_g (B_g)` of the labels of the interior edges.
Catalogue: qt-con-cobordism-homomorphism-w-g-a-m0-a-m1-via-a-skeleton-extendin-sanity-3. -/
theorem amplitude_tprod_of_closed (h : IsBiangularAlgebra 𝒜)
    (P : W.SkeletonPresentation s₀ s₁ 0 m 0) (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π)
    (f₀ : ∀ p : s₀.SplitPoint, 𝒜 (φ (s₀.label p.1 p.2)))
    (f₁ : ∀ p : s₁.SplitPoint, 𝒜 (φ (s₁.label p.1 p.2))) :
    P.amplitude h φ (PiTensorProduct.tprod K f₀) =
      h.stateSum P.toFlagData (fun e => φ (P.system.toFun (P.edge (.inr (.inl (e, 0)))))) •
        PiTensorProduct.tprod K f₁ := by
  have : IsEmpty s₁.SplitPoint := ⟨fun p => (P.point₁.symm p).elim0⟩
  have e1 : h.amplitude P.toFlagData (fun e => φ (P.system.toFun (P.edge (.inr (.inl (e, 0))))))
      (fun i => φ (s₁.label (P.point₁ i).1 (P.point₁ i).2)) =
      h.amplitude P.toFlagData (fun e => φ (P.system.toFun (P.edge (.inr (.inl (e, 0))))))
        finZeroElim := congrArg _ (Subsingleton.elim _ _)
  have e2 : ∀ f : Fin 0 → L,
      (PiTensorProduct.tprod K f : ⨂[K]^0 L) = TensorPower.algebraMap₀ 1 := by
    intro f
    rw [TensorPower.algebraMap₀_one, TensorPower.gOne_def]
    exact congrArg _ (Subsingleton.elim _ _)
  have e3 : h.amplitude P.toFlagData (fun e => φ (P.system.toFun (P.edge (.inr (.inl (e, 0))))))
      finZeroElim (TensorPower.algebraMap₀ 1) = TensorPower.algebraMap₀
        (h.stateSum P.toFlagData fun e => φ (P.system.toFun (P.edge (.inr (.inl (e, 0)))))) :=
    ((TensorPower.algebraMap₀ (R := K) (M := L)).apply_symm_apply _).symm
  simp only [XSurface.SkeletonPresentation.amplitude, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]
  rw [e2, e1, e3, TensorPower.algebraMap₀_eq_smul_one, TensorPower.gOne_def, map_smul, map_smul,
    PiTensorProduct.reindex_tprod, PiTensorProduct.map_tprod]
  exact congrArg (fun F : (∀ p : s₁.SplitPoint, 𝒜 (φ (s₁.label p.1 p.2))) =>
    h.stateSum P.toFlagData (fun e => φ (P.system.toFun (P.edge (.inr (.inl (e, 0)))))) •
      PiTensorProduct.tprod K F) (Subsingleton.elim _ _)

end XSurface.SkeletonPresentation

end HQFT

namespace HQFT.SkeletonSanity

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

instance : ChartedSpace (EuclideanSpace ℝ (Fin n)) PEmpty := ChartedSpace.empty _ _

instance : ChartedSpace (EuclideanHalfSpace (n + 1)) PEmpty := ChartedSpace.empty _ _

/-- The empty pointed closed `n`-manifold. -/
def emptyPointedCM (n : ℕ) : PointedClosedManifold.{0} n where
  M := PEmpty
  orientation := ⟨fun p => p.elim, fun p => p.elim⟩
  basepoints := ∅
  existsUnique_basepoint m := m.elim

instance : IsEmpty (emptyPointedCM n).M := inferInstanceAs (IsEmpty PEmpty.{1})

/-- A map out of an empty space is a closed embedding. -/
theorem isClosedEmbedding_isEmptyDomain {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [IsEmpty α] (f : α → β) : Topology.IsClosedEmbedding f :=
  Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_iff_continuousAt.2 isEmptyElim) (fun a => isEmptyElim a) fun s _ => by
      rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
      exact isClosed_empty

variable (X x n) in
/-- The empty X-cobordism `(∅, ∅, ∅)`, with the empty pointed manifold as both bases. -/
def emptyXCob : XCobordism.{0} X x n where
  W := PEmpty.{1}
  orientation := ⟨fun p => p.elim, fun p => p.elim⟩
  base₀ := emptyPointedCM n
  base₁ := emptyPointedCM n
  incl₀ p := isEmptyElim p
  incl₁ p := isEmptyElim p
  isClosedEmbedding₀ := isClosedEmbedding_isEmptyDomain _
  isClosedEmbedding₁ := isClosedEmbedding_isEmptyDomain _
  contMDiff₀ p := isEmptyElim p
  contMDiff₁ p := isEmptyElim p
  disjoint_range := Set.disjoint_left.2 fun p => p.elim
  range_union := Set.ext fun p => p.elim
  orientation₀ p := isEmptyElim p
  orientation₁ p := isEmptyElim p
  charMap := ⟨fun p => p.elim, continuous_of_const fun a => a.elim⟩
  charMap_basepoint₀ p := isEmptyElim p
  charMap_basepoint₁ p := isEmptyElim p

instance : IsEmpty (emptyXCob X x n).W := inferInstanceAs (IsEmpty PEmpty.{1})

instance : IsEmpty (emptyXCob X x n).xBase₀.M := inferInstanceAs (IsEmpty PEmpty.{1})

instance : IsEmpty (emptyXCob X x n).xBase₁.M := inferInstanceAs (IsEmpty PEmpty.{1})

/-- The empty surface `(∅, ∅, ∅)` as a plain cobordism. -/
def emptyCob (n : ℕ) : Cobordism.{0} n := (emptyXCob ℝ 1 n).toCobordism

instance : IsEmpty (emptyCob n).W := inferInstanceAs (IsEmpty PEmpty.{1})

/-- Every cell of a CW structure on an empty space is empty. -/
instance isEmpty_cell {Y : Type*} [TopologicalSpace Y] [IsEmpty Y] {C : Set Y} [CWComplex C]
    (m : ℕ) : IsEmpty (cell C m) :=
  ⟨fun c => isEmptyElim ((map m c : PartialEquiv (Fin m → ℝ) Y) 0)⟩

/-- A subtype of the vertices of a CW structure on an empty space is empty. -/
instance isEmpty_vertex_subtype {Y : Type*} [TopologicalSpace Y] [IsEmpty Y] {C : Set Y}
    [CWComplex C] (p : cell C 0 → Prop) : IsEmpty {v : cell C 0 // p v} :=
  ⟨fun v => isEmptyElim v.1⟩

/-- The split points of a splitting of an empty X-manifold form an empty type. -/
instance isEmpty_splitPoint (M : XManifold.{u} X x 1) [IsEmpty M.M] (s : M.Splitting) :
    IsEmpty s.SplitPoint :=
  ⟨fun p => isEmptyElim (p.1 : M.M)⟩

/-- The slot type of flag data with no slots is empty. -/
instance isEmpty_slot : IsEmpty (Fin 0 ⊕ (Fin 0 × Fin 2) ⊕ Fin 0) :=
  ⟨fun e => match e with
    | .inl i => i.elim0
    | .inr (.inl ⟨i, _⟩) => i.elim0
    | .inr (.inr i) => i.elim0⟩

/-- The discrete CW structure on `univ` of an empty surface. -/
@[instance_reducible]
def cwUnivOfIsEmpty (W : Cobordism.{u} 1) [IsEmpty W.W] : CWComplex (univ : Set W.W) :=
  haveI : DiscreteTopology W.W := ⟨eq_bot_of_singletons_open fun a => isEmptyElim a⟩
  CWComplex.ofDiscreteTopology

/-- If `W` has no points, then it admits a skeleton with no points, as in the source. -/
def emptySkeleton (W : Cobordism.{u} 1) [IsEmpty W.W] : W.Skeleton :=
  letI := cwUnivOfIsEmpty W
  { carrier := univ
    isGraph := ⟨fun m _ => isEmpty_cell m⟩
    finite :=
      { eventually_isEmpty_cell := Filter.Eventually.of_forall fun m => isEmpty_cell m
        finite_cell := fun m => Finite.of_subsingleton }
    valency_ne_zero := fun v => isEmptyElim (map 0 v ![])
    component := fun p _ => isEmptyElim p
    boundary_vertex := fun p _ _ => isEmptyElim p
    disjoint_basepoints := Set.disjoint_left.2 fun p _ => isEmptyElim p }

/-- The trivial π-system on the empty skeleton. -/
def trivialSystem (W : Cobordism.{u} 1) [IsEmpty W.W] (π : Type*) [Group π] :
    (emptySkeleton W).PiSystem π where
  toFun _ := 1
  map_rev _ := by simp
  prod_boundary _ w _ := by simp
  prod_vertex u _ := isEmptyElim (map 0 u ![])

/-- Degenerate witness: the trivial `ℤ/2`-system on the empty skeleton of the empty surface. It
shows the fields of `PiSystem` are jointly satisfiable and clears nothing else. -/
def emptySurfacePiSystem : (emptySkeleton (emptyCob 1)).PiSystem (Multiplicative (ZMod 2)) :=
  trivialSystem (emptyCob 1) (Multiplicative (ZMod 2))

/-- The empty splitting of an empty 1-dimensional X-manifold (`M = ∅` is split). -/
def emptySplitting (M : XManifold.{u} X x 1) [IsEmpty M.M] : M.Splitting where
  n _ := 1
  n_pos _ := Nat.one_pos
  point b := (IsEmpty.false (b : M.M)).elim
  label b := (IsEmpty.false (b : M.M)).elim
  isSplit b := (IsEmpty.false (b : M.M)).elim

/-- The discrete CW structure on the empty surface is the CW-decomposition dual to its
empty skeleton (every clause quantifies over cells or points, of which there are none). -/
theorem emptySkeleton_isDualDecomposition (W : Cobordism.{u} 1) [IsEmpty W.W] :
    @Cobordism.Skeleton.IsDualDecomposition W (emptySkeleton W) (cwUnivOfIsEmpty W) where
  vertex_not_mem v := isEmptyElim (map 0 v ![])
  existsUnique_vertex p _ := isEmptyElim p
  vertex_mem_boundary v _ _ _ := isEmptyElim (map 0 v ![])
  vertex_eq_basepoint v _ _ _ := isEmptyElim (map 0 v ![])
  dualEdge := ⟨Equiv.equivOfIsEmpty _ _, fun e => isEmptyElim (map 1 e 0)⟩
  existsUnique_face Δ := isEmptyElim (map 2 Δ 0)
  exists_face v _ := isEmptyElim (map 0 v ![])

/-- Degenerate witness: the empty skeleton presentation of the empty `(ℝ, 1)`-surface with its
empty splittings and no slots (`k₀ = m = k₁ = 0`): the empty skeleton, the trivial system, the
discrete dual decomposition and the characteristic map itself. It shows the fields of
`XSurface.SkeletonPresentation` are jointly satisfiable and clears nothing else. -/
def emptyPresentation : XSurface.SkeletonPresentation (emptyXCob ℝ 1 1) (emptySplitting _)
    (emptySplitting _) 0 0 0 where
  Cell := Empty
  sides c := c.elim
  flag := ⟨fun p => p.1.elim, fun e => isEmptyElim e, fun p => p.1.elim, fun e => isEmptyElim e⟩
  skeleton := emptySkeleton _
  system := trivialSystem _ _
  extends_splitting := by
    refine (Cobordism.Skeleton.PiSystem.extends_iff_of_isEmpty inferInstance inferInstance).2 ?_
    intro v _
    exact isEmptyElim (map 0 v ![])
  isCharacteristic :=
    ⟨cwUnivOfIsEmpty _, (emptyXCob ℝ 1 1).charMap,
      ⟨emptySkeleton_isDualDecomposition _, Equiv.equivOfIsEmpty _ _, fun v => isEmptyElim v.1,
        fun ε => isEmptyElim ε.1, fun ε => isEmptyElim ε.1⟩,
      ContinuousMap.HomotopicRel.refl _⟩
  point₀ := Equiv.equivOfIsEmpty _ _
  point₁ := Equiv.equivOfIsEmpty _ _
  edge e := isEmptyElim e
  vertex := Equiv.equivOfIsEmpty _ _
  isVertexWord c := c.elim
  rev_edge e := e.elim0
  src_incoming i := i.elim0
  src_outgoing i := i.elim0

end HQFT.SkeletonSanity

end
