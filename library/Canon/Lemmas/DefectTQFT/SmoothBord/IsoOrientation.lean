/-
Piecewise linear isomorphisms keep the orientations of the strata as topological manifolds.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.OrientedCharts
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Oriented charts along isomorphisms of complexes

An isomorphism of labelled complexes with signs compares orientations on tuples of points on which
it is affine.  It carries oriented topological charts of the strata to oriented charts.

## Main result

* `DefectTQFT.StratifiedComplex.IsOriented.comp_iso`
-/

open Filter Topology SignedModel OrientedStratified
open scoped Manifold

universe u

namespace SignedModel

/-- The local degree of an affine isomorphism. -/
theorem hasLocalDegree_affine {k : ℕ} {σ : ℤˣ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : 0 < sign σ * M.det) (b x : Fin k → ℝ) :
    HasLocalDegree σ (fun v => M.mulVec v + b) x := by
  have h0 : M.toLin'.toContinuousLinearMap.det ≠ 0 := fun h => by
    rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin'] at h
    simp [h] at hM
  let A := M.toLin'.toContinuousLinearMap.toContinuousLinearEquivOfDetNeZero h0
  have hA : ∀ v, A v = M.mulVec v := fun v => rfl
  refine ⟨A, ?_, isOrientationPreservingAt_of_hasFDerivAt_id ?_ ?_⟩
  · have : (A : (Fin k → ℝ) →L[ℝ] Fin k → ℝ).det = M.det := LinearMap.det_toLin' M
    rwa [this]
  · have e : (A.symm ∘ fun v => M.mulVec v + b) = fun v => v + A.symm b := by
      ext1 v
      rw [Function.comp_apply, map_add, ← hA, A.symm_apply_apply]
    rw [e]
    exact (hasFDerivAt_id x).add_const _
  · exact Eventually.of_forall fun y => (A.symm.continuous.comp
      (A.continuous.add continuous_const)).continuousAt

end SignedModel

namespace DefectTQFT.StratifiedComplex

/-- The determinant of a matrix with rows of sum one. -/
theorem det_eq_det_sub {k : ℕ} {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (h : ∀ a, ∑ b, M a b = 1) :
    M.det = (Matrix.of fun a b : Fin k => M a.succ b.succ - M 0 b.succ).det := by
  let N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of (Fin.cons (M 0) fun a b => M a.succ b - M 0 b)
  have h1 : M.det = N.det := Matrix.det_eq_of_forall_row_eq_smul_add_const
    (Fin.cons 0 fun _ => 1) 0 rfl (Fin.cases (by simp [N]) (by simp [N]))
  have h2 : (N.updateCol 0 fun a => ∑ b, (1 : ℝ) • N a b).det = N.det := by
    simpa using N.det_updateCol_sum 0 fun _ => 1
  have h3 : ∀ a, ∑ b, (1 : ℝ) • N a b = if a = 0 then 1 else 0 := by
    refine Fin.cases (by simpa [N] using h 0) fun a => ?_
    simp [N, h]
  rw [h1, ← h2, Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => ?_]
  · rw [Matrix.updateCol_self, h3, if_pos rfl, Fin.val_zero, pow_zero, one_mul, one_mul, add_zero]
    rfl
  · rw [Matrix.updateCol_self, h3, if_neg i.succ_ne_zero]
    simp

variable {n c k : ℕ} {L : Fin (n + 1) → Type u} {P Q R : StratifiedComplex L c}
  {Z : Type*} [TopologicalSpace Z] {f : Z → P.Space} {C : Set (Fin k → ℝ)} {z : Z}

theorem IsPart.comp {i : ℕ} (hf : P.IsPart i f) (E : P.Space ≃ₜ Q.Space)
    (hE : ∀ x, Q.labelAt (E x) = P.labelAt x) : Q.IsPart i (E ∘ f) := by
  have hmem : ∀ x, E x ∈ Q.indexSet i ↔ x ∈ P.indexSet i := fun x => by
    simp only [indexSet, Set.mem_ofPred_eq, hE]
  refine ⟨fun z => (hmem _).2 (hf.mem_indexSet z), ?_⟩
  exact (E.subtype (p := (· ∈ P.indexSet i)) (q := (· ∈ Q.indexSet i)) fun x => (hmem x).symm
    ).isOpenEmbedding.comp hf.isOpenEmbedding

/-- A linear chart is affine in the coordinates of top simplices, with the sign that the
orientations ask for. -/
theorem IsLinearChart.exists_affine {g : ℕ → ℕ → ℝ} {h : R.Space ≃ₜ P.Space}
    (H : IsLinearChart R P g h) {r t : Finset ℕ} (hr : r.card = k + 1) (hrR : R.IsTop r)
    (ht : t.card = k + 1) (htP : P.IsTop t) (hrt : imageSimplex P g r = t) :
    ∃ A : (Fin k → ℝ) → Fin k → ℝ, (∀ v, HasLocalDegree (R.orient r * P.orient t) A v) ∧
      ∀ x : R.Space, R.support x.1 ⊆ r → simplexCoords ht (h x).1 = A (simplexCoords hr x.1) := by
  have hrF := hrR.mem_faces
  have hg0 (a) : ∀ l ∉ t, g (r.orderEmbOfFin hr a) l = 0 := fun l hl =>
    H.apply_eq_zero hrF (Finset.orderEmbOfFin_mem r hr a) (hrt ▸ hl)
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun a b => g (r.orderEmbOfFin hr a) (t.orderEmbOfFin ht b)
  have hsum (a) : ∑ b, M a b = 1 := by
    have hp := H.mem_points (mem_vertices_of_mem hrF (Finset.orderEmbOfFin_mem r hr a))
    rw [← sum_eq_one P ⟨_, hp⟩ (subset_vertexFinset htP.mem_faces) (s := t) fun l hl =>
      by_contra fun h' => (mem_support.1 hl).2 (hg0 a l h')]
    conv_rhs => rw [← Finset.map_orderEmbOfFin_univ t ht, Finset.sum_map]
    rfl
  have hdet := H.orient_pos r t (k + 1) hr ht hrR htP hg0
    (frameDet_ne_zero ht (fun a => hg0 a) (H.linearIndependent hrF hr))
  rw [show frameDet t ht (fun a => g (r.orderEmbOfFin hr a)) = M.det from rfl,
    det_eq_det_sub hsum, ← Matrix.det_transpose] at hdet
  refine ⟨_, hasLocalDegree_affine (b := fun b => M 0 b.succ) (by rw [sign_mul]; exact hdet),
    fun x hx => funext fun b => ?_⟩
  have h1 : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (w : ℕ → V), ∑ i ∈ r, x.1 i • w i =
      x.1 (r.orderEmbOfFin hr 0) • w (r.orderEmbOfFin hr 0) +
        ∑ a : Fin k, simplexCoords hr x.1 a • w (r.orderEmbOfFin hr a.succ) := fun w => by
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ r hr, Finset.sum_map]
    exact Fin.sum_univ_succ _
  have h2 := h1 (V := ℝ) fun _ => 1
  have h3 : (h x).1 (t.orderEmbOfFin ht b.succ) =
      ∑ i ∈ r, x.1 i • g i (t.orderEmbOfFin ht b.succ) := by
    rw [H.eval, evalAt_eq_sum R g x (subset_vertexFinset hrF) hx, Finset.sum_apply]
    rfl
  simp only [smul_eq_mul, mul_one, sum_eq_one R x (subset_vertexFinset hrF) hx] at h2
  rw [simplexCoords, h3, h1 fun i => g i (t.orderEmbOfFin ht b.succ), eq_sub_of_add_eq h2.symm]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, M,
    smul_eq_mul, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, one_mul,
    mul_comm (simplexCoords hr x.1 _)]
  ring

/-- The simplex into which a top simplex goes under a linear chart is top where the dimension of the
stratum allows it. -/
theorem IsLinearChart.support_apply_isTop {g : ℕ → ℕ → ℝ} {h : R.Space ≃ₜ P.Space}
    (H : IsLinearChart R P g h) {x : R.Space} (hx : R.IsTop (R.support x.1)) :
    P.IsTop (P.support (h x).1) := by
  obtain ⟨y, hy, hc⟩ := hx
  have h1 := H.label_imageSimplex hy
  have h2 := H.card_le_imageSimplex x.2.2.2.1
  have h3 := P.card_le h1
  rw [H.support_apply]
  exact ⟨y, h1, by omega⟩

section LinearChart

variable {g : ℕ → ℕ → ℝ} {h : R.Space ≃ₜ P.Space} {f : Z → R.Space}
  {e : OpenPartialHomeomorph Z (SignedModel C)}

/-- A chart that is oriented for a complex is oriented for its linear subdivisions. -/
theorem IsOriented.of_linearChart (H : IsLinearChart R P g h) (hf : R.IsPart (k + c) f)
    (he : P.IsOriented (h ∘ f) e) : R.IsOriented f e := by
  intro r hr hrR z hz hzr hi
  subst hzr
  have hP := hf.comp h H.labelAt_eq
  have htP := H.support_apply_isTop hrR
  obtain ⟨A, hA, hAx⟩ := H.exists_affine hr hrR (hP.card_eq htP) htP (H.support_apply _).symm
  obtain ⟨U, q, hU, hzU, hc, hinj, hq⟩ :=
    hf.exists_injOn_simplexCoords hz hi hr (hf.eventually_support_eq hrR)
  obtain ⟨τ, hτ⟩ := exists_hasLocalDegree hU hc hinj hzU
  refine ⟨q, ?_, hq⟩
  have h1 := (he.hasLocalDegree (hP.card_eq htP) htP hz hi rfl (q := A ∘ q) (by
    filter_upwards [hq, hf.eventually_support_eq hrR] with y hy hyr
    exact (hAx _ hyr.subset).trans (congrArg A hy))).unique (hτ.comp (hA _))
  convert hτ using 1
  refine mul_left_cancel (a := P.orient (P.support (h (f z)).1)) ?_
  rw [mul_left_comm, show P.orient (P.support (h (f z)).1) * (e z).1 = _ from h1, mul_left_comm,
    ← mul_assoc (R.orient _), Int.units_mul_self, one_mul, mul_comm]
  rfl

/-- A chart that is oriented for a linear subdivision of a complex is oriented for the complex. -/
theorem IsOriented.linearChart (H : IsLinearChart R P g h) (hf : R.IsPart (k + c) f)
    (he : R.IsOriented f e) : P.IsOriented (h ∘ f) e := by
  intro t ht htP z hz hzt hi
  subst hzt
  have hP := hf.comp h H.labelAt_eq
  obtain ⟨U, q, hU, hzU, hc, hinj, hq⟩ :=
    hP.exists_injOn_simplexCoords hz hi ht (hP.eventually_support_eq htP)
  have hsnd : Tendsto (fun y => ((e y).2 : Fin k → ℝ)) (𝓝 z) (𝓝 (e z).2) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.comp (e.continuousAt hz)
  refine ⟨q, .of_frequently hU hc hinj hzU (hsnd.frequently (((hf.frequently_isTop hz hi
    ).and_eventually ((eventually_fst_eq hz).and ((hP.eventually_support_eq htP).and
      ((hsnd.eventually (isOpen_interior.eventually_mem hi)).and
        (eventually_eventually_nhds.2 hq))))).mono ?_)), hq⟩
  rintro y ⟨hy, ⟨hye, hyz⟩, hyt, hyi, hqy⟩
  obtain ⟨A, hA, hAx⟩ :=
    H.exists_affine (hf.card_eq hy) hy ht htP ((H.support_apply _).symm.trans hyt)
  obtain ⟨q', hq', hqy'⟩ := he (hf.card_eq hy) hy y hye rfl hyi
  have h1 := (hq'.comp (hA _)).congr (eventuallyEq_of_chart hye hyi (g' := q) (by
    filter_upwards [hqy, hqy', hf.eventually_support_eq hy] with w h1 h2 h3
    exact (congrArg A h2).symm.trans ((hAx _ h3.subset).symm.trans h1)))
  convert h1 using 1
  rw [hyz, mul_right_comm, ← mul_assoc, Int.units_mul_self, one_mul]

end LinearChart

/-- An isomorphism carries oriented charts to oriented charts. -/
theorem IsOriented.comp_iso (hf : P.IsPart (k + c) f)
    {e : OpenPartialHomeomorph Z (SignedModel C)} (he : P.IsOriented f e)
    (E : Iso P Q) : Q.IsOriented (E.toHomeomorph ∘ f) e := by
  obtain ⟨R, g, g', Φ, HP, HQ⟩ := E.exists_linearCharts
  have hR : R.IsPart (k + c) (Φ.symm ∘ f) := hf.comp Φ.symm fun x => by
    rw [← HP.labelAt_eq, Φ.apply_symm_apply]
  have e1 : Φ ∘ Φ.symm ∘ f = f := funext fun z => Φ.apply_symm_apply _
  have h1 : R.IsOriented (Φ.symm ∘ f) e := IsOriented.of_linearChart HP hR (by rwa [e1])
  have e2 : Φ.trans E.toHomeomorph ∘ Φ.symm ∘ f = E.toHomeomorph ∘ f :=
    congrArg (E.toHomeomorph ∘ ·) e1
  exact e2 ▸ IsOriented.linearChart HQ hR h1

end DefectTQFT.StratifiedComplex
