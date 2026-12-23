/-
The uniform taming constant of nearly symmetric almost complex structures on a symmetric product.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.FloerAnalysis.EN.Density
import Canon.Lemmas.Geometry.Manifold.JetBundle.Pi
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.SymmetricProduct.ContinuouslyDifferentiable
import Canon.Lemmas.SymmetricProduct.Topology
import Mathlib.Topology.VectorBundle.Riemannian

/-!
# The uniform constant of the taming condition

Let `J` be almost complex structures on `Sym^d(S)`, depending continuously on a parameter, which
are the complex structure on an open set `V` around the diagonal and tame the form induced by
`η × ⋯ × η` off it, `η` being the area form of a Hermitian metric `g` on the compact surface
`S`.  If `v` and `w` are tangent vectors of `S^d` at a tuple of distinct points and `dq` sends
`w` to `J` of the image of `v`, the sum of the `η(v_k, w_k)` controls the squares of `v` and `w`
with one constant, near any given parameter; and the squared length of `dq v` for a metric on the
symmetric product is controlled by the squares of the `v_k`.  This is the pointwise part of the
energy bound of Ozsváth and Szabó (Lemma 3.5).

## Main results

* `FloerAnalysis.exists_forall_sum_sq_le_taming`: the constant of the taming condition.
* `FloerAnalysis.exists_forall_sum_sq_le_taming_of_isCompact`,
  `FloerAnalysis.exists_forall_sum_sq_le_taming_of_path`: one constant for a compact set of
  parameters, in particular for a nearly symmetric path.
* `FloerAnalysis.IsTamedField`, `FloerAnalysis.exists_isTamedField_of_taming`,
  `FloerAnalysis.exists_isTamedField_of_path`,
  `FloerAnalysis.IsTamedField.inner_planeDeriv_le`: the two bounds as one condition on a field,
  and what they give along a map of the plane.
* `FloerAnalysis.exists_forall_inner_mfderiv_mk_le`: the bound on the derivative of the quotient
  map.
-/

noncomputable section

open Bundle Set Filter Function
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

/-! ### Homogeneous functions near a point -/

/-- If two functions `f`, `h` that are homogeneous of degree two in a vector are continuous at
the points over `x₀`, and `h` is positive over `x₀` on the non-zero vectors of a conical set
which is closed there, then `f ≤ C h` on this set over the points near `x₀`, for some `C`. -/
theorem exists_eventually_forall_le_mul {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {x₀ : X} {U : Set X} (hU : U ∈ 𝓝 x₀)
    {f h : X × F → ℝ} {R : Set (X × F)}
    (hf : ∀ v, ContinuousAt f (x₀, v)) (hh : ∀ v, ContinuousAt h (x₀, v))
    (hR : ∀ v, (x₀, v) ∉ R → Rᶜ ∈ 𝓝 (x₀, v))
    (hcone : ∀ x ∈ U, ∀ v, ∀ c : ℝ, (x, v) ∈ R → (x, c • v) ∈ R)
    (hfhom : ∀ x ∈ U, ∀ v, ∀ c : ℝ, f (x, c • v) = c ^ 2 * f (x, v))
    (hhhom : ∀ x ∈ U, ∀ v, ∀ c : ℝ, h (x, c • v) = c ^ 2 * h (x, v))
    (hpos : ∀ v ≠ 0, (x₀, v) ∈ R → 0 < h (x₀, v)) :
    ∃ C, 0 < C ∧ ∀ᶠ x in 𝓝 x₀, ∀ v, (x, v) ∈ R → f (x, v) ≤ C * h (x, v) := by
  set K := {v : F | v ∈ Metric.sphere (0 : F) 1 ∧ (x₀, v) ∈ R} with hK
  have hclosed : IsClosed {v : F | (x₀, v) ∈ R} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro v hv
    exact (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hR v hv)
  have hKc : IsCompact K := (isCompact_sphere (0 : F) 1).inter_right hclosed
  have hne : ∀ v ∈ Metric.sphere (0 : F) 1, v ≠ 0 := fun v hv e => by simp [e] at hv
  obtain ⟨C, hC0, hC⟩ : ∃ C, 0 < C ∧ ∀ v ∈ K, f (x₀, v) < C * h (x₀, v) := by
    have hratio : ContinuousOn (fun v => f (x₀, v) / h (x₀, v)) K := fun v hv =>
      ((hf v).comp₂_of_eq continuousAt_const continuousAt_id rfl).continuousWithinAt.div
        ((hh v).comp₂_of_eq continuousAt_const continuousAt_id rfl).continuousWithinAt
        (hpos v (hne v hv.1) hv.2).ne'
    obtain ⟨M, hM⟩ := (hKc.bddAbove_image hratio)
    refine ⟨|M| + 1, by positivity,
      fun v hv => (div_lt_iff₀ (hpos v (hne v hv.1) hv.2)).1 ?_⟩
    exact lt_of_le_of_lt ((hM (mem_image_of_mem _ hv)).trans (le_abs_self M)) (lt_add_one _)
  refine ⟨C, hC0, ?_⟩
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ v ∈ Metric.sphere (0 : F) 1,
      (x, v) ∈ R → f (x, v) ≤ C * h (x, v) := by
    refine (isCompact_sphere (0 : F) 1).eventually_forall_of_forall_eventually fun v hv => ?_
    by_cases hvR : (x₀, v) ∈ R
    · have hlt : ∀ᶠ a in 𝓝 (x₀, v), f a < C * h a :=
        (hf v).eventually_lt ((hh v).const_mul C) (hC v ⟨hv, hvR⟩)
      filter_upwards [hlt] with a ha _ using ha.le
    · filter_upwards [hR v hvR] with a ha ha' using absurd ha' ha
  filter_upwards [hev, hU] with x hx hxU v hvR
  by_cases hv : v = 0
  · subst hv
    have hf0 : f (x, 0) = 0 := by simpa using hfhom x hxU 0 0
    have hh0 : h (x, 0) = 0 := by simpa using hhhom x hxU 0 0
    simp [hf0, hh0]
  · have hn : (0 : ℝ) < ‖v‖ := norm_pos_iff.2 hv
    have h1 : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : F) 1 := by
      simp [norm_smul, inv_mul_cancel₀ hn.ne']
    have h2 := hx _ h1 (hcone x hxU v _ hvR)
    rw [hfhom x hxU, hhhom x hxU] at h2
    exact le_of_mul_le_mul_left (by linarith [h2]) (by positivity : (0 : ℝ) < ‖v‖⁻¹ ^ 2)

/-! ### The product of copies of a Riemann surface -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The real model of the product of `d` copies of a surface. -/
abbrev tupleModel (d : ℕ) :=
  ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)

omit [Nonempty S] in
/-- The derivative of a projection of the product of the surfaces is the projection of the
tangent vectors. -/
theorem mfderiv_tuple_apply (k : Fin d) (p : Fin d → S) (v : Fin d → ℂ) :
    mfderiv (tupleModel d) 𝓘(ℝ, ℂ) (fun f : Fin d → S => f k) p v = v k := by
  have hd : MDifferentiableAt (tupleModel d) 𝓘(ℝ, ℂ) (fun f : Fin d → S => f k) p :=
    ((Manifold.contMDiff_pi_apply (n := ∞) (fun _ : Fin d => 𝓘(ℝ, ℂ))
      (M := fun _ : Fin d => S) k) p).mdifferentiableAt (by simp)
  have hrange : range (tupleModel d) = univ := eq_univ_of_forall fun y => ⟨y, rfl⟩
  rw [hd.mfderiv, hrange, fderivWithin_univ]
  have hev : writtenInExtChartAt (tupleModel d) 𝓘(ℝ, ℂ) p (fun f : Fin d → S => f k) =ᶠ[
      𝓝 (extChartAt (tupleModel d) p p)] fun z : Fin d → ℂ => z k := by
    have hnhds : {z : Fin d → ℂ | z k ∈ (chartAt ℂ (p k)).target} ∈
        𝓝 (extChartAt (tupleModel d) p p) :=
      (continuous_apply k).continuousAt.preimage_mem_nhds
        ((chartAt ℂ (p k)).open_target.mem_nhds (mem_chart_target ℂ (p k)))
    filter_upwards [hnhds] with z hz
    exact (chartAt ℂ (p k)).right_inv hz
  rw [hev.fderiv_eq]
  exact congrArg (fun L : (Fin d → ℂ) →L[ℝ] ℂ => L v)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) k).fderiv

/-- The quotient map of the symmetric product is of class `C¹` for the underlying real
structures. -/
theorem contMDiff_mk_real :
    ContMDiff (tupleModel d) 𝓘(ℝ, Fin d → ℂ) 1
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) := fun p => by
  obtain ⟨hc, h⟩ := contMDiffAt_iff.1 (SymmetricProductSpace.contMDiff_mk (S := S) (d := d) p)
  exact contMDiffAt_iff.2 ⟨hc, h.restrict_scalars ℝ⟩

/-- The tangent vector at a tuple near `p₀` with given coordinates in the trivialisation of the
tangent bundle of the product at `p₀`. -/
def tupleVector (p₀ p : Fin d → S) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (trivializationAt (Fin d → ℂ) (TangentSpace (tupleModel d)) p₀).symmL ℝ p

omit [Nonempty S] in
/-- Every tangent vector over the domain of the trivialisation has coordinates in it. -/
theorem exists_tupleVector_eq {p₀ p : Fin d → S}
    (hp : p ∈ (trivializationAt (Fin d → ℂ) (TangentSpace (tupleModel d)) p₀).baseSet)
    (v : Fin d → ℂ) : ∃ a, tupleVector p₀ p a = v :=
  ⟨_, (trivializationAt (Fin d → ℂ) (TangentSpace (tupleModel d)) p₀).symmL_continuousLinearMapAt
    hp v⟩

omit [Nonempty S] in
/-- The tangent vector with given coordinates depends continuously on them and on the tuple. -/
theorem continuousAt_tupleVector (p₀ : Fin d → S) (a : Fin d → ℂ) :
    ContinuousAt (fun b : (Fin d → S) × (Fin d → ℂ) =>
      (⟨b.1, tupleVector p₀ b.1 b.2⟩ : TangentBundle (tupleModel d) (Fin d → S))) (p₀, a) := by
  set e := trivializationAt (Fin d → ℂ) (TangentSpace (tupleModel d)) p₀ with he
  have hmem : (p₀, a) ∈ e.target := by
    rw [e.mem_target]
    exact FiberBundle.mem_baseSet_trivializationAt' p₀
  refine (e.toOpenPartialHomeomorph.continuousAt_symm hmem).congr ?_
  filter_upwards [e.open_target.mem_nhds hmem] with b hb
  refine (Bundle.Trivialization.mk_symm e (e.mem_target.1 hb) b.2).symm.trans ?_
  exact congrArg (Bundle.TotalSpace.mk' (Fin d → ℂ) b.1)
    (e.symmL_apply (R := ℝ) (e.mem_target.1 hb) b.2).symm

omit [Nonempty S] in
/-- The components of the tangent vector with given coordinates depend continuously on them. -/
theorem continuousAt_tupleVector_apply (p₀ : Fin d → S) (a : Fin d → ℂ) (k : Fin d) :
    ContinuousAt (fun b : (Fin d → S) × (Fin d → ℂ) =>
      (⟨b.1 k, tupleVector p₀ b.1 b.2 k⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) (p₀, a) := by
  refine ((((Manifold.contMDiff_pi_apply (n := ∞) (fun _ : Fin d => 𝓘(ℝ, ℂ))
    (M := fun _ : Fin d => S) k).continuous_tangentMap
      (by simp)).continuousAt.comp (continuousAt_tupleVector p₀ a))).congr
    (Eventually.of_forall fun b => ?_)
  exact congrArg (Bundle.TotalSpace.mk' ℂ (b.1 k)) (mfderiv_tuple_apply k b.1 _)

omit [Nonempty S] in
/-- A metric of the surface, evaluated on continuous families of tangent vectors, is
continuous. -/
theorem continuousAt_inner_surface
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x)
    {Y : Type*} [TopologicalSpace Y] {y : Y} {b : Y → S} {v w : Y → ℂ}
    (hv : ContinuousAt (fun y => (⟨b y, v y⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) y)
    (hw : ContinuousAt (fun y => (⟨b y, w y⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) y) :
    ContinuousAt (fun y => g.inner (b y) (v y) (w y)) y :=
  letI : RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, ℂ) x) := ⟨g.toRiemannianMetric⟩
  haveI : IsContinuousRiemannianBundle ℂ (fun x : S => TangentSpace 𝓘(ℝ, ℂ) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  ContinuousAt.inner_bundle (F := ℂ) (E := fun x : S => TangentSpace 𝓘(ℝ, ℂ) x) (b := b)
    (v := v) (w := w) hv hw

/-- The metric of the symmetric product, evaluated on continuous families of tangent vectors, is
continuous. -/
theorem continuousAt_inner_symmetricProduct
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    {Y : Type*} [TopologicalSpace Y] {y : Y} {b : Y → SymmetricProductSpace S d}
    {v : Y → Fin d → ℂ}
    (hv : ContinuousAt (fun y =>
      (⟨b y, v y⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) y) :
    ContinuousAt (fun y => G.inner (b y) (v y) (v y)) y :=
  letI : RiemannianBundle
      (fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :=
    ⟨G.toRiemannianMetric⟩
  haveI : IsContinuousRiemannianBundle (Fin d → ℂ)
      (fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :=
    ⟨G.inner, G.contMDiff.continuous, fun _ _ _ => rfl⟩
  ContinuousAt.inner_bundle (F := Fin d → ℂ)
    (E := fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x) (b := b)
    (v := v) (w := v) hv hv

variable (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
  fun x : S => TangentSpace 𝓘(ℝ, ℂ) x)

omit [Nonempty S] in
/-- A non-zero tangent vector of the product has positive length. -/
theorem sum_inner_self_pos (p : Fin d → S) {v : Fin d → ℂ} (hv : v ≠ 0) :
    0 < ∑ k, g.inner (p k) (v k) (v k) := by
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  refine Finset.sum_pos' (fun j _ => ?_) ⟨k, Finset.mem_univ k, g.pos (p k) (v k) hk⟩
  by_cases hj : v j = 0
  · rw [hj]
    exact (map_zero ((g.inner (p j)) (0 : ℂ))).ge
  · exact (g.pos (p j) (v j) hj).le

omit [Nonempty S] in
/-- A metric is homogeneous of degree two. -/
theorem inner_smul_smul (x : S) (c : ℝ) (v w : ℂ) :
    g.inner x (c • v) (c • w) = c ^ 2 * g.inner x v w := by
  suffices h : ∀ B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ, B (c • v) (c • w) = c ^ 2 * B v w from h (g.inner x)
  intro B
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- **The derivative of the quotient map is bounded.**  For every Riemannian metric on the
symmetric product of a compact surface the squared length of the image of a tangent vector of
the product is at most a constant times the sum of the squared lengths of its components. -/
theorem exists_forall_inner_mfderiv_mk_le [CompactSpace S]
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Fin d → S) (v : Fin d → ℂ),
      G.inner (SymmetricProductSpace.mk p)
          (mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) SymmetricProductSpace.mk p v)
          (mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) SymmetricProductSpace.mk p v) ≤
        C * ∑ k, g.inner (p k) (v k) (v k) := by
  set Dq := fun p : Fin d → S =>
    mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ)
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p with hDq
  let Good : Set (Fin d → S) → ℝ → Prop := fun N C => ∀ p ∈ N, ∀ v : Fin d → ℂ,
    G.inner (SymmetricProductSpace.mk p) (Dq p v) (Dq p v) ≤ C * ∑ k, g.inner (p k) (v k) (v k)
  have hloc : ∀ p₀ : Fin d → S, ∃ C, ∀ᶠ p in 𝓝 p₀, ∀ v : Fin d → ℂ,
      G.inner (SymmetricProductSpace.mk p) (Dq p v) (Dq p v) ≤
        C * ∑ k, g.inner (p k) (v k) (v k) := by
    intro p₀
    set e := trivializationAt (Fin d → ℂ) (TangentSpace (tupleModel d)) p₀ with he
    have hbase : e.baseSet ∈ 𝓝 p₀ :=
      e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' p₀)
    obtain ⟨C, -, hC⟩ := exists_eventually_forall_le_mul (x₀ := p₀) hbase
      (f := fun b => G.inner (SymmetricProductSpace.mk b.1) (Dq b.1 (tupleVector p₀ b.1 b.2))
        (Dq b.1 (tupleVector p₀ b.1 b.2)))
      (h := fun b => ∑ k, g.inner (b.1 k) (tupleVector p₀ b.1 b.2 k) (tupleVector p₀ b.1 b.2 k))
      (R := univ)
      (fun a => continuousAt_inner_symmetricProduct G
        ((contMDiff_mk_real.continuous_tangentMap le_rfl).continuousAt.comp
          (continuousAt_tupleVector p₀ a)))
      (fun a => tendsto_finsetSum _ fun k _ => continuousAt_inner_surface g
        (continuousAt_tupleVector_apply p₀ a k) (continuousAt_tupleVector_apply p₀ a k))
      (fun a ha => absurd (mem_univ _) ha) (fun p _ v c h => h)
      (fun p _ v c => by
        have h1 : Dq p (tupleVector p₀ p (c • v)) = c • Dq p (tupleVector p₀ p v) := by
          rw [map_smul (tupleVector p₀ p)]
          exact map_smul (Dq p) c _
        dsimp only
        rw [h1]
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring)
      (fun p _ v c => by
        dsimp only
        rw [map_smul (tupleVector p₀ p), Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => inner_smul_smul g _ c _ _)
      (fun v hv _ => sum_inner_self_pos g p₀ fun h0 => hv (by
        have := e.continuousLinearMapAt_symmL (R := ℝ)
          (FiberBundle.mem_baseSet_trivializationAt' p₀) v
        rw [← this]
        exact (congrArg _ h0).trans (map_zero _)))
    refine ⟨C, ?_⟩
    filter_upwards [hC, hbase] with p hp hpe v
    obtain ⟨a, rfl⟩ := exists_tupleVector_eq hpe v
    exact hp a (mem_univ _)
  choose C hC using hloc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover _ fun p _ => hC p
  refine ⟨∑ p ∈ t, |C p|, Finset.sum_nonneg fun p _ => abs_nonneg _, fun p v => ?_⟩
  obtain ⟨p₀, hp₀, hp⟩ := mem_iUnion₂.1 (ht (mem_univ p))
  refine (hp v).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact (le_abs_self _).trans (Finset.single_le_sum (fun q _ => abs_nonneg (C q)) hp₀)
  · by_cases hv : v = 0
    · subst hv
      exact (Finset.sum_eq_zero fun k _ => map_zero (g.inner (p k) (0 : ℂ))).ge
    · exact (sum_inner_self_pos g p hv).le

/-- Two maps `A`, `B` of the tangent vectors of the product into those of the symmetric product,
continuous in a parameter and the tuple, with `B` injective at one pair: if at that pair the sum
of the areas of `v` and `w` is positive whenever `B w = A v` and `v ≠ 0`, then near it that sum
controls the squares of `v` and `w` whenever `B w = A v`. -/
theorem exists_eventually_sum_sq_le_of_rel {Λ : Type*} [TopologicalSpace Λ]
    {b : Λ × (Fin d → S) → SymmetricProductSpace S d}
    {A B : Λ × (Fin d → S) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {l₀ : Λ} {p₀ : Fin d → S}
    (hA : ∀ v : Fin d → ℂ, ContinuousAt
      (fun z : Λ × TangentBundle (tupleModel d) (Fin d → S) =>
        (⟨b (z.1, z.2.1), A (z.1, z.2.1) z.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) (l₀, ⟨p₀, v⟩))
    (hB : ∀ v : Fin d → ℂ, ContinuousAt
      (fun z : Λ × TangentBundle (tupleModel d) (Fin d → S) =>
        (⟨b (z.1, z.2.1), B (z.1, z.2.1) z.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) (l₀, ⟨p₀, v⟩))
    (hinj : Injective (B (l₀, p₀)))
    (hpos : ∀ v w : Fin d → ℂ, v ≠ 0 → B (l₀, p₀) w = A (l₀, p₀) v →
      0 < ∑ k, g.inner (p₀ k) (Complex.I * v k) (w k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝 (l₀, p₀), ∀ v w : Fin d → ℂ, B a w = A a v →
      ∑ k, (g.inner (a.2 k) (v k) (v k) + g.inner (a.2 k) (w k) (w k)) ≤
        C * ∑ k, g.inner (a.2 k) (Complex.I * v k) (w k) := by
  set e := trivializationAt (Fin d → ℂ) (TangentSpace (tupleModel d)) p₀ with he
  set q₀ : SymmetricProductSpace S d := b (l₀, p₀) with hq₀
  set t := trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) q₀ with ht
  have he₀ : p₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p₀
  have hbase : Prod.snd ⁻¹' e.baseSet ∈ 𝓝 (l₀, p₀) :=
    continuous_snd.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he₀)
  have hzero : ∀ v, tupleVector p₀ p₀ v = 0 → v = 0 := fun v h0 => by
    rw [← e.continuousLinearMapAt_symmL (R := ℝ) he₀ v]
    exact (congrArg _ h0).trans (map_zero _)
  set R : Set ((Λ × (Fin d → S)) × ((Fin d → ℂ) × (Fin d → ℂ))) :=
    {c | B c.1 (tupleVector p₀ c.1.2 c.2.2) = A c.1 (tupleVector p₀ c.1.2 c.2.1)} with hR
  have hproj1 : ∀ a, ContinuousAt
      (fun b : (Λ × (Fin d → S)) × ((Fin d → ℂ) × (Fin d → ℂ)) => (b.1.2, b.2.1))
      ((l₀, p₀), a) := fun a =>
    (continuous_fst.snd.prodMk continuous_snd.fst).continuousAt
  have hproj2 : ∀ a, ContinuousAt
      (fun b : (Λ × (Fin d → S)) × ((Fin d → ℂ) × (Fin d → ℂ)) => (b.1.2, b.2.2))
      ((l₀, p₀), a) := fun a =>
    (continuous_fst.snd.prodMk continuous_snd.snd).continuousAt
  have hI : Continuous fun z : TangentBundle 𝓘(ℝ, ℂ) S =>
      (⟨z.1, Complex.I * (show ℂ from z.2)⟩ : TangentBundle 𝓘(ℝ, ℂ) S) :=
    (HeegaardFloer.ComplexStructurePath.contMDiff_tangent_smul_I (E := ℂ) (X := S)).continuous
  refine (exists_eventually_forall_le_mul (x₀ := (l₀, p₀)) hbase
    (F := (Fin d → ℂ) × (Fin d → ℂ))
    (f := fun b => ∑ k, (g.inner (b.1.2 k) (tupleVector p₀ b.1.2 b.2.1 k)
        (tupleVector p₀ b.1.2 b.2.1 k) +
      g.inner (b.1.2 k) (tupleVector p₀ b.1.2 b.2.2 k) (tupleVector p₀ b.1.2 b.2.2 k)))
    (h := fun b => ∑ k, g.inner (b.1.2 k) (Complex.I * tupleVector p₀ b.1.2 b.2.1 k)
      (tupleVector p₀ b.1.2 b.2.2 k))
    (R := R)
    (fun a => tendsto_finsetSum _ fun k _ => (continuousAt_inner_surface g
        ((continuousAt_tupleVector_apply p₀ a.1 k).comp_of_eq (hproj1 a) rfl)
        ((continuousAt_tupleVector_apply p₀ a.1 k).comp_of_eq (hproj1 a) rfl)).add
      (continuousAt_inner_surface g
        ((continuousAt_tupleVector_apply p₀ a.2 k).comp_of_eq (hproj2 a) rfl)
        ((continuousAt_tupleVector_apply p₀ a.2 k).comp_of_eq (hproj2 a) rfl)))
    (fun a => tendsto_finsetSum _ fun k _ => continuousAt_inner_surface g
      (hI.continuousAt.comp ((continuousAt_tupleVector_apply p₀ a.1 k).comp_of_eq (hproj1 a) rfl))
      ((continuousAt_tupleVector_apply p₀ a.2 k).comp_of_eq (hproj2 a) rfl))
    (fun a ha => ?_) (fun x _ a c h => ?_) (fun x _ a c => ?_) (fun x _ a c => ?_)
    (fun a ha hmem => ?_)).imp fun C hC => ⟨hC.1, ?_⟩
  · have h1 : ContinuousAt (fun c : (Λ × (Fin d → S)) × ((Fin d → ℂ) × (Fin d → ℂ)) =>
        (⟨b c.1, B c.1 (tupleVector p₀ c.1.2 c.2.2)⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) ((l₀, p₀), a) :=
      (hB (tupleVector p₀ p₀ a.2)).comp_of_eq
        ((continuous_fst.fst.continuousAt).prodMk
          ((continuousAt_tupleVector p₀ a.2).comp_of_eq (hproj2 a) rfl)) rfl
    have h2 : ContinuousAt (fun c : (Λ × (Fin d → S)) × ((Fin d → ℂ) × (Fin d → ℂ)) =>
        (⟨b c.1, A c.1 (tupleVector p₀ c.1.2 c.2.1)⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) ((l₀, p₀), a) :=
      (hA (tupleVector p₀ p₀ a.1)).comp_of_eq
        ((continuous_fst.fst.continuousAt).prodMk
          ((continuousAt_tupleVector p₀ a.1).comp_of_eq (hproj1 a) rfl)) rfl
    have hq : q₀ ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' q₀
    have ht₀ : ∀ v : Fin d → ℂ,
        (⟨q₀, v⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) ∈ t.source :=
      fun v => t.mem_source.2 hq
    have h1' := ((t.toOpenPartialHomeomorph.continuousAt (ht₀ _)).comp_of_eq h1 rfl).snd
    have h2' := ((t.toOpenPartialHomeomorph.continuousAt (ht₀ _)).comp_of_eq h2 rfl).snd
    have hne : (t ⟨q₀, B (l₀, p₀) (tupleVector p₀ p₀ a.2)⟩).2 ≠
        (t ⟨q₀, A (l₀, p₀) (tupleVector p₀ p₀ a.1)⟩).2 := fun hE => by
      set u : Fin d → ℂ := B (l₀, p₀) (tupleVector p₀ p₀ a.2) with hu
      set u' : Fin d → ℂ := A (l₀, p₀) (tupleVector p₀ p₀ a.1) with hu'
      have huu : t ⟨q₀, u⟩ = t ⟨q₀, u'⟩ :=
        Prod.ext ((t.coe_fst (ht₀ u)).trans (t.coe_fst (ht₀ u')).symm) hE
      exact ha (TotalSpace.mk_injective _ (t.injOn (ht₀ u) (ht₀ u') huu))
    filter_upwards [((h1'.prodMk h2').preimage_mem_nhds
      (isClosed_diagonal.isOpen_compl.mem_nhds hne))] with c hc hcR
    exact hc (congrArg (fun v : Fin d → ℂ => (t ⟨b c.1, v⟩).2) hcR)
  · change B x (tupleVector p₀ x.2 (c • a).2) = A x (tupleVector p₀ x.2 (c • a).1)
    rw [Prod.smul_fst, Prod.smul_snd, map_smul (tupleVector p₀ x.2), map_smul (tupleVector p₀ x.2),
      map_smul (B x), map_smul (A x)]
    exact congrArg _ h
  · dsimp only
    rw [Prod.smul_fst, Prod.smul_snd, map_smul, map_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, Pi.smul_apply, inner_smul_smul, inner_smul_smul, mul_add]
  · dsimp only
    rw [Prod.smul_fst, Prod.smul_snd, map_smul, map_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, Pi.smul_apply, mul_smul_comm, inner_smul_smul]
  · refine hpos _ _ (fun h0 => ha (Prod.ext (hzero _ h0) (hzero _ (hinj ?_)))) hmem
    rw [map_zero, show B (l₀, p₀) (tupleVector p₀ p₀ a.2) = _ from hmem, h0, map_zero]
  · filter_upwards [hC.2, hbase] with x hx hxe v w hvw
    obtain ⟨a, rfl⟩ := exists_tupleVector_eq hxe v
    obtain ⟨a', rfl⟩ := exists_tupleVector_eq hxe w
    exact hx (a, a') hvw

/-- The positivity condition and the bound together, near one tuple off `V`. -/
theorem exists_eventually_sum_sq_le_taming {Λ : Type*} [TopologicalSpace Λ]
    {J : Λ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJc : Continuous fun a : Λ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
      (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
    {l₀ : Λ} {p₀ : Fin d → S} (hp₀ : Injective p₀)
    (htame : ∀ v w : Fin d → ℂ, v ≠ 0 →
      mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) SymmetricProductSpace.mk p₀ w =
        J l₀ (SymmetricProductSpace.mk p₀)
          (mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) SymmetricProductSpace.mk p₀ v) →
      0 < ∑ k, g.inner (p₀ k) (Complex.I * v k) (w k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝 (l₀, p₀), ∀ v w : Fin d → ℂ,
      mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) SymmetricProductSpace.mk a.2 w =
        J a.1 (SymmetricProductSpace.mk a.2)
          (mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) SymmetricProductSpace.mk a.2 v) →
      ∑ k, (g.inner (a.2 k) (v k) (v k) + g.inner (a.2 k) (w k) (w k)) ≤
        C * ∑ k, g.inner (a.2 k) (Complex.I * v k) (w k) := by
  have hmk := (contMDiff_mk_real (S := S) (d := d)).continuous_tangentMap le_rfl
  refine exists_eventually_sum_sq_le_of_rel g (b := fun a => SymmetricProductSpace.mk a.2)
    (A := fun a => (J a.1 (SymmetricProductSpace.mk a.2) :
      (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (mkDeriv a.2))
    (B := fun a => mkDeriv a.2) (fun v => ?_) (fun v => ?_) (bijective_mkDeriv hp₀).1
    fun v w hv hvw => htame v w hv hvw
  · exact (hJc.comp (continuous_fst.prodMk (hmk.comp continuous_snd))).continuousAt
  · exact (hmk.comp continuous_snd).continuousAt

/-- **The constant of the taming condition.**  On the symmetric product of a compact surface let
structures depending continuously on a parameter be the complex structure on an open set `V`
around the diagonal and tame the form of `g` off it for the parameter `l₀`.  Then for one
constant, all parameters near `l₀` and all tuples of distinct points, if `dq w` is the image
under the structure of `dq v` then the sum of the squares of the components of `v` and `w` is at
most the constant times the sum of the `η(v_k, w_k)`. -/
theorem exists_forall_sum_sq_le_taming [CompactSpace S]
    {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hg : ∀ (x : S) (v w : ℂ),
      g.inner x (Complex.I * v) (Complex.I * w) = g.inner x v w)
    {Λ : Type*} [TopologicalSpace Λ]
    {J : Λ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJc : Continuous fun a : Λ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
      (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
    (hJV : ∀ l, ∀ x ∈ V, ∀ v : Fin d → ℂ, J l x v = Complex.I • v) {l₀ : Λ}
    (htame : ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V → ∀ v w : Fin d → ℂ, v ≠ 0 →
      mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) SymmetricProductSpace.mk p w =
        J l₀ (SymmetricProductSpace.mk p)
          (mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) SymmetricProductSpace.mk p v) →
      0 < ∑ k, g.inner (p k) (Complex.I * v k) (w k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ l in 𝓝 l₀, ∀ p : Fin d → S, Injective p → ∀ v w : Fin d → ℂ,
      mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) SymmetricProductSpace.mk p w =
        J l (SymmetricProductSpace.mk p)
          (mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) SymmetricProductSpace.mk p v) →
      0 ≤ ∑ k, g.inner (p k) (Complex.I * v k) (w k) ∧
      ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤
        C * ∑ k, g.inner (p k) (Complex.I * v k) (w k) := by
  have hK : IsCompact ((SymmetricProductSpace.mk : (Fin d → S) → _) ⁻¹' V)ᶜ :=
    (hV.preimage SymmetricProductSpace.mk.continuous).isClosed_compl.isCompact
  have hinj : ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V → Injective p := fun p hp =>
    not_not.1 fun h => hp (hdiag ⟨p, h, rfl⟩)
  choose! C hCpos hC using fun p (hp : p ∈ ((SymmetricProductSpace.mk : (Fin d → S) → _) ⁻¹' V)ᶜ) =>
    exists_eventually_sum_sq_le_taming g hJc (l₀ := l₀) (hinj p hp) (htame p hp)
  choose! A hA B hB hAB using fun p hp => mem_nhds_prod_iff.1 (hC p hp)
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover B fun p hp => hB p hp
  have hpos : (0 : ℝ) < 2 + ∑ p ∈ t, |C p| := by positivity
  refine ⟨2 + ∑ p ∈ t, |C p|, hpos, ?_⟩
  filter_upwards [(biInter_finset_mem t).2 fun p hp => hA p (htK p hp)] with l hl p hp v w hvw
  have key : ∀ u : Fin d → ℂ, 0 ≤ ∑ k, g.inner (p k) (u k) (u k) := fun u => by
    by_cases hu : u = 0
    · subst hu
      exact (Finset.sum_eq_zero fun k _ => map_zero (g.inner (p k) (0 : ℂ))).ge
    · exact (sum_inner_self_pos g p hu).le
  suffices h : ∃ M ≤ 2 + ∑ p ∈ t, |C p|,
      ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤
        M * ∑ k, g.inner (p k) (Complex.I * v k) (w k) ∧
      0 ≤ ∑ k, g.inner (p k) (Complex.I * v k) (w k) by
    obtain ⟨M, hM, hle, h0⟩ := h
    exact ⟨h0, hle.trans (mul_le_mul_of_nonneg_right hM h0)⟩
  by_cases hpV : SymmetricProductSpace.mk p ∈ V
  · have hw : w = Complex.I • v := by
      refine (SymmetricProductSpace.bijective_mfderiv_mk hp).1 ?_
      rw [← HeegaardFloer.ComplexStructurePath.mfderiv_mk_real,
        ← HeegaardFloer.ComplexStructurePath.mfderiv_mk_real]
      refine (show _ = _ from hvw).trans ((hJV l _ hpV _).trans ?_)
      exact (congrArg (fun u : Fin d → ℂ => Complex.I • u)
          (HeegaardFloer.ComplexStructurePath.mfderiv_mk_real p v)).trans
        ((map_smul _ Complex.I v).symm.trans
          (HeegaardFloer.ComplexStructurePath.mfderiv_mk_real p _).symm)
    subst hw
    refine ⟨2, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _), ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hg, Finset.mul_sum]
      exact (Finset.sum_congr rfl fun k _ => by ring).le
    · simp only [Pi.smul_apply, smul_eq_mul, hg]
      exact key v
  · obtain ⟨p₀, hp₀, hp₀B⟩ := mem_iUnion₂.1 (ht hpV)
    have hle := hAB p₀ (htK p₀ hp₀) (mk_mem_prod (mem_iInter₂.1 hl p₀ hp₀) hp₀B) v w hvw
    refine ⟨C p₀, ((le_abs_self _).trans (Finset.single_le_sum (fun q _ => abs_nonneg (C q))
      hp₀)).trans (le_add_of_nonneg_left zero_le_two), hle, ?_⟩
    have hlhs : 0 ≤ ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) := by
      rw [Finset.sum_add_distrib]
      exact add_nonneg (key v) (key w)
    exact nonneg_of_mul_nonneg_right (hlhs.trans hle) (hCpos p₀ (htK p₀ hp₀))

/-- Over a compact set of parameters nearly symmetric structures have one constant of taming. -/
theorem exists_forall_sum_sq_le_taming_of_isCompact [CompactSpace S]
    {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hg : ∀ (x : S) (v w : ℂ),
      g.inner x (Complex.I * v) (Complex.I * w) = g.inner x v w)
    {Λ : Type*} [TopologicalSpace Λ] {K : Set Λ} (hK : IsCompact K)
    {J : Λ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJc : ContinuousOn (fun a : Λ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
      (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) (K ×ˢ univ))
    (hJV : ∀ l ∈ K, ∀ x ∈ V, ∀ v : Fin d → ℂ, J l x v = Complex.I • v)
    (htame : ∀ l ∈ K, ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V →
      ∀ v w : Fin d → ℂ, v ≠ 0 →
      mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) SymmetricProductSpace.mk p w =
        J l (SymmetricProductSpace.mk p)
          (mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) SymmetricProductSpace.mk p v) →
      0 < ∑ k, g.inner (p k) (Complex.I * v k) (w k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ l ∈ K, ∀ p : Fin d → S, Injective p → ∀ v w : Fin d → ℂ,
      mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) SymmetricProductSpace.mk p w =
        J l (SymmetricProductSpace.mk p)
          (mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) SymmetricProductSpace.mk p v) →
      0 ≤ ∑ k, g.inner (p k) (Complex.I * v k) (w k) ∧
      ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤
        C * ∑ k, g.inner (p k) (Complex.I * v k) (w k) := by
  have hJK : Continuous fun a : K × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
      (⟨a.2.1, J (a.1 : Λ) a.2.1 a.2.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :=
    hJc.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun a => mk_mem_prod a.1.2 (mem_univ _)
  choose C hC0 hC using fun l : K =>
    exists_forall_sum_sq_le_taming g hV hdiag hg (J := fun l : K => J l) hJK
      (fun l x hx v => hJV l l.2 x hx v) (l₀ := l) (htame l l.2)
  have hKc : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover _ fun l _ => hC l
  have hsum : 0 ≤ ∑ l ∈ t, C l := Finset.sum_nonneg fun l _ => (hC0 l).le
  refine ⟨∑ l ∈ t, C l + 1, by linarith, fun l hl p hp v w hvw => ?_⟩
  obtain ⟨i, hi, hl'⟩ := mem_iUnion₂.1 (ht (mem_univ ⟨l, hl⟩))
  obtain ⟨h0, hle⟩ := hl' p hp v w hvw
  exact ⟨h0, hle.trans (mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (fun j _ => (hC0 j).le) hi).trans (le_add_of_nonneg_right zero_le_one))
    h0)⟩

/-- A path of nearly symmetric structures has one constant of taming for all its parameters. -/
theorem exists_forall_sum_sq_le_taming_of_path [CompactSpace S]
    {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hg : ∀ (x : S) (v w : ℂ),
      g.inner x (Complex.I * v) (Complex.I * w) = g.inner x v w)
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : HeegaardFloer.IsNearlySymmetricPathFor
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) V g J) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Fin d → S, Injective p → ∀ v w : Fin d → ℂ,
      mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) SymmetricProductSpace.mk p w =
        J s (SymmetricProductSpace.mk p)
          (mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) SymmetricProductSpace.mk p v) →
      0 ≤ ∑ k, g.inner (p k) (Complex.I * v k) (w k) ∧
      ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤
        C * ∑ k, g.inner (p k) (Complex.I * v k) (w k) :=
  exists_forall_sum_sq_le_taming_of_isCompact g hV hdiag hg isCompact_Icc hJ.1.2.continuousOn
    hJ.2.1 hJ.2.2

/-- Off an open set around the diagonal the derivative of the quotient map is bounded below. -/
theorem exists_forall_sum_sq_le_inner_mkDeriv [CompactSpace S]
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V → ∀ v : Fin d → ℂ,
      ∑ k, g.inner (p k) (v k) (v k) ≤
        C * G.inner (SymmetricProductSpace.mk p) (mkDeriv p v) (mkDeriv p v) := by
  have hinj : ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V → Injective p := fun p hp =>
    not_not.1 fun h => hp (hdiag ⟨p, h, rfl⟩)
  have hloc : ∀ p₀ : Fin d → S, SymmetricProductSpace.mk p₀ ∉ V →
      ∃ C, 0 < C ∧ ∀ᶠ p in 𝓝 p₀, ∀ v : Fin d → ℂ, ∑ k, g.inner (p k) (v k) (v k) ≤
        C * G.inner (SymmetricProductSpace.mk p) (mkDeriv p v) (mkDeriv p v) := by
    intro p₀ hp₀
    set e := trivializationAt (Fin d → ℂ) (TangentSpace (tupleModel d)) p₀ with he
    have hbase : e.baseSet ∈ 𝓝 p₀ :=
      e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' p₀)
    refine (exists_eventually_forall_le_mul (x₀ := p₀) hbase
      (f := fun b => ∑ k, g.inner (b.1 k) (tupleVector p₀ b.1 b.2 k) (tupleVector p₀ b.1 b.2 k))
      (h := fun b => G.inner (SymmetricProductSpace.mk b.1) (mkDeriv b.1 (tupleVector p₀ b.1 b.2))
        (mkDeriv b.1 (tupleVector p₀ b.1 b.2)))
      (R := univ)
      (fun a => tendsto_finsetSum _ fun k _ => continuousAt_inner_surface g
        (continuousAt_tupleVector_apply p₀ a k) (continuousAt_tupleVector_apply p₀ a k))
      (fun a => continuousAt_inner_symmetricProduct G
        ((contMDiff_mk_real.continuous_tangentMap le_rfl).continuousAt.comp
          (continuousAt_tupleVector p₀ a)))
      (fun a ha => absurd (mem_univ _) ha) (fun p _ v c h => h)
      (fun p _ v c => ?_) (fun p _ v c => ?_) (fun v hv _ => ?_)).imp fun C hC => ⟨hC.1, ?_⟩
    · dsimp only
      rw [map_smul (tupleVector p₀ p), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => inner_smul_smul g _ c _ _
    · suffices h : ∀ B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ, ∀ y : Fin d → ℂ,
          B (c • y) (c • y) = c ^ 2 * B y y by
        dsimp only
        rw [map_smul (tupleVector p₀ p), map_smul (mkDeriv p)]
        exact h (G.inner _) _
      intro B y
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    · refine G.pos _ _ fun h0 => hv ?_
      have h1 : tupleVector p₀ p₀ v = 0 :=
        (bijective_mkDeriv (hinj p₀ hp₀)).1 (h0.trans (map_zero (mkDeriv p₀)).symm)
      rw [← e.continuousLinearMapAt_symmL (R := ℝ)
        (FiberBundle.mem_baseSet_trivializationAt' p₀) v]
      exact (congrArg _ h1).trans (map_zero _)
    · filter_upwards [hC.2, hbase] with p hp hpe v
      obtain ⟨a, rfl⟩ := exists_tupleVector_eq hpe v
      exact hp a (mem_univ _)
  have hK : IsCompact ((SymmetricProductSpace.mk : (Fin d → S) → _) ⁻¹' V)ᶜ :=
    (hV.preimage SymmetricProductSpace.mk.continuous).isClosed_compl.isCompact
  choose! C hC0 hC using hloc
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover _ fun p hp => hC p hp
  refine ⟨∑ p ∈ t, |C p|, Finset.sum_nonneg fun p _ => abs_nonneg _, fun p hp v => ?_⟩
  obtain ⟨p₀, hp₀, hp'⟩ := mem_iUnion₂.1 (ht hp)
  refine (hp' v).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact (le_abs_self _).trans (Finset.single_le_sum (fun q _ => abs_nonneg (C q)) hp₀)
  · by_cases hv : mkDeriv p v = 0
    · rw [hv]
      exact (map_zero (G.inner (SymmetricProductSpace.mk p) (0 : Fin d → ℂ))).ge
    · exact (G.pos _ (mkDeriv p v) hv).le

/-! ### Tamed fields -/

/-- The field `F` of endomorphisms of the tangent spaces of `Sym^d(S)` is tamed with the
constant `C`: where `dq w = F (dq v)` at a tuple of distinct points, the squared lengths of
`dq v` and `dq w` for `G` are at most `C` times the sum of the areas of `v` and `w` in the
factors, and off `V` the squares of the components of `v` and `w` are at most `C` times the
squared lengths of their images. -/
def IsTamedField
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (V : Set (SymmetricProductSpace S d)) (C : ℝ)
    (F : ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) : Prop :=
  ∀ p : Fin d → S, Injective p → ∀ v w : Fin d → ℂ,
    mkDeriv p w = F (SymmetricProductSpace.mk p) (mkDeriv p v) →
    0 ≤ factorArea g p v w ∧
    G.inner (SymmetricProductSpace.mk p) (mkDeriv p v) (mkDeriv p v) +
        G.inner (SymmetricProductSpace.mk p) (mkDeriv p w) (mkDeriv p w) ≤
      C * factorArea g p v w ∧
    (SymmetricProductSpace.mk p ∉ V →
      ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤
        C * (G.inner (SymmetricProductSpace.mk p) (mkDeriv p v) (mkDeriv p v) +
          G.inner (SymmetricProductSpace.mk p) (mkDeriv p w) (mkDeriv p w)))

/-- Fields that tame the form of `g` with one constant are tamed fields with one constant for
every metric on the symmetric product. -/
theorem exists_isTamedField_of_taming [CompactSpace S]
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    {C₁ : ℝ} (h₁ : 0 < C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ∀ x : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x,
      (∀ p : Fin d → S, Injective p → ∀ v w : Fin d → ℂ,
        mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) SymmetricProductSpace.mk p w =
          F (SymmetricProductSpace.mk p)
            (mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) SymmetricProductSpace.mk p v) →
        0 ≤ ∑ k, g.inner (p k) (Complex.I * v k) (w k) ∧
        ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤
          C₁ * ∑ k, g.inner (p k) (Complex.I * v k) (w k)) →
      IsTamedField g G V C F := by
  obtain ⟨C₂, h₂, hC₂⟩ := exists_forall_inner_mfderiv_mk_le g G
  obtain ⟨C₃, h₃, hC₃⟩ := exists_forall_sum_sq_le_inner_mkDeriv g G hV hdiag
  refine ⟨C₂ * C₁ + C₃ + 1, by positivity, fun F hF p hp v w hvw => ?_⟩
  obtain ⟨h0, hle⟩ := hF p hp v w hvw
  change 0 ≤ factorArea g p v w at h0
  change _ ≤ C₁ * factorArea g p v w at hle
  rw [Finset.sum_add_distrib] at hle
  have hG : G.inner (SymmetricProductSpace.mk p) (mkDeriv p v) (mkDeriv p v) +
      G.inner (SymmetricProductSpace.mk p) (mkDeriv p w) (mkDeriv p w) ≤
      C₂ * (C₁ * factorArea g p v w) :=
    (add_le_add (hC₂ p v) (hC₂ p w)).trans
      (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hle h₂)
  have hG0 : 0 ≤ G.inner (SymmetricProductSpace.mk p) (mkDeriv p v) (mkDeriv p v) +
      G.inner (SymmetricProductSpace.mk p) (mkDeriv p w) (mkDeriv p w) := by
    refine add_nonneg ?_ ?_
    all_goals
      generalize mkDeriv p _ = y
      by_cases hy : y = 0
      · subst hy
        exact (map_zero (G.inner (SymmetricProductSpace.mk p) (0 : Fin d → ℂ))).ge
      · exact (G.pos _ y hy).le
  refine ⟨h0, hG.trans ?_, fun hpV => ?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) h0
  · rw [Finset.sum_add_distrib]
    refine (add_le_add (hC₃ p hpV v) (hC₃ p hpV w)).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_right (by linarith [mul_nonneg h₂ h₁.le]) hG0

variable {g} in
/-- A field tamed with a constant is tamed with a larger one. -/
theorem IsTamedField.mono
    {G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {V : Set (SymmetricProductSpace S d)} {C C' : ℝ} (hC : C ≤ C')
    {F : ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (h : IsTamedField g G V C F) : IsTamedField g G V C' F := by
  intro p hp v w hvw
  obtain ⟨h0, hle, hoff⟩ := h p hp v w hvw
  refine ⟨h0, hle.trans (mul_le_mul_of_nonneg_right hC h0), fun hV =>
    (hoff hV).trans (mul_le_mul_of_nonneg_right hC ?_)⟩
  refine add_nonneg ?_ ?_
  all_goals
    generalize mkDeriv p _ = y
    by_cases hy : y = 0
    · subst hy
      exact (map_zero (G.inner (SymmetricProductSpace.mk p) (0 : Fin d → ℂ))).ge
    · exact (G.pos _ y hy).le

/-- Nearly symmetric structures over a compact set of parameters are fields tamed with one
constant. -/
theorem exists_isTamedField_of_isCompact [CompactSpace S]
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hg : ∀ (x : S) (v w : ℂ),
      g.inner x (Complex.I * v) (Complex.I * w) = g.inner x v w)
    {Λ : Type*} [TopologicalSpace Λ] {K : Set Λ} (hK : IsCompact K)
    {J : Λ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJc : ContinuousOn (fun a : Λ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
      (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) (K ×ˢ univ))
    (hJV : ∀ l ∈ K, ∀ x ∈ V, ∀ v : Fin d → ℂ, J l x v = Complex.I • v)
    (htame : ∀ l ∈ K, ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V →
      ∀ v w : Fin d → ℂ, v ≠ 0 →
      mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) SymmetricProductSpace.mk p w =
        J l (SymmetricProductSpace.mk p)
          (mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) SymmetricProductSpace.mk p v) →
      0 < ∑ k, g.inner (p k) (Complex.I * v k) (w k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ l ∈ K, IsTamedField g G V C (J l) := by
  obtain ⟨C₁, h₁, hC₁⟩ :=
    exists_forall_sum_sq_le_taming_of_isCompact g hV hdiag hg hK hJc hJV htame
  obtain ⟨C, h, hC⟩ := exists_isTamedField_of_taming g G hV hdiag h₁
  exact ⟨C, h, fun l hl => hC (J l) (hC₁ l hl)⟩

/-- A path of nearly symmetric structures consists of fields tamed with one constant. -/
theorem exists_isTamedField_of_path [CompactSpace S]
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hg : ∀ (x : S) (v w : ℂ),
      g.inner x (Complex.I * v) (Complex.I * w) = g.inner x v w)
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : HeegaardFloer.IsNearlySymmetricPathFor
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) V g J) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0 : ℝ) 1, IsTamedField g G V C (J s) := by
  obtain ⟨C₁, h₁, hC₁⟩ := exists_forall_sum_sq_le_taming_of_path g hV hdiag hg hJ
  obtain ⟨C, h, hC⟩ := exists_isTamedField_of_taming g G hV hdiag h₁
  exact ⟨C, h, fun s hs => hC (J s) (hC₁ s hs)⟩

/-- Along a map of the plane that satisfies the equation of a tamed field at a point where its
value has distinct points, the density of the area is non-negative and bounds the square of the
derivative. -/
theorem IsTamedField.inner_planeDeriv_le
    {G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {V : Set (SymmetricProductSpace S d)} {C : ℝ}
    {F : ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hF : IsTamedField g G V C F) {u : ℂ → SymmetricProductSpace S d} {z : ℂ}
    (hz : (SymmetricProductSpace.points (u z)).Nodup)
    (he : planeDeriv u z Complex.I = F (u z) (planeDeriv u z 1)) :
    0 ≤ areaDensity g u z ∧
      G.inner (u z) (planeDeriv u z 1) (planeDeriv u z 1) +
          G.inner (u z) (planeDeriv u z Complex.I) (planeDeriv u z Complex.I) ≤
        C * areaDensity g u z := by
  obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (u z)
  have hinj : Injective p := SymmetricProductSpace.nodup_points_mk.1 (hp ▸ hz)
  obtain ⟨v, w, hl⟩ := exists_isVectorLift hp hinj
  have hvw : mkDeriv p w = F (SymmetricProductSpace.mk p) (mkDeriv p v) := by
    rw [hl.2.2.1, hl.2.2.2, he, hp]
  obtain ⟨h0, hle, -⟩ := hF p hinj v w hvw
  rw [areaDensity_eq_of_lift hl]
  rw [hl.2.2.1, hl.2.2.2, hp] at hle
  exact ⟨h0, hle⟩

end FloerAnalysis
