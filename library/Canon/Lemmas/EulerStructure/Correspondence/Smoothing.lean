/-
Smooth approximations of continuous vector fields, and the traces of the zeros of continuous fields.
-/
import Canon.Lemmas.EulerStructure.Correspondence.Linked
import Canon.Lemmas.EulerStructure.Correspondence.Outward
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# The traces of the zeros of continuous vector fields

Finitely many continuous vector fields on a compact manifold, which point outwards along the
boundary and are smooth near their zeros, these being nondegenerate, are approximated by regular
fields which agree near the boundary.  So there are chains which join their zeros to a common chain,
and the chains of two fields which are nowhere opposite off an open set differ by a boundary and a
chain of the open set.

## Main definitions

* `VectorFieldTrace.IsTraceable`: the continuous fields.

## Main results

* `VectorFieldTrace.exists_regular_model`: the approximation of one field.
* `VectorFieldTrace.exists_chains`: the chains.
-/

universe u

open Set Filter Bundle AlgebraicTopology SmoothEulerStructure
open scoped Manifold Topology ContDiff

noncomputable section

namespace VectorFieldTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

variable (I) in
/-- The differential of a map to a vector space, with values in this space. -/
def push (e : M → F) (x : M) : TangentSpace I x →L[ℝ] F := mfderiv I 𝓘(ℝ, F) e x

/-- The images of continuous tangent vectors under the differential of a map to a vector space are
continuous. -/
theorem continuous_push (he : ContMDiff I 𝓘(ℝ, F) 1 e) {X : Type*} [TopologicalSpace X]
    {p : X → M} {σ : ∀ x : X, TangentSpace I (p x)}
    (hσ : Continuous fun x => (⟨p x, σ x⟩ : TangentBundle I M)) :
    Continuous fun x => push I e (p x) (σ x) := by
  have h := (he.continuous_tangentMap le_rfl).comp hσ
  rw [← continuousOn_univ] at h ⊢
  exact (Manifold.continuousOn_tangent_modelSpace_iff.1 h).2

/-- The points over which a continuous family of fields, indexed by a compact set, has no zeros form
an open set. -/
theorem isOpen_setOf_forall_ne_zero {T : Type*} [TopologicalSpace T] {K : Set T} (hK : IsCompact K)
    {Q : T → ∀ x : M, TangentSpace I x}
    (hQ : Continuous fun z : T × M => (⟨z.2, Q z.1 z.2⟩ : TangentBundle I M)) :
    IsOpen {x | ∀ t ∈ K, Q t x ≠ 0} := by
  refine isOpen_iff_eventually.2 fun x hx => ?_
  refine hK.eventually_forall_of_forall_eventually fun t ht => ?_
  have h1 : IsOpen {z : T × M | Q z.1 z.2 ≠ 0} :=
    Manifold.isOpen_setOf_tangent_ne_zero (p := Prod.snd) hQ
  exact (continuous_swap.tendsto (x, t)).eventually (h1.mem_nhds (hx t ht))

variable [CompactSpace M]

/-- A continuous family of fields without zeros over a closed set is bounded below there. -/
theorem eventually_le_norm_push (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, F) e x)) {f g : ∀ x : M, TangentSpace I x}
    (hf : Continuous fun x => (⟨x, f x⟩ : TangentBundle I M))
    (hg : Continuous fun x => (⟨x, g x⟩ : TangentBundle I M)) {A : Set M} (hA : IsClosed A)
    (h : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • f x + t • g x ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1,
      ε ≤ ‖push I e x ((1 - t) • f x + t • g x)‖ := by
  have hc : Continuous fun z : M × ℝ => ‖push I e z.1 ((1 - z.2) • f z.1 + z.2 • g z.1)‖ :=
    (continuous_push he (p := Prod.fst) (Manifold.continuous_tangent_smul_add_smul
      (p := Prod.fst) (hf.comp continuous_fst) (hg.comp continuous_fst) (by fun_prop)
      continuous_snd)).norm
  have hcomp : IsCompact (A ×ˢ Icc (0 : ℝ) 1) := hA.isCompact.prod isCompact_Icc
  rcases (A ×ˢ Icc (0 : ℝ) 1).eq_empty_or_nonempty with h0 | h0
  · exact Eventually.of_forall fun ε x hx t ht => (h0.le ⟨hx, ht⟩ : (x, t) ∈ (∅ : Set _)).elim
  obtain ⟨z, hz, hmin⟩ := hcomp.exists_isMinOn h0 hc.continuousOn
  have hpos : 0 < ‖push I e z.1 ((1 - z.2) • f z.1 + z.2 • g z.1)‖ := by
    refine norm_pos_iff.2 fun h1 => h z.1 hz.1 z.2 hz.2 (hinj z.1 ?_)
    exact h1.trans (map_zero (push I e z.1)).symm
  filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε x hx t ht
  exact hε.2.le.trans (hmin (⟨hx, ht⟩ : (x, t) ∈ A ×ˢ Icc (0 : ℝ) 1))

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M]

/-- **Smooth approximation.**  A continuous field which points outwards along the boundary and is
smooth near a closed set is approximated by a smooth field which points outwards as well and agrees
with it on this set. -/
theorem exists_contMDiff_approx (he : ContMDiff I 𝓘(ℝ, F) 1 e) {f : ∀ x : M, TangentSpace I x}
    (hf : Continuous fun x => (⟨x, f x⟩ : TangentBundle I M))
    (hfb : ∀ x ∈ I.boundary M, IsOutward I x (f x)) {D Q : Set M} (hD : IsClosed D)
    (hQ : IsOpen Q) (hDQ : D ⊆ Q)
    (hfQ : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, f x⟩ : TangentBundle I M)) Q) {ε : ℝ}
    (hε : 0 < ε) : ∃ w : ∀ x : M, TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, w x⟩ : TangentBundle I M)) ∧
        (∀ x ∈ I.boundary M, IsOutward I x (w x)) ∧ (∀ x ∈ D, w x = f x) ∧
          ∀ x, ‖push I e x (w x) - push I e x (f x)‖ < ε := by
  have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ w : ∀ x : M, TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, w x⟩ : TangentBundle I M)) U ∧
        ∀ y ∈ U, w y ∈ {v : TangentSpace I y | (y ∈ I.boundary M → IsOutward I y v) ∧
          (y ∈ D → v = f y) ∧ ‖push I e y v - push I e y (f y)‖ < ε} := by
    intro x₀
    by_cases hx₀ : x₀ ∈ Q
    · exact ⟨Q, hQ.mem_nhds hx₀, f, hfQ, fun y _ => ⟨hfb y, fun _ => rfl, by simpa using hε⟩⟩
    -- a constant field of the chart
    let v₀ : E := f x₀
    have hs := contMDiffOn_constField (I := I) (c := x₀) (s := v₀)
    have hc : ContinuousOn (fun y => push I e y (constField I x₀ v₀ y))
        (extChartAt I x₀).source := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_push he (p := fun y : (extChartAt I x₀).source => (y : M))
        (continuousOn_iff_continuous_domRestrict.1 hs.continuousOn)
    have h0 : constField I x₀ v₀ x₀ = f x₀ :=
      tangentCoordChange_self (I := I) (v := v₀) (mem_extChartAt_source x₀)
    have h1 : ∀ᶠ y in 𝓝 x₀, ‖push I e y (constField I x₀ v₀ y) - push I e y (f y)‖ < ε := by
      have h2 := ((hc.continuousAt (extChartAt_source_mem_nhds x₀)).sub
        (continuous_push he (p := id) hf).continuousAt).norm
      refine h2.eventually_lt continuousAt_const ?_
      simpa [h0] using hε
    refine ⟨_, inter_mem (extChartAt_source_mem_nhds (I := I) x₀)
      (inter_mem (eventually_isOutward_constField (hfb x₀))
        (inter_mem (hD.isOpen_compl.mem_nhds fun h => hx₀ (hDQ h)) h1)), _,
      hs.mono inter_subset_left, fun y hy => ⟨hy.2.1, fun h => (hy.2.2.1 h).elim, hy.2.2.2⟩⟩
  have hconv : ∀ y : M, Convex ℝ {v : TangentSpace I y | (y ∈ I.boundary M → IsOutward I y v) ∧
      (y ∈ D → v = f y) ∧ ‖push I e y v - push I e y (f y)‖ < ε} :=
    fun y v hv w hw a b ha hb hab => by
    refine ⟨fun hy => convex_setOf_isOutward y (hv.1 hy) (hw.1 hy) ha hb hab, fun hy => ?_, ?_⟩
    · rw [hv.2.1 hy, hw.2.1 hy, ← add_smul, hab, one_smul]
    · have h1 := convex_ball (push I e y (f y)) ε (mem_ball_iff_norm.2 hv.2.2)
        (mem_ball_iff_norm.2 hw.2.2) ha hb hab
      rwa [mem_ball_iff_norm, ← map_smul, ← map_smul, ← map_add] at h1
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (F_fiber := E) (n := ⊤)
    (TangentSpace I : M → Type _) _ hconv hloc
  exact ⟨s, s.contMDiff, fun x => (hs x).1, fun x => (hs x).2.1, fun x => (hs x).2.2⟩

variable (I) in
/-- The continuous vector fields whose zeros are traced: they point outwards along the boundary, and
near every zero they are smooth with a nondegenerate zero. -/
structure IsTraceable (f : ∀ x : M, TangentSpace I x) : Prop where
  continuous : Continuous fun x => (⟨x, f x⟩ : TangentBundle I M)
  isOutward : ∀ x ∈ I.boundary M, IsOutward I x (f x)
  contMDiffAt : ∀ x, f x = 0 → ∀ᶠ z in 𝓝 x,
    ContMDiffAt I I.tangent ∞ (fun x => (⟨x, f x⟩ : TangentBundle I M)) z
  index_ne_zero : ∀ x, f x = 0 → index I f x ≠ 0

/-- **A regular model.**  A continuous field is approximated by a regular field which has the same
zeros, points outwards along the boundary, and is nowhere opposite to given continuous fields over
given closed sets if the continuous field is so. -/
theorem exists_regular_model {f : ∀ x : M, TangentSpace I x} (hf : IsTraceable I f) {ι : Type*}
    [Finite ι] {g : ι → ∀ x : M, TangentSpace I x}
    (hg : ∀ i, Continuous fun x => (⟨x, g i x⟩ : TangentBundle I M)) {A : ι → Set M}
    (hA : ∀ i, IsClosed (A i))
    (h : ∀ i, ∀ x ∈ A i, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • g i x + t • f x ≠ 0) :
    ∃ w : ∀ x : M, TangentSpace I x, IsRegular I w ∧ (∀ x ∈ I.boundary M, IsOutward I x (w x)) ∧
      (∀ x, w x = 0 → f x = 0) ∧ (∀ x, f x = 0 → ∀ᶠ z in 𝓝 x, w z = f z) ∧
      ∀ i, ∀ x ∈ A i, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • g i x + t • w x ≠ 0 := by
  obtain ⟨n, e, hes, -, hinj⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have he : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 e := hes.of_le (by simp)
  -- a neighbourhood of the zeros where the field is smooth
  have hQ : IsOpen {x | ∀ᶠ z in 𝓝 x,
      ContMDiffAt I I.tangent ∞ (fun x => (⟨x, f x⟩ : TangentBundle I M)) z} :=
    isOpen_setOfPred_eventually_nhds
  have hz : IsClosed {x | f x = 0} := by
    have := (Manifold.isOpen_setOf_tangent_ne_zero (p := id) hf.continuous).isClosed_compl
    convert this using 1
    ext x
    simp
  obtain ⟨V, hV, hzV, hVQ⟩ := normal_exists_closure_subset hz hQ hf.contMDiffAt
  -- a bound for the approximation
  have hε1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ∀ x ∈ A i, ∀ t ∈ Icc (0 : ℝ) 1,
      ε ≤ ‖push I e x ((1 - t) • g i x + t • f x)‖ :=
    eventually_all.2 fun i => eventually_le_norm_push he hinj (hg i) hf.continuous (hA i) (h i)
  have hε2 := eventually_le_norm_push he hinj hf.continuous hf.continuous hV.isClosed_compl
    fun x hx t _ h1 => hx (hzV (by simpa [← add_smul] using h1))
  obtain ⟨ε, ⟨hε, hεV⟩, hε0⟩ := ((hε1.and hε2).and self_mem_nhdsWithin).exists
  obtain ⟨w, hw, hwb, hwV, hwε⟩ := exists_contMDiff_approx he hf.continuous hf.isOutward
    isClosed_closure hQ hVQ (fun x hx => hx.self_of_nhds.contMDiffWithinAt) hε0
  have hwf : ∀ x, f x = 0 → ∀ᶠ z in 𝓝 x, w z = f z := fun x hx => by
    filter_upwards [hV.mem_nhds (hzV hx)] with z hz using hwV z (subset_closure hz)
  have hfw : ∀ x, w x = 0 → f x = 0 := fun x hx => by
    by_cases hxV : x ∈ V
    · rw [← hwV x (subset_closure hxV), hx]
    · have h1 := hεV x hxV 1 (by simp)
      have h2 := hwε x
      rw [hx, map_zero, zero_sub, norm_neg] at h2
      exact absurd h2 (not_lt.2 (by simpa using h1))
  refine ⟨w, ⟨hw, fun x hx => ?_, fun x hx => ?_⟩, hwb, hfw, hwf, fun i x hx t ht h1 => ?_⟩
  · by_contra hxi
    have hxb := (I.isBoundaryPoint_iff_not_isInteriorPoint x).2 hxi
    exact (hwb x hxb).ne_zero hxb hx
  · rw [index_congr (hwf x (hfw x hx))]
    exact hf.index_ne_zero x (hfw x hx)
  · have h2 := hε i x hx t ht
    have h3 : push I e x ((1 - t) • g i x + t • f x) =
        -(t • (push I e x (w x) - push I e x (f x))) := by
      have h4 := congrArg (push I e x) h1
      rw [map_zero, map_add, map_smul, map_smul] at h4
      rw [map_add, map_smul, map_smul, smul_sub, neg_sub, ← sub_eq_zero, ← h4]
      abel
    rw [h3, norm_neg, norm_smul, Real.norm_of_nonneg ht.1] at h2
    have h5 := hwε x
    nlinarith [ht.2, norm_nonneg (push I e x (w x) - push I e x (f x))]

/-- **Regular models.**  Finitely many continuous fields are approximated by regular fields which
agree with a given outward field `w₀` near the boundary, have the same zeros, are nowhere opposite
to the continuous fields and are linked as the continuous fields are nowhere opposite.  The regular
fields which agree with `w₀` off a given compact set of interior points are kept. -/
theorem exists_models {w₀ : ∀ x : M, TangentSpace I x}
    (hw₀ : ContMDiff I I.tangent ∞ fun x => (⟨x, w₀ x⟩ : TangentBundle I M))
    (hw₀b : ∀ x ∈ I.boundary M, IsOutward I x (w₀ x)) {C₀ : Set M} (hC₀ : IsCompact C₀)
    (hC₀i : C₀ ⊆ I.interior M) {ι : Type*} [Finite ι] {f f' : ι → ∀ x : M, TangentSpace I x}
    (hf : ∀ i, IsTraceable I (f i)) (hf' : ∀ i, IsTraceable I (f' i)) {O : ι → Set M}
    (hO : ∀ i, IsOpen (O i))
    (h : ∀ i, ∀ x ∉ O i, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • f i x + t • f' i x ≠ 0) :
    ∃ C : Set M, IsCompact C ∧ C ⊆ I.interior M ∧ C₀ ⊆ C ∧
      ∃ Ψ : (∀ x : M, TangentSpace I x) → ∀ x : M, TangentSpace I x,
        (∀ g ∈ regularOff w₀ C₀, Ψ g = g) ∧
        (∀ i, zeroChain I (Ψ (f i)) = zeroChain I (f i) ∧
          zeroChain I (Ψ (f' i)) = zeroChain I (f' i) ∧
          Linked w₀ C (LinearMap.range ((intChains M).d 2 1).hom ⊔ carriedChains (O i) 1)
            (Ψ (f i)) (Ψ (f' i))) ∧
        ∀ g ∈ range f ∪ range f', ∀ x, g x ≠ 0 →
          ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • g x + t • Ψ g x ≠ 0 := by
  obtain ⟨n, e, hes, -, hinj⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have he : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 e := hes.of_le (by simp)
  have hbd : IsClosed (I.boundary M) := I.isClosed_boundary (n := 1) one_ne_zero
  -- the points where the triangles do not meet zero
  let tri : ι → ℝ × ℝ → ∀ x : M, TangentSpace I x := fun i z x =>
    (1 - z.1) • ((1 - z.2) • f i x + z.2 • f' i x) + z.1 • w₀ x
  let N : Set M := (⋂ i, {x | ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, tri i z x ≠ 0}) ∩ C₀ᶜ
  have hN : IsOpen N := IsOpen.inter (isOpen_iInter_of_finite fun i =>
    isOpen_setOf_forall_ne_zero (isCompact_Icc.prod isCompact_Icc) (by
      refine Manifold.continuous_tangent_smul_add_smul (p := Prod.snd)
        (Manifold.continuous_tangent_smul_add_smul (p := Prod.snd)
          ((hf i).continuous.comp continuous_snd) ((hf' i).continuous.comp continuous_snd)
          (by fun_prop) (by fun_prop)) (hw₀.continuous.comp continuous_snd)
        (by fun_prop) (by fun_prop))) hC₀.isClosed.isOpen_compl
  have hNb : I.boundary M ⊆ N := fun x hx => by
    refine ⟨mem_iInter.2 fun i z hz => ?_, fun hxC =>
      (I.isBoundaryPoint_iff_not_isInteriorPoint x).1 hx (hC₀i hxC)⟩
    have h1 := convex_setOf_isOutward x ((hf i).isOutward x hx) ((hf' i).isOutward x hx)
      (sub_nonneg.2 hz.2.2) hz.2.1 (sub_add_cancel _ _)
    exact IsOutward.ne_zero hx (convex_setOf_isOutward x h1 (hw₀b x hx)
      (sub_nonneg.2 hz.1.2) hz.1.1 (sub_add_cancel _ _))
  obtain ⟨ψ, hψ0, hψ1, hψI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := ⊤)
    hN.isClosed_compl hbd (disjoint_left.2 fun x hx hx' => hx (hNb hx'))
  -- the fields made equal near the boundary
  let S : Set (∀ x : M, TangentSpace I x) := range f ∪ range f'
  have hS : S.Finite := (finite_range f).union (finite_range f')
  have hSt : ∀ g ∈ S, IsTraceable I g := by
    rintro g (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [hf i, hf' i]
  let hat : (∀ x : M, TangentSpace I x) → ∀ x : M, TangentSpace I x := fun g x =>
    (1 - ψ x) • g x + ψ x • w₀ x
  have hhat : ∀ g ∈ S, Continuous fun x => (⟨x, hat g x⟩ : TangentBundle I M) := fun g hg =>
    Manifold.continuous_tangent_smul_add_smul (p := id) (hSt g hg).continuous hw₀.continuous
      (continuous_const.sub ψ.contMDiff.continuous) ψ.contMDiff.continuous
  have hNg : ∀ g ∈ S, ∀ x ∈ N, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • g x + s • w₀ x ≠ 0 := by
    rintro g (⟨i, rfl⟩ | ⟨i, rfl⟩) x hx s hs
    · simpa [tri] using mem_iInter.1 hx.1 i (s, 0) ⟨hs, by simp⟩
    · simpa [tri] using mem_iInter.1 hx.1 i (s, 1) ⟨hs, by simp⟩
  have hat_eq : ∀ g : ∀ x : M, TangentSpace I x, ∀ x ∉ N, ∀ᶠ z in 𝓝 x, hat g z = g z :=
    fun g x hx => by
      filter_upwards [hψ0.filter_mono (nhds_le_nhdsSet hx)] with z hz
      simp [hat, hz]
  have hz : ∀ g ∈ S, ∀ x, g x = 0 → x ∉ N := fun g hg x hx hxN =>
    hNg g hg x hxN 0 (by simp) (by simp [hx])
  have hz' : ∀ g ∈ S, ∀ x, hat g x = 0 → x ∉ N := fun g hg x hx hxN =>
    hNg g hg x hxN (ψ x) (hψI x) hx
  obtain ⟨N₁, hN₁, hbN₁, hN₁ψ⟩ := mem_nhdsSet_iff_exists.1 hψ1
  obtain ⟨V₁, hV₁, hbV₁, hV₁N⟩ := normal_exists_closure_subset hbd hN₁ hbN₁
  -- neighbourhoods of the boundary and the zeros where the fields are smooth
  let Q : (∀ x : M, TangentSpace I x) → Set M := fun g => {x | ∀ᶠ z in 𝓝 x,
    ContMDiffAt I I.tangent ∞ (fun x => (⟨x, hat g x⟩ : TangentBundle I M)) z}
  have hQ : ∀ g, IsOpen (Q g) := fun g => isOpen_setOfPred_eventually_nhds
  have hVQ : ∀ g ∈ S, closure V₁ ∪ {x | g x = 0} ⊆ Q g := by
    rintro g hg x (hx | hx)
    · filter_upwards [hN₁.mem_nhds (hV₁N hx)] with z hz
      refine (hw₀ z).congr_of_eventuallyEq ?_
      filter_upwards [hN₁.mem_nhds hz] with y hy
      simp [hat, show ψ y = 1 from hN₁ψ hy]
    · filter_upwards [(hSt g hg).contMDiffAt x hx,
        eventually_eventually_nhds.2 (hat_eq g x (hz g hg x hx))] with z hz1 hz2
      exact hz1.congr_of_eventuallyEq (hz2.mono fun y hy => by simp only [hy])
  have hV : ∀ g, ∃ V : Set M, g ∈ S → IsOpen V ∧ closure V₁ ∪ {x | g x = 0} ⊆ V ∧
      closure V ⊆ Q g := fun g => by
    by_cases hg : g ∈ S
    · have hzc : IsClosed {x | g x = 0} := by
        have := (Manifold.isOpen_setOf_tangent_ne_zero (p := id)
          (hSt g hg).continuous).isClosed_compl
        convert this using 1
        ext x
        simp
      obtain ⟨V, h1, h2, h3⟩ := normal_exists_closure_subset (isClosed_closure.union hzc) (hQ g)
        (hVQ g hg)
      exact ⟨V, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, fun h => (hg h).elim⟩
  choose V hV using hV
  -- neighbourhoods of the points where the fields are opposite
  have hU : ∀ i, ∃ U : Set M, IsOpen U ∧
      {x | ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • hat (f i) x + t • hat (f' i) x ≠ 0}ᶜ ⊆ U ∧
        closure U ⊆ O i := fun i => by
    refine normal_exists_closure_subset (isOpen_setOf_forall_ne_zero isCompact_Icc
      (Manifold.continuous_tangent_smul_add_smul (p := Prod.snd)
        ((hhat (f i) (Or.inl ⟨i, rfl⟩)).comp continuous_snd)
        ((hhat (f' i) (Or.inr ⟨i, rfl⟩)).comp continuous_snd)
        (by fun_prop) (by fun_prop))).isClosed_compl (hO i) fun x hx => ?_
    by_contra hxO
    refine hx fun t ht => ?_
    have h1 : (1 - t) • hat (f i) x + t • hat (f' i) x = tri i (ψ x, t) x := by
      simp only [hat, tri]
      module
    rw [h1]
    by_cases hxN : x ∈ N
    · exact mem_iInter.1 hxN.1 i (ψ x, t) ⟨hψI x, ht⟩
    · simpa [tri, (hψ0.filter_mono (nhds_le_nhdsSet hxN)).self_of_nhds] using h i x hxO t ht
  choose U hUo hUz hUO using hU
  -- a common bound for the approximations
  have hε1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ∀ x ∈ (U i)ᶜ, ∀ t ∈ Icc (0 : ℝ) 1,
      ε ≤ ‖push I e x ((1 - t) • hat (f i) x + t • hat (f' i) x)‖ :=
    eventually_all.2 fun i => eventually_le_norm_push he hinj (hhat _ (Or.inl ⟨i, rfl⟩))
      (hhat _ (Or.inr ⟨i, rfl⟩)) (hUo i).isClosed_compl fun x hx =>
        not_not.1 fun h1 => hx (hUz i h1)
  have hseg : ∀ g ∈ S, ∀ x, g x ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • g x + t • hat g x ≠ 0 := by
    intro g hg x hgx t ht
    have h1 : (1 - t) • g x + t • hat g x = (1 - t * ψ x) • g x + (t * ψ x) • w₀ x := by
      simp only [hat]
      module
    rw [h1]
    by_cases hx : x ∈ N
    · exact hNg g hg x hx _ ⟨mul_nonneg ht.1 (hψI x).1, mul_le_one₀ ht.2 (hψI x).1 (hψI x).2⟩
    · simpa [(hψ0.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds] using hgx
  have hε2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ g ∈ S, ∀ x ∈ (V g)ᶜ, ∀ t ∈ Icc (0 : ℝ) 1,
      ε ≤ ‖push I e x ((1 - t) • g x + t • hat g x)‖ :=
    (eventually_all_finite hS).2 fun g hg => eventually_le_norm_push he hinj (hSt g hg).continuous
      (hhat g hg) (hV g hg).1.isClosed_compl fun x hx =>
        hseg g hg x fun h1 => hx ((hV g hg).2.1 (Or.inr h1))
  obtain ⟨ε, ⟨hεi, hεg⟩, hε⟩ := ((hε1.and hε2).and self_mem_nhdsWithin).exists
  have hC₀ψ : ∀ x ∈ C₀, ψ x = 0 := fun x hx =>
    (hψ0.filter_mono (nhds_le_nhdsSet (show x ∈ Nᶜ from fun h => h.2 hx))).self_of_nhds
  have hWex : ∀ g, ∃ w : ∀ x : M, TangentSpace I x, (g ∈ regularOff w₀ C₀ → w = g) ∧ (g ∈ S →
      ContMDiff I I.tangent ∞ (fun x => (⟨x, w x⟩ : TangentBundle I M)) ∧
        (∀ x ∈ closure (V g), w x = hat g x) ∧
          ∀ x, ‖push I e x (w x) - push I e x (hat g x)‖ < ε) := fun g => by
    by_cases hgC : g ∈ regularOff w₀ C₀
    · have h1 : hat g = g := funext fun x => by
        by_cases hx : x ∈ C₀
        · simp [hat, hC₀ψ x hx]
        · simp only [hat]
          rw [hgC.2 x hx, ← add_smul, sub_add_cancel, one_smul]
      refine ⟨g, fun _ => rfl, fun _ => ⟨hgC.1.contMDiff, fun x _ => by rw [h1], fun x => ?_⟩⟩
      rw [h1, sub_self, norm_zero]
      exact hε
    by_cases hg : g ∈ S
    · obtain ⟨w, hw, -, hw'⟩ := exists_contMDiff_approx he (hhat g hg) (fun x hx =>
        convex_setOf_isOutward x ((hSt g hg).isOutward x hx) (hw₀b x hx) (sub_nonneg.2 (hψI x).2)
          (hψI x).1 (sub_add_cancel _ _)) isClosed_closure (hQ g) (hV g hg).2.2
        (fun x hx => hx.self_of_nhds.contMDiffWithinAt) hε
      exact ⟨w, fun h => (hgC h).elim, fun _ => ⟨hw, hw'⟩⟩
    · exact ⟨0, fun h => (hgC h).elim, fun h => (hg h).elim⟩
  choose W hWg hW using hWex
  have hCi : V₁ᶜ ⊆ I.interior M := by
    rw [← I.compl_boundary]
    exact compl_subset_compl.2 hbV₁
  -- the approximations are regular, with the same zeros
  have hWz : ∀ g ∈ S, ∀ x, W g x = 0 → g x = 0 ∧ ∀ᶠ z in 𝓝 x, W g z = g z := fun g hg x hx => by
    have hxV : x ∈ V g := by
      by_contra hxV
      have h1 := (hW g hg).2.2 x
      rw [hx, map_zero, zero_sub, norm_neg] at h1
      exact not_lt.2 (by simpa using hεg g hg x hxV 1 (by simp)) h1
    have h2 : ∀ᶠ z in 𝓝 x, W g z = hat g z := by
      filter_upwards [(hV g hg).1.mem_nhds hxV] with z hz
      exact (hW g hg).2.1 z (subset_closure hz)
    have h3 := hat_eq g x (hz' g hg x (h2.self_of_nhds.symm.trans hx))
    have h4 : ∀ᶠ z in 𝓝 x, W g z = g z := by
      filter_upwards [h2, h3] with z hz hz' using hz.trans hz'
    exact ⟨h4.self_of_nhds.symm.trans hx, h4⟩
  have hreg : ∀ g ∈ S, W g ∈ regularOff w₀ V₁ᶜ := fun g hg => by
    refine ⟨⟨(hW g hg).1, fun x hx => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
    · by_contra hxi
      have hxb := (I.isBoundaryPoint_iff_not_isInteriorPoint x).2 hxi
      exact ((hSt g hg).isOutward x hxb).ne_zero hxb (hWz g hg x hx).1
    · rw [index_congr (hWz g hg x hx).2]
      exact (hSt g hg).index_ne_zero x (hWz g hg x hx).1
    · have hx1 : x ∈ closure V₁ := subset_closure (not_not.1 hx)
      rw [(hW g hg).2.1 x (subset_closure ((hV g hg).2.1 (Or.inl hx1)))]
      simp [hat, show ψ x = 1 from hN₁ψ (hV₁N hx1)]
  have hzero : ∀ g ∈ S, zeroChain I (W g) = zeroChain I g := fun g hg => finsum_congr fun x => by
    by_cases hx : W g x = 0
    · rw [index_congr (hWz g hg x hx).2]
    · rw [index_eq_zero hx, index_eq_zero fun h1 => hx ?_]
      rw [(hW g hg).2.1 x (subset_closure ((hV g hg).2.1 (Or.inr h1))),
        (hat_eq g x (hz g hg x h1)).self_of_nhds, h1]
  refine ⟨V₁ᶜ, hV₁.isClosed_compl.isCompact, hCi, fun x hx hxV => ?_, W, hWg,
    fun i => ⟨hzero _ (Or.inl ⟨i, rfl⟩),
    hzero _ (Or.inr ⟨i, rfl⟩), linked_of_segment_ne_zero hV₁.isClosed_compl.isCompact
      (hreg _ (Or.inl ⟨i, rfl⟩)) (hreg _ (Or.inr ⟨i, rfl⟩)) isClosed_closure (hO i) (hUO i)
        fun x hx t ht h1 => ?_⟩, fun g hg x hgx t ht h1 => ?_⟩
  · exact zero_ne_one ((hC₀ψ x hx).symm.trans (hN₁ψ (hV₁N (subset_closure hxV))))
  · have h2 := hεi i x (fun h => hx (subset_closure h)) t ht
    have h3 := convex_ball (0 : EuclideanSpace ℝ (Fin n)) ε
      (mem_ball_zero_iff.2 ((hW _ (Or.inl ⟨i, rfl⟩)).2.2 x))
      (mem_ball_zero_iff.2 ((hW _ (Or.inr ⟨i, rfl⟩)).2.2 x)) (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel _ _)
    have h4 := congrArg (push I e x) h1
    rw [map_add, map_smul, map_smul, map_zero] at h4
    rw [map_add, map_smul, map_smul] at h2
    rw [mem_ball_zero_iff, smul_sub, smul_sub, sub_add_sub_comm, h4, zero_sub, norm_neg] at h3
    exact not_lt.2 h2 h3
  · by_cases hxV : x ∈ V g
    · rw [(hW g hg).2.1 x (subset_closure hxV)] at h1
      exact hseg g hg x hgx t ht h1
    · have h2 := hεg g hg x hxV t ht
      have h3 : push I e x ((1 - t) • g x + t • hat g x) =
          -(t • (push I e x (W g x) - push I e x (hat g x))) := by
        have h4 := congrArg (push I e x) h1
        rw [map_zero, map_add, map_smul, map_smul] at h4
        rw [map_add, map_smul, map_smul, smul_sub, neg_sub, ← sub_eq_zero, ← h4]
        abel
      rw [h3, norm_neg, norm_smul, Real.norm_of_nonneg ht.1] at h2
      have h5 := (hW g hg).2.2 x
      nlinarith [ht.2, norm_nonneg (push I e x (W g x) - push I e x (hat g x))]

/-- **The traces of the zeros of continuous vector fields.** -/
theorem exists_chains {ι : Type*} [Finite ι] {f f' : ι → ∀ x : M, TangentSpace I x}
    (hf : ∀ i, IsTraceable I (f i)) (hf' : ∀ i, IsTraceable I (f' i)) {O : ι → Set M}
    (hO : ∀ i, IsOpen (O i))
    (h : ∀ i, ∀ x ∉ O i, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • f i x + t • f' i x ≠ 0) :
    ∃ (R : (intChains M).X 0) (c : (∀ x : M, TangentSpace I x) → (intChains M).X 1), ∀ i,
      ((intChains M).d 1 0).hom (c (f i)) = R - zeroChain I (f i) ∧
      ((intChains M).d 1 0).hom (c (f' i)) = R - zeroChain I (f' i) ∧
      c (f i) - c (f' i) ∈
        LinearMap.range ((intChains M).d 2 1).hom ⊔ carriedChains (O i) 1 := by
  obtain ⟨w₀, hw₀, hw₀b⟩ := exists_contMDiff_isOutward I M
  obtain ⟨C, hC, hCi, -, Ψ, -, hΨ, -⟩ := exists_models hw₀ hw₀b isCompact_empty (empty_subset _)
    hf hf' hO h
  obtain ⟨R, c, hc⟩ := exists_chains_of_linked hC hCi fun i => (hΨ i).2.2
  refine ⟨R, fun g => c (Ψ g), fun i => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hc i
  rw [(hΨ i).1] at h1
  rw [(hΨ i).2.1] at h2
  exact ⟨h1, h2, h3⟩

end VectorFieldTrace
