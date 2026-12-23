/-
A compact surface with boundary is homeomorphic to a smooth one over the half plane.
-/
import Canon.Bridge.Proofs.MarkedSkein.SmoothModel.Atlas
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Capped
import Canon.Topology.ThreeManifold.Moise.Proofs.Collar.PushFamily

/-!
# A smooth model of a compact surface with boundary

Every compact surface with boundary, orientable or not, is homeomorphic to a smooth manifold over
the half plane.

Route: the surface is pushed out to height one in its collar extension; there the boundary lies
in finitely many products of a circle with a half line, charted by angle and height, and this
family of charts is extended over the surface by smoothing plane embeddings.

## Main results

* `SkeinStructure.exists_halfPlaneModel`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace SkeinStructure

open Canon Canon.OpenCollarExtension

variable {S : Type*} [TopologicalSpace S]

/-- The coordinates angle and one less the height, as a point of the plane. -/
private def angleHeight : ℝ × ℝ ≃ₜ ℂ where
  toFun v := ⟨v.1, 1 - v.2⟩
  invFun z := (z.re, 1 - z.im)
  left_inv v := by simp
  right_inv z := by simp
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_fst.prodMk (continuous_const.sub continuous_snd))
  continuous_invFun := by fun_prop

/-- A circle of the boundary and a positive height, as an open embedding in the extension. -/
private theorem exists_collarEmbedding [T2Space S] {κ : Type} [Finite κ]
    (B : CircleBoundary S κ) (i : κ) :
    ∃ j : Circle × Ioi (0 : ℝ) → OpenCollarExtension 2 S,
      IsOpenEmbedding j ∧ ∀ q, (j q).1 = (B.circle i q.1, (q.2 : ℝ)) := by
  let j : Circle × Ioi (0 : ℝ) → OpenCollarExtension 2 S := fun q =>
    ⟨(B.circle i q.1, q.2), Or.inr ⟨B.iUnion_circle.subset (mem_iUnion.2 ⟨i, q.1, rfl⟩),
      le_of_lt q.2.2⟩⟩
  have hcl : ∀ k, IsClosedEmbedding (B.circle k) := fun k =>
    (B.circle k).continuous.isClosedEmbedding (B.circle_injective k)
  have hj : IsEmbedding j :=
    ((hcl i).isEmbedding.prodMap IsEmbedding.subtypeVal).codRestrict _ fun q => (j q).2
  have hran : range j = {p | 0 < p.1.2} ∩ ⋂ k ∈ {k | k ≠ i}, {p | p.1.1 ∉ range (B.circle k)} := by
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q.2.2, fun k hk hq =>
        disjoint_left.1 (B.disjoint_circle hk) hq ⟨q.1, rfl⟩⟩
    · rintro ⟨hp, hne⟩
      obtain ⟨k, z, hz⟩ := mem_iUnion.1
        (B.iUnion_circle.symm.subset (p.2.resolve_left hp.ne').1)
      obtain rfl : k = i := by_contra fun hk => hne k hk ⟨z, hz⟩
      exact ⟨(z, ⟨p.1.2, hp⟩), Subtype.ext (Prod.ext hz rfl)⟩
  refine ⟨j, ⟨hj, hran ▸ (isOpen_lt continuous_const
    (continuous_snd.comp continuous_subtype_val)).inter ?_⟩, fun q => rfl⟩
  exact (Set.toFinite _).isOpen_biInter fun k _ =>
    (hcl k).isClosed_range.isOpen_compl.preimage (continuous_fst.comp continuous_subtype_val)

/-- The charts of the pushed collar by angle and one less the height. -/
private def rimCharts {κ : Type} (B : CircleBoundary S κ)
    (Ψ : OpenCollarExtension 2 S ≃ₜ OpenCollarExtension 2 S) :
    Set (OpenPartialHomeomorph (OpenCollarExtension 2 S) ℂ) :=
  {χ | ∀ p ∈ χ.source, ∃ i h, 0 < h ∧ (Ψ p).1 = (B.circle i (Circle.exp (χ p).re), h) ∧
    (χ p).im = 1 - h}

/-- Two charts by angle and height differ by a locally constant translation. -/
private theorem isSmoothFamily_rimCharts {κ : Type} (B : CircleBoundary S κ)
    (Ψ : OpenCollarExtension 2 S ≃ₜ OpenCollarExtension 2 S) :
    IsSmoothFamily (rimCharts B Ψ) := by
  intro e he x hxe χ hχ hxχ
  -- near the point the difference of the two charts is a period
  set d : ℂ := e x - χ x
  have hev : ∀ᶠ z in 𝓝 (χ x), χ.symm z ∈ e.source ∧ z ∈ χ.target :=
    ((χ.continuousAt_symm (χ.map_source hxχ)).eventually_mem
      (by rw [χ.left_inv hxχ]; exact e.open_source.mem_nhds hxe)).and
      (χ.open_target.eventually_mem (χ.map_source hxχ))
  have hper : ∀ z, χ.symm z ∈ e.source → z ∈ χ.target →
      ∃ m : ℤ, e (χ.symm z) = z + ((m : ℝ) * (2 * Real.pi) : ℝ) := by
    intro z h1 h2
    obtain ⟨i, h, -, hi, him⟩ := he _ h1
    obtain ⟨i', h', -, hi', him'⟩ := hχ _ (χ.map_target h2)
    rw [χ.right_inv h2] at hi' him'
    obtain ⟨hc, hh⟩ := Prod.ext_iff.1 (hi.symm.trans hi')
    obtain rfl : i = i' := by_contra fun hne =>
      disjoint_left.1 (B.disjoint_circle hne) ⟨_, rfl⟩ ⟨_, hc.symm⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (B.circle_injective i hc)
    obtain rfl : h = h' := hh
    refine ⟨m, Complex.ext ?_ ?_⟩
    · simpa using hm
    · simpa [him'] using him
  have hconst : ∀ᶠ z in 𝓝 (χ x), e (χ.symm z) = z + d := by
    have hc : ContinuousAt (fun z => (e (χ.symm z) - z - d).re) (χ x) :=
      Complex.continuous_re.continuousAt.comp ((((e.continuousAt (by rwa [χ.left_inv hxχ])).comp
        (χ.continuousAt_symm (χ.map_source hxχ))).sub continuousAt_id).sub continuousAt_const)
    obtain ⟨m₀, hm₀⟩ := hper _ (by rwa [χ.left_inv hxχ]) (χ.map_source hxχ)
    rw [χ.left_inv hxχ] at hm₀
    have hd : d = ((m₀ : ℝ) * (2 * Real.pi) : ℝ) := by simp [d, hm₀]
    have h0 : (e (χ.symm (χ x)) - χ x - d).re = 0 := by
      simp [d, χ.left_inv hxχ]
    have hlt := hc.eventually_mem (Metric.ball_mem_nhds _ (by positivity : 0 < 2 * Real.pi))
    filter_upwards [hev, hlt] with z ⟨h1, h2⟩ h3
    obtain ⟨m, hm⟩ := hper z h1 h2
    rw [h0, Metric.mem_ball, dist_zero_right, hm, hd] at h3
    simp only [add_sub_cancel_left, Complex.sub_re, Complex.ofReal_re, Real.norm_eq_abs,
      ← sub_mul, abs_mul] at h3
    have h3' : |((m - m₀ : ℤ) : ℝ)| < 1 := by
      push_cast
      have h2π : |Real.pi| = Real.pi := abs_of_pos Real.pi_pos
      rw [abs_two, h2π] at h3
      nlinarith [Real.pi_pos, abs_nonneg ((m : ℝ) - m₀)]
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at h3'
    have : m = m₀ := by
      have := abs_lt.1 h3'
      omega
    rw [hm, hd, this]
  refine IsRegularAt.congr_of_eventuallyEq (f := fun z => z + d) ?_ hconst
  exact .of_complex (contDiffAt_id.add contDiffAt_const) (by simp)

/-- Every point over the rim lies in a chart by angle and height. -/
private theorem exists_mem_rimCharts [T2Space S] {κ : Type} [Finite κ] (B : CircleBoundary S κ)
    (Ψ : OpenCollarExtension 2 S ≃ₜ OpenCollarExtension 2 S) {p : OpenCollarExtension 2 S}
    {i : κ} {z : Circle} {h : ℝ} (hh : 0 < h) (hp : (Ψ p).1 = (B.circle i z, h)) :
    ∃ χ ∈ rimCharts B Ψ, p ∈ χ.source := by
  obtain ⟨j, hj, hjv⟩ := exists_collarEmbedding B i
  obtain ⟨r, rfl⟩ := Circle.exp_surjective z
  obtain ⟨e, hre, hee⟩ := isLocalHomeomorph_circleExp r
  have : Nonempty (Circle × Ioi (0 : ℝ)) := ⟨(1, ⟨1, mem_Ioi.2 one_pos⟩)⟩
  let J := hj.toOpenPartialHomeomorph j
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, mem_Ioi.2 one_pos⟩⟩
  let T := (isOpen_Ioi (a := (0 : ℝ))).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : Ioi (0 : ℝ) → ℝ)
  let χ := Ψ.toOpenPartialHomeomorph.trans
    ((J.symm.trans (e.symm.prod T)).transHomeomorph angleHeight)
  have hJ : J (Circle.exp r, ⟨h, hh⟩) = Ψ p := Subtype.ext ((hjv _).trans hp.symm)
  refine ⟨χ, fun y hy => ?_, ⟨trivial, ?_, ?_⟩⟩
  · obtain ⟨-, hyJ, hy2⟩ := hy
    set q := J.symm (Ψ y) with hq
    have hJq : j q = Ψ y := J.right_inv hyJ
    refine ⟨i, q.2, q.2.2, ?_, rfl⟩
    rw [← hJq, hjv, show Circle.exp (χ y).re = q.1 from (congrFun hee _).trans (e.right_inv hy2.1)]
  · show Ψ p ∈ J.symm.source
    rw [← hJ]
    exact J.map_source trivial
  · show J.symm (Ψ p) ∈ (e.symm.prod T).source
    rw [← hJ, J.left_inv trivial]
    exact ⟨show Circle.exp r ∈ e.target from congrFun hee r ▸ e.map_source hre, trivial⟩

/-- **A compact surface with boundary is homeomorphic to a smooth one.** -/
theorem exists_halfPlaneModel [CompactSpace S] (hS : IsTopologicalManifoldWithBoundary 2 S) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : T2Space P) (_ : CompactSpace P)
      (_ : ChartedSpace (EuclideanHalfSpace 2) P) (_ : IsManifold (𝓡∂ 2) ∞ P),
      Nonempty (P ≃ₜ S) := by
  classical
  have := hS.t2Space
  have := hS.secondCountable
  obtain ⟨κ, _, ⟨B⟩⟩ := hS.nonempty_circleBoundary
  obtain ⟨Ψ, hΨb, hΨr⟩ := exists_push_one hS
  have hrim : ∀ p ∈ incl 2 S '' manifoldBoundary 2 S, ∃ χ ∈ rimCharts B Ψ, p ∈ χ.source := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 (B.iUnion_circle.symm.subset hx)
    exact exists_mem_rimCharts B Ψ one_pos (i := i) (z := z) (by rw [hΨb x hx, hz])
  have hhalf : ∀ χ ∈ rimCharts B Ψ, ∀ p ∈ χ.source,
      p ∈ range (incl 2 S) ↔ 0 ≤ (χ p).im := by
    intro χ hχ p hp
    obtain ⟨i, h, -, hv, him⟩ := hχ p hp
    rw [← Ψ.injective.mem_set_image, hΨr, him, sub_nonneg]
    show (Ψ p).1.2 ≤ 1 ↔ _
    rw [hv]
  -- a copy of the surface in `Type`
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_embedding_l_infty S
  let g : range f ≃ₜ S := hf.toHomeomorph.symm
  obtain ⟨cs, hcs, -⟩ := exists_halfPlaneAtlas hS g (isSmoothFamily_rimCharts B Ψ)
    ((isClosed_manifoldBoundary (n := 2) (M := S)).isCompact.image (incl 2 S).continuous) hrim
    subset_rfl fun x _ χ hχ hx => mem_of_superset (χ.open_source.mem_nhds hx) (hhalf χ hχ)
  exact ⟨range f, inferInstance, inferInstance, g.symm.compactSpace, cs, hcs, ⟨g⟩⟩

end SkeinStructure
