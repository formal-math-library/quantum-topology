import Canon.Lemmas.Bordism.Higher.ColouredBoundary.Double
import Canon.Lemmas.Bordism.Higher.ColouredBoundary.ImageFamily
import Canon.Lemmas.Bordism.Higher.ColouredBoundary.StraightenStructure
import Canon.Lemmas.Bordism.Higher.CutPoints.LocalBoundary
import Canon.Lemmas.Bordism.Higher.CutPoints.Simplices

/-!
# Framed manifolds with boundary continue beyond the boundary

Framed bordisms with boundary theory, cut at points, are parts in the half-space of closed framed
manifolds. Every framed manifold with boundary in the half-space is such a part: it is straightened
near the boundary by the flow of a field that points inward, and then doubled.

## Main definition and results

* `HigherBord.cutPointDomain`: the times, cut at given points.
* `HigherBord.CutData.IsBoundaryFamily.hasBoundary`: a framed manifold with boundary continues
  beyond the boundary.
* `HigherBord.CutData.hasBoundary_iff`: the description without a continuation.
-/

open Bundle CobordismProgram CobordismProgram.Fold Filter Set
open CobordismSingularities.Looping (imagePoint imageVec continuous_imagePoint)
open Published2.IndexFiltration (continuous_toInf)
open scoped Topology

noncomputable section

namespace HigherBord

variable {r n d l m : ℕ} {k : Fin d → ℕ}

/-- All times and parameters, cut at the points `t`. -/
def cutPointDomain (t : ∀ i, CutSimplex (k i) l) : CutDomain d l where
  base := univ
  isOpen_base := isOpen_univ
  cut i := {p | ∃ j, p.1 = (t i).t j p.2}
  isClosed_cut i := by
    have h1 : {p : ℝ × ExtSimplex l | ∃ j, p.1 = (t i).t j p.2} =
        ⋃ j, {p | p.1 = (t i).t j p.2} := by
      ext p
      simp
    refine h1 ▸ isClosed_iUnion_of_finite fun j => isClosed_eq continuous_fst ?_
    obtain ⟨A, hA, hAt⟩ := (t i).smooth_t j
    simp only [← hAt]
    exact hA.continuous.comp (continuous_subtype_val.comp continuous_snd)
  exists_isSmooth i := fun _ ⟨j, hj⟩ => ⟨(t i).t j, (t i).smooth_t j, hj.symm, fun _ => ⟨j, rfl⟩⟩

namespace CutData

variable {p : CutData n d m k l}

/-- The points in `ℝ^(r+1) × ℝ^d` of the manifolds. -/
def points (p : CutData n d m k l) (r : ℕ) (β : Fin m) : Set (Total (r + 1) d l) :=
  {x | x.toInf ∈ GraphInf.support (EuclideanSpace ℝ (Fin (n + 1)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (p.graph β)}

/-- On the hyperplane some vector crosses it. -/
theorem IsBoundaryFamily.exists_ne_zero (h : p.IsBoundaryFamily) {β : Fin m} {z : FrGraph n d l}
    (hz : z ∈ p.graph β) (hz0 : z.1.1.1 0 = 0) :
    ∃ z' ∈ p.graph β, z'.1.1 = z.1.1 ∧ z'.1.2.1 0 ≠ 0 := by
  obtain ⟨r, hr⟩ := h.exists_isHalfNear
  obtain ⟨N, f, hN, hf, hG⟩ := hr β z hz
  obtain ⟨⟨⟨⟨x, u⟩, hq⟩, rfl⟩, -⟩ := (hG.self_of_nhds z rfl).1 hz
  obtain ⟨b, L, hL⟩ := hf.2 ⟨x, hq.1⟩
  -- the last vector of the frame
  obtain ⟨v, hv⟩ := L.surjective (EuclideanSpace.single (Fin.last n) (1 : ℝ))
  have h1 : GraphInf.ofVector x v.1 (f ⟨(x, v.1), hq.1, v.2⟩) ∈ p.graph β :=
    (hG.self_of_nhds (GraphInf.ofVector x v.1 (f ⟨(x, v.1), hq.1, v.2⟩)) rfl).2
      ⟨⟨⟨(x, v.1), hq.1, v.2⟩, rfl⟩, hz0.ge⟩
  refine ⟨_, h1, rfl, fun h2 => ?_⟩
  have h3 := h.isInwardFramed β _ h1 hz0
  rw [h2, sign_zero, sign_eq_zero_iff, GraphInf.lastCoord, GraphInf.ofVector, hL, hv] at h3
  simp at h3

/-- Near each point the manifolds are halves of framed manifolds that cross the hyperplane
transversally, also inside the cuts. -/
theorem IsBoundaryFamily.exists_isHalfAt (h : p.IsBoundaryFamily)
    (hr : ∀ β, ∀ z ∈ p.graph β, GraphInf.IsHalfNear r (p.graph β) z.1.1) {β : Fin m}
    {x : Total (r + 1) d l} (hx : x ∈ p.points r β) :
    ∃ (N : Set (Total (r + 1) d l)) (f : verticalBundle N → TotalSpace
        (EuclideanSpace ℝ (Fin (n + 1))) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1))))),
      IsHalfAt (n + 1) (cutPointDomain p.cut) (p.points r β) N x ∧
        IsBundleMap (EuclideanSpace ℝ (Fin (n + 1))) N f ∧ ∀ᶠ y in 𝓝 x, y ∈ p.points r β →
          ∀ z : FrGraph n d l, z.1.1 = y.toInf → (z ∈ p.graph β ↔ z ∈ bundleGraph f) := by
  have h0 (v : Fin (r + 1) → ℝ) : extendZero (r + 1) v 0 = v 0 := by simp [extendZero]
  obtain ⟨z, hz, hzx⟩ : ∃ z ∈ p.graph β, z.1.1 = x.toInf := hx
  obtain ⟨N, f, hN, hf, hG⟩ := hr β z hz
  rw [hzx] at hG
  have hG' : ∀ᶠ y : Total (r + 1) d l in 𝓝 x, ∀ z : FrGraph n d l, z.1.1 = y.toInf →
      (z ∈ p.graph β ↔ z ∈ bundleGraph f ∧ 0 ≤ y.1 0) := by
    filter_upwards [continuous_toInf.continuousAt.eventually hG] with y hy
    simpa only [Total.toInf, h0] using hy
  -- the points and vectors of `N`
  have hN' (y : Total (r + 1) d l) : y ∈ N ↔ ∃ z ∈ bundleGraph f, z.1.1 = y.toInf := by
    refine ⟨fun hy => ⟨_, ⟨⟨(y, 0), hy, Submodule.zero_mem _⟩, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨_, ⟨q, rfl⟩, hq⟩
    exact Total.toInf_injective hq ▸ q.2.1
  have hxN : x ∈ N := (hN' x).2 ⟨z, ((hG'.self_of_nhds z hzx).1 hz).1, hzx⟩
  have hvec {z' : FrGraph n d l} (hz' : z' ∈ p.graph β) (hzx' : z'.1.1 = x.toInf) :
      ∃ u ∈ verticalSpace N x, z'.1.2.1 0 = u.1 0 ∧ z'.1.2.2 = u.2 := by
    obtain ⟨⟨⟨y, u⟩, hq⟩, rfl⟩ := ((hG'.self_of_nhds z' hzx').1 hz').1
    obtain rfl : y = x := Total.toInf_injective hzx'
    exact ⟨u, hq.2, h0 u.1, rfl⟩
  refine ⟨N, f, ⟨hxN, hN, ?_, ?_, fun hx0 => ?_⟩, hf, ?_⟩
  · refine hasEquationAt_of_isSubmersiveOnAt (hN x hxN) fun i hi =>
      (isSubmersiveOnAt_cutProj_iff (hN x hxN) i).2 fun u => ?_
    obtain ⟨z', hz', hzz, hu⟩ := h.isCutAt β i z hz (hzx ▸ hi) u
    obtain ⟨v, hv, -, hv2⟩ := hvec hz' (hzz.trans hzx)
    exact ⟨v, hv, fun i' hi' => hv2 ▸ hu i' hi'⟩
  · filter_upwards [hG'] with y hy hy0
    rw [hN']
    exact ⟨fun ⟨z, hz, hzy⟩ => ⟨z, ((hy z hzy).1 hz).1, hzy⟩,
      fun ⟨z, hz, hzy⟩ => ⟨z, (hy z hzy).2 ⟨hz, hy0⟩, hzy⟩⟩
  · have hz0 : z.1.1.1 0 = 0 := (congrArg (fun x => x.1 0) hzx).trans ((h0 x.1).trans hx0)
    by_cases hc : ∃ i, (x.2.1 i, x.2.2) ∈ (cutPointDomain p.cut).cut i
    · obtain ⟨i, hi, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin d)) {i | _} hc
      obtain ⟨z', hz', hzz, hu0, hu⟩ := h.isCrossingAt β i z hz hz0 (hzx ▸ hi)
      obtain ⟨v, hv, hv1, hv2⟩ := hvec hz' (hzz.trans hzx)
      exact ⟨v, hv, hv1 ▸ hu0, fun j ⟨j', hj, hj'⟩ =>
        hv2 ▸ hu j ((not_lt.1 (hmin j' hj')).trans hj)⟩
    · obtain ⟨z', hz', hzz, hu0⟩ := h.exists_ne_zero hz hz0
      obtain ⟨v, hv, hv1, -⟩ := hvec hz' (hzz.trans hzx)
      exact ⟨v, hv, hv1 ▸ hu0, fun _ ⟨j', _, hj'⟩ => (hc ⟨j', hj'⟩).elim⟩
  · filter_upwards [hG'] with y hy hyp z hz
    obtain ⟨z', hz', hzy'⟩ := hyp
    exact (hy z hz).trans (and_iff_left ((hy z' hzy').1 hz').2)

/-- The manifolds lie in `ℝ^(r+1) × ℝ^d`. -/
theorem exists_mem_points (hr : ∀ β, ∀ z ∈ p.graph β, GraphInf.IsHalfNear r (p.graph β) z.1.1)
    {β : Fin m} {z : FrGraph n d l} (hz : z ∈ p.graph β) :
    ∃ x ∈ p.points r β, z.1.1 = x.toInf ∧ 0 ≤ x.1 0 := by
  obtain ⟨N, f, -, -, hG⟩ := hr β z hz
  obtain ⟨⟨q, rfl⟩, h0⟩ := (hG.self_of_nhds z rfl).1 hz
  exact ⟨q.1.1, ⟨_, hz, rfl⟩, rfl, by simpa [Total.toInf, extendZero] using h0⟩

/-- The manifolds are compact over compact sets of times and parameters. -/
theorem IsBoundaryFamily.isCompact_points (h : p.IsBoundaryFamily)
    (hr : ∀ β, ∀ z ∈ p.graph β, GraphInf.IsHalfNear r (p.graph β) z.1.1) (β : Fin m)
    {K : Set ((Fin d → ℝ) × ExtSimplex l)} (hK : IsCompact K) :
    IsCompact (p.points r β ∩ Prod.snd ⁻¹' K) := by
  let R (x : TotalInf d l) : Total (r + 1) d l := (fun i => x.1 i, x.2)
  have hR (x : Total (r + 1) d l) : R x.toInf = x := Prod.ext (funext fun i => dif_pos i.2) rfl
  convert (h.isCompact β K hK).image (f := R) (by fun_prop) using 1
  ext x
  refine ⟨fun hx => ⟨x.toInf, hx, hR x⟩, ?_⟩
  rintro ⟨_, ⟨⟨z, hz, rfl⟩, hzK⟩, rfl⟩
  obtain ⟨x, hx, hzx, -⟩ := exists_mem_points hr hz
  exact ⟨((congrArg R hzx).trans (hR x)).symm ▸ hx, hzK⟩

/-- The manifolds are families of manifolds with boundary. -/
theorem IsBoundaryFamily.isHalfFamily (h : p.IsBoundaryFamily)
    (hr : ∀ β, ∀ z ∈ p.graph β, GraphInf.IsHalfNear r (p.graph β) z.1.1) (β : Fin m) :
    IsHalfFamily (n + 1) (cutPointDomain p.cut) (p.points r β) where
  nonneg x hx := by
    obtain ⟨z, hz, hzx⟩ := hx
    obtain ⟨y, -, hzy, hy⟩ := exists_mem_points hr hz
    exact Total.toInf_injective (hzx.symm.trans hzy) ▸ hy
  subset_base _ _ := trivial
  isClosed x hx _ := by
    have : LocallyCompactSpace (ExtSimplex l) := ExtSimplex.isLocallyCompactSpace l
    obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x.2
    have h1 : x ∈ closure (p.points r β ∩ Prod.snd ⁻¹' interior K) :=
      inter_comm _ (p.points r β) ▸ (isOpen_interior.preimage continuous_snd).inter_closure
        ⟨mem_interior_iff_mem_nhds.2 hxK, hx⟩
    exact ((h.isCompact_points hr β hK).isClosed.closure_subset
      (closure_mono (inter_subset_inter_right _ (preimage_mono interior_subset)) h1)).1
  exists_isHalfAt x hx := (h.exists_isHalfAt hr hx).imp fun N ⟨f, hN, _⟩ => hN

/-- **A framed manifold with boundary in the half-space continues beyond the boundary** to a closed
framed manifold. -/
theorem IsBoundaryFamily.hasBoundary (h : p.IsBoundaryFamily) : p.HasBoundary := by
  have h0 {r} (v : Fin (r + 1) → ℝ) : extendZero (r + 1) v 0 = v 0 := by simp [extendZero]
  obtain ⟨r, hr⟩ := h.exists_isHalfNear
  have hS (β) := h.isHalfFamily hr β
  have hdisj : Pairwise (Function.onFun Disjoint (p.points r)) := fun β β' hβ =>
    Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 (h.disjoint hβ) hx hx'
  -- straighten the manifolds near the boundary
  obtain ⟨Ψ, hΨ⟩ := exists_isCollarMap hS hdisj
  have hstr (β) := hΨ.exists_str hS (β := β) (G := p.graph β)
    (fun z hz => let ⟨x, hx, hzx, _⟩ := exists_mem_points hr hz; ⟨x, hx, hzx⟩)
    fun x hx => h.exists_isHalfAt hr hx
  choose s hs using hstr
  -- double them
  have hin (β) : GraphInf.IsInwardFramed (s β).graph := by
    rintro _ ⟨q, rfl⟩ hq0
    have hx0 : q.1.1.1 0 = 0 := (h0 q.1.1.1).symm.trans hq0
    have h1 : (imagePoint Ψ q.1.1).1 0 = 0 :=
      sign_eq_zero_iff.1 ((hΨ.sign q.1.1 trivial).trans (hx0 ▸ sign_zero))
    have h2 := h.isInwardFramed β _ ((hs β).ge ⟨q, rfl⟩) ((h0 _).trans h1)
    refine h2.trans ?_
    simp only [GraphInf.ofVector, h0]
    exact hΨ.sign_imageVec trivial hx0 q.1.2
  let M (β : Fin m) := (hΨ.straighten hS β).double
  have hM (β) : LongManifold.IsSubmersed (n + 1) (M β) := fun x hx =>
    ((hΨ.straighten hS β).hasEquationAt_double hx).isSubmersiveOnAt hx
  choose f hf hfs using fun β => (hΨ.straighten hS β).exists_isBundleMap_double (s β) (hin β)
  have hcpt (β) {K} (hK : IsCompact K) : IsCompact (M β ∩ Prod.snd ⁻¹' K) := by
    obtain ⟨K', hK', h1⟩ := hΨ.exists_isCompact_snd hK
    have h2 := hΨ.isBounded (M' := (hΨ.straighten hS β).M ∩ Prod.snd ⁻¹' K)
      ((h.isCompact_points hr β hK').image continuous_fst).isBounded
      fun x hx => ⟨hx.1.2, (h1 x).1 hx.2⟩
    refine (hΨ.straighten hS β).isCompact_double ((h2.isCompact_closure.prod hK).of_isClosed_subset
      (IsClosed.inter ?_ (hK.isClosed.preimage continuous_snd))
        fun x hx => ⟨subset_closure ⟨x, hx, rfl⟩, hx.2⟩)
    exact isClosed_of_closure_subset fun x hx => (hΨ.straighten hS β).isClosed x hx trivial
  have hproper (β) {K} (hK : IsCompact K) :
      IsCompact (M β ∩ imagePoint Ψ ⁻¹' (Prod.snd ⁻¹' K)) := by
    obtain ⟨K', hK', h1⟩ := hΨ.exists_isCompact_snd hK
    convert (hcpt β hK').inter_right ((hK.isClosed.preimage continuous_snd).preimage
      (continuous_imagePoint hΨ.contDiff)) using 1
    exact Set.ext fun x => ⟨fun hx => ⟨⟨hx.1, (h1 x).2 hx.2⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
  have himg (β) := exists_isBundleMap_image isOpen_univ (hM β) hΨ.contDiff hΨ.simplex
    (hΨ.injOn.mono fun _ _ => trivial) (fun x _ => hΨ.injective_fderiv x trivial)
    (fun _ _ => trivial) (fun _ _ => hproper β) (hf β)
  choose hfam f' hf' hG' using himg
  let P (y : Total (r + 1) d l × ((Fin (r + 1) → ℝ) × (Fin d → ℝ))) (w : TotalSpace
      (EuclideanSpace ℝ (Fin (n + 1))) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1))))) :=
    GraphInf.ofVector (imagePoint Ψ y.1) (imageVec Ψ y.1 y.2) w
  have hG (β) : p.graph β = bundleGraph (f' β) ∩ GraphInf.halfSpace
      (EuclideanSpace ℝ (Fin (n + 1))) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1))))
        d l := by
    ext z
    refine ⟨fun hz => ?_, fun ⟨hz, hz0⟩ => ?_⟩
    · obtain ⟨q, rfl⟩ := (hs β).le hz
      obtain ⟨⟨q', hq⟩, -⟩ := (hfs β).ge ⟨q, rfl⟩
      obtain ⟨h1, h2⟩ := GraphInf.ofVector_inj hq
      have h3 := sign_nonneg_iff.1 ((sign_nonneg_iff.2 q.2.1.1).trans_eq
        (hΨ.sign q.1.1 trivial).symm)
      exact ⟨(hG' β).ge ⟨q', congrArg₂ P h1 h2⟩, h3.trans_eq (h0 _).symm⟩
    · obtain ⟨q', rfl⟩ := (hG' β).le hz
      have h3 := sign_nonneg_iff.1 ((sign_nonneg_iff.2 (hz0.trans_eq (h0 _))).trans_eq
        (hΨ.sign q'.1.1 trivial))
      obtain ⟨q, hq⟩ := (hfs β).le ⟨⟨q', rfl⟩, h3.trans_eq (h0 _).symm⟩
      obtain ⟨h1, h2⟩ := GraphInf.ofVector_inj hq
      exact (hs β).ge ⟨q, congrArg₂ P h1 h2⟩
  have hsub (β) : p.graph β ⊆ bundleGraph (f' β) := (hG β).le.trans inter_subset_left
  have hwall (β) {z} (hz : z ∈ bundleGraph (f' β)) (hz0 : z.1.1.1 0 = 0) : z ∈ p.graph β :=
    (hG β).ge ⟨hz, hz0.ge⟩
  refine ⟨⟨⟨p.cut, fun β => bundleGraph (f' β)⟩, ⟨fun β => .of_isFamily (hfam β) (hf' β) rfl,
    ⟨r + 1, fun β => isSupportedBelow_bundleGraph _⟩, fun β β' hβ => ?_, fun β i z hz hi u => ?_⟩,
      rfl, hG, fun β z hz hz0 => ?_, fun β i z hz hz0 hi =>
        (h.isCrossingAt β i z (hwall β hz hz0) hz0 hi).mono (hsub β)⟩, h.isInwardFramed⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hzz⟩
    obtain ⟨q, rfl⟩ := (hG' β).le hz
    obtain ⟨q', rfl⟩ := (hG' β').le hz'
    have h1 : q.1.1 ∈ M β' := hΨ.injOn trivial trivial (Total.toInf_injective hzz) ▸ q'.2.1
    exact Set.disjoint_left.1 (hdisj hβ) q.2.1.2 h1.2
  · obtain ⟨q, rfl⟩ := (hG' β).le hz
    obtain ⟨a, ha, hau⟩ := hΨ.exists_mem_verticalSpace trivial q.2.1
      ((hΨ.straighten hS β).hasEquationAt_double q.2.1) u
    exact ⟨_, (hG' β).ge ⟨⟨(q.1.1, a), q.2.1, ha⟩, rfl⟩, rfl, fun j hj =>
      hau j ((hΨ.dirs_imagePoint q.1.1).le ⟨i, hj, hi⟩)⟩
  · obtain ⟨z', hz', h1⟩ := h.exists_ne_zero (hwall β hz hz0) hz0
    exact ⟨z', hsub β hz', h1⟩

/-- **Framed bordisms with boundary theory are framed manifolds with boundary**: no continuation
beyond the boundary is needed to describe them. -/
theorem hasBoundary_iff : p.HasBoundary ↔ p.IsBoundaryFamily :=
  ⟨HasBoundary.isBoundaryFamily, IsBoundaryFamily.hasBoundary⟩

end CutData

end HigherBord

end
