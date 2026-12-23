/-
Holomorphic curves from finitely many discs.
-/
import Canon.Lemmas.EmbeddedContact.EndEstimate
import Canon.Lemmas.EmbeddedContact.Index.Difference
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Germs

/-!
# Curves from discs

The support of a curve with multiplicities is covered by discs, which are punctured at the ends of
the curve. Discs that meet in more than isolated points lie on one holomorphic curve: they are the
charts of its surface.

## Main definitions

* `EmbeddedContact.DiscsMeet φ i j`: two discs of a family coincide near a common point.
* `EmbeddedContact.IsDiscAtlas α X m φ σ C d`: a family of discs and punctured discs.

## Main results

* `EmbeddedContact.IsDiscAtlas.exists_isTamedCurve`: a connected family of discs is a curve.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Relation FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {m : ℝ × M → ℕ} {ι : Type*} {φ : ι → ℂ → ℝ × M}
  {σ : ι → ℤˣ} {C : ι → Set M} {d : ι → ℕ} {i j : ι} {a b : ℂ}

omit [IsManifold (𝓡 3) ∞ M] in
theorem pairDeriv_congr {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] {g g' : D → ℝ × M}
    {z : D} (h : g =ᶠ[𝓝 z] g') : pairDeriv g z = pairDeriv g' z := by
  have h1 := (h.fun_comp Prod.fst).mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ))
  have h2 := (h.fun_comp Prod.snd).mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 3)
  exact funext fun v => Prod.ext (DFunLike.congr_fun h1 v) (DFunLike.congr_fun h2 v)

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The chain rule** for maps of a surface. -/
theorem pairDeriv_comp {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] {g : D → ℝ × M}
    {q : ℂ → D} {a : ℂ} (hg : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g (q a))
    (hq : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q a) (v : ℂ) :
    pairDeriv (g ∘ q) a v =
      pairDeriv g (q a) ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q a) v) := by
  rw [pairDeriv_eq_mfderiv (hg.comp a hq), pairDeriv_eq_mfderiv hg, mfderiv_comp a hg hq]
  rfl

/-- Maps that agree on small circles have the same ends. -/
theorem Parametrisation.IsEnd.congr {u v : Parametrisation M} {p : u.Domain} {p' : v.Domain}
    {σ : ℤˣ} {C : Set M} {k : ℕ} (h : u.IsEnd α p σ C k) (hv : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t,
      u.map (u.endPoint p σ (r, t)) = v.map (v.endPoint p' σ (r, t))) : v.IsEnd α p' σ C k := by
  obtain ⟨hk, γ, T, c, hγ, hC, h1, h2⟩ := h
  refine ⟨hk, γ, T, c, hγ, hC, h1.congr' ((hv.prod_inl ⊤).mono fun q hq => ?_), fun W hW => ?_⟩
  · rw [hq q.2]
  · filter_upwards [h2 W hW, hv] with r h3 h4 t
    exact h4 t ▸ h3 t

/-- An end leaves each compact set. -/
theorem Parametrisation.IsEnd.disjoint_nhds {ψ : ℂ → ℝ × M} {s : ℤˣ} {C : Set M} {k : ℕ}
    (h : (planeMap {0} ψ).IsEnd α (0 : ℂ) s C k) (p : ℝ × M) :
    Disjoint (Filter.map ψ (𝓝[≠] 0)) (𝓝 p) := by
  have h1 : ContinuousAt (fun q : ℝ × M => ((s : ℤ) : ℝ) * q.1) p := by fun_prop
  refine Filter.disjoint_iff.2 ⟨{q | ((s : ℤ) : ℝ) * p.1 + 1 < (s : ℤ) * q.1}, ?_, _,
    h1.eventually (gt_mem_nhds (lt_add_one _)), disjoint_left.2 fun q h2 h3 =>
      lt_asymm (a := ((s : ℤ) : ℝ) * p.1 + 1) h2 h3⟩
  exact mem_map.2 (eventually_nhdsWithin_iff.2 (h.eventually_height _))

variable (φ) in
/-- The discs `φ i` and `φ j` have common points near two of their points, except there. -/
def DiscsMeet (i j : ι) : Prop :=
  ∃ a ∈ ball (0 : ℂ) 1, ∃ b ∈ ball (0 : ℂ) 1, ¬Disjoint (map (φ i) (𝓝[≠] a)) (map (φ j) (𝓝[≠] b))

variable (α X m φ σ C d) in
/-- The maps `φ i` are discs in the support of `m`. For `0 < d i` the disc is punctured at `0` and
has there an end at the `d i`-fold cover of `C i`, at plus or minus infinity by the sign `σ i`. The
concentric discs of half the radius cover all of them. -/
structure IsDiscAtlas : Prop where
  injOn (i : ι) : InjOn (φ i) (ball 0 1 \ {0})
  isSupportDisc (i : ι) (a : ℂ) : a ∈ ball (0 : ℂ) 1 → (d i = 0 ∨ a ≠ 0) →
    IsSupportDisc X m (φ i) a
  isEnd (i : ι) : d i ≠ 0 → (planeMap {0} (φ i)).IsEnd α (0 : ℂ) (σ i) (C i) (d i)
  disjoint (i j : ι) : d i ≠ 0 → d j ≠ 0 → i ≠ j →
    Disjoint (map (φ i) (𝓝[≠] 0)) (map (φ j) (𝓝[≠] 0))
  exists_not_disjoint (i : ι) (a : ℂ) : a ∈ ball (0 : ℂ) 1 → ∃ j, ∃ z ∈ closedBall (0 : ℂ) (1 / 2),
    ¬Disjoint (map (φ i) (𝓝[≠] a)) (map (φ j) (𝓝[≠] z))

namespace IsDiscAtlas

/-- Two discs are disjoint near two points, except there, or they coincide near them up to a
holomorphic coordinate. -/
theorem disjoint_or_exists [T2Space M] (hX : IsInvariantStructure X)
    (hm : IsWeightedCurve X univ m) (h : IsDiscAtlas α X m φ σ C d) (ha : a ∈ ball (0 : ℂ) 1)
    (hb : b ∈ ball (0 : ℂ) 1) : Disjoint (map (φ i) (𝓝[≠] a)) (map (φ j) (𝓝[≠] b)) ∨
      ∃ θ : ℂ → ℂ, AnalyticAt ℂ θ a ∧ θ a = b ∧ ∀ᶠ z in 𝓝[≠] a, φ j (θ z) = φ i z := by
  by_cases hia : d i = 0 ∨ a ≠ 0
  · have h1 := h.isSupportDisc i a ha hia
    by_cases hjb : d j = 0 ∨ b ≠ 0
    · exact (h1.disjoint_or_exists hX hm (h.isSupportDisc j b hb hjb)).imp_right
        fun ⟨θ, h2, h3, h4⟩ => ⟨θ, h2, h3, eventually_nhdsWithin_of_eventually_nhds h4⟩
    · obtain ⟨hj, rfl⟩ := not_or.1 hjb |>.imp_right not_not.1
      exact Or.inl (((h.isEnd j hj).disjoint_nhds (φ i a)).symm.mono_left h1.map_le)
  · obtain ⟨hi, rfl⟩ := not_or.1 hia |>.imp_right not_not.1
    by_cases hjb : d j = 0 ∨ b ≠ 0
    · exact Or.inl (((h.isEnd i hi).disjoint_nhds (φ j b)).mono_right
        (h.isSupportDisc j b hb hjb).map_le)
    · obtain ⟨hj, rfl⟩ := not_or.1 hjb |>.imp_right not_not.1
      rcases eq_or_ne i j with rfl | hij
      · exact Or.inr ⟨id, analyticAt_id, rfl, .of_forall fun _ => rfl⟩
      · exact Or.inl (h.disjoint i j hi hj hij)

/-- A part of a family of discs that does not meet the other discs. -/
theorem restrict (h : IsDiscAtlas α X m φ σ C d) {c : Set ι}
    (hc : ∀ i ∈ c, ∀ j, DiscsMeet φ i j → j ∈ c) :
    IsDiscAtlas α X m (fun i : c => φ i) (fun i : c => σ i) (fun i : c => C i)
      fun i : c => d i where
  injOn i := h.injOn i
  isSupportDisc i := h.isSupportDisc i
  isEnd i := h.isEnd i
  disjoint i j hi hj hij := h.disjoint i j hi hj (Subtype.coe_ne_coe.2 hij)
  exists_not_disjoint i a ha := by
    obtain ⟨j, z, hz, hj⟩ := h.exists_not_disjoint i a ha
    exact ⟨⟨j, hc i i.2 j ⟨a, ha, z, closedBall_subset_ball (by norm_num) hz, hj⟩⟩, z, hz, hj⟩

/-- **A connected family of discs** is a holomorphic curve. It passes only once through the points
where the support has one branch. -/
theorem exists_isTamedCurve [T2Space M] [Fintype ι] [Nonempty ι] (hX : IsInvariantStructure X)
    (hm : IsWeightedCurve X univ m) (h : IsDiscAtlas α X m φ σ C d)
    (hc : ∀ i j, ReflTransGen (DiscsMeet φ) i j) :
    ∃ u : Parametrisation M, u.IsTamedCurve α X ∧
      u.image = {p | ∃ i, ∃ a ∈ ball (0 : ℂ) 1, (d i = 0 ∨ a ≠ 0) ∧ φ i a = p} ∧
      u.HasEnds α (∑ i with σ i = 1, Finsupp.single (C i) (d i))
        (∑ i with σ i = -1, Finsupp.single (C i) (d i)) ∧
      ∀ x ∈ u.interior, ∀ y ∈ u.interior, HasOneBranch X m (u.map x) → u.map y = u.map x →
        y = x := by
  classical
  obtain ⟨D, _, _, q, hD, hDω, hat, hch, hq⟩ := exists_surface h.injOn fun i j a ha b hb =>
    h.disjoint_or_exists hX hm ha hb
  -- points of the discs that agree in the surface
  have hP {i j : ι} {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1)
      (hia : d i = 0 ∨ a ≠ 0) (hab : q i a = q j b) : (d j = 0 ∨ b ≠ 0) ∧ φ i a = φ j b := by
    have h1 := (h.isSupportDisc i a ha hia).map_le
    have h2 := (hq i j a ha b hb).1 hab
    by_cases hjb : d j = 0 ∨ b ≠ 0
    · exact ⟨hjb, by_contra fun hne =>
        h2 ((disjoint_nhds_nhds.2 hne).mono h1 (h.isSupportDisc j b hb hjb).map_le)⟩
    · obtain ⟨hj, rfl⟩ := not_or.1 hjb |>.imp_right not_not.1
      exact (h2 (((h.isEnd j hj).disjoint_nhds (φ i a)).symm.mono_left h1)).elim
  choose k hk hkq using fun x : D => hat (chartAt ℂ x) (chart_mem_atlas ℂ x)
  have hb {x y : D} (hy : y ∈ (chartAt ℂ x).source) : chartAt ℂ x y ∈ ball (0 : ℂ) 1 :=
    hk x ▸ (chartAt ℂ x).map_source hy
  have hx {x y : D} (hy : y ∈ (chartAt ℂ x).source) : q (k x) (chartAt ℂ x y) = y := by
    rw [← hkq x (hb hy), (chartAt ℂ x).left_inv hy]
  let u : Parametrisation M :=
    { Domain := D
      punctures := {i | d i ≠ 0}.toFinset.image fun i => q i 0
      map := fun x => φ (k x) (chartAt ℂ x x) }
  have hmap {i : ι} {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hia : d i = 0 ∨ a ≠ 0) :
      u.map (q i a) = φ i a :=
    (hP ha (hb (mem_chart_source ℂ _)) hia (hx (mem_chart_source ℂ _)).symm).2.symm
  have hint {i : ι} {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
      q i a ∈ u.interior ↔ d i = 0 ∨ a ≠ 0 := by
    refine ⟨fun h1 => ?_, fun hia h1 => ?_⟩
    · by_contra hia
      obtain ⟨hi, rfl⟩ := not_or.1 hia |>.imp_right not_not.1
      exact h1 (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, by simpa using hi, rfl⟩))
    · obtain ⟨j, hj, hj'⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h1)
      have h2 := (hP ha (mem_ball_self one_pos) hia hj'.symm).1
      simp at h2 hj
      exact hj h2
  -- the map in the chart at a point
  have hev {x : D} (hxu : x ∈ u.interior) :
      ∀ᶠ y in 𝓝 x, u.map y = φ (k x) (chartAt ℂ x y) := by
    have h1 : u.interior ∈ 𝓝 x := u.punctures.finite_toSet.isClosed.isOpen_compl.mem_nhds hxu
    filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x), h1] with y hy hyu
    rw [← hx hy] at hyu
    rw [← hmap (hb hy) ((hint (hb hy)).1 hyu), hx hy]
  have hsup {x : D} (hxu : x ∈ u.interior) : IsSupportDisc X m (φ (k x)) (chartAt ℂ x x) := by
    have hxs := mem_chart_source ℂ x
    rw [← hx hxs] at hxu
    exact h.isSupportDisc _ _ (hb hxs) ((hint (hb hxs)).1 hxu)
  have hsm {x : D} (hxu : x ∈ u.interior) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map x := by
    obtain ⟨U, hU, hxU, h1, -⟩ := hsup hxu
    exact ((h1.1.contMDiffAt (hU.mem_nhds hxU)).comp x (contMDiffOn_chart.contMDiffAt
      (chart_source_mem_nhds ℂ x))).congr_of_eventuallyEq (hev hxu)
  have hder {x : D} (hxu : x ∈ u.interior) (v : ℂ) : curveDeriv u x v =
      curveDeriv (planeMap ∅ (φ (k x))) (chartAt ℂ x x) v := by
    have hxs := mem_chart_source ℂ x
    have h1 : u.map ∘ (chartAt ℂ x).symm =ᶠ[𝓝 (chartAt ℂ x x)] φ (k x) := by
      have h2 := (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
      rw [ContinuousAt, (chartAt ℂ x).left_inv hxs] at h2
      filter_upwards [h2.eventually (hev hxu), (chartAt ℂ x).open_target.mem_nhds
        (mem_chart_target ℂ x)] with w hw hwt
      rw [Function.comp_apply, hw, (chartAt ℂ x).right_inv hwt]
    exact (congrFun (pairDeriv_comp_chartAt_symm ((hsm hxu).of_le (by simp))) v).symm.trans
      (congrFun (pairDeriv_congr h1) v)
  have hh : closedBall (0 : ℂ) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hqc (i : ι) : ContinuousOn (q i) (ball 0 1) := by
    obtain ⟨e, -, h1, h2⟩ := hch i
    exact (h1 ▸ e.continuousOn_symm).congr h2.symm
  have hcpt : CompactSpace D := by
    refine ⟨?_⟩
    have h1 : (univ : Set D) = ⋃ i, q i '' closedBall 0 (1 / 2) := by
      refine (eq_univ_of_forall fun x => ?_).symm
      have hxs := mem_chart_source ℂ x
      obtain ⟨j, z, hz, hj⟩ := h.exists_not_disjoint (k x) _ (hb hxs)
      exact mem_iUnion.2 ⟨j, z, hz, ((hq (k x) j _ (hb hxs) z (hh hz)).2 hj).symm.trans (hx hxs)⟩
    exact h1 ▸ isCompact_iUnion fun i => (isCompact_closedBall 0 _).image_of_continuousOn
      ((hqc i).mono hh)
  have hconn : ConnectedSpace D := by
    have h1 : (univ : Set D) = ⋃ i, q i '' ball 0 1 := by
      refine (eq_univ_of_forall fun x => ?_).symm
      exact mem_iUnion.2 ⟨k x, _, hb (mem_chart_source ℂ x), hx (mem_chart_source ℂ x)⟩
    refine connectedSpace_iff_univ.2 ⟨⟨q (Classical.arbitrary ι) 0, trivial⟩, ?_⟩
    refine h1 ▸ IsPreconnected.iUnion_of_reflTransGen (fun i =>
      (convex_ball _ _).isPreconnected.image _ (hqc i)) fun i j =>
        ReflTransGen.mono ?_ i j (hc i j)
    exact fun i j ⟨a, ha, b, hb, hab⟩ =>
      ⟨q i a, ⟨a, ha, rfl⟩, b, hb, ((hq i j a ha b hb).2 hab).symm⟩
  -- the charts at the punctures
  have hk {i : ι} (hi : d i ≠ 0) : k (q i 0) = i ∧ chartAt ℂ (q i 0) (q i 0) = 0 := by
    have h1 := hb (mem_chart_source ℂ (q i 0))
    have h2 := hx (mem_chart_source ℂ (q i 0))
    have h3 : ¬(d (k (q i 0)) = 0 ∨ chartAt ℂ (q i 0) (q i 0) ≠ 0) := fun h3 => by
      simpa [hi] using (hP h1 (mem_ball_self one_pos) h3 h2).1
    obtain ⟨h4, h5⟩ := not_or.1 h3 |>.imp_right not_not.1
    refine ⟨?_, h5⟩
    by_contra hne
    rw [h5] at h1 h2
    exact (hq _ _ _ h1 _ h1).1 h2 (h.disjoint _ _ h4 hi hne)
  have hend {i : ι} (hi : d i ≠ 0) : u.IsEnd α (q i 0) (σ i) (C i) (d i) := by
    refine (h.isEnd i hi).congr ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr t
    have h1 : r * Complex.exp (-((σ i : ℤ) : ℂ) * (2 * Real.pi * t : ℝ) * Complex.I) ∈
        ball (0 : ℂ) 1 \ {0} := by
      have h2 : ‖Complex.exp (-((σ i : ℤ) : ℂ) * (2 * Real.pi * t : ℝ) * Complex.I)‖ = 1 := by
        exact_mod_cast Complex.norm_exp_ofReal_mul_I (-((σ i : ℤ) : ℝ) * (2 * Real.pi * t))
      refine ⟨?_, by simp [hr.1.ne']⟩
      rw [mem_ball_zero_iff, norm_mul, h2, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact hr.2
    have h2 := hmap (i := i) h1.1 (Or.inr h1.2)
    change φ i (0 + _) = u.map ((chartAt ℂ (q i 0)).symm (chartAt ℂ (q i 0) (q i 0) + _))
    rw [(hk hi).2, zero_add, hkq _ h1.1, (hk hi).1, h2]
  -- regular points
  have hreg {i : ι} {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hia : d i = 0 ∨ a ≠ 0)
      (h0 : curveDeriv (planeMap ∅ (φ i)) a ≠ 0) : curveDeriv u (q i a) ≠ 0 := fun h1 => by
    obtain ⟨e, he, h2, h3⟩ := hch i
    have h4 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (q i) (ball 0 1) :=
      (h2 ▸ contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).congr h3.symm
    have h5 : ∀ᶠ z in 𝓝 a, d i = 0 ∨ z ≠ 0 := hia.elim (fun h => .of_forall fun _ => Or.inl h)
      fun h => (eventually_ne_nhds h).mono fun _ => Or.inr
    have h6 : φ i =ᶠ[𝓝 a] u.map ∘ q i := by
      filter_upwards [isOpen_ball.mem_nhds ha, h5] with z hz hz' using (hmap hz hz').symm
    refine h0 (ContinuousLinearMap.ext fun v => ?_)
    exact ((congrFun (pairDeriv_congr h6) v).trans (pairDeriv_comp
      ((hsm ((hint ha).2 hia)).mdifferentiableAt (by simp)) ((h4.contMDiffAt
        (isOpen_ball.mem_nhds ha)).mdifferentiableAt (by simp)) v)).trans (DFunLike.congr_fun h1 _)
  have hone {x y : D} (hxu : x ∈ u.interior) (hyu : y ∈ u.interior)
      (h1 : HasOneBranch X m (u.map x)) (hxy : u.map y = u.map x) : y = x := by
    have hxs := mem_chart_source ℂ x
    have hys := mem_chart_source ℂ y
    refine (hx hys).symm.trans (((hq _ _ _ (hb hys) _ (hb hxs)).2 ?_).trans (hx hxs))
    rw [h1 _ _ _ _ (hsup hyu) (hsup hxu) hxy rfl, disjoint_self]
    exact (inferInstance : (map (φ (k x)) (𝓝[≠] (chartAt ℂ x x))).NeBot).ne
  refine ⟨u, ⟨hcpt, hD, hconn, hDω, fun x hx => (hsm hx).contMDiffWithinAt, fun x hx v => ?_,
    fun p hp => ?_, ?_⟩, ?_, ?_, fun x hx y hy => hone hx hy⟩
  · obtain ⟨U, hU, hxU, h1, -⟩ := hsup hx
    rw [hder hx, hder hx]
    exact h1.2 _ hxU v
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨_, _, _, hend (by simpa using hi)⟩
  · let i : ι := Classical.arbitrary ι
    obtain ⟨a, ha, ha0⟩ : ∃ a ∈ ball (0 : ℂ) 1, a ≠ 0 := ⟨1 / 2, hh (by simp), by norm_num⟩
    have h2 := h.isSupportDisc i a ha (Or.inr ha0)
    have h3 : ∀ᶠ z : ℂ in 𝓝[≠] a, curveDeriv (planeMap ∅ (φ i)) z ≠ 0 := by
      obtain ⟨U, hU, haU, h3, h4, -⟩ := h2
      exact h3.eventually_curveDeriv_ne_zero hX hU haU (h4.mono sdiff_subset)
    obtain ⟨z, hz, hz1, hz2, hz3⟩ := (h3.and ((h2.tendsto_nhdsNE.eventually
      (hm.eventually_hasOneBranch hX _)).and
      (eventually_nhdsWithin_of_eventually_nhds ((isOpen_ball.eventually_mem ha).and
        (eventually_ne_nhds ha0))))).exists
    exact ⟨q i z, (hint hz2).2 (Or.inr hz3), fun x hxu => hone ((hint hz2).2 (Or.inr hz3)) hxu
      (by rwa [hmap hz2 (Or.inr hz3)]), hreg hz2 (Or.inr hz3) hz⟩
  · refine Set.ext fun p => ⟨fun ⟨x, hxu, hxp⟩ => ?_, fun ⟨i, a, ha, hia, hp⟩ =>
      ⟨q i a, (hint ha).2 hia, (hmap ha hia).trans hp⟩⟩
    have hxs := mem_chart_source ℂ x
    exact ⟨k x, _, hb hxs, (hint (hb hxs)).1 ((hx hxs).symm ▸ hxu), hxp⟩
  · have hsum (s : ℤˣ) : ∑ i with σ i = s, Finsupp.single (C i) (d i) =
        ∑ z ∈ u.punctures with σ (k z) = s, Finsupp.single (C (k z)) (d (k z)) := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_image fun i hi j hj hij => ?_]
      · refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm.trans
          (Finset.sum_congr rfl fun i hi => ?_)
        · have h1 : d i = 0 := by simpa using hi
          simp [h1]
        · rw [(hk (by simpa using hi)).1]
      · exact (hk (i := i) (by simpa using hi)).1.symm.trans
          ((congrArg k hij).trans (hk (i := j) (by simpa using hj)).1)
    refine ⟨fun x => σ (k x), fun x => C (k x), fun x => d (k x), fun p hp => ?_, hsum 1, hsum (-1)⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    have hi' : d i ≠ 0 := by simpa using hi
    beta_reduce
    rw [(hk hi').1]
    exact hend hi'

end IsDiscAtlas

end EmbeddedContact
