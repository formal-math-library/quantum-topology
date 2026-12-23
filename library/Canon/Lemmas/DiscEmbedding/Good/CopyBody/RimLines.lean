/-
The circle of a stage cut in its collar, and routes to it.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyBody.StageLoops
import Canon.Lemmas.DiscEmbedding.Good.PolygonalRoute
import Canon.Lemmas.DiscEmbedding.Grope.StageSet

/-!
# Circles and routes in a stage

In a stage cut at a depth of the collar the circle has weight one in horizontal lines of its
tori, and at every pair a radial arc of the torus, a line of the tube and finitely many segments of
the cut disc make a compact route from a point of the torus to the cut circle, which is a graph.

## Main definitions

* `DiscEmbedding.TubedDiscs.routeTo`: the route from a point of a torus.

## Main results

* `DiscEmbedding.TubedDiscs.loopWeight_circle`: the circle has weight one in the lines.
* `DiscEmbedding.TubedDiscs.exists_joinedIn_routeTo`: a route joins the torus to the circle.
* `DiscEmbedding.TubedDiscs.notMem_routeTo_of_kept`, `notMem_routeTo_of_torus`: what it avoids.
-/

open Set Metric Filter
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace DiscEmbedding

/-- A continuous map into `M` with values in a set of a set lifts continuously to it. -/
theorem exists_continuousOn_lift {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    {A : Set M} {D : Set A} (d₀ : D) {K : Set Y} {f : Y → M} (hf : ContinuousOn f K)
    (hA : ∀ y ∈ K, f y ∈ A) (hD : ∀ y (hy : y ∈ K), (⟨f y, hA y hy⟩ : A) ∈ D) :
    ∃ F : Y → D, ContinuousOn F K ∧ ∀ y ∈ K, ((F y : A) : M) = f y := by
  classical
  refine ⟨fun y => if h : y ∈ K then ⟨⟨f y, hA y h⟩, hD y h⟩ else d₀,
    continuousOn_iff_continuous_domRestrict.2 ?_, fun y hy => by simp [hy]⟩
  refine ((continuous_induced_rng.2 (continuous_induced_rng.2 ?_)))
  refine hf.domRestrict.congr fun y => ?_
  simp

namespace TubedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*} (T : TubedDiscs J M ι)
  {i : ι} {R : ℝ} {pq : (ι × ℂ) × (ι × ℂ)}

theorem continuous_torus_zero (h : pq ∈ T.pairs) : Continuous fun z => T.torus pq (z, 0) :=
  (T.isTube_torus pq h).contMDiff.continuous.comp (by fun_prop)

/-- **The circle of a stage cut in its collar has weight one in horizontal lines of the tori.** -/
theorem loopWeight_circle {D : Set ↥(T.stage i)} (hR : 0 < R) (hR1 : R ≤ 1)
    (hin : ∀ pq ∈ T.pairs, pq.1.1 = i → ‖pq.1.2‖ + T.tubeRadius ≤ R)
    (hkept : ∀ y : ↥(T.stage i), ∀ x ∈ T.kept i, ‖x‖ ≤ R → T.toFun i (x, 0) = y → y ∈ D)
    (hbulge : ∀ y : ↥(T.stage i), ∀ pq ∈ T.pairs, pq.1.1 = i →
      (y : M) ∈ T.tube pq ∪ T.punctured pq → y ∈ D)
    {S : Set C(Circle, D)} (hS : ∀ pq ∈ T.pairs, pq.1.1 = i → ∃ line ∈ S, ∃ q : ℂ,
      (∀ n : ℤ, T.tubeRadius ≤ |q.im - n|) ∧ ∀ s : ℝ,
        ((line (Circle.exp (2 * Real.pi * s)) : ↥(T.stage i)) : M) = T.torus pq (q + s, 0))
    {bd : C(Circle, D)}
    (hbd : ∀ z : Circle, ((bd z : ↥(T.stage i)) : M) = T.toFun i (R * z, 0)) :
    LoopWeight S 1 bd := by
  set r := T.tubeRadius
  let P := {pq // pq ∈ T.pairs ∧ pq.1.1 = i}
  have : Finite P := (T.pairs.finite_toSet.subset fun _ h => h.1).to_subtype
  have hkm : ∀ {x : ℂ}, ‖x‖ ≤ R → (∀ p : P, r ≤ ‖x - p.1.1.2‖) → x ∈ T.kept i := fun hx h =>
    ⟨hx.trans hR1, fun pq hpq he => h ⟨pq, hpq, he⟩⟩
  obtain ⟨F, hF, hFv⟩ := exists_continuousOn_lift (bd 1)
    (K := {x : ℂ | ‖x‖ ≤ R ∧ ∀ p : P, r ≤ ‖x - p.1.1.2‖})
    ((T.continuousOn_toFun i).comp (f := fun x : ℂ => (x, (0 : ℂ))) (by fun_prop) fun x hx =>
      T.mk_mem_domain (mem_closedBall_zero_iff.2 (hx.1.trans hR1)) (by simpa using T.radius_pos))
    (fun x hx => T.mem_stage_iff.2 (Or.inl ⟨x, hkm hx.1 hx.2, rfl⟩))
    fun x hx => hkept _ x (hkm hx.1 hx.2) hx.1 rfl
  have hG : ∀ p : P, ∃ G : ℂ × ℝ → D, ContinuousOn G (sphere 0 r ×ˢ Icc 0 T.height) ∧
      ∀ k ∈ sphere (0 : ℂ) r ×ˢ Icc 0 T.height,
        ((G k : ↥(T.stage i)) : M) = T.toFun i (p.1.1.2 + k.1, (k.2 : ℂ)) := fun p => by
    have hm : ∀ k ∈ sphere (0 : ℂ) r ×ˢ Icc 0 T.height,
        T.toFun i (p.1.1.2 + k.1, (k.2 : ℂ)) ∈ T.tube p.1 := fun k hk =>
      ⟨k, hk, congrArg (fun j => T.toFun j (p.1.1.2 + k.1, (k.2 : ℂ))) p.2.2⟩
    exact exists_continuousOn_lift (bd 1) ((T.continuousOn_toFun i).comp (by fun_prop) fun k hk =>
      T.mk_mem_domain (PlumbedDiscs.add_mem_closedBall_fst p.2.1
        ((mem_sphere_zero_iff_norm.1 hk.1).trans_lt T.tubeRadius_lt_radius))
        (T.norm_ofReal_lt_radius hk.2))
      (fun k hk => T.mem_stage_iff.2 (Or.inr ⟨p.1, p.2.1, p.2.2, Or.inl (hm k hk)⟩))
      fun k hk => hbulge _ p.1 p.2.1 p.2.2 (Or.inl (hm k hk))
  choose G hG hGv using hG
  have hH : ∀ p : P, ∃ H : ℂ → D, ContinuousOn H (puncturedPlane r) ∧
      ∀ z ∈ puncturedPlane r, ((H z : ↥(T.stage i)) : M) = T.torus p.1 (z, 0) := fun p =>
    exists_continuousOn_lift (bd 1) (T.continuous_torus_zero p.2.1).continuousOn
      (fun z hz => T.mem_stage_iff.2 (Or.inr ⟨p.1, p.2.1, p.2.2, Or.inr ⟨z, hz, rfl⟩⟩))
      fun z hz => hbulge _ p.1 p.2.1 p.2.2 (Or.inr ⟨z, hz, rfl⟩)
  choose H hH hHv using hH
  have hext : ∀ {a b : D}, ((a : ↥(T.stage i)) : M) = ((b : ↥(T.stage i)) : M) → a = b := fun h =>
    Subtype.ext (Subtype.ext h)
  have hne : ∀ {a : ℂ}, ‖a‖ = r → a ∈ puncturedPlane r := fun ha =>
    mem_puncturedPlane T.tubeRadius_pos.2.2.le ha.ge (by linarith [T.tubeRadius_pos.2.2])
  have hsep : Pairwise fun p p' : P => 2 * r ≤ ‖p.1.1.2 - p'.1.1.2‖ := fun p p' hne => by
    linarith [(T.separated p.1 p.2.1 p'.1 p'.2.1).1 (p.2.2.trans p'.2.2.symm)
      fun h => hne (Subtype.ext h), T.tubeRadius_lt_radius]
  refine LoopWeight.of_stage (c := fun p : P => p.1.1.2) T.tubeRadius_pos.1
    T.tubeRadius_pos.2.2.le hR T.height_pos.1.le (fun p => hin p.1 p.2.1 p.2.2) hsep hF hG hH
    (fun p z hz l hl => hext ?_) (fun p a ha => hext ?_) (fun p a ha => hext ?_) (fun p => ?_)
    fun z => hext ?_
  · have hzl : z + l ∈ puncturedPlane r := fun m hm => by
      have := hz (m - l) (sub_mem hm hl)
      rwa [show z - (m - l) = z + l - m by abel] at this
    rw [hHv p _ hzl, hHv p z hz]
    exact (T.isTube_torus p.1 p.2.1).apply_add hl z 0
  · have ha' := mem_sphere_zero_iff_norm.1 ha
    rw [hGv p _ ⟨ha, left_mem_Icc.2 T.height_pos.1.le⟩, hFv]
    · simp
    · refine ⟨(norm_add_le _ _).trans (by rw [ha']; exact hin p.1 p.2.1 p.2.2), fun p' => ?_⟩
      rcases eq_or_ne p p' with rfl | hne
      · rw [add_sub_cancel_left, ha']
      · exact le_norm_of_ne_hole hsep hne (by rw [add_sub_cancel_left, ha'])
  · have ha' := mem_sphere_zero_iff_norm.1 ha
    rw [hGv p _ ⟨ha, right_mem_Icc.2 T.height_pos.1.le⟩, hHv p a (hne ha'),
      T.torus_eq p.1 p.2.1 a 0 ha'.le (by simpa using T.tubeRadius_pos.1.le), add_zero, p.2.2]
  · obtain ⟨line, hl, q, hq, hline⟩ := hS p.1 p.2.1 p.2.2
    exact ⟨line, hl, q, hq, fun s => hext (by
      rw [hline, hHv p _ (mem_puncturedPlane_of_le_abs_im (by simpa using hq))])⟩
  · have hn : ‖(R : ℂ) * z‖ = R := by simp [abs_of_pos hR, Circle.norm_coe]
    refine (hbd z).trans (hFv _ ?_).symm
    exact ⟨hn.le, fun p => by
      linarith [hin p.1 p.2.1 p.2.2, norm_le_norm_add_norm_sub' ((R : ℂ) * z) p.1.1.2,
        norm_sub_rev ((R : ℂ) * z) p.1.1.2]⟩

/-- **The route from the point `q` of the torus of `pq`**: the radial arc of the torus, a line of
the tube, the segments `S` of the disc and the circle of radius `R`. -/
def routeTo (i : ι) (R : ℝ) (pq : (ι × ℂ) × (ι × ℂ)) (q : ℂ) (S : Set (ℂ × ℂ)) :
    Set ↥(T.stage i) :=
  {y | (y : M) ∈ (fun x => T.toFun i (x, 0)) '' (sphere 0 R ∪ ⋃ p ∈ S, segment ℝ p.1 p.2) ∪
    (fun t : ℝ => T.toFun pq.1.1 (pq.1.2 + (T.tubeRadius / ‖q‖) • q, (t : ℂ))) '' Icc 0 T.height ∪
    (fun t : ℝ => T.torus pq (t • q, 0)) '' Icc (T.tubeRadius / ‖q‖) 1}

/-- The points of the radial arc are kept by the puncture. -/
theorem smul_mem_puncturedPlane {q : ℂ} (hq : T.tubeRadius ≤ ‖q‖) (hq' : ‖q‖ ≤ 3 / 4) {t : ℝ}
    (ht : t ∈ Icc (T.tubeRadius / ‖q‖) 1) : t • q ∈ puncturedPlane T.tubeRadius := by
  have hn : 0 < ‖q‖ := T.tubeRadius_pos.1.trans_le hq
  have h0 : 0 ≤ t := (div_nonneg T.tubeRadius_pos.1.le hn.le).trans ht.1
  have h1 : ‖t • q‖ = t * ‖q‖ := by rw [norm_smul, Real.norm_of_nonneg h0]
  refine mem_puncturedPlane T.tubeRadius_pos.2.2.le ?_ ?_ <;> rw [h1]
  · have := mul_le_mul_of_nonneg_right ht.1 hn.le
    rwa [div_mul_cancel₀ _ hn.ne'] at this
  · exact (mul_le_of_le_one_left hn.le ht.2).trans hq'

theorem norm_foot {q : ℂ} (hq : T.tubeRadius ≤ ‖q‖) :
    ‖(T.tubeRadius / ‖q‖) • q‖ = T.tubeRadius := by
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg T.tubeRadius_pos.1.le (norm_nonneg _)),
    div_mul_cancel₀ _ (T.tubeRadius_pos.1.trans_le hq).ne']

variable {q : ℂ} {S : Set (ℂ × ℂ)}

/-- The circle and the segments of a route are kept. -/
theorem mem_kept_of_mem_graph (hR1 : R ≤ 1)
    (hin : ∀ pq ∈ T.pairs, pq.1.1 = i → ‖pq.1.2‖ + T.tubeRadius < R)
    (hS : ∀ p ∈ S, ∀ x ∈ segment ℝ p.1 p.2, x ∈ T.kept i ∧ ‖x‖ ≤ R) {x : ℂ}
    (hx : x ∈ sphere 0 R ∪ ⋃ p ∈ S, segment ℝ p.1 p.2) : x ∈ T.kept i ∧ ‖x‖ ≤ R := by
  rcases hx with hx | hx
  · have hn := mem_sphere_zero_iff_norm.1 hx
    exact ⟨⟨hn.le.trans hR1, fun pq h hi => by
      linarith [hin pq h hi, norm_le_norm_add_norm_sub' x pq.1.2, norm_sub_rev x pq.1.2]⟩, hn.le⟩
  · obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 hx
    exact hS p hp x hx

/-- The image of a route. -/
theorem image_routeTo (h : pq ∈ T.pairs) (hi : pq.1.1 = i) (hR1 : R ≤ 1)
    (hin : ∀ pq ∈ T.pairs, pq.1.1 = i → ‖pq.1.2‖ + T.tubeRadius < R)
    (hq : T.tubeRadius ≤ ‖q‖) (hq' : ‖q‖ ≤ 3 / 4)
    (hS : ∀ p ∈ S, ∀ x ∈ segment ℝ p.1 p.2, x ∈ T.kept i ∧ ‖x‖ ≤ R) :
    Subtype.val '' T.routeTo i R pq q S =
      (fun x => T.toFun i (x, 0)) '' (sphere 0 R ∪ ⋃ p ∈ S, segment ℝ p.1 p.2) ∪
        (fun t : ℝ => T.toFun pq.1.1 (pq.1.2 + (T.tubeRadius / ‖q‖) • q, (t : ℂ))) ''
          Icc 0 T.height ∪
        (fun t : ℝ => T.torus pq (t • q, 0)) '' Icc (T.tubeRadius / ‖q‖) 1 := by
  refine Subset.antisymm ?_ fun y hy => ⟨⟨y, ?_⟩, hy, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hy
  · rw [T.mem_stage_iff]
    rcases hy with (⟨x, hx, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
    exacts [Or.inl ⟨x, (T.mem_kept_of_mem_graph hR1 hin hS hx).1, rfl⟩,
      Or.inr ⟨pq, h, hi, Or.inl ⟨((T.tubeRadius / ‖q‖) • q, t),
        ⟨mem_sphere_zero_iff_norm.2 (T.norm_foot hq), ht⟩, rfl⟩⟩,
      Or.inr ⟨pq, h, hi, Or.inr ⟨_, T.smul_mem_puncturedPlane hq hq' ht, rfl⟩⟩]

/-- The line of a tube in a route is continuous. -/
theorem continuousOn_tubeLine (h : pq ∈ T.pairs) {a : ℂ} (ha : ‖a‖ ≤ T.tubeRadius) :
    ContinuousOn (fun t : ℝ => T.toFun pq.1.1 (pq.1.2 + a, (t : ℂ))) (Icc 0 T.height) :=
  (T.continuousOn_toFun _).comp (by fun_prop) fun _ ht => T.mk_mem_domain
    (PlumbedDiscs.add_mem_closedBall_fst h (ha.trans_lt T.tubeRadius_lt_radius))
    (T.norm_ofReal_lt_radius ht)

/-- Routes are compact. -/
theorem isCompact_routeTo (h : pq ∈ T.pairs) (hi : pq.1.1 = i) (hR1 : R ≤ 1)
    (hin : ∀ pq ∈ T.pairs, pq.1.1 = i → ‖pq.1.2‖ + T.tubeRadius < R)
    (hq : T.tubeRadius ≤ ‖q‖) (hq' : ‖q‖ ≤ 3 / 4) (hfin : S.Finite)
    (hS : ∀ p ∈ S, ∀ x ∈ segment ℝ p.1 p.2, x ∈ T.kept i ∧ ‖x‖ ≤ R) :
    IsCompact (T.routeTo i R pq q S) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff, T.image_routeTo h hi hR1 hin hq hq' hS]
  refine ((?_ : IsCompact _).union
    (isCompact_Icc.image_of_continuousOn (T.continuousOn_tubeLine h (T.norm_foot hq).le))).union
    (isCompact_Icc.image ((T.continuous_torus_zero h).comp (by fun_prop)))
  exact ((isCompact_sphere 0 R).union (isCompact_biUnion_segment hfin)).image_of_continuousOn
    ((T.continuousOn_toFun i).comp (by fun_prop) fun x hx => T.mk_mem_domain
      (T.kept_subset_closedBall i (T.mem_kept_of_mem_graph hR1 hin hS hx).1)
      (by simpa using T.radius_pos))

/-- Routes keep off the disc outside the circle. -/
theorem notMem_routeTo_of_kept (h : pq ∈ T.pairs) (hi : pq.1.1 = i) (hR1 : R ≤ 1)
    (hin : ∀ pq ∈ T.pairs, pq.1.1 = i → ‖pq.1.2‖ + T.tubeRadius < R)
    (hq : T.tubeRadius ≤ ‖q‖) (hq' : ‖q‖ ≤ 3 / 4)
    (hS : ∀ p ∈ S, ∀ x ∈ segment ℝ p.1 p.2, x ∈ T.kept i ∧ ‖x‖ ≤ R) {y : ↥(T.stage i)} {x : ℂ}
    (hx : x ∈ T.kept i) (hxR : R < ‖x‖) (hy : (y : M) = T.toFun i (x, 0)) :
    y ∉ T.routeTo i R pq q S := by
  rintro ((⟨x', hx', he⟩ | ⟨t, ht, he⟩) | ⟨t, ht, he⟩)
  · obtain ⟨hk, hn⟩ := T.mem_kept_of_mem_graph hR1 hin hS hx'
    obtain ⟨-, rfl⟩ := T.eq_of_kept hk hx (he.trans hy)
    exact hn.not_gt hxR
  · obtain ⟨-, rfl, -⟩ := T.eq_of_kept_tube h hx (T.norm_foot hq) ht (hy.symm.trans he.symm)
    linarith [hin pq h hi, T.norm_foot hq, norm_add_le pq.1.2 ((T.tubeRadius / ‖q‖) • q)]
  · exact T.kept_ne_punctured h hx (T.smul_mem_puncturedPlane hq hq' ht) (hy.symm.trans he.symm)

/-- Routes meet the tori only in the radial arc. -/
theorem notMem_routeTo_of_torus (h : pq ∈ T.pairs) (hR1 : R ≤ 1)
    (hin : ∀ pq ∈ T.pairs, pq.1.1 = i → ‖pq.1.2‖ + T.tubeRadius < R)
    (hq : T.tubeRadius ≤ ‖q‖)
    (hS : ∀ p ∈ S, ∀ x ∈ segment ℝ p.1 p.2, x ∈ T.kept i ∧ ‖x‖ ≤ R) {y : ↥(T.stage i)}
    {pq' : (ι × ℂ) × (ι × ℂ)} (h' : pq' ∈ T.pairs) {z : ℂ}
    (hz : z ∈ puncturedPlane T.tubeRadius)
    (hoff : ∀ t ∈ Icc (T.tubeRadius / ‖q‖) 1, ∀ l ∈ gaussLattice, z - l ≠ t • q)
    (hy : (y : M) = T.torus pq' (z, 0)) : y ∉ T.routeTo i R pq q S := by
  rintro ((⟨x', hx', he⟩ | ⟨t, ht, he⟩) | ⟨t, ht, he⟩)
  · exact T.kept_ne_punctured h' (T.mem_kept_of_mem_graph hR1 hin hS hx').1 hz (he.trans hy)
  · obtain ⟨rfl, -, l, hl, hla⟩ := T.torus_mem_tube pq' h' pq h z _ t ht (T.norm_foot hq).le
      (hy.symm.trans he.symm)
    exact hoff _ (left_mem_Icc.2 ((div_le_one (T.tubeRadius_pos.1.trans_le hq)).2 hq)) l hl hla
  · obtain rfl : pq' = pq := by
      by_contra hne
      exact T.torus_disjoint pq' h' pq h hne _ _ (hy.symm.trans he.symm)
    obtain ⟨-, hl⟩ := ((T.isTube_torus pq' h).eq_iff _ _).1 (he.trans hy)
    exact hoff t ht _ hl (sub_sub_cancel z (t • q))

/-- **Routes exist**: by finitely many segments the point of the torus is joined to the
circle. -/
theorem exists_joinedIn_routeTo (h : pq ∈ T.pairs) (hi : pq.1.1 = i) (hR : 0 < R) (hR1 : R ≤ 1)
    (hin : ∀ pq ∈ T.pairs, pq.1.1 = i → ‖pq.1.2‖ + T.tubeRadius < R)
    (hq : T.tubeRadius ≤ ‖q‖) (hq' : ‖q‖ ≤ 3 / 4) {y y' : ↥(T.stage i)}
    (hy : (y : M) = T.torus pq (q, 0)) (hy' : (y' : M) = T.toFun i ((R : ℂ), 0)) :
    ∃ S : Set (ℂ × ℂ), S.Finite ∧ (∀ p ∈ S, ∀ x ∈ segment ℝ p.1 p.2, x ∈ T.kept i ∧ ‖x‖ ≤ R) ∧
      JoinedIn (T.routeTo i R pq q S) y y' := by
  set r := T.tubeRadius
  set a : ℂ := (r / ‖q‖) • q
  have hr : 0 < r := T.tubeRadius_pos.1
  have ha : ‖a‖ = r := T.norm_foot hq
  let P := {pq // pq ∈ T.pairs ∧ pq.1.1 = i}
  have : Finite P := (T.pairs.finite_toSet.subset fun _ h => h.1).to_subtype
  let c : P → ℂ := fun p => p.1.1.2
  let i₀ : P := ⟨pq, h, hi⟩
  -- room to spare
  obtain ⟨e, he, heR, heI, hes⟩ : ∃ e, 0 < e ∧ e < R ∧ (∀ p, ‖c p‖ + (r + e) ≤ R - e) ∧
      r + e ≤ T.radius := by
    have hfin : ∀ᶠ e in nhdsWithin (0 : ℝ) (Ioi 0), ∀ p, ‖c p‖ + (r + e) ≤ R - e :=
      eventually_all.2 fun p => (Filter.Tendsto.eventually_le_const
        (show ‖c p‖ + r - R < 0 by linarith [hin p.1 p.2.1 p.2.2])
        ((continuous_const.add (continuous_const.mul continuous_id)).tendsto' 0 (‖c p‖ + r - R)
          (by simp) |>.mono_left nhdsWithin_le_nhds)).mono fun e
        (he : ‖c p‖ + r - R + 2 * e ≤ 0) => by linarith
    obtain ⟨e, h1, he⟩ := (hfin.and (Ioo_mem_nhdsGT (lt_min hR
      (sub_pos.2 T.tubeRadius_lt_radius)))).exists
    exact ⟨e, he.1, he.2.trans_le (min_le_left _ _), h1,
      by linarith [he.2.trans_le (min_le_right R (T.radius - r))]⟩
  have hsep : Pairwise fun p p' : P => 2 * (r + e) ≤ ‖c p - c p'‖ := fun p p' hne => by
    linarith [(T.separated p.1 p.2.1 p'.1 p'.2.1).1 (p.2.2.trans p'.2.2.symm)
      fun h => hne (Subtype.ext h)]
  set K : Set ℂ := {x | ‖x‖ ≤ R - e ∧ ∀ p, r + e ≤ ‖x - c p‖}
  set U : Set ℂ := ball 0 R ∩ ⋂ p, {x | r < ‖x - c p‖}
  have hU : IsOpen U := isOpen_ball.inter (isOpen_iInter_of_finite fun p =>
    isOpen_lt continuous_const (by fun_prop))
  have hKU : K ⊆ U := fun x hx => ⟨mem_ball_zero_iff.2 (by linarith [hx.1]),
    mem_iInter.2 fun p => show r < ‖x - c p‖ by linarith [hx.2 p]⟩
  set x₀ : ℂ := c i₀ + ((r + e) / r) • a
  set x₁ : ℂ := ((R - e : ℝ) : ℂ)
  have hx₁n : ‖x₁‖ = R - e :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (sub_pos.2 heR).le)
  have hrad : ∀ {x : ℂ}, x ∈ segment ℝ (c i₀ + a) x₀ →
      ∃ s ∈ Icc r (r + e), ‖x - c i₀‖ = s := fun {x} hx => by
    rw [segment_eq_image'] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    have hs : c i₀ + a + u • (x₀ - (c i₀ + a)) - c i₀ = ((r + u * e) / r) • a := by
      rw [show x₀ = c i₀ + ((r + e) / r) • a from rfl]
      match_scalars <;> field_simp <;> ring
    have hue : 0 ≤ u * e := mul_nonneg hu.1 he.le
    refine ⟨r + u * e, ⟨by linarith, by linarith [mul_le_of_le_one_left he.le hu.2]⟩, ?_⟩
    show ‖c i₀ + a + u • (x₀ - (c i₀ + a)) - c i₀‖ = _
    rw [hs, norm_smul, ha, Real.norm_of_nonneg (div_nonneg (by linarith) hr.le),
      div_mul_cancel₀ _ hr.ne']
  have hx₀ : x₀ ∈ K := by
    have hn : ‖x₀ - c i₀‖ = r + e := by
      rw [show x₀ - c i₀ = ((r + e) / r) • a by simp [x₀], norm_smul, ha,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hr.ne']
    refine ⟨?_, fun p => ?_⟩
    · linarith [norm_le_norm_add_norm_sub' x₀ (c i₀), heI i₀]
    · rcases eq_or_ne i₀ p with rfl | hne
      exacts [hn.ge, le_norm_of_ne_hole hsep hne hn.le]
  have hx₁ : x₁ ∈ K := ⟨hx₁n.le, fun p => by
    linarith [heI p, norm_le_norm_add_norm_sub' x₁ (c p), norm_sub_rev x₁ (c p)]⟩
  have hKc : IsPreconnected K :=
    (isPathConnected_roundHoles (c := c) (add_pos hr he) (sub_pos.2 heR) heI hsep
      ).isConnected.isPreconnected
  obtain ⟨S, hSf, hSU, hSj⟩ := exists_segments_joinedIn (U := connectedComponentIn U x₀)
    hU.connectedComponentIn isPreconnected_connectedComponentIn
    (mem_connectedComponentIn (hKU hx₀)) (hKc.subset_connectedComponentIn hx₀ hKU hx₁)
  set S' : Set (ℂ × ℂ) := S ∪ {(c i₀ + a, x₀), (x₁, (R : ℂ))}
  have hS' : ∀ p ∈ S', ∀ x ∈ segment ℝ p.1 p.2, x ∈ T.kept i ∧ ‖x‖ ≤ R := by
    intro p hp x hx
    suffices h2 : ‖x‖ ≤ R ∧ ∀ p, r ≤ ‖x - c p‖ from
      ⟨⟨h2.1.trans hR1, fun pq' h' hi' => h2.2 ⟨pq', h', hi'⟩⟩, h2.1⟩
    rcases hp with hp | hp
    · obtain ⟨h1, h2⟩ := connectedComponentIn_subset U x₀ (hSU p hp hx)
      exact ⟨(mem_ball_zero_iff.1 h1).le, fun p => (mem_iInter.1 h2 p : r < _).le⟩
    rcases hp with rfl | hp
    · obtain ⟨s, hs, hn⟩ := hrad hx
      refine ⟨by linarith [hs.2, heI i₀, norm_le_norm_add_norm_sub' x (c i₀)], fun p => ?_⟩
      rcases eq_or_ne i₀ p with rfl | hne
      · linarith [hs.1]
      · linarith [le_norm_of_ne_hole hsep hne (x := x) (by linarith [hs.2])]
    · rw [mem_singleton_iff.1 hp] at hx
      dsimp only at hx
      rw [segment_eq_image'] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      have hn : ‖x₁ + u • ((R : ℂ) - x₁)‖ = R - e + u * e := by
        rw [show x₁ + u • ((R : ℂ) - x₁) = ((R - e + u * e : ℝ) : ℂ) by
          simp [x₁, Complex.real_smul], Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [mul_nonneg hu.1 he.le])]
      refine ⟨by linarith [mul_le_of_le_one_left he.le hu.2], fun p => ?_⟩
      linarith [heI p, norm_le_norm_add_norm_sub' (x₁ + u • ((R : ℂ) - x₁)) (c p),
        norm_sub_rev (x₁ + u • ((R : ℂ) - x₁)) (c p), mul_nonneg hu.1 he.le]
  refine ⟨S', hSf.union (toFinite _), hS', ?_⟩
  rw [← Topology.IsInducing.subtypeVal.joinedIn_image ?_ ?_,
    T.image_routeTo h hi hR1 hin hq hq' hS']
  rotate_left
  · exact Or.inr ⟨1, right_mem_Icc.2 ((div_le_one (hr.trans_le hq)).2 hq), by simp [hy]⟩
  · exact Or.inl (Or.inl ⟨(R : ℂ), Or.inl (by simp [abs_of_pos hR]), hy'.symm⟩)
  rw [hy, hy']
  have hdisc : JoinedIn ((fun x => T.toFun i (x, 0)) '' ⋃ p ∈ S', segment ℝ p.1 p.2)
      (T.toFun i (c i₀ + a, 0)) (T.toFun i ((R : ℂ), 0)) := by
    have hmono : ∀ p ∈ S', segment ℝ p.1 p.2 ⊆ ⋃ p ∈ S', segment ℝ p.1 p.2 := fun p hp =>
      subset_biUnion_of_mem (u := fun p : ℂ × ℂ => segment ℝ p.1 p.2) hp
    refine JoinedIn.map_continuousOn ?_ ((T.continuousOn_toFun i).comp (by fun_prop) fun x hx => ?_)
    · exact (((joinedIn_segment _ _).mono
        (hmono (c i₀ + a, x₀) (Or.inr (mem_insert _ _)))).trans
        (hSj.mono (biUnion_subset_biUnion_left subset_union_left))).trans
        ((joinedIn_segment _ _).mono (hmono (x₁, (R : ℂ)) (Or.inr (mem_insert_of_mem _ rfl))))
    · obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 hx
      exact T.mk_mem_domain (T.kept_subset_closedBall i (hS' p hp x hx).1)
        (by simpa using T.radius_pos)
  have h0 : (0 : ℝ) ∈ Icc 0 T.height := left_mem_Icc.2 T.height_pos.1.le
  have hh : T.height ∈ Icc 0 T.height := right_mem_Icc.2 T.height_pos.1.le
  have htube := (((convex_Icc (0 : ℝ) T.height).isPathConnected ⟨0, h0⟩).image'
    (T.continuousOn_tubeLine h ha.le)).joinedIn _ (mem_image_of_mem _ hh) _ (mem_image_of_mem _ h0)
  have hle : r / ‖q‖ ≤ 1 := (div_le_one (hr.trans_le hq)).2 hq
  have harc := (((convex_Icc (r / ‖q‖) 1).isPathConnected ⟨1, right_mem_Icc.2 hle⟩).image
    (f := fun t : ℝ => T.torus pq (t • q, 0))
    ((T.continuous_torus_zero h).comp (by fun_prop))).joinedIn _
      (mem_image_of_mem _ (right_mem_Icc.2 hle)) _ (mem_image_of_mem _ (left_mem_Icc.2 hle))
  simp only [one_smul, Complex.ofReal_zero] at htube harc
  rw [T.torus_eq pq h a 0 ha.le (by simpa using hr.le), add_zero] at harc
  refine (harc.mono subset_union_right).trans ((htube.mono ?_).trans ?_)
  · exact subset_union_right.trans subset_union_left
  · rw [hi]
    exact hdisc.mono ((image_mono subset_union_right).trans
      (subset_union_left.trans subset_union_left))

end TubedDiscs

end DiscEmbedding

end
