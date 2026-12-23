/-
Small spheres added to a surface.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CapsWindow
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.TwoCaps
import Canon.Lemmas.Manifold.BallNormalise

/-!
# Adding spheres to a surface

In a local theory of dotted surfaces let a sphere with some dots be added to a surface, in a window
off this surface.  Neither the places of the dots nor the place of the sphere in the window matter
for the class of the result.  Near a point of the surface a sphere with three dots may be exchanged
for two dots on the surface.

## Main definitions

* `ComparisonTheorems.WehrliEmbedded.LocalTheory.AddsSphere`: a sphere with dots is added in a window.

## Main results

* `LocalTheory.AddsSphere.cls_eq_of_range_subset`: the sphere moves in its window.
* `LocalTheory.exists_cls_eq_of_plane`: two dots near a sphere.
-/

open Set Function Metric Topology Manifold Filter FurtherNotions FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

/-- The sphere is a smooth surface. -/
theorem isSurfaceAt_sphere {p : ℂ × ℝ} (hp : p ∈ AnnularCobordism.sphere) :
    IsSurfaceAt AnnularCobordism.sphere p := by
  have h : ∀ q : ℂ × ℝ, q ∈ AnnularCobordism.sphere ↔ ‖q.1‖ ^ 2 = 1 - q.2 ^ 2 := fun q =>
    eq_sub_iff_add_eq.symm
  rw [show AnnularCobordism.sphere = {q : ℂ × ℝ | ‖q.1‖ ^ 2 = 1 - q.2 ^ 2} from Set.ext h]
  refine isSurfaceAt_revolution (f := fun t => 1 - t ^ 2) (by fun_prop) (fun t ht h0 => ?_)
    ((h p).1 hp)
  have h1 : deriv (fun t : ℝ => 1 - t ^ 2) t = -(2 * t) := by simp
  rw [h1, neg_eq_zero, mul_eq_zero, or_iff_right two_ne_zero] at h0
  simp [h0] at ht

/-- The sphere has infinitely many points. -/
theorem infinite_sphere : AnnularCobordism.sphere.Infinite :=
  isConnected_sphere.isPreconnected.infinite_of_nontrivial
    ⟨(0, 1), by simp [AnnularCobordism.sphere], (0, -1), by simp [AnnularCobordism.sphere],
      fun h => by norm_num at h⟩

namespace LocalTheory

variable {Ω : Set (ℂ × ℝ)} {S V : Type*} [AddCommGroup V] (L : LocalTheory Ω S V)

/-- The surface `W'` consists of the surface `W` and of a sphere in the window `e` off `W`, which
carries `n` more dots. -/
structure AddsSphere (W : S) (e : ℂ × ℝ → ℂ × ℝ) (n : ℕ) (W' : S) : Prop where
  isWindow : IsWindow Ω e
  disjoint : Disjoint (L.carrier W) (range e)
  carrier_eq : L.carrier W' = L.carrier W ∪ e '' AnnularCobordism.sphere
  exists_dots : ∃ P ⊆ AnnularCobordism.sphere, P.ncard = n ∧ L.dots W' = L.dots W ∪ e '' P

variable {L} {W W' W'' : S} {e f : ℂ × ℝ → ℂ × ℝ} {n : ℕ}

/-- A surface has no dots off its points. -/
theorem disjoint_dots (h : Disjoint (L.carrier W) (range e)) : Disjoint (L.dots W) (range e) :=
  h.mono_left ((L.dots_subset W).trans inter_subset_left)

/-- In the window the surface with the sphere is a sphere. -/
theorem AddsSphere.looksLike (h : L.AddsSphere W e n W') :
    ∃ P ⊆ AnnularCobordism.sphere, P.ncard = n ∧ L.LooksLike e AnnularCobordism.sphere P W' := by
  obtain ⟨P, hP, hn, hd⟩ := h.exists_dots
  refine ⟨P, hP, hn, ?_, ?_⟩
  · rw [h.carrier_eq, preimage_union, preimage_eq_empty h.disjoint, empty_union,
      h.isWindow.injective.preimage_image]
  · rw [hd, preimage_union, preimage_eq_empty (disjoint_dots h.disjoint), empty_union,
      h.isWindow.injective.preimage_image]

/-- Outside the window the sphere changes nothing. -/
theorem AddsSphere.agreeOff (h : L.AddsSphere W e n W') : L.AgreeOff e W' W := by
  obtain ⟨P, -, -, hd⟩ := h.exists_dots
  constructor
  · rw [h.carrier_eq, union_sdiff_distrib, sdiff_eq_empty.2 (image_subset_range _ _), union_empty]
  · rw [hd, union_sdiff_distrib, sdiff_eq_empty.2 (image_subset_range _ _), union_empty]

/-- A surface is empty in a window off it. -/
theorem looksLike_empty (h : Disjoint (L.carrier W) (range e)) : L.LooksLike e ∅ ∅ W :=
  ⟨preimage_eq_empty h, preimage_eq_empty (disjoint_dots h)⟩

/-- A sphere without dots gives `0`. -/
theorem AddsSphere.cls_eq_zero (h : L.AddsSphere W e 0 W') : L.cls W' = 0 := by
  obtain ⟨P, hP, hn, h1, h2⟩ := h.looksLike
  have hf : P.Finite := h2 ▸ (L.finite_dots W').preimage h.isWindow.injective.injOn
  exact L.cls_eq_zero_of_sphere h.isWindow h1 (h2.trans ((ncard_eq_zero hf).1 hn))

/-- A sphere with one dot may be left out. -/
theorem AddsSphere.cls_eq (h : L.AddsSphere W e 1 W') : L.cls W' = L.cls W := by
  obtain ⟨P, hP, hn, h1, h2⟩ := h.looksLike
  obtain ⟨p, rfl⟩ := ncard_eq_one.1 hn
  exact L.cls_eq_of_dottedSphere h.isWindow h1 h2 (looksLike_empty h.disjoint).1
    (looksLike_empty h.disjoint).2 h.agreeOff.1 h.agreeOff.2

/-- A sphere with dots may be added in a window off a surface. -/
theorem exists_addSphere (he : IsWindow Ω e) (h : Disjoint (L.carrier W) (range e))
    {P : Set (ℂ × ℝ)} (hP : P ⊆ AnnularCobordism.sphere) (hf : P.Finite) :
    ∃ W', L.carrier W' = L.carrier W ∪ e '' AnnularCobordism.sphere ∧
      L.dots W' = L.dots W ∪ e '' P := by
  obtain ⟨W', h1, h2⟩ := L.exists_implant W he (looksLike_empty h).1 isCompact_sphere.isClosed
    (fun _ => isSurfaceAt_sphere) isCompact_sphere (fun q hq => iff_of_false hq (notMem_empty q))
    hf hP
  refine ⟨W', ?_, ?_⟩
  · refine eq_of_preimage_eq (e := e) ?_ ?_
    · rw [h1.1, preimage_union, (looksLike_empty h).1, empty_union, he.injective.preimage_image]
    · rw [← h2.1, union_sdiff_distrib, sdiff_eq_empty.2 (image_subset_range _ _), union_empty]
  · refine eq_of_preimage_eq (e := e) ?_ ?_
    · rw [h1.2, preimage_union, (looksLike_empty h).2, empty_union, he.injective.preimage_image]
    · rw [← h2.2, union_sdiff_distrib, sdiff_eq_empty.2 (image_subset_range _ _), union_empty]

/-- A sphere with any number of dots may be added in a window off a surface. -/
theorem exists_addsSphere (he : IsWindow Ω e) (h : Disjoint (L.carrier W) (range e)) (n : ℕ) :
    ∃ W', L.AddsSphere W e n W' := by
  obtain ⟨P, hP, hf, hn⟩ := infinite_sphere.exists_subset_ncard_eq n
  obtain ⟨W', h1, h2⟩ := exists_addSphere he h hP hf
  exact ⟨W', he, h, h1, P, hP, hn, h2⟩

/-- The places of the dots on a connected part of a surface in a window do not matter. -/
theorem cls_eq_of_image_dots {X Y : S} (he : IsWindow Ω e) (hXY : L.carrier X = L.carrier Y)
    {A D P Q : Set (ℂ × ℝ)} (hA : IsPreconnected A) (hAX : e '' A ⊆ L.carrier X)
    (hD : Disjoint D (range e)) (hP : P ⊆ A) (hQ : Q ⊆ A) (hPQ : P.ncard = Q.ncard)
    (hX : L.dots X = D ∪ e '' P) (hY : L.dots Y = D ∪ e '' Q) : L.cls X = L.cls Y := by
  have h1 : Disjoint D (e '' A) := hD.mono_right (image_subset_range _ _)
  have key : ∀ R ⊆ A, (D ∪ e '' R) \ e '' A = D ∧ ((D ∪ e '' R) ∩ e '' A).ncard = R.ncard :=
    fun R hR => by
      rw [union_sdiff_distrib, sdiff_eq_empty.2 (image_mono hR), union_empty, h1.sdiff_eq_left,
        union_inter_distrib_right, h1.inter_eq, empty_union, inter_eq_left.2 (image_mono hR),
        ncard_image_of_injective _ he.injective]
      exact ⟨rfl, rfl⟩
  refine L.cls_eq_of_ncard_eq hXY (hA.image e he.contDiff.continuous.continuousOn)
    (subset_inter hAX ((image_subset_range _ _).trans he.range_subset)) ?_ ?_
  · rw [hX, hY, (key P hP).1, (key Q hQ).1]
  · rw [hX, hY, (key P hP).2, (key Q hQ).2, hPQ]

/-- The places of the dots on the sphere do not matter. -/
theorem AddsSphere.cls_eq_cls (h : L.AddsSphere W e n W') (h' : L.AddsSphere W e n W'') :
    L.cls W' = L.cls W'' := by
  obtain ⟨P, hP, hn, hd⟩ := h.exists_dots
  obtain ⟨Q, hQ, hn', hd'⟩ := h'.exists_dots
  exact cls_eq_of_image_dots h.isWindow (h.carrier_eq.trans h'.carrier_eq.symm)
    isConnected_sphere.isPreconnected (h.carrier_eq ▸ subset_union_right) (disjoint_dots h.disjoint)
    hP hQ (hn.trans hn'.symm) hd hd'

/-- A reflection of the window changes nothing. -/
theorem AddsSphere.comp_neg (h : L.AddsSphere W e n W') : L.AddsSphere W (e ∘ Neg.neg) n W' := by
  have hs : ∀ q, -q ∈ AnnularCobordism.sphere ↔ q ∈ AnnularCobordism.sphere := fun q => by
    simp [AnnularCobordism.sphere]
  have hi : ∀ A : Set (ℂ × ℝ), (e ∘ Neg.neg) '' (Neg.neg '' A) = e '' A := fun A => by
    rw [← image_comp]
    simp
  obtain ⟨P, hP, hn, hd⟩ := h.exists_dots
  refine ⟨h.isWindow.comp_of_inverse contDiff_neg contDiff_neg neg_neg neg_neg,
    h.disjoint.mono_right (range_comp_subset_range _ _), ?_, Neg.neg '' P, ?_,
    (ncard_image_of_injective _ neg_injective).trans hn, (hi P).symm ▸ hd⟩
  · rw [h.carrier_eq, ← hi]
    congr 2
    ext q
    simp [hs]
  · rintro _ ⟨q, hq, rfl⟩
    exact (hs q).2 (hP hq)

/-- **The sphere moves in its window.**  Adding it in a smaller window gives the same class. -/
theorem AddsSphere.cls_eq_of_range_subset (h : L.AddsSphere W e n W') (h' : L.AddsSphere W f n W'')
    (hfe : range f ⊆ range e) : L.cls W' = L.cls W'' := by
  have he := h.isWindow
  obtain ⟨-, g, hg, hge, -⟩ := he.exists_inverse
  -- the smaller window in the coordinates of the larger one
  have hbij : ∀ {f}, IsWindow Ω f → range f ⊆ range e → ContDiff ℝ ∞ (g ∘ f) ∧
      (∀ q, e (g (f q)) = f q) ∧ ∀ q, Bijective (fderiv ℝ (g ∘ f) q) := fun {f} hf hfe => by
    have heg : ∀ q, e (g (f q)) = f q := fun q => by
      obtain ⟨p, hp⟩ := hfe (mem_range_self q)
      rw [← hp, hge]
    have hψ : ContDiff ℝ ∞ (g ∘ f) := hg.comp_contDiff hf.contDiff fun q => hfe (mem_range_self q)
    refine ⟨hψ, heg, fun q => ?_⟩
    have h1 := fderiv_comp q (he.contDiff.differentiable (by simp) ((g ∘ f) q))
      (hψ.differentiable (by simp) q)
    rw [show e ∘ g ∘ f = f from funext heg] at h1
    refine (Bijective.of_comp_iff' (he.bijective_fderiv ((g ∘ f) q)) _).1 ?_
    rw [← ContinuousLinearMap.coe_comp, ← h1]
    exact hf.bijective_fderiv q
  have key : ∀ {f}, L.AddsSphere W f n W'' → range f ⊆ range e → 0 < (fderiv ℝ (g ∘ f) 0).det →
      L.cls W' = L.cls W'' := fun {f} h' hfe hdet => by
    have hf := h'.isWindow
    obtain ⟨hψ, heg, hψd⟩ := hbij hf hfe
    obtain ⟨Θ, hΘ, hΘψ⟩ := exists_supportedFamily_eqOn_ball isOpen_univ (subset_univ _)
      hψ.contDiffOn (fun p _ q _ hpq => hf.injective (by
        rw [← heg p, ← heg q]
        exact congrArg e hpq)) (fun x _ => hψd x) hdet
    obtain ⟨R, hR, hRe⟩ := hΘ.exists_conj isOpen_univ he.contDiff.contDiffOn he.injective.injOn
      fun x _ => he.bijective_fderiv x
    rw [image_univ] at hR
    have hsph : AnnularCobordism.sphere ⊆ closedBall (0 : ℂ × ℝ) 1 := fun q hq => by
      have hq : ‖q.1‖ ^ 2 + q.2 ^ 2 = 1 := hq
      rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs]
      exact max_le (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg q.2]) zero_le_one).2
        (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ‖q.1‖]) zero_le_one)
    have hRs : ∀ A ⊆ AnnularCobordism.sphere, R 1 '' (e '' A) = f '' A := fun A hA => by
      rw [image_image]
      refine image_congr fun q hq => ?_
      rw [hRe 1 q (mem_univ q),
        ((eventually_nhdsSet_iff_forall.1 hΘψ) q (hsph (hA hq))).self_of_nhds]
      exact heg q
    have hRW : ∀ A, Disjoint A (range e) → R 1 '' A = A := fun A hA =>
      (image_congr fun q hq => hR.eq_of_notMem 1 (disjoint_left.1 hA hq)).trans (image_id' A)
    obtain ⟨P, hP, hn, hd⟩ := h.exists_dots
    obtain ⟨X, hX, hXd, hXc⟩ := L.exists_move W' (hR.mono he.range_subset)
    rw [← hXc]
    refine AddsSphere.cls_eq_cls (e := f) ⟨hf, h'.disjoint, ?_, P, hP, hn, ?_⟩ h'
    · rw [hX, h.carrier_eq, image_union, hRW _ h.disjoint, hRs _ subset_rfl]
    · rw [hXd, hd, image_union, hRW _ (disjoint_dots h.disjoint), hRs _ hP]
  rcases lt_trichotomy 0 (fderiv ℝ (g ∘ f) 0).det with h0 | h0 | h0
  · exact key h' hfe h0
  · have h1 := (LinearEquiv.ofBijective (fderiv ℝ (g ∘ f) 0 : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ)
      ((hbij h'.isWindow hfe).2.2 0)).isUnit_det'.ne_zero
    exact absurd h0.symm h1
  · refine key h'.comp_neg ((range_comp_subset_range _ _).trans hfe) ?_
    have h1 : g ∘ f ∘ Neg.neg = fun q => (g ∘ f) ((-1 : ℝ) • q) := by
      ext q <;> simp
    have h2 : Module.finrank ℝ (ℂ × ℝ) = 3 := by
      rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self]
    rw [h1, fderiv_comp_smul, smul_zero, ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, h2]
    have h3 : LinearMap.det (fderiv ℝ (g ∘ f) 0 : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) < 0 := h0
    linarith

/-- Adding a sphere in overlapping windows gives the same class. -/
theorem AddsSphere.cls_eq_of_inter (h : L.AddsSphere W e n W') (h' : L.AddsSphere W f n W'')
    (hef : (range e ∩ range f).Nonempty) : L.cls W' = L.cls W'' := by
  obtain ⟨p, hp⟩ := hef
  obtain ⟨g, hg, -⟩ := exists_smallWindow (h.isWindow.isOpenEmbedding.isOpen_range.inter
    h'.isWindow.isOpenEmbedding.isOpen_range) hp
  obtain ⟨X, hX⟩ := exists_addsSphere (L := L) (W := W) ⟨hg.contDiff, hg.injective,
    hg.bijective_fderiv, hg.range_subset.trans (inter_subset_left.trans h.isWindow.range_subset)⟩
    (h.disjoint.mono_right (hg.range_subset.trans inter_subset_left)) n
  rw [h.cls_eq_of_range_subset hX (hg.range_subset.trans inter_subset_left),
    h'.cls_eq_of_range_subset hX (hg.range_subset.trans inter_subset_right)]

/-- **Two dots near a sphere.**  Where a surface is a plane, two dots on it may be replaced by a
sphere with three dots above it. -/
theorem exists_cls_eq_of_plane {X : S} (he : IsWindow Ω e) (hW : L.LooksLike e {q | q.2 = 0} ∅ W)
    (hX : L.carrier X = L.carrier W) {P : Set (ℂ × ℝ)} (hP : P ⊆ {q | q.2 = 0}) (hn : P.ncard = 2)
    (hXd : L.dots X = L.dots W ∪ e '' P) :
    ∃ g, IsWindow {q | 0 < q.2} g ∧ ∀ Y, L.AddsSphere W (e ∘ g) 3 Y → L.cls Y = L.cls X := by
  obtain ⟨g, κ, hg, hκ, hκ0, hκs, x, hx, hxκ⟩ := exists_capsWindow
  refine ⟨g, hg, fun Y hY => ?_⟩
  have heκ : IsWindow Ω (e ∘ κ) := he.precomp hκ
  have hd : ∀ q, e q ∉ L.dots W := fun q hq => notMem_empty q (hW.2.subset hq)
  have hcap : ∀ s : ℝ, 1 / 2 ≤ |s| → ((1 : ℂ), s) ∈ caps := fun s hs => by
    simp [caps, capProfile_of_le_abs hs]
  -- the points of the upper and the lower cap
  obtain ⟨a, ha, haκ⟩ := (hκs (1, 1 / 2)).2 ⟨hcap _ (le_abs_self _), by norm_num⟩
  obtain ⟨b, hb, hbκ⟩ := (hκs (1, 1)).2 ⟨hcap _ (by norm_num), by norm_num⟩
  have hΩ : ∀ q, e q ∈ Ω := fun q => he.range_subset (mem_range_self q)
  have hWY : L.carrier W ⊆ L.carrier Y := hY.carrier_eq ▸ subset_union_left
  obtain ⟨W₁, hW₁, hW₁d⟩ := L.exists_dots Y ((L.finite_dots W).insert (e (g x)))
    (insert_subset ⟨hY.carrier_eq ▸ Or.inr (mem_image_of_mem (e ∘ g) hx), hΩ _⟩
      ((L.dots_subset W).trans (inter_subset_inter_left _ hWY)))
  have hl : L.LooksLike (e ∘ κ) caps ∅ W₁ := by
    constructor
    · ext q
      have h1 : e (κ q) ∈ L.carrier W ↔ (κ q).2 = 0 := Set.ext_iff.1 hW.1 (κ q)
      rw [mem_preimage, hW₁, hY.carrier_eq, comp_apply, mem_union, h1, image_comp,
        he.injective.mem_set_image, hκ0, hκs, ← and_or_left]
      refine and_iff_left_of_imp fun hq => lt_or_gt_of_ne fun h0 => ?_
      have h2 : ‖q.1‖ ^ 2 = capProfile q.2 := hq
      rw [h0, capProfile_of_le (by norm_num)] at h2
      nlinarith [sq_nonneg ‖q.1‖]
    · rw [hW₁d]
      refine eq_empty_of_forall_notMem fun q hq => hq.elim (fun h1 => hxκ ?_) (hd _)
      exact ⟨q, he.injective h1⟩
  have hmem : ∀ s : ℝ, 1 / 2 ≤ |s| → e (κ (1, s)) ∈ L.carrier W₁ ∩ Ω := fun s hs =>
    ⟨hl.1.superset (hcap s hs), hΩ _⟩
  obtain ⟨U, hU, hUd⟩ := L.exists_dots W₁
    (((L.finite_dots W₁).insert (e (κ (1, 1)))).insert (e (κ (1, 1 / 2))))
    (insert_subset (hmem _ (le_abs_self _)) (insert_subset (hmem _ (by norm_num))
      (L.dots_subset W₁)))
  obtain ⟨U', hU', hUd'⟩ := L.exists_dots W₁
    (((L.finite_dots W₁).insert (e (κ (1, -1)))).insert (e (κ (1, -(1 / 2)))))
    (insert_subset (hmem _ (by norm_num)) (insert_subset (hmem _ (by norm_num)) (L.dots_subset W₁)))
  have h1 : L.cls U = L.cls U' := L.cls_eq_of_caps heκ hl hU hUd hU' hUd'
  have h2 : L.AddsSphere W (e ∘ g) 3 U := by
    refine ⟨hY.isWindow, hY.disjoint, hU.trans (hW₁.trans hY.carrier_eq), {a, b, x}, ?_, ?_, ?_⟩
    · simp [insert_subset_iff, ha, hb, hx]
    · refine ncard_eq_three.2 ⟨a, b, x, fun h => ?_, fun h => ?_, fun h => ?_, rfl⟩
      · rw [h, hbκ] at haκ
        simpa using hκ.injective haκ
      · exact hxκ (h ▸ haκ ▸ mem_range_self _)
      · exact hxκ (h ▸ hbκ ▸ mem_range_self _)
    · rw [hUd, hW₁d, image_insert_eq, image_insert_eq, image_singleton, comp_apply, comp_apply,
        comp_apply, haκ, hbκ, union_comm, insert_union, insert_union, singleton_union]
  -- without the sphere
  obtain ⟨Z, hZ, hZd⟩ := L.exists_dots W
    (((L.finite_dots W).insert (e (κ (1, -1)))).insert (e (κ (1, -(1 / 2)))))
    (insert_subset ⟨hW.1.superset ((hκ0 _).2 ⟨hcap _ (by norm_num), by norm_num⟩), hΩ _⟩
      (insert_subset ⟨hW.1.superset ((hκ0 _).2 ⟨hcap _ (by norm_num), by norm_num⟩), hΩ _⟩
        (L.dots_subset W)))
  have h3 : L.AddsSphere Z (e ∘ g) 1 U' := by
    refine ⟨hY.isWindow, hZ ▸ hY.disjoint, (hU'.trans (hW₁.trans hY.carrier_eq)).trans (hZ ▸ rfl),
      {x}, singleton_subset_iff.2 hx, ncard_singleton x, ?_⟩
    rw [hUd', hW₁d, hZd, image_singleton, union_singleton, comp_apply, insert_comm _ (e (g x)),
      insert_comm _ (e (g x))]
  rw [hY.cls_eq_cls h2, h1, h3.cls_eq]
  have hpl : IsPreconnected {q : ℂ × ℝ | q.2 = 0} :=
    (convex_hyperplane (LinearMap.snd ℝ ℂ ℝ).isLinear 0).isPreconnected
  refine cls_eq_of_image_dots he (hZ.trans hX.symm) hpl
    (hZ ▸ hW.1 ▸ image_preimage_subset _ _) (P := {κ (1, -(1 / 2)), κ (1, -1)})
    (disjoint_right.2 (forall_mem_range.2 hd)) ?_ hP ?_ ?_ hXd
  · refine insert_subset ((hκ0 _).2 ⟨hcap _ (by norm_num), by norm_num⟩)
      (singleton_subset_iff.2 ((hκ0 _).2 ⟨hcap _ (by norm_num), by norm_num⟩))
  · rw [hn, ncard_pair fun h => ?_]
    simpa using hκ.injective h
  · rw [hZd, image_pair, union_comm, insert_union, singleton_union]

end LocalTheory

end ComparisonTheorems.WehrliEmbedded
