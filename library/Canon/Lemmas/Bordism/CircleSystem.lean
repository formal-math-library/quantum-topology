/-
Finite families of round circles of the plane with real centres, as parametrisations of closed
oriented 1-manifolds.
-/
import Canon.Bordism.TwoSum
import Canon.Lemmas.Bordism.PlanarModel
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.SumCollar
import Canon.Lemmas.PlanarDomain.PolarDiffeo

/-!
# Circle systems

A circle system of radius `r` on a closed oriented 1-manifold `M` reads `M` as a family of round
circles of radius `r` of the plane with real centres: the point `y` is the point `cen y + r dir y`.
The centres are at distance at least `3 r` from each other, so that the polar collars of the
circles are disjoint.  Such a system gives planar models of the cylinder over `M`, one annulus
inside each circle.

## Main definitions and results

* `BordismB.IsCircleSystem M cen dir r`: the circle systems.
* `BordismB.annuliMap`: the planar model of the cylinder over `M` for a radial profile.
* `BordismB.IsCircleSystem.empty`, `BordismB.IsCircleSystem.circle`, `BordismB.IsCircleSystem.sum`,
  `BordismB.IsCircleSystem.scale`: the constructions.
* `BordismB.IsCircleSystem.range_annuliMap`: the image of the model of the cylinder.
-/

open Set Filter Function
open scoped ContDiff Topology Manifold ComplexConjugate

noncomputable section

namespace BordismB

open PlanarDomain

/-- The model of the cylinder over `M` by annuli inside the circles of a circle system: the point
`(u, y)` goes to `cen y + r ρ(u) dir y`. -/
def annuliMap (M : ClosedOrientedManifold 1) (cen : M.carrier → ℂ) (dir : M.carrier → Circle)
    (r : ℝ) (ρ : ℝ → ℝ) (p : (cylinder M).carrier) : ℂ :=
  cen (cylinderDiffeomorph M p).2 +
    r • annulusMap ρ ((cylinderDiffeomorph M p).1, dir (cylinderDiffeomorph M p).2)

/-- The closed oriented 1-manifold `M` is read as a family of round circles of radius `r` with
real centres, at distance at least `3 r` from each other. -/
structure IsCircleSystem (M : ClosedOrientedManifold 1) (cen : M.carrier → ℂ)
    (dir : M.carrier → Circle) (r : ℝ) : Prop where
  /-- The radius is positive. -/
  pos : 0 < r
  /-- The centres are real. -/
  conj_cen : ∀ y, conj (cen y) = cen y
  /-- Every direction occurs on every circle. -/
  exists_point : ∀ y (w : Circle), ∃ y', cen y' = cen y ∧ dir y' = w
  /-- A point is determined by its circle and its direction. -/
  ext : ∀ y y', cen y = cen y' → dir y = dir y' → y = y'
  /-- Different centres are far apart. -/
  separated : ∀ y y', cen y ≠ cen y' → 3 * r ≤ ‖cen y - cen y'‖
  /-- The polar collars of the circles are a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
    (fun q : ℝ × M.carrier => polar (cen q.2) r (q.1, dir q.2)) (0, y)
  /-- The annuli inside the circles are a planar model of the cylinder. -/
  isPlanarEmbedding : ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → (∀ u, 0 < deriv ρ u) → 0 < ρ 0 → ρ 1 = 1 →
    (cylinder M).IsPlanarEmbedding (annuliMap M cen dir r ρ)

/-- The distance of a point of the annuli to the centre of its circle. -/
theorem norm_annuliMap_sub {M : ClosedOrientedManifold 1} (cen : M.carrier → ℂ)
    (dir : M.carrier → Circle) {r : ℝ} (hr : 0 < r) {ρ : ℝ → ℝ} (hd : ∀ u, 0 < deriv ρ u)
    (h0 : 0 < ρ 0) (p : (cylinder M).carrier) :
    ‖annuliMap M cen dir r ρ p - cen (cylinderDiffeomorph M p).2‖ =
      r * ρ (cylinderDiffeomorph M p).1 := by
  rw [annuliMap, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
    norm_annulusMap hd h0]

/-- A point of the annuli is within `r` of the centre of its circle. -/
theorem norm_annuliMap_sub_le {M : ClosedOrientedManifold 1} (cen : M.carrier → ℂ)
    (dir : M.carrier → Circle) {r : ℝ} (hr : 0 < r) {ρ : ℝ → ℝ} (hd : ∀ u, 0 < deriv ρ u)
    (h0 : 0 < ρ 0) (h1 : ρ 1 = 1) (p : (cylinder M).carrier) :
    ‖annuliMap M cen dir r ρ p - cen (cylinderDiffeomorph M p).2‖ ≤ r := by
  rw [norm_annuliMap_sub cen dir hr hd h0]
  have := (strictMono_of_deriv_pos hd).monotone (cylinderDiffeomorph M p).1.2.2
  rw [h1] at this
  nlinarith

/-- The map of cylinders `(u, x) ↦ (u, f x)` given by a smooth orientation-preserving map `f` of
closed oriented 1-manifolds is smooth and preserves orientation. -/
theorem contMDiff_cylinderMap_preserves {S T : ClosedOrientedManifold 1}
    {f : S.carrier → T.carrier} (hf : ContMDiff (𝓡 1) (𝓡 1) ∞ f)
    (ho : S.orientation.Preserves T.orientation f) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞
        (fun q => (cylinderDiffeomorph T).symm (Prod.map id f (cylinderDiffeomorph S q))) ∧
      (cylinder S).orientation.Preserves (cylinder T).orientation
        (fun q => (cylinderDiffeomorph T).symm (Prod.map id f (cylinderDiffeomorph S q))) := by
  have hs : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (Prod.map (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) f) := contMDiff_id.prodMap hf
  refine ⟨(cylinderDiffeomorph T).symm.contMDiff.comp
    (hs.comp (cylinderDiffeomorph S).contMDiff), fun q => ?_⟩
  have h2 : ((Manifold.Orientation.icc 0 1).prod S.orientation).Preserves
      ((Manifold.Orientation.icc 0 1).prod T.orientation)
      (Prod.map (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) f) :=
    Manifold.Orientation.Preserves.prodMap
      (fun x => Manifold.Orientation.preservesAt_id _ x) ho mdifferentiable_id
      (hf.mdifferentiable (by simp))
  exact Manifold.Orientation.PreservesAt.comp (preserves_cylinderDiffeomorph_symm T _)
    (Manifold.Orientation.PreservesAt.comp (h2 _) (preserves_cylinderDiffeomorph S q)
      (hs.mdifferentiable (by simp) _) ((cylinderDiffeomorph S).mdifferentiable (by simp) _))
    ((cylinderDiffeomorph T).symm.mdifferentiable (by simp) _)
    ((hs.comp (cylinderDiffeomorph S).contMDiff).mdifferentiable (by simp) _)

namespace IsCircleSystem

variable {M M' : ClosedOrientedManifold 1} {cen : M.carrier → ℂ} {dir : M.carrier → Circle}
  {cen' : M'.carrier → ℂ} {dir' : M'.carrier → Circle} {r : ℝ}

/-- A map of `M` which reflects every circle of a circle system in the real axis. -/
theorem exists_reflection (h : IsCircleSystem M cen dir r) :
    ∃ ρ : M.carrier → M.carrier, ∀ y, cen (ρ y) = cen y ∧ dir (ρ y) = (dir y)⁻¹ :=
  ⟨fun y => Classical.choose (h.exists_point y (dir y)⁻¹),
    fun y => Classical.choose_spec (h.exists_point y (dir y)⁻¹)⟩

/-- A map which reflects every circle of a circle system in the real axis is a continuous
involution: the circles, drawn in the plane, are a closed embedding which carries it to complex
conjugation. -/
theorem continuous_involutive_reflection (h : IsCircleSystem M cen dir r)
    {ρ : M.carrier → M.carrier} (hρ : ∀ y, cen (ρ y) = cen y ∧ dir (ρ y) = (dir y)⁻¹) :
    Continuous ρ ∧ Function.Involutive ρ := by
  refine ⟨?_, fun y => h.ext _ _ ((hρ _).1.trans (hρ y).1)
    (by rw [(hρ _).2, (hρ y).2, inv_inv])⟩
  let P : M.carrier → ℂ := fun y => cen y + (r : ℂ) * (dir y : ℂ)
  have hP : Continuous P := continuous_iff_continuousAt.2 fun y => by
    have := (h.isLocalDiffeomorphAt y).contMDiffAt.continuousAt.comp
      (f := fun y : M.carrier => ((0 : ℝ), y)) (x := y) (by fun_prop)
    simpa [P, polar, kappa_zero, Function.comp_def] using this
  have hi : Function.Injective P := fun y y' e => by
    rcases eq_or_ne (cen y) (cen y') with hc | hc
    · refine h.ext _ _ hc (Circle.ext ?_)
      have e' : (r : ℂ) * (dir y : ℂ) = (r : ℂ) * (dir y' : ℂ) := by
        simpa [P, hc] using e
      exact mul_left_cancel₀ (by exact_mod_cast h.pos.ne') e'
    · exfalso
      have h3 := h.separated y y' hc
      have e' : cen y - cen y' = (r : ℂ) * (dir y' : ℂ) - (r : ℂ) * (dir y : ℂ) := by
        simp only [P] at e
        linear_combination e
      have hle : ‖cen y - cen y'‖ ≤ 2 * r := by
        rw [e']
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, Complex.norm_real,
          Real.norm_of_nonneg h.pos.le]
        linarith
      linarith [h.pos]
  have e : P ∘ ρ = conj ∘ P := funext fun y => by
    simp only [P, comp_apply, (hρ y).1, (hρ y).2, Circle.coe_inv_eq_conj, map_add, map_mul,
      h.conj_cen, Complex.conj_ofReal]
  exact (hP.isClosedEmbedding hi).isInducing.continuous_iff.2 (e ▸ Complex.continuous_conj.comp hP)

/-- The reflection of a circle system fixes no nonempty open set pointwise: a fixed point lies on
the real axis, and the collars of the circles map open sets onto open sets of the plane. -/
theorem dense_reflection_ne (h : IsCircleSystem M cen dir r)
    {ρ : M.carrier → M.carrier} (hρ : ∀ y, cen (ρ y) = cen y ∧ dir (ρ y) = (dir y)⁻¹) :
    Dense {y | ρ y ≠ y} := by
  refine dense_iff_inter_open.2 fun U hU ⟨y, hy⟩ => ?_
  by_contra hne
  have hfix : ∀ x ∈ U, ρ x = x := fun x hx => by_contra fun e => hne ⟨x, hx, e⟩
  have him : ∀ (t : ℝ), ∀ x ∈ U, (polar (cen x) r (t, dir x)).im = 0 := fun t x hx => by
    have hd : conj (dir x : ℂ) = dir x := by
      rw [← Circle.coe_inv_eq_conj, ← (hρ x).2, hfix x hx]
    rw [← Complex.conj_eq_iff_im]
    simp [polar, h.conj_cen, hd]
  have hloc := h.isLocalDiffeomorphAt y
  have hnhds : (fun q : ℝ × M.carrier => polar (cen q.2) r (q.1, dir q.2)) '' (univ ×ˢ U) ∈
      𝓝 (polar (cen y) r (0, dir y)) := by
    obtain ⟨Φ, hyΦ, heq⟩ := hloc
    refine Filter.mem_of_superset
      ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        ((isOpen_univ.prod hU).inter Φ.open_source) inter_subset_right).mem_nhds
        ⟨(0, y), ⟨⟨mem_univ _, hy⟩, hyΦ⟩, (heq hyΦ).symm⟩) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, hq.1, heq hq.2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  obtain ⟨q, hq, e⟩ := hball (show polar (cen y) r (0, dir y) + (ε / 2 : ℝ) * Complex.I ∈
      Metric.ball _ ε by simp [abs_of_pos hε]; linarith)
  have h0 := him 0 y hy
  have h1 := him q.1 q.2 hq.2
  simp only at e
  rw [e] at h1
  simp [h0, hε.ne'] at h1

/-- The empty manifold is a circle system of every positive radius. -/
theorem empty (hr : 0 < r) (cen : (ClosedOrientedManifold.empty 1).carrier → ℂ)
    (dir : (ClosedOrientedManifold.empty 1).carrier → Circle) :
    IsCircleSystem (ClosedOrientedManifold.empty 1) cen dir r where
  pos := hr
  conj_cen y := isEmptyElim y
  exists_point y := isEmptyElim y
  ext y := isEmptyElim y
  separated y := isEmptyElim y
  isLocalDiffeomorphAt y := isEmptyElim y
  isPlanarEmbedding ρ _ _ _ _ := by
    have : IsEmpty (cylinder (ClosedOrientedManifold.empty 1)).carrier :=
      ⟨fun p => isEmptyElim (cylinderDiffeomorph (ClosedOrientedManifold.empty 1) p).2⟩
    exact ⟨fun x => isEmptyElim x, fun x => isEmptyElim x,
      fun {E} _ _ {H} _ _ {X} _ _ f x _ => isEmptyElim (f x), fun x => isEmptyElim x⟩

/-- The circle is a circle system of one circle, with a real centre and any positive radius. -/
theorem circle {a : ℂ} (ha : conj a = a) (hr : 0 < r) :
    IsCircleSystem BordismB.circle (fun _ => a) (fun w : Circle => w) r where
  pos := hr
  conj_cen _ := ha
  exists_point _ w := ⟨w, rfl, rfl⟩
  ext _ _ _ h := h
  separated _ _ h := absurd rfl h
  isLocalDiffeomorphAt y := isLocalDiffeomorph_polar a hr (0, y)
  isPlanarEmbedding ρ hρ hd h0 _ := by
    have hbase : (cylinder BordismB.circle).IsPlanarEmbedding
        fun x => annulusMap ρ (cylinderDiffeomorph BordismB.circle x) := by
      refine isPlanarEmbedding_iff.2 ⟨?_, fun x => ?_⟩
      · exact (isSmoothDomain_annulusMap hρ hd h0).comp_diffeomorph
          (cylinderDiffeomorph BordismB.circle)
      · exact Manifold.Orientation.PreservesAt.comp (preserves_annulusMap hρ hd h0 _)
          (preserves_cylinderDiffeomorph BordismB.circle x)
          ((contMDiff_annulusMap hρ).mdifferentiable (by simp) _)
          ((cylinderDiffeomorph BordismB.circle).mdifferentiable (by simp) _)
    have h := hbase.comp_isOrientedDiffeo
      (PlaneDiffeo.isOrientedDiffeo_affineHomeomorph (0 : ℂ) a hr)
    convert h using 1
    funext p
    rw [Function.comp_apply, PlaneDiffeo.affineHomeomorph_apply, sub_zero]
    rfl

/-- Two circle systems whose centres are far apart make up a circle system of the disjoint
union. -/
theorem sum (h : IsCircleSystem M cen dir r) (h' : IsCircleSystem M' cen' dir' r)
    (hsep : ∀ y y', 3 * r ≤ ‖cen y - cen' y'‖) :
    IsCircleSystem (M.sum M') (Sum.elim cen cen') (Sum.elim dir dir') r where
  pos := h.pos
  conj_cen
    | .inl y => h.conj_cen y
    | .inr y => h'.conj_cen y
  exists_point
    | .inl y, w => let ⟨y', e, e'⟩ := h.exists_point y w; ⟨.inl y', e, e'⟩
    | .inr y, w => let ⟨y', e, e'⟩ := h'.exists_point y w; ⟨.inr y', e, e'⟩
  ext := by
    rintro (y | y) (y' | y') e e'
    · exact congrArg Sum.inl (h.ext y y' e e')
    · have h1 := hsep y y'
      rw [show cen y = cen' y' from e, sub_self, norm_zero] at h1
      linarith [h.pos]
    · have h1 := hsep y' y
      rw [show cen' y = cen y' from e, sub_self, norm_zero] at h1
      linarith [h.pos]
    · exact congrArg Sum.inr (h'.ext y y' e e')
  separated := by
    rintro (y | y) (y' | y') hne
    · exact h.separated y y' hne
    · exact hsep y y'
    · rw [norm_sub_rev]
      exact hsep y' y
    · exact h'.separated y y' hne
  isLocalDiffeomorphAt
    | .inl y => Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inl (h.isLocalDiffeomorphAt y)
    | .inr y => Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inr (h'.isLocalDiffeomorphAt y)
  isPlanarEmbedding ρ hρ hd h0 h1 := by
    have e₁ := h.isPlanarEmbedding ρ hρ hd h0 h1
    have e₂ := h'.isPlanarEmbedding ρ hρ hd h0 h1
    have hdisj : Disjoint (range (annuliMap M cen dir r ρ))
        (range (annuliMap M' cen' dir' r ρ)) := by
      rw [Set.disjoint_left]
      rintro z ⟨p, rfl⟩ ⟨q, hq⟩
      have hp' := norm_annuliMap_sub_le cen dir h.pos hd h0 h1 p
      have hq' := norm_annuliMap_sub_le cen' dir' h.pos hd h0 h1 q
      rw [hq] at hq'
      have := norm_sub_le (annuliMap M cen dir r ρ p - cen' (cylinderDiffeomorph M' q).2)
        (annuliMap M cen dir r ρ p - cen (cylinderDiffeomorph M p).2)
      rw [sub_sub_sub_cancel_left] at this
      linarith [hsep (cylinderDiffeomorph M p).2 (cylinderDiffeomorph M' q).2, h.pos]
    have hs := e₁.sum e₂ hdisj
    have hf : annuliMap (M.sum M') (Sum.elim cen cen') (Sum.elim dir dir') r ρ =
        Sum.elim (annuliMap M cen dir r ρ) (annuliMap M' cen' dir' r ρ) ∘
          cylinderSumDiffeomorph M M' := by
      funext p
      obtain ⟨⟨u, x⟩, rfl⟩ := (cylinderDiffeomorph (M.sum M')).symm.surjective p
      rcases x with x | x <;> rfl
    have hdom : Manifold.IsSmoothDomain (𝓡∂ 2)
        (annuliMap (M.sum M') (Sum.elim cen cen') (Sum.elim dir dir') r ρ) := by
      rw [hf]
      exact hs.isSmoothDomain.comp_diffeomorph (cylinderSumDiffeomorph M M')
    refine isPlanarEmbedding_iff.2 ⟨hdom, fun p => ?_⟩
    obtain ⟨⟨u, x⟩, rfl⟩ := (cylinderDiffeomorph (M.sum M')).symm.surjective p
    rcases x with x | x
    · have hj := contMDiff_cylinderMap_preserves (S := M) (T := M.sum M') (f := Sum.inl)
        ContMDiff.inl (Manifold.Orientation.preserves_inl M.orientation M'.orientation)
      have key := Manifold.Orientation.PreservesAt.of_comp_right
        (ψ := annuliMap (M.sum M') (Sum.elim cen cen') (Sum.elim dir dir') r ρ)
        (hj.2 ((cylinderDiffeomorph M).symm (u, x))) (e₁.preserves _)
        (hdom.contMDiff.mdifferentiable (by simp) _) (hj.1.mdifferentiable (by simp) _)
      simp only [Diffeomorph.apply_symm_apply] at key
      exact key
    · have hj := contMDiff_cylinderMap_preserves (S := M') (T := M.sum M') (f := Sum.inr)
        ContMDiff.inr (Manifold.Orientation.preserves_inr M.orientation M'.orientation)
      have key := Manifold.Orientation.PreservesAt.of_comp_right
        (ψ := annuliMap (M.sum M') (Sum.elim cen cen') (Sum.elim dir dir') r ρ)
        (hj.2 ((cylinderDiffeomorph M').symm (u, x))) (e₂.preserves _)
        (hdom.contMDiff.mdifferentiable (by simp) _) (hj.1.mdifferentiable (by simp) _)
      simp only [Diffeomorph.apply_symm_apply] at key
      exact key

/-- The placement `z ↦ b + z / 12`, for a real `b`, carries a circle system to a circle system
of a twelfth of the radius. -/
theorem scale (h : IsCircleSystem M cen dir r) {b : ℂ} (hb : conj b = b) :
    IsCircleSystem M (fun y => b + cen y / 12) dir (r / 12) where
  pos := by linarith [h.pos]
  conj_cen y := by rw [map_add, map_div₀, hb, h.conj_cen, Complex.conj_ofNat]
  exists_point y w := by
    obtain ⟨y', e, e'⟩ := h.exists_point y w
    exact ⟨y', by rw [e], e'⟩
  ext y y' e e' := h.ext y y' (by linear_combination 12 * e) e'
  separated y y' hne := by
    have h1 := h.separated y y' fun e => hne (by rw [e])
    rw [show b + cen y / 12 - (b + cen y' / 12) = (cen y - cen y') / 12 by ring, norm_div,
      Complex.norm_ofNat]
    linarith
  isLocalDiffeomorphAt y := by
    have hA := PlaneDiffeo.isOrientedDiffeo_affineHomeomorph (0 : ℂ) b
      (c := 1 / 12) (by norm_num)
    have h1 := (h.isLocalDiffeomorphAt y).comp 𝓘(ℝ, ℂ) ℂ (hA.isLocalDiffeomorph _)
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h1
      (Eventually.of_forall fun q => ?_)
    simp only [comp_apply, PlaneDiffeo.affineHomeomorph_apply, sub_zero, polar,
      Complex.real_smul]
    push_cast
    ring
  isPlanarEmbedding ρ hρ hd h0 h1 := by
    have hA := PlaneDiffeo.isOrientedDiffeo_affineHomeomorph (0 : ℂ) b
      (c := 1 / 12) (by norm_num)
    have h2 := (h.isPlanarEmbedding ρ hρ hd h0 h1).comp_isOrientedDiffeo hA
    convert h2 using 1
    funext p
    simp only [comp_apply, PlaneDiffeo.affineHomeomorph_apply, sub_zero, annuliMap,
      Complex.real_smul]
    push_cast
    ring

/-- The annuli inside the circles of a circle system fill the rings between the radii `r ρ(0)`
and `r`. -/
theorem range_annuliMap (h : IsCircleSystem M cen dir r) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hd : ∀ u, 0 < deriv ρ u) (h0 : 0 < ρ 0) (h1 : ρ 1 = 1) :
    range (annuliMap M cen dir r ρ) =
      {z | ∃ y, r * ρ 0 ≤ ‖z - cen y‖ ∧ ‖z - cen y‖ ≤ r} := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨(cylinderDiffeomorph M p).2, ?_, norm_annuliMap_sub_le cen dir h.pos hd h0 h1 p⟩
    rw [norm_annuliMap_sub cen dir h.pos hd h0]
    exact mul_le_mul_of_nonneg_left
      ((strictMono_of_deriv_pos hd).monotone (cylinderDiffeomorph M p).1.2.1) h.pos.le
  · rintro ⟨y, hy0, hy1⟩
    have hne : z - cen y ≠ 0 := fun e => by
      rw [e, norm_zero] at hy0
      nlinarith [h.pos]
    have hmem : (1 / r : ℝ) • (z - cen y) ∈ range (annulusMap ρ) := by
      rw [range_annulusMap hρ hd h0, h1]
      change ρ 0 ≤ ‖(1 / r : ℝ) • (z - cen y)‖ ∧ ‖(1 / r : ℝ) • (z - cen y)‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 h.pos.le), one_div_mul_eq_div,
        le_div_iff₀ h.pos, div_le_one h.pos]
      exact ⟨by linarith [mul_comm r (ρ 0)], hy1⟩
    obtain ⟨⟨u, w⟩, huw⟩ := hmem
    obtain ⟨y', ey, ey'⟩ := h.exists_point y w
    refine ⟨(cylinderDiffeomorph M).symm (u, y'), ?_⟩
    simp only [annuliMap, Diffeomorph.apply_symm_apply, ey, ey', huw]
    rw [smul_smul, mul_one_div_cancel h.pos.ne', one_smul, add_sub_cancel]

end IsCircleSystem

end BordismB
