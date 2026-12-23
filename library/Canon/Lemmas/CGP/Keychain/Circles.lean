/-
The figure of the three circles of the keychain in `S² × S¹`.
-/
import Canon.CGP.CobordismGluing
import Canon.Lemmas.CGP.CylinderPoint
import Canon.Lemmas.CGP.Keychain.Halves

/-!
# The three circles in `S² × S¹`

Over every marked point of `Ŝ_k` the circle of `S² × S¹` is a ribbon, directed along increasing
angle exactly when the point is positive and framed by minus the tangent vector of the point.
A half `CGP.Keychain.halfMap β c` carries the vertical ribbons of the cylinder to the arcs of
these circles over the slices strictly between `c` and `c + 1`.

## Main definitions and results

* `CGP.Keychain.circlePoint`: a decorated point of a circle.
* `CGP.Keychain.circlesFigure`: the figure of the circles over the slices of a set of parameters.
* `CGP.Keychain.image_halfMap_verticalFigure`: the image of the vertical ribbons of a half.
* `CGP.Keychain.slice_mem_seam_iff`: the seam is the slices of integer parameters.
* `CGP.Keychain.setOf_angleCircle_eq`: a circle in the parameter of the angle.
* `CGP.Keychain.circlesFigure_off_seam`: off the seam the circles are the arcs of the halves.
-/

open scoped Manifold ContDiff Topology
open BordismB Manifold QuantumGroup.UnrolledSl2 Set Filter

noncomputable section

namespace CGP

namespace Keychain

variable {r : ℕ} [NeZero r]

/-- The decorated point at the parameter `s` of the circle over the marked point `p`, with the
positive factors `a`, `b` and the shear `c`. -/
def circlePoint (p : MarkedPoint r ((ClosedOrientedManifold.sphere 2))) (s a b c : ℝ) :
    Σ y : Space, TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × WeightModuleB r :=
  ⟨slice (s, p.pt),
    (a * if p.positive then 1 else -1) •
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u : ℝ => slice (u, p.pt)) s 1,
    b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x : ((ClosedOrientedManifold.sphere 2)).carrier => slice (s,
        x)) p.pt (-p.vec) +
      c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u : ℝ => slice (u, p.pt)) s 1,
    p.colour⟩

variable (r) in
/-- The decorated points of the circles over the marked points of `Ŝ_k` whose parameters are in
`I`. -/
def circlesFigure (k : ℤ) (I : Set ℝ) :
    Set (Σ y : Space, TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y ×
      WeightModuleB r) :=
  {z | ∃ p ∈ (sphere r k).marks, ∃ s ∈ I, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = circlePoint p s a b c}

variable (r) in
/-- The points of the circles over the marked points of `Ŝ_k`. -/
def circlesSupport (k : ℤ) : Set Space :=
  {y | (ofProd.symm y).1 ∈ MarkedPoint.pt '' (sphere r k).marks}

omit [NeZero r] in
/-- The point of a slice over `x` lies over `x`. -/
theorem fst_ofProd_symm_slice (s : ℝ) (x : ((ClosedOrientedManifold.sphere 2)).carrier) :
    (ofProd.symm (slice (s, x))).1 = x :=
  congrArg Prod.fst (ofProd.symm_apply_apply (x, Circle.exp (Real.pi * s)))

/-- The winding of a slice is its angle. -/
theorem winding_slice (s : ℝ) (x : ((ClosedOrientedManifold.sphere 2)).carrier) :
    winding (slice (s, x)) = Circle.exp (Real.pi * s) :=
  congrArg Prod.snd (ofProd.symm_apply_apply (x, Circle.exp (Real.pi * s)))

/-- The slices of parameters which differ by an even integer are the same. -/
theorem slice_add_two_mul (k : ℤ) (s : ℝ) (x : ((ClosedOrientedManifold.sphere 2)).carrier) :
    slice (s + 2 * k, x) = slice (s, x) :=
  (slice_eq_slice_iff _ _ _ _).2 ⟨rfl, k, by ring⟩

omit [NeZero r] in
/-- The decorated points of a circle at parameters which differ by an even integer are the same. -/
theorem circlePoint_add_two_mul (p : MarkedPoint r ((ClosedOrientedManifold.sphere 2))) (k : ℤ) (s a
    b c : ℝ) :
    circlePoint p (s + 2 * k) a b c = circlePoint p s a b c := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u : ℝ => slice (u, p.pt))
      (s + 2 * (k : ℝ)) :=
    (isLocalDiffeomorph_slice _).mdifferentiableAt (by simp) |>.comp _
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hv : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u : ℝ => slice (u, p.pt)) (s + 2 * k) 1 =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u : ℝ => slice (u, p.pt)) s 1 :
        EuclideanSpace ℝ (Fin (2 + 1))) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => u + 2 * (k : ℝ)) s
        (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id s).add_const (2 * (k : ℝ))).hasMFDerivAt
    have h2 := (hd.hasMFDerivAt.comp s h1).mfderiv
    rw [show (fun u : ℝ => slice (u, p.pt)) ∘ (fun u : ℝ => u + 2 * (k : ℝ)) =
      fun u : ℝ => slice (u, p.pt) from funext fun u => slice_add_two_mul k u p.pt] at h2
    rw [h2]
    rfl
  have hh : (fun x : ((ClosedOrientedManifold.sphere 2)).carrier => slice (s + 2 * k, x)) = fun x =>
      slice (s, x) :=
    funext fun x => slice_add_two_mul k s x
  simp only [circlePoint]
  rw [hh, Sigma.mk.injEq]
  refine ⟨slice_add_two_mul k s p.pt, heq_of_eq ?_⟩
  rw [hv]
  rfl

/-- The circles over a set of parameters and over the set shifted by an even integer agree. -/
theorem circlesFigure_eq_of_shift (k : ℤ) {I J : Set ℝ}
    (h : ∀ s ∈ I, ∃ j : ℤ, s + 2 * j ∈ J) : circlesFigure r k I ⊆ circlesFigure r k J := by
  rintro _ ⟨p, hp, s, hs, a, ha, b, hb, c, rfl⟩
  obtain ⟨j, hj⟩ := h s hs
  exact ⟨p, hp, _, hj, a, ha, b, hb, c, (circlePoint_add_two_mul p j s a b c).symm⟩

omit [NeZero r] in
/-- The image of a decorated point of a vertical ribbon under a half. -/
theorem image_verticalPoint {β : ℝ → ℝ} (hβ : IsCylinderReparam β) (e : ℝ)
    (p : MarkedPoint r ((ClosedOrientedManifold.sphere 2))) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (a b c
        : ℝ) :
    (⟨halfMap β e (cylinderPoint (ClosedOrientedManifold.sphere 2) t p.pt),
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (halfMap β e) (cylinderPoint (ClosedOrientedManifold.sphere
          2) t p.pt)
        ((a * if p.positive then 1 else -1) •
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => cylinderPoint (ClosedOrientedManifold.sphere 2) u
              p.pt) t 1),
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (halfMap β e) (cylinderPoint (ClosedOrientedManifold.sphere
          2) t p.pt)
        (b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint (ClosedOrientedManifold.sphere 2) t) p.pt
            (-p.vec) +
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => cylinderPoint (ClosedOrientedManifold.sphere 2)
              u p.pt) t 1),
      p.colour⟩ : Σ y : Space, TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y ×
        WeightModuleB r) =
      circlePoint p (e + β t) (a * deriv β t) b (c * deriv β t) := by
  have hy : ∀ x : ((ClosedOrientedManifold.sphere 2)).carrier, ∀ u ∈ Icc (0 : ℝ) 1,
      halfMap β e (cylinderPoint (ClosedOrientedManifold.sphere 2) u x) = slice (e + β u, x) := fun
          x u hu => by
    rw [halfMap, cylinderDiffeomorph_cylinderPoint, projIcc_of_mem _ hu]
  have hJ : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (halfMap β e)
      (cylinderPoint (ClosedOrientedManifold.sphere 2) t p.pt) := by
    have hq : (((cylinderDiffeomorph (ClosedOrientedManifold.sphere 2)) (cylinderPoint
        (ClosedOrientedManifold.sphere 2) t p.pt)).1 : ℝ) = t := by
      rw [cylinderDiffeomorph_cylinderPoint, projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
    exact (IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
      ((cylinderDiffeomorph (ClosedOrientedManifold.sphere 2)).isLocalDiffeomorph _)
      (isLocalDiffeomorphAt_heightMap (M := (ClosedOrientedManifold.sphere 2)) (contDiff_const.add
          hβ.contDiff)
        (φ := fun u => e + β u) (fun u => by rw [deriv_const_add]; exact hβ.deriv_pos u)
        (by rw [hq]; exact ht.1) (by rw [hq]; exact ht.2)))
      (isLocalDiffeomorph_slice _)).mdifferentiableAt (by simp)
  have hcu : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => cylinderPoint
      (ClosedOrientedManifold.sphere 2) u p.pt) t := by
    have h2 := (contMDiffOn_cylinderPoint (ClosedOrientedManifold.sphere 2)).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show (t, p.pt) ∈ Ioo (0 : ℝ) 1 ×ˢ univ from ⟨ht, mem_univ _⟩))
    exact (h2.comp t (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  have hcx : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint (ClosedOrientedManifold.sphere 2)
      t) p.pt :=
    (contMDiff_cylinderPoint_right (ClosedOrientedManifold.sphere 2) ht).mdifferentiableAt (by simp)
  have hsl : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u : ℝ => slice (u, p.pt)) (e + β t) :=
    (isLocalDiffeomorph_slice _).mdifferentiableAt (by simp) |>.comp _
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have e1 : mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (halfMap β e) (cylinderPoint
      (ClosedOrientedManifold.sphere 2) t p.pt)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => cylinderPoint (ClosedOrientedManifold.sphere 2) u
          p.pt) t 1) =
      (deriv β t • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u : ℝ => slice (u, p.pt)) (e + β t) 1 :
        EuclideanSpace ℝ (Fin (2 + 1))) := by
    have h1 := mfderiv_comp t (g := halfMap β e) (f := fun u => cylinderPoint
        (ClosedOrientedManifold.sphere 2) u p.pt) hJ hcu
    have hev : (halfMap β e ∘ fun u => cylinderPoint (ClosedOrientedManifold.sphere 2) u p.pt) =ᶠ[𝓝
        t]
        ((fun u : ℝ => slice (u, p.pt)) ∘ fun u => e + β u) := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
      exact hy _ u hu
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u => e + β u) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv β t)) :=
      (((hβ.contDiff.differentiable (by simp) t).hasDerivAt.const_add e).hasFDerivAt).hasMFDerivAt
    rw [hev.mfderiv_eq, (hsl.hasMFDerivAt.comp t h2).mfderiv] at h1
    have h3 := DFunLike.congr_fun h1.symm (1 : ℝ)
    refine Eq.trans h3 ?_
    show mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u : ℝ => slice (u, p.pt)) (e + β t)
      ((1 : ℝ) • deriv β t) = _
    rw [show (1 : ℝ) • deriv β t = deriv β t • (1 : ℝ) by simp]
    exact map_smul _ _ _
  have e2 : ∀ v, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (halfMap β e) (cylinderPoint
      (ClosedOrientedManifold.sphere 2) t p.pt)
      (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint (ClosedOrientedManifold.sphere 2) t) p.pt v) =
      (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x : ((ClosedOrientedManifold.sphere 2)).carrier => slice (e +
          β t, x)) p.pt v :
        EuclideanSpace ℝ (Fin (2 + 1))) := fun v => by
    have h1 := mfderiv_comp p.pt (g := halfMap β e) (f := cylinderPoint
        (ClosedOrientedManifold.sphere 2) t) hJ hcx
    rw [show halfMap β e ∘ cylinderPoint (ClosedOrientedManifold.sphere 2) t = fun x => slice (e + β
        t, x) from
      funext fun x => hy x t (Ioo_subset_Icc_self ht)] at h1
    exact (DFunLike.congr_fun h1 v).symm
  rw [circlePoint, Sigma.mk.injEq]
  refine ⟨hy _ t (Ioo_subset_Icc_self ht), heq_of_eq ?_⟩
  rw [map_smul, map_add, map_smul, map_smul]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · exact (congrArg (fun v : EuclideanSpace ℝ (Fin (2 + 1)) =>
      (a * if p.positive then (1 : ℝ) else -1) • v) e1).trans
        ((smul_smul _ _ _).trans (congrArg (· • _) (by ring)))
  · exact congrArg₂ (fun u v : EuclideanSpace ℝ (Fin (2 + 1)) => u + v)
      (congrArg (fun v : EuclideanSpace ℝ (Fin (2 + 1)) => b • v) (e2 (-p.vec)))
      ((congrArg (fun v : EuclideanSpace ℝ (Fin (2 + 1)) => c • v) e1).trans (smul_smul _ _ _))

/-- **The arcs of a half.**  A half carries the vertical ribbons over the marked points of `Ŝ_k`
to the arcs of the circles strictly between its two slices. -/
theorem image_halfMap_verticalFigure {β : ℝ → ℝ} (hβ : IsCylinderReparam β) (e : ℝ) (k : ℤ)
    {F : ManifoldFigure r (cylinder (ClosedOrientedManifold.sphere 2)).carrier}
    (hF : F.1 = {z | ∃ p ∈ (sphere r k).marks, ∃ t ∈ Ioo (0 : ℝ) 1,
      ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = ⟨cylinderPoint (ClosedOrientedManifold.sphere 2) t p.pt,
          (a * if p.positive then 1 else -1) •
            mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => cylinderPoint (ClosedOrientedManifold.sphere 2) u
                p.pt) t 1,
          b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint (ClosedOrientedManifold.sphere 2) t) p.pt
              (-p.vec) +
            c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => cylinderPoint (ClosedOrientedManifold.sphere
                2) u p.pt) t 1,
          p.colour⟩}) :
    (F.map (halfMap β e)).1 = circlesFigure r k (Ioo e (e + 1)) := by
  unfold ManifoldFigure.map
  rw [hF]
  ext z
  constructor
  · rintro ⟨_, ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩, rfl⟩
    refine ⟨p, hp, e + β t, ⟨by linarith [hβ.pos ht.1], by linarith [hβ.lt_one ht.2]⟩,
      a * deriv β t, mul_pos ha (hβ.deriv_pos t), b, hb, c * deriv β t,
      image_verticalPoint hβ e p ht a b c⟩
  · rintro ⟨p, hp, s, hs, a, ha, b, hb, c, rfl⟩
    obtain ⟨t, ht, hβt⟩ := hβ.exists_eq (s := s - e) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne ht.1 fun h => ?_, lt_of_le_of_ne ht.2 fun h => ?_⟩
      · rw [← h, hβ.apply_zero] at hβt
        linarith [hs.1]
      · rw [h, hβ.apply_one] at hβt
        linarith [hs.2]
    have hd := hβ.deriv_pos t
    refine ⟨_, ⟨p, hp, t, ht', a / deriv β t, div_pos ha hd, b, hb, c / deriv β t, rfl⟩, ?_⟩
    refine (image_verticalPoint hβ e p ht' _ b _).trans ?_
    rw [div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne', hβt, add_sub_cancel]

/-- A half carries the lower end of the cylinder to the slice of its lower parameter. -/
theorem halfMap_inEnd {β : ℝ → ℝ} (hβ : IsCylinderReparam β) (e : ℝ) (x :
    ((ClosedOrientedManifold.sphere 2)).carrier) :
    halfMap β e ((cylinder (ClosedOrientedManifold.sphere 2)).inEnd x) = slice (e, x) := by
  rw [halfMap, cylinder_inEnd_eq, cylinderDiffeomorph_cylinderPoint,
    projIcc_of_mem _ ⟨le_rfl, zero_le_one⟩, hβ.apply_zero, add_zero]

/-- A half carries the upper end of the cylinder to the slice of its upper parameter. -/
theorem halfMap_outEnd {β : ℝ → ℝ} (hβ : IsCylinderReparam β) (e : ℝ) (x :
    ((ClosedOrientedManifold.sphere 2)).carrier) :
    halfMap β e ((cylinder (ClosedOrientedManifold.sphere 2)).outEnd x) = slice (e + 1, x) := by
  rw [halfMap, cylinder_outEnd_eq, cylinderDiffeomorph_cylinderPoint,
    projIcc_of_mem _ ⟨zero_le_one, le_rfl⟩, hβ.apply_one]

/-- A point of a half is over a marked point exactly when its image is on the circles. -/
theorem halfMap_mem_circlesSupport_iff (β : ℝ → ℝ) (e : ℝ) (k : ℤ)
    (w : (cylinder (ClosedOrientedManifold.sphere 2)).carrier) :
    halfMap β e w ∈ circlesSupport r k ↔
      cylinderProj (ClosedOrientedManifold.sphere 2) w ∈ MarkedPoint.pt '' (sphere r k).marks :=
  iff_of_eq (congrArg (· ∈ MarkedPoint.pt '' (sphere r k).marks)
    (fst_ofProd_symm_slice (e + β ((cylinderDiffeomorph (ClosedOrientedManifold.sphere 2) w).1 : ℝ))
      (cylinderDiffeomorph (ClosedOrientedManifold.sphere 2) w).2))

/-- A slice is on the seam of the two halves exactly when its parameter is an integer. -/
theorem slice_mem_seam_iff {β : ℝ → ℝ} (hβ : IsCylinderReparam β) (s : ℝ) (x :
    ((ClosedOrientedManifold.sphere 2)).carrier) :
    slice (s, x) ∈ range (halfMap β 0 ∘ inHalf.outEnd) ↔ ∃ k : ℤ, s = k := by
  constructor
  · rintro ⟨y, hy⟩
    have key : ∀ (u : ℝ), u = 0 ∨ u = 1 → ∀ x', slice (u, x') = slice (s, x) → ∃ k : ℤ, s = k := by
      intro u hu x' h
      obtain ⟨-, j, hj⟩ := (slice_eq_slice_iff _ _ _ _).1 h
      rcases hu with rfl | rfl
      · exact ⟨-2 * j, by push_cast; linarith⟩
      · exact ⟨1 - 2 * j, by push_cast; linarith⟩
    rcases y with y | y
    · exact key 0 (Or.inl rfl) (mirror y) ((halfMap_inEnd hβ 0 _).symm.trans hy)
    · exact key 1 (Or.inr rfl) y ((by rw [halfMap_outEnd hβ, zero_add] :
        halfMap β 0 ((cylinder (ClosedOrientedManifold.sphere 2)).outEnd y) = slice (1,
            y)).symm.trans hy)
  · rintro ⟨k, rfl⟩
    rcases k.even_or_odd with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨Sum.inl (mirror.symm x),
        (congrArg (fun u => halfMap β 0 ((cylinder (ClosedOrientedManifold.sphere 2)).inEnd u))
          (mirror.apply_symm_apply x)).trans ((halfMap_inEnd hβ 0 x).trans ?_)⟩
      exact (slice_eq_slice_iff _ _ _ _).2 ⟨rfl, -j, by push_cast; ring⟩
    · refine ⟨Sum.inr x, (halfMap_outEnd hβ 0 x).trans ?_⟩
      exact (slice_eq_slice_iff _ _ _ _).2 ⟨rfl, -j, by push_cast; ring⟩

/-- **The circles off the seam.**  Off the seam the circles are the arcs of the two halves. -/
theorem circlesFigure_off_seam {β : ℝ → ℝ} (hβ : IsCylinderReparam β) (k : ℤ) :
    {z ∈ circlesFigure r k univ | z.1 ∉ range (halfMap β 0 ∘ inHalf.outEnd)} =
      circlesFigure r k (Ioo 0 (0 + 1)) ∪ circlesFigure r k (Ioo 1 (1 + 1)) := by
  ext z
  constructor
  · rintro ⟨⟨p, hp, s, -, a, ha, b, hb, c, rfl⟩, hz⟩
    have hne : ∀ i : ℤ, s ≠ i := fun i hi => hz ((slice_mem_seam_iff hβ s p.pt).2 ⟨i, hi⟩)
    set i : ℤ := ⌊s / 2⌋ with hi
    have h1 : (i : ℝ) ≤ s / 2 := Int.floor_le _
    have h2 : s / 2 < i + 1 := Int.lt_floor_add_one _
    have h0 : s + 2 * ((-i : ℤ) : ℝ) ≠ 0 := fun h => hne (2 * i) (by push_cast at h ⊢; linarith)
    have h3 : s + 2 * ((-i : ℤ) : ℝ) ≠ 1 := fun h => hne (1 + 2 * i) (by push_cast at h ⊢; linarith)
    push_cast at h0 h3
    by_cases h : s + 2 * -(i : ℝ) < 1
    · exact Or.inl (circlesFigure_eq_of_shift k (I := {s}) (fun u hu => ⟨-i, by
        rw [mem_singleton_iff.1 hu]; push_cast
        exact ⟨lt_of_le_of_ne (by linarith) h0.symm, by linarith⟩⟩)
        ⟨p, hp, s, rfl, a, ha, b, hb, c, rfl⟩)
    · exact Or.inr (circlesFigure_eq_of_shift k (I := {s}) (fun u hu => ⟨-i, by
        rw [mem_singleton_iff.1 hu]; push_cast
        exact ⟨lt_of_le_of_ne (le_of_not_gt h) h3.symm, by linarith⟩⟩)
        ⟨p, hp, s, rfl, a, ha, b, hb, c, rfl⟩)
  · rintro (⟨p, hp, s, hs, a, ha, b, hb, c, rfl⟩ | ⟨p, hp, s, hs, a, ha, b, hb, c, rfl⟩) <;>
      refine ⟨⟨p, hp, s, mem_univ _, a, ha, b, hb, c, rfl⟩, fun hz => ?_⟩ <;>
      obtain ⟨i, hi⟩ := (slice_mem_seam_iff hβ s p.pt).1 hz <;> subst hi
    · have h1 : (0 : ℤ) < i := by exact_mod_cast hs.1
      have h2 : (i : ℝ) < 1 := by linarith [hs.2]
      have h3 : i < (1 : ℤ) := by exact_mod_cast h2
      omega
    · have h1 : (1 : ℤ) < i := by exact_mod_cast hs.1
      have h2 : (i : ℝ) < 2 := by linarith [hs.2]
      have h3 : i < (2 : ℤ) := by exact_mod_cast h2
      omega

omit [NeZero r] in
/-- The circle over a marked point, in the parameter of the angle and with any velocity of the
sign of the point, consists of its decorated points. -/
theorem setOf_angleCircle_eq (p : MarkedPoint r ((ClosedOrientedManifold.sphere 2))) {ε : ℝ}
    (hε : 0 < ε * if p.positive then 1 else -1) :
    {z : Σ y : Space, TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y ×
        WeightModuleB r | ∃ t, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
      z = ⟨ofProd (p.pt, Circle.exp t),
        (a * ε) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => ofProd (p.pt, Circle.exp u)) t 1,
        b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => ofProd (x, Circle.exp t)) p.pt (-p.vec) +
          e • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => ofProd (p.pt, Circle.exp u)) t 1,
        p.colour⟩} =
      {z | ∃ s, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = circlePoint p s a b c} := by
  set sg : ℝ := if p.positive then 1 else -1 with hsg
  have hsg2 : sg * sg = 1 := by rw [hsg]; split_ifs <;> norm_num
  have hsl : ∀ (u : ℝ) (x : ((ClosedOrientedManifold.sphere 2)).carrier), ofProd (x, Circle.exp u) =
      slice (u / Real.pi, x) :=
    fun u x => congrArg (fun w => ofProd (x, Circle.exp w)) (mul_div_cancel₀ u Real.pi_ne_zero).symm
  have key : ∀ t a b e : ℝ, (⟨ofProd (p.pt, Circle.exp t),
      (a * ε) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => ofProd (p.pt, Circle.exp u)) t 1,
      b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => ofProd (x, Circle.exp t)) p.pt (-p.vec) +
        e • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => ofProd (p.pt, Circle.exp u)) t 1,
      p.colour⟩ : Σ y : Space, TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y ×
        WeightModuleB r) =
      circlePoint p (t / Real.pi) (a * (ε * sg) / Real.pi) b (e / Real.pi) := by
    intro t a b e
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u : ℝ => slice (u, p.pt))
        (t / Real.pi) :=
      (isLocalDiffeomorph_slice _).mdifferentiableAt (by simp) |>.comp _
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => u / Real.pi) t
        (ContinuousLinearMap.toSpanSingleton ℝ (1 / Real.pi)) :=
      ((hasDerivAt_id t).div_const Real.pi).hasFDerivAt.hasMFDerivAt
    have e1 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => ofProd (p.pt, Circle.exp u)) t 1 =
        ((1 / Real.pi) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u : ℝ => slice (u, p.pt))
          (t / Real.pi) 1 : EuclideanSpace ℝ (Fin (2 + 1))) := by
      have h3 := DFunLike.congr_fun (hd.hasMFDerivAt.comp t h2).mfderiv (1 : ℝ)
      rw [show (fun u : ℝ => slice (u, p.pt)) ∘ (fun u : ℝ => u / Real.pi) =
        fun u => ofProd (p.pt, Circle.exp u) from funext fun u => (hsl u p.pt).symm] at h3
      refine Eq.trans h3 ?_
      show mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u : ℝ => slice (u, p.pt)) (t / Real.pi)
        ((1 : ℝ) • (1 / Real.pi)) = _
      exact (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u : ℝ => slice (u, p.pt)) (t / Real.pi))
        (show (1 : ℝ) • (1 / Real.pi) = (1 / Real.pi) • (1 : ℝ) by simp)).trans (map_smul _ _ _)
    rw [show (fun x => ofProd (x, Circle.exp t)) = fun x => slice (t / Real.pi, x) from
      funext (hsl t), circlePoint, Sigma.mk.injEq]
    refine ⟨hsl t p.pt, heq_of_eq (Prod.ext ?_ (Prod.ext ?_ rfl))⟩
    · refine (congrArg (fun v : EuclideanSpace ℝ (Fin (2 + 1)) => (a * ε) • v) e1).trans
        ((smul_smul _ _ _).trans (congrArg (· • _) ?_))
      rw [← hsg]
      linear_combination -(a * ε / Real.pi) * hsg2
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin (2 + 1)) => _ + v)
        ((congrArg (fun v : EuclideanSpace ℝ (Fin (2 + 1)) => e • v) e1).trans
          ((smul_smul _ _ _).trans (congrArg (· • _) (mul_one_div e Real.pi))))
  ext z
  constructor
  · rintro ⟨t, a, ha, b, hb, e, rfl⟩
    exact ⟨_, _, div_pos (mul_pos ha hε) Real.pi_pos, b, hb, _, key t a b e⟩
  · rintro ⟨s, a, ha, b, hb, c, rfl⟩
    refine ⟨Real.pi * s, a * Real.pi / (ε * sg), div_pos (mul_pos ha Real.pi_pos) hε, b, hb,
      c * Real.pi, Eq.symm ((key _ _ _ _).trans ?_)⟩
    rw [mul_div_cancel_left₀ s Real.pi_ne_zero, div_mul_cancel₀ _ hε.ne',
      mul_div_cancel_right₀ a Real.pi_ne_zero, mul_div_cancel_right₀ c Real.pi_ne_zero]

/-- All circles are the union of the circles over the marked points. -/
theorem circlesFigure_univ_eq_iUnion (k : ℤ) {ι : Type*} (m : ι → MarkedPoint r
    ((ClosedOrientedManifold.sphere 2)))
    (hm : range m = (sphere r k).marks) :
    circlesFigure r k univ =
      ⋃ i, {z | ∃ s, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = circlePoint (m i) s a b c} := by
  ext z
  simp only [circlesFigure, ← hm, mem_iUnion, mem_ofPred_eq, mem_univ, true_and]
  exact exists_range_iff

/-- The points of the two halves over the marked points are the circles. -/
theorem image_halfMap_union_eq_circlesSupport {β : ℝ → ℝ} (hβ : IsCylinderReparam β) (k : ℤ) :
    halfMap β 0 '' {w | cylinderProj (ClosedOrientedManifold.sphere 2) w ∈ MarkedPoint.pt '' (sphere
        r k).marks} ∪
      halfMap β 1 '' {w | cylinderProj (ClosedOrientedManifold.sphere 2) w ∈ MarkedPoint.pt ''
          (sphere r k).marks} =
      circlesSupport r k := by
  ext y
  constructor
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    exacts [(halfMap_mem_circlesSupport_iff β 0 k w).2 hw,
      (halfMap_mem_circlesSupport_iff β 1 k w).2 hw]
  · intro hy
    rcases ((isGluing_halves hβ).range_union.symm ▸ mem_univ y :
        y ∈ range (halfMap β 0) ∪ range (halfMap β 1)) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact Or.inl ⟨w, (halfMap_mem_circlesSupport_iff β 0 k w).1 hy, rfl⟩
    · exact Or.inr ⟨w, (halfMap_mem_circlesSupport_iff β 1 k w).1 hy, rfl⟩

end Keychain

end CGP
