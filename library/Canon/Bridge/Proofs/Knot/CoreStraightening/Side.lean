/-
A smooth tube about the image of the core of a solid torus is carried onto the tube about the core.
-/
import Canon.Bridge.Proofs.Knot.CoreStraightening.AxisTube
import Canon.Bridge.Proofs.Knot.CoreStraightening.Degrees
import Canon.Bridge.Proofs.Surgery.SolidTorusExtension
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.OfDiscsRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductSide
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Straightening the core of a solid torus

Let `ψ` be a homeomorphism of `S¹ × ℂ`, the identity off a smaller solid torus, and let a smooth
tube have the image of the core for its core.  The part of the unit solid torus outside the tube is
a product of a torus and an interval, so a homeomorphism, the identity off the unit solid torus,
carries the smooth knot back onto the core and is a diffeomorphism along it.

Route: seen in space, the part outside the tube is a peripherally rigid compact side in a set in
which spheres bound balls, and `ψ` shows that either edge is homotopy equivalent to it.

## Main results

* `Canon.CoreStraightening.exists_product`: the part outside the tube is a product;
* `Canon.CoreStraightening.exists_straightening_tube`: the tube is carried back linearly;
* `Canon.CoreStraightening.exists_straightening`: the core is carried back.
-/

noncomputable section

open Set Function Metric Topology Filter
open scoped Manifold ContDiff unitInterval

namespace Canon.CoreStraightening

open Chartwise SolidTorusExtension
open Manifold.CollaredDisc (direction)

attribute [local instance] finrank_real_complex_fact'

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The direction of a point of the circle is the point. -/
theorem direction_coe (u : Circle) : direction (u : ℂ) = u := Subtype.ext (by
  rw [Manifold.CollaredDisc.coe_direction (Circle.coe_ne_zero u), Circle.norm_coe, inv_one,
    one_smul])

/-- A point off zero is its absolute value times its direction. -/
theorem norm_smul_direction {w : ℂ} (hw : w ≠ 0) : ‖w‖ • (direction w : ℂ) = w := by
  rw [Manifold.CollaredDisc.coe_direction hw, smul_inv_smul₀ (norm_ne_zero_iff.2 hw)]

/-- The direction is continuous off zero. -/
theorem continuousOn_direction : ContinuousOn direction {w : ℂ | w ≠ 0} :=
  Manifold.CollaredDisc.contMDiffOn_direction.continuousOn

/-- The inverse of a smooth solid torus is continuous on it. -/
theorem continuousAt_tubeInverse {f : Circle × ℂ → E3} (hf : Injective f)
    (hfl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) (p : Circle × ℂ) :
    ContinuousAt (invFun f) (f p) :=
  (contMDiffAt_tubeInverse hf hfl p).continuousAt

/-- A homeomorphism which is the identity from the radius `ρ` on keeps each larger solid torus. -/
theorem norm_le_of_map_le {ψ : Circle × ℂ ≃ₜ Circle × ℂ} {ρ r : ℝ}
    (hψ : ∀ p, ρ ≤ ‖p.2‖ → ψ p = p) (hr : ρ ≤ r) {p : Circle × ℂ} (h : ‖(ψ p).2‖ ≤ r) :
    ‖p.2‖ ≤ r :=
  not_lt.1 fun hlt => not_le.2 hlt ((hψ p (hr.trans hlt.le)) ▸ h)

/-- A homeomorphism which is the identity from the radius `ρ` on maps larger open solid tori into
themselves. -/
theorem norm_map_lt {ψ : Circle × ℂ ≃ₜ Circle × ℂ} {ρ r : ℝ}
    (hψ : ∀ p, ρ ≤ ‖p.2‖ → ψ p = p) (hr : ρ ≤ r) {p : Circle × ℂ} (h : ‖p.2‖ < r) :
    ‖(ψ p).2‖ < r := by
  refine not_le.1 fun hle => not_le.2 h ?_
  rwa [ψ.injective (hψ (ψ p) (hr.trans hle))] at hle

/-- The height of the part of the unit solid torus outside a tube. -/
def sideHeight (f : Circle × ℂ → E3) (x : E3) : ℝ := -(height axisTube x * height f x)

variable {f : Circle × ℂ → E3}

/-- The part of the unit solid torus outside a tube inside it is its non-negative side. -/
theorem setOf_nonneg_sideHeight (hf : Injective f)
    (hsub : range f ⊆ axisTube '' (univ ×ˢ ball 0 1)) :
    {x | 0 ≤ sideHeight f x} =
      axisTube '' (univ ×ˢ closedBall 0 1) \ f '' (univ ×ˢ ball 0 1) := by
  have hj := isOpenEmbedding_axisTube.injective
  ext x
  rw [← setOf_nonneg_height hj, ← setOf_pos_height hf]
  simp only [sideHeight, mem_ofPred_eq, Set.mem_sdiff, not_lt, neg_nonneg]
  refine ⟨fun h => ?_, fun h => mul_nonpos_of_nonneg_of_nonpos h.1 h.2⟩
  rcases mul_nonpos_iff.1 h with h' | ⟨h1, h2⟩
  · exact h'
  · obtain ⟨p, -, rfl⟩ := (setOf_nonneg_height hf).subset h2
    have h3 : 0 < height axisTube (f p) :=
      (setOf_pos_height hj).superset (hsub (mem_range_self p))
    exact absurd h1 (not_le.2 h3)

/-- Its interior is the positive side. -/
theorem setOf_pos_sideHeight (hf : Injective f)
    (hsub : range f ⊆ axisTube '' (univ ×ˢ ball 0 1)) :
    {x | 0 < sideHeight f x} =
      axisTube '' (univ ×ˢ ball 0 1) \ f '' (univ ×ˢ closedBall 0 1) := by
  have hj := isOpenEmbedding_axisTube.injective
  ext x
  rw [← setOf_pos_height hj, ← setOf_nonneg_height hf]
  simp only [sideHeight, mem_ofPred_eq, Set.mem_sdiff, not_le, neg_pos]
  refine ⟨fun h => ?_, fun h => mul_neg_of_pos_of_neg h.1 h.2⟩
  rcases mul_neg_iff.1 h with h' | ⟨h1, h2⟩
  · exact h'
  · obtain ⟨p, -, rfl⟩ := (setOf_nonneg_height hf).subset h2.le
    have h3 : 0 < height axisTube (f p) :=
      (setOf_pos_height hj).superset (hsub (mem_range_self p))
    exact absurd h1 h3.le.not_gt

/-- Its edge is made of the two tori of radius one. -/
theorem setOf_sideHeight_eq_zero (hf : Injective f) :
    {x | sideHeight f x = 0} = range (axisTube ∘ rim) ∪ range (f ∘ rim) := by
  have hrim : ∀ g : Circle × ℂ → E3, g '' (univ ×ˢ sphere 0 1) = range (g ∘ rim) := fun g => by
    rw [range_comp]
    congr 1
    ext p
    refine ⟨fun hp => ⟨(p.1, ⟨p.2, hp.2⟩), rfl⟩, ?_⟩
    rintro ⟨t, rfl⟩
    exact ⟨mem_univ _, t.2.2⟩
  rw [← hrim, ← hrim, ← setOf_height_eq_zero isOpenEmbedding_axisTube.injective,
    ← setOf_height_eq_zero hf]
  ext x
  simp [sideHeight]

/-- The part of the unit solid torus outside a smooth tube inside it is a compact side. -/
theorem isCompactSide_sideHeight (hf : Injective f)
    (hfl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    (hsub : range f ⊆ axisTube '' (univ ×ˢ ball 0 1)) : IsCompactSide (sideHeight f) := by
  have hj := isOpenEmbedding_axisTube.injective
  have hjl := isLocalDiffeomorph_axisTube
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (sideHeight f) :=
    ((contMDiff_height hj hjl).mul (contMDiff_height hf hfl)).neg
  -- along a radius the other factor is not zero and this one has a simple zero
  have key : ∀ g g' : Circle × ℂ → E3, Injective g →
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ g →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (height g') →
      (∀ x, sideHeight f x = -(height g x * height g' x)) →
      ∀ p : Circle × ℂ, ‖p.2‖ = 1 → height g' (g p) ≠ 0 →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (sideHeight f) (g p) ≠ 0 := by
    intro g g' hg hgl hg' heq p hp hne
    have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun s : ℝ => g (p.1, s • p.2)) :=
      hgl.contMDiff.comp (contMDiff_const.prodMk (contDiff_id.smul contDiff_const).contMDiff)
    have hc1 : g (p.1, (1 : ℝ) • p.2) = g p := congrArg g (Prod.ext rfl (one_smul ℝ p.2))
    have hd' : HasDerivAt (fun s : ℝ => height g' (g (p.1, s • p.2)))
        (deriv (fun s : ℝ => height g' (g (p.1, s • p.2))) 1) 1 :=
      ((hg'.comp hc).contDiff.differentiable (by simp) 1).hasDerivAt
    have h0 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2) 1 := by
      have := (hasDerivAt_pow 2 (1 : ℝ)).const_sub 1
      norm_num at this
      exact this
    have h := (h0.mul hd').neg
    norm_num [hc1] at h
    have hev : (fun s : ℝ => sideHeight f (g (p.1, s • p.2))) =ᶠ[𝓝 1]
        fun s : ℝ => -((1 - s ^ 2) * height g' (g (p.1, s • p.2))) := by
      have hI : ∀ᶠ s : ℝ in 𝓝 1, s ^ 2 ∈ Icc (3 / 4 : ℝ) (5 / 4) :=
        ((continuous_pow 2).tendsto' 1 1 (one_pow 2)).eventually
          (Icc_mem_nhds (by norm_num) (by norm_num))
      filter_upwards [hI] with s hs'
      rw [heq, height_apply hg,
        show ‖(p.1, s • p.2).2‖ ^ 2 = s ^ 2 by
          rw [norm_smul, hp, mul_one, Real.norm_eq_abs, sq_abs], profile_eq_sub hs']
    have := mfderiv_ne_zero_of_hasDerivAt (hs.mdifferentiableAt (by simp))
      ((hc 1).mdifferentiableAt (by simp)) (h.congr_of_eventuallyEq hev)
      (by simpa using hne)
    rwa [hc1] at this
  have hin : ∀ p, 0 < height axisTube (f p) := fun p =>
    (setOf_pos_height hj).superset (hsub (mem_range_self p))
  refine ⟨hs, fun x hx => ?_, ?_⟩
  · rcases (setOf_sideHeight_eq_zero hf).subset hx with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · refine key axisTube f hj hjl (contMDiff_height hf hfl) (fun _ => rfl) _ (Circle.norm_coe _)
        fun h0 => ?_
      obtain ⟨p, -, hp⟩ := (setOf_height_eq_zero hf).subset h0
      obtain ⟨q, hq, hqp⟩ := hsub (mem_range_self p)
      have := hj (hqp.trans hp)
      have hq1 := mem_ball_zero_iff.1 hq.2
      rw [this] at hq1
      exact lt_irrefl _ (hq1.trans_eq (Circle.norm_coe t.2).symm)
    · exact key f axisTube hf hfl (contMDiff_height hj hjl)
        (fun _ => congrArg Neg.neg (mul_comm _ _)) _ (Circle.norm_coe _) (hin _).ne'
  · refine ((isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1)).image
      continuous_axisTube).of_isClosed_subset (isClosed_le continuous_const hs.continuous) ?_
    rw [setOf_nonneg_sideHeight hf hsub]
    exact sdiff_subset

variable {ψ : Circle × ℂ ≃ₜ Circle × ℂ} {ρ : ℝ}

/-- **The part outside the tube is a product.**  When the core of a smooth tube in the unit solid
torus is the image of the core under a homeomorphism, the identity from the radius `ρ < 1` on,
after which the tube is homotopic to the identity on the torus, the part outside the tube is a
product that the two tori end. -/
theorem exists_product (hρ : ρ < 1) (hψ : ∀ p, ρ ≤ ‖p.2‖ → ψ p = p) (hf : IsOpenEmbedding f)
    (hfl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    (hsub : range f ⊆ axisTube '' (univ ×ˢ ball 0 1))
    (hcore : range (fun z => f (z, 0)) = range fun z => axisTube (ψ (z, 0)))
    (hM : ∀ M : C(Torus, {p : Circle × ℂ // p.2 ≠ 0}),
      (∀ t, (M t : Circle × ℂ) = ψ.symm (invFun axisTube (f (rim t)))) →
        (toTorus.comp M).Homotopic (ContinuousMap.id Torus)) :
    ∃ Ψ : C(Torus × I, E3), Injective Ψ ∧
      range Ψ = axisTube '' (univ ×ˢ closedBall 0 1) \ f '' (univ ×ˢ ball 0 1) ∧
      ∀ t, Ψ (t, 0) = axisTube (rim t) ∧ Ψ (t, 1) = f (rim t) := by
  have hj := isOpenEmbedding_axisTube.injective
  have hjinv : ∀ p, invFun axisTube (axisTube p) = p := leftInverse_invFun hj
  have hfinv : ∀ p, invFun f (f p) = p := leftInverse_invFun hf.injective
  set h := sideHeight f
  have hside : IsCompactSide h := isCompactSide_sideHeight hf.injective hfl hsub
  have hnn := setOf_nonneg_sideHeight hf.injective hsub
  set K := range fun z => f (z, 0)
  set O := axisTube '' (univ ×ˢ ball 0 2) \ K
  -- points of the open set are images of points off the core
  have hOψ : O = (axisTube ∘ ψ) '' (univ ×ˢ (ball 0 2 \ {0})) := by
    ext x
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hxK⟩
      refine ⟨ψ.symm q, ⟨mem_univ _, mem_ball_zero_iff.2 ?_, fun h0 => hxK ?_⟩,
        congrArg axisTube (ψ.apply_symm_apply q)⟩
      · refine not_le.1 fun hle => not_le.2 (mem_ball_zero_iff.1 hq.2) ?_
        have := hψ (ψ.symm q) (hρ.le.trans (le_trans one_le_two hle))
        rw [ψ.apply_symm_apply] at this
        rwa [this]
      · rw [hcore]
        refine ⟨(ψ.symm q).1, congrArg axisTube (ψ.symm.injective ?_)⟩
        rw [ψ.symm_apply_apply]
        exact Prod.ext rfl (mem_singleton_iff.1 h0).symm
    · rintro ⟨p, ⟨-, hp, hp0⟩, rfl⟩
      refine ⟨mem_image_of_mem _ ⟨mem_univ _, mem_ball_zero_iff.2
        (norm_map_lt hψ (hρ.le.trans one_le_two) (mem_ball_zero_iff.1 hp))⟩, fun hK => ?_⟩
      rw [hcore] at hK
      obtain ⟨z, hz⟩ := hK
      exact hp0 (congrArg Prod.snd (ψ.injective (hj hz))).symm
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : PathConnectedSpace Circle := Circle.exp_surjective.pathConnectedSpace
    Circle.exp.continuous
  have hOc : IsPreconnected O := by
    have : ball (0 : ℂ) 2 \ {0} =
        (fun q : ℝ × Circle => q.1 • (q.2 : ℂ)) '' (Ioo 0 2 ×ˢ univ) := by
      ext w
      refine ⟨fun ⟨hw, hw0⟩ => ?_, ?_⟩
      · exact ⟨(‖w‖, direction w), ⟨⟨norm_pos_iff.2 hw0, mem_ball_zero_iff.1 hw⟩, mem_univ _⟩,
          norm_smul_direction hw0⟩
      · rintro ⟨⟨s, u⟩, ⟨⟨hs0, hs2⟩, -⟩, rfl⟩
        refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
        · rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hs0.le]
          exact hs2
        · exact smul_ne_zero hs0.ne' (Circle.coe_ne_zero u)
    rw [hOψ, this]
    exact ((isPreconnected_univ (α := Circle)).prod
      ((isPreconnected_Ioo.prod (isPreconnected_univ (α := Circle))).image _
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).continuousOn)).image _
      (continuous_axisTube.comp ψ.continuous).continuousOn
  have hOopen : IsOpen O :=
    (isOpenEmbedding_axisTube.isOpenMap _ (isOpen_univ.prod isOpen_ball)).sdiff
      (isCompact_range (hf.continuous.comp (by fun_prop))).isClosed
  -- spheres bound balls
  let c : C(Circle, Circle × ℂ) := ⟨fun z => ψ (z, 0), ψ.continuous.comp (by fun_prop)⟩
  have hc : (ContinuousMap.fst.comp c).Homotopic (ContinuousMap.id Circle) := by
    refine ⟨⟨⟨fun x => (ψ (x.2, ((x.1 : ℝ) : ℂ))).1, (ψ.continuous.comp (by fun_prop)).fst⟩,
      fun z => by simp [c], fun z => ?_⟩⟩
    show (ψ (z, (((1 : I) : ℝ) : ℂ))).1 = z
    rw [hψ (z, (((1 : I) : ℝ) : ℂ)) (by simpa using hρ.le)]
  have hOb : SpheresBoundBalls O :=
    spheresBoundBalls_axisTube_diff
      (isPreconnected_range (hf.continuous.comp (by fun_prop))) hc fun z => by
        exact hcore.superset (mem_range_self z)
  have hb : SpheresBoundBalls {x | 0 < h x} := by
    rw [setOf_pos_sideHeight hf.injective hsub]
    refine spheresBoundBalls_axisTube_diff ((isPreconnected_univ.prod
      (convex_closedBall _ _).isPreconnected).image _ hf.continuous.continuousOn) hc fun z => ?_
    obtain ⟨z', hz'⟩ := hcore.ge ⟨z, rfl⟩
    exact ⟨(z', 0), ⟨mem_univ _, mem_closedBall_self zero_le_one⟩, hz'⟩
  have hsO : {x | 0 ≤ h x} ⊆ O := by
    rw [hnn]
    rintro _ ⟨⟨p, hp, rfl⟩, hx⟩
    refine ⟨mem_image_of_mem _ ⟨mem_univ _, ?_⟩, ?_⟩
    · exact mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hp.2).trans_lt one_lt_two)
    · rintro ⟨z, hz⟩
      exact hx ⟨(z, 0), ⟨mem_univ _, mem_ball_self one_pos⟩, hz⟩
  -- the radial retraction
  let R₁ : E3 → E3 := fun x => f ((invFun f x).1, (direction (invFun f x).2 : ℂ))
  let R₂ : E3 → E3 := fun x => axisTube ((invFun axisTube x).1,
    (max 1 ‖(invFun axisTube x).2‖)⁻¹ • (invFun axisTube x).2)
  set A := f '' (univ ×ˢ closedBall 0 1) with hA
  classical
  let R : E3 → E3 := fun x => if x ∈ A then R₁ x else R₂ x
  have hR₁ : ∀ x ∈ A, x ∉ f '' (univ ×ˢ ball 0 1) → R₁ x = x := by
    rintro _ ⟨p, hp, rfl⟩ hx
    have hp1 : ‖p.2‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hp.2)
      (not_lt.1 fun hlt => hx ⟨p, ⟨mem_univ _, mem_ball_zero_iff.2 hlt⟩, rfl⟩)
    show f _ = f p
    rw [hfinv]
    refine congrArg f (Prod.ext rfl ?_)
    show (direction p.2 : ℂ) = p.2
    rw [Manifold.CollaredDisc.coe_direction (norm_pos_iff.1 (by rw [hp1]; exact one_pos)), hp1,
      inv_one, one_smul]
  have hR₂ : ∀ p : Circle × ℂ, ‖p.2‖ ≤ 1 → R₂ (axisTube p) = axisTube p := fun p hp => by
    show axisTube _ = _
    rw [hjinv, max_eq_left hp, inv_one, one_smul]
  have hRfix : ∀ x, 0 ≤ h x → R x = x := fun x hx => by
    obtain ⟨⟨p, hp, rfl⟩, hxf⟩ := hnn.subset hx
    by_cases hxA : axisTube p ∈ A
    · exact (if_pos hxA).trans (hR₁ _ hxA hxf)
    · exact (if_neg hxA).trans (hR₂ p (mem_closedBall_zero_iff.1 hp.2))
  have hRc : ContinuousOn R O := by
    have h1 : ContinuousOn R (O ∩ A) := by
      refine ContinuousOn.congr (fun x hx => ?_) fun x hx => if_pos hx.2
      obtain ⟨⟨-, hxK⟩, p, -, rfl⟩ := hx
      have hp0 : p.2 ≠ 0 := fun h0 => hxK ⟨p.1, congrArg f (Prod.ext rfl h0.symm)⟩
      have hd : ContinuousAt direction (invFun f (f p)).2 := by
        rw [hfinv]
        exact continuousOn_direction.continuousAt (isOpen_ne.mem_nhds hp0)
      exact (hf.continuous.continuousAt.comp
        ((continuousAt_tubeInverse hf.injective hfl p).fst.prodMk
          ((continuous_subtype_val.continuousAt.comp hd).comp (f := fun x => (invFun f x).2)
            (continuousAt_tubeInverse hf.injective hfl p).snd))).continuousWithinAt
    have h2 : ContinuousOn R (O ∩ (f '' (univ ×ˢ ball 0 1))ᶜ) := by
      have hR₂c : ContinuousOn R₂ O := by
        rintro _ ⟨⟨p, -, rfl⟩, -⟩
        have hi := continuousAt_tubeInverse hj isLocalDiffeomorph_axisTube p
        exact (continuous_axisTube.continuousAt.comp (hi.fst.prodMk
          (((continuousAt_const.max hi.snd.norm).inv₀ (lt_max_of_lt_left one_pos).ne').smul
            hi.snd))).continuousWithinAt
      refine (hR₂c.mono inter_subset_left).congr fun x hx => ?_
      by_cases hxA : x ∈ A
      · obtain ⟨q, hq, rfl⟩ := hsub (image_subset_range _ _ hxA)
        exact ((if_pos hxA).trans (hR₁ _ hxA hx.2)).trans
          (hR₂ q (mem_ball_zero_iff.1 hq.2).le).symm
      · exact if_neg hxA
    have hAc : IsClosed A :=
      ((isCompact_univ.prod (isCompact_closedBall _ _)).image hf.continuous).isClosed
    have hBc : IsClosed (f '' (univ ×ˢ ball 0 1))ᶜ :=
      (hf.isOpenMap _ (isOpen_univ.prod isOpen_ball)).isClosed_compl
    intro x hx
    have hcov : O = O ∩ A ∪ O ∩ (f '' (univ ×ˢ ball 0 1))ᶜ := by
      rw [← inter_union_distrib_left, eq_comm, inter_eq_left]
      intro y _
      by_cases hy : y ∈ f '' (univ ×ˢ ball 0 1)
      exacts [.inl (image_mono (prod_mono subset_rfl ball_subset_closedBall) hy), .inr hy]
    rw [hcov, continuousWithinAt_union]
    constructor
    · by_cases hxA : x ∈ A
      · exact h1 x ⟨hx, hxA⟩
      · exact continuousWithinAt_of_notMem_closure fun h' =>
          hxA (hAc.closure_subset (closure_mono inter_subset_right h'))
    · by_cases hxB : x ∈ (f '' (univ ×ˢ ball 0 1))ᶜ
      · exact h2 x ⟨hx, hxB⟩
      · exact continuousWithinAt_of_notMem_closure fun h' =>
          hxB (hBc.closure_subset (closure_mono inter_subset_right h'))
  have hRmem : ∀ x ∈ O, 0 ≤ h (R x) := fun x hx => by
    refine hnn.superset ?_
    by_cases hxA : x ∈ A
    · rw [show R x = R₁ x from if_pos hxA]
      obtain ⟨q, hq, hqx⟩ :=
        hsub (mem_range_self ((invFun f x).1, (direction (invFun f x).2 : ℂ)))
      refine ⟨⟨q, ⟨mem_univ _, ball_subset_closedBall hq.2⟩, hqx⟩, ?_⟩
      rintro ⟨r, hr, hrx⟩
      have := congrArg Prod.snd (hf.injective hrx)
      exact lt_irrefl _ ((mem_ball_zero_iff.1 hr.2).trans_eq
        ((congrArg norm this).trans (Circle.norm_coe _)).symm)
    · rw [show R x = R₂ x from if_neg hxA]
      obtain ⟨⟨p, -, rfl⟩, -⟩ := hx
      rcases le_or_gt ‖p.2‖ 1 with hp | hp
      · rw [hR₂ p hp]
        exact ⟨⟨p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩, rfl⟩,
          fun h' => hxA (image_mono (prod_mono subset_rfl ball_subset_closedBall) h')⟩
      · have hn : ‖(max 1 ‖p.2‖)⁻¹ • p.2‖ = 1 := by
          rw [max_eq_right hp.le, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (one_pos.trans hp).ne']
        show axisTube _ ∈ _
        rw [hjinv]
        refine ⟨⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 hn.le⟩, rfl⟩, fun h' => ?_⟩
        obtain ⟨q, hq, hqx⟩ := hsub (image_subset_range _ _ h')
        rw [hj hqx] at hq
        exact lt_irrefl _ ((mem_ball_zero_iff.1 hq.2).trans_eq hn.symm)
  let Rm : C(O, {x | 0 ≤ h x}) := ⟨fun x => ⟨R x, hRmem x x.2⟩, hRc.domRestrict.subtype_mk _⟩
  have hr : DiscsRetreat O {x | 0 ≤ h x} :=
    DiscsRetreat.of_retraction Rm fun a ha => hRfix a ha
  have hcon : IsPreconnected {x | 0 ≤ h x} := by
    convert hOc.image R hRc using 1
    exact Subset.antisymm (fun x hx => ⟨x, hsO hx, hRfix x hx⟩)
      (image_subset_iff.2 hRmem)
  have hrig : IsPeripherallyRigid E3 h :=
    isPeripherallyRigid_of_discsRetreat (standardOrientation 3) hOopen hOb hside hb hsO hr
  -- the two ends
  have hz := setOf_sideHeight_eq_zero hf.injective
  let i₀ : C(Torus, {x // h x = 0}) :=
    ⟨fun t => ⟨axisTube (rim t), hz.superset (.inl ⟨t, rfl⟩)⟩,
      (continuous_axisTube.comp continuous_rim).subtype_mk _⟩
  let i₁ : C(Torus, {x // h x = 0}) :=
    ⟨fun t => ⟨f (rim t), hz.superset (.inr ⟨t, rfl⟩)⟩,
      (hf.continuous.comp continuous_rim).subtype_mk _⟩
  have hrimi : Injective rim := fun s t e =>
    Prod.ext (congrArg Prod.fst e : _) (Subtype.ext (congrArg Prod.snd e : _))
  have hi₀ : Injective i₀ := fun s t e => hrimi (hj (congrArg Subtype.val e))
  have hi₁ : Injective i₁ := fun s t e => hrimi (hf.injective (congrArg Subtype.val e))
  have hcompl : IsCompl (range i₀) (range i₁) := by
    refine ⟨disjoint_left.2 ?_, codisjoint_iff_le_sup.2 fun x _ => ?_⟩
    · rintro _ ⟨s, rfl⟩ ⟨t, e⟩
      obtain ⟨q, hq, hqx⟩ := hsub (mem_range_self (rim t))
      have e' : f (rim t) = axisTube (rim s) := congrArg Subtype.val e
      rw [hj (hqx.trans e')] at hq
      exact lt_irrefl _ ((mem_ball_zero_iff.1 hq.2).trans_eq (Circle.norm_coe s.2).symm)
    · rcases hz.subset x.2 with ⟨t, ht⟩ | ⟨t, ht⟩
      exacts [.inl ⟨t, Subtype.ext ht⟩, .inr ⟨t, Subtype.ext ht⟩]
  -- back to the torus through `ψ`
  let P : {x // 0 ≤ h x} → Circle × ℂ := fun x => ψ.symm (invFun axisTube x)
  have hP : ∀ x : {x // 0 ≤ h x}, axisTube (ψ (P x)) = x ∧ ‖(P x).2‖ ≤ 1 ∧ (P x).2 ≠ 0 :=
    fun x => by
    obtain ⟨⟨q, hq, hqx⟩, -⟩ := hnn.subset x.2
    have hPx : ψ (P x) = q := by
      show ψ (ψ.symm (invFun axisTube x)) = q
      rw [ψ.apply_symm_apply, ← hqx, hjinv]
    refine ⟨by rw [hPx, hqx],
      norm_le_of_map_le hψ hρ.le (hPx ▸ mem_closedBall_zero_iff.1 hq.2), fun h0 => ?_⟩
    refine (hsO x.2).2 ?_
    rw [hcore]
    refine ⟨(P x).1, ?_⟩
    show axisTube (ψ ((P x).1, 0)) = x
    rw [← show P x = ((P x).1, 0) from Prod.ext rfl h0, hPx, hqx]
  have hPc : Continuous P := ψ.symm.continuous.comp (continuous_iff_continuousAt.2 fun x => by
    obtain ⟨q, -, hqx⟩ := (hnn.subset x.2).1
    exact ContinuousAt.comp (g := invFun axisTube)
      (hqx ▸ continuousAt_tubeInverse hj isLocalDiffeomorph_axisTube q)
      continuous_subtype_val.continuousAt)
  let r : C({x // 0 ≤ h x}, Torus) :=
    toTorus.comp ⟨fun x => ⟨P x, (hP x).2.2⟩, hPc.subtype_mk _⟩
  let e₀ : C(Torus, {x // 0 ≤ h x}) := (edgeIncl h).comp i₀
  let e₁ : C(Torus, {x // 0 ≤ h x}) := (edgeIncl h).comp i₁
  have hψrim : ∀ t, ψ (rim t) = rim t := fun t =>
    hψ _ (hρ.le.trans (Circle.norm_coe t.2).ge)
  have hr0 : r.comp e₀ = ContinuousMap.id Torus := ContinuousMap.ext fun t => by
    have : P (e₀ t) = rim t := by
      show ψ.symm (invFun axisTube (axisTube (rim t))) = rim t
      rw [hjinv]
      exact ψ.symm_apply_eq.2 (hψrim t).symm
    show ((P (e₀ t)).1, direction (P (e₀ t)).2) = t
    rw [this]
    exact Prod.ext rfl (direction_coe t.2)
  have hr1 : (r.comp e₁).Homotopic (ContinuousMap.id Torus) :=
    hM ((⟨fun x => ⟨P x, (hP x).2.2⟩, hPc.subtype_mk _⟩ :
      C({x // 0 ≤ h x}, {p : Circle × ℂ // p.2 ≠ 0})).comp e₁) fun _ => rfl
  have hhom : (e₀.comp r).Homotopic (ContinuousMap.id {x // 0 ≤ h x}) := by
    let s : I × {x // 0 ≤ h x} → ℝ := fun y => (1 - (y.1 : ℝ)) * ‖(P y.2).2‖⁻¹ + y.1
    have hs : ∀ y, 0 < s y ∧ s y * ‖(P y.2).2‖ ≤ 1 := fun y => by
      have hn := norm_pos_iff.2 (hP y.2).2.2
      have h1 := (hP y.2).2.1
      have hi : 1 ≤ ‖(P y.2).2‖⁻¹ := one_le_inv_iff₀.2 ⟨hn, h1⟩
      refine ⟨by nlinarith [y.1.2.1, y.1.2.2], ?_⟩
      show ((1 - (y.1 : ℝ)) * ‖(P y.2).2‖⁻¹ + y.1) * ‖(P y.2).2‖ ≤ 1
      rw [add_mul, mul_assoc, inv_mul_cancel₀ hn.ne']
      nlinarith [y.1.2.1, y.1.2.2]
    have hsc : Continuous s := by
      refine Continuous.add (Continuous.mul (by fun_prop) ?_) (by fun_prop)
      exact (hPc.comp continuous_snd).snd.norm.inv₀ fun y => norm_ne_zero_iff.2 (hP y.2).2.2
    let Q : I × {x // 0 ≤ h x} → E3 := fun y =>
      axisTube (ψ ((P y.2).1, s y • (P y.2).2))
    have hQO : ∀ y, Q y ∈ O := fun y => by
      rw [hOψ]
      refine ⟨((P y.2).1, s y • (P y.2).2),
        ⟨mem_univ _, mem_ball_zero_iff.2 ?_, smul_ne_zero (hs y).1.ne' (hP y.2).2.2⟩, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (hs y).1.le]
      exact (hs y).2.trans_lt one_lt_two
    have hQc : Continuous Q := continuous_axisTube.comp (ψ.continuous.comp
      ((hPc.comp continuous_snd).fst.prodMk (hsc.smul (hPc.comp continuous_snd).snd)))
    refine ⟨⟨⟨fun y => ⟨R (Q y), hRmem _ (hQO y)⟩,
      (hRc.comp_continuous hQc hQO).subtype_mk _⟩, fun x => ?_, fun x => ?_⟩⟩
    · have hQ0 : Q (0, x) = axisTube (rim (r x)) := by
        show axisTube (ψ (_, s (0, x) • (P x).2)) = _
        rw [← hψrim (r x)]
        refine congrArg (fun w => axisTube (ψ ((P x).1, w))) ?_
        show s (0, x) • (P x).2 = (direction (P x).2 : ℂ)
        rw [Manifold.CollaredDisc.coe_direction (hP x).2.2]
        simp [s]
      exact Subtype.ext ((congrArg R hQ0).trans (hRfix _ (e₀ (r x)).2))
    · have hQ1 : Q (1, x) = x := by
        show axisTube (ψ ((P x).1, s (1, x) • (P x).2)) = _
        simp [s, (hP x).1]
      exact Subtype.ext ((congrArg R hQ1).trans (hRfix _ x.2))
  let E : ContinuousMap.HomotopyEquiv Torus {x // 0 ≤ h x} :=
    ⟨e₀, r, hr0 ▸ ContinuousMap.Homotopic.refl _, hhom⟩
  have hP' : e₀.Homotopic e₁ := by
    have h1 := hhom.comp (ContinuousMap.Homotopic.refl e₁)
    have h2 := (ContinuousMap.Homotopic.refl e₀).comp hr1
    exact (h2.symm.trans h1 : _)
  obtain ⟨H⟩ := hP'
  set a : Torus := (1, 1)
  obtain ⟨Ψ, hΨ⟩ := hside.exists_homeomorph_prod_of_bijective hb hcon hside.ne_univ hrig hi₀ hi₁
    hcompl (a := a) (FundamentalGroup.map_bijective_of_homotopyEquiv E a)
    (Path.Homotopic.Quotient.mk (H.evalAt a)) fun β => by
      induction β using Path.Homotopic.Quotient.ind with | mk l => ?_
      have e := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H l)
      simp only [Path.Homotopic.Quotient.mk_trans] at e
      rw [← Path.Homotopic.Quotient.trans_assoc]
      refine Eq.trans ?_ (congrArg (fun γ => Path.Homotopic.Quotient.trans γ _) e)
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl]
      rfl
  refine ⟨⟨fun q => Ψ q, continuous_subtype_val.comp Ψ.continuous⟩,
    Subtype.val_injective.comp Ψ.injective, ?_, fun t => ⟨congrArg Subtype.val (hΨ t).1,
      congrArg Subtype.val (hΨ t).2⟩⟩
  exact (Ψ.surjective.range_comp Subtype.val).trans (Subtype.range_coe.trans hnn)

/-- **Straightening a tube.**  A homeomorphism of the solid torus, the identity off the unit one,
carries the unit tube about the smooth image of the core linearly onto a tube about the core. -/
theorem exists_straightening_tube (hρ : ρ < 1) (hψ : ∀ p, ρ ≤ ‖p.2‖ → ψ p = p)
    {q : Circle × ℂ → E3} (hq : IsOpenEmbedding q)
    (hql : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ q)
    (hsub : range q ⊆ axisTube '' (univ ×ˢ ball 0 1))
    (hcore : range (fun z => q (z, 0)) = range fun z => axisTube (ψ (z, 0))) :
    ∃ (φ : Circle × ℂ ≃ₜ Circle × ℂ) (a b c : ℤ) (ha : a = 1 ∨ a = -1),
      (∀ p, 1 ≤ ‖p.2‖ → φ p = p) ∧
      ∀ p, ‖p.2‖ ≤ 1 / 2 → axisTube (φ.symm p) = q (turn ha b c (p.1, (2 : ℝ) • p.2)) := by
  have hj := isOpenEmbedding_axisTube.injective
  have hjl := isLocalDiffeomorph_axisTube
  have hjinv : ∀ p, invFun axisTube (axisTube p) = p := leftInverse_invFun hj
  have hjr : ∀ p, axisTube (invFun axisTube (q p)) = q p := fun p =>
    invFun_eq (range_subset_iff.1 (hsub.trans (image_subset_range _ _)) p)
  -- the degrees
  set G : Circle × ℂ → Circle × ℂ := fun p => ψ.symm (invFun axisTube (q p))
  have hG : IsOpenEmbedding G := by
    refine ψ.symm.isOpenEmbedding.comp (isOpenEmbedding_axisTube.of_comp _ ?_)
    rwa [show axisTube ∘ (fun p => invFun axisTube (q p)) = q from funext hjr]
  have hG0 : ∀ z, ∃ z', G (z', 0) = (z, 0) := fun z => by
    obtain ⟨z', hz'⟩ := hcore.ge ⟨z, rfl⟩
    refine ⟨z', ?_⟩
    show ψ.symm (invFun axisTube (q (z', 0))) = (z, 0)
    rw [show q (z', 0) = axisTube (ψ (z, 0)) from hz', hjinv, ψ.symm_apply_apply]
  have hGcore : ∀ p, (G p).2 = 0 ↔ p.2 = 0 := fun p => by
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · obtain ⟨z', hz'⟩ := hG0 (G p).1
      rw [← hG.injective (hz'.trans (Prod.ext rfl h0.symm))]
    · obtain ⟨z, hz⟩ := hcore.le ⟨p.1, rfl⟩
      show (ψ.symm (invFun axisTube (q p))).2 = 0
      rw [show p = (p.1, 0) from Prod.ext rfl h0, ← show axisTube (ψ (z, 0)) = q (p.1, 0) from hz,
        hjinv, ψ.symm_apply_apply]
  obtain ⟨a, b, c, ha, hc, hM⟩ := exists_turn_homotopic_id hG hGcore hG0
  set τ := turn ha b c
  set f := q ∘ τ with hfdef
  have hf : IsOpenEmbedding f := hq.comp τ.toHomeomorph.isOpenEmbedding
  have hfl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f := fun p =>
    (τ.isLocalDiffeomorph p).comp (K := 𝓡 3) (P := E3) (hql _)
  have hfsub : range f ⊆ axisTube '' (univ ×ˢ ball 0 1) := (range_comp_subset_range _ _).trans hsub
  have hτ0 : ∀ z, τ (z, 0) = (z ^ a, 0) := fun z => by simp [τ, turn_apply]
  have hfcore : range (fun z => f (z, 0)) = range fun z => axisTube (ψ (z, 0)) := by
    rw [← hcore]
    refine Subset.antisymm (range_subset_iff.2 fun z => ⟨z ^ a, congrArg q (hτ0 z).symm⟩)
      (range_subset_iff.2 fun z => ⟨z ^ a, ?_⟩)
    show q (τ (z ^ a, 0)) = q (z, 0)
    rw [hτ0]
    rcases ha with rfl | rfl <;> simp
  obtain ⟨Ψ, hΨi, hΨr, hΨe⟩ := exists_product hρ hψ hf hfl hfsub hfcore fun M hM' =>
    hM M fun t => hM' t
  -- the inverse map, seen in space
  classical
  let mid : Circle × ℂ → E3 := fun p =>
    Ψ ((p.1, direction p.2), projIcc 0 1 zero_le_one (2 * (1 - ‖p.2‖)))
  let inn : Circle × ℂ → E3 := fun p => f (p.1, (2 : ℝ) • p.2)
  let F : Circle × ℂ → E3 := fun p =>
    if 1 ≤ ‖p.2‖ then axisTube p else if 1 / 2 ≤ ‖p.2‖ then mid p else inn p
  have hmid1 : ∀ p, ‖p.2‖ = 1 → mid p = axisTube p := fun p hp => by
    show Ψ (_, _) = _
    rw [hp, sub_self, mul_zero, projIcc_left]
    refine (hΨe _).1.trans ?_
    refine congrArg axisTube (Prod.ext rfl ?_)
    show (direction p.2 : ℂ) = p.2
    rw [Manifold.CollaredDisc.coe_direction (norm_pos_iff.1 (by rw [hp]; exact one_pos)), hp,
      inv_one, one_smul]
  have hmid2 : ∀ p, ‖p.2‖ = 1 / 2 → mid p = inn p := fun p hp => by
    show Ψ (_, _) = f _
    rw [hp, show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num, projIcc_right]
    refine (hΨe _).2.trans ?_
    refine congrArg f (Prod.ext rfl ?_)
    show (direction p.2 : ℂ) = (2 : ℝ) • p.2
    rw [Manifold.CollaredDisc.coe_direction (norm_pos_iff.1 (by rw [hp]; norm_num)), hp]
    norm_num
  have hF1 : ∀ p, 1 ≤ ‖p.2‖ → F p = axisTube p := fun p hp => if_pos hp
  have hF2 : ∀ p, 1 / 2 ≤ ‖p.2‖ → ‖p.2‖ ≤ 1 → F p = mid p := fun p hp hp' => by
    rcases hp'.lt_or_eq with h | h
    · exact (if_neg (not_le.2 h)).trans (if_pos hp)
    · exact (hF1 p h.ge).trans (hmid1 p h).symm
  have hF3 : ∀ p, ‖p.2‖ ≤ 1 / 2 → F p = inn p := fun p hp => by
    rcases hp.lt_or_eq with h | h
    · exact (if_neg (not_le.2 (h.trans (by norm_num)))).trans (if_neg (not_le.2 h))
    · exact (hF2 p h.ge (by linarith)).trans (hmid2 p h)
  have hFc : Continuous F := by
    have hn : Continuous fun p : Circle × ℂ => ‖p.2‖ := continuous_snd.norm
    rw [← continuousOn_univ, show (univ : Set (Circle × ℂ)) = {p | 1 ≤ ‖p.2‖} ∪
        ({p | 1 / 2 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 1} ∪ {p | ‖p.2‖ ≤ 1 / 2}) by
      ext p
      simp only [mem_univ, mem_union, mem_ofPred_eq, true_iff]
      rcases le_total 1 ‖p.2‖ with h | h
      · exact .inl h
      rcases le_total (1 / 2) ‖p.2‖ with h' | h'
      exacts [.inr (.inl ⟨h', h⟩), .inr (.inr h')]]
    refine (continuous_axisTube.continuousOn.congr hF1).union_of_isClosed
      ((ContinuousOn.congr ?_ fun p hp => hF2 p hp.1 hp.2).union_of_isClosed
        ((hf.continuous.comp (by fun_prop)).continuousOn.congr hF3)
        ((isClosed_le continuous_const hn).inter (isClosed_le hn continuous_const))
        (isClosed_le hn continuous_const))
      (isClosed_le continuous_const hn) (((isClosed_le continuous_const hn).inter
        (isClosed_le hn continuous_const)).union (isClosed_le hn continuous_const))
    intro p hp
    have hd : ContinuousAt direction p.2 := continuousOn_direction.continuousAt
      (isOpen_ne.mem_nhds (norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hp.1)))
    exact (Ψ.continuous.continuousAt.comp ((continuousAt_fst.prodMk
      (hd.comp continuousAt_snd)).prodMk ((continuous_projIcc.comp
        (continuous_const.mul (continuous_const.sub hn))).continuousAt))).continuousWithinAt
  -- where the three parts land
  have hinn : ∀ p, ‖p.2‖ < 1 / 2 → F p ∈ f '' (univ ×ˢ ball 0 1) := fun p hp => by
    rw [hF3 p hp.le]
    refine mem_image_of_mem _ ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩
    rw [norm_smul, Real.norm_two]
    linarith
  have hband : ∀ p, 1 / 2 ≤ ‖p.2‖ → ‖p.2‖ < 1 →
      F p ∈ axisTube '' (univ ×ˢ ball 0 1) \ f '' (univ ×ˢ ball 0 1) := fun p hp hp' => by
    rw [hF2 p hp hp'.le]
    obtain ⟨⟨r, hr, hrp⟩, hpf⟩ := hΨr.le (mem_range_self
      ((p.1, direction p.2), projIcc 0 1 zero_le_one (2 * (1 - ‖p.2‖))))
    refine ⟨⟨r, ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩, hrp⟩, hpf⟩
    refine (mem_closedBall_zero_iff.1 hr.2).lt_of_ne fun h1 => ?_
    have := hΨi ((hrp.symm.trans (congrArg axisTube
      (show r = rim (r.1, ⟨r.2, mem_sphere_zero_iff_norm.2 h1⟩) from rfl))).trans (hΨe _).1.symm)
    have h0 := congrArg Subtype.val (Prod.mk.inj this).2
    rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩] at h0
    change 2 * (1 - ‖p.2‖) = 0 at h0
    linarith
  have hin : ∀ p, ‖p.2‖ < 1 → F p ∈ axisTube '' (univ ×ˢ ball 0 1) := fun p hp =>
    (lt_or_ge ‖p.2‖ (1 / 2)).elim (fun h => hfsub (image_subset_range _ _ (hinn p h)))
      fun h => (hband p h hp).1
  have hFi : Injective F := by
    have hlt : ∀ p p', 1 ≤ ‖p.2‖ → ‖p'.2‖ < 1 → F p ≠ F p' := fun p p' hp hp' e => by
      obtain ⟨r, hr, hrp⟩ := hin p' hp'
      rw [← e, hF1 p hp] at hrp
      rw [hj hrp] at hr
      exact not_lt.2 hp (mem_ball_zero_iff.1 hr.2)
    have hlt' : ∀ p p', ‖p.2‖ < 1 → 1 / 2 ≤ ‖p.2‖ → ‖p'.2‖ < 1 / 2 → F p ≠ F p' :=
      fun p p' hp hp₂ hp' e => (hband p hp₂ hp).2 (e ▸ hinn p' hp')
    intro p p' e
    rcases le_or_gt 1 ‖p.2‖ with hp | hp <;> rcases le_or_gt 1 ‖p'.2‖ with hp' | hp'
    · rw [hF1 p hp, hF1 p' hp'] at e
      exact hj e
    · exact absurd e (hlt p p' hp hp')
    · exact absurd e.symm (hlt p' p hp' hp)
    rcases le_or_gt (1 / 2) ‖p.2‖ with hq₁ | hq₁ <;> rcases le_or_gt (1 / 2) ‖p'.2‖ with hq' | hq'
    · rw [hF2 p hq₁ hp.le, hF2 p' hq' hp'.le] at e
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hΨi e)
      have h2' := congrArg Subtype.val h2
      rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩,
        projIcc_of_mem _ ⟨by linarith, by linarith⟩] at h2'
      change 2 * (1 - ‖p.2‖) = 2 * (1 - ‖p'.2‖) at h2'
      refine Prod.ext (Prod.mk.inj h1).1 ?_
      rw [← norm_smul_direction (norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hq₁)),
        ← norm_smul_direction (norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hq')),
        (Prod.mk.inj h1).2,
        show ‖p.2‖ = ‖p'.2‖ by linarith]
    · exact absurd e (hlt' p p' hp hq₁ hq')
    · exact absurd e.symm (hlt' p' p hp' hq' hq₁)
    · rw [hF3 p hq₁.le, hF3 p' hq'.le] at e
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hf.injective e)
      exact Prod.ext h1 (smul_right_injective ℂ (two_ne_zero' ℝ) h2)
  have hFr : ∀ p, ∃ p', F p' = axisTube p := fun p => by
    rcases le_or_gt 1 ‖p.2‖ with hp | hp
    · exact ⟨p, hF1 p hp⟩
    by_cases hpf : axisTube p ∈ f '' (univ ×ˢ ball 0 1)
    · obtain ⟨r, hr, hrp⟩ := hpf
      refine ⟨(r.1, (2⁻¹ : ℝ) • r.2), ?_⟩
      rw [hF3 _ (by
        show ‖(2⁻¹ : ℝ) • r.2‖ ≤ _
        rw [norm_smul]
        norm_num
        linarith [mem_ball_zero_iff.1 hr.2]), ← hrp]
      exact congrArg f (Prod.ext rfl (smul_inv_smul₀ (two_ne_zero' ℝ) r.2))
    obtain ⟨⟨t, s⟩, hts⟩ := hΨr.ge ⟨mem_image_of_mem _
      ⟨mem_univ _, mem_closedBall_zero_iff.2 hp.le⟩, hpf⟩
    have hn : ‖(1 - (s : ℝ) / 2) • (t.2 : ℂ)‖ = 1 - (s : ℝ) / 2 := by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith [s.2.2])]
    refine ⟨(t.1, (1 - (s : ℝ) / 2) • (t.2 : ℂ)), ?_⟩
    rw [hF2 _ (by rw [hn]; linarith [s.2.2]) (by rw [hn]; linarith [s.2.1])]
    refine Eq.trans ?_ hts
    show Ψ ((t.1, direction _), projIcc 0 1 _ (2 * (1 - ‖_‖))) = _
    rw [hn, show 2 * (1 - (1 - (s : ℝ) / 2)) = s by ring, projIcc_val]
    congr 3
    refine Subtype.ext ?_
    rw [Manifold.CollaredDisc.coe_direction (norm_pos_iff.1 (by rw [hn]; linarith [s.2.2])), hn,
      smul_smul, inv_mul_cancel₀ (by linarith [s.2.2]), one_smul]
  have hFsub : ∀ p, F p ∈ range axisTube := fun p =>
    (le_or_gt 1 ‖p.2‖).elim (fun h => hF1 p h ▸ mem_range_self p)
      fun h => image_subset_range _ _ (hin p h)
  -- the homeomorphism
  let Φ : Circle × ℂ → Circle × ℂ := fun p => invFun axisTube (F p)
  have hΦ : ∀ p, axisTube (Φ p) = F p := fun p => invFun_eq (hFsub p)
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun p => by
    refine ContinuousAt.comp (g := invFun axisTube) ?_ hFc.continuousAt
    obtain ⟨r, hr⟩ := hFsub p
    exact hr ▸ continuousAt_tubeInverse hj hjl r
  have hΦb : Bijective Φ := ⟨fun p p' e => hFi ((hΦ p).symm.trans (e ▸ hΦ p')), fun p =>
    (hFr p).imp fun p' hp' => hj ((hΦ p').trans hp')⟩
  have hΦid : ∀ p, 1 ≤ ‖p.2‖ → Φ p = p := fun p hp => by
    show invFun axisTube (F p) = p
    rw [hF1 p hp, hjinv]
  have hΦcl : IsClosedMap Φ := fun C hC => by
    have hC2 : IsCompact (C ∩ univ ×ˢ closedBall (0 : ℂ) 1) :=
      ((isCompact_univ.prod (isCompact_closedBall _ _)).inter_left hC)
    have hsplit : Φ '' C = (C ∩ {p | 1 ≤ ‖p.2‖}) ∪ Φ '' (C ∩ univ ×ˢ closedBall 0 1) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        rcases le_total 1 ‖p.2‖ with h | h
        · exact .inl ⟨by rwa [hΦid p h], by rw [mem_ofPred_eq, hΦid p h]; exact h⟩
        · exact .inr ⟨p, ⟨hp, mem_univ _, mem_closedBall_zero_iff.2 h⟩, rfl⟩
      · rintro (⟨hy, hy1⟩ | ⟨p, hp, rfl⟩)
        exacts [⟨y, hy, hΦid y hy1⟩, ⟨p, hp.1, rfl⟩]
    rw [hsplit]
    exact (hC.inter (isClosed_le continuous_const continuous_snd.norm)).union
      (hC2.image hΦc).isClosed
  let Φh : Circle × ℂ ≃ₜ Circle × ℂ :=
    (Equiv.ofBijective Φ hΦb).toHomeomorphOfContinuousClosed hΦc hΦcl
  exact ⟨Φh.symm, a, b, c, ha,
    fun p hp => (congrArg Φh.symm (hΦid p hp)).symm.trans (Φh.symm_apply_apply p),
    fun p hp => (hΦ p).trans (hF3 p hp)⟩

/-- **Straightening the core.**  A homeomorphism of the solid torus, the identity off the unit
one, carries the smooth image of the core back onto the core and is a diffeomorphism along it. -/
theorem exists_straightening (hρ : ρ < 1) (hψ : ∀ p, ρ ≤ ‖p.2‖ → ψ p = p) {q : Circle × ℂ → E3}
    (hq : IsOpenEmbedding q) (hql : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ q)
    (hsub : range q ⊆ axisTube '' (univ ×ˢ ball 0 1))
    (hcore : range (fun z => q (z, 0)) = range fun z => axisTube (ψ (z, 0))) :
    ∃ φ : Circle × ℂ ≃ₜ Circle × ℂ, (∀ p, 1 ≤ ‖p.2‖ → φ p = p) ∧
      range (fun z => φ (ψ (z, 0))) = range (fun z : Circle => (z, (0 : ℂ))) ∧
      ∀ z, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ φ (ψ (z, 0)) := by
  obtain ⟨φ, a, b, c, ha, hφ1, hφ⟩ := exists_straightening_tube hρ hψ hq hql hsub hcore
  have hj := isOpenEmbedding_axisTube.injective
  have hjl := isLocalDiffeomorph_axisTube
  have hφ0 : ∀ z z', q (z', 0) = axisTube (ψ (z, 0)) → φ (ψ (z, 0)) = (z' ^ a, 0) :=
    fun z z' e => (φ.symm_apply_eq.1 (hj (by
      rw [hφ _ (by simp), ← e, smul_zero, turn_apply]
      rcases ha with rfl | rfl <;> simp))).symm
  refine ⟨φ, hφ1, ?_, fun z => ?_⟩
  · refine Subset.antisymm (range_subset_iff.2 fun z => ?_) (range_subset_iff.2 fun z' => ?_)
    · obtain ⟨z', hz'⟩ := hcore.ge ⟨z, rfl⟩
      exact ⟨z' ^ a, (hφ0 z z' hz').symm⟩
    · obtain ⟨z, hz⟩ := hcore.le ⟨z' ^ a, rfl⟩
      refine ⟨z, (hφ0 z _ hz.symm).trans (Prod.ext ?_ rfl)⟩
      rcases ha with rfl | rfl <;> simp
  · obtain ⟨z', hz'⟩ := hcore.ge ⟨z, rfl⟩
    have hscale : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
        (Prod.map id fun w : ℂ => (2 : ℝ) • w) (z' ^ a, (0 : ℂ)) :=
      ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph _).prodMap
        ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ)
          (Units.mk0 (2 : ℝ) two_ne_zero)).toDiffeomorph.isLocalDiffeomorph 0)
    have hin : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
        (fun p => q (turn ha b c (p.1, (2 : ℝ) • p.2))) (z' ^ a, (0 : ℂ)) :=
      (hscale.comp (K := (𝓡 1).prod 𝓘(ℝ, ℂ)) (P := Circle × ℂ)
        ((turn ha b c).isLocalDiffeomorph _)).comp (K := 𝓡 3) (P := E3) (hql _)
    have hsymm : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ φ.symm
        (z' ^ a, (0 : ℂ)) := by
      refine (hjl _).of_comp φ.symm.continuous.continuousAt (hin.congr_of_eventuallyEq ?_)
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds
        (show ‖((z' ^ a, 0) : Circle × ℂ).2‖ < 1 / 2 by simp)] with p hp
      exact hφ p (le_of_lt hp)
    rw [← φ.symm_apply_eq.2 (hφ0 z z' hz').symm]
    exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq hsymm
      ((Diffeomorph.refl _ (Circle × ℂ) ∞).isLocalDiffeomorph _) (.of_forall φ.apply_symm_apply)

end Canon.CoreStraightening

end
