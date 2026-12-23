/-
The outside of a solid torus about a coordinate circle of the 3-sphere.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.RigidityTubeFit
import Canon.Lemmas.Manifold3.SeifertIsotopy.Annulus.Absorb
import Canon.FurtherTheorems.GraphKnot.Proofs.StandardPair

/-!
# Solid tori about a coordinate circle

The outside of a solid torus about the circle `z₁ = 0` of the 3-sphere, with no smoothness asked of
it, is the standard solid torus about the circle `z₂ = 0`.

## Main results

* `FurtherTheorems.GraphKnot.exists_homeomorph_solidTorus`
-/

noncomputable section

open Set Topology Metric Function
open Canon Canon.SphereThree

namespace FurtherTheorems.GraphKnot

/-- The open unit solid torus without a closed solid torus about its core is connected. -/
theorem isPreconnected_diff_image {h : Circle × ℂ → Circle × ℂ} (hh : IsOpenEmbedding h)
    (hsub : ∀ p, ‖(h p).2‖ < 1) :
    IsPreconnected ({x | ‖x.2‖ < 1} \ h '' {p | ‖p.2‖ ≤ 1}) := by
  let D : Set (Circle × ℂ) := {x | ‖x.2‖ < 1}
  have hD : IsOpen D := isOpen_lt (by fun_prop) continuous_const
  have : PreconnectedSpace Circle :=
    (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
  have : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.1 (by
    rw [show D = univ ×ˢ ball 0 1 by ext x; simp [D]]
    exact isPreconnected_univ.prod (convex_ball (0 : ℂ) 1).isPreconnected)
  let k : Circle × ℂ → D := fun p => ⟨h p, hsub p⟩
  have hk : IsOpenEmbedding k :=
    (IsOpenEmbedding.of_comp_iff k hD.isOpenEmbedding_subtypeVal).1 hh
  let τ : SolidTorus → D := fun q => k (q.1, q.2)
  have hτ : IsTube τ := ⟨k, hk, fun _ => rfl⟩
  convert (Manifold3.CoreExterior.isPreconnected_compl_range hτ).image Subtype.val
    continuous_subtype_val.continuousOn using 1
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    rintro ⟨q, hq⟩
    exact hx' ⟨(q.1, q.2), mem_closedBall_zero_iff.1 q.2.2, congrArg Subtype.val hq⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, ?_⟩
    rintro ⟨p, hp, hpy⟩
    exact hy ⟨(p.1, ⟨p.2, mem_closedBall_zero_iff.2 hp⟩), Subtype.ext hpy⟩

/-- The unit solid torus without an open solid torus about its core is a product. -/
theorem exists_product_range {h : Circle × ℂ → Circle × ℂ} (hh : IsOpenEmbedding h)
    (hcore : range (fun z => h (z, 0)) = range fun z : Circle => (z, (0 : ℂ)))
    (hsub : ∀ p, ‖(h p).2‖ < 1) :
    ∃ Ψ : Torus × unitInterval → Circle × ℂ, IsEmbedding Ψ ∧
      (∀ t s, ‖(Ψ (t, s)).2‖ < 1 ↔ s ≠ 0) ∧
      range Ψ = {x | ‖x.2‖ ≤ 1} \ h '' {p | ‖p.2‖ < 1} := by
  obtain ⟨Ψ, hΨ, h0, h1, hin, hout⟩ :=
    Manifold3.SeifertIsotopy.exists_product_solidTorus hh hcore hsub
  have h0' (t) : ‖(Ψ (t, 0)).2‖ = 1 := by
    obtain ⟨u, hu⟩ := h0.subset (mem_range_self t)
    rw [← hu]
    exact Circle.norm_coe u.2
  have hlt (t s) : ‖(Ψ (t, s)).2‖ < 1 ↔ s ≠ 0 :=
    ⟨fun hs h => hs.ne (h ▸ h0' t), hin t s⟩
  refine ⟨Ψ, hΨ, hlt, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨t, s⟩, rfl⟩
    refine ⟨?_, fun ⟨p, hp, hpΨ⟩ => hout (t, s) p hp hpΨ.symm⟩
    rcases eq_or_ne s 0 with rfl | hs
    · exact (h0' t).le
    · exact (hin t s hs).le
  · -- the levels strictly between the ends are open
    let j : Torus × Ioo (0 : ℝ) 1 → Torus × unitInterval := fun q =>
      (q.1, ⟨q.2, q.2.2.1.le, q.2.2.2.le⟩)
    have hj : Continuous (Ψ ∘ j) := hΨ.continuous.comp (by fun_prop)
    have hji : Injective (Ψ ∘ j) := hΨ.injective.comp fun q q' hq => by
      simp only [j, Prod.mk.injEq] at hq
      exact Prod.ext hq.1 (Subtype.ext (congrArg (fun s : unitInterval => (s : ℝ)) hq.2))
    have hu : IsOpenEmbedding fun q : Torus × Ioo (0 : ℝ) 1 =>
        Manifold3.TubeTorus.unpolar (q.1, (q.2 : ℝ)) :=
      Manifold3.TubeTorus.isOpenEmbedding_unpolar.comp
        (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
    have hS : IsOpen (range (Ψ ∘ j)) := (Brouwer.isOpenMap_of_continuous_of_injective
      (E := EuclideanSpace ℝ (Fin 3)) (F := EuclideanSpace ℝ (Fin 3)) rfl continuous_id
      injective_id (fun q => by
        have : Nonempty (Torus × Ioo (0 : ℝ) 1) := ⟨q⟩
        obtain ⟨φ, hφ⟩ := TopManifold.SolidTorusGluing.exists_chart_circle_prod_complex
          (Manifold3.TubeTorus.unpolar (q.1, (q.2 : ℝ)))
        exact ⟨(hu.toOpenPartialHomeomorph _).trans φ, trivial, hφ⟩)
      TopManifold.SolidTorusGluing.exists_chart_circle_prod_complex hj hji).isOpen_range
    have hmem (t : Torus) (s : unitInterval) : Ψ (t, s) ∈ range (Ψ ∘ j) ∨ s = 0 ∨ s = 1 := by
      by_cases h0 : s = 0
      · exact Or.inr (Or.inl h0)
      by_cases h1 : s = 1
      · exact Or.inr (Or.inr h1)
      exact Or.inl ⟨(t, ⟨s, unitInterval.pos_iff_ne_zero.2 h0,
        unitInterval.lt_one_iff_ne_one.2 h1⟩), rfl⟩
    have hne : (({x | ‖x.2‖ < 1} \ h '' {p | ‖p.2‖ ≤ 1}) ∩ range (Ψ ∘ j)).Nonempty := by
      let s : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
      refine ⟨Ψ (j (1, s)), ⟨hin _ _ fun h => ?_, ?_⟩, _, rfl⟩
      · exact s.2.1.ne' (congrArg (fun s : unitInterval => (s : ℝ)) h)
      · rintro ⟨p, hp, hpΨ⟩
        rcases (show ‖p.2‖ ≤ 1 from hp).lt_or_eq with hlt | heq
        · exact hout _ p hlt hpΨ.symm
        · obtain ⟨t, ht⟩ := h1.ge ⟨(p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 heq⟩), rfl⟩
          exact s.2.2.ne (congrArg (fun q : Torus × unitInterval => (q.2 : ℝ))
            (hΨ.injective (ht.trans hpΨ))).symm
    -- they are closed in the open solid torus without the inner one
    have hsubs := Manifold3.CoreExterior.subset_of_meets hS (isCompact_range hΨ.continuous).isClosed
      (range_comp_subset_range j Ψ) (isPreconnected_diff_image hh hsub) (by
        refine disjoint_left.2 ?_
        rintro _ ⟨hx, hx'⟩ ⟨⟨⟨t, s⟩, rfl⟩, hs⟩
        rcases (hmem t s).resolve_left hs with rfl | rfl
        · exact (h0' t).not_lt hx
        · obtain ⟨u, hu⟩ := h1.subset (mem_range_self t)
          exact hx' ⟨_, (Circle.norm_coe u.2).le, hu⟩) hne
    rintro x ⟨hx, hx'⟩
    rcases (show ‖x.2‖ ≤ 1 from hx).lt_or_eq with hlt | heq
    · by_cases hx1 : x ∈ h '' {p | ‖p.2‖ ≤ 1}
      · obtain ⟨p, hp, rfl⟩ := hx1
        obtain ⟨t, ht⟩ := h1.ge ⟨(p.1, ⟨p.2, mem_sphere_zero_iff_norm.2
          (le_antisymm hp (not_lt.1 fun h => hx' ⟨p, h, rfl⟩))⟩), rfl⟩
        exact ⟨_, ht⟩
      · exact range_comp_subset_range j Ψ (hsubs ⟨hlt, hx1⟩)
    · obtain ⟨t, ht⟩ := h0.ge ⟨(x.1, ⟨x.2, mem_sphere_zero_iff_norm.2 heq⟩), rfl⟩
      exact ⟨_, ht⟩

/-- A radial embedding of the plane into a small disc, with the image of the unit disc. -/
theorem exists_isOpenEmbedding_disc {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : ℂ → ℂ, IsOpenEmbedding b ∧ (∀ w, ‖b w‖ < δ) ∧ b 0 = 0 ∧
      ∃ c > 0, b '' ball 0 1 = ball 0 c := by
  have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  let b : ℂ → ℂ := fun w => (δ : ℂ) * (Homeomorph.unitBall w : ℂ)
  have hb (w) : ‖b w‖ = δ * (‖w‖ / √(1 + ‖w‖ ^ 2)) := by
    show ‖(δ : ℂ) * ((√(1 + ‖w‖ ^ 2))⁻¹ • w)‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le, norm_smul, norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_eq_div]
  have hb1 (w) : ‖b w‖ < δ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.1 (Homeomorph.unitBall w).2)
  have hlt (w) : ‖b w‖ < δ / √2 ↔ ‖w‖ < 1 := by
    rw [hb, div_eq_mul_inv δ, mul_lt_mul_iff_right₀ hδ, ← one_div, div_lt_div_iff₀
      (Real.sqrt_pos.2 (by positivity)) (by positivity), one_mul, Real.lt_sqrt (by positivity),
      mul_pow, Real.sq_sqrt zero_le_two, ← sq_lt_one_iff₀ (norm_nonneg w)]
    constructor <;> intro h <;> linarith
  refine ⟨b, (Homeomorph.mulLeft₀ (δ : ℂ) hδ').isOpenEmbedding.comp
    (isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding), hb1,
    norm_eq_zero.1 (by simp [hb]), δ / √2, by positivity, Subset.antisymm ?_ fun v hv => ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact mem_ball_zero_iff.2 ((hlt w).2 (mem_ball_zero_iff.1 hw))
  · have hv1 : ‖(δ : ℂ)⁻¹ * v‖ < 1 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hδ.le, inv_mul_lt_one₀ hδ]
      exact (mem_ball_zero_iff.1 hv).trans_le (div_le_self hδ.le Real.one_lt_sqrt_two.le)
    have hbv : b (Homeomorph.unitBall.symm ⟨_, mem_ball_zero_iff.2 hv1⟩) = v := by
      simp only [b, Homeomorph.apply_symm_apply, mul_inv_cancel_left₀ hδ']
    exact ⟨_, mem_ball_zero_iff.2 ((hlt _).1 (by rw [hbv]; exact mem_ball_zero_iff.1 hv)), hbv⟩

/-- The outside of a solid torus about the core of a larger one is the outside of the larger one,
by a homeomorphism that is the identity away from the range of the larger one. -/
theorem exists_homeomorph_compl {f s : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f)
    (hs : IsOpenEmbedding s) (hcore : (range fun z => f (z, 0)) = range fun z => s (z, 0))
    (hfs : ∀ p, f p ∈ s '' {p | ‖p.2‖ < 1}) :
    ∃ H : ↥(f '' {p | ‖p.2‖ < 1})ᶜ ≃ₜ ↥(s '' {p | ‖p.2‖ < 1})ᶜ,
      ∀ x : ↥(f '' {p | ‖p.2‖ < 1})ᶜ, (x : SphereThree) ∉ range s → (H x : SphereThree) = x := by
  choose h hh1 hh using hfs
  have hho : IsOpenEmbedding h :=
    (IsOpenEmbedding.of_comp_iff h hs).1 ((funext hh : s ∘ h = f) ▸ hf)
  have hhcore : range (fun z => h (z, 0)) = range fun z : Circle => (z, (0 : ℂ)) := by
    refine hs.injective.image_injective ?_
    rw [← range_comp, ← range_comp]
    simpa only [comp_def, hh] using hcore
  have hfh (A : Set (Circle × ℂ)) : f '' A = s '' (h '' A) := by
    rw [← image_comp, (funext hh : s ∘ h = f)]
  obtain ⟨Ψ, hΨ, hΨ1, hΨr⟩ := exists_product_range hho hhcore hh1
  have hΨ0 (t) : 1 ≤ ‖(Ψ (t, 0)).2‖ := not_lt.1 fun h => (hΨ1 t 0).1 h rfl
  have hΨ0' (t) : ‖(Ψ (t, 0)).2‖ = 1 := (hΨr.subset (mem_range_self _)).1.antisymm (hΨ0 t)
  let Y : Set SphereThree := (f '' {p | ‖p.2‖ < 1})ᶜ
  have hY : IsClosed Y := (hf.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY.isCompact
  have hYs {x : Circle × ℂ} : s x ∈ Y ↔ x ∉ h '' {p | ‖p.2‖ < 1} := by
    rw [mem_compl_iff, hfh, hs.injective.mem_set_image]
  have hYs1 {x : Circle × ℂ} (hx : 1 ≤ ‖x.2‖) : s x ∈ Y := hYs.2 fun ⟨p, _, hp⟩ =>
    (hp ▸ hx).not_gt (hh1 p)
  let B : Set Y := {y | (y : SphereThree) ∉ s '' {p | ‖p.2‖ < 1}}
  have hsB {x : Circle × ℂ} (hx : s x ∈ Y) : (⟨s x, hx⟩ : Y) ∈ B ↔ 1 ≤ ‖x.2‖ :=
    (not_congr (hs.injective.mem_set_image (s := {p | ‖p.2‖ < 1}))).trans (not_lt (a := ‖x.2‖))
  -- the product between the solid tori, and a collar outside
  let F : Torus × unitInterval → Y := fun q => ⟨s (Ψ q), hYs.2 (hΨr.subset (mem_range_self q)).2⟩
  have hF : IsEmbedding F := (hs.isEmbedding.comp hΨ).codRestrict _ _
  have he1 (q : Torus × unitInterval) :
      ‖(1 + (q.2 : ℝ)) • (Ψ (q.1, 0)).2‖ = 1 + q.2 := by
    rw [norm_smul, hΨ0', mul_one, Real.norm_of_nonneg (by linarith [q.2.2.1])]
  let e : Torus × unitInterval → Y := fun q =>
    ⟨s ((Ψ (q.1, 0)).1, (1 + (q.2 : ℝ)) • (Ψ (q.1, 0)).2), hYs1 (by
      rw [he1]; linarith [q.2.2.1])⟩
  have he : IsEmbedding e := by
    refine (Continuous.isClosedEmbedding (Continuous.subtype_mk (hs.continuous.comp ?_) _)
      fun q q' hq => ?_).isEmbedding
    · have := hΨ.continuous
      fun_prop
    · have h1 := hs.injective (congrArg Subtype.val hq)
      have h2 : q.2 = q'.2 := Subtype.ext (by
        have := congrArg (fun x : Circle × ℂ => ‖x.2‖) h1
        simp only [he1] at this
        linarith)
      simp only [Prod.mk.injEq, h2] at h1
      have h3 := smul_right_injective ℂ (show 1 + (q'.2 : ℝ) ≠ 0 by
        have := q'.2.2.1
        positivity) h1.2
      have h4 := hΨ.injective (Prod.ext h1.1 h3 : Ψ (q.1, 0) = Ψ (q'.1, 0))
      exact Prod.ext (congrArg Prod.fst h4 :) h2
  obtain ⟨H, -, -, hH⟩ := Manifold3.SeifertIsotopy.exists_absorb (B := B)
    (((hs.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).preimage
      continuous_subtype_val).isClosed_compl) hF (eq_univ_of_forall fun y => by
        by_cases hy : (y : SphereThree) ∈ s '' {p | ‖p.2‖ < 1}
        · obtain ⟨x, hx, hxy⟩ := hy
          obtain ⟨q, hq⟩ := hΨr.ge ⟨(show ‖x.2‖ < 1 from hx).le, hYs.1 (hxy ▸ y.2)⟩
          exact Or.inl ⟨q, Subtype.ext (by rw [← hxy, ← hq])⟩
        · exact Or.inr hy) (fun t u => by
        rw [hsB, ← not_lt, hΨ1, not_not]) he (fun t => Subtype.ext (by simp [e, F]))
    (range_subset_iff.2 fun q => (hsB _).2 (by rw [he1]; linarith [q.2.2.1]))
    (O := Subtype.val ⁻¹' (s '' {p | ‖p.2‖ < 2}))
    ((hs.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).preimage continuous_subtype_val)
    (fun t u hu => ⟨_, by
      show ‖_‖ < 2
      rw [he1 (t, u)]
      linarith [lt_of_le_of_ne u.2.2 fun h => hu (Subtype.ext h)], rfl⟩) (by
      rintro ⟨_, hy⟩ ⟨⟨x, hx, rfl⟩, hx'⟩
      have hx1 := (hsB hy).1 hx'
      have hx0 : ‖x.2‖ ≠ 0 := (zero_lt_one.trans_le hx1).ne'
      have hu : ‖‖x.2‖⁻¹ • x.2‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0]
      obtain ⟨⟨t, u⟩, htu⟩ : (x.1, ‖x.2‖⁻¹ • x.2) ∈ range Ψ := hΨr.ge ⟨hu.le, fun ⟨p, _, hp⟩ =>
        (hh1 p).ne ((congrArg (fun x : Circle × ℂ => ‖x.2‖) hp).trans hu)⟩
      obtain rfl : u = 0 := not_not.1 fun h => ((hΨ1 t u).2 h).ne (by rw [htu]; exact hu)
      refine ⟨(t, ⟨‖x.2‖ - 1, by linarith, by linarith [show ‖x.2‖ < 2 from hx]⟩),
        Subtype.ext (congrArg s ?_)⟩
      simp [htu, hx0])
  refine ⟨H.trans
    { toFun := fun y => ⟨y.1, y.2⟩
      invFun := fun y => ⟨⟨y, fun h => y.2 (by
        obtain ⟨p, -, hp⟩ := h
        exact ⟨h p, hh1 p, (hh p).trans hp⟩)⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun x hx => congrArg Subtype.val (hH x ?_ ?_)⟩
  · rintro ⟨q, rfl⟩
    exact hx (mem_range_self _)
  · rintro ⟨q, rfl⟩
    exact hx (mem_range_self _)

/-- **The outside of a solid torus about an axis.**  Away from the solid torus, it is the standard
solid torus about the other axis. -/
theorem exists_homeomorph_solidTorus {s : Circle × ℂ → SphereThree} (hs : IsOpenEmbedding s)
    (hcore : (range fun z => s (z, 0)) = {y | firstCoord y = 0}) :
    ∃ (r : ℝ) (Θ : ↥(s '' {p | ‖p.2‖ < 1})ᶜ ≃ₜ SolidTorus), 0 < r ∧
      ∀ x : ↥(s '' {p | ‖p.2‖ < 1})ᶜ, (x : SphereThree) ∉ range s →
        (x : SphereThree) = sphereTube ((Θ x).1, r * ((Θ x).2 : ℂ)) := by
  have hsw : (range fun z => sphereSwap (sphereTube (z, 0))) = {y | firstCoord y = 0} := by
    rw [show (fun z => sphereSwap (sphereTube (z, 0))) =
      sphereSwap ∘ fun z => sphereTube (z, 0) from rfl, range_comp, range_sphereTube_zero]
    exact sphereSwap.image_eq_preimage_symm _
  -- a thin standard solid torus about the axis
  obtain ⟨δ, hδ, hδs⟩ : ∃ δ > 0, ∀ p : Circle × ℂ, ‖p.2‖ < δ →
      sphereSwap (sphereTube p) ∈ s '' {p | ‖p.2‖ < 1} := by
    have hO : IsOpen ((sphereSwap ∘ sphereTube) ⁻¹' (s '' {p | ‖p.2‖ < 1})) :=
      (hs.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).preimage
        (sphereSwap.continuous.comp isOpenEmbedding_sphereTube.continuous)
    obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
      (isCompact_singleton (x := (0 : ℂ))) hO (by
        rintro ⟨z, y⟩ ⟨-, rfl : y = 0⟩
        obtain ⟨z', hz'⟩ := hcore.ge (hsw.subset ⟨z, rfl⟩)
        exact ⟨(z', 0), by simp, hz'⟩)
    obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.1 hv _ (hv0 rfl)
    exact ⟨δ, hδ, fun p hp => huv ⟨hu (mem_univ _), hδv (mem_ball_zero_iff.2 hp)⟩⟩
  obtain ⟨b, hb, hbδ, hb0, c, hc, hbc⟩ := exists_isOpenEmbedding_disc hδ
  let f : Circle × ℂ → SphereThree := fun p => sphereSwap (sphereTube (p.1, b p.2))
  have hf : IsOpenEmbedding f := sphereSwap.isOpenEmbedding.comp
    (isOpenEmbedding_sphereTube.comp (IsOpenEmbedding.id.prodMap hb))
  obtain ⟨H, hH⟩ := exists_homeomorph_compl hf hs (by
    simp only [f, hb0, hsw, hcore]) fun p => hδs _ (hbδ _)
  -- its outside is the standard solid torus about the other axis
  let G : SolidTorus → SphereThree := fun q => sphereTube (q.1, (c⁻¹ : ℝ) * (q.2 : ℂ))
  have hG : IsEmbedding G := isOpenEmbedding_sphereTube.isEmbedding.comp
    (IsEmbedding.id.prodMap ((Homeomorph.mulLeft₀ ((c⁻¹ : ℝ) : ℂ) (by
      exact_mod_cast (inv_pos.2 hc).ne')).isEmbedding.comp .subtypeVal))
  have hGr : (f '' {p | ‖p.2‖ < 1})ᶜ = range G := by
    ext x
    have hf_iff : x ∈ f '' {p | ‖p.2‖ < 1} ↔ ‖firstCoord x‖ < c * ‖secondCoord x‖ := by
      constructor
      · rintro ⟨p, hp, rfl⟩
        have h1 := norm_secondCoord_sphereTube (p.1, b p.2)
        have h2 := norm_pos_iff.2 (firstCoord_sphereTube_ne_zero (p.1, b p.2))
        have h3 := mem_ball_zero_iff.1 (hbc.subset ⟨p.2, mem_ball_zero_iff.2 hp, rfl⟩)
        show ‖secondCoord (sphereTube (p.1, b p.2))‖ <
          c * ‖firstCoord (sphereTube (p.1, b p.2))‖
        rw [h1]
        exact mul_lt_mul_of_pos_right h3 h2
      · intro hx
        obtain ⟨u, v, hp⟩ := exists_sphereTube_eq (x := sphereSwap x) fun h => by
          rw [show secondCoord x = 0 from h, norm_zero, mul_zero] at hx
          exact (norm_nonneg _).not_gt hx
        have h1 : ‖firstCoord x‖ = ‖v‖ * ‖secondCoord x‖ := by
          have := norm_secondCoord_sphereTube (u, v)
          rwa [hp] at this
        rw [h1] at hx
        obtain ⟨w, hw, rfl⟩ := hbc.ge
          (mem_ball_zero_iff.2 (lt_of_mul_lt_mul_right hx (norm_nonneg _)))
        exact ⟨(u, w), mem_ball_zero_iff.1 hw, by
          simp only [f, hp]
          exact sphereSwap.symm_apply_apply x⟩
    rw [mem_compl_iff, hf_iff, not_lt]
    constructor
    · intro hx
      obtain ⟨u, v, rfl⟩ := exists_sphereTube_eq (x := x) fun h => by
        have h1 := norm_sq_firstCoord_add x
        rw [h, norm_zero] at hx
        have h2 : secondCoord x = 0 := norm_eq_zero.1 (le_antisymm
          (nonpos_of_mul_nonpos_right hx hc) (norm_nonneg _))
        simp [h, h2] at h1
      rw [norm_secondCoord_sphereTube, ← mul_assoc] at hx
      refine ⟨(u, ⟨c * v, ?_⟩), ?_⟩
      · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
        exact le_of_mul_le_mul_right (hx.trans_eq (one_mul _).symm) (norm_pos_iff.2
          (firstCoord_sphereTube_ne_zero _))
      · simp [G, hc.ne']
    · rintro ⟨q, rfl⟩
      have h2 : ‖(q.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 q.2.2
      simp only [G, norm_secondCoord_sphereTube, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_pos.2 hc).le, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) h2
  refine ⟨c⁻¹, H.symm.trans ((Homeomorph.setCongr hGr).trans hG.toHomeomorph.symm), inv_pos.2 hc,
    fun x hx => ?_⟩
  have h1 : G (hG.toHomeomorph.symm (Homeomorph.setCongr hGr (H.symm x))) = H.symm x :=
    congrArg Subtype.val (hG.toHomeomorph.apply_symm_apply (Homeomorph.setCongr hGr (H.symm x)))
  refine Eq.trans ?_ h1.symm
  -- the homeomorphism is the identity away from the solid torus
  have hx' : (x : SphereThree) ∈ (f '' {p | ‖p.2‖ < 1})ᶜ := fun ⟨p, _, hp⟩ => hx (by
    obtain ⟨q, -, hq⟩ := hδs (p.1, b p.2) (hbδ p.2)
    exact ⟨q, hq.trans hp⟩)
  have h2 : H ⟨x, hx'⟩ = x := Subtype.ext (hH ⟨x, hx'⟩ hx)
  rw [← h2, H.symm_apply_apply, h2]

end FurtherTheorems.GraphKnot
