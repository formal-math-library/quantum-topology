/-
A bicollared torus inside an open solid torus, around its core, bounds a tube with that core.
-/
import Canon.Bridge.Proofs.Manifold3.TubeTorus.SolidTorus
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.NestedTubes
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain

/-!
# A torus around the core bounds a tube with that core

Between the solid torus bounded by a torus around the core and a thin tube of the core there is a
product, so the solid torus is a tube of the core.

## Main results

* `Manifold3.TubeTorus.exists_tube_core`
-/

noncomputable section

open Set Metric Topology Function Filter Canon
open scoped unitInterval Manifold

namespace Manifold3.TubeTorus

open Manifold.CollaredDisc (direction coe_direction contMDiffOn_direction)

/-- The circle times the plane is locally the line times the plane. -/
theorem isLocalHomeomorph_exp_prod :
    IsLocalHomeomorph (Prod.map Circle.exp (id : ℂ → ℂ)) := by
  intro p
  obtain ⟨c, hc, hce⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph p.1
  exact ⟨c.prod (OpenPartialHomeomorph.refl ℂ), ⟨hc, mem_univ _⟩,
    funext fun x => Prod.ext (congrFun hce x.1) rfl⟩

/-- An injective continuous map of the circle times the plane into itself is an open map. -/
theorem isOpenMap_of_injective {f : Circle × ℂ → Circle × ℂ} (hf : Continuous f)
    (hinj : Injective f) : IsOpenMap f := by
  intro U hU
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  set j : ℝ × ℂ → Circle × ℂ := Prod.map Circle.exp id
  obtain ⟨v, rfl⟩ : ∃ v, j v = p :=
    ⟨(Complex.arg p.1, p.2), Prod.ext (Circle.exp_arg _) rfl⟩
  obtain ⟨c, hv, hc⟩ := isLocalHomeomorph_exp_prod v
  set W := c.source ∩ j ⁻¹' U
  have hW : IsOpen W := c.open_source.inter (hU.preimage isLocalHomeomorph_exp_prod.continuous)
  have hopen := isOpen_image_of_injOn_of_chartedSpace (n := 3) (M := SphereThree)
    (V := ℝ × ℂ) (by simp [Complex.finrank_real_complex]) hW
    (f := standardTubeMap ∘ f ∘ j)
    (isOpenEmbedding_standardTubeMap.continuous.comp
      (hf.comp isLocalHomeomorph_exp_prod.continuous)).continuousOn (by
      intro a ha b hb hab
      refine c.injOn ha.1 hb.1 ?_
      rw [← hc]
      exact hinj (isOpenEmbedding_standardTubeMap.injective hab))
  refine ⟨f '' (j '' W), image_mono (image_subset_iff.2 fun x hx => hx.2), ?_,
    _, ⟨v, ⟨hv, hp⟩, rfl⟩, rfl⟩
  have := hopen.preimage isOpenEmbedding_standardTubeMap.continuous
  rwa [image_comp, isOpenEmbedding_standardTubeMap.injective.preimage_image, image_comp] at this

/-- In the open solid torus, the inside of a bicollared torus around the core is a tube whose
core is the core, point by point. -/
theorem exists_tube_core_model {e : Torus × ℝ → Circle × ℂ} {V : Set (Circle × ℂ)}
    (he : IsOpenEmbedding e) (h0 : ∀ p, (e p).2 ≠ 0) (hV : IsCompact V) (hVc : IsPreconnected V)
    (hcore : univ ×ˢ {0} ⊆ interior V) (hside : ∀ p, e p ∈ V ↔ 0 ≤ p.2)
    (hfr : frontier V = range fun x => e (x, 0)) :
    ∃ f : Circle × ℂ → Circle × ℂ, IsOpenEmbedding f ∧ f '' (univ ×ˢ closedBall 0 1) = V ∧
      ∀ z, f (z, 0) = (z, 0) := by
  classical
  obtain ⟨F, hF, hFV, hFfr, ι₀, hι₀, hπ⟩ := exists_solidTorus_carried he h0 hV hVc hcore hside hfr
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : ℂ))) isOpen_interior hcore
  obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  set ρ := δ / 2 with hρdef
  have hρ : 0 < ρ := half_pos hδ
  have hρi : ∀ p : Circle × ℂ, ‖p.2‖ ≤ ρ → p ∈ interior V := fun p hp =>
    huv ⟨hu (mem_univ _), hδv (mem_ball_zero_iff.2 (hp.trans_lt (half_lt_self hδ)))⟩
  let s : Circle × ℂ → Circle × ℂ := fun p => (p.1, ρ • p.2)
  have hs : IsOpenEmbedding s :=
    IsOpenEmbedding.id.prodMap (Homeomorph.smulOfNeZero ρ hρ.ne').isOpenEmbedding
  have hnorm : ∀ w : ℂ, ‖ρ • w‖ = ρ * ‖w‖ := fun w => by
    rw [norm_smul, Real.norm_of_nonneg hρ.le]
  have hSi := isOpenEmbedding_standardTubeMap.injective
  have hball : interior V ⊆ F '' (univ ×ˢ ball 0 1) := fun x hx => by
    obtain ⟨w, ⟨-, hw⟩, rfl⟩ := hFV.superset (interior_subset hx)
    refine ⟨w, ⟨mem_univ _, mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 hw).lt_of_ne fun h => ?_)⟩, rfl⟩
    have hm : F w ∈ frontier V :=
      hFfr ▸ mem_image_of_mem F ⟨mem_univ w.1, mem_sphere_zero_iff_norm.2 h⟩
    exact hm.2 hx
  obtain ⟨k, hk, hk0, hk1, hkr⟩ := exists_product_of_bijective_nested Smoothing.handleStraightens
    (isOpenEmbedding_standardTubeMap.comp hF) (isOpenEmbedding_standardTubeMap.comp hs)
    (by
      rw [image_comp standardTubeMap F, image_comp standardTubeMap s]
      refine image_mono (Subset.trans ?_ hball)
      rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
      refine hρi _ ?_
      show ‖ρ • p.2‖ ≤ ρ
      rw [hnorm]
      exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.1 hp))
    (C := F ⁻¹' (univ ×ˢ {0})) (by
      rw [image_comp standardTubeMap s, preimage_comp, hSi.preimage_image]
      congr 1
      ext ⟨z, w⟩
      constructor
      · rintro ⟨p, ⟨-, hp⟩, hpe⟩
        rw [← hpe]
        exact ⟨mem_univ _, show ρ • p.2 = 0 by rw [show p.2 = 0 from hp, smul_zero]⟩
      · rintro ⟨-, hw⟩
        exact ⟨(z, 0), ⟨mem_univ _, rfl⟩,
          Prod.ext rfl (by rw [show w = 0 from hw]; exact smul_zero ρ)⟩)
    ι₀ hι₀ hπ
  rw [image_comp standardTubeMap F, hFV, image_comp standardTubeMap s,
    ← image_sdiff hSi] at hkr
  have hkS : ∀ x, ∃ y, standardTubeMap y = k x := fun x => by
    obtain ⟨y, -, hy⟩ := hkr.subset (mem_range_self x)
    exact ⟨y, hy⟩
  choose m hm using hkS
  have hmc : Continuous m := by
    rw [isOpenEmbedding_standardTubeMap.isEmbedding.continuous_iff,
      show standardTubeMap ∘ m = k from funext hm]
    exact hk.continuous
  have hminj : Injective m := fun a b h => hk.injective (by rw [← hm a, ← hm b, h])
  have hm0 : ∀ x : Torus, m (x, 0) = F (x.1, (x.2 : ℂ)) := fun x => hSi (by
    rw [hm, hk0]; rfl)
  have hm1 : ∀ x, ‖(m (x, 1)).2‖ = ρ := fun x => by
    obtain ⟨p, ⟨-, hp⟩, hpe⟩ := hk1 x
    rw [← hm] at hpe
    rw [← hSi hpe]
    show ‖ρ • p.2‖ = ρ
    rw [hnorm, mem_sphere_zero_iff_norm.1 hp, mul_one]
  have hrange : range m = V \ {p | ‖p.2‖ < ρ} := by
    have h : standardTubeMap '' range m =
        standardTubeMap '' (V \ s '' (univ ×ˢ ball 0 1)) := by
      rw [← range_comp, show standardTubeMap ∘ m = k from funext hm, hkr]
    rw [hSi.image_injective h]
    congr 1
    ext ⟨z, w⟩
    constructor
    · rintro ⟨p, ⟨-, hp⟩, hpe⟩
      rw [← hpe]
      show ‖ρ • p.2‖ < ρ
      rw [hnorm]
      exact mul_lt_of_lt_one_right hρ (mem_ball_zero_iff.1 hp)
    · intro (hw : ‖w‖ < ρ)
      refine ⟨(z, ρ⁻¹ • w), ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩, Prod.ext rfl ?_⟩
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le]
        exact (inv_mul_lt_iff₀ hρ).2 (by simpa using hw)
      · exact smul_inv_smul₀ hρ.ne' w
  have hdir : ∀ {w : ℂ}, w ≠ 0 → w = ‖w‖ • (direction w : ℂ) := fun {w} hw => by
    rw [coe_direction hw, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_smul]
  have hdirc : ContinuousOn direction {w : ℂ | w ≠ 0} := contMDiffOn_direction.continuousOn
  -- the end on the thin tube is all of its boundary
  let ψ₀ : Torus → Torus := fun x => ((m (x, 1)).1, direction (m (x, 1)).2)
  have hne1 : ∀ x, (m (x, 1)).2 ≠ 0 := fun x => norm_ne_zero_iff.1 ((hm1 x).trans_ne hρ.ne')
  have hψ₀ : ∀ x, m (x, 1) = ((ψ₀ x).1, ρ • ((ψ₀ x).2 : ℂ)) := fun x =>
    Prod.ext rfl ((hdir (hne1 x)).trans (by rw [hm1]))
  have hψc : Continuous ψ₀ := (by fun_prop : Continuous fun x : Torus => (m (x, 1)).1).prodMk
    (hdirc.comp_continuous (by fun_prop) hne1)
  have hψbij : Bijective ψ₀ := by
    refine ⟨fun a b hab => ?_, fun q => ?_⟩
    · exact congrArg Prod.fst (hminj ((hψ₀ a).trans ((by rw [hab]) : _ = _) |>.trans (hψ₀ b).symm))
    set P : Circle × ℂ := (q.1, ρ • (q.2 : ℂ)) with hP
    have hPn : ‖P.2‖ = ρ := by
      show ‖ρ • (q.2 : ℂ)‖ = ρ
      rw [hnorm, Circle.norm_coe, mul_one]
    have hPi : P ∈ interior V := hρi P hPn.le
    obtain ⟨⟨x, t⟩, hxt⟩ : P ∈ range m := hrange.symm ▸
      ⟨interior_subset hPi, show ¬ ‖P.2‖ < ρ from hPn.not_lt⟩
    by_cases ht1 : t = 1
    · subst ht1
      refine ⟨x, ?_⟩
      have h := (hψ₀ x).symm.trans hxt
      refine Prod.ext (congrArg Prod.fst h :) (Circle.ext ?_)
      exact smul_right_injective ℂ hρ.ne' (congrArg Prod.snd h :)
    exfalso
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [hm0] at hxt
      have hf : P ∈ frontier V := hFfr ▸ hxt ▸ mem_image_of_mem F
        ⟨mem_univ _, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩
      exact hf.2 hPi
    obtain ⟨⟨a, r⟩, hv₀⟩ := SeparatingTorus.surjective_cover (x, (t : ℝ))
    obtain ⟨c, hc₀, hc⟩ := SeparatingTorus.isLocalHomeomorph_cover (a, r)
    have hr : r = (t : ℝ) := congrArg Prod.snd hv₀
    set W := c.source ∩ {v | v.2 ∈ Ioo (0 : ℝ) 1}
    have hW : IsOpen W := c.open_source.inter (isOpen_Ioo.preimage continuous_snd)
    have hWm : (a, r) ∈ W := ⟨hc₀, by
      show r ∈ Ioo (0 : ℝ) 1
      rw [hr]
      exact ⟨t.2.1.lt_of_ne fun h => ht0 (Subtype.ext h.symm),
        t.2.2.lt_of_ne fun h => ht1 (Subtype.ext h)⟩⟩
    let K : (ℝ × ℝ) × ℝ → SphereThree := fun v =>
      k ((SeparatingTorus.cover v).1, projIcc 0 1 zero_le_one v.2)
    have hKc : Continuous K := hk.continuous.comp
      ((continuous_fst.comp SeparatingTorus.isLocalHomeomorph_cover.continuous).prodMk
        (continuous_projIcc.comp continuous_snd))
    have hopen := isOpen_image_of_injOn_of_chartedSpace (n := 3) (M := SphereThree)
      (V := (ℝ × ℝ) × ℝ) (by simp) hW (f := K) hKc.continuousOn (by
        intro v₁ h₁ v₂ h₂ h
        have h' := hk.injective h
        refine c.injOn h₁.1 h₂.1 ?_
        rw [← hc]
        refine Prod.ext (congrArg Prod.fst h' :) ?_
        have h3 : projIcc (0 : ℝ) 1 zero_le_one v₁.2 = projIcc 0 1 zero_le_one v₂.2 :=
          congrArg Prod.snd h'
        rw [projIcc_of_mem _ (Ioo_subset_Icc_self h₁.2),
          projIcc_of_mem _ (Ioo_subset_Icc_self h₂.2)] at h3
        exact congrArg Subtype.val h3)
    have hKP : standardTubeMap P ∈ K '' W := by
      refine ⟨(a, r), hWm, ?_⟩
      show k ((SeparatingTorus.cover (a, r)).1, projIcc 0 1 zero_le_one r) = _
      rw [hv₀, hr, projIcc_val, ← hm, hxt]
    have hsc : Continuous fun l : ℝ => ((q.1, l • (q.2 : ℂ)) : Circle × ℂ) := by fun_prop
    obtain ⟨η, hη, hηsub⟩ := Metric.isOpen_iff.1
      (hopen.preimage (isOpenEmbedding_standardTubeMap.continuous.comp hsc)) ρ hKP
    set l := ρ - min η ρ / 2 with hl
    have hmin : 0 < min η ρ := lt_min hη hρ
    have hlη : l ∈ Metric.ball ρ η := by
      rw [mem_ball, Real.dist_eq, hl, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hmin)]
      linarith [min_le_left η ρ]
    obtain ⟨w, -, hw⟩ := hηsub hlη
    have hlr : ((q.1, l • (q.2 : ℂ)) : Circle × ℂ) ∈ range m := by
      refine ⟨((SeparatingTorus.cover w).1, projIcc 0 1 zero_le_one w.2), hSi ?_⟩
      rw [hm]
      exact hw
    rw [hrange] at hlr
    refine hlr.2 ?_
    show ‖l • (q.2 : ℂ)‖ < ρ
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg]
    · linarith
    · linarith [min_le_right η ρ]
  let ψ : Torus ≃ₜ Torus :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ₀ hψbij) hψc
  have hψ : ∀ y, m (ψ.symm y, 1) = (y.1, ρ • (y.2 : ℂ)) := fun y => by
    rw [hψ₀]
    have : ψ₀ (ψ.symm y) = y := ψ.apply_symm_apply y
    rw [this]
  -- the tube
  let y : Circle × ℂ → Torus := fun p => ψ.symm (p.1, direction p.2)
  have hyc : ContinuousOn y {p | p.2 ≠ 0} := ψ.symm.continuous.comp_continuousOn
    (continuousOn_fst.prodMk (hdirc.comp continuousOn_snd fun p hp => hp))
  let T : Circle × ℂ → Circle × ℂ := fun p =>
    if ‖p.2‖ ≤ 1 / 2 then (p.1, (2 * ρ) • p.2)
    else if ‖p.2‖ ≤ 1 then m (y p, projIcc 0 1 zero_le_one (2 - 2 * ‖p.2‖))
    else F ((y p).1, ‖p.2‖ • ((y p).2 : ℂ))
  have hpos : ∀ {p : Circle × ℂ}, 1 / 2 ≤ ‖p.2‖ → p.2 ≠ 0 := fun {p} h h0 => by
    rw [h0, norm_zero] at h; norm_num at h
  have hT2 : ∀ p, 1 / 2 ≤ ‖p.2‖ → ‖p.2‖ ≤ 1 →
      T p = m (y p, projIcc 0 1 zero_le_one (2 - 2 * ‖p.2‖)) := fun p h1 h2 => by
    simp only [T]
    split_ifs with h
    · have hh : ‖p.2‖ = 1 / 2 := le_antisymm h h1
      rw [show (2 : ℝ) - 2 * ‖p.2‖ = 1 by rw [hh]; norm_num, projIcc_right]
      show _ = m (ψ.symm (p.1, direction p.2), (1 : I))
      rw [hψ]
      refine Prod.ext rfl ?_
      show (2 * ρ) • p.2 = ρ • (direction p.2 : ℂ)
      conv_lhs => rw [hdir (hpos h1), hh, smul_smul]
      congr 1
      ring
    · rfl
  have hT3 : ∀ p, 1 ≤ ‖p.2‖ → T p = F ((y p).1, ‖p.2‖ • ((y p).2 : ℂ)) := fun p h1 => by
    simp only [T]
    rw [if_neg (by linarith)]
    split_ifs with h
    · have hh : ‖p.2‖ = 1 := le_antisymm h h1
      rw [show (2 : ℝ) - 2 * ‖p.2‖ = 0 by rw [hh]; norm_num, projIcc_left, hh, one_smul]
      exact hm0 _
    · rfl
  have hn : Continuous fun p : Circle × ℂ => ‖p.2‖ := by fun_prop
  have hTc : Continuous T := by
    have h1 : ContinuousOn T {p | ‖p.2‖ ≤ 1 / 2} :=
      (by fun_prop : Continuous fun p : Circle × ℂ => (p.1, (2 * ρ) • p.2)).continuousOn.congr
        fun p hp => if_pos hp
    have h2 : ContinuousOn T {p | 1 / 2 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 1} :=
      (hmc.comp_continuousOn ((hyc.mono fun p hp => hpos hp.1).prodMk
        (continuous_projIcc.comp (by fun_prop)).continuousOn)).congr fun p hp => hT2 p hp.1 hp.2
    have h3 : ContinuousOn T {p | 1 ≤ ‖p.2‖} := by
      have hy' : ContinuousOn y {p : Circle × ℂ | 1 ≤ ‖p.2‖} :=
        hyc.mono fun p (hp : 1 ≤ ‖p.2‖) => hpos (by linarith)
      refine (hF.continuous.comp_continuousOn (ContinuousOn.prodMk
        (continuous_fst.comp_continuousOn hy') (hn.continuousOn.smul
          ((continuous_subtype_val.comp continuous_snd).comp_continuousOn hy')))).congr
        fun p hp => hT3 p hp
    rw [← continuousOn_univ, show (univ : Set (Circle × ℂ)) =
      {p | ‖p.2‖ ≤ 1 / 2} ∪ {p | 1 / 2 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 1} ∪ {p | 1 ≤ ‖p.2‖} from
        (eq_univ_of_forall fun p => by
          rcases le_total ‖p.2‖ (1 / 2) with h | h
          · exact Or.inl (Or.inl h)
          rcases le_total ‖p.2‖ 1 with h' | h'
          · exact Or.inl (Or.inr ⟨h, h'⟩)
          · exact Or.inr h').symm]
    have c1 : IsClosed {p : Circle × ℂ | ‖p.2‖ ≤ 1 / 2} := isClosed_le hn continuous_const
    have c2 : IsClosed {p : Circle × ℂ | 1 / 2 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 1} :=
      (isClosed_le continuous_const hn).inter (isClosed_le hn continuous_const)
    exact (h1.union_of_isClosed h2 c1 c2).union_of_isClosed h3 (c1.union c2)
      (isClosed_le continuous_const hn)
  -- the three regions have images apart
  have hreg1 : ∀ p, ‖p.2‖ ≤ 1 / 2 → T p ∈ V ∧ ‖(T p).2‖ ≤ ρ := fun p hp => by
    have h : ‖(T p).2‖ ≤ ρ := by
      simp only [T, if_pos hp, norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * ρ)]
      nlinarith [norm_nonneg p.2]
    exact ⟨interior_subset (hρi _ h), h⟩
  have hreg2 : ∀ p, 1 / 2 < ‖p.2‖ → ‖p.2‖ ≤ 1 → T p ∈ V ∧ ρ < ‖(T p).2‖ := fun p h1 h2 => by
    rw [hT2 p h1.le h2]
    have hmem := hrange.subset (mem_range_self
      (y p, projIcc (0 : ℝ) 1 zero_le_one (2 - 2 * ‖p.2‖)))
    refine ⟨hmem.1, (not_lt.1 hmem.2).lt_of_ne fun h => ?_⟩
    obtain ⟨y', hy'⟩ : ∃ y', m (y p, projIcc (0 : ℝ) 1 zero_le_one (2 - 2 * ‖p.2‖)) = m (y', 1) := by
      refine ⟨ψ.symm ((m (y p, projIcc (0 : ℝ) 1 zero_le_one (2 - 2 * ‖p.2‖))).1,
        direction (m (y p, projIcc (0 : ℝ) 1 zero_le_one (2 - 2 * ‖p.2‖))).2), ?_⟩
      rw [hψ]
      refine Prod.ext rfl ?_
      refine (hdir ?_).trans (by rw [h])
      intro h0
      rw [h0, norm_zero] at h
      exact hρ.ne' h
    have := congrArg (fun x : Torus × I => (x.2 : ℝ)) (hminj hy')
    simp only [projIcc_of_mem _ (show (2 : ℝ) - 2 * ‖p.2‖ ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith, by linarith⟩), Icc.coe_one] at this
    linarith
  have hreg3 : ∀ p, 1 < ‖p.2‖ → T p ∉ V := fun p h1 h => by
    rw [hT3 p h1.le, ← hFV] at h
    obtain ⟨w, ⟨-, hw⟩, hwe⟩ := h
    rw [hF.injective hwe] at hw
    have := mem_closedBall_zero_iff.1 hw
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (norm_nonneg _)] at this
    linarith
  have hrecover : ∀ a b : Circle × ℂ, a.2 ≠ 0 → b.2 ≠ 0 → y a = y b → ‖a.2‖ = ‖b.2‖ → a = b := by
    intro a b ha hb hy hab
    have h := ψ.symm.injective hy
    refine Prod.ext (congrArg Prod.fst h :) ?_
    have h2 : direction a.2 = direction b.2 := congrArg Prod.snd h
    rw [hdir ha, hdir hb, hab, h2]
  have hTinj : Injective T := fun a b hab => by
    have key : ∀ p, (‖p.2‖ ≤ 1 / 2 ↔ T p ∈ V ∧ ‖(T p).2‖ ≤ ρ) ∧ (‖p.2‖ ≤ 1 ↔ T p ∈ V) := by
      intro p
      rcases le_or_gt ‖p.2‖ (1 / 2) with h | h
      · exact ⟨iff_of_true h (hreg1 p h), iff_of_true (by linarith) (hreg1 p h).1⟩
      rcases le_or_gt ‖p.2‖ 1 with h' | h'
      · exact ⟨iff_of_false h.not_ge fun hh => hh.2.not_gt (hreg2 p h h').2,
          iff_of_true h' (hreg2 p h h').1⟩
      · exact ⟨iff_of_false h.not_ge fun hh => hreg3 p h' hh.1,
          iff_of_false h'.not_ge (hreg3 p h')⟩
    rcases le_or_gt ‖a.2‖ (1 / 2) with ha | ha
    · have hb : ‖b.2‖ ≤ 1 / 2 := (key b).1.2 (hab ▸ (key a).1.1 ha)
      simp only [T, if_pos ha, if_pos hb, Prod.mk.injEq] at hab
      exact Prod.ext hab.1 (smul_right_injective ℂ (by positivity : (2 * ρ) ≠ 0) hab.2)
    have hb : 1 / 2 < ‖b.2‖ := not_le.1 fun hb =>
      ha.not_ge ((key a).1.2 (hab.symm ▸ (key b).1.1 hb))
    rcases le_or_gt ‖a.2‖ 1 with ha' | ha'
    · have hb' : ‖b.2‖ ≤ 1 := (key b).2.2 (hab ▸ (key a).2.1 ha')
      rw [hT2 a ha.le ha', hT2 b hb.le hb'] at hab
      have h := hminj hab
      refine hrecover a b (hpos ha.le) (hpos hb.le) (congrArg Prod.fst h :) ?_
      have h3 := congrArg (fun x : Torus × I => (x.2 : ℝ)) h
      simp only [projIcc_of_mem _ (show (2 : ℝ) - 2 * ‖a.2‖ ∈ Icc (0 : ℝ) 1 from
        ⟨by linarith, by linarith⟩), projIcc_of_mem _ (show (2 : ℝ) - 2 * ‖b.2‖ ∈ Icc (0 : ℝ) 1
        from ⟨by linarith, by linarith⟩)] at h3
      linarith
    · have hb' : 1 < ‖b.2‖ := not_le.1 fun hb' =>
        ha'.not_ge ((key a).2.2 (hab.symm ▸ (key b).2.1 hb'))
      rw [hT3 a ha'.le, hT3 b hb'.le] at hab
      have h := hF.injective hab
      have h1 : (y a).1 = (y b).1 := (congrArg Prod.fst h :)
      have h2 : ‖a.2‖ • ((y a).2 : ℂ) = ‖b.2‖ • ((y b).2 : ℂ) := (congrArg Prod.snd h :)
      have hnn : ‖a.2‖ = ‖b.2‖ := by
        simpa [norm_smul, Circle.norm_coe] using congrArg norm h2
      rw [← hnn] at h2
      exact hrecover a b (hpos ha.le) (hpos hb.le) (Prod.ext h1 (Circle.ext
        (smul_right_injective ℂ (by linarith : ‖a.2‖ ≠ 0) h2))) hnn
  refine ⟨T, .of_continuous_injective_isOpenMap hTc hTinj (isOpenMap_of_injective hTc hTinj),
    Subset.antisymm ?_ fun x hx => ?_, fun z => by simp [T]⟩
  · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    rcases le_or_gt ‖p.2‖ (1 / 2) with h | h
    · exact (hreg1 p h).1
    · exact (hreg2 p h (mem_closedBall_zero_iff.1 hp)).1
  rcases le_or_gt ‖x.2‖ ρ with h | h
  · have hn2 : ‖(2 * ρ)⁻¹ • x.2‖ ≤ 1 / 2 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ (by positivity)]
      linarith
    refine ⟨(x.1, (2 * ρ)⁻¹ • x.2), ⟨mem_univ _, mem_closedBall_zero_iff.2 (by linarith)⟩, ?_⟩
    simp only [T, if_pos hn2]
    exact Prod.ext rfl (smul_inv_smul₀ (by positivity) x.2)
  · obtain ⟨⟨q, t⟩, rfl⟩ : x ∈ range m :=
      hrange.symm ▸ ⟨hx, show ¬ ‖x.2‖ < ρ from h.le.not_gt⟩
    set r : ℝ := 1 - (t : ℝ) / 2 with hr
    have hr1 : 1 / 2 ≤ r ∧ r ≤ 1 := ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
    have hr0 : 0 < r := by linarith
    have hnr : ‖r • ((ψ q).2 : ℂ)‖ = r := by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr0.le]
    refine ⟨((ψ q).1, r • ((ψ q).2 : ℂ)),
      ⟨mem_univ _, mem_closedBall_zero_iff.2 (hnr.trans_le hr1.2)⟩, ?_⟩
    rw [hT2 _ (hnr.symm ▸ hr1.1) (hnr.symm ▸ hr1.2)]
    have hd : direction (r • ((ψ q).2 : ℂ)) = (ψ q).2 := by
      refine Circle.ext ?_
      rw [coe_direction (smul_ne_zero hr0.ne' (Circle.coe_ne_zero _)), hnr, smul_smul,
        inv_mul_cancel₀ hr0.ne', one_smul]
    congr 2
    · show ψ.symm ((ψ q).1, direction (r • ((ψ q).2 : ℂ))) = q
      rw [hd]
      exact ψ.symm_apply_apply q
    · show projIcc (0 : ℝ) 1 zero_le_one (2 - 2 * ‖r • ((ψ q).2 : ℂ)‖) = t
      rw [hnr, show (2 : ℝ) - 2 * r = t by rw [hr]; ring]
      exact projIcc_val zero_le_one t

/-- **A torus around the core bounds a tube with that core.** Let `g` be an open solid torus in a
Hausdorff space and `V` a compact connected set inside it with the core of `g` in its interior,
whose frontier is the middle of a bicollared torus with `V` on the nonnegative side. Then `V` is
the closed tube of an open solid torus with the same core, point by point. -/
theorem exists_tube_core {N : Type*} [TopologicalSpace N] {g : Circle × ℂ → N}
    (hg : IsOpenEmbedding g) {e : Torus × ℝ → N} (he : IsOpenEmbedding e) {V : Set N}
    (hV : IsCompact V) (hVc : IsPreconnected V) (hVg : V ⊆ range g)
    (hcore : ∀ z, g (z, 0) ∈ interior V) (hside : ∀ p, e p ∈ V ↔ 0 ≤ p.2)
    (hfr : frontier V = range fun x => e (x, 0)) :
    ∃ f : Circle × ℂ → N, IsOpenEmbedding f ∧ f '' (univ ×ˢ closedBall 0 1) = V ∧
      ∀ z, f (z, 0) = g (z, 0) := by
  have hi : ∀ x, e (x, 0) ∉ interior V := fun x h =>
    (hfr.superset ⟨x, rfl⟩ : e (x, 0) ∈ frontier V).2 h
  obtain ⟨e₁, he₁, hsub, he₁0, he₁s⟩ := exists_thin_collar he (O := g '' {p | p.2 ≠ 0})
    (hg.isOpenMap _ (isOpen_ne.preimage continuous_snd)) fun x => by
      obtain ⟨w, hw⟩ := hVg ((hside (x, 0)).2 le_rfl)
      exact ⟨w, fun h => hi x (hw ▸ by
        rw [show w = (w.1, 0) from Prod.ext rfl h]; exact hcore _), hw⟩
  choose e' he'0 he'g using fun p => hsub (mem_range_self p)
  have hge : g ∘ e' = e₁ := funext he'g
  have he' : IsOpenEmbedding e' := (IsOpenEmbedding.of_comp_iff e' hg).1 (hge.symm ▸ he₁)
  have hfr₁ : frontier V = range fun x => e₁ (x, 0) := hfr.trans (congrArg range (funext fun x =>
    (he₁0 x).symm))
  obtain ⟨f, hf, hfV, hf0⟩ := exists_tube_core_model (V := g ⁻¹' V) he' he'0
    (hg.isInducing.isCompact_preimage' hV hVg)
    (by rwa [← hg.isInducing.isPreconnected_image, image_preimage_eq_of_subset hVg])
    (by
      rw [← hg.isOpenMap.preimage_interior_eq_interior_preimage hg.continuous]
      rintro ⟨z, w⟩ ⟨-, rfl : w = 0⟩
      exact hcore z)
    (fun p => by
      obtain ⟨s, hs, hs'⟩ := he₁s p.1 p.2
      rw [mem_preimage, he'g, hs, hside]
      exact hs')
    (by
      rw [← hg.isOpenMap.preimage_frontier_eq_frontier_preimage hg.continuous, hfr₁]
      ext x
      exact ⟨fun ⟨y, hy⟩ => ⟨y, hg.injective ((he'g (y, 0)).trans hy)⟩,
        fun ⟨y, hy⟩ => ⟨y, hy ▸ (he'g (y, 0)).symm⟩⟩)
  refine ⟨g ∘ f, hg.comp hf, ?_, fun z => congrArg g (hf0 z)⟩
  rw [image_comp, hfV, image_preimage_eq_of_subset hVg]

end Manifold3.TubeTorus
