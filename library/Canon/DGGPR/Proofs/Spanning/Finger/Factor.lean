/-
A cobordism with a finger pushed down is a gluing with the cap of the finger.
-/
import Canon.DGGPR.Proofs.Spanning.Finger.Cut
import Canon.DGGPR.Proofs.Spanning.Finger.Pushed
import Canon.Lemmas.DGGPR.LawsHold.CylinderUnit

/-!
# Factoring through the cap of a finger

When a finger is pushed down at a site, the collar up to height `1` is the cap of the finger, and
the rest is the cut cobordism to the surface under the finger, pushed up by a collar shift.

## Main results

* `DGGPR.Finger.Site.IsPushedDown.exists_factor`: the factorisation of a pushed down finger.
* `DGGPR.Finger.exists_factor`: every cobordism with a ribbon of the colour of a site in its
  component factors through the cap.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Manifold
open CGP (cylinderPoint)

noncomputable section

universe v u

namespace DGGPR.Finger

/-- The arch is below height `1` exactly for `b ^ 2 < 1 / 2`. -/
theorem arch_height_lt_one_iff (b : ℝ) : arch b 2 < 1 ↔ b ^ 2 < 1 / 2 := by
  refine ⟨fun h => not_le.1 fun hb => h.not_ge ?_, fun h => (arch_height_mem_Ioo h).2⟩
  rw [arch_apply_two]
  exact rise_three_quarters.symm.trans_le (strictMono_rise.monotone (by linarith))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S : DecoratedSurface C} (σ : Site S) {W : BordismB R.surface S.surface}

/-- The height `reparam` gives to a point of the cylinder, from the end. -/
theorem capHeight_one_sub_reparam (t : ℝ) : capHeight (1 - reparam t) = t :=
  isCylinderReparam_reparam.strictMono.injective (by rw [reparam_capHeight, sub_sub_cancel])

/-- **The points of a cap**: over the marked points, and on the arch. -/
theorem Site.mem_support_cap {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : S.surface.carrier) :
    cylinderPoint S.surface t x ∈ σ.capGraph.support ↔ x ∈ MarkedPoint.pt '' S.marks ∨
      ∃ b, arch b 2 = 1 - reparam t ∧ x = σ.plane (planePart (arch b)) := by
  have hfig := σ.figure_capGraph
  have hcp : ∀ {s : ℝ} {y : S.surface.carrier}, s ∈ Icc (0 : ℝ) 1 →
      cylinderPoint S.surface s y = cylinderPoint S.surface t x → s = t ∧ y = x := fun hs e =>
    CGP.cylinderPoint_inj S.surface hs ht e
  have hfoot : ∀ top, arch (outward top * √(1 / 2)) 2 = 1 ∧
      planePart (arch (outward top * √(1 / 2))) = Site.legFoot top := fun top => by
    rw [arch_foot]
    exact ⟨by simp, Site.planePart_leg top 1⟩
  constructor
  · intro h
    unfold CobordismGraph.support at h
    rw [σ.capGraph.iUnion_chart_image_support_eq] at h
    rcases h with ((⟨z, hz, he⟩ | hc) | ⟨y, hy, he⟩) | ⟨y, hy, he⟩
    · rcases hfig.subset hz with h | h
      · obtain ⟨m, hm, v, hv, hzv⟩ := mem_ribbonsOver_iff.1 h
        rw [fst_of_mem_coreFigure hzv] at he
        exact Or.inl ⟨m, hm, (hcp (Ioo_subset_Icc_self hv) he).2⟩
      · obtain ⟨b, hb, hzb, -⟩ := fst_of_mem_archBand h
        rw [hzb] at he
        obtain ⟨h1, h2⟩ := hcp (Ioo_subset_Icc_self
          (capHeight_mem_Ioo (arch_height_mem_Ioo hb))) he
        exact Or.inr ⟨b, by rw [← h1, reparam_capHeight, sub_sub_cancel], h2.symm⟩
    · rw [σ.figure_capGraph_snd] at hc
      simp at hc
    · obtain ⟨h1, rfl⟩ := hcp ⟨le_rfl, zero_le_one⟩
        ((CGP.cylinder_inEnd_eq S.surface y).symm.trans he)
      obtain ⟨m, hm, rfl⟩ := hy
      rcases σ.mem_marks_surface.1 hm with ⟨top, rfl⟩ | hm
      · refine Or.inr ⟨outward top * √(1 / 2), ?_, ?_⟩
        · rw [(hfoot top).1, ← h1, isCylinderReparam_reparam.apply_zero, sub_zero]
        · rw [(hfoot top).2]
          rfl
      · exact Or.inl ⟨m, hm, rfl⟩
    · exact Or.inl ((hcp ⟨zero_le_one, le_rfl⟩
        ((CGP.cylinder_outEnd_eq S.surface y).symm.trans he)).2 ▸ hy)
  · intro h
    unfold CobordismGraph.support
    rw [σ.capGraph.iUnion_chart_image_support_eq]
    rcases h with ⟨m, hm, rfl⟩ | ⟨b, hb, rfl⟩
    · rcases ht.1.eq_or_lt with rfl | h0
      · exact Or.inl (Or.inr ⟨m.pt, ⟨m, σ.mem_marks_surface.2 (Or.inr hm), rfl⟩,
          CGP.cylinder_inEnd_eq S.surface _⟩)
      rcases ht.2.eq_or_lt with rfl | h1
      · exact Or.inr ⟨m.pt, ⟨m, hm, rfl⟩, CGP.cylinder_outEnd_eq S.surface _⟩
      obtain ⟨z, hz⟩ := coreFigure_nonempty (fun q => cylinderPoint S.surface q.1 q.2) m t
      exact Or.inl (Or.inl (Or.inl ⟨z, hfig.ge (Or.inl (mem_ribbonsOver_iff.2
        ⟨m, hm, t, ⟨h0, h1⟩, hz⟩)), fst_of_mem_coreFigure hz⟩))
    · have ht' : capHeight (arch b 2) = t := by rw [hb, capHeight_one_sub_reparam]
      rcases lt_or_ge (b ^ 2) (1 / 2) with h | h
      · obtain ⟨z, hz⟩ : (archBand σ.capWindow σ.spot.colour {b}).Nonempty :=
          ⟨_, b, rfl, 1, one_pos, 1, one_pos, 0, rfl⟩
        obtain ⟨b', hb', r⟩ := hz
        rw [mem_singleton_iff] at hb'
        subst b'
        refine Or.inl (Or.inl (Or.inl ⟨z, hfig.ge (Or.inr ⟨b, h, r⟩), ?_⟩))
        obtain ⟨α, -, β, -, γ, rfl⟩ := r
        show σ.capWindow (arch b) = _
        rw [capWindow, ht']
      · have hle : arch b 2 ≤ 1 := by
          rw [hb]
          linarith [isCylinderReparam_reparam.nonneg ht.1]
        have hb2 : b ^ 2 = 1 / 2 :=
          le_antisymm (not_lt.1 fun h' => hle.not_gt ((one_lt_arch_height_iff b).2 h')) h
        obtain ⟨top, htop⟩ := exists_leg h (hb2 ▸ by norm_num)
        have h1 : arch b 2 = 1 := by
          rw [arch_apply_two, hb2, show (1 + 1 / 2 : ℝ) / 2 = 3 / 4 by norm_num,
            rise_three_quarters]
        rw [h1, capHeight_one] at ht'
        subst ht'
        refine Or.inl (Or.inr ⟨_, ⟨σ.mark top, σ.mem_marks_surface.2 (Or.inl ⟨top, rfl⟩), rfl⟩, ?_⟩)
        rw [arch_of_mem_legRange htop, Site.planePart_leg]
        exact CGP.cylinder_inEnd_eq S.surface _

variable {σ}

/-- Between the heights `1` and `4` the points of a pushed down finger are those over the marked
points of the surface under it. -/
theorem Site.IsPushedDown.mem_support_iff_of_one_le {T : CobordismGraph (S := R) (S' := S) W}
    (hpd : σ.IsPushedDown T) {v : ℝ} (hv : v ∈ Ico (1 : ℝ) 4) (x : S.surface.carrier) :
    W.outCollar (halfLineMk v, x) ∈ T.support ↔ x ∈ MarkedPoint.pt '' σ.surface.marks := by
  have hv0 : 0 ≤ v := zero_le_one.trans hv.1
  rw [hpd.support_iff _ (by rw [halfLineCoord_mk_of_nonneg hv0]; linarith [hv.2])]
  constructor
  · rintro (⟨m, hm, e⟩ | ⟨b, e⟩)
    · exact ⟨m, σ.mem_marks_surface.2 (Or.inr hm), e⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (W.injective_outCollar e)
      have hb0 : (0 : ℝ) ≤ arch b 2 := le_trans (by norm_num) (two_thirds_le_arch_height b)
      have hh := congrArg halfLineCoord h1
      rw [halfLineCoord_mk_of_nonneg hv0, halfLineCoord_mk_of_nonneg hb0] at hh
      have hb : 1 / 2 ≤ b ^ 2 := not_lt.1 fun h => hv.1.not_gt (hh ▸ (arch_height_lt_one_iff b).2 h)
      obtain ⟨top, htop⟩ := exists_leg hb (sq_lt_of_arch_height_lt (hh ▸ by linarith [hv.2]))
      refine ⟨σ.mark top, σ.mem_marks_surface.2 (Or.inl ⟨top, rfl⟩), ?_⟩
      rw [show x = σ.plane (planePart (arch b)) from h2, arch_of_mem_legRange htop,
        Site.planePart_leg]
      rfl
  · rintro ⟨m, hm, e⟩
    rcases σ.mem_marks_surface.1 hm with ⟨top, rfl⟩ | hm
    · obtain ⟨b, -, -, -, hb⟩ :=
        exists_arch_height_eq (abs_outward top) (u := v) ⟨hv.1, by linarith [hv.2]⟩
      refine Or.inr ⟨b, ?_⟩
      rw [hb, Site.outWindow, Site.planePart_leg, ← e]
      simp [Site.mark]
    · exact Or.inl ⟨m, hm, e⟩

/-- **A pushed down finger factors through the cap.** -/
theorem Site.IsPushedDown.exists_factor {M : DecoratedCobordism R S} (hM : M.IsAdmissible)
    (hpd : σ.IsPushedDown M.graph) :
    ∃ (M₁ : DecoratedCobordism R σ.surface) (X : DecoratedCobordism R S),
      M₁.IsAdmissible ∧ M₁.IsGluing σ.cap X ∧ X.IsDiffeomorphic M := by
  obtain ⟨W, T, n⟩ := M
  obtain ⟨T', hS, hsupp', hfig', hsq'⟩ := hpd.exists_cut
  set c := W.outCollar
  set U := c '' {q | halfLineCoord q.1 < 4}
  set U₁ := c '' {q | halfLineCoord q.1 < 1}
  have hbelow4 := hpd.figure_below (ε := 4) (by norm_num)
  have hS2 : {z ∈ T'.figure.1 | z.1 ∈ U} = _ := hS.2.1
  refine ⟨⟨W, T', n⟩, ⟨W, T, n⟩, ?_, ?_, DecoratedCobordism.isDiffeomorphic_refl _⟩
  · -- admissibility
    refine (DecoratedCobordism.isAdmissible_iff _).2 fun x hx => ?_
    obtain ⟨z, hz, hzc, hP⟩ := (DecoratedCobordism.isAdmissible_iff _).1 hM x hx
    by_cases hzU : z.1 ∈ U
    · rcases hbelow4.subset ⟨hz, hzU⟩ with h | h
      · obtain ⟨m, hm, hr⟩ := mem_ribbonsOver_iff.1 h
        exact ⟨z, (hS2.ge (mem_ribbonsOver_iff.2
          ⟨m, σ.mem_marks_surface.2 (Or.inr hm), hr⟩)).1, hzc, hP⟩
      · obtain ⟨b, -, hzb, hcol⟩ := fst_of_mem_archBand h
        obtain ⟨z', hz'⟩ := coreFigure_nonempty (collarLine c true) (σ.mark true) (-(1 / 2 : ℝ))
        have hz'e : z'.1 = σ.outWindow W !₂[0, outward true, 1 / 2] := by
          rw [fst_of_mem_coreFigure hz', σ.outWindow_eq_collarLine, Site.planePart_leg]
          simp [Site.mark]
          rfl
        refine ⟨z', (hS2.ge (mem_ribbonsOver_iff.2 ⟨σ.mark true,
          σ.mem_marks_surface.2 (Or.inl ⟨true, rfl⟩), _, by norm_num [outward], hz'⟩)).1,
          ?_, ?_⟩
        · have hpre : IsPreconnected (σ.outWindow W '' {p : E3 | 0 ≤ p 2}) :=
            (convex_halfSpace_ge
              ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap.isLinear) 0).isPreconnected
                |>.image _ (σ.continuous_outWindow W).continuousOn
          rw [connectedComponent_eq hzc]
          refine hpre.subset_connectedComponent
            ⟨arch b, le_trans (by norm_num) (two_thirds_le_arch_height b), hzb.symm⟩ ?_
          exact ⟨_, by simp, hz'e.symm⟩
        · obtain ⟨α, -, β, -, γ, rfl⟩ := hz'
          exact hcol ▸ hP
    · exact ⟨z, (hfig'.ge ⟨hz, hzU⟩).1, hzc, hP⟩
  -- the gluing
  obtain ⟨s, hs⟩ := exists_isCollarShift
  have hβ := isCylinderReparam_reparam
  have hj := BordismB.isGluing_collarTwist_cylinderToOutCollar W (BordismB.cylinder S.surface)
    (BordismB.cylinderDiffeomorph S.surface) hs hβ (fun _ => rfl) (fun _ => rfl)
  set jC := BordismB.cylinderToOutCollar W (BordismB.cylinder S.surface)
    (BordismB.cylinderDiffeomorph S.surface) reparam
  set jW := collarTwist c s
  have hjC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      jC (cylinderPoint S.surface t x) = collarLine c true (reparam t - 1, x) := fun t ht x => by
    simp [jC, BordismB.cylinderToOutCollar, collarLine, c, CGP.cylinderDiffeomorph_cylinderPoint,
      projIcc_of_mem _ ht, outward]
  have hjCd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) jC (cylinderPoint S.surface t x) :=
    fun t ht x => (hj.isLocalDiffeomorphAt_right _ fun h0 => by
      obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 h0
      exact DecoratedCobordism.cylinderPoint_ne ht (Or.inl rfl) x y
        ((CGP.cylinder_inEnd_eq S.surface y).symm.trans hy.symm)).mdifferentiableAt (by simp)
  have hjWd : ∀ u, 0 < u → ∀ x,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) jW (c (halfLineMk u, x)) := fun u hu x =>
    (hj.isLocalDiffeomorphAt_left _ fun ⟨q, hq, e⟩ => by
      rw [W.injective_outCollar e] at hq
      exact hu.ne ((halfLineCoord_mk_of_nonneg hu.le).symm.trans hq).symm).mdifferentiableAt
        (by simp)
  have hβd : ∀ t, ∃ d > (0 : ℝ), HasDerivAt (fun t => reparam t - 1) d t := fun t =>
    ⟨_, hβ.deriv_pos t, ((hβ.contDiff.differentiable (by simp) t).hasDerivAt).sub_const 1⟩
  have hγi : (fun t => reparam t - 1) '' Ioo 0 1 =
      {v | -outward true * v ∈ Ioo (0 : ℝ) 1} := by
    rw [image_Ioo_of_hasDerivAt (fun a b h => sub_lt_sub_right (hβ.strictMono h) 1) hβd
      zero_le_one, hβ.apply_zero, hβ.apply_one]
    ext v
    simp only [outward, if_true, mem_ofPred_eq, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  obtain ⟨-, hfigA, hsqA⟩ := hS.absorb (by norm_num) W.isLocalDiffeomorph_outCollar
    W.injective_outCollar (s := s) (γ := fun t => reparam t - 1) hs.strictMono
    (fun t => ⟨_, hs.deriv_pos t, (hs.contDiff.differentiable (by simp) t).hasDerivAt⟩)
    hs.apply_zero hs.eq_self (fun t _ => hβd t)
    (fun t ht => by
      simp only [outward, if_true, mem_Icc]
      exact ⟨by linarith [hβ.le_one ht.2], by linarith [hβ.nonneg ht.1]⟩)
    hγi (jC := jC) hjC hjCd hjWd ((union_comm _ _).trans hj.range_union)
    {z | CGP.cylinderProj S.surface z ∈ MarkedPoint.pt '' σ.surface.marks} fun _ => Iff.rfl
  set seam := range fun x => c (halfLineMk 1, x)
  have hs1 : ∀ u, 0 ≤ u → 1 ≤ s u := fun u hu => hs.apply_zero ▸ hs.strictMono.monotone hu
  have hs4 : ∀ {u : ℝ}, s u < 4 ↔ u < 4 := fun {u} => by
    conv_lhs => rw [← hs.eq_self 4 (by norm_num)]
    exact hs.strictMono.lt_iff_lt
  have hjWnot : ∀ w, jW w ∉ U₁ := by
    intro w
    by_cases hw : w ∈ range c
    · obtain ⟨⟨a, x⟩, rfl⟩ := hw
      rw [show jW (c (a, x)) = c (halfLineMk (s (halfLineCoord a)), x) by
        rw [← halfLineMk_coord a, show jW = collarTwist c s from rfl,
          collarTwist_apply W.injective_outCollar, halfLineMap_mk s (halfLineCoord_nonneg a),
          halfLineMk_coord]]
      rw [mem_image_collar_iff, halfLineCoord_mk_of_nonneg
        (zero_le_one.trans (hs1 _ (halfLineCoord_nonneg a)))]
      exact (hs1 _ (halfLineCoord_nonneg a)).not_gt
    · rw [show jW w = w from collarTwist_of_notMem_range hw _]
      exact fun h => hw (image_subset_range _ _ h)
  -- the points
  have hsuppW : ∀ w, jW w ∈ T.support ↔ w ∈ T'.support := by
    intro w
    by_cases hwU : w ∈ U
    · obtain ⟨⟨a, x⟩, ha, rfl⟩ := hwU
      have ha' : halfLineCoord a < 4 := ha
      rw [hS.1 _ ha, show jW (c (a, x)) = c (halfLineMk (s (halfLineCoord a)), x) by
        rw [← halfLineMk_coord a, show jW = collarTwist c s from rfl,
          collarTwist_apply W.injective_outCollar, halfLineMap_mk s (halfLineCoord_nonneg a),
          halfLineMk_coord]]
      exact hpd.mem_support_iff_of_one_le ⟨hs1 _ (halfLineCoord_nonneg a), hs4.2 ha'⟩ x
    · have e : jW w = w := collarTwist_of_notMem_image W.injective_outCollar hs.eq_self
        fun ⟨q, (hq : halfLineCoord q.1 ≤ 3), hqw⟩ =>
          hwU ⟨q, show halfLineCoord q.1 < 4 by linarith, hqw⟩
      rw [e, hsupp' w hwU]
  have hsuppC : ∀ z, jC z ∈ T.support ↔ z ∈ σ.capGraph.support := by
    intro z
    obtain ⟨t, ht, hz⟩ := CGP.exists_eq_cylinderPoint S.surface z
    rw [hz, σ.mem_support_cap ht, hjC t ht]
    have hv : 0 ≤ 1 - reparam t := by linarith [hβ.le_one ht.2]
    have e : collarLine c true (reparam t - 1, CGP.cylinderProj S.surface z) =
        c (halfLineMk (1 - reparam t), CGP.cylinderProj S.surface z) := by
      simp [collarLine, outward]
    rw [e, hpd.support_iff _ (by
      rw [halfLineCoord_mk_of_nonneg hv]; linarith [hβ.nonneg ht.1])]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨b, hb⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (W.injective_outCollar hb)
      have := congrArg halfLineCoord h1
      rw [halfLineCoord_mk_of_nonneg hv,
        halfLineCoord_mk_of_nonneg (le_trans (by norm_num) (two_thirds_le_arch_height b))] at this
      exact ⟨b, this.symm, h2⟩
    · rintro ⟨b, hb, hx⟩
      exact ⟨b, congrArg c (Prod.ext (congrArg halfLineMk hb.symm) hx)⟩
  -- the figures
  have hC1 : (σ.capGraph.figure.map jC).1 = {z ∈ T.figure.1 | z.1 ∈ U₁} := by
    show _ '' σ.capGraph.figure.1 = _
    rw [σ.figure_capGraph, image_union, hpd.figure_below (ε := 1) (by norm_num)]
    congr 1
    · rw [← hγi]
      exact image_ribbonsOver (fun p _ t ht => hjCd t ht p.pt)
        (fun t ht x => ((CGP.contMDiffOn_cylinderPoint S.surface).contMDiffAt
          ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)).mdifferentiableAt (by simp))
        (fun t ht x => mdifferentiableAt_collarLine W.isLocalDiffeomorph_outCollar
          (hγi.subset (mem_image_of_mem _ ht)).1 x)
        (fun t _ => hβd t) isOpen_Ioo fun t ht x => hjC t (Ioo_subset_Icc_self ht) x
    · rw [show {b : ℝ | arch b 2 < 1} = {b | b ^ 2 < 1 / 2} from
        Set.ext fun b => arch_height_lt_one_iff b]
      refine image_archBand _ (fun b hb => σ.mdifferentiableAt_capWindow
        (capHeight_mem_Ioo (arch_height_mem_Ioo hb)))
        (fun b hb => hjCd _ (capHeight_mem_Ioo (arch_height_mem_Ioo hb)) _) fun b hb => ?_
      filter_upwards [isOpen_slab.mem_nhds (show arch b ∈ slab from arch_height_mem_Ioo hb)]
        with p hp
      exact (σ.outWindow_eq_comp W hp).symm
  have hmid : ∀ z : Σ x : W.carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C,
      z.1 ∉ U₁ → z.1 ∉ seam → (z ∈ T'.figure.1 ↔ z ∈ T.figure.1) := by
    intro z h1 h2
    by_cases hzU : z.1 ∈ U
    · have hne : ∀ {v : ℝ} {y : S.surface.carrier}, 0 ≤ v → z.1 = c (halfLineMk v, y) → 1 < v :=
        fun {v y} hv e => by
          rcases lt_trichotomy v 1 with h | h | h
          · exact absurd (e ▸ (mem_image_collar_iff.2 (by
              show halfLineCoord (halfLineMk v) < 1
              rwa [halfLineCoord_mk_of_nonneg hv]))) h1
          · exact absurd ⟨y, by rw [e, h]⟩ h2
          · exact h
      constructor
      · intro hz
        obtain ⟨m, hm, v, hv, hzv⟩ := mem_ribbonsOver_iff.1 (hS2.subset ⟨hz, hzU⟩)
        have hz1 := fst_of_mem_coreFigure hzv
        rcases σ.mem_marks_surface.1 hm with ⟨top, rfl⟩ | hm
        · have h1v : (1 : ℝ) < -outward true * v := hne hv.1.le hz1
          obtain ⟨b, ⟨hb4, -⟩, r⟩ := (σ.archBand_legs (W := W) (by norm_num : (4 : ℝ) ≤ 5)).ge
            (mem_ribbonsOver_iff.2 ⟨_, mem_range_self top, v, ⟨h1v, hv.2⟩, hzv⟩)
          exact (hbelow4.ge (Or.inr ⟨b, hb4, r⟩)).1
        · exact (hbelow4.ge (Or.inl (mem_ribbonsOver_iff.2 ⟨m, hm, v, hv, hzv⟩))).1
      · intro hz
        rcases hbelow4.subset ⟨hz, hzU⟩ with h | h
        · obtain ⟨m, hm, hr⟩ := mem_ribbonsOver_iff.1 h
          exact (hS2.ge (mem_ribbonsOver_iff.2 ⟨m, σ.mem_marks_surface.2 (Or.inr hm), hr⟩)).1
        · obtain ⟨b, hb4, hzb, -⟩ := fst_of_mem_archBand h
          have h1b : 1 < arch b 2 :=
            hne (le_trans (by norm_num) (two_thirds_le_arch_height b)) hzb
          obtain ⟨b', hb', r⟩ := h
          have eb : b' = b := by
            obtain ⟨α, -, β, -, γ, rfl⟩ := r
            exact injective_arch (σ.injOn_outWindow W
              (le_trans (by norm_num) (two_thirds_le_arch_height b'))
              (le_trans (by norm_num) (two_thirds_le_arch_height b)) hzb)
          subst eb
          obtain ⟨_, ⟨top, rfl⟩, v, hv, hzv⟩ := mem_ribbonsOver_iff.1
            ((σ.archBand_legs (W := W) (by norm_num : (4 : ℝ) ≤ 5)).subset
              ⟨b', ⟨hb4, (one_lt_arch_height_iff b').1 h1b⟩, r⟩)
          exact (hS2.ge (mem_ribbonsOver_iff.2 ⟨_, σ.mem_marks_surface.2 (Or.inl ⟨top, rfl⟩), v,
            ⟨by linarith [hv.1], hv.2⟩, hzv⟩)).1
    · exact ⟨fun hz => (hfig'.subset ⟨hz, hzU⟩).1, fun hz => (hfig'.ge ⟨hz, hzU⟩).1⟩
  have hCpart : ∀ z ∈ (BordismFigure.map jC (ribbonsOver (fun q => cylinderPoint S.surface q.1 q.2)
      σ.surface.marks (Ioo (0 : ℝ) 1), (∅ : Set ((unitSquare →
        (BordismB.cylinder S.surface).carrier) × Arrow C)))).1, z.1 ∈ U₁ := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨m, -, t, ht, hzt⟩ := mem_ribbonsOver_iff.1 hz
    show jC z.1 ∈ U₁
    rw [fst_of_mem_coreFigure hzt, hjC t (Ioo_subset_Icc_self ht)]
    refine ⟨_, ?_, rfl⟩
    show halfLineCoord (halfLineMk _) < 1
    have h := hγi.subset (mem_image_of_mem _ ht)
    rw [halfLineCoord_mk_of_nonneg h.1.le]
    exact h.2
  obtain ⟨bil, hbil, hL⟩ := S.isLagrangian
  refine ⟨jW, jC, hj, ?_, ?_, ?_, bil, hbil, ?_⟩
  · ext w
    constructor
    · intro hw
      rcases (hj.range_union ▸ mem_univ w : w ∈ range jW ∪ range jC) with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl ⟨y, (hsuppW y).1 hw, rfl⟩
      · exact Or.inr ⟨y, (hsuppC y).1 hw, rfl⟩
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      exacts [(hsuppW y).2 hy, (hsuppC y).2 hy]
  · have hseam : range (jW ∘ W.outEnd) = seam := congrArg range (funext fun x => by
      show collarTwist c s (c (halfLineMk 0, x)) = _
      rw [collarTwist_apply W.injective_outCollar, halfLineMap_mk _ le_rfl, hs.apply_zero])
    show {z ∈ T.figure.1 | z.1 ∉ range (jW ∘ W.outEnd)} =
      (T'.figure.map jW).1 ∪ (σ.capGraph.figure.map jC).1
    rw [hseam, hC1]
    ext z
    constructor
    · rintro ⟨hz, hzs⟩
      by_cases hz1 : z.1 ∈ U₁
      · exact Or.inr ⟨hz, hz1⟩
      · rcases hfigA.subset ⟨(hmid z hz1 hzs).2 hz, hzs⟩ with h | h
        · exact absurd (hCpart z h) hz1
        · exact Or.inl h
    · rintro (h | ⟨hz, hz1⟩)
      · obtain ⟨hz, hzs⟩ := hfigA.ge (Or.inr h)
        obtain ⟨z₀, -, rfl⟩ := h
        exact ⟨(hmid _ (hjWnot z₀.1) hzs).1 hz, hzs⟩
      · refine ⟨hz, fun ⟨y, hy⟩ => ?_⟩
        obtain ⟨q, hq, e⟩ := hy ▸ hz1
        have hq' : halfLineCoord q.1 < 1 := hq
        rw [W.injective_outCollar e, halfLineCoord_mk_of_nonneg zero_le_one] at hq'
        exact lt_irrefl _ hq'
  · show T.figure.2 = _ ∪ _ '' σ.capGraph.figure.2
    rw [σ.figure_capGraph_snd]
    exact (hsq'.symm.trans hsqA).trans ((congrArg _ (image_empty _)).trans (union_empty _)).symm
  · have hcm : CGP.IsCylinderMap (BordismB.cylinder S.surface)
        (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (BordismB.cylinderDiffeomorph S.surface) :=
      CGP.isCylinderMap_cylinder S.surface
    have hpull : (BordismB.cylinder S.surface).pullLagrangian S.lagrangian = S.lagrangian := by
      rw [hcm.pullLagrangian_eq S.lagrangian]
      rw [show (⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞,
          (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞).continuous⟩ :
            C(S.surface.carrier, S.surface.carrier)) = ContinuousMap.id S.surface.carrier from rfl,
        AlgebraicTopology.singularCohomologyB.map_id, Submodule.map_id]
    show n = n + 0 -
      bil.maslovIndexB _ _ ((BordismB.cylinder S.surface).pullLagrangian S.lagrangian)
    rw [hpull]
    exact (sub_eq_of_eq_add (congrArg (n + ·)
      (LinearMap.BilinForm.maslovIndexB_eq_zero_of_isotropic_right bil _ hL.1).symm)).symm

/-- **Fingers**: a cobordism with a ribbon of the colour of a site in its component is a gluing
with the cap at that site. -/
theorem exists_factor (M : DecoratedCobordism R S) (hM : M.IsAdmissible) (σ : Site S)
    (hσ : M.HasStrandAt σ.spot.colour σ.spot.pt) :
    ∃ (M₁ : DecoratedCobordism R σ.surface) (X : DecoratedCobordism R S),
      M₁.IsAdmissible ∧ M₁.IsGluing σ.cap X ∧ X.IsDiffeomorphic M := by
  obtain ⟨T, hT, hTM, hpd⟩ := exists_isPushedDown M hM σ hσ
  obtain ⟨M₁, X, h₁, h₂, h₃⟩ := hpd.exists_factor hT
  exact ⟨M₁, X, h₁, h₂, h₃.trans hTM⟩

end DGGPR.Finger

end
