/-
Pushes of front pictures towards the plane of the centres and along its horizontal lines.
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Basic

/-!
# Pushed front pictures

The depth of a front picture may be scaled about the plane of the centres by a weight of the
height which is positive wherever two points are seen one before the other, and the picture may
slide along its horizontal lines off the coupons.  The value stays.

## Main definitions

* `RibbonGraphB.Diagram.pushPoint`: the motion of a point.
* `RibbonGraphB.Diagram.IsDepthPush`: the weights and slides which are allowed.

## Main results

* `RibbonGraphB.Diagram.IsDepthPush.exists_pushed`: the pushed picture, of the same value.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

/-- A point with its depth scaled by a weight and its place moved by a slide. -/
def pushPoint (φ : ℝ → ℝ) (γ : ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + φ p.2.2 * (p.1 - 1 / 2), p.2.1 + γ p.2, p.2.2)

theorem hasDerivAt_pushPoint {φ : ℝ → ℝ} {γ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hγ : ContDiff ℝ ∞ γ) {c : ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ ∞ c) (s : ℝ) :
    HasDerivAt (fun u => pushPoint φ γ (c u))
      (deriv φ (c s).2.2 * (deriv c s).2.2 * ((c s).1 - 1 / 2) + φ (c s).2.2 * (deriv c s).1,
        (deriv c s).2.1 + fderiv ℝ γ (c s).2 (deriv c s).2, (deriv c s).2.2) s := by
  have h := (hc.differentiable (by simp) s).hasDerivAt
  have h2 := hasFDerivAt_snd.comp_hasDerivAt s h
  have hx := hasFDerivAt_fst.comp_hasDerivAt s h
  have hy := hasFDerivAt_fst.comp_hasDerivAt s h2
  have hz := hasFDerivAt_snd.comp_hasDerivAt s h2
  exact ((((hφ.differentiable (by simp) _).hasDerivAt.comp s hz).mul (hx.sub_const _)).const_add
    _).prodMk ((hy.add ((hγ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h2)).prodMk
      hz)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- A weight of the height and a slide along the horizontal lines which keep a front picture. -/
structure IsDepthPush (D : Diagram A B) (φ : ℝ → ℝ) (γ : ℝ × ℝ → ℝ) : Prop where
  contDiff_weight : ContDiff ℝ ∞ φ
  contDiff_slide : ContDiff ℝ ∞ γ
  weight_mem : ∀ z, φ z ∈ Icc (0 : ℝ) 1
  weight_pos : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    (D.strand r s).2 = (D.strand r' s').2 → (r, s) ≠ (r', s') → 0 < φ (D.strand r s).2.2
  tsupport_subset : tsupport γ ⊆ openSquare \ ⋃ c, (fun q => (D.plaque c q).2) '' unitSquare
  slope : ∀ p, 0 < 1 + fderiv ℝ γ p (1, 0)

namespace IsDepthPush

variable {D : Diagram A B} {φ : ℝ → ℝ} {γ : ℝ × ℝ → ℝ}

theorem slide_eventually_eq_zero (h : D.IsDepthPush φ γ) {p : ℝ × ℝ}
    (hp : p ∉ openSquare \ ⋃ c, (fun q => (D.plaque c q).2) '' unitSquare) :
    γ =ᶠ[𝓝 p] 0 :=
  notMem_tsupport_iff_eventuallyEq.1 fun hm => hp (h.tsupport_subset hm)

theorem slide_eq_zero (h : D.IsDepthPush φ γ) {p : ℝ × ℝ}
    (hp : p ∉ openSquare \ ⋃ c, (fun q => (D.plaque c q).2) '' unitSquare) : γ p = 0 :=
  (h.slide_eventually_eq_zero hp).self_of_nhds

/-- The slide keeps the order along the horizontal lines. -/
theorem strictMono_slide (h : D.IsDepthPush φ γ) (z : ℝ) :
    StrictMono fun y => y + γ (y, z) := by
  refine strictMono_of_deriv_pos fun y => ?_
  have hd : HasDerivAt (fun y => y + γ (y, z)) (1 + fderiv ℝ γ (y, z) (1, 0)) y :=
    (hasDerivAt_id' y).add ((h.contDiff_slide.differentiable (by simp) (y, z)).hasFDerivAt
      |>.comp_hasDerivAt y ((hasDerivAt_id' y).prodMk (hasDerivAt_const y z)))
  rw [hd.deriv]
  exact h.slope (y, z)

/-- The slide maps the open square to itself. -/
theorem slide_mem (h : D.IsDepthPush φ γ) {p : ℝ × ℝ} (hp : p ∈ openSquare) :
    (p.1 + γ p, p.2) ∈ openSquare := by
  obtain ⟨⟨h0, h1⟩, hz⟩ := hp
  have e : ∀ y : ℝ, y ∉ Ioo (0 : ℝ) 1 → γ (y, p.2) = 0 := fun y hy =>
    h.slide_eq_zero fun hm => hy hm.1.1
  refine ⟨⟨?_, ?_⟩, hz⟩
  · simpa [e 0 (by simp)] using h.strictMono_slide p.2 h0
  · simpa [e 1 (by simp)] using h.strictMono_slide p.2 h1

/-- A part of a push is a push. -/
theorem part (h : D.IsDepthPush φ γ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    D.IsDepthPush (fun z => 1 + u * (φ z - 1)) fun p => u * γ p where
  contDiff_weight := contDiff_const.add (contDiff_const.mul (h.contDiff_weight.sub contDiff_const))
  contDiff_slide := contDiff_const.mul h.contDiff_slide
  weight_mem z := by
    obtain ⟨a, b⟩ := h.weight_mem z
    constructor <;> nlinarith [hu.1, hu.2]
  weight_pos r r' s hs s' hs' e hne := by
    have := h.weight_pos r r' s hs s' hs' e hne
    nlinarith [hu.1, hu.2, (h.weight_mem (D.strand r s).2.2).2]
  tsupport_subset := (tsupport_mul_subset_right).trans h.tsupport_subset
  slope p := by
    rw [fderiv_const_mul (h.contDiff_slide.differentiable (by simp) p)]
    show 0 < 1 + u * fderiv ℝ γ p (1, 0)
    rcases le_or_gt 0 (fderiv ℝ γ p (1, 0)) with hle | hlt
    · nlinarith [hu.1]
    · nlinarith [hu.2, h.slope p]

/-- The plane of the centres is kept at the legs. -/
theorem deriv_pushPoint_leg (h : D.IsDepthPush φ γ) (hD : D.IsFrontPicture)
    {c : Fin D.graph.coupons} {top : Bool} {b : Fin D.graph.ribbons × Bool}
    (hb : b ∈ D.graph.legs c top) :
    pushPoint φ γ (D.strand b.1 (level b.2)) = D.strand b.1 (level b.2) ∧
      deriv (fun s => pushPoint φ γ (D.strand b.1 s)) (level b.2) =
        deriv (D.strand b.1) (level b.2) := by
  obtain ⟨xs, -, h2, h3⟩ := D.legs_attached c top
  obtain ⟨⟨i, hi⟩, rfl⟩ := List.mem_iff_get.1 hb
  have hi' : i < xs.length := (List.forall₂_iff_get.1 h3).1 ▸ hi
  obtain ⟨hp, -⟩ := (List.forall₂_iff_get.1 h3).2 i hi hi'
  set b := (D.graph.legs c top).get ⟨i, hi⟩
  have hz : γ =ᶠ[𝓝 (D.strand b.1 (level b.2)).2] 0 := h.slide_eventually_eq_zero fun hm =>
    hm.2 (mem_iUnion.2 ⟨c, (xs.get ⟨i, hi'⟩, level top),
      ⟨Ioo_subset_Icc_self (h2 _ (List.get_mem _ _)), by cases top <;> simp [level]⟩,
      (congrArg Prod.snd hp).symm⟩)
  obtain ⟨hx, hx'⟩ := hD.leg_fst hb
  refine ⟨?_, ?_⟩
  · refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp [pushPoint, hz.self_of_nhds, hx]
  · rw [(hasDerivAt_pushPoint h.contDiff_weight h.contDiff_slide (D.strand_contDiff _) _).deriv,
      hx, hx', hz.fderiv_eq]
    simp
    exact Prod.ext hx'.symm rfl

/-- Near a free end the push does nothing. -/
theorem eventually_pushPoint_free (h : D.IsDepthPush φ γ) (hA : A.IsCentred) (hB : B.IsCentred)
    {b : Fin D.graph.ribbons × Bool} (hb : D.graph.IsFree b) :
    ∀ᶠ s in 𝓝[Icc 0 1] (level b.2),
      pushPoint φ γ (D.strand b.1 s) = D.strand b.1 s := by
  obtain ⟨top, a, ha, -, -, hpt, -, hev⟩ := D.free_end b hb
  have hc : a.1.1 = 1 / 2 := by
    cases top
    · exact (hA a ha).1
    · exact (hB a ha).1
  have hz : γ =ᶠ[𝓝 (D.strand b.1 (level b.2)).2] 0 := h.slide_eventually_eq_zero fun hm => by
    rw [hpt] at hm
    exact absurd hm.1.2 (by cases top <;> simp [level])
  have ht : Tendsto (fun s => (D.strand b.1 s).2) (𝓝[Icc 0 1] (level b.2))
      (𝓝 (D.strand b.1 (level b.2)).2) :=
    (D.strand_contDiff b.1).continuous.snd.continuousWithinAt
  filter_upwards [hev, ht.eventually hz] with s hs hs'
  have e : (D.strand b.1 s).1 = 1 / 2 := hs.1.trans hc
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp [pushPoint, show γ (D.strand b.1 s).2 = 0 from hs', e]

/-- The pushed picture is a diagram. -/
theorem exists_pushedDiagram (h : D.IsDepthPush φ γ) (hD : D.IsFrontPicture)
    (hA : A.IsCentred) (hB : B.IsCentred) (hframe : ∀ r s, D.framing r s = (1, 0, 0)) :
    ∃ D' : Diagram A B, D'.shape = Shape.mk D.graph D.colouring
      (fun r s => pushPoint φ γ (D.strand r s)) (fun _ _ => (1, 0, 0)) D.plaque := by
  have hder := fun r s => (hasDerivAt_pushPoint h.contDiff_weight h.contDiff_slide
    (D.strand_contDiff r) s).deriv
  have hlev : ∀ e : Bool, level e ∈ Icc (0 : ℝ) 1 := fun e => by cases e <;> simp [level]
  refine ⟨{ D with
    strand := fun r s => pushPoint φ γ (D.strand r s)
    framing := fun _ _ => (1, 0, 0)
    boundary_covered := fun top a ha => ?_
    strand_contDiff := fun r => ?_
    framing_contDiff := fun _ => contDiff_const
    framing_independent := fun r s hs => ?_
    annular_periodic := fun r hr => by simp [hD.annular r] at hr
    strand_injective := fun r r' s s' hs hs' e => ?_
    strand_plaque := fun r c s q hs hq e => ?_
    legs_attached := fun c top => ?_
    strand_mem_openCube := fun r s hs hf => ?_
    free_end := fun b hb => ?_ }, rfl⟩
  · obtain ⟨b, hb, e⟩ := D.boundary_covered top a ha
    exact ⟨b, hb, ((h.eventually_pushPoint_free hA hB hb).self_of_nhdsWithin (hlev _)).trans e⟩
  · have := h.contDiff_weight
    have := h.contDiff_slide
    have := D.strand_contDiff r
    unfold pushPoint
    fun_prop
  · have himm : (deriv (fun u => pushPoint φ γ (D.strand r u)) s).2 ≠ 0 := by
      rw [hder]
      intro e
      simp only [Prod.mk_eq_zero] at e
      obtain ⟨e₁, e₂⟩ := e
      refine hD.immersed r s hs (Prod.ext ?_ e₂)
      have e₃ : (deriv (D.strand r) s).2 =
          (deriv (D.strand r) s).2.1 • ((1 : ℝ), (0 : ℝ)) := Prod.ext (by simp) (by simpa using e₂)
      have e₄ : fderiv ℝ γ (D.strand r s).2 (deriv (D.strand r) s).2 =
          (deriv (D.strand r) s).2.1 * fderiv ℝ γ (D.strand r s).2 (1, 0) := by
        conv_lhs => rw [e₃]
        rw [map_smul, smul_eq_mul]
      exact (mul_eq_zero.1 (show (deriv (D.strand r) s).2.1 *
        (1 + fderiv ℝ γ (D.strand r s).2 (1, 0)) = 0 by linear_combination e₁ - e₄)).resolve_right
          (h.slope _).ne'
    refine linearIndependent_of_viewerPart himm ?_
    simp only [viewerPart, zero_mul, one_mul, mul_zero, add_zero, sub_zero]
    refine fun e => himm (Prod.ext (sq_eq_zero_iff.1 ?_) (sq_eq_zero_iff.1 ?_)) <;>
      linarith [sq_nonneg (deriv (fun u => pushPoint φ γ (D.strand r u)) s).2.1,
        sq_nonneg (deriv (fun u => pushPoint φ γ (D.strand r u)) s).2.2]
  · simp only [pushPoint, Prod.mk.injEq] at e
    obtain ⟨ex, ey, ez⟩ := e
    have hy : (D.strand r s).2.1 = (D.strand r' s').2.1 :=
      (h.strictMono_slide (D.strand r s).2.2).injective (ey.trans (by rw [ez]))
    by_cases hne : (r, s) = (r', s')
    · exact ⟨(Prod.mk.inj hne).1, Or.inl (Prod.mk.inj hne).2⟩
    have hpos := h.weight_pos r r' s hs s' hs' (Prod.ext hy ez) hne
    rw [← ez] at ex
    exact D.strand_injective r r' s s' hs hs' (Prod.ext (sub_left_injective
      (mul_left_cancel₀ hpos.ne' (add_left_cancel ex))) (Prod.ext hy ez))
  · obtain ⟨l, r₀, b₀, t, -, -, hu⟩ := hD.upright c
    have e₂ := congrArg Prod.snd e
    refine hD.avoids r c s hs q hq ?_
    have e₃ : (D.strand r s).2.2 = (D.plaque c q).2.2 := (congrArg Prod.snd e₂ :)
    refine Prod.ext ((h.strictMono_slide (D.plaque c q).2.2).injective ?_) e₃
    have e₄ : (D.strand r s).2.1 + γ (D.strand r s).2 = (D.plaque c q).2.1 := congrArg Prod.fst e₂
    show (D.strand r s).2.1 + γ ((D.strand r s).2.1, (D.plaque c q).2.2) =
      (D.plaque c q).2.1 + γ (D.plaque c q).2
    rw [h.slide_eq_zero fun hm => hm.2 (mem_iUnion.2 ⟨c, q, hq, rfl⟩), add_zero, ← e₃]
    exact e₄
  · obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c top
    refine ⟨xs, h1, h2, List.forall₂_iff_get.2
      ⟨(List.forall₂_iff_get.1 h3).1, fun i hi hi' => ?_⟩⟩
    obtain ⟨hp, hd, hdet⟩ := (List.forall₂_iff_get.1 h3).2 i hi hi'
    obtain ⟨q₁, q₂⟩ := h.deriv_pushPoint_leg hD (List.get_mem (D.graph.legs c top) ⟨i, hi⟩)
    exact ⟨q₁.trans hp, by rw [q₂]; exact hd, by rw [hframe] at hdet; exact hdet⟩
  · have hm := D.strand_mem_openCube r s hs hf
    obtain ⟨⟨⟨hx0, hx1⟩, hy⟩, hz⟩ := hm
    obtain ⟨hy', -⟩ := h.slide_mem (p := (D.strand r s).2) ⟨hy, hz⟩
    obtain ⟨p₀, p₁⟩ := h.weight_mem (D.strand r s).2.2
    exact ⟨⟨⟨by simp only [pushPoint]; nlinarith, by simp only [pushPoint]; nlinarith⟩, hy'⟩, hz⟩
  · obtain ⟨top, a, ha, hcol, hdir, hpt, hv, hev⟩ := D.free_end b hb
    have hfix := h.eventually_pushPoint_free hA hB hb
    refine ⟨top, a, ha, hcol, hdir, (hfix.self_of_nhdsWithin (hlev _)).trans hpt,
      (hframe _ _).symm.trans hv, ?_⟩
    filter_upwards [hev, hfix] with s hs hs'
    exact ⟨(congrArg Prod.fst hs').trans hs.1, (congrArg (fun p => p.2.1) hs').trans hs.2.1,
      rfl⟩

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **A pushed front picture** has the same value. -/
theorem exists_pushed (h : D.IsDepthPush φ γ) (hD : D.IsFrontPicture)
    (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)
    (hframe : ∀ r s, D.framing r s = (1, 0, 0)) :
    ∃ D' : Diagram A B, D'.shape = Shape.mk D.graph D.colouring
        (fun r s => pushPoint φ γ (D.strand r s)) (fun _ _ => (1, 0, 0)) D.plaque ∧
      D.presentedVal hθ hA hB = D'.presentedVal hθ hA hB := by
  obtain ⟨D', hD'⟩ := h.exists_pushedDiagram hD hA hB hframe
  refine ⟨D', hD', ?_⟩
  set c : ℝ → ℝ := smoothStep 0 1
  have hc : ∀ u, c u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  have hc0 : c 0 = 0 := smoothStep_of_le zero_lt_one le_rfl
  have hc1 : c 1 = 1 := smoothStep_of_ge zero_lt_one le_rfl
  let F : Family A B univ :=
    { graph := D.graph
      colouring := D.colouring
      strand := fun r w => pushPoint (fun z => 1 + c w.1 * (φ z - 1)) (fun p => c w.1 * γ p)
        (D.strand r w.2)
      framing := fun _ _ => (1, 0, 0)
      plaque := fun k w => D.plaque k w.2
      strand_contDiffOn := fun r => by
        have := h.contDiff_weight
        have := h.contDiff_slide
        have := D.strand_contDiff r
        have : ContDiff ℝ ∞ c := contDiff_smoothStep 0 1
        unfold pushPoint
        exact ContDiff.contDiffOn (by fun_prop)
      framing_contDiffOn := fun _ => contDiff_const.contDiffOn
      plaque_contDiffOn := fun k => ((D.plaque_contDiff k).comp contDiff_snd).contDiffOn
      exists_diagram := fun t _ => (h.part (hc t)).exists_pushedDiagram hD hA hB hframe }
  have e0 : D = F.diagram 0 (mem_univ _) := by
    refine F.eq_diagram _ ?_
    have hf : D.framing = fun _ _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)) :=
      funext fun r => funext fun s => hframe r s
    simp only [F, Family.shapeAt, Diagram.shape, pushPoint, hc0, zero_mul, add_zero, one_mul,
      add_sub_cancel, hf, Prod.mk.eta]
  have e1 : D' = F.diagram 1 (mem_univ _) := F.eq_diagram _ (hD'.trans (by
    simp only [F, Family.shapeAt, pushPoint, hc1, one_mul, add_sub_cancel]))
  rw [e0, e1]
  exact Family.presentedVal_eq hθ hA hB univ F isOpen_univ ordConnected_univ hD.annular 0 1
    (mem_univ _) (mem_univ _)

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The pushed picture is a front picture. -/
theorem isFrontPicture (h : D.IsDepthPush φ γ) (hD : D.IsFrontPicture) {D' : Diagram A B}
    (hD' : D'.shape = Shape.mk D.graph D.colouring
      (fun r s => pushPoint φ γ (D.strand r s)) (fun _ _ => (1, 0, 0)) D.plaque) :
    (D'.ofShape _ hD').IsFrontPicture where
  annular := hD.annular
  upright := hD.upright
  immersed r s hs e := by
    have i₁ := (D'.ofShape _ hD').framing_independent r s hs
    rw [LinearIndependent.pair_iff] at i₁
    have := i₁ 1 (-(deriv ((D'.ofShape _ hD').strand r) s).1) (Prod.ext
      (by simp [Diagram.ofShape, Shape.framing]) (by
        simp only [one_smul, Prod.snd_add, Prod.smul_snd, e]
        simp [Diagram.ofShape, Shape.framing]))
    exact one_ne_zero this.1
  avoids r c s hs q hq e := by
    have e₂ : ((D.strand r s).2.1 + γ (D.strand r s).2, (D.strand r s).2.2) =
        (D.plaque c q).2 := e
    refine hD.avoids r c s hs q hq ?_
    have e₃ : (D.strand r s).2.2 = (D.plaque c q).2.2 := (congrArg Prod.snd e₂ :)
    refine Prod.ext ((h.strictMono_slide (D.plaque c q).2.2).injective ?_) e₃
    show (D.strand r s).2.1 + γ ((D.strand r s).2.1, (D.plaque c q).2.2) =
      (D.plaque c q).2.1 + γ (D.plaque c q).2
    rw [h.slide_eq_zero fun hm => hm.2 (mem_iUnion.2 ⟨c, q, hq, rfl⟩), add_zero, ← e₃]
    exact (congrArg Prod.fst e₂ :)

end IsDepthPush

end RibbonGraphB.Diagram

end
