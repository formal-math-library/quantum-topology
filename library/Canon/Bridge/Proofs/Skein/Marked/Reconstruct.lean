/-
Links of a marked surface with isotopic axes are isotopic.
-/
import Canon.Bridge.Proofs.Skein.Marked.Crossing
import Canon.Bridge.Proofs.Skein.Marked.Flatten
import Canon.Bridge.Proofs.Skein.Marked.PushFamilies
import Canon.Bridge.Proofs.Skein.Marked.Turned

/-!
# The axis determines the link

A parametrised link, made thin about its axis, is moved to thin strips with coefficients that
cross the axis, so two good parametrised links with one axis are isotopic.  Strips with fixed
coefficients follow a family of systems of framed curves, so the class of a link with a given
axis is locally constant along an isotopy of the axis.

## Main results

* `Skein.MarkedBridge.exists_isClassOf`: every system of framed curves is an axis.
* `Skein.MarkedBridge.IsClassOf.unique`: the class depends only on the axis.
* `Skein.MarkedBridge.IsClassOf.of_isIsotopic`: it is constant along isotopies.
* `Skein.MarkedBridge.class_eq_of_isAxis`: links with isotopic axes are isotopic.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {n m n' m' : ℕ}
  {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
  {c' : Fin n' → ℝ × ℝ → F × ℝ} {a' : Fin m' → ℝ × ℝ → F × ℝ}
  {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}
  {loop' : Fin n' → ℝ → FramedPoint F} {arc' : Fin m' → ℝ → FramedPoint F}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : V × F → F}

/-! ### Thinning a parametrised link about its axis -/

/-- A parametrised link made thin about lines through its points over the marked points is a
parametrised link. -/
theorem isMarkedLinkParam_levelThin (h : IsMarkedLinkParam (𝓡∂ 2) B c a)
    {e : Fin m → Bool → ℝ} (he : ∀ j b, e j b = endLevel B (a j) (endTime b)) {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    IsMarkedLinkParam (𝓡∂ 2) B (thinBand r c) (levelThin e r a) := by
  obtain ⟨⟨hc, hs, hd, hi, hb, hdis⟩, hh, huniq, hu⟩ := h
  have hem : ∀ j b, e j b ∈ Icc (-1 : ℝ) 1 ∧ (a j (endTime b, e j b)).1 ∈ B := fun j b => by
    rw [he]
    exact endLevel_spec (huniq j (endTime b) (by cases b <;> simp [endTime]))
  have hrI : r ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hr
  have hm : ∀ j, MapsTo (levelMap (e j) r) bandRect bandRect := fun j =>
    mapsTo_levelMap (fun b => (hem j b).1) hrI
  have himm : ∀ j, ∀ p ∈ bandRect, Injective (fderivWithin ℝ (levelMap (e j) r) bandRect p) := by
    intro j p hp v w hvw
    rw [(hasFDerivAt_levelMap (e j) r p).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_rect p hp)]
      at hvw
    simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.mk.injEq, smul_eq_mul] at hvw
    obtain ⟨h1, h2⟩ := hvw
    rw [h1] at h2
    exact Prod.ext h1 (mul_left_cancel₀ hr.1.ne' (add_left_cancel h2))
  refine ⟨⟨hc.thinBand hr.1 hr.2, fun j => (hs j).comp (contDiff_levelMap _ r).contMDiff.contMDiffOn
      (hm j), fun j p hp => ?_, fun i j p hp q hq e' => ?_, fun j p hp => hb j _ (hm j hp), ?_⟩,
    fun j p hp q hq hpq hpe => hh j _ (hm j hp) _ (hm j hq) hpq hpe, fun j t ht => ?_,
    fun j => isUntwistedBand_comp (hu j) (contDiff_levelMap _ r).contDiffOn (hm j)
      (levelMap_injective hr.1.ne').injOn (himm j) fun _ _ => Iff.rfl⟩
  · rw [levelThin, mfderivWithin_comp p ((hs j).mdifferentiableOn (by simp) _ (hm j hp))
      ((contDiff_levelMap _ r).contMDiff.mdifferentiableWithinAt (by simp)) (hm j)
      (uniqueDiffOn_rect p hp).uniqueMDiffWithinAt, mfderivWithin_eq_fderivWithin]
    exact (hd j _ (hm j hp)).comp (himm j p hp)
  · obtain ⟨rfl, e''⟩ := hi i j _ (hm i hp) _ (hm j hq) e'
    exact ⟨rfl, levelMap_injective hr.1.ne' e''⟩
  · refine hdis.mono ?_ (iUnion_mono fun j => ?_)
    · rintro _ ⟨i, s, t, ht, rfl⟩
      refine ⟨i, s, r * t, ?_, (thinBand_apply r c i s t).symm⟩
      rw [abs_mul, abs_of_pos hr.1]
      exact (mul_le_of_le_one_right hr.1.le ht).trans hr.2
    · rintro _ ⟨p, hp, rfl⟩
      exact mem_image_of_mem _ (hm j hp)
  · obtain ⟨b, rfl⟩ : ∃ b, endTime b = t := by
      rcases ht with rfl | rfl
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    have hfix : levelMap (e j) r (endTime b, e j b) = (endTime b, e j b) := by
      rw [← levelLine_endTime (e j) b, levelMap_line]
    have hmem : ((endTime b, e j b) : ℝ × ℝ) ∈ bandRect := ⟨endTime_mem b, (hem j b).1⟩
    refine ⟨(endTime b, e j b), ⟨hmem, rfl, ?_⟩, fun q ⟨hq, hqt, hqB⟩ =>
      levelMap_injective (e := e j) hr.1.ne' ?_⟩
    · show (a j (levelMap (e j) r (endTime b, e j b))).1 ∈ B
      rw [hfix]
      exact (hem j b).2
    · rw [hfix]
      exact (huniq j (endTime b) (by cases b <;> simp [endTime])).unique ⟨hm j hq, hqt, hqB⟩
        ⟨hmem, rfl, (hem j b).2⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Thinning by a varying amount is a deformation. -/
theorem isSmoothBandDeformation_thinning
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (c i))
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (a j) bandRect)
    {e : Fin m → Bool → ℝ} (hem : ∀ j b, e j b ∈ Icc (-1 : ℝ) 1) {ρ : ℝ → ℝ}
    (hρs : ContDiff ℝ ∞ ρ) (hρ : ∀ u, ρ u ∈ Icc (0 : ℝ) 1) :
    IsSmoothBandDeformation thickeningModel (fun u => thinBand (ρ u) c)
      fun u => levelThin e (ρ u) a := by
  refine ⟨fun i => (hc i).comp (f := fun p : ℝ × ℝ × ℝ => (p.2.1, 0 + ρ p.1 * p.2.2))
    (ContDiff.contMDiff (by fun_prop)), fun j => ?_⟩
  refine (ha j).comp (f := fun p : ℝ × ℝ × ℝ => levelMap (e j) (ρ p.1) p.2)
    (ContDiff.contMDiff ?_).contMDiffOn fun p hp => mapsTo_levelMap (hem j) (hρ p.1) hp.2
  unfold levelMap levelLine
  fun_prop

omit [IsManifold (𝓡∂ 2) ∞ F] [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] in
theorem thinBand_one (c : Fin n → ℝ × ℝ → F × ℝ) : thinBand 1 c = c :=
  funext fun i => funext fun p => by
    obtain ⟨x, y⟩ := p
    rw [thinBand_apply, one_mul]

omit [IsManifold (𝓡∂ 2) ∞ F] [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] in
theorem levelThin_one (e : Fin m → Bool → ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) : levelThin e 1 a = a :=
  funext fun j => funext fun p => by simp [levelThin, levelMap]

/-- A parametrised link has the class of the thinner link. -/
theorem mk_eq_mk_thin (h : IsMarkedLinkParam (𝓡∂ 2) B c a) {e : Fin m → Bool → ℝ}
    (he : ∀ j b, e j b = endLevel B (a j) (endTime b)) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    {L L' : MarkedLink (𝓡∂ 2) B} (hL : L.1 = bandSystemSet c a)
    (hL' : L'.1 = bandSystemSet (thinBand r c) (levelThin e r a)) :
    MarkedLinkClass.mk L = MarkedLinkClass.mk L' := by
  set ρ : ℝ → ℝ := fun u => 1 - Real.smoothTransition u * (1 - r)
  have hρs : ContDiff ℝ ∞ ρ := contDiff_const.sub (Real.smoothTransition.contDiff.mul
      contDiff_const)
  have hρ : ∀ u, ρ u ∈ Ioc (0 : ℝ) 1 := fun u => by
    constructor
    · nlinarith [Real.smoothTransition.le_one u, hr.1, hr.2]
    · nlinarith [Real.smoothTransition.nonneg u, hr.2]
  have hem : ∀ j b, e j b ∈ Icc (-1 : ℝ) 1 := fun j b => by
    rw [he]
    exact (endLevel_spec (h.2.2.1 j (endTime b) (by cases b <;> simp [endTime]))).1
  exact markedLinkClass_eq_of_family
    (isSmoothBandDeformation_thinning h.1.1.1 h.1.2.1 hem hρs fun u => Ioc_subset_Icc_self (hρ u))
    (fun u _ => isMarkedLinkParam_levelThin h he (hρ u))
    (hL.trans (by simp [ρ, thinBand_one, levelThin_one])) (hL'.trans (by simp [ρ]))

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Thinned deformations are deformations. -/
theorem isSmoothBandDeformation_thin {C : ℝ → Fin n → ℝ × ℝ → F × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → F × ℝ} (hd : IsSmoothBandDeformation thickeningModel C A)
    {e : ℝ → Fin m → Bool → ℝ} (he : ∀ j b, ContDiff ℝ ∞ fun u => e u j b)
    (hem : ∀ u j b, e u j b ∈ Icc (-1 : ℝ) 1) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    IsSmoothBandDeformation thickeningModel (fun u => thinBand r (C u))
      fun u => levelThin (e u) r (A u) := by
  refine ⟨fun i => (hd.1 i).comp (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, 0 + r * p.2.2))
    (ContDiff.contMDiff (by fun_prop)), fun j => ?_⟩
  refine (hd.2 j).comp (f := fun p : ℝ × ℝ × ℝ => (p.1, levelMap (e p.1 j) r p.2))
    (ContDiff.contMDiff ?_).contMDiffOn fun p hp =>
    ⟨trivial, mapsTo_levelMap (hem p.1 j) hr hp.2⟩
  have h0 := he j false
  have h1 := he j true
  unfold levelMap levelLine
  fun_prop

variable [T2Space F] [CompactSpace F] (o : ManifoldOrientation (𝓡∂ 2) F)

include o in
/-- Thin bands along a family of germs are links with one class. -/
theorem IsGermFamily.exists_pos_forall_class (hB : B.Finite)
    {C : ℝ → Fin n → ℝ × ℝ → F × ℝ} {A : ℝ → Fin m → ℝ × ℝ → F × ℝ} {e : ℝ → Fin m → Bool → ℝ}
    {loop : ℝ → Fin n → ℝ → FramedPoint F} {arc : ℝ → Fin m → ℝ → FramedPoint F}
    (h : IsGermFamily B C A e loop arc) :
    ∃ r₀ > 0, ∀ r ∈ Ioc (0 : ℝ) r₀, r ≤ 1 ∧ ∃ L : ℝ → MarkedLink (𝓡∂ 2) B,
      (∀ u ∈ Icc (0 : ℝ) 1, IsGoodParam B (thinBand r (C u)) (levelThin (e u) r (A u)) ∧
        IsAxis B (thinBand r (C u)) (levelThin (e u) r (A u)) (loop u) (arc u) ∧
        (L u).1 = bandSystemSet (thinBand r (C u)) (levelThin (e u) r (A u))) ∧
      MarkedLinkClass.mk (L 0) = MarkedLinkClass.mk (L 1) := by
  classical
  obtain ⟨r₀, hr₀, H⟩ := h.exists_pos_forall_thin hB
  refine ⟨r₀, hr₀, fun r hr => ⟨(H r hr).1, ?_⟩⟩
  have hp : ∀ u ∈ Icc (0 : ℝ) 1,
      IsGoodParam B (thinBand r (C u)) (levelThin (e u) r (A u)) := by
    intro u hu
    obtain ⟨hbs, hh, huniq, hgood, hT⟩ := (H r hr).2 u hu
    refine ⟨⟨hbs, hh, huniq, fun j => isUntwistedBand_of_isNormal o (isBandSystem_single_iff.2
      ⟨hbs.2.1 j, hbs.2.2.1 j, fun p hp q hq e' => (hbs.2.2.2.1 j j p hp q hq e').2,
        hbs.2.2.2.2.1 j⟩) (hh j) (hgood j)
      (endLevel_spec (huniq j 0 (.inl rfl))).1 (endLevel_spec (huniq j 1 (.inr rfl))).1
      (hT.2.2.2.2 j)⟩, hgood⟩
  let L : ℝ → MarkedLink (𝓡∂ 2) B := fun u => if hu : u ∈ Icc (0 : ℝ) 1 then
    ⟨_, n, m, _, _, (hp u hu).1, rfl⟩ else MarkedLink.empty (𝓡∂ 2) B
  have hL : ∀ u ∈ Icc (0 : ℝ) 1,
      (L u).1 = bandSystemSet (thinBand r (C u)) (levelThin (e u) r (A u)) := fun u hu => by
    exact congrArg Subtype.val (dif_pos hu)
  refine ⟨L, fun u hu => ⟨hp u hu, ((H r hr).2 u hu).2.2.2.2, hL u hu⟩, ?_⟩
  exact markedLinkClass_eq_of_family (isSmoothBandDeformation_thin h.deformation h.level_smooth
    h.level_mem ⟨hr.1.le, (H r hr).1⟩) (fun u hu => (hp u hu).1)
    (hL 0 (left_mem_Icc.2 zero_le_one)) (hL 1 (right_mem_Icc.2 zero_le_one))

/-! ### The class of an axis -/

/-- The class `κ` has a link with a good parametrisation whose axis is `(loop, arc)`. -/
def IsClassOf (B : Set F) (loop : Fin n → ℝ → FramedPoint F) (arc : Fin m → ℝ → FramedPoint F)
    (κ : MarkedLinkClass (𝓡∂ 2) B) : Prop :=
  ∃ (L : MarkedLink (𝓡∂ 2) B) (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ),
    IsGoodParam B c a ∧ IsAxis B c a loop arc ∧ L.1 = bandSystemSet c a ∧
      MarkedLinkClass.mk L = κ

include o in
/-- **Every system of framed curves is an axis.** -/
theorem exists_isClassOf (hB : B.Finite) (h : IsMarkedCurves B loop arc) :
    ∃ κ, IsClassOf B loop arc κ := by
  obtain ⟨N, P, hP, hspan⟩ := exists_spanning_motion o
  obtain ⟨fl, f, hc⟩ := exists_isCrossing o hP hspan h
  have hfam := isGermFamily_strips (loop := fun _ => loop) (arc := fun _ => arc) hP (fun _ => h)
    (fun i => (h.loops.smooth i).comp contDiff_snd.contMDiff)
    (fun j => (h.smooth j).comp contDiff_snd.contMDiff.contMDiffOn fun _ hz => hz.2)
    (fun _ => hc) (e := fun _ _ _ => 0) (fun _ _ => contDiff_const) fun _ _ _ => by simp
  obtain ⟨r₀, hr₀, H⟩ := hfam.exists_pos_forall_class o hB
  obtain ⟨-, L, hL, -⟩ := H r₀ ⟨hr₀, le_rfl⟩
  obtain ⟨h1, h2, h3⟩ := hL 0 (left_mem_Icc.2 zero_le_one)
  exact ⟨_, L 0, _, _, h1, h2, h3, rfl⟩

omit [T2Space F] [CompactSpace F] in
/-- The class of an axis has a parametrisation with positive frames along the axis. -/
theorem IsClassOf.exists_positive {κ : MarkedLinkClass (𝓡∂ 2) B} (h : IsClassOf B loop arc κ) :
    ∃ (L : MarkedLink (𝓡∂ 2) B) (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ),
      IsGoodParam B c a ∧ IsAxis B c a loop arc ∧ L.1 = bandSystemSet c a ∧
      MarkedLinkClass.mk L = κ ∧
      (∀ i t, 0 < vol o (loop i t).proj.1 (loopVel (c i) (t, 0)) (loopAcross (c i) (t, 0))
        (loop i t).vector) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, 0 < vol o (arc j t).proj.1
        (bandVel (a j) (t, coreLevel B (a j) t)) (bandAcross (a j) (t, coreLevel B (a j) t))
        (arc j t).vector := by
  classical
  obtain ⟨L, c, a, hg, hT, hL, hκ⟩ := h
  obtain ⟨hTm, hl0, hlw, ha0, haw⟩ := id hT
  set εl : Fin n → ℝ := fun i => vol o (c i (0, 0)).1 (loopVel (c i) (0, 0))
    (loopAcross (c i) (0, 0)) (loop i 0).vector
  set εa : Fin m → ℝ := fun j => vol o (a j (0, coreLevel B (a j) 0)).1
    (bandVel (a j) (0, coreLevel B (a j) 0)) (bandAcross (a j) (0, coreLevel B (a j) 0)) (0, 1)
  have hl : ∀ i t, 0 < εl i * vol o (c i (t, 0)).1 (loopVel (c i) (t, 0))
      (loopAcross (c i) (t, 0)) (loop i t).vector := by
    intro i t
    have hq : ContDiff ℝ ∞ fun z : ℝ × ℝ => (((0 : ℝ), z.2, (0 : ℝ)) : ℝ × ℝ × ℝ) := by fun_prop
    have hC : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ fun z : ℝ × ℝ × ℝ => c i z.2 :=
      (hg.1.1.1.1 i).comp contDiff_snd.contMDiff
    have hι : Continuous fun x : ℝ => (((0 : ℝ), x) : ℝ × ℝ) := by fun_prop
    exact vol_mul_pos_of_isPreconnected o isPreconnected_univ
      ((contMDiff_loopDir (C := fun _ => c i) hC hq (1, 0)).continuous.comp hι).continuousOn
      ((contMDiff_loopDir (C := fun _ => c i) hC hq (0, 1)).continuous.comp hι).continuousOn
      (hTm.loops.smooth i).continuous.continuousOn (fun _ _ => rfl)
      (fun y _ => congrArg Prod.fst (hl0 i y))
      (fun y _ => mul_ne_zero (chartSign_ne_zero o _)
        (det3_ne_zero_of_linearIndependent (hlw i y)))
      (mem_univ (0 : ℝ)) (mem_univ t)
  have hlev : ∀ j b, endLevel B (a j) (endTime b) ∈ Icc (-1 : ℝ) 1 := fun j b =>
    (endLevel_spec (uniqueEnd_of_param hg.1 j b)).1
  have ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, 0 < εa j * vol o (a j (t, coreLevel B (a j) t)).1
      (bandVel (a j) (t, coreLevel B (a j) t)) (bandAcross (a j) (t, coreLevel B (a j) t))
      (arc j t).vector := fun j =>
    mul_vol_normal_pos o (isRectBand_of_param hg.1 j) (hg.1.2.1 j) (hg.2 j)
      (contDiff_coreLevel (a j)).contDiffOn (fun t ht => coreLevel_mem hg.1 j ht) (haw j)
  obtain ⟨hp, hset, hT'⟩ := exists_turned hg hT (Equiv.refl _) (fun _ => false)
    (fun j => decide (εa j < 0)) (Equiv.refl _) (fun _ => false) (fun i => decide (εl i < 0))
    hTm (fun i t => by simp [turnSign]) (fun j t _ => by simp [revTime])
  have key : ∀ {ε x : ℝ}, 0 < ε * x → 0 < turnSign (decide (ε < 0)) * x := fun {ε x} h => by
    rcases lt_or_ge ε 0 with hε | hε
    · simp only [hε, decide_true, turnSign, cond_true]
      nlinarith
    · simp only [not_lt.2 hε, decide_false, turnSign, cond_false, one_mul]
      exact (pos_iff_pos_of_mul_pos h).1 (hε.lt_of_ne fun e => by simp [← e] at h)
  refine ⟨L, _, _, hp, hT', hL.trans hset.symm, hκ, fun i t => ?_, fun j t ht => ?_⟩
  · obtain ⟨h1, h2⟩ := loopVel_loopAcross_turn (hg.1.1.1.1 i) false (decide (εl i < 0)) t
    simp only [Equiv.refl_apply]
    rw [h1, h2, show turnSign false = 1 from rfl, one_smul, one_mul, vol_smul_middle, hl0 i t]
    exact key (hl i t)
  · have hl' := coreLevel_turn hg.1 j false (decide (εa j < 0))
      (uniqueEnd_of_param hp.1 j) t
    have hm : (t, turnSign (decide (εa j < 0)) * coreLevel B (a j) t) ∈ bandRect :=
      ⟨ht, turnSign_mul_mem (coreLevel_mem hg.1 j ht) _⟩
    simp only [Equiv.refl_apply]
    rw [hl', show revTime false t = t from rfl,
      bandVel_turn (hg.1.1.2.1 j) _ _ hm, bandAcross_turn (hg.1.1.2.1 j) _ _ hm, rectTurn_level,
      show revTime false t = t from rfl, show turnSign false = 1 from rfl, one_smul,
      vol_smul_middle, ha0 j t ht]
    exact key (ha j t ht)

/-- A positive parametrisation has the class of the strips with coefficients crossing its
axis. -/
theorem exists_pos_forall_mk_eq_strips (hB : B.Finite) (hP : IsMotion P)
    {fl : Fin n → ℝ → V × ℝ} {f : Fin m → ℝ → V × ℝ} (hc : IsCrossing o P loop arc fl f)
    (hg : IsGoodParam B c a) (hT : IsAxis B c a loop arc)
    (hlpos : ∀ i t, 0 < vol o (loop i t).proj.1 (loopVel (c i) (t, 0)) (loopAcross (c i) (t, 0))
      (loop i t).vector)
    (hapos : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, 0 < vol o (arc j t).proj.1
      (bandVel (a j) (t, coreLevel B (a j) t)) (bandAcross (a j) (t, coreLevel B (a j) t))
      (arc j t).vector)
    {L : MarkedLink (𝓡∂ 2) B} (hL : L.1 = bandSystemSet c a) :
    ∃ r₀ > 0, ∀ r ∈ Ioc (0 : ℝ) r₀, ∃ L' : MarkedLink (𝓡∂ 2) B,
      L'.1 = bandSystemSet (thinBand r (stripLoops P fl loop))
        (levelThin (fun _ _ => 0) r (stripArcs P f (fun _ _ => 0) arc)) ∧
      MarkedLinkClass.mk L = MarkedLinkClass.mk L' := by
  obtain ⟨hTm, hl0, -, ha0, -⟩ := id hT
  have hcs := hg.1.1.1.1
  have has := hg.1.1.2.1
  set e₀ : Fin m → Bool → ℝ := fun j b => endLevel B (a j) (endTime b)
  have he₀ : ∀ j b, e₀ j b ∈ Icc (-1 : ℝ) 1 := fun j b =>
    (endLevel_spec (uniqueEnd_of_param hg.1 j b)).1
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ u, 1 - σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one u), sub_le_self _ (Real.smoothTransition.nonneg u)⟩
  have hσs : ContDiff ℝ ∞ fun u => 1 - σ u := contDiff_const.sub Real.smoothTransition.contDiff
  have hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      fun z : ℝ × ℝ => loop i z.2 := fun i => (hTm.loops.smooth i).comp contDiff_snd.contMDiff
  have hΨ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun z : ℝ × ℝ => arc j z.2) (univ ×ˢ Icc 0 1) := fun j =>
    (hTm.smooth j).comp contDiff_snd.contMDiff.contMDiffOn fun _ hz => hz.2
  -- from the link to strips at the levels of the link
  have h1 := isGermFamily_moved o hP (loop := fun _ => loop) (arc := fun _ => arc) (fun _ => hTm)
    hc.loop_smooth hc.periodic hc.arc_smooth hc.end_zero (fun _ => hc.loop_pos)
    (fun _ => hc.arc_pos) hσs hσ (e := fun _ => e₀) (fun _ _ => contDiff_const) (fun _ => he₀)
    (isSmoothBandDeformation_thinning hcs has he₀ hσs hσ)
    (fun u i s x => by simp [thinBand_apply, hg.1.1.1.2.1 i])
    (fun u j p hp hpe => (hg.1.1.2.2.2.2.1 j _ (mapsTo_levelMap (he₀ j) (hσ u) hp)).2 hpe)
    (fun u j p hp q hq hpq hpe => hg.1.2.1 j _ (mapsTo_levelMap (he₀ j) (hσ u) hp) _
      (mapsTo_levelMap (he₀ j) (hσ u) hq) hpq hpe)
    (fun u i t => by rw [thinBand_apply, mul_zero]; exact hl0 i t)
    (fun u j t ht => by rw [levelThin, comp_apply, levelMap_line]; exact ha0 j t ht)
    (fun u i t => ⟨_, (loopVel_loopAcross_thinBand (hcs i) _ t).2, by
      rw [curveVelocity_of_core (hcs i) (hl0 i) t]; exact hlpos i t⟩)
    (fun u j t ht => ⟨bandAcross (a j) (t, coreLevel B (a j) t), by
      rw [levelThin, bandAcross_levelMap (has j) (he₀ j) (hσ u) ⟨ht, levelLine_mem (he₀ j) ht⟩,
        levelMap_line]
      rfl, by
      rw [arcVelocity_of_line (has j) (e := e₀ j) (he₀ j) (ha0 j) ht]
      exact (vol_add_smul_left o _ _ _ _ _).symm ▸ hapos j t ht⟩)
  -- to strips at the level zero
  have h2 := isGermFamily_strips hP (loop := fun _ => loop) (arc := fun _ => arc) (fun _ => hTm)
    hΦ hΨ (fun _ => hc) (e := fun u j b => (1 - σ u) * e₀ j b)
    (fun j b => hσs.mul contDiff_const) fun u j b => abs_le.1 (by
      rw [abs_mul, abs_of_nonneg (hσ u).1]
      exact mul_le_one₀ (hσ u).2 (abs_nonneg _) (abs_le.2 (he₀ j b)))
  obtain ⟨r₁, hr₁, H1⟩ := h1.exists_pos_forall_class o hB
  obtain ⟨r₂, hr₂, H2⟩ := h2.exists_pos_forall_class o hB
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun r hr => ?_⟩
  obtain ⟨hr1, L₁, hL₁, hc₁⟩ := H1 r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
  obtain ⟨-, L₂, hL₂, hc₂⟩ := H2 r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have e0 : 1 - σ 0 = 1 := by simp [σ]
  have e1 : 1 - σ 1 = 0 := by simp [σ]
  have hmid : L₁ 1 = L₂ 0 := by
    refine Subtype.ext ((hL₁ 1 h1I).2.2.trans (Eq.trans ?_ (hL₂ 0 h0I).2.2.symm))
    simp only [e0, e1, one_mul]
    have eC : (fun i => moved P (fl i) (fun _ => 0) 0 (thinBand 0 c i)) =
        stripLoops P fl loop := funext fun i => funext fun ⟨x, y⟩ => by
      simp [stripLoops, moved, thinBand_apply, hl0 i x]
    rw [eC]
    refine bandSystemSet_congr fun j p hp => ?_
    have hm := mapsTo_levelMap (he₀ j) ⟨hr.1.le, hr1⟩ hp
    have hG : levelThin e₀ 0 a j (levelMap (e₀ j) r p) = (arc j (levelMap (e₀ j) r p).1).proj := by
      rw [ha0 j _ hm.1]
      simp [levelThin, levelMap]
      rfl
    simp only [levelThin, stripArcs, moved, comp_apply] at hG ⊢
    rw [hG]
  refine ⟨L₂ 1, ?_, ?_⟩
  · rw [(hL₂ 1 h1I).2.2]
    simp [e1]
  · rw [← hc₂, ← hmid, ← hc₁]
    refine mk_eq_mk_thin hg.1 (e := e₀) (fun _ _ => rfl) ⟨hr.1, hr1⟩ hL ?_
    rw [(hL₁ 0 h0I).2.2]
    have eM : ∀ (g : ℝ × ℝ → F × ℝ) (φ : ℝ → V × ℝ) (L : ℝ → ℝ), moved P φ L 1 g = g :=
      fun g φ L => funext fun p => by simp [moved, pushMap_zero hP]
    simp [e0, eM, thinBand_one, levelThin_one]

include o in
/-- **The class depends only on the axis.** -/
theorem IsClassOf.unique (hB : B.Finite) {κ κ' : MarkedLinkClass (𝓡∂ 2) B}
    (h : IsClassOf B loop arc κ) (h' : IsClassOf B loop arc κ') : κ = κ' := by
  obtain ⟨N, P, hP, hspan⟩ := exists_spanning_motion o
  obtain ⟨L, c, a, hg, hT, hL, rfl, hl, ha⟩ := h.exists_positive o
  obtain ⟨L', c', a', hg', hT', hL', rfl, hl', ha'⟩ := h'.exists_positive o
  obtain ⟨fl, f, hc⟩ := exists_isCrossing o hP hspan hT.1
  obtain ⟨r₁, hr₁, H₁⟩ := exists_pos_forall_mk_eq_strips o hB hP hc hg hT hl ha hL
  obtain ⟨r₂, hr₂, H₂⟩ := exists_pos_forall_mk_eq_strips o hB hP hc hg' hT' hl' ha' hL'
  obtain ⟨M, hM, e⟩ := H₁ (min r₁ r₂) ⟨lt_min hr₁ hr₂, min_le_left _ _⟩
  obtain ⟨M', hM', e'⟩ := H₂ (min r₁ r₂) ⟨lt_min hr₁ hr₂, min_le_right _ _⟩
  rw [e, e', Subtype.ext (hM.trans hM'.symm)]

include o in
/-- **The class is constant along a family of axes.** -/
theorem IsClassOf.eq_of_family (hB : B.Finite) {loop : ℝ → Fin n → ℝ → FramedPoint F}
    {arc : ℝ → Fin m → ℝ → FramedPoint F} (hT : ∀ u, IsMarkedCurves B (loop u) (arc u))
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ fun z : ℝ × ℝ => loop z.1 i z.2)
    (hΨ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun z : ℝ × ℝ => arc z.1 j z.2) (univ ×ˢ Icc 0 1))
    {κ κ' : MarkedLinkClass (𝓡∂ 2) B} (h : IsClassOf B (loop 0) (arc 0) κ)
    (h' : IsClassOf B (loop 1) (arc 1) κ') : κ = κ' := by
  obtain ⟨N, P, hP, hspan⟩ := exists_spanning_motion o
  choose K hK using fun u => exists_isClassOf o hB (hT u)
  have hloc : IsLocallyConstant K := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u₀
    obtain ⟨fl, f, hc⟩ := exists_isCrossing o hP hspan (hT u₀)
    obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 (eventually_isCrossing hP hT hΦ hΨ hc)
    filter_upwards [Metric.ball_mem_nhds u₀ hδ] with v hv
    set w : ℝ → ℝ := fun x => u₀ + Real.smoothTransition x * (v - u₀)
    have hws : ContDiff ℝ ∞ w :=
      contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
    have hw : ∀ x, dist (w x) u₀ < δ := fun x => by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul,
        abs_of_nonneg (Real.smoothTransition.nonneg x)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one x)).trans_lt hv
    have hre : ContDiff ℝ ∞ fun z : ℝ × ℝ => ((w z.1, z.2) : ℝ × ℝ) :=
      (hws.comp contDiff_fst).prodMk contDiff_snd
    have hfam := isGermFamily_strips (loop := fun x => loop (w x)) (arc := fun x => arc (w x))
      hP (fun x => hT (w x)) (fun i => (hΦ i).comp hre.contMDiff)
      (fun j => (hΨ j).comp hre.contMDiff.contMDiffOn fun _ hz => ⟨trivial, hz.2⟩)
      (fun x => H (hw x)) (e := fun _ _ _ => 0) (fun _ _ => contDiff_const) fun _ _ _ => by simp
    obtain ⟨r₀, hr₀, H'⟩ := hfam.exists_pos_forall_class o hB
    obtain ⟨-, L, hL, hLc⟩ := H' r₀ ⟨hr₀, le_rfl⟩
    obtain ⟨g0, T0, s0⟩ := hL 0 (left_mem_Icc.2 zero_le_one)
    obtain ⟨g1, T1, s1⟩ := hL 1 (right_mem_Icc.2 zero_le_one)
    have e0 : w 0 = u₀ := by simp [w]
    have e1 : w 1 = v := by simp [w]
    rw [← e1, ← e0, (hK (w 1)).unique o hB ⟨L 1, _, _, g1, T1, s1, rfl⟩,
      (hK (w 0)).unique o hB ⟨L 0, _, _, g0, T0, s0, rfl⟩, hLc]
  rw [h.unique o hB (hK 0), h'.unique o hB (hK 1)]
  exact hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ 0) (mem_univ 1)

omit [T2Space F] [CompactSpace F] in
/-- A renumbered and turned axis has the same class. -/
theorem IsClassOf.turned {κ : MarkedLinkClass (𝓡∂ 2) B} (h : IsClassOf B loop arc κ)
    (e : Fin m' ≃ Fin m) (r : Fin m' → Bool) (e' : Fin n' ≃ Fin n) (r' : Fin n' → Bool)
    (hT : IsMarkedCurves B loop' arc')
    (hl : ∀ i t, loop' i t = loop (e' i) (turnSign (r' i) * t))
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, arc' j t = arc (e j) (revTime (r j) t)) :
    IsClassOf B loop' arc' κ := by
  obtain ⟨L, c, a, hg, hA, hL, hκ⟩ := h
  obtain ⟨hg', hset, hA'⟩ :=
    exists_turned hg hA e r (fun _ => false) e' r' (fun _ => false) hT hl ha
  exact ⟨L, _, _, hg', hA', hL.trans hset.symm, hκ⟩

include o in
/-- **Isotopic axes have one class.** -/
theorem IsClassOf.of_isIsotopic (hB : B.Finite) {T T' : MarkedCurves F B}
    (h : T.IsIsotopic T') {κ κ' : MarkedLinkClass (𝓡∂ 2) B}
    (hκ : IsClassOf B T.loop T.arc κ) (hκ' : IsClassOf B T'.loop T'.arc κ') : κ = κ' := by
  induction h generalizing κ κ' with
  | refl T => exact hκ.unique o hB hκ'
  | symm _ _ _ ih => exact (ih hκ' hκ).symm
  | trans _ U _ _ _ ih ih' =>
    obtain ⟨κ₀, h₀⟩ := exists_isClassOf o hB U.isMarkedCurves
    exact (ih hκ h₀).trans (ih' h₀ hκ')
  | rel T T' h =>
    obtain ⟨e, r, e', r', Φ, Ψ, hΦ, hΨ, hT, hΦ0, hΨ0, hΦ1, hΨ1⟩ := h
    refine IsClassOf.eq_of_family o hB (loop := fun u i t => Φ i (u, t))
      (arc := fun u j t => Ψ j (u, t)) hT hΦ hΨ
      (hκ.turned (Equiv.refl _) (fun _ => false) (Equiv.refl _) (fun _ => false) (hT 0)
        (fun i t => by simp [hΦ0, turnSign]) fun j t ht => by simp [hΨ0 j t ht, revTime])
      (hκ'.turned e r e' r' (hT 1) (fun i t => ?_) fun j t ht => hΨ1 j t ht)
    rw [hΦ1]
    cases r' i <;> simp [turnSign]

include o in
/-- **Links with isotopic axes have one class.** -/
theorem class_eq_of_isAxis (hB : B.Finite) (h : IsGoodParam B c a) (h' : IsGoodParam B c' a')
    {L L' : MarkedLink (𝓡∂ 2) B} (hL : L.1 = bandSystemSet c a)
    (hL' : L'.1 = bandSystemSet c' a') (hT : IsAxis B c a loop arc)
    (hT' : IsAxis B c' a' loop' arc')
    (hi : (⟨n, m, loop, arc, hT.1⟩ : MarkedCurves F B).IsIsotopic
      ⟨n', m', loop', arc', hT'.1⟩) :
    MarkedLinkClass.mk L = MarkedLinkClass.mk L' :=
  IsClassOf.of_isIsotopic o hB hi ⟨L, c, a, h, hT, hL, rfl⟩ ⟨L', c', a', h', hT', hL', rfl⟩

end Skein.MarkedBridge
