/-
The ends of a good band and the existence of normals.
-/
import Canon.Bridge.Proofs.Skein.Marked.Normals
import Canon.Bridge.Proofs.Skein.Marked.GoodPush
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.VerticalPoint
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Normals of untwisted bands

An untwisted good band has the upward vector on one side at both ends: in the flat band it is
transversal throughout, and at an end the side is fixed by the end and the inward direction.
Hence a transversal field along any line of levels which is upward at the ends exists, and is
chosen by a partition of unity among the coefficients of a spanning motion.

## Main results

* `Skein.MarkedBridge.vol_up_mul_pos_of_isUntwistedBand`: the two ends of an untwisted good band
  have one sign.
* `Skein.MarkedBridge.vol_up_mul_pos_of_isNormal`: so do the ends of a band with a normal.
* `Skein.MarkedBridge.exists_isNormal`: untwisted good bands have normals.
* `Skein.MarkedBridge.pushMap`: a motion of the surface together with a change of height; its
  derivative at the parameter zero is `liftVec`.
-/

noncomputable section

open Set Filter Function Module Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {g : ℝ × ℝ → F × ℝ}

/-- The velocities of one band form smooth fields. -/
theorem contMDiffOn_bandDir_self (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect)
    (v : ℝ × ℝ) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun p => (⟨g p, bandDir g v p⟩ : FramedPoint F)) bandRect :=
  contMDiffOn_bandDir (A := fun _ => g)
    (hg.comp contDiff_snd.contMDiff.contMDiffOn fun _ hz => hz.2)
    (q := fun p : ℝ × ℝ => ((0 : ℝ), p)) (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ hp => hp) v

/-- The upward field along a band. -/
theorem contMDiffOn_up (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun p => (⟨g p, ((0, 1) : Vec3)⟩ : FramedPoint F)) bandRect :=
  contMDiffOn_vertPoint (contMDiff_fst.comp_contMDiffOn hg) (contMDiff_snd.comp_contMDiffOn hg)
    contMDiffOn_const

/-! ### Motions with changes of height -/

section PushMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : V × F → F}

/-- A motion of the surface together with a change of height. -/
def pushMap (P : V × F → F) (q : (V × ℝ) × F × ℝ) : F × ℝ :=
  (P (q.1.1, q.2.1), q.2.2 + q.1.2)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The motion with change of height is smooth. -/
theorem contMDiff_pushMap (hP : IsMotion P) :
    ContMDiff (𝓘(ℝ, V × ℝ).prod thickeningModel) thickeningModel ∞ (pushMap P) :=
  (hP.contMDiff.comp ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk
    (contMDiff_fst.comp contMDiff_snd))).prodMk
    ((contMDiff_snd.comp contMDiff_snd).add (contDiff_snd.contMDiff.comp contMDiff_fst))

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- At parameter zero it is the identity. -/
theorem pushMap_zero (hP : IsMotion P) (z : F × ℝ) : pushMap P (0, z) = z :=
  Prod.ext (hP.zero z.1) (add_zero z.2)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The derivative of `pushMap` in the parameter at the parameter zero. -/
theorem mfderiv_pushMap_zero (hP : IsMotion P) (z : F × ℝ) (c : V × ℝ) :
    (mfderiv 𝓘(ℝ, V × ℝ) thickeningModel (fun c => pushMap P (c, z)) 0 c : Vec3) =
      (pushVec P z.1 c.1, c.2) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, V × ℝ) (𝓡∂ 2) (fun c : V × ℝ => P (c.1, z.1)) 0
      ((mfderiv 𝓘(ℝ, V) (𝓡∂ 2) (fun v => P (v, z.1)) 0).comp (ContinuousLinearMap.fst ℝ V ℝ)) :=
    HasMFDerivAt.comp (g := fun v => P (v, z.1)) (0 : V × ℝ)
      ((hP.contMDiff_orbit z.1).mdifferentiableAt (by simp)).hasMFDerivAt
      hasFDerivAt_fst.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, V × ℝ) 𝓘(ℝ) (fun c : V × ℝ => z.2 + c.2) 0
      (ContinuousLinearMap.snd ℝ V ℝ) :=
    (hasFDerivAt_snd.const_add z.2).hasMFDerivAt
  rw [show (fun c => pushMap P (c, z)) = fun c : V × ℝ => (P (c.1, z.1), z.2 + c.2) from rfl,
    (h1.prodMk h2).mfderiv]
  rfl

end PushMap

variable (o : ManifoldOrientation (𝓡∂ 2) F)

/-- The volume with the upward vector last. -/
theorem vol_up (x : F) (a b : Vec3) :
    vol o x a b (0, 1) = chartSign o x * SmoothDisc.cross a.1 b.1 := by
  rw [vol, det3_up, one_mul]

theorem vol_swap_left (x : F) (a b c : Vec3) : vol o x b a c = -vol o x a b c := by
  rw [vol, vol, det3_swap_left, mul_neg]

/-- On a connected parameter set all volumes of a field of frames without zero volume have one
sign. -/
theorem vol_mul_pos_of_isPreconnected {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {A B C : X → FramedPoint F} (hA : ContinuousOn A s)
    (hB : ContinuousOn B s) (hC : ContinuousOn C s)
    (hAB : ∀ q ∈ s, (B q).proj.1 = (A q).proj.1) (hAC : ∀ q ∈ s, (C q).proj.1 = (A q).proj.1)
    (hne : ∀ q ∈ s, vol o (A q).proj.1 (A q).vector (B q).vector (C q).vector ≠ 0) {z q : X}
    (hz : z ∈ s) (hq : q ∈ s) :
    0 < vol o (A z).proj.1 (A z).vector (B z).vector (C z).vector *
      vol o (A q).proj.1 (A q).vector (B q).vector (C q).vector := by
  rcases (hne z hz).lt_or_gt with h | h
  · have e : ∀ y ∈ s, vol o (B y).proj.1 (B y).vector (A y).vector (C y).vector =
        -vol o (A y).proj.1 (A y).vector (B y).vector (C y).vector := fun y hy => by
      rw [hAB y hy, vol_swap_left]
    have h' := forall_vol_pos_of_isPreconnected o hs hB hA hC (fun y hy => (hAB y hy).symm)
      (fun y hy => (hAC y hy).trans (hAB y hy).symm)
      (fun y hy => by rw [e y hy]; exact neg_ne_zero.2 (hne y hy)) hz (by
        rw [e z hz]; exact neg_pos.2 h) q hq
    rw [e q hq] at h'
    exact mul_pos_of_neg_of_neg h (neg_pos.1 h')
  · exact mul_pos h (forall_vol_pos_of_isPreconnected o hs hA hB hC hAB hAC hne hz h q hq)

/-- Where a band is flat the upward vector is transversal to it. -/
theorem vol_up_ne_zero_of_isFlatBand (hg : IsRectBand (𝓡∂ 2) g) (hf : IsFlatBand (𝓡∂ 2) g)
    {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    vol o (g p).1 (bandVel g p) (bandAcross g p) (0, 1) ≠ 0 := by
  rw [vol_up]
  refine mul_ne_zero (chartSign_ne_zero o _) fun h => ?_
  set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (g q).1) bandRect p with hDdef
  have hinj : Injective D := hf p hp
  have hd : ∀ v : ℝ × ℝ, D v = (bandDir g v p).1 := fun v => by
    have h' := ((hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ)) (g p)).comp_hasMFDerivWithinAt p
      ((hg.smooth.mdifferentiableOn (by simp)) p hp).hasMFDerivWithinAt).mfderivWithin
      (uniqueDiffOn_rect p hp).uniqueMDiffWithinAt
    exact DFunLike.congr_fun h' v
  have key : ∀ i, D ((bandAcross g p).1 i, -(bandVel g p).1 i) = 0 := by
    intro i
    rw [show ((bandAcross g p).1 i, -(bandVel g p).1 i) =
      (bandAcross g p).1 i • ((1 : ℝ), (0 : ℝ)) + (-(bandVel g p).1 i) • ((0 : ℝ), (1 : ℝ)) by
        simp, map_add, map_smul, map_smul, show D (1, 0) = (bandVel g p).1 from hd _,
      show D (0, 1) = (bandAcross g p).1 from hd _]
    simp only [SmoothDisc.cross] at h
    ext j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  have h0 : (bandAcross g p).1 = 0 := by
    ext i
    simpa using congrArg Prod.fst (hinj ((key i).trans (map_zero D).symm))
  exact one_ne_zero (congrArg Prod.snd (hinj (((hd (0, 1)).trans h0).trans (map_zero D).symm)))

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocity across an end depends only on the end. -/
theorem bandAcross_eq_of_eqOn {g' : ℝ × ℝ → F × ℝ} (hg : IsRectBand (𝓡∂ 2) g)
    (hg' : IsRectBand (𝓡∂ 2) g') {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (h : ∀ b ∈ Icc (-1 : ℝ) 1, g (p.1, b) = g' (p.1, b)) :
    bandAcross g p = bandAcross g' p := by
  have hline : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun b : ℝ => ((p.1, b) : ℝ × ℝ))
      (Icc (-1) 1) p.2 ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)).hasMFDerivAt.hasMFDerivWithinAt
  have hm : Icc (-1 : ℝ) 1 ⊆ (fun b : ℝ => ((p.1, b) : ℝ × ℝ)) ⁻¹' bandRect :=
    fun b hb => ⟨hp.1, hb⟩
  have h1 := (HasMFDerivWithinAt.comp (g := g) p.2
    ((hg.smooth.mdifferentiableOn (by simp)) p hp).hasMFDerivWithinAt hline hm)
  have h2 := (HasMFDerivWithinAt.comp (g := g') p.2
    ((hg'.smooth.mdifferentiableOn
        (by simp)) p hp).hasMFDerivWithinAt hline hm).congr_of_eventuallyEq
      (f₁ := fun b => g (p.1, b)) (eventually_nhdsWithin_of_forall fun b hb => h b hb) (h p.2 hp.2)
  have e := UniqueMDiffWithinAt.eq (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) p.2 hp.2)) h1 h2
  exact DFunLike.congr_fun e (1 : ℝ)

/-- **The ends of an untwisted good band have one sign.** -/
theorem vol_up_mul_pos_of_isUntwistedBand (hg : IsRectBand (𝓡∂ 2) g)
    (hh : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (g p).2 = (g q).2)
    (hgood : IsGood g) (hu : IsUntwistedBand (𝓡∂ 2) g) {p q : ℝ × ℝ} (hp : p ∈ bandRect)
    (hpe : p.1 = 0 ∨ p.1 = 1) (hq : q ∈ bandRect) (hqe : q.1 = 0 ∨ q.1 = 1) :
    0 < vol o (g p).1 (bandVel g p) (bandAcross g p) (0, 1) *
      vol o (g q).1 (bandVel g q) (bandAcross g q) (0, 1) := by
  obtain ⟨G, -, hb, he, -, hf⟩ := hu
  have h1 : IsRectBand (𝓡∂ 2) (G 1 0) :=
    isBandSystem_single_iff.1 (hb 1 (right_mem_Icc.2 zero_le_one))
  have same : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 →
      0 < vol o (g p).1 (bandVel g p) (bandAcross g p) (0, 1) *
        vol o (G 1 0 p).1 (bandVel (G 1 0) p) (bandAcross (G 1 0) p) (0, 1) := by
    intro p hp hpe
    have hend : ∀ b ∈ Icc (-1 : ℝ) 1, G 1 0 (p.1, b) = g (p.1, b) := fun b hb =>
      he 1 (right_mem_Icc.2 zero_le_one) (p.1, b) ⟨hp.1, hb⟩ hpe
    have ha : bandAcross (G 1 0) p = bandAcross g p := bandAcross_eq_of_eqOn h1 hg hp hend
    have hx : (G 1 0 p).1 = (g p).1 := congrArg Prod.fst (hend p.2 hp.2)
    have hn := vol_end_ne_zero o hg hh hgood hp hpe
    have hn' := vol_up_ne_zero_of_isFlatBand o h1 hf hp
    obtain ⟨ha0, -⟩ := bandAcross_end hg hh hp hpe
    simp only [vol_up, hx, ha] at hn hn' ⊢
    have hc : ∀ a : Vec3, SmoothDisc.cross a.1 (bandAcross g p).1 =
        a.1 0 * (bandAcross g p).1 1 := fun a => by
      rw [SmoothDisc.cross, ha0, mul_zero, sub_zero]
    simp only [hc, mul_ne_zero_iff] at hn hn' ⊢
    obtain ⟨hs, hv, hx1⟩ := hn
    have hb0 := bandVel_normal_sign hg.smooth hp
      (TangleStack.mem_boundary_prod_real_iff.1 ((hg.boundary_iff p hp).2 hpe))
    have hb1 := bandVel_normal_sign h1.smooth hp
      (TangleStack.mem_boundary_prod_real_iff.1 ((h1.boundary_iff p hp).2 hpe))
    have hvv : 0 < (bandVel g p).1 0 * (bandVel (G 1 0) p).1 0 := by
      rcases hpe with h | h <;> rw [h] at hb0 hb1 <;> norm_num at hb0 hb1
      · exact mul_pos (hb0.lt_of_ne hv.symm) (hb1.lt_of_ne hn'.2.1.symm)
      · exact mul_pos_of_neg_of_neg (hb0.lt_of_ne hv) (hb1.lt_of_ne hn'.2.1)
    have hsq : 0 < (chartSign o (g p).1 * (bandAcross g p).1 1) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero hs hx1)
    nlinarith [mul_pos hvv hsq]
  have hmid := vol_mul_pos_of_isPreconnected o (X := ℝ × ℝ) (s := bandRect)
    convex_rect.isPreconnected
    (contMDiffOn_bandDir_self h1.smooth (1, 0)).continuousOn
    (contMDiffOn_bandDir_self h1.smooth (0, 1)).continuousOn
    (contMDiffOn_up h1.smooth).continuousOn (fun _ _ => rfl) (fun _ _ => rfl)
    (fun y hy => vol_up_ne_zero_of_isFlatBand o h1 hf hy) hp hq
  have h12 := mul_pos (same p hp hpe) (same q hq hqe)
  change 0 < vol o _ (bandVel (G 1 0) p) (bandAcross (G 1 0) p) (0, 1) *
    vol o _ (bandVel (G 1 0) q) (bandAcross (G 1 0) q) (0, 1) at hmid
  nlinarith [h12, hmid]

include o in
/-- **The ends of a band with a normal have one sign.** -/
theorem vol_up_mul_pos_of_isNormal (hg : IsRectBand (𝓡∂ 2) g)
    (hh : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (g p).2 = (g q).2)
    (hgood : IsGood g) {σ : ℝ → ℝ} (hσ : ContDiffOn ℝ ∞ σ (Icc 0 1))
    (hσm : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Icc (-1 : ℝ) 1) {w : ℝ → Vec3} (hw : IsNormal g σ w) :
    0 < vol o (g (0, σ 0)).1 (bandVel g (0, σ 0)) (bandAcross g (0, σ 0)) (0, 1) *
      vol o (g (1, σ 1)).1 (bandVel g (1, σ 1)) (bandAcross g (1, σ 1)) (0, 1) := by
  have h := mul_vol_normal_pos o hg hh hgood hσ hσm hw 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨c, hc, e⟩ : ∃ c > (0 : ℝ), w 1 = (0, c) := hw.2.2 true
  rw [e, show ((0, c) : Vec3) = c • ((0, 1) : Vec3) by simp, vol_smul_right,
    mul_left_comm] at h
  exact (pos_iff_pos_of_mul_pos h).1 hc

/-! ### Selections -/

/-- A smooth selection of convex sets which are locally nonempty in common. -/
theorem exists_contDiff_selection {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {C : ℝ → Set W} (hC : ∀ t, Convex ℝ (C t)) (h : ∀ t, ∃ c, ∀ᶠ y in 𝓝 t, c ∈ C y) :
    ∃ f : ℝ → W, ContDiff ℝ ∞ f ∧ ∀ t, f t ∈ C t := by
  obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (n := (⊤ : ℕ∞)) 𝓘(ℝ) hC h
  exact ⟨f, contMDiff_iff_contDiff.1 f.contMDiff, hf⟩

/-- Some vector is transversal to two independent ones. -/
theorem exists_vol_ne_zero (x : F) {a b : Vec3} (h : LinearIndependent ℝ ![a, b]) :
    ∃ w, vol o x a b w ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_linearIndependent_cons_of_lt_finrank (n := 2) h
    (show 2 < Module.finrank ℝ Vec3 by simp)
  have h3 : LinearIndependent ℝ ![a, b, w] := by
    have e : Fin.cons w ![a, b] ∘ ![1, 2, 0] = ![a, b, w] := by
      funext i
      fin_cases i <;> rfl
    exact e ▸ hw.comp ![1, 2, 0] (by decide)
  exact ⟨w, mul_ne_zero (chartSign_ne_zero o _) (det3_ne_zero_of_linearIndependent h3)⟩

include o in
/-- **Untwisted good bands have normals.** -/
theorem exists_isNormal [T2Space F] [CompactSpace F]
    (hg : IsBandSystem thickeningModel (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ) ![g])
    (hh : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (g p).2 = (g q).2)
    (hgood : IsGood g) (hu : IsUntwistedBand (𝓡∂ 2) g) {s₀ s₁ : ℝ}
    (h₀ : s₀ ∈ Icc (-1 : ℝ) 1) (h₁ : s₁ ∈ Icc (-1 : ℝ) 1) :
    ∃ w, IsNormal g (levelLine s₀ s₁) w := by
  have hR : IsRectBand (𝓡∂ 2) g := isBandSystem_single_iff.1 hg
  obtain ⟨N, P, hP, hspan⟩ := exists_spanning_motion o
  set σ := levelLine s₀ s₁
  have hσm : MapsTo σ (Icc 0 1) (Icc (-1) 1) := fun t ht =>
    (convex_Icc (-1 : ℝ) 1) h₀ h₁ (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hσs : ContDiff ℝ ∞ σ :=
    ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
  set y : ℝ → F × ℝ := fun t => g (t, σ t)
  set Vl : ℝ → Vec3 := fun t => bandVel g (t, σ t)
  set Ac : ℝ → Vec3 := fun t => bandAcross g (t, σ t)
  have hl : ContinuousOn (fun t : ℝ => ((t, σ t) : ℝ × ℝ)) (Icc 0 1) :=
    continuousOn_id.prodMk hσs.continuous.continuousOn
  have hm : MapsTo (fun t : ℝ => ((t, σ t) : ℝ × ℝ)) (Icc 0 1) bandRect :=
    fun t ht => ⟨ht, hσm ht⟩
  set r := vol o (y 0).1 (Vl 0) (Ac 0) (0, 1)
  have hr : ∀ t, t = 0 ∨ t = 1 → 0 < r * vol o (y t).1 (Vl t) (Ac t) (0, 1) := by
    intro t ht
    refine vol_up_mul_pos_of_isUntwistedBand o hR hh hgood hu
      (hm (left_mem_Icc.2 zero_le_one)) (.inl rfl) (hm ?_) ht
    rcases ht with rfl | rfl <;> simp
  set C : ℝ → Set ((Fin N → ℝ) × ℝ) := fun t =>
    {c | t ∈ Icc (0 : ℝ) 1 → 0 < r * vol o (y t).1 (Vl t) (Ac t) (liftVec P (y t) c).vector} ∩
      {c | t = 0 ∨ t = 1 → c.1 = 0 ∧ 0 < c.2}
  have hC : ∀ t, Convex ℝ (C t) := by
    refine fun t => Convex.inter ?_ ?_
    · by_cases h : t ∈ Icc (0 : ℝ) 1
      · simpa [h] using convex_setOf_vol_liftVec_pos o P (y t) (Vl t) (Ac t) r
      · simp [h, convex_univ]
    · intro c hc d hd α β hα hβ hαβ ht
      obtain ⟨hc1, hc2⟩ := hc ht
      obtain ⟨hd1, hd2⟩ := hd ht
      refine ⟨by simp [hc1, hd1], ?_⟩
      show 0 < α * c.2 + β * d.2
      rcases hα.eq_or_lt with rfl | hα'
      · rw [zero_add] at hαβ; subst hαβ; simpa using hd2
      · nlinarith [mul_pos hα' hc2, mul_nonneg hβ hd2.le]
  have hopen : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1,
      0 < r * vol o (y t).1 (Vl t) (Ac t) (liftVec P (y t) c).vector →
      ∀ᶠ t' in 𝓝 t, t' ∈ Icc (0 : ℝ) 1 →
        0 < r * vol o (y t').1 (Vl t') (Ac t') (liftVec P (y t') c).vector := by
    intro c t ht h
    have hsm : ∀ t', vol o (y t').1 (Vl t') (Ac t') (liftVec P (y t') (r • c)).vector =
        r * vol o (y t').1 (Vl t') (Ac t') (liftVec P (y t') c).vector := fun t' =>
      vol_liftVec_smul o P _ _ _ _ _ _
    have := eventually_vol_pos o
      (((contMDiffOn_bandDir_self hR.smooth (1, 0)).continuousOn.comp hl hm) t ht)
      (((contMDiffOn_bandDir_self hR.smooth (0, 1)).continuousOn.comp hl hm) t ht)
      (((contMDiff_liftVec hP).continuous.comp_continuousOn
        (((hR.smooth.continuousOn.comp hl hm)).prodMk (continuousOn_const (c := r • c)))) t ht)
      (fun _ _ => rfl) (fun _ _ => rfl) ((hsm t).symm ▸ h)
    filter_upwards [eventually_nhdsWithin_iff.1 this] with t' ht' hmem
    rw [← hsm]
    exact ht' hmem
  have hloc : ∀ t, ∃ c, ∀ᶠ y in 𝓝 t, c ∈ C y := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    swap
    · refine ⟨0, ?_⟩
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with t' ht'
      exact ⟨fun h => absurd h ht', fun h => absurd (by
        rcases h with rfl | rfl <;> simp : t' ∈ Icc (0 : ℝ) 1) ht'⟩
    by_cases hte : t = 0 ∨ t = 1
    · refine ⟨((0 : Fin N → ℝ), (1 : ℝ)), ?_⟩
      have e : ∀ t', (liftVec P (y t') ((0 : Fin N → ℝ), (1 : ℝ))).vector = ((0, 1) : Vec3) :=
        fun t' => Prod.ext (map_zero (pushVec P _)) rfl
      filter_upwards [hopen _ t ht ((e t).symm ▸ hr t hte)] with t' ht'
      exact ⟨ht', fun _ => ⟨rfl, one_pos⟩⟩
    · have hti : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.lt_of_ne fun e => hte (.inl e.symm),
        ht.2.lt_of_ne fun e => hte (.inr e)⟩
      have hint : (𝓡∂ 2).IsInteriorPoint (y t).1 :=
        ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => hte
          ((hR.boundary_iff _ (hm ht)).1 (TangleStack.mem_boundary_prod_real_iff.2 hb))
      obtain ⟨w, hw⟩ := exists_vol_ne_zero o (y t).1
        (linearIndependent_bandVel_bandAcross hR (hm ht))
      obtain ⟨v, hv⟩ := (hspan _).1 hint w.1
      have hw' : (liftVec P (y t) (v, w.2)).vector = w := Prod.ext hv rfl
      have hr0 : r ≠ 0 := fun e => by simpa [e] using hr 0 (.inl rfl)
      refine ⟨(r * vol o (y t).1 (Vl t) (Ac t) w) • (v, w.2), ?_⟩
      have hpos : 0 < r * vol o (y t).1 (Vl t) (Ac t) (liftVec P (y t)
          ((r * vol o (y t).1 (Vl t) (Ac t) w) • (v, w.2))).vector := by
        rw [show y t = ((y t).1, (y t).2) from rfl, vol_liftVec_smul]
        show 0 < r * (_ * vol o (y t).1 (Vl t) (Ac t) (liftVec P (y t) (v, w.2)).vector)
        rw [hw', ← mul_left_comm]
        exact mul_self_pos.2 (mul_ne_zero hr0 hw)
      filter_upwards [hopen _ t ht hpos, isOpen_Ioo.mem_nhds hti] with t' ht' ht''
      exact ⟨ht', fun h => by rcases h with rfl | rfl <;> simp at ht''⟩
  obtain ⟨f, hf, hfC⟩ := exists_contDiff_selection hC hloc
  refine ⟨fun t => (liftVec P (y t) (f t)).vector, ?_, fun t ht => ?_, fun b => ?_⟩
  · exact (contMDiff_liftVec hP).comp_contMDiffOn (f := fun t => (y t, f t))
      ((hR.smooth.comp (contDiff_id.prodMk hσs).contMDiff.contMDiffOn hm).prodMk
        hf.contMDiff.contMDiffOn)
  · exact linearIndependent_of_vol_ne_zero o (right_ne_zero_of_mul ((hfC t).1 ht).ne')
  · obtain ⟨h0, hpos⟩ := (hfC (endTime b)).2 (by cases b <;> simp [endTime])
    exact ⟨_, hpos, Prod.ext ((congrArg (pushVec P _) h0).trans (map_zero _)) rfl⟩

end Skein.MarkedBridge
