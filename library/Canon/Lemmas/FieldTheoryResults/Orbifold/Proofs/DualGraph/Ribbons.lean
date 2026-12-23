/-
The dual graph as ribbons and coupons in the bordism.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.DualRibbon

/-!
# The ribbons joined from legs

The ribbons joined from the legs are attached at the squares across the tetrahedra and end at the
marked points dual to the triangles of the ends, so they form the dual graph of the triangulated
bordism.

## Main results

* `FieldTheoryResults.Orbifold.Dual.isAttached_dualStrand`: a leg leaves its square across its base, framed in
  front.
* `FieldTheoryResults.Orbifold.Dual.isDualRibbon_dualStrand`: the ribbons joined from the legs can be those of
  the dual graph.
-/

open Set Filter Function RibbonGraphB BordismB Manifold AbstractSimplicialComplex DefectTQFT
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Dual

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} {t : BordismTriangulation W τ τ'}
  {P L : Fin (orbifoldSystem t).card × Fin 4 → ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier}
  {Q : ∀ k, CouponSquare (T := t.toTriangulation) (orbifoldTet t k) (tetSign t k)}
  (hP : IsDualGerms t P) (hL : ∀ a, IsLeg (Q a.1) a.2.rev (P a) (L a))

include hL in
/-- A scaled velocity and the framing of a leg are independent. -/
theorem linearIndependent_leg (a : Fin (orbifoldSystem t).card × Fin 4) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) {k : ℝ} (hk : k ≠ 0) :
    LinearIndependent ℝ ![k • ((germVelocity (L a) 1 v).2 : EuclideanSpace ℝ (Fin (2 + 1))),
      ((L a v).2 : EuclideanSpace ℝ (Fin (2 + 1)))] := by
  refine LinearIndependent.pair_iff.2 fun c c' h => ?_
  set x := (L a v).1
  set s := orbifoldTet t a.1
  set d := cellVelocity t.toTriangulation s (germVelocity (L a) 1 v)
  set f := cellVelocity t.toTriangulation s (L a v)
  let cv : EuclideanSpace ℝ (Fin (2 + 1)) → ℝ × ℝ × ℝ := fun y =>
    cellVelocity t.toTriangulation s ⟨x, y⟩
  have hadd : ∀ y y', cv (y + y') = cv y + cv y' := cellVelocity_add s x
  have hsmul : ∀ (r : ℝ) y, cv (r • y) = r • cv y := cellVelocity_smul s x
  have e : c • k • cv (germVelocity (L a) 1 v).2 + c' • cv (L a v).2 = 0 :=
    (congrArg₂ (· + ·) ((hsmul c _).trans (congrArg (c • ·) (hsmul k _)))
      (hsmul c' _)).symm.trans ((hadd _ _).symm.trans ((congrArg cv h).trans (cellVelocity_zero x)))
  change c • k • d + c' • f = 0 at e
  have hs := (hL a).sheets v hv
  have hd : d ≠ 0 := fun h' => by
    have hf := (hL a).falls v hv
    rw [show cellVelocity t.toTriangulation s (germVelocity (L a) 1 v) = 0 from h', map_zero] at hf
    exact lt_irrefl _ hf
  have e' := congrArg (fun z => det3 d (sheetRow a.2.rev) z) e
  simp only [smul_smul] at e'
  have hdet : det3 d (sheetRow a.2.rev) ((c * k) • d + c' • f) =
      c' * det3 d (sheetRow a.2.rev) f := by
    simp [det3]
    ring
  have hz : det3 d (sheetRow a.2.rev) 0 = 0 := by simp [det3]
  simp only [hdet, hz] at e'
  have hc' : c' = 0 := (mul_eq_zero.1 e').resolve_right fun h' => by
    change (-1 : ℝ) ^ (a.2.rev : ℕ) * det3 d (sheetRow a.2.rev) f < 0 at hs
    rw [h', mul_zero] at hs
    exact lt_irrefl _ hs
  refine ⟨?_, hc'⟩
  rw [hc', zero_smul, add_zero, smul_smul] at e
  exact (mul_eq_zero.1 ((smul_eq_zero.1 e).resolve_right hd)).resolve_right hk

/-- The side of the line to a face is that on which it leaves its coupon. -/
theorem legSide_eq_outward (a : Fin (orbifoldSystem t).card × Fin 4) :
    legSide (tetSign t a.1) a.2.rev = outward ((orbifoldSystem t).outgoing a) := by
  rw [legSide, pow_succ, ← mul_assoc, tetSign_mul_pow, neg_mul_neg, mul_one]

/-- Where the line to a face leaves its coupon. -/
theorem legStart_zero_eq (a : Fin (orbifoldSystem t).card × Fin 4) :
    legStart (tetSign t a.1) a.2.rev 0 =
      (legPlace a.2.rev, level ((orbifoldSystem t).outgoing a)) := by
  rw [legStart, legSide_eq_outward]
  cases (orbifoldSystem t).outgoing a <;> norm_num [outward, level]

include hL in
/-- The velocity of a leg at its foot. -/
theorem germVelocity_leg_zero (a : Fin (orbifoldSystem t).card × Fin 4) :
    ((germVelocity (L a) 1 0).2 : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (Q a.1).square (legStart (tetSign t a.1) a.2.rev 0)
        ((0 : ℝ), legSide (tetSign t a.1) a.2.rev) := by
  set i := a.2.rev
  set e := tetSign t a.1
  have hline : HasDerivAt (legStart e i) ((0 : ℝ), legSide e i) 0 := by
    refine (hasDerivAt_const (0 : ℝ) (legPlace i)).prodMk ?_
    exact ((((hasDerivAt_id (0 : ℝ)).const_add (1 / 2)).const_mul
      (legSide e i)).const_add (1 / 2)).congr_deriv (mul_one _)
  have hq : legStart e i 0 ∈ wideSquare :=
    legStart_mem (tetSign_eq t a.1) i ⟨le_rfl, by norm_num⟩
  have hev : (fun u => (L a u).1) =ᶠ[𝓝[Icc 0 1] (0 : ℝ)] (Q a.1).square ∘ legStart e i :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨Iio (1 / 4), Iio_mem_nhds (by norm_num),
      fun u hu => (hL a).stretch u ⟨hu.2.1, hu.1.le⟩⟩
  have h := (((mdifferentiableAt_square (Q a.1) hq).hasMFDerivAt.comp (0 : ℝ)
    hline.hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt (s := Icc 0 1)).congr_of_eventuallyEq hev
      ((hL a).stretch 0 ⟨le_rfl, by norm_num⟩)
  refine (DFunLike.congr_fun (h.mfderivWithin
    (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc zero_lt_one) 0
      ⟨le_rfl, zero_le_one⟩)) (1 : ℝ)).trans ?_
  exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (Q a.1).square (legStart e i 0))
    (one_smul ℝ _)

include hP hL in
/-- **A leg leaves its square across its base, framed on the front side.** -/
theorem isAttached_dualStrand (a : Fin (orbifoldSystem t).card × Fin 4) :
    IsAttached (Q a.1).square (dualStrand t L ((orbifoldSystem t).arcOf a))
      (!(orbifoldSystem t).outgoing a) ((orbifoldSystem t).outgoing a) (legPlace a.2.rev) := by
  set s := orbifoldTet t a.1
  set κ := (legPlace a.2.rev, level ((orbifoldSystem t).outgoing a))
  have hκ : legStart (tetSign t a.1) a.2.rev 0 = κ := legStart_zero_eq a
  have hκw : κ ∈ wideSquare :=
    hκ ▸ legStart_mem (tetSign_eq t a.1) a.2.rev ⟨le_rfl, by norm_num⟩
  have hpar : (orbifoldSystem t).arcParam a 0 = level (!(orbifoldSystem t).outgoing a) := by
    rw [arcParam_eq, zero_div, add_zero]
  have h0 : dualStrand t L ((orbifoldSystem t).arcOf a) (level (!(orbifoldSystem t).outgoing a)) =
      L a 0 := by
    rw [← hpar]
    exact dualStrand_arcParam hP hL a ⟨le_rfl, zero_le_one⟩
  have hp0 : (L a 0).1 = (Q a.1).square κ := by
    rw [(hL a).stretch 0 ⟨le_rfl, by norm_num⟩, hκ]
  let V : ℝ × ℝ → EuclideanSpace ℝ (Fin (2 + 1)) := fun w =>
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (Q a.1).square κ w
  have hVsmul : ∀ (r : ℝ) (w : ℝ × ℝ), V (r • w) = r • V w := fun r w =>
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (Q a.1).square κ).map_smul r w
  have hfr := (hL a).front
  rw [hκ, fderiv_cellCoord_square t.isOfClass _ hκw, fderiv_cellCoord_square t.isOfClass _ hκw]
    at hfr
  set z := cellCoord t.toTriangulation s (L a 0).1
  have hin : (L a 0).1 ∈ t.toTriangulation.simplex s.1 :=
    leg_mem_simplex hP hL a ⟨le_rfl, zero_le_one⟩
  have hzo : z ∈ openCell := fun j => by
    rw [bary_cellCoord hin]
    exact (hL a).mem 0 ⟨le_rfl, zero_lt_one⟩ j
  obtain ⟨φ, hφ0, hφd, hφo, h₁, h₂, h₃⟩ := exists_positive_frame t.isOfClass
    t.isFundamentalCycle s hzo hfr
  have hframe : ∀ w, cellFrame t.toTriangulation s z
      (cellVelocity t.toTriangulation s ⟨(Q a.1).square κ, V w⟩) = V w := fun w => by
    rw [← hp0]
    exact cellFrame_cellVelocity t.isOfClass s hin _
  refine ⟨(congrArg Bundle.TotalSpace.proj h0).trans hp0, 0,
    legRate t a * outward ((orbifoldSystem t).outgoing a), _, _, rfl, rfl, ?_, ?_, φ, ?_, hφd, hφo,
    h₁.trans (hframe _), h₂.trans (hframe _), ?_⟩
  · rw [legRate, outward]
    split_ifs <;> norm_num
  · rw [← hpar, mfderivWithin_dualStrand hP hL a ⟨le_rfl, zero_le_one⟩, germVelocity_leg_zero hL a,
      legSide_eq_outward, hκ]
    show (-outward (!(orbifoldSystem t).outgoing a)) • legRate t a •
        V ((0 : ℝ), outward ((orbifoldSystem t).outgoing a)) =
      (0 : ℝ) • V (1, 0) + (legRate t a * outward ((orbifoldSystem t).outgoing a) *
        outward ((orbifoldSystem t).outgoing a)) • V (0, 1)
    rw [show ((0 : ℝ), outward ((orbifoldSystem t).outgoing a)) =
        outward ((orbifoldSystem t).outgoing a) • ((0 : ℝ), (1 : ℝ)) by simp,
      hVsmul, smul_smul, smul_smul, zero_smul, zero_add]
    congr 1
    cases (orbifoldSystem t).outgoing a <;> simp [outward]
  · rw [hφ0, cellPoint_cellCoord hin]
    exact (congrArg Bundle.TotalSpace.proj h0).symm
  · rw [h₃, h0]
    exact cellFrame_cellVelocity t.isOfClass s hin _

/-- The ribbon at a free face runs evenly along the collar near its free end. -/
theorem runsInto_dualStrand {Z : BordismB.ClosedOrientedManifold 2}
    {c : EuclideanHalfSpace 1 × Z.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (hP : IsDualGerms t P) (hL : ∀ a, IsLeg (Q a.1) a.2.rev (P a) (L a))
    {a : Fin (orbifoldSystem t).card × Fin 4} (hm : (orbifoldSystem t).mate a = none)
    {x : Z.carrier} {v : TangentSpace (𝓡 2) x} (hPa : P a = CGP.collarFlow c x v) :
    RunsInto c (dualStrand t L ((orbifoldSystem t).arcOf a)) ((orbifoldSystem t).outgoing a) x
      v := by
  obtain ⟨c₀, hc₀, hfin⟩ := (hL a).final
  have hpar : ∀ s ∈ Icc (0 : ℝ) 1, (orbifoldSystem t).arcParam a
      (1 - |s - level ((orbifoldSystem t).outgoing a)|) = s := fun s hs => by
    rw [arcParam_eq, legRate, hm, if_pos rfl]
    cases (orbifoldSystem t).outgoing a
    · simp [level, outward, abs_of_nonneg hs.1]
      ring
    · simp [level, outward, abs_of_nonpos (sub_nonpos.2 hs.2)]
  have hend : ∀ s ∈ Icc (0 : ℝ) 1, |s - level ((orbifoldSystem t).outgoing a)| ≤ 1 →
      |s - level ((orbifoldSystem t).outgoing a)| ≤ 1 - c₀ →
      dualStrand t L ((orbifoldSystem t).arcOf a) s =
        CGP.collarFlow c x v |s - level ((orbifoldSystem t).outgoing a)| := fun s hs h1 h2 => by
    set d := |s - level ((orbifoldSystem t).outgoing a)|
    have hd : 0 ≤ d := abs_nonneg _
    conv_lhs => rw [← hpar s hs]
    rw [dualStrand_arcParam hP hL a ⟨by linarith, by linarith⟩,
      hfin _ ⟨by linarith, by linarith⟩, hPa, sub_sub_cancel]
  refine ⟨?_, min 1 (1 - c₀), lt_min one_pos (by linarith), 1, one_pos, fun s hs hlt => ?_⟩
  · rw [hend _ (by cases (orbifoldSystem t).outgoing a <;> simp [level]) (by simp)
      (by simpa using hc₀.le), sub_self, abs_zero]
    rfl
  · rw [hend s hs (hlt.le.trans (min_le_left _ _)) (hlt.le.trans (min_le_right _ _)), one_mul]
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (CGP.collarFlow_snd hc _ _ _))

include hP hL in
/-- **The ribbons joined from the legs can be those of the dual graph.** -/
theorem isDualRibbon_dualStrand (r : (orbifoldSystem t).Arc) :
    IsDualRibbon Q r (dualStrand t L r) where
  smooth := contMDiffOn_dualStrand hP hL r
  independent u hu := by
    obtain ⟨a, v, hv, rfl, rfl⟩ := exists_arcParam t r hu
    rw [mfderivWithin_dualStrand hP hL a hv, dualStrand_arcParam hP hL a hv]
    exact linearIndependent_leg hL a hv (legRate_ne_zero t a)
  injOn u hu w hw h := by
    obtain ⟨a, v, hv, rfl, rfl⟩ := exists_arcParam t r hu
    obtain ⟨b, v', hv', hb, rfl⟩ := exists_arcParam t ((orbifoldSystem t).arcOf a) hw
    dsimp only at h
    rw [dualStrand_arcParam hP hL a hv, ← hb, dualStrand_arcParam hP hL b hv'] at h
    exact (arcOf_eq_of_leg_eq hP hL hv hv' h).2
  place u hu := by
    obtain ⟨a, v, hv, rfl, rfl⟩ := exists_arcParam t r hu
    rw [dualStrand_arcParam hP hL a hv]
    refine ⟨_, _, (arcFace_arcOf t a).symm, ?_⟩
    rcases hv.2.eq_or_lt with rfl | hv1
    · exact .inl (leg_one_proj hP hL a)
    · exact .inr ⟨(hL a).mem v ⟨hv.1, hv1⟩, (hL a).quarter v hv⟩
  coupon c u hu q hq h := by
    obtain ⟨a, v, hv, rfl, rfl⟩ := exists_arcParam t r hu
    rw [dualStrand_arcParam hP hL a hv] at h
    have hm := (Q c).mem_cellInterior q (unitSquare_subset_wideSquare hq)
    have hv1 : v < 1 := hv.2.lt_of_ne fun e => by
      subst e
      rw [← h, leg_one_proj hP hL] at hm
      exact facePoint_notMem_cellInterior _ _ _ hm
    obtain rfl : a.1 = c := (orbifoldTet t).injective (eq_of_mem_cellInterior
      ((hL a).mem v ⟨hv.1, hv1⟩) (h ▸ cellInterior_subset _ hm))
    obtain ⟨rfl, rfl⟩ := (hL a).beside (tetSign_eq t a.1) hv hq (by rw [h])
    exact ⟨a.2, rfl, by rw [arcParam_eq, zero_div, add_zero], by rw [legStart_zero_eq]⟩
  attached := by
    rintro a rfl
    exact isAttached_dualStrand hP hL a
  free := by
    rintro a rfl hm
    exact (hP.free a hm).imp
      (fun ⟨q, hq, h⟩ => ⟨q, hq, runsInto_dualStrand W.isLocalDiffeomorph_inCollar hP hL hm h⟩)
      fun ⟨q, hq, h⟩ => ⟨q, hq, runsInto_dualStrand W.isLocalDiffeomorph_outCollar hP hL hm h⟩

end FieldTheoryResults.Orbifold.Dual

end
