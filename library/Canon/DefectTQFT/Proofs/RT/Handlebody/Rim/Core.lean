/-
The twist about a rim extends over the outside of the handlebody.
-/
import Canon.Bridge.Proofs.Surface.ModelCurves
import Canon.DefectTQFT.Proofs.RT.Handlebody.Rim.Twist
import Canon.DefectTQFT.Proofs.RT.Handlebody.SliceCircle
import Canon.DefectTQFT.Proofs.RT.Handlebody.TwistUnique

/-!
# The twist about a rim extends over the outside

The middle circle of the annulus of a hole is isotopic to the rim of the hole: the circles of the
lower levels at lower heights interpolate.  So the turn in the hole extends the twist about the
rim.

## Main results

* `DefectTQFT.HandlebodyModel.exists_rimExtension`: the extension.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open DGGPR.StateSpace
open Canon.HandlebodyProfile (rounded edge factor)
open Canon.RegularFunction (incl)
open Canon.StandardCollar (level)
open Canon (SimpleClosedCurve IsIsotopicToIdIn)
open Canon.StandardSurface (rimCircle)

noncomputable section

namespace DefectTQFT.HandlebodyModel

variable {g : ℕ} (j : Fin (g + 1))

/-- **The middle circle of the annulus is isotopic to the rim.** -/
theorem exists_isotopy_rimCircle
    (o : Canon.ManifoldOrientation (𝓡 2) (Canon.HandlebodyProfile.Surface (g + 1))) :
    ∃ h, IsIsotopicToIdIn (𝓡 2) univ h ∧
      h '' (rimAnnulus g j '' {p | (p.2 : ℝ) = 1 / 2}) = rimCircle (g + 1) j := by
  have hL := (Canon.StandardCollar.level_spec (g + 1)).1
  have hs : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 2 := by norm_num
  obtain ⟨hW, -, -⟩ := annulusHeight_mem (j' := j.1) hs
  set zc := annulusHeight j (1 / 2) with hzc
  obtain ⟨-, hb⟩ := rimWindow_bounds hW
  set z : ℝ → ℝ := fun u => zc * (1 - Real.smoothTransition u) with hz
  set ℓ : ℝ → ℝ := fun u => level (g + 1) / 2 * (1 - Real.smoothTransition u) with hℓ
  have hS : ∀ u, 0 ≤ 1 - Real.smoothTransition u ∧ 1 - Real.smoothTransition u ≤ 1 := fun u =>
    ⟨by linarith [Real.smoothTransition.le_one u], by linarith [Real.smoothTransition.nonneg u]⟩
  have hℓ0 : ∀ u, 0 ≤ ℓ u := fun u => mul_nonneg (by linarith) (hS u).1
  have hℓ1 : ∀ u, ℓ u ≤ level (g + 1) / 2 := fun u => mul_le_of_le_one_right (by linarith) (hS u).2
  have hℓz : ∀ u, 0 ≤ ℓ u + z u ^ 2 ∧ ℓ u + z u ^ 2 < edge := fun u => by
    have h2 : z u ^ 2 ≤ zc ^ 2 := by
      rw [hz, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (hS u).1 (hS u).2)
    exact ⟨add_nonneg (hℓ0 u) (sq_nonneg _),
      by linarith [(rimLevel_mem (g := g) hb).2, hℓ1 u]⟩
  set r : ℝ → ℝ := fun u => levelSq (ℓ u + z u ^ 2) with hr
  have hr1 : ∀ u, 1 ≤ r u ∧ r u < 14 / 5 := fun u =>
    ⟨one_le_levelSq (hℓz u).1 (hℓz u).2, by linarith [(levelSq_mem (hℓz u).1 (hℓz u).2).2]⟩
  let w : ℝ × ℝ → ℂ := fun q => (√(r q.1) : ℂ) * (Circle.exp (2 * Real.pi * q.2) : ℂ)
  have hwn : ∀ q, Complex.normSq (w q) = r q.1 := fun q => by
    show Complex.normSq ((√(r q.1) : ℂ) * _) = _
    rw [map_mul, Complex.normSq_ofReal, Circle.normSq_coe, mul_one,
      Real.mul_self_sqrt (by linarith [(hr1 q.1).1])]
  let σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => Skein.ofCoords3 (rimPlace j (w q) (z q.1))
  have hfield : ∀ q, rounded (g + 1) (σ q) = ℓ q.1 := fun q => by
    show rounded (g + 1) (Skein.ofCoords3 (rimPlace j (w q) (z q.1))) = _
    rw [rounded_near_hole j (by rw [rimReading_rimPlace, hwn]; exact (hr1 q.1).2),
      rimReading_rimPlace, hwn, hr]
    simp only [holeProfile_levelSq (hℓz q.1).1 (hℓz q.1).2]
    show ℓ q.1 + z q.1 ^ 2 - z q.1 ^ 2 = _
    ring
  have hlev : ∀ q, 0 ≤ rounded (g + 1) (σ q) ∧ rounded (g + 1) (σ q) < level (g + 1) := fun q => by
    rw [hfield]
    exact ⟨hℓ0 _, by linarith [hℓ1 q.1]⟩
  have hzs : ContDiff ℝ ∞ fun q : ℝ × ℝ => z q.1 :=
    contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst))
  have hw : ContDiff ℝ ∞ w := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => r q.1 := contDiff_iff_contDiffAt.2 fun q => by
      refine (contDiffAt_levelSq (hℓz q.1).1 (hℓz q.1).2).comp
        (f := fun q : ℝ × ℝ => ℓ q.1 + z q.1 ^ 2) q ?_
      exact ((contDiff_const.mul (contDiff_const.sub
        (Real.smoothTransition.contDiff.comp contDiff_fst))).add (hzs.pow 2)).contDiffAt
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (Circle.exp (2 * Real.pi * q.2) : ℂ) := by
      simp only [Circle.coe_exp]
      exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul
        contDiff_const).cexp
    exact (Complex.ofRealCLM.contDiff.comp
      (h1.sqrt fun q => ne_of_gt (by linarith [(hr1 q.1).1]))).mul h2
  have hσ : ContDiff ℝ ∞ σ :=
    Skein.ofCoords3.contDiff.comp (contDiff_rimPlace.comp (hw.prodMk hzs))
  let H : ℝ × ℝ → Canon.HandlebodyProfile.Surface (g + 1) := fun q => foot (g + 1) (σ q)
  have hH : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ H := fun q =>
    (contMDiffAt_foot (hlev q).1 (hlev q).2).comp q hσ.contMDiff.contMDiffAt
  have hper : ∀ u θ, H (u, θ + 1) = H (u, θ) := fun u θ => by
    simp only [H, σ, w, mul_add, mul_one, Circle.exp_add_two_pi]
  have hback : ∀ q, rimReading j (Knot.coords3 (σ q)) = w q := fun q => by
    simp only [σ, Skein.coords3_ofCoords3, rimReading_rimPlace]
  have hinj : ∀ u θ θ', H (u, θ) = H (u, θ') → ∃ m : ℤ, θ' = θ + m := by
    intro u θ θ' e
    have e1 := eq_of_foot_eq (hlev (u, θ)).1 (hlev (u, θ)).2
      ((hfield (u, θ')).trans (hfield (u, θ)).symm) e
    have e2 := (hback (u, θ)).symm.trans
      ((congrArg (fun x => rimReading j (Knot.coords3 x)) e1).trans (hback (u, θ')))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Subtype.ext (mul_left_cancel₀
      (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by linarith [(hr1 u).1] : 0 < r u)).ne') e2)).symm
    exact ⟨m, by nlinarith [Real.pi_pos]⟩
  have himm : ∀ u θ, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun θ => H (u, θ)) θ (1 : ℝ) ≠ 0 := by
    intro u θ h
    have hd : HasDerivAt (fun θ => σ (u, θ)) (deriv (fun θ => σ (u, θ)) θ) θ :=
      ((hσ.comp (contDiff_prodMk_right u)).differentiable (by simp) θ).hasDerivAt
    have hv := velocity_eq_zero_of_foot hd (fun s => hfield (u, s)) (hℓ0 u)
      (by linarith [hℓ1 u]) h
    rw [hv] at hd
    have hLd : DifferentiableAt ℝ (fun x => rimReading j (Knot.coords3 x)) (σ (u, θ)) :=
      ((contDiff_rimReading.differentiable (by simp)) _).comp _ Knot.coords3.differentiableAt
    have h1 := hLd.hasFDerivAt.comp_hasDerivAt θ hd
    rw [map_zero] at h1
    have h2 : HasDerivAt (fun θ : ℝ => w (u, θ)) ((√(r u) : ℂ) *
        ((Circle.exp (2 * Real.pi * θ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I))) θ := by
      have hl : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) θ := by
        simpa using (hasDerivAt_id θ).const_mul (2 * Real.pi)
      have he : HasDerivAt (fun x : ℝ => (Circle.exp (2 * Real.pi * x) : ℂ))
          ((Circle.exp (2 * Real.pi * θ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) θ := by
        simp only [Circle.coe_exp]
        exact (hl.ofReal_comp.mul_const Complex.I).cexp
      exact he.const_mul (√(r u) : ℂ)
    have h3 : HasDerivAt (fun s => w (u, s)) 0 θ :=
      h1.congr_of_eventuallyEq (Eventually.of_forall fun s => (hback (u, s)).symm)
    have := h3.unique h2
    simp [Real.pi_ne_zero, (Real.sqrt_pos.2 (by linarith [(hr1 u).1] : 0 < r u)).ne'] at this
  let δ : ℝ → SimpleClosedCurve (𝓡 2) (Canon.HandlebodyProfile.Surface (g + 1)) := fun u =>
    { toFun := fun θ => H (u, θ)
      contMDiff_toFun := hH.comp (contDiff_prodMk_right u).contMDiff
      periodic := hper u
      injective_mod := hinj u
      immersion := himm u }
  obtain ⟨h, hh, hh1⟩ := Canon.exists_isIsotopicToIdIn_of_family o hH
    (fun u _ => ⟨δ u, fun _ => rfl⟩) hper isOpen_univ fun _ _ _ => mem_univ _
  refine ⟨h, hh, ?_⟩
  -- the two ends
  have hstart : rimAnnulus g j '' {p | (p.2 : ℝ) = 1 / 2} = range fun θ => H (0, θ) := by
    have hr0 : r 0 = rimRadiusSq g zc := by
      simp [hr, hℓ, hz, rimRadiusSq, Real.smoothTransition.zero_of_nonpos le_rfl]
    have hz0 : z 0 = zc := by simp [hz, Real.smoothTransition.zero_of_nonpos le_rfl]
    have key : ∀ θ : ℝ, (collarCoord g (rimPlace j (w (0, θ)) zc)).1 = H (0, θ) := fun θ => by
      have e : rounded (g + 1) (Skein.ofCoords3 (rimPlace j (w (0, θ)) zc)) =
          level (g + 1) / 2 := by
        rw [← hz0, show Skein.ofCoords3 (rimPlace j (w (0, θ)) (z 0)) = σ (0, θ) from rfl, hfield]
        simp [hℓ, Real.smoothTransition.zero_of_nonpos le_rfl]
      obtain ⟨e2, -⟩ := toSpace_outEnd_collarCoord e
      have e3 := spaceCollar_collarCoord (g := g) (by rw [e]; linarith) (by rw [e]; linarith)
      show _ = foot (g + 1) (Skein.ofCoords3 (rimPlace j (w (0, θ)) (z 0)))
      rw [hz0, ← e3]
      conv_rhs => rw [show collarCoord g _ = ((collarCoord g _).1, (0 : ℝ)) from Prod.ext rfl e2]
      exact (foot_spaceCollar _).symm
    have hpos : 0 < √(r 0) := Real.sqrt_pos.2 (by linarith [(hr1 0).1])
    refine Subset.antisymm ?_ (range_subset_iff.2 fun θ => ?_)
    · rintro _ ⟨p, hp, rfl⟩
      set v := annulusReading g j (p.1 : ℂ) (1 / 2)
      refine ⟨Complex.arg v / (2 * Real.pi), ?_⟩
      have hv : Complex.normSq v = r 0 := by
        rw [normSq_annulusReading hs (Circle.normSq_coe _), hr0]
      dsimp only
      rw [← key]
      have e : w (0, Complex.arg v / (2 * Real.pi)) = v := by
        show (√(r 0) : ℂ) * _ = v
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.coe_exp, ← hv, ← Complex.norm_def,
          Complex.norm_mul_exp_arg_mul_I]
      rw [e]
      show _ = (collarCoord g (rimPlace j (annulusReading g j (p.1 : ℂ) p.2)
        (annulusHeight j p.2))).1
      rw [show (p.2 : ℝ) = 1 / 2 from hp]
    · obtain ⟨hp, hpn, -⟩ := annulusCircle_mem (g' := g) (j' := j.1) hs
        (w := 1) Complex.normSq_one
      have hv : Complex.normSq (w (0, θ)) = rimRadiusSq g zc := by rw [hwn]; exact hr0
      set W := discMap (rimRadiusSq g zc) (rimPoint j zc) (w (0, θ))
      have hWn : Complex.normSq W = rimRadiusSq g zc := (normSq_discMap_eq_iff hp hv.le).2 hv
      rw [hr0] at hpos
      refine ⟨(⟨W / (√(rimRadiusSq g zc) : ℂ), ?_⟩, ⟨1 / 2, by norm_num, by norm_num⟩), rfl, ?_⟩
      · show _ ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_def, hWn, Complex.norm_real,
          Real.norm_of_nonneg hpos.le, div_self hpos.ne']
      · dsimp only
        rw [← key]
        show (collarCoord g (rimPlace j (discMap (rimRadiusSq g zc) (-rimPoint j zc)
          (_ * (W / _))) zc)).1 = _
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hpos.ne'),
          discMap_neg_discMap hp hv.le]
  have hend : range (fun θ => H (1, θ)) = rimCircle (g + 1) j := by
    have hr1' : r 1 = 1 := by
      have h0 : ℓ 1 + z 1 ^ 2 = 0 := by
        simp [hℓ, hz, Real.smoothTransition.one_of_one_le le_rfl]
      rw [hr]
      simp only [h0]
      exact (((holeProfile_le_iff le_rfl Canon.HandlebodyProfile.edge_pos 1).2).1
        holeProfile_one).symm
    have hat : Canon.StandardSurface.holeAt (g + 1) j = some j := by
      simp [Canon.StandardSurface.holeAt, Nat.le_of_lt_succ j.2]
    have hz1 : z 1 = 0 := by simp [hz, Real.smoothTransition.one_of_one_le le_rfl]
    refine Subset.antisymm (range_subset_iff.2 fun θ => ?_) ?_
    · have hmem : rounded (g + 1) (σ (1, θ)) = 0 := by
        rw [hfield]; simp [hℓ, Real.smoothTransition.one_of_one_le le_rfl]
      have e : incl (foot (g + 1) (σ (1, θ))) = σ (1, θ) := by
        have h2 : foot (g + 1) (σ (1, θ)) =
            (⟨σ (1, θ), hmem⟩ : Canon.HandlebodyProfile.Surface (g + 1)) :=
          foot_incl (⟨σ (1, θ), hmem⟩ : Canon.HandlebodyProfile.Surface (g + 1))
        rw [h2]; rfl
      have hn : Complex.normSq (w (1, θ)) = 1 := by rw [hwn]; exact hr1'
      show incl (foot (g + 1) (σ (1, θ))) 2 = 0 ∧ _ = 0
      rw [e, hat]
      refine ⟨by simp [σ, rimPlace, hz1, Skein.ofCoords3_apply], ?_⟩
      simp only [σ, rimPlace, factor, hz1, Skein.ofCoords3_apply, holeMiddle]
      rw [Complex.normSq_apply] at hn
      simp
      linarith
    · rintro a ⟨h2, h1⟩
      rw [hat] at h1
      simp only [factor] at h1
      set v : ℂ := ⟨incl a 0 - holeMiddle j, incl a 1⟩
      have hn : Complex.normSq v = 1 := by
        rw [Complex.normSq_mk, holeMiddle]; linarith
      refine ⟨Complex.arg v / (2 * Real.pi), ?_⟩
      have e : w (1, Complex.arg v / (2 * Real.pi)) = v := by
        show (√(r 1) : ℂ) * _ = v
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.coe_exp, hr1', ← hn, ← Complex.norm_def,
          Complex.norm_mul_exp_arg_mul_I]
      show foot (g + 1) (Skein.ofCoords3 (rimPlace j (w _) (z 1))) = a
      rw [e, hz1, show Skein.ofCoords3 (rimPlace j v 0) = incl a by
        ext i
        fin_cases i <;> simp [rimPlace, v, Skein.ofCoords3_apply, h2], foot_incl]
  rw [hstart, ← hend, ← range_comp]
  exact congrArg range (funext hh1)

/-- **The twist about a rim extends over the outside of the handlebody.** -/
theorem exists_rimExtension
    {t : Surface.Mod (Handlebody.surface g).orientation
      (∅ : Set (Handlebody.surface g).carrier)}
    (ht : Surface.IsDehnTwist (Handlebody.surface g).orientation ∅ (rimCircle (g + 1) j) t) :
    ∃ (Ψ : (Complement.bordism g).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
        (Complement.bordism g).carrier)
      (f : (Handlebody.surface g).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Handlebody.surface g).carrier)
      (F : Surface.diffeoGroup (Handlebody.surface g).orientation
        (∅ : Set (Handlebody.surface g).carrier)),
      QuotientGroup.mk F = t ∧ (F : _ ≃ₜ _) = f.toHomeomorph ∧
      (Complement.bordism g).orientation.Preserves (Complement.bordism g).orientation Ψ ∧
      (∀ w, Complement.toSpace g (Ψ.symm w) =
        outsideMap (rimTurn g j (-rimAngle)) (Complement.toSpace g w)) ∧
      ∀ y, Ψ ((Complement.bordism g).inEnd y) = (Complement.bordism g).inEnd (f y) := by
  obtain ⟨Ψ, f, hΨ, hΨ', hbd, F, hF, hFt⟩ := exists_rimTurnDiffeo j
  refine ⟨Ψ, f, F, ?_, hF, hΨ, hΨ', hbd⟩
  obtain ⟨h, hh, hcc⟩ :=
    exists_isotopy_rimCircle j (Canon.StandardCollar.orientation (g + 1))
  have key : ∀ (o : Manifold.Orientation (𝓡 2) (Canon.HandlebodyProfile.Surface (g + 1))),
      o = Canon.StandardSurface.leftOrientation (g + 1) →
      ∀ (c c' : Set (Canon.HandlebodyProfile.Surface (g + 1))), h '' c = c' →
      ∀ s u : Surface.Mod o (∅ : Set (Canon.HandlebodyProfile.Surface (g + 1))),
        Surface.IsDehnTwist o ∅ c s → Surface.IsDehnTwist o ∅ c' u → s = u := by
    rintro o rfl c c' hc s u hs hu
    exact isDehnTwist_left_eq_of_isotopic hh hc hs hu
  exact key _ (DefectTQFT.AGS.handlebodySurface_orientation g) _ _ hcc _ _ hFt ht

end DefectTQFT.HandlebodyModel

end
