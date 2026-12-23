/-
The network of the two-point sphere is fitted to the shell.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.CollarLines
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.Network
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.ShellReading
import Canon.DefectTQFT.Proofs.FRS.Filling.Fitted
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.Cuts

/-!
# The network of the two-point sphere in the shell

The free ends of the network are the starts of the four columns at the poles of the double.  Near
its pole a column is the line of the collar of the mark there, and its framing differs from the
pushed vector of the mark by a positive factor and a multiple of the velocity.

## Main results

* `DefectTQFT.FRS.SphereSketch.isFitted_network`: the network is fitted to the shell.
-/

open CategoryTheory MonoidalCategory DGGPR Set
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.SphereSketch

open Manifold (halfLineMk halfLineCoord_mk_of_nonneg)

/-- Near its pole a column rises at a constant rate in the plane. -/
theorem core_column_pole (b above : Bool) {s : ℝ} (hs : s ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    (Ribbon.column b above).core s = (side above * (1 - s),
      slot above * s + shear (side above * (1 - s)), poleLevel b + scale * s) := by
  have hreach : (Ribbon.column b above).reach = scale := by
    cases above <;> simp [Ribbon.reach, Ribbon.origin, Ribbon.ends]
  have hl : (Ribbon.column b above).levelAt s = poleLevel b + scale * s := by
    rw [Ribbon.levelAt, hreach]
    rfl
  have hseg : segment b (poleLevel b + scale * s) = s := by
    rw [segment, add_sub_cancel_left, mul_div_cancel_left₀ _ scale_pos.ne']
  simp only [Ribbon.core, hl, Ribbon.elevation, Ribbon.place, hseg, level_of_ge above hs.1,
    height_of_le hs.2, columnPlace_of_mem b above hs.1, slot]
  cases above <;> simp

theorem deriv_core_column (b above : Bool) {s : ℝ} (hs : s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    deriv (Ribbon.column b above).core s = (-side above,
      slot above - deriv shear (side above * (1 - s)) * side above, scale) := by
  have hev : (Ribbon.column b above).core =ᶠ[𝓝 s] fun t => (side above * (1 - t),
      slot above * t + shear (side above * (1 - t)), poleLevel b + scale * t) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2)
      fun t ht => core_column_pole b above (Ioo_subset_Icc_self ht)
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun t : ℝ => side above * (1 - t)) (-side above) s := by
    simpa using ((hasDerivAt_id s).const_sub 1).const_mul (side above)
  have h2 := ((contDiff_shear.differentiable (by simp) _).hasDerivAt).comp s h1
  refine (h1.prodMk ((((hasDerivAt_id' s).const_mul (slot above)).add h2).prodMk
    (((hasDerivAt_id' s).const_mul scale).const_add (poleLevel b)))).deriv.trans ?_
  ext <;> simp
  ring

/-- Far from the slice the shear has a constant rate on each side. -/
theorem deriv_shear_side (above : Bool) {s : ℝ} (hs : s < 1 / 2) :
    deriv shear (side above * (1 - s)) = -(2 * side above + scale) := by
  have hlt : (1 : ℝ) / 2 < 1 - s := by linarith
  cases above
  · have hs' : side false * (1 - s) < -(1 / 2) := by
      simp only [side, Bool.false_eq_true, if_false]
      linarith
    have hev : shear =ᶠ[𝓝 (side false * (1 - s))] fun η => (2 - scale) * η :=
      (eventually_lt_nhds hs').mono fun η h => shear_of_neg_le h.le
    rw [hev.deriv_eq, ((hasDerivAt_id' _).const_mul (2 - scale)).deriv]
    simp [side]
    ring
  · have hs' : 1 / 2 < side true * (1 - s) := by
      simp only [side, if_true, one_mul]
      exact hlt
    have hev : shear =ᶠ[𝓝 (side true * (1 - s))] fun η => -(2 + scale) * η :=
      (eventually_gt_nhds hs').mono fun η h => shear_of_le h.le
    rw [hev.deriv_eq, ((hasDerivAt_id' _).const_mul (-(2 + scale))).deriv]
    simp [side]

/-- The height of a ribbon of the network is below one but at the start of a column. -/
theorem elevation_sq (x : Ribbon) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    x.elevation (x.levelAt s) ^ 2 ≤ 1 ∧
      ((∀ b above, x = .column b above → s ≠ 0) → x.elevation (x.levelAt s) ^ 2 < 1) := by
  by_cases hx : ∀ b above, x ≠ .column b above
  · rw [Ribbon.elevation_eq_zero hx]
    norm_num
  push Not at hx
  obtain ⟨b, above, rfl⟩ := hx
  have hreach : (Ribbon.column b above).reach = scale := by
    cases above <;> simp [Ribbon.reach, Ribbon.origin, Ribbon.ends]
  have hg : segment b ((Ribbon.column b above).levelAt s) = s := by
    rw [Ribbon.levelAt, hreach, segment]
    show (poleLevel b + scale * s - poleLevel b) / scale = s
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ scale_pos.ne']
  have hsq : (Ribbon.column b above).elevation ((Ribbon.column b above).levelAt s) ^ 2 =
      height s ^ 2 := by
    show SphereSketch.level above (segment b _) ^ 2 = _
    rw [hg, level_of_ge above (by linarith [hs.1])]
    cases above <;> simp [side]
  rw [hsq]
  have h0 := height_nonneg s
  rcases hs.1.eq_or_lt with rfl | hpos
  · rw [height_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact ⟨by norm_num, fun h => absurd rfl (h b above rfl)⟩
  · have h1 := height_lt_one hpos
    exact ⟨by nlinarith, fun _ => by nlinarith⟩

/-- The lines of the collars of the shell. -/
theorem shellEmbedding_line (above : Bool) (y : S2) {σ : ℝ} (hσ : 0 ≤ σ) :
    shellEmbedding (shellFilling.outCollar (halfLineMk σ, doublePt above y)) =
      (toSheet (translateFun (slid σ • shift above) (sideFlip above y)),
        side above * (1 - slid σ)) := by
  rw [shellEmbedding_outCollar]
  have hu : (halfLineMk σ).1 0 = σ := halfLineCoord_mk_of_nonneg hσ
  have hcyl : ∀ a : Bool, sideCollar a (y, σ) = cylinderSpace
      (translateFun (slid σ • shift a) (sideFlip a y), side a * (1 - slid σ)) := fun a => by
    rw [sideCollar, slide_apply]
    show shellCentre + _ • _ = shellCentre + _ • _
    congr 2
    cases a
    · simp [Canon.Manifold.RadialCollar.radius, sheetRadius, inward, heightRadius, side, slid]
      ring
    · simp only [Canon.Manifold.RadialCollar.radius, sheetRadius, inward, heightRadius, side, slid,
        if_true, ← Real.exp_add]
      ring_nf
  rw [hu]
  have key : shellCollar (doublePt above y, σ) = sideCollar above (y, σ) := by
    cases above <;> rfl
  rw [key, hcyl, spaceCylinder_cylinderSpace]
  rfl

/-- The differential beside a constant. -/
theorem mfderiv_prodMk_const {F : S2 → Sheet} {p : S2} (hF : MDifferentiableAt (𝓡 2) (𝓡∂ 2) F p)
    (h : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun y => (F y, h)) p v :
      EuclideanSpace ℝ (Fin 2) × ℝ) = (mfderiv (𝓡 2) (𝓡∂ 2) F p v, 0) := by
  erw [(hF.hasMFDerivAt.prodMk
    (hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) h p)).mfderiv]
  rfl

/-- The differential of a map followed by the sphere over the half-plane. -/
theorem mfderiv_toSheet_comp {f : S2 → S2} {p : S2} (hf : MDifferentiableAt (𝓡 2) (𝓡 2) f p)
    {q : S2} {v u : EuclideanSpace ℝ (Fin 2)} (hq : f p = q)
    (hu : (mfderiv (𝓡 2) (𝓡 2) f p v : EuclideanSpace ℝ (Fin 2)) = u) :
    (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => toSheet (f y)) p v : EuclideanSpace ℝ (Fin 2)) =
      mfderiv (𝓡 2) (𝓡∂ 2) toSheet q u := by
  subst hq hu
  exact mfderiv_comp_apply p (toSheet.mdifferentiable (by simp) _) hf v

/-- The vector of a mark carried along the line of its column. -/
theorem mfderiv_slide_mark (b above : Bool) (t : ℝ) {f : S2 → S2}
    (hf : ∀ y, f y = translateFun (t • shift above) (sideFlip above y)) {F : S2 → Sheet}
    (hF : ∀ y, F y = toSheet (f y)) :
    (mfderiv (𝓡 2) (𝓡∂ 2) F (polePt b) (poleVec b (0, 1, 0)) : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt (slot above * t, poleLevel b + scale * t)
        (side above / 2, side above / 2 * tilt) := by
  have hw : (0, poleLevel b) + t • shift above =
      planeTilt (slot above * t, poleLevel b + scale * t) := by
    rw [smul_shift_add, mul_comm t, mul_comm t]
  have hv : planeTilt (side above / 2, side above / 2 * tilt) = (side above / 2, 0) := by
    simp [planeTilt_apply, mul_comm]
  have hfs : MDifferentiableAt (𝓡 2) (𝓡 2) f (polePt b) := by
    rw [funext hf]
    exact ((contMDiff_translateFun_right _).comp (contMDiff_sideFlip above)).mdifferentiableAt
      (by simp)
  have hq : f (polePt b) = planePt ((0, poleLevel b) + t • shift above) := by
    rw [hf, sideFlip_polePt, ← planePt_pole b, translateFun_planePt]
    rfl
  rw [funext hF]
  refine (mfderiv_toSheet_comp hfs hq (mfderiv_slide_poleVec above b _ hf)).trans ?_
  rw [hw, ← hv]
  exact (mfderiv_worldPt (slot above * t, poleLevel b + scale * t)
    (side above / 2, side above / 2 * tilt)).symm

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {l r : Bool → C}
  (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A) (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b))
  (a : 𝟙_ C ⟶ l true ⊗ l false) (c : 𝟙_ C ⟶ r true ⊗ r false)

/-- The mark at a pole of a sphere of the double. -/
def sphereMark (b above : Bool) : MarkedPoint C (sphereDouble φ hφ).surface.surface :=
  if above then MarkedPoint.inl (poleMark false l b) else MarkedPoint.inr (poleMark false r b)

omit [RightRigidCategory C] in
theorem sphereMark_mem (b above : Bool) :
    sphereMark φ hφ b above ∈ (sphereDouble φ hφ).surface.marks := by
  cases above
  exacts [Or.inr ⟨_, ⟨b, rfl⟩, rfl⟩, Or.inl ⟨_, ⟨b, rfl⟩, rfl⟩]

omit [RightRigidCategory C] in
theorem exists_sphereMark {m : MarkedPoint C (sphereDouble φ hφ).surface.surface}
    (hm : m ∈ (sphereDouble φ hφ).surface.marks) : ∃ b above, m = sphereMark φ hφ b above := by
  obtain ⟨_, ⟨b, rfl⟩, rfl⟩ | ⟨_, ⟨b, rfl⟩, rfl⟩ := hm
  exacts [⟨b, true, rfl⟩, ⟨b, false, rfl⟩]

omit [RightRigidCategory C] in
theorem sphereMark_pt (b above : Bool) :
    (sphereMark φ hφ b above).pt = doublePt above (polePt b) := by
  cases above <;> rfl

omit [RightRigidCategory C] in
/-- **The pushed vector of a mark on its line**, in the coordinates of the drawing. -/
theorem pushedVec_shell (b above : Bool) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 8) :
    pushedVec (D := sphereDouble φ hφ) shellFilling shellEmbedding (sphereMark φ hφ b above)
        (s / 2) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt (slot above * s, poleLevel b + scale * s)
        (side above / 2, side above / 2 * tilt), 0) := by
  have hW := isConnectingManifold_shell φ hφ
  set σ := s / 2
  set g : S2 ⊕ S2 → Sheet × ℝ := fun y => shellEmbedding (shellFilling.outCollar (halfLineMk σ, y))
  have hcol : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1))
      (fun y => shellFilling.outCollar (halfLineMk σ, y)) (sphereMark φ hφ b above).pt :=
    (shellFilling.isLocalDiffeomorph_outCollar.contMDiff.comp
      (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  refine (mfderiv_comp_apply _ (hW.contMDiff.mdifferentiableAt (by simp)) hcol _).symm.trans ?_
  have hσ : 0 ≤ σ := by positivity
  have hside : ∀ (a : Bool), (fun y => g (doublePt a y)) =
      fun y => (toSheet (translateFun (slid σ • shift a) (sideFlip a y)),
        side a * (1 - slid σ)) := fun a => funext fun y => shellEmbedding_line a y hσ
  have hstep : ∀ a : Bool,
      (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun y => g (doublePt a y)) (polePt b)
        (poleVec b (0, 1, 0)) : EuclideanSpace ℝ (Fin 2) × ℝ) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt (slot a * s, poleLevel b + scale * s)
        (side a / 2, side a / 2 * tilt), 0) := fun a => by
    rw [hside a, slid_of_le (by linarith : s / 2 ≤ 1 / 16), mul_div_cancel₀ s two_ne_zero]
    refine (mfderiv_prodMk_const (((toSheet.contMDiff.comp (contMDiff_translateFun_right _)).comp
      (contMDiff_sideFlip a)).mdifferentiableAt (by simp)) _ _).trans ?_
    exact Prod.ext (mfderiv_slide_mark b a s (fun _ => rfl) fun _ => rfl) rfl
  cases above
  · exact (congrArg (fun v : EuclideanSpace ℝ (Fin 2) =>
      (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g (Sum.inr (polePt b)) v :
        EuclideanSpace ℝ (Fin 2) × ℝ)) (poleVec_eq b (0, 1, 0)).symm).trans
      ((DFunLike.congr_fun (Manifold.mfderiv_comp_inr (I := 𝓡 2)
        (I₂ := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (M := S2) (M' := S2) g (polePt b))
          (poleVec b (0, 1, 0))).symm.trans (hstep false))
  · exact (congrArg (fun v : EuclideanSpace ℝ (Fin 2) =>
      (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g (Sum.inl (polePt b)) v :
        EuclideanSpace ℝ (Fin 2) × ℝ)) (poleVec_eq b (0, 1, 0)).symm).trans
      ((DFunLike.congr_fun (Manifold.mfderiv_comp_inl (I := 𝓡 2)
        (I₂ := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (M := S2) (M' := S2) g (polePt b))
          (poleVec b (0, 1, 0))).symm.trans (hstep true))

/-- The free ends of the network are the starts of the columns. -/
theorem isFree_network_iff (n : Fin (network φ hφ a c).graph.ribbons) (e : Bool) :
    (network φ hφ a c).graph.IsFree (n, e) ↔
      e = false ∧ ∃ b above, ribbonOf φ a c n = .column b above := by
  obtain ⟨x, rfl⟩ : ∃ x, (sketch A φ a c).ribbonNo (-2) (19 / 10) x = n :=
    Equiv.surjective _ n
  have hx : (((sketch A φ a c).ribbonNo (-2) (19 / 10)).symm
      ((sketch A φ a c).ribbonNo (-2) (19 / 10) x)).1 = x.1 :=
    congrArg Subtype.val (Equiv.symm_apply_apply _ x)
  show _ ↔ e = false ∧ ∃ b above,
    (((sketch A φ a c).ribbonNo (-2) (19 / 10)).symm
      ((sketch A φ a c).ribbonNo (-2) (19 / 10) x)).1 = Ribbon.column b above
  rw [hx]
  refine ((sketch A φ a c).isFree_graph_iff (isWindow_sketch A φ a c (by simp [levels])
    (by simp [levels]) (by norm_num)) x e).trans ?_
  show cond e (19 / 10 < x.1.ends.2) (x.1.ends.1 < -2) ↔ _
  generalize (x.1 : Ribbon) = y
  rcases y with ⟨p, t⟩ | p | p | p
  · refine ⟨fun h => ⟨?_, p, t, rfl⟩, ?_⟩
    · cases e
      · rfl
      · cases p <;> cases t <;> norm_num [Ribbon.ends, poleLevel, scale] at h
    · rintro ⟨rfl, -⟩
      cases p <;> cases t <;> norm_num [Ribbon.ends, poleLevel]
  all_goals
    refine ⟨fun h => ?_, fun ⟨_, _, _, h⟩ => nomatch h⟩
    cases p <;> cases e <;> norm_num [Ribbon.ends, poleLevel, scale] at h

omit [RightRigidCategory C] in
/-- Near its pole a column is on the line of its mark, framed on the side of the pushed vector. -/
theorem column_line (b above : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 8)) :
    ∃ β γ : ℝ, 0 < β ∧
      world ((Ribbon.column b above).core s) = shellEmbedding
        (shellFilling.outCollar (halfLineMk (s / 2), (sphereMark φ hφ b above).pt)) ∧
      drawFraming (.column b above) s =
        β • pushedVec (D := sphereDouble φ hφ) shellFilling shellEmbedding
            (sphereMark φ hφ b above) (s / 2) +
          γ • curveVelocity (fun t => world ((Ribbon.column b above).core t)) s := by
  have hI : s ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hO : s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
  refine ⟨4 + 4 * scale, -side above, by linarith [scale_pos], ?_, ?_⟩
  · rw [sphereMark_pt, shellEmbedding_line above _ (by linarith [hs.1]),
      slid_of_le (by linarith [hs.2] : s / 2 ≤ 1 / 16), mul_div_cancel₀ s two_ne_zero,
      core_column_pole b above hI, world, add_sub_cancel_right]
    refine Prod.ext (congrArg toSheet ?_) rfl
    rw [sideFlip_polePt, ← planePt_pole b, translateFun_planePt]
    exact congrArg planePt ((smul_shift_add above b s).trans (by rw [mul_comm s, mul_comm s])).symm
  · let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt (slot above * s, poleLevel b + scale * s)
    have hsh := deriv_shear_side above hO.2
    have key : ∀ (p v : ℝ × ℝ × ℝ) (u : ℝ × ℝ) (t : ℝ),
        (p.2.1 - shear p.1, p.2.2) = (slot above * s, poleLevel b + scale * s) →
        (v.2.1 - deriv shear p.1 * v.1, v.2.2) = u → v.1 = t →
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) world p v :
          EuclideanSpace ℝ (Fin 2) × ℝ) = (L u, t) := by
      intro p v u t hq hu ht
      rw [← hu, ← ht]
      refine (mfderiv_world p v).trans ?_
      rw [hq]
      rfl
    have hq : ((((Ribbon.column b above).core s).2.1 - shear ((Ribbon.column b above).core s).1,
        ((Ribbon.column b above).core s).2.2) : ℝ × ℝ) =
        (slot above * s, poleLevel b + scale * s) := by
      simp [core_column_pole b above hI]
    have h1 : ((Ribbon.column b above).core s).1 = side above * (1 - s) :=
      congrArg Prod.fst (core_column_pole b above hI)
    have hf : drawFraming (.column b above) s = (L (2 * side above + scale, 0), (1 : ℝ)) :=
      key _ _ _ _ hq (by simp [h1, hsh]) rfl
    have hd := deriv_core_column b above hO
    have hv : curveVelocity (fun t => world ((Ribbon.column b above).core t)) s =
        (L (slot above, scale), -side above) :=
      (curveVelocity_world (Ribbon.column b above).contDiff_core h01).trans
        ((congrArg (fun v : ℝ × ℝ × ℝ => (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) world
          ((Ribbon.column b above).core s) v : EuclideanSpace ℝ (Fin 2) × ℝ)) hd).trans
            (key _ _ _ _ hq (by simp [h1, hsh]) rfl))
    refine hf.trans (Eq.trans ?_ (congrArg₂ (fun p v : EuclideanSpace ℝ (Fin 2) × ℝ =>
      (4 + 4 * scale) • p + (-side above) • v)
        (pushedVec_shell φ hφ b above hs.1 hs.2).symm hv.symm))
    show ((L (2 * side above + scale, 0), 1) : EuclideanSpace ℝ (Fin 2) × ℝ) =
      (4 + 4 * scale) • (L (side above / 2, side above / 2 * tilt), (0 : ℝ)) +
        (-side above) • (L (slot above, scale), -side above)
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst]
      rw [← map_smul, ← map_smul, ← map_add]
      refine congrArg L (Prod.ext ?_ ?_) <;>
        cases above <;>
        norm_num [side, slot, tilt, scale]
    · cases above <;> simp [side]

/-- **The network is fitted to the shell.** -/
theorem isFitted_network :
    IsFitted (sphereDouble φ hφ) shellFilling shellEmbedding (network φ hφ a c) := by
  refine ⟨fun n => ⟨drawFraming (ribbonOf φ a c n),
    (contMDiff_drawFraming _).contMDiffOn, fun s _ => ⟨1, 0, one_pos, ?_⟩⟩,
    fun n s hs => ?_, fun n s hs hfree => ?_, ?_, fun m hm => ?_⟩
  · show _ = (1 : ℝ) • drawFraming (ribbonOf φ a c n) s + (0 : ℝ) • _
    rw [one_smul, zero_smul, add_zero]
  · exact (elevation_sq (ribbonOf φ a c n) hs).1
  · refine (elevation_sq (ribbonOf φ a c n) hs).2 fun b above hx => ?_
    exact hfree false ((isFree_network_iff φ hφ a c n false).2 ⟨rfl, b, above, hx⟩)
  · rintro ⟨n, e⟩ hne
    obtain ⟨rfl, b, above, hx⟩ := (isFree_network_iff φ hφ a c n e).1 hne
    refine ⟨sphereMark φ hφ b above, sphereMark_mem φ hφ b above, ?_, ?_, ?_, ?_⟩
    · show _ = (sketch A φ a c).colour (ribbonOf φ a c n)
      rw [hx]
      cases above <;> rfl
    · cases above <;> rfl
    · show world ((ribbonOf φ a c n).core 0) = (sphereDouble φ hφ).incl _
      obtain ⟨-, -, -, hline, -⟩ := column_line φ hφ b above (s := 0) ⟨le_rfl, by norm_num⟩
      rw [hx, hline, zero_div]
      exact (isConnectingManifold_shell φ hφ).outEnd _
    · have hev : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] 0, s ∈ Icc (0 : ℝ) (1 / 8) :=
        (eventually_mem_nhdsWithin.and ((eventually_le_nhds (show (0 : ℝ) < 1 / 8 by norm_num)
          ).filter_mono nhdsWithin_le_nhds)).mono fun s h => ⟨h.1.1, h.2⟩
      refine hev.mono fun s hs => ?_
      obtain ⟨β, γ, hβ, h1, h2⟩ := column_line φ hφ b above hs
      refine ⟨s / 2, β, γ, hβ, ?_, ?_⟩
      · show world ((ribbonOf φ a c n).core s) = _
        rw [hx]
        exact h1
      · show drawFraming (ribbonOf φ a c n) s =
          _ + γ • curveVelocity (fun t => world ((ribbonOf φ a c n).core t)) s
        rw [hx]
        exact h2
  · obtain ⟨b, above, rfl⟩ := exists_sphereMark φ hφ hm
    obtain ⟨n, hn⟩ := ribbonOf_surjective φ a c (.column b above)
    refine ⟨(n, false), (isFree_network_iff φ hφ a c n false).2 ⟨rfl, b, above, hn⟩, ?_⟩
    show world ((ribbonOf φ a c n).core 0) = (sphereDouble φ hφ).incl _
    obtain ⟨-, -, -, hline, -⟩ := column_line φ hφ b above (s := 0) ⟨le_rfl, by norm_num⟩
    rw [hn, hline, zero_div]
    exact (isConnectingManifold_shell φ hφ).outEnd _

end DefectTQFT.FRS.SphereSketch

end
