/-
The boundary circle of a slice is isotopic to its section of the surface.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.SliceTwist
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CurveIsotopy

/-!
# The boundary circle of a slice on the surface

A point with a small value of the rounded profile has a foot on the surface along the normal
lines.  The feet of the boundary circle of a slice are isotopic to the section of the surface by
the slice: the boundary circles of the lower levels interpolate.

## Main definitions

* `DefectTQFT.HandlebodyModel.foot`: the foot.

## Main results

* `DefectTQFT.HandlebodyModel.SliceTurn.exists_isotopy_sliceCircle`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Canon.HandlebodyProfile (rounded)
open Canon.RegularFunction (incl)
open Canon.StandardCollar (normalMap band climb level)
open Canon (SimpleClosedCurve IsIsotopicToIdIn)

noncomputable section

namespace DefectTQFT.HandlebodyModel

variable {n : ℕ}

/-- The foot on the surface of a point near it, along the normal lines. -/
def foot (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : Canon.HandlebodyProfile.Surface n :=
  (invFunOn (normalMap n) (band n) x).1

theorem foot_normalMap {y : Canon.HandlebodyProfile.Surface n × ℝ} (hy : y ∈ band n) :
    foot n (normalMap n y) = y.1 :=
  congrArg Prod.fst ((Canon.StandardCollar.width_spec n).2.1.leftInvOn_invFunOn hy)

theorem foot_incl (a : Canon.HandlebodyProfile.Surface n) : foot n (incl a) = a := by
  have hw := (Canon.StandardCollar.width_spec n).1
  conv_lhs => rw [show incl a = normalMap n (a, 0) by simp [normalMap]]
  exact foot_normalMap ⟨mem_univ _, by linarith, by linarith⟩

theorem foot_spaceCollar (a : Canon.HandlebodyProfile.Surface n) :
    foot n (Canon.DoubleModel.spaceCollar n (a, 0)) = a := by
  obtain ⟨hy, he⟩ := Canon.StandardCollar.sink_spec n
    (p := Canon.DoubleModel.levelMap n (a, 0)) (Canon.DoubleModel.collarLevel_mem n 0)
  exact (foot_normalMap hy).trans (congrArg Prod.fst he :)

/-- Near the surface the normal lines are smooth coordinates. -/
theorem contMDiffAt_invFunOn_normalMap {x : EuclideanSpace ℝ (Fin 3)} (h0 : 0 ≤ rounded n x)
    (h : rounded n x < level n) :
    ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ (invFunOn (normalMap n) (band n)) x := by
  obtain ⟨y, hy, rfl⟩ := Canon.DoubleModel.exists_normalMap_eq h0 h
  exact (Canon.map_nhds_and_contMDiffAt_invFunOn (Canon.StandardCollar.isOpen_band n)
    (Canon.StandardCollar.contMDiff_normalMap n).contMDiffOn
    (Canon.StandardCollar.width_spec n).2.1 hy
    ((Canon.StandardCollar.width_spec n).2.2.1 y hy)).2

theorem contMDiffAt_foot {x : EuclideanSpace ℝ (Fin 3)} (h0 : 0 ≤ rounded n x)
    (h : rounded n x < level n) : ContMDiffAt (𝓡 3) (𝓡 2) ∞ (foot n) x :=
  contMDiffAt_fst.comp x (contMDiffAt_invFunOn_normalMap h0 h)

/-- A foot and a level determine the point. -/
theorem eq_of_foot_eq {x x' : EuclideanSpace ℝ (Fin 3)} (h0 : 0 ≤ rounded n x)
    (h : rounded n x < level n) (e : rounded n x' = rounded n x) (hf : foot n x = foot n x') :
    x = x' := by
  obtain ⟨y, hy, rfl⟩ := Canon.DoubleModel.exists_normalMap_eq h0 h
  obtain ⟨y', hy', rfl⟩ := Canon.DoubleModel.exists_normalMap_eq (g := n) (q := x')
    (by rwa [e]) (by rwa [e])
  rw [foot_normalMap hy, foot_normalMap hy'] at hf
  rw [Canon.StandardCollar.injOn_climb n hy hy' (Prod.ext hf e.symm)]

/-- Along a curve of constant level the foot stands still only where the curve does. -/
theorem velocity_eq_zero_of_foot {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)}
    {t c : ℝ} (hγ : HasDerivAt γ v t) (hc : ∀ s, rounded n (γ s) = c) (h0 : 0 ≤ c)
    (h : c < level n) (hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s => foot n (γ s)) t (1 : ℝ) = 0) :
    v = 0 := by
  set y := fun s => invFunOn (normalMap n) (band n) (γ s) with hy
  have hmem : ∀ s, y s ∈ band n ∧ normalMap n (y s) = γ s := fun s => by
    obtain ⟨z, hz, e⟩ := Canon.DoubleModel.exists_normalMap_eq (g := n) (q := γ s)
      (by rwa [hc]) (by rwa [hc])
    exact ⟨invFunOn_mem ⟨z, hz, e⟩, invFunOn_eq ⟨z, hz, e⟩⟩
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t := hγ.differentiableAt.mdifferentiableAt
  have hyd : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ)) y t :=
    ((contMDiffAt_invFunOn_normalMap (by rwa [hc]) (by rwa [hc])).mdifferentiableAt (by simp)).comp
      t hγd
  have hcl : climb n ∘ y = fun s => (foot n (γ s), c) := funext fun s => by
    refine Prod.ext rfl ?_
    show rounded n (normalMap n (y s)) = c
    rw [(hmem s).2, hc]
  have h1 := mfderiv_comp t
    ((Canon.StandardCollar.contMDiff_climb n).mdifferentiable (by simp) (y t)) hyd
  rw [hcl] at h1
  have hfd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun s => foot n (γ s)) t := hyd.fst
  have h2 : mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ)) (fun s => (foot n (γ s), c)) t (1 : ℝ) = 0 := by
    rw [mfderiv_prodMk hfd mdifferentiableAt_const, mfderiv_const]
    exact Prod.ext hv rfl
  have h3 : mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ)) y t (1 : ℝ) = 0 :=
    (Canon.StandardCollar.bijective_mfderiv_climb n (hmem t).1).1
      (((congrArg (fun L => L (1 : ℝ)) h1).symm.trans h2).trans (map_zero _).symm)
  have h4 := mfderiv_comp t
    ((Canon.StandardCollar.contMDiff_normalMap n).mdifferentiable (by simp) (y t)) hyd
  rw [show normalMap n ∘ y = γ from funext fun s => (hmem s).2] at h4
  have h5 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ) = 0 :=
    (congrArg (fun L => L (1 : ℝ)) h4).trans
      ((congrArg (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (normalMap n) (y t)) h3).trans (map_zero _))
  rw [mfderiv_eq_fderiv] at h5
  rw [← hγ.deriv, ← fderiv_apply_one_eq_deriv]
  exact h5

namespace SliceTurn

variable {g : ℕ} (S : SliceTurn g)

/-- The squared radius of the boundary circles between the middle level and the level nought. -/
private def lowSq (u : ℝ) : ℝ :=
  (S.edge - level (g + 1) / 2 * (1 - Real.smoothTransition u)) / S.coeff

/-- **The boundary circle of a slice is isotopic to its section of the surface.** -/
theorem exists_isotopy_sliceCircle {t : ℝ} (h0 : (t, 0) ∈ S.domain)
    (hout : ∀ u : ℂ, u ≠ 0 → ∃ s : ℝ, 0 < s ∧ (t, s • u) ∈ S.domain ∧ S.field (t, s • u) ≤ 0)
    (o : Canon.ManifoldOrientation (𝓡 2) (Canon.HandlebodyProfile.Surface (g + 1)))
    (γ : SimpleClosedCurve (𝓡 2) (Canon.HandlebodyProfile.Surface (g + 1)))
    (hγ : ∀ θ, ∃ p ∈ S.domain, p.1 = t ∧ Skein.ofCoords3 (S.place p) = incl (γ θ)) :
    ∃ h, IsIsotopicToIdIn (𝓡 2) univ h ∧
      h '' range (fun z : Circle => (collarCoord g (S.place (S.unround
        (t, √S.rimSq • (z : ℂ))))).1) = γ.range := by
  have hL := (Canon.StandardCollar.level_spec (g + 1)).1
  have hml := S.middle_lt_low
  set ℓ : ℝ → ℝ := fun u => level (g + 1) / 2 * (1 - Real.smoothTransition u) with hℓ
  have hℓ0 : ∀ u, 0 ≤ ℓ u := fun u =>
    mul_nonneg (by linarith) (by linarith [Real.smoothTransition.le_one u])
  have hℓ1 : ∀ u, ℓ u ≤ level (g + 1) / 2 := fun u =>
    mul_le_of_le_one_right (by linarith) (by linarith [Real.smoothTransition.nonneg u])
  have hρ : ∀ u, 0 < S.lowSq u := fun u =>
    div_pos (show 0 < S.edge - ℓ u by linarith [hℓ1 u, S.low_lt_top, S.top_lt_edge]) S.coeff_pos
  let w : ℝ × ℝ → ℝ × ℂ := fun q => (t, √(S.lowSq q.1) • (Circle.exp (2 * Real.pi * q.2) : ℂ))
  have hwn : ∀ q, Complex.normSq (w q).2 = S.lowSq q.1 := fun q => by
    show Complex.normSq (√(S.lowSq q.1) • (Circle.exp (2 * Real.pi * q.2) : ℂ)) = _
    rw [Complex.real_smul, map_mul, Complex.normSq_ofReal, Circle.normSq_coe, mul_one,
      Real.mul_self_sqrt (hρ q.1).le]
  have hwmem : ∀ q, w q ∈ S.roundCoord '' S.domain := fun q => by
    refine S.toSliceField.mem_image_roundCoord (c := ℓ q.1) (by linarith [hℓ1 q.1]) h0
      (hwn q).le fun u hu => ?_
    obtain ⟨s, hs, hd, hf⟩ := hout u hu
    exact ⟨s, hs, hd, hf.trans (hℓ0 _)⟩
  have hfield : ∀ q, rounded (g + 1) (Skein.ofCoords3 (S.place (S.unround (w q)))) = ℓ q.1 := by
    intro q
    obtain ⟨e1, e2⟩ := SliceField.roundCoord_unround (hwmem q)
    rw [← S.field_eq _ e2]
    refine (SliceField.level_le_iff (S := S.toSliceField) (by linarith [hℓ1 q.1]) e2).2.1 ?_
    rw [e1, hwn]
    rfl
  let σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => Skein.ofCoords3 (S.place (S.unround (w q)))
  have hw : ContDiff ℝ ∞ w := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => √(S.lowSq q.1) := by
      refine ContDiff.sqrt ?_ fun q => (hρ q.1).ne'
      exact (contDiff_const.sub (contDiff_const.mul (contDiff_const.sub
        (Real.smoothTransition.contDiff.comp contDiff_fst)))).div_const _
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (Circle.exp (2 * Real.pi * q.2) : ℂ) := by
      simp only [Circle.coe_exp]
      exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul
        contDiff_const).cexp
    exact contDiff_const.prodMk (h1.smul h2)
  have hσ : ContDiff ℝ ∞ σ := by
    refine contDiff_iff_contDiffAt.2 fun q => Skein.ofCoords3.contDiff.contDiffAt.comp q ?_
    obtain ⟨-, e2⟩ := SliceField.roundCoord_unround (hwmem q)
    exact (S.contDiffOn_place.contDiffAt (S.isOpen_domain.mem_nhds e2)).comp q
      ((SliceField.contDiffOn_unround.contDiffAt
        (SliceField.isOpen_image.mem_nhds (hwmem q))).comp q hw.contDiffAt)
  have hback : ∀ q, S.roundCoord (S.coord (Knot.coords3 (σ q))) = w q := fun q => by
    obtain ⟨e1, e2⟩ := SliceField.roundCoord_unround (hwmem q)
    simp only [σ, Skein.coords3_ofCoords3, S.coord_place _ e2, e1]
  let H : ℝ × ℝ → Canon.HandlebodyProfile.Surface (g + 1) := fun q => foot (g + 1) (σ q)
  have hlev : ∀ q, 0 ≤ rounded (g + 1) (σ q) ∧ rounded (g + 1) (σ q) < level (g + 1) := fun q => by
    rw [hfield]
    exact ⟨hℓ0 _, by linarith [hℓ1 q.1]⟩
  have hH : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ H := fun q =>
    (contMDiffAt_foot (hlev q).1 (hlev q).2).comp q hσ.contMDiff.contMDiffAt
  have hper : ∀ u θ, H (u, θ + 1) = H (u, θ) := fun u θ => by
    simp only [H, σ, w, mul_add, mul_one, Circle.exp_add_two_pi]
  have hinj : ∀ u θ θ', H (u, θ) = H (u, θ') → ∃ m : ℤ, θ' = θ + m := by
    intro u θ θ' e
    have e1 := eq_of_foot_eq (hlev (u, θ)).1 (hlev (u, θ)).2
      ((hfield (u, θ')).trans (hfield (u, θ)).symm) e
    have e2 := congrArg Prod.snd ((hback (u, θ)).symm.trans
      ((congrArg (fun x => S.roundCoord (S.coord (Knot.coords3 x))) e1).trans (hback (u, θ'))))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
      (Subtype.ext (smul_right_injective ℂ (Real.sqrt_pos.2 (hρ u)).ne' e2)).symm
    exact ⟨m, by nlinarith [Real.pi_pos]⟩
  have himm : ∀ u θ, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun θ => H (u, θ)) θ (1 : ℝ) ≠ 0 := by
    intro u θ h
    have hd : HasDerivAt (fun θ => σ (u, θ)) (deriv (fun θ => σ (u, θ)) θ) θ :=
      ((hσ.comp (contDiff_prodMk_right u)).differentiable (by simp) θ).hasDerivAt
    have hv := velocity_eq_zero_of_foot hd (fun s => hfield (u, s)) (hℓ0 u)
      (by linarith [hℓ1 u]) h
    rw [hv] at hd
    have hL : DifferentiableAt ℝ (fun x => S.roundCoord (S.coord (Knot.coords3 x)))
        (σ (u, θ)) := by
      obtain ⟨-, e2⟩ := SliceField.roundCoord_unround (hwmem (u, θ))
      refine DifferentiableAt.comp (g := S.roundCoord) _ ?_ (DifferentiableAt.comp (g := S.coord) _
        ?_ Knot.coords3.differentiableAt)
      · simp only [σ, Skein.coords3_ofCoords3, S.coord_place _ e2]
        exact ((SliceField.contDiffOn_roundCoord.contDiffAt
          (S.isOpen_domain.mem_nhds e2))).differentiableAt (by simp)
      · simp only [σ, Skein.coords3_ofCoords3]
        exact ((S.contDiffOn_coord.contDiffAt
          (S.isOpen_region.mem_nhds (S.place_mem e2)))).differentiableAt (by simp)
    have h1 := hL.hasFDerivAt.comp_hasDerivAt θ hd
    rw [map_zero] at h1
    have h2 : HasDerivAt (fun θ : ℝ => (w (u, θ)).2)
        (√(S.lowSq u) •
          ((Circle.exp (2 * Real.pi * θ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I)))
        θ := by
      have hl : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) θ := by
        simpa using (hasDerivAt_id θ).const_mul (2 * Real.pi)
      have he : HasDerivAt (fun x : ℝ => (Circle.exp (2 * Real.pi * x) : ℂ))
          ((Circle.exp (2 * Real.pi * θ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) θ := by
        simp only [Circle.coe_exp]
        exact (hl.ofReal_comp.mul_const Complex.I).cexp
      exact he.const_smul (√(S.lowSq u) : ℝ)
    have h3 : HasDerivAt (fun s => w (u, s)) 0 θ :=
      h1.congr_of_eventuallyEq (Eventually.of_forall fun s => (hback (u, s)).symm)
    have h4 := (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt θ h3
    rw [map_zero] at h4
    have := h4.unique h2
    simp [Real.pi_ne_zero, (Real.sqrt_pos.2 (hρ u)).ne'] at this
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
  have hstart : range (fun z : Circle => (collarCoord g (S.place (S.unround
      (t, √S.rimSq • (z : ℂ))))).1) = range fun θ => H (0, θ) := by
    have key : ∀ θ : ℝ, (collarCoord g (S.place (S.unround
        (t, √S.rimSq • (Circle.exp (2 * Real.pi * θ) : ℂ))))).1 = H (0, θ) := fun θ => by
      have e : S.lowSq 0 = S.rimSq := by
        simp [lowSq, rimSq, Real.smoothTransition.zero_of_nonpos le_rfl]
      have hr := hfield (0, θ)
      simp only [hℓ, Real.smoothTransition.zero_of_nonpos le_rfl, sub_zero, mul_one, w, e] at hr
      obtain ⟨e2, -⟩ := toSpace_outEnd_collarCoord hr
      have e3 := spaceCollar_collarCoord (g := g) (by rw [hr]; linarith) (by rw [hr]; linarith)
      simp only [H, σ, w, e]
      rw [← e3]
      conv_rhs => rw [show collarCoord g _ = ((collarCoord g _).1, (0 : ℝ)) from Prod.ext rfl e2]
      exact (foot_spaceCollar _).symm
    refine Subset.antisymm (range_subset_iff.2 fun z => ?_)
      (range_subset_iff.2 fun θ => ⟨_, key θ⟩)
    refine ⟨Complex.arg z / (2 * Real.pi), ?_⟩
    dsimp only
    rw [← key, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
  have hsub : γ.range ⊆ (δ 1).range := by
    rintro _ ⟨θ₀, rfl⟩
    obtain ⟨p, hp, hpt, he⟩ := hγ θ₀
    have hf : S.field p = 0 := by
      rw [S.field_eq p hp, he]; exact Canon.RegularFunction.toFun_incl (γ θ₀)
    have e1 : S.lowSq 1 = (S.edge - 0) / S.coeff := by
      simp [lowSq, Real.smoothTransition.one_of_one_le le_rfl]
    have hn : Complex.normSq (S.roundCoord p).2 = S.lowSq 1 := by
      rw [e1]
      exact (SliceField.level_le_iff (S := S.toSliceField) (by linarith) hp).2.2 hf
    set W := (S.roundCoord p).2
    have hR := Real.sqrt_pos.2 (hρ 1)
    refine ⟨Complex.arg W / (2 * Real.pi), ?_⟩
    have hW : w (1, Complex.arg W / (2 * Real.pi)) = S.roundCoord p := by
      refine Prod.ext hpt.symm ?_
      show √(S.lowSq 1) • (Circle.exp (2 * Real.pi * (Complex.arg W / (2 * Real.pi))) : ℂ) = W
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.coe_exp, Complex.real_smul, ← hn,
        ← Complex.norm_def, Complex.norm_mul_exp_arg_mul_I]
    show foot (g + 1) (Skein.ofCoords3 (S.place (S.unround (w (1, _))))) = γ θ₀
    rw [hW, SliceField.unround_roundCoord hp, he, foot_incl]
  have hend : γ.range = (δ 1).range := by
    obtain ⟨u, hu, huγ⟩ := SimpleClosedCurve.exists_eq_reparam hsub
    rw [← SimpleClosedCurve.range_reparam (δ 1) hu]
    exact congrArg range huγ.symm
  rw [hstart, hend, ← range_comp]
  exact congrArg range (funext hh1)

end SliceTurn

end DefectTQFT.HandlebodyModel

end
