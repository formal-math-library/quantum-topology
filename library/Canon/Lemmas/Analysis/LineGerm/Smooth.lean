/-
Smooth maps of the plane that fix the line `t = 0` pointwise agree near the line with
diffeomorphisms supported near the line.
-/
import Canon.Lemmas.Analysis.LineGerm.NearIdentity
import Canon.Lemmas.Analysis.LineGerm.Shear
import Canon.Lemmas.Analysis.LineGerm.Vertical

/-!
# Smooth germs along the line are germs of diffeomorphisms supported near the line

Let `G` be a smooth map of the plane `ℝ × ℝ` that fixes every point of the line `t = 0` and
whose derivative along the line carries the vertical vector `(0, 1)` to a vector pointing into
the upper half-plane.  Then `G` agrees on a neighbourhood of the line with a diffeomorphism of the
plane that is the identity outside any given neighbourhood of the line and that preserves the
two half-planes (`LineGerm.exists_homeomorph_of_contDiff`).

The derivative of `G` along the line is `(s, t) ↦ (s + a s * t, b s * t)` with `b > 0`.
Composing `G` with the shear by `a / b` and with the vertical scaling by `1 / b` gives a map
tangent to the identity along the line (`LineGerm.normalize`), which is cut off as a small
perturbation of the identity; the shear is cut off in a thin collar, and the vertical scaling is
the quotient of the cut-off contractions by `b / (1 + b)` and by `1 / (1 + b)`.
-/

open scoped ContDiff Topology
open Set

namespace LineGerm

/-- A continuous linear map from the plane is determined by its values on the two coordinate
vectors. -/
theorem clm_ext_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L L' : ℝ × ℝ →L[ℝ] F} (h1 : L (1, 0) = L' (1, 0)) (h2 : L (0, 1) = L' (0, 1)) : L = L' := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have h := congrArg L hv
  have h' := congrArg L' hv
  rw [map_add, map_smul, map_smul] at h h'
  rw [h, h', h1, h2]

/-- The derivative of a differentiable map of the plane along a vertical line. -/
theorem hasDerivAt_comp_mk_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℝ × ℝ → F} (hG : Differentiable ℝ G) (s t : ℝ) :
    HasDerivAt (fun t' => G (s, t')) (fderiv ℝ G (s, t) (0, 1)) t :=
  (hG (s, t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))

/-- The map `G` followed by the shear `(s, t) ↦ (s - γ s * t, t)` and by the vertical scaling
`(s, t) ↦ (s, t / b s)`. -/
noncomputable def normalize (G : ℝ × ℝ → ℝ × ℝ) (γ b : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((G p).1 - γ (G p).1 * (G p).2, (G p).2 / b ((G p).1 - γ (G p).1 * (G p).2))

variable {G : ℝ × ℝ → ℝ × ℝ} {γ b : ℝ → ℝ}

/-- The normalised map is smooth. -/
theorem contDiff_normalize (hG : ContDiff ℝ ∞ G) (hγ : ContDiff ℝ ∞ γ) (hb : ContDiff ℝ ∞ b)
    (hb0 : ∀ s, b s ≠ 0) : ContDiff ℝ ∞ (normalize G γ b) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (G p).1 - γ (G p).1 * (G p).2 :=
    (contDiff_fst.comp hG).sub ((hγ.comp (contDiff_fst.comp hG)).mul (contDiff_snd.comp hG))
  exact h1.prodMk ((contDiff_snd.comp hG).div (hb.comp h1) fun p => hb0 _)

/-- The normalised map fixes the line pointwise. -/
theorem normalize_apply_zero (hG0 : ∀ s : ℝ, G (s, 0) = (s, 0)) (s : ℝ) :
    normalize G γ b (s, 0) = (s, 0) := by
  simp [normalize, hG0]

/-- The derivative of the normalised map along the line is the identity, when `b` is the
vertical component of the derivative of `G` on the vertical vector and `γ * b` its horizontal
component. -/
theorem fderiv_normalize (hG : ContDiff ℝ ∞ G) (hγ : ContDiff ℝ ∞ γ) (hb : ContDiff ℝ ∞ b)
    (hb0 : ∀ s, b s ≠ 0) (hG0 : ∀ s : ℝ, G (s, 0) = (s, 0))
    (hGb : ∀ s : ℝ, (fderiv ℝ G (s, 0) (0, 1)).2 = b s)
    (hGa : ∀ s : ℝ, (fderiv ℝ G (s, 0) (0, 1)).1 = γ s * b s) (s : ℝ) :
    fderiv ℝ (normalize G γ b) (s, 0) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  have hsm := contDiff_normalize hG hγ hb hb0
  have hd : DifferentiableAt ℝ (normalize G γ b) (s, 0) := (hsm.differentiable (by simp)) _
  -- along the line
  have hA : HasDerivAt (fun s' => normalize G γ b (s', 0)) ((1 : ℝ), (0 : ℝ)) s := by
    have h : (fun s' => normalize G γ b (s', 0)) = fun s' : ℝ => (s', (0 : ℝ)) :=
      funext fun s' => normalize_apply_zero hG0 s'
    rw [h]
    exact (hasDerivAt_id' s).prodMk (hasDerivAt_const s 0)
  -- along the vertical line
  have hGd := hasDerivAt_comp_mk_left (hG.differentiable (by simp)) s 0
  have hg1 : HasDerivAt (fun t => (G (s, t)).1) (γ s * b s) 0 := by
    have h : HasDerivAt (fun t => (G (s, t)).1) (fderiv ℝ G (s, 0) (0, 1)).1 0 :=
      hGd.fst
    rwa [hGa] at h
  have hg2 : HasDerivAt (fun t => (G (s, t)).2) (b s) 0 := by
    have h : HasDerivAt (fun t => (G (s, t)).2) (fderiv ℝ G (s, 0) (0, 1)).2 0 :=
      hGd.snd
    rwa [hGb] at h
  have hγd : HasDerivAt γ (deriv γ s) ((G (s, 0)).1) := by
    rw [hG0]
    exact ((hγ.differentiable (by simp)) s).hasDerivAt
  have hq : HasDerivAt (fun t => (G (s, t)).1 - γ (G (s, t)).1 * (G (s, t)).2) 0 0 := by
    have h := hg1.sub ((hγd.comp (0 : ℝ) hg1).mul hg2)
    refine h.congr_deriv ?_
    simp [hG0]
  have hbd : HasDerivAt b (deriv b s) ((G (s, 0)).1 - γ (G (s, 0)).1 * (G (s, 0)).2) := by
    rw [hG0]
    simpa using ((hb.differentiable (by simp)) s).hasDerivAt
  have hB : HasDerivAt (fun t => normalize G γ b (s, t)) ((0 : ℝ), (1 : ℝ)) 0 := by
    have h2 : HasDerivAt
        (fun t => (G (s, t)).2 / b ((G (s, t)).1 - γ (G (s, t)).1 * (G (s, t)).2)) 1 0 := by
      have h := hg2.div (hbd.comp (0 : ℝ) hq) (by simpa [hG0] using hb0 s)
      refine h.congr_deriv ?_
      have := hb0 s
      simp [hG0]
      field_simp
    exact hq.prodMk h2
  refine clm_ext_prod ?_ ?_
  · rw [fderiv_apply_one_zero hd hA]
    rfl
  · rw [fderiv_apply_zero_one hd hB]
    rfl

/-- **Cutting off a smooth germ along the line.**  A smooth map `G` of the plane that fixes the
line `t = 0` pointwise and whose derivative along the line carries the vertical vector to a
vector pointing into the upper half-plane agrees, on an open set `O` containing the line, with a
homeomorphism of the plane that is smooth with smooth inverse, is the identity outside a given
neighbourhood `V` of the line, and preserves the two half-planes. -/
theorem exists_homeomorph_of_contDiff (hG : ContDiff ℝ ∞ G) (hG0 : ∀ s : ℝ, G (s, 0) = (s, 0))
    (hGpos : ∀ s : ℝ, 0 < (fderiv ℝ G (s, 0) (0, 1)).2)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hline : ∀ s : ℝ, (s, (0 : ℝ)) ∈ V) :
    ∃ (e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (O : Set (ℝ × ℝ)), ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      IsOpen O ∧ (∀ s : ℝ, (s, (0 : ℝ)) ∈ O) ∧ (∀ p ∈ O, e p = G p) ∧
      (∀ p : ℝ × ℝ, p ∉ V → e p = p) ∧
      ∀ p : ℝ × ℝ, SignType.sign (e p).2 = SignType.sign p.2 := by
  -- the derivative of `G` along the line
  have hjet : ContDiff ℝ ∞ fun s : ℝ => fderiv ℝ G (s, 0) (0, 1) :=
    ((hG.fderiv_right (m := ∞) (by simp)).comp (contDiff_prodMk_left (0 : ℝ))).clm_apply
      contDiff_const
  set b : ℝ → ℝ := fun s => (fderiv ℝ G (s, 0) (0, 1)).2 with hbdef
  have hb : ContDiff ℝ ∞ b := contDiff_snd.comp hjet
  have hbpos : ∀ s, 0 < b s := hGpos
  have hb0 : ∀ s, b s ≠ 0 := fun s => (hbpos s).ne'
  set γ : ℝ → ℝ := fun s => (fderiv ℝ G (s, 0) (0, 1)).1 / b s with hγdef
  have hγ : ContDiff ℝ ∞ γ := (contDiff_fst.comp hjet).div hb hb0
  have hGa : ∀ s : ℝ, (fderiv ℝ G (s, 0) (0, 1)).1 = γ s * b s := fun s => by
    simp only [hγdef]
    field_simp [hb0 s]
  -- the normalised map, cut off
  obtain ⟨e₃, ε₃, he₃, he₃s, hε₃c, hε₃pos, he₃G, he₃V, he₃sign⟩ :=
    exists_homeomorph_nearIdentity (contDiff_normalize hG hγ hb hb0)
      (fun s => normalize_apply_zero hG0 s)
      (fderiv_normalize hG hγ hb hb0 hG0 (fun _ => rfl) hGa) hV hline
  -- the two vertical contractions
  set c₁ : ℝ → ℝ := fun s => 1 / (1 + b s) with hc₁def
  set c₂ : ℝ → ℝ := fun s => b s / (1 + b s) with hc₂def
  have h1b : ∀ s, 0 < 1 + b s := fun s => by linarith [hbpos s]
  have hc₁ : ContDiff ℝ ∞ c₁ :=
    contDiff_const.div (contDiff_const.add hb) fun s => (h1b s).ne'
  have hc₂ : ContDiff ℝ ∞ c₂ := hb.div (contDiff_const.add hb) fun s => (h1b s).ne'
  have hc₁0 : ∀ s, 0 < c₁ s := fun s => one_div_pos.2 (h1b s)
  have hc₂0 : ∀ s, 0 < c₂ s := fun s => div_pos (hbpos s) (h1b s)
  have hc₁1 : ∀ s, c₁ s ≤ 1 := fun s => by
    simp only [hc₁def]
    rw [div_le_one (h1b s)]
    linarith [hbpos s]
  have hc₂1 : ∀ s, c₂ s ≤ 1 := fun s => by
    simp only [hc₂def]
    rw [div_le_one (h1b s)]
    linarith
  obtain ⟨εv, hεv, hεvpos, -, -, hεvV⟩ := exists_contDiff_thin hV hline
    (m := fun _ => 1) continuous_const (fun _ => one_pos)
  obtain ⟨e₁, he₁, he₁sm, he₁s⟩ := exists_homeomorph_vert hc₁ hc₁0 hc₁1 hεv hεvpos
  obtain ⟨e₂, he₂, he₂sm, he₂s⟩ := exists_homeomorph_vert hc₂ hc₂0 hc₂1 hεv hεvpos
  -- the shear
  set m : ℝ → ℝ := fun s => min (1 / (4 * (1 + |deriv γ s|))) (1 / (32 * (1 + |γ s|))) with hmdef
  have hγ' : Continuous (deriv γ) := hγ.continuous_deriv (by simp)
  have hmc : Continuous m := by
    refine Continuous.min ?_ ?_
    · exact continuous_const.div (continuous_const.mul (continuous_const.add hγ'.abs))
        fun s => by positivity
    · exact continuous_const.div (continuous_const.mul (continuous_const.add hγ.continuous.abs))
        fun s => by positivity
  have hmpos : ∀ s, 0 < m s := fun s => lt_min (by positivity) (by positivity)
  obtain ⟨εs, hεs, hεspos, hεsle, hεsd, hεsV⟩ := exists_contDiff_thin hV hline hmc hmpos
  have hs1 : ∀ s, εs s * |deriv γ s| ≤ 1 / 4 := fun s => by
    have h1 : εs s ≤ 1 / (4 * (1 + |deriv γ s|)) := (hεsle s).trans (min_le_left _ _)
    have h2 : 0 ≤ |deriv γ s| := abs_nonneg _
    calc εs s * |deriv γ s| ≤ 1 / (4 * (1 + |deriv γ s|)) * |deriv γ s| :=
          mul_le_mul_of_nonneg_right h1 h2
      _ ≤ 1 / 4 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  have hs2 : ∀ s, 8 * |γ s| * |deriv εs s| ≤ 1 / 4 := fun s => by
    have h1 : |deriv εs s| ≤ 1 / (32 * (1 + |γ s|)) := (hεsd s).trans (min_le_right _ _)
    have h2 : 0 ≤ |γ s| := abs_nonneg _
    calc 8 * |γ s| * |deriv εs s| ≤ 8 * |γ s| * (1 / (32 * (1 + |γ s|))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 / 4 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  have hs3 : ∀ s, εs s * |γ s| ≤ 1 := fun s => by
    have h1 : εs s ≤ 1 / (32 * (1 + |γ s|)) := (hεsle s).trans (min_le_right _ _)
    have h2 : 0 ≤ |γ s| := abs_nonneg _
    calc εs s * |γ s| ≤ 1 / (32 * (1 + |γ s|)) * |γ s| := mul_le_mul_of_nonneg_right h1 h2
      _ ≤ 1 := by
          rw [div_mul_eq_mul_div, div_le_one (by positivity)]
          linarith
  obtain ⟨eₛ, heₛ, heₛsm, heₛs⟩ := exists_homeomorph_shear hγ hεs hεspos hs1 hs2 hs3
  -- the values of the four maps
  have he₁V : ∀ p : ℝ × ℝ, p ∉ V → e₁ p = p := fun p hp => by
    rw [he₁]
    exact vert_of_le_abs hεvpos (not_lt.1 fun h => hp (hεvV p.1 p.2 h.le))
  have he₂V : ∀ p : ℝ × ℝ, p ∉ V → e₂ p = p := fun p hp => by
    rw [he₂]
    exact vert_of_le_abs hεvpos (not_lt.1 fun h => hp (hεvV p.1 p.2 h.le))
  have heₛV : ∀ p : ℝ × ℝ, p ∉ V → eₛ p = p := fun p hp => by
    rw [heₛ]
    exact shear_of_le_abs hεspos (not_lt.1 fun h => hp (hεsV p.1 p.2 h.le))
  -- the auxiliary point `x p` with `e₁ (x p) = normalize G γ b p`
  set x : ℝ × ℝ → ℝ × ℝ := fun p =>
    ((normalize G γ b p).1, (normalize G γ b p).2 / c₁ (normalize G γ b p).1) with hxdef
  have hNc : Continuous (normalize G γ b) := (contDiff_normalize hG hγ hb hb0).continuous
  have hxc : Continuous x :=
    (continuous_fst.comp hNc).prodMk ((continuous_snd.comp hNc).div
      (hc₁.continuous.comp (continuous_fst.comp hNc)) fun p => (hc₁0 _).ne')
  have hopen : ∀ {ε : ℝ → ℝ}, Continuous ε → IsOpen {q : ℝ × ℝ | |q.2| < ε q.1 / 2} :=
    fun hε => isOpen_lt continuous_snd.abs ((hε.comp continuous_fst).div_const 2)
  refine ⟨e₃.trans (e₁.symm.trans (e₂.trans eₛ.symm)),
    {p | |p.2| < ε₃ p.1 / 2} ∩ (x ⁻¹' {q | |q.2| < εv q.1 / 2} ∩
      G ⁻¹' {q | |q.2| < εs q.1 / 2}),
    heₛs.comp (he₂sm.comp (he₁s.comp he₃)), he₃s.comp (he₁sm.comp (he₂s.comp heₛsm)),
    (hopen hε₃c).inter (((hopen hεv.continuous).preimage hxc).inter
      ((hopen hεs.continuous).preimage hG.continuous)), fun s => ?_, ?_, fun p hp => ?_,
    fun p => ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simpa using hε₃pos s
    · simp only [mem_preimage, hxdef, normalize_apply_zero hG0, zero_div, mem_ofPred_eq, abs_zero]
      linarith [hεvpos s]
    · simp only [mem_preimage, hG0, mem_ofPred_eq, abs_zero]
      linarith [hεspos s]
  · rintro p ⟨hp3, hpx, hpG⟩
    simp only [mem_preimage, mem_ofPred_eq] at hp3 hpx hpG
    have hN := he₃G p hp3.le
    -- `e₁` carries `x p` to the normalised point
    have hx1 : e₁ (x p) = normalize G γ b p := by
      rw [he₁, vert_of_abs_le hεvpos hpx.le]
      refine Prod.ext rfl ?_
      have := (hc₁0 (normalize G γ b p).1).ne'
      simp only [hxdef]
      field_simp
    -- `e₂` carries `x p` to the sheared point
    have hx2 : e₂ (x p) = eₛ (G p) := by
      rw [he₂, heₛ, vert_of_abs_le hεvpos hpx.le, shear_of_abs_le hεspos hpG.le]
      refine Prod.ext rfl ?_
      have h1 := (h1b ((G p).1 - γ (G p).1 * (G p).2)).ne'
      have h2 := hb0 ((G p).1 - γ (G p).1 * (G p).2)
      simp only [hxdef, normalize, hc₁def, hc₂def]
      field_simp
    simp only [Homeomorph.trans_apply]
    rw [hN, ← hx1, Homeomorph.symm_apply_apply, hx2, Homeomorph.symm_apply_apply]
  · simp only [Homeomorph.trans_apply]
    rw [he₃V p hp, e₁.symm_apply_eq.2 (he₁V p hp).symm, he₂V p hp,
      eₛ.symm_apply_eq.2 (heₛV p hp).symm]
  · simp only [Homeomorph.trans_apply]
    have hsh : ∀ q : ℝ × ℝ, (eₛ.symm q).2 = q.2 := fun q => by
      have h := congrArg Prod.snd (eₛ.apply_symm_apply q)
      rw [heₛ] at h
      simpa using h
    have hv1 : ∀ q : ℝ × ℝ, SignType.sign (e₁.symm q).2 = SignType.sign q.2 := fun q => by
      have h := sign_vert_snd (ε := εv) hc₁0 hc₁1 (e₁.symm q)
      rw [← he₁, e₁.apply_symm_apply] at h
      exact h.symm
    have hv2 : ∀ q : ℝ × ℝ, SignType.sign (e₂ q).2 = SignType.sign q.2 := fun q => by
      rw [he₂]
      exact sign_vert_snd hc₂0 hc₂1 q
    rw [hsh, hv2, hv1, he₃sign]

end LineGerm
