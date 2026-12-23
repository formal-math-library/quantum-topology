/-
Invariance of the signed count of orbits of zeros in a regular symmetric family.
-/
import Canon.Lemmas.Analysis.OrientedZeroCount.Slices
import Canon.Lemmas.Analysis.SymmetricFamilyCount.Family

/-!
# Signed counts along a regular symmetric family

For a regular family of gradient equations with a phase symmetry the signs of bordered operators
orient the orbit space of the zeros, and two regular ends have the same signed number of orbits.

## Main results

* `SymmetricFamilyCount.IsPhaseFamily.exists_slice`: the oriented slice at a zero.
* `SymmetricFamilyCount.IsPhaseFamily.sum_sign_eq`: the signed counts at the ends agree.
-/

open Set Filter Topology Module
open scoped RealInnerProductSpace

namespace SymmetricFamilyCount

variable {D H G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [Group G] [MulAction G D]

/-- The last row of the bordered operator at `z` with corner `l`, on velocities `((s, w), c)`. -/
noncomputable def lastRow (j : D →L[ℝ] H) (Φ : ℝ × D → H) (z : ℝ × D) (l : ℝ) :
    (ℝ × D) × ℝ →L[ℝ] ℝ :=
  (innerSL ℝ (timeDeriv Φ z) ∘L j) ∘L (.snd ℝ ℝ D ∘L .fst ℝ (ℝ × D) ℝ)
    + l • (.fst ℝ ℝ D ∘L .fst ℝ (ℝ × D) ℝ)

@[simp]
theorem lastRow_apply (j : D →L[ℝ] H) (Φ : ℝ × D → H) (z : ℝ × D) (l : ℝ)
    (k : (ℝ × D) × ℝ) :
    lastRow j Φ z l k = ⟪timeDeriv Φ z, j k.1.2⟫ + l * k.1.1 := by
  simp [lastRow]

/-- A corner with bijective bordered operator, chosen by the set of all of them only. -/
noncomputable def goodCorner (j : D →L[ℝ] H) (J : H →L[ℝ] H) (Φ : ℝ × D → H) (z : ℝ × D) : ℝ :=
  Classical.epsilon fun l => Function.Bijective (borderedAt j J Φ z l)

/-- The field of functionals which orients the zeros: the sign of the bordered operator with a
good corner times its last row. -/
noncomputable def orientationForm (j : D →L[ℝ] H) (J : H →L[ℝ] H) (Φ : ℝ × D → H)
    (P : ℝ × D → ℝ → ℤ) (y : (ℝ × D) × ℝ) : (ℝ × D) × ℝ →L[ℝ] ℝ :=
  (P y.1 (goodCorner j J Φ y.1) : ℝ) • lastRow j Φ y.1 (goodCorner j J Φ y.1)

/-- The zeros in `W`, with the multiplier zero. -/
def zeroSet (Φ : ℝ × D → H) (W : Set (ℝ × D)) : Set ((ℝ × D) × ℝ) :=
  {y | y.1 ∈ W ∧ Φ y.1 = 0 ∧ y.2 = 0}

namespace IsPhaseFamily

variable {j : D →L[ℝ] H} {J : H →L[ℝ] H} {JD : D →L[ℝ] D} {A : G → D ≃L[ℝ] D}
  {U : G → H ≃ₗᵢ[ℝ] H} {Φ : ℝ × D → H} {W : Set (ℝ × D)}
  (h : IsPhaseFamily j J JD A U Φ W)
  {P : ℝ × D → ℝ → ℤ}
  (hreg : ∀ z ∈ W, Φ z = 0 → IsRegular j (spaceDeriv Φ z) (J (j z.2)) (timeDeriv Φ z))
  (hP : ∀ z ∈ W, Φ z = 0 → ∀ l, Function.Bijective (borderedAt j J Φ z l) →
    P z l = 1 ∨ P z l = -1)
  (hloc : ∀ z ∈ W, Φ z = 0 → ∀ l, Function.Bijective (borderedAt j J Φ z l) →
    ∀ᶠ q in 𝓝 (z, l), P q.1 q.2 = P z l)
  (hflip : ∀ z ∈ W, Φ z = 0 → ∀ l l₀ l', l < l₀ → l₀ < l' →
    ¬ Function.Bijective (borderedAt j J Φ z l₀) → Function.Bijective (borderedAt j J Φ z l) →
    Function.Bijective (borderedAt j J Φ z l') → P z l = -P z l')
  (hinv : ∀ (g : G), ∀ z ∈ W, Φ z = 0 → ∀ l, Function.Bijective (borderedAt j J Φ z l) →
    P (z.1, g • z.2) l = P z l)

include h hreg in
theorem bijective_goodCorner {z : ℝ × D} (hz : z ∈ W) (h0 : Φ z = 0) :
    Function.Bijective (borderedAt j J Φ z (goodCorner j J Φ z)) :=
  Classical.epsilon_spec (exists_bordered_bijective (A := spaceDeriv Φ z) h.injective
    (h.symm z hz) (hreg z hz h0) (h.fredholm z hz h0))

omit [Group G] [MulAction G D] in
include hloc in
theorem eventually_sign_eq {z : ℝ × D} (hz : z ∈ W) (h0 : Φ z = 0) {l : ℝ}
    (hl : Function.Bijective (borderedAt j J Φ z l)) :
    (∀ᶠ l' in 𝓝 l, P z l' = P z l) ∧ ∀ᶠ y in 𝓝 z, P y l = P z l := by
  have e := hloc z hz h0 l hl
  have h1 : Tendsto (fun l' : ℝ => (z, l')) (𝓝 l) (𝓝 (z, l)) :=
    (continuous_const.prodMk continuous_id).tendsto l
  have h2 : Tendsto (fun y : ℝ × D => (y, l)) (𝓝 z) (𝓝 (z, l)) :=
    (continuous_id.prodMk continuous_const).tendsto z
  exact ⟨h1.eventually e, h2.eventually e⟩

include h hreg hloc hflip in
/-- On the null vectors of the first row, the orientation form has the sign of any good
corner. -/
theorem orientationForm_pos_iff {y : (ℝ × D) × ℝ} (hy : y.1 ∈ W) (h0 : Φ y.1 = 0) {l : ℝ}
    (hl : Function.Bijective (borderedAt j J Φ y.1 l)) {k : (ℝ × D) × ℝ}
    (hk : spaceDeriv Φ y.1 k.1.2 + k.1.1 • timeDeriv Φ y.1 + k.2 • J (j y.1.2) = 0) :
    0 < orientationForm j J Φ P y k ↔ 0 < (P y.1 l : ℝ) * lastRow j Φ y.1 l k := by
  set v := J (j y.1.2)
  set α := ⟪v, j k.1.2⟫ / ⟪v, v⟫
  have hv : ⟪v, v⟫ ≠ 0 := inner_self_ne_zero.2 (h.moved _ hy h0)
  have hjv : j (JD y.1.2) = v := h.lift _
  have h1 : spaceDeriv Φ y.1 (k.1.2 - α • JD y.1.2) + k.2 • v + k.1.1 • timeDeriv Φ y.1 = 0 := by
    rw [map_sub, map_smul, h.spaceDeriv_skew hy h0, smul_zero, sub_zero, ← hk]
    abel
  have h2 : ⟪v, j (k.1.2 - α • JD y.1.2)⟫ = 0 := by
    rw [map_sub, map_smul, hjv, inner_sub_right, real_inner_smul_right]
    simp only [α, div_mul_cancel₀ _ hv, sub_self]
  have hb : ⟪timeDeriv Φ y.1, j (k.1.2 - α • JD y.1.2)⟫ = ⟪timeDeriv Φ y.1, j k.1.2⟫ := by
    rw [map_sub, map_smul, hjv, inner_sub_right, real_inner_smul_right, h.inner_timeDeriv hy,
      mul_zero, sub_zero]
  have := orientation_pos_iff (P := P y.1) h.injective (h.symm _ hy) (hreg _ hy h0)
    (h.fredholm _ hy h0) (fun l hl => (eventually_sign_eq hloc hy h0 hl).1)
    (hflip _ hy h0) (h.bijective_goodCorner hreg hy h0) hl h1 h2
  rw [hb] at this
  simpa [orientationForm] using this

include h hreg hinv in
/-- The orientation form is carried along orbits. -/
theorem orientationForm_smul (g : G) {y : (ℝ × D) × ℝ} (hy : y.1 ∈ W) (h0 : Φ y.1 = 0)
    (s : ℝ) (w : D) (c : ℝ) :
    orientationForm j J Φ P ((y.1.1, g • y.1.2), y.2) ((s, A g w), c) =
      orientationForm j J Φ P y ((s, w), c) := by
  have hcorner : goodCorner j J Φ (y.1.1, g • y.1.2) = goodCorner j J Φ y.1 := by
    unfold goodCorner
    congr 1
    funext l
    exact propext (h.bijective_borderedAt_smul_iff g hy l)
  simp only [orientationForm, hcorner, _root_.smul_apply, lastRow_apply,
    (h.spaceDeriv_smul g hy w).2, h.incl_smul, LinearIsometryEquiv.inner_map_map,
    hinv g _ hy h0 _ (h.bijective_goodCorner hreg hy h0)]

variable [CompleteSpace D] [CompleteSpace H]

/-- The action of the group on the triples, trivial on the parameter and on the multiplier. -/
@[implicit_reducible]
def tripleAction (G D : Type*) [Group G] [MulAction G D] : MulAction G ((ℝ × D) × ℝ) where
  smul g y := ((y.1.1, g • y.1.2), y.2)
  one_smul y := by
    show ((y.1.1, (1 : G) • y.1.2), y.2) = y
    rw [one_smul]
  mul_smul g g' y := by
    show ((y.1.1, (g * g') • y.1.2), y.2) = ((y.1.1, g • g' • y.1.2), y.2)
    rw [mul_smul]

include h hreg hP hloc hflip hinv in
/-- **The oriented slice at a zero.** -/
theorem exists_slice (hlocal : ∀ z ∈ W, Φ z = 0 →
      ∀ᶠ p in 𝓝 (z.2, z.2), ∀ g : G, g • p.1 = p.2 → ∃ θ, p.2 = phaseRot JD θ p.1)
    {z : ℝ × D} (hz : z ∈ W) (h0 : Φ z = 0) :
    letI := tripleAction G D
    ∀ S : SubMulAction G ((ℝ × D) × ℝ), (∀ y, y ∈ S ↔ y ∈ zeroSet Φ W) →
    ∃ (γ : ℝ → (ℝ × D) × ℝ) (c : (ℝ × D) × ℝ → ℝ) (δ : ℝ) (N : Set ((ℝ × D) × ℝ))
      (T : (ℝ × D) × ℝ → (ℝ × D) × ℝ),
      OrientedZeroCount.IsOrientedSlice S (orientationForm j J Φ P) (z, 0) γ c δ N T ∧
        ((z, 0) : (ℝ × D) × ℝ) ∈ N ∧ HasDerivAt γ (deriv γ 0) 0 ∧
        spaceDeriv Φ z (deriv γ 0).1.2 + (deriv γ 0).1.1 • timeDeriv Φ z
          + (deriv γ 0).2 • J (j z.2) = 0 ∧
        ⟪J (j z.2), j (deriv γ 0).1.2⟫ = 0 ∧
        0 < orientationForm j J Φ P (z, 0) (deriv γ 0) := by
  let := tripleAction G D
  intro S hS
  set v₀ := J (j z.2) with hv₀
  set p : D →L[ℝ] ℝ := innerSL ℝ v₀ ∘L j with hpdef
  have hpa : ∀ x, p x = ⟪v₀, j x⟫ := fun x => rfl
  have hp : ∀ x, p (JD (JD x)) = -p x := fun x => by rw [hpa, hpa]; exact h.inner_skew_skew _ _
  have hpz : p z.2 = 0 := by
    have e := h.skew (j z.2) (j z.2)
    have e' := real_inner_comm (J (j z.2)) (j z.2)
    rw [hpa]
    linarith
  have hpJz : 0 < p (JD z.2) := by
    rw [hpa, h.lift]
    exact real_inner_self_pos.2 (h.moved z hz h0)
  set l₀ := goodCorner j J Φ z
  have hl₀ := h.bijective_goodCorner hreg hz h0
  obtain ⟨O, hO, hOd⟩ : ∃ O ∈ 𝓝 z.2, ∀ x ∈ O, ∀ x' ∈ O,
      ∀ g : G, g • x = x' → ∃ θ, x' = phaseRot JD θ x := by
    obtain ⟨O₁, hO₁, O₂, hO₂, hsub⟩ := mem_nhds_prod_iff.1 (hlocal z hz h0)
    exact ⟨O₁ ∩ O₂, inter_mem hO₁ hO₂, fun x hx x' hx' => @hsub (x, x') ⟨hx.1, hx'.2⟩⟩
  have hvc : Continuous fun y : ℝ × D => J (j y.2) := by fun_prop
  have hN₀ : ∀ᶠ y in 𝓝 z, y ∈ W ∧ 0 < p (JD y.2) ∧ y.2 ∈ O ∧ J (j y.2) ≠ 0 ∧
      Function.Bijective (borderedAt j J Φ y l₀) ∧ P y l₀ = P z l₀ :=
    (h.isOpen.eventually_mem hz).and <| (((p.comp JD).continuous.comp continuous_snd).tendsto z
      |>.eventually (Ioi_mem_nhds hpJz)).and <| ((continuous_snd.tendsto z).eventually hO).and <|
      ((hvc.tendsto z).eventually (isOpen_compl_singleton.mem_nhds (h.moved z hz h0))).and <|
      (h.eventually_bijective_borderedAt hz hl₀).and (eventually_sign_eq hloc hz h0 hl₀).2
  obtain ⟨N₀, hN₀sub, hN₀o, hzN₀⟩ := eventually_nhds_iff.1 hN₀
  set N : Set ((ℝ × D) × ℝ) := Prod.fst ⁻¹' N₀
  set F : (ℝ × D) × ℝ → H × ℝ := fun y => (Φ y.1 + y.2 • J (j y.1.2), p y.1.2)
  set T : (ℝ × D) × ℝ → (ℝ × D) × ℝ := fun y =>
    ((y.1.1, phaseRot JD (phaseAngle p JD y.1.2) y.1.2), y.2)
  have hF : ContDiffOn ℝ 1 F N := by
    have hΦ : ContDiffOn ℝ 1 (fun y : (ℝ × D) × ℝ => Φ y.1) N :=
      h.contDiff.comp contDiff_fst.contDiffOn fun y hy => (hN₀sub _ hy).1
    have hlin : ContDiff ℝ 1 (fun y : (ℝ × D) × ℝ => y.2 • J (j y.1.2)) :=
      contDiff_snd.smul ((J ∘L j).contDiff.comp (contDiff_snd.comp contDiff_fst))
    exact (hΦ.add hlin.contDiffOn).prodMk
      (p.contDiff.comp (contDiff_snd.comp contDiff_fst)).contDiffOn
  have hzero : ∀ y ∈ N, F y = 0 → Φ y.1 = 0 ∧ y.2 = 0 ∧ p y.1.2 = 0 := by
    intro y hy hFy
    obtain ⟨hyW, -, -, hyv, -⟩ := hN₀sub _ hy
    obtain ⟨e1, e2⟩ := Prod.mk_eq_zero.1 hFy
    have e3 := congrArg (fun u => ⟪u, J (j y.1.2)⟫) e1
    simp only [inner_add_left, real_inner_smul_left, h.orthogonal _ hyW, zero_add,
      inner_zero_left] at e3
    have hc : y.2 = 0 := (mul_eq_zero.1 e3).resolve_right (inner_self_ne_zero.2 hyv)
    exact ⟨by simpa [hc] using e1, hc, e2⟩
  have hFd : ∀ y ∈ N, y.2 = 0 → ∀ k : (ℝ × D) × ℝ, fderiv ℝ F y k =
      (spaceDeriv Φ y.1 k.1.2 + k.1.1 • timeDeriv Φ y.1 + k.2 • J (j y.1.2), p k.1.2) := by
    intro y hy hc k
    have hd : HasFDerivAt F _ y :=
      (((h.hasFDerivAt (hN₀sub _ hy).1).comp y hasFDerivAt_fst).add
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := y)).smul
          ((J ∘L j ∘L .snd ℝ ℝ D ∘L .fst ℝ (ℝ × D) ℝ).hasFDerivAt (x := y)))).prodMk
        ((p ∘L .snd ℝ ℝ D ∘L .fst ℝ (ℝ × D) ℝ).hasFDerivAt (x := y))
    rw [hd.fderiv]
    simp [← fderiv_apply_eq, hc]
  have hdz := fun k => hFd ((z, 0) : (ℝ × D) × ℝ) hzN₀ rfl k
  have hinj : ∀ k, fderiv ℝ F (z, 0) k = 0 → lastRow j Φ z l₀ k = 0 → k = 0 := by
    intro k hk hm
    rw [hdz, Prod.mk_eq_zero] at hk
    have := hl₀.1 (a₁ := (k.1.2, k.2, k.1.1)) (a₂ := 0) (by
      rw [map_zero, borderedAt, bordered_apply]
      simp only [Prod.mk_eq_zero]
      refine ⟨?_, by simpa [hpa] using hk.2, by simpa using hm⟩
      rw [← hk.1]
      abel)
    simp only [Prod.mk_eq_zero] at this
    exact Prod.ext (Prod.ext this.2.2 this.1) this.2.1
  have hsurj : Function.Surjective (fderiv ℝ F (z, 0)) := by
    rintro ⟨u, r⟩
    obtain ⟨⟨w, c, s⟩, hq⟩ := hl₀.2 (u, r, 0)
    simp only [borderedAt, bordered_apply, Prod.mk.injEq] at hq
    exact ⟨((s, w), c), by rw [hdz, ← hq.1, ← hq.2.1]; exact Prod.ext (by simp; abel) rfl⟩
  have hker : finrank ℝ (fderiv ℝ F (z, 0)).ker = 1 := by
    have hb : Function.Bijective ((lastRow j Φ z l₀).toLinearMap.comp
        (fderiv ℝ F (z, 0)).ker.subtype) := by
      refine ⟨(injective_iff_map_eq_zero _).2 fun k hk => Subtype.ext (hinj _ k.2 hk), fun r => ?_⟩
      obtain ⟨⟨w, c, s⟩, hq⟩ := hl₀.2 (0, 0, r)
      simp only [borderedAt, bordered_apply, Prod.mk.injEq] at hq
      refine ⟨⟨((s, w), c), ?_⟩, by simpa using hq.2.2⟩
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hdz, Prod.mk_eq_zero]
      exact ⟨by rw [← hq.1]; abel, hq.2.1⟩
    rw [(LinearEquiv.ofBijective _ hb).finrank_eq, finrank_self]
  set Ω₀ : (ℝ × D) × ℝ → (ℝ × D) × ℝ →L[ℝ] ℝ :=
    fun y => (P z l₀ : ℝ) • lastRow j Φ y.1 l₀
  have hΩc : ContinuousAt Ω₀ (z, 0) := by
    have hb : ContinuousAt (fun y : (ℝ × D) × ℝ => timeDeriv Φ y.1) (z, 0) :=
      (h.continuousOn_timeDeriv.continuousAt (h.isOpen.mem_nhds hz)).comp_of_eq
        continuousAt_fst rfl
    simp only [Ω₀, lastRow]
    fun_prop
  have hmem : ∀ y, y ∈ S ↔ y.1 ∈ W ∧ Φ y.1 = 0 ∧ y.2 = 0 := hS
  obtain ⟨γ, c, δ, N', hsl, hzN', hγ, hγk, hγpos⟩ := OrientedZeroCount.exists_isOrientedSlice
    (S := S) (Ω := orientationForm j J Φ P) (Ω₀ := Ω₀) (hN₀o.preimage continuous_fst) hF
    (z := ((z, 0) : (ℝ × D) × ℝ)) hzN₀ (by simp [F, h0, hpz, Prod.mk_eq_zero]) hsurj hker hΩc
    (fun k hk hk0 hm => hk0 (hinj k hk (by
      simp only [Ω₀, _root_.smul_apply, smul_eq_mul, mul_eq_zero, Int.cast_eq_zero] at hm
      exact hm.resolve_left (by rcases hP z hz h0 l₀ hl₀ with e | e <;> omega))))
    (fun y hy hFy k hk hpos => by
      obtain ⟨hyW, -, -, -, hyb, hyP⟩ := hN₀sub _ hy
      obtain ⟨hy0, hyc, -⟩ := hzero y hy hFy
      rw [hFd y hy hyc, Prod.mk_eq_zero] at hk
      rw [h.orientationForm_pos_iff hreg hloc hflip hyW hy0 hyb hk.1, hyP]
      simpa [Ω₀] using hpos)
    (P := T) (fun y hy => by
      have hd : DifferentiableAt ℝ (fun x => phaseRot JD (phaseAngle p JD x) x) y.1.2 :=
        (hasFDerivAt_phaseRot h.cube_lift (differentiableAt_phaseAngle
          (hN₀sub _ hy).2.1.ne').hasFDerivAt).differentiableAt
      exact (((differentiableAt_fst.comp y differentiableAt_fst).prodMk
        (hd.comp y (differentiableAt_snd.comp y differentiableAt_fst))).prodMk
          differentiableAt_snd).differentiableWithinAt)
    (fun y hy hFy => by
      obtain ⟨hy0, hyc, hyp⟩ := hzero y hy hFy
      exact ⟨(hmem y).2 ⟨(hN₀sub _ hy).1, hy0, hyc⟩,
        by simp [T, phaseAngle_eq_zero hyp, phaseRot_apply]⟩)
    (fun y hy hyS => by
      obtain ⟨hyW, hy0, hyc⟩ := (hmem y).1 hyS
      obtain ⟨g, hg⟩ := h.phase (phaseAngle p JD y.1.2)
      obtain ⟨hrot, -⟩ :=
        functional_phaseRot_phaseAngle h.cube_lift hp (hN₀sub _ hy).2.1
      refine ⟨Prod.mk_eq_zero.2 ⟨?_, hrot⟩, ⟨g, ?_⟩, fun w => ?_⟩
      · simp only [T, hyc, zero_smul, add_zero]
        rw [← hg, h.equivariant g _ hyW, hy0, map_zero]
      · show ((y.1.1, g • y.1.2), y.2) = T y
        simp only [T, hg]
      · set θ' := fderiv ℝ (phaseAngle p JD) y.1.2
        have hr := hasFDerivAt_phaseRot (θ := phaseAngle p JD) h.cube_lift
          (differentiableAt_phaseAngle (hN₀sub _ hy).2.1.ne').hasFDerivAt
        have hA : (A g : D →L[ℝ] D) = phaseRot JD (phaseAngle p JD y.1.2) :=
          (h.hasFDerivAt_smul g y.1.2).unique
            ((phaseRot JD (phaseAngle p JD y.1.2)).hasFDerivAt.congr_of_eventuallyEq
              (Eventually.of_forall hg))
        have hT : HasFDerivAt T _ y :=
          (((hasFDerivAt_fst (𝕜 := ℝ)).comp y hasFDerivAt_fst).prodMk
            (hr.comp y (hasFDerivAt_snd.comp y hasFDerivAt_fst))).prodMk hasFDerivAt_snd
        have hgW : ((y.1.1, g • y.1.2) : ℝ × D) ∈ W := h.smul_mem g _ hyW
        have horth := h.inner_timeDeriv hgW
        have key := h.orientationForm_smul hreg hinv g hyW hy0 w.1.1 w.1.2 w.2
        rw [hT.fderiv]
        rw [show T y = ((y.1.1, g • y.1.2), y.2) by simp only [T, hg]]
        refine Eq.trans ?_ key
        simp only [orientationForm, _root_.smul_apply, smul_eq_mul, lastRow_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', _root_.add_apply,
          ContinuousLinearMap.smulRight_apply, map_add, map_smul, h.lift, ← hg,
          inner_add_right, real_inner_smul_right, horth, mul_zero, add_zero]
        have hw : g • w.1.2 = A g w.1.2 :=
          (hg _).trans (congrArg (fun L : D →L[ℝ] D => L w.1.2) hA).symm
        rw [hw])
    (fun y hy y' hy' hyS hyS' ⟨g, hg⟩ => by
      have hg' : ((y.1.1, g • y.1.2), y.2) = y' := hg
      subst hg'
      obtain ⟨φ, hφ⟩ := hOd _ (hN₀sub _ hy).2.2.1 _ (hN₀sub _ hy').2.2.1 g rfl
      obtain ⟨e1, e1'⟩ := functional_phaseRot_phaseAngle h.cube_lift hp (hN₀sub _ hy).2.1
      obtain ⟨e2, e2'⟩ := functional_phaseRot_phaseAngle h.cube_lift hp (hN₀sub _ hy').2.1
      simp only [T, Prod.mk.injEq, and_true, true_and]
      set a := phaseAngle p JD y.1.2
      set a' := phaseAngle p JD (g • y.1.2)
      simp only at hφ e2 e2'
      have hcomp : phaseRot JD a' (g • y.1.2) =
          phaseRot JD (a' + φ - a) (phaseRot JD a y.1.2) := by
        rw [hφ, phaseRot_phaseRot h.cube_lift, phaseRot_phaseRot h.cube_lift, sub_add_cancel]
      rw [hcomp] at e2 e2'
      rw [hcomp, phaseRot_eq_self h.cube_lift hp e1 e1' e2 e2'])
  rw [hdz, Prod.mk_eq_zero] at hγk
  exact ⟨γ, c, δ, N', T, hsl, hzN', hγ, hγk.1, hγk.2, hγpos⟩

include h hreg hP hloc hflip hinv in
/-- **The signed count of orbits is the same at the two ends of a regular family.**  At an end
the part of the bordered operator without the parameter is injective and the sign `ε` is the one
of the bordered operators with corner above the singular value. -/
theorem sum_sign_eq (hlocal : ∀ z ∈ W, Φ z = 0 →
      ∀ᶠ p in 𝓝 (z.2, z.2), ∀ g : G, g • p.1 = p.2 → ∃ θ, p.2 = phaseRot JD θ p.1)
    (hclosed : IsClosed {p : {z // z ∈ W ∧ Φ z = 0} × {z // z ∈ W ∧ Φ z = 0} |
      ∃ g : G, ((p.1.1.1, g • p.1.1.2) : ℝ × D) = p.2.1})
    {a b : ℝ} (hab : a < b) {K : Set (ℝ × D)} (hKW : ∀ z ∈ K, z ∈ W ∧ Φ z = 0) (hK : IsCompact K)
    (hcov : ∀ z ∈ W, Φ z = 0 → z.1 ∈ Icc a b → ∃ g : G, ((z.1, g • z.2) : ℝ × D) ∈ K)
    {ε : ℝ × D → ℤ}
    (hend : ∀ z ∈ W, Φ z = 0 → z.1 = a ∨ z.1 = b →
      (∀ (w : D) (c : ℝ), spaceDeriv Φ z w + c • J (j z.2) = 0 → ⟪J (j z.2), j w⟫ = 0 →
        w = 0 ∧ c = 0) ∧
      (ε z = 1 ∨ ε z = -1) ∧
      ∀ l₀ l, l₀ < l → ¬ Function.Bijective (borderedAt j J Φ z l₀) →
        Function.Bijective (borderedAt j J Φ z l) → P z l = ε z)
    {Ra Rb : Finset D} (hRa : ∀ r ∈ Ra, (a, r) ∈ W ∧ Φ (a, r) = 0)
    (hRb : ∀ r ∈ Rb, (b, r) ∈ W ∧ Φ (b, r) = 0)
    (hRa' : ∀ x, (a, x) ∈ W → Φ (a, x) = 0 → ∃! r, r ∈ Ra ∧ ∃ g : G, g • x = r)
    (hRb' : ∀ x, (b, x) ∈ W → Φ (b, x) = 0 → ∃! r, r ∈ Rb ∧ ∃ g : G, g • x = r) :
    ∑ r ∈ Ra, ε (a, r) = ∑ r ∈ Rb, ε (b, r) := by
  classical
  let := tripleAction G D
  have hsmul : ∀ (g : G) (y : (ℝ × D) × ℝ), g • y = ((y.1.1, g • y.1.2), y.2) := fun _ _ => rfl
  have hd : ∀ (g : G) (y : (ℝ × D) × ℝ), HasFDerivAt (fun y : (ℝ × D) × ℝ => g • y)
      ((((ContinuousLinearMap.fst ℝ ℝ D) ∘L .fst ℝ (ℝ × D) ℝ).prod
        ((A g : D →L[ℝ] D) ∘L .snd ℝ ℝ D ∘L .fst ℝ (ℝ × D) ℝ)).prod (.snd ℝ (ℝ × D) ℝ)) y :=
    fun g y => ((hasFDerivAt_fst.comp y hasFDerivAt_fst).prodMk
      ((h.hasFDerivAt_smul g y.1.2).comp y (hasFDerivAt_snd.comp y hasFDerivAt_fst))).prodMk
        hasFDerivAt_snd
  have : ContinuousConstSMul G ((ℝ × D) × ℝ) :=
    ⟨fun g => continuous_iff_continuousAt.2 fun y => (hd g y).continuousAt⟩
  let S : SubMulAction G ((ℝ × D) × ℝ) :=
    { carrier := zeroSet Φ W
      smul_mem' := fun g y hy => ⟨h.smul_mem g _ hy.1,
        show Φ (y.1.1, g • y.1.2) = 0 by rw [h.equivariant g _ hy.1, hy.2.1, map_zero], hy.2.2⟩ }
  have hS : ∀ y, y ∈ S ↔ y ∈ zeroSet Φ W := fun _ => Iff.rfl
  have hclosedS : IsClosed {p : S × S | ∃ g : G, g • (p.1 : (ℝ × D) × ℝ) = p.2} := by
    let π : S → {z // z ∈ W ∧ Φ z = 0} := fun y => ⟨y.1.1, y.2.1, y.2.2.1⟩
    have hπ : Continuous π := (continuous_fst.comp continuous_subtype_val).subtype_mk _
    convert hclosed.preimage (hπ.prodMap hπ) using 1
    ext p
    simp only [mem_ofPred_eq, mem_preimage, Prod.map, π, hsmul, Prod.ext_iff]
    exact ⟨fun ⟨g, hg⟩ => ⟨g, hg.1⟩, fun ⟨g, hg⟩ => ⟨g, hg, p.1.2.2.2.trans p.2.2.2.2.symm⟩⟩
  let e : ℝ → D ↪ (ℝ × D) × ℝ := fun t => ⟨fun r => ((t, r), 0), fun r r' he => by simpa using he⟩
  have hlist : ∀ (R : Finset D) (t : ℝ), (∀ x, (t, x) ∈ W → Φ (t, x) = 0 →
      ∃! r, r ∈ R ∧ ∃ g : G, g • x = r) →
      ∀ y ∈ S, y.1.1 = t → ∃! r, r ∈ R.map (e t) ∧ ∃ g : G, g • y = r := by
    rintro R t hR ⟨⟨t', x⟩, c⟩ ⟨hyW, hy0, rfl⟩ rfl
    obtain ⟨r, ⟨hr, g, hg⟩, huniq⟩ := hR x hyW hy0
    refine ⟨e _ r, ⟨Finset.mem_map_of_mem _ hr, g, by rw [hsmul, hg]; rfl⟩, ?_⟩
    rintro w ⟨hw, g', hg'⟩
    obtain ⟨r', hr', rfl⟩ := Finset.mem_map.1 hw
    refine congrArg _ (huniq r' ⟨hr', g', ?_⟩)
    exact congrArg (fun q : (ℝ × D) × ℝ => q.1.2) hg'
  have hmain := OrientedZeroCount.sum_sign_eq (S := S) (Ω := orientationForm j J Φ P)
    (fun g y => (hd g y).differentiableAt)
    (fun g y hy w => by
      rw [(hd g y).fderiv]
      exact h.orientationForm_smul hreg hinv g hy.1 hy.2.1 w.1.1 w.1.2 w.2)
    (τ := fun y => y.1.1) (continuous_fst.comp continuous_fst) (fun g y _ => rfl) hclosedS hab
    (K := (fun z => ((z, 0) : (ℝ × D) × ℝ)) '' K)
    (by rintro _ ⟨z, hz, rfl⟩; exact ⟨(hKW z hz).1, (hKW z hz).2, rfl⟩)
    (hK.image (continuous_id.prodMk continuous_const))
    (fun y hy hyI => by
      obtain ⟨g, hg⟩ := hcov y.1 hy.1 hy.2.1 hyI
      exact ⟨g, _, hg, by rw [hsmul, hy.2.2]⟩)
    (ε := fun y => ε y.1)
    (fun y hy => by
      obtain ⟨hyW, hy0, hyc⟩ := hy
      obtain ⟨γ, c, δ, N, T, hsl, hzN, hγ, hk, hk', hpos⟩ :=
        h.exists_slice hreg hP hloc hflip hinv hlocal hyW hy0 S hS
      have hy' : (y.1, (0 : ℝ)) = y := Prod.ext rfl hyc.symm
      refine ⟨γ, c, δ, N, T, hy' ▸ hsl, hy' ▸ hzN, fun hab' => ?_⟩
      obtain ⟨hinj, hε, hsign⟩ := hend _ hyW hy0 hab'
      refine ⟨hε, (deriv γ 0).1.1, ?_, ?_⟩
      · exact ((ContinuousLinearMap.fst ℝ ℝ D).comp
          (ContinuousLinearMap.fst ℝ (ℝ × D) ℝ)).hasFDerivAt.comp_hasDerivAt 0 hγ
      · set k := deriv γ 0
        rcases eq_or_ne k.1.1 0 with hs | hs
        · rw [hs, zero_smul, add_zero] at hk
          obtain ⟨hw, hc⟩ := hinj _ _ hk hk'
          have : k = 0 := Prod.ext (Prod.ext hs hw) hc
          simp [this] at hpos
        · set l₀ := -⟪timeDeriv Φ y.1, j k.1.2⟫ / k.1.1 with hl₀
          have hm : ∀ l, lastRow j Φ y.1 l k = (l - l₀) * k.1.1 := fun l => by
            rw [lastRow_apply, hl₀]; field_simp; ring
          have hsing : ¬ Function.Bijective (borderedAt j J Φ y.1 l₀) := fun hb => by
            refine ne_zero_of_bijective hb (w := k.1.2) (c := k.2) (s := k.1.1)
              (by rw [← hk]; abel) hk' (by simp [hs]) ?_
            simpa using hm l₀
          have hl : Function.Bijective (borderedAt j J Φ y.1 (l₀ + 1)) :=
            h.fredholm _ hyW hy0 _ (by_contra fun hi => absurd
              (eq_of_not_injective (A := spaceDeriv Φ y.1) h.injective (h.symm _ hyW)
                (hreg _ hyW hy0) hi fun hi' => hsing (h.fredholm _ hyW hy0 _ hi')) (by linarith))
          rw [h.orientationForm_pos_iff (y := (y.1, (0 : ℝ))) hreg hloc hflip hyW hy0 hl hk,
            hsign l₀ _ (by linarith) hsing hl, hm] at hpos
          simpa using hpos)
    (Ra := Ra.map (e a)) (Rb := Rb.map (e b))
    (fun y hy => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 hy
      exact ⟨⟨(hRa r hr).1, (hRa r hr).2, rfl⟩, rfl⟩)
    (fun y hy => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 hy
      exact ⟨⟨(hRb r hr).1, (hRb r hr).2, rfl⟩, rfl⟩)
    (hlist Ra a hRa') (hlist Rb b hRb')
  rw [Finset.sum_map, Finset.sum_map] at hmain
  exact hmain

end IsPhaseFamily

end SymmetricFamilyCount
