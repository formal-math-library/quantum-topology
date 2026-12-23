import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace BoundaryCriterion

/-- coordinates of a point of the PL circle: non-negative, sum 1, one of them zero -/
lemma circ_coord (p : stdPLCircle) : (∀ i, 0 ≤ (p : Fin (2 + 1) →₀ ℝ) i) ∧
    (p : Fin (2 + 1) →₀ ℝ) 0 + (p : Fin (2 + 1) →₀ ℝ) 1 + (p : Fin (2 + 1) →₀ ℝ) 2 = 1 ∧
    ∃ j, (p : Fin (2 + 1) →₀ ℝ) j = 0 := by
  obtain ⟨s, ⟨w, ⟨_, hw⟩, rfl⟩, hx⟩ := (mem_space_iff).1 p.2
  obtain ⟨j, hj⟩ : ∃ j, j ∉ w := by
    by_contra h
    push Not at h
    exact hw (Finset.eq_univ_iff_forall.2 h)
  let S : Set (Fin (2 + 1) →₀ ℝ) := {y | (∀ i, 0 ≤ y i) ∧ y 0 + y 1 + y 2 = 1 ∧ y j = 0}
  have hS : Convex ℝ S := by
    intro y hy z hz a b ha hb hab
    refine ⟨fun i => ?_, ?_, ?_⟩
    · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hy.1 i; have := hz.1 i; positivity
    · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination a * hy.2.1 + b * hz.2.1 + hab
    · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hy.2.2, hz.2.2, mul_zero, add_zero]
  have hsub : ((w.image fun i => Finsupp.single i (1 : ℝ) : Finset _) : Set _) ⊆ S := by
    intro y hy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    refine ⟨fun k => ?_, ?_, ?_⟩
    · simp only [Finsupp.single_apply]; split_ifs <;> norm_num
    · clear hi hij; fin_cases i <;> simp
    · simp [hij]
  have := convexHull_min hsub hS hx
  exact ⟨this.1, this.2.1, j, this.2.2⟩

/-- a coordinate vector with non-negative entries of sum 1, one of them zero, is on ∂Δ² -/
lemma mem_of_coord (v : Fin (2 + 1) → ℝ) (h0 : ∀ i, 0 ≤ v i) (h1 : v 0 + v 1 + v 2 = 1)
    (j : Fin (2 + 1)) (hj : v j = 0) :
    Finsupp.equivFunOnFinite.symm v ∈ (stdSimplexBoundary 2).space := by
  have key : ∀ k l : Fin (2 + 1), k ≠ l → v k + v l = 1 → (∀ i, i ≠ k → i ≠ l → v i = 0) →
      Finsupp.equivFunOnFinite.symm v ∈ (stdSimplexBoundary 2).space := by
    intro k l hkl hs hz
    have hl1 : v l ≤ 1 := by linarith [h0 k]
    convert lineMap_mem k l hkl ⟨v l, h0 l, hl1⟩ using 1
    ext i
    simp only [Finsupp.coe_equivFunOnFinite_symm, AffineMap.lineMap_apply_module,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply]
    by_cases hik : k = i
    · subst hik; simp [Ne.symm hkl]; linarith
    · by_cases hil : l = i
      · subst hil; simp [hkl]
      · simp [hik, hil, hz i (Ne.symm hik) (Ne.symm hil)]
  fin_cases j
  · exact key 1 2 (by decide) (by simp at hj; linarith) (fun i h1 h2 => by
      fin_cases i <;> simp_all)
  · exact key 0 2 (by decide) (by simp at hj; linarith) (fun i h1 h2 => by
      fin_cases i <;> simp_all)
  · exact key 0 1 (by decide) (by simp at hj; linarith) (fun i h1 h2 => by
      fin_cases i <;> simp_all)

/-- c_j z = Re (z * conj ω^j), ω = exp (2πi/3) -/
def cc (j : Fin (2 + 1)) (z : ℂ) : ℝ :=
  z.re * ![1, -1 / 2, -1 / 2] j + z.im * ![0, √3 / 2, -(√3 / 2)] j
/-- m z = max_j (-2 c_j z) -/
def mm (z : ℂ) : ℝ := max (-2 * cc 0 z) (max (-2 * cc 1 z) (-2 * cc 2 z))
/-- the coordinates of the radial retraction to ∂Δ² -/
def qq (z : ℂ) (j : Fin (2 + 1)) : ℝ := 1 / 3 + 2 / 3 * cc j z / mm z

lemma cc_sum (z : ℂ) : cc 0 z + cc 1 z + cc 2 z = 0 := by
  simp only [cc]; simp; ring

lemma mm_pos {z : ℂ} (hz : z ≠ 0) : 0 < mm z := by
  by_contra h
  push Not at h
  have h0 : -2 * cc 0 z ≤ 0 := (le_max_left _ _).trans h
  have h1 : -2 * cc 1 z ≤ 0 := ((le_max_left _ _).trans (le_max_right _ _)).trans h
  have h2 : -2 * cc 2 z ≤ 0 := ((le_max_right _ _).trans (le_max_right _ _)).trans h
  have hs := cc_sum z
  have e0 : cc 0 z = 0 := by linarith
  have e1 : cc 1 z = 0 := by linarith
  simp only [cc] at e0 e1
  simp at e0 e1
  have hre : z.re = 0 := e0
  have him : z.im = 0 := by
    rw [hre] at e1
    have : (0 : ℝ) < √3 := by positivity
    nlinarith
  exact hz (Complex.ext hre him)

lemma qq_mem {z : ℂ} (hz : z ≠ 0) :
    Finsupp.equivFunOnFinite.symm (qq z) ∈ (stdSimplexBoundary 2).space := by
  have hm := mm_pos hz
  have hs := cc_sum z
  have hle : ∀ j, -2 * cc j z ≤ mm z := by
    intro j; fin_cases j
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hq : ∀ j, qq z j = (mm z + 2 * cc j z) / (3 * mm z) := by
    intro j; simp only [qq]; field_simp
  obtain ⟨j, hj⟩ : ∃ j, -2 * cc j z = mm z := by
    rcases max_choice (-2 * cc 0 z) (max (-2 * cc 1 z) (-2 * cc 2 z)) with h | h
    · exact ⟨0, by rw [mm, h]⟩
    · rcases max_choice (-2 * cc 1 z) (-2 * cc 2 z) with h' | h'
      · exact ⟨1, by rw [mm, h, h']⟩
      · exact ⟨2, by rw [mm, h, h']⟩
  refine mem_of_coord _ (fun i => ?_) ?_ j ?_
  · rw [hq]; have := hle i; apply div_nonneg <;> linarith
  · rw [hq, hq, hq, ← add_div, ← add_div, div_eq_one_iff_eq (by positivity)]
    linarith
  · rw [hq, div_eq_zero_iff]; left; linarith

/-- the radial retraction of ℂ \ {0} onto the triangle ∂Δ² -/
def Rs (z : {z : ℂ // z ≠ 0}) : stdPLCircle := ⟨_, qq_mem z.2⟩

lemma Rs_coord (z : {z : ℂ // z ≠ 0}) (j : Fin (2 + 1)) :
    ((Rs z : stdPLCircle) : Fin (2 + 1) →₀ ℝ) j = qq z.1 j := rfl

lemma continuous_Rs : Continuous Rs := by
  refine continuous_induced_rng.2 (continuous_pi fun j => ?_)
  show Continuous fun z : {z : ℂ // z ≠ 0} => qq z.1 j
  have hc : ∀ i, Continuous fun z : {z : ℂ // z ≠ 0} => cc i z.1 := fun i => by
    simp only [cc]; fun_prop
  have hm : Continuous fun z : {z : ℂ // z ≠ 0} => mm z.1 := by
    simp only [mm]
    exact ((continuous_const.mul (hc 0)).max
      ((continuous_const.mul (hc 1)).max (continuous_const.mul (hc 2))))
  simp only [qq]
  exact continuous_const.add ((continuous_const.mul (hc j)).div hm fun z => (mm_pos z.2).ne')

/-- the cube roots of unity -/
lemma exp_one : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / 3) =
    -1 / 2 + (√3 / 2 : ℝ) * Complex.I := by
  have : 2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / 3 = ((Real.pi - Real.pi / 3 : ℝ) : ℂ) *
      Complex.I := by push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub,
    Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

lemma exp_two : Complex.exp (2 * Real.pi * Complex.I * ((2 : ℕ) : ℂ) / 3) =
    -1 / 2 - (√3 / 2 : ℝ) * Complex.I := by
  have : 2 * Real.pi * Complex.I * ((2 : ℕ) : ℂ) / 3 = ((Real.pi / 3 + Real.pi : ℝ) : ℂ) *
      Complex.I := by push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_add_pi,
    Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

lemma triEmb_eq (p : stdPLCircle) : triEmb p = ((p : Fin (2 + 1) →₀ ℝ) 0 : ℂ) +
    ((p : Fin (2 + 1) →₀ ℝ) 1 : ℂ) * (-1 / 2 + (√3 / 2 : ℝ) * Complex.I) +
    ((p : Fin (2 + 1) →₀ ℝ) 2 : ℂ) * (-1 / 2 - (√3 / 2 : ℝ) * Complex.I) := by
  rw [triEmb, Fin.sum_univ_three, ← exp_one, ← exp_two]
  simp

lemma cc_tri (p : stdPLCircle) (ε : ℝ) (j : Fin (2 + 1)) :
    cc j (ε * triEmb p) = ε * (3 * (p : Fin (2 + 1) →₀ ℝ) j - 1) / 2 := by
  obtain ⟨-, hs, -⟩ := circ_coord p
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [triEmb_eq]
  fin_cases j <;> simp [cc]
  · linear_combination (-ε / 2) * hs
  · linear_combination (-ε / 2) * hs +
      (ε * ((p : Fin (2 + 1) →₀ ℝ) 1 - (p : Fin (2 + 1) →₀ ℝ) 2) / 4) * h3
  · linear_combination (-ε / 2) * hs -
      (ε * ((p : Fin (2 + 1) →₀ ℝ) 1 - (p : Fin (2 + 1) →₀ ℝ) 2) / 4) * h3

lemma mm_tri (p : stdPLCircle) {ε : ℝ} (hε : 0 < ε) : mm (ε * triEmb p) = ε := by
  obtain ⟨h0, -, j, hj⟩ := circ_coord p
  simp only [mm, cc_tri]
  have hl : ∀ i, -2 * (ε * (3 * (p : Fin (2 + 1) →₀ ℝ) i - 1) / 2) ≤ ε := fun i => by
    nlinarith [h0 i]
  refine le_antisymm (max_le (hl 0) (max_le (hl 1) (hl 2))) ?_
  fin_cases j
  · exact le_of_eq_of_le (by simp at hj; rw [hj]; ring) (le_max_left _ _)
  · exact le_of_eq_of_le (by simp at hj; rw [hj]; ring)
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact le_of_eq_of_le (by simp at hj; rw [hj]; ring)
      ((le_max_right _ _).trans (le_max_right _ _))

lemma triEmb_ne (p : stdPLCircle) : triEmb p ≠ 0 := by
  intro h
  have := mm_tri p one_pos
  rw [Complex.ofReal_one, one_mul, h] at this
  simp [mm, cc] at this

/-- R (ε · triEmb p) = p -/
lemma Rs_tri (z : {z : ℂ // z ≠ 0}) (p : stdPLCircle) {ε : ℝ} (hε : 0 < ε)
    (hz : z.1 = ε * triEmb p) : Rs z = p := by
  refine Subtype.ext (Finsupp.ext fun j => ?_)
  rw [Rs_coord, qq, hz, mm_tri p hε, cc_tri]
  field_simp
  ring

/-- the identity path of the unit interval -/
def iPath : Path (0 : unitInterval) 1 where
  toFun := id
  continuous_toFun := continuous_id
  source' := rfl
  target' := rfl

lemma ev_square {A : Type} [AddCommGroup A] (G : C(unitInterval × unitInterval, stdPLCircle))
    (σ : Coc A stdPLCircle) (h0 : ∀ t, G (0, t) = stdLoop t) (h01 : ∀ s, G (s, 0) = G (s, 1))
    (h1 : ∀ t, G (1, t) = G (1, 0)) : ev σ stdLoop = 0 := by
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩
  let τ := pull G σ
  let P0 : Path ((0, 0) : unitInterval × unitInterval) (0, 1) := (Path.refl 0).prod iPath
  let L : Path ((0, 0) : unitInterval × unitInterval) (1, 0) := iPath.prod (Path.refl 0)
  let T : Path ((1, 0) : unitInterval × unitInterval) (1, 1) := (Path.refl 1).prod iPath
  let U : Path ((0, 1) : unitInterval × unitInterval) (1, 1) := iPath.prod (Path.refl 1)
  have hh := ev_homotopic τ (SimplyConnectedSpace.paths_homotopic P0 (L.trans (T.trans U.symm)))
  rw [ev_trans, ev_trans, ev_symm] at hh
  have hx : G (0, 0) = vtx 0 := by rw [h0]; exact stdLoop.source
  have hy : G (0, 1) = vtx 0 := by rw [h0]; exact stdLoop.target
  have eP : ev τ P0 = ev σ stdLoop := by
    rw [ev_pull, ← ev_cast σ stdLoop hx hy]
    congr 1
    exact Path.ext (funext fun t => h0 t)
  have eT : ev τ T = 0 := ev_const σ (T.map G.continuous) fun t => h1 t
  have eU : ev τ U = ev τ L := by
    rw [ev_pull, ev_pull, ← ev_cast σ (L.map G.continuous) (h01 0).symm (h01 1).symm]
    congr 1
    exact Path.ext (funext fun s => (h01 s).symm)
  rw [eP, eT, eU] at hh
  rw [hh]
  abel

theorem notBdCrit_aux {A : Type} [AddCommGroup A] (hA : CircleEx A) (a : A) (ha : a ≠ 0) :
    NotBdCrit := by
  intro X _ x N Ψ hN hxN hΨ hz hloop hBd
  obtain ⟨N', hN', hH⟩ := hBd N (hN.mem_nhds hxN)
  obtain ⟨b, γ, ε, hε, hγ, hγΨ⟩ := hloop N' hN'
  have hγx : range γ ⊆ N' \ {x} := by
    rintro _ ⟨t, rfl⟩
    refine ⟨(hγ ⟨t, rfl⟩).1, fun h => ?_⟩
    have h0 := (hz _ (hγ ⟨t, rfl⟩).2).2 h
    rw [hγΨ] at h0
    rcases mul_eq_zero.1 h0 with h' | h'
    · exact hε.ne' (Complex.ofReal_eq_zero.1 h')
    · exact triEmb_ne _ h'
  obtain ⟨H, hH0, hH01, hH1, hHN⟩ := hH b γ hγx
  have hΨH : Continuous fun p => Ψ (H p) :=
    hΨ.comp_continuous H.continuous fun p => (hHN ⟨p, rfl⟩).1
  have hne : ∀ p, Ψ (H p) ≠ 0 := fun p h => (hHN ⟨p, rfl⟩).2 ((hz _ (hHN ⟨p, rfl⟩).1).1 h)
  let G : C(unitInterval × unitInterval, stdPLCircle) :=
    ⟨fun p => Rs ⟨Ψ (H p), hne p⟩, continuous_Rs.comp (hΨH.subtype_mk hne)⟩
  have hG : ∀ p q, H p = H q → G p = G q := fun p q h => by
    show Rs _ = Rs _
    congr 1
    exact Subtype.ext (by simp only [h])
  obtain ⟨σ, hσ⟩ := hA a
  refine ha (hσ ▸ ev_square G σ (fun t => ?_) (fun s => hG _ _ (hH01 s))
    (fun t => hG _ _ (hH1 t)))
  exact Rs_tri _ _ hε (by simp only [hH0, hγΨ])

end BoundaryCriterion

namespace BoundaryCriterion
theorem notBdCrit (h1 : CircleEx (ZMod 2)) : NotBdCrit :=
  notBdCrit_aux h1 1 (by decide)

end BoundaryCriterion

end DijkgraafWitten
