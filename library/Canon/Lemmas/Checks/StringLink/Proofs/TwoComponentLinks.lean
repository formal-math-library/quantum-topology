/-
Two-component links up to link homotopy.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.LinkingInvariance
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.LinkHomotopy.Decide.Pole
import Canon.Lemmas.LinkHomotopy.KernelSurjective
import Canon.Lemmas.LinkHomotopy.Markov.Surjective

/-!
# Two-component links up to link homotopy

Up to link homotopy a link in the 3-sphere is the closure of a string link, and of two strings the
first can be made straight.  The first component is then the core of the standard solid torus, and
of the second only the number of its turns around the core is left.  In space this number is
proportional to the linking number.

## Main results

* `Checks.TwoComponentLinks.exists_linkHomotopic_standard`: the standard links of the 3-sphere.
* `Checks.TwoComponentLinks.linkHomotopic_iff_linkingNumber_eq`: two links of two components in
  space are link-homotopic exactly when they have the same linking number.
-/

open Set Function Real
open scoped unitInterval Manifold
open DiscStringLink (toSphere openDisc centres)
open LinkHomotopy

noncomputable section

namespace Checks.TwoComponentLinks

/-- Two configurations of a single strand are link-homotopic. -/
theorem homotopic_of_fin_one {p : Fin 1 → ℂ} (c d : Config p) : c.Homotopic d := by
  have h : DiscStringLink.cylinder ⊆ DiscStringLink.cylinder \ c.others 0 := fun x hx =>
    ⟨hx, fun h => by
      obtain ⟨j, hj, -⟩ := Config.mem_others.1 h
      exact hj (Subsingleton.elim j 0)⟩
  exact Config.homotopic_update (Path.HomotopicIn.of_convex convex_cylinder h (c.mem 0) (d.mem 0))
    fun j hj => absurd (Subsingleton.elim j 0) hj

/-- The standard links of the 3-sphere: the core of the standard solid torus, and a circle that
runs `k` times around it. -/
def standard (k : ℤ) : Fin 2 → ℝ → ThreeSphere :=
  ![fun θ => toSphere 0 (θ / (2 * π)), fun θ => toSphere (Circle.exp (k * θ)) 0]

/-- A closed curve that avoids the core runs around it a number of times. -/
theorem exists_linkHomotopic_standard_of_ne {q : ℝ → ThreeSphere} (hc : Continuous q)
    (hp : Periodic q (2 * π)) (h0 : ∀ θ, (q θ : SphereSpace) 0 ≠ 0) :
    ∃ k : ℤ, Knot.LinkHomotopic ![fun θ => toSphere 0 (θ / (2 * π)), q] (standard k) := by
  have hn : ∀ θ, ‖(q θ : SphereSpace) 0‖ ≠ 0 := fun θ => norm_ne_zero_iff.2 (h0 θ)
  have hw : Continuous fun θ => (q θ : SphereSpace) 0 := by fun_prop
  let a : ℝ → Circle := fun θ => ⟨‖(q θ : SphereSpace) 0‖⁻¹ • (q θ : SphereSpace) 0,
    mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn θ)])⟩
  have ha : Continuous a := ((hw.norm.inv₀ hn).smul hw).subtype_mk _
  have hap : Periodic a (2 * π) := fun θ => Subtype.ext (by simp only [a, hp θ])
  obtain ⟨φ, hφ⟩ := Circle.exists_lift (Knot.curveLoop a ha hap)
  obtain ⟨k, hk⟩ := Circle.exists_int_of_lift φ.continuous hφ
  have hφ' : ∀ θ, (q θ : SphereSpace) 0 = ‖(q θ : SphereSpace) 0‖ • (Circle.exp (φ θ) : ℂ) :=
    fun θ => by
      rw [hφ, Knot.curveLoop_exp, smul_smul, mul_inv_cancel₀ (hn θ), one_smul]
  let P : ℝ → I := projIcc 0 1 zero_le_one
  let r : ℝ × ℝ → ℝ := fun w => (1 - (P w.1 : ℝ)) * ‖(q w.2 : SphereSpace) 0‖ + P w.1
  have hr : ∀ w, 0 < r w := fun w => by
    have h1 : 0 < ‖(q w.2 : SphereSpace) 0‖ := (norm_nonneg _).lt_of_ne' (hn _)
    have h2 := (P w.1).2.1
    have h3 := (P w.1).2.2
    rcases h2.eq_or_lt with h | h
    · simp only [r, ← h]; linarith
    · simp only [r]; nlinarith
  let v : ℝ × ℝ → SphereSpace := fun w =>
    !₂[r w • (Circle.exp ((1 - P w.1) * φ w.2 + P w.1 * (k * w.2)) : ℂ),
      (1 - (P w.1 : ℝ)) • (q w.2 : SphereSpace) 1 + ((P w.1 : ℝ) : ℂ)]
  have hv0 : ∀ w, v w 0 ≠ 0 := fun w => by
    simp only [v, Matrix.cons_val_zero]
    exact smul_ne_zero (hr w).ne' (Circle.coe_ne_zero _)
  have hv : ∀ w, v w ≠ 0 := fun w e => hv0 w (by simp [e])
  have hvc : Continuous v := by
    simp only [v, r]
    fun_prop
  have hcoe : ∀ w, (radial (v w) (hv w) : SphereSpace) 0 ≠ 0 := fun w =>
    smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (hv w))) (hv0 w)
  have hrad : ∀ {w w'}, v w = v w' → radial (v w) (hv w) = radial (v w') (hv w') := fun h =>
    Subtype.ext (by simp only [radial, h])
  have hcore : ∀ s w, toSphere 0 s ≠ radial (v w) (hv w) := fun s w e => hcoe w <| by
    rw [← e, (coe_toSphere _ _).1, smul_zero]
  refine ⟨k, ![fun w => toSphere 0 (w.2 / (2 * π)), fun w => radial (v w) (hv w)], fun i => ?_,
    fun i u t => ?_, fun i t => ?_, fun i t => ?_, fun u _ i j hij s t => ?_⟩
  · fin_cases i
    · exact continuous_toSphere.comp (f := fun w : ℝ × ℝ => ((0 : ℂ), w.2 / (2 * π))) (by fun_prop)
    · exact continuous_radial hvc hv
  · fin_cases i
    · exact toSphere_eq_iff.2 ⟨rfl, 1, by simp [add_div]⟩
    · refine hrad ?_
      have e : (1 - (P u : ℝ)) * φ (t + 2 * π) + P u * (k * (t + 2 * π)) =
          (1 - (P u : ℝ)) * φ t + P u * (k * t) + k * (2 * π) := by rw [hk]; ring
      simp only [v, r, hp t, e]
      rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  · fin_cases i
    · rfl
    · have e : v (0, t) = q t := by
        refine PiLp.ext fun j => ?_
        fin_cases j
        · simpa [v, r, P] using (hφ' t).symm
        · simp [v, P]
      refine Subtype.ext ?_
      show ‖v (0, t)‖⁻¹ • v (0, t) = q t
      rw [e, mem_sphere_zero_iff_norm.1 (q t).2, inv_one, one_smul]
  · fin_cases i
    · rfl
    · have e : v (1, t) = !₂[(Circle.exp (k * t) : ℂ), 1] := by
        simp [v, r, P, -Circle.coe_exp]
      refine Subtype.ext ?_
      show ‖v (1, t)‖⁻¹ • v (1, t) = toSphere (Circle.exp (k * t)) 0
      rw [e, toSphere, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, -Circle.coe_exp]
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hcore _ _
    · exact (hcore _ _).symm
    · exact absurd rfl hij

/-- **Standard links of two components.**  Every link of two components in the 3-sphere is
link-homotopic to a standard one. -/
theorem exists_linkHomotopic_standard {c : Fin 2 → ℝ → ThreeSphere} (hc : ∀ i, Continuous (c i))
    (hp : ∀ i, Periodic (c i) (2 * π)) (hd : ∀ i j, i ≠ j → ∀ s t, c i s ≠ c j t) :
    ∃ k : ℤ, Knot.LinkHomotopic c (standard k) := by
  let p : Fin 2 ↪ openDisc := ⟨![⟨0, by simp⟩, ⟨1 / 2, by norm_num⟩], fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all⟩
  obtain ⟨γ, hγ⟩ := exists_closure_linkHomotopic p c hc hp hd
  obtain ⟨d, hγd, hs⟩ := Config.exists_others_straight (p := centres p) (fun i => (p i).2) 1
    ((Subtype.val_injective.comp p.injective).comp Fin.succAbove_right_injective)
    (c := Config.ofDisc γ) (homotopic_of_fin_one _ _)
  rw [← Config.closure_ofDisc] at hγ
  have h1 := hγ.trans (Config.linkHomotopic_closure hγd)
  obtain ⟨hdc, hdp, hdd⟩ := d.closure_props
  have h0 : d.closure 0 = fun θ => toSphere 0 (θ / (2 * π)) := funext fun θ => by
    rw [Config.closure_apply, Config.curve, Path.extend_apply _ (unitInterval.fract_mem _),
      hs 0 (by decide)]
    exact toSphere_eq_iff.2 ⟨rfl, -⌊θ / (2 * π)⌋, by
      push_cast; linarith [Int.fract_add_floor (θ / (2 * π))]⟩
  obtain ⟨k, hk⟩ := exists_linkHomotopic_standard_of_ne (hdc 1) (hdp 1) fun θ h => by
    rw [Config.closure_apply, (coe_toSphere _ _).1] at h
    have hz := (smul_eq_zero.1 h).resolve_left (by positivity)
    refine hdd 1 0 (by decide) θ
      (2 * π * (d.curve 1 (Int.fract (θ / (2 * π)))).2) ?_
    rw [h0, Config.closure_apply, hz]
    congr 1
    field_simp
  refine ⟨k, h1.trans ?_⟩
  convert hk using 1
  funext i
  fin_cases i
  · exact h0
  · rfl

/-- The standard links miss the pole of the 3-sphere. -/
theorem standard_ne_pole (k : ℤ) (i : Fin 2) (θ : ℝ) : standard k i θ ≠ pole := fun e => by
  have e1 : (standard k i θ : SphereSpace) 1 = 0 := by rw [e]; simp [pole]
  fin_cases i <;> simp only [standard, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, (coe_toSphere _ _).2] at e1 <;>
    exact smul_ne_zero (by positivity) (Circle.coe_ne_zero _) e1

/-- The standard links are links. -/
theorem standard_props (k : ℤ) : Knot.LinkHomotopic (standard k) (standard k) := by
  refine Knot.LinkHomotopic.refl (fun i => ?_) (fun i θ => ?_) fun i j hij s t e => ?_
  · fin_cases i
    · exact continuous_toSphere.comp (f := fun θ : ℝ => ((0 : ℂ), θ / (2 * π))) (by fun_prop)
    · exact continuous_toSphere.comp (f := fun θ : ℝ => ((Circle.exp (k * θ) : ℂ), (0 : ℝ)))
        (by fun_prop)
  · fin_cases i
    · exact toSphere_eq_iff.2 ⟨rfl, 1, by simp [add_div]⟩
    · show toSphere (Circle.exp (k * (θ + 2 * π))) 0 = toSphere (Circle.exp (k * θ)) 0
      rw [mul_add, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  · fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact Circle.coe_ne_zero _ (toSphere_eq_iff.1 e).1.symm
    · exact Circle.coe_ne_zero _ (toSphere_eq_iff.1 e).1
    · exact hij rfl

/-- The standard links in space, by stereographic projection. -/
def spaceStandard (k : ℤ) (i : Fin 2) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(sphereToSpace (standard k i θ)).1, (sphereToSpace (standard k i θ)).2.1,
    (sphereToSpace (standard k i θ)).2.2]

/-- The map of the coordinates to the Euclidean space is continuous and injective. -/
theorem continuous_injective_vec : Continuous (fun v : ℝ × ℝ × ℝ =>
      (!₂[v.1, v.2.1, v.2.2] : EuclideanSpace ℝ (Fin 3))) ∧
    Injective fun v : ℝ × ℝ × ℝ => (!₂[v.1, v.2.1, v.2.2] : EuclideanSpace ℝ (Fin 3)) := by
  refine ⟨by fun_prop, fun v w e => ?_⟩
  have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) e
  have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) e
  have e2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) e
  exact Prod.ext e0 (Prod.ext e1 e2)

/-- The projections of the standard links are links. -/
theorem sphereToSpace_standard_props (k : ℤ) : Knot.LinkHomotopic
    (fun i θ => sphereToSpace (standard k i θ)) fun i θ => sphereToSpace (standard k i θ) := by
  obtain ⟨hsc, hsp, hsd⟩ := (standard_props k).left_props
  refine Knot.LinkHomotopic.refl (fun i => ?_) (fun i θ => by simp only [hsp i θ])
    fun i j hij s t e => hsd i j hij s t (by
      rw [← spaceToSphere_sphereToSpace (standard_ne_pole k i s), e,
        spaceToSphere_sphereToSpace (standard_ne_pole k j t)])
  have h0 : ∀ θ, 1 - ((standard k i θ : SphereSpace) 0).re ≠ 0 := fun θ =>
    (sub_pos.2 (re_lt_one_of_ne_pole (standard_ne_pole k i θ))).ne'
  have := hsc i
  simp only [sphereToSpace]
  fun_prop (disch := assumption)

/-- **Standard links in space.**  Every link of two components in space is link-homotopic to a
standard one. -/
theorem exists_linkHomotopic_spaceStandard {γ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : Knot.LinkHomotopic γ γ) : ∃ k : ℤ, Knot.LinkHomotopic γ (spaceStandard k) := by
  have h1 := hγ.map Knot.coords3.continuous Knot.coords3_injective
  obtain ⟨hc, hp, hd⟩ := (h1.map continuous_spaceToSphere spaceToSphere_injective).left_props
  obtain ⟨k, hk⟩ := exists_linkHomotopic_standard hc hp hd
  have h2 := (linkHomotopic_spaceToSphere_iff h1 (sphereToSpace_standard_props k)).1 (by
    simpa only [spaceToSphere_sphereToSpace (standard_ne_pole k _ _)] using hk)
  refine ⟨k, ?_⟩
  convert h2.map continuous_injective_vec.1 continuous_injective_vec.2 using 1
  · funext i t
    refine PiLp.ext fun j => ?_
    fin_cases j <;> rfl
  · rfl

/-- The first component of the standard links is the unit circle of the plane. -/
theorem spaceStandard_zero (k : ℤ) (θ : ℝ) : spaceStandard k 0 θ = !₂[cos θ, sin θ, 0] := by
  have hπ : 2 * π * (θ / (2 * π)) = θ := by field_simp
  have h := coe_toSphere 0 (θ / (2 * π))
  rw [hπ] at h
  simp only [spaceStandard, sphereToSpace, standard, Matrix.cons_val_zero, h.1, h.2]
  simp

/-- **The linking number of the standard links.**  A link that is link-homotopic to the `k`-th
standard link has `k` times the linking number of the first. -/
theorem exists_curveLinkingNumber_eq : ∃ c : ℤ, ∀ (k : ℤ)
    (γ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)), (∀ i, ContDiff ℝ 1 (γ i)) →
      Knot.LinkHomotopic γ (spaceStandard k) →
        Knot.curveLinkingNumber (γ 0) (γ 1) = k * c := by
  let K : ℝ → EuclideanSpace ℝ (Fin 3) := fun θ => !₂[cos θ, sin θ, 0]
  have hK : ContDiff ℝ 1 K := by
    rw [contDiff_piLp]
    intro i
    fin_cases i <;> simp [K] <;> fun_prop
  have hp : Periodic K (2 * π) := fun θ => by simp [K]
  have hS : ∀ k, Knot.LinkHomotopic (spaceStandard k) (spaceStandard k) := fun k =>
    (sphereToSpace_standard_props k).map continuous_injective_vec.1 continuous_injective_vec.2
  have hSc := fun k => (hS k).left_props.1 1
  have hSp := fun k => (hS k).left_props.2.1 1
  let E : ℤ → C(Circle, ↥(range K)ᶜ) := fun k =>
    ⟨fun z => ⟨Knot.curveLoop (spaceStandard k 1) (hSc k) (hSp k) z, fun ⟨s, hs⟩ => by
      obtain ⟨t, ht⟩ := Knot.curveLoop_mem_range (spaceStandard k 1) (hSc k) (hSp k) z
      exact (hS k).left_props.2.2 0 1 (by decide) s t
        ((spaceStandard_zero k s).trans (hs.trans ht.symm))⟩,
      (ContinuousMap.continuous _).subtype_mk _⟩
  have hE : ∀ k t, (E k (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = spaceStandard k 1 t :=
    fun k t => Knot.curveLoop_exp _ _ _ t
  refine ⟨Knot.loopLinking hK hp (E 1), fun k γ hγ h => ?_⟩
  have hk : Knot.loopLinking hK hp (E k) = k * Knot.loopLinking hK hp (E 1) :=
    Knot.loopLinking_eq_mul_of_lift hK hp (E k) (E 1) (θ := fun s => k * s) (by fun_prop)
      (fun s => by ring) fun s => Subtype.ext (by
        have e : standard k 1 (2 * π * s) = standard 1 1 (2 * π * (k * s)) := by
          show toSphere (Circle.exp (k * (2 * π * s))) 0 =
            toSphere (Circle.exp ((1 : ℤ) * (2 * π * (k * s)))) 0
          congr 3
          push_cast
          ring
        simp only [hE, spaceStandard, e])
  rw [← hk, LowDimensionalTopology.loopLinking_eq_port]
  obtain ⟨-, hγp, hγd⟩ := h.left_props
  have hpair : Port.AreDisjointLoops (fun s => γ 0 (2 * π * s)) fun s => γ 1 (2 * π * s) :=
    ⟨(hγ 0).comp (contDiff_const.mul contDiff_id), (hγ 1).comp (contDiff_const.mul contDiff_id),
      fun s => by simp only [mul_add, mul_one, hγp 0 _], fun s => by
        simp only [mul_add, mul_one, hγp 1 _], fun s t => hγd 0 1 (by decide) _ _⟩
  have h1 : Knot.curveLinkingNumber (γ 0) (γ 1) = Port.linkingNumber hpair := by
    rw [Knot.curveLinkingNumber, LowDimensionalTopology.linkingIntegral_eq_mul_gaussLinkingIntegral (hγ 0)
      (hγ 1) (hγp 0) (hγp 1) (hγd 0 1 (by decide)), mul_div_cancel_left₀ _ (by positivity)]
    rfl
  obtain ⟨F, hF, hFp, hF0, hF1, hFd⟩ := h
  have h2 := Port.loopLinking_eq_of_homotopy (Γ := fun u s => F 0 (u, 2 * π * s))
    (Δ := fun u s => F 1 (u, 2 * π * s)) ((hF 0).comp (by fun_prop)) ((hF 1).comp (by fun_prop))
    (fun u s => by simp only [mul_add, mul_one, hFp]) (fun u s => by
      simp only [mul_add, mul_one, hFp]) fun u hu s t => hFd u hu 0 1 (by decide) _ _
  simp only [hF0, hF1] at h2
  rw [h1, ← Port.loopLinking_eq_linkingNumber, h2]
  simp only [hE, spaceStandard_zero, K]

/-- Two pairs of disjoint closed curves in space, which may be singular, are link-homotopic exactly
when they have the same linking number. -/
theorem linkHomotopic_iff_curveLinkingNumber_eq {γ γ' : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ i, ContDiff ℝ 1 (γ i)) (hc' : ∀ i, ContDiff ℝ 1 (γ' i))
    (hp : ∀ i, Periodic (γ i) (2 * π)) (hp' : ∀ i, Periodic (γ' i) (2 * π))
    (hd : ∀ s t, γ 0 s ≠ γ 1 t) (hd' : ∀ s t, γ' 0 s ≠ γ' 1 t) :
    Knot.LinkHomotopic γ γ' ↔
      Knot.curveLinkingNumber (γ 0) (γ 1) = Knot.curveLinkingNumber (γ' 0) (γ' 1) := by
  have hpair : ∀ {δ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)}, (∀ s t, δ 0 s ≠ δ 1 t) →
      ∀ i j, i ≠ j → ∀ s t, δ i s ≠ δ j t := fun h i j hij s t => by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h s t
    · exact (h t s).symm
    · exact absurd rfl hij
  obtain ⟨c, hL⟩ := exists_curveLinkingNumber_eq
  have hc0 : c ≠ 0 := by
    rintro rfl
    have hH : ∀ i, ContDiff ℝ 1 (Knot.hopfLink i) := fun i =>
      (contMDiff_iff_contDiff.1 (Knot.hopfLink.contMDiff i)).of_le ENat.LEInfty.out
    obtain ⟨m, hm⟩ := exists_linkHomotopic_spaceStandard (γ := fun i => Knot.hopfLink i)
      (Knot.LinkHomotopic.refl (fun i => (hH i).continuous) Knot.hopfLink.periodic
        fun i j => Knot.hopfLink.apply_ne_of_ne)
    have h := Knot.Link.linkingNumber_hopfLink (i := 0) (j := 1) (by decide)
    rw [Knot.Link.linkingNumber, if_neg (by decide), hL m _ hH hm] at h
    omega
  obtain ⟨k, hk⟩ := exists_linkHomotopic_spaceStandard
    (Knot.LinkHomotopic.refl (fun i => (hc i).continuous) hp (hpair hd))
  obtain ⟨k', hk'⟩ := exists_linkHomotopic_spaceStandard
    (Knot.LinkHomotopic.refl (fun i => (hc' i).continuous) hp' (hpair hd'))
  rw [hL k γ hc hk, hL k' γ' hc' hk', mul_left_inj' hc0]
  constructor
  · intro h
    exact mul_right_cancel₀ hc0 ((hL k γ hc hk).symm.trans (hL k' γ hc (h.trans hk')))
  · rintro rfl
    exact hk.trans hk'.symm

/-- **Links of two components.**  In space they are link-homotopic exactly when their linking
numbers agree. -/
theorem linkHomotopic_iff_linkingNumber_eq
    (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) :
    Knot.LinkHomotopic (fun i => L i) (fun i => L' i) ↔
      L.linkingNumber 0 1 = L'.linkingNumber 0 1 := by
  have hC : ∀ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) i, ContDiff ℝ 1 (L i) := fun L i =>
    (contMDiff_iff_contDiff.1 (L.contMDiff i)).of_le ENat.LEInfty.out
  exact linkHomotopic_iff_curveLinkingNumber_eq (hC L) (hC L') L.periodic L'.periodic
    (L.apply_ne_of_ne (by decide)) (L'.apply_ne_of_ne (by decide))

end Checks.TwoComponentLinks
