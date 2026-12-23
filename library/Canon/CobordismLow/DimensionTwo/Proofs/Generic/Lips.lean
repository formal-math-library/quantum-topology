import Canon.CobordismLow.DimensionTwo.Proofs.Generic.CriticalFamilies
import Canon.Lemmas.CobordismLow.Generic.Cone
import Canon.Lemmas.CobordismLow.Generic.GenericJets
import Canon.Lemmas.CobordismLow.Generic.MixedPartial

/-!
# The lips locus of a generic family is finite

For the derivative `u` of a time function along the second vector of a frame the lips are the
critical points of `u` among its zeros.  A family over a simplex of such functions, smooth along
the fibres, is moved by small polynomials, zero over the boundary, so that over the parameters
outside a given neighbourhood of the boundary no jet in a compact window is flat; then each of
these members has finitely many lips in the window.

## Main results

* `CobordismLow.DimensionTwo.exists_forall_not_isFlatJet`: the perturbation.
* `CobordismLow.DimensionTwo.finite_setOf_fderiv_eq_zero_of_not_isFlatJet`: finitely many lips.
-/

open Set Filter Topology Canon.Bordism
open scoped ContDiff

noncomputable section

namespace CobordismLow.DimensionTwo

/-- Not being flat is open in the parameter and the point of a family smooth along the fibres,
moved by polynomials. -/
theorem eventually_not_isFlatJet_add {P : Type*} [TopologicalSpace P] {u : (ℝ × ℝ) × P → ℝ}
    (hu : IsSmoothAlongFibres u univ) {r : ℕ} {q : (P × JetSpace r) × (ℝ × ℝ)}
    (h : ¬ IsFlatJet r (jetAt (fun e => u (e, q.1.1) +
      jetPolynomial (jetOrder r + 1) (jetCoeff q.1.2) e) q.2)) :
    ∀ᶠ y : (P × JetSpace r) × (ℝ × ℝ) in 𝓝 q, ¬ IsFlatJet r (jetAt (fun e => u (e, y.1.1) +
      jetPolynomial (jetOrder r + 1) (jetCoeff y.1.2) e) y.2) := by
  simp only [IsFlatJet, not_forall, not_not] at h ⊢
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨σ, hσ⟩ := (isFiniteJet_iff_exists_det_ne_zero _ _).1 h
  have hus : ∀ p, ContDiff ℝ ∞ fun e => u (e, p) := fun p =>
    hu.contDiff_fibre p
  have hmono : ∀ a : ℕ × ℕ, Continuous fun y : ℝ × ℝ => monomialValue y a := fun a => by
    simp only [monomialValue]; fun_prop
  have hc : Continuous fun y : (P × JetSpace r) × (ℝ × ℝ) => jetMinor (jetOrder s) (jetAt
      (fun e => u (e, y.1.1) + jetPolynomial (jetOrder r + 1) (jetCoeff y.1.2) e) y.2) σ := by
    refine continuous_jetMinor_jetAt (P := P × JetSpace r) (f := fun p e => u (e, p.1) +
      jetPolynomial (jetOrder r + 1) (jetCoeff p.2) e) (fun i j => ?_) _ σ
    have he : ∀ y : (P × JetSpace r) × (ℝ × ℝ), mixedPartial i j (fun e => u (e, y.1.1) +
        jetPolynomial (jetOrder r + 1) (jetCoeff y.1.2) e) y.2 =
        (jetAt (fun e => u (e, y.1.1)) y.2 (i, j) + ∑ a : JetIndex (jetOrder r + 1),
          y.1.2 a * jetAt (fun e => 1 * monomialValue e a.exponents) y.2 (i, j)) *
        (Nat.factorial i * Nat.factorial j : ℕ) := fun y => by
      rw [← jetAt_add_jetPolynomial (hus _), jetAt, div_mul_cancel₀ _ (by positivity)]
    simp only [he, jetAt, mixedPartial_monomialValue]
    refine Continuous.mul (Continuous.add ?_ (continuous_finsetSum _ fun a _ => ?_))
      continuous_const
    · exact ((continuous_mixedPartial_of_isSmoothAlongFibres hu i j).comp
        (by fun_prop : Continuous fun y : (P × JetSpace r) × (ℝ × ℝ) => (y.1.1, y.2))).div_const _
    · exact ((continuous_apply a).comp (continuous_snd.comp continuous_fst)).mul
        ((continuous_const.mul (continuous_const.mul
          ((hmono _).comp continuous_snd))).div_const _)
  filter_upwards [hc.continuousAt.eventually_ne hσ] with y hy
  exact ⟨s, hs, (isFiniteJet_iff_exists_det_ne_zero _ _).2 ⟨σ, hy⟩⟩

/-- **Small polynomials make all jets in a window finite**, away from a neighbourhood of the
boundary. -/
theorem exists_forall_not_isFlatJet {l r : ℕ} (hr : l + 3 < r)
    {u : (ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)) → ℝ} (hu : IsSmoothAlongFibres u univ)
    {W : Set (ℝ × ℝ)} (hW : IsCompact W) {ε : ℝ} (hε : 0 < ε)
    {O : Set (stdSimplex ℝ (Fin (l + 1)))} (hO : IsOpen O)
    (hbd : ∀ s : stdSimplex ℝ (Fin (l + 1)), (∃ j, s j = 0) → s ∈ O) :
    ∃ c : C(stdSimplex ℝ (Fin (l + 1)), JetSpace r), (∀ s, (∃ j, s j = 0) → c s = 0) ∧
      (∀ s, ‖c s‖ < ε) ∧ ∀ s ∉ O, ∀ z ∈ W, ¬ IsFlatJet r (jetAt (fun e => u (e, s) +
        jetPolynomial (jetOrder r + 1) (jetCoeff (c s)) e) z) := by
  let J : stdSimplex ℝ (Fin (l + 1)) × JetSpace r → ℝ × ℝ → ℕ × ℕ → ℝ := fun q z =>
    jetAt (fun e => u (e, q.1) + jetPolynomial (jetOrder r + 1) (jetCoeff q.2) e) z
  let G : Set (stdSimplex ℝ (Fin (l + 1)) × JetSpace r) :=
    {q | ‖q.2‖ < ε ∧ (q.1 ∈ O ∨ ∀ z ∈ W, ¬ IsFlatJet r (J q z))}
  have hus : ∀ s, ContDiff ℝ ∞ fun e => u (e, s) := fun s =>
    hu.contDiff_fibre s
  have hG : IsOpen G := (isOpen_lt continuous_snd.norm continuous_const).inter
    ((hO.preimage continuous_fst).union
      (isOpen_iff_mem_nhds.2 fun q hq => hW.eventually_forall_of_forall_eventually fun z hz =>
        eventually_not_isFlatJet_add hu (q := (q, z)) (hq z hz)))
  have hconst : ∀ (s : stdSimplex ℝ (Fin (l + 1))) (N : Type) [Fintype N], Fintype.card N ≤ l →
      CubeExtends G (ContinuousMap.const _ s) := fun s N _ hN => by
    refine cubeExtends_const_of_dense hG hε (fun a ha => ha.1)
      (T := {a | ∀ z ∈ W, ¬ IsFlatJet r (J (s, a) z)}) (fun a ha hε' => ⟨hε', .inr ha⟩) N
      fun g hg => ?_
    let m : JetIndex (jetOrder r + 1) → ℝ × ℝ → JetIndex (jetOrder r + 1) → ℝ := fun a z q =>
      jetAt (fun e => 1 * monomialValue e a.exponents) z q.exponents
    -- the unknowns: the point of the cube, the height and the point of the plane
    let K : JetSpace r × ((N → ℝ) × ℝ × (ℝ × ℝ)) → JetSpace r := fun y q =>
      (y.2.2.1⁻¹ * (jetAt (fun e => u (e, s)) y.2.2.2 q.exponents +
        (1 - y.2.2.1) * ∑ a, g y.2.1 a * m a y.2.2.2 q)) + ∑ a, y.1 a * m a y.2.2.2 q
    have hm : ∀ a q, ContDiff ℝ 1 fun z => m a z q := fun a q => by
      refine ((contDiff_mixedPartial ?_ _ _).of_le (by simp)).div_const _
      exact contDiff_const.mul ((contDiff_fst.pow _).mul (contDiff_snd.pow _))
    refine (dense_setOf_forall_not_isFlatJet (κ := Unit) (r := r)
      (Z := fun _ => (N → ℝ) × ℝ × (ℝ × ℝ)) (fun _ => K) (fun _ => {y | 0 < y.2.2.1})
      (fun _ => by simp; omega) fun _ y hy => ?_).mono ?_
    · have hC : ContDiffAt ℝ 1 K y := contDiffAt_pi.2 fun q => by
        refine ContDiffAt.add ((contDiffAt_snd.snd.fst.inv (ne_of_gt hy)).mul (ContDiffAt.add ?_
          ((contDiffAt_const.sub contDiffAt_snd.snd.fst).mul
            (ContDiffAt.sum fun a _ => ContDiffAt.mul ?_ ?_))))
          (ContDiffAt.sum fun a _ => ContDiffAt.mul ?_ ?_)
        · simp only [jetAt]
          exact (((contDiff_mixedPartial (hus s) _ _).of_le (by simp)).contDiffAt.comp y
            contDiffAt_snd.snd.snd).div_const _
        · exact ((contDiff_apply ℝ ℝ a).comp hg).contDiffAt.comp y contDiffAt_snd.fst
        · exact (hm a q).contDiffAt.comp y contDiffAt_snd.snd.snd
        · exact (contDiff_apply ℝ ℝ a).contDiffAt.comp y contDiffAt_fst
        · exact (hm a q).contDiffAt.comp y contDiffAt_snd.snd.snd
      refine ⟨hC, fun v => ?_⟩
      obtain ⟨p, hp⟩ := exists_jetAt_jetPolynomial_eq r y.2.2.2 v
      let L : JetSpace r →ₗ[ℝ] JetSpace r :=
        { toFun := fun p q => ∑ a, p a * m a y.2.2.2 q
          map_add' := fun p p' => funext fun q => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c p => funext fun q => by simp [mul_assoc, Finset.mul_sum] }
      have h1 : HasFDerivAt (fun p => K (p, y.2)) ((fderiv ℝ K y).comp
          (ContinuousLinearMap.inl ℝ (JetSpace r) _)) y.1 := by
        have h0 : HasFDerivAt K (fderiv ℝ K y) (y.1, y.2) :=
          (hC.differentiableAt one_ne_zero).hasFDerivAt
        exact HasFDerivAt.comp (g := K) (f := fun p => (p, y.2)) y.1 h0
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) y.1 y.2)
      have h2 : HasFDerivAt (fun p => K (p, y.2)) (LinearMap.toContinuousLinearMap L) y.1 :=
        ((LinearMap.toContinuousLinearMap L).hasFDerivAt (x := y.1)).const_add fun q =>
          y.2.2.1⁻¹ * (jetAt (fun e => u (e, s)) y.2.2.2 q.exponents +
            (1 - y.2.2.1) * ∑ a, g y.2.1 a * m a y.2.2.2 q)
      refine ⟨p, ?_⟩
      rw [h1.unique h2]
      funext q
      have := jetAt_add_jetPolynomial (f := fun _ => (0 : ℝ)) contDiff_const p y.2.2.2 q.exponents
      simp only [zero_add] at this
      rw [hp q] at this
      have h00 : jetAt (fun _ => (0 : ℝ)) y.2.2.2 q.exponents = 0 := by
        have := mixedPartial_sub (f := fun _ => (0 : ℝ)) (g := fun _ => (0 : ℝ)) contDiff_const
          contDiff_const q.exponents.1 q.exponents.2
        simp only [sub_self] at this
        simp [jetAt, this]
      rw [h00, zero_add] at this
      exact this.symm
    · intro x hx w θ hθ z hz hflat
      refine hx () (w, θ, z) hθ.1 fun t ht hfin => hflat t ht ?_
      have := isFiniteJet_smul hfin hθ.1.ne'
      refine (isFiniteJet_congr fun i j hij => ?_).1 this
      have hle : i + j ≤ jetOrder r + 1 := hij.trans (Nat.succ_le_succ (jetOrder_mono ht))
      show θ * jetCoeff (K (x, (w, θ, z))) (i, j) = J (s, θ • x + (1 - θ) • g w) z (i, j)
      simp only [jetCoeff, dif_pos hle, K, J, jetAt_add_jetPolynomial (hus s), m,
        JetIndex.exponents_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      have := hθ.1.ne'
      field_simp
      ring
  have h0 : ∀ s : stdSimplex ℝ (Fin (l + 1)), (∃ j, s j = 0) → (s, (0 : JetSpace r)) ∈ G :=
    fun s hs => ⟨by simpa using hε, .inl (hbd s hs)⟩
  obtain ⟨c, hc0, hc⟩ := exists_extension_stdSimplex hG hconst h0
  exact ⟨c, hc0, fun s => (hc s).1, fun s hs => (hc s).2.resolve_left hs⟩

/-- A function without flat jets in a compact window has finitely many critical points there. -/
theorem finite_setOf_fderiv_eq_zero_of_not_isFlatJet {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {r : ℕ} {W : Set (ℝ × ℝ)} (hW : IsCompact W) (h : ∀ z ∈ W, ¬ IsFlatJet r (jetAt f z)) :
    {z | z ∈ W ∧ fderiv ℝ f z = 0}.Finite := by
  refine (hW.inter_right (isClosed_eq (hf.continuous_fderiv (by simp))
    continuous_const)).finite (isDiscrete_iff_nhdsNE.2 fun z hz => ?_)
  rw [inf_principal_eq_bot]
  obtain ⟨s, hs⟩ := not_forall.1 (h z hz.1)
  rw [Classical.not_imp, not_not] at hs
  filter_upwards [hs.2.eventually_fderiv_ne_zero hf] with y hy hy'
  exact hy hy'.2

end CobordismLow.DimensionTwo
