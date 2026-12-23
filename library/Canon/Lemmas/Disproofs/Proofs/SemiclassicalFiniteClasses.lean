/-
A manifold with finitely many flat `SU(2)`-connections on which the semiclassical
approximation, as we formalise it, fails in Lean.
-/
import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.Representative
import Canon.Bridge.Proofs.Gauge.SeifertLeadingTerm.WittenAsymptotic
import Canon.Bridge.Proofs.Manifold3.SeifertBlocksGroup
import Canon.Lemmas.Gauge.SeifertLeadingTerm.NonDegenerate
import Canon.Lemmas.Manifold3.SeifertBlocks.KeyChain

/-!
# The semiclassical approximation for finitely many flat connections

Freed prints the approximation of the quantum `SU(2)` invariant by the irreducible flat connections
for every closed oriented 3-manifold on which the flat connections form a finite set of classes, one
of them irreducible.  Our reading of this statement, with finiteness alone, fails in Lean.  The Seifert fibred manifold with three exceptional
fibres of multiplicity three and Euler number `±1` has finitely many classes and exactly one
irreducible one, of Chern-Simons value `-1/4`, so that the printed sum is a multiple of
`(-i) ^ (k + 2)`.  The invariant has a second term of the same order, the constant
`-exp (π i / 4) / 4`: it comes from an isolated reducible connection `A` with `H¹(M, d_A) ≠ 0`.

## Main results

* `Disproofs.tendsto_wittenValue_three`: the asymptotics of the invariant of this manifold.
* `Disproofs.exists_finset_gaugeEquivalent_three`: it has finitely many classes of flat
  connections.
* `Disproofs.exists_finite_classes_not_tendsto_semiclassical`: the approximation, as we formalise it, fails in Lean
  for it, whatever the spectral flows and torsions are.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator Real FourierTransform Quaternion
open Filter Topology Finset Gauge Gauge.SeifertLeadingTerm Manifold3
open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Disproofs

/-! ### Commuting pairs in `SU(2)` -/

/-- Two commuting unit quaternions, the first of them not real, are conjugate to complex numbers by
one unit quaternion. -/
theorem exists_conj_ofComplex {X Y : ℍ[ℝ]} (hX : Quaternion.normSq X = 1)
    (hXY : Commute X Y) (hXr : X.im ≠ 0) :
    ∃ g : ℍ[ℝ], Quaternion.normSq g = 1 ∧ (∃ z : ℂ, g * X * star g = Quaternion.ofComplex z) ∧
      ∃ z : ℂ, g * Y * star g = Quaternion.ofComplex z := by
  have hcoe : ∀ Z : ℍ[ℝ], Z.imJ = 0 → Z.imK = 0 → ∃ z : ℂ, Z = Quaternion.ofComplex z :=
    fun Z hj hk => ⟨⟨Z.re, Z.imI⟩, by apply Quaternion.ext <;> simp [hj, hk]⟩
  obtain ⟨u, v, w, hu, hperp⟩ := Quaternion.exists_unit_orthogonal X.imI X.imJ X.imK
  have hn := hX
  rw [Quaternion.normSq_def'] at hn
  have him : 0 < X.imI ^ 2 + X.imJ ^ 2 + X.imK ^ 2 := by
    rcases (by positivity : 0 ≤ X.imI ^ 2 + X.imJ ^ 2 + X.imK ^ 2).eq_or_lt with h | h
    · refine absurd ?_ hXr
      apply Quaternion.ext <;> simp <;>
        nlinarith [sq_nonneg X.imI, sq_nonneg X.imJ, sq_nonneg X.imK]
    · exact h
  obtain ⟨s, hs0, hs2⟩ : ∃ s : ℝ, s ≠ 0 ∧ s ^ 2 = X.imI ^ 2 + X.imJ ^ 2 + X.imK ^ 2 :=
    ⟨_, (Real.sqrt_pos.2 him).ne', Real.sq_sqrt him.le⟩
  obtain ⟨W, w0, w1, w2, w3⟩ : ∃ W : ℍ[ℝ], W.re = 0 ∧ W.imI = u ∧ W.imJ = v ∧ W.imK = w :=
    ⟨⟨0, u, v, w⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨X', x0, x1, x2, x3⟩ :
      ∃ X' : ℍ[ℝ], X'.re = X.re ∧ X'.imI = s ∧ X'.imJ = 0 ∧ X'.imK = 0 :=
    ⟨⟨X.re, s, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨W', y0, y1, y2, y3⟩ :
      ∃ W' : ℍ[ℝ], W'.re = 0 ∧ W'.imI = 0 ∧ W'.imJ = 1 ∧ W'.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  have hW : Quaternion.normSq W = 1 := by
    rw [Quaternion.normSq_def', w0, w1, w2, w3]
    linarith
  have hXW : (X * W).re = 0 := by
    rw [Quaternion.re_mul, w0, w1, w2, w3]
    linarith
  obtain ⟨g, hg, h1, -⟩ := Quaternion.exists_conj_pair hX hW (X' := X') (Y' := W')
    (by rw [Quaternion.normSq_def', x0, x1, x2, x3]; linarith)
    (by rw [Quaternion.normSq_def', y0, y1, y2, y3]; norm_num)
    (fun hc => by
      have := (Quaternion.commute_iff_triangle_eq hX hW).1 hc
      rw [hXW, w0] at this
      nlinarith) x0 (y0.trans w0.symm)
    (by rw [hXW, Quaternion.re_mul, x0, x1, x2, x3, y0, y1, y2, y3]; ring)
  have hgg : star g * g = 1 := by rw [Quaternion.star_mul_self, hg, Quaternion.coe_one]
  have hc : Commute (g * X * star g) (g * Y * star g) := by
    have e : ∀ A B : ℍ[ℝ], g * A * star g * (g * B * star g) = g * (A * B) * star g :=
      fun A B => by
        calc _ = g * A * (star g * g) * B * star g := by simp only [mul_assoc]
          _ = _ := by rw [hgg]; simp only [mul_assoc, mul_one]
    rw [Commute, SemiconjBy, e, e, hXY.eq]
  rw [h1] at hc
  refine ⟨g, hg, hcoe _ (by rw [h1, x2]) (by rw [h1, x3]), ?_⟩
  generalize g * Y * star g = Y₁ at hc ⊢
  have h2 := congrArg (·.imJ) hc.eq
  have h3 := congrArg (·.imK) hc.eq
  simp only [Quaternion.imJ_mul, Quaternion.imK_mul, x0, x1, x2, x3] at h2 h3
  exact hcoe _ ((mul_eq_zero.1 (show s * Y₁.imJ = 0 by linarith)).resolve_left hs0)
    ((mul_eq_zero.1 (show s * Y₁.imK = 0 by linarith)).resolve_left hs0)

/-- The elements `a` of `SU(2)` with `a ^ n = 1` whose quaternions are complex numbers. -/
def torsionCircle (n : ℕ) : Set (specialUnitaryGroup (Fin 2) ℂ) :=
  {a | a ^ n = 1 ∧ ∃ z : ℂ, specialUnitaryToQuaternion a = Quaternion.ofComplex z}

/-- There are finitely many complex numbers of a given order in `SU(2)`. -/
theorem finite_torsionCircle {n : ℕ} (hn : 0 < n) : (torsionCircle n).Finite := by
  have hroots : {z : ℂ | z ^ n = 1}.Finite :=
    (Polynomial.nthRootsFinset n (1 : ℂ)).finite_toSet.subset fun z hz =>
      (Polynomial.mem_nthRootsFinset hn _).2 hz
  refine ((hroots.image Quaternion.ofComplex).preimage
    injective_specialUnitaryToQuaternion.injOn).subset ?_
  rintro a ⟨ha, z, hz⟩
  refine ⟨z, ?_, hz.symm⟩
  have h := congrArg specialUnitaryToQuaternion ha
  rw [map_pow, hz, ← map_pow, map_one, ← map_one Quaternion.ofComplex] at h
  exact Quaternion.ofComplex.toRingHom.injective h

/-- Two commuting elements of finite order of `SU(2)` are conjugate, by one element, to complex
numbers. -/
theorem exists_conj_mem_torsionCircle {n : ℕ} {a b : specialUnitaryGroup (Fin 2) ℂ}
    (hab : Commute a b) (ha : a ^ n = 1) (hb : b ^ n = 1) :
    ∃ c, c * a * c⁻¹ ∈ torsionCircle n ∧ c * b * c⁻¹ ∈ torsionCircle n := by
  set f := specialUnitaryToQuaternion with hf
  have key : ∀ a b : specialUnitaryGroup (Fin 2) ℂ, Commute a b → (f a).im ≠ 0 →
      ∃ c, (∃ z : ℂ, f (c * a * c⁻¹) = Quaternion.ofComplex z) ∧
        ∃ z : ℂ, f (c * b * c⁻¹) = Quaternion.ofComplex z := by
    intro a b hab h0
    obtain ⟨g, hg, h1, h2⟩ := exists_conj_ofComplex (normSq_specialUnitaryToQuaternion a)
      (hab.map f) h0
    have hgn : ‖g‖ = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self] at hg
      nlinarith [norm_nonneg g]
    obtain ⟨G, hG⟩ : ∃ G, f G = g :=
      ⟨sphereMulEquivSpecialUnitaryGroup ⟨g, by simp [hgn]⟩,
        by simp [f, specialUnitaryToQuaternion_apply]⟩
    have hinv : f G⁻¹ = star g := by
      refine left_inv_eq_right_inv (a := g) ?_ ?_
      · rw [← hG, ← map_mul, inv_mul_cancel, map_one]
      · rw [Quaternion.self_mul_star, hg, Quaternion.coe_one]
    exact ⟨G, by simpa only [map_mul, hG, hinv] using h1,
      by simpa only [map_mul, hG, hinv] using h2⟩
  have hreal : ∀ X : ℍ[ℝ], X.im = 0 → ∃ z : ℂ, X = Quaternion.ofComplex z := fun X hX =>
    ⟨X.re, by rw [← Quaternion.re_add_im X, hX]; simp⟩
  obtain ⟨c, h1, h2⟩ : ∃ c, (∃ z : ℂ, f (c * a * c⁻¹) = Quaternion.ofComplex z) ∧
        ∃ z : ℂ, f (c * b * c⁻¹) = Quaternion.ofComplex z := by
    by_cases h0 : (f a).im = 0
    · by_cases h1 : (f b).im = 0
      · exact ⟨1, by simpa using hreal _ h0, by simpa using hreal _ h1⟩
      · obtain ⟨c, h2, h3⟩ := key b a hab.symm h1
        exact ⟨c, h3, h2⟩
    · exact key a b hab h0
  exact ⟨c, ⟨by rw [conj_pow, ha, mul_one, mul_inv_cancel], h1⟩,
    ⟨by rw [conj_pow, hb, mul_one, mul_inv_cancel], h2⟩⟩

/-! ### The leading term for the multiplicities three -/

/-- The sawtooth inside the unit interval. -/
theorem sawtooth_eq_of_mem {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : Int.sawtooth x = x - 1 / 2 := by
  have : Int.fract x = x := Int.fract_eq_self.2 ⟨h0.le, h1⟩
  rw [Int.sawtooth, this, if_neg h0.ne']

/-- The alternating sum at the degenerate triple has half the value of an irreducible triple. -/
theorem alternatingSawtooth_third : alternatingSawtooth (1 / 3) (1 / 3) (1 / 3) = 2 := by
  have h1 : Int.sawtooth (1 : ℝ) = 0 := by simp [Int.sawtooth]
  rw [alternatingSawtooth, show (1 / 3 + 1 / 3 + 1 / 3 : ℝ) = 1 by norm_num,
    show (1 / 3 + 1 / 3 - 1 / 3 : ℝ) = 1 / 3 by norm_num,
    show (1 / 3 - 1 / 3 + 1 / 3 : ℝ) = 1 / 3 by norm_num,
    show (1 / 3 - 1 / 3 - 1 / 3 : ℝ) = -(1 / 3) by norm_num,
    show (-(1 / 3) + 1 / 3 + 1 / 3 : ℝ) = 1 / 3 by norm_num,
    show (-(1 / 3) + 1 / 3 - 1 / 3 : ℝ) = -(1 / 3) by norm_num,
    show (-(1 / 3) - 1 / 3 + 1 / 3 : ℝ) = -(1 / 3) by norm_num,
    show (-(1 / 3) - 1 / 3 - 1 / 3 : ℝ) = -1 by norm_num]
  simp only [Int.sawtooth_neg, h1, sawtooth_eq_of_mem (x := 1 / 3) (by norm_num) (by norm_num)]
  norm_num

/-- The alternating sum at the irreducible triple. -/
theorem alternatingSawtooth_sixth : alternatingSawtooth (1 / 6) (1 / 6) (1 / 6) = 4 := by
  rw [alternatingSawtooth, show (1 / 6 + 1 / 6 + 1 / 6 : ℝ) = 1 / 2 by norm_num,
    show (1 / 6 + 1 / 6 - 1 / 6 : ℝ) = 1 / 6 by norm_num,
    show (1 / 6 - 1 / 6 + 1 / 6 : ℝ) = 1 / 6 by norm_num,
    show (1 / 6 - 1 / 6 - 1 / 6 : ℝ) = -(1 / 6) by norm_num,
    show (-(1 / 6) + 1 / 6 + 1 / 6 : ℝ) = 1 / 6 by norm_num,
    show (-(1 / 6) + 1 / 6 - 1 / 6 : ℝ) = -(1 / 6) by norm_num,
    show (-(1 / 6) - 1 / 6 + 1 / 6 : ℝ) = -(1 / 6) by norm_num,
    show (-(1 / 6) - 1 / 6 - 1 / 6 : ℝ) = -(1 / 2) by norm_num]
  simp only [Int.sawtooth_neg, sawtooth_eq_of_mem (x := 1 / 6) (by norm_num) (by norm_num),
    sawtooth_eq_of_mem (x := 1 / 2) (by norm_num) (by norm_num)]
  norm_num

/-- The triples of one parity below three are constant. -/
theorem piFinset_eq_singleton (m v : ℕ)
    (h : (range 3).filter (fun v => 0 < v ∧ v % 2 = m) = {v}) :
    Fintype.piFinset (fun _ : Fin 3 => (range 3).filter fun v => 0 < v ∧ v % 2 = m) =
      {fun _ => v} := by
  rw [h]
  exact Fintype.piFinset_singleton _

/-- The leading sum for three fibres of multiplicity three: a constant and a multiple of
`(-i) ^ r`. -/
theorem sum_boxTerm_three (r : ℕ) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin 3 => range 3), ∑ m ∈ range (2 * ∏ _i : Fin 3, 3),
      (-1) ^ m * boxTerm (fun _ => 3) (fun _ => 1) r (fun i => m + 2 * x i) =
    27 * (3 * √3 / 8 : ℝ) * (2 - 4 * (-Complex.I) ^ r) := by
  rw [sum_comm]
  have hp : ∀ i : Fin 3, 0 < (fun _ : Fin 3 => 3) i := fun _ => by norm_num
  simp only [← mul_sum]
  simp only [sum_box_eq (p := fun _ => 3) (q := fun _ => 1) hp]
  rw [sum_range_two_mul (fun n => ∑ l ∈ Fintype.piFinset
    (fun i : Fin 3 => (range (2 * 3)).filter fun l => l % 2 = n),
      boxTerm (fun _ => 3) (fun _ => 1) r l)]
  simp only [sum_residues_eq (p := fun _ => 3) (q := fun _ => 1) hp]
  rw [sum_range_succ, sum_range_one, piFinset_eq_singleton 0 2 (by decide),
    piFinset_eq_singleton 1 1 (by decide), sum_singleton, sum_singleton]
  have h1 := eight_terms (p := fun _ => 3) (q := fun _ => 1) hp r (fun _ => 2)
    (fun _ => by norm_num)
  have h2 := eight_terms (p := fun _ => 3) (q := fun _ => 1) hp r (fun _ => 1)
    (fun _ => by norm_num)
  rw [h1, h2]
  have e1 : ((1 : ℤ) : ℝ) * (2 : ℕ) / (2 * (3 : ℕ)) = 1 / 3 := by norm_num
  have e2 : ((1 : ℤ) : ℝ) * (1 : ℕ) / (2 * (3 : ℕ)) = 1 / 6 := by norm_num
  rw [e1, e2, alternatingSawtooth_third, alternatingSawtooth_sixth]
  have s1 : Real.sin (π * (1 : ℕ) / (3 : ℕ)) = √3 / 2 := by
    rw [← Real.sin_pi_div_three]; congr 1; push_cast; ring
  have s2 : Real.sin (π * (2 : ℕ) / (3 : ℕ)) = √3 / 2 := by
    rw [← Real.sin_pi_div_three, ← Real.sin_pi_sub]; congr 1; push_cast; ring
  have s3 : (√3 / 2) ^ 3 = 3 * √3 / 8 := by
    rw [div_pow, pow_succ, Real.sq_sqrt (by norm_num)]; norm_num
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, s1, s2]
  have f1 : (𝐞 (-(((1 : ℤ) : ℝ) * ((2 : ℕ) : ℝ) ^ 2 / (4 * ((3 : ℕ) : ℝ)) +
      ((1 : ℤ) : ℝ) * ((2 : ℕ) : ℝ) ^ 2 / (4 * ((3 : ℕ) : ℝ)) +
      ((1 : ℤ) : ℝ) * ((2 : ℕ) : ℝ) ^ 2 / (4 * ((3 : ℕ) : ℝ))) * r) : ℂ) = 1 := by
    rw [Real.fourierChar_apply, Complex.exp_eq_one_iff]
    exact ⟨-r, by push_cast; ring⟩
  have f2 : (𝐞 (-(((1 : ℤ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 / (4 * ((3 : ℕ) : ℝ)) +
      ((1 : ℤ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 / (4 * ((3 : ℕ) : ℝ)) +
      ((1 : ℤ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 / (4 * ((3 : ℕ) : ℝ))) * r) : ℂ) =
      (-Complex.I) ^ r := by
    rw [Real.fourierChar_apply, ← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [f1, f2]
  rw [show √3 / 2 * (√3 / 2) * (√3 / 2) = (√3 / 2) ^ 3 by ring, s3]
  push_cast
  ring

section Blocks

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {a b : Fin 3 → ℤ}

/-- **The invariant of the manifold with three fibres of multiplicity three.**  Up to terms that
tend to zero it is the sum of a term of phase `(-i) ^ (k + 2)` and a constant. -/
theorem tendsto_wittenValue_three (B : SeifertBlocks o (fun _ => -1) (fun _ => 3) a b) {Z : ℕ → ℂ}
    (hZ : ∀ k, 1 ≤ k → WRT.IsWittenValue (k + 2) M o (Z k)) :
    Tendsto (fun k : ℕ => Z k - Complex.exp (π * Complex.I / 4) *
      (1 / 2 * (-Complex.I) ^ (k + 2) - 1 / 4)) atTop (𝓝 0) := by
  have h := WRT.IsWittenValue.tendsto_sub_starLeadingTerm_of_seifertBlocks B (fun _ => by norm_num)
    (by norm_num) (Z := fun r => Z (r - 2)) (by
      filter_upwards [eventually_ge_atTop 3] with r hr
      simpa [show r - 2 + 2 = r by omega] using hZ (r - 2) (by omega))
  have hs : -∑ i : Fin 3, (((-1 : ℤ) : ℚ)) / ((3 : ℤ) : ℚ) = 1 := by
    simp
    norm_num
  have h3 : ∀ r, WRT.starLeadingSum (fun _ : Fin 3 => (3 : ℤ).natAbs) (fun _ => - -1) r =
      Complex.I * (27 * (3 * √3 / 8 : ℝ) * (2 - 4 * (-Complex.I) ^ r)) := fun r => by
    have := WRT.starLeadingSum_eq_sum_boxTerm (fun _ : Fin 3 => 3) (fun _ => by norm_num)
      (fun _ => 1) r
    rw [sum_boxTerm_three] at this
    simpa using this
  simp only [hs, h3] at h
  refine (h.comp (tendsto_add_atTop_nat 2)).congr fun k => ?_
  have h27 : √(27 : ℝ) = 3 * √3 := by
    rw [show (27 : ℝ) = 3 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq
      (by norm_num)]
  have h0 : (√3 : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    positivity
  simp only [Function.comp_apply, Nat.add_sub_cancel, sign_one, SignType.coe_one, Int.cast_one,
    mul_one, prod_const, card_univ, Fintype.card_fin]
  norm_num [h27]
  field_simp
  rw [Complex.I_sq]
  ring

variable [ConnectedSpace M]

/-- **Finitely many classes.**  The manifold with three fibres of multiplicity three has finitely
many gauge classes of flat `SU(2)`-connections. -/
theorem exists_finset_gaugeEquivalent_three
    (B : SeifertBlocks o (fun _ => -1) (fun _ => 3) a b) :
    ∃ T : Finset (Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)),
      ∀ A : Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ), A.IsFlat →
        ∃ B ∈ T, GaugeEquivalent A B := by
  classical
  have : PathConnectedSpace M := pathConnectedSpace_of_boundaryless (I := 𝓡 3)
  obtain ⟨-, x₀, h, x, P⟩ := B.exists_isPresentation fun _ => by norm_num
  have hh : ∀ i, h = x i ^ 3 := fun i => by
    have := (P.relation i).2
    rw [zpow_neg_one] at this
    exact_mod_cast (mul_inv_eq_one.1 this).symm
  have h2 : x 2 = (x 0 * x 1)⁻¹ := eq_inv_of_mul_eq_one_right P.prod_eq_one
  -- the homomorphisms to complex numbers of order nine
  have hfin : {φ : FundamentalGroup M x₀ →* specialUnitaryGroup (Fin 2) ℂ |
      φ (x 0) ∈ torsionCircle 9 ∧ φ (x 1) ∈ torsionCircle 9}.Finite := by
    refine Set.Finite.of_finite_image (f := fun φ => (φ (x 0), φ (x 1)))
      (((finite_torsionCircle (n := 9) (by norm_num)).prod
        (finite_torsionCircle (n := 9) (by norm_num))).subset ?_) ?_
    · rintro _ ⟨φ, hφ, rfl⟩
      exact hφ
    · intro φ _ ψ _ he
      obtain ⟨e0, e1⟩ := Prod.ext_iff.1 he
      simp only at e0 e1
      refine MonoidHom.eq_of_eqOn_dense P.closure_eq_top ?_
      rintro u (rfl | ⟨i, rfl⟩)
      · rw [hh 0, map_pow, map_pow, e0]
      · fin_cases i
        · exact e0
        · exact e1
        · simp only [Fin.reduceFinMk, h2, map_inv, map_mul, e0, e1]
  choose C σ hC hσ hhol using exists_isFlat_holonomyHom_eq (I := 𝓡 3) (M := M)
    (by rw [finrank_euclideanSpace_fin]; norm_num) x₀
  have hcl : ∀ d ∈ classes (fun _ => (3 : ℤ).toNat) (fun _ => - -1),
      ∃ A : Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ),
        A.IsFlat ∧ A.IsIrreducible ∧ B.HasFibreData A d := fun d hd =>
    P.exists_connection (fun _ => by norm_num) hd
  have : Nonempty (Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)) := ⟨C 1⟩
  choose! D hD hDi hDd using hcl
  refine ⟨hfin.toFinset.image C ∪ (classes (fun _ => (3 : ℤ).toNat) (fun _ => - -1)).image D,
    fun A hA => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_isTransport A hA
  by_cases hi : A.IsIrreducible
  · obtain ⟨d, hd, hAd⟩ := P.exists_mem_classes (fun _ => by norm_num) A hA hi
    exact ⟨D d, mem_union_right _ (mem_image_of_mem D hd),
      P.gaugeEquivalent (fun _ => by norm_num) hA hi (hD d hd) hAd (hDd d hd)⟩
  · have hcomm : ∀ γ δ, Commute (τ.holonomyHom x₀ γ) (τ.holonomyHom x₀ δ) := by
      rw [hτ.isIrreducible_iff hA x₀] at hi
      push Not at hi
      exact hi
    have hpow : ∀ i, τ.holonomyHom x₀ (x i) ^ 9 = 1 := by
      have h3 : τ.holonomyHom x₀ h ^ 3 = 1 := by
        have e2 : τ.holonomyHom x₀ h = (τ.holonomyHom x₀ h * τ.holonomyHom x₀ h)⁻¹ := by
          conv_lhs => rw [hh 2, h2, map_pow, map_inv, map_mul, inv_pow,
            (hcomm (x 0) (x 1)).mul_pow, ← map_pow, ← map_pow, ← hh 0, ← hh 1]
        rw [pow_succ, pow_two]
        nth_rewrite 3 [e2]
        exact mul_inv_cancel _
      intro i
      rw [show 9 = 3 * 3 by norm_num, pow_mul, ← map_pow, ← hh i, h3]
    obtain ⟨c, hc0, hc1⟩ := exists_conj_mem_torsionCircle (hcomm (x 0) (x 1)) (hpow 0) (hpow 1)
    let ψ := (MulAut.conj c).toMonoidHom.comp (τ.holonomyHom x₀)
    refine ⟨C ψ, mem_union_left _ (mem_image_of_mem C (hfin.mem_toFinset.2 ⟨hc0, hc1⟩)),
      (hτ.gaugeEquivalent_iff hA (hC ψ) (hσ ψ) x₀).2 ⟨c⁻¹, fun γ => ?_⟩⟩
    rw [hhol ψ, inv_inv]
    rfl

/-- The irreducible flat connections of the manifold with three fibres of multiplicity three have
the Chern-Simons value `-1/4` modulo the integers. -/
theorem exp_chernSimons_three (B : SeifertBlocks o (fun _ => -1) (fun _ => 3) a b)
    {A : Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)} (hA : A.IsFlat)
    (hi : A.IsIrreducible) (r : ℕ) :
    Complex.exp (2 * π * Complex.I * chernSimons o A * r) = (-Complex.I) ^ r := by
  obtain ⟨-, x₀, h, x, P⟩ := B.exists_isPresentation fun _ => by norm_num
  obtain ⟨d, hd, hAd⟩ := P.exists_mem_classes (fun _ => by norm_num) A hA hi
  obtain ⟨n, hn⟩ := exists_int_chernSimons_eq_csValue P (fun _ => by norm_num) A hA hi d hd hAd
  obtain ⟨h1, hv, ht⟩ := mem_classes.1 hd
  have h3 : (3 : ℤ).toNat = 3 := rfl
  have hv1 : ∀ i, d.2 i = 1 := by
    by_contra! hne
    obtain ⟨i, hi⟩ := hne
    have h0 : d.1 = 0 := by have := hv i; omega
    have h2 : ∀ j, d.2 j = 2 := fun j => by have := hv j; omega
    have hc : Real.cos (π * 2 / 3) = -(1 / 2) := by
      rw [← Real.cos_pi_div_three, ← Real.cos_pi_sub]
      congr 1
      ring
    simp only [halfTrace, h2, h3, Fin.sum_univ_three, Fin.prod_univ_three] at ht
    norm_num [hc] at ht
  have hcs : csValue (fun _ => (3 : ℤ).toNat) (fun _ => - -1) d = -(1 / 4) := by
    simp only [csValue, hv1, h3, Fin.sum_univ_three]
    norm_num
  rw [hn, hcs, mul_comm, Complex.exp_nat_mul]
  congr 1
  rw [← Complex.exp_neg_pi_div_two_mul_I, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

/-- Some flat connection on the manifold with three fibres of multiplicity three has first
cohomology different from zero. -/
theorem exists_not_subsingleton_twistedCohomology_three
    (B : SeifertBlocks o (fun _ => -1) (fun _ => 3) a b) :
    ∃ A : Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ), A.IsFlat ∧
      ¬ Subsingleton (A.twistedCohomology 1) := by
  by_contra! hH
  obtain ⟨-, x₀, h, x, P⟩ := B.exists_isPresentation fun _ => by norm_num
  have h3 : (3 : ℤ).toNat = 3 := rfl
  refine P.sum_halfTrace_sq_ne (fun _ => by norm_num) hH 0 (fun _ => 2)
    (fun _ => ⟨two_pos, show 2 < 3 by norm_num, rfl⟩) ?_
  have hc : Real.cos (π * 2 / 3) = -(1 / 2) := by
    rw [← Real.cos_pi_div_three, ← Real.cos_pi_sub]
    congr 1
    ring
  simp only [halfTrace, h3, Fin.sum_univ_three, Fin.prod_univ_three]
  norm_num [hc]

/-- No sum over irreducible flat connections, with any coefficients, approximates the invariant of
the manifold with three fibres of multiplicity three. -/
theorem not_tendsto_three (B : SeifertBlocks o (fun _ => -1) (fun _ => 3) a b) {F : ℕ → ℂ}
    (hF : ∀ k, 1 ≤ k → WRT.IsWittenValue (k + 2) M o (F k))
    {S : Set (Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ))}
    (hS : ∀ A ∈ S, A.IsFlat ∧ A.IsIrreducible)
    (c : Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ) → ℂ) :
    ¬ Tendsto (fun k : ℕ => F k - ∑ᶠ A ∈ S,
      Complex.exp (2 * π * Complex.I * chernSimons o A * (k + 2)) * c A) atTop (𝓝 0) := by
  intro h
  have hsum : ∀ k : ℕ, ∑ᶠ A ∈ S,
      Complex.exp (2 * π * Complex.I * chernSimons o A * (k + 2)) * c A =
        (-Complex.I) ^ (k + 2) * ∑ᶠ A ∈ S, c A := fun k => by
    have h1 : ∑ᶠ A ∈ S, Complex.exp (2 * π * Complex.I * chernSimons o A * (k + 2)) * c A =
        ∑ᶠ A ∈ S, (-Complex.I) ^ (k + 2) * c A := finsum_mem_congr rfl fun A hA => by
      rw [← exp_chernSimons_three B (hS A hA).1 (hS A hA).2 (k + 2)]
      push_cast
      rfl
    rw [h1]
    simp only [← smul_eq_mul, smul_finsum]
  have h1 := h.sub (tendsto_wittenValue_three B hF)
  simp only [hsum, sub_zero] at h1
  have h2 := h1.add (h1.comp (tendsto_add_atTop_nat 2))
  rw [add_zero] at h2
  have h3 : Tendsto (fun _ : ℕ => -(Complex.exp (π * Complex.I / 4) / 2)) atTop (𝓝 0) :=
    h2.congr fun k => by
      simp only [Function.comp_apply, pow_add _ (k + 2) 2]
      simp
      ring
  have h4 := tendsto_nhds_unique h3 tendsto_const_nhds
  simp [Complex.exp_ne_zero] at h4

end Blocks

/-- **The semiclassical approximation, as we formalise it, fails in Lean for finitely many flat connections.**  There is
a closed oriented 3-manifold whose flat `SU(2)`-connections fall into finitely many gauge classes,
some of them irreducible, such that for all numbers `I A` and `τ A` the difference of the invariant
`F k` and

`(1/2) exp(-3πi / 4) ∑_{A ∈ S} exp(2πi CS(A) (k + 2)) exp(-2πi I A / 4) √(τ A)`

does not tend to zero, for sets `S` of irreducible flat connections.  Some flat connection `A` on it
has `H¹(M, d_A) ≠ 0`. -/
theorem exists_finite_classes_not_tendsto_semiclassical :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M),
      (∃ T : Finset (Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)),
        ∀ A : Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ), A.IsFlat →
          ∃ B ∈ T, GaugeEquivalent A B) ∧
      (∃ A : Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ), A.IsFlat ∧ A.IsIrreducible) ∧
      (∃ A : Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ), A.IsFlat ∧
        ¬ Subsingleton (A.twistedCohomology 1)) ∧
      ∀ F : ℕ → ℂ, (∀ k, 1 ≤ k → WRT.IsWittenValue (k + 2) M o (F k)) →
      ∀ S : Set (Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)),
        (∀ A ∈ S, A.IsFlat ∧ A.IsIrreducible) →
      ∀ (I : Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ) → ℤ)
        (τ : Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ) → ℝ),
        ¬ Tendsto (fun k : ℕ => F k - 1 / 2 * Complex.exp (-3 * π * Complex.I / 4) *
            ∑ᶠ A ∈ S, Complex.exp (2 * π * Complex.I * chernSimons o A * (k + 2)) *
              Complex.exp (-2 * π * Complex.I * I A / 4) * (Real.sqrt (τ A) : ℂ))
          atTop (𝓝 0) := by
  obtain ⟨M, _, _, _, _, _, o, ⟨B⟩⟩ := KeyChain.exists_seifertBlocks (fun _ => -1) (fun _ => 3)
    (fun _ => 0) (fun _ => -1) fun _ => by norm_num
  obtain ⟨hM, x₀, h, x, P⟩ := B.exists_isPresentation fun _ => by norm_num
  have : ConnectedSpace M := inferInstance
  have hd : ((1, fun _ => 1) : ℕ × (Fin 3 → ℕ)) ∈
      classes (fun _ => (3 : ℤ).toNat) (fun _ => - -1) := by
    refine mem_classes.2 ⟨le_rfl, fun _ => ⟨one_pos, show 1 < 3 by norm_num, rfl⟩, ?_⟩
    simp only [halfTrace, show (3 : ℤ).toNat = 3 from rfl, Fin.sum_univ_three, Fin.prod_univ_three]
    norm_num
  obtain ⟨A, hA, hi, -⟩ := P.exists_connection (fun _ => by norm_num) hd
  refine ⟨M, _, ‹_›, ‹_›, this, _, ‹_›, o, exists_finset_gaugeEquivalent_three B, ⟨A, hA, hi⟩,
    exists_not_subsingleton_twistedCohomology_three B,
    fun F hF S hS I τ hlim => not_tendsto_three B hF hS (fun A =>
      1 / 2 * Complex.exp (-3 * π * Complex.I / 4) *
        (Complex.exp (-2 * π * Complex.I * I A / 4) * (Real.sqrt (τ A) : ℂ))) ?_⟩
  refine hlim.congr fun k => ?_
  congr 1
  simp only [← smul_eq_mul, smul_finsum]
  refine finsum_mem_congr rfl fun A _ => ?_
  simp only [smul_eq_mul]
  ring

end Disproofs

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
