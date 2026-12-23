import Canon.Bridge.Proofs.Plumbing.WRTSum
import Canon.GPPV.QFunction
import Canon.GPPV.SurgerySum
import Canon.Lemmas.Plumbing.RadialLimit
import Canon.Lemmas.Plumbing.RadialTerm

/-!
# Radial limits of the series of a plumbing

Murakami's theorem: for a negative definite plumbing tree the weighted sum of the series `Ẑ_b`
has a radial limit at `exp (2πi/k)`, and this limit gives the `SU(2)` invariant.

## Main statements

* `Plumbing.Graph.exists_tendsto_sum_zhatFunction`: the theorem for the surgery formula of the tree.
-/

open Matrix Filter Complex
open scoped Topology

-- the statements reach the topology of `ℂ` through its structure of a normed field
attribute [local instance 2000] NormedField.toNormedCommRing

namespace Plumbing

/-- The phase of a residue colour of weight `w`. -/
noncomputable def squarePhase (k : ℕ) (w : ℤ) (a : ZMod (2 * k)) : ℂ :=
  cexp (2 * Real.pi * I * ((w * (a.val : ℤ) ^ 2 : ℤ) : ℂ) / (4 * k))

/-- The phase of an edge between residue colours. -/
noncomputable def edgePhase (k : ℕ) (a b : ZMod (2 * k)) : ℂ :=
  cexp (2 * Real.pi * I * (((a.val : ℤ) * (b.val : ℤ) : ℤ) : ℂ) / (2 * k))

/-- The phase of an edge is symmetric. -/
theorem edgePhase_comm (k : ℕ) (a b : ZMod (2 * k)) : edgePhase k a b = edgePhase k b a := by
  rw [edgePhase, edgePhase, mul_comm (a.val : ℤ)]

variable {k : ℕ} [NeZero k]

/-- The representative of the negated residue. -/
theorem exists_val_neg (a : ZMod (2 * k)) :
    ∃ j : ℤ, ((-a).val : ℤ) = -(a.val : ℤ) + 2 * k * j := by
  rw [ZMod.neg_val]
  split_ifs with h
  · exact ⟨0, by simp [h]⟩
  · refine ⟨1, ?_⟩
    rw [Nat.cast_sub a.val_lt.le]
    push_cast; ring

/-- The phase of a colour is even. -/
theorem squarePhase_neg (w : ℤ) (a : ZMod (2 * k)) : squarePhase k w (-a) = squarePhase k w a := by
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  obtain ⟨j, hj⟩ := exists_val_neg a
  rw [squarePhase, squarePhase, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨w * (-(a.val : ℤ) * j + k * j ^ 2), by rw [hj]; push_cast; field_simp; ring⟩

/-- The phase of an edge is unchanged when both colours are negated. -/
theorem edgePhase_neg_neg (a b : ZMod (2 * k)) :
    edgePhase k (-a) (-b) = edgePhase k a b := by
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  obtain ⟨i, hi⟩ := exists_val_neg a
  obtain ⟨j, hj⟩ := exists_val_neg b
  rw [edgePhase, edgePhase, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-(a.val : ℤ) * j - i * (b.val : ℤ) + 2 * k * i * j,
    by rw [hi, hj]; push_cast; field_simp; ring⟩

/-- The difference of the characters at a residue and at its negative. -/
theorem stdAddChar_sub_neg (a : ZMod (2 * k)) :
    ZMod.stdAddChar a - ZMod.stdAddChar (-a) = quantumSine k (a.val : ℤ) := by
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  rw [← sinhTwoPi_residueFrac, sinhTwoPi, quantumSine, residueFrac, add_zero]
  rw [show 2 * (Real.pi : ℂ) * I * ((a.val : ℂ) / ((2 * k : ℕ) : ℂ)) =
    Real.pi * I * ((a.val : ℤ) : ℂ) / k by push_cast; field_simp]

/-- The representatives of the residues that negation moves are those not divisible by `k`. -/
theorem neg_ne_self_iff (a : ZMod (2 * k)) : -a ≠ a ↔ ¬(k : ℤ) ∣ (a.val : ℤ) := by
  rw [ne_eq, ← sinhTwoPi_residueFrac_eq_zero, sinhTwoPi_residueFrac, stdAddChar_sub_neg,
    quantumSine_eq_zero_iff (NeZero.ne k)]

/-- A sum over residues as a sum over their representatives. -/
theorem sum_residues_eq_sum_piFinset {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℤ → Prop) [DecidablePred p] (f : (V → ℤ) → ℂ) :
    ∑ μ ∈ Fintype.piFinset fun _ : V =>
        (Finset.univ : Finset (ZMod (2 * k))).filter fun a => p a.val, f (fun v => ((μ v).val : ℤ)) =
      ∑ μ ∈ Fintype.piFinset fun _ : V => (Finset.Ico (0 : ℤ) (2 * k)).filter p, f μ := by
  refine Finset.sum_nbij' (fun μ v => ((μ v).val : ℤ)) (fun μ v => ((μ v : ℤ) : ZMod (2 * k)))
    ?_ ?_ ?_ ?_ ?_
  · intro μ hμ
    refine Fintype.mem_piFinset.2 fun v => ?_
    have h := Fintype.mem_piFinset.1 hμ v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by positivity, ?_⟩, h⟩
    exact_mod_cast (μ v).val_lt
  · intro μ hμ
    refine Fintype.mem_piFinset.2 fun v => ?_
    obtain ⟨h, hp⟩ := Finset.mem_filter.1 (Fintype.mem_piFinset.1 hμ v)
    obtain ⟨h0, h1⟩ := Finset.mem_Ico.1 h
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]
    exact hp
  · intro μ _
    funext v
    simp
  · intro μ hμ
    funext v
    obtain ⟨h, -⟩ := Finset.mem_filter.1 (Fintype.mem_piFinset.1 hμ v)
    obtain ⟨h0, h1⟩ := Finset.mem_Ico.1 h
    simp only []
    rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]
  · intro μ _; rfl

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [NeZero k] in
/-- The phases of the vertices and edges make the exponential of the quadratic form. -/
theorem prod_squarePhase_mul_edgeProd (m : V → ℤ) (μ : V → ZMod (2 * k)) :
    (∏ v, squarePhase k (m v) (μ v)) * edgeProd G (edgePhase k) (edgePhase_comm k) μ =
      cexp (2 * Real.pi * I * ((((fun v => ((μ v).val : ℤ)) ⬝ᵥ
        (diagonal m + G.adjMatrix ℤ) *ᵥ fun v => ((μ v).val : ℤ) : ℤ) : ℂ) / (4 * k))) := by
  rw [dotProduct_plumbingMatrix, Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_sum, edgeProd,
    add_div, mul_add, Complex.exp_add, Finset.sum_div, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_div, Finset.mul_sum, Complex.exp_sum, Complex.exp_sum]
  congr 1
  · exact Finset.prod_congr rfl fun v _ => by rw [squarePhase]; congr 1; ring
  · refine Finset.prod_congr rfl fun e _ => ?_
    induction e using Sym2.inductionOn with
    | hf u w =>
      simp only [Sym2.map_mk, Sym2.lift_mk, edgePhase]
      congr 1; push_cast; ring

namespace Graph

open Classical in
/-- The linking matrix is the weights on the diagonal plus the adjacency matrix. -/
theorem linkingMatrix_eq_diagonal_add {s : ℕ} (Γ : Graph s) :
    Γ.linkingMatrix = diagonal Γ.weight + Γ.graph.adjMatrix ℤ := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [linkingMatrix]
  · simp [linkingMatrix, hij]

open Classical in
/-- The degree is the degree of the underlying graph. -/
theorem degree_eq_graph_degree {s : ℕ} (Γ : Graph s) (v : Fin s) :
    Γ.degree v = Γ.graph.degree v := by
  rw [degree, ← SimpleGraph.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card',
    Set.toFinset_card]

open Classical in
/-- The surgery sum is the coloured sum over the colours `1, …, k - 1`. -/
theorem surgerySum_eq_colourSum {s : ℕ} (Γ : Graph s) (k : ℕ) :
    Γ.surgerySum k = ∑ n ∈ Fintype.piFinset fun _ : Fin s => Finset.Ico (1 : ℤ) k,
        (∏ v, (quantumSine k (n v) / quantumSine k 1) ^ (2 - (Γ.graph.degree v : ℤ)) *
            cexp (2 * Real.pi * I / k * ((Γ.weight v : ℂ) * ((n v : ℂ) ^ 2 - 1) / 4))) *
          ∏ e ∈ Γ.graph.edgeFinset, Sym2.lift
            ⟨fun u w => quantumSine k (n u * n w) / quantumSine k 1,
              fun u w => by simp only [mul_comm (n u)]⟩ e := by
  have hq : ∀ x : ℤ, qNumber k x = quantumSine k x / quantumSine k 1 := fun x => by
    simp [qNumber, quantumSine]
  rw [surgerySum]
  refine Finset.sum_nbij' (fun n v => (n v : ℤ)) (fun n v => (n v).toNat) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    refine Fintype.mem_piFinset.2 fun v => Finset.mem_Ico.2 ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hn v)
    constructor <;> omega
  · intro n hn
    refine Fintype.mem_piFinset.2 fun v => Finset.mem_Icc.2 ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hn v)
    constructor <;> omega
  · intro n _; funext v; simp
  · intro n hn; funext v
    have := (Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hn v)).1
    simp only []
    omega
  · intro n _
    congr 1
    · refine Finset.prod_congr rfl fun v _ => ?_
      rw [hq, degree_eq_graph_degree]
      congr 2; push_cast; ring
    · have h := Γ.graph.prod_neighborFinset_eq_prod_edgeFinset fun u w =>
        if u < w then qNumber k ((n u : ℤ) * n w) else 1
      refine Eq.trans ?_ (h.trans (Finset.prod_congr rfl fun e he => ?_))
      · refine Finset.prod_congr rfl fun u _ => ?_
        rw [SimpleGraph.neighborFinset_eq_filter, Finset.prod_filter]
        refine Finset.prod_congr rfl fun w _ => ?_
        by_cases hadj : Γ.graph.Adj u w <;> simp [hadj]
      · induction e using Sym2.inductionOn with
        | hf u w =>
          have hne : u ≠ w := (SimpleGraph.mem_edgeFinset.1 he : Γ.graph.Adj u w).ne
          simp only [Sym2.lift_mk]
          rcases lt_or_gt_of_ne hne with h | h
          · rw [if_pos h, if_neg h.not_gt, mul_one, hq]
          · rw [if_neg h.not_gt, if_pos h, one_mul, hq, mul_comm (n w : ℤ)]

open Classical in
/-- The classes modulo the image of an invertible linking matrix, and those of labels modulo twice
that image, have finite sets of representatives. -/
theorem exists_labelRepresentatives {s : ℕ} {Γ : Graph s} (hdet : Γ.linkingMatrix.det ≠ 0) :
    ∃ A B : Finset (Fin s → ℤ),
      (∀ x, ∃! a, a ∈ A ∧ ∃ n, x - a = Γ.linkingMatrix.mulVec n) ∧
      (∀ b ∈ B, Γ.IsSpinCLabel b) ∧
      ∀ x, Γ.IsSpinCLabel x → ∃! b, b ∈ B ∧ Γ.SameSpinCLabel b x := by
  set M := Γ.linkingMatrix
  set H : AddSubgroup (Fin s → ℤ) := (LinearMap.range M.mulVecLin).toAddSubgroup with hH
  have hmem : ∀ z : Fin s → ℤ, z ∈ H ↔ ∃ n, z = M *ᵥ n := fun z => by
    simp [hH, LinearMap.mem_range, eq_comm]
  have hadj : ∀ z : Fin s → ℤ, M.det • z ∈ H := fun z => (hmem _).2 ⟨M.adjugate *ᵥ z, by
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]⟩
  have : Finite ((Fin s → ℤ) ⧸ H) := by
    have hd : 0 < M.det.natAbs := Int.natAbs_pos.2 hdet
    refine Finite.of_surjective (fun r : Fin s → Fin M.det.natAbs =>
      ((fun v => ((r v : ℕ) : ℤ)) : (Fin s → ℤ) ⧸ H)) fun z => ?_
    induction z using QuotientAddGroup.induction_on with
    | H x =>
      refine ⟨fun v => ⟨(x v % M.det).toNat, ?_⟩, (QuotientAddGroup.eq).2 ?_⟩
      · have := Int.emod_lt_abs (x v) hdet
        have := Int.emod_nonneg (x v) hdet
        rw [Int.abs_eq_natAbs] at *
        omega
      · convert hadj fun v => x v / M.det using 1
        funext v
        have := Int.emod_nonneg (x v) hdet
        simp [max_eq_left this]
        linarith [Int.mul_ediv_add_emod (x v) M.det]
  have := Fintype.ofFinite ((Fin s → ℤ) ⧸ H)
  set A : Finset (Fin s → ℤ) := Finset.univ.image (Quotient.out : (Fin s → ℤ) ⧸ H → Fin s → ℤ)
  have hA : ∀ x, ∃! a, a ∈ A ∧ ∃ n, x - a = M.mulVec n := by
    intro x
    refine ⟨(x : (Fin s → ℤ) ⧸ H).out, ⟨Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩,
      (hmem _).1 ?_⟩, ?_⟩
    · rw [← QuotientAddGroup.eq_iff_sub_mem, QuotientAddGroup.out_eq']
    · rintro a ⟨ha, hax⟩
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 ha
      have h := (QuotientAddGroup.eq_iff_sub_mem (N := H)).2 ((hmem _).2 hax)
      rw [h, QuotientAddGroup.out_eq']
  refine ⟨A, A.image fun a => (fun v => (Γ.degree v : ℤ)) + 2 • a, hA, ?_, ?_⟩
  · intro b hb
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hb
    intro v
    rw [Int.modEq_iff_dvd]
    exact ⟨-a v, by simp⟩
  · intro x hx
    choose y hy using fun v => Int.modEq_iff_dvd.1 (hx v)
    obtain ⟨a, ⟨haA, n, hn⟩, huniq⟩ := hA (-y)
    have key : x - ((fun v => (Γ.degree v : ℤ)) + 2 • a) = 2 • (-y - a) := by
      funext v; have := hy v; simp; linarith
    refine ⟨_, ⟨Finset.mem_image_of_mem _ haA, n, by rw [key, hn]⟩, ?_⟩
    rintro b ⟨hb, n', hn'⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hb
    have : a' = a := huniq a' ⟨ha', n', by
      funext v
      have h := congrFun hn' v
      have := hy v
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, nsmul_eq_mul,
        Pi.mul_apply, Nat.cast_ofNat, Pi.ofNat_apply] at h ⊢
      linarith⟩
    rw [this]

open Classical in
/-- **Radial limits of `Ẑ_b` recover the surgery formula** (Murakami).

Murakami's steps, with his tools replaced by shorter ones. His cited representation of
the invariant as a sum over residues (equation A.12 of Gukov, Pei, Putrov and Vafa) is
`Plumbing.colourSum_div_pow_eq`; the reciprocity of Gauss sums of Deloup and Turaev is
`Plumbing.sum_exp_reciprocity`; the closed form of the coefficients after Andersen and Mistegård is
`Plumbing.vertexCoeff_eq_half_expansionCoeff`. Departures: his earlier asymptotic formula by
Euler–Maclaurin summation is replaced by a Gaussian integral over shifted real spaces
(`Plumbing.integral_gauss_mul_exp`), and his induction on pruned trees with rational weights by an
induction on leaves with integral weights (`Plumbing.poleOrderGE_treeSum_sub`); both enter
through `Plumbing.tendsto_gaussianTreeSum`. -/
theorem exists_tendsto_sum_zhatFunction {s : ℕ} (Γ : Graph s)
    (htree : Γ.graph.IsTree) (hneg : Γ.IsNegativeDefinite) :
    (∀ b, Γ.IsSpinCLabel b → ∀ τ : ℂ, 0 < τ.im → Summable fun e : ℚ =>
      (Γ.zhatCoeff (-b) e : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (e : ℂ) * τ)) ∧
    (∃ A B : Finset (Fin s → ℤ),
      (∀ x, ∃! a, a ∈ A ∧ ∃ n, x - a = Γ.linkingMatrix.mulVec n) ∧
      (∀ b ∈ B, Γ.IsSpinCLabel b) ∧
      ∀ x, Γ.IsSpinCLabel x → ∃! b, b ∈ B ∧ Γ.SameSpinCLabel b x) ∧
    ∀ A B : Finset (Fin s → ℤ),
      (∀ x, ∃! a, a ∈ A ∧ ∃ n, x - a = Γ.linkingMatrix.mulVec n) →
      (∀ b ∈ B, Γ.IsSpinCLabel b) →
      (∀ x, Γ.IsSpinCLabel x → ∃! b, b ∈ B ∧ Γ.SameSpinCLabel b x) →
      ∀ k : ℕ, 2 ≤ k → ∃ S : ℂ,
        Tendsto (fun y : ℝ => ∑ a ∈ A, ∑ b ∈ B,
          Complex.exp (-(2 * Real.pi * Complex.I *
              (((k : ℚ) * dotProduct (fun v => (a v : ℚ))
                  ((Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹.mulVec fun v => (a v : ℚ)) +
                dotProduct (fun v => (a v : ℚ))
                  ((Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹.mulVec fun v => (b v : ℚ)) :
                ℚ) : ℂ))) *
            Γ.zhatFunction (-b) (1 / (k : ℂ) + y * Complex.I))
          (𝓝[>] 0) (𝓝 S) ∧
        Γ.wrtValue k = S /
          (2 * (Complex.exp (Real.pi * Complex.I / k) - Complex.exp (-(Real.pi * Complex.I / k))) *
            (√|(Γ.linkingMatrix.det : ℝ)| : ℝ)) := by
  set G := Γ.graph
  set M := Γ.linkingMatrix with hM
  have hMeq : M = diagonal Γ.weight + G.adjMatrix ℤ := linkingMatrix_eq_diagonal_add Γ
  have hsymm : M.IsSymm := linkingMatrix_isSymm Γ
  have hdet : M.det ≠ 0 := by
    intro h0
    have h := hneg.isUnit_det.ne_zero
    rw [show (M.map (Int.cast : ℤ → ℚ)) = (Int.castRingHom ℚ).mapMatrix M from rfl,
      ← RingHom.map_det, h0, map_zero] at h
    exact h rfl
  refine ⟨fun b _ τ hτ => (hasSum_zhatFunction hneg (-b) hτ).2, ?_, ?_⟩
  · exact exists_labelRepresentatives hdet
  intro A B hA hBl hB k hk
  have hk0 : k ≠ 0 := by omega
  have : NeZero k := ⟨hk0⟩
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk0
  set q : Fin s → ZMod (2 * k) → ℂ := fun v a => squarePhase k (Γ.weight v) a with hq
  set W := treeWeight G q (edgePhase k) (edgePhase_comm k) with hW
  set B₀ := treeValue G q (edgePhase k) (edgePhase_comm k) with hB₀
  set Cst : ℂ := cexp (2 * Real.pi * I * ((s : ℂ) / 8)) *
    (Real.sqrt (M.det.natAbs : ℕ) : ℂ) / (Real.sqrt (2 * k) : ℂ) ^ s with hCst
  set E₀ : ℂ := cexp (2 * Real.pi * I * ((-3 * (s : ℂ) - ∑ v, (Γ.weight v : ℂ)) / (4 * k))) with hE₀
  have hvanish : ∀ (τ : ℂ) n, ¬Γ.IsSpinCLabel n → Γ.latticeTerm τ n = 0 := by
    intro τ n hn
    obtain ⟨v, hv⟩ := not_forall.1 hn
    have h2 : ¬(2 : ℤ) ∣ n v - (2 - (Γ.degree v : ℤ)) := fun ⟨c, hc⟩ => hv (by
      rw [Int.modEq_iff_dvd]; exact ⟨(Γ.degree v : ℤ) - 1 - c, by omega⟩)
    rw [latticeTerm, Finset.prod_eq_zero (Finset.mem_univ v), zero_mul]
    rw [vertexCoeff_eq_half_expansionCoeff, expansionCoeff_eq_zero_of_not_dvd _ h2,
      expansionCoeff_eq_zero_of_not_dvd _ h2]
    simp
  -- the weight of a vector
  set φ : (Fin s → ℤ) → ℂ := fun n => ∑ a ∈ A, cexp (2 * Real.pi * I *
    ((-(k : ℚ) * Canon.dualPairing M a a + Canon.dualPairing M a n : ℚ) : ℂ)) with hφdef
  have hφper : ∀ n x, φ (n + 2 • M *ᵥ x) = φ n := by
    intro n x
    refine Finset.sum_congr rfl fun a _ => ?_
    have h : Canon.dualPairing M a (2 • M *ᵥ x) = ((2 * (a ⬝ᵥ x) : ℤ) : ℚ) := by
      rw [Canon.dualPairing]
      have h1 : Canon.ratVec (2 • M *ᵥ x) =
          M.map (Int.cast : ℤ → ℚ) *ᵥ ((2 : ℚ) • Canon.ratVec x) := by
        rw [mulVec_smul, ← Canon.ratVec_mulVec]
        funext i; simp [Canon.ratVec]
      rw [h1, mulVec_mulVec, nonsing_inv_mul _ hneg.isUnit_det, one_mulVec, dotProduct_smul]
      simp [Canon.ratVec, dotProduct]
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨2 * (a ⬝ᵥ x), ?_⟩
    rw [Canon.dualPairing_add_right, h]
    push_cast; ring
  have hφbd : ∀ n, ‖φ n‖ ≤ (A.card : ℝ) := fun n => by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun a _ => by
      rw [← Complex.ofReal_ratCast, show 2 * (Real.pi : ℂ) * I * ((((-(k : ℚ) *
        Canon.dualPairing M a a + Canon.dualPairing M a n : ℚ) : ℝ)) : ℂ) =
          ((2 * Real.pi * ((-(k : ℚ) * Canon.dualPairing M a a +
            Canon.dualPairing M a n : ℚ) : ℝ) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]]
    simp
  have hφval : ∀ b : Fin s → ℤ, φ (-b) = ∑ a ∈ A, cexp (-(2 * Real.pi * I *
      (((k : ℚ) * dotProduct (fun v => (a v : ℚ))
          ((M.map (Int.cast : ℤ → ℚ))⁻¹.mulVec fun v => (a v : ℚ)) +
        dotProduct (fun v => (a v : ℚ))
          ((M.map (Int.cast : ℤ → ℚ))⁻¹.mulVec fun v => (b v : ℚ)) : ℚ) : ℂ))) := by
    intro b
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    have hneg' : Canon.ratVec (-b) = -Canon.ratVec b := by funext i; simp [Canon.ratVec]
    rw [Canon.dualPairing, Canon.dualPairing, hneg', mulVec_neg, dotProduct_neg]
    unfold Canon.ratVec
    push_cast
    ring
  have hR : ∀ x, ∃! a, a ∈ A ∧ x - a ∈ LinearMap.range M.mulVecLin := fun x => by
    simpa [LinearMap.mem_range, eq_comm] using hA x
  have hrec : ∀ n : Fin s → ℤ,
      φ n * cexp (2 * Real.pi * I * ((-(Canon.dualPairing M n n) / (4 * k) : ℚ) : ℂ)) =
        Cst * fourierSum W n := by
    intro n
    have h := sum_exp_reciprocity hsymm
      (by simpa [hM] using hneg.posDef_real) (by omega : 0 < k) n hR
    rw [Fintype.card_fin] at h
    rw [hφdef, Finset.sum_mul, hCst, ← Finset.sum_congr rfl fun a _ => ?_, h, fourierSum]
    swap
    · rw [← Complex.exp_add]; congr 1; push_cast; ring
    congr 1
    have hs := sum_residues_eq_sum_piFinset (k := k) (V := Fin s) (fun _ => True)
      (fun μ => cexp (2 * Real.pi * I *
        (((μ ⬝ᵥ M *ᵥ μ : ℤ) : ℂ) / (4 * k) + ((μ ⬝ᵥ n : ℤ) : ℂ) / (2 * k))))
    simp only [Finset.filter_true, Fintype.piFinset_univ] at hs
    rw [← hs]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hW, treeWeight, hq, prod_squarePhase_mul_edgeProd, ← Complex.exp_add, ← hMeq, mul_add]
    congr 2
    simp only [residueFrac, dotProduct]
    push_cast
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  set Q : (Fin s → ℤ) → ℝ := fun n => (fun v => (n v : ℝ)) ⬝ᵥ
    (-(M.map (Int.cast : ℤ → ℝ)))⁻¹ *ᵥ fun v => (n v : ℝ) with hQ
  set c₀ : ℝ := (-3 * (s : ℝ) - ∑ v, (Γ.weight v : ℝ)) / 4 with hc₀
  have hterm : ∀ (y : ℝ), 0 < y → ∀ n : Fin s → ℤ,
      φ n * Γ.latticeTerm (1 / (k : ℂ) + y * I) n =
        Cst * E₀ * (Real.exp (-(2 * Real.pi * y * c₀)) : ℝ) *
        (fourierSum W n * halfCoeffProd (fun v => 2 - (G.degree v : ℤ)) n *
          cexp (-(((Real.sqrt (y / (2 * Real.pi))) ^ 2 * (Real.pi ^ 2 * Q n) : ℝ) : ℂ))) := by
    intro y hy n
    have hexp : cexp (2 * Real.pi * I * (Γ.zhatExponent n : ℂ) / k) =
        E₀ * cexp (2 * Real.pi * I * ((-(Canon.dualPairing M n n) / (4 * k) : ℚ) : ℂ)) := by
      rw [hE₀, ← Complex.exp_add, zhatExponent_eq hneg, Canon.dualPairing]
      congr 1
      unfold Canon.ratVec
      push_cast
      field_simp
      ring
    simp only [latticeTerm_eq_mul_gaussian hneg k hy, hexp, degree_eq_graph_degree]
    linear_combination (halfCoeffProd (fun v => 2 - (G.degree v : ℤ)) n * E₀ *
      (Real.exp (-(2 * Real.pi * y * c₀)) : ℝ) *
        cexp (-(((Real.sqrt (y / (2 * Real.pi))) ^ 2 * (Real.pi ^ 2 * Q n) : ℝ) : ℂ))) * hrec n
  have hmain := tendsto_gaussianTreeSum (G := G) htree hneg.posDef_real q
    (fun v a => squarePhase_neg _ a) (edgePhase k) (edgePhase_comm k) edgePhase_neg_neg
  refine ⟨Cst * E₀ * B₀, ?_, ?_⟩
  · have hlim1 : Tendsto (fun y : ℝ => Cst * E₀ * (Real.exp (-(2 * Real.pi * y * c₀)) : ℝ))
        (𝓝[>] 0) (𝓝 (Cst * E₀)) :=
      (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    have hsqrt : Tendsto (fun y : ℝ => Real.sqrt (y / (2 * Real.pi))) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        exact Real.sqrt_pos.2 (by positivity)
    refine (hlim1.mul (hmain.comp hsqrt)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have hτ : 0 < (1 / (k : ℂ) + y * I).im := by
      simp [hy]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← hφval]
    rw [sum_labels_mul_zhatFunction hneg hB hτ φ hφper hφbd hBl (hvanish _),
      Function.comp_apply, ← tsum_mul_left]
    exact tsum_congr fun n => (hterm y hy n).symm
  · have hpos : (M.map (Int.cast : ℤ → ℝ)).posInertia = 0 := hneg.posInertia_eq_zero
    have hnegI : (M.map (Int.cast : ℤ → ℝ)).negInertia = s := by
      have h := hneg.signature_eq
      rw [Matrix.signature, hpos, ← hM] at h
      simpa using h
    rw [wrtValue, ← hM, hpos, hnegI, pow_zero, one_mul, surgerySum_eq_colourSum,
      surgerySum_eq_colourSum]
    have h := colourSum_div_pow_eq (G := G) Γ.weight htree hk (hMeq ▸ hdet)
      (singleVertex (-1)).graph (m₀ := (singleVertex (-1)).weight) (fun _ => rfl)
    simp only [Fintype.card_fin] at h
    rw [h, ← hMeq]
    have hdq : (√|(M.det : ℝ)| : ℝ) = Real.sqrt (M.det.natAbs : ℕ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hval : B₀ = ∑ μ ∈ Fintype.piFinset fun _ : Fin s =>
        (Finset.Ico (0 : ℤ) (2 * k)).filter fun j => ¬(k : ℤ) ∣ j,
          cexp (2 * Real.pi * I * (((μ ⬝ᵥ M *ᵥ μ : ℤ) : ℂ) / (4 * k))) *
            ∏ v, quantumSine k (μ v) ^ (2 - (G.degree v : ℤ)) := by
      rw [← sum_residues_eq_sum_piFinset (k := k) (fun j => ¬(k : ℤ) ∣ j), hB₀, treeValue]
      refine Finset.sum_congr ?_ fun μ _ => ?_
      · congr 1; funext v; ext a
        simp [mem_nonFixed, neg_ne_self_iff]
      · simp only [treeWeight, hq, prod_squarePhase_mul_edgeProd, ← hMeq, stdAddChar_sub_neg]
    have hS : quantumSine k 1 =
        cexp (Real.pi * I / k) - cexp (-(Real.pi * I / k)) := by simp [quantumSine]
    rw [hdq, ← hS, hval, hCst, hE₀]
    ring

end Graph

end Plumbing
