/-
The master equation across the seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ClosureDerivation
import Canon.Lemmas.FieldTheory.BVBFV.Glued.SeamDerivative

/-!
# The master equation across the seam

For the glued functional, on entries of either piece, the bracket through the residual fields of
both pieces cancels the derivative along the boundary operators of both pieces: on two entries of
one piece this is the equation of that piece, and on mixed entries the two equations combine,
their terms on seam fields cancelling by Stokes' theorem.

## Main definitions and results

* `BVBFV.BoundaryGluing.seamBracket`: the bracket through both residual spaces.
* `BVBFV.BoundaryGluing.seam_master`: the equation.
-/

open scoped Manifold ContDiff
open Module Finset

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- A sum over a list of finite sums. -/
theorem list_sum_map_finset_sum {ι κ : Type*} [Fintype κ] (l : List ι) (f : ι → κ → ℂ) :
    (l.map fun i => ∑ q, f i q).sum = ∑ q, (l.map fun i => f i q).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

/-- Products of two combinations vanish in sum when those of their terms do. -/
theorem sum_mul_sum_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ] (k : κ → ℂ)
    (A B : ι → κ → ℂ) (h : ∀ q q', ∑ i, A i q * B i q' = 0) :
    ∑ i, (∑ q, k q * A i q) * (∑ q', k q' * B i q') = 0 := by
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun q' _ => ?_
  simp only [mul_mul_mul_comm (k q), ← Finset.mul_sum, h, mul_zero]

/-- An odd derivation of an even functional is symmetric on two entries. -/
theorem derivation_pair_comm {W : GradedSpace} (L : GradedMap W W (-1)) {f : List W.Point → ℂ}
    (hf : IsQuadratic W ℂ f) (x y : W.Point) :
    derivation L f [y, x] = derivation L f [x, y] := by
  refine Eq.trans ((derivation_mem L hf.1).2.2 [] [] y x) ?_
  show koszulSign ℂ (W.degree y.1) (W.degree x.1) * derivation L f [x, y] = _
  by_cases h0 : derivation L f [x, y] = 0
  · rw [h0, mul_zero]
  suffices hs : koszulSign ℂ (W.degree y.1) (W.degree x.1) = 1 by rw [hs, one_mul]
  have heven : ∀ a : ℤ, koszulSign ℂ a (a + -1) = 1 := fun a => koszulSign_of_even_mul (by
    rw [show a * (a + -1) = (a - 1) * (a - 1 + 1) by ring]
    exact Int.even_mul_succ_self _)
  rw [derivation_pair] at h0
  by_cases h1 : ∀ z ∈ L.apply x, f [z, y] = 0
  · by_cases h2 : ∀ z ∈ L.apply y, f [x, z] = 0
    · exact absurd (by
        rw [List.sum_eq_zero (fun r hr => by
            obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
            exact h1 z hz), List.sum_eq_zero (fun r hr => by
            obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
            exact h2 z hz), mul_zero, add_zero]) h0
    · push Not at h2
      obtain ⟨z, hz, hne⟩ := h2
      rw [((eq_zero_or_koszulSign_eq hf.2.1 x z).resolve_left hne) (W.degree y.1),
        L.degree_of_mem_apply hz]
      exact heven _
  · push Not at h1
    obtain ⟨z, hz, hne⟩ := h1
    rw [koszulSign_comm, ← ((eq_zero_or_koszulSign_eq hf.2.1 z y).resolve_left hne) (W.degree x.1),
      L.degree_of_mem_apply hz]
    exact heven _

namespace SeamData

variable {W₁ W₂ : GradedSpace} {D : Type} [Fintype D] (d : SeamData W₁ W₂ D) {s : ℤ}
  (L₁ : GradedMap W₁ W₁ s) (L₂ : GradedMap W₂ W₂ s)

/-- The derivative of the glued functional on two entries of the first space. -/
theorem derivation_glued_left_left (a a' : W₁.Point) :
    derivation (L₁.prodMap L₂) d.glued [leftEntry W₂ a, leftEntry W₂ a'] =
      derivation L₁ d.S₁ [a, a'] := by
  rw [derivation_pair, derivation_pair, GradedMap.prodMap_apply_left,
    GradedMap.prodMap_apply_left, List.map_map, List.map_map]
  rfl

/-- The derivative of the glued functional on two entries of the second space. -/
theorem derivation_glued_right_right (c c' : W₂.Point) :
    derivation (L₁.prodMap L₂) d.glued [rightEntry W₁ c, rightEntry W₁ c'] =
      derivation L₂ d.S₂ [c, c'] := by
  rw [derivation_pair, derivation_pair, GradedMap.prodMap_apply_right,
    GradedMap.prodMap_apply_right, List.map_map, List.map_map]
  rfl

/-- The derivative of the glued functional on mixed entries, by types. -/
theorem derivation_glued_left_right (a : W₁.Point) (c : W₂.Point) :
    derivation (L₁.prodMap L₂) d.glued [leftEntry W₂ a, rightEntry W₁ c] =
      ∑ q, d.crossCoefficient q *
        (((L₁.apply a).map fun w => d.S₂ [d.secondPoint q (d.partner w q), c]).sum +
          koszulSign ℂ s (W₁.degree a.1) *
            ((L₂.apply c).map fun w => d.S₂ [d.secondPoint q (d.partner a q), w]).sum) := by
  rw [derivation_pair, GradedMap.prodMap_apply_left, GradedMap.prodMap_apply_right, List.map_map,
    List.map_map]
  show ((L₁.apply a).map fun w => d.cross w c).sum +
    koszulSign ℂ s (W₁.degree a.1) * ((L₂.apply c).map fun w => d.cross a w).sum = _
  simp only [cross, list_sum_map_finset_sum, List.sum_map_mul_left, mul_add, sum_add_distrib,
    mul_sum]
  exact congrArg _ (sum_congr rfl fun q _ => mul_left_comm _ _ _)

end SeamData

namespace BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂) {ħ : ℝ} (hħ : ħ ≠ 0)
  (b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ)
  (b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ)

/-- The residual vector of the dual of a member of the chosen basis, and the member. -/
def conjugatePair {Q : PolarisedManifold n}
    (b : ∀ g h, ResidualFields Q g →ₗ[ℝ] ResidualFields Q h →ₗ[ℝ] ℝ) (g : ℤ)
    (i : Basis.ofVectorSpaceIndex ℝ (ResidualFields Q g)) :
    (stateFields Q).Point × (stateFields Q).Point :=
  (leftPoint _ (dualVector b g ((Basis.ofVectorSpace ℝ (ResidualFields Q g)).coord i)),
    leftPoint _ (Basis.ofVectorSpace ℝ (ResidualFields Q g) i))

/-- The bracket of the glued functional with itself through the residual fields of both pieces
of degree `g`. -/
def seamBracket (g : ℤ) (z z' : ((stateFields P₁).prod (stateFields P₂)).Point) : ℂ :=
  (∑ᶠ i, ((G.seamData G₁ G₂ ħ hħ).glued [leftEntry _ (conjugatePair b₁ g i).1, z] *
      (G.seamData G₁ G₂ ħ hħ).glued [leftEntry _ (conjugatePair b₁ g i).2, z'] +
    (G.seamData G₁ G₂ ħ hħ).glued [leftEntry _ (conjugatePair b₁ g i).1, z'] *
      (G.seamData G₁ G₂ ħ hħ).glued [leftEntry _ (conjugatePair b₁ g i).2, z])) +
  ∑ᶠ i, ((G.seamData G₁ G₂ ħ hħ).glued [rightEntry _ (conjugatePair b₂ g i).1, z] *
      (G.seamData G₁ G₂ ħ hħ).glued [rightEntry _ (conjugatePair b₂ g i).2, z'] +
    (G.seamData G₁ G₂ ħ hħ).glued [rightEntry _ (conjugatePair b₂ g i).1, z'] *
      (G.seamData G₁ G₂ ħ hħ).glued [rightEntry _ (conjugatePair b₂ g i).2, z])

/-- The bracket is symmetric. -/
theorem seamBracket_comm (g : ℤ) (z z' : ((stateFields P₁).prod (stateFields P₂)).Point) :
    G.seamBracket G₁ G₂ hħ b₁ b₂ g z' z = G.seamBracket G₁ G₂ hħ b₁ b₂ g z z' :=
  congrArg₂ (· + ·) (finsum_congr fun _ => add_comm _ _) (finsum_congr fun _ => add_comm _ _)

variable {b₁ b₂} (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)

/-- A sum over the conjugate pairs of a multiple of the action is the contraction. -/
theorem sum_conjugatePair_mul {Q : PolarisedManifold n} (K : GaugeFixing Q)
    {b : ∀ g h, ResidualFields Q g →ₗ[ℝ] ResidualFields Q h →ₗ[ℝ] ℝ} (hb : IsResidualPairing Q b)
    (k : ℂ) (g : ℤ) [Fintype (Basis.ofVectorSpaceIndex ℝ (ResidualFields Q g))]
    (x y : (stateFields Q).Point) :
    ∑ i, (k • complexAction K) [(conjugatePair b g i).1, x] *
        (k • complexAction K) [(conjugatePair b g i).2, y] =
      k * k * (residualContraction K b g x y : ℂ) := by
  rw [← sum_effectiveAction_mul K (hb.isOddSymplectic Q) (Basis.ofVectorSpace ℝ _) x y,
    Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, complexAction, conjugatePair, Complex.ofReal_mul]
  ring

include hb₁ in
/-- The first residual fields do not join two entries of the second piece. -/
theorem sum_cross_mul_cross (g : ℤ)
    [Fintype (Basis.ofVectorSpaceIndex ℝ (ResidualFields P₁ g))] (u u' : (stateFields P₂).Point) :
    ∑ i, (G.seamData G₁ G₂ ħ hħ).cross (conjugatePair b₁ g i).1 u *
      (G.seamData G₁ G₂ ħ hħ).cross (conjugatePair b₁ g i).2 u' = 0 := by
  set d := G.seamData G₁ G₂ ħ hħ
  refine sum_mul_sum_eq_zero d.crossCoefficient _ _ fun q q' => ?_
  have h0 : ∀ (β : d.A q) (β' : d.A q'), ∑ i, d.S₁ [d.first q' β', (conjugatePair b₁ g i).2] *
      d.S₁ [d.first q β, (conjugatePair b₁ g i).1] = 0 := fun β β' => by
    have e : ∀ (p : Fin (n + 1)) (γ : d.A p) x,
        d.S₁ [d.first p γ, x] = koszulSign ℂ 1 (d.parity p) * d.S₁ [x, d.first p γ] :=
      fun p γ x => by
      rw [d.S₁_swap_first x p γ, ← mul_assoc, koszulSign_mul_self, one_mul]
    have hz : ∑ i, d.S₁ [(conjugatePair b₁ g i).1, d.first q β] *
        d.S₁ [(conjugatePair b₁ g i).2, d.first q' β'] = 0 :=
      (sum_conjugatePair_mul G₁ hb₁ _ g _ _).trans (by
        show _ * (residualContraction G₁ b₁ g (seamFieldB G β) (seamFieldB G β') : ℂ) = 0
        exact mul_eq_zero_of_right _ ((congrArg _
          (residualContraction_inr_inr G₁ hb₁ g _ _)).trans Complex.ofReal_zero))
    rw [← mul_zero (koszulSign ℂ 1 (d.parity q) * koszulSign ℂ 1 (d.parity q')), ← hz, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [e, e]
    ring
  have h1 : ∀ β' : d.A q', ∑ i, d.S₁ [d.first q' β', (conjugatePair b₁ g i).2] *
      (d.lam * d.S₂ [d.secondPoint q (d.partner (conjugatePair b₁ g i).1 q), u]) = 0 :=
    fun β' => (SeamData.transfers_sum univ fun i _ =>
      (d.transfers_partner (q := q) (c := [u]) (conjugatePair b₁ g i).1).const_mul
        (d.S₁ [d.first q' β', (conjugatePair b₁ g i).2])).eq_zero fun β => h0 β β'
  have h2 := (SeamData.transfers_sum univ fun i _ =>
    (d.transfers_partner (q := q') (c := [u']) (conjugatePair b₁ g i).2).const_mul
      (d.lam * d.S₂ [d.secondPoint q (d.partner (conjugatePair b₁ g i).1 q), u])).eq_zero
    fun β' => Eq.trans (sum_congr rfl fun i _ => mul_comm _ _) (h1 β')
  refine (mul_eq_zero.1 (Eq.trans ?_ h2)).resolve_left
    (mul_ne_zero d.lam_ne_zero d.lam_ne_zero)
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

include hb₂ in
/-- On two entries of the first piece the bracket is that of the first piece. -/
theorem seamBracket_left_left (g : ℤ) (a a' : (stateFields P₁).Point) :
    G.seamBracket G₁ G₂ hħ b₁ b₂ g (leftEntry _ a) (leftEntry _ a') =
      pairBracket b₁ (G.seamData G₁ G₂ ħ hħ).S₁ g a a' := by
  have := finiteDimensional_residualFields P₂ g
  set d := G.seamData G₁ G₂ ħ hħ
  have hz : ∀ x y : (stateFields P₁).Point,
      ∑ i, d.glued [rightEntry _ (conjugatePair b₂ g i).1, leftEntry _ x] *
        d.glued [rightEntry _ (conjugatePair b₂ g i).2, leftEntry _ y] = 0 := fun x y => by
    simp only [SeamData.glued_right_left_eq]
    refine sum_mul_sum_eq_zero d.crossCoefficient _ _ fun q q' =>
      (sum_conjugatePair_mul G₂ hb₂ _ g _ _).trans ?_
    show _ * (residualContraction G₂ b₂ g
      ⟨Sum.inr (Sum.inl (n - (q : ℕ))), G.seamInclusionA _ (d.partner x q)⟩
      ⟨Sum.inr (Sum.inl (n - (q' : ℕ))), G.seamInclusionA _ (d.partner y q')⟩ : ℂ) = 0
    rw [residualContraction_inl_inl G₂ hb₂, Complex.ofReal_zero, mul_zero]
  rw [seamBracket, finsum_eq_sum_of_fintype (α := Basis.ofVectorSpaceIndex ℝ (ResidualFields P₂ g)),
    sum_add_distrib, hz, hz, add_zero, add_zero]
  rfl

include hb₁ in
/-- On two entries of the second piece the bracket is that of the second piece. -/
theorem seamBracket_right_right (g : ℤ) (u u' : (stateFields P₂).Point) :
    G.seamBracket G₁ G₂ hħ b₁ b₂ g (rightEntry _ u) (rightEntry _ u') =
      pairBracket b₂ (G.seamData G₁ G₂ ħ hħ).S₂ g u u' := by
  have := finiteDimensional_residualFields P₁ g
  rw [seamBracket, finsum_eq_sum_of_fintype (α := Basis.ofVectorSpaceIndex ℝ (ResidualFields P₁ g)),
    sum_add_distrib]
  simp only [SeamData.glued_left_right, G.sum_cross_mul_cross G₁ G₂ hħ hb₁, zero_add]
  rfl

/-- The part of the bracket of mixed entries through the first residual fields, in one type. -/
def firstBracket (b : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ)
    (q : Fin (n + 1)) (g : ℤ) (a : (stateFields P₁).Point) (c : (stateFields P₂).Point) : ℂ :=
  ∑ᶠ i, ((G.seamData G₁ G₂ ħ hħ).S₁ [(conjugatePair b g i).1, a] *
      (G.seamData G₁ G₂ ħ hħ).S₂ [(G.seamData G₁ G₂ ħ hħ).secondPoint q
        ((G.seamData G₁ G₂ ħ hħ).partner (conjugatePair b g i).2 q), c] +
    (G.seamData G₁ G₂ ħ hħ).S₂ [(G.seamData G₁ G₂ ħ hħ).secondPoint q
        ((G.seamData G₁ G₂ ħ hħ).partner (conjugatePair b g i).1 q), c] *
      (G.seamData G₁ G₂ ħ hħ).S₁ [(conjugatePair b g i).2, a])

/-- On mixed entries the bracket splits by types. -/
theorem seamBracket_left_right (g : ℤ) (a : (stateFields P₁).Point) (c : (stateFields P₂).Point) :
    G.seamBracket G₁ G₂ hħ b₁ b₂ g (leftEntry _ a) (rightEntry _ c) =
      ∑ q, (G.seamData G₁ G₂ ħ hħ).crossCoefficient q *
        (G.firstBracket G₁ G₂ hħ b₁ q g a c + pairBracket b₂ (G.seamData G₁ G₂ ħ hħ).S₂ g
          ((G.seamData G₁ G₂ ħ hħ).secondPoint q ((G.seamData G₁ G₂ ħ hħ).partner a q)) c) := by
  have := finiteDimensional_residualFields P₁ g
  have := finiteDimensional_residualFields P₂ g
  simp only [seamBracket, firstBracket, pairBracket, SeamData.glued_left_left,
    SeamData.glued_left_right, SeamData.glued_right_right, SeamData.glued_right_left_eq,
    SeamData.cross, finsum_eq_sum_of_fintype, mul_add, sum_add_distrib, mul_sum, sum_mul,
    conjugatePair]
  congr 1 <;> congr 1 <;>
  · rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun i _ => by ring

include hb₁ in
/-- **The equation of the first piece, transferred through the seam.** -/
theorem first_master {s : Finset ℤ} (hs : (hb₁.isOddSymplectic P₁).2.1.toFinset ⊆ s)
    (q : Fin (n + 1)) (a : (stateFields P₁).Point) (c : (stateFields P₂).Point) :
    (ħ : ℂ) ^ 2 / 2 * ∑ g ∈ s, G.firstBracket G₁ G₂ hħ b₁ q g a c +
      Complex.I * ħ * (-1) ^ (n + 1) *
        ((-1) ^ ((q : ℕ) + 1) * G.nextPartnerDerivative G₁ G₂ hħ q a c +
          (((boundaryDerivative P₁).apply a).map fun w => (G.seamData G₁ G₂ ħ hħ).S₂
            [(G.seamData G₁ G₂ ħ hħ).secondPoint q
              ((G.seamData G₁ G₂ ħ hħ).partner w q), c]).sum) = 0 := by
  have := finiteDimensional_residualFields P₁
  set d := G.seamData G₁ G₂ ħ hħ with hd
  set k := koszulSign ℂ 1 (d.parity q)
  have ht := ((SeamData.transfers_sum s fun g _ => ((SeamData.transfers_sum
      (d := d) (q := q) (c := [c])
      (univ : Finset (Basis.ofVectorSpaceIndex ℝ (ResidualFields P₁ g))) fun i _ =>
        ((d.transfers_partner (conjugatePair b₁ g i).1).const_mul
          (d.S₁ [(conjugatePair b₁ g i).2, a])).add
        ((d.transfers_partner (conjugatePair b₁ g i).2).const_mul
          (d.S₁ [(conjugatePair b₁ g i).1, a]))).const_mul k)).const_mul
    ((ħ : ℂ) ^ 2 / 2)).add (((G.transfers_derivative G₁ G₂ hħ q a c).add
      ((SeamData.transfers_list_sum ((boundaryDerivative P₁).apply a) fun w =>
        d.transfers_partner w).const_mul k)).const_mul (Complex.I * ħ * (-1) ^ (n + 1)))
  have hz := ht.eq_zero fun β => ?_
  · have e2 : ∀ g, ∑ i, (d.S₁ [(conjugatePair b₁ g i).2, a] * (d.lam * d.S₂
          (d.secondPoint q (d.partner (conjugatePair b₁ g i).1 q) :: [c])) +
        d.S₁ [(conjugatePair b₁ g i).1, a] * (d.lam * d.S₂
          (d.secondPoint q (d.partner (conjugatePair b₁ g i).2 q) :: [c]))) =
        d.lam * G.firstBracket G₁ G₂ hħ b₁ q g a c := fun g => by
      rw [firstBracket, finsum_eq_sum_of_fintype, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    simp only [e2, ← mul_sum, List.sum_map_mul_left] at hz
    refine (mul_eq_zero.1 (Eq.trans ?_ hz)).resolve_left (mul_ne_zero
      (show k ≠ 0 from left_ne_zero_of_mul_eq_one (koszulSign_mul_self (R := ℂ) 1 (d.parity q)))
      d.lam_ne_zero)
    ring
  · refine Eq.trans ?_ (master_pair_complexAction G₁ hb₁ hħ hs (d.first q β) a)
    rw [derivation_pair]
    have e1 : ∀ g, pairBracket b₁ d.S₁ g (d.first q β) a =
        k * ∑ i, (d.S₁ [(conjugatePair b₁ g i).2, a] *
            d.S₁ [d.first q β, (conjugatePair b₁ g i).1] +
          d.S₁ [(conjugatePair b₁ g i).1, a] *
            d.S₁ [d.first q β, (conjugatePair b₁ g i).2]) := fun g => by
      rw [pairBracket, finsum_eq_sum_of_fintype, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [conjugatePair, d.S₁_swap_first]
      ring
    have hk : koszulSign ℂ (-1) ((stateFields P₁).degree (d.first q β).1) = k := by
      rw [koszulSign_neg_one]
      exact d.degree_first q β 1
    show _ = (ħ : ℂ) ^ 2 / 2 * ∑ g ∈ s, pairBracket b₁ d.S₁ g (d.first q β) a + _ *
      (_ + koszulSign ℂ (-1) ((stateFields P₁).degree (d.first q β).1) * _)
    simp only [e1, hk]
    rfl

include hb₂ in
/-- **The equation of the second piece on a partner.** -/
theorem second_master {s : Finset ℤ} (hs : (hb₂.isOddSymplectic P₂).2.1.toFinset ⊆ s)
    (q : Fin (n + 1)) (a : (stateFields P₁).Point) (c : (stateFields P₂).Point) :
    (ħ : ℂ) ^ 2 / 2 * ∑ g ∈ s, pairBracket b₂ (G.seamData G₁ G₂ ħ hħ).S₂ g
        ((G.seamData G₁ G₂ ħ hħ).secondPoint q ((G.seamData G₁ G₂ ħ hħ).partner a q)) c +
      Complex.I * ħ * (-1) ^ (n + 1) *
        (koszulSign ℂ 1 ((G.seamData G₁ G₂ ħ hħ).parity q) *
            G.partnerDerivative G₁ G₂ hħ q a c +
          koszulSign ℂ (-1) ((stateFields P₁).degree a.1) *
            (((boundaryDerivative P₂).apply c).map fun w => (G.seamData G₁ G₂ ħ hħ).S₂
              [(G.seamData G₁ G₂ ħ hħ).secondPoint q
                ((G.seamData G₁ G₂ ħ hħ).partner a q), w]).sum) = 0 := by
  set d := G.seamData G₁ G₂ ħ hħ
  refine Eq.trans ?_ (master_pair_complexAction G₂ hb₂ hħ hs
    (d.secondPoint q (d.partner a q)) c)
  rw [derivation_pair]
  show _ = _ + _ * ((((boundaryDerivative P₂).apply (d.secondPoint q (d.partner a q))).map
      fun w => d.S₂ [w, c]).sum + koszulSign ℂ (-1) ((stateFields P₂).degree (d.secondIndex q)) *
    (((boundaryDerivative P₂).apply c).map
      fun w => d.S₂ [d.secondPoint q (d.partner a q), w]).sum)
  rw [G.sum_apply_partner G₁ G₂ hħ q a c, d.degree_second q (-1), ← List.sum_map_mul_left,
    ← List.sum_map_mul_left]
  exact congrArg (fun t => _ + _ * (_ + t)) (congrArg List.sum (List.map_congr_left fun w _ =>
    (d.koszulSign_parity_mul a q [w] (-1)).symm))

include hb₁ hb₂ in
/-- **The master equation across the seam.** -/
theorem seam_master {s : Finset ℤ} (hs₁ : (hb₁.isOddSymplectic P₁).2.1.toFinset ⊆ s)
    (hs₂ : (hb₂.isOddSymplectic P₂).2.1.toFinset ⊆ s)
    (z z' : ((stateFields P₁).prod (stateFields P₂)).Point) :
    (ħ : ℂ) ^ 2 / 2 * ∑ g ∈ s, G.seamBracket G₁ G₂ hħ b₁ b₂ g z z' +
      Complex.I * ħ * (-1) ^ (n + 1) *
        derivation ((boundaryDerivative P₁).prodMap (boundaryDerivative P₂))
          (G.seamData G₁ G₂ ħ hħ).glued [z, z'] = 0 := by
  set d := G.seamData G₁ G₂ ħ hħ
  have hmixed : ∀ a c, (ħ : ℂ) ^ 2 / 2 *
      ∑ g ∈ s, G.seamBracket G₁ G₂ hħ b₁ b₂ g (leftEntry _ a) (rightEntry _ c) +
      Complex.I * ħ * (-1) ^ (n + 1) *
        derivation ((boundaryDerivative P₁).prodMap (boundaryDerivative P₂)) d.glued
          [leftEntry _ a, rightEntry _ c] = 0 := fun a c => by
    simp only [G.seamBracket_left_right G₁ G₂ hħ, d.derivation_glued_left_right]
    rw [sum_comm]
    simp only [mul_sum, ← sum_add_distrib]
    simp only [← mul_sum]
    refine Eq.trans ?_ (show (-(Complex.I * ħ * (-1) ^ (n + 1))) * (∑ q, d.crossCoefficient q *
      ((-1) ^ ((q : ℕ) + 1) * G.nextPartnerDerivative G₁ G₂ hħ q a c +
        koszulSign ℂ 1 (d.parity q) * G.partnerDerivative G₁ G₂ hħ q a c)) = 0 by
      rw [G.sum_crossCoefficient_partnerDerivative G₁ G₂ hħ, mul_zero])
    rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_add_distrib]
    linear_combination d.crossCoefficient q * G.first_master G₁ G₂ hħ hb₁ hs₁ q a c +
      d.crossCoefficient q * G.second_master G₁ G₂ hħ hb₂ hs₂ q a c
  rcases z with ⟨i | i, v⟩ <;> rcases z' with ⟨j | j, w⟩
  · show _ * ∑ g ∈ s, G.seamBracket G₁ G₂ hħ b₁ b₂ g (leftEntry _ ⟨i, v⟩) (leftEntry _ ⟨j, w⟩) +
      _ * derivation _ d.glued [leftEntry _ ⟨i, v⟩, leftEntry _ ⟨j, w⟩] = 0
    rw [d.derivation_glued_left_left, sum_congr rfl fun g _ =>
      G.seamBracket_left_left G₁ G₂ hħ hb₂ g _ _]
    exact master_pair_complexAction G₁ hb₁ hħ hs₁ _ _
  · exact hmixed ⟨i, v⟩ ⟨j, w⟩
  · show _ * ∑ g ∈ s, G.seamBracket G₁ G₂ hħ b₁ b₂ g (rightEntry _ ⟨i, v⟩) (leftEntry _ ⟨j, w⟩) +
      _ * derivation _ d.glued [rightEntry _ ⟨i, v⟩, leftEntry _ ⟨j, w⟩] = 0
    rw [sum_congr rfl fun g _ => G.seamBracket_comm G₁ G₂ hħ b₁ b₂ g (leftEntry _ ⟨j, w⟩)
        (rightEntry _ ⟨i, v⟩), derivation_pair_comm _ d.isQuadratic_glued (leftEntry _ ⟨j, w⟩)]
    exact hmixed ⟨j, w⟩ ⟨i, v⟩
  · show _ * ∑ g ∈ s, G.seamBracket G₁ G₂ hħ b₁ b₂ g (rightEntry _ ⟨i, v⟩) (rightEntry _ ⟨j, w⟩) +
      _ * derivation _ d.glued [rightEntry _ ⟨i, v⟩, rightEntry _ ⟨j, w⟩] = 0
    rw [d.derivation_glued_right_right, sum_congr rfl fun g _ =>
      G.seamBracket_right_right G₁ G₂ hħ hb₁ g _ _]
    exact master_pair_complexAction G₂ hb₂ hħ hs₂ _ _

end BoundaryGluing

end BVBFV
