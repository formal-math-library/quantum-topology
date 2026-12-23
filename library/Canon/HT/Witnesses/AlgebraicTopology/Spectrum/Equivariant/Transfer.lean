import Canon.AlgebraicTopology.Spectrum.Equivariant.Transfer
import Canon.AlgebraicTopology.Spectrum.Equivariant.Transfer.Sanity


open CategoryTheory OnePoint Filter Topology Matrix
open scoped Matrix InnerProductSpace

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
local notation "𝕊" n:max => OnePoint (Fin n → ℝ)

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.Transfer

open Transfer.Sanity


abbrev Pair (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)

theorem dot_self_le {n : ℕ} (x : Fin n → ℝ) : x ⬝ᵥ x ≤ n * ‖x‖ ^ 2 := by
  unfold dotProduct
  calc ∑ i, x i * x i ≤ ∑ _i : Fin n, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        have h := norm_le_pi_norm x i
        rw [Real.norm_eq_abs] at h
        nlinarith [abs_nonneg (x i), abs_mul_abs_self (x i)]
    _ = n * ‖x‖ ^ 2 := by simp

theorem dot_self_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem norm_le_of_dot {n : ℕ} (x : Fin n → ℝ) {C : ℝ} (h : x ⬝ᵥ x ≤ C) : ‖x‖ ≤ max 1 C := by
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left zero_le_one)).2 fun i => ?_
  have hi : x i * x i ≤ C := (Finset.single_le_sum (f := fun j => x j * x j)
    (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)).trans h
  rw [Real.norm_eq_abs]
  by_cases h1 : |x i| ≤ 1
  · exact h1.trans (le_max_left _ _)
  · rw [not_le] at h1
    exact le_max_of_le_right (by nlinarith [abs_mul_abs_self (x i)])

theorem isCompact_dot_le (n : ℕ) (C : ℝ) : IsCompact {x : Fin n → ℝ | x ⬝ᵥ x ≤ C} :=
  (isCompact_closedBall (0 : Fin n → ℝ) (max 1 C)).of_isClosed_subset
    (isClosed_le (continuous_id.dotProduct continuous_id) continuous_const)
    fun x hx => by simpa using norm_le_of_dot x hx

theorem orth_tA {n : ℕ} (A : O(n)) : A.1ᵀ * A.1 = 1 := by
  have := (Matrix.mem_unitaryGroup_iff').1 A.2
  simpa [Matrix.star_eq_conjTranspose] using this

theorem orth_dot {n : ℕ} (A : O(n)) (x y : Fin n → ℝ) : (A.1 *ᵥ x) ⬝ᵥ (A.1 *ᵥ y) = x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, orth_tA,
    Matrix.one_mulVec]

theorem conj_mulVec {n : ℕ} (A : O(n)) (P : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    (A.1 * P * A.1ᵀ) *ᵥ (A.1 *ᵥ w) = A.1 *ᵥ (P *ᵥ w) := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (A.1 * P), orth_tA, Matrix.mul_one,
    ← Matrix.mulVec_mulVec]

def app {n m k : ℕ} (h : n + m = k) (a : Fin n → ℝ) (b : Fin m → ℝ) : Fin k → ℝ :=
  Fin.append a b ∘ Fin.cast h.symm

def bsum {n m k : ℕ} (h : n + m = k) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
    (Matrix.fromBlocks A 0 0 B)

theorem app_apply {n m k : ℕ} (h : n + m = k) (a : Fin n → ℝ) (b : Fin m → ℝ) (i : Fin k) :
    app h a b i = if hi : (i : ℕ) < n then a ⟨i, hi⟩ else b ⟨i - n, by omega⟩ := by
  subst h
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [app]

theorem bsum_apply {n m k : ℕ} (h : n + m = k) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (i j : Fin k) :
    bsum h A B i j = if hi : (i : ℕ) < n then (if hj : (j : ℕ) < n then A ⟨i, hi⟩ ⟨j, hj⟩ else 0)
      else (if hj : (j : ℕ) < n then 0 else B ⟨i - n, by omega⟩ ⟨j - n, by omega⟩) := by
  subst h
  simp only [bsum, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply,
    finCongr_symm, finCongr_apply, Fin.cast_eq_self]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp

theorem bsum_mulVec {n m k : ℕ} (h : n + m = k) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ) :
    bsum h A B *ᵥ app h a b = app h (A *ᵥ a) (B *ᵥ b) :=
  blockSum_mulVec h A B a b

theorem app_dot {n m k : ℕ} (h : n + m = k) (a a' : Fin n → ℝ) (b b' : Fin m → ℝ) :
    app h a b ⬝ᵥ app h a' b' = a ⬝ᵥ a' + b ⬝ᵥ b' := by
  subst h
  simp [app, dotProduct, Fin.sum_univ_add]

theorem bsum_conj {n m k : ℕ} (h : n + m = k) (A P : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) :
    bsum h A B * bsum h P 0 * (bsum h A B)ᵀ = bsum h (A * P * Aᵀ) 0 := by
  simp only [bsum, Matrix.transpose_reindex, Matrix.fromBlocks_transpose, Matrix.transpose_zero]
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  congr 1
  simp [Matrix.fromBlocks_multiply]


def lineSet (c : Bool) (n : ℕ) : Set (Pair n) :=
  {p | ∃ u : Fin n → ℝ, u ⬝ᵥ u = 1 ∧ p.1 = vecMulVec u u} ∩ {p | c = true → p.1 *ᵥ p.2 = 0}

abbrev Lvl (c : Bool) (n : ℕ) : Type := lineSet c n

def projSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  (fun u : Fin n → ℝ => vecMulVec u u) '' {u | u ⬝ᵥ u = 1}

theorem isCompact_projSet (n : ℕ) : IsCompact (projSet n) :=
  ((isCompact_dot_le n 1).of_isClosed_subset
    (isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const)
    fun u hu => le_of_eq hu).image
    (continuous_matrix fun i j => (continuous_apply i).mul (continuous_apply j))

theorem isClosed_lineSet (c : Bool) (n : ℕ) : IsClosed (lineSet c n) := by
  have h1 : {p : Pair n | ∃ u : Fin n → ℝ, u ⬝ᵥ u = 1 ∧ p.1 = vecMulVec u u} =
      Prod.fst ⁻¹' projSet n := by
    ext p
    simp only [projSet, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_image]
    exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩, fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩⟩
  refine IsClosed.inter (h1 ▸ (isCompact_projSet n).isClosed.preimage continuous_fst) ?_
  cases c
  · simp
  · simpa using isClosed_eq (continuous_fst.matrix_mulVec continuous_snd) continuous_const

theorem isCompact_lvl (c : Bool) (n : ℕ) (C : ℝ) :
    IsCompact {p : Lvl c n | p.1.2 ⬝ᵥ p.1.2 ≤ C} := by
  rw [Subtype.isCompact_iff]
  refine ((isCompact_projSet n).prod (isCompact_dot_le n C)).of_isClosed_subset ?_ ?_
  · have : ((↑) '' {p : Lvl c n | p.1.2 ⬝ᵥ p.1.2 ≤ C} : Set (Pair n)) =
        lineSet c n ∩ {p | p.2 ⬝ᵥ p.2 ≤ C} := by
      ext p
      exact ⟨fun ⟨q, hq, hqp⟩ => hqp ▸ ⟨q.2, hq⟩, fun ⟨h1, h2⟩ => ⟨⟨p, h1⟩, h2, rfl⟩⟩
    rw [this]
    exact (isClosed_lineSet c n).inter
      (isClosed_le ((continuous_snd).dotProduct continuous_snd) continuous_const)
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨⟨u, hu, hP⟩, -⟩ := q.2
    exact ⟨⟨u, hu, hP.symm⟩, hq⟩

theorem exists_dot_bound {c : Bool} {n : ℕ} {t : Set (Lvl c n)} (ht : IsCompact t) :
    ∃ C, ∀ p ∈ t, p.1.2 ⬝ᵥ p.1.2 ≤ C := by
  obtain ⟨r, hr⟩ := exists_ball_of_compact (ht.image (continuous_snd.comp continuous_subtype_val))
  exact ⟨n * r ^ 2, fun p hp => (dot_self_le _).trans
    (by gcongr; exact hr _ ⟨p, hp, rfl⟩)⟩

theorem exists_dot_bound_vec {n : ℕ} {t : Set (Fin n → ℝ)} (ht : IsCompact t) :
    ∃ C, ∀ x ∈ t, x ⬝ᵥ x ≤ C := by
  obtain ⟨r, hr⟩ := exists_ball_of_compact ht
  exact ⟨n * r ^ 2, fun x hx => (dot_self_le _).trans (by gcongr; exact hr _ hx)⟩

theorem act_mem {c : Bool} {n : ℕ} (A : O(n)) {p : Pair n} (hp : p ∈ lineSet c n) :
    (A.1 * p.1 * A.1ᵀ, A.1 *ᵥ p.2) ∈ lineSet c n := by
  obtain ⟨⟨u, hu, hP⟩, h0⟩ := hp
  refine ⟨⟨A.1 *ᵥ u, by rw [orth_dot, hu], ?_⟩, fun hc => ?_⟩
  · simp only
    rw [hP, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
  · simp only
    rw [conj_mulVec, h0 hc, Matrix.mulVec_zero]

theorem σ_mem {c : Bool} {n m k : ℕ} (h : n + m = k) {p : Pair n} (hp : p ∈ lineSet c n)
    (b : Fin m → ℝ) : (bsum h p.1 0, app h p.2 b) ∈ lineSet c k := by
  obtain ⟨⟨u, hu, hP⟩, h0⟩ := hp
  refine ⟨⟨app h u 0, by rw [app_dot, hu, dotProduct_zero, add_zero], ?_⟩, fun hc => ?_⟩
  · ext i j
    simp only [hP, bsum_apply, app_apply, vecMulVec_apply]
    split_ifs <;> simp
  · simp only
    rw [bsum_mulVec, h0 hc, Matrix.zero_mulVec]
    funext i
    rw [app_apply]
    split_ifs <;> rfl

def actL {c : Bool} {n : ℕ} (A : O(n)) (p : Lvl c n) : Lvl c n := ⟨_, act_mem A p.2⟩

def σL {c : Bool} {n m k : ℕ} (h : n + m = k) (p : Lvl c n) (b : Fin m → ℝ) : Lvl c k :=
  ⟨_, σ_mem h p.2 b⟩

theorem continuous_elim_infty' {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [T2Space X] (g : X → OnePoint Z) (hg : Continuous g)
    (hp : ∀ t : Set Z, IsClosed t → IsCompact t → ∃ L : Set X, IsCompact L ∧
      ∀ x, g x ∈ ((↑) '' t : Set (OnePoint Z)) → x ∈ L) :
    Continuous fun x : OnePoint X => x.elim ∞ g :=
  (continuous_elim_infty (fun (_ : Unit) x => g x) (hg.comp continuous_snd)
    fun _ t htc htk => let ⟨L, hL, hL'⟩ := hp t htc htk
      ⟨_, univ_mem, L, hL, fun _ _ => hL'⟩).comp
    (continuous_const.prodMk continuous_id : Continuous fun x : OnePoint X => ((), x))

theorem continuous_actL {c : Bool} {n : ℕ} :
    Continuous fun q : O(n) × Lvl c n => actL q.1 q.2 := by
  have hA : Continuous fun q : O(n) × Lvl c n => q.1.1 :=
    continuous_subtype_val.comp continuous_fst
  have hp : Continuous fun q : O(n) × Lvl c n => q.2.1 :=
    continuous_subtype_val.comp continuous_snd
  exact Continuous.subtype_mk ((hA.matrix_mul hp.fst).matrix_mul hA.matrix_transpose
    |>.prodMk (hA.matrix_mulVec hp.snd)) _

theorem continuous_σL {c : Bool} {n m k : ℕ} (h : n + m = k) :
    Continuous fun q : Lvl c n × (Fin m → ℝ) => σL h q.1 q.2 := by
  have hq : Continuous fun q : Lvl c n × (Fin m → ℝ) => q.1.1 :=
    continuous_subtype_val.comp continuous_fst
  have hP : Continuous fun q : Lvl c n × (Fin m → ℝ) => bsum h q.1.1.1 0 := by
    refine continuous_matrix fun i j => ?_
    simp only [bsum_apply]
    split_ifs
    · exact (continuous_apply_apply _ _).comp hq.fst
    all_goals exact continuous_const
  have hv : Continuous fun q : Lvl c n × (Fin m → ℝ) => app h q.1.1.2 q.2 := by
    refine continuous_pi fun i => ?_
    simp only [app_apply]
    split_ifs
    · exact (continuous_apply _).comp hq.snd
    · exact (continuous_apply _).comp continuous_snd
  exact Continuous.subtype_mk (hP.prodMk hv) _

theorem continuous_mapActL {c : Bool} {n : ℕ} :
    Continuous fun p : O(n) × OnePoint (Lvl c n) => OnePoint.map (actL p.1) p.2 := by
  have : (fun p : O(n) × OnePoint (Lvl c n) => OnePoint.map (actL p.1) p.2) =
      fun p => p.2.elim ∞ fun q => ((actL p.1 q : Lvl c n) : OnePoint (Lvl c n)) := by
    funext ⟨A, x⟩; induction x using OnePoint.rec <;> rfl
  rw [this]
  refine continuous_elim_infty (fun (A : O(n)) (q : Lvl c n) =>
    ((actL A q : Lvl c n) : OnePoint (Lvl c n))) (continuous_coe.comp continuous_actL)
    fun _ t _ ht => ?_
  obtain ⟨C, hC⟩ := exists_dot_bound ht
  refine ⟨_, univ_mem, _, isCompact_lvl c n C, fun A _ q hq => ?_⟩
  obtain ⟨y, hy, hye⟩ := hq
  rw [coe_injective.eq_iff] at hye
  have := hC _ hy
  rw [hye] at this
  simpa [actL, orth_dot] using this

noncomputable def thomSp (c : Bool) : OrthogonalSpectrum.{0} where
  X n := OnePoint (Lvl c n)
  base _ := ∞
  act n A := OnePoint.map (actL A)
  σ n m k h x v := v.elim ∞ fun b => x.elim ∞ fun p => ((σL h p b : Lvl c k) : OnePoint _)
  act_one n x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe p => exact congrArg OnePoint.some (Subtype.ext (by simp [actL]))
  act_mul n A B x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe p =>
      refine congrArg OnePoint.some (Subtype.ext ?_)
      simp only [actL, Submonoid.coe_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec,
        Matrix.mul_assoc]
  act_base _ _ := rfl
  continuous_act n := continuous_mapActL
  continuous_σ n m k h := by
    have hin : Continuous fun q : (Fin m → ℝ) × OnePoint (Lvl c n) =>
        q.2.elim ∞ fun p => ((σL h p q.1 : Lvl c k) : OnePoint (Lvl c k)) := by
      refine continuous_elim_infty (fun b p => ((σL h p b : Lvl c k) : OnePoint (Lvl c k)))
        (continuous_coe.comp ((continuous_σL h).comp continuous_swap)) fun _ t _ ht => ?_
      obtain ⟨C, hC⟩ := exists_dot_bound ht
      refine ⟨_, univ_mem, _, isCompact_lvl c n C, fun b _ p hp => ?_⟩
      obtain ⟨y, hy, hye⟩ := hp
      rw [coe_injective.eq_iff] at hye
      have := hC _ hy
      rw [hye] at this
      simp only [σL, app_dot] at this
      show p.1.2 ⬝ᵥ p.1.2 ≤ C
      linarith [dot_self_nonneg b]
    refine continuous_elim_infty (fun (x : OnePoint (Lvl c n)) (b : Fin m → ℝ) =>
      x.elim ∞ fun p => ((σL h p b : Lvl c k) : OnePoint (Lvl c k)))
      (hin.comp continuous_swap) fun _ t _ ht => ?_
    obtain ⟨C, hC⟩ := exists_dot_bound ht
    refine ⟨_, univ_mem, _, isCompact_dot_le m C, fun x _ b hb => ?_⟩
    induction x using OnePoint.rec with
    | infty => simp at hb
    | coe p =>
      obtain ⟨y, hy, hye⟩ := hb
      rw [elim_some, coe_injective.eq_iff] at hye
      have := hC _ hy
      rw [hye] at this
      simp only [σL, app_dot] at this
      show b ⬝ᵥ b ≤ C
      linarith [dot_self_nonneg p.1.2]
  σ_base n m k h v := by induction v using OnePoint.rec <;> rfl
  σ_infty _ _ _ _ _ := rfl
  σ_zero n x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe p =>
      refine congrArg OnePoint.some (Subtype.ext (Prod.ext ?_ ?_))
      · ext i j
        simp [σL, bsum_apply]
      · show Fin.append p.1.2 _ ∘ Fin.cast _ = p.1.2
        rw [Fin.append_right_nil _ _ rfl]
        rfl
  σ_assoc n m p k l h₁ h₂ x a b := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe q =>
      refine congrArg OnePoint.some (Subtype.ext (Prod.ext ?_ ?_))
      · ext i j
        simp only [σL, bsum_apply]
        split_ifs <;> first | rfl | omega
      · subst h₁ h₂
        show Fin.append (Fin.append q.1.2 a) b ∘ Fin.cast _ = _
        rw [Fin.append_assoc, Function.comp_assoc]
        rfl
  σ_equivariant n m k h A B C hC x v := by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe b =>
      induction x using OnePoint.rec with
      | infty => rfl
      | coe p =>
        refine congrArg OnePoint.some (Subtype.ext (Prod.ext ?_ ?_))
        · show bsum h (A.1 * p.1.1 * A.1ᵀ) 0 = C.1 * bsum h p.1.1 0 * C.1ᵀ
          rw [hC]
          exact (bsum_conj h A.1 p.1.1 B.1).symm
        · show app h (A.1 *ᵥ p.1.2) (B.1 *ᵥ b) = C.1 *ᵥ app h p.1.2 b
          rw [hC]
          exact (bsum_mulVec h A.1 B.1 p.1.2 b).symm



def qf {n : ℕ} (p : Pair n) : ℝ := p.2 ⬝ᵥ (p.1 *ᵥ p.2)

noncomputable def Tvec {n : ℕ} (p : Pair n) : Fin n → ℝ := p.2 - (qf p)⁻¹ • (p.1 *ᵥ p.2)

theorem qf_eq {c : Bool} {n : ℕ} {p : Pair n} (hp : p ∈ lineSet c n) :
    ∃ u : Fin n → ℝ, u ⬝ᵥ u = 1 ∧ p.1 *ᵥ p.2 = (u ⬝ᵥ p.2) • u ∧
      qf p = (u ⬝ᵥ p.2) * (u ⬝ᵥ p.2) := by
  obtain ⟨⟨u, hu, hP⟩, -⟩ := hp
  have h1 : p.1 *ᵥ p.2 = (u ⬝ᵥ p.2) • u := by
    rw [hP, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  refine ⟨u, hu, h1, ?_⟩
  rw [qf, h1, dotProduct_smul, smul_eq_mul, dotProduct_comm p.2 u]

theorem qf_nonneg {c : Bool} {n : ℕ} {p : Pair n} (hp : p ∈ lineSet c n) : 0 ≤ qf p := by
  obtain ⟨u, -, -, h⟩ := qf_eq hp
  rw [h]
  exact mul_self_nonneg _

theorem Tvec_dot {c : Bool} {n : ℕ} {p : Pair n} (hp : p ∈ lineSet c n) (h0 : qf p ≠ 0) :
    Tvec p ⬝ᵥ Tvec p = p.2 ⬝ᵥ p.2 - 2 + (qf p)⁻¹ := by
  obtain ⟨u, hu, h1, h2⟩ := qf_eq hp
  have ha : u ⬝ᵥ p.2 ≠ 0 := fun h => h0 (by rw [h2, h, zero_mul])
  rw [Tvec, h1, h2, smul_smul]
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, hu, smul_eq_mul,
    dotProduct_comm p.2 u]
  field_simp
  ring

theorem continuous_qf {c : Bool} {n : ℕ} : Continuous fun p : Lvl c n => qf p.1 :=
  (continuous_subtype_val.snd).dotProduct
    (continuous_subtype_val.fst.matrix_mulVec continuous_subtype_val.snd)

noncomputable def Tfun {n : ℕ} (p : Lvl false n) : 𝕊 n :=
  if qf p.1 = 0 then ∞ else ((Tvec p.1 : Fin n → ℝ) : 𝕊 n)

theorem continuous_Tfun {n : ℕ} : Continuous (Tfun (n := n)) := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  by_cases h0 : qf p₀.1 = 0
  · show Tendsto Tfun (𝓝 p₀) (𝓝 (Tfun p₀))
    rw [show Tfun p₀ = ∞ from if_pos h0]
    refine (hasBasis_nhds_infty.tendsto_right_iff).2 fun t ⟨_, htk⟩ => ?_
    obtain ⟨D, hD⟩ := exists_dot_bound_vec htk
    have hev : ∀ᶠ p in 𝓝 p₀, qf p.1 < (|D| + 3)⁻¹ :=
      continuous_qf.continuousAt.eventually
        (gt_mem_nhds (show qf p₀.1 < (|D| + 3)⁻¹ by rw [h0]; positivity))
    filter_upwards [hev] with p hp
    by_cases hq : qf p.1 = 0
    · exact Or.inr (if_pos hq)
    · refine Or.inl ⟨Tvec p.1, fun ht => ?_, (if_neg hq).symm⟩
      have h1 := hD _ ht
      rw [Tvec_dot p.2 hq] at h1
      have hpos : 0 < qf p.1 := lt_of_le_of_ne (qf_nonneg p.2) (Ne.symm hq)
      have h2 : |D| + 3 < (qf p.1)⁻¹ := (lt_inv_comm₀ (by positivity) hpos).2 hp
      linarith [dot_self_nonneg p.1.2, le_abs_self D]
  · have hev : (fun p : Lvl false n => ((Tvec p.1 : Fin n → ℝ) : 𝕊 n)) =ᶠ[𝓝 p₀] Tfun := by
      filter_upwards [continuous_qf.continuousAt.eventually_ne h0] with p hp
      exact (if_neg hp).symm
    refine ContinuousAt.congr (continuous_coe.continuousAt.comp ?_) hev
    exact (continuous_subtype_val.snd.continuousAt).sub
      ((continuous_qf.continuousAt.inv₀ h0).smul
        (continuous_subtype_val.fst.matrix_mulVec continuous_subtype_val.snd).continuousAt)

noncomputable def Tmap : MatrixGroupSpectrum.Hom (thomSp false) sphere where
  f n x := x.elim ∞ Tfun
  continuous_f n := continuous_elim_infty' Tfun continuous_Tfun fun t _ ht => by
    obtain ⟨D, hD⟩ := exists_dot_bound_vec ht
    refine ⟨_, isCompact_lvl false n (D + 2), fun p hp => ?_⟩
    obtain ⟨y, hy, hye⟩ := hp
    by_cases hq : qf p.1 = 0
    · rw [show Tfun p = ∞ from if_pos hq] at hye
      exact absurd hye (coe_ne_infty y)
    · rw [show Tfun p = _ from if_neg hq, coe_injective.eq_iff] at hye
      have h1 := hD _ hy
      rw [hye, Tvec_dot p.2 hq] at h1
      have := inv_nonneg.2 (qf_nonneg p.2)
      show p.1.2 ⬝ᵥ p.1.2 ≤ D + 2
      linarith
  f_base _ := rfl
  f_act n A x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe p =>
      change Tfun (actL A p) = OnePoint.map (A.1 *ᵥ ·) (Tfun p)
      have hq : qf (actL A p).1 = qf p.1 := by
        simp only [actL, qf]
        rw [conj_mulVec, orth_dot]
      unfold Tfun
      rw [hq]
      split_ifs
      · rfl
      · refine congrArg OnePoint.some ?_
        simp only [Tvec, hq]
        simp only [actL]
        rw [conj_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul]
  f_σ n m k h x v := by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe b =>
      induction x using OnePoint.rec with
      | infty => rfl
      | coe p =>
        change Tfun (σL h p b) = sphereσ n m k h (Tfun p) b
        have hq : qf (σL h p b).1 = qf p.1 := by
          simp only [σL, qf]
          rw [bsum_mulVec, Matrix.zero_mulVec, app_dot, dotProduct_zero, add_zero]
        unfold Tfun
        rw [hq]
        split_ifs
        · rfl
        · change ((_ : Fin k → ℝ) : 𝕊 k) = ((app h (Tvec p.1) b : Fin k → ℝ) : 𝕊 k)
          refine congrArg OnePoint.some ?_
          simp only [Tvec, hq]
          simp only [σL]
          rw [bsum_mulVec, Matrix.zero_mulVec]
          funext i
          simp only [Pi.sub_apply, Pi.smul_apply, app_apply]
          split_ifs <;> simp


def incl {n : ℕ} (p : Lvl true n) : Lvl false n :=
  ⟨p.1, p.2.1, fun h => absurd h Bool.false_ne_true⟩

noncomputable def amap : MatrixGroupSpectrum.Hom (thomSp true) (thomSp false) where
  f n := OnePoint.map incl
  continuous_f n := by
    have : OnePoint.map (incl (n := n)) =
        fun x => x.elim ∞ fun p => ((incl p : Lvl false n) : OnePoint (Lvl false n)) := by
      funext x; induction x using OnePoint.rec <;> rfl
    rw [this]
    refine continuous_elim_infty' _
      (continuous_coe.comp (continuous_subtype_val.subtype_mk _)) fun t _ ht => ?_
    obtain ⟨C, hC⟩ := exists_dot_bound ht
    refine ⟨_, isCompact_lvl true n C, fun p hp => ?_⟩
    obtain ⟨y, hy, hye⟩ := hp
    rw [coe_injective.eq_iff] at hye
    have := hC _ hy
    rw [hye] at this
    exact this
  f_base _ := rfl
  f_act n A x := by induction x using OnePoint.rec <;> rfl
  f_σ n m k h x v := by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe b => induction x using OnePoint.rec <;> rfl


theorem bsum_mul {n m k : ℕ} (h : n + m = k) (A A' : Matrix (Fin n) (Fin n) ℝ)
    (B B' : Matrix (Fin m) (Fin m) ℝ) : bsum h A B * bsum h A' B' = bsum h (A * A') (B * B') := by
  simp only [bsum]
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv]
  congr 1
  simp [Matrix.fromBlocks_multiply]

theorem bsum_transpose {n m k : ℕ} (h : n + m = k) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) : (bsum h A B)ᵀ = bsum h Aᵀ Bᵀ := by
  simp [bsum, Matrix.transpose_reindex, Matrix.fromBlocks_transpose]

theorem bsum_one {n m k : ℕ} (h : n + m = k) :
    bsum h (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  rw [bsum, Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

def oneSum {n : ℕ} (A : O(n)) : O(1 + n) :=
  ⟨bsum rfl 1 A.1, (Matrix.mem_orthogonalGroup_iff' _ _).2 (by
    rw [bsum_transpose, bsum_mul, orth_tA, Matrix.transpose_one, Matrix.mul_one, bsum_one])⟩

theorem oneSum_one {n : ℕ} : oneSum (1 : O(n)) = 1 := Subtype.ext (bsum_one rfl)

theorem oneSum_mul {n : ℕ} (A B : O(n)) : oneSum (A * B) = oneSum A * oneSum B :=
  Subtype.ext (by
    show bsum rfl 1 (A.1 * B.1) = bsum rfl 1 A.1 * bsum rfl 1 B.1
    rw [bsum_mul, Matrix.mul_one])

theorem continuous_oneSum {n : ℕ} : Continuous (oneSum (n := n)) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  simp only [bsum_apply]
  split_ifs
  all_goals first
    | exact continuous_const
    | exact (continuous_apply_apply _ _).comp continuous_subtype_val

theorem oneSum_block {n m k : ℕ} (h : n + m = k) (A : O(n)) (B : O(m)) (C : O(k))
    (hC : C.1 = bsum h A.1 B.1) :
    (oneSum C).1 = bsum (by omega : 1 + n + m = 1 + k) (oneSum A).1 B.1 := by
  show bsum rfl 1 C.1 = _
  rw [hC]
  ext i j
  simp only [oneSum, bsum_apply, Fin.val_mk]
  split_ifs <;> first | rfl | omega |
    exact congrArg₂ (fun a b => B.1 a b) (Fin.ext (by simp only [Fin.val_mk]; omega))
      (Fin.ext (by simp only [Fin.val_mk]; omega))

noncomputable def shAct (n : ℕ) (A : O(n)) :
    OnePoint (Lvl true (1 + n)) → OnePoint (Lvl true (1 + n)) :=
  OnePoint.map (actL (oneSum A))

noncomputable def shσ (n m k : ℕ) (h : n + m = k) :
    OnePoint (Lvl true (1 + n)) → 𝕊 m → OnePoint (Lvl true (1 + k)) :=
  (thomSp true).σ (1 + n) m (1 + k) (by omega)

set_option maxHeartbeats 1600000 in
noncomputable def shiftF : OrthogonalSpectrum.{0} where
  X n := OnePoint (Lvl true (1 + n))
  base n := ∞
  act := shAct
  σ := shσ
  act_one n x := by unfold shAct; rw [oneSum_one]; exact (thomSp true).act_one _ x
  act_mul n A B x := by unfold shAct; rw [oneSum_mul]; exact (thomSp true).act_mul _ _ _ x
  act_base n A := rfl
  continuous_act n := by
    show Continuous fun p : O(n) × OnePoint (Lvl true (1 + n)) =>
      OnePoint.map (actL (oneSum p.1)) p.2
    exact (continuous_mapActL (c := true) (n := 1 + n)).comp
      (continuous_oneSum.prodMap continuous_id)
  continuous_σ n m k h := (thomSp true).continuous_σ _ _ _ _
  σ_base n m k h v := (thomSp true).σ_base _ _ _ _ v
  σ_infty n m k h x := (thomSp true).σ_infty _ _ _ _ x
  σ_zero n x := (thomSp true).σ_zero (1 + n) x
  σ_assoc n m p k l h₁ h₂ x a b :=
    (thomSp true).σ_assoc (1 + n) m p (1 + k) (1 + l) (by omega) (by omega) x a b
  σ_equivariant n m k h A B C hC x v :=
    (thomSp true).σ_equivariant (1 + n) m (1 + k) (by omega) (oneSum A) B (oneSum C)
      (oneSum_block h A B C hC) x v

def pt1 : Lvl true 1 :=
  ⟨(vecMulVec (fun _ => 1) (fun _ => 1), 0), ⟨⟨fun _ => 1, by simp [dotProduct], rfl⟩,
    fun _ => Matrix.mulVec_zero _⟩⟩

noncomputable def imap : MatrixGroupSpectrum.Hom sphere shiftF where
  f n w := (thomSp true).σ 1 n (1 + n) rfl (pt1 : OnePoint (Lvl true 1)) w
  continuous_f n := ((thomSp true).continuous_σ 1 n (1 + n) rfl).comp
    (continuous_const.prodMk continuous_id)
  f_base n := (thomSp true).σ_infty _ _ _ _ _
  f_act n A w := by
    have := (thomSp true).σ_equivariant 1 n (1 + n) rfl 1 A (oneSum A) rfl
      (pt1 : OnePoint (Lvl true 1)) w
    refine Eq.trans ?_ this
    congr 1
    exact ((thomSp true).act_one 1 _).symm
  f_σ n m k h w v := by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe b =>
      induction w using OnePoint.rec with
      | infty => rfl
      | coe a =>
        refine Eq.trans ?_ ((thomSp true).σ_assoc 1 n m (1 + n) (1 + k) rfl (by omega)
          (pt1 : OnePoint (Lvl true 1)) a b).symm
        subst h
        rfl


theorem one_dot_one :
    (fun _ => (1 : ℝ) : Fin (Module.finrank ℝ ℝ) → ℝ) ⬝ᵥ (fun _ => 1) = 1 := by
  simp [dotProduct]

def P1 : Matrix (Fin (Module.finrank ℝ ℝ)) (Fin (Module.finrank ℝ ℝ)) ℝ :=
  vecMulVec (fun _ => 1) (fun _ => 1)

def unitLvl (t : ℝ) : Lvl false (Module.finrank ℝ ℝ) :=
  ⟨(P1, fun _ => t), ⟨_, one_dot_one, rfl⟩, fun h => absurd h Bool.false_ne_true⟩

def unitPt (w : OnePoint ℝ) : (thomSp false).X (Module.finrank ℝ ℝ) :=
  w.elim ∞ fun t => ((unitLvl t : Lvl false _) : OnePoint _)

def tautLvl : Lvl true (Module.finrank ℝ ℝ) :=
  ⟨(P1, 0), ⟨_, one_dot_one, rfl⟩, fun _ => Matrix.mulVec_zero _⟩

theorem P1_mulVec (t : ℝ) : P1 *ᵥ (fun _ => t) = fun _ => t := by
  funext i
  simp [P1, Matrix.mulVec, dotProduct, vecMulVec_apply]

/-- `t ↦ t − 1/t ∈ S¹` on `ℝ`, `0 ↦ ∞`. -/
noncomputable def radialFin (t : ℝ) : 𝕊 (Module.finrank ℝ ℝ) :=
  if t = 0 then ∞ else ((fun _ => t - t⁻¹ : Fin (Module.finrank ℝ ℝ) → ℝ) : 𝕊 _)

/-- The radial map `S^ℝ → S¹`, `t ↦ t − 1/t`, `0, ∞ ↦ ∞`. -/
noncomputable def radial (w : OnePoint ℝ) : 𝕊 (Module.finrank ℝ ℝ) := w.elim ∞ radialFin

theorem Tmap_unitPt (w : OnePoint ℝ) : Tmap.f _ (unitPt w) = radial w := by
  induction w using OnePoint.rec with
  | infty => rfl
  | coe t =>
    change Tfun (unitLvl t) = radialFin t
    have hq : qf (unitLvl t).1 = t * t := by
      simp only [unitLvl, qf]
      rw [P1_mulVec]
      simp [dotProduct]
    unfold Tfun radialFin
    rw [hq]
    by_cases ht : t = 0
    · simp [ht]
    · rw [if_neg (mul_ne_zero ht ht), if_neg ht]
      refine congrArg OnePoint.some ?_
      simp only [Tvec, hq]
      simp only [unitLvl]
      rw [P1_mulVec]
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp

theorem continuous_unitLvl : Continuous unitLvl :=
  Continuous.subtype_mk (continuous_const.prodMk (continuous_pi fun _ => continuous_id)) _

theorem continuous_unitPt : Continuous unitPt := by
  refine continuous_elim_infty' (fun t : ℝ => ((unitLvl t : Lvl false (Module.finrank ℝ ℝ)) :
    OnePoint (Lvl false (Module.finrank ℝ ℝ)))) (continuous_coe.comp continuous_unitLvl)
    fun t _ ht => ?_
  obtain ⟨C, hC⟩ := exists_dot_bound ht
  refine ⟨Metric.closedBall 0 (max 1 C), isCompact_closedBall _ _, fun x hx => ?_⟩
  obtain ⟨y, hy, hye⟩ := hx
  rw [coe_injective.eq_iff] at hye
  have h := hC _ hy
  rw [hye] at h
  have hx2 : x * x ≤ C := by simpa [unitLvl, dotProduct] using h
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  by_cases h1 : |x| ≤ 1
  · exact h1.trans (le_max_left _ _)
  · rw [not_le] at h1
    exact le_max_of_le_right (by nlinarith [abs_mul_abs_self x])

theorem neg_one_conj_P1 :
    ((-1 : O(Module.finrank ℝ ℝ)) : Matrix _ _ ℝ) * P1 *
      ((-1 : O(Module.finrank ℝ ℝ)) : Matrix _ _ ℝ)ᵀ = P1 := by
  change (-1 : Matrix _ _ ℝ) * P1 * (-1 : Matrix _ _ ℝ)ᵀ = P1
  simp

theorem unitPt_equivariant (c : ℤˣ →* O(Module.finrank ℝ ℝ)) (hc : c (-1) = -1) (g : ℤˣ)
    (w : OnePoint ℝ) :
    unitPt (OnePoint.map (signIsometry g) w) =
      (thomSp false).act _ (c g) (unitPt w) := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [map_one, map_one]
    refine Eq.trans ?_ ((thomSp false).act_one _ (unitPt w)).symm
    induction w using OnePoint.rec with
    | infty => rfl
    | coe t => rfl
  · rw [hc]
    have hs : signIsometry (-1) = LinearIsometryEquiv.neg ℝ := by simp [signIsometry]
    induction w using OnePoint.rec with
    | infty => rfl
    | coe t =>
      rw [OnePoint.map_some, hs, LinearIsometryEquiv.coe_neg]
      refine congrArg OnePoint.some (Subtype.ext (Prod.ext neg_one_conj_P1.symm ?_))
      change (fun _ => -t) = (-1 : Matrix (Fin (Module.finrank ℝ ℝ)) (Fin (Module.finrank ℝ ℝ)) ℝ)
        *ᵥ (fun _ => t)
      rw [Matrix.neg_mulVec, Matrix.one_mulVec]
      rfl

theorem tautLvl_fixed (c : ℤˣ →* O(Module.finrank ℝ ℝ)) (hc : c (-1) = -1) (g : ℤˣ) :
    (thomSp true).act _ (c g)
      (tautLvl : OnePoint _) = (tautLvl : OnePoint _) := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [map_one]
    exact (thomSp true).act_one _ _
  · rw [hc]
    refine congrArg OnePoint.some (Subtype.ext (Prod.ext neg_one_conj_P1 ?_))
    change _ *ᵥ (0 : Fin (Module.finrank ℝ ℝ) → ℝ) = 0
    exact Matrix.mulVec_zero _



end HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.Transfer
