import Canon.AlgebraicTopology.Spectrum.Orthogonal.Flat

open CategoryTheory OnePoint Filter Topology
open scoped Matrix

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
local notation "𝕊" n:max => OnePoint (Fin n → ℝ)

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Orthogonal.Flat

open OrthogonalSpectrum

/-- The Stiefel set of isometric embeddings `ℝᵏ → ℝⁿ` (`Mᴴ M = 1`). -/
abbrev Stiefel (k n : ℕ) : Type := {M : Matrix (Fin n) (Fin k) ℝ // Mᴴ * M = 1}

/-- The entries of an isometric embedding are bounded by `1`. -/
theorem stiefel_entry_le {k n : ℕ} (M : Stiefel k n) (i : Fin n) (j : Fin k) :
    M.1 i j ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := congrFun (congrFun M.2 j) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.one_apply_eq]
    at h
  have : M.1 i j * M.1 i j ≤ ∑ r, M.1 r j * M.1 r j :=
    Finset.single_le_sum (f := fun r => M.1 r j * M.1 r j) (fun r _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [h] at this
  exact ⟨by nlinarith, by nlinarith⟩

/-- The Stiefel set is compact. -/
instance stiefel_compactSpace (k n : ℕ) : CompactSpace (Stiefel k n) := by
  refine isCompact_iff_compactSpace.1 (IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun (_ : Fin n) => isCompact_univ_pi fun (_ : Fin k) => isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    (isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id) continuous_const)
    fun M hM => Set.mem_univ_pi.2 fun i => Set.mem_univ_pi.2 fun j =>
      stiefel_entry_le ⟨M, hM⟩ i j)

/-- `O(n)` is locally compact (a closed set of matrices). -/
instance orthogonalGroup_locallyCompactSpace (n : ℕ) : LocallyCompactSpace O(n) := by
  have hc : IsClosed (O(n) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    have : (O(n) : Set (Matrix (Fin n) (Fin n) ℝ)) = {A | Aᴴ * A = 1} :=
      Set.ext fun A => Matrix.mem_unitaryGroup_iff'
    rw [this]
    exact isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id)
      continuous_const
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℝ))
  exact hc.isClosedEmbedding_subtypeVal.locallyCompactSpace

variable {G : Type} [Group G] {k : ℕ} (ρ : G →* O(k))

/-- `A ∈ O(n)` acting on an embedding by postcomposition, `φ ↦ A ∘ φ`. -/
def stiefelMul {n : ℕ} (A : O(n)) (M : Stiefel k n) : Stiefel k n :=
  ⟨(A : Matrix (Fin n) (Fin n) ℝ) * M.1, by
    have hA : (A : Matrix (Fin n) (Fin n) ℝ)ᴴ * (A : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.UnitaryGroup.star_mul_self A
    calc _ = M.1ᴴ * ((A : Matrix (Fin n) (Fin n) ℝ)ᴴ * (A : Matrix (Fin n) (Fin n) ℝ)) * M.1 := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hA, Matrix.mul_one, M.2]⟩

/-- The `O(n)`-action on `L(V, ℝⁿ)/G`, `A · [φ] = [A φ]`. -/
def actE {n : ℕ} (A : O(n)) : embOrbits ρ n → embOrbits ρ n :=
  Quot.lift (fun M => Quot.mk _ (stiefelMul A M)) fun M N ⟨g, hg⟩ =>
    Quot.sound ⟨g, by
      show (A : Matrix (Fin n) (Fin n) ℝ) * N.1 = (A : Matrix (Fin n) (Fin n) ℝ) * M.1 * _
      rw [hg, Matrix.mul_assoc]⟩

/-- The action `O(n) × L(V, ℝⁿ)/G → L(V, ℝⁿ)/G` is continuous. -/
theorem continuous_actE (n : ℕ) : Continuous fun p : O(n) × embOrbits ρ n => actE ρ p.1 p.2 :=
  isQuotientMap_quot_mk.continuous_lift_prod_right
    (g := fun p : O(n) × embOrbits ρ n => actE ρ p.1 p.2)
    (continuous_quot_mk.comp (Continuous.subtype_mk ((continuous_subtype_val.comp
      continuous_fst).matrix_mul (continuous_subtype_val.comp continuous_snd)) _))

/-- The embedding `ι : ℝⁿ → ℝⁿ⁺ᵖ = ℝˡ` (first coordinates) composed with `M`. -/
def incl {n p l : ℕ} (h : n + p = l) (M : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin l) (Fin k) ℝ :=
  Matrix.of fun i j => Fin.append (fun r => M r j) (0 : Fin p → ℝ) (Fin.cast h.symm i)

/-- `ι ∘ M` is isometric when `M` is. -/
theorem incl_isom {n p l : ℕ} (h : n + p = l) (M : Matrix (Fin n) (Fin k) ℝ) :
    (incl h M)ᴴ * incl h M = Mᴴ * M := by
  subst h
  ext j j'
  simp [Matrix.mul_apply, incl, Fin.sum_univ_add]

/-- `ι ∘ (M B) = (ι ∘ M) B`. -/
theorem incl_mul {n p l : ℕ} (h : n + p = l) (M : Matrix (Fin n) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin k) ℝ) : incl h (M * B) = incl h M * B := by
  subst h
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [incl, Matrix.mul_apply]

/-- `[φ] ↦ [ι ∘ φ] : L(V, ℝⁿ)/G → L(V, ℝˡ)/G`. -/
def inclE {n p l : ℕ} (h : n + p = l) : embOrbits ρ n → embOrbits ρ l :=
  Quot.lift (fun M => Quot.mk _ ⟨incl h M.1, by rw [incl_isom, M.2]⟩) fun M N ⟨g, hg⟩ =>
    Quot.sound ⟨g, by
      show incl h N.1 = incl h M.1 * _
      rw [hg, incl_mul]⟩

/-- `M ↦ ι ∘ M` is continuous. -/
theorem continuous_incl {n p l : ℕ} (h : n + p = l) :
    Continuous (incl (k := k) h : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin l) (Fin k) ℝ) :=
  continuous_matrix fun i j => by
    subst h
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [incl] using continuous_id.matrix_elem i j
    · simpa [incl] using continuous_const

/-- `[φ] ↦ [ι ∘ φ]` is continuous. -/
theorem continuous_inclE {n p l : ℕ} (h : n + p = l) : Continuous (inclE ρ h) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (Continuous.subtype_mk
    ((continuous_incl h).comp continuous_subtype_val) _))

/-- A map `P × X⁺ → Z⁺`, `∞` on `P × {∞}`, is continuous if it is continuous on `P × X` and
proper in `X` (closed compact bounds) locally uniformly in `P`. -/
theorem continuous_elim_infty {P X Z : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace Z] (g : P → X → OnePoint Z)
    (hg : Continuous fun q : P × X => g q.1 q.2)
    (hp : ∀ p₀ (t : Set Z), IsClosed t → IsCompact t → ∃ U ∈ 𝓝 p₀, ∃ L : Set X, IsClosed L ∧
      IsCompact L ∧ ∀ p ∈ U, ∀ x, g p x ∈ ((↑) '' t : Set (OnePoint Z)) → x ∈ L) :
    Continuous fun q : P × OnePoint X => q.2.elim ∞ (g q.1) := by
  refine continuous_iff_continuousAt.2 fun ⟨p₀, x₀⟩ => ?_
  induction x₀ using OnePoint.rec with
  | infty =>
    refine (hasBasis_nhds_infty.tendsto_right_iff).2 fun t ⟨htc, htk⟩ => ?_
    obtain ⟨U, hU, L, hLc, hL, hUL⟩ := hp p₀ t htc htk
    have hN : ((↑) '' Lᶜ ∪ {∞} : Set (OnePoint X)) ∈ 𝓝 ∞ :=
      hasBasis_nhds_infty.mem_of_mem ⟨hLc, hL⟩
    filter_upwards [prod_mem_nhds hU hN] with ⟨p, x⟩ ⟨hp', hx⟩
    induction x using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe x =>
      rw [← compl_image_coe]
      intro hxt
      obtain ⟨y, hy, hyx⟩ := hx.resolve_right (by simp)
      rw [coe_injective hyx] at hy
      exact hy (hUL p hp' x hxt)
  | coe x₀ =>
    have he : IsOpenEmbedding (Prod.map id (↑) : P × X → P × OnePoint X) :=
      IsOpenEmbedding.id.prodMap isOpenEmbedding_coe
    exact (he.continuousAt_iff (x := (p₀, x₀))).1 hg.continuousAt

/-- `‖a‖ ≤ n ‖A a‖` for `A ∈ O(n)`. -/
theorem norm_le_of_orthogonal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (a : Fin n → ℝ) :
    ‖a‖ ≤ n * ‖A *ᵥ a‖ := by
  have h1 : Aᵀ * A = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hA
    simpa [Matrix.star_eq_conjTranspose] using this
  have ha : a = Aᵀ *ᵥ (A *ᵥ a) := by rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have hi : a i = ∑ j, Aᵀ i j * (A *ᵥ a) j := congrFun ha i
  rw [hi]
  calc ‖∑ j, Aᵀ i j * (A *ᵥ a) j‖ ≤ ∑ j, ‖Aᵀ i j * (A *ᵥ a) j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, ‖A *ᵥ a‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        have := entry_norm_bound_of_unitary hA j i
        exact (mul_le_of_le_one_left (norm_nonneg _) this).trans (norm_le_pi_norm _ j)
    _ = n * ‖A *ᵥ a‖ := by simp

/-- Both halves of a concatenation are no longer than it. -/
theorem norm_append_le {n m k : ℕ} (h : n + m = k) (a : Fin n → ℝ) (b : Fin m → ℝ) :
    ‖a‖ ≤ ‖(Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ)‖ ∧
      ‖b‖ ≤ ‖(Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ)‖ := by
  subst h
  constructor <;> refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  · simpa using norm_le_pi_norm (Fin.append a b) (Fin.castAdd m i)
  · simpa using norm_le_pi_norm (Fin.append a b) (Fin.natAdd n i)

/-- The `ℝᵏ`-coordinates of a compact set are bounded. -/
theorem exists_bound_of_compact {k : ℕ} {E : Type} [TopologicalSpace E]
    {t : Set ((Fin k → ℝ) × E)} (ht : IsCompact t) : ∃ r, ∀ w ∈ t, ‖w.1‖ ≤ r := by
  obtain ⟨r, hr⟩ := (ht.image continuous_fst).isBounded.subset_closedBall 0
  exact ⟨r, fun w hw => by simpa using hr ⟨w, hw, rfl⟩⟩

/-- The block sum `A ⊕ B` acts on `Fin.append a b` coordinatewise. -/
theorem blockSum_mulVec {n m l : ℕ} (h : n + m = l)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin m) ℝ) (a : Fin n → ℝ)
    (b : Fin m → ℝ) :
    Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
      (Matrix.fromBlocks A 0 0 B) *ᵥ (Fin.append a b ∘ Fin.cast h.symm) =
      Fin.append (A *ᵥ a) (B *ᵥ b) ∘ Fin.cast h.symm := by
  have hs : ∀ {p q : ℕ} (x : Fin p → ℝ) (y : Fin q → ℝ),
      Sum.elim x y ∘ finSumFinEquiv.symm = Fin.append x y := fun x y => by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp only [Function.comp_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr, Fin.append_left,
        Fin.append_right]
  subst h
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, ← hs, ← hs]
  funext i
  simp only [Matrix.fromBlocks_mulVec, Function.comp_def, Equiv.trans_apply,
    Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, Fin.cast_eq_self,
    Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero, zero_add]

/-- The block sum `A ⊕ B` composed with `ι ∘ M` is `ι ∘ (A M)`. -/
theorem blockSum_mul_incl {n p l : ℕ} (h : n + p = l) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin p) (Fin p) ℝ) (M : Matrix (Fin n) (Fin k) ℝ) :
    Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
      (Matrix.fromBlocks A 0 0 B) * incl h M = incl h (A * M) := by
  ext i j
  have := congrFun (blockSum_mulVec h A B (fun r => M r j) 0) i
  rw [Matrix.mulVec_zero] at this
  exact this

/-- `ι` along `ℝⁿ → ℝⁿ⁺⁰` is the identity. -/
theorem incl_zero {n : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) : incl (p := 0) rfl M = M := by
  ext i j
  simp [incl, Fin.append_right_nil _ _ rfl]

/-- `ι` is transitive, `ℝⁿ → ℝⁿ⁺ᵐ → ℝⁿ⁺ᵐ⁺ᵖ`. -/
theorem incl_incl {n m p : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) :
    incl (p := p) rfl (incl (p := m) rfl M) = incl (p := m + p) (Nat.add_assoc n m p).symm M := by
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · have e : Fin.cast (Nat.add_assoc n m p) (Fin.castAdd p (Fin.castAdd m i)) =
          Fin.castAdd (m + p) i := Fin.ext rfl
      simp [incl, e]
    · have e : Fin.cast (Nat.add_assoc n m p) (Fin.castAdd p (Fin.natAdd n i)) =
          Fin.natAdd n (Fin.castAdd p i) := Fin.ext rfl
      simp [incl, e]
  · have e : Fin.cast (Nat.add_assoc n m p) (Fin.natAdd (n + m) i) =
        Fin.natAdd n (Fin.natAdd m i) := Fin.ext (by simp [Nat.add_assoc])
    simp [incl, e]

/-- `O(n)` fixes nothing new: `1 · c = c`. -/
theorem actE_one {n : ℕ} (c : embOrbits ρ n) : actE ρ 1 c = c := by
  induction c using Quot.ind with
  | mk M => exact congrArg (Quot.mk _) (Subtype.ext (Matrix.one_mul M.1))

/-- `(A B) · c = A · (B · c)`. -/
theorem actE_mul {n : ℕ} (A B : O(n)) (c : embOrbits ρ n) :
    actE ρ (A * B) c = actE ρ A (actE ρ B c) := by
  induction c using Quot.ind with
  | mk M => exact congrArg (Quot.mk _) (Subtype.ext (Matrix.mul_assoc _ _ M.1))

/-- The underlying space of level `n`, `ℝⁿ × L(V, ℝⁿ)/G` (level `n` is its `⁺`). -/
abbrev Lev (n : ℕ) : Type := (Fin n → ℝ) × embOrbits ρ n

/-- The diagonal `O(n)`-action on `ℝⁿ × L(V, ℝⁿ)/G`. -/
def actLev {n : ℕ} (A : O(n)) (q : Lev ρ n) : Lev ρ n :=
  ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ q.1, actE ρ A q.2)

/-- The structure map on points, `((a, [φ]), b) ↦ ((a, b), [ι φ])`. -/
def σLev {n p l : ℕ} (h : n + p = l) (q : Lev ρ n) (b : Fin p → ℝ) : Lev ρ l :=
  (Fin.append q.1 b ∘ Fin.cast h.symm, inclE ρ h q.2)

/-- The structure map `(Sⁿ ∧ (L(V, ℝⁿ)/G)₊) ∧ Sᵖ → Sˡ ∧ (L(V, ℝˡ)/G)₊`. -/
def suspσ (n p l : ℕ) (h : n + p = l) (x : OnePoint (Lev ρ n)) (v : 𝕊 p) :
    OnePoint (Lev ρ l) :=
  v.elim ∞ fun b => x.elim ∞ fun q => (σLev ρ h q b : OnePoint (Lev ρ l))

/-- The structure map is continuous. -/
theorem continuous_suspσ (n p l : ℕ) (h : n + p = l) :
    Continuous fun x : OnePoint (Lev ρ n) × 𝕊 p => suspσ ρ n p l h x.1 x.2 := by
  have hcat : Continuous fun q : (Fin p → ℝ) × Lev ρ n =>
      (σLev ρ h q.2 q.1 : OnePoint (Lev ρ l)) := by
    refine continuous_coe.comp (Continuous.prodMk ?_
      ((continuous_inclE ρ h).comp (continuous_snd.comp continuous_snd)))
    subst h
    refine continuous_pi fun i => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Function.comp_apply, Fin.cast_eq_self, Fin.append_left]; fun_prop
    · simp only [Function.comp_apply, Fin.cast_eq_self, Fin.append_right]; fun_prop
  have hin : Continuous fun q : (Fin p → ℝ) × OnePoint (Lev ρ n) =>
      q.2.elim ∞ fun a => (σLev ρ h a q.1 : OnePoint (Lev ρ l)) := by
    refine continuous_elim_infty (fun b a => (σLev ρ h a b : OnePoint (Lev ρ l))) hcat
      fun b₀ t _ ht => ?_
    obtain ⟨r, hr⟩ := exists_bound_of_compact ht
    refine ⟨_, univ_mem, Metric.closedBall 0 r ×ˢ Set.univ,
      Metric.isClosed_closedBall.prod isClosed_univ, (isCompact_closedBall _ _).prod isCompact_univ,
      fun b _ a hat => ?_⟩
    obtain ⟨w, hw, hwe⟩ := hat
    rw [coe_injective.eq_iff] at hwe
    have := hr w hw
    rw [hwe] at this
    exact ⟨by simpa using (norm_append_le h a.1 b).1.trans this, Set.mem_univ _⟩
  refine continuous_elim_infty (fun (x : OnePoint (Lev ρ n)) (b : Fin p → ℝ) => x.elim ∞ fun a =>
    (σLev ρ h a b : OnePoint (Lev ρ l))) (hin.comp continuous_swap) fun x₀ t _ ht => ?_
  obtain ⟨r, hr⟩ := exists_bound_of_compact ht
  refine ⟨_, univ_mem, Metric.closedBall 0 r, Metric.isClosed_closedBall,
    isCompact_closedBall _ _, fun x _ b hbt => ?_⟩
  induction x using OnePoint.rec with
  | infty => simp at hbt
  | coe a =>
    obtain ⟨w, hw, hwe⟩ := hbt
    rw [elim_some, coe_injective.eq_iff] at hwe
    have := hr w hw
    rw [hwe] at this
    simpa using (norm_append_le h a.1 b).2.trans this

/-- The action `O(n) × (Sⁿ ∧ (L(V, ℝⁿ)/G)₊) → Sⁿ ∧ (L(V, ℝⁿ)/G)₊` is continuous. -/
theorem continuous_actLev (n : ℕ) :
    Continuous fun p : O(n) × OnePoint (Lev ρ n) => OnePoint.map (actLev ρ p.1) p.2 := by
  have : (fun p : O(n) × OnePoint (Lev ρ n) => OnePoint.map (actLev ρ p.1) p.2) =
      fun p => p.2.elim ∞ fun q => (actLev ρ p.1 q : OnePoint (Lev ρ n)) := by
    funext ⟨A, x⟩; induction x using OnePoint.rec <;> rfl
  rw [this]
  refine continuous_elim_infty (fun (A : O(n)) (q : Lev ρ n) =>
    (actLev ρ A q : OnePoint (Lev ρ n))) (continuous_coe.comp (Continuous.prodMk
      ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
        (continuous_fst.comp continuous_snd))
      ((continuous_actE ρ n).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))
    fun A₀ t _ ht => ?_
  obtain ⟨r, hr⟩ := exists_bound_of_compact ht
  refine ⟨_, univ_mem, Metric.closedBall 0 (n * r) ×ˢ Set.univ,
    Metric.isClosed_closedBall.prod isClosed_univ, (isCompact_closedBall _ _).prod isCompact_univ,
    fun A _ q hqt => ?_⟩
  obtain ⟨w, hw, hwe⟩ := hqt
  rw [coe_injective.eq_iff] at hwe
  have := hr w hw
  rw [hwe] at this
  refine ⟨?_, Set.mem_univ _⟩
  have h := norm_le_of_orthogonal A.2 q.1
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact h.trans (mul_le_mul_of_nonneg_left this (by positivity))

/-- The suspension spectrum `Σ^∞_+ L_{G,V}`: level `n` is `Sⁿ ∧ (L(V, ℝⁿ)/G)₊ = (ℝⁿ × L(V, ℝⁿ)/G)⁺`,
`O(n)` acting diagonally, structure maps `(w ∧ [φ]) ∧ v ↦ (w, v) ∧ [ι φ]`. -/
def suspensionSpectrum : OrthogonalSpectrum.{0} where
  X n := OnePoint (Lev ρ n)
  base _ := ∞
  act n A := OnePoint.map (actLev ρ A)
  σ := suspσ ρ
  act_one n x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe q =>
      simp only [map_some, actLev, OneMemClass.coe_one, Matrix.one_mulVec, actE_one]
  act_mul n A B x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe q =>
      simp only [map_some, actLev, Submonoid.coe_mul, Matrix.mulVec_mulVec, actE_mul]
  act_base _ _ := rfl
  continuous_act n := continuous_actLev ρ n
  continuous_σ n p l h := continuous_suspσ ρ n p l h
  σ_base n p l h v := by induction v using OnePoint.rec <;> rfl
  σ_infty _ _ _ _ _ := rfl
  σ_zero n x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe q =>
      obtain ⟨a, c⟩ := q
      induction c using Quot.ind with
      | mk M =>
        simp only [suspσ, σLev, elim_some]
        congr 1
        refine Prod.ext ?_ (congrArg (Quot.mk _) (Subtype.ext (incl_zero M.1)))
        show Fin.append a _ ∘ Fin.cast _ = a
        rw [Fin.append_right_nil _ _ rfl]
        rfl
  σ_assoc n m p k l h₁ h₂ x a b := by
    subst h₁ h₂
    induction x using OnePoint.rec with
    | infty => rfl
    | coe q =>
      obtain ⟨c, e⟩ := q
      induction e using Quot.ind with
      | mk M =>
        simp only [suspσ, σLev, elim_some]
        congr 1
        refine Prod.ext ?_ (congrArg (Quot.mk _) (Subtype.ext (incl_incl M.1)))
        show Fin.append (Fin.append c a) b ∘ Fin.cast _ = _
        rw [Fin.append_assoc, Function.comp_assoc]
        rfl
  σ_equivariant n m l h A B C hC x v := by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe b =>
      induction x using OnePoint.rec with
      | infty => rfl
      | coe q =>
        obtain ⟨a, e⟩ := q
        induction e using Quot.ind with
        | mk M =>
          simp only [suspσ, σLev, actLev, map_some, elim_some]
          congr 1
          refine Prod.ext ?_ (congrArg (Quot.mk _) (Subtype.ext ?_))
          · show Fin.append _ _ ∘ _ = _
            rw [hC, blockSum_mulVec]
          · show incl h ((A : Matrix (Fin n) (Fin n) ℝ) * M.1) = (C : Matrix (Fin l) (Fin l) ℝ) *
              incl h M.1
            rw [hC, blockSum_mul_incl]

/-- `pt n w [φ] = w ∧ [φ]`. -/
def ptLev (n : ℕ) (w : 𝕊 n) (c : embOrbits ρ n) : OnePoint (Lev ρ n) :=
  w.elim ∞ fun a => ((a, c) : Lev ρ n)

/-- `(w, [φ]) ↦ w ∧ [φ]` is continuous. -/
theorem continuous_ptLev (n : ℕ) :
    Continuous fun q : 𝕊 n × embOrbits ρ n => ptLev ρ n q.1 q.2 := by
  refine (continuous_elim_infty (fun (c : embOrbits ρ n) (a : Fin n → ℝ) =>
    ((a, c) : OnePoint (Lev ρ n))) (continuous_coe.comp (continuous_snd.prodMk continuous_fst))
    fun c₀ t _ ht => ?_).comp continuous_swap
  obtain ⟨r, hr⟩ := exists_bound_of_compact ht
  refine ⟨_, univ_mem, Metric.closedBall 0 r, Metric.isClosed_closedBall,
    isCompact_closedBall _ _, fun c _ a hat => ?_⟩
  obtain ⟨w, hw, hwe⟩ := hat
  rw [coe_injective.eq_iff] at hwe
  have := hr w hw
  rw [hwe] at this
  simpa using this

/-- `Sⁿ × (L(V, ℝⁿ)/G)₊ → Sⁿ ∧ (L(V, ℝⁿ)/G)₊` is a quotient map. -/
theorem isQuotientMap_ptLev (n : ℕ) : IsQuotientMap fun q : 𝕊 n × (embOrbits ρ n ⊕ Unit) =>
    Sum.elim (ptLev ρ n q.1) (fun _ => (∞ : OnePoint (Lev ρ n))) q.2 := by
  set f := fun q : 𝕊 n × (embOrbits ρ n ⊕ Unit) =>
    Sum.elim (ptLev ρ n q.1) (fun _ => (∞ : OnePoint (Lev ρ n))) q.2 with hf
  let j : Lev ρ n → 𝕊 n × (embOrbits ρ n ⊕ Unit) := fun q => ((q.1 : 𝕊 n), Sum.inl q.2)
  have hj : IsEmbedding j := (isOpenEmbedding_coe.prodMap IsOpenEmbedding.inl).isEmbedding
  have hcont : Continuous f := by
    have : f = Sum.elim (fun q : 𝕊 n × embOrbits ρ n => ptLev ρ n q.1 q.2) (fun _ => ∞) ∘
        Homeomorph.prodSumDistrib := by
      funext ⟨w, c⟩; cases c <;> rfl
    rw [this]
    exact ((continuous_ptLev ρ n).sumElim continuous_const).comp (Homeomorph.continuous _)
  have hinv : ∀ x, f x ≠ ∞ → ∃ q, x = j q ∧ f x = (q : OnePoint (Lev ρ n)) := by
    rintro ⟨w, c⟩ hx
    induction w using OnePoint.rec with
    | infty => cases c <;> exact absurd rfl hx
    | coe a =>
      cases c with
      | inl c => exact ⟨(a, c), rfl, rfl⟩
      | inr _ => exact absurd rfl hx
  have hpre : ∀ C : Set (𝕊 n × (embOrbits ρ n ⊕ Unit)), (↑) ⁻¹' (f '' C) = j ⁻¹' C := by
    intro C
    ext q
    constructor
    · rintro ⟨x, hC, he⟩
      obtain ⟨q', hxq, hfq⟩ := hinv x (by rw [he]; exact coe_ne_infty q)
      rw [he, coe_injective.eq_iff] at hfq
      subst hxq
      rw [hfq]
      exact hC
    · intro hq
      exact ⟨j q, hq, rfl⟩
  have hsurj : Function.Surjective f := by
    intro x
    induction x using OnePoint.rec with
    | infty => exact ⟨(∞, Sum.inr ()), rfl⟩
    | coe q => exact ⟨((q.1 : 𝕊 n), Sum.inl q.2), rfl⟩
  refine IsClosedMap.isQuotientMap (fun C hC => ?_) hcont hsurj
  by_cases hinf : ∞ ∈ f '' C
  · rw [← isOpen_compl_iff, isOpen_iff_of_notMem (Set.notMem_compl_iff.2 hinf), Set.preimage_compl,
      isOpen_compl_iff, hpre]
    exact hC.preimage hj.continuous
  · rw [← isOpen_compl_iff, isOpen_iff_of_mem hinf, Set.preimage_compl, compl_compl, hpre]
    refine ⟨hC.preimage hj.continuous, ?_⟩
    rw [hj.isCompact_iff, Set.image_preimage_eq_of_subset fun x hx => ?_]
    · exact hC.isCompact
    · obtain ⟨q, hxq, -⟩ := hinv x fun h => hinf ⟨x, hx, h⟩
      exact ⟨q, hxq.symm⟩

/-- `Σ^∞_+ L_{G,V}` pinned as in Schwede's untwisting isomorphism (Global homotopy theory, p. 363),
for every representation `ρ : G →* O(k)`. -/
def semifreeSuspension : SemifreeSuspension.{0} ρ where
  spectrum := suspensionSpectrum ρ
  pt := ptLev ρ
  continuous_pt := continuous_ptLev ρ
  pt_infty _ _ := rfl
  bijective n := by
    refine ⟨fun x y hxy => ?_, fun x => ?_⟩
    · cases x with
      | none => cases y with
        | none => rfl
        | some r => exact absurd hxy.symm (coe_ne_infty (r.1, r.2))
      | some r => cases y with
        | none => exact absurd hxy (coe_ne_infty (r.1, r.2))
        | some r' => exact congrArg Option.some (coe_injective hxy)
    · induction x using OnePoint.rec with
      | infty => exact ⟨none, rfl⟩
      | coe q => exact ⟨Option.some q, rfl⟩
  isQuotientMap n := isQuotientMap_ptLev ρ n
  act_pt n A w M N hN := by
    induction w using OnePoint.rec with
    | infty => rfl
    | coe a =>
      show ((actLev ρ A (a, Quot.mk _ M) : Lev ρ n) : OnePoint (Lev ρ n)) = _
      exact congrArg OnePoint.some (Prod.ext rfl (congrArg (Quot.mk _) (Subtype.ext hN.symm)))
  σ_pt n p l h w v M N h₁ h₂ := by
    refine congrArg OnePoint.some (Prod.ext rfl (congrArg (Quot.mk _) (Subtype.ext ?_)))
    subst h
    ext i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [incl] using (h₁ i j).symm
    · simpa [incl] using (h₂ i j).symm

/-- `Σ^∞_+ L_{O(1),ℝ}` for the sign representation `V = ℝ` of `G = O(1) = {±1}`: level `n` is
`Sⁿ ∧ (L(ℝ, ℝⁿ)/O(1))₊ = Sⁿ ∧ ℝP^{n-1}₊`, the target of the untwisting morphism
`F_{O(1),ℝ} S^ℝ → Σ^∞_+ L_{O(1),ℝ}` (Schwede, Global homotopy theory, p. 363). -/
def signSemifreeSuspension : SemifreeSuspension.{0} (MonoidHom.id O(1)) :=
  semifreeSuspension (MonoidHom.id O(1))

/-- Non-degeneracy: level `1` of `Σ^∞_+ L_{O(1),ℝ}` has a point `0 ∧ [Id_ℝ]` other than the base. -/
theorem signSemifreeSuspension_level_one :
    signSemifreeSuspension.pt 1 ((0 : Fin 1 → ℝ) : 𝕊 1) (Quot.mk _ ⟨1, by simp⟩) ≠
      signSemifreeSuspension.spectrum.base 1 :=
  coe_ne_infty _

/-- The identity truncated map `X_{<2} → X_{<2}` of `X = Σ^∞_+ L_{O(1),ℝ}` (levels `0, 1`), the
truncated map that `sk₁X` corepresents as `i₁ : sk₁X → X` (Schwede, Global homotopy theory,
Construction 3.5.6). -/
def signTruncId : TruncHom.{0} 2 signSemifreeSuspension.spectrum signSemifreeSuspension.spectrum :=
  TruncHom.id 2 _

/-- Non-degeneracy: `signTruncId` is defined at level `1` and fixes the non-base point there. -/
theorem signTruncId_level_one :
    signTruncId.f 1 (by omega)
        (signSemifreeSuspension.pt 1 ((0 : Fin 1 → ℝ) : 𝕊 1) (Quot.mk _ ⟨1, by simp⟩)) ≠
      signSemifreeSuspension.spectrum.base 1 :=
  signSemifreeSuspension_level_one

end HT.Witnesses.AlgebraicTopology.Spectrum.Orthogonal.Flat
