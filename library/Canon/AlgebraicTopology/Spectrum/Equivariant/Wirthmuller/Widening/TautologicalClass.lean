import Canon.AlgebraicTopology.Spectrum.Equivariant.Wirthmuller

noncomputable section

namespace WirthmullerWidening.TautologicalClass

open CategoryTheory OnePoint Filter Topology
open scoped Matrix

/-- For Hausdorff `X`, a map `P × X⁺ → Z⁺`, `∞` on `P × {∞}`, is continuous if it is continuous on
`P × X` and
proper in `X` locally uniformly in `P`. -/
theorem continuous_elim_infty {P X Z : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace Z] [T2Space X] (g : P → X → OnePoint Z)
    (hg : Continuous fun q : P × X => g q.1 q.2)
    (hp : ∀ p₀ (t : Set Z), IsClosed t → IsCompact t → ∃ U ∈ 𝓝 p₀, ∃ L : Set X, IsCompact L ∧
      ∀ p ∈ U, ∀ x, g p x ∈ ((↑) '' t : Set (OnePoint Z)) → x ∈ L) :
    Continuous fun q : P × OnePoint X => q.2.elim ∞ (g q.1) := by
  refine continuous_iff_continuousAt.2 fun ⟨p₀, x₀⟩ => ?_
  induction x₀ using OnePoint.rec with
  | infty =>
    refine (hasBasis_nhds_infty.tendsto_right_iff).2 fun t ⟨htc, htk⟩ => ?_
    obtain ⟨U, hU, L, hL, hUL⟩ := hp p₀ t htc htk
    have hN : ((↑) '' Lᶜ ∪ {∞} : Set (OnePoint X)) ∈ 𝓝 ∞ :=
      hasBasis_nhds_infty.mem_of_mem ⟨hL.isClosed, hL⟩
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

/-- `‖a‖ ≤ n ‖A a‖` for `A ∈ O(n)` (sup norms). -/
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

/-- Concatenation `Sⁿ × Sᵐ → Sᵏ`, `∞` if either argument is `∞`. -/
def sphereσ (n m k : ℕ) (h : n + m = k) (x : OnePoint (Fin n → ℝ))
    (v : OnePoint (Fin m → ℝ)) : OnePoint (Fin k → ℝ) :=
  v.elim ∞ fun b => x.elim ∞ fun a => ((Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ) : _)

/-- Both halves of a concatenation are no longer than it. -/
theorem norm_append_le {n m k : ℕ} (h : n + m = k) (a : Fin n → ℝ) (b : Fin m → ℝ) :
    ‖a‖ ≤ ‖(Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ)‖ ∧
      ‖b‖ ≤ ‖(Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ)‖ := by
  subst h
  constructor <;> refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  · simpa using norm_le_pi_norm (Fin.append a b) (Fin.castAdd m i)
  · simpa using norm_le_pi_norm (Fin.append a b) (Fin.natAdd n i)

/-- Compact sets of `ℝᵏ` are bounded. -/
theorem exists_ball_of_compact {k : ℕ} {t : Set (Fin k → ℝ)} (ht : IsCompact t) :
    ∃ r, ∀ w ∈ t, ‖w‖ ≤ r := by
  obtain ⟨r, hr⟩ := ht.isBounded.subset_closedBall 0
  exact ⟨r, fun w hw => by simpa using hr hw⟩

/-- Concatenation `Sⁿ × Sᵐ → Sᵏ` is continuous. -/
theorem continuous_sphereσ (n m k : ℕ) (h : n + m = k) :
    Continuous fun p : OnePoint (Fin n → ℝ) × OnePoint (Fin m → ℝ) =>
      sphereσ n m k h p.1 p.2 := by
  have hcat : Continuous fun q : (Fin m → ℝ) × (Fin n → ℝ) =>
      (Fin.append q.2 q.1 ∘ Fin.cast h.symm : Fin k → ℝ) := by
    subst h
    refine continuous_pi fun i => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Function.comp_apply, Fin.cast_eq_self, Fin.append_left]; fun_prop
    · simp only [Function.comp_apply, Fin.cast_eq_self, Fin.append_right]; fun_prop
  have hin : Continuous fun q : (Fin m → ℝ) × OnePoint (Fin n → ℝ) =>
      q.2.elim ∞ fun a =>
        ((Fin.append a q.1 ∘ Fin.cast h.symm : Fin k → ℝ) : OnePoint (Fin k → ℝ)) := by
    refine continuous_elim_infty (fun b a => ((Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ) :
      OnePoint (Fin k → ℝ))) (continuous_coe.comp hcat) fun b₀ t _ ht => ?_
    obtain ⟨r, hr⟩ := exists_ball_of_compact ht
    refine ⟨_, univ_mem, Metric.closedBall 0 r, isCompact_closedBall _ _, fun b _ a hat => ?_⟩
    obtain ⟨w, hw, hwe⟩ := hat
    rw [coe_injective.eq_iff] at hwe
    simpa [hwe] using (norm_append_le h a b).1.trans (hr _ (hwe ▸ hw))
  refine (continuous_elim_infty (fun (x : OnePoint (Fin n → ℝ)) (b : Fin m → ℝ) =>
    x.elim ∞ fun a => ((Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ) : OnePoint (Fin k → ℝ)))
    (hin.comp continuous_swap) fun x₀ t _ ht => ?_)
  obtain ⟨r, hr⟩ := exists_ball_of_compact ht
  refine ⟨_, univ_mem, Metric.closedBall 0 r, isCompact_closedBall _ _, fun x _ b hbt => ?_⟩
  induction x using OnePoint.rec with
  | infty => simp at hbt
  | coe a =>
    obtain ⟨w, hw, hwe⟩ := hbt
    rw [elim_some, coe_injective.eq_iff] at hwe
    simpa [hwe] using (norm_append_le h a b).2.trans (hr _ (hwe ▸ hw))

/-- The block sum `A ⊕ B` acts on `Fin.append a b` blockwise. -/
theorem blockSum_mulVec {n m k : ℕ} (h : n + m = k)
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

/-- The sphere spectrum `Sₙ = (ℝⁿ)⁺`: `O(n)` acting by matrices, structure maps concatenation. -/
def sphere : OrthogonalSpectrum.{0} where
  X n := OnePoint (Fin n → ℝ)
  base _ := ∞
  act n A := OnePoint.map (A : Matrix (Fin n) (Fin n) ℝ).mulVec
  σ := sphereσ
  act_one n x := by induction x using OnePoint.rec <;> simp
  act_mul n A B x := by induction x using OnePoint.rec <;> simp [Matrix.mulVec_mulVec]
  act_base _ _ := rfl
  continuous_act n := by
    have : (fun p : Matrix.orthogonalGroup (Fin n) ℝ × OnePoint (Fin n → ℝ) =>
        OnePoint.map (p.1 : Matrix (Fin n) (Fin n) ℝ).mulVec p.2) =
        fun p => p.2.elim ∞ fun a => (((p.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ a : Fin n → ℝ) :
          OnePoint (Fin n → ℝ)) := by
      funext ⟨A, x⟩; induction x using OnePoint.rec <;> rfl
    rw [this]
    refine continuous_elim_infty (fun (A : Matrix.orthogonalGroup (Fin n) ℝ) (a : Fin n → ℝ) =>
      (((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ a : Fin n → ℝ) : OnePoint (Fin n → ℝ)))
      (continuous_coe.comp ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
        continuous_snd)) fun A₀ t _ ht => ?_
    obtain ⟨r, hr⟩ := exists_ball_of_compact ht
    refine ⟨_, univ_mem, Metric.closedBall 0 (n * r), isCompact_closedBall _ _,
      fun A _ a hat => ?_⟩
    obtain ⟨w, hw, hwe⟩ := hat
    rw [coe_injective.eq_iff] at hwe
    have := norm_le_of_orthogonal A.2 a
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact this.trans (mul_le_mul_of_nonneg_left (hwe ▸ hr _ hw) (by positivity))
  continuous_σ n m k h := continuous_sphereσ n m k h
  σ_base n m k h v := by induction v using OnePoint.rec <;> rfl
  σ_infty _ _ _ _ _ := rfl
  σ_zero n x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe a =>
      simp only [sphereσ, elim_some]
      congr 1
      rw [Fin.append_right_nil _ _ rfl]
      rfl
  σ_assoc n m p k l h₁ h₂ x a b := by
    subst h₁ h₂
    induction x using OnePoint.rec with
    | infty => rfl
    | coe c =>
      simp only [sphereσ, elim_some]
      congr 1
      show Fin.append (Fin.append c a) b ∘ Fin.cast _ = _
      rw [Fin.append_assoc, Function.comp_assoc]
      rfl
  σ_equivariant n m k h A B C hC x v := by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe b =>
      induction x using OnePoint.rec with
      | infty => rfl
      | coe a =>
        simp only [sphereσ, map_some, elim_some]
        rw [hC, blockSum_mulVec]

/-- `0 ⊕ b = b`: concatenation with the empty tuple on the left. -/
theorem append_nil_left {n : ℕ} (b : Fin n → ℝ) :
    (Fin.append (0 : Fin 0 → ℝ) b ∘ Fin.cast (zero_add n).symm : Fin n → ℝ) = b := by
  funext i
  rw [Function.comp_apply, Fin.append_left_nil _ _ rfl]
  simp

/-- `S⁰ ∧ -` at the unit: `σ(0, w) = w` in the sphere spectrum. -/
theorem sphereσ_zero_left (n : ℕ) (w : OnePoint (Fin n → ℝ)) :
    sphereσ 0 n n (zero_add n) (((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) w = w := by
  induction w using OnePoint.rec with
  | infty => rfl
  | coe b => exact congrArg _ (append_nil_left b)

/-- The point `G/H` for `G = ℝˣ`, `H = ⊤`. -/
abbrev Pt : Type := ℝˣ ⧸ (⊤ : Subgroup ℝˣ)

/-- `Σ^∞_+ (ℝˣ/⊤)`, an orthogonal `⊤`-spectrum: the sphere spectrum with the trivial action, its
unit the point `0 ∈ S⁰`. -/
def suspensionPt : OrthogonalGSpectrum.SuspensionSpectrum.{0} (G := (⊤ : Subgroup ℝˣ)) Pt where
  spectrum := (OrthogonalSpectrum.trivialAction (⊤ : Subgroup ℝˣ)).obj sphere
  unit := ⟨fun _ => ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)), continuous_const⟩
  unit_smul _ _ := rfl
  level_bijective n := by
    refine ⟨fun p q hpq => ?_, fun w => ?_⟩
    · change Option.elim p ∞ (fun q => sphereσ 0 n n (zero_add n)
          (((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) (q.2 : OnePoint (Fin n → ℝ))) =
        Option.elim q ∞ (fun q => sphereσ 0 n n (zero_add n)
          (((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) (q.2 : OnePoint (Fin n → ℝ))) at hpq
      rcases p with _ | ⟨y, b⟩ <;> rcases q with _ | ⟨y', b'⟩
      · rfl
      · simp only [Option.elim_none, Option.elim_some, sphereσ_zero_left] at hpq
        exact absurd hpq.symm (OnePoint.coe_ne_infty _)
      · simp only [Option.elim_none, Option.elim_some, sphereσ_zero_left] at hpq
        exact absurd hpq (OnePoint.coe_ne_infty _)
      · simp only [Option.elim_some, sphereσ_zero_left] at hpq
        rw [QuotientGroup.subsingleton_quotient_top.elim y y', OnePoint.coe_injective hpq]
    · induction w using OnePoint.rec with
      | infty => exact ⟨none, rfl⟩
      | coe b =>
        refine ⟨Option.some (((1 : ℝˣ) : Pt), b), ?_⟩
        exact sphereσ_zero_left n (b : OnePoint (Fin n → ℝ))
  level_quotient n := by
    refine Topology.IsQuotientMap.of_inverse
      (f := fun w : OnePoint (Fin n → ℝ) => (w, (Sum.inl ((1 : ℝˣ) : Pt) : Pt ⊕ Unit)))
      (continuous_id.prodMk continuous_const) ?_ fun w => sphereσ_zero_left n w
    have hc : Continuous (Sum.elim (fun q : OnePoint (Fin n → ℝ) × Pt =>
        sphereσ 0 n n (zero_add n) (((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) q.1)
        (fun _ : OnePoint (Fin n → ℝ) × Unit => (∞ : OnePoint (Fin n → ℝ))) ∘
          Homeomorph.prodSumDistrib) :=
      (((continuous_sphereσ 0 n n (zero_add n)).comp
        (continuous_const.prodMk continuous_fst)).sumElim continuous_const).comp
          Homeomorph.prodSumDistrib.continuous
    exact hc.congr (by rintro ⟨w, y | u⟩ <;> rfl)

/-- The zero inner product space `U = 0`. -/
abbrev ZeroRep : Type := ↥(⊥ : Submodule ℝ ℝ)

/-- The source's assumption fails at this `U`: `U = 0` is not a complete `⊤`-universe, since the
line `ℝ` with the trivial action admits no linear isometry into `0`. -/
theorem zeroRep_not_complete :
    ¬ OrthogonalGSpectrum.IsCompleteUniverse (G := (⊤ : Subgroup ℝˣ)) ZeroRep
      (1 : (⊤ : Subgroup ℝˣ) →* (ZeroRep ≃ₗᵢ[ℝ] ZeroRep)) := by
  rintro ⟨𝒰, -, h⟩
  obtain ⟨f, -⟩ := h ℝ (1 : (⊤ : Subgroup ℝˣ) →* (ℝ ≃ₗᵢ[ℝ] ℝ)) fun _ => continuous_const
  have hf := f.norm_map 1
  rw [Subsingleton.elim (f 1) 0, norm_zero, norm_one] at hf
  exact zero_ne_one hf

/-- The source's assumption fails at this `G`: `ℝˣ` is not compact (its values are
unbounded). -/
theorem units_not_compactSpace : ¬ CompactSpace ℝˣ := by
  intro h
  have hc : IsCompact (Set.range (Units.val : ℝˣ → ℝ)) := isCompact_range Units.continuous_val
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall 0
  have hpos : (0 : ℝ) < |r| + 1 := by positivity
  have hm := hr ⟨Units.mk0 (|r| + 1) hpos.ne', rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Units.val_mk0, Real.norm_eq_abs,
    abs_of_pos hpos] at hm
  linarith [le_abs_self r]

/-- The value of `e_⊤` at `Σ^∞_+ (ℝˣ/⊤)` and `U = 0`: the class of the `⊤`-map `S⁰ → S⁰`,
`0 ↦ 0`, at the zero frame; the unit `0 ∈ S⁰` is not the basepoint `∞`. -/
theorem tautologicalClass_suspensionPt :
    (∀ hx, suspensionPt.tautologicalClass ZeroRep
        (1 : (⊤ : Subgroup ℝˣ) →* (ZeroRep ≃ₗᵢ[ℝ] ZeroRep)) =
      Quot.mk _ ⟨OrthogonalGSpectrum.Frame.zero ZeroRep
          (1 : (⊤ : Subgroup ℝˣ) →* (ZeroRep ≃ₗᵢ[ℝ] ZeroRep)),
        OrthogonalGSpectrum.GMap.ofFixed suspensionPt.spectrum
          (suspensionPt.unit ((1 : ℝˣ) : Pt)) hx⟩) ∧
    suspensionPt.unit ((1 : ℝˣ) : Pt) ≠ suspensionPt.spectrum.obj.V.base 0 :=
  ⟨fun _ => rfl, OnePoint.coe_ne_infty _⟩

/-- Both failures at once, beside the class: `U = 0` is not complete and `ℝˣ` is not compact. -/
theorem tautologicalClass_wider :
    ¬ OrthogonalGSpectrum.IsCompleteUniverse (G := (⊤ : Subgroup ℝˣ)) ZeroRep
      (1 : (⊤ : Subgroup ℝˣ) →* (ZeroRep ≃ₗᵢ[ℝ] ZeroRep)) ∧ ¬ CompactSpace ℝˣ :=
  ⟨zeroRep_not_complete, units_not_compactSpace⟩

end WirthmullerWidening.TautologicalClass
