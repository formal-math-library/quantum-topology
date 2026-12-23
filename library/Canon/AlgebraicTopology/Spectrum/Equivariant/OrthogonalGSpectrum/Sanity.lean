import Canon.AlgebraicTopology.Spectrum.Equivariant.OrthogonalGSpectrum

open CategoryTheory OnePoint Filter Topology
open scoped Matrix

universe u

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
local notation "𝕊" n:max => OnePoint (Fin n → ℝ)

namespace OrthogonalGSpectrum.Sanity

/-- A map `P × X⁺ → Z⁺`, `∞` on `P × {∞}`, is continuous if it is continuous on `P × X` and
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

/-- Concatenation `Sⁿ × Sᵐ → Sᵏ`, `∞` if either argument is `∞`. -/
noncomputable def sphereσ (n m k : ℕ) (h : n + m = k) (x : OnePoint (Fin n → ℝ))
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
    Continuous fun p : OnePoint (Fin n → ℝ) × OnePoint (Fin m → ℝ) => sphereσ n m k h p.1 p.2 := by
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
  refine (continuous_elim_infty (fun (x : OnePoint (Fin n → ℝ)) (b : Fin m → ℝ) => x.elim ∞ fun a =>
    ((Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ) : OnePoint (Fin k → ℝ)))
    (hin.comp continuous_swap) fun x₀ t _ ht => ?_)
  obtain ⟨r, hr⟩ := exists_ball_of_compact ht
  refine ⟨_, univ_mem, Metric.closedBall 0 r, isCompact_closedBall _ _, fun x _ b hbt => ?_⟩
  induction x using OnePoint.rec with
  | infty => simp at hbt
  | coe a =>
    obtain ⟨w, hw, hwe⟩ := hbt
    rw [elim_some, coe_injective.eq_iff] at hwe
    simpa [hwe] using (norm_append_le h a b).2.trans (hr _ (hwe ▸ hw))

/-- The block sum `A ⊕ B` acts on `Fin.append a b` coordinatewise. -/
theorem blockSum_mulVec {𝕜 : Type} [CommRing 𝕜] {n m k : ℕ} (h : n + m = k)
    (A : Matrix (Fin n) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin m) 𝕜) (a : Fin n → 𝕜)
    (b : Fin m → 𝕜) :
    Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
      (Matrix.fromBlocks A 0 0 B) *ᵥ (Fin.append a b ∘ Fin.cast h.symm) =
      Fin.append (A *ᵥ a) (B *ᵥ b) ∘ Fin.cast h.symm := by
  have hs : ∀ {p q : ℕ} (x : Fin p → 𝕜) (y : Fin q → 𝕜),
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

/-- Test (ht-def-orthogonal-spectrum): the sphere spectrum `Sₙ = (ℝⁿ)⁺`, `O(n)` acting by
matrices, structure maps concatenation, is an orthogonal spectrum. -/
noncomputable def sphere : OrthogonalSpectrum.{0} where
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

/-- Balanced product, `G ⋉_G A ≅ A`: for `H = G`, `g ⋉ a ↦ g · a` is a well-defined
bijection `G ⋉_G A → A`. -/
theorem balancedProduct_top {G A : Type*} [Group G] [MulAction G A] (a₀ : A)
    (ha₀ : ∀ g : G, g • a₀ = a₀) :
    ∃ e : (⊤ : Subgroup G).BalancedProduct A a₀ → A,
      Function.Bijective e ∧ ∀ g a, e (Quot.mk _ (g, a)) = g • a := by
  have hmk : ∀ (g : G) (a : A), (Quot.mk _ (g, a) : (⊤ : Subgroup G).BalancedProduct A a₀) =
      Quot.mk _ (1, g • a) :=
    fun g a => Quot.sound (Or.inr ⟨1, ⟨g, Subgroup.mem_top g⟩, a, by simp, rfl⟩)
  refine ⟨Quot.lift (fun p : G × A => p.1 • p.2) ?_, ⟨?_, ?_⟩, fun _ _ => rfl⟩
  · rintro p q (⟨h1, h2⟩ | ⟨g, h, a, rfl, rfl⟩)
    · simp only [h1, h2, ha₀]
    · simp only [mul_smul, Subgroup.smul_def]
  · intro x y he
    induction x using Quot.ind with | mk p => ?_
    induction y using Quot.ind with | mk q => ?_
    obtain ⟨g, a⟩ := p
    obtain ⟨g', a'⟩ := q
    have he' : g • a = g' • a' := he
    rw [hmk g a, hmk g' a', he']
  · exact fun a => ⟨Quot.mk _ (1, a), one_smul G a⟩

/-- Balanced product, `G ⋉_e A ≅ G₊ ∧ A`: for `H = 1`, `g ⋉ a = g' ⋉ a'` iff `a, a'` are
both the basepoint or `(g, a) = (g', a')`. -/
theorem balancedProduct_bot_eq_iff {G A : Type*} [Group G] [MulAction (⊥ : Subgroup G) A]
    (a₀ : A) (g g' : G) (a a' : A) :
    (Quot.mk _ (g, a) : (⊥ : Subgroup G).BalancedProduct A a₀) = Quot.mk _ (g', a') ↔
      (a = a₀ ∧ a' = a₀) ∨ (g = g' ∧ a = a') := by
  classical
  constructor
  · intro he
    have hresp : ∀ p q : G × A, (⊥ : Subgroup G).BalancedRel A a₀ p q →
        (if p.2 = a₀ then none else Option.some p) =
          (if q.2 = a₀ then none else Option.some q) := by
      rintro p q (⟨h1, h2⟩ | ⟨g, h, a, rfl, rfl⟩)
      · simp [h1, h2]
      · obtain rfl : h = 1 := Subtype.ext (Subgroup.mem_bot.1 h.2)
        simp
    have key := congrArg (Quot.lift _ hresp) he
    change (if a = a₀ then none else Option.some (g, a)) =
      (if a' = a₀ then none else Option.some (g', a'))
      at key
    by_cases ha : a = a₀ <;> by_cases ha' : a' = a₀ <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Quot.sound (Or.inl ⟨rfl, rfl⟩)
    · rfl

/-- Balanced product, `G ⋉_G A ≅ A` as spaces: for `H = G` and a `G`-fixed basepoint,
`g ⋉ a ↦ g · a` is a homeomorphism from `G ⋉_G A` with its quotient topology onto `A`. -/
theorem balancedProduct_top_homeomorph {G A : Type*} [Group G] [TopologicalSpace G]
    [MulAction G A] [TopologicalSpace A] [ContinuousSMul G A] (a₀ : A)
    (ha₀ : ∀ g : G, g • a₀ = a₀) :
    ∃ e : (⊤ : Subgroup G).BalancedProduct A a₀ ≃ₜ A, ∀ g a, e (Quot.mk _ (g, a)) = g • a := by
  have hmk : ∀ (g : G) (a : A), (Quot.mk _ (g, a) : (⊤ : Subgroup G).BalancedProduct A a₀) =
      Quot.mk _ (1, g • a) :=
    fun g a => Quot.sound (Or.inr ⟨1, ⟨g, Subgroup.mem_top g⟩, a, by simp, rfl⟩)
  have hresp : ∀ p q : G × A, (⊤ : Subgroup G).BalancedRel A a₀ p q →
      p.1 • p.2 = q.1 • q.2 := by
    rintro p q (⟨h1, h2⟩ | ⟨g, h, a, rfl, rfl⟩)
    · simp only [h1, h2, ha₀]
    · simp only [mul_smul, Subgroup.smul_def]
  refine ⟨{ toFun := Quot.lift (fun p : G × A => p.1 • p.2) hresp
            invFun := fun a => Quot.mk _ (1, a)
            left_inv := fun x => by
              induction x using Quot.ind with | mk p => exact (hmk p.1 p.2).symm
            right_inv := fun a => one_smul G a
            continuous_toFun := continuous_quot_lift _ continuous_smul
            continuous_invFun :=
              continuous_quot_mk.comp (continuous_const.prodMk continuous_id) }, fun _ _ => rfl⟩

/-- Balanced product, characterisation: when `H` fixes `a₀`, the generating relation of
`G ⋉_H A` is already an equivalence relation on `G × A`. -/
theorem balancedRel_equivalence {G A : Type*} [Group G] (H : Subgroup G) [MulAction H A]
    (a₀ : A) (ha₀ : ∀ h : H, h • a₀ = a₀) : Equivalence (H.BalancedRel A a₀) := by
  refine ⟨fun p => Or.inr ⟨p.1, 1, p.2, by simp, by simp⟩, ?_, ?_⟩
  · rintro p q (⟨h1, h2⟩ | ⟨g, h, a, rfl, rfl⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨g * h, h⁻¹, h • a, by simp, by simp⟩
  · rintro p q r (⟨h1, h2⟩ | ⟨g, h, a, rfl, rfl⟩) hqr
    · rcases hqr with ⟨-, h4⟩ | ⟨g', k, b, hq, rfl⟩
      · exact Or.inl ⟨h1, h4⟩
      · have hb : b = a₀ := by rw [← h2, hq]
        exact Or.inl ⟨h1, by simp [hb, ha₀]⟩
    · rcases hqr with ⟨h3, h4⟩ | ⟨g', k, b, hq, rfl⟩
      · have ha : a = a₀ := by
          rw [← inv_smul_smul h a, show h • a = a₀ from h3, ha₀]
        exact Or.inl ⟨ha, h4⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
        exact Or.inr ⟨g', k * h, a, by simp [mul_assoc], by simp [mul_smul]⟩

/-- Balanced product, characterisation: when `H` fixes `a₀`, `g ⋉ a = g' ⋉ a'` in `G ⋉_H A` iff
`a, a'` are both the basepoint or `g = g' h` and `a' = h • a` for some `h ∈ H`. -/
theorem balancedProduct_mk_eq_iff {G A : Type*} [Group G] (H : Subgroup G) [MulAction H A]
    (a₀ : A) (ha₀ : ∀ h : H, h • a₀ = a₀) (g g' : G) (a a' : A) :
    (Quot.mk _ (g, a) : H.BalancedProduct A a₀) = Quot.mk _ (g', a') ↔
      (a = a₀ ∧ a' = a₀) ∨ ∃ h : H, g = g' * h ∧ a' = h • a := by
  constructor
  · intro he
    rcases ((OrthogonalGSpectrum.Sanity.balancedRel_equivalence H a₀ ha₀).eqvGen_iff).1
        (Quot.eqvGen_exact he) with ⟨h1, h2⟩ | ⟨g'', h, b, hp, hq⟩
    · exact Or.inl ⟨h1, h2⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      exact Or.inr ⟨h, rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨h, rfl, rfl⟩)
    · exact Quot.sound (Or.inl ⟨rfl, rfl⟩)
    · exact Quot.sound (Or.inr ⟨g', h, a, rfl, rfl⟩)

/-- Balanced product, inside the source's regime: for `ℤˣ` acting on `ℤ` by sign (all
discrete, the basepoint `0` fixed), `[-1, 1] = [1, -1]` and `[1, 1] ≠ [1, -1]` in `ℤˣ ⋉_{ℤˣ} ℤ`. -/
theorem balancedProduct_units_int_zero :
    (Quot.mk _ (-1, 1) : (⊤ : Subgroup ℤˣ).BalancedProduct ℤ 0) = Quot.mk _ (1, -1) ∧
      (Quot.mk _ (1, 1) : (⊤ : Subgroup ℤˣ).BalancedProduct ℤ 0) ≠ Quot.mk _ (1, -1) := by
  have ha₀ : ∀ h : (⊤ : Subgroup ℤˣ), h • (0 : ℤ) = 0 := fun h => smul_zero h
  refine ⟨(OrthogonalGSpectrum.Sanity.balancedProduct_mk_eq_iff _ 0 ha₀ _ _ _ _).2
    (Or.inr ⟨⟨-1, trivial⟩, by simp, rfl⟩), fun he => ?_⟩
  rcases (OrthogonalGSpectrum.Sanity.balancedProduct_mk_eq_iff _ 0 ha₀ _ _ _ _).1 he with
    ⟨h1, -⟩ | ⟨h, hg, ha⟩
  · exact one_ne_zero h1
  · have h1 : (h : ℤˣ) = 1 := by simpa using hg.symm
    rw [Subgroup.smul_def, h1, one_smul] at ha
    exact absurd ha (by decide)

/-- Balanced product, at the edge of the source's regime (a basepoint that `H` moves): for
`ℤˣ` acting on `ℤ` by sign and based at `1`, `[1, 1] = [1, -1]` in `ℤˣ ⋉_{ℤˣ} ℤ` (the classes of
`1` and `-1` merge, unlike at the fixed basepoint `0`), while `[1, 2] ≠ [1, 1]`. -/
theorem balancedProduct_units_int_one :
    (Quot.mk _ (1, 1) : (⊤ : Subgroup ℤˣ).BalancedProduct ℤ 1) = Quot.mk _ (1, -1) ∧
      (Quot.mk _ (1, 2) : (⊤ : Subgroup ℤˣ).BalancedProduct ℤ 1) ≠ Quot.mk _ (1, 1) := by
  have hresp : ∀ p q : ℤˣ × ℤ, (⊤ : Subgroup ℤˣ).BalancedRel ℤ 1 p q →
      p.2.natAbs = q.2.natAbs := by
    rintro p q (⟨h1, h2⟩ | ⟨g, h, a, rfl, rfl⟩)
    · rw [h1, h2]
    · change a.natAbs = (((h : ℤˣ) : ℤ) * a).natAbs
      rw [Int.natAbs_mul, Int.units_natAbs, one_mul]
  have e1 : (Quot.mk _ (1, 1) : (⊤ : Subgroup ℤˣ).BalancedProduct ℤ 1) = Quot.mk _ (-1, 1) :=
    Quot.sound (Or.inl ⟨rfl, rfl⟩)
  have e2 : (Quot.mk _ (-1, 1) : (⊤ : Subgroup ℤˣ).BalancedProduct ℤ 1) = Quot.mk _ (1, -1) :=
    Quot.sound (Or.inr ⟨1, ⟨-1, trivial⟩, 1, by simp, rfl⟩)
  refine ⟨e1.trans e2, fun he => ?_⟩
  have hn := congrArg (Quot.lift (fun p : ℤˣ × ℤ => p.2.natAbs) hresp) he
  change (2 : ℤ).natAbs = (1 : ℤ).natAbs at hn
  exact absurd hn (by decide)

/-- Structure maps: on the sphere spectrum, `σ_{m,n} : Sᵐ ∧ Sⁿ → S^{m+n}` is
`v ∧ x ↦ (v, x)` (the opposite structure map gives `(x, v)`). -/
theorem structureMap_sphere {m n k : ℕ} (h : m + n = k) (v : Fin m → ℝ) (x : Fin n → ℝ) :
    OrthogonalSpectrum.blockStructureMap sphere m n k h (v : 𝕊 m) (x : 𝕊 n) =
      ((Fin.append v x ∘ Fin.cast h.symm : Fin k → ℝ) : 𝕊 k) := by
  subst h
  change OnePoint.map ((OrthogonalSpectrum.blockSwap m n (m + n) rfl :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ)).mulVec (sphereσ n m (m + n) (by omega) ↑x ↑v) = _
  simp only [sphereσ, elim_some, map_some]
  congr 1
  change Equiv.Perm.permMatrix ℝ _ *ᵥ _ = _
  rw [Matrix.permMatrix_mulVec]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [finAddFlip_apply_castAdd, finAddFlip_apply_natAdd, Fin.cast_cast]

/-- For `m = 0` the block swap is the identity of `O(n)`. -/
theorem blockSwap_zero (n : ℕ) (h : 0 + n = n) : OrthogonalSpectrum.blockSwap 0 n n h = 1 := by
  apply Subtype.ext
  change Equiv.Perm.permMatrix ℝ _ = 1
  convert Matrix.permMatrix_one (n := Fin n) (R := ℝ)
  refine Equiv.ext fun i => ?_
  have hi : (finCongr h).symm i = Fin.natAdd 0 i := Fin.ext (by simp)
  simp only [Equiv.trans_apply, hi, finAddFlip_apply_natAdd]
  exact Fin.ext (by simp)

/-- Structure maps, degenerate case `m = 0`: `σ_{0,n}(0 ∧ x) = x` (`S⁰ ∧ X n = X n`). -/
theorem structureMap_zero (X : OrthogonalSpectrum.{u}) (n : ℕ) (h : 0 + n = n) (v : Fin 0 → ℝ)
    (x : X.X n) : OrthogonalSpectrum.blockStructureMap X 0 n n h (v : 𝕊 0) x = x := by
  rw [Subsingleton.elim v 0, OrthogonalSpectrum.blockStructureMap, blockSwap_zero, X.act_one]
  exact X.σ_zero n x

/-- `Fin.append` by coordinates. -/
theorem append_apply_val {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) (i : Fin (p + q)) :
    Fin.append a b i = if h : (i : ℕ) < p then a ⟨i, h⟩ else b ⟨i - p, by omega⟩ := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [j.2]
  · simp [show ¬ (p + (j : ℕ) < p) by omega]

/-- Coordinatized description, characterisation: for the spheres with `σ₁(t ∧ x) = (t, x)`, the
iterate `Sᵐ ∧ Sⁿ → S^{m+n}` is `w ∧ x ↦ (w, x)` (the first coordinate is applied last). -/
theorem sphere_iterate : ∀ (m n k : ℕ) (h : m + n = k) (w : Fin m → ℝ) (x : Fin n → ℝ),
    OrthogonalSpectrum.iterateStructureMap (X := fun n => 𝕊 n) (fun _ => ∞)
      (fun n k h t y => sphereσ 1 n k h t y) m n k h (w : 𝕊 m) (x : 𝕊 n) =
      ((Fin.append w x ∘ Fin.cast h.symm : Fin k → ℝ) : 𝕊 k)
  | 0, n, k, h, w, x => by
    have hc : ∀ {a b : ℕ} (e : a = b) (y : Fin a → ℝ), cast (congrArg (fun n => 𝕊 n) e)
        (y : 𝕊 a) = ((y ∘ Fin.cast e.symm : Fin b → ℝ) : 𝕊 b) := by
      intro a b e y
      subst e
      rfl
    simp only [OrthogonalSpectrum.iterateStructureMap, elim_some]
    rw [hc (by omega)]
    congr 1
    funext i
    simp only [Function.comp_apply, append_apply_val, Fin.val_cast]
    split_ifs <;> first | omega | congr 1
  | m + 1, n, k, h, w, x => by
    simp only [OrthogonalSpectrum.iterateStructureMap, elim_some]
    rw [sphere_iterate m n (m + n) rfl]
    simp only [sphereσ, elim_some]
    congr 1
    funext i
    simp only [Function.comp_apply, append_apply_val, Fin.val_cast, Fin.tail]
    split_ifs <;> first | omega | (congr 1; ext; simp; omega)

/-- The sphere iterates send `v ∧ ∞` to `∞`. -/
theorem sphere_iterate_infty : ∀ (m n k : ℕ) (h : m + n = k) (v : 𝕊 m),
    OrthogonalSpectrum.iterateStructureMap (X := fun n => 𝕊 n) (fun _ => ∞)
      (fun n k h t y => sphereσ 1 n k h t y) m n k h v ∞ = ∞
  | 0, n, k, h, v => by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe w =>
      have hc : ∀ {a b : ℕ} (e : a = b), cast (congrArg (fun n => 𝕊 n) e) (∞ : 𝕊 a) = ∞ := by
        intro a b e
        subst e
        rfl
      exact hc (by omega)
  | m + 1, n, k, h, v => by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe w =>
      simp only [OrthogonalSpectrum.iterateStructureMap, elim_some]
      rw [sphere_iterate_infty m n (m + n) rfl]
      rfl

/-- Coordinatized description: the spheres `Sⁿ` (`O(n)` acting by matrices,
`σ₁(t ∧ x) = (t, x)`) satisfy the `O(m) × O(n)`-equivariance of the iterates. -/
theorem sphere_iterate_equivariant (m n k : ℕ) (h : m + n = k) (A : O(m)) (B : O(n)) (C : O(k))
    (hC : (C : Matrix (Fin k) (Fin k) ℝ) = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks A.1 0 0 B.1)) (v : 𝕊 m) (x : 𝕊 n) :
    OrthogonalSpectrum.iterateStructureMap (X := fun n => 𝕊 n) (fun _ => ∞)
        (fun n k h t y => sphereσ 1 n k h t y) m n k h
        (OnePoint.map (A : Matrix (Fin m) (Fin m) ℝ).mulVec v)
        (OnePoint.map (B : Matrix (Fin n) (Fin n) ℝ).mulVec x) =
      OnePoint.map (C : Matrix (Fin k) (Fin k) ℝ).mulVec
        (OrthogonalSpectrum.iterateStructureMap (X := fun n => 𝕊 n) (fun _ => ∞)
          (fun n k h t y => sphereσ 1 n k h t y) m n k h v x) := by
  induction x using OnePoint.rec with
  | infty => rw [map_infty, sphere_iterate_infty, sphere_iterate_infty, map_infty]
  | coe y =>
    induction v using OnePoint.rec with
    | infty => cases m <;> rfl
    | coe w =>
      rw [map_some, map_some, sphere_iterate, sphere_iterate, map_some, hC, blockSum_mulVec]

/-- Model: the coordinatized sphere spectrum (Schwede, Global homotopy theory, Remark 3.1.6):
`X n = Sⁿ = (ℝⁿ)⁺` with `O(n)` acting by matrices and `σ₁(t ∧ x) = (t, x)`. -/
noncomputable def coordinatizedSphere : OrthogonalSpectrum.Coordinatized.{0} where
  X n := 𝕊 n
  base _ := ∞
  act n A := OnePoint.map (A : Matrix (Fin n) (Fin n) ℝ).mulVec
  σ₁ n k h t y := sphereσ 1 n k h t y
  act_one := sphere.act_one
  act_mul := sphere.act_mul
  act_base := sphere.act_base
  continuous_act := sphere.continuous_act
  continuous_σ₁ n k h := continuous_sphereσ 1 n k h
  σ₁_base _ _ _ _ := rfl
  σ₁_infty n k h x := by induction x using OnePoint.rec <;> rfl
  iterate_equivariant := sphere_iterate_equivariant

/-- `A ⊕ () = A` (the block sum over `ℝ¹ ⊕ ℝ⁰ = ℝ¹`). -/
theorem blockSum_one_zero (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 0) (Fin 0) ℝ) :
    A = Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.add_zero 1)))
      (finSumFinEquiv.trans (finCongr (Nat.add_zero 1))) (Matrix.fromBlocks A 0 0 B) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  generalize (finSumFinEquiv.trans (finCongr (Nat.add_zero 1))).symm i = a
  generalize (finSumFinEquiv.trans (finCongr (Nat.add_zero 1))).symm j = b
  rcases a with a | a
  · rcases b with b | b
    · rw [Matrix.fromBlocks_apply₁₁, Subsingleton.elim i a, Subsingleton.elim j b]
    · exact b.elim0
  · exact a.elim0

/-- Coordinatized description, non-instance: if `O(1)` acts trivially on `X 1`, no
`σ₁(-, x) : S¹ → X 1` is injective (equivariance of `σ₁` under `-1 ∈ O(1)` forces
`σ₁(-t, x) = σ₁(t, x)`), so the spheres with trivial actions are not coordinatized spectra. -/
theorem coordinatized_not_injective_of_trivial (X : OrthogonalSpectrum.Coordinatized.{u})
    (htriv : ∀ A x, X.act 1 A x = x) (x : X.X 0) :
    ¬ Function.Injective fun t => X.σ₁ 0 1 rfl t x := by
  intro hinj
  have hneg : (-1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ O(1) := by
    rw [Matrix.mem_unitaryGroup_iff]
    simp
  have he := X.iterate_equivariant 1 0 1 rfl ⟨-1, hneg⟩ 1 ⟨-1, hneg⟩ (blockSum_one_zero _ _)
    ((fun _ => 1 : Fin 1 → ℝ) : 𝕊 1) x
  rw [X.act_one, htriv] at he
  simp only [OrthogonalSpectrum.iterateStructureMap, map_some, elim_some] at he
  have h2 := congrFun (OnePoint.coe_injective (@hinj _ _ he)) 0
  norm_num [Matrix.mulVec, dotProduct] at h2

/-- Orthogonal `G`-spectra: every orthogonal spectrum with the trivial `G`-action (e.g. the
sphere spectrum, `S(V) = S^V`) is an orthogonal `G`-spectrum. -/
theorem exists_trivial (G : Type) [Group G] [TopologicalSpace G] (Y : OrthogonalSpectrum.{u}) :
    ∃ X : OrthogonalGSpectrum.{u} G, X.obj.V = Y ∧ ∀ g n x, (X.obj.ρ g).f n x = x :=
  ⟨⟨Action.trivial G Y, fun _ => continuous_snd⟩, rfl, fun _ _ _ => rfl⟩

/-- Orthogonal `G`-spectra, characterisation: the orbit maps `g ↦ g · x` are continuous. -/
theorem continuous_orbit {G : Type} [Group G] [TopologicalSpace G]
    (X : OrthogonalGSpectrum.{u} G) (n : ℕ) (x : X.obj.V.X n) :
    Continuous fun g : G => (X.obj.ρ g).f n x :=
  (X.property n).comp (continuous_id.prodMk continuous_const)

/-- Orthogonal `G`-spectra, trivial group: for `G = 1` the action is the identity (so `GSp` is
the category of orthogonal spectra). -/
theorem trivialGroup_act (X : OrthogonalGSpectrum.{u} Unit) (g : Unit) (n : ℕ)
    (x : X.obj.V.X n) : (X.obj.ρ g).f n x = x := by
  rw [show g = 1 from rfl, map_one]
  rfl

/-- Stabilization (bijective case `m = 0`): `C_* f = X(C) ∘ f ∘ C⁻¹`, the `C`-conjugate
of `f`. -/
theorem stabilization_zero (X : OrthogonalSpectrum.{u}) {n : ℕ} (C : O(n)) (f : 𝕊 n → X.X n)
    (u : Fin n → ℝ) : OrthogonalSpectrum.stabilization X (Nat.zero_add n) C f (u : 𝕊 n) =
      X.act n C (f ((((C⁻¹ : O(n)) : Matrix (Fin n) (Fin n) ℝ) *ᵥ u : Fin n → ℝ) : 𝕊 n)) := by
  simp only [OrthogonalSpectrum.stabilization, elim_some]
  rw [structureMap_zero]
  exact congrArg (fun y : Fin n → ℝ => X.act n C (f (y : 𝕊 n)))
    (funext fun j => congrArg _ (Fin.ext (by simp)))

/-- Stabilization, sphere spectrum: along `C = 1` (`ι₂ : ℝⁿ → ℝᵐ ⊕ ℝⁿ`) the identity of `Sⁿ`
stabilizes to the identity of `Sᵏ`. -/
theorem stabilization_sphere_id {m n k : ℕ} (h : m + n = k) (w : 𝕊 k) :
    OrthogonalSpectrum.stabilization sphere h 1 id w = w := by
  induction w using OnePoint.rec with
  | infty => rfl
  | coe u =>
    subst h
    simp only [OrthogonalSpectrum.stabilization, elim_some, id_eq, inv_one, OneMemClass.coe_one,
      Matrix.one_mulVec, Fin.cast_eq_self, structureMap_sphere, Fin.append_castAdd_natAdd,
      Fin.cast_refl, Function.comp_id]
    exact sphere.act_one _ _

section PiZero
variable {G : Type} [Group G] [TopologicalSpace G] (U : Type) [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] (ρU : G →* (U ≃ₗᵢ[ℝ] U))

/-- `X(ρ)`, characterisation: the diagonal action is an action (the external and internal
actions commute). -/
theorem diagonalAct_mul (X : OrthogonalGSpectrum.{u} G) {n : ℕ} (ρ : G →* O(n)) (g g' : G)
    (x : X.obj.V.X n) : X.diagonalAct ρ (g * g') x = X.diagonalAct ρ g (X.diagonalAct ρ g' x) := by
  simp only [OrthogonalGSpectrum.diagonalAct, map_mul, X.obj.V.act_mul]
  rw [MatrixGroupSpectrum.Hom.f_act (X.obj.ρ g)]
  rfl

/-- `X(ρ)`, degenerate case: at the trivial representation the diagonal action is the external
action. -/
theorem diagonalAct_one (X : OrthogonalGSpectrum.{u} G) {n : ℕ} (g : G) (x : X.obj.V.X n) :
    X.diagonalAct (1 : G →* O(n)) g x = (X.obj.ρ g).f n x := by
  simp only [OrthogonalGSpectrum.diagonalAct, MonoidHom.one_apply, X.obj.V.act_one]

/-- The zero subrepresentation of `U` with its empty frame. -/
abbrev zeroFrame : OrthogonalGSpectrum.Frame U ρU where
  n := 0
  v := Fin.elim0
  orthonormal := ⟨fun i => i.elim0, by intro i; exact i.elim0⟩
  ρ := 1
  frame_equivariant g y := by simp

/-- `π₀^G`, degenerate case: if every `X n` is a point, `π₀^G(X)` has at most one element (every
class is stabilized from `V = 0`). -/
theorem stableHomotopyGroupZero_subsingleton (X : OrthogonalGSpectrum.{u} G)
    (hX : ∀ n, Subsingleton (X.obj.V.X n)) : Subsingleton (X.stableHomotopyGroupZero U ρU) := by
  let f₀ : OrthogonalGSpectrum.GMap X (zeroFrame U ρU).ρ :=
    ⟨fun _ => X.obj.V.base 0, continuous_const, rfl, fun _ _ => Subsingleton.elim _ _⟩
  have key : ∀ p : Σ F : OrthogonalGSpectrum.Frame U ρU, OrthogonalGSpectrum.GMap X F.ρ,
      (Quot.mk _ ⟨zeroFrame U ρU, f₀⟩ : X.stableHomotopyGroupZero U ρU) = Quot.mk _ p := by
    rintro ⟨F, f⟩
    refine Quot.sound (OrthogonalGSpectrum.StableRel.stabilization (zeroFrame U ρU) F F.n
      (Nat.add_zero F.n) 1 f₀ f (fun y => ?_) (funext fun _ => Subsingleton.elim _ _))
    have hz : Fin.append (0 : Fin F.n → ℝ) y ∘ Fin.cast (Nat.add_zero F.n).symm = 0 :=
      funext fun i => by simp [append_apply_val]
    rw [hz]
    simp
  exact ⟨fun a b => Quot.induction_on₂ a b fun p q => (key p).symm.trans (key q)⟩

/-- `π₀^G`, characterisation: `G`-homotopic `G`-maps at a frame have the same class. -/
theorem mk_eq_of_homotopic (X : OrthogonalGSpectrum.{u} G) (F : OrthogonalGSpectrum.Frame U ρU)
    (f f' : OrthogonalGSpectrum.GMap X F.ρ) (hf : f.Homotopic f') :
    (Quot.mk _ ⟨F, f⟩ : X.stableHomotopyGroupZero U ρU) = Quot.mk _ ⟨F, f'⟩ :=
  Quot.sound (.homotopy F f f' hf)

/-- `π₀^G`, characterisation: every generating step `(V, f) ∼ (W, f')` of the colimit has
`V ⊆ W` (the stabilizations run along inclusions in `s(U)`, by the frame condition `hC`). -/
theorem stableRel_span_le (X : OrthogonalGSpectrum.{u} G)
    {p q : Σ F : OrthogonalGSpectrum.Frame U ρU, OrthogonalGSpectrum.GMap X F.ρ}
    (hpq : OrthogonalGSpectrum.StableRel U ρU X p q) :
    Submodule.span ℝ (Set.range p.1.v) ≤ Submodule.span ℝ (Set.range q.1.v) := by
  cases hpq with
  | homotopy => exact le_rfl
  | stabilization F F' m h C f f' hC hf =>
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    have hi := hC (Pi.single i 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at hi
    rw [← hi]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end PiZero

/-- The sign representation of `ℤˣ = C₂` on the universe `U = ℝ`: `±1` acts by `x ↦ ±x`. -/
noncomputable def signIsometry : ℤˣ →* (ℝ ≃ₗᵢ[ℝ] ℝ) where
  toFun u := if u = 1 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      ext <;> simp [LinearIsometryEquiv.mul_def]

/-- The sign representation `σ : ℤˣ →* O(1)`, `±1 ↦ (±1)`. -/
noncomputable def signO1 : ℤˣ →* O(1) where
  toFun u := if u = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp

/-- Model: the sign representation `σ ⊂ U = ℝ` of `C₂ = ℤˣ`, framed by `v₀ = 1`, as an element
of `s(U)` (Schwede, Global homotopy theory, p. 232). -/
noncomputable def signFrame : OrthogonalGSpectrum.Frame ℝ signIsometry where
  n := 1
  v _ := 1
  orthonormal := by
    rw [orthonormal_iff_ite]
    intro i j
    simp [Subsingleton.elim i j]
  ρ := signO1
  frame_equivariant g y := by
    rcases Int.units_eq_one_or g with rfl | rfl <;>
      simp [signO1, signIsometry, Unitary.coe_neg, Matrix.neg_mulVec]

/-- The sphere spectrum with the trivial `ℤˣ`-action, an orthogonal `C₂`-spectrum. -/
noncomputable def trivialSphere : OrthogonalGSpectrum.{0} ℤˣ :=
  ⟨Action.trivial ℤˣ sphere, fun _ => continuous_snd⟩

/-- Model: the identity `S^σ → S(σ)` of the sign-representation sphere of `C₂ = ℤˣ`, a based
`C₂`-map into the sphere spectrum (representing the unit class in `π₀^{C₂}(𝕊)`; Schwede, Global
homotopy theory, p. 232). -/
noncomputable def signSphereGMap : OrthogonalGSpectrum.GMap trivialSphere signO1 where
  toFun := id
  continuous_toFun := continuous_id
  map_infty := rfl
  equivariant _ _ := rfl

/-- In `S⁰` the point `∞` is isolated. -/
theorem isClopen_infty_zero (n : ℕ) (hn : n = 0) : IsClopen ({∞} : Set (𝕊 n)) := by
  subst hn
  refine ⟨isClosed_infty, ?_⟩
  have : ({∞} : Set (𝕊 0)) = ((↑) '' (Set.univ : Set (Fin 0 → ℝ)))ᶜ := by
    ext x; induction x using OnePoint.rec <;> simp
  rw [this, isOpen_compl_image_coe]
  exact ⟨isClosed_univ, isCompact_univ⟩

/-- A path in `S⁰` starts at `∞` iff it ends at `∞`. -/
theorem path_infty_iff (n : ℕ) (hn : n = 0) (c : unitInterval → 𝕊 n) (hc : Continuous c) :
    c 0 = ∞ ↔ c 1 = ∞ := by
  rcases isClopen_iff.1 ((isClopen_infty_zero n hn).preimage hc) with h | h
  · have h0 : (0 : unitInterval) ∉ c ⁻¹' {∞} := h ▸ Set.notMem_empty _
    have h1 : (1 : unitInterval) ∉ c ⁻¹' {∞} := h ▸ Set.notMem_empty _
    exact ⟨fun h' => absurd h' h0, fun h' => absurd h' h1⟩
  · have h0 : (0 : unitInterval) ∈ c ⁻¹' {∞} := h ▸ Set.mem_univ _
    have h1 : (1 : unitInterval) ∈ c ⁻¹' {∞} := h ▸ Set.mem_univ _
    exact ⟨fun _ => h1, fun _ => h0⟩

/-- On the sphere spectrum, `C_* g` sends `0` to `∞` iff `g` does. -/
theorem sphere_stabilization_zero_eq_infty {m n k : ℕ} (h : m + n = k) (C : O(k))
    (g : 𝕊 n → 𝕊 n) :
    OrthogonalSpectrum.stabilization sphere h C g ((0 : Fin k → ℝ) : 𝕊 k) = ∞ ↔
      g ((0 : Fin n → ℝ) : 𝕊 n) = ∞ := by
  simp only [OrthogonalSpectrum.stabilization, elim_some, Matrix.mulVec_zero]
  rw [show (fun j => (0 : Fin k → ℝ) (Fin.cast h (Fin.natAdd m j))) = (0 : Fin n → ℝ) from rfl]
  generalize g ((0 : Fin n → ℝ) : 𝕊 n) = y
  induction y using OnePoint.rec with
  | infty => exact iff_of_true rfl rfl
  | coe y => exact iff_of_false (by
      simp [OrthogonalSpectrum.blockStructureMap, sphere, sphereσ]) (coe_ne_infty y)

/-- Every frame of the zero universe is empty. -/
theorem frame_n_eq_zero {G : Type} [Group G]
    (ρU : G →* (EuclideanSpace ℝ (Fin 0) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0)))
    (F : OrthogonalGSpectrum.Frame (EuclideanSpace ℝ (Fin 0)) ρU) : F.n = 0 := by
  simpa using F.orthonormal.linearIndependent.fintype_card_le_finrank

/-- `π₀^G`, non-collapse: at the zero universe `U = 0` (every `V ∈ s(U)` is `0`),
`π₀^{C₂}` of the sphere spectrum is `π₀` of the two-point space `S⁰`, so not a point. The
invariant `f(0) = ∞` is kept by `G`-homotopy (`S⁰` is discrete) and by stabilization. -/
theorem stableHomotopyGroupZero_trivialSphere_not_subsingleton :
    ¬ Subsingleton (trivialSphere.stableHomotopyGroupZero (EuclideanSpace ℝ (Fin 0)) 1) := by
  let E := EuclideanSpace ℝ (Fin 0)
  let inv : (Σ F : OrthogonalGSpectrum.Frame E 1, OrthogonalGSpectrum.GMap trivialSphere F.ρ) →
      Prop := fun p => p.2.toFun ((0 : Fin p.1.n → ℝ) : 𝕊 p.1.n) = ∞
  have hresp : ∀ p q, OrthogonalGSpectrum.StableRel E 1 trivialSphere p q → inv p = inv q := by
    intro p q hpq
    apply propext
    cases hpq with
    | homotopy F f f' hf =>
      obtain ⟨H, hH, -, -, h0, h1⟩ := hf
      have := path_infty_iff F.n (frame_n_eq_zero 1 F)
        (fun t => H (t, ((0 : Fin F.n → ℝ) : 𝕊 F.n)))
        (hH.comp (continuous_id.prodMk continuous_const))
      simp only [h0, h1] at this
      exact this
    | stabilization F F' m h C f f' hC hf =>
      change _ ↔ f'.toFun _ = ∞
      rw [hf]
      exact (sphere_stabilization_zero_eq_infty h C f.toFun).symm
  let f₀ : OrthogonalGSpectrum.GMap trivialSphere (zeroFrame E 1).ρ :=
    ⟨fun _ => ∞, continuous_const, rfl, fun _ _ => rfl⟩
  let f₁ : OrthogonalGSpectrum.GMap trivialSphere (zeroFrame E 1).ρ :=
    ⟨id, continuous_id, rfl, fun _ _ => rfl⟩
  intro hs
  have he := congrArg (Quot.lift inv hresp)
    (hs.elim (Quot.mk _ ⟨zeroFrame E 1, f₀⟩) (Quot.mk _ ⟨zeroFrame E 1, f₁⟩))
  change (∞ = ∞) = (((0 : Fin 0 → ℝ) : 𝕊 0) = ∞) at he
  exact coe_ne_infty _ (he ▸ rfl)

/-- Block swap: `τ : ℝ² ⊕ ℝ¹ ≅ ℝ¹ ⊕ ℝ²` sends `(x₁, x₂, v)` to `(v, x₁, x₂)`. Catches the
swap in the wrong direction (the inverse permutation gives `(x₂, v, x₁)`).
Catalogue: ht-con-structure-map-of-a-spectrum. -/
theorem blockSwap_one_two_mulVec :
    ((OrthogonalSpectrum.blockSwap 1 2 3 rfl : Matrix.orthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, 2, 3] = ![3, 1, 2] := by
  change Equiv.Perm.permMatrix ℝ _ *ᵥ _ = _
  rw [Matrix.permMatrix_mulVec]
  funext i
  fin_cases i <;> rfl

/-- Structure maps, characterisation: `σ_{1,1}(v ∧ x) = τ · σ^op(x ∧ v)` for every orthogonal
spectrum, `τ` the coordinate swap of `ℝ²`. Catches the opposite structure map read as `σ`.
Catalogue: ht-con-structure-map-of-a-spectrum. -/
theorem structureMap_one_one (X : OrthogonalSpectrum.{u}) (v : OnePoint (Fin 1 → ℝ))
    (x : X.X 1) (C : Matrix.orthogonalGroup (Fin 2) ℝ)
    (hC : (C : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; 1, 0]) :
    OrthogonalSpectrum.blockStructureMap X 1 1 2 rfl v x = X.act 2 C (X.σ 1 1 2 rfl x v) := by
  have hs : OrthogonalSpectrum.blockSwap 1 1 2 rfl = C := by
    refine Subtype.ext ?_
    rw [hC]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [OrthogonalSpectrum.blockStructureMap, hs]

/-- Coordinatized description: for the spheres with `σ₁(t ∧ y) = (t, y)`, the iterate
`S² ∧ S⁰ → S²` sends `(1, 2) ∧ 0` to `(1, 2)`. Catches the coordinates applied in the reversed
order (which gives `(2, 1)`).
Catalogue: ht-def-coordinatized-description-of-an-orthogonal-spectrum. -/
theorem iterateStructureMap_two :
    OrthogonalSpectrum.iterateStructureMap (X := fun n => OnePoint (Fin n → ℝ)) (fun _ => ∞)
      (fun _ k h t y => y.elim ∞ fun b => t.elim ∞ fun a =>
        ((Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ) : OnePoint (Fin k → ℝ)))
      2 0 2 rfl ((![1, 2] : Fin 2 → ℝ) : OnePoint (Fin 2 → ℝ))
      ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) =
      ((![1, 2] : Fin 2 → ℝ) : OnePoint (Fin 2 → ℝ)) := by
  simp only [OrthogonalSpectrum.iterateStructureMap, elim_some, cast_eq]
  congr 1
  funext i
  fin_cases i <;> rfl

end OrthogonalGSpectrum.Sanity
