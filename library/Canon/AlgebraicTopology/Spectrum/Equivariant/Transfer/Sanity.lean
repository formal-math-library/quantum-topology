import Canon.AlgebraicTopology.Spectrum.Equivariant.Transfer
import Canon.AlgebraicTopology.Spectrum.LMS.Universe.Sanity
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.Algebra.Module.PUnit
import Mathlib.Analysis.InnerProductSpace.l2Space

open CategoryTheory OnePoint Filter Topology
open scoped Matrix InnerProductSpace

universe u

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
local notation "𝕊" n:max => OnePoint (Fin n → ℝ)

namespace Transfer.Sanity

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

/-- The sphere spectrum `Sₙ = (ℝⁿ)⁺`, `O(n)` acting by matrices. -/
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

/-- The sign representation of `ℤˣ = C₂` on the universe `U = ℝ`: `±1` acts by `x ↦ ±x`. -/
noncomputable def signIsometry : ℤˣ →* (ℝ ≃ₗᵢ[ℝ] ℝ) where
  toFun u := if u = 1 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      ext <;> simp [LinearIsometryEquiv.mul_def]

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

/-- `-1 ≠ 1` in `ℤˣ`. -/
theorem neg_one_ne_one_units : (-1 : ℤˣ) ≠ 1 := by decide

/-- `G`-maps with the same underlying map are equal. -/
theorem gmap_ext {G : Type} [Group G] [TopologicalSpace G] {X : OrthogonalGSpectrum.{0} G} {n : ℕ}
    {ρ : G →* O(n)} {f g : OrthogonalGSpectrum.GMap X ρ} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

/-- Every frame of the zero universe is empty. -/
theorem frame_n_eq_zero {G : Type} [Group G] [TopologicalSpace G]
    (ρU : G →* (EuclideanSpace ℝ (Fin 0) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0)))
    (F : OrthogonalGSpectrum.Frame (EuclideanSpace ℝ (Fin 0)) ρU) : F.n = 0 := by
  simpa using F.orthonormal.linearIndependent.fintype_card_le_finrank

/-- Morphisms of orthogonal spectra with the same levelwise maps are equal. -/
theorem hom_ext {X Y : OrthogonalSpectrum.{0}} {f g : MatrixGroupSpectrum.Hom X Y} (h : f.f = g.f) :
    f = g := by
  cases f; cases g; cases h; rfl

/-- For a finite discrete `Y` and Hausdorff level `n`, `Sⁿ × Y₊ → X n`,
`(w, y) ↦ σ(u y, w)`, `(w, +) ↦ ∗`, is a quotient map once it is onto. -/
theorem isQuotientMap_level {Y : Type} [TopologicalSpace Y] [DiscreteTopology Y] [Finite Y]
    (X : OrthogonalSpectrum.{0}) (u : C(Y, X.X 0)) (n : ℕ) [T2Space (X.X n)]
    (hs : Function.Surjective fun p : Option (Y × (Fin n → ℝ)) =>
      p.elim (X.base n) fun q => X.σ 0 n n (zero_add n) (u q.1) q.2) :
    IsQuotientMap fun p : 𝕊 n × (Y ⊕ Unit) =>
      Sum.elim (fun y => X.σ 0 n n (zero_add n) (u y) p.1) (fun _ => X.base n) p.2 := by
  have hc : Continuous fun p : 𝕊 n × (Y ⊕ Unit) =>
      Sum.elim (fun y => X.σ 0 n n (zero_add n) (u y) p.1) (fun _ => X.base n) p.2 := by
    refine continuous_prod_of_discrete_right.2 fun s => ?_
    rcases s with y | _
    · exact (X.continuous_σ 0 n n (zero_add n)).comp (continuous_const.prodMk continuous_id)
    · exact continuous_const
  refine hc.isClosedMap.isQuotientMap hc fun z => ?_
  obtain ⟨p, rfl⟩ := hs z
  rcases p with _ | ⟨y, a⟩
  · exact ⟨(∞, Sum.inr ()), rfl⟩
  · exact ⟨((a : 𝕊 n), Sum.inl y), rfl⟩

/-- `(w, ∗) ↦ σ(0, w)` is a bijection `ℝⁿ ⊔ {∗} ≅ Sⁿ` on the sphere spectrum. -/
theorem sphere_level_bijective (n : ℕ) :
    Function.Bijective fun p : Option (Unit × (Fin n → ℝ)) =>
      p.elim (sphere.base n) fun q => sphere.σ 0 n n (zero_add n) ((0 : Fin 0 → ℝ) : 𝕊 0) q.2 := by
  have hσ : ∀ w : Fin n → ℝ, sphere.σ 0 n n (zero_add n) ((0 : Fin 0 → ℝ) : 𝕊 0)
      (w : 𝕊 n) = (w : 𝕊 n) := fun w =>
    congrArg ((↑) : (Fin n → ℝ) → 𝕊 n) (funext fun i => by
      rw [Fin.append_left_nil _ _ rfl]
      rfl)
  refine ⟨fun p q h => ?_, fun y => ?_⟩
  · rcases p with _ | ⟨⟨⟩, w⟩ <;> rcases q with _ | ⟨⟨⟩, w'⟩
    · rfl
    · exact absurd ((hσ w').symm.trans h.symm) (coe_ne_infty w')
    · exact absurd ((hσ w).symm.trans h) (coe_ne_infty w)
    · exact congrArg (fun v => Option.some ((), v))
        (coe_injective ((hσ w).symm.trans (h.trans (hσ w'))))
  · induction y using OnePoint.rec with
    | infty => exact ⟨none, rfl⟩
    | coe w => exact ⟨Option.some ((), w), hσ w⟩

/-- Concatenation `(Y × ℝⁿ)⁺ × Sᵐ → (Y × ℝᵏ)⁺`, `∞` if either argument is `∞`. -/
noncomputable def plusσ (Y : Type) (n m k : ℕ) (h : n + m = k)
    (x : OnePoint (Y × (Fin n → ℝ))) (v : 𝕊 m) : OnePoint (Y × (Fin k → ℝ)) :=
  v.elim ∞ fun b => x.elim ∞ fun q =>
    OnePoint.some (q.1, (Fin.append q.2 b ∘ Fin.cast h.symm : Fin k → ℝ))

/-- Concatenation `(Y × ℝⁿ)⁺ × Sᵐ → (Y × ℝᵏ)⁺` is continuous. -/
theorem continuous_plusσ (Y : Type) [TopologicalSpace Y] [DiscreteTopology Y] (n m k : ℕ)
    (h : n + m = k) :
    Continuous fun p : OnePoint (Y × (Fin n → ℝ)) × 𝕊 m => plusσ Y n m k h p.1 p.2 := by
  have hcat : Continuous fun q : (Fin m → ℝ) × (Y × (Fin n → ℝ)) =>
      ((q.2.1, (Fin.append q.2.2 q.1 ∘ Fin.cast h.symm : Fin k → ℝ)) : Y × (Fin k → ℝ)) := by
    refine (continuous_fst.comp continuous_snd).prodMk ?_
    subst h
    refine continuous_pi fun i => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Function.comp_apply, Fin.cast_eq_self, Fin.append_left]; fun_prop
    · simp only [Function.comp_apply, Fin.cast_eq_self, Fin.append_right]; fun_prop
  have hin : Continuous fun q : (Fin m → ℝ) × OnePoint (Y × (Fin n → ℝ)) =>
      q.2.elim ∞ fun a : Y × (Fin n → ℝ) =>
        OnePoint.some (a.1, (Fin.append a.2 q.1 ∘ Fin.cast h.symm : Fin k → ℝ)) := by
    refine continuous_elim_infty (fun (b : Fin m → ℝ) (a : Y × (Fin n → ℝ)) =>
      OnePoint.some (a.1, (Fin.append a.2 b ∘ Fin.cast h.symm : Fin k → ℝ)))
      (continuous_coe.comp hcat) fun b₀ t _ ht => ?_
    obtain ⟨r, hr⟩ := exists_ball_of_compact (ht.image continuous_snd)
    refine ⟨_, univ_mem, (Prod.fst '' t) ×ˢ Metric.closedBall 0 r,
      (ht.image continuous_fst).prod (isCompact_closedBall _ _), fun b _ a hat => ?_⟩
    obtain ⟨w, hw, hwe⟩ := hat
    rw [coe_injective.eq_iff] at hwe
    subst hwe
    refine ⟨⟨_, hw, rfl⟩, ?_⟩
    simpa using (norm_append_le h a.2 b).1.trans (hr _ ⟨_, hw, rfl⟩)
  refine continuous_elim_infty (fun (x : OnePoint (Y × (Fin n → ℝ))) (b : Fin m → ℝ) =>
    x.elim ∞ fun a : Y × (Fin n → ℝ) =>
      OnePoint.some (a.1, (Fin.append a.2 b ∘ Fin.cast h.symm : Fin k → ℝ)))
    (hin.comp continuous_swap) fun x₀ t _ ht => ?_
  obtain ⟨r, hr⟩ := exists_ball_of_compact (ht.image continuous_snd)
  refine ⟨_, univ_mem, Metric.closedBall 0 r, isCompact_closedBall _ _, fun x _ b hbt => ?_⟩
  induction x using OnePoint.rec with
  | infty => simp at hbt
  | coe a =>
    obtain ⟨w, hw, hwe⟩ := hbt
    rw [elim_some, coe_injective.eq_iff] at hwe
    subst hwe
    simpa using (norm_append_le h a.2 b).2.trans (hr _ ⟨_, hw, rfl⟩)

/-- `Σ^∞_+ Y` for a discrete `Y`: level `n` is `(Y × ℝⁿ)⁺ = Sⁿ ∧ Y₊` (for finite `Y`), `O(n)`
acting on `ℝⁿ`, `σ` by concatenation. -/
noncomputable def plusSphere (Y : Type) [TopologicalSpace Y] [DiscreteTopology Y] :
    OrthogonalSpectrum.{0} where
  X n := OnePoint (Y × (Fin n → ℝ))
  base _ := ∞
  act n A := OnePoint.map (Prod.map id (A : Matrix (Fin n) (Fin n) ℝ).mulVec)
  σ := plusσ Y
  act_one n x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe a => exact congrArg OnePoint.some (Prod.ext rfl (Matrix.one_mulVec a.2))
  act_mul n A B x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe a =>
      exact congrArg OnePoint.some (Prod.ext rfl (Matrix.mulVec_mulVec a.2
        (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)).symm)
  act_base _ _ := rfl
  continuous_act n := by
    have : (fun p : O(n) × OnePoint (Y × (Fin n → ℝ)) =>
        OnePoint.map (Prod.map id (p.1 : Matrix (Fin n) (Fin n) ℝ).mulVec) p.2) =
        fun p => p.2.elim ∞ fun a =>
          OnePoint.some (a.1, (p.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ a.2) := by
      funext ⟨A, x⟩; induction x using OnePoint.rec <;> rfl
    rw [this]
    refine continuous_elim_infty (fun (A : O(n)) (a : Y × (Fin n → ℝ)) =>
      OnePoint.some (a.1, (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ a.2))
      (continuous_coe.comp ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
          (continuous_snd.comp continuous_snd)))) fun A₀ t _ ht => ?_
    obtain ⟨r, hr⟩ := exists_ball_of_compact (ht.image continuous_snd)
    refine ⟨_, univ_mem, (Prod.fst '' t) ×ˢ Metric.closedBall 0 (n * r),
      (ht.image continuous_fst).prod (isCompact_closedBall _ _), fun A _ a hat => ?_⟩
    obtain ⟨w, hw, hwe⟩ := hat
    rw [coe_injective.eq_iff] at hwe
    subst hwe
    refine ⟨⟨_, hw, rfl⟩, ?_⟩
    have := norm_le_of_orthogonal A.2 a.2
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact this.trans (mul_le_mul_of_nonneg_left (hr _ ⟨_, hw, rfl⟩) (by positivity))
  continuous_σ n m k h := continuous_plusσ Y n m k h
  σ_base n m k h v := by induction v using OnePoint.rec <;> rfl
  σ_infty _ _ _ _ _ := rfl
  σ_zero n x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe a =>
      obtain ⟨y, a⟩ := a
      simp only [plusσ, elim_some]
      congr 2
      rw [Fin.append_right_nil _ _ rfl]
      rfl
  σ_assoc n m p k l h₁ h₂ x a b := by
    subst h₁ h₂
    induction x using OnePoint.rec with
    | infty => rfl
    | coe c =>
      obtain ⟨y, c⟩ := c
      simp only [plusσ, elim_some]
      congr 2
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
        obtain ⟨y, a⟩ := a
        simp only [plusσ, map_some, elim_some, Prod.map_apply, id_eq]
        rw [hC, blockSum_mulVec]

/-- `(y, w) ↦ σ((y, 0), w)` is a bijection `Y × ℝⁿ ⊔ {∗} ≅ (Y × ℝⁿ)⁺`. -/
theorem plus_level_bijective (Y : Type) [TopologicalSpace Y] [DiscreteTopology Y] (n : ℕ) :
    Function.Bijective fun p : Option (Y × (Fin n → ℝ)) =>
      p.elim ((plusSphere Y).base n) fun q =>
        (plusSphere Y).σ 0 n n (zero_add n) (OnePoint.some (q.1, (0 : Fin 0 → ℝ))) q.2 := by
  have hσ : ∀ (y : Y) (w : Fin n → ℝ), (plusSphere Y).σ 0 n n (zero_add n)
      (OnePoint.some (y, (0 : Fin 0 → ℝ))) (w : 𝕊 n) = OnePoint.some (y, w) := fun y w =>
    congrArg OnePoint.some (Prod.ext rfl (funext fun i => by
      rw [Fin.append_left_nil _ _ rfl]
      rfl))
  refine ⟨fun p q h => ?_, fun z => ?_⟩
  · rcases p with _ | ⟨y, w⟩ <;> rcases q with _ | ⟨y', w'⟩
    · rfl
    · exact absurd ((hσ y' w').symm.trans h.symm) (coe_ne_infty _)
    · exact absurd ((hσ y w).symm.trans h) (coe_ne_infty _)
    · exact congrArg Option.some (coe_injective ((hσ y w).symm.trans (h.trans (hσ y' w'))))
  · induction z using OnePoint.rec with
    | infty => exact ⟨none, rfl⟩
    | coe q => exact ⟨Option.some q, hσ q.1 q.2⟩

/-- The homeomorphism `(y, a) ↦ (g • y, a)` of `Y × ℝⁿ`. -/
def plusHomeo {G Y : Type} [Group G] [TopologicalSpace Y] [DiscreteTopology Y] [MulAction G Y]
    (g : G) (n : ℕ) : Y × (Fin n → ℝ) ≃ₜ Y × (Fin n → ℝ) :=
  Homeomorph.prodCongr
    { toEquiv := MulAction.toPerm g
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology } (Homeomorph.refl _)

/-- `g ∈ G` acting on `Σ^∞_+ Y` through `Y`: `(y, a) ↦ (g • y, a)`. -/
noncomputable def plusAct {G Y : Type} [Group G] [TopologicalSpace Y] [DiscreteTopology Y]
    [MulAction G Y] (g : G) : plusSphere Y ⟶ plusSphere Y :=
  ⟨fun n => OnePoint.map (plusHomeo g n), fun n => (plusHomeo g n).onePointCongr.continuous,
    fun _ => rfl, fun n A x => by induction x using OnePoint.rec <;> rfl,
    fun n m k h x v => by
      induction v using OnePoint.rec with
      | infty => rfl
      | coe b => induction x using OnePoint.rec <;> rfl⟩

/-- `Σ^∞_+ Y` as an orthogonal `G`-spectrum, `G` (discrete) acting through `Y`. -/
noncomputable def plusGSpectrum (G Y : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [TopologicalSpace Y] [DiscreteTopology Y] [MulAction G Y] : OrthogonalGSpectrum.{0} G :=
  ⟨{ V := plusSphere Y
     ρ :=
      { toFun := plusAct
        map_one' := hom_ext (funext fun n => funext fun x => by
          induction x using OnePoint.rec with
          | infty => rfl
          | coe q => exact congrArg OnePoint.some (Prod.ext (one_smul G q.1) rfl))
        map_mul' := fun a b => hom_ext (funext fun n => funext fun x => by
          induction x using OnePoint.rec with
          | infty => rfl
          | coe q => exact congrArg OnePoint.some (Prod.ext (mul_smul a b q.1) rfl)) } },
    fun n => continuous_prod_of_discrete_left.2 fun g => (plusAct g).continuous_f n⟩

section Transfers

variable {G : Type} [Group G] [TopologicalSpace G]

/-- `res^G_H`: `h ∈ H` acts on `res^G_H X` as `h ∈ G` acts on `X`. Catches restriction along a
homomorphism other than `H ↪ G` (for instance along `1 : H →* G`).
Catalogue: ht-con-equivariant-transfer-map. -/
theorem restrict_obj_ρ (H : Subgroup G) (X : OrthogonalGSpectrum.{u} G) (h : H) :
    ((OrthogonalGSpectrum.restrict H).obj X).obj.ρ h = X.obj.ρ h := rfl

/-- `res^G_H`, agreement with Mathlib's `ObjectProperty.lift` of `Action.res`: after the inclusion
of continuous actions, `res^G_H` is `Action.res` along `H ↪ G`. Catches restriction along another
homomorphism. Catalogue: ht-con-equivariant-transfer-map. -/
theorem restrict_comp_ι (H : Subgroup G) :
    OrthogonalGSpectrum.restrict.{u} H ⋙ ObjectProperty.ι _ =
      ObjectProperty.ι _ ⋙ Action.res _ H.subtype := rfl

end Transfers

/-- The sphere spectrum with the trivial action of the trivial group. -/
noncomputable def pointSphere : OrthogonalGSpectrum.{0} Unit :=
  ⟨Action.trivial Unit sphere, fun _ => continuous_snd⟩

/-- `Σ^∞_+ ∗ = 𝕊`: the unit `∗ ↦ 0 ∈ S⁰`. Degenerate (trivial group, `Y` a point).
Construction: Schwede, Global homotopy theory, (3.3.12), printed p. 297, pdf p. 314. -/
noncomputable def pointSuspension :
    OrthogonalGSpectrum.SuspensionSpectrum.{0} (G := Unit) Unit where
  spectrum := pointSphere
  unit := ContinuousMap.const _ ((0 : Fin 0 → ℝ) : 𝕊 0)
  unit_smul _ _ := rfl
  level_bijective := sphere_level_bijective
  level_quotient n :=
    haveI : T2Space (sphere.X n) := inferInstanceAs (T2Space (OnePoint (Fin n → ℝ)))
    isQuotientMap_level sphere (ContinuousMap.const _ ((0 : Fin 0 → ℝ) : 𝕊 0)) n
      (sphere_level_bijective n).2

/-- The zero universe. -/
abbrev E0 : Type := EuclideanSpace ℝ (Fin 0)

/-- Representatives of `π₀^e(𝕊)` at `U = 0`. -/
abbrev Rep : Type :=
  Σ F : OrthogonalGSpectrum.Frame E0 (1 : Unit →* (E0 ≃ₗᵢ[ℝ] E0)),
    OrthogonalGSpectrum.GMap pointSphere F.ρ

/-- The point, fixed by the trivial group. -/
def pt : MulAction.fixedPoints Unit Unit := ⟨(), fun _ => rfl⟩

/-- The identity of `S⁰`, a based map into `𝕊(0)`. -/
noncomputable def idGMap : OrthogonalGSpectrum.GMap pointSphere (1 : Unit →* O(0)) :=
  ⟨id, continuous_id, rfl, fun _ _ => rfl⟩

/-- The constant map `S⁰ → ∗ ∈ 𝕊(0)`. -/
noncomputable def constGMap : OrthogonalGSpectrum.GMap pointSphere (1 : Unit →* O(0)) :=
  ⟨fun _ => ∞, continuous_const, rfl, fun _ _ => rfl⟩

/-- `S⁰ → X(0)` at a fixed point: it sends `0 ∈ S⁰` to the point (not to the basepoint `∞`).
Catalogue: ht-con-stabilization-map-h-from-pi0-of-fixed-points-to-the-0th-equi. -/
theorem ofFixed_apply :
    (OrthogonalGSpectrum.GMap.ofFixed pointSphere ((0 : Fin 0 → ℝ) : 𝕊 0) fun _ => rfl).toFun
      ((0 : Fin 0 → ℝ) : 𝕊 0) = ((0 : Fin 0 → ℝ) : 𝕊 0) := rfl

/-- `σ_H` on a component: the class of `S⁰ → S⁰ ∧ Y₊`, `0 ↦ 0 ∧ y`, at the zero frame. The path
`hab.somePath` enters only the well-definedness proof, so the value does not depend on it. Catches
a `σ_H` not given by `S⁰ ∧ y` (for example the constant map).
Catalogue: ht-con-stabilization-map-h-from-pi0-of-fixed-points-to-the-0th-equi. -/
theorem stabilizationMap_mk {G : Type} [Group G] [TopologicalSpace G] {Y : Type u}
    [TopologicalSpace Y] [MulAction G Y] (S : OrthogonalGSpectrum.SuspensionSpectrum.{u} (G := G) Y)
    (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] (ρU : G →* (U ≃ₗᵢ[ℝ] U))
    (y : MulAction.fixedPoints G Y) :
    S.stabilizationMap U ρU (ZerothHomotopy.mk y) =
      Quot.mk _ ⟨OrthogonalGSpectrum.Frame.zero U ρU, OrthogonalGSpectrum.GMap.ofFixed S.spectrum
        (S.unit y) fun g => (S.unit_smul g y).trans (congrArg S.unit (y.2 g))⟩ := rfl

/-- `σ_e`: for `H = e` and `Y = ∗` the unique component goes to the class of
the identity of `S⁰`. Catches the constant map.
Catalogue: ht-con-stabilization-map-h-from-pi0-of-fixed-points-to-the-0th-equi. -/
theorem stabilizationMap_point :
    pointSuspension.stabilizationMap E0 1 (ZerothHomotopy.mk pt) =
      Quot.mk _ ⟨OrthogonalGSpectrum.Frame.zero E0 1, idGMap⟩ := by
  change Quot.mk _ (⟨OrthogonalGSpectrum.Frame.zero E0 1, OrthogonalGSpectrum.GMap.ofFixed
    pointSphere ((0 : Fin 0 → ℝ) : 𝕊 0) fun _ => rfl⟩ : Rep) = _
  refine congrArg (fun f => Quot.mk (OrthogonalGSpectrum.StableRel E0 1 pointSphere)
    (⟨OrthogonalGSpectrum.Frame.zero E0 1, f⟩ : Rep)) (gmap_ext (funext fun w => ?_))
  induction w using OnePoint.rec with
  | infty => rfl
  | coe v => exact congrArg OnePoint.some (Subsingleton.elim (0 : Fin 0 → ℝ) v)

/-- `σ_e`, non-instance: the class of `[∗]` is not the class of the constant map (at `U = 0`,
`π₀^e(𝕊) = π₀(S⁰)`; the invariant `f(0) = ∞` is kept by homotopy and stabilization). Catches the
constant map: the statement above alone could hold in a quotient identifying everything.
Catalogue: ht-con-stabilization-map-h-from-pi0-of-fixed-points-to-the-0th-equi. -/
theorem stabilizationMap_point_ne_const :
    pointSuspension.stabilizationMap E0 1 (ZerothHomotopy.mk pt) ≠
      Quot.mk _ ⟨OrthogonalGSpectrum.Frame.zero E0 1, constGMap⟩ := by
  change Quot.mk _ (⟨OrthogonalGSpectrum.Frame.zero E0 1, OrthogonalGSpectrum.GMap.ofFixed
    pointSphere ((0 : Fin 0 → ℝ) : 𝕊 0) fun _ => rfl⟩ : Rep) ≠ _
  let inv : Rep → Prop :=
    fun p => p.2.toFun ((0 : Fin p.1.n → ℝ) : 𝕊 p.1.n) = ∞
  have hresp : ∀ p q, OrthogonalGSpectrum.StableRel E0 1 pointSphere p q → inv p = inv q := by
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
  intro he
  have h := congrArg (Quot.lift inv hresp) he
  change (((0 : Fin 0 → ℝ) : 𝕊 0) = ∞) = ((∞ : 𝕊 0) = ∞) at h
  exact coe_ne_infty _ (cast h.symm rfl)

/-- `Σ^∞_+ Y`: `S⁰ ∧ y` is never the basepoint of level `0`. Catches a structure without the level
law. Catalogue: ht-con-stabilization-map-h-from-pi0-of-fixed-points-to-the-0th-equi. -/
theorem unit_ne_base {G : Type} [Group G] [TopologicalSpace G] {Y : Type u} [TopologicalSpace Y]
    [MulAction G Y] (S : OrthogonalGSpectrum.SuspensionSpectrum.{u} (G := G) Y) (y : Y) :
    S.unit y ≠ S.spectrum.obj.V.base 0 := fun h =>
  Option.some_ne_none (y, (0 : Fin 0 → ℝ))
    ((S.level_bijective 0).1 (a₁ := Option.some (y, 0)) (a₂ := none)
      ((S.spectrum.obj.V.σ_zero 0 (S.unit y)).trans h))

/-- `Σ^∞_+ Y` (the quotient topology of `Sⁿ ∧ Y₊`): the basepoint of every level is closed. Fails
for the indiscrete topology on the levels, which satisfies every other law; catches a structure
without the topological law.
Catalogue: ht-con-stabilization-map-h-from-pi0-of-fixed-points-to-the-0th-equi. -/
theorem isClosed_base {G : Type} [Group G] [TopologicalSpace G] {Y : Type u} [TopologicalSpace Y]
    [MulAction G Y] (S : OrthogonalGSpectrum.SuspensionSpectrum.{u} (G := G) Y) (n : ℕ) :
    IsClosed ({S.spectrum.obj.V.base n} : Set (S.spectrum.obj.V.X n)) := by
  rw [← (S.level_quotient n).isClosed_preimage]
  convert (isClosed_univ.prod isClosed_range_inr).union
    (isClosed_infty.prod (isClosed_univ : IsClosed (Set.univ : Set (Y ⊕ Unit)))) using 1
  ext ⟨w, s⟩
  cases s with
  | inr _ => simp
  | inl y =>
    induction w using OnePoint.rec with
    | infty => simp [S.spectrum.obj.V.σ_infty]
    | coe a =>
      simp only [Set.mem_preimage, Sum.elim_inl, Set.mem_singleton_iff, Set.mem_union,
        Set.mem_prod, Set.mem_univ, true_and, Set.mem_range, reduceCtorEq, exists_false,
        and_true]
      exact iff_of_false (fun h => Option.some_ne_none (y, a)
        ((S.level_bijective n).1 (a₁ := Option.some (y, a)) (a₂ := none) h))
        (by simp)

/-- `Σ^∞_+ Y`: `y ↦ S⁰ ∧ y` is injective. Catches a structure without the level law, under
which the unit may collapse `Y`.
Catalogue: ht-con-stabilization-map-h-from-pi0-of-fixed-points-to-the-0th-equi. -/
theorem unit_injective {G : Type} [Group G] [TopologicalSpace G] {Y : Type u}
    [TopologicalSpace Y] [MulAction G Y]
    (S : OrthogonalGSpectrum.SuspensionSpectrum.{u} (G := G) Y) :
    Function.Injective S.unit := fun a b h =>
  (Prod.ext_iff.1 (Option.some_injective _ ((S.level_bijective 0).1
    (a₁ := Option.some (a, 0)) (a₂ := Option.some (b, 0))
    ((S.spectrum.obj.V.σ_zero 0 _).trans (h.trans (S.spectrum.obj.V.σ_zero 0 _).symm))))).1

/-- `Σ^∞_+ Y` (the action matters): `S⁰ ∧ y` is `G`-fixed in level `0` iff `y` is `G`-fixed in `Y`.
Catches a structure without the level law.
Catalogue: ht-con-stabilization-map-h-from-pi0-of-fixed-points-to-the-0th-equi. -/
theorem unit_fixed_iff {G : Type} [Group G] [TopologicalSpace G] {Y : Type u}
    [TopologicalSpace Y] [MulAction G Y] (S : OrthogonalGSpectrum.SuspensionSpectrum.{u} (G := G) Y)
    (y : Y) :
    (∀ g : G, (S.spectrum.obj.ρ g).f 0 (S.unit y) = S.unit y) ↔ ∀ g : G, g • y = y := by
  simp only [S.unit_smul, (unit_injective S).eq_iff]

/-- `Σ^∞_+ Y` for a finite discrete `G`-set `Y` (`G` discrete): levels `(Y × ℝⁿ)⁺ = Sⁿ ∧ Y₊`,
unit `y ↦ (y, 0) ∈ (Y × ℝ⁰)⁺ = S⁰ ∧ Y₊`. -/
noncomputable def plusSuspension (G Y : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [TopologicalSpace Y] [DiscreteTopology Y] [Finite Y] [MulAction G Y] :
    OrthogonalGSpectrum.SuspensionSpectrum.{0} (G := G) Y where
  spectrum := plusGSpectrum G Y
  unit := ⟨fun y => OnePoint.some (y, (0 : Fin 0 → ℝ)), continuous_of_discreteTopology⟩
  unit_smul _ _ := rfl
  level_bijective := plus_level_bijective Y
  level_quotient n :=
    haveI : T2Space ((plusSphere Y).X n) :=
      inferInstanceAs (T2Space (OnePoint (Y × (Fin n → ℝ))))
    isQuotientMap_level (plusSphere Y) ⟨fun y => OnePoint.some (y, (0 : Fin 0 → ℝ)),
      continuous_of_discreteTopology⟩ n (plus_level_bijective Y n).2

/-- `Σ^∞_+ (ℤˣ ⊔ {∗})` for `ℤˣ` acting on `ℤˣ` by multiplication and fixing `∗`: the suspension
spectrum of a genuine `ℤˣ`-set with a free orbit and a fixed point.
Construction: Schwede, Global homotopy theory, (3.3.12), printed p. 297, pdf p. 314. -/
noncomputable abbrev plusModel : OrthogonalGSpectrum.SuspensionSpectrum.{0} (G := ℤˣ) (ℤˣ ⊕ Unit) :=
  plusSuspension ℤˣ (ℤˣ ⊕ Unit)

/-- `res^{ℤˣ}_⊤`: on `res Σ^∞_+ (ℤˣ ⊔ {∗})`, `⟨−1, _⟩ ∈ ⊤` sends `S⁰ ∧ 1` to `S⁰ ∧ −1`
(restriction along `1 : H →* G` leaves it at `S⁰ ∧ 1`).
Catalogue: ht-con-equivariant-transfer-map. -/
theorem restrict_plusModel :
    (((OrthogonalGSpectrum.restrict.{0} (⊤ : Subgroup ℤˣ)).obj plusModel.spectrum).obj.ρ
      ⟨-1, Subgroup.mem_top _⟩).f 0 (plusModel.unit (Sum.inl 1)) =
      plusModel.unit (Sum.inl (-1)) :=
  (plusModel.unit_smul (-1) (Sum.inl 1)).trans (congrArg plusModel.unit (by simp))

/-- Representatives of `π₀^{ℤˣ}(Σ^∞_+ (ℤˣ ⊔ {∗}))` at `U = 0`. -/
abbrev RepZ : Type :=
  Σ F : OrthogonalGSpectrum.Frame E0 (1 : ℤˣ →* (E0 ≃ₗᵢ[ℝ] E0)),
    OrthogonalGSpectrum.GMap plusModel.spectrum F.ρ

/-- The `ℤˣ`-map `S⁰ → S⁰ ∧ (ℤˣ ⊔ {∗})₊`, `0 ↦ 0 ∧ ∗`. -/
noncomputable def plusFixedGMap :
    OrthogonalGSpectrum.GMap plusModel.spectrum (1 : ℤˣ →* O(0)) :=
  ⟨fun w => w.elim ∞ fun _ => OnePoint.some (Sum.inr (), 0), continuous_of_discreteTopology, rfl,
    fun _ w => by
      induction w using OnePoint.rec with
      | infty => rfl
      | coe _ =>
        exact congrArg OnePoint.some (Prod.ext rfl (Subsingleton.elim (_ : Fin 0 → ℝ) _))⟩

/-- `Σ^∞_+ (ℤˣ ⊔ {∗})`, the action matters: `S⁰ ∧ 1` is not fixed by `−1` (it goes to `S⁰ ∧ −1`),
so it is not in the domain of `σ_{ℤˣ}`. Catches a structure without the level law.
Catalogue: ht-con-stabilization-map-h-from-pi0-of-fixed-points-to-the-0th-equi. -/
theorem plusModel_unit_not_fixed :
    ¬ ∀ g : ℤˣ, (plusModel.spectrum.obj.ρ g).f 0 (plusModel.unit (Sum.inl 1)) =
      plusModel.unit (Sum.inl 1) := by
  rw [unit_fixed_iff]
  intro h
  have := h (-1)
  simp only [Sum.smul_inl, smul_eq_mul, mul_one, Sum.inl.injEq] at this
  exact neg_one_ne_one_units this

/-- `σ_{ℤˣ}` on `Σ^∞_+ (ℤˣ ⊔ {∗})`: `Y^{ℤˣ} = {∗}`, so every component goes to the class
of `S⁰ → S⁰ ∧ Y₊`, `0 ↦ 0 ∧ ∗`. Catches the constant map.
Catalogue: ht-con-stabilization-map-h-from-pi0-of-fixed-points-to-the-0th-equi. -/
theorem stabilizationMap_plusModel
    (c : ZerothHomotopy (MulAction.fixedPoints ℤˣ (ℤˣ ⊕ Unit))) :
    plusModel.stabilizationMap E0 1 c =
      Quot.mk _ ⟨OrthogonalGSpectrum.Frame.zero E0 1, plusFixedGMap⟩ := by
  refine Quotient.inductionOn c fun y => ?_
  obtain ⟨y, hy⟩ := y
  obtain rfl : y = Sum.inr () := by
    rcases y with u | ⟨⟩
    · have := hy (-1)
      simp only [Sum.smul_inl, Sum.inl.injEq, smul_eq_mul] at this
      rcases Int.units_eq_one_or u with rfl | rfl <;> exact absurd this (by decide)
    · rfl
  change Quot.mk _ (⟨OrthogonalGSpectrum.Frame.zero E0 1, OrthogonalGSpectrum.GMap.ofFixed
    plusModel.spectrum (plusModel.unit (Sum.inr ())) fun _ => rfl⟩ : RepZ) = _
  refine congrArg (fun f => Quot.mk (OrthogonalGSpectrum.StableRel E0 1 plusModel.spectrum)
    (⟨OrthogonalGSpectrum.Frame.zero E0 1, f⟩ : RepZ)) (gmap_ext (funext fun w => ?_))
  induction w using OnePoint.rec with
  | infty => rfl
  | coe v => exact congrArg OnePoint.some (Prod.ext rfl (Subsingleton.elim (_ : Fin 0 → ℝ) _))

section Inhabitants

/-- An unfolding (`rfl`, a projection of the constructor): the unit of
`plusModel` sends `y` to the point `(y, 0)` of level `0`. -/
theorem plusModel_unit_apply (y : ℤˣ ⊕ Unit) :
    plusModel.unit y = (OnePoint.some (y, (0 : Fin 0 → ℝ)) :
      OnePoint ((ℤˣ ⊕ Unit) × (Fin 0 → ℝ))) := rfl

/-- At `plusModel`, `S⁰ ∧ y` is fixed by `ℤˣ` in level `0` exactly for `y = ∗`: the fixed points
`Y^{ℤˣ}` of `Y = ℤˣ ⊔ {∗}` are one point, so `π₀(Y^{ℤˣ})`, the source of Schwede's map (3.3.12),
printed p. 297, pdf p. 314, is one component. By `unit_fixed_iff` it is a fact about the
`ℤˣ`-set read through the unit and the action of the term. -/
theorem plusModel_fixed_iff (y : ℤˣ ⊕ Unit) :
    (∀ g : ℤˣ, (plusModel.spectrum.obj.ρ g).f 0 (plusModel.unit y) = plusModel.unit y) ↔
      y = Sum.inr () := by
  have hset : (∀ g : ℤˣ, g • y = y) ↔ y = Sum.inr () := by
    refine ⟨fun hy => ?_, fun h g => h ▸ rfl⟩
    rcases y with u | ⟨⟩
    · have := hy (-1)
      simp only [Sum.smul_inl, Sum.inl.injEq, smul_eq_mul] at this
      rcases Int.units_eq_one_or u with rfl | rfl <;> exact absurd this (by decide)
    · rfl
  exact (unit_fixed_iff plusModel y).trans hset

/-- Separation from the degenerate `pointSuspension` (trivial group on a point, where every
action is trivial): `ℤˣ` acts non-trivially on level `0` of `Σ^∞_+ (ℤˣ ⊔ {∗})`. It holds for every
`S` over this `ℤˣ`-set (`unit_fixed_iff`): it separates the `ℤˣ`-set, not the term. -/
theorem plusModel_action_nontrivial :
    ¬ ∀ (g : ℤˣ) (x : plusModel.spectrum.obj.V.X 0), (plusModel.spectrum.obj.ρ g).f 0 x = x :=
  fun h => plusModel_unit_not_fixed fun g => h g _

end Inhabitants

/-- A complete `ℤˣ`-universe has vectors on which `−1` acts by `−1`: the sign representation
`ℝ^σ` embeds. Catches a completeness law that admits every `(U, ρU)`, e.g. `ℝ` with `ℤˣ` acting
trivially.
Catalogue: ht-con-stabilization-map-h-from-pi0-of-fixed-points-to-the-0th-equi. -/
theorem isCompleteUniverse_exists_neg : ∀ (U : Type) [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] (ρU : ℤˣ →* (U ≃ₗᵢ[ℝ] U)),
    OrthogonalGSpectrum.IsCompleteUniverse U ρU → ∃ u : U, u ≠ 0 ∧ ρU (-1) u = -u := by
  rintro U _ _ _ ⟨𝒰, rfl, hU⟩
  obtain ⟨f, hf⟩ := hU ℝ signIsometry fun _ => continuous_of_discreteTopology
  refine ⟨f 1, fun h => ?_, ?_⟩
  · have h1 := f.norm_map 1
    rw [h, norm_zero, norm_one] at h1
    exact zero_ne_one h1
  · have hs : signIsometry (-1) = LinearIsometryEquiv.neg ℝ (E := ℝ) :=
      if_neg (t := LinearIsometryEquiv.refl ℝ ℝ) neg_one_ne_one_units
    rw [← hf, hs, LinearIsometryEquiv.coe_neg]
    exact map_neg f 1

/-- `σ_H` over a complete universe: the component of `y` goes to the class of
`S⁰ → S⁰ ∧ Y₊, 0 ↦ 0 ∧ y` at the zero subrepresentation of `U`.
Catalogue: ht-con-stabilization-map-h-from-pi0-of-fixed-points-to-the-0th-equi. -/
theorem stabilizationMapComplete_mk {G : Type} [Group G] [TopologicalSpace G] {Y : Type u}
    [TopologicalSpace Y] [MulAction G Y] (S : OrthogonalGSpectrum.SuspensionSpectrum.{u} (G := G) Y)
    (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] (ρU : G →* (U ≃ₗᵢ[ℝ] U))
    (hU : OrthogonalGSpectrum.IsCompleteUniverse U ρU) (y : MulAction.fixedPoints G Y) :
    S.stabilizationMapComplete U ρU hU (ZerothHomotopy.mk y) =
      Quot.mk _ ⟨OrthogonalGSpectrum.Frame.zero U ρU, OrthogonalGSpectrum.GMap.ofFixed S.spectrum
        (S.unit y) fun g => (S.unit_smul g y).trans (congrArg S.unit (y.2 g))⟩ := rfl

end Transfer.Sanity

namespace ComplementaryLemmas.CompleteUniverse

/-- `G` acts continuously on a complete `G`-universe: `g ↦ g u` is continuous. -/
theorem continuous_act {G : Type} [Group G] [TopologicalSpace G] (U : Type)
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (ρU : G →* (U ≃ₗᵢ[ℝ] U))
    (hU : OrthogonalGSpectrum.IsCompleteUniverse U ρU) (u : U) : Continuous fun g => ρU g u := by
  obtain ⟨𝒰, rfl, -⟩ := hU
  exact 𝒰.continuous_act u

/-- A complete universe has countably infinite dimension. Catches the bare condition that every
finite-dimensional representation embeds, which spaces of uncountable dimension satisfy. -/
theorem rank_eq_aleph0 : ∀ (G : Type) [Group G] [TopologicalSpace G] (U : Type)
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (ρU : G →* (U ≃ₗᵢ[ℝ] U)),
    OrthogonalGSpectrum.IsCompleteUniverse U ρU → Module.rank ℝ U = Cardinal.aleph0 := by
  rintro G _ _ U _ _ _ ⟨𝒰, rfl, -⟩
  exact 𝒰.isUniverse.rank_eq_aleph0

/-- A finite discrete group `G` has a complete universe, the sum `⨁ₙ ℝ[G]` of countably many
copies of the regular representation. -/
theorem regular (G : Type) [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G] :
    @OrthogonalGSpectrum.IsCompleteUniverse G _ _ (CoordinateFree.LMSUniverseSanity.RegInfty G) _
      (PiLp.innerProductSpace _) (CoordinateFree.LMSUniverseSanity.regAct G) :=
  ⟨CoordinateFree.LMSUniverseSanity.regularUniverse G, rfl,
    CoordinateFree.LMSUniverseSanity.regularUniverse_isComplete G⟩

/-- The unit vectors `e_s`, `s ⊆ ℕ`, of the Hilbert space `ℓ²` on the subsets of `ℕ` are
orthonormal. -/
theorem orthonormal_single :
    Orthonormal ℝ fun s : Set ℕ => lp.single (E := fun _ : Set ℕ => ℝ) 2 s (1 : ℝ) := by
  refine orthonormal_iff_ite.2 fun s t => ?_
  rw [lp.inner_single_left, lp.single_apply]
  by_cases hst : s = t
  · subst hst
    simp
  · simp [hst]

/-- Every finite-dimensional inner product space embeds in the Hilbert space `ℓ²` on the
subsets of `ℕ`. -/
theorem exists_isometry (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : Nonempty (V →ₗᵢ[ℝ] lp (fun _ : Set ℕ => ℝ) 2) := by
  refine ⟨((stdOrthonormalBasis ℝ V).toBasis.constr ℝ fun i =>
    lp.single (E := fun _ : Set ℕ => ℝ) 2 {(i : ℕ)} (1 : ℝ)).isometryOfOrthonormal
      (v := (stdOrthonormalBasis ℝ V).toBasis) ?_ ?_⟩
  · simp
  · convert orthonormal_single.comp (fun i : Fin (Module.finrank ℝ V) => {(i : ℕ)})
      (Set.singleton_injective.comp Fin.val_injective) using 1
    funext i
    simp

/-- Non-example: the Hilbert space `ℓ²` on the subsets of `ℕ`, with the action of the trivial
group, is not a complete universe, because its dimension is uncountable, though every
finite-dimensional representation embeds in it. -/
theorem not_isCompleteUniverse_l2 :
    (∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (ρ : Unit →* (V ≃ₗᵢ[ℝ] V)), ∃ f : V →ₗᵢ[ℝ] lp (fun _ : Set ℕ => ℝ) 2,
        ∀ g v, f (ρ g v) = (1 : Unit →* (lp (fun _ : Set ℕ => ℝ) 2 ≃ₗᵢ[ℝ] _)) g (f v)) ∧
    ¬ OrthogonalGSpectrum.IsCompleteUniverse (G := Unit) (lp (fun _ : Set ℕ => ℝ) 2) 1 := by
  refine ⟨fun V _ _ _ ρ => ?_, fun h => ?_⟩
  · obtain ⟨f⟩ := exists_isometry V
    exact ⟨f, fun g v => by rw [Subsingleton.elim g 1, map_one, map_one]; rfl⟩
  · have h1 := orthonormal_single.linearIndependent.cardinal_le_rank
    rw [rank_eq_aleph0 _ _ _ h, Cardinal.mk_set, Cardinal.mk_nat] at h1
    exact (Cardinal.cantor _).not_ge h1

end ComplementaryLemmas.CompleteUniverse
