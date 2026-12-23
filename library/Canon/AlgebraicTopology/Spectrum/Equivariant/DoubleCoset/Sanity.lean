import Canon.AlgebraicTopology.Spectrum.Equivariant.DoubleCoset
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Geometry.Manifold.Instances.Sphere

open CategoryTheory Limits AlgebraicTopology OnePoint Filter Topology
open scoped Matrix InnerProductSpace Manifold

universe u

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
local notation "𝕊" n:max => OnePoint (Fin n → ℝ)
set_option quotPrecheck false in
local notation "H[" n "] " X:max =>
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X

noncomputable section

namespace DoubleCosetSanity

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
theorem frame_n_eq_zero {G : Type} [Group G] [TopologicalSpace G]
    (ρU : G →* (EuclideanSpace ℝ (Fin 0) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0)))
    (F : OrthogonalGSpectrum.Frame (EuclideanSpace ℝ (Fin 0)) ρU) : F.n = 0 := by
  simpa using F.orthonormal.linearIndependent.fintype_card_le_finrank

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

/-- The sphere spectrum with the trivial action of the trivial group. -/
noncomputable def pointSphere : OrthogonalGSpectrum.{0} Unit :=
  ⟨Action.trivial Unit sphere, fun _ => continuous_snd⟩

/-- `Σ^∞_+ ∗ = 𝕊`: the unit `∗ ↦ 0 ∈ S⁰`. Degenerate (trivial group, `Y` a point). -/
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

/-- A subsingleton space is totally disconnected. -/
theorem totallyDisconnectedSpace_of_subsingleton (X : Type) [TopologicalSpace X] [Subsingleton X] :
    TotallyDisconnectedSpace X :=
  ⟨fun _ _ _ => Set.subsingleton_of_subsingleton⟩

/-- `Hₙ(X; ℤ) = 0` for `n ≠ 0` and `X` a subsingleton. -/
theorem finrank_homology_of_subsingleton (X : TopCat.{0}) [Subsingleton X] (n : ℕ) (hn : n ≠ 0) :
    Module.finrank ℤ (H[n] X) = 0 := by
  have := totallyDisconnectedSpace_of_subsingleton X
  have := ModuleCat.subsingleton_of_isZero
    (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℤ) n
      (ModuleCat.of ℤ ℤ) X hn)
  exact Module.finrank_zero_of_subsingleton

/-- `H₀(X; ℤ) ≅ ℤ` for `X` a point. -/
theorem finrank_homology_zero_of_point (X : TopCat.{0}) [Subsingleton X] [Nonempty X] :
    Module.finrank ℤ (H[0] X) = 1 := by
  have : PathConnectedSpace X :=
    ⟨inferInstance, fun x y => ⟨Subsingleton.elim x y ▸ Path.refl x⟩⟩
  rw [(asIso (X.singularHomology₀ε (ModuleCat.of ℤ ℤ))).toLinearEquiv.finrank_eq]
  exact Module.finrank_self ℤ

/-- `β_n(X) = rank Hₙ(X; ℤ) = 0` for `n ≠ 0` and `X` a subsingleton. -/
theorem finrank_singularHomology_of_subsingleton (X : TopCat.{0}) [Subsingleton X] (n : ℕ)
    (hn : n ≠ 0) :
    Module.finrank ℤ ((TopCat.singularHomology (ULift.{0} ℤ) n).obj X) = 0 := by
  have := totallyDisconnectedSpace_of_subsingleton X
  have : Subsingleton ((TopCat.singularHomology (ULift.{0} ℤ) n).obj X) :=
    ModuleCat.subsingleton_of_isZero
    (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} (ULift.{0} ℤ)) n
      (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)) X hn)
  exact Module.finrank_zero_of_subsingleton

/-- `β_0(X) = rank H₀(X; ℤ) = 1` for `X` a point. -/
theorem finrank_singularHomology_zero_of_point (X : TopCat.{0}) [Subsingleton X] [Nonempty X] :
    Module.finrank ℤ ((TopCat.singularHomology (ULift.{0} ℤ) 0).obj X) = 1 := by
  have : Unique X := uniqueOfSubsingleton (Classical.arbitrary X)
  have := totallyDisconnectedSpace_of_subsingleton X
  exact (((singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{0} (ULift.{0} ℤ))
    (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)) X ≪≫
      coproductUniqueIso _).toLinearEquiv.toAddEquiv.trans
        AddEquiv.ulift).toIntLinearEquiv.finrank_eq).trans (by convert Module.finrank_self ℤ)

/-- `β_n(∅) = rank Hₙ(∅; ℤ) = 0`. -/
theorem finrank_singularHomology_of_isEmpty (X : TopCat.{0}) [IsEmpty X] (n : ℕ) :
    Module.finrank ℤ ((TopCat.singularHomology (ULift.{0} ℤ) n).obj X) = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · have := totallyDisconnectedSpace_of_subsingleton X
    have hz : IsZero (∐ fun _ : X => ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)) :=
      (isColimitEquivIsInitialOfIsEmpty (C := ModuleCat.{0} (ULift.{0} ℤ))
        (colimit.cocone (Discrete.functor fun _ : X =>
        ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ))) (colimit.isColimit _)).isZero
    have : Subsingleton ((TopCat.singularHomology (ULift.{0} ℤ) 0).obj X) :=
      ModuleCat.subsingleton_of_isZero (hz.of_iso
      (singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{0} (ULift.{0} ℤ))
        (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)) X))
    exact Module.finrank_zero_of_subsingleton
  · exact finrank_singularHomology_of_subsingleton X n hn

/-- A based `G`-homotopy or a stabilization keeps `f(0) = ∞` (at `U = 0`, `π₀^e(𝕊)`). -/
theorem stableRel_infty_iff {p q : Rep} (hpq : OrthogonalGSpectrum.StableRel E0 1 pointSphere p q) :
    (p.2.toFun ((0 : Fin p.1.n → ℝ) : 𝕊 p.1.n) = ∞ ↔
      q.2.toFun ((0 : Fin q.1.n → ℝ) : 𝕊 q.1.n) = ∞) := by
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

/-- Every permutation matrix of size `1` is the identity. -/
theorem permMatrix_fin_one (τ : Equiv.Perm (Fin 1)) : Equiv.Perm.permMatrix ℝ τ = 1 := by
  rw [Subsingleton.elim τ 1, Matrix.permMatrix_one]

/-- The block swap of `O(1)` is the identity. -/
theorem blockSwap_one (m n : ℕ) (h : m + n = 1) :
    ((OrthogonalSpectrum.blockSwap m n 1 h : O(1)) : Matrix (Fin 1) (Fin 1) ℝ) = 1 :=
  permMatrix_fin_one _

/-- The zero space `ℝ⁰` is compact. -/
instance : CompactSpace (Fin 0 → ℝ) := Finite.compactSpace

/-- The normal space of the inclusion of a point `ℝ⁰ → ℝ` is all of `ℝ` (the tangent image is `0`).
Catches `ν_b` taken as the tangent image itself (which gives `0`).
Catalogue: ht-def-wide-smooth-k-equivariant-embedding. -/
theorem normalSpace_point_eq_top (b : Fin 0 → ℝ) :
    Manifold.euclideanNormalSpace 𝓘(ℝ, Fin 0 → ℝ) (fun _ : Fin 0 → ℝ => (0 : ℝ)) b = ⊤ := by
  refine eq_top_iff.2 fun v _ => (Submodule.mem_orthogonal _ _).2 fun u hu => ?_
  have hu0 : u = 0 := by
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, rfl⟩ := hx
      have hw : w = (0 : TangentSpace 𝓘(ℝ, Fin 0 → ℝ) b) := Subsingleton.elim (α := Fin 0 → ℝ) _ _
      rw [hw]
      exact map_zero _
    | zero => rfl
    | add x y _ _ hx hy => rw [hx, hy, add_zero]
    | smul a x _ hx => rw [hx, smul_zero]
  rw [hu0, inner_zero_left]

/-- The point `ℝ⁰ ↦ 0 ∈ ℝ`, `ℝˣ` acting trivially on `ℝ`: a wide embedding (degenerate: `B` is a
point). -/
def pointEmbedding :
    Manifold.WideEmbedding 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ) ℝˣ (1 : ℝˣ →* (ℝ ≃ₗᵢ[ℝ] ℝ)) where
  toFun _ := 0
  contMDiff := contMDiff_const
  injective_mfderiv _ x y _ := Subsingleton.elim (α := Fin 0 → ℝ) x y
  isEmbedding := Topology.IsEmbedding.of_subsingleton _
  map_smul _ _ := (map_zero _).symm
  injOn_disc _ _ v v' _ _ _ _ h := ⟨Subsingleton.elim _ _, by simpa using h⟩

section Wide
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Hm : Type} [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ E Hm} {B : Type} [TopologicalSpace B] [ChartedSpace Hm B]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {K : Type} [Group K] [MulAction K B]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) B] [CompactSpace B] [BoundarylessManifold I B]
  [FiniteDimensional ℝ V]
  {ρ : K →* (V ≃ₗᵢ[ℝ] V)}

/-- A wide embedding: `i(b) + v` for a nonzero normal `v` with `|v| ≤ 1` is not on `i(B)` (the
radius-`1` tube meets `i(B)` only in its zero section). Catches injectivity demanded only on the
zero section.
Catalogue: ht-def-wide-smooth-k-equivariant-embedding. -/
theorem add_normal_notMem_range (e : Manifold.WideEmbedding I B K ρ) (b : B) (v : V)
    (hv : v ∈ Manifold.euclideanNormalSpace I e.toFun b) (hv1 : ‖v‖ ≤ 1) (hv0 : v ≠ 0) :
    e.toFun b + v ∉ Set.range e.toFun := by
  rintro ⟨b', hb'⟩
  exact hv0 (e.injOn_disc b b' v 0 hv (Submodule.zero_mem _) hv1 (by simp)
    (by rw [add_zero, hb'])).2

/-- The choice in `c_B` is unique: a point of the open tube is `i(b) + v` for exactly one
`(b, v) ∈ D°(ν)` (guard for the `Classical.choose`).
Catalogue: ht-con-thom-pontryagin-collapse-map. -/
theorem collapse_existsUnique (e : Manifold.WideEmbedding I B K ρ) (x : V)
    (h : ∃ p : B × V, p.2 ∈ Manifold.euclideanNormalSpace I e.toFun p.1 ∧ ‖p.2‖ < 1 ∧
      x = e.toFun p.1 + p.2) :
    ∃! p : B × V, p.2 ∈ Manifold.euclideanNormalSpace I e.toFun p.1 ∧ ‖p.2‖ < 1 ∧
      x = e.toFun p.1 + p.2 := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, hp, fun q hq => ?_⟩
  obtain ⟨h1, h2⟩ := e.injOn_disc q.1 p.1 q.2 p.2 hq.1 hp.1 hq.2.1.le hp.2.1.le
    (hq.2.2.symm.trans hp.2.2)
  exact Prod.ext h1 h2

end Wide

/-- `c_B` at the point `ℝ⁰ → ℝ`: `1/2 = i(∗) + 1/2` goes to `(1/2)/(1 - 1/2) ∧ ∗ = 1 ∧ ∗`.
Catches `c_B` without the rescaling `v ↦ v/(1 - |v|)` (giving `1/2 ∧ ∗`) and `ν_b = 0`.
Catalogue: ht-con-thom-pontryagin-collapse-map. -/
theorem collapse_half :
    pointEmbedding.collapse ((1 / 2 : ℝ) : OnePoint ℝ) =
      Quotient.mk _ (((1 : ℝ) : OnePoint ℝ), Sum.inl (0 : Fin 0 → ℝ)) := by
  have hex : ∃ p : (Fin 0 → ℝ) × ℝ, p.2 ∈ Manifold.euclideanNormalSpace 𝓘(ℝ, Fin 0 → ℝ)
      pointEmbedding.toFun p.1 ∧ ‖p.2‖ < 1 ∧ (1 / 2 : ℝ) = pointEmbedding.toFun p.1 + p.2 :=
    ⟨(0, 1 / 2), (normalSpace_point_eq_top 0).symm ▸ Submodule.mem_top,
      by norm_num [Real.norm_eq_abs], by simp [pointEmbedding]⟩
  simp only [Manifold.WideEmbedding.collapse]
  rw [OnePoint.elim_some, dif_pos hex]
  have h2 : hex.choose.2 = 1 / 2 := by
    have := hex.choose_spec.2.2
    change (1 / 2 : ℝ) = 0 + hex.choose.2 at this
    linarith
  rw [h2, Subsingleton.elim hex.choose.1 0,
    show (1 - ‖(1 / 2 : ℝ)‖)⁻¹ • (1 / 2 : ℝ) = 1 by norm_num [Real.norm_eq_abs]]

/-- `c_B` at the point `ℝ⁰ → ℝ`: `2`, outside the radius-`1` tube, goes to the basepoint. Catches a
collapse map that does not cut off at `|v| < 1`.
Catalogue: ht-con-thom-pontryagin-collapse-map. -/
theorem collapse_two :
    pointEmbedding.collapse ((2 : ℝ) : OnePoint ℝ) = Quotient.mk _ (∞, Sum.inr ()) := by
  simp only [Manifold.WideEmbedding.collapse]
  rw [OnePoint.elim_some, dif_neg]
  rintro ⟨p, -, hp, he⟩
  have : p.2 = 2 := by simpa [pointEmbedding] using he.symm
  rw [this] at hp
  norm_num [Real.norm_eq_abs] at hp

/-- A point is a `G`-ENR (`n = 0`, `U = ℝ⁰`): degenerate case. Catches a definition that demands a
nonzero representation or a nonempty complement of `s(X)`.
Catalogue: ht-def-g-enr-equivariant-euclidean-neighborhood-retract. -/
theorem isGENR_punit (G : Type) [Group G] [TopologicalSpace G] : IsGENR G PUnit :=
  ⟨0, 1, Set.univ, fun _ _ _ => Set.mem_univ _, fun _ => 0, fun _ => Set.mem_univ _,
    fun _ => PUnit.unit, continuous_of_const fun _ _ => Subsingleton.elim _ _, isOpen_univ,
    continuous_const, continuous_const, fun _ => rfl, fun _ _ => Subsingleton.elim _ _,
    fun _ _ => rfl⟩

/-- The empty space is a `G`-ENR (the retract `∅` of the invariant open `∅ ⊆ ℝ⁰`): degenerate case.
Catches a retraction `r` asked to be defined on all of `ℝⁿ` (there is no map `ℝⁿ → ∅`).
Catalogue: ht-def-g-enr-equivariant-euclidean-neighborhood-retract. -/
theorem isGENR_empty (G : Type) [Group G] [TopologicalSpace G] [MulAction G Empty] :
    IsGENR G Empty :=
  ⟨0, 1, ∅, fun _ _ h => h.elim, Empty.elim, fun x => x.elim, fun v => v.2.elim,
    continuous_of_const fun _ _ => Subsingleton.elim _ _, isOpen_empty,
    continuous_of_discreteTopology, continuous_of_discreteTopology, fun x => x.elim,
    fun _ x => x.elim, fun _ v => v.2.elim⟩

/-- The Sierpiński space `Prop` is not a `G`-ENR for any action: a retract of an open subset of `ℝⁿ`
is Hausdorff, and every open set containing `False` contains `True`. Non-instance. Catches a
`G`-ENR without the retraction identity `r ∘ s = id` (then a constant `s` works).
Catalogue: ht-def-g-enr-equivariant-euclidean-neighborhood-retract. -/
theorem not_isGENR_prop (G : Type) [Group G] [TopologicalSpace G] [MulAction G Prop] :
    ¬ IsGENR G Prop := by
  rintro ⟨n, ρ, U, -, s, hsU, r, -, -, hs, -, hrs, -, -⟩
  have hne : s False ≠ s True := fun h =>
    cast ((hrs False).symm.trans ((congrArg r (Subtype.ext h)).trans (hrs True))).symm trivial
  obtain ⟨u, v, hu, -, hxu, hyv, huv⟩ := t2_separation hne
  have h1 : s ⁻¹' u ∈ 𝓝 False := (hu.preimage hs).mem_nhds hxu
  rw [nhds_false, Filter.mem_top] at h1
  have hT : True ∈ s ⁻¹' u := by rw [h1]; trivial
  exact Set.disjoint_left.1 huv hT hyv

/-- `χ(∗) = 1` for the reused `TopCat.integralHomologyEulerChar`: the value the examples of `χ^#`
below rest on. Catches, in `χ`, a shifted index `Hₙ₊₁` (`0`) and reduced homology (`0`).
Catalogue: ht-con-internal-euler-characteristic. -/
theorem eulerChar_point (X : TopCat.{0}) [Subsingleton X] [Nonempty X] :
    X.integralHomologyEulerChar = 1 := by
  rw [TopCat.integralHomologyEulerChar, finsum_eq_single _ 0 fun n hn => by
    rw [finrank_singularHomology_of_subsingleton X n hn]; simp,
    finrank_singularHomology_zero_of_point]
  simp

/-- `χ(∅) = 0` for `TopCat.integralHomologyEulerChar`: degenerate case.
Catalogue: ht-con-internal-euler-characteristic. -/
theorem eulerChar_empty (X : TopCat.{0}) [IsEmpty X] : X.integralHomologyEulerChar = 0 := by
  rw [TopCat.integralHomologyEulerChar, finsum_eq_zero_of_forall_eq_zero fun q => by
    rw [finrank_singularHomology_of_isEmpty X q]; simp]

/-- Agreement with Mathlib's graded Euler characteristic at the point: the reused
`χ(∗) = TopCat.integralHomologyEulerChar ∗` and `χ^#(∗ ⊆ ∗)` are both
`GradedObject.eulerChar (down ℕ)` of Mathlib's `H_*(∗; ℤ)`, and that is `1`. Catches the index
shift (giving `0`) and the sign flip (giving `-1`) in `χ^#`.
Catalogue: ht-con-internal-euler-characteristic. -/
theorem integralHomologyEulerChar_point_eq_eulerChar :
    (TopCat.of Unit).integralHomologyEulerChar =
      GradedObject.eulerChar (ComplexShape.down ℕ) (fun n => H[n] (TopCat.of Unit)) ∧
    (Set.univ : Set Unit).internalEulerChar =
      GradedObject.eulerChar (ComplexShape.down ℕ) (fun n => H[n] (TopCat.of Unit)) ∧
    GradedObject.eulerChar (ComplexShape.down ℕ) (fun n => H[n] (TopCat.of Unit)) = 1 := by
  have : Subsingleton (TopCat.of Unit) := inferInstanceAs (Subsingleton Unit)
  have : Nonempty (TopCat.of Unit) := ⟨()⟩
  have : Subsingleton (TopCat.of ↥(closure (Set.univ : Set Unit))) :=
    inferInstanceAs (Subsingleton ↥(closure (Set.univ : Set Unit)))
  have : Nonempty (TopCat.of ↥(closure (Set.univ : Set Unit))) := ⟨⟨(), subset_closure trivial⟩⟩
  have : IsEmpty (TopCat.of ↥(closure (Set.univ : Set Unit) \ Set.univ)) :=
    ⟨fun x => x.2.2 trivial⟩
  have hG : GradedObject.eulerChar (ComplexShape.down ℕ) (fun n => H[n] (TopCat.of Unit)) = 1 := by
    rw [GradedObject.eulerChar, finsum_eq_single _ 0 fun n hn => by
      rw [finrank_homology_of_subsingleton _ n hn]; simp]
    rw [finrank_homology_zero_of_point]; simp
  refine ⟨(eulerChar_point _).trans hG.symm, ?_, hG⟩
  rw [hG, Set.internalEulerChar, eulerChar_point (TopCat.of ↥(closure (Set.univ : Set Unit))),
    eulerChar_empty (TopCat.of ↥(closure (Set.univ : Set Unit) \ Set.univ)), sub_zero]

/-- For `M` closed (`δM = ∅`, `M̄ = M`) `χ^#(M) = χ(M)`. Catches the sign flip
`χ(δM) - χ(M̄)` and the index shift.
Catalogue: ht-con-internal-euler-characteristic. -/
theorem internalEulerChar_of_isClosed {Q : Type} [TopologicalSpace Q] (M : Set Q)
    (hM : IsClosed M) : M.internalEulerChar = TopCat.integralHomologyEulerChar (TopCat.of M) := by
  have : IsEmpty ↥(M \ M) := ⟨fun x => x.2.2 x.2.1⟩
  have : IsEmpty (TopCat.of ↥(M \ M)) := inferInstanceAs (IsEmpty ↥(M \ M))
  rw [Set.internalEulerChar, hM.closure_eq, eulerChar_empty (TopCat.of ↥(M \ M)), sub_zero]

/-- `χ^#(∗) = 1` for the point in the point. Catches the sign flip (`-1`) and the index
shift (`0`).
Catalogue: ht-con-internal-euler-characteristic. -/
theorem internalEulerChar_point : (Set.univ : Set Unit).internalEulerChar = 1 := by
  have : Subsingleton (TopCat.of ↥(Set.univ : Set Unit)) :=
    inferInstanceAs (Subsingleton ↥(Set.univ : Set Unit))
  have : Nonempty (TopCat.of ↥(Set.univ : Set Unit)) := ⟨⟨(), trivial⟩⟩
  rw [internalEulerChar_of_isClosed _ isClosed_univ, eulerChar_point]

section DoubleCoset
variable {G : Type} [Group G]

/-- `K\G/H` against Mathlib's algebraic double cosets: `[gH] = [g'H]` in the orbit space iff
`KgH = Kg'H`. Agreement. Catches `K\G`.
Catalogue: ht-def-double-coset-space. -/
theorem doubleCosetSpace_mk_eq_iff (K H : Subgroup G) (g g' : G) :
    ((Quotient.mk'' (g : G ⧸ H) : MulAction.orbitRel.Quotient K (G ⧸ H)) : K.DoubleCosetSpace H) =
      Quotient.mk'' (g' : G ⧸ H) ↔ DoubleCoset.mk K H g = DoubleCoset.mk K H g' := by
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff, DoubleCoset.eq]
  constructor
  · rintro ⟨⟨k, hk⟩, h⟩
    change (k : G) • (g' : G ⧸ H) = g at h
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq] at h
    exact ⟨k⁻¹, K.inv_mem hk, ((k * g')⁻¹ * g)⁻¹, H.inv_mem h, by group⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨⟨a⁻¹, K.inv_mem ha⟩, ?_⟩
    change (a⁻¹ : G) • ((a * g * b : G) : G ⧸ H) = g
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
    simpa [mul_assoc] using H.inv_mem hb

/-- `K\G/G` is a point. Degenerate case. Catches `K\G`.
Catalogue: ht-def-double-coset-space. -/
theorem doubleCosetSpace_top_right (K : Subgroup G) : Subsingleton (K.DoubleCosetSpace ⊤) := by
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn' with | h x => ?_
  induction b using Quotient.inductionOn' with | h y => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective y
  exact (doubleCosetSpace_mk_eq_iff K ⊤ g g').2
    ((DoubleCoset.eq _ _ _ _).2 ⟨1, K.one_mem, g⁻¹ * g', Subgroup.mem_top _, by group⟩)

/-- `G\G/H` is a point. Degenerate case.
Catalogue: ht-def-double-coset-space. -/
theorem doubleCosetSpace_top_left (H : Subgroup G) :
    Subsingleton ((⊤ : Subgroup G).DoubleCosetSpace H) := by
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn' with | h x => ?_
  induction b using Quotient.inductionOn' with | h y => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective y
  exact (doubleCosetSpace_mk_eq_iff ⊤ H g g').2
    ((DoubleCoset.eq _ _ _ _).2 ⟨g' * g⁻¹, Subgroup.mem_top _, 1, H.one_mem, by group⟩)

end DoubleCoset

/-- `e\ℤˣ/e = ℤˣ` has two points: `[1] ≠ [-1]`. Catches
`K\G` and any quotient by a larger group.
Catalogue: ht-def-double-coset-space. -/
theorem doubleCosetSpace_units_ne :
    (Quotient.mk'' ((1 : ℤˣ) : ℤˣ ⧸ (⊥ : Subgroup ℤˣ)) : (⊥ : Subgroup ℤˣ).DoubleCosetSpace ⊥) ≠
      Quotient.mk'' ((-1 : ℤˣ) : ℤˣ ⧸ (⊥ : Subgroup ℤˣ)) := by
  rw [Ne, doubleCosetSpace_mk_eq_iff, DoubleCoset.eq]
  rintro ⟨a, ha, b, hb, h⟩
  rw [Subgroup.mem_bot] at ha hb
  subst ha hb
  simp at h

/-- In `A(e) = π₀^e(𝕊)` (universe `0`) the unit `[S⁰ = S⁰]` is not the zero class `[S⁰ → ∗]`: the
Burnside ring is not collapsed. Catches a carrier identifying all representatives.
Catalogue: ht-def-burnside-ring-3. -/
theorem burnsideRing_one_ne_zero :
    (Quot.mk _ ⟨OrthogonalGSpectrum.Frame.zero E0 1, idGMap⟩ :
      OrthogonalGSpectrum.BurnsideRing E0 1 pointSuspension) ≠
      Quot.mk _ ⟨OrthogonalGSpectrum.Frame.zero E0 1, constGMap⟩ := by
  intro he
  have h := congrArg (Quot.lift (fun p : Rep => p.2.toFun ((0 : Fin p.1.n → ℝ) : 𝕊 p.1.n) = ∞)
    fun p q hpq => propext (stableRel_infty_iff hpq)) he
  change (((0 : Fin 0 → ℝ) : 𝕊 0) = ∞) = ((∞ : 𝕊 0) = ∞) at h
  exact coe_ne_infty _ (cast h.symm rfl)

/-- The universe `ℝ = ℝ¹` of the trivial group. -/
abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)

/-- The frame `e₁` of the universe `ℝ`. -/
def frameLine : OrthogonalGSpectrum.Frame E1 (1 : Unit →* (E1 ≃ₗᵢ[ℝ] E1)) where
  n := 1
  v := EuclideanSpace.basisFun (Fin 1) ℝ
  orthonormal := (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal
  ρ := 1
  frame_equivariant g y := by simp

/-- The identity of `S¹`, a based map at the frame `e₁`. -/
noncomputable def idGMapLine : OrthogonalGSpectrum.GMap pointSphere frameLine.ρ :=
  ⟨id, continuous_id, rfl, fun g u => by
    rw [Subsingleton.elim g 1]
    change OnePoint.map (((1 : Unit →* O(1)) 1 : O(1)) : Matrix (Fin 1) (Fin 1) ℝ).mulVec u =
      OnePoint.map (((1 : Unit →* O(1)) 1 : O(1)) : Matrix (Fin 1) (Fin 1) ℝ).mulVec u
    rfl⟩

/-- In `A(e)` over the universe `U = ℝ` the colimit identifies `[id : S⁰ → S⁰]` at the zero frame
with its stabilization `[id : S¹ → S¹]` at the frame `e₁`: the stabilization relation is live at a
nonzero universe. Catches a carrier without the stabilization relation (homotopy classes at a fixed
frame only, where the two frames differ).
Catalogue: ht-def-burnside-ring-3. -/
theorem burnsideRing_id_zero_eq_id_line :
    (Quot.mk _ ⟨OrthogonalGSpectrum.Frame.zero E1 1, idGMap⟩ :
      OrthogonalGSpectrum.BurnsideRing E1 1 pointSuspension) =
      Quot.mk _ ⟨frameLine, idGMapLine⟩ := by
  refine Quot.sound (OrthogonalGSpectrum.StableRel.stabilization _ _ 1 rfl 1 _ _ ?_ ?_)
  · intro y
    have hy : y = 0 := Subsingleton.elim _ _
    subst hy
    change ∑ i : Fin 1, ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
      (Fin.append (0 : Fin 1 → ℝ) (0 : Fin 0 → ℝ) ∘ Fin.cast rfl)) i • _ = _
    rw [Fin.append_right_nil (0 : Fin 1 → ℝ) _ rfl]
    simp
  · funext w
    induction w using OnePoint.rec with
    | infty => rfl
    | coe u =>
      simp only [OrthogonalSpectrum.stabilization, OrthogonalSpectrum.blockStructureMap, elim_some]
      have hb : ((OrthogonalSpectrum.blockSwap 1 0 frameLine.n rfl : O(frameLine.n)) :
          Matrix (Fin frameLine.n) (Fin frameLine.n) ℝ) = 1 := blockSwap_one 1 0 rfl
      change OnePoint.some u = OnePoint.map _ (OnePoint.map _ (OnePoint.some _))
      simp only [map_some, hb, Matrix.one_mulVec, inv_one, OneMemClass.coe_one]
      congr 1
      rw [Fin.append_left_nil _ _ rfl]
      funext i
      exact congrArg u (Subsingleton.elim (α := Fin 1) _ _)

/-- The Euclidean plane `ℝ²`, the orthogonal `O(2)`-representation of the model. -/
abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The unit circle `S¹ = S(ℝ²)`, a closed smooth `1`-manifold (Mathlib's sphere charts). -/
abbrev circle : Type := Metric.sphere (0 : R2) 1

/-- `dim ℝ² = 1 + 1`. -/
instance : Fact (Module.finrank ℝ R2 = 1 + 1) := ⟨by simp⟩

/-- `O(2) = (ℝ² ≃ₗᵢ ℝ²)` acting on the circle by restriction. -/
instance circleAction : MulAction (R2 ≃ₗᵢ[ℝ] R2) circle where
  smul k p := ⟨k p, by simp⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The differential of `p ↦ 2p` on `S¹` is `2` times that of the inclusion. -/
theorem mfderiv_two_smul (p : circle) :
    mfderiv (𝓡 1) 𝓘(ℝ, R2) (fun q : circle => (2 : ℝ) • (q : R2)) p =
      ((2 : ℝ) • ContinuousLinearMap.id ℝ R2).comp
        (mfderiv (𝓡 1) 𝓘(ℝ, R2) ((↑) : circle → R2) p) := by
  have h : (fun q : circle => (2 : ℝ) • (q : R2)) =
      ((2 : ℝ) • ContinuousLinearMap.id ℝ R2) ∘ ((↑) : circle → R2) := rfl
  rw [h, mfderiv_comp p (ContinuousLinearMap.mdifferentiableAt _)
    ((contMDiff_coe_sphere p).mdifferentiableAt one_ne_zero), ContinuousLinearMap.mfderiv_eq]
  rfl

/-- `mfderiv_two_smul`, pointwise. -/
theorem mfderiv_two_smul_apply (p : circle) (w : TangentSpace (𝓡 1) p) :
    (mfderiv (𝓡 1) 𝓘(ℝ, R2) (fun q : circle => (2 : ℝ) • (q : R2)) p w : R2) =
      (2 : ℝ) • (mfderiv (𝓡 1) 𝓘(ℝ, R2) ((↑) : circle → R2) p w : R2) := by
  rw [mfderiv_two_smul]; rfl

/-- The inclusion `S¹ → ℝ²` is an immersion. -/
theorem injective_mfderiv_coe (p : circle) :
    Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, R2) ((↑) : circle → R2) p) :=
  injective_mvfderiv_subtypeVal_sphere p

/-- The tangent image of `S¹ → ℝ²` at `p` is the line `pᗮ`. -/
theorem range_mfderiv_coe (p : circle) :
    Set.range (mfderiv (𝓡 1) 𝓘(ℝ, R2) ((↑) : circle → R2) p) = ((ℝ ∙ (p : R2))ᗮ : Set R2) :=
  congrArg (fun S : Submodule ℝ R2 => (S : Set R2)) (range_mvfderiv_subtypeVal (n := 1) p)

/-- A normal vector of `p ↦ 2p` at `p` is a multiple of `p` (`ν_p = ℝp`). -/
theorem mem_span_of_mem_normal (p : circle) (v : R2)
    (hv : v ∈ Manifold.euclideanNormalSpace (𝓡 1) (fun q : circle => (2 : ℝ) • (q : R2)) p) :
    v ∈ (ℝ ∙ (p : R2)) := by
  rw [← Submodule.orthogonal_orthogonal (ℝ ∙ (p : R2))]
  refine (Submodule.mem_orthogonal' _ _).2 fun u hu => ?_
  have hu' : u ∈ Set.range (mfderiv (𝓡 1) 𝓘(ℝ, R2) ((↑) : circle → R2) p) := by
    rw [range_mfderiv_coe]; exact hu
  obtain ⟨w, rfl⟩ := hu'
  have h2 := (Submodule.mem_orthogonal _ _).1 hv
    (mfderiv (𝓡 1) 𝓘(ℝ, R2) (fun q : circle => (2 : ℝ) • (q : R2)) p ((1 / 2 : ℝ) • w))
    (Submodule.subset_span ⟨_, rfl⟩)
  rw [mfderiv_two_smul_apply, map_smul, smul_smul] at h2
  norm_num at h2
  exact (real_inner_comm (show R2 from mfderiv (𝓡 1) 𝓘(ℝ, R2) ((↑) : circle → R2) p w) v).trans h2

/-- The circle `S¹ ⊂ ℝ²` scaled by `2`, `i(p) = 2p`, an `O(2)`-equivariant wide embedding of the
closed `O(2)`-manifold `S¹ = S(ℝ²)` into the tautological representation `ℝ²`: the normal line at
`p` is `ℝp`, and the tube `{(2 + t)p : |t| ≤ 1}` is the annulus `1 ≤ |x| ≤ 3`, met once per point.
Shows the laws of a wide embedding are jointly satisfiable by a positive-dimensional closed manifold
(a tube radius or immersion law that no circle meets would fail here).
Catalogue: ht-def-wide-smooth-k-equivariant-embedding. -/
def circleEmbedding :
    Manifold.WideEmbedding (𝓡 1) circle (R2 ≃ₗᵢ[ℝ] R2) (MonoidHom.id _) where
  toFun p := (2 : ℝ) • (p : R2)
  contMDiff := (contDiff_const_smul (2 : ℝ)).contMDiff.comp contMDiff_coe_sphere
  injective_mfderiv p a b h := by
    have h' := congrArg (fun x : R2 => x) h
    simp only [mfderiv_two_smul_apply] at h'
    exact injective_mfderiv_coe p (smul_right_injective R2 (two_ne_zero' ℝ) h')
  isEmbedding := (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).isEmbedding.comp
    Topology.IsEmbedding.subtypeVal
  map_smul k p := (map_smul k (2 : ℝ) (p : R2)).symm
  injOn_disc p q v v' hv hv' h1 h1' h := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (mem_span_of_mem_normal p v hv)
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 (mem_span_of_mem_normal q v' hv')
    have hp : ‖(p : R2)‖ = 1 := by simp
    have hq : ‖(q : R2)‖ = 1 := by simp
    rw [norm_smul, hp, mul_one, Real.norm_eq_abs] at h1
    rw [norm_smul, hq, mul_one, Real.norm_eq_abs] at h1'
    have ha := abs_le.1 h1
    have hb := abs_le.1 h1'
    have he : (2 + a) • (p : R2) = (2 + b) • (q : R2) := by rw [add_smul, add_smul]; exact h
    have hn := congrArg norm he
    rw [norm_smul, norm_smul, hp, hq, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by linarith), abs_of_pos (by linarith)] at hn
    have hab : a = b := by linarith
    subst hab
    have hpq : (p : R2) = q := smul_right_injective R2 (by linarith : (2 + a) ≠ 0) he
    exact ⟨Subtype.ext hpq, by rw [hpq]⟩

/-- `C₂ = ℤˣ` acting on the circle `S¹ ⊂ ℝ²` by the antipodal map `p ↦ -p`. -/
instance circleSignAction : MulAction ℤˣ circle where
  smul u p := ⟨((u : ℤ) : ℝ) • (p : R2), by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp⟩
  one_smul p := Subtype.ext (by
    change (((1 : ℤˣ) : ℤ) : ℝ) • (p : R2) = p
    simp)
  mul_smul u v p := Subtype.ext (by
    change (((u * v : ℤˣ) : ℤ) : ℝ) • (p : R2) = ((u : ℤ) : ℝ) • (((v : ℤ) : ℝ) • (p : R2))
    rw [smul_smul]; push_cast; ring_nf)

/-- The sign representation of `C₂ = ℤˣ` on `ℝ²`, `u ↦ u · 1`. -/
def signRep : ℤˣ →* Matrix.GeneralLinearGroup (Fin 2) ℝ :=
  Units.map (Int.castRingHom (Matrix (Fin 2) (Fin 2) ℝ)).toMonoidHom

/-- The sign representation acts by the scalar `u`. -/
theorem signRep_mulVec (u : ℤˣ) (v : Fin 2 → ℝ) :
    (signRep u : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = ((u : ℤ) : ℝ) • v := by
  simp [signRep, Matrix.intCast_mulVec]

/-- The radial retraction `ℝ² - 0 → S¹`, `v ↦ v/|v|`. -/
def radial (v : {v : Fin 2 → ℝ | v ≠ 0}) : circle :=
  ⟨‖WithLp.toLp 2 (v : Fin 2 → ℝ)‖⁻¹ • WithLp.toLp 2 (v : Fin 2 → ℝ), by
    have : WithLp.toLp 2 (v : Fin 2 → ℝ) ≠ 0 := by
      intro h; exact v.2 (by simpa using congrArg WithLp.ofLp h)
    simp [norm_smul, this]⟩

/-- The circle `S¹` with the antipodal action of `C₂ = ℤˣ` is a `G`-ENR: the `C₂`-retract of the
invariant open `ℝ² - 0` of the sign representation `ℝ² = 2σ` under the radial retraction. A smooth
compact `G`-manifold, non-degenerate (a nontrivial
group acting freely on a positive-dimensional space). Catches a `G`-ENR that demands the
retraction on all of `ℝⁿ` (a retraction `ℝ² → S¹` would be continuous and split `S¹ → ℝ²`).
Catalogue: ht-def-g-enr-equivariant-euclidean-neighborhood-retract. -/
theorem isGENR_circle : IsGENR ℤˣ circle := by
  refine ⟨2, signRep, {v | v ≠ 0}, fun u v hv => ?_, fun p => WithLp.ofLp (p : R2), fun p => ?_,
    radial, ?_, isOpen_ne, ?_, ?_, fun p => ?_, fun u p => ?_, fun u v => ?_⟩
  · rw [signRep_mulVec]
    rcases Int.units_eq_one_or u with rfl | rfl <;> simpa using hv
  · intro h
    have : (p : R2) = 0 := by
      have := congrArg (WithLp.toLp 2) h
      simpa using this
    have hp := p.2
    rw [this] at hp
    simp at hp
  · simp only [signRep_mulVec]
    exact ((continuous_of_discreteTopology (f := fun n : ℤ => (n : ℝ))).comp
      (Units.continuous_val.comp continuous_fst)).smul continuous_snd
  · exact (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
  · refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun v : {v : Fin 2 → ℝ | v ≠ 0} => WithLp.toLp 2 (v : Fin 2 → ℝ) :=
      (PiLp.continuous_toLp 2 _).comp continuous_subtype_val
    refine ((hc.norm).inv₀ fun v => ?_).smul hc
    rw [norm_ne_zero_iff]
    intro h; exact v.2 (by simpa using congrArg WithLp.ofLp h)
  · apply Subtype.ext
    simp [radial]
  · change WithLp.ofLp (((u : ℤ) : ℝ) • (p : R2)) = _
    rw [signRep_mulVec]
    rfl
  · apply Subtype.ext
    change _ = ((u : ℤ) : ℝ) • (((radial v) : circle) : R2)
    simp only [radial, signRep_mulVec]
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp

abbrev realInfty : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ (Set.range fun n : ℕ => lp.single 2 n (1 : ℝ))

theorem orthonormal_lpSingle : Orthonormal ℝ fun n : ℕ => lp.single 2 n (1 : ℝ) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : i = j
  · subst h
    rw [Pi.single_eq_same, if_pos rfl, real_inner_self_eq_norm_sq, norm_one, one_pow]
  · rw [Pi.single_eq_of_ne h, inner_zero_right, if_neg h]

theorem isUniverse_realInfty : CoordinateFree.IsUniverse realInfty :=
  ⟨(rank_span orthonormal_lpSingle.linearIndependent).trans
    ((Cardinal.mk_range_eq _ orthonormal_lpSingle.linearIndependent.injective).trans
      Cardinal.mk_nat)⟩

/-- In a universe, every finite-dimensional inner-product space embeds isometrically orthogonally
to any finite-dimensional subspace. -/
theorem exists_isometry_orthogonal {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CoordinateFree.IsUniverse U] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (W : Submodule ℝ U) [FiniteDimensional ℝ W] :
    ∃ f : V →ₗᵢ[ℝ] U, ∀ v, f v ∈ Wᗮ := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hc : IsCompl W Wᗮ := Submodule.isCompl_orthogonal W
  have hr := Submodule.rank_sup_add_rank_inf_eq W Wᗮ
  rw [hc.sup_eq_top, hc.inf_eq_bot, rank_top, rank_bot, add_zero,
    CoordinateFree.IsUniverse.rank_eq_aleph0 (U := U)] at hr
  have hperp : (Module.finrank ℝ V : Cardinal) ≤ Module.rank ℝ Wᗮ := by
    by_contra h
    exact (Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 ℝ W)
      ((not_le.1 h).trans Cardinal.natCast_lt_aleph0)).ne hr.symm
  obtain ⟨s, hs, hli⟩ := le_rank_iff_exists_linearIndependent_finset.1 hperp
  have hS : Module.finrank ℝ (Submodule.span ℝ (s : Set Wᗮ)) = Module.finrank ℝ V := by
    rw [finrank_span_finset_eq_card hli, hs]
  let e : V ≃ₗᵢ[ℝ] Submodule.span ℝ (s : Set Wᗮ) := (stdOrthonormalBasis ℝ V).repr.trans
    ((stdOrthonormalBasis ℝ (Submodule.span ℝ (s : Set Wᗮ))).reindex (finCongr hS)).repr.symm
  exact ⟨Wᗮ.subtypeₗᵢ.comp ((Submodule.span ℝ (s : Set Wᗮ)).subtypeₗᵢ.comp e.toLinearIsometry),
    fun v => ((e v : Submodule.span ℝ (s : Set Wᗮ)) : Wᗮ).2⟩

/-- `ℝ^∞` with the (trivial) action of the trivial group. -/
def unitUniverse : CoordinateFree.GUniverse Unit realInfty where
  act := 1
  continuous_act _ := continuous_const
  isUniverse := isUniverse_realInfty
  exists_invariant_le W hW := ⟨W, hW, fun _ _ hv => hv, le_rfl⟩
  exists_fixed := ⟨⟨lp.single 2 0 1, Submodule.subset_span (Set.mem_range_self 0)⟩,
    fun h => orthonormal_lpSingle.ne_zero 0 (congrArg Subtype.val h), fun _ => rfl⟩
  exists_copy V W hV hW _ :=
    let ⟨f, hf⟩ := @exists_isometry_orthogonal _ _ _ isUniverse_realInfty V _ _ hV W hW
    ⟨f, fun _ v v' h => show f v' = f v from congrArg f (Subtype.ext h), hf⟩

/-- `ℝ^∞` is a complete universe of the trivial group: every finite-dimensional representation
embeds. -/
theorem isComplete_unitUniverse : unitUniverse.IsComplete := by
  intro V _ _ _ ρ _
  have := isUniverse_realInfty
  obtain ⟨f, -⟩ := exists_isometry_orthogonal V (⊥ : Submodule ℝ realInfty)
  exact ⟨f, fun g v => by rw [Subsingleton.elim g 1, map_one, map_one]; rfl⟩

/-- The frame `e₀, …, e_{n-1}` of `ℝ^∞`, with the trivial representation. -/
def frameStd (n : ℕ) : OrthogonalGSpectrum.Frame realInfty unitUniverse.act where
  n := n
  v i := ⟨lp.single 2 (i : ℕ) 1, Submodule.subset_span (Set.mem_range_self _)⟩
  orthonormal := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [Submodule.coe_inner]
    exact (orthonormal_iff_ite.1 orthonormal_lpSingle i j).trans (if_congr Fin.val_inj rfl rfl)
  ρ := 1
  frame_equivariant g y := by
    rw [Subsingleton.elim g 1, map_one, map_one]
    simp only [OneMemClass.coe_one, Matrix.one_mulVec, LinearIsometryEquiv.coe_one, id_eq]

/-- The identity of `Sⁿ`, a based map at the frame `e₀, …, e_{n-1}`. -/
noncomputable def idGMapStd (n : ℕ) : OrthogonalGSpectrum.GMap pointSphere (frameStd n).ρ :=
  ⟨id, continuous_id, rfl, fun g u => by
    rw [Subsingleton.elim g 1]
    rfl⟩

/-- Over a complete universe, `A(e) = π₀^e(𝕊)` has classes given at frames `V ∈ s(U)` of every
dimension `n`: there is a complete universe of the trivial group and, for each `n`, a class of
`A(e)` represented by a based map at an `n`-dimensional frame (so the universe is not `0`).
Catches the universe untied from `G` (the zero universe, which `BurnsideRing` admits).
Catalogue: ht-def-burnside-ring-3. -/
theorem completeBurnsideRing_exists_frame_dim :
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℝ U)
      (𝒰 : CoordinateFree.GUniverse Unit U) (h𝒰 : 𝒰.IsComplete)
      (S : OrthogonalGSpectrum.SuspensionSpectrum.{0} (G := Unit) Unit),
      ∀ n : ℕ, ∃ (x : OrthogonalGSpectrum.CompleteBurnsideRing U 𝒰 h𝒰 S) (F : _) (f : _),
        x = Quot.mk _ ⟨F, f⟩ ∧ OrthogonalGSpectrum.Frame.n F = n :=
  ⟨realInfty, inferInstance, inferInstance, unitUniverse, isComplete_unitUniverse,
    pointSuspension, fun n => ⟨_, frameStd n, idGMapStd n, rfl, rfl⟩⟩

end DoubleCosetSanity
