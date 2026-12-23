import Canon.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPointHomotopy

open CategoryTheory OnePoint Filter Topology
open scoped Matrix

universe u

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
local notation "𝕊" n:max => OnePoint (Fin n → ℝ)

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPointHomotopy

open OrthogonalGSpectrum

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

/-- The sphere spectrum with the trivial action of a topological group `G`. -/
def trivialSphere (G : Type) [Group G] [TopologicalSpace G] : OrthogonalGSpectrum.{0} G :=
  ⟨Action.trivial G sphere, fun _ => continuous_snd⟩

/-- The sign representation `σ : ℤˣ →* O(1)`, `±1 ↦ (±1)`. -/
def signO1 : ℤˣ →* O(1) where
  toFun u := if u = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp

/-- For `G = C₂ = ℤˣ`, `V = σ` the sign representation and `X = 𝕊` the sphere spectrum, the based
map `S^{σ^{C₂}} = S⁰ = {0, ∞} → 𝕊(σ)^{C₂}` restricting the identity `S^σ → 𝕊(σ)`: the
representative `f^G` of `Φ^{C₂}(1)` (Schwede, Global homotopy theory, Definition 3.3.1 and
(3.3.2)). -/
def signFixedMap : FixedMap (trivialSphere ℤˣ) signO1 where
  toFun u := u.1
  continuous_toFun := continuous_subtype_val
  map_infty := rfl
  fixed u g := u.2 g

/-- `signFixedMap` is the inclusion `{0, ∞} ⊆ S¹`: not constant, `0 ↦ 0`. -/
theorem signFixedMap_zero (h : ((0 : Fin 1 → ℝ) : 𝕊 1) ∈ sphereFixed signO1) :
    signFixedMap.toFun ⟨_, h⟩ = ((0 : Fin 1 → ℝ) : 𝕊 1) ∧
      signFixedMap.toFun ⟨_, h⟩ ≠ (trivialSphere ℤˣ).obj.V.base 1 :=
  ⟨rfl, OnePoint.coe_ne_infty _⟩

section Weyl

variable {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
  (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] (ρU : G →* (U ≃ₗᵢ[ℝ] U))
  (H : Subgroup G) (X : OrthogonalGSpectrum.{u} G)

omit [ContinuousMul G] in
/-- Two framed maps on equal frames (same `n`) with agreeing values have the same class. -/
theorem geometric_mk_congr {K : Type} [Group K] [TopologicalSpace K]
    {ρK : K →* (U ≃ₗᵢ[ℝ] U)} (Y : OrthogonalGSpectrum.{u} K) {n : ℕ} {v v' : Fin n → U}
    {o : Orthonormal ℝ v} {o' : Orthonormal ℝ v'} {ρ ρ' : K →* O(n)}
    {e : ∀ g (y : Fin n → ℝ), ∑ i, ((ρ g : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) i • v i =
      ρK g (∑ i, y i • v i)}
    {e' : ∀ g (y : Fin n → ℝ), ∑ i, ((ρ' g : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) i • v' i =
      ρK g (∑ i, y i • v' i)}
    (hv : v = v') (hρ : ρ = ρ') (f : FixedMap Y ρ) (f' : FixedMap Y ρ')
    (hf : ∀ u u', u.1 = u'.1 → f.toFun u = f'.toFun u') :
    (Quot.mk (GeometricRel U ρK Y) ⟨⟨n, v, o, ρ, e⟩, f⟩ :
      geometricFixedPointHomotopyGroupZero U ρK Y) = Quot.mk _ ⟨⟨n, v', o', ρ', e'⟩, f'⟩ := by
  subst hv hρ
  exact congrArg (fun g : FixedMap Y ρ => (Quot.mk (GeometricRel U ρK Y) ⟨⟨n, v, o, ρ, e⟩, g⟩ :
    geometricFixedPointHomotopyGroupZero U ρK Y)) (FixedMap.ext (funext fun u => hf u u rfl))

/-- `1⋆ = id`. -/
theorem weylTranslation_one (x) : weylTranslation U ρU H 1 X x = x := by
  change Quot (GeometricRel U (ρU.comp H.subtype) _) at x
  induction x using Quot.ind with
  | mk p =>
  obtain ⟨⟨n, v, o, ρ, e⟩, f⟩ := p
  refine geometric_mk_congr U _ ?_ ?_ _ _ fun u u' h => ?_
  · funext i; simp
  · ext k : 1
    have hk : weylConj H 1 k = k := Subtype.ext (show ((1 : G))⁻¹ * (k : G) * 1 = k by simp)
    simp only [MonoidHom.comp_apply, hk]
  · show (X.obj.ρ (1 : G)).f n _ = _
    rw [map_one]
    exact congrArg f.toFun (Subtype.ext h)

omit [ContinuousMul G] in
/-- `σ_{0,n} : S⁰ ∧ X n → X n` is the identity (the block swap `ℝⁿ ⊕ ℝ⁰ ≅ ℝ⁰ ⊕ ℝⁿ` is `1`). -/
theorem structureMap_zero_left (Y : OrthogonalSpectrum.{u}) (n : ℕ) (h : 0 + n = n)
    (a : Fin 0 → ℝ) (x : Y.X n) : OrthogonalSpectrum.blockStructureMap Y 0 n n h (a : 𝕊 0) x = x := by
  have hp : ((finCongr h).symm.trans (finAddFlip.trans (finCongr (show n + 0 = n by omega))) :
      Equiv.Perm (Fin n)) = 1 := by
    ext ⟨i, hi⟩
    simp only [Equiv.trans_apply, finCongr_symm, finCongr_apply, Equiv.Perm.coe_one, id_eq]
    rw [show Fin.cast h.symm ⟨i, hi⟩ = (⟨i, by omega⟩ : Fin (0 + n)) from rfl,
      finAddFlip_apply_mk_right (Nat.zero_le i)]
    simp
  have hb : OrthogonalSpectrum.blockSwap 0 n n h = 1 := by
    apply Subtype.ext
    simp only [OrthogonalSpectrum.blockSwap, hp, Matrix.permMatrix_one]
    rfl
  rw [OrthogonalSpectrum.blockStructureMap, hb, Y.act_one, Subsingleton.elim a 0]
  exact Y.σ_zero n x

/-- `(ab)⋆ = a⋆ ∘ b⋆`. -/
theorem weylTranslation_mul (a b : Subgroup.normalizer (H : Set G)) (x) :
    weylTranslation U ρU H (a * b) X x =
      weylTranslation U ρU H a X (weylTranslation U ρU H b X x) := by
  change Quot (GeometricRel U (ρU.comp H.subtype) _) at x
  induction x using Quot.ind with
  | mk p =>
  obtain ⟨⟨n, v, o, ρ, e⟩, f⟩ := p
  refine geometric_mk_congr U _ ?_ ?_ _ _ fun u u' h => ?_
  · funext i; simp only [Subgroup.coe_mul, map_mul]; rfl
  · ext k : 1
    have hk : weylConj H (a * b) k = weylConj H b (weylConj H a k) :=
      Subtype.ext (show ((a : G) * b)⁻¹ * (k : G) * ((a : G) * b) =
        (b : G)⁻¹ * ((a : G)⁻¹ * k * a) * b by group)
    simp only [MonoidHom.comp_apply, hk]; rfl
  · show (X.obj.ρ ((a : G) * b)).f n _ = (X.obj.ρ (a : G)).f n ((X.obj.ρ (b : G)).f n _)
    rw [map_mul, End.mul_def]
    exact congrArg (fun y => (X.obj.ρ (a : G)).f n ((X.obj.ρ (b : G)).f n y))
      (congrArg f.toFun (Subtype.ext h))

omit [TopologicalSpace G] [ContinuousMul G] in
/-- The equivariance `n · (c_n(k) · u) = k · (n · u)` of `n· : c_n^*U → U`. -/
theorem weyl_equivariant (k : Subgroup.normalizer (H : Set G)) (k₁ : H) (u : U) :
    (ρU k).toLinearIsometry ((ρU.comp H.subtype) (weylConj H k k₁) u) =
      (ρU.comp H.subtype) k₁ ((ρU k).toLinearIsometry u) := by
  have hw : ((weylConj H k k₁ : H) : G) = (k : G)⁻¹ * k₁ * k := rfl
  have h := congrArg (fun g => ρU g u) (show (k : G) * ((k : G)⁻¹ * k₁ * k) = k₁ * k by group)
  simp only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply] at h
  simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype, hw, map_mul,
    LinearIsometryEquiv.coe_mul, Function.comp_apply,
    LinearIsometryEquiv.coe_toLinearIsometry] using h

open Classical in
/-- `h⋆ = id` for `h ∈ H`: `[hV, l_h ∘ f] = [V, f]`, the frame `hV` being the frame of `V` changed
by `ρ(h)⁻¹` (a stabilization with `m = 0`). -/
theorem weylTranslation_of_mem (k : Subgroup.normalizer (H : Set G)) (hk : (k : G) ∈ H) (x) :
    weylTranslation U ρU H k X x = x := by
  change Quot (GeometricRel U (ρU.comp H.subtype) _) at x
  induction x using Quot.ind with
  | mk p =>
  obtain ⟨F, f⟩ := p
  let k' : H := ⟨k, hk⟩
  have hc : weylConj H k k' = k' := Subtype.ext (show (k : G)⁻¹ * k * k = k by group)
  have memF : ∀ z : 𝕊 F.n,
      (∀ g : H, OnePoint.map ((F.ρ (weylConj H k g) : O(F.n)) : Matrix _ _ ℝ).mulVec z = z) →
      z ∈ sphereFixed F.ρ ∧ OnePoint.map ((F.ρ k' : O(F.n)) : Matrix _ _ ℝ).mulVec z = z :=
    fun z hz => ⟨fun g => by
      have := hz ⟨(k : G) * g * (k : G)⁻¹, H.mul_mem (H.mul_mem hk g.2) (H.inv_mem hk)⟩
      have hc' : weylConj H k ⟨(k : G) * g * (k : G)⁻¹,
          H.mul_mem (H.mul_mem hk g.2) (H.inv_mem hk)⟩ = g :=
        Subtype.ext (show (k : G)⁻¹ * ((k : G) * g * (k : G)⁻¹) * k = g by group)
      rwa [hc'] at this, by simpa only [hc] using hz k'⟩
  let e : 𝕊 F.n → X.obj.V.X F.n := fun z =>
    if hz : z ∈ sphereFixed F.ρ then f.toFun ⟨z, hz⟩ else X.obj.V.base F.n
  let F' := F.pullback (weylConj H k) (ρU k).toLinearIsometry (weyl_equivariant U ρU H k)
  refine Eq.symm (Quot.sound ?_)
  refine GeometricRel.stabilization F F' 0 (zero_add F.n) (F.ρ k'⁻¹) f _ (fun y => ?_) e
    (fun u => dif_pos u.2) ?_
  · have hy : (Fin.append (0 : Fin 0 → ℝ) y ∘ Fin.cast (zero_add F.n).symm) = y := by
      funext i; simp [Fin.append_left_nil]
    have hm : (F.ρ k' : Matrix (Fin F.n) (Fin F.n) ℝ) * (F.ρ k'⁻¹ : Matrix _ _ ℝ) = 1 :=
      congrArg Subtype.val (show F.ρ k' * F.ρ k'⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])
    have h1 := F.frame_equivariant k' ((F.ρ k'⁻¹ : Matrix (Fin F.n) (Fin F.n) ℝ) *ᵥ y)
    rw [Matrix.mulVec_mulVec, hm, Matrix.one_mulVec] at h1
    change ∑ i, ((F.ρ k'⁻¹ : Matrix (Fin F.n) (Fin F.n) ℝ) *ᵥ
      (Fin.append (0 : Fin 0 → ℝ) y ∘ Fin.cast (zero_add F.n).symm)) i •
        (ρU k) (F.v i) = ∑ i, y i • F.v i
    rw [hy, h1]
    simp [map_sum, map_smul]
    rfl
  · rintro ⟨z, hz⟩
    obtain ⟨hmem, hu⟩ := memF z hz
    induction z using OnePoint.rec with
    | infty =>
      exact (congrArg ((X.obj.ρ (k : G)).f F.n) f.map_infty).trans ((X.obj.ρ (k : G)).f_base _)
    | coe u =>
      have hu' : (F.ρ k' : Matrix (Fin F.n) (Fin F.n) ℝ) *ᵥ u = u := OnePoint.coe_injective hu
      have hv : (fun j => ((((F.ρ k'⁻¹)⁻¹ : O(F.n)) : Matrix (Fin F.n) (Fin F.n) ℝ) *ᵥ u)
          (Fin.cast (zero_add F.n) (Fin.natAdd 0 j))) = u := by
        funext j
        rw [show Fin.cast (zero_add F.n) (Fin.natAdd 0 j) = j from Fin.ext (by simp), map_inv,
          inv_inv, hu']
      have h1 := congrArg (X.obj.V.act F.n (F.ρ k'⁻¹)) (f.fixed ⟨_, hmem⟩ k')
      change X.obj.V.act F.n (F.ρ k'⁻¹) (X.obj.V.act F.n (F.ρ k')
        ((X.obj.ρ (k : G)).f F.n (f.toFun ⟨_, hmem⟩))) = _ at h1
      rw [← X.obj.V.act_mul, ← map_mul, inv_mul_cancel, map_one, X.obj.V.act_one] at h1
      refine Eq.trans (b := (X.obj.ρ (k : G)).f F.n (f.toFun ⟨_, hmem⟩)) rfl (h1.trans ?_)
      refine Eq.trans ?_ (rfl : X.obj.V.act F.n (F.ρ k'⁻¹)
        (OrthogonalSpectrum.blockStructureMap X.obj.V 0 F.n F.n (zero_add F.n) _ (e _)) = _)
      rw [structureMap_zero_left]
      exact congrArg (X.obj.V.act F.n (F.ρ k'⁻¹))
        ((congrArg (fun w : Fin F.n → ℝ => e (w : 𝕊 F.n)) hv).trans (dif_pos hmem)).symm

/-- The `W_G H`-action on `Φ^H_0(X)`, `[n] • x = n⋆ x`, for every `G`, `H ≤ G` and `X`: well
defined by `weylTranslation_of_mem`, an action by `weylTranslation_one`/`weylTranslation_mul`. -/
def weylActionOf : WeylAction U ρU H X where
  smul w := Quotient.liftOn' w (fun n => weylTranslation U ρU H n X) fun a b hab => by
    funext x
    have hab' : ((a⁻¹ * b : Subgroup.normalizer (H : Set G)) : G) ∈ H :=
      Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 hab)
    calc weylTranslation U ρU H a X x
        = weylTranslation U ρU H a X (weylTranslation U ρU H (a⁻¹ * b) X x) := by
          rw [weylTranslation_of_mem U ρU H X _ hab']
      _ = weylTranslation U ρU H b X x := by
          rw [← weylTranslation_mul, mul_inv_cancel_left]
  one_smul x := weylTranslation_one U ρU H X x
  mul_smul a b x := by
    induction a using QuotientGroup.induction_on with
    | H a =>
    induction b using QuotientGroup.induction_on with
    | H b => exact weylTranslation_mul U ρU H X a b x
  smul_mk _ _ := rfl

end Weyl

/-- The sign representation of `ℤˣ = C₂` on `ℝ`: `±1` acts by `x ↦ ±x`. -/
def signIsometry : ℤˣ →* (ℝ ≃ₗᵢ[ℝ] ℝ) where
  toFun u := if u = 1 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      ext <;> simp [LinearIsometryEquiv.mul_def]

/-- The first factor `C₂ × 1` of the Klein four-group `C₂ × C₂ = ℤˣ × ℤˣ`; its Weyl group is the
second factor `C₂`. -/
def kleinFirst : Subgroup (ℤˣ × ℤˣ) := (⊤ : Subgroup ℤˣ).prod ⊥

/-- For `G = C₂ × C₂`, `H = C₂ × 1` (Weyl group `W_G H ≅ C₂`), the universe `U = ℝ` with `G`
acting through the sign of the second factor and `X = 𝕊` the sphere spectrum, the action of
`W_G H` on `Φ^H_0(𝕊)` by the translations `n⋆ = (l_n)_* ∘ (c_n)^*` (Schwede, Global homotopy
theory, Remark 3.3.6). -/
def kleinWeylAct :
    WeylAction ℝ (signIsometry.comp (MonoidHom.snd ℤˣ ℤˣ)) kleinFirst (trivialSphere (ℤˣ × ℤˣ)) :=
  weylActionOf _ _ _ _

/-- The Weyl group of `kleinFirst` is not trivial: `(1, -1)` is not in `C₂ × 1`. -/
theorem kleinFirst_weyl_nontrivial :
    (QuotientGroup.mk ⟨((1 : ℤˣ), (-1 : ℤˣ)), Subgroup.mem_normalizer_iff.2 fun h => by
        simp only [mul_comm _ h, mul_inv_cancel_right]⟩ :
      Subgroup.normalizer (kleinFirst : Set (ℤˣ × ℤˣ)) ⧸
        kleinFirst.subgroupOf (Subgroup.normalizer (kleinFirst : Set (ℤˣ × ℤˣ)))) ≠ 1 := by
  rw [Ne, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  simp [kleinFirst, Subgroup.mem_prod]

end HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPointHomotopy
