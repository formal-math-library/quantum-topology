import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.ModelStructure
import Mathlib.Algebra.Ring.Int.Units

open CategoryTheory OnePoint Topology

open scoped Matrix

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.Diagram.ModelStructure

section SphereSpectrum

open Filter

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
def sphereSpectrum : OrthogonalSpectrum.{0} where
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

end SphereSpectrum

section Tensor

open ContAction ContAction.Based OrthogonalGSpectrum

theorem spectrumHom_ext {X Y : OrthogonalSpectrum.{0}} {φ ψ : X ⟶ Y} (h : φ.f = ψ.f) : φ = ψ := by
  cases φ; cases ψ; cases h; rfl

variable {G : Type} [Group G] [TopologicalSpace G]

theorem rho_one_apply (X : OrthogonalGSpectrum.{0} G) (n : ℕ) (x : X.obj.V.X n) :
    (X.obj.ρ 1).f n x = x := by
  rw [map_one]; rfl

theorem rho_mul_apply (X : OrthogonalGSpectrum.{0} G) (g h : G) (n : ℕ) (x : X.obj.V.X n) :
    (X.obj.ρ (g * h)).f n x = (X.obj.ρ g).f n ((X.obj.ρ h).f n x) := by
  rw [map_mul]; rfl

theorem bact_pt (K : Based G) (g : G) : act K g (pt K) = pt K :=
  (ConcreteCategory.congr_hom (K.hom.hom.comm g) PUnit.unit).symm

theorem bact_one (K : Based G) (a : K.right.obj.V) : act K 1 a = a := by
  simp [act, Action.ρ_one]

theorem bact_mul (K : Based G) (g h : G) (a : K.right.obj.V) :
    act K (g * h) a = act K g (act K h a) := by
  simp [act, map_mul, End.mul_def]

/-- `f ∧ k : X ∧ Y → X' ∧ Y'` for based maps `f`, `k`. -/
def smashMap {X Y X' Y' : Type*} {x₀ : X} {y₀ : Y} {x₀' : X'} {y₀' : Y'} (f : X → X')
    (k : Y → Y') (hf : f x₀ = x₀') (hk : k y₀ = y₀') :
    SmashProduct x₀ y₀ → SmashProduct x₀' y₀' :=
  Quot.map (Prod.map f k) fun p q ⟨hp, hq⟩ =>
    ⟨by rcases hp with h | h <;> simp [h, hf, hk], by rcases hq with h | h <;> simp [h, hf, hk]⟩

theorem continuous_smashMap {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] {x₀ : X} {y₀ : Y} {x₀' : X'} {y₀' : Y'}
    {f : X → X'} {k : Y → Y'} (hf : f x₀ = x₀') (hk : k y₀ = y₀') (hfc : Continuous f)
    (hkc : Continuous k) : Continuous (smashMap f k hf hk) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (hfc.prodMap hkc))

theorem smash_mk_left {X Y : Type*} (x₀ : X) (y₀ : Y) (y : Y) :
    SmashProduct.mk x₀ y₀ x₀ y = SmashProduct.base x₀ y₀ :=
  Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩

theorem smash_mk_right {X Y : Type*} (x₀ : X) (y₀ : Y) (x : X) :
    SmashProduct.mk x₀ y₀ x y₀ = SmashProduct.base x₀ y₀ :=
  Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩

variable (X : OrthogonalGSpectrum.{0} G) (K : Based G)

/-- The tensor `X ∧ K` levelwise: `(X ∧ K)(n) = X n ∧ K`, `O(n)` acting on `X n`, `σ` on `X n`. -/
def tensorSpectrum : OrthogonalSpectrum.{0} where
  X n := SmashProduct (X.obj.V.base n) (pt K)
  base n := SmashProduct.base _ _
  act n B := smashMap (X.obj.V.act n B) id (X.obj.V.act_base n B) rfl
  σ n m k h z v := smashMap (fun x => X.obj.V.σ n m k h x v) id (X.obj.V.σ_base n m k h v) rfl z
  act_one n z := by
    rcases z with ⟨x, a⟩
    exact congrArg (fun y => SmashProduct.mk _ (pt K) y a) (X.obj.V.act_one n x)
  act_mul n B C z := by
    rcases z with ⟨x, a⟩
    exact congrArg (fun y => SmashProduct.mk _ (pt K) y a) (X.obj.V.act_mul n B C x)
  act_base n B := congrArg (fun y => SmashProduct.mk _ (pt K) y (pt K)) (X.obj.V.act_base n B)
  continuous_act n := by
    refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
    exact continuous_quot_mk.comp (((X.obj.V.continuous_act n).comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))
  continuous_σ n m k h := by
    refine isQuotientMap_quot_mk.continuous_lift_prod_left ?_
    exact continuous_quot_mk.comp (((X.obj.V.continuous_σ n m k h).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_snd.comp continuous_fst))
  σ_base n m k h v :=
    congrArg (fun y => SmashProduct.mk _ (pt K) y (pt K)) (X.obj.V.σ_base n m k h v)
  σ_infty n m k h z := by
    rcases z with ⟨x, a⟩
    exact (congrArg (fun y => SmashProduct.mk _ (pt K) y a) (X.obj.V.σ_infty n m k h x)).trans
      (smash_mk_left _ _ a)
  σ_zero n z := by
    rcases z with ⟨x, a⟩
    exact congrArg (fun y => SmashProduct.mk _ (pt K) y a) (X.obj.V.σ_zero n x)
  σ_assoc n m p k l h₁ h₂ z a b := by
    rcases z with ⟨x, c⟩
    exact congrArg (fun y => SmashProduct.mk _ (pt K) y c) (X.obj.V.σ_assoc n m p k l h₁ h₂ x a b)
  σ_equivariant n m k h A B C hC z v := by
    rcases z with ⟨x, a⟩
    exact congrArg (fun y => SmashProduct.mk _ (pt K) y a)
      (X.obj.V.σ_equivariant n m k h A B C hC x v)

/-- `g ∧ g : X ∧ K → X ∧ K`, the diagonal action, a map of orthogonal spectra. -/
def tensorRho (g : G) : MatrixGroupSpectrum.Hom (tensorSpectrum X K) (tensorSpectrum X K) where
  f n := smashMap ((X.obj.ρ g).f n) (act K g) ((X.obj.ρ g).f_base n) (bact_pt K g)
  continuous_f n := continuous_smashMap _ _ ((X.obj.ρ g).continuous_f n) (act K g).continuous
  f_base n := by
    change SmashProduct.mk _ (pt K) _ _ = SmashProduct.mk _ (pt K) _ _
    rw [(X.obj.ρ g).f_base, bact_pt]
  f_act n B z := by
    rcases z with ⟨x, a⟩
    exact congrArg (fun y => SmashProduct.mk _ (pt K) y (act K g a)) ((X.obj.ρ g).f_act n B x)
  f_σ n m k h z v := by
    rcases z with ⟨x, a⟩
    exact congrArg (fun y => SmashProduct.mk _ (pt K) y (act K g a)) ((X.obj.ρ g).f_σ n m k h x v)

variable [DiscreteTopology G]

/-- The tensor `X ∧ K` of an orthogonal `G`-spectrum with a based `G`-space, `G` acting
diagonally.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §4, unnumbered, prose. -/
def tensorObj : OrthogonalGSpectrum.{0} G :=
  ⟨{ V := tensorSpectrum X K
     ρ := { toFun g := tensorRho X K g
            map_one' := spectrumHom_ext (funext fun n => funext fun z => by
              rcases z with ⟨x, a⟩
              change SmashProduct.mk _ (pt K) _ _ = SmashProduct.mk _ (pt K) _ _
              rw [rho_one_apply, bact_one])
            map_mul' g h := spectrumHom_ext (funext fun n => funext fun z => by
              rcases z with ⟨x, a⟩
              change SmashProduct.mk _ (pt K) _ _ = SmashProduct.mk _ (pt K) _ _
              rw [rho_mul_apply, bact_mul]) } },
    fun n => continuous_prod_of_discrete_left.2 fun g => (tensorRho X K g).continuous_f n⟩

variable {X K} {Y : OrthogonalGSpectrum.{0} G} {K' : Based G}

/-- The underlying continuous map of a based `G`-map. -/
def bmap (k : K ⟶ K') : C(K.right.obj.V, K'.right.obj.V) := TopCat.Hom.hom k.right.hom.hom

omit [DiscreteTopology G] in
theorem bmap_pt (k : K ⟶ K') : bmap k (pt K) = pt K' :=
  ConcreteCategory.congr_hom (congrArg (fun u => u.hom.hom) (Under.w k)) PUnit.unit

omit [DiscreteTopology G] in
theorem bmap_act (k : K ⟶ K') (g : G) (a : K.right.obj.V) :
    bmap k (act K g a) = act K' g (bmap k a) :=
  ConcreteCategory.congr_hom (k.right.hom.comm g) a

omit [DiscreteTopology G] in
theorem rho_comm (f : X ⟶ Y) (g : G) (n : ℕ) (x : X.obj.V.X n) :
    f.hom.hom.f n ((X.obj.ρ g).f n x) = (Y.obj.ρ g).f n (f.hom.hom.f n x) :=
  congrArg (fun u : X.obj.V ⟶ Y.obj.V => u.f n x) (f.hom.comm g)

omit [DiscreteTopology G] in
theorem gHom_ext {φ ψ : X ⟶ Y} (h : ∀ n x, φ.hom.hom.f n x = ψ.hom.hom.f n x) : φ = ψ := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  exact spectrumHom_ext (funext fun n => funext (h n))

/-- `f ∧ k : X ∧ K → Y ∧ K'`. -/
def tensorHom (f : X ⟶ Y) (k : K ⟶ K') : tensorObj X K ⟶ tensorObj Y K' :=
  ObjectProperty.homMk
    { hom :=
        { f n := smashMap (f.hom.hom.f n) (bmap k) (f.hom.hom.f_base n) (bmap_pt k)
          continuous_f n :=
            continuous_smashMap _ _ (f.hom.hom.continuous_f n) (bmap k).continuous
          f_base n := by
            change SmashProduct.mk _ (pt K') _ _ = SmashProduct.mk _ (pt K') _ _
            rw [f.hom.hom.f_base, bmap_pt]
          f_act n B z := by
            rcases z with ⟨x, a⟩
            exact congrArg (fun y => SmashProduct.mk _ (pt K') y (bmap k a))
              (f.hom.hom.f_act n B x)
          f_σ n m p h z v := by
            rcases z with ⟨x, a⟩
            exact congrArg (fun y => SmashProduct.mk _ (pt K') y (bmap k a))
              (f.hom.hom.f_σ n m p h x v) }
      comm g := spectrumHom_ext (funext fun n => funext fun z => by
        rcases z with ⟨x, a⟩
        exact congrArg₂ (SmashProduct.mk _ (pt K')) (rho_comm f g n x) (bmap_act k g a)) }

variable (G) in
/-- The smash `X ∧ K` of orthogonal `G`-spectra with based `G`-spaces, `(X ∧ K)(n) = X n ∧ K`
with the diagonal `G`-action, a functor in both variables (`G` discrete).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §4, unnumbered, prose. -/
def smashTensor : OrthogonalGSpectrum.{0} G ⥤ Based G ⥤ OrthogonalGSpectrum.{0} G where
  obj X :=
    { obj K := tensorObj X K
      map k := tensorHom (𝟙 X) k
      map_id _ := gHom_ext fun _ z => by rcases z with ⟨x, a⟩; rfl
      map_comp _ _ := gHom_ext fun _ z => by rcases z with ⟨x, a⟩; rfl }
  map f :=
    { app K := tensorHom f (𝟙 K)
      naturality _ _ _ := gHom_ext fun _ z => by rcases z with ⟨x, a⟩; rfl }
  map_id _ := NatTrans.ext (funext fun _ => gHom_ext fun _ z => by rcases z with ⟨x, a⟩; rfl)
  map_comp _ _ :=
    NatTrans.ext (funext fun _ => gHom_ext fun _ z => by rcases z with ⟨x, a⟩; rfl)

variable (G) in
/-- `S⁰ = ∗₊`, the unit of the smash. -/
abbrev sphereZero : Based G := addBasepoint.obj (point G)

instance : DiscreteTopology (sphereZero G).right.obj.V :=
  inferInstanceAs (DiscreteTopology (PUnit ⊕ PUnit))

/-- `x ∧ s ↦ x` (`s` the non-base point of `S⁰`), `↦ ∗` at the basepoint. -/
def unitVal (X : OrthogonalGSpectrum.{0} G) (n : ℕ)
    (p : X.obj.V.X n × (sphereZero G).right.obj.V) : X.obj.V.X n :=
  Sum.elim (fun _ => p.1) (fun _ => X.obj.V.base n) (p.2 : PUnit ⊕ PUnit)

omit [DiscreteTopology G] in
theorem unitVal_base (X : OrthogonalGSpectrum.{0} G) (n : ℕ)
    (p : X.obj.V.X n × (sphereZero G).right.obj.V)
    (hp : p.1 = X.obj.V.base n ∨ p.2 = pt (sphereZero G)) : unitVal X n p = X.obj.V.base n := by
  rcases p with ⟨x, _ | _⟩
  · rcases hp with h | h
    · exact h
    · cases h
  · rfl

/-- The levelwise unit map `X n ∧ S⁰ → X n`. -/
def unitFun (X : OrthogonalGSpectrum.{0} G) (n : ℕ) :
    SmashProduct (X.obj.V.base n) (pt (sphereZero G)) → X.obj.V.X n :=
  Quot.lift (unitVal X n) fun p q ⟨hp, hq⟩ =>
    (unitVal_base X n p hp).trans (unitVal_base X n q hq).symm

omit [DiscreteTopology G] in
theorem continuous_unitFun (X : OrthogonalGSpectrum.{0} G) (n : ℕ) :
    Continuous (unitFun X n) := by
  refine continuous_quot_lift _ (continuous_prod_of_discrete_right.2 fun s => ?_)
  rcases s with _ | _
  · exact continuous_id
  · exact continuous_const

variable (X) in
/-- The unit `X ∧ S⁰ ≅ X`, `x ∧ s ↦ x`. -/
def unitIso : tensorObj X (sphereZero G) ≅ X where
  hom := ObjectProperty.homMk
    { hom :=
        { f := unitFun X
          continuous_f := continuous_unitFun X
          f_base _ := rfl
          f_act n B z := by
            rcases z with ⟨x, _ | _⟩
            · rfl
            · exact (X.obj.V.act_base n B).symm
          f_σ n m k h z v := by
            rcases z with ⟨x, _ | _⟩
            · rfl
            · exact (X.obj.V.σ_base n m k h v).symm }
      comm g := spectrumHom_ext (funext fun n => funext fun z => by
        rcases z with ⟨x, _ | _⟩
        · rfl
        · exact ((X.obj.ρ g).f_base n).symm) }
  inv := ObjectProperty.homMk
    { hom :=
        { f n x := SmashProduct.mk _ (pt (sphereZero G)) x (Sum.inl PUnit.unit)
          continuous_f _ := continuous_quot_mk.comp (continuous_id.prodMk continuous_const)
          f_base _ := smash_mk_left _ _ _
          f_act _ _ _ := rfl
          f_σ _ _ _ _ _ _ := rfl }
      comm _ := rfl }
  hom_inv_id := gHom_ext fun _ z => by
    rcases z with ⟨x, _ | _⟩
    · rfl
    · exact (smash_mk_left _ _ _).trans (smash_mk_right _ _ _).symm
  inv_hom_id := rfl

variable (G) in
/-- The unit isomorphism `ε : X ∧ S⁰ ≅ X` of the smash tensor, natural in `X`. -/
def smashUnitIso : (smashTensor G).flip.obj (addBasepoint.obj (point G)) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X => unitIso X) fun f => gHom_ext fun n z => by
    rcases z with ⟨x, _ | _⟩
    · rfl
    · exact (f.hom.hom.f_base n).symm

end Tensor

section Block

/-- `O(k)`. -/
abbrev Orth (k : ℕ) : Type := Matrix.orthogonalGroup (Fin k) ℝ

/-- `Sᵏ = (ℝᵏ)⁺`. -/
abbrev Sph (k : ℕ) : Type := OnePoint (Fin k → ℝ)

/-- The block sum `A ⊕ B ∈ O(k)` of `A ∈ O(p)` and `B ∈ O(q)`, `p + q = k`. -/
def blockSum {p q k : ℕ} (h : p + q = k) (A : Orth p) (B : Orth q) : Orth k :=
  ⟨Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
    (Matrix.fromBlocks A.1 0 0 B.1), by
    have hA := (Matrix.mem_unitaryGroup_iff).1 A.2
    have hB := (Matrix.mem_unitaryGroup_iff).1 B.2
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex,
      Matrix.fromBlocks_conjTranspose, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp only [← Matrix.star_eq_conjTranspose, hA, hB, Matrix.conjTranspose_zero, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]⟩

theorem coe_blockSum {p q k : ℕ} (h : p + q = k) (A : Orth p) (B : Orth q) :
    ((blockSum h A B : Orth k) : Matrix (Fin k) (Fin k) ℝ) = Matrix.reindex
      (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
        (Matrix.fromBlocks A.1 0 0 B.1) := rfl

/-- Every vector of `ℝᵏ`, `p + q = k`, is a concatenation. -/
theorem exists_append {p q k : ℕ} (h : p + q = k) (w : Fin k → ℝ) :
    ∃ (a : Fin p → ℝ) (b : Fin q → ℝ), w = Fin.append a b ∘ Fin.cast h.symm := by
  subst h
  exact ⟨fun i => w (Fin.castAdd q i), fun i => w (Fin.natAdd p i), by
    rw [Fin.append_castAdd_natAdd]; rfl⟩

theorem orth_ext_append {p q k : ℕ} (h : p + q = k) {M N : Orth k}
    (hMN : ∀ a b, (M : Matrix (Fin k) (Fin k) ℝ) *ᵥ (Fin.append a b ∘ Fin.cast h.symm) =
      (N : Matrix (Fin k) (Fin k) ℝ) *ᵥ (Fin.append a b ∘ Fin.cast h.symm)) : M = N := by
  refine Subtype.ext (Matrix.toLin'.injective (LinearMap.ext fun w => ?_))
  obtain ⟨a, b, rfl⟩ := exists_append h w
  simpa only [Matrix.toLin'_apply] using hMN a b

theorem blockSum_mulVec' {p q k : ℕ} (h : p + q = k) (A : Orth p) (B : Orth q) (a : Fin p → ℝ)
    (b : Fin q → ℝ) : ((blockSum h A B : Orth k) : Matrix (Fin k) (Fin k) ℝ) *ᵥ
      (Fin.append a b ∘ Fin.cast h.symm) =
      Fin.append ((A : Matrix (Fin p) (Fin p) ℝ) *ᵥ a) ((B : Matrix (Fin q) (Fin q) ℝ) *ᵥ b) ∘
        Fin.cast h.symm :=
  blockSum_mulVec h _ _ a b

theorem blockSum_mul {p q k : ℕ} (h : p + q = k) (A A' : Orth p) (B B' : Orth q) :
    blockSum h A B * blockSum h A' B' = blockSum h (A * A') (B * B') :=
  orth_ext_append h fun a b => by
    rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, blockSum_mulVec', blockSum_mulVec',
      blockSum_mulVec', Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]

theorem blockSum_one {p q k : ℕ} (h : p + q = k) : blockSum h (1 : Orth p) (1 : Orth q) = 1 :=
  orth_ext_append h fun a b => by
    rw [blockSum_mulVec']; simp only [OneMemClass.coe_one, Matrix.one_mulVec]

theorem blockSum_of_eq {p q : ℕ} (h : p + q = p) (A : Orth p) (B : Orth q) :
    blockSum h A B = A := by
  obtain rfl : q = 0 := by omega
  refine orth_ext_append h fun a b => ?_
  rw [blockSum_mulVec']
  have e : ∀ (c : Fin p → ℝ) (b' : Fin 0 → ℝ), Fin.append c b' ∘ Fin.cast h.symm = c :=
    fun c b' => by funext i; simp [Fin.append_right_nil c b' rfl]
  rw [e, e]

theorem blockSum_assoc {n p j k q l : ℕ} (h₁ : n + p = k) (h : k + j = l) (h₃ : p + j = q)
    (h₂ : n + q = l) (A : Orth n) (B : Orth p) (C : Orth j) :
    blockSum h (blockSum h₁ A B) C = blockSum h₂ A (blockSum h₃ B C) := by
  have hv : ∀ (a : Fin n → ℝ) (b : Fin p → ℝ) (c : Fin j → ℝ),
      Fin.append (Fin.append a b ∘ Fin.cast h₁.symm) c ∘ Fin.cast h.symm =
        Fin.append a (Fin.append b c ∘ Fin.cast h₃.symm) ∘ Fin.cast h₂.symm := by
    intro a b c
    subst h₁ h₃
    funext i
    simp only [Function.comp_def, Fin.cast_eq_self]
    have := congrFun (Fin.append_assoc a b c) (Fin.cast h.symm i)
    simpa [Function.comp_def] using this
  refine orth_ext_append h₂ fun a w => ?_
  obtain ⟨b, c, rfl⟩ := exists_append h₃ w
  conv_lhs => rw [← hv, blockSum_mulVec', blockSum_mulVec', hv]
  rw [blockSum_mulVec', blockSum_mulVec']

theorem continuous_blockSum_left {p q k : ℕ} (h : p + q = k) (B : Orth q) :
    Continuous fun A : Orth p => blockSum h A B :=
  ((continuous_subtype_val.matrix_fromBlocks continuous_const continuous_const
    continuous_const).matrix_reindex _ _).subtype_mk _

theorem blockSum_mul_one {p q k : ℕ} (h : p + q = k) (A A' : Orth p) :
    blockSum h (A * A') (1 : Orth q) = blockSum h A 1 * blockSum h A' 1 := by
  rw [blockSum_mul, mul_one]

/-- `O(k)` is locally compact. -/
instance (k : ℕ) : LocallyCompactSpace (Orth k) := inferInstance

/-- `(A ⊕ B)(x ∧ v) = A x ∧ B v` on spheres. -/
theorem sphere_blockSum {p q k : ℕ} (h : p + q = k) (A : Orth p) (B : Orth q)
    (x : OnePoint (Fin p → ℝ)) (v : OnePoint (Fin q → ℝ)) :
    sphereSpectrum.act k (blockSum h A B) (sphereσ p q k h x v) =
      sphereσ p q k h (sphereSpectrum.act p A x) (sphereSpectrum.act q B v) :=
  (sphereSpectrum.σ_equivariant p q k h A B _ rfl x v).symm

theorem sphere_act_one {j : ℕ} (v : OnePoint (Fin j → ℝ)) : sphereSpectrum.act j 1 v = v :=
  sphereSpectrum.act_one j v

theorem map_one_mulVec {j : ℕ} (v : OnePoint (Fin j → ℝ)) :
    OnePoint.map ((1 : Orth j) : Matrix (Fin j) (Fin j) ℝ).mulVec v = v :=
  sphereSpectrum.act_one j v

/-- `∗ ∧ v = v` for the empty coordinate block. -/
theorem sphereσ_nil {p q : ℕ} (h : p + q = q) (x : Fin p → ℝ) (v : OnePoint (Fin q → ℝ)) :
    sphereσ p q q h (x : OnePoint (Fin p → ℝ)) v = v := by
  obtain rfl : p = 0 := by omega
  induction v using OnePoint.rec with
  | infty => rfl
  | coe b =>
    simp only [sphereσ, elim_some]
    congr 1
    funext i
    simp [Fin.append_left_nil x b rfl]

end Block

section Free

open ContAction ContAction.Based OrthogonalGSpectrum

/-- `σ(x, v) = x` for `v` in the empty coordinate block. -/
theorem spectrum_σ_of_eq (Y : OrthogonalSpectrum.{0}) {n m : ℕ} (h : n + m = n) (x : Y.X n)
    (w : Fin m → ℝ) : Y.σ n m n h x (w : Sph m) = x := by
  obtain rfl : m = 0 := by omega
  obtain rfl : w = 0 := Subsingleton.elim _ _
  exact Y.σ_zero n x

/-- `σ` only sees the coordinates, not how the dimension is spelled. -/
theorem spectrum_σ_cast (Y : OrthogonalSpectrum.{0}) {n m m' l : ℕ} (hm : m = m')
    (h : n + m = l) (h' : n + m' = l) (y : Y.X n) (w : Fin m → ℝ) :
    Y.σ n m' l h' y ((w ∘ Fin.cast hm.symm : Fin m' → ℝ) : Sph m') = Y.σ n m l h y (w : Sph m) := by
  subst hm; rfl

/-- `σ(σ(y, s), v) = σ(y, s ∧ v)`, also at `∞`. -/
theorem spectrum_σ_σ (Y : OrthogonalSpectrum.{0}) {n p j k l q : ℕ} (hk : n + p = k)
    (h : k + j = l) (h' : p + j = q) (hl : n + q = l) (y : Y.X n) (s : Sph p) (v : Sph j) :
    Y.σ k j l h (Y.σ n p k hk y s) v = Y.σ n q l hl y (sphereσ p j q h' s v) := by
  induction v using OnePoint.rec with
  | infty => rw [Y.σ_infty]; exact (Y.σ_infty _ _ _ _ _).symm
  | coe b =>
    induction s using OnePoint.rec with
    | infty => rw [Y.σ_infty, Y.σ_base]; exact (Y.σ_infty _ _ _ _ _).symm
    | coe c =>
      rw [Y.σ_assoc n p j k l hk h y c b]
      exact (spectrum_σ_cast Y h' _ hl y _).symm

variable {G : Type} [Group G] [TopologicalSpace G] (n : ℕ) (A : Based G)

/-- `O(k) × A × S^{k - n}`, of which `F_n A (k)` is a quotient. -/
abbrev FreePre (k : ℕ) : Type := Orth k × A.right.obj.V × Sph (k - n)

/-- The points collapsed to the basepoint of `F_n A (k)` (all of them for `k < n`). -/
def FreeDeg {k : ℕ} (p : FreePre n A k) : Prop := k < n ∨ p.2.1 = pt A ∨ p.2.2 = ∞

/-- `(C (1 ⊕ D), a, s) ∼ (C, a, D s)` for `D ∈ O(k - n)`, and the collapse. -/
def FreeRel (k : ℕ) (p q : FreePre n A k) : Prop :=
  (FreeDeg n A p ∧ FreeDeg n A q) ∨ ∃ (h : n + (k - n) = k) (C : Orth k) (D : Orth (k - n))
    (a : A.right.obj.V) (s : Sph (k - n)),
      p = (C * blockSum h 1 D, a, s) ∧ q = (C, a, sphereSpectrum.act (k - n) D s)

/-- `F_n A (k) = O(k)₊ ∧_{O(k - n)} (A ∧ S^{k - n})`, a point for `k < n`. -/
def FreeLevel (k : ℕ) : Type := Quot (FreeRel n A k)

instance (k : ℕ) : TopologicalSpace (FreeLevel n A k) :=
  inferInstanceAs (TopologicalSpace (Quot _))

variable {n A}

namespace FreeLevel

/-- The class `[C, a, s]`. -/
def mk {k : ℕ} (p : FreePre n A k) : FreeLevel n A k := Quot.mk _ p

/-- The basepoint. -/
def base (k : ℕ) : FreeLevel n A k := mk (1, pt A, ∞)

theorem ind {k : ℕ} {P : FreeLevel n A k → Prop} (h : ∀ C a s, P (mk (C, a, s)))
    (x : FreeLevel n A k) : P x :=
  Quot.ind (fun ⟨C, a, s⟩ => h C a s) x

theorem mk_deg {k : ℕ} {p : FreePre n A k} (hp : FreeDeg n A p) : mk p = base k :=
  Quot.sound (Or.inl ⟨hp, Or.inr (Or.inl rfl)⟩)

theorem mk_blk {k : ℕ} (h : n + (k - n) = k) (C : Orth k) (D : Orth (k - n)) (a : A.right.obj.V)
    (s : Sph (k - n)) : mk (C * blockSum h 1 D, a, s) = mk (C, a, sphereSpectrum.act (k - n) D s) :=
  Quot.sound (Or.inr ⟨h, C, D, a, s, rfl, rfl⟩)

theorem eq_base {k : ℕ} (hk : ¬ n + (k - n) = k) (x : FreeLevel n A k) : x = base k :=
  ind (P := fun x => x = base k) (fun _ _ _ => mk_deg (Or.inl (by omega))) x

theorem continuous_mk {k : ℕ} : Continuous (mk : FreePre n A k → FreeLevel n A k) :=
  continuous_quot_mk

/-- A map out of `F_n A (k)`. -/
def lift {k : ℕ} {Z : Type*} (z₀ : Z) (g : FreePre n A k → Z)
    (hdeg : ∀ p, FreeDeg n A p → g p = z₀)
    (hblk : ∀ (h : n + (k - n) = k) C D a s,
      g (C * blockSum h 1 D, a, s) = g (C, a, sphereSpectrum.act (k - n) D s)) :
    FreeLevel n A k → Z :=
  Quot.lift g (by
    rintro p q (⟨hp, hq⟩ | ⟨h, C, D, a, s, rfl, rfl⟩)
    · exact (hdeg p hp).trans (hdeg q hq).symm
    · exact hblk h C D a s)

theorem lift_base {k : ℕ} {Z : Type*} (z₀ : Z) (g : FreePre n A k → Z) hdeg hblk :
    lift z₀ g hdeg hblk (base k) = z₀ :=
  hdeg _ (Or.inr (Or.inl rfl))

end FreeLevel

open FreeLevel

/-- `B · [C, a, s] = [B C, a, s]`. -/
def freeAct (k : ℕ) (B : Orth k) : FreeLevel n A k → FreeLevel n A k :=
  lift (base k) (fun p => mk (B * p.1, p.2)) (fun _ hp => mk_deg hp) fun h C D a s => by
    simp only [← mul_assoc]; exact mk_blk h _ D a s

/-- `σ([C, a, s], v) = [C ⊕ 1, a, s ∧ v]`. -/
def freeσ (k j l : ℕ) (h : k + j = l) (x : FreeLevel n A k) (v : Sph j) : FreeLevel n A l :=
  lift (base l) (fun p => if hk : n + (k - n) = k then
      mk (blockSum h p.1 1, p.2.1, sphereσ (k - n) j (l - n) (by omega) p.2.2 v) else base l)
    (fun p hp => by
      split_ifs with hk
      · refine mk_deg ?_
        rcases hp with hp | hp | hp
        · omega
        · exact Or.inr (Or.inl hp)
        · refine Or.inr (Or.inr ?_)
          change sphereσ (k - n) j (l - n) (by omega) p.2.2 v = ∞
          rw [hp]; induction v using OnePoint.rec <;> rfl
      · rfl)
    (fun hk C D a s => by
      rw [dif_pos hk, dif_pos hk]
      dsimp only
      rw [blockSum_mul_one,
        blockSum_assoc hk h (by omega : k - n + j = l - n) (by omega : n + (l - n) = l),
        mk_blk, sphere_blockSum, sphere_act_one])
    x

theorem freeσ_mk_pos {k j l : ℕ} (h : k + j = l) (hk : n + (k - n) = k) (C : Orth k)
    (a : A.right.obj.V) (s : Sph (k - n)) (v : Sph j) :
    freeσ k j l h (mk (C, a, s)) v =
      mk (blockSum h C 1, a, sphereσ (k - n) j (l - n) (by omega) s v) :=
  dif_pos hk

theorem freeσ_mk_neg {k j l : ℕ} (h : k + j = l) (hk : ¬ n + (k - n) = k) (p : FreePre n A k)
    (v : Sph j) : freeσ k j l h (mk p) v = base l :=
  dif_neg hk

theorem freeσ_base {k j l : ℕ} (h : k + j = l) (v : Sph j) :
    freeσ k j l h (base k : FreeLevel n A k) v = base l :=
  lift_base _ _ _ _

variable (n A) in
/-- The free orthogonal spectrum `F_n A`, `(F_n A)(k) = O(k)₊ ∧_{O(k - n)} (A ∧ S^{k - n})`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.6 (Chapter II). -/
def freeSpectrum : OrthogonalSpectrum.{0} where
  X := FreeLevel n A
  base := base
  act := freeAct
  σ := freeσ
  act_one k x := by
    induction x using ind with
    | h C a s => change mk (1 * C, a, s) = mk (C, a, s); rw [one_mul]
  act_mul k B B' x := by
    induction x using ind with
    | h C a s => change mk (B * B' * C, a, s) = mk (B * (B' * C), a, s); rw [mul_assoc]
  act_base k B := lift_base _ _ _ _
  continuous_act k := isQuotientMap_quot_mk.continuous_lift_prod_right
    (continuous_mk.comp ((continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)))
  continuous_σ k j l h := by
    refine isQuotientMap_quot_mk.continuous_lift_prod_left ?_
    by_cases hk : n + (k - n) = k
    · simp only [freeσ, lift, dif_pos hk]
      exact continuous_mk.comp (((continuous_blockSum_left h 1).comp
        (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
          ((continuous_sphereσ (k - n) j (l - n) (by omega)).comp
            ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk
              continuous_snd))))
    · simp only [freeσ, lift, dif_neg hk]
      exact continuous_const
  σ_base k j l h v := freeσ_base h v
  σ_infty k j l h x := by
    induction x using ind with
    | h C a s =>
      by_cases hk : n + (k - n) = k
      · rw [freeσ_mk_pos h hk]; exact mk_deg (Or.inr (Or.inr rfl))
      · rw [freeσ_mk_neg h hk]
  σ_zero k x := by
    induction x using ind with
    | h C a s =>
      by_cases hk : n + (k - n) = k
      · rw [freeσ_mk_pos (j := 0) (l := k) rfl hk, blockSum_of_eq]
        congr 3
        exact sphereSpectrum.σ_zero (k - n) s
      · rw [freeσ_mk_neg (j := 0) (l := k) rfl hk, eq_base hk (mk (C, a, s))]
  σ_assoc k j p l l' h₁ h₂ x a b := by
    induction x using ind with
    | h C c s =>
      by_cases hk : n + (k - n) = k
      · have hl : n + (l - n) = l := by omega
        rw [freeσ_mk_pos h₁ hk, freeσ_mk_pos h₂ hl, freeσ_mk_pos _ hk,
          blockSum_assoc h₁ h₂ rfl (by omega), blockSum_one]
        congr 3
        exact sphereSpectrum.σ_assoc (k - n) j p (l - n) (l' - n) (by omega) (by omega) s a b
      · rw [freeσ_mk_neg h₁ hk, freeσ_base, freeσ_mk_neg _ hk]
  σ_equivariant k j l h B E C' hC x v := by
    induction x using ind with
    | h C a s =>
      have hC' : C' = blockSum h B E := Subtype.ext hC
      subst hC'
      by_cases hk : n + (k - n) = k
      · have hl : n + (l - n) = l := by omega
        change freeσ k j l h (mk (B * C, a, s)) _ = freeAct l _ (freeσ k j l h (mk (C, a, s)) v)
        rw [freeσ_mk_pos h hk, freeσ_mk_pos h hk]
        change _ = mk (blockSum h B E * blockSum h C 1, a, _)
        have hm : blockSum h B E * blockSum h C 1 = blockSum h (B * C) 1 *
            blockSum hl 1 (blockSum (by omega : k - n + j = l - n) 1 E) := by
          rw [← blockSum_assoc hk h _ hl, blockSum_one, blockSum_mul, blockSum_mul]
          simp only [mul_one, one_mul]
        rw [hm, mk_blk, sphere_blockSum, sphere_act_one]
        rfl
      · change freeσ k j l h (mk (B * C, a, s)) _ = freeAct l _ (freeσ k j l h (mk (C, a, s)) v)
        rw [freeσ_mk_neg h hk, freeσ_mk_neg h hk]
        exact (lift_base _ _ _ _).symm

variable (ρ : G →* Orth n)

/-- The external action `g [C, a, s] = [C (ρ(g)⁻¹ ⊕ 1), g a, s]`. -/
def freeRhoFun (g : G) (k : ℕ) : FreeLevel n A k → FreeLevel n A k :=
  lift (base k) (fun p => if hk : n + (k - n) = k then
      mk (p.1 * blockSum hk (ρ g)⁻¹ 1, act A g p.2.1, p.2.2) else base k)
    (fun p hp => by
      split_ifs with hk
      · refine mk_deg ?_
        rcases hp with hp | hp | hp
        · omega
        · refine Or.inr (Or.inl ?_)
          change act A g p.2.1 = pt A
          rw [hp, bact_pt]
        · exact Or.inr (Or.inr hp)
      · rfl)
    (fun hk C D a s => by
      rw [dif_pos hk, dif_pos hk]
      dsimp only
      rw [mul_assoc, blockSum_mul, ← mk_blk hk, mul_assoc, blockSum_mul]
      simp only [one_mul, mul_one])

theorem freeRhoFun_mk_pos (g : G) {k : ℕ} (hk : n + (k - n) = k) (C : Orth k)
    (a : A.right.obj.V) (s : Sph (k - n)) :
    freeRhoFun ρ g k (mk (C, a, s)) = mk (C * blockSum hk (ρ g)⁻¹ 1, act A g a, s) :=
  dif_pos hk

theorem freeRhoFun_mk_neg (g : G) {k : ℕ} (hk : ¬ n + (k - n) = k) (p : FreePre n A k) :
    freeRhoFun ρ g k (mk p) = base k :=
  dif_neg hk

/-- `g : F_n A → F_n A`, a map of orthogonal spectra. -/
def freeRho (g : G) : MatrixGroupSpectrum.Hom (freeSpectrum n A) (freeSpectrum n A) where
  f := freeRhoFun ρ g
  continuous_f k := by
    refine continuous_quot_lift _ ?_
    by_cases hk : n + (k - n) = k
    · simp only [dif_pos hk]
      exact continuous_mk.comp ((continuous_fst.mul continuous_const).prodMk
        (((act A g).continuous.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd)))
    · simp only [dif_neg hk]
      exact continuous_const
  f_base k := lift_base _ _ _ _
  f_act k B x := by
    induction x using ind with
    | h C a s =>
      by_cases hk : n + (k - n) = k
      · change freeRhoFun ρ g k (mk (B * C, a, s)) = freeAct k B (freeRhoFun ρ g k (mk (C, a, s)))
        rw [freeRhoFun_mk_pos ρ g hk, freeRhoFun_mk_pos ρ g hk]
        change _ = mk (B * _, _, _)
        rw [mul_assoc]
      · change freeRhoFun ρ g k (mk (B * C, a, s)) = freeAct k B (freeRhoFun ρ g k (mk (C, a, s)))
        rw [freeRhoFun_mk_neg ρ g hk, freeRhoFun_mk_neg ρ g hk]
        exact (lift_base _ _ _ _).symm
  f_σ k j l h x v := by
    induction x using ind with
    | h C a s =>
      by_cases hk : n + (k - n) = k
      · have hl : n + (l - n) = l := by omega
        change freeRhoFun ρ g l (freeσ k j l h (mk (C, a, s)) v) =
          freeσ k j l h (freeRhoFun ρ g k (mk (C, a, s))) v
        rw [freeσ_mk_pos h hk, freeRhoFun_mk_pos ρ g hk, freeRhoFun_mk_pos ρ g hl,
          freeσ_mk_pos h hk, blockSum_mul_one,
          blockSum_assoc hk h (by omega : k - n + j = l - n) hl, blockSum_one]
      · change freeRhoFun ρ g l (freeσ k j l h (mk (C, a, s)) v) =
          freeσ k j l h (freeRhoFun ρ g k (mk (C, a, s))) v
        rw [freeσ_mk_neg h hk, freeRhoFun_mk_neg ρ g hk, freeσ_base]
        exact lift_base _ _ _ _

variable [DiscreteTopology G]

variable (A) in
/-- The free orthogonal `G`-spectrum `F_ρ A` on a based `G`-space, `G` acting on `O(k)₊` through
`ρ(g)⁻¹ ⊕ 1` on the right and on `A`; `Ev_ρ (F_ρ A) ∋ [1, a, ∗]`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.6 (Chapter II). -/
def freeGSpectrum : OrthogonalGSpectrum.{0} G :=
  ⟨{ V := freeSpectrum n A
     ρ := { toFun g := freeRho ρ g
            map_one' := spectrumHom_ext (funext fun k => funext fun x => by
              induction x using ind with
              | h C a s =>
                change freeRhoFun ρ 1 k (mk (C, a, s)) = mk (C, a, s)
                by_cases hk : n + (k - n) = k
                · rw [freeRhoFun_mk_pos ρ 1 hk, map_one, inv_one, blockSum_one, mul_one,
                    bact_one]
                · rw [freeRhoFun_mk_neg ρ 1 hk, eq_base hk (mk (C, a, s))])
            map_mul' g g' := spectrumHom_ext (funext fun k => funext fun x => by
              induction x using ind with
              | h C a s =>
                change freeRhoFun ρ (g * g') k (mk (C, a, s)) =
                  freeRhoFun ρ g k (freeRhoFun ρ g' k (mk (C, a, s)))
                by_cases hk : n + (k - n) = k
                · rw [freeRhoFun_mk_pos ρ _ hk, freeRhoFun_mk_pos ρ _ hk,
                    freeRhoFun_mk_pos ρ _ hk, map_mul, mul_inv_rev, mul_assoc, blockSum_mul,
                    mul_one, bact_mul]
                · rw [freeRhoFun_mk_neg ρ _ hk, freeRhoFun_mk_neg ρ _ hk]
                  exact (lift_base _ _ _ _).symm) } },
    fun k => continuous_prod_of_discrete_left.2 fun g => (freeRho ρ g).continuous_f k⟩

variable (hρ : Continuous ρ)

omit [DiscreteTopology G] in
theorem based_hom_ext {K K' : Based G} {f f' : K ⟶ K'} (h : ∀ a, bmap f a = bmap f' a) :
    f = f' :=
  Under.UnderMorphism.ext (ObjectProperty.hom_ext _ (Action.Hom.ext (TopCat.ext h)))

variable (A) in
/-- The unit `A → Ev_ρ (F_ρ A)`, `a ↦ [1, a, ∗]`. -/
def freeUnit : A ⟶ (evaluation ρ hρ).obj (freeGSpectrum A ρ) :=
  Under.homMk (ObjectProperty.homMk ⟨TopCat.ofHom ⟨fun a => mk ((1 : Orth n), a,
      ((0 : Fin (n - n) → ℝ) : Sph (n - n))),
    continuous_mk.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))⟩,
    fun g => TopCat.ext fun a => by
      have hn : n + (n - n) = n := by omega
      change mk (1, act A g a, _) = freeAct n (ρ g) (freeRhoFun ρ g n (mk (1, a, _)))
      rw [freeRhoFun_mk_pos ρ g hn, blockSum_of_eq, one_mul]
      change _ = mk (ρ g * (ρ g)⁻¹, _, _)
      rw [mul_inv_cancel]⟩)
    (by ext; exact mk_deg (Or.inr (Or.inl rfl)))

variable {ρ hρ} {Y : OrthogonalGSpectrum.{0} G}

/-- `f : A → Ev_ρ Y` as a map into `Y n`. -/
def evFun (f : A ⟶ (evaluation ρ hρ).obj Y) (a : A.right.obj.V) : Y.obj.V.X n := bmap f a

omit [DiscreteTopology G] in
theorem evFun_pt (f : A ⟶ (evaluation ρ hρ).obj Y) : evFun f (pt A) = Y.obj.V.base n :=
  bmap_pt f

omit [DiscreteTopology G] in
theorem evFun_act (f : A ⟶ (evaluation ρ hρ).obj Y) (g : G) (a : A.right.obj.V) :
    evFun f (act A g a) = Y.obj.V.act n (ρ g) ((Y.obj.ρ g).f n (evFun f a)) :=
  bmap_act f g a

/-- The adjoint `[C, a, s] ↦ C · σ(f(a), s)` of `f : A → Ev_ρ Y`, levelwise. -/
def freeDescFun (f : A ⟶ (evaluation ρ hρ).obj Y) (k : ℕ) : FreeLevel n A k → Y.obj.V.X k :=
  lift (Y.obj.V.base k) (fun p => if hk : n + (k - n) = k then
      Y.obj.V.act k p.1 (Y.obj.V.σ n (k - n) k hk (evFun f p.2.1) p.2.2) else Y.obj.V.base k)
    (fun p hp => by
      split_ifs with hk
      · rcases hp with hp | hp | hp
        · omega
        · rw [hp, evFun_pt]
          exact (congrArg _ (Y.obj.V.σ_base _ _ _ _ _)).trans (Y.obj.V.act_base _ _)
        · rw [hp, Y.obj.V.σ_infty, Y.obj.V.act_base]
      · rfl)
    (fun hk C D a s => by
      rw [dif_pos hk, dif_pos hk]
      dsimp only
      rw [Y.obj.V.act_mul, ← Y.obj.V.σ_equivariant n (k - n) k hk 1 D _ rfl, Y.obj.V.act_one]
      rfl)

omit [DiscreteTopology G] in
theorem freeDescFun_mk_pos (f : A ⟶ (evaluation ρ hρ).obj Y) {k : ℕ} (hk : n + (k - n) = k)
    (C : Orth k) (a : A.right.obj.V) (s : Sph (k - n)) :
    freeDescFun f k (mk (C, a, s)) = Y.obj.V.act k C (Y.obj.V.σ n (k - n) k hk (evFun f a) s) :=
  dif_pos hk

omit [DiscreteTopology G] in
theorem freeDescFun_mk_neg (f : A ⟶ (evaluation ρ hρ).obj Y) {k : ℕ} (hk : ¬ n + (k - n) = k)
    (p : FreePre n A k) : freeDescFun f k (mk p) = Y.obj.V.base k :=
  dif_neg hk

/-- The map `F_ρ A → Y` adjoint to `f : A → Ev_ρ Y`. -/
def freeDesc (f : A ⟶ (evaluation ρ hρ).obj Y) : freeGSpectrum A ρ ⟶ Y :=
  ObjectProperty.homMk
    { hom :=
        { f := freeDescFun f
          continuous_f k := by
            refine continuous_quot_lift _ ?_
            by_cases hk : n + (k - n) = k
            · simp only [dif_pos hk]
              exact (Y.obj.V.continuous_act k).comp (continuous_fst.prodMk
                ((Y.obj.V.continuous_σ n (k - n) k hk).comp
                  (((bmap f).continuous.comp (continuous_fst.comp continuous_snd)).prodMk
                    (continuous_snd.comp continuous_snd))))
            · simp only [dif_neg hk]
              exact continuous_const
          f_base k := lift_base _ _ _ _
          f_act k B x := by
            induction x using ind with
            | h C a s =>
              change freeDescFun f k (mk (B * C, a, s)) = _
              by_cases hk : n + (k - n) = k
              · rw [freeDescFun_mk_pos f hk, freeDescFun_mk_pos f hk, Y.obj.V.act_mul]
              · rw [freeDescFun_mk_neg f hk, freeDescFun_mk_neg f hk, Y.obj.V.act_base]
          f_σ k j l h x v := by
            induction x using ind with
            | h C a s =>
              change freeDescFun f l (freeσ k j l h (mk (C, a, s)) v) =
                Y.obj.V.σ k j l h (freeDescFun f k (mk (C, a, s))) v
              by_cases hk : n + (k - n) = k
              · have hl : n + (l - n) = l := by omega
                rw [freeσ_mk_pos h hk, freeDescFun_mk_pos f hl, freeDescFun_mk_pos f hk]
                have e := Y.obj.V.σ_equivariant k j l h C 1 (blockSum h C 1) rfl
                  (Y.obj.V.σ n (k - n) k hk (evFun f a) s) v
                rw [map_one_mulVec] at e
                rw [e, spectrum_σ_σ Y.obj.V hk h (by omega) hl]
              · rw [freeσ_mk_neg h hk, freeDescFun_mk_neg f hk, Y.obj.V.σ_base]
                exact lift_base _ _ _ _ }
      comm g := spectrumHom_ext (funext fun k => funext fun x => by
        induction x using ind with
        | h C a s =>
          change freeDescFun f k (freeRhoFun ρ g k (mk (C, a, s))) =
            (Y.obj.ρ g).f k (freeDescFun f k (mk (C, a, s)))
          by_cases hk : n + (k - n) = k
          · rw [freeRhoFun_mk_pos ρ g hk, freeDescFun_mk_pos f hk, freeDescFun_mk_pos f hk,
              evFun_act]
            have e := Y.obj.V.σ_equivariant n (k - n) k hk (ρ g)⁻¹ 1 (blockSum hk (ρ g)⁻¹ 1) rfl
              (Y.obj.V.act n (ρ g) ((Y.obj.ρ g).f n (evFun f a))) s
            rw [map_one_mulVec, ← Y.obj.V.act_mul, inv_mul_cancel, Y.obj.V.act_one] at e
            rw [Y.obj.V.act_mul, ← e, (Y.obj.ρ g).f_act, (Y.obj.ρ g).f_σ]
          · rw [freeRhoFun_mk_neg ρ g hk, freeDescFun_mk_neg f hk]
            exact (lift_base _ _ _ _).trans ((Y.obj.ρ g).f_base k).symm) }

variable (ρ hρ) in
/-- The adjunction bijection `(F_ρ A ⟶ Y) ≃ (A ⟶ Ev_ρ Y)`, `φ ↦ Ev_ρ(φ) ∘ η`. -/
def freeHomEquiv (A : Based G) (Y : OrthogonalGSpectrum.{0} G) :
    (freeGSpectrum A ρ ⟶ Y) ≃ (A ⟶ (evaluation ρ hρ).obj Y) where
  toFun φ := freeUnit A ρ hρ ≫ (evaluation ρ hρ).map φ
  invFun f := freeDesc f
  left_inv φ := gHom_ext fun k x => by
    induction x using ind with
    | h C a s =>
      by_cases hk : n + (k - n) = k
      · have hn : n + (n - n) = n := by omega
        rw [show (freeDesc _).hom.hom.f k (mk (C, a, s)) = freeDescFun _ k (mk (C, a, s)) from rfl,
          freeDescFun_mk_pos _ hk]
        change Y.obj.V.act k C (Y.obj.V.σ n (k - n) k hk (φ.hom.hom.f n (mk (1, a, _))) s) = _
        refine (congrArg (Y.obj.V.act k C) (φ.hom.hom.f_σ n (k - n) k hk _ s).symm).trans
          ((φ.hom.hom.f_act k C _).symm.trans (congrArg (φ.hom.hom.f k) ?_))
        change freeAct k C (freeσ n (k - n) k hk (mk (1, a, _)) s) = mk (C, a, s)
        rw [freeσ_mk_pos hk hn, blockSum_one, sphereσ_nil]
        change mk (C * 1, a, s) = _
        rw [mul_one]
      · rw [show (freeDesc _).hom.hom.f k (mk (C, a, s)) = freeDescFun _ k (mk (C, a, s)) from rfl,
          freeDescFun_mk_neg _ hk, eq_base hk (mk (C, a, s))]
        exact (φ.hom.hom.f_base k).symm
  right_inv f := based_hom_ext fun a => by
    have hn : n + (n - n) = n := by omega
    change freeDescFun f n (mk (1, a, _)) = _
    rw [freeDescFun_mk_pos f hn, Y.obj.V.act_one, spectrum_σ_of_eq]
    rfl

/-- `Ev_ρ` has the left adjoint `F_ρ` (`G` discrete). -/
instance freeIsRightAdjoint : (evaluation ρ hρ).IsRightAdjoint :=
  ⟨_, ⟨Adjunction.adjunctionOfEquivLeft (freeHomEquiv ρ hρ) fun _ _ _ _ _ => by
    simp only [freeHomEquiv, Equiv.coe_fn_mk, Functor.map_comp, Category.assoc]⟩⟩

end Free

section Lambda

open ContAction ContAction.Based OrthogonalGSpectrum

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The representation sphere `S^W = (ℝᵐ)⁺`, `G` acting through `σ : G → O(m)`. -/
def repSphere {m : ℕ} (σ : OrthRep G m) : Based G :=
  ContAction.Based.ofAct (Sph m) ∞ (fun g => sphereSpectrum.act m (σ.ρ g))
    ((sphereSpectrum.continuous_act m).comp
      ((σ.continuous.comp continuous_fst).prodMk continuous_snd))
    (fun x => by rw [map_one]; exact sphereSpectrum.act_one m x)
    (fun g h x => by rw [map_mul]; exact sphereSpectrum.act_mul m _ _ x)
    (fun _ => rfl)

variable [∀ (n : ℕ) (ρ : OrthRep G n), (evaluation ρ.ρ ρ.continuous).IsRightAdjoint]

/-- The adjoint `S^W → (F_V S⁰)(V ⊕ W)`, `w ↦ σ(η(1), e w)`, a based `G`-map. -/
def lambdaAdjoint {n m : ℕ} (ρ : OrthRep G n) (σ : OrthRep G m) (τ : OrthRep G (n + m))
    (S : Based G) (e : S.right.obj.V ≃ₜ Sph m) (e_pt : e (pt S) = ∞)
    (e_act : ∀ g x, e (act S g x) =
      OnePoint.map ((σ.ρ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ ·) (e x))
    (block : ∀ g, (τ.ρ g : Matrix (Fin (n + m)) (Fin (n + m)) ℝ) = Matrix.reindex
      finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (ρ.ρ g : Matrix (Fin n) (Fin n) ℝ) 0 0 (σ.ρ g))) :
    S ⟶ (evaluation τ.ρ τ.continuous).obj (represented ρ.ρ ρ.continuous) :=
  let Y := represented ρ.ρ ρ.continuous
  let η := (Adjunction.ofIsRightAdjoint (evaluation ρ.ρ ρ.continuous)).unit.app
    (addBasepoint.obj (point G))
  let u : Y.obj.V.X n := η.right.hom.hom.hom (Sum.inl PUnit.unit)
  Under.homMk (ObjectProperty.homMk ⟨TopCat.ofHom ⟨fun x => Y.obj.V.σ n m (n + m) rfl u (e x),
      (Y.obj.V.continuous_σ n m (n + m) rfl).comp (continuous_const.prodMk e.continuous)⟩,
    fun g => TopCat.ext fun x => by
      change Y.obj.V.σ n m (n + m) rfl u (e (act S g x)) = Y.obj.V.act (n + m) (τ.ρ g)
        ((Y.obj.ρ g).f (n + m) (Y.obj.V.σ n m (n + m) rfl u (e x)))
      have hu : Y.obj.V.act n (ρ.ρ g) ((Y.obj.ρ g).f n u) = u :=
        (bmap_act η g (Sum.inl PUnit.unit)).symm
      rw [e_act, (Y.obj.ρ g).f_σ, ← Y.obj.V.σ_equivariant n m (n + m) rfl (ρ.ρ g) (σ.ρ g)
        (τ.ρ g) (by rw [block g]; rfl), hu]⟩)
    (by
      ext
      change Y.obj.V.σ n m (n + m) rfl u (e (pt S)) = Y.obj.V.base (n + m)
      rw [e_pt]
      exact Y.obj.V.σ_infty _ _ _ _ _)

/-- `λ_{V,W}`, the map whose adjoint is `lambdaAdjoint`. -/
def lambdaMapOf {n m : ℕ} (ρ : OrthRep G n) (σ : OrthRep G m) (τ : OrthRep G (n + m))
    (S : Based G) (e : S.right.obj.V ≃ₜ Sph m) (e_pt : e (pt S) = ∞)
    (e_act : ∀ g x, e (act S g x) =
      OnePoint.map ((σ.ρ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ ·) (e x))
    (block : ∀ g, (τ.ρ g : Matrix (Fin (n + m)) (Fin (n + m)) ℝ) = Matrix.reindex
      finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (ρ.ρ g : Matrix (Fin n) (Fin n) ℝ) 0 0 (σ.ρ g))) :
    LambdaMap ρ σ τ S e where
  e_pt := e_pt
  e_act := e_act
  block := block
  hom := ((Adjunction.ofIsRightAdjoint _).homEquiv _ _).symm
    (lambdaAdjoint ρ σ τ S e e_pt e_act block)
  hom_adjoint x := by
    rw [Equiv.apply_symm_apply]
    rfl

end Lambda

section SignLambda

open ContAction ContAction.Based OrthogonalGSpectrum

/-- The sign character `C₂ = ℤˣ → O(1)`, `u ↦ (u)`. -/
def signHom : ℤˣ →* Orth 1 where
  toFun u := ⟨((u : ℤ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ), by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      simp [Matrix.mem_unitaryGroup_iff]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' u v := Subtype.ext (by
    simp only [Units.val_mul, Int.cast_mul, Submonoid.coe_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, mul_comm])

/-- The trivial representation of `C₂` on `V = ℝ`. -/
def trivialLine : OrthRep ℤˣ 1 := ⟨1, continuous_const⟩

/-- The sign representation of `C₂` on `W = ℝ^σ`. -/
def signLine : OrthRep ℤˣ 1 := ⟨signHom, continuous_of_discreteTopology⟩

/-- `V ⊕ W = ℝ ⊕ ℝ^σ`: `g ↦ 1 ⊕ sign(g)` in `O(2)`. -/
def trivialSignPlane : OrthRep ℤˣ (1 + 1) :=
  ⟨{ toFun g := blockSum rfl (trivialLine.ρ g) (signLine.ρ g)
     map_one' := by rw [map_one, map_one, blockSum_one]
     map_mul' g h := by rw [map_mul, map_mul, blockSum_mul] },
    continuous_of_discreteTopology⟩

/-- `λ_{ℝ, ℝ^σ} : F_{ℝ ⊕ ℝ^σ} S^σ → F_ℝ S⁰` for `C₂ = ℤˣ`, `V = ℝ` trivial and `W = ℝ^σ` the
sign representation, `S = S^σ` the sign-representation sphere, `e = id`: the free orthogonal
`C₂`-spectra are `freeGSpectrum`, the map is adjoint to `w ↦ σ(η(1), w)`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.3. -/
def signLambdaMap :
    LambdaMap trivialLine signLine trivialSignPlane (repSphere signLine) (Homeomorph.refl _) :=
  lambdaMapOf _ _ _ _ _ rfl (fun _ _ => rfl) (fun _ => rfl)

end SignLambda

end HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.Diagram.ModelStructure
