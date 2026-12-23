import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Instances.Shrink

noncomputable section

namespace TensorCotensorWidening

open scoped Matrix

open CategoryTheory OnePoint Topology Filter ContAction ContAction.Based OrthogonalGSpectrum

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ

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

def sphereσ (n m k : ℕ) (h : n + m = k) (x : OnePoint (Fin n → ℝ))
    (v : OnePoint (Fin m → ℝ)) : OnePoint (Fin k → ℝ) :=
  v.elim ∞ fun b => x.elim ∞ fun a => ((Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ) : _)

theorem norm_append_le {n m k : ℕ} (h : n + m = k) (a : Fin n → ℝ) (b : Fin m → ℝ) :
    ‖a‖ ≤ ‖(Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ)‖ ∧
      ‖b‖ ≤ ‖(Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ)‖ := by
  subst h
  constructor <;> refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  · simpa using norm_le_pi_norm (Fin.append a b) (Fin.castAdd m i)
  · simpa using norm_le_pi_norm (Fin.append a b) (Fin.natAdd n i)

theorem exists_ball_of_compact {k : ℕ} {t : Set (Fin k → ℝ)} (ht : IsCompact t) :
    ∃ r, ∀ w ∈ t, ‖w‖ ≤ r := by
  obtain ⟨r, hr⟩ := ht.isBounded.subset_closedBall 0
  exact ⟨r, fun w hw => by simpa using hr hw⟩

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

section TensorCotensor

theorem spectrumHom_ext {X Y : OrthogonalSpectrum.{0}} {φ ψ : X ⟶ Y} (h : φ.f = ψ.f) :
    φ = ψ := by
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

variable (X : OrthogonalGSpectrum.{0} G) (K : Based G)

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

def tensor : OrthogonalGSpectrum.Tensor X K where
  obj := tensorObj X K
  e _ := Homeomorph.refl _
  e_base _ := rfl
  e_act _ _ _ _ := rfl
  e_ext _ _ _ _ := rfl
  e_σ _ _ _ _ _ _ _ := rfl

variable {X K}

def actCM (n : ℕ) (B : O(n)) : C(X.obj.V.X n, X.obj.V.X n) :=
  ⟨X.obj.V.act n B, (X.obj.V.continuous_act n).comp (continuous_const.prodMk continuous_id)⟩

def σCM (n m k : ℕ) (h : n + m = k) (v : OnePoint (Fin m → ℝ)) : C(X.obj.V.X n, X.obj.V.X k) :=
  ⟨fun x => X.obj.V.σ n m k h x v,
    (X.obj.V.continuous_σ n m k h).comp (continuous_id.prodMk continuous_const)⟩

variable (X K) [LocallyCompactSpace K.right.obj.V]

def cotensorSpectrum : OrthogonalSpectrum.{0} where
  X n := {f : C(K.right.obj.V, X.obj.V.X n) // f (pt K) = X.obj.V.base n}
  base n := ⟨ContinuousMap.const _ (X.obj.V.base n), rfl⟩
  act n B f := ⟨(actCM n B).comp f.1, by
    change X.obj.V.act n B (f.1 (pt K)) = _; rw [f.2, X.obj.V.act_base]⟩
  σ n m k h f v := ⟨(σCM n m k h v).comp f.1, by
    change X.obj.V.σ n m k h (f.1 (pt K)) v = _; rw [f.2, X.obj.V.σ_base]⟩
  act_one n f := Subtype.ext (ContinuousMap.ext fun a => X.obj.V.act_one n _)
  act_mul n B C f := Subtype.ext (ContinuousMap.ext fun a => X.obj.V.act_mul n B C _)
  act_base n B := Subtype.ext (ContinuousMap.ext fun a => X.obj.V.act_base n B)
  continuous_act n := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (X.obj.V.continuous_act n).comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        continuous_snd)))
  continuous_σ n m k h := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (X.obj.V.continuous_σ n m k h).comp ((continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        continuous_snd)).prodMk (continuous_snd.comp continuous_fst))
  σ_base n m k h v := Subtype.ext (ContinuousMap.ext fun a => X.obj.V.σ_base n m k h v)
  σ_infty n m k h f := Subtype.ext (ContinuousMap.ext fun a => X.obj.V.σ_infty n m k h _)
  σ_zero n f := Subtype.ext (ContinuousMap.ext fun a => X.obj.V.σ_zero n _)
  σ_assoc n m p k l h₁ h₂ f a b :=
    Subtype.ext (ContinuousMap.ext fun c => X.obj.V.σ_assoc n m p k l h₁ h₂ _ a b)
  σ_equivariant n m k h A B C hC f v :=
    Subtype.ext (ContinuousMap.ext fun a => X.obj.V.σ_equivariant n m k h A B C hC _ v)

def cotensorRho (g : G) :
    MatrixGroupSpectrum.Hom (cotensorSpectrum X K) (cotensorSpectrum X K) where
  f n y := ⟨⟨fun a => (X.obj.ρ g).f n (y.1 (act K g⁻¹ a)), ((X.obj.ρ g).continuous_f n).comp
      (y.1.continuous.comp (act K g⁻¹).continuous)⟩, by
    change (X.obj.ρ g).f n (y.1 (act K g⁻¹ (pt K))) = _
    rw [bact_pt, y.2, (X.obj.ρ g).f_base]⟩
  continuous_f n := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact ((X.obj.ρ g).continuous_f n).comp (continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((act K g⁻¹).continuous.comp continuous_snd)))
  f_base n := Subtype.ext (ContinuousMap.ext fun a => (X.obj.ρ g).f_base n)
  f_act n B y := Subtype.ext (ContinuousMap.ext fun a => (X.obj.ρ g).f_act n B _)
  f_σ n m k h y v := Subtype.ext (ContinuousMap.ext fun a => (X.obj.ρ g).f_σ n m k h _ v)

def cotensorObj : OrthogonalGSpectrum.{0} G :=
  ⟨{ V := cotensorSpectrum X K
     ρ := { toFun g := cotensorRho X K g
            map_one' := spectrumHom_ext (funext fun n => funext fun y =>
              Subtype.ext (ContinuousMap.ext fun a => by
                change (X.obj.ρ 1).f n (y.1 (act K 1⁻¹ a)) = y.1 a
                rw [inv_one, bact_one, rho_one_apply]))
            map_mul' g h := spectrumHom_ext (funext fun n => funext fun y =>
              Subtype.ext (ContinuousMap.ext fun a => by
                change (X.obj.ρ (g * h)).f n (y.1 (act K (g * h)⁻¹ a)) =
                  (X.obj.ρ g).f n ((X.obj.ρ h).f n (y.1 (act K h⁻¹ (act K g⁻¹ a))))
                rw [mul_inv_rev, bact_mul, rho_mul_apply])) } },
    fun n => continuous_prod_of_discrete_left.2 fun g => (cotensorRho X K g).continuous_f n⟩

def cotensor : OrthogonalGSpectrum.Cotensor K X where
  obj := cotensorObj X K
  e _ := Homeomorph.refl _
  e_base _ := rfl
  e_act _ _ _ _ := rfl
  e_ext _ _ _ _ := rfl
  e_σ _ _ _ _ _ _ _ := rfl

end TensorCotensor

def cyclicSphereSpectrum : OrthogonalGSpectrum.{0} (Multiplicative ℤ) :=
  ⟨Action.trivial (Multiplicative ℤ) sphereSpectrum, fun n =>
    continuous_prod_of_discrete_left.2 fun g =>
      ((Action.trivial (Multiplicative ℤ) sphereSpectrum).ρ g).continuous_f n⟩

def signLine : GInnerProductSpace.{0, 0} (Multiplicative ℤ) where
  carrier := ℝ
  act := zpowersHom _ (LinearIsometryEquiv.neg ℝ)
  continuous_act _ := continuous_of_discreteTopology

theorem signLine_act_ofAdd_one :
    signLine.act (Multiplicative.ofAdd 1) (1 : ℝ) = (-1 : ℝ) := by
  change (zpowersHom _ (LinearIsometryEquiv.neg ℝ) (Multiplicative.ofAdd 1)) (1 : ℝ) = (-1 : ℝ)
  rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
  rfl

def signSphere : Based (Multiplicative ℤ) := signLine.sphere

instance locallyCompactSpace_signSphere : LocallyCompactSpace signSphere.right.obj.V :=
  inferInstanceAs (LocallyCompactSpace (OnePoint signLine))

def sphereTensorSignSphere : OrthogonalGSpectrum.Tensor cyclicSphereSpectrum signSphere :=
  tensor cyclicSphereSpectrum signSphere

def signSphereCotensorSphere : OrthogonalGSpectrum.Cotensor signSphere cyclicSphereSpectrum :=
  cotensor cyclicSphereSpectrum signSphere

theorem sphereTensorSignSphere_act (g : Multiplicative ℤ) (n : ℕ) (x : OnePoint (Fin n → ℝ))
    (a : signSphere.right.obj.V) :
    (sphereTensorSignSphere.obj.obj.ρ g).f n (SmashProduct.mk _ _ x a) =
      SmashProduct.mk (∞ : OnePoint (Fin n → ℝ)) (pt signSphere) x (act signSphere g a) :=
  rfl

theorem not_compactSpace : ¬ CompactSpace (Multiplicative ℤ) := by
  intro h
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  have : Infinite (Multiplicative ℤ) :=
    Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective
  exact not_finite (Multiplicative ℤ)

end TensorCotensorWidening
