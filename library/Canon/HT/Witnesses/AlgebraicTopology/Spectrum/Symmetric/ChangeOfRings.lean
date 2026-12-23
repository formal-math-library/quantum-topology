import Canon.AlgebraicTopology.Spectrum.Symmetric.ChangeOfRings

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TensorProduct

universe u

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.ChangeOfRings

noncomputable section

section Pairing

variable {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {K L M : Type u} {k₀ : K} {l₀ : L} {m₀ : M}

/-- Induction over the generators `a·x` of `A[K]`. -/
theorem rl_induction {P : ReducedLinearization A K k₀ → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hof : ∀ a v, P (ReducedLinearization.of A K k₀ a v))
    (x : ReducedLinearization A K k₀) : P x := by
  obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective x
  induction F using Finsupp.induction_linear with
  | zero => exact h0
  | add f g hf hg => exact hadd _ _ hf hg
  | single v a => exact hof a v

/-- `a·k₀ = 0` in `A[K]`. -/
theorem rl_of_base (a : A) : ReducedLinearization.of A K k₀ a k₀ = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 ⟨a, rfl⟩

/-- `a ↦ a·x` is additive. -/
theorem rl_of_add (a a' : A) (v : K) : ReducedLinearization.of A K k₀ (a + a') v =
    ReducedLinearization.of A K k₀ a v + ReducedLinearization.of A K k₀ a' v := by
  unfold ReducedLinearization.of
  rw [Finsupp.single_add]
  rfl

/-- `A[f](a·x) = a·f(x)`. -/
theorem rl_mapOf_of (f : K → L) (hf : f k₀ = l₀) (a : A) (v : K) :
    ReducedLinearization.mapOf A f hf (ReducedLinearization.of A K k₀ a v) =
      ReducedLinearization.of A L l₀ a (f v) :=
  congrArg QuotientAddGroup.mk (Finsupp.mapDomain_single)

variable (f : K → L → M) (β : A →+ B →+ C)

/-- The pairing on finitely supported functions, `(a·x, b·y) ↦ β(a, b)·f(x, y)`. -/
def pairAux : (K →₀ A) →+ (L →₀ B) →+ (M →₀ C) :=
  Finsupp.liftAddHom fun x => AddMonoidHom.mk'
    (fun a => Finsupp.liftAddHom fun y => (Finsupp.singleAddHom (f x y)).comp (β a))
    (fun a a' => by
      ext y b
      simp)

theorem pairAux_single (x : K) (a : A) (y : L) (b : B) :
    pairAux f β (Finsupp.single x a) (Finsupp.single y b) = Finsupp.single (f x y) (β a b) := by
  simp [pairAux]

/-- `A[K]` as the quotient it is defined to be. -/
abbrev Q (A : Type u) [AddCommGroup A] (K : Type u) (k₀ : K) : Type u :=
  (K →₀ A) ⧸ (Finsupp.singleAddHom k₀ : A →+ K →₀ A).range

variable {f}

/-- The pairing with the first variable on `K →₀ A`, the second on `B[L]`. -/
def pairMid (hf₂ : ∀ x, f x l₀ = m₀) (F : K →₀ A) : Q B L l₀ →+ Q C M m₀ :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp (pairAux f β F)) (by
    rintro _ ⟨b, rfl⟩
    rw [AddMonoidHom.mem_ker]
    induction F using Finsupp.induction_linear with
    | zero => simp
    | add F G hF hG =>
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, map_add,
        AddMonoidHom.add_apply] at hF hG ⊢
      rw [hF, hG, add_zero]
    | single x a =>
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, Finsupp.singleAddHom_apply,
        pairAux_single, hf₂, QuotientAddGroup.mk'_apply]
      exact (QuotientAddGroup.eq_zero_iff _).2 ⟨_, rfl⟩)

/-- The pairing on the quotients. -/
def pairQ (hf₁ : ∀ y, f k₀ y = m₀) (hf₂ : ∀ x, f x l₀ = m₀) :
    Q A K k₀ →+ Q B L l₀ →+ Q C M m₀ :=
  QuotientAddGroup.lift _ (AddMonoidHom.mk' (pairMid β hf₂) (fun F G => by
    refine QuotientAddGroup.addMonoidHom_ext _ (Finsupp.addHom_ext fun y b => ?_)
    simp [pairMid])) (by
    rintro _ ⟨a, rfl⟩
    rw [AddMonoidHom.mem_ker]
    refine QuotientAddGroup.addMonoidHom_ext _ (Finsupp.addHom_ext fun y b => ?_)
    simp only [AddMonoidHom.mk'_apply, Finsupp.singleAddHom_apply, pairMid,
      AddMonoidHom.coe_comp, Function.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.lift_mk, pairAux_single, hf₁, AddMonoidHom.zero_apply]
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨_, rfl⟩)

/-- The pairing `A[K] × B[L] → C[M]`, `(a·x, b·y) ↦ β(a, b)·f(x, y)`, of a based `f`. -/
def pair (hf₁ : ∀ y, f k₀ y = m₀) (hf₂ : ∀ x, f x l₀ = m₀) :
    ReducedLinearization A K k₀ →+ ReducedLinearization B L l₀ →+ ReducedLinearization C M m₀ :=
  pairQ β hf₁ hf₂

theorem pair_of (hf₁ : ∀ y, f k₀ y = m₀) (hf₂ : ∀ x, f x l₀ = m₀) (a : A) (x : K) (b : B)
    (y : L) : pair β hf₁ hf₂ (ReducedLinearization.of A K k₀ a x)
      (ReducedLinearization.of B L l₀ b y) = ReducedLinearization.of C M m₀ (β a b) (f x y) := by
  change pairQ β hf₁ hf₂ (QuotientAddGroup.mk (Finsupp.single x a))
    (QuotientAddGroup.mk (Finsupp.single y b)) =
      QuotientAddGroup.mk (Finsupp.single (f x y) (β a b))
  simp only [pairQ, pairMid, QuotientAddGroup.lift_mk, AddMonoidHom.mk'_apply,
    AddMonoidHom.coe_comp, Function.comp_apply, QuotientAddGroup.mk'_apply, pairAux_single]

end Pairing

section Sphere

open SSet SSet.SymmetricSpectrum SSet.OpenCube Simplicial

/-- `χ_{n,m}(i) = i + m` for `i < n`, `χ_{n,m}(i) = i - n` otherwise. -/
theorem blockShuffle_val (n m : ℕ) (i : Fin (n + m)) :
    (Equiv.Perm.blockShuffle n m i : ℕ) = if (i : ℕ) < n then i + m else i - n := by
  obtain ⟨i, hi⟩ := i
  simp only [Equiv.Perm.blockShuffle, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  split_ifs with h
  · rw [finAddFlip_apply_mk_left h]
    exact Nat.add_comm _ _
  · rw [finAddFlip_apply_mk_right (not_lt.1 h) hi]

/-- `(γ + τ)(i) = γ(i)` for `i < n`, `(γ + τ)(i) = n + τ(i - n)` otherwise. -/
theorem blockSum_val (n m : ℕ) (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (i : Fin (n + m)) : (Equiv.Perm.blockSum n m (γ, τ) i : ℕ) =
      if h : (i : ℕ) < n then (γ ⟨i, h⟩ : ℕ) else n + (τ ⟨i - n, by omega⟩ : ℕ) := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
      MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
      Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply,
      finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left, Fin.val_castAdd, a.isLt, dif_pos]
  · simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
      MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
      Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply,
      finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right, Fin.val_natAdd]
    rw [dif_neg (by omega)]
    congr 3
    ext
    simp only [Nat.add_sub_cancel_left]

/-- On a non-base simplex of `Sⁿ`, `σ` appends an interior coordinate. -/
theorem sphere_σ_some {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : OpenCube.{u} n k)
    (t : (Δ[1] : SSet.{u}).obj k) (ht : CubeInterior k t) :
    (sphereSpectrum.{u}.σ n).app k (some x, t) =
      some ⟨Fin.snoc (α := fun _ => _) x.1 t, Fin.lastCases (by rw [Fin.snoc_last]; exact ht)
        (fun j => by rw [Fin.snoc_castSucc]; exact x.2 j)⟩ := by
  change OpenCube.normalize (Fin.snoc (α := fun _ => _) x.1 t) = _
  rw [OpenCube.normalize, dif_pos]

/-- On a non-base simplex of `Sⁿ`, `γ ∈ Σₙ` permutes the coordinates. -/
theorem sphere_act_some {n : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n))
    (x : OpenCube.{u} n k) :
    (sphereSpectrum.{u}.act n γ).hom.app k (some x) =
      some ⟨fun i => x.1 (γ.symm i), fun _ => x.2 _⟩ := by
  change OpenCube.normalize (fun i => x.1 (γ.symm i)) = _
  rw [OpenCube.normalize, dif_pos]

/-- `Fin.append` read on values. -/
theorem append_val {α : Type*} {n m k : ℕ} (h : n + m = k) (a : Fin n → α) (b : Fin m → α)
    (i : Fin k) : Fin.append a b (Fin.cast h.symm i) =
      if hi : (i : ℕ) < n then a ⟨i, hi⟩ else b ⟨i - n, by omega⟩ := by
  subst h
  refine Fin.addCases (fun c => ?_) (fun c => ?_) i
  · rw [Fin.cast_eq_self, Fin.append_left, dif_pos (by simp)]
    rfl
  · rw [Fin.cast_eq_self, Fin.append_right, dif_neg (by simp)]
    congr 1
    ext
    simp

/-- `Fin.snoc` read on values. -/
theorem snoc_val {α : Type*} {n : ℕ} (a : Fin n → α) (t : α) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ => α) a t i = if hi : (i : ℕ) < n then a ⟨i, hi⟩ else t := by
  refine Fin.lastCases ?_ (fun c => ?_) i
  · rw [Fin.snoc_last, dif_neg (by simp)]
  · rw [Fin.snoc_castSucc, dif_pos (by simp)]
    rfl

/-- `χ_{m,n}` transported to `Σ_k`, read on values. -/
theorem blockShuffleTo_val (m n k : ℕ) (h : m + n = k) (i : Fin k) :
    (Equiv.Perm.blockShuffleTo m n k h i : ℕ) = if (i : ℕ) < m then i + n else i - m := by
  subst h
  simp only [Equiv.Perm.blockShuffleTo, Equiv.permCongr_apply, finCongr_symm, finCongr_apply,
    Fin.val_cast, blockShuffle_val]

/-- A tuple with a boundary coordinate normalizes to the basepoint. -/
theorem normalize_none {n : ℕ} {k : SimplexCategoryᵒᵖ} (v : Fin n → (Δ[1] : SSet.{u}).obj k)
    (h : ¬ ∀ i, CubeInterior k (v i)) : normalize v = none := dif_neg h

/-- Concatenation with the basepoint is the basepoint. -/
theorem mul_none {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
    (x : Option (OpenCube.{u} n k)) : mul h x (none : Option (OpenCube.{u} m k)) = none := by
  cases x <;> rfl

/-- `σ(v, t)` is the basepoint when the circle coordinate `t` lies on `∂Δ[1]`. -/
theorem sphere_σ_none {n : ℕ} {j : SimplexCategoryᵒᵖ} (v : OpenCube.{u} n j)
    (t : (Δ[1] : SSet.{u}).obj j) (ht : ¬ CubeInterior j t) :
    (sphereSpectrum.{u}.σ n).app j (some v, t) = none := by
  change normalize _ = none
  exact normalize_none _ fun h => ht (by simpa only [Fin.snoc_last] using h (Fin.last n))

/-- The concatenation bimorphism `μ : (S, S) → S`, `μ_{p,q}(v, w) = (v, w)` (HSS Example 1.2.4:
`S` is a commutative symmetric ring spectrum). -/
def sphereMulBim : Bimorphism sphereSpectrum.{u} sphereSpectrum.{u} sphereSpectrum.{u} where
  b p q k h := sphereLevelμ p q k h
  base_left p q k h := SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_base_left p q k h
  base_right p q k h := SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_base_right p q k h
  equivariant p q k h γ τ := SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_equivariant p q k h γ τ
  σ_right p q := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, y, t⟩ => ?_)
    change mul rfl x ((sphereSpectrum.{u}.σ q).app j (y, t)) =
      (sphereSpectrum.{u}.σ (p + q)).app j (mul rfl x y, t)
    cases x with
    | none => rfl
    | some v =>
      cases y with
      | none => rfl
      | some w =>
        by_cases ht : CubeInterior j t
        · rw [sphere_σ_some w t ht]
          change _ = (sphereSpectrum.{u}.σ (p + q)).app j (some (append rfl v w), t)
          rw [sphere_σ_some _ t ht]
          refine congrArg some (Subtype.ext (funext fun i => ?_))
          change Fin.append v.1 (Fin.snoc (α := fun _ => _) w.1 t) (Fin.cast _ i) =
            Fin.snoc (α := fun _ => _) (fun i => Fin.append v.1 w.1 (Fin.cast _ i)) t i
          simp only [Nat.add_eq, append_val, snoc_val]
          split_ifs <;> first | omega | rfl
        · rw [sphere_σ_none w t ht, mul_none]
          exact (sphere_σ_none (append rfl v w) t ht).symm
  σ_left p q := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, y⟩, t⟩ => ?_)
    change (sphereSpectrum.{u}.σ (p + q)).app j (mul rfl x y, t) =
      (sphereSpectrum.{u}.act (p + q + 1) (Equiv.Perm.blockSum p (q + 1)
        (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)))).hom.app j
          (mul (Nat.add_right_comm p 1 q) ((sphereSpectrum.{u}.σ p).app j (x, t)) y)
    cases x with
    | none => rfl
    | some v =>
      cases y with
      | none =>
        generalize (sphereSpectrum.{u}.σ p).app j (some v, t) = z
        cases z <;> rfl
      | some w =>
        by_cases ht : CubeInterior j t
        · rw [sphere_σ_some v t ht]
          change (sphereSpectrum.{u}.σ (p + q)).app j (some (append rfl v w), t) = _
          rw [sphere_σ_some _ t ht]
          change _ = (sphereSpectrum.{u}.act (p + q + 1) _).hom.app j (some (append _ _ w))
          rw [sphere_act_some]
          refine congrArg some (Subtype.ext (funext fun i => ?_))
          obtain ⟨i, rfl⟩ := (Equiv.Perm.blockSum p (q + 1)
            (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q))).surjective i
          simp only [append, Equiv.symm_apply_apply]
          have hv := blockSum_val p (q + 1) 1
            (Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)) i
          simp only [Equiv.Perm.one_apply, blockShuffleTo_val] at hv
          generalize Equiv.Perm.blockSum p (q + 1)
            (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)) i = c at hv ⊢
          rw [snoc_val, append_val (Nat.add_right_comm p 1 q)]
          simp only [append_val, snoc_val]
          split_ifs at hv ⊢ <;> first | omega | rfl |
            exact congrArg _ (Fin.ext (by simp only; omega))
        · rw [sphere_σ_none v t ht]
          change (sphereSpectrum.{u}.σ (p + q)).app j (some (append rfl v w), t) = _
          rw [sphere_σ_none _ t ht]
          rfl

end Sphere

section Linearize

open SSet SSet.SymmetricSpectrum Simplicial

variable {X Y Z : SSet.SymmetricSpectrum.{u}} (bm : Bimorphism X Y Z)
  (A B : Type u) [AddCommGroup A] [AddCommGroup B]

/-- `(a, b) ↦ a ⊗ b` as a biadditive map. -/
def tmulHom : A →+ B →+ A ⊗[ℤ] B :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => a ⊗ₜ[ℤ] b) (tmul_add a))
    (fun a a' => AddMonoidHom.ext fun b => add_tmul a a' b)

/-- The linearized bimorphism on `j`-simplices, `(a·x, b·y) ↦ (a ⊗ b)·b(x, y)`. -/
def linPair (p q k : ℕ) (h : p + q = k) (j : SimplexCategoryᵒᵖ) :
    ReducedLinearization A ((X.X p).obj j) ((X.base p).app j PUnit.unit) →+
      ReducedLinearization B ((Y.X q).obj j) ((Y.base q).app j PUnit.unit) →+
        ReducedLinearization (A ⊗[ℤ] B) ((Z.X k).obj j) ((Z.base k).app j PUnit.unit) :=
  pair (tmulHom A B) (f := fun x y => (bm.b p q k h).app j ⟨x, y⟩)
    (fun y => ConcreteCategory.congr_hom (NatTrans.congr_app (bm.base_left p q k h) j)
      ⟨PUnit.unit, y⟩)
    (fun x => ConcreteCategory.congr_hom (NatTrans.congr_app (bm.base_right p q k h) j)
      ⟨x, PUnit.unit⟩)

theorem linPair_of (p q k : ℕ) (h : p + q = k) (j : SimplexCategoryᵒᵖ) (a : A) (x) (b : B) (y) :
    linPair bm A B p q k h j (ReducedLinearization.of A _ _ a x)
      (ReducedLinearization.of B _ _ b y) =
      ReducedLinearization.of (A ⊗[ℤ] B) _ _ (a ⊗ₜ b) ((bm.b p q k h).app j ⟨x, y⟩) :=
  pair_of _ _ _ a x b y

/-- A biadditive equation holds once it holds on generators. -/
theorem eq_of_biadd {N K L : Type u} [AddCommGroup N] {k₀ : K} {l₀ : L}
    (F G : ReducedLinearization A K k₀ → ReducedLinearization B L l₀ → N)
    (hF₁ : ∀ x x' y, F (x + x') y = F x y + F x' y) (hF₂ : ∀ x y y', F x (y + y') = F x y + F x y')
    (hG₁ : ∀ x x' y, G (x + x') y = G x y + G x' y) (hG₂ : ∀ x y y', G x (y + y') = G x y + G x y')
    (h : ∀ a v b w, F (ReducedLinearization.of A K k₀ a v) (ReducedLinearization.of B L l₀ b w) =
      G (ReducedLinearization.of A K k₀ a v) (ReducedLinearization.of B L l₀ b w))
    (x : ReducedLinearization A K k₀) (y : ReducedLinearization B L l₀) : F x y = G x y := by
  have zF₁ : ∀ y, F 0 y = 0 := fun y => by simpa using hF₁ 0 0 y
  have zG₁ : ∀ y, G 0 y = 0 := fun y => by simpa using hG₁ 0 0 y
  have zF₂ : ∀ x, F x 0 = 0 := fun x => by simpa using hF₂ x 0 0
  have zG₂ : ∀ x, G x 0 = 0 := fun x => by simpa using hG₂ x 0 0
  induction x using rl_induction with
  | h0 => rw [zF₁, zG₁]
  | hadd x x' hx hx' => rw [hF₁, hG₁, hx, hx']
  | hof a v =>
    induction y using rl_induction with
    | h0 => rw [zF₂, zG₂]
    | hadd y y' hy hy' => rw [hF₂, hG₂, hy, hy']
    | hof b w => exact h a v b w

variable {A} in
/-- The simplicial operator `θ*` of `A[X]` as an additive map. -/
def linMap (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) {j j' : SimplexCategoryᵒᵖ} (θ : j ⟶ j') :
    ReducedLinearization A ((X.X n).obj j) ((X.base n).app j PUnit.unit) →+
      ReducedLinearization A ((X.X n).obj j') ((X.base n).app j' PUnit.unit) :=
  ReducedLinearization.mapOf A (fun z => (X.X n).map θ z)
    (NatTrans.naturality_apply (X.base n) θ PUnit.unit).symm

variable {A} in
/-- The action of `γ ∈ Σₙ` on `A[X]` as an additive map. -/
def linAct (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (γ : Equiv.Perm (Fin n))
    (j : SimplexCategoryᵒᵖ) :
    ReducedLinearization A ((X.X n).obj j) ((X.base n).app j PUnit.unit) →+
      ReducedLinearization A ((X.X n).obj j) ((X.base n).app j PUnit.unit) :=
  ReducedLinearization.mapOf A (fun z => (X.act n γ).hom.app j z)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (X.act_base n γ) j) PUnit.unit)

variable {A} in
/-- The structure map `σ(−, t)` of `A[X]` as an additive map. -/
def linSig (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (j : SimplexCategoryᵒᵖ)
    (t : (Δ[1] : SSet.{u}).obj j) :
    ReducedLinearization A ((X.X n).obj j) ((X.base n).app j PUnit.unit) →+
      ReducedLinearization A ((X.X (n + 1)).obj j) ((X.base (n + 1)).app j PUnit.unit) :=
  ReducedLinearization.mapOf A (fun z => (X.σ n).app j ⟨z, t⟩)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (X.σ_base n) j) ⟨PUnit.unit, t⟩)

variable {A} in
theorem linMap_of (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) {j j' : SimplexCategoryᵒᵖ}
    (θ : j ⟶ j') (a : A) (v : (X.X n).obj j) :
    linMap X n θ (ReducedLinearization.of A _ _ a v) =
      ReducedLinearization.of A _ _ a ((X.X n).map θ v) :=
  rl_mapOf_of _ _ a v

variable {A} in
theorem linAct_of (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (γ : Equiv.Perm (Fin n))
    (j : SimplexCategoryᵒᵖ) (a : A) (v : (X.X n).obj j) :
    linAct X n γ j (ReducedLinearization.of A _ _ a v) =
      ReducedLinearization.of A _ _ a ((X.act n γ).hom.app j v) :=
  rl_mapOf_of _ _ a v

variable {A} in
theorem linSig_of (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (j : SimplexCategoryᵒᵖ)
    (t : (Δ[1] : SSet.{u}).obj j) (a : A) (v : (X.X n).obj j) :
    linSig X n j t (ReducedLinearization.of A _ _ a v) =
      ReducedLinearization.of A _ _ a ((X.σ n).app j ⟨v, t⟩) :=
  rl_mapOf_of _ _ a v

/-- The linearization `(A[X], B[Y]) → (A ⊗ B)[Z]` of a bimorphism `b : (X, Y) → Z`,
`(a·x, b·y) ↦ (a ⊗ b)·b(x, y)`. -/
def linBim : Bimorphism (linearization A X) (linearization B Y) (linearization (A ⊗[ℤ] B) Z) where
  b p q k h :=
    { app j := TypeCat.ofHom fun xy => linPair bm A B p q k h j xy.1 xy.2
      naturality j j' θ := ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => by
        change linPair bm A B p q k h j' (linMap X p θ x) (linMap Y q θ y) =
          linMap Z k θ (linPair bm A B p q k h j x y)
        refine eq_of_biadd A B
          (fun x y => linPair bm A B p q k h j' (linMap X p θ x) (linMap Y q θ y))
          (fun x y => linMap Z k θ (linPair bm A B p q k h j x y))
          (fun x x' y => by simp only [map_add, AddMonoidHom.add_apply])
          (fun x y y' => by simp only [map_add])
          (fun x x' y => by simp only [map_add, AddMonoidHom.add_apply])
          (fun x y y' => by simp only [map_add])
          (fun a v b w => ?_) x y
        simp only [linMap_of, linPair_of]
        exact congrArg _ (NatTrans.naturality_apply (bm.b p q k h) θ (⟨v, w⟩ :
          ((X.X p ⊗ Y.X q).obj j))) }
  base_left p q k h := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨_, y⟩ => by
    exact DFunLike.congr_fun (map_zero (linPair bm A B p q k h j)) y)
  base_right p q k h := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, _⟩ => by
    change linPair bm A B p q k h j x 0 = 0
    rw [map_zero])
  equivariant p q k h γ τ := NatTrans.ext (funext fun j =>
    ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => by
      change linPair bm A B p q k h j (linAct X p γ j x) (linAct Y q τ j y) =
        linAct Z k ((finCongr h).permCongr (Equiv.Perm.blockSum p q (γ, τ))) j
          (linPair bm A B p q k h j x y)
      refine eq_of_biadd A B
        (fun x y => linPair bm A B p q k h j (linAct X p γ j x) (linAct Y q τ j y))
        (fun x y => linAct Z k ((finCongr h).permCongr (Equiv.Perm.blockSum p q (γ, τ))) j
          (linPair bm A B p q k h j x y))
        (fun x x' y => by simp only [map_add, AddMonoidHom.add_apply])
        (fun x y y' => by simp only [map_add])
        (fun x x' y => by simp only [map_add, AddMonoidHom.add_apply])
        (fun x y y' => by simp only [map_add])
        (fun a v b w => ?_) x y
      simp only [linAct_of, linPair_of]
      exact congrArg _ (ConcreteCategory.congr_hom
        (NatTrans.congr_app (bm.equivariant p q k h γ τ) j) (⟨v, w⟩ : (X.X p ⊗ Y.X q).obj j)))
  σ_right p q := NatTrans.ext (funext fun j =>
    ConcreteCategory.hom_ext _ _ fun ⟨x, y, t⟩ => by
      change linPair bm A B p (q + 1) (p + q + 1) rfl j x (linSig Y q j t y) =
        linSig Z (p + q) j t (linPair bm A B p q (p + q) rfl j x y)
      refine eq_of_biadd A B
        (fun x y => linPair bm A B p (q + 1) (p + q + 1) rfl j x (linSig Y q j t y))
        (fun x y => linSig Z (p + q) j t (linPair bm A B p q (p + q) rfl j x y))
        (fun x x' y => by simp only [map_add, AddMonoidHom.add_apply])
        (fun x y y' => by simp only [map_add])
        (fun x x' y => by simp only [map_add, AddMonoidHom.add_apply])
        (fun x y y' => by simp only [map_add])
        (fun a v b w => ?_) x y
      simp only [linSig_of, linPair_of]
      exact congrArg _ (ConcreteCategory.congr_hom
        (NatTrans.congr_app (bm.σ_right p q) j) (⟨v, w, t⟩ : (X.X p ⊗ (Y.X q ⊗ Δ[1])).obj j)))
  σ_left p q := NatTrans.ext (funext fun j =>
    ConcreteCategory.hom_ext _ _ fun ⟨⟨x, y⟩, t⟩ => by
      change linSig Z (p + q) j t (linPair bm A B p q (p + q) rfl j x y) =
        linAct Z (p + q + 1) (Equiv.Perm.blockSum p (q + 1)
          (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q))) j
            (linPair bm A B (p + 1) q (p + q + 1) (Nat.add_right_comm p 1 q) j
              (linSig X p j t x) y)
      refine eq_of_biadd A B
        (fun x y => linSig Z (p + q) j t (linPair bm A B p q (p + q) rfl j x y))
        (fun x y => linAct Z (p + q + 1) (Equiv.Perm.blockSum p (q + 1)
          (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q))) j
            (linPair bm A B (p + 1) q (p + q + 1) (Nat.add_right_comm p 1 q) j
              (linSig X p j t x) y))
        (fun x x' y => by simp only [map_add, AddMonoidHom.add_apply])
        (fun x y y' => by simp only [map_add])
        (fun x x' y => by simp only [map_add, AddMonoidHom.add_apply])
        (fun x y y' => by simp only [map_add])
        (fun a v b w => ?_) x y
      simp only [linSig_of, linPair_of, linAct_of]
      exact congrArg _ (ConcreteCategory.congr_hom
        (NatTrans.congr_app (bm.σ_left p q) j) (⟨⟨v, w⟩, t⟩ : ((X.X p ⊗ Y.X q) ⊗ Δ[1]).obj j)))

end Linearize

section Model

open SSet SSet.SymmetricSpectrum Simplicial

/-- The unit `S → HZ`, `x ↦ 1·x` on each non-base simplex of `Sⁿ`. -/
def emUnit : SSet.SymmetricSpectrum.Hom sphereSpectrum.{u} (eilenbergMacLane (ULift.{u} ℤ)) where
  app n :=
    { app _ := TypeCat.ofHom fun x => ReducedLinearization.of (ULift.{u} ℤ) _ _ 1 x
      naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x =>
        (linMap_of sphereSpectrum.{u} n θ (1 : ULift.{u} ℤ) x).symm }
  base _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rl_of_base _)
  act n γ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x =>
    (linAct_of sphereSpectrum.{u} n γ k (1 : ULift.{u} ℤ) x).symm)
  σ n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ =>
    (linSig_of sphereSpectrum.{u} n k t (1 : ULift.{u} ℤ) x).symm)

/-- The lax symmetric monoidal structure of `H : (Ab, ⊗) → (Sp^Σ, ∧)` of Schwede's Example 5.28:
`m_{A,B} : (HA, HB) → H(A ⊗ B)` is the linearization of the concatenation `Sᵖ ∧ S^q → S^{p+q}`,
`(a·x, b·y) ↦ (a ⊗ b)·(x ∧ y)`, and the unit `S → HZ` is `x ↦ 1·x`.
See more: Schwede, Symmetric spectra, Example 5.28. -/
def eilenbergMacLaneLaxMonoidal : EilenbergMacLaneLaxMonoidal.{u} where
  mul A B _ _ := linBim sphereMulBim A B
  mul_add_left A B _ _ p q k x x' y :=
    DFunLike.congr_fun (map_add (linPair sphereMulBim A B p q (p + q) rfl k) x x') y
  mul_add_right A B _ _ p q k x y y' :=
    map_add (linPair sphereMulBim A B p q (p + q) rfl k x) y y'
  mul_of A B _ _ p q k a b x y := linPair_of sphereMulBim A B p q (p + q) rfl k a x b y
  unit := emUnit
  unit_of _ _ _ := rfl

end Model

end

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.ChangeOfRings
