import Canon.AlgebraicTopology.Spectrum.Symmetric.Bimodule.Latching

open CategoryTheory Limits

universe w v u

namespace SymmetricRingSpectrum.LatchingSanity

variable {R : SymmetricRingSpectrum.{u}}

/-- `χ_{a,b}` and `χ_{b,a}` (transported to `Σ_k`) are inverse. -/
theorem blockShuffleTo_mul_blockShuffleTo (a b k : ℕ) (h₁ : a + b = k) (h₂ : b + a = k) :
    Equiv.Perm.blockShuffleTo a b k h₁ * Equiv.Perm.blockShuffleTo b a k h₂ = 1 := by
  subst h₂
  ext i
  simp only [Equiv.Perm.blockShuffleTo, Equiv.Perm.blockShuffle, Equiv.Perm.mul_apply,
    Equiv.permCongr_apply, Equiv.trans_apply, Equiv.Perm.one_apply, finCongr_symm,
    finCongr_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.cast_eq_self, finAddFlip_apply_castAdd, Fin.cast_natAdd, Fin.cast_addNat,
      finAddFlip_apply_natAdd, Fin.cast_cast, Fin.val_castAdd]
  · simp only [Fin.cast_eq_self, finAddFlip_apply_natAdd, Fin.cast_cast, finAddFlip_apply_castAdd,
      Fin.cast_natAdd, Fin.cast_addNat, Fin.val_natAdd]

/-- `χ_{q,0} = 1`, transported to `Σ_k`. -/
theorem blockShuffleTo_zero_right (q k : ℕ) (h : q + 0 = k) :
    Equiv.Perm.blockShuffleTo q 0 k h = 1 := by
  subst h
  ext i
  simp only [Equiv.Perm.blockShuffleTo, Equiv.permCongr_apply, Equiv.Perm.blockShuffle,
    Equiv.trans_apply, finCongr_apply, finCongr_symm, Fin.val_cast, Equiv.Perm.one_apply]
  obtain ⟨i, hi⟩ := i
  rw [Fin.cast_mk, finAddFlip_apply_mk_left (show i < q from hi)]
  exact Nat.zero_add i

/-- Bimorphisms with the same maps `b_{p,q}` are equal. -/
theorem bimorphism_ext {X Y Z : SymmetricSpectrum.{u}} {b c : X.Bimorphism Y Z}
    (h : ∀ p q k hk x y, b.b p q k hk x y = c.b p q k hk x y) : b = c := by
  cases b; cases c
  congr
  funext p q k hk x y
  exact h p q k hk x y

/-- `R` is a left module over itself (the right `R^op`-module `R^op`), and its left action
`r · y = χ_{q,m} α(y, r)` is left multiplication `µ(r, y)`.
Catalogue: ht-def-bimodule-6. -/
theorem smul_self (m q : ℕ) (r : R.R m) (y : R.R q) :
    LeftModule.smul (R.op.toRightModule : R.LeftModule) r y = R.μ m q (m + q) rfl r y := by
  show (R.act (m + q) _ * R.act (m + q) _) _ = _
  rw [← map_mul, blockShuffleTo_mul_blockShuffleTo, map_one]
  rfl

/-- Degenerate case: the unit `ι₀ ∈ R₀` acts as the identity, `ι₀ · y = y ∈ N_{0+q} = N_q`, for
every left `R`-module `N`.
Catalogue: ht-def-bimodule-6. -/
theorem smul_unit (N : R.LeftModule) (q : ℕ) (y : N.M q) :
    HEq (LeftModule.smul N (R.ι₀ (OnePoint.some 0)) y) y := by
  have key : ∀ k (h : q + 0 = k), HEq (N.act k (Equiv.Perm.blockShuffleTo q 0 k h)
      (N.α q 0 k h y (R.ι₀ (OnePoint.some 0)))) y := by
    intro k h
    subst h
    rw [blockShuffleTo_zero_right, map_one]
    exact heq_of_eq (N.α_unit q y)
  exact key (0 + q) (Nat.add_comm q 0)

/-- In `A ∧ B` the images `a ∧ 1` and `1 ∧ b` of the universal pair commute up to the block
shuffle: `µ_{n,m}(a, b) = χ_{m,n} µ_{m,n}(b, a)`.
Catalogue: ht-def-bimodule-6. -/
theorem ringSmash_mul_comm (A B : SymmetricRingSpectrum.{u})
    [(commutingPairs A B).IsCorepresentable] (n m k : ℕ) (h : n + m = k) (a : A.R n)
    (b : B.R m) :
    (ringSmash A B).μ n m k h ((commutingPairs A B).coreprx.1.1.f n a)
        ((commutingPairs A B).coreprx.1.2.f m b) =
      (ringSmash A B).act k (Equiv.Perm.blockShuffleTo m n k ((Nat.add_comm m n).trans h))
        ((ringSmash A B).μ m n k ((Nat.add_comm m n).trans h)
          ((commutingPairs A B).coreprx.1.2.f m b) ((commutingPairs A B).coreprx.1.1.f n a)) :=
  (commutingPairs A B).coreprx.2 n m k h a b

/-- In an `R`-`T`-bimodule the left `R`-action and the right `T`-action commute:
`(x · r) · t = (1 × χ_{m,p}) · ((x · t) · r)` for the `R^op`- and `T`-actions through `R^op ∧ T`.
Catalogue: ht-def-bimodule-6. -/
theorem bimodule_actions_commute (T : SymmetricRingSpectrum.{u})
    [(commutingPairs R.op T).IsCorepresentable] (M : R.Bimodule T) (n p m : ℕ) (x : M.M n)
    (r : R.R p) (t : T.R m) :
    M.α (n + p) m (n + p + m) rfl
        (M.α n p (n + p) rfl x ((commutingPairs R.op T).coreprx.1.1.f p r))
        ((commutingPairs R.op T).coreprx.1.2.f m t) =
      M.act (n + p + m) ((finCongr (Nat.add_assoc n p m).symm).permCongr
          (Equiv.Perm.blockSum n (p + m)
            (1, Equiv.Perm.blockShuffleTo m p (p + m) (Nat.add_comm m p))))
        (M.α (n + m) p (n + p + m) (Nat.add_right_comm n m p)
          (M.α n m (n + m) rfl x ((commutingPairs R.op T).coreprx.1.2.f m t))
          ((commutingPairs R.op T).coreprx.1.1.f p r)) := by
  have assoc' : ∀ {n m p k₁ k₂ k : ℕ} (h₁ : n + m = k₁) (h₂ : m + p = k₂) (h : k₁ + p = k)
      (h' : n + k₂ = k) x y z, M.α k₁ p k h (M.α n m k₁ h₁ x y) z =
        M.α n k₂ k h' x ((ringSmash R.op T).μ m p k₂ h₂ y z) := by
    intro n m p k₁ k₂ k h₁ h₂ h h' x y z
    subst h₁ h₂ h
    exact M.α_assoc n m p x y z
  have e1 : M.act n 1 x = x := congrArg (fun φ : M.M n ≃ₜ M.M n => φ x) (map_one (M.act n))
  have key := M.α_equivariant n (p + m) (n + p + m) (Nat.add_assoc n p m).symm 1
    (Equiv.Perm.blockShuffleTo m p (p + m) (Nat.add_comm m p)) x
    ((ringSmash R.op T).μ m p (p + m) (Nat.add_comm m p)
      ((commutingPairs R.op T).coreprx.1.2.f m t) ((commutingPairs R.op T).coreprx.1.1.f p r))
  rw [e1] at key
  refine (assoc' rfl rfl rfl (Nat.add_assoc n p m).symm x _ _).trans ?_
  exact (congrArg (M.α n (p + m) (n + p + m) (Nat.add_assoc n p m).symm x)
    ((commutingPairs R.op T).coreprx.2 p m (p + m) rfl r t)).trans (key.trans (congrArg _
      (assoc' rfl (Nat.add_comm m p) (Nat.add_right_comm n m p) (Nat.add_assoc n p m).symm x _
        _).symm))

/-- `ν_n` is induced by `R̄ → R`: on the image `x ∧ ȳ` of `Mₚ ∧ R̄_q` in `L^R_k M` it is
`x ∧ ȳ ∈ (M ∧_R R)_k`.
Catalogue: ht-con-latching-object-3. -/
theorem latchingMap_universal (M : R.RightModule)
    [(balancedBimorphisms M (truncLeft R)).IsCorepresentable]
    [(balancedBimorphisms M R.op.toRightModule).IsCorepresentable] (p q k : ℕ) (h : p + q = k)
    (x : M.M p) (y : (truncLeft R).M q) :
    latchingMap M k ((balancedBimorphisms M (truncLeft R)).coreprx.1.b p q k h x y) =
      (balancedBimorphisms M R.op.toRightModule).coreprx.1.b p q k h x y.1 := by
  have := (balancedBimorphisms M (truncLeft R)).corepresentableBy.homEquiv_comp
    (relSmashMap (N' := truncLeft R) M (RightModule.truncateι R.op.toRightModule)) (𝟙 _)
  change (balancedBimorphisms M (truncLeft R)).corepresentableBy.homEquiv
    (relSmashMap (N' := truncLeft R) M (RightModule.truncateι R.op.toRightModule)) = _ at this
  exact (congrArg (fun b => b.1.b p q k h x y)
    ((Equiv.apply_symm_apply _ _).symm.trans this)).symm

/-- `M ∧_R g` sends `x ∧ y` to `x ∧ g(y)`. -/
theorem relSmashMap_app (M : R.RightModule) {N' N : R.LeftModule} (g : N' ⟶ N)
    [(balancedBimorphisms M N').IsCorepresentable] [(balancedBimorphisms M N).IsCorepresentable]
    (p q k : ℕ) (hk : p + q = k) (x : M.M p) (y : N'.M q) :
    (relSmashMap M g).app k ((balancedBimorphisms M N').coreprx.1.b p q k hk x y) =
      (balancedBimorphisms M N).coreprx.1.b p q k hk x (g.f q y) :=
  congrArg (fun t => t.1.b p q k hk x y)
    (((balancedBimorphisms M N').corepresentableBy.homEquiv_eq (relSmashMap M g)).symm.trans
      (Equiv.apply_symm_apply _ _))

/-- Maps out of `M ∧_R N` agreeing on every `x ∧ y` are equal. -/
theorem relSmash_hom_ext (M : R.RightModule) {N : R.LeftModule}
    [(balancedBimorphisms M N).IsCorepresentable] {Z : SymmetricSpectrum.{u}}
    {φ ψ : relSmash M N ⟶ Z}
    (h : ∀ p q k hk x y, φ.app k ((balancedBimorphisms M N).coreprx.1.b p q k hk x y) =
      ψ.app k ((balancedBimorphisms M N).coreprx.1.b p q k hk x y)) : φ = ψ := by
  apply (balancedBimorphisms M N).corepresentableBy.homEquiv.injective
  refine ((balancedBimorphisms M N).corepresentableBy.homEquiv_eq φ).trans
    (Eq.trans ?_ ((balancedBimorphisms M N).corepresentableBy.homEquiv_eq ψ).symm)
  exact Subtype.ext (bimorphism_ext fun p q k hk x y => h p q k hk x y)

/-- `M ∧_R −` preserves composition. -/
theorem relSmashMap_comp (M : R.RightModule) {N'' N' N : R.LeftModule} (g : N'' ⟶ N')
    (g' : N' ⟶ N) [(balancedBimorphisms M N'').IsCorepresentable]
    [(balancedBimorphisms M N').IsCorepresentable] [(balancedBimorphisms M N).IsCorepresentable] :
    relSmashMap M (g ≫ g') = relSmashMap M g ≫ relSmashMap M g' :=
  relSmash_hom_ext M fun p q k hk x y =>
    (relSmashMap_app M (g ≫ g') p q k hk x y).trans
      ((congrArg ((relSmashMap M g').app k) (relSmashMap_app M g p q k hk x y)).trans
        (relSmashMap_app M g' p q k hk x (g.f q y))).symm

/-- `r ∈ R₀` acts on `M ∧_R R` and on `L^R_k M = (M ∧_R R̄)_k` by `x ∧ y ↦ x ∧ µ(y, r)`.
Catalogue: ht-con-latching-object-3. -/
theorem rightAct_apply (M : R.RightModule)
    [(balancedBimorphisms M (truncLeft R)).IsCorepresentable]
    [(balancedBimorphisms M R.op.toRightModule).IsCorepresentable] (r : R.R 0) (p q k : ℕ)
    (h : p + q = k) (x : M.M p) :
    (∀ y : R.R q, (relSmashRightAct M r).app k
        ((balancedBimorphisms M R.op.toRightModule).coreprx.1.b p q k h x y) =
      (balancedBimorphisms M R.op.toRightModule).coreprx.1.b p q k h x (R.μ q 0 q rfl y r)) ∧
    ∀ y : (truncLeft R).M q, (latchingRightAct M r).app k
        ((balancedBimorphisms M (truncLeft R)).coreprx.1.b p q k h x y) =
      (balancedBimorphisms M (truncLeft R)).coreprx.1.b p q k h x
        ⟨R.μ q 0 q rfl y.1 r, fun hq =>
          (congrArg (fun t => R.μ q 0 q rfl t r) (y.2 hq)).trans (R.μ_base_left q 0 q rfl r)⟩ :=
  ⟨fun y => relSmashMap_app M (rightMul r) p q k h x y,
    fun y => relSmashMap_app (N' := truncLeft R) (N := truncLeft R) M
      (RightModule.truncateMap (rightMul r)) p q k h x y⟩

/-- `ν_n` is a map of `Σₙ`-`R₀`-objects: it commutes with the `Σₙ`-actions and with the right
action of every `r ∈ R₀` (`latchingRightAct` on `L^R_n M`, `relSmashRightAct` on `(M ∧_R R)_n`).
Catalogue: ht-con-latching-object-3. -/
theorem latchingMap_equivariant (M : R.RightModule)
    [(balancedBimorphisms M (truncLeft R)).IsCorepresentable]
    [(balancedBimorphisms M R.op.toRightModule).IsCorepresentable] (n : ℕ) :
    (∀ (γ : Equiv.Perm (Fin n)) (x : latchingObject M n),
      latchingMap M n ((latchingSpectrum M).act n γ x) =
        (relSmash M R.op.toRightModule).act n γ (latchingMap M n x)) ∧
    ∀ (r : R.R 0) (x : latchingObject M n),
      latchingMap M n ((latchingRightAct M r).app n x) =
        (relSmashRightAct M r).app n (latchingMap M n x) := by
  refine ⟨fun γ x => SymmetricSpectrum.Hom.act _ n γ x, fun r x => ?_⟩
  have e : latchingRightAct M r ≫
      relSmashMap (N' := truncLeft R) M (RightModule.truncateι R.op.toRightModule) =
      relSmashMap (N' := truncLeft R) M (RightModule.truncateι R.op.toRightModule) ≫
        relSmashRightAct M r := by
    refine (relSmashMap_comp (N'' := truncLeft R) (N' := truncLeft R) M
      (RightModule.truncateMap (rightMul r)) (RightModule.truncateι R.op.toRightModule)).symm.trans
        (Eq.trans ?_ (relSmashMap_comp (N'' := truncLeft R) M
          (RightModule.truncateι R.op.toRightModule) (rightMul r)))
    rfl
  exact congrArg
    (fun φ : relSmash M (truncLeft R) ⟶ relSmash M R.op.toRightModule => φ.app n x) e

/-- Degenerate level: the image of `Mₚ ∧ R̄₀` in `L^R_p M` is the base point (`R̄₀ = ∗`).
Catalogue: ht-con-latching-object-3. -/
theorem latchingObject_image_zero (M : R.RightModule)
    [(balancedBimorphisms M (truncLeft R)).IsCorepresentable] (p : ℕ) (x : M.M p)
    (y : (truncLeft R).M 0) :
    ((balancedBimorphisms M (truncLeft R)).coreprx.1.b p 0 p rfl x y : latchingObject M p) =
      (latchingSpectrum M).base p := by
  obtain rfl : y = (truncLeft R).base 0 := Subtype.ext (y.2 rfl)
  exact (balancedBimorphisms M (truncLeft R)).coreprx.1.base_right p 0 p rfl x

/-- Degenerate level: `R̄₀ = ∗`, so maps out of `M ∧_R R̄` are determined by the images of
`Mₚ ∧ R̄_q` with `q ≥ 1` (false for `M ∧_R R ≅ M`).
Catalogue: ht-con-latching-object-3. -/
theorem latchingSpectrum_hom_ext (M : R.RightModule)
    [(balancedBimorphisms M (truncLeft R)).IsCorepresentable] {Z : SymmetricSpectrum.{u}}
    (φ ψ : latchingSpectrum M ⟶ Z)
    (hφψ : ∀ p q k h x y,
      ((balancedBimorphisms M (truncLeft R)).corepresentableBy.homEquiv φ).1.b p (q + 1) k h x y =
        ((balancedBimorphisms M (truncLeft R)).corepresentableBy.homEquiv ψ).1.b p (q + 1) k h
          x y) : φ = ψ := by
  refine (balancedBimorphisms M (truncLeft R)).corepresentableBy.homEquiv.injective
    (Subtype.ext (bimorphism_ext fun p q k hk x y => ?_))
  cases q with
  | zero =>
    obtain rfl : y = (truncLeft R).base 0 := Subtype.ext (y.2 rfl)
    exact (SymmetricSpectrum.Bimorphism.base_right _ p 0 k hk x).trans
      (SymmetricSpectrum.Bimorphism.base_right _ p 0 k hk x).symm
  | succ q => exact hφψ p q k hk x y

end SymmetricRingSpectrum.LatchingSanity

namespace CategoryTheory.Pretriangulated.LatchingSanity

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasShift D ℤ] (E : UnitEvaluation.{w} D)

/-- `x̄` is the morphism corresponding to `x` under `ev`: `ev(x̄) = x`.
Catalogue: ht-con-toda-bracket-3. -/
theorem ev_evInv {k : ℤ} {X : D} (x : (E.π k).obj X) : E.ev (E.evInv x) = x :=
  (Equiv.ofBijective _ (E.ev_bijective k X)).apply_symm_apply x

/-- `ev(β ≫ α) = π(α)(ev β)`. -/
theorem ev_comp {k : ℤ} {X Y : D} (β : E.unitObj k ⟶ X) (α : X ⟶ Y) :
    E.ev (β ≫ α) = (E.π k).map α (E.ev β) := by
  simp only [UnitEvaluation.ev, Functor.map_comp, ConcreteCategory.comp_apply]

/-- `π_k` sends zero morphisms to zero maps. -/
theorem map_zero_apply {k : ℤ} {A B : D} (v : (E.π k).obj A) :
    (E.π k).map (0 : A ⟶ B) v = 0 := by
  have := E.additive k
  simp only [Functor.map_zero, ConcreteCategory.hom]
  rfl

/-- `ev(0) = 0`. -/
theorem ev_zero {k : ℤ} {X : D} : E.ev (0 : E.unitObj k ⟶ X) = 0 :=
  map_zero_apply E _

/-- `ev` is multiplicative: `ev(x̄ ∘ (S^k ∧ ȳ)) = x · y`.
Catalogue: ht-con-toda-bracket-3. -/
theorem ev_smashLift_comp {k l : ℤ} {X : D} (α : E.unitObj k ⟶ X) (y : (E.π l).obj (E.unitObj 0)) :
    E.ev (E.smashLift k y ≫ α) = E.act X rfl (E.ev α) y := by
  rw [ev_comp, UnitEvaluation.smashLift, ev_evInv, E.map_act]
  rfl

variable [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A nonempty bracket `⟨x, y, z⟩` forces `x · y = 0`.
Catalogue: ht-con-toda-bracket-3. -/
theorem mul_eq_zero_of_nonempty {X : D} {k l j : ℤ} (x : (E.π k).obj X)
    (y : (E.π l).obj (E.unitObj 0)) (z : (E.π j).obj (E.unitObj 0))
    (hne : (E.todaBracket x y z).Nonempty) : E.act X rfl x y = 0 := by
  obtain ⟨_, _, ⟨C, i, p, hT, a, c, hia, -, -⟩, -⟩ := hne
  have h0 : E.smashLift k y ≫ E.evInv x = 0 := by
    rw [← hia, ← Category.assoc,
      show E.smashLift k y ≫ i = 0 from comp_distTriang_mor_zero₁₂ _ hT, zero_comp]
  have := ev_smashLift_comp E (E.evInv x) y
  rw [h0, ev_zero, ev_evInv] at this
  exact this.symm

/-- A nonempty bracket `⟨x, y, z⟩` forces `y · z = 0`: `(S^{k+l} ∧ z̄) ≫ (S^k ∧ ȳ) = 0` has
`ev = (ι_k · 1) · (y · z)`, and `(ι_k · 1) · −` is injective.
Catalogue: ht-con-toda-bracket-3. -/
theorem mul_eq_zero_right_of_nonempty {X : D} {k l j : ℤ} (x : (E.π k).obj X)
    (y : (E.π l).obj (E.unitObj 0)) (z : (E.π j).obj (E.unitObj 0))
    (hne : (E.todaBracket x y z).Nonempty) : E.act (E.unitObj 0) rfl y z = 0 := by
  obtain ⟨_, _, ⟨C, i, p, hT, a, c, -, hcp, -⟩, -⟩ := hne
  have h1 : (E.smashLift (k + l) z ≫ E.smashLift k y)⟦(1 : ℤ)⟧' = 0 := by
    rw [Functor.map_comp, ← hcp, Category.assoc,
      show p ≫ (E.smashLift k y)⟦(1 : ℤ)⟧' = 0 from comp_distTriang_mor_zero₃₁ _ hT, comp_zero]
  have h0 : E.smashLift (k + l) z ≫ E.smashLift k y = 0 :=
    (shiftFunctor D (1 : ℤ)).map_injective (h1.trans (Functor.map_zero _ _ _).symm)
  have h2 := ev_smashLift_comp E (E.smashLift k y) z
  rw [h0, ev_zero, UnitEvaluation.smashLift, ev_evInv,
    E.act_assoc (E.unitObj k) rfl rfl rfl (add_assoc k l j).symm] at h2
  exact (E.act_unitClass_bijective k (l + j) (k + l + j) (add_assoc k l j).symm).1
    (h2.symm.trans (map_zero _).symm)

/-- Construction 2.5 written out: `w ∈ ⟨x, y, z⟩` iff `w` is the evaluation at `Σ(ι_{k+l+j} · 1)`
of `c ≫ a` for a distinguished triangle `(S^k ∧ ȳ, i, p)`, `i ≫ a = x̄`,
`c ≫ p = (S^{k+l} ∧ z̄)⟦1⟧'`.
Catalogue: ht-con-toda-bracket-3. -/
theorem mem_todaBracket_iff {X : D} {k l j : ℤ} (x : (E.π k).obj X)
    (y : (E.π l).obj (E.unitObj 0)) (z : (E.π j).obj (E.unitObj 0))
    (w : (E.π (1 + (k + l + j))).obj X) :
    w ∈ E.todaBracket x y z ↔
      ∃ (C : D) (i : E.unitObj k ⟶ C) (p : C ⟶ (E.unitObj (k + l))⟦(1 : ℤ)⟧),
        Triangle.mk (E.smashLift k y) i p ∈ distTriang D ∧
        ∃ (a : C ⟶ X) (c : (E.unitObj (k + l + j))⟦(1 : ℤ)⟧ ⟶ C), i ≫ a = E.evInv x ∧
          c ≫ p = (E.smashLift (k + l) z)⟦(1 : ℤ)⟧' ∧
          w = (E.π _).map (c ≫ a) ((E.susp _).hom.app _ (E.unitClass (k + l + j))) := by
  constructor
  · rintro ⟨_, ⟨C, i, p, hT, a, c, hia, hcp, rfl⟩, rfl⟩
    exact ⟨C, i, p, hT, a, c, hia, hcp, rfl⟩
  · rintro ⟨C, i, p, hT, a, c, hia, hcp, rfl⟩
    exact ⟨c ≫ a, ⟨C, i, p, hT, a, c, hia, hcp, rfl⟩, rfl⟩

/-- `0 ∈ ⟨0, y, z⟩` whenever `y · z = 0`.
Catalogue: ht-con-toda-bracket-3. -/
theorem zero_mem_todaBracket {X : D} {k l j : ℤ} (y : (E.π l).obj (E.unitObj 0))
    (z : (E.π j).obj (E.unitObj 0)) (hyz : E.act (E.unitObj 0) rfl y z = 0) :
    0 ∈ E.todaBracket (0 : (E.π k).obj X) y z := by
  have hx0 : E.evInv (0 : (E.π k).obj X) = 0 :=
    (E.ev_bijective k X).1 ((ev_evInv E 0).trans (ev_zero E).symm)
  have hγβ : E.smashLift (k + l) z ≫ E.smashLift k y = 0 := by
    refine (E.ev_bijective (k + l + j) (E.unitObj k)).1 ((ev_smashLift_comp E _ z).trans ?_)
    show _ = E.ev 0
    rw [UnitEvaluation.smashLift, ev_evInv,
      E.act_assoc (E.unitObj k) rfl rfl rfl (add_assoc k l j).symm, hyz, map_zero, ev_zero]
  obtain ⟨C, i, p, hT⟩ := distinguished_cocone_triangle (E.smashLift k y)
  obtain ⟨c, hc⟩ := Triangle.coyoneda_exact₃ _ (rot_of_distTriang _ hT)
    ((E.smashLift (k + l) z)⟦(1 : ℤ)⟧') (by
      show (E.smashLift (k + l) z)⟦(1 : ℤ)⟧' ≫ (-((E.smashLift k y)⟦(1 : ℤ)⟧')) = 0
      rw [Preadditive.comp_neg, ← Functor.map_comp, hγβ, Functor.map_zero, neg_zero])
  refine (mem_todaBracket_iff E _ y z 0).2 ⟨C, i, p, hT, 0, c, by rw [hx0]; exact Limits.comp_zero,
    hc.symm, ?_⟩
  exact ((congrArg (fun f => (E.π (1 + (k + l + j))).map f
    ((E.susp (k + l + j)).hom.app _ (E.unitClass (k + l + j))))
      (Limits.comp_zero (f := c) (Z := X))).trans
      (map_zero_apply E _)).symm

omit [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
/-- Every `m ∈ π_{1+n} X` is `π(f)(Σ(ι_n · 1))` for some `f : (S^n ∧ R)⟦1⟧ → X`. -/
theorem exists_map_susp_unitClass {n : ℤ} {X : D} (m : (E.π (1 + n)).obj X) :
    ∃ f : (E.unitObj n)⟦(1 : ℤ)⟧ ⟶ X,
      (E.π (1 + n)).map f ((E.susp n).hom.app _ (E.unitClass n)) = m := by
  let ε : (X⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ X := (shiftFunctorCompIsoId D (-1 : ℤ) 1 (by norm_num)).app X
  let g : E.unitObj n ⟶ X⟦(-1 : ℤ)⟧ :=
    E.evInv ((E.susp n).inv.app _ ((E.π (1 + n)).map ε.inv m))
  refine ⟨g⟦(1 : ℤ)⟧' ≫ ε.hom, ?_⟩
  have hn := congrArg (fun φ => φ.hom (E.unitClass n)) ((E.susp n).hom.naturality g)
  simp only [Functor.comp_map, ConcreteCategory.comp_apply] at hn
  have hg : (E.π n).map g (E.unitClass n) = _ := ev_evInv E _
  rw [Functor.map_comp, ConcreteCategory.comp_apply]
  erw [← hn, hg]
  rw [Iso.inv_hom_id_app_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ε.inv_hom_id,
    CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]

/-- The indeterminacy `π_{1+k+l}X · z`: `t ∈ ⟨x, y, z⟩` implies `t + m · z ∈ ⟨x, y, z⟩` for every
`m ∈ π_{1+(k+l)} X` (changing the extension `a` by `p ≫ m̄`; needs `Σ(w · z) = Σ(w) · z`).
Catalogue: ht-con-toda-bracket-3. -/
theorem add_act_mem_todaBracket {X : D} {k l j : ℤ} (x : (E.π k).obj X)
    (y : (E.π l).obj (E.unitObj 0)) (z : (E.π j).obj (E.unitObj 0))
    (t : (E.π (1 + (k + l + j))).obj X) (ht : t ∈ E.todaBracket x y z)
    (m : (E.π (1 + (k + l))).obj X) :
    t + E.act X (add_assoc 1 (k + l) j) m z ∈ E.todaBracket x y z := by
  obtain ⟨C, i, p, hT, a, c, hia, hcp, rfl⟩ := (mem_todaBracket_iff E x y z t).1 ht
  obtain ⟨f, hf⟩ := exists_map_susp_unitClass E m
  have hip : i ≫ p = 0 := comp_distTriang_mor_zero₂₃ _ hT
  refine (mem_todaBracket_iff E x y z _).2 ⟨C, i, p, hT, a + p ≫ f, c, ?_, hcp, ?_⟩
  · rw [Preadditive.comp_add, reassoc_of% hip, zero_comp, add_zero, hia]
  have := E.additive (1 + (k + l + j))
  have hz : (E.π (k + l + j)).map (E.smashLift (k + l) z) (E.unitClass (k + l + j)) =
      E.act (E.unitObj (k + l)) rfl (E.unitClass (k + l)) z := ev_evInv E _
  have hn := congrArg (fun φ => φ.hom (E.unitClass (k + l + j)))
    ((E.susp (k + l + j)).hom.naturality (E.smashLift (k + l) z))
  simp only [Functor.comp_map, ConcreteCategory.comp_apply] at hn
  have hadd : ∀ {A B : D} (φ ψ : A ⟶ B) (v : (E.π (1 + (k + l + j))).obj A),
      (E.π _).map (φ + ψ) v = (E.π _).map φ v + (E.π _).map ψ v := fun φ ψ v => by
    rw [Functor.map_add]
    rfl
  rw [Preadditive.comp_add, reassoc_of% hcp, hadd]
  congr 1
  rw [Functor.map_comp, ConcreteCategory.comp_apply, ← hn, hz,
    E.susp_act _ rfl (add_assoc 1 (k + l) j), E.map_act, hf]

end CategoryTheory.Pretriangulated.LatchingSanity

