import Canon.AlgebraicTopology.Spectrum.Symmetric.Bimodule

open CategoryTheory OnePoint Opposite

universe u

namespace SymmetricRingSpectrum.Sanity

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

/-- `χ_{1,q}` (transported to `Σ_{q+1}`) inverts `χ_{q,1}`. -/
theorem blockShuffleTo_mul_blockShuffle (q : ℕ) :
    Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q) * Equiv.Perm.blockShuffle q 1 = 1 := by
  ext i
  simp only [Equiv.Perm.blockShuffleTo, Equiv.Perm.blockShuffle, finAddFlip, Equiv.Perm.coe_mul,
    Equiv.coe_trans, Equiv.sumComm_apply, Function.comp_apply, finCongr_apply,
    Equiv.permCongr_apply, finCongr_symm, Fin.cast_cast, Fin.cast_eq_self, Equiv.trans_apply,
    Equiv.symm_apply_apply, Sum.swap_swap, Equiv.apply_symm_apply, Equiv.Perm.coe_one, id_eq]

/-- Bimorphisms with the same maps `b_{p,q}` are equal. -/
theorem bimorphism_ext {X Y Z : SymmetricSpectrum.{u}} {b c : X.Bimorphism Y Z}
    (h : ∀ p q k hk x y, b.b p q k hk x y = c.b p q k hk x y) : b = c := by
  cases b; cases c
  congr
  funext p q k hk x y
  exact h p q k hk x y

/-- Associativity of a module action with arbitrary names for the degrees. -/
theorem α_assoc' (M : R.RightModule) {n m p k₁ k₂ k : ℕ} (h₁ : n + m = k₁) (h₂ : m + p = k₂)
    (h : k₁ + p = k) (h' : n + k₂ = k) (x : M.M n) (y : R.R m) (z : R.R p) :
    M.α k₁ p k h (M.α n m k₁ h₁ x y) z = M.α n k₂ k h' x (R.μ m p k₂ h₂ y z) := by
  subst h₁ h₂ h
  exact M.α_assoc n m p x y z

/-- The second bilinearity law for a module action,
`σ(α(x, y), t) = (1 + χ_{1,q}) α(σ(x, t), y)`, from associativity, centrality and equivariance. -/
theorem α_σ_left (M : R.RightModule) (p q : ℕ) (x : M.M p) (y : R.R q) (t : sphere 1) :
    M.α (p + q) 1 (p + q + 1) rfl (M.α p q (p + q) rfl x y) (R.ι₁ t) =
      M.act (p + q + 1) (Equiv.Perm.blockSum p (q + 1)
        (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)))
        (M.α (p + 1) q (p + q + 1) (Nat.add_right_comm p 1 q)
          (M.α p 1 (p + 1) rfl x (R.ι₁ t)) y) := by
  rw [α_assoc' M rfl (Nat.add_comm 1 q) (Nat.add_right_comm p 1 q) rfl, ← R.μ_central q y t,
    ← congrArg (M.α p (q + 1) (p + q + 1) rfl · _) (show M.act p 1 x = x from
      congrArg (fun f : M.M p ≃ₜ M.M p => f x) (map_one (M.act p))),
    M.α_equivariant, ← M.α_assoc p q 1 x y (R.ι₁ t)]
  show _ = (M.act (p + q + 1) _ * M.act (p + q + 1) _) _
  rw [← map_mul, show (finCongr (rfl : p + (q + 1) = p + q + 1)).permCongr
      (Equiv.Perm.blockSum p (q + 1) (1, Equiv.Perm.blockShuffle q 1)) =
      Equiv.Perm.blockSum p (q + 1) (1, Equiv.Perm.blockShuffle q 1) from rfl, ← map_mul,
    Prod.mk_mul_mk, one_mul, blockShuffleTo_mul_blockShuffle, Prod.mk_one_one,
    map_one, map_one]
  rfl

/-- In `R^op`, `χ_{q,m} · µ^op(y, r) = µ(r, y)`: the left action of `R` on itself. -/
theorem op_μ_eq (q m k : ℕ) (h : q + m = k) (y : R.R q) (r : R.R m) :
    R.act k (Equiv.Perm.blockShuffleTo q m k h) (R.op.μ q m k h y r) =
      R.μ m q k ((Nat.add_comm m q).trans h) r y := by
  show (R.act k _ * R.act k _) _ = _
  rw [← map_mul, blockShuffleTo_mul_blockShuffleTo, map_one]
  rfl

/-- `µ^op(y, ι₁ t) = µ(y, ι₁ t)` (centrality), so `R` and `R^op` have the same
underlying symmetric spectrum. -/
theorem op_μ_ι₁ (q : ℕ) (y : R.R q) (t : sphere 1) :
    R.op.μ q 1 (q + 1) rfl y (R.ι₁ t) = R.μ q 1 (q + 1) rfl y (R.ι₁ t) := by
  show R.act (q + 1) _ (R.μ 1 q (q + 1) _ (R.ι₁ t) y) = _
  rw [← R.μ_central q y t]
  show (R.act (q + 1) _ * R.act (q + 1) _) _ = _
  rw [← map_mul, blockShuffleTo_mul_blockShuffle, map_one]
  rfl

/-- The action bimorphism `(M, R) → M`, `(x, r) ↦ α(x, r)`, with `R` a left module over
itself (the right `R^op`-module `R^op`). -/
noncomputable def leftActionBimorphism (M : R.RightModule) : SymmetricSpectrum.Bimorphism
    (RightModule.toSymmetricSpectrum R M)
    (RightModule.toSymmetricSpectrum R.op R.op.toRightModule)
    (RightModule.toSymmetricSpectrum R M) where
  b := M.α
  kcont := M.kcont_α
  base_left := M.α_base_left
  base_right := M.α_base_right
  equivariant := M.α_equivariant
  σ_right p q x y t := (congrArg (M.α p (q + 1) (p + q + 1) rfl x) (op_μ_ι₁ q y t)).trans
    (M.α_assoc p q 1 x y (R.ι₁ t)).symm
  σ_left := α_σ_left M

/-- The action bimorphism `(N, R) → N`, `(z, r) ↦ α(z, r)`, with `R` a right module over
itself. -/
def rightActionBimorphism (N : R.RightModule) : SymmetricSpectrum.Bimorphism
    (RightModule.toSymmetricSpectrum R N)
    (RightModule.toSymmetricSpectrum R R.toRightModule)
    (RightModule.toSymmetricSpectrum R N) where
  b := N.α
  kcont := N.kcont_α
  base_left := N.α_base_left
  base_right := N.α_base_right
  equivariant := N.α_equivariant
  σ_right p q x y t := (N.α_assoc p q 1 x y (R.ι₁ t)).symm
  σ_left := α_σ_left N

/-- Maps `M ∧_R N → Z` are exactly the bimorphisms `(M, N) → Z` with
`b(α(x, r), y) = b(x, χ_{q,m} α(y, r))`: the coequalizer's universal property, the shuffle included.
Catalogue: ht-con-tensor-product-over-a-ring-spectrum. -/
theorem relSmash_hom_equiv (M : R.RightModule) (N : R.op.RightModule)
    [(balancedBimorphisms M N).IsCorepresentable] (Z : SymmetricSpectrum.{u}) :
    Nonempty ((relSmash M N ⟶ Z) ≃ {b : SymmetricSpectrum.Bimorphism
      (RightModule.toSymmetricSpectrum R M) (RightModule.toSymmetricSpectrum R.op N) Z //
        ∀ p m q x r y, b.b (p + m) q (p + m + q) rfl (M.α p m (p + m) rfl x r) y =
          b.b p (m + q) (p + m + q) (Nat.add_assoc p m q).symm x (N.act (m + q)
            (Equiv.Perm.blockShuffleTo q m (m + q) (Nat.add_comm q m))
            (N.α q m (m + q) (Nat.add_comm q m) y r))}) :=
  ⟨(balancedBimorphisms M N).corepresentableBy.homEquiv⟩

/-- The universal bimorphism `M × N → M ∧_R N` identifies `σ(x, t) ∧ y` with `x ∧ ι₁(t) · y`.
Catalogue: ht-con-tensor-product-over-a-ring-spectrum. -/
theorem relSmash_universal_σ (M : R.RightModule) (N : R.op.RightModule)
    [(balancedBimorphisms M N).IsCorepresentable] (p q : ℕ) (x : M.M p) (t : sphere 1)
    (y : N.M q) :
    (Subtype.val ((balancedBimorphisms M N).corepresentableBy.homEquiv
      (𝟙 (relSmash M N)))).b (p + 1) q (p + 1 + q) rfl
        ((RightModule.toSymmetricSpectrum R M).σ p x t) y =
    (Subtype.val ((balancedBimorphisms M N).corepresentableBy.homEquiv
      (𝟙 (relSmash M N)))).b p (1 + q) (p + 1 + q) (Nat.add_assoc p 1 q).symm x
        (N.act (1 + q) (Equiv.Perm.blockShuffleTo q 1 (1 + q) (Nat.add_comm q 1))
          (N.α q 1 (1 + q) (Nat.add_comm q 1) y (R.ι₁ t))) :=
  Subtype.property ((balancedBimorphisms M N).corepresentableBy.homEquiv
    (𝟙 (relSmash M N))) p 1 q x (R.ι₁ t) y

/-- Degenerate case: `M ∧_R ∗ = ∗`, i.e. if every `N_q` is a point then `M ∧_R N` is initial
(a bimorphism into `Z` is based in its second variable).
Catalogue: ht-con-tensor-product-over-a-ring-spectrum. -/
theorem relSmash_hom_subsingleton (M : R.RightModule) (N : R.op.RightModule)
    [(balancedBimorphisms M N).IsCorepresentable] (hN : ∀ q, Subsingleton (N.M q))
    (Z : SymmetricSpectrum.{u}) : Subsingleton (relSmash M N ⟶ Z) :=
  ⟨fun f g => (balancedBimorphisms M N).corepresentableBy.homEquiv.injective <| Subtype.ext <|
    bimorphism_ext fun p q k hk x y => by
      obtain rfl : y = N.base q := (hN q).elim _ _
      exact (SymmetricSpectrum.Bimorphism.base_right _ p q k hk x).trans
        (SymmetricSpectrum.Bimorphism.base_right _ p q k hk x).symm⟩

/-- The action `(M, R) → M`, `(x, r) ↦ α(x, r)`, is `R`-balanced (`R` a left module over itself):
`α(α(x, r), y) = α(x, µ(r, y))`, the map underlying `M ∧_R R ≅ M`.
Catalogue: ht-con-tensor-product-over-a-ring-spectrum. -/
theorem isBalanced_leftActionBimorphism (M : R.RightModule) :
    IsBalanced (leftActionBimorphism M) := fun p m q x r y =>
  (M.α_assoc p m q x r y).trans (congrArg (M.α p (m + q) (p + m + q) _ x)
    (op_μ_eq q m (m + q) (Nat.add_comm q m) y r).symm)

/-- The action `(M, R) → M` is an `R`-balanced bimorphism, both bilinearity laws checked here:
some bimorphism `(M, R) → M` (`R` a left module over itself) has maps `α` and is balanced. Its
`σ_left` is the shuffled law `σ(α(x, y), t) = (1 × χ_{1,q}) α(σ(x, t), y)` (`α_σ_left`).
Catalogue: ht-con-tensor-product-over-a-ring-spectrum. -/
theorem exists_balanced_actionBimorphism (M : R.RightModule) :
    ∃ b : SymmetricSpectrum.Bimorphism (RightModule.toSymmetricSpectrum R M)
      (RightModule.toSymmetricSpectrum R.op R.op.toRightModule)
      (RightModule.toSymmetricSpectrum R M), b.b = M.α ∧ IsBalanced b :=
  ⟨{ b := M.α, kcont := M.kcont_α, base_left := M.α_base_left, base_right := M.α_base_right,
      equivariant := M.α_equivariant,
      σ_right := fun p q x y t => (congrArg (M.α p (q + 1) (p + q + 1) rfl x)
        (op_μ_ι₁ q y t)).trans (M.α_assoc p q 1 x y (R.ι₁ t)).symm,
      σ_left := α_σ_left M },
    rfl, fun p m q x r y => (M.α_assoc p m q x r y).trans
      (congrArg (M.α p (m + q) (p + m + q) _ x) (op_μ_eq q m (m + q) (Nat.add_comm q m) y r).symm)⟩

/-- Maps `Z → Hom_R(M, N)` are exactly the bimorphisms `(Z, M) → N` with
`b(z, α(x, r)) = α(b(z, x), r)`: the equalizer's universal property.
Catalogue: ht-con-hom-functor-for-modules-over-a-ring-spectrum. -/
theorem relHom_hom_equiv (M N : R.RightModule) [(linearBimorphisms M N).IsRepresentable]
    (Z : SymmetricSpectrum.{u}) :
    Nonempty ((Z ⟶ relHom M N) ≃ {b : SymmetricSpectrum.Bimorphism Z
      (RightModule.toSymmetricSpectrum R M) (RightModule.toSymmetricSpectrum R N) //
        ∀ p q m z x r, b.b p (q + m) (p + q + m) (Nat.add_assoc p q m).symm z
          (M.α q m (q + m) rfl x r) = N.α (p + q) m (p + q + m) rfl (b.b p q (p + q) rfl z x) r}) :=
  ⟨(linearBimorphisms M N).representableBy.homEquiv⟩

/-- The evaluation `Hom_R(M, N) ∧ M → N` is `R`-linear in `M`.
Catalogue: ht-con-hom-functor-for-modules-over-a-ring-spectrum. -/
theorem relHom_ev_linear (M N : R.RightModule) [(linearBimorphisms M N).IsRepresentable]
    (p q m : ℕ) (z : (relHom M N).X p) (x : M.M q) (r : R.R m) :
    (Subtype.val ((linearBimorphisms M N).representableBy.homEquiv (𝟙 (relHom M N)))).b
        p (q + m) (p + q + m) (Nat.add_assoc p q m).symm z (M.α q m (q + m) rfl x r) =
      N.α (p + q) m (p + q + m) rfl ((Subtype.val ((linearBimorphisms M N).representableBy.homEquiv
        (𝟙 (relHom M N)))).b p q (p + q) rfl z x) r :=
  Subtype.property ((linearBimorphisms M N).representableBy.homEquiv (𝟙 (relHom M N))) p q m z x r

/-- Degenerate case: `Hom_R(∗, N) = ∗`, i.e. if every `M_q` is a point then `Hom_R(M, N)` is
terminal (a bimorphism out of `(Z, M)` is based in its second variable).
Catalogue: ht-con-hom-functor-for-modules-over-a-ring-spectrum. -/
theorem relHom_hom_subsingleton (M N : R.RightModule) [(linearBimorphisms M N).IsRepresentable]
    (hM : ∀ q, Subsingleton (M.M q)) (Z : SymmetricSpectrum.{u}) :
    Subsingleton (Z ⟶ relHom M N) :=
  ⟨fun f g => (linearBimorphisms M N).representableBy.homEquiv.injective <| Subtype.ext <|
    bimorphism_ext fun p q k hk z x => by
      obtain rfl : x = M.base q := (hM q).elim _ _
      exact (SymmetricSpectrum.Bimorphism.base_right _ p q k hk z).trans
        (SymmetricSpectrum.Bimorphism.base_right _ p q k hk z).symm⟩

/-- The action `(N, R) → N`, `(z, r) ↦ α(z, r)`, is `R`-linear in `R`:
`α(z, µ(x, r)) = α(α(z, x), r)`, the map underlying `N → Hom_R(R, N)`.
Catalogue: ht-con-hom-functor-for-modules-over-a-ring-spectrum. -/
theorem isLinear_rightActionBimorphism (N : R.RightModule) :
    IsLinear (rightActionBimorphism N) := fun p q m z x r =>
  (N.α_assoc p q m z x r).symm

/-- A bimorphism `(R, R) → R` given by the multiplication `µ` is `R`-linear (associativity).
Catalogue: ht-con-hom-functor-for-modules-over-a-ring-spectrum. -/
theorem isLinear_of_b_eq_μ (b : SymmetricSpectrum.Bimorphism
    (RightModule.toSymmetricSpectrum R R.toRightModule)
    (RightModule.toSymmetricSpectrum R R.toRightModule)
    (RightModule.toSymmetricSpectrum R R.toRightModule)) (hb : b.b = R.μ) : IsLinear b := by
  intro p q m z x r
  rw [hb]
  exact (R.μ_assoc p q m z x r).symm

/-- In `M₂(R)`, multiplying `f` on the left by the transposition matrix `s(i) = (swap i, ι₀)`
(first `f`, then `s`) moves the entry of `f` in row `i` from column `j` to column `swap j`.
Catalogue: ht-con-matrix-ring-spectrum. -/
theorem matrixRing_swap_mul (MR : R.MatrixRing 2) {n : ℕ} (s : MR.toRing.R 0) (f : MR.toRing.R n)
    (hs : ∀ i, MR.e 0 s i = Quotient.mk _ (Equiv.swap 0 1 i, R.ι₀ ((0 : Fin 0 → ℝ) : sphere 0)))
    (i j : Fin 2) (x : R.R n) (hf : MR.e n f i = Quotient.mk _ (j, x)) :
    MR.e n (MR.toRing.μ 0 n n (Nat.zero_add n) s f) i = Quotient.mk _ (Equiv.swap 0 1 j, x) := by
  rw [MR.e_μ 0 n n (Nat.zero_add n) s f i j (Equiv.swap 0 1 j) _ x hf (hs j), R.μ_unit_left]

/-- `M₁(R)` is `R`: `x ↦ (0 ↦ (0, x))` is multiplicative.
Catalogue: ht-con-matrix-ring-spectrum. -/
theorem matrixRing_one_mul (MR : R.MatrixRing 1) {n m : ℕ} (x : R.R n) (y : R.R m) :
    MR.toRing.μ n m (n + m) rfl ((MR.e n).symm fun _ => Quotient.mk _ (0, x))
      ((MR.e m).symm fun _ => Quotient.mk _ (0, y)) =
        (MR.e (n + m)).symm fun _ => Quotient.mk _ (0, R.μ n m (n + m) rfl x y) := by
  apply (MR.e (n + m)).injective
  refine Eq.trans ?_ ((MR.e (n + m)).apply_symm_apply _).symm
  funext i
  exact MR.e_μ n m (n + m) rfl _ _ i 0 0 x y (congrFun ((MR.e m).apply_symm_apply _) i)
    (congrFun ((MR.e n).apply_symm_apply _) 0)

variable (R) in
/-- `R̄₀` is a point (the right module structure).
Catalogue: ht-con-truncated-r-bimodule-r. -/
theorem truncRight_zero_subsingleton : Subsingleton ((truncRight R).M 0) :=
  ⟨fun x y => Subtype.ext ((x.2 rfl).trans (y.2 rfl).symm)⟩

variable (R) in
/-- `R̄₀` is a point (the left module structure).
Catalogue: ht-con-truncated-r-bimodule-r. -/
theorem truncLeft_zero_subsingleton : Subsingleton ((truncLeft R).M 0) :=
  ⟨fun x y => Subtype.ext ((x.2 rfl).trans (y.2 rfl).symm)⟩

variable (R) in
/-- The inclusion `R̄ₙ → Rₙ` is a bijection in every level `n ≥ 1`.
Catalogue: ht-con-truncated-r-bimodule-r. -/
theorem truncateι_bijective (n : ℕ) :
    Function.Bijective ((RightModule.truncateι R.toRightModule).f (n + 1)) :=
  ⟨Subtype.val_injective, fun x => ⟨⟨x, fun h => absurd h n.succ_ne_zero⟩, rfl⟩⟩

/-- The left and right actions on `R̄` commute: `(s · x) · r = s · (x · r)` on the shared spaces
of `truncRight R` and `truncLeft R`, the left action being `s · x = χ_{q,p} α^op(x, s)` as in
`IsBalanced`.
Catalogue: ht-con-truncated-r-bimodule-r. -/
theorem truncRight_truncLeft_comm (p q m : ℕ) (s : R.R p) (x : (truncRight R).M q)
    (r : R.R m) :
    (truncRight R).α (p + q) m (p + q + m) rfl
      ((truncLeft R).act (p + q) (Equiv.Perm.blockShuffleTo q p (p + q) (Nat.add_comm q p))
        ((truncLeft R).α q p (p + q) (Nat.add_comm q p) x s)) r =
    (truncLeft R).act (p + q + m)
      (Equiv.Perm.blockShuffleTo (q + m) p (p + q + m) (by omega))
      ((truncLeft R).α (q + m) p (p + q + m) (by omega)
        ((truncRight R).α q m (q + m) rfl x r) s) :=
  Subtype.ext <| (congrArg (R.μ (p + q) m (p + q + m) rfl · r)
    (op_μ_eq q p (p + q) (Nat.add_comm q p) x.1 s)).trans <| (R.μ_assoc p q m s x.1 r).trans
      (op_μ_eq (q + m) p (p + q + m) (by omega) (R.μ q m (q + m) rfl x.1 r) s).symm

end SymmetricRingSpectrum.Sanity

