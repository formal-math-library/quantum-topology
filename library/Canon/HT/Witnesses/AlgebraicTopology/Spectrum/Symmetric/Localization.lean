import Canon.AlgebraicTopology.Spectrum.Symmetric.Localization
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Logic.Equiv.Fintype

open CategoryTheory MonoidalCategory Equiv FinInjOmega SymmetricSpectrum

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Localization

section Levels

variable (V : Type*) [Category V]

/-- Level `n` of an `I`-object `F`: `F(n)`, `Σₙ` acting through `F(γ)`. -/
def levelAction {V : Type*} [Category V] (F : FinitePart ⥤ V) (n : ℕ) :
    Action V (Perm (Fin n)) where
  V := F.obj (FinitePart.of n)
  ρ :=
    { toFun γ := F.map (FinitePart.perm γ)
      map_one' := F.map_id _
      map_mul' γ δ := by
        rw [show FinitePart.perm (γ * δ) = FinitePart.perm δ ≫ FinitePart.perm γ from rfl,
          F.map_comp]
        rfl }

/-- `F ↦ F(n)` with its `Σₙ`-action. -/
def levelFunctor (n : ℕ) : (FinitePart ⥤ V) ⥤ Action V (Perm (Fin n)) where
  obj F := levelAction F n
  map η :=
    { hom := η.app (FinitePart.of n)
      comm γ := η.naturality (FinitePart.perm γ) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion `i ↦ i` of `p` into `p + k`. -/
def inclK (p k : ℕ) : FinitePart.of p ⟶ FinitePart.of (p + k) :=
  FinitePart.ofEmb (Fin.castAddEmb k)

theorem inclK_zero (p : ℕ) : inclK p 0 = 𝟙 (FinitePart.of p) :=
  InducedCategory.hom_ext (Function.Embedding.ext fun _ => Fin.ext rfl)

theorem inclK_succ (p k : ℕ) : inclK p (k + 1) = inclK p k ≫ FinitePart.incl (p + k) :=
  InducedCategory.hom_ext (Function.Embedding.ext fun _ => Fin.ext rfl)

open Classical in
/-- Every injection `α : p → p + k` is `ι^k` followed by a permutation of `p + k`. -/
theorem exists_perm_of_hom {p k : ℕ} (α : FinitePart.of p ⟶ FinitePart.of (p + k)) :
    ∃ γ : Perm (Fin (p + k)), α = inclK p k ≫ FinitePart.perm γ := by
  let a : Fin p ↪ Fin (p + k) := α.hom
  let c : Fin p ↪ Fin (p + k) := Fin.castAddEmb k
  let e : {x // x ∈ Set.range c} ≃ {x // x ∈ Set.range a} :=
    c.toEquivRange.symm.trans a.toEquivRange
  refine ⟨e.extendSubtype,
    InducedCategory.hom_ext (Function.Embedding.ext fun (i : Fin p) => ?_)⟩
  change a i = e.extendSubtype (c i)
  rw [Equiv.extendSubtype_apply_of_mem e (c i) ⟨i, rfl⟩]
  change a i = (a.toEquivRange (c.toEquivRange.symm ⟨c i, ⟨i, rfl⟩⟩) : Fin (p + k))
  rw [Function.Embedding.toEquivRange_symm_apply_self]
  rfl

variable {V} in
/-- Maps `ψₙ : X(n) → Y(n)` commuting with `X(γ), Y(γ)` and `X(ι), Y(ι)` are natural. -/
theorem natural_of_levels {X Y : FinitePart ⥤ V}
    (ψ : ∀ n, X.obj (FinitePart.of n) ⟶ Y.obj (FinitePart.of n))
    (hperm : ∀ n (γ : Perm (Fin n)),
      X.map (FinitePart.perm γ) ≫ ψ n = ψ n ≫ Y.map (FinitePart.perm γ))
    (hincl : ∀ n, X.map (FinitePart.incl n) ≫ ψ (n + 1) = ψ n ≫ Y.map (FinitePart.incl n))
    {p q : FinitePart} (α : p ⟶ q) : X.map α ≫ ψ q = ψ p ≫ Y.map α := by
  have hK : ∀ p k, X.map (inclK p k) ≫ ψ (p + k) = ψ p ≫ Y.map (inclK p k) := by
    intro p k
    induction k with
    | zero =>
      rw [inclK_zero, X.map_id, Y.map_id]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    | succ k ih =>
      rw [inclK_succ]
      show X.map (inclK p k ≫ FinitePart.incl (p + k)) ≫ ψ (p + k + 1) =
        ψ p ≫ Y.map (inclK p k ≫ FinitePart.incl (p + k))
      rw [X.map_comp, Y.map_comp, Category.assoc, hincl, reassoc_of% ih]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le
    (Fin.le_of_embedding (show Fin p ↪ Fin q from α.hom))
  obtain ⟨γ, rfl⟩ := exists_perm_of_hom α
  rw [X.map_comp, Y.map_comp, Category.assoc, hperm, reassoc_of% hK p k]

/-- The `LevelStructure` of `I`-objects in `V`: levels `F(n)` with `Σₙ` acting through `F`,
`- ∧ S⁰ = Id`, structure maps `F(ι)`. -/
def iLevels : LevelStructure V (FinitePart ⥤ V) where
  susp := 𝟭 V
  ev := levelFunctor V
  σ n :=
    { app F := F.map (FinitePart.incl n)
      naturality _ _ η := (η.naturality (FinitePart.incl n)).symm }
  σ_equivariant n F γ := by
    change F.map (FinitePart.perm γ) ≫ F.map (FinitePart.incl n) =
      F.map (FinitePart.incl n) ≫
        F.map (FinitePart.perm (finSumFinEquiv.permCongr (γ.sumCongr 1)))
    rw [← F.map_comp, ← F.map_comp]
    congr 1
    refine InducedCategory.hom_ext (Function.Embedding.ext fun (i : Fin n) => ?_)
    change Fin.castSucc (γ i) = finSumFinEquiv.permCongr (γ.sumCongr 1) (Fin.castSucc i)
    rw [Equiv.permCongr_apply]
    simp
    rfl
  hom_ext _ _ h := NatTrans.ext (funext fun p => congrArg Action.Hom.hom (h p))
  homMk φ hφ :=
    { app p := (φ p).hom
      naturality _ _ α := natural_of_levels (fun n => (φ n).hom) (fun n γ => (φ n).comm γ) hφ α }
  ev_map_homMk _ _ _ := rfl

variable {V} in
/-- The diagonal `p ↦ H(p)(p)` of an `I`-object `H` of `I`-objects, `α` acting by
`H(α)(α)`. -/
def diagFunctor (H : FinitePart ⥤ FinitePart ⥤ V) : FinitePart ⥤ V where
  obj p := (H.obj p).obj p
  map {p q} α := (H.map α).app p ≫ (H.obj q).map α
  map_id p := by simp
  map_comp {p q r} α β := by
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [← (H.map β).naturality_assoc]

variable {V} in
/-- `diagFunctor H` is a diagonal of `H` for `iLevels`: `(diag H)ₙ = H(n)ₙ` on the nose, the two
`Σₙ`-actions and structure maps agreeing by naturality of `H(γ)` and `H(ι)`. -/
def diag (H : FinitePart ⥤ FinitePart ⥤ V) : (iLevels V).Diagonal H where
  obj := diagFunctor H
  iso n := Action.mkIso (Iso.refl _) fun γ => by
    change ((H.map (FinitePart.perm γ)).app (FinitePart.of n) ≫
        (H.obj (FinitePart.of n)).map (FinitePart.perm γ)) ≫ 𝟙 _ =
      𝟙 _ ≫ ((H.obj (FinitePart.of n)).map (FinitePart.perm γ) ≫
        (H.map (FinitePart.perm γ)).app (FinitePart.of n))
    rw [Category.comp_id, Category.id_comp, (H.map (FinitePart.perm γ)).naturality]
  iso_σ n := by
    change ((H.map (FinitePart.incl n)).app (FinitePart.of n) ≫
        (H.obj (FinitePart.of (n + 1))).map (FinitePart.incl n)) ≫ 𝟙 _ =
      𝟙 _ ≫ ((H.obj (FinitePart.of n)).map (FinitePart.incl n) ≫
        (H.map (FinitePart.incl n)).app (FinitePart.of (n + 1)))
    rw [Category.comp_id, Category.id_comp, (H.map (FinitePart.incl n)).naturality]

end Levels

/-- The `I`-object of `I`-sets `H(p)(q) = (p) ⊔ (q)`, injections acting blockwise. -/
def sumBifunctor : FinitePart ⥤ FinitePart ⥤ Type where
  obj p :=
    { obj q := Fin p ⊕ Fin q
      map β := ↾(Sum.map id (show Fin _ ↪ Fin _ from β.hom))
      map_id _ := ConcreteCategory.hom_ext _ _ fun x => by cases x <;> rfl
      map_comp _ _ := ConcreteCategory.hom_ext _ _ fun x => by cases x <;> rfl }
  map α :=
    { app q := ↾(Sum.map (show Fin _ ↪ Fin _ from α.hom) id)
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun x => by cases x <;> rfl }
  map_id _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => by
    cases x <;> rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => by
    cases x <;> rfl)

/-- `I`-spaces (functors `I → Type`) as a `LevelStructure`: level `n` is `H(n)`, `Σₙ` acting
through `H(γ)`, structure map `H(ι) : H(n) → H(n + 1)`.
See more: Schwede, Symmetric spectra, Construction 8.33 (`I`-objects), with `S¹` replaced by `S⁰`. -/
def iSpaceLevels : LevelStructure Type (FinitePart ⥤ Type) := iLevels Type

/-- The diagonal of the `I`-object of `I`-sets `H(p)(q) = (p) ⊔ (q)`: the `I`-set
`n ↦ (n) ⊔ (n)`, `Σₙ` acting diagonally on both summands.
See more: Schwede, Symmetric spectra, Construction 8.33. -/
def sumDiagonal : iSpaceLevels.Diagonal sumBifunctor := diag sumBifunctor

/-- `(diag H)₁ = (1) ⊔ (1)` has two points: the diagonal is not the empty `I`-set. -/
theorem sumDiagonal_level_one : Nat.card (sumDiagonal.obj.obj (FinitePart.of 1)) = 2 := by
  change Nat.card (Fin 1 ⊕ Fin 1) = 2
  simp

/-- The multiplicative monoid of `ℤ` as a monoid object of `(Type, ×)`. -/
abbrev intMon : MonObj (ℤ : Type) where
  one := ↾fun _ => 1
  mul := ↾fun p => p.1 * p.2
  one_mul := ConcreteCategory.hom_ext _ _ fun p => one_mul p.2
  mul_one := ConcreteCategory.hom_ext _ _ fun p => mul_one p.1
  mul_assoc := ConcreteCategory.hom_ext _ _ fun p => mul_assoc p.1.1 p.1.2 p.2

attribute [local instance] intMon

/-- `ℤ` as a module over itself. -/
abbrev intSelfMod : ModObj (ℤ : Type) (ℤ : Type) := ModObj.regular ℤ

attribute [local instance] intSelfMod

/-- The element `2 : S⁰ → ℤ`. -/
def two : 𝟙_ Type ⟶ (ℤ : Type) := ↾fun _ => 2

/-- `2` is central in `ℤ`. -/
theorem two_isCentral : IsCentral two :=
  ConcreteCategory.hom_ext _ _ fun r => mul_comm (2 : ℤ) r

/-- The pairing `ℤ(λ₂, -) ∧ ℤ(λ₂, -) → ℤ(λ₂, - + -)` of Schwede's Construction 6.53 for the ring
`ℤ` and `x = 2`: the action maps `α_{p,q}` are the multiplication `ℤ × ℤ → ℤ`, natural for
`(2^(p'-p), 2^(q'-q))` against `2^(p'+q'-p-q)`.
See more: Schwede, Symmetric spectra, Construction 6.52 (applied as in Construction 6.53). -/
def intTwoPairing :
    IPairing (selfMapFunctor ((λ_ (ℤ : Type)).inv ≫ two ▷ (ℤ : Type) ≫ MonObj.mul))
      (selfMapFunctor (leftMul two (ℤ : Type))) (selfMapFunctor (leftMul two (ℤ : Type))) :=
  localizedAction two two_isCentral ℤ

/-- The action map `α_{0,0}` of `intTwoPairing` is multiplication: `3 · 5 = 15`. -/
theorem intTwoPairing_app : (intTwoPairing.app 0 0) ((3 : ℤ), (5 : ℤ)) = (15 : ℤ) := rfl

/-- The selfmap inverted by `intTwoPairing` is multiplication by `2`. -/
theorem leftMul_two_apply (r : ℤ) : (leftMul two (ℤ : Type)) r = 2 * r := rfl

section Power

variable (K : Type)

/-- `Kⁿ = (Fin n → K)`, `Σₙ` permuting the coordinates: `γ · x = x ∘ γ⁻¹`. -/
abbrev powAction (n : ℕ) : Action Type (Perm (Fin n)) where
  V := Fin n → K
  ρ :=
    { toFun γ := ↾fun x => x ∘ γ.symm
      map_one' := rfl
      map_mul' _ _ := rfl }

/-- Transport along `a = b` of `Kᵃ` is precomposition with `Fin.cast`. -/
theorem eqToHom_pow {a b : ℕ} (h : a = b) (x : Fin a → K) :
    (eqToHom (congrArg (fun j => (powAction K j).V) h) :
      (powAction K a).V ⟶ (powAction K b).V) x = x ∘ Fin.cast h.symm := by
  subst h
  rfl

/-- `K⁰ ≅ *`. -/
def powZero : (powAction K 0).V ≅ 𝟙_ Type where
  hom := ↾fun _ => PUnit.unit
  inv := ↾fun _ => Fin.elim0
  hom_inv_id := ConcreteCategory.hom_ext _ _ fun _ => funext fun i => i.elim0
  inv_hom_id := rfl

/-- `Kⁿ⁺¹ ≅ Kⁿ × K¹`, splitting off the last coordinate. -/
def powSucc (n : ℕ) : (powAction K (n + 1)).V ≅ (powAction K n).V ⊗ (powAction K 1).V where
  hom := ↾fun (x : Fin (n + 1) → K) =>
    ((fun i => x (Fin.castAdd 1 i), fun j => x (Fin.natAdd n j)) : (Fin n → K) × (Fin 1 → K))
  inv := ↾fun (p : (Fin n → K) × (Fin 1 → K)) => Fin.append p.1 p.2
  hom_inv_id := ConcreteCategory.hom_ext _ _ fun _ => Fin.append_castAdd_natAdd
  inv_hom_id := ConcreteCategory.hom_ext _ _ fun p => by
    change ((fun i => Fin.append p.1 p.2 (Fin.castAdd 1 i),
      fun j => Fin.append p.1 p.2 (Fin.natAdd n j)) : (Fin n → K) × (Fin 1 → K)) = p
    simp only [Fin.append_left, Fin.append_right]
    rfl

/-- Concatenation `Kⁿ × Kᵐ → Kⁿ⁺ᵐ`. -/
def powMul (n m : ℕ) : (powAction K n).V ⊗ (powAction K m).V ⟶ (powAction K (n + m)).V :=
  ↾fun (p : (Fin n → K) × (Fin m → K)) => Fin.append p.1 p.2

variable {K}

theorem blockPerm_symm_castAdd {n m : ℕ} (γ : Perm (Fin n)) (τ : Perm (Fin m)) (l : Fin n) :
    (finSumFinEquiv.permCongr (γ.sumCongr τ)).symm (Fin.castAdd m l) =
      Fin.castAdd m (γ.symm l) := by
  rw [Equiv.symm_apply_eq, Equiv.permCongr_apply]
  simp

theorem blockPerm_symm_natAdd {n m : ℕ} (γ : Perm (Fin n)) (τ : Perm (Fin m)) (r : Fin m) :
    (finSumFinEquiv.permCongr (γ.sumCongr τ)).symm (Fin.natAdd n r) =
      Fin.natAdd n (τ.symm r) := by
  rw [Equiv.symm_apply_eq, Equiv.permCongr_apply]
  simp

theorem flip_symm_castAdd {m : ℕ} (h : m + 1 = 1 + m) (l : Fin m) :
    (finAddFlip.trans (finCongr (Nat.add_comm m 1))).symm (Fin.cast h (Fin.castAdd 1 l)) =
      Fin.natAdd 1 l := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  simp

theorem flip_symm_natAdd {m : ℕ} (h : m + 1 = 1 + m) (r : Fin 1) :
    (finAddFlip.trans (finCongr (Nat.add_comm m 1))).symm (Fin.cast h (Fin.natAdd m r)) =
      Fin.castAdd m r := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  simp

/-- Concatenation is `Σₙ × Σₘ`-equivariant. -/
theorem append_perm {n m : ℕ} (γ : Perm (Fin n)) (τ : Perm (Fin m)) (x : Fin n → K)
    (y : Fin m → K) : Fin.append (x ∘ γ.symm) (y ∘ τ.symm) =
      Fin.append x y ∘ (finSumFinEquiv.permCongr (γ.sumCongr τ)).symm := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun r => ?_) i
  · simp only [Function.comp_apply, blockPerm_symm_castAdd, Fin.append_left]
  · simp only [Function.comp_apply, blockPerm_symm_natAdd, Fin.append_right]

variable (K)

/-- The ring levels `Rₙ = Sⁿ = Kⁿ` in `(Type, ×)`, `Σₙ` permuting coordinates, `μ` concatenation,
`ι` the identity: the sphere ring spectrum `Sym(K)` of the object `K`. -/
def powRingLevels : RingLevels Type where
  sphere := powAction K
  sphereZero := powZero K
  sphereSucc := powSucc K
  sphereSucc_zero := ConcreteCategory.hom_ext _ _ fun (x : Fin 1 → K) => by
    change ((fun i => x (Fin.castAdd 1 i), fun j => x (Fin.natAdd 0 j)) :
        (Fin 0 → K) × (Fin 1 → K)) = ((Fin.elim0 : Fin 0 → K), x)
    exact Prod.ext (funext fun i => i.elim0)
      (funext fun _ => congrArg x (Fin.ext (Nat.zero_add _)))
  sphereSucc_equivariant n γ := ConcreteCategory.hom_ext _ _ fun (x : Fin (n + 1) → K) => by
    change ((fun i => x ((finSumFinEquiv.permCongr (γ.sumCongr 1)).symm (Fin.castAdd 1 i)),
        fun j => x ((finSumFinEquiv.permCongr (γ.sumCongr 1)).symm (Fin.natAdd n j))) :
          (Fin n → K) × (Fin 1 → K)) =
      ((fun i => x (Fin.castAdd 1 i)) ∘ γ.symm, fun j => x (Fin.natAdd n j))
    simp only [blockPerm_symm_castAdd, blockPerm_symm_natAdd]
    rfl
  sphere_swap_two := ConcreteCategory.hom_ext _ _ fun (x : Fin 2 → K) => by
    change ((fun i => x ((swap 0 1).symm (Fin.castAdd 1 i)),
        fun j => x ((swap 0 1).symm (Fin.natAdd 1 j))) : (Fin 1 → K) × (Fin 1 → K)) =
      (fun j => x (Fin.natAdd 1 j), fun i => x (Fin.castAdd 1 i))
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact congrArg x (by decide)
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact congrArg x (by decide)
  sphere_swap n := ConcreteCategory.hom_ext _ _ fun (x : Fin (n + 2) → K) => by
    let π := finSumFinEquiv.permCongr ((1 : Perm (Fin n)).sumCongr (swap (0 : Fin 2) 1))
    change (((fun i => x (π.symm (Fin.castAdd 1 (Fin.castAdd 1 i)))),
        (fun j => x (π.symm (Fin.castAdd 1 (Fin.natAdd n j))),
          fun j => x (π.symm (Fin.natAdd (n + 1) j)))) :
          (Fin n → K) × (Fin 1 → K) × (Fin 1 → K)) =
      ((fun i => x (Fin.castAdd 1 (Fin.castAdd 1 i))),
        (fun j => x (Fin.natAdd (n + 1) j), fun j => x (Fin.castAdd 1 (Fin.natAdd n j))))
    have e1 (i : Fin n) : π.symm (Fin.castAdd 1 (Fin.castAdd 1 i)) =
        Fin.castAdd 1 (Fin.castAdd 1 i) :=
      (blockPerm_symm_castAdd (m := 2) 1 (swap 0 1) i).trans (Fin.ext rfl)
    have e2 (j : Fin 1) : π.symm (Fin.castAdd 1 (Fin.natAdd n j)) = Fin.natAdd (n + 1) j := by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact (blockPerm_symm_natAdd (n := n) (m := 2) 1 (swap 0 1) 0).trans (Fin.ext rfl)
    have e3 (j : Fin 1) : π.symm (Fin.natAdd (n + 1) j) = Fin.castAdd 1 (Fin.natAdd n j) := by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact (blockPerm_symm_natAdd (n := n) (m := 2) 1 (swap 0 1) 1).trans (Fin.ext rfl)
    simp only [e1, e2, e3]
  R := powAction K
  mul := powMul K
  mul_equivariant n m γ τ := ConcreteCategory.hom_ext _ _
    fun (p : (Fin n → K) × (Fin m → K)) => append_perm γ τ p.1 p.2
  mul_assoc n m k := ConcreteCategory.hom_ext _ _
    fun (p : ((Fin n → K) × (Fin m → K)) × (Fin k → K)) => by
      change Fin.append (Fin.append p.1.1 p.1.2) p.2 =
        (eqToHom (congrArg (fun j => (powAction K j).V) (Nat.add_assoc n m k).symm) :
          (powAction K (n + (m + k))).V ⟶ (powAction K (n + m + k)).V)
          (Fin.append p.1.1 (Fin.append p.1.2 p.2))
      rw [eqToHom_pow K (Nat.add_assoc n m k).symm, Fin.append_assoc]
  unit _ := 𝟙 _
  unit_mul n := ConcreteCategory.hom_ext _ _ fun (x : Fin n → K) => by
    change Fin.append (Fin.elim0 : Fin 0 → K) x =
      (eqToHom (congrArg (fun j => (powAction K j).V) (Nat.zero_add n).symm) :
        (powAction K n).V ⟶ (powAction K (0 + n)).V) x
    rw [eqToHom_pow K (Nat.zero_add n).symm, Fin.append_left_nil _ _ rfl]
  mul_unit n := ConcreteCategory.hom_ext _ _ fun (x : Fin n → K) => by
    change Fin.append x (Fin.elim0 : Fin 0 → K) = x
    rw [Fin.append_right_nil _ _ rfl]
    rfl
  unit_succ n := ConcreteCategory.hom_ext _ _ fun (x : Fin (n + 2) → K) => by
    change x = Fin.append (fun i => x (Fin.castAdd 1 i))
      (fun (j : Fin 1) => x (Fin.natAdd (n + 1) j))
    exact (Fin.append_castAdd_natAdd (m := n + 1) (n := 1) (f := x)).symm
  unit_central m := ConcreteCategory.hom_ext _ _ fun (p : (Fin 1 → K) × (Fin m → K)) => by
    change (eqToHom (congrArg (fun j => (powAction K j).V) (Nat.add_comm 1 m)) :
        (powAction K (1 + m)).V ⟶ (powAction K (m + 1)).V)
        (Fin.append p.1 p.2 ∘ (finAddFlip.trans (finCongr (Nat.add_comm m 1))).symm) =
      Fin.append p.2 p.1
    rw [eqToHom_pow K (Nat.add_comm 1 m)]
    funext i
    refine Fin.addCases (fun l => ?_) (fun r => ?_) i
    · simp only [Function.comp_apply, flip_symm_castAdd, Fin.append_left, Fin.append_right]
    · simp only [Function.comp_apply, flip_symm_natAdd, Fin.append_left, Fin.append_right]

end Power

/-- The ring levels of the sphere ring spectrum `Sym(ℤ)` of the object `ℤ` of `(Type, ×)`:
`Rₙ = Sⁿ = ℤⁿ`, `Σₙ` permuting coordinates, `μₙ,ₘ` concatenation, `ιₙ` the identity.
See more: Schwede, Symmetric spectra, Example 1.14 (the sphere ring spectrum), in `(Type, ×)`. -/
def intPowRingLevels : RingLevels Type := powRingLevels ℤ

/-- `R₁ = ℤ¹` of `intPowRingLevels` has two distinct points. -/
theorem intPowRingLevels_R_one_ne :
    ((fun _ => 0 : Fin 1 → ℤ) : (intPowRingLevels.R 1).V) ≠ (fun _ => 1 : Fin 1 → ℤ) :=
  fun h => absurd (congrFun h 0) (by decide)

/-- `μ₁,₁ : ℤ¹ × ℤ¹ → ℤ²` is concatenation: `μ₁,₁((3), (5)) = (3, 5)`. -/
theorem intPowRingLevels_mul_apply :
    (intPowRingLevels.mul 1 1) ((fun _ => 3 : Fin 1 → ℤ), (fun _ => 5 : Fin 1 → ℤ)) =
      (![3, 5] : Fin 2 → ℤ) := by
  funext i
  fin_cases i <;> rfl

/-- `2` is not a unit of `ℤ`: `intTwoPairing` inverts a non-invertible selfmap. -/
theorem two_not_isUnit : ¬ IsUnit (2 : ℤ) := by
  rw [Int.isUnit_iff]
  omega

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Localization

