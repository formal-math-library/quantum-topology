import Canon.AlgebraicTopology.Spectrum.Symmetric.Localization
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Logic.Equiv.Fintype

open CategoryTheory MonoidalCategory Equiv FinInjOmega

universe v u v' u'

namespace SymmetricSpectrum.Sanity

variable {V : Type u} [Category.{v} V] {C : Type u'} [Category.{v'} C] (L : LevelStructure V C)

/-- The diagonal of a constant `I`-spectrum carries the original `Σₙ`-action. -/
theorem diagonalLevel_const_ρ (X : C) (n : ℕ) (γ : Perm (Fin n)) :
    (L.diagonalLevel ((Functor.const FinitePart).obj X) n).ρ γ = ((L.ev n).obj X).ρ γ := by
  change ((L.ev n).obj X).ρ γ ≫ ((L.ev n).map (𝟙 X)).hom = _
  rw [CategoryTheory.Functor.map_id, Action.id_hom, Category.comp_id]

/-- If `Σₙ` acts trivially on `H(n)ₙ`, the diagonal action is the action through `H(γ)`. -/
theorem diagonalLevel_ρ_of_trivial (H : FinitePart ⥤ C) (n : ℕ)
    (h : ∀ γ, ((L.ev n).obj (H.obj (FinitePart.of n))).ρ γ = 1) (γ : Perm (Fin n)) :
    (L.diagonalLevel H n).ρ γ = ((L.ev n).map (H.map (FinitePart.perm γ))).hom := by
  change ((L.ev n).obj (H.obj (FinitePart.of n))).ρ γ ≫ _ = _
  rw [h]
  exact Category.id_comp _

/-- `ι : n → n + 1` is the inclusion `i ↦ i` (new element last). -/
theorem incl_apply (n : ℕ) (i : Fin n) :
    ((show Fin n ↪ Fin (n + 1) from (FinitePart.incl n).hom) i : ℕ) = i := rfl

/-- The structure maps of the diagonal of a constant `I`-spectrum are those of the spectrum. -/
theorem diagonal_const_σ (X : C) (D : L.Diagonal ((Functor.const FinitePart).obj X)) (n : ℕ) :
    (L.σ n).app D.obj ≫ (D.iso (n + 1)).hom.hom = L.susp.map (D.iso n).hom.hom ≫ (L.σ n).app X := by
  rw [D.iso_σ n]
  change _ ≫ (L.σ n).app X ≫ ((L.ev (n + 1)).map (𝟙 X)).hom = _
  rw [CategoryTheory.Functor.map_id, Action.id_hom]
  exact congrArg (fun g => L.susp.map (D.iso n).hom.hom ≫ g) (Category.comp_id _)

/-- Pasting two commutative squares in `V`. -/
theorem paste {P Q R T P' P'' : V} {s : P ⟶ Q} {p : Q ⟶ R} {q : R ⟶ T} {u : P ⟶ P'}
    {d : P' ⟶ R} {w : P' ⟶ P''} {t : P'' ⟶ T} (h1 : s ≫ p = u ≫ d) (h2 : d ≫ q = w ≫ t) :
    s ≫ p ≫ q = (u ≫ w) ≫ t := by
  rw [← Category.assoc, h1, Category.assoc, h2, Category.assoc]

/-- If level isomorphisms carry `a` to `b`, their inverses carry `b` to `a`. -/
theorem susp_inv_comm {n : ℕ} {M N : Action V (Perm (Fin n))}
    {M' N' : Action V (Perm (Fin (n + 1)))} (e : M ≅ N) (e' : M' ≅ N')
    (a : L.susp.obj M.V ⟶ M'.V) (b : L.susp.obj N.V ⟶ N'.V)
    (h : a ≫ e'.hom.hom = L.susp.map e.hom.hom ≫ b) :
    b ≫ e'.inv.hom = L.susp.map e.inv.hom ≫ a :=
  calc b ≫ e'.inv.hom = L.susp.map (e.inv.hom ≫ e.hom.hom) ≫ b ≫ e'.inv.hom := by
        rw [Action.inv_hom_hom, CategoryTheory.Functor.map_id, Category.id_comp]
    _ = L.susp.map e.inv.hom ≫ a ≫ e'.hom.hom ≫ e'.inv.hom := by
        rw [CategoryTheory.Functor.map_comp, Category.assoc, ← reassoc_of% h]
    _ = L.susp.map e.inv.hom ≫ a := by rw [Action.hom_inv_hom, Category.comp_id]

/-- The inverses of level isomorphisms commuting with the structure maps commute with
them. -/
theorem levels_inv_comm {X Y : C} (e : ∀ n, (L.ev n).obj X ≅ (L.ev n).obj Y)
    (he : ∀ n, (L.σ n).app X ≫ (e (n + 1)).hom.hom = L.susp.map (e n).hom.hom ≫ (L.σ n).app Y)
    (n : ℕ) :
    (L.σ n).app Y ≫ (e (n + 1)).inv.hom = L.susp.map (e n).inv.hom ≫ (L.σ n).app X :=
  susp_inv_comm L (e n) (e (n + 1)) ((L.σ n).app X) ((L.σ n).app Y) (he n)

/-- Level isomorphisms commuting with the structure maps give an isomorphism. -/
def isoOfLevels {X Y : C} (e : ∀ n, (L.ev n).obj X ≅ (L.ev n).obj Y)
    (he : ∀ n, (L.σ n).app X ≫ (e (n + 1)).hom.hom = L.susp.map (e n).hom.hom ≫ (L.σ n).app Y) :
    X ≅ Y where
  hom := L.homMk (fun n => (e n).hom) he
  inv := L.homMk (fun n => (e n).inv) (levels_inv_comm L e he)
  hom_inv_id := L.hom_ext _ _ fun n => by
    rw [CategoryTheory.Functor.map_comp, L.ev_map_homMk, L.ev_map_homMk, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id]
  inv_hom_id := L.hom_ext _ _ fun n => by
    rw [CategoryTheory.Functor.map_comp, L.ev_map_homMk, L.ev_map_homMk, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]

/-- A diagonal is unique up to isomorphism: two diagonals of `H` are isomorphic spectra. -/
theorem diagonal_iso_diagonal {H : FinitePart ⥤ C} (D D' : L.Diagonal H) :
    Nonempty (D.obj ≅ D'.obj) :=
  ⟨isoOfLevels L (fun n => D.iso n ≪≫ (D'.iso n).symm) fun n => by
    have h1 := D.iso_σ n
    have h2 := susp_inv_comm L (D'.iso n) (D'.iso (n + 1)) _ _ (D'.iso_σ n)
    simp only [Iso.trans_hom, Iso.symm_hom, Action.comp_hom, CategoryTheory.Functor.map_comp]
    exact paste h1 h2⟩

/-- `X` with the identity level isomorphisms is a diagonal of the constant `I`-spectrum
at `X`. -/
def constDiagonal (X : C) : L.Diagonal ((Functor.const FinitePart).obj X) where
  obj := X
  iso n := Action.mkIso (Iso.refl _) fun γ => by
    rw [Iso.refl_hom, diagonalLevel_const_ρ]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  iso_σ n := by
    change (L.σ n).app X ≫ 𝟙 _ = L.susp.map (𝟙 _) ≫ (L.σ n).app X ≫
      ((L.ev (n + 1)).map (𝟙 X)).hom
    simp only [CategoryTheory.Functor.map_id, Action.id_hom]
    exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The diagonal of the constant `I`-spectrum at `X` is `X`. -/
theorem diagonal_const_iso (X : C) (D : L.Diagonal ((Functor.const FinitePart).obj X)) :
    Nonempty (D.obj ≅ X) :=
  diagonal_iso_diagonal L D (constDiagonal L X)

/-- The map `X → f⁻¹X` in level `n` is `fₙⁿ`: level `n` of `X(f, 0 → n) = fⁿ`. -/
theorem diagonalLevelFromZero_selfMap {X : C} (f : X ⟶ X) (n : ℕ) :
    (L.diagonalLevelFromZero (selfMapFunctor f) n).hom =
      ((L.ev n).map ((show End X from f) ^ n)).hom := rfl

/-- The structure map of `f⁻¹X` in level `n` is `σₙ` followed by `fₙ₊₁`. -/
theorem telescope_σ {X : C} (f : X ⟶ X) (n : ℕ) :
    L.diagonalσ (selfMapFunctor f) n = (L.σ n).app X ≫ ((L.ev (n + 1)).map f).hom := by
  change (L.σ n).app X ≫ ((L.ev (n + 1)).map ((show End X from f) ^ ((n + 1) - n))).hom = _
  rw [Nat.add_sub_cancel_left, pow_one]

/-- `(f⁻¹X)ₙ = Xₙ` with the original `Σₙ`-action. -/
theorem telescope_ρ {X : C} (f : X ⟶ X) (n : ℕ) (γ : Perm (Fin n)) :
    (L.diagonalLevel (selfMapFunctor f) n).ρ γ = ((L.ev n).obj X).ρ γ := by
  change ((L.ev n).obj X).ρ γ ≫ ((L.ev n).map ((show End X from f) ^ (n - n))).hom = _
  rw [Nat.sub_self, pow_zero]
  change _ ≫ ((L.ev n).map (𝟙 X)).hom = _
  rw [CategoryTheory.Functor.map_id, Action.id_hom, Category.comp_id]

/-- For `T : f⁻¹X`, the structure map of `T` in level `n` is `σₙ` followed by `fₙ₊₁`. -/
theorem telescope_iso_σ {X : C} (f : X ⟶ X) (T : L.Telescope f) (n : ℕ) :
    (L.σ n).app T.obj ≫ (T.iso (n + 1)).hom.hom =
      L.susp.map (T.iso n).hom.hom ≫ (L.σ n).app X ≫ ((L.ev (n + 1)).map f).hom := by
  rw [T.iso_σ n, telescope_σ L f n]
  rfl

/-- `X` with the identity level isomorphisms is a diagonal of `X(Id, -)`. -/
def idTelescope (X : C) : L.Telescope (𝟙 X) where
  obj := X
  iso n := Action.mkIso (Iso.refl _) fun γ => by
    rw [Iso.refl_hom, telescope_ρ]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  iso_σ n := by
    rw [telescope_σ, CategoryTheory.Functor.map_id, Action.id_hom]
    change (L.σ n).app X ≫ 𝟙 _ = L.susp.map (𝟙 _) ≫ (L.σ n).app X ≫ 𝟙 _
    simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

/-- Inverting the identity: `Id⁻¹X ≅ X`. -/
theorem telescope_id_iso (X : C) (T : L.Telescope (𝟙 X)) : Nonempty (T.obj ≅ X) :=
  diagonal_iso_diagonal L T (idTelescope L X)

/-- Inverting the identity: `X(Id, -)` is the constant `I`-spectrum. -/
theorem selfMapFunctor_id_map {X : C} {p q : FinitePart} (a : p ⟶ q) :
    (selfMapFunctor (𝟙 X)).map a = 𝟙 X := by
  change (show End X from 𝟙 X) ^ (q.card - p.card) = 𝟙 X
  exact one_pow _

/-- `Id + Id = Id` in `I`. -/
theorem sum_id (p q : ℕ) :
    FinitePart.sum (𝟙 (FinitePart.of p)) (𝟙 (FinitePart.of q)) = 𝟙 (FinitePart.of (p + q)) := by
  refine InducedCategory.hom_ext (Function.Embedding.ext fun i => ?_)
  change finSumFinEquiv (Sum.map id id (finSumFinEquiv.symm i)) = i
  rw [Sum.map_id_id, id]
  exact finSumFinEquiv.apply_symm_apply i

/-- `γ + τ` acts as `γ` on the first block and as `τ` on the second. -/
theorem sum_perm_apply {p q : ℕ} (γ : Perm (Fin p)) (τ : Perm (Fin q)) (i : Fin p) (j : Fin q) :
    (show Fin (p + q) ↪ Fin (p + q) from
        (FinitePart.sum (FinitePart.perm γ) (FinitePart.perm τ)).hom) (Fin.castAdd q i) =
        Fin.castAdd q (γ i) ∧
      (show Fin (p + q) ↪ Fin (p + q) from
        (FinitePart.sum (FinitePart.perm γ) (FinitePart.perm τ)).hom) (Fin.natAdd p j) =
        Fin.natAdd p (τ j) := by
  constructor
  · change finSumFinEquiv (Sum.map γ τ (finSumFinEquiv.symm (Fin.castAdd q i))) = _
    simp only [finSumFinEquiv_symm_apply_castAdd, Sum.map_inl, finSumFinEquiv_apply_left]
  · change finSumFinEquiv (Sum.map γ τ (finSumFinEquiv.symm (Fin.natAdd p j))) = _
    simp only [finSumFinEquiv_symm_apply_natAdd, Sum.map_inr, finSumFinEquiv_apply_right]

section Monoidal

variable [MonoidalCategory C]

/-- The action maps of a pairing are `Σ_p × Σ_q`-equivariant, `γ × τ` acting on `H₃(p + q)`
through the block permutation `γ + τ`. -/
theorem ipairing_equivariant {H₁ H₂ H₃ : FinitePart ⥤ C} (P : IPairing H₁ H₂ H₃) {p q : ℕ}
    (γ : Perm (Fin p)) (τ : Perm (Fin q)) :
    (H₁.map (FinitePart.perm γ) ⊗ₘ H₂.map (FinitePart.perm τ)) ≫ P.app p q =
      P.app p q ≫ H₃.map (FinitePart.perm (finSumFinEquiv.permCongr (γ.sumCongr τ))) := by
  rw [P.naturality]
  rfl

/-- A pairing of selfmap `I`-spectra with action maps `μ` forces `μ ∘ (f ∧ Y) = h ∘ μ` and
`μ ∘ (X ∧ g) = h ∘ μ` (naturality at `ι : 0 → 1` in either variable). -/
theorem selfMap_pairing_compat {X Y Z : C} {f : X ⟶ X} {g : Y ⟶ Y} {h : Z ⟶ Z}
    (μ : X ⊗ Y ⟶ Z) (P : IPairing (selfMapFunctor f) (selfMapFunctor g) (selfMapFunctor h))
    (hP : ∀ p q, P.app p q = μ) : f ▷ Y ≫ μ = μ ≫ h ∧ X ◁ g ≫ μ = μ ≫ h := by
  have h1 := P.naturality (FinitePart.incl 0) (𝟙 (FinitePart.of 0))
  have h2 := P.naturality (𝟙 (FinitePart.of 0)) (FinitePart.incl 0)
  rw [hP, hP] at h1 h2
  change ((show End X from f) ^ (1 - 0) ⊗ₘ (show End Y from g) ^ (0 - 0)) ≫ μ =
    μ ≫ (show End Z from h) ^ (1 + 0 - (0 + 0)) at h1
  change ((show End X from f) ^ (0 - 0) ⊗ₘ (show End Y from g) ^ (1 - 0)) ≫ μ =
    μ ≫ (show End Z from h) ^ (0 + 1 - (0 + 0)) at h2
  simp only [Nat.add_zero, Nat.zero_add, Nat.sub_zero, Nat.sub_self, pow_one, pow_zero,
    End.one_def, tensorHom_id, id_tensorHom] at h1 h2
  exact ⟨h1, h2⟩

/-- Degenerate case `f = g = h = Id`: every `μ` is the action map of a pairing of constant
`I`-spectra. -/
theorem selfMapPairing_id {X Y Z : C} (μ : X ⊗ Y ⟶ Z) :
    ∃ P : IPairing (selfMapFunctor (𝟙 X)) (selfMapFunctor (𝟙 Y)) (selfMapFunctor (𝟙 Z)),
      ∀ p q, P.app p q = μ :=
  ⟨selfMapPairing μ (by simp only [id_whiskerRight, Category.id_comp, Category.comp_id])
    (by simp only [whiskerLeft_id, Category.id_comp, Category.comp_id]), fun _ _ => rfl⟩

/-- The unit `η : S⁰ → R` is central. -/
theorem isCentral_one {R : C} [MonObj R] : IsCentral (MonObj.one : 𝟙_ C ⟶ R) := by
  rw [IsCentral, MonObj.one_mul, MonObj.mul_one, Iso.inv_hom_id, Iso.inv_hom_id]

/-- Left multiplication by the unit is the identity, so `M[1/η]` inverts the identity. -/
theorem leftMul_one {R : C} [MonObj R] (M : C) [ModObj R M] :
    leftMul (MonObj.one : 𝟙_ C ⟶ R) M = 𝟙 M := by
  have h : (MonObj.one : 𝟙_ C ⟶ R) ▷ M ≫ ModObj.smul (M := R) (X := M) = (λ_ M).hom := by
    simp only [ModObj.one_smul_self]
  rw [leftMul, h, Iso.inv_hom_id]

/-- Inverting the unit does nothing, `R[1/1] ≅ R` (left multiplication by `1` is the
identity, and `Id⁻¹R ≅ R`). -/
theorem localizedRing_one_iso {R : C} [MonObj R] (T : L.LocalizedRing (MonObj.one : 𝟙_ C ⟶ R)) :
    Nonempty (T.obj ≅ R) := by
  have hf : (λ_ R).inv ≫ (MonObj.one : 𝟙_ C ⟶ R) ▷ R ≫ MonObj.mul = 𝟙 R := by
    rw [MonObj.one_mul, Iso.inv_hom_id]
  have key : ∀ (f : R ⟶ R) (_ : f = 𝟙 R) (T : L.Telescope f), Nonempty (T.obj ≅ R) := by
    rintro _ rfl T
    exact telescope_id_iso L R T
  exact key _ hf T

end Monoidal

section Ring

variable [MonoidalCategory V] [BraidedCategory V] (A : RingLevels V)

/-- Twisting by `x = ι₁` (central by `unit_central`) recovers the unit maps of `R`. -/
theorem twistedUnit_unit (n : ℕ) :
    A.twistedUnit (A.unit 1).hom A.unit_central n = A.unit n := by
  refine Action.Hom.ext ?_
  change A.twistedUnitMap (A.unit 1).hom n = (A.unit n).hom
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | n + 2, ih => rw [A.unit_succ n, RingLevels.twistedUnitMap, ih (n + 1) (by omega)]

/-- Twisting by `ι₁` gives back `R`: `R^(ι₁) = R`. -/
theorem twist_unit_one : A.twist (A.unit 1).hom A.unit_central = A := by
  have h := funext (twistedUnit_unit A)
  revert h
  cases A
  intro h
  simp only [RingLevels.twist]
  congr

/-- The second twisted unit map is `S² ≅ S¹ ∧ S¹ → R₁ ∧ R₁ → R₂`, `μ₁,₁ ∘ (x ∧ x)`. -/
theorem twistedUnit_two (x : (A.sphere 1).V ⟶ (A.R 1).V) (hx : A.IsCentral x) :
    (A.twistedUnit x hx 2).hom = (A.sphereSucc 1).hom ≫ (x ⊗ₘ x) ≫ A.mul 1 1 := rfl

/-- `R^(x)` keeps the multiplication of `R`; its first unit map is `x`. -/
theorem twist_mul_unit (x : (A.sphere 1).V ⟶ (A.R 1).V) (hx : A.IsCentral x) :
    (A.twist x hx).mul = A.mul ∧ ((A.twist x hx).unit 1).hom = x :=
  ⟨rfl, rfl⟩

/-- `ϕₚ` is adjoint to `r ∧ s ↦ μₚ,ₚ(r ∧ ιₚ(s))`. -/
theorem uncurry_comparison [MonoidalClosed V] (p : ℕ) :
    MonoidalClosed.uncurry (A.comparison p) =
      (β_ (A.sphere p).V (A.R p).V).hom ≫ (A.R p).V ◁ (A.unit p).hom ≫ A.mul p p := by
  rw [RingLevels.comparison, MonoidalClosed.uncurry_curry]
  rfl

/-- `ϕ₀` is adjoint to the braided right unitor `S⁰ ∧ R₀ → R₀ ∧ S⁰ ≅ R₀ ∧ 𝟙 ≅ R₀`: `ι₀` is a
right unit. -/
theorem uncurry_comparison_zero [MonoidalClosed V] :
    MonoidalClosed.uncurry (A.comparison 0) =
      (β_ (A.sphere 0).V (A.R 0).V).hom ≫ (A.R 0).V ◁ A.sphereZero.hom ≫ (ρ_ (A.R 0).V).hom := by
  rw [RingLevels.comparison, MonoidalClosed.uncurry_curry, RingLevels.comparisonAdjoint]
  congr 1
  calc (A.R 0).V ◁ (A.unit 0).hom ≫ A.mul 0 0
      = (A.R 0).V ◁ A.sphereZero.hom ≫ (ρ_ _).hom ≫ ((ρ_ _).inv ≫
          (A.R 0).V ◁ (A.sphereZero.inv ≫ (A.unit 0).hom) ≫ A.mul 0 0) := by
        simp only [Iso.hom_inv_id_assoc, whiskerLeft_comp, Category.assoc,
          whiskerLeft_hom_inv_assoc]
    _ = _ := by rw [A.mul_unit 0, Category.comp_id]

end Ring

end SymmetricSpectrum.Sanity

namespace SymmetricSpectrum.Sanity.Prep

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

/-- The element `2 : S⁰ → ℤ`. -/
def two : 𝟙_ Type ⟶ (ℤ : Type) := ↾fun _ => 2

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

end Power

end SymmetricSpectrum.Sanity.Prep

namespace SymmetricSpectrum.Sanity.Prep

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
    change Fin.castAdd 1 (γ i) =
      finSumFinEquiv ((γ.sumCongr 1) (finSumFinEquiv.symm (Fin.castAdd 1 i)))
    rw [finSumFinEquiv_symm_apply_castAdd, Perm.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left]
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

attribute [local instance] intMon intSelfMod

/-- `2` is central in `ℤ`. -/
theorem two_isCentral : IsCentral two :=
  ConcreteCategory.hom_ext _ _ fun r => mul_comm (2 : ℤ) r

variable (K : Type)

/-- The ring levels `Rₙ = Sⁿ = Kⁿ` in `(Type, ×)`, `Σₙ` permuting coordinates, `μ` concatenation,
`ι` the identity: the sphere ring spectrum `Sym(K)` of the object `K`. -/
def powRingLevels : RingLevels Type where
  sphere := powAction K
  sphereZero := powZero K
  sphereSucc := powSucc K
  sphereSucc_zero := ConcreteCategory.hom_ext _ _ fun (x : Fin 1 → K) => by
    change ((fun i => x (Fin.castAdd 1 i), fun j => x (Fin.natAdd 0 j)) :
        (Fin 0 → K) × (Fin 1 → K)) = ((Fin.elim0 : Fin 0 → K), x)
    exact Prod.ext (funext fun i => i.elim0) (funext fun j => congrArg x (Fin.ext (by simp)))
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
      exact congrArg x (by rw [Equiv.symm_swap]; exact Equiv.swap_apply_left (0 : Fin 2) 1)
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact congrArg x (by rw [Equiv.symm_swap]; exact Equiv.swap_apply_right (0 : Fin 2) 1)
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

end SymmetricSpectrum.Sanity.Prep

namespace SymmetricSpectrum.Sanity

/-- `I`-sets (functors `I → Type`) as a `LevelStructure`: level `n` is `H(n)`, `Σₙ` acting
through `H(γ)`, structure map `H(ι) : H(n) → H(n + 1)` (symmetric spectra with respect to `S⁰`).
See more: Schwede, Symmetric spectra, Construction 8.33 (`I`-objects).
Catalogue: ht-con-diagonal-of-an-i-spectrum. -/
def iSpaceLevels_prepWitness : LevelStructure Type (FinitePart ⥤ Type) := Prep.iLevels Type

/-- The diagonal of the `I`-object of `I`-sets `H(p)(q) = (p) ⊔ (q)`: the `I`-set
`n ↦ (n) ⊔ (n)`, `Σₙ` acting diagonally on both summands.
See more: Schwede, Symmetric spectra, Construction 8.33.
Catalogue: ht-con-diagonal-of-an-i-spectrum. -/
def sumDiagonal_prepWitness : LevelStructure.Diagonal iSpaceLevels_prepWitness Prep.sumBifunctor :=
  Prep.diag Prep.sumBifunctor

/-- `(diag H)₁ = (1) ⊔ (1)` has two points: the diagonal is not the empty `I`-set. -/
theorem sumDiagonal_prepWitness_level_one :
    Nat.card (sumDiagonal_prepWitness.obj.obj (FinitePart.of 1)) = 2 := by
  change Nat.card (Fin 1 ⊕ Fin 1) = 2
  simp

section IntTwo

attribute [local instance] Prep.intMon Prep.intSelfMod

/-- The pairing `ℤ(λ₂, -) ∧ ℤ(λ₂, -) → ℤ(λ₂, - + -)` of Construction 6.53 for the ring `ℤ` of
`(Type, ×)` and the central non-unit `x = 2`: action maps the multiplication `ℤ × ℤ → ℤ`.
See more: Schwede, Symmetric spectra, Construction 6.52 (applied as in Construction 6.53).
Catalogue: ht-con-pairing-of-localizations. -/
def intTwoPairing_prepWitness :
    IPairing (selfMapFunctor ((λ_ (ℤ : Type)).inv ≫ Prep.two ▷ (ℤ : Type) ≫ MonObj.mul))
      (selfMapFunctor (leftMul Prep.two (ℤ : Type)))
      (selfMapFunctor (leftMul Prep.two (ℤ : Type))) :=
  localizedAction Prep.two Prep.two_isCentral ℤ

/-- The action map `α_{0,0}` of `intTwoPairing_prepWitness` is multiplication: `3 · 5 = 15`. -/
theorem intTwoPairing_prepWitness_app :
    (intTwoPairing_prepWitness.app 0 0) ((3 : ℤ), (5 : ℤ)) = (15 : ℤ) := rfl

/-- The selfmap inverted by `intTwoPairing_prepWitness` is multiplication by `2`. -/
theorem leftMul_two_apply (r : ℤ) : (leftMul Prep.two (ℤ : Type)) r = 2 * r := rfl

end IntTwo

/-- `2` is not a unit of `ℤ`: `intTwoPairing_prepWitness` inverts a non-invertible selfmap. -/
theorem two_not_isUnit : ¬ IsUnit (2 : ℤ) := by
  rw [Int.isUnit_iff]
  omega

/-- The ring levels of the sphere ring spectrum `Sym(ℤ)` of the object `ℤ` of `(Type, ×)`:
`Rₙ = Sⁿ = ℤⁿ`, `Σₙ` permuting coordinates, `μₙ,ₘ` concatenation, `ιₙ` the identity.
See more: Schwede, Symmetric spectra, Example 1.14 (the sphere ring spectrum), in `(Type, ×)`.
Catalogue: ht-def-the-ring-spectrum-r-x-with-twisted-unit-maps-and-its-compari. -/
def intPowRingLevels_prepWitness : RingLevels Type := Prep.powRingLevels ℤ

/-- `R₁ = ℤ¹` of `intPowRingLevels_prepWitness` has two distinct points. -/
theorem intPowRingLevels_prepWitness_R_one_ne :
    ((fun _ => 0 : Fin 1 → ℤ) : (intPowRingLevels_prepWitness.R 1).V) ≠
      (fun _ => 1 : Fin 1 → ℤ) :=
  fun h => absurd (congrFun h 0) (by norm_num)

/-- `μ₁,₁ : ℤ¹ × ℤ¹ → ℤ²` is concatenation: `μ₁,₁((3), (5)) = (3, 5)`. -/
theorem intPowRingLevels_prepWitness_mul_apply :
    (intPowRingLevels_prepWitness.mul 1 1) ((fun _ => 3 : Fin 1 → ℤ), (fun _ => 5 : Fin 1 → ℤ)) =
      (![3, 5] : Fin 2 → ℤ) := by
  funext i
  fin_cases i <;> rfl

/-- `γ ∈ Σ₂ = I(2, 2)` is the injection `γ` itself: the transposition sends `0` to `1`. Catches a
`perm` that forgets `γ` (the diagonal `Σₙ`-action of `diag H` would lose its `H(γ)` factor).
Catalogue: ht-con-diagonal-of-an-i-spectrum. -/
theorem perm_swap_apply_zero :
    (show Fin 2 ↪ Fin 2 from (FinitePart.perm (swap (0 : Fin 2) 1)).hom) 0 = 1 :=
  Equiv.swap_apply_left (0 : Fin 2) 1

/-- The diagonal action on `(diag H)₂ = (2) ⊔ (2)` for `H(p)(q) = (p) ⊔ (q)`: `(0 1)` acts on both
summands, so it moves `inl 0` to `inl 1` (through the `H(γ)` factor). Catches a diagonal action
that is only the internal one.
Catalogue: ht-con-diagonal-of-an-i-spectrum. -/
theorem sumDiagonal_prepWitness_ρ_swap :
    (iSpaceLevels_prepWitness.diagonalLevel Prep.sumBifunctor 2).ρ (swap (0 : Fin 2) 1)
      (Sum.inl 0 : Fin 2 ⊕ Fin 2) = (Sum.inl 1 : Fin 2 ⊕ Fin 2) := rfl

namespace Prep

/-- The constant `I`-set `ℤ`. -/
abbrev constInt : FinitePart ⥤ Type := (Functor.const FinitePart).obj ℤ

/-- `ℤ` under multiplication, levelwise, as a monoid object of `I`-sets (pointwise `×`). -/
abbrev constIntMon : MonObj constInt :=
  { one := { app _ := (↾fun _ => (1 : ℤ) : 𝟙_ Type ⟶ ℤ) }
    mul := { app _ := (↾fun p => p.1 * p.2 : (ℤ ⊗ ℤ : Type) ⟶ ℤ) }
    one_mul := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun (p : PUnit × ℤ) =>
      one_mul p.2)
    mul_one := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun (p : ℤ × PUnit) =>
      mul_one p.1)
    mul_assoc := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _
      fun (p : (ℤ × ℤ) × ℤ) => mul_assoc p.1.1 p.1.2 p.2) }

attribute [local instance] constIntMon

/-- `constInt` as a module over itself. -/
abbrev constIntSelfMod : ModObj constInt constInt := ModObj.regular constInt

/-- The element `2 : S⁰ → ℤ` of `constInt`, levelwise. -/
def constTwo : 𝟙_ (FinitePart ⥤ Type) ⟶ constInt :=
  { app _ := (↾fun _ => (2 : ℤ) : 𝟙_ Type ⟶ ℤ) }

/-- `constTwo` is not the unit `1`. -/
theorem constTwo_ne_one : constTwo ≠ (MonObj.one : 𝟙_ (FinitePart ⥤ Type) ⟶ constInt) :=
  fun h => by
    have h0 := congrArg (fun f => (f.app (FinitePart.of 0)) PUnit.unit) h
    change (2 : ℤ) = 1 at h0
    omega

end Prep

section LocalizedTwo

attribute [local instance] Prep.constIntMon Prep.constIntSelfMod

/-- `R[1/2]` for the levelwise ring `ℤ` of `I`-sets and `x = 2 ≠ 1`: the telescope of
multiplication by `2` on the constant `I`-set `ℤ`.
See more: Schwede, Symmetric spectra, Construction 6.53 (degree `0`), in `I`-sets.
Catalogue: ht-con-localization-of-a-ring-spectrum-at-an-element. -/
def localizedRingTwo_prepWitness : iSpaceLevels_prepWitness.LocalizedRing Prep.constTwo :=
  Prep.diag _

/-- `M[1/2]` for `M = ℤ` over the levelwise ring `ℤ` of `I`-sets and `x = 2 ≠ 1`.
See more: Schwede, Symmetric spectra, Construction 6.53 (degree `0`), in `I`-sets.
Catalogue: ht-con-localization-of-a-ring-spectrum-at-an-element. -/
def localizedModuleTwo_prepWitness :
    iSpaceLevels_prepWitness.LocalizedModule Prep.constTwo Prep.constInt :=
  Prep.diag _

/-- The structure map `R[1/2]₀ → R[1/2]₁` of `localizedRingTwo_prepWitness` is `r ↦ 2 · r`.
Catalogue: ht-con-localization-of-a-ring-spectrum-at-an-element. -/
theorem localizedRingTwo_prepWitness_σ :
    (localizedRingTwo_prepWitness.obj.map (FinitePart.incl 0) : (ℤ : Type) ⟶ (ℤ : Type)) =
      ↾(fun r : ℤ => 2 * r) := rfl

/-- The structure map `M[1/2]₀ → M[1/2]₁` of `localizedModuleTwo_prepWitness` is `m ↦ 2 · m`.
Catalogue: ht-con-localization-of-a-ring-spectrum-at-an-element. -/
theorem localizedModuleTwo_prepWitness_σ :
    (localizedModuleTwo_prepWitness.obj.map (FinitePart.incl 0) : (ℤ : Type) ⟶ (ℤ : Type)) =
      ↾(fun r : ℤ => 2 * r) := rfl

end LocalizedTwo

/-- There are a ring `R` of `I`-sets, an `x : S⁰ → R` with `x ≠ 1` and an `R[1/x]` that is NOT
isomorphic to `R` (against `localizedRing_one_iso`: `R[1/1] ≅ R`).
Catalogue: ht-con-localization-of-a-ring-spectrum-at-an-element. -/
theorem exists_localizedRing_not_iso :
    ∃ (L : LevelStructure Type (FinitePart ⥤ Type)) (R : FinitePart ⥤ Type) (_ : MonObj R)
      (x : 𝟙_ (FinitePart ⥤ Type) ⟶ R), x ≠ MonObj.one ∧
        ∃ T : L.LocalizedRing x, IsEmpty (T.obj ≅ R) :=
  ⟨Prep.iLevels Type, Prep.constInt, Prep.constIntMon, Prep.constTwo, Prep.constTwo_ne_one,
    localizedRingTwo_prepWitness, ⟨fun e => by
      have hn := NatTrans.naturality_apply e.hom (FinitePart.incl 0)
        (e.inv.app (FinitePart.of 0) (e.hom.app (FinitePart.of 1) (1 : ℤ)))
      rw [Iso.inv_hom_id_app_apply] at hn
      change e.hom.app (FinitePart.of 1) _ = e.hom.app (FinitePart.of 1) (1 : ℤ) at hn
      have h2 := congrArg (e.inv.app (FinitePart.of 1)) hn
      obtain ⟨r, hr⟩ : ∃ r : ℤ, 2 * r = 1 := ⟨e.inv.app (FinitePart.of 0)
        (e.hom.app (FinitePart.of 1) (1 : ℤ)),
        (Iso.hom_inv_id_app_apply e _ _).symm.trans (h2.trans (Iso.hom_inv_id_app_apply e _ _))⟩
      omega⟩⟩

/-- There are a ring `R` of `I`-sets, a left `R`-module `M`, an `x : S⁰ → R` with `x ≠ 1` and an
`M[1/x]` that is NOT isomorphic to `M`.
Catalogue: ht-con-localization-of-a-ring-spectrum-at-an-element. -/
theorem exists_localizedModule_not_iso :
    ∃ (L : LevelStructure Type (FinitePart ⥤ Type)) (R : FinitePart ⥤ Type) (_ : MonObj R)
      (M : FinitePart ⥤ Type) (_ : ModObj R M) (x : 𝟙_ (FinitePart ⥤ Type) ⟶ R),
        x ≠ MonObj.one ∧ ∃ T : L.LocalizedModule x M, IsEmpty (T.obj ≅ M) :=
  ⟨Prep.iLevels Type, Prep.constInt, Prep.constIntMon, Prep.constInt, Prep.constIntSelfMod,
    Prep.constTwo, Prep.constTwo_ne_one, localizedModuleTwo_prepWitness, ⟨fun e => by
      have hn := NatTrans.naturality_apply e.hom (FinitePart.incl 0)
        (e.inv.app (FinitePart.of 0) (e.hom.app (FinitePart.of 1) (1 : ℤ)))
      rw [Iso.inv_hom_id_app_apply] at hn
      change e.hom.app (FinitePart.of 1) _ = e.hom.app (FinitePart.of 1) (1 : ℤ) at hn
      have h2 := congrArg (e.inv.app (FinitePart.of 1)) hn
      obtain ⟨r, hr⟩ : ∃ r : ℤ, 2 * r = 1 := ⟨e.inv.app (FinitePart.of 0)
        (e.hom.app (FinitePart.of 1) (1 : ℤ)),
        (Iso.hom_inv_id_app_apply e _ _).symm.trans (h2.trans (Iso.hom_inv_id_app_apply e _ _))⟩
      omega⟩⟩

section Ring

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V] (A : RingLevels V)

/-- `R^(x)` keeps `ι₀` and `μ` of `R`, so its left unit law (`ι₀` a left unit of `μ₀,ₙ`) is
literally that of `R`. Catches `RingLevels` without the left unit law: the statement names it.
Catalogue: ht-def-the-ring-spectrum-r-x-with-twisted-unit-maps-and-its-compari. -/
theorem twist_unit_mul (x : (A.sphere 1).V ⟶ (A.R 1).V) (hx : A.IsCentral x) (n : ℕ) :
    (A.twist x hx).unit_mul n = A.unit_mul n := rfl

end Ring

end SymmetricSpectrum.Sanity

namespace SymmetricSpectrum.Sanity

/-- Every level structure has `Σₙ`-equivariant structure maps: `σₙ ∘ (γ ∧ S¹) = (γ + 1) ∘ σₙ`.
Catches a level structure whose `σₙ` ignores the symmetric group actions.
Catalogue: ht-con-diagonal-of-an-i-spectrum. -/
theorem levelStructure_σ_equivariant {V : Type 1} [Category.{0} V] {C : Type} [Category.{0} C]
    (L : LevelStructure V C) (n : ℕ) (X : C) (γ : Perm (Fin n)) :
    L.susp.map (((L.ev n).obj X).ρ γ) ≫ (L.σ n).app X =
      (L.σ n).app X ≫ ((L.ev (n + 1)).obj X).ρ (finSumFinEquiv.permCongr (γ.sumCongr 1)) :=
  L.σ_equivariant n X γ

/-- In every ring-level structure `S¹ ≅ S⁰ ∧ S¹` is `S¹ ≅ 𝟙 ∧ S¹ ≅ S⁰ ∧ S¹`. Catches ring levels
whose first sphere isomorphism is twisted by an automorphism.
Catalogue: ht-def-the-ring-spectrum-r-x-with-twisted-unit-maps-and-its-compari. -/
theorem ringLevels_sphereSucc_zero {V : Type 1} [Category.{0} V] [MonoidalCategory V]
    [BraidedCategory V] (A : RingLevels V) :
    (A.sphereSucc 0).hom = (λ_ (A.sphere 1).V).inv ≫ A.sphereZero.inv ▷ (A.sphere 1).V :=
  A.sphereSucc_zero

/-- The `I`-set levels (levels with several points) still form a level structure: on the `I`-set
`q ↦ (2) ⊔ (q)`, the transposition `(0 1)` moves `inr 0` to `inr 1` in level `2`, and `σ₂` keeps
it at `inr 1`. -/
theorem iSpaceLevels_prepWitness_σ_swap :
    ((iSpaceLevels_prepWitness.σ 2).app (Prep.sumBifunctor.obj (FinitePart.of 2)))
      (((iSpaceLevels_prepWitness.ev 2).obj (Prep.sumBifunctor.obj (FinitePart.of 2))).ρ (swap 0 1)
        (Sum.inr 0 : Fin 2 ⊕ Fin 2)) = (Sum.inr 1 : Fin 2 ⊕ Fin 3) := rfl

/-- The ring levels `ℤⁿ` still form ring levels: `S¹ ≅ S⁰ ∧ S¹` keeps the coordinate, `(7) ↦ (7)`.
-/
theorem intPowRingLevels_sphereSucc_zero_apply :
    ((intPowRingLevels_prepWitness.sphereSucc 0).hom (fun _ => (7 : ℤ))).2 0 = 7 := rfl

/-- Left multiplication by a central `x` is `R`-linear: `λ_x ∘ a = a ∘ (R ∧ λ_x)`. -/
theorem leftMul_linear {C : Type u'} [Category.{v'} C] [MonoidalCategory C] {R : C} [MonObj R]
    (x : 𝟙_ C ⟶ R) (hx : IsCentral x) (M : C) [ModObj R M] :
    R ◁ leftMul x M ≫ ModObj.smul (M := R) (X := M) =
      ModObj.smul (M := R) (X := M) ≫ leftMul x M :=
  (selfMap_pairing_compat _ (localizedAction x hx M) fun _ _ => rfl).2

/-- Every component of the degree-0 pairing `localizedAction` is the action `a`. -/
theorem localizedAction_app {C : Type u'} [Category.{v'} C] [MonoidalCategory C] {R : C}
    [MonObj R] (x : 𝟙_ C ⟶ R) (hx : IsCentral x) (M : C) [ModObj R M] (p q : ℕ) :
    (localizedAction x hx M).app p q = ModObj.smul (M := R) (X := M) := rfl

end SymmetricSpectrum.Sanity

