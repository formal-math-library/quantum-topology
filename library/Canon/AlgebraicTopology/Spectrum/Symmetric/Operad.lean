import Canon.AlgebraicTopology.Spectrum.Symmetric.FunctionSpectrum
import Canon.AlgebraicTopology.Spectrum.Symmetric.TrueHomotopyGroups
import Canon.CategoryTheory.Monad.Algebra
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe v u v' u'

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace MonoidalCategory

/-- The power `f^(n) : X^(n) → Y^(n)` of a morphism.
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6, including
equation (6.4)).
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
def rightTensorPowMap {X Y : C} (f : X ⟶ Y) : ∀ n, rightTensorPow X n ⟶ rightTensorPow Y n
  | 0 => 𝟙 _
  | 1 => f
  | n + 2 => f ⊗ₘ rightTensorPowMap f (n + 1)

/-- `X ⊗ X^(n) ≅ X^(n+1)` (the right unitor for `n = 0`).
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6, including
equation (6.4)).
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
def rightTensorPowCons (X : C) : ∀ n, X ⊗ rightTensorPow X n ≅ rightTensorPow X (n + 1)
  | 0 => ρ_ X
  | _ + 1 => Iso.refl _

/-- Concatenation `X^(a) ⊗ X^(b) ≅ X^(a+b)`, through the associators.
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6, including
equation (6.4)).
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
def rightTensorPowAdd (X : C) :
    ∀ a b, rightTensorPow X a ⊗ rightTensorPow X b ≅ rightTensorPow X (a + b)
  | 0, b => λ_ _ ≪≫ eqToIso (congrArg (rightTensorPow X) (Nat.zero_add b).symm)
  | 1, b => rightTensorPowCons X b ≪≫ eqToIso (congrArg (rightTensorPow X) (Nat.add_comm b 1))
  | a + 2, b => α_ _ _ _ ≪≫ whiskerLeftIso X (rightTensorPowAdd X (a + 1) b) ≪≫
      rightTensorPowCons X _ ≪≫ eqToIso (congrArg (rightTensorPow X) (by omega))

end MonoidalCategory

/-- Block sizes of `a ∘ᵢ b` for `b` of arity `n`: `n` at input `i`, `1` at the other inputs.
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6, including
equation (6.4)).
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
def MonoidalOperad.slotSizes {m : ℕ} (i : Fin (m + 1)) (n : ℕ) (j : Fin (m + 1)) : ℕ :=
  if j = i then n else 1

/-- The inputs of `a ∘ᵢ b` in blocks: input `j` of `a` becomes block `j` (`b`'s inputs at
`i`).
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6, including
equation (6.4)).
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
def MonoidalOperad.slotEquiv {m : ℕ} (i : Fin (m + 1)) (n : ℕ) :
    Fin (m + n) ≃ Σ j, Fin (slotSizes i n j) :=
  (finCongr (by
    rw [Fin.sum_univ_succAbove _ i]
    simp only [slotSizes, ↓reduceIte, Fin.succAbove_ne, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    omega)).trans finSigmaFinEquiv.symm

/-- The permutation `1 ∘ᵢ τ` of the inputs of `a ∘ᵢ b`: `τ` on the block of `b`.
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6, including
equation (6.4)).
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
def MonoidalOperad.innerPerm {m n : ℕ} (i : Fin (m + 1)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m + n)) :=
  (slotEquiv i n).symm.permCongr (Equiv.sigmaCongrRight fun j =>
    if h : j = i then (finCongr (by simp only [slotSizes, h, ↓reduceIte])).permCongr τ else 1)

/-- The permutation `σ ∘ᵢ 1`: block `j` of `a ∘ᵢ b` moved to block `σ j` of
`(σa) ∘_{σi} b`.
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6, including
equation (6.4)).
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
def MonoidalOperad.blockPerm {m : ℕ} (i : Fin (m + 1)) (n : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm (Fin (m + n)) :=
  (slotEquiv i n).trans ((Equiv.sigmaCongr σ fun _ =>
    finCongr (by simp only [slotSizes, EmbeddingLike.apply_eq_iff_eq])).trans
    (slotEquiv (σ i) n).symm)

/-- The permutation `σ + 1ₙ` of `Fin (k + n)`: `σ` on the first `k` inputs, the last `n` fixed
(the inclusion `− + 1ₙ : Σₖ → Σ_{k+n}`).
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6, including
equation (6.4)).
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
def MonoidalOperad.sumPermLeft {k : ℕ} (n : ℕ) (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (k + n)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr σ (Equiv.refl _))

/-- The permutation `1ₖ + τ` of `Fin (k + n)`: `τ` on the last `n` inputs, the first `k` fixed
(the inclusion `1ₖ + − : Σₙ → Σ_{k+n}`).
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6, including
equation (6.4)).
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
def MonoidalOperad.sumPermRight (k : ℕ) {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (k + n)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr (Equiv.refl _) τ)

variable (C) [SymmetricCategory C]

/-- An operad in a symmetric monoidal category (for `C = Sp^Σ`, an operad of symmetric
spectra): objects `O(n)` with `Σₙ`-actions, a unit `𝟙 → O(1)` and partial compositions
`∘ᵢ : O(m+1) ⊗ O(n) → O(m+n)`, unital, sequentially and parallelly associative, equivariant.
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6, including
equation (6.4)).
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
structure MonoidalOperad where
  /-- The object `O(n)` of `n`-ary operations. -/
  ops : ℕ → C
  /-- The left `Σₙ`-action on `O(n)`: `σ` moves input `j` to input `σ j`. -/
  act : ∀ n, Equiv.Perm (Fin n) →* Aut (ops n)
  /-- The unit `𝟙 → O(1)` (the identity operation). -/
  unit : 𝟙_ C ⟶ ops 1
  /-- The partial composition `∘ᵢ : O(m+1) ⊗ O(n) → O(m+n)`, inserting at input `i`. -/
  comp : ∀ {m n : ℕ} (_ : Fin (m + 1)), ops (m + 1) ⊗ ops n ⟶ ops (m + n)
  /-- Left unit law: `1 ∘₀ b = b`. -/
  comp_unit_left : ∀ n, (unit ▷ ops n) ≫ comp (m := 0) 0 =
    (λ_ (ops n)).hom ≫ eqToHom (congrArg ops (Nat.zero_add n).symm)
  /-- Right unit law: `a ∘ᵢ 1 = a`. -/
  comp_unit_right : ∀ m (i : Fin (m + 1)), (ops (m + 1) ◁ unit) ≫ comp i = (ρ_ _).hom
  /-- Sequential associativity: `(a ∘ᵢ b) ∘_{i+j} c = a ∘ᵢ (b ∘ⱼ c)`. -/
  comp_assoc : ∀ {l m n : ℕ} (i : Fin (l + 1)) (j : Fin (m + 1)),
    (comp (n := m + 1) i ▷ ops n) ≫ comp (m := l + m) ⟨i + j, by omega⟩ =
      (α_ _ _ _).hom ≫
      (ops (l + 1) ◁ comp j) ≫ comp i ≫ eqToHom (congrArg ops (Nat.add_assoc l m n).symm)
  /-- Parallel associativity: for `i < j`, `(a ∘ᵢ b) ∘_{j+m-1} c = (a ∘ⱼ c) ∘ᵢ b`. -/
  comp_comm : ∀ {l m n : ℕ} (i j : Fin (l + 1 + 1)) (h : i < j),
    (comp (n := m) i ▷ ops n) ≫
      (eqToHom (congrArg ops (Nat.add_right_comm l 1 m)) ▷ ops n) ≫
      comp (m := l + m) ⟨j + m - 1, by omega⟩ =
    (α_ _ _ _).hom ≫ (ops (l + 1 + 1) ◁ (β_ _ _).hom) ≫ (α_ _ _ _).inv ≫
      (comp (n := n) j ▷ ops m) ≫
      (eqToHom (congrArg ops (Nat.add_right_comm l 1 n)) ▷ ops m) ≫
      comp (m := l + n) ⟨i, by omega⟩ ≫ eqToHom (congrArg ops (Nat.add_right_comm l n m))
  /-- Equivariance in the inserted operation: `a ∘ᵢ (τ b) = (1 ∘ᵢ τ)(a ∘ᵢ b)`. -/
  comp_act_right : ∀ {m n : ℕ} (i : Fin (m + 1)) (τ : Equiv.Perm (Fin n)),
    (ops (m + 1) ◁ (act n τ).hom) ≫ comp i =
      comp i ≫ (act (m + n) (MonoidalOperad.innerPerm i τ)).hom
  /-- Equivariance in the outer operation: `(σ a) ∘_{σ i} b = (σ ∘ᵢ 1)(a ∘ᵢ b)`. -/
  comp_act_left : ∀ {m n : ℕ} (i : Fin (m + 1)) (σ : Equiv.Perm (Fin (m + 1))),
    ((act (m + 1) σ).hom ▷ ops n) ≫ comp (σ i) =
      comp i ≫ (act (m + n) (MonoidalOperad.blockPerm i n σ)).hom

namespace MonoidalOperad

variable {C}

/-- `X ⊗ I` is initial for `I` initial, when `X ⊗ −` preserves initial objects.
See more: Schwede, Symmetric spectra, Remark 7.10, unnumbered.
Catalogue: ht-def-initial-operad. -/
def isInitialTensorLeft [∀ X : C, PreservesColimit (Functor.empty.{0} C) (tensorLeft X)] (X : C)
    {I : C} (h : IsInitial I) : IsInitial (X ⊗ I) :=
  IsInitial.isInitialObj (G := tensorLeft X) (l := h)

/-- `I ⊗ X` is initial for `I` initial (through the braiding).
See more: Schwede, Symmetric spectra, Remark 7.10, unnumbered.
Catalogue: ht-def-initial-operad. -/
def isInitialTensorRight [∀ X : C, PreservesColimit (Functor.empty.{0} C) (tensorLeft X)] (X : C)
    {I : C} (h : IsInitial I) : IsInitial (I ⊗ X) :=
  (isInitialTensorLeft X h).ofIso (β_ X I)

variable (C) [HasInitial C] [∀ X : C, PreservesColimit (Functor.empty.{0} C) (tensorLeft X)]

/-- The objects of the initial operad: `oS(1) = 𝟙` (the sphere spectrum), `oS(n) = ∗` (initial)
for `n ≠ 1`.
See more: Schwede, Symmetric spectra, Remark 7.10, unnumbered.
Catalogue: ht-def-initial-operad. -/
def initialOps : ℕ → C
  | 0 => ⊥_ C
  | 1 => 𝟙_ C
  | _ + 2 => ⊥_ C

/-- The partial compositions of `oS`: the unitor on `𝟙 ⊗ 𝟙`, the map out of an initial
object else.
See more: Schwede, Symmetric spectra, Remark 7.10, unnumbered.
Catalogue: ht-def-initial-operad. -/
def initialComp :
    ∀ {m n : ℕ}, Fin (m + 1) →
      (initialOps C (m + 1) ⊗ initialOps C n ⟶ initialOps C (m + n))
  | 0, 1, _ => (λ_ (𝟙_ C)).hom
  | 0, 0, _ => (isInitialTensorLeft _ initialIsInitial).to _
  | 0, _ + 2, _ => (isInitialTensorLeft _ initialIsInitial).to _
  | _ + 1, _, _ => (isInitialTensorRight _ initialIsInitial).to _

/-- The initial operad `oS`: `oS(1) = S`, `oS(n) = ∗` for `n ≠ 1`, trivial actions, unit the
identity; an `oS`-algebra is just an object.
See more: Schwede, Symmetric spectra, Remark 7.10, unnumbered.
Catalogue: ht-def-initial-operad. -/
def initial : MonoidalOperad C where
  ops := initialOps C
  act _ := 1
  unit := 𝟙 _
  comp := initialComp C
  comp_unit_left n := by
    rcases n with _ | _ | n <;> first
      | exact (isInitialTensorLeft _ initialIsInitial).hom_ext _ _
      | (dsimp only [initialOps, initialComp]
         simp only [whiskerRight_id, Category.id_comp, Iso.hom_inv_id, eqToHom_naturality,
           eqToHom_refl])
  comp_unit_right m i := by
    rcases m with _ | m <;> first
      | exact (isInitialTensorRight _ initialIsInitial).hom_ext _ _
      | (dsimp only [initialOps, initialComp]
         simp only [whiskerLeft_id, unitors_equal, Category.id_comp])
  comp_assoc {l m n} i j := by
    rcases l with _ | l <;> rcases m with _ | m <;> rcases n with _ | _ | n <;> first
      | exact (isInitialTensorRight _ (isInitialTensorRight _ initialIsInitial)).hom_ext _ _
      | exact (isInitialTensorRight _ (isInitialTensorLeft _ initialIsInitial)).hom_ext _ _
      | exact (isInitialTensorLeft _ initialIsInitial).hom_ext _ _
      | (dsimp only [initialOps, initialComp]
         simp only [whiskerRight_id, Category.assoc, id_whiskerLeft, Iso.hom_inv_id,
           Category.comp_id, eqToHom_naturality, eqToHom_refl, Category.id_comp]
         monoidal)
  comp_comm _ _ _ :=
    (isInitialTensorRight _ (isInitialTensorRight _ initialIsInitial)).hom_ext _ _
  comp_act_right {m n} i τ := by
    rcases m with _ | m <;> rcases n with _ | _ | n <;> first
      | exact (isInitialTensorRight _ initialIsInitial).hom_ext _ _
      | exact (isInitialTensorLeft _ initialIsInitial).hom_ext _ _
      | (change (𝟙_ C ◁ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom =
           (λ_ (𝟙_ C)).hom ≫ 𝟙 _
         simp only [whiskerLeft_id, Category.id_comp, Category.comp_id])
  comp_act_left {m n} i σ := by
    rcases m with _ | m <;> rcases n with _ | _ | n <;> first
      | exact (isInitialTensorRight _ initialIsInitial).hom_ext _ _
      | exact (isInitialTensorLeft _ initialIsInitial).hom_ext _ _
      | (change (𝟙 (𝟙_ C) ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom =
           (λ_ (𝟙_ C)).hom ≫ 𝟙 _
         simp only [whiskerRight_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id])

variable {C}
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [SymmetricCategory D]

/-- The pushforward `F_*O` of an operad along a lax braided functor: `(F_*O)(n) = F(O(n))`,
unit `ε ≫ F(ι)`, compositions `μ ≫ F(∘ᵢ)`, actions through `F`. For `F = π_*` into
graded abelian groups this is the homotopy operad `πO`.
See more: Schwede, Symmetric spectra, Construction 7.1.
Catalogue: ht-con-homotopy-operad-of-an-operad-of-symmetric-spectra-and-the-gr. -/
def map (O : MonoidalOperad C) (F : C ⥤ D) [F.LaxBraided] : MonoidalOperad D where
  ops n := F.obj (O.ops n)
  act n := (F.mapAut _).comp (O.act n)
  unit := Functor.LaxMonoidal.ε F ≫ F.map O.unit
  comp i := Functor.LaxMonoidal.μ F _ _ ≫ F.map (O.comp i)
  comp_unit_left n := by
    have h := congrArg F.map (O.comp_unit_left n)
    simp only [Functor.map_comp, eqToHom_map] at h
    rw [comp_whiskerRight, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc, h,
      ← Functor.LaxMonoidal.left_unitality_assoc]
  comp_unit_right m i := by
    have h := congrArg F.map (O.comp_unit_right m i)
    simp only [Functor.map_comp] at h
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Functor.LaxMonoidal.μ_natural_right_assoc, h, ← Functor.LaxMonoidal.right_unitality]
  comp_assoc {l m n} i j := by
    have h := congrArg F.map (O.comp_assoc (n := n) i j)
    simp only [Functor.map_comp] at h
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Functor.LaxMonoidal.μ_natural_right_assoc]
    erw [Functor.LaxMonoidal.μ_natural_left_assoc]
    erw [h]
    rw [Functor.LaxMonoidal.associativity_assoc, eqToHom_map]
  comp_comm {l m n} i j hij := by
    have hcast : ∀ {a b : ℕ} (h : a = b), eqToHom (congrArg (fun n => F.obj (O.ops n)) h) =
        F.map (eqToHom (congrArg O.ops h)) := by
      rintro a b rfl
      simp only [eqToHom_refl, Functor.map_id]
    have h := congrArg F.map (O.comp_comm (m := m) (n := n) i j hij)
    simp only [Functor.map_comp] at h
    simp only [comp_whiskerRight, Category.assoc]
    erw [hcast, hcast, hcast]
    simp only [Functor.LaxMonoidal.μ_natural_left_assoc]
    rw [h, Functor.LaxMonoidal.associativity_assoc, ← Functor.LaxMonoidal.μ_natural_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Functor.LaxBraided.braided,
      MonoidalCategory.whiskerLeft_comp_assoc, Functor.LaxMonoidal.associativity_inv_assoc]
    all_goals omega
  comp_act_right i τ := by
    have h := congrArg F.map (O.comp_act_right i τ)
    simp only [Functor.map_comp] at h
    change _ ◁ F.map (O.act _ τ).hom ≫ _ = (_ ≫ _) ≫ F.map (O.act _ _).hom
    rw [Category.assoc, Functor.LaxMonoidal.μ_natural_right_assoc, h]
  comp_act_left {m n} i σ := by
    have h := congrArg F.map (O.comp_act_left (n := n) i σ)
    simp only [Functor.map_comp] at h
    change F.map (O.act _ σ).hom ▷ _ ≫ _ = (_ ≫ _) ≫ F.map (O.act _ _).hom
    rw [Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc, h]

/-- The monad `O[-]` of an operad: `O[X] = ⋁ₖ O(k) ∧_{Σₖ} X^(k)`, given by the inclusions
`ιₖ : O(k) ⊗ X^(k) → O[X]` (natural, `Σₖ`-balanced, universal),
`η = ι₁ ∘ (ι ∧ Id)` and, on generators with `O[X]` in slot `0`,
`m[c; [d; y], z] = [c ∘₀ d; η y, z]` (6.4). The hypothesis that `X ⊗ −` preserves small
colimits (so, through the braiding, `⊗` does in each variable; it holds in closed symmetric
monoidal `C`, e.g. `Sp^Σ`) makes the generators jointly epimorphic on `O(k) ⊗ O[X]^(k)`, so
that (6.4) on them, with the `Σₖ`-invariance, determines `m`.
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6, including
equation (6.4)).
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
structure MonadStructure (O : MonoidalOperad C)
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)] where
  /-- The monad `O[-]` on `C`. -/
  toMonad : Monad C
  /-- The `Σₖ`-action on `X^(k)` permuting the tensor factors. -/
  powAction : ∀ (X : C) (k : ℕ), TensorPowPermAction X k
  /-- The summand inclusions `ιₖ : O(k) ⊗ X^(k) → O[X]`. -/
  ι : ∀ (k : ℕ) (X : C), O.ops k ⊗ rightTensorPow X k ⟶ toMonad.obj X
  /-- The inclusions are natural in `X`. -/
  ι_naturality : ∀ (k : ℕ) {X Y : C} (f : X ⟶ Y),
    (O.ops k ◁ rightTensorPowMap f k) ≫ ι k Y = ι k X ≫ toMonad.map f
  /-- `ιₖ` is invariant under the diagonal `Σₖ`-action on `O(k) ⊗ X^(k)`. -/
  ι_invariant : ∀ (k : ℕ) (X : C) (σ : Equiv.Perm (Fin k)),
    ((O.act k σ).hom ⊗ₘ ((powAction X k).act σ).hom) ≫ ι k X = ι k X
  /-- `O[X]` is the wedge of the balanced smashes: every `Σₖ`-invariant family out of the
  `O(k) ⊗ X^(k)` factors uniquely through the `ιₖ`. -/
  existsUnique_desc : ∀ (X Y : C) (f : ∀ k, O.ops k ⊗ rightTensorPow X k ⟶ Y),
    (∀ k σ, ((O.act k σ).hom ⊗ₘ ((powAction X k).act σ).hom) ≫ f k = f k) →
      ∃! g : toMonad.obj X ⟶ Y, ∀ k, ι k X ≫ g = f k
  /-- The unit is `η = ι₁ ∘ (ι ∧ Id) ∘ λ⁻¹ : X → O[X]`. -/
  η_app : ∀ X : C, toMonad.η.app X = (λ_ X).inv ≫ (O.unit ▷ X) ≫ ι 1 X
  /-- (6.4) on generators whose slot `0` is a generator `[d; y]` of `O[X]`:
  `m[c; [d; y], z] = m[c ∘₀ d; η y, z]`. -/
  μ_slot : ∀ (X : C) (m n : ℕ),
    (O.ops (m + 1) ◁ ((ι n X ▷ _) ≫ (rightTensorPowCons (toMonad.obj X) m).hom)) ≫
        ι (m + 1) (toMonad.obj X) ≫ toMonad.μ.app X =
      (O.ops (m + 1) ◁ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ (O.comp (n := n) 0 ▷ _) ≫
        (eqToHom (congrArg O.ops (Nat.add_comm m n)) ▷ _) ≫
        (O.ops (n + m) ◁ ((rightTensorPowMap (toMonad.η.app X) n ▷ _) ≫
          (rightTensorPowAdd (toMonad.obj X) n m).hom)) ≫
        ι (n + m) (toMonad.obj X) ≫ toMonad.μ.app X

namespace MonadStructure

variable {O : MonoidalOperad C} [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]

/-- The functor `O_n[-] : C → Σₙ-C`, `O_n[X] = ⋁ₖ O(k+n) ∧_{Σₖ} X^(k)`
(`Σₖ` acting on `O(k+n)` through `− + 1ₙ`, `Σₙ` through `1ₖ + −`), with the right
action `m : O_n[O[-]] → O_n[-]` of the monad `O[-]` (a `T`-functor into `Σₙ`-objects),
given like `MonadStructure` by its summand inclusions with their universal property and
(6.4) on generators with `O[X]` in slot `0`.
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6, including
equation (6.4)).
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
structure ModuleFunctor (T : O.MonadStructure) (n : ℕ) where
  /-- The functor `O_n[-]` into `Σₙ`-objects with the right action `m` of `O[-]`. -/
  toRightModule : T.toMonad.RightModule (Action C (Equiv.Perm (Fin n)))
  /-- The summand inclusions `ιₖ : O(k+n) ⊗ X^(k) → O_n[X]`. -/
  ι : ∀ (k : ℕ) (X : C), O.ops (k + n) ⊗ rightTensorPow X k ⟶ (toRightModule.F.obj X).V
  /-- The inclusions are natural in `X`. -/
  ι_naturality : ∀ (k : ℕ) {X Y : C} (f : X ⟶ Y),
    (O.ops (k + n) ◁ rightTensorPowMap f k) ≫ ι k Y = ι k X ≫ (toRightModule.F.map f).hom
  /-- `ιₖ` is invariant under `Σₖ`, acting on `O(k+n)` through `− + 1ₙ` and on `X^(k)`. -/
  ι_invariant : ∀ (k : ℕ) (X : C) (σ : Equiv.Perm (Fin k)),
    ((O.act (k + n) (sumPermLeft n σ)).hom ⊗ₘ ((T.powAction X k).act σ).hom) ≫ ι k X =
      ι k X
  /-- `ιₖ` is `Σₙ`-equivariant, `Σₙ` acting on `O(k+n)` through `1ₖ + −`. -/
  ι_equivariant : ∀ (k : ℕ) (X : C) (τ : Equiv.Perm (Fin n)),
    ((O.act (k + n) (sumPermRight k τ)).hom ▷ _) ≫ ι k X =
      ι k X ≫ (toRightModule.F.obj X).ρ τ
  /-- `O_n[X]` is the wedge of the balanced smashes in `Σₙ`-objects: every `Σₖ`-invariant,
  `Σₙ`-equivariant family out of the `O(k+n) ⊗ X^(k)` factors uniquely through the `ιₖ`. -/
  existsUnique_desc : ∀ (X : C) (Y : Action C (Equiv.Perm (Fin n)))
    (f : ∀ k, O.ops (k + n) ⊗ rightTensorPow X k ⟶ Y.V),
    (∀ k σ, ((O.act (k + n) (sumPermLeft n σ)).hom ⊗ₘ ((T.powAction X k).act σ).hom) ≫
      f k = f k) →
    (∀ k τ, ((O.act (k + n) (sumPermRight k τ)).hom ▷ _) ≫ f k = f k ≫ Y.ρ τ) →
      ∃! g : toRightModule.F.obj X ⟶ Y, ∀ k, ι k X ≫ g.hom = f k
  /-- (6.4) for `O_n[-]` on generators whose slot `0` is a generator `[d; y]` of `O[X]`:
  `m[c; [d; y], z] = m[c ∘₀ d; η y, z]`. -/
  act_slot : ∀ (X : C) (m j : ℕ),
    (O.ops (m + 1 + n) ◁ ((T.ι j X ▷ _) ≫ (rightTensorPowCons (T.toMonad.obj X) m).hom)) ≫
        ι (m + 1) (T.toMonad.obj X) ≫ (toRightModule.act.app X).hom =
      (O.ops (m + 1 + n) ◁ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        ((eqToHom (congrArg O.ops (Nat.add_right_comm m 1 n)) ▷ _) ▷ _) ≫
        (O.comp (m := m + n) (n := j) 0 ▷ _) ≫
        (eqToHom (congrArg O.ops (by omega : m + n + j = j + m + n)) ▷ _) ≫
        (O.ops (j + m + n) ◁ ((rightTensorPowMap (T.toMonad.η.app X) j ▷ _) ≫
          (rightTensorPowAdd (T.toMonad.obj X) j m).hom)) ≫
        ι (j + m) (T.toMonad.obj X) ≫ (toRightModule.act.app X).hom

/-- An `O`-algebra (`O[-]`-algebra): an algebra over the monad `O[-]`, i.e. `A` with
`α : O[A] → A`, `α ∘ O[α] = α ∘ m`, `α ∘ η = Id` (Mathlib's `Monad.Algebra`).
See more: Schwede, Symmetric spectra, §6, unnumbered (prose at the start of p. 375/PDF 375).
Catalogue: ht-def-algebra-over-a-monad-3. -/
abbrev Algebra (T : O.MonadStructure) : Type (max u v) :=
  T.toMonad.Algebra

/-- The free `O`-algebra functor, sending an object to the free algebra over the monad of `T`;
it is left adjoint to the forgetful functor (`Monad.adj`).
See more: Schwede, Symmetric spectra, §6, unnumbered (prose following the O[-]-algebra
definition).
Catalogue: ht-con-free-algebra-over-an-operad-2. -/
def free (T : O.MonadStructure) : C ⥤ T.toMonad.Algebra :=
  T.toMonad.free

end MonadStructure

end MonoidalOperad

end CategoryTheory

end
