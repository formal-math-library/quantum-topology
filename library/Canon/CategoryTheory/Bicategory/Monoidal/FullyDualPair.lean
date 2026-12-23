import Canon.CategoryTheory.Bicategory.Monoidal.DualPair
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric

universe w v u₁

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory.MonoidalBicategory

variable {B : Type u₁} [Bicategory.{w, v} B] (M : MonoidalBicategory B)


/-- A *monoidal bicategory with duals*: every object `L` has a right dual (a dual pair
`⟨L, R⟩_d`) and a left dual (a dual pair `⟨L', L⟩_d`), and every 1-cell has a two-sided chain
of adjoints, i.e. `M^adj = M`. Full dualizability of an object of a possibly non-symmetric
monoidal bicategory is membership of a monoidal sub-bicategory with duals. The source names the
notion without defining it; this is Lurie's ⸢has duals⸣ (Baez–Dolan) for bicategories.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, p. 28, prose, unnumbered.
Catalogue: qt-def-monoidal-bicategory-with-duals. -/
def HasDuals : Prop :=
  (∀ L : B, ∃ P : M.DualPair, P.left = L) ∧ (∀ R : B, ∃ P : M.DualPair, P.right = R) ∧
    ∀ {a b : B} (f : a ⟶ b), (adjointChainClass B).mem f

variable {M}

/-- The hypotheses of the Serre autoequivalence of a dual pair `⟨L, R⟩_d`: chosen left adjoints
`e_L ⊣ e` of the evaluation and `c_L ⊣ c` of the coevaluation.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 3.4.
Catalogue: qt-def-serre-autoequivalence. -/
structure DualPair.LeftAdjoints (P : M.DualPair) where
  /-- The left adjoint `e_L : I → L ⊗ R` of the evaluation. -/
  evL : M.tensorUnit.unit ⟶ M.tensorObj P.left P.right
  /-- The left adjoint `c_L : R ⊗ L → I` of the coevaluation. -/
  coevL : M.tensorObj P.right P.left ⟶ M.tensorUnit.unit
  /-- The adjunction `e_L ⊣ e`. -/
  evAdj : evL ⊣ P.ev
  /-- The adjunction `c_L ⊣ c`. -/
  coevAdj : coevL ⊣ P.coev

variable (Sm : SymmetricMonoidalBicategory M.toTensorAssociator M.pentagonator M.associahedron
  M.tensorUnit M.twoUnitors)


/-- The *Serre autoequivalence* `q : L → L`: `r•`, `L ⊗ c`, `a•`, `(b_{L,R} ≫ c_L) ⊗ L`, `l`,
the left cusp path with the evaluation `e` replaced by `c_L ∘ b`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 3.4.
Catalogue: qt-def-serre-autoequivalence. -/
def DualPair.LeftAdjoints.serre {P : M.DualPair} (A : P.LeftAdjoints) : P.left ⟶ P.left :=
  M.leftCuspPath ((Sm.braiding.bApp P.left P.right) ≫ A.coevL) P.coev

/-- The *pseudoinverse* `q⁻¹ : L → L` of the Serre autoequivalence: `l•`, `e_L ⊗ L`, `a`,
`L ⊗ (b_{R,L} ≫ e)`, `r`, the right cusp path of `⟨R, L⟩` for `e ∘ b` and `e_L`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 3.4.
Catalogue: qt-def-serre-autoequivalence. -/
def DualPair.LeftAdjoints.serreInv {P : M.DualPair} (A : P.LeftAdjoints) : P.left ⟶ P.left :=
  M.rightCuspPath ((Sm.braiding.bApp P.right P.left) ≫ P.ev) A.evL

variable (M) in
/-- A *fully dual pair* `⟨L, R⟩_fd` (by abuse of language, after its objects `left`, `right`):
a dual pair `(L, R, e, c, α, β)`, 1-cells `q, q⁻¹ : L → L` with `ψ : q q⁻¹ ≃ 1_L` and
`φ : q⁻¹ q ≃ 1_L`, and the units and counits `μ_e, ε_e` of `e_L ⊣ e` and `μ_c, ε_c` of
`c_L ⊣ c`, where `e_L = b ∘ (R ⊗ q⁻¹) ∘ c` and `c_L = e ∘ (q ⊗ R) ∘ b` (Mathlib adjunctions,
so the triangle identities hold).
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 3.10.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §3.2, unnumbered
(Notation remark after Definition 3.10).
Catalogue: qt-def-fully-dual-pair. -/
structure FullyDualPair extends M.DualPair where
  /-- The Serre autoequivalence `q`. -/
  serre : left ⟶ left
  /-- Its pseudoinverse `q⁻¹`. -/
  serreInv : left ⟶ left
  /-- `φ : q⁻¹ q ≃ 1_L`, i.e. `q ≫ q⁻¹ ≅ 𝟙`. -/
  homInvIso : serre ≫ serreInv ≅ 𝟙 left
  /-- `ψ : q q⁻¹ ≃ 1_L`, i.e. `q⁻¹ ≫ q ≅ 𝟙`. -/
  invHomIso : serreInv ≫ serre ≅ 𝟙 left
  /-- `e_L ⊣ e` with unit `μ_e` and counit `ε_e`, `e_L = c ≫ (R ⊗ q⁻¹) ≫ b_{R,L}`. -/
  evAdj : (coev ≫ (M.tensorHom (𝟙 right) serreInv) ≫ (Sm.braiding.bApp right left)) ⊣ ev
  /-- `c_L ⊣ c` with unit `μ_c` and counit `ε_c`, `c_L = b_{R,L} ≫ (q ⊗ R) ≫ e`. -/
  coevAdj : ((Sm.braiding.bApp right left) ≫ (M.tensorHom serre (𝟙 right)) ≫ ev) ⊣ coev

variable {Sm}

/-- Conditions (1) and (2) of a *coherent fully dual pair*: the underlying dual pair is coherent
(Swallowtail identities) and `φ⁻¹`, `ψ` satisfy the triangle identity (`left_triangle`) of an
adjoint equivalence `q ⊣ q⁻¹`. `IsCoherent` is reserved for all three.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 3.12.
Catalogue: qt-def-coherent-fully-dual-pair. -/
structure FullyDualPair.IsPrecoherent (P : M.FullyDualPair Sm) : Prop where
  isCoherent : P.toDualPair.IsCoherent
  left_triangle : leftZigzag P.homInvIso.inv P.invHomIso.hom =
    (λ_ P.serre).hom ≫ (ρ_ P.serre).inv

/-- Auxiliary: the data of a 1-cell `(s, t)_fd : ⟨L, R⟩_fd → ⟨L', R'⟩_fd` of `FullyDualPair(M)`:
1-cells `s : L → L'`, `t : R → R'` and constraint isomorphisms `γ : e ≅ (s ⊗ t) ≫ e'`,
`δ : c ≫ (t ⊗ s) ≅ c'`, `κ : q ≫ s ≅ s ≫ q'`, `τ : q⁻¹ ≫ s ≅ s ≫ q'⁻¹`. Their naturality in
`α, β, μ_e, ε_e, μ_c, ε_c, ψ, φ` is imposed by `FullyDualPair.Hom`, the 1-cells.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 3.14
(auxiliary; the printed notion is `FullyDualPair.Hom`).
Catalogue: qt-def-bicategory-of-coherent-fully-dual-pairs-in-m. -/
structure FullyDualPair.HomData (P P' : M.FullyDualPair Sm) where
  /-- The 1-cell `s : L → L'`. -/
  left : P.left ⟶ P'.left
  /-- The 1-cell `t : R → R'`. -/
  right : P.right ⟶ P'.right
  /-- `γ`. -/
  evIso : P.ev ≅ (M.tensorHom left right) ≫ P'.ev
  /-- `δ`. -/
  coevIso : P.coev ≫ (M.tensorHom right left) ≅ P'.coev
  /-- `κ`. -/
  serreIso : P.serre ≫ left ≅ left ≫ P'.serre
  /-- `τ`. -/
  serreInvIso : P.serreInv ≫ left ≅ left ≫ P'.serreInv

/-- A 2-cell `Γ : (s₁, t₁)_fd → (s₂, t₂)_fd` of `FullyDualPair(M)`: 2-cells `Γ_L : s₁ → s₂`,
`Γ_R : t₁ → t₂` natural with respect to the constraint isomorphisms `γ, δ, κ, τ`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 3.14.
Catalogue: qt-def-bicategory-of-coherent-fully-dual-pairs-in-m. -/
structure FullyDualPair.TwoCell {P P' : M.FullyDualPair Sm} (w v : P.HomData P') where
  /-- `Γ_L`. -/
  left : w.left ⟶ v.left
  /-- `Γ_R`. -/
  right : w.right ⟶ v.right
  ev_naturality : w.evIso.hom ≫ M.tensor.map₂ (left ×ₘ right) ▷ P'.ev = v.evIso.hom
  coev_naturality : P.coev ◁ M.tensor.map₂ (right ×ₘ left) ≫ v.coevIso.hom = w.coevIso.hom
  serre_naturality : w.serreIso.hom ≫ left ▷ P'.serre = P.serre ◁ left ≫ v.serreIso.hom
  serreInv_naturality :
    w.serreInvIso.hom ≫ left ▷ P'.serreInv = P.serreInv ◁ left ≫ v.serreInvIso.hom

/-- Two squares `u₀ ≫ y₁ ≅ x₁ ≫ u₁`, `u₁ ≫ y₂ ≅ x₂ ≫ u₂` pasted side by side.
Catalogue: qt-def-bicategory-of-coherent-fully-dual-pairs-in-m. -/
def FullyDualPair.sqPaste2 {a₀ a₁ a₂ b₀ b₁ b₂ : B} {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁}
    {u₂ : a₂ ⟶ b₂} {x₁ : a₀ ⟶ a₁} {x₂ : a₁ ⟶ a₂} {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂}
    (σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁) (σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂) : u₀ ≫ y₁ ≫ y₂ ≅ (x₁ ≫ x₂) ≫ u₂ :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso σ₁ y₂ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso x₁ σ₂ ≪≫ (α_ _ _ _).symm

/-- Three squares pasted side by side.
Catalogue: qt-def-bicategory-of-coherent-fully-dual-pairs-in-m. -/
def FullyDualPair.sqPaste3 {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : B} {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁}
    {u₂ : a₂ ⟶ b₂} {u₃ : a₃ ⟶ b₃} {x₁ : a₀ ⟶ a₁} {x₂ : a₁ ⟶ a₂} {x₃ : a₂ ⟶ a₃}
    {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂} {y₃ : b₂ ⟶ b₃} (σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁)
    (σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂) (σ₃ : u₂ ≫ y₃ ≅ x₃ ≫ u₃) :
    u₀ ≫ y₁ ≫ y₂ ≫ y₃ ≅ (x₁ ≫ x₂ ≫ x₃) ≫ u₃ :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso σ₁ _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso x₁ (FullyDualPair.sqPaste2 σ₂ σ₃) ≪≫ (α_ _ _ _).symm

/-- Five squares pasted side by side.
Catalogue: qt-def-bicategory-of-coherent-fully-dual-pairs-in-m. -/
def FullyDualPair.sqPaste5 {a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ : B} {u₀ : a₀ ⟶ b₀}
    {u₁ : a₁ ⟶ b₁} {u₂ : a₂ ⟶ b₂} {u₃ : a₃ ⟶ b₃} {u₄ : a₄ ⟶ b₄} {u₅ : a₅ ⟶ b₅}
    {x₁ : a₀ ⟶ a₁} {x₂ : a₁ ⟶ a₂} {x₃ : a₂ ⟶ a₃} {x₄ : a₃ ⟶ a₄} {x₅ : a₄ ⟶ a₅}
    {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂} {y₃ : b₂ ⟶ b₃} {y₄ : b₃ ⟶ b₄} {y₅ : b₄ ⟶ b₅}
    (σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁) (σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂) (σ₃ : u₂ ≫ y₃ ≅ x₃ ≫ u₃)
    (σ₄ : u₃ ≫ y₄ ≅ x₄ ≫ u₄) (σ₅ : u₄ ≫ y₅ ≅ x₅ ≫ u₅) :
    u₀ ≫ y₁ ≫ y₂ ≫ y₃ ≫ y₄ ≫ y₅ ≅ (x₁ ≫ x₂ ≫ x₃ ≫ x₄ ≫ x₅) ≫ u₅ :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso σ₁ _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso x₁ ((α_ _ _ _).symm ≪≫ whiskerRightIso σ₂ _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso x₂ (FullyDualPair.sqPaste3 σ₃ σ₄ σ₅) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm

/-- The square `1 ≫ x ≅ x ≫ 1` of a 1-cell along identity legs.
Catalogue: qt-def-bicategory-of-coherent-fully-dual-pairs-in-m. -/
def FullyDualPair.sqId {a b : B} (x : a ⟶ b) : 𝟙 a ≫ x ≅ x ≫ 𝟙 b := λ_ x ≪≫ (ρ_ x).symm

/-- Naturality of a 2-cell `θ : x ⟶ 1` (with `θ' : x' ⟶ 1`) against a square
`Θ : u ≫ x' ≅ x ≫ u`: `u θ'` equals `Θ` followed by `θ u`, up to unitors.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 3.14.
Catalogue: qt-def-bicategory-of-coherent-fully-dual-pairs-in-m. -/
def FullyDualPair.NatCounit {a b : B} {u : a ⟶ b} {x : a ⟶ a} {x' : b ⟶ b}
    (Θ : u ≫ x' ≅ x ≫ u) (θ : x ⟶ 𝟙 a) (θ' : x' ⟶ 𝟙 b) : Prop :=
  u ◁ θ' ≫ (ρ_ u).hom = Θ.hom ≫ θ ▷ u ≫ (λ_ u).hom

/-- Naturality of a 2-cell `θ : 1 ⟶ x` (with `θ' : 1 ⟶ x'`) against a square
`Θ : u ≫ x' ≅ x ≫ u`: `u θ'` followed by `Θ` equals `θ u`, up to unitors.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 3.14.
Catalogue: qt-def-bicategory-of-coherent-fully-dual-pairs-in-m. -/
def FullyDualPair.NatUnit {a b : B} {u : a ⟶ b} {x : a ⟶ a} {x' : b ⟶ b}
    (Θ : u ≫ x' ≅ x ≫ u) (θ : 𝟙 a ⟶ x) (θ' : 𝟙 b ⟶ x') : Prop :=
  (ρ_ u).inv ≫ u ◁ θ' ≫ Θ.hom = (λ_ u).inv ≫ θ ▷ u

/-- `γ` as a square `(s ⊗ t) ≫ e' ≅ e ≫ 1_I`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 3.14.
Catalogue: qt-def-bicategory-of-coherent-fully-dual-pairs-in-m. -/
def FullyDualPair.HomData.evSq {P P' : M.FullyDualPair Sm} (w : P.HomData P') :
    (M.tensorHom w.left w.right) ≫ P'.ev ≅ P.ev ≫ 𝟙 M.tensorUnit.unit := w.evIso.symm ≪≫ (ρ_ _).symm

/-- `δ` as a square `1_I ≫ c' ≅ c ≫ (t ⊗ s)`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 3.14.
Catalogue: qt-def-bicategory-of-coherent-fully-dual-pairs-in-m. -/
def FullyDualPair.HomData.coevSq {P P' : M.FullyDualPair Sm} (w : P.HomData P') :
    𝟙 M.tensorUnit.unit ≫ P'.coev ≅ P.coev ≫ (M.tensorHom w.right w.left) := λ_ _ ≪≫ w.coevIso.symm

/-- The square of the left cusp path (the source of `α`), legs `s`, from `γ`, `δ` and the
pseudonaturality cells of `r•`, `a•`, `l` and of the tensor.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 3.14.
Catalogue: qt-def-bicategory-of-coherent-fully-dual-pairs-in-m. -/
def FullyDualPair.HomData.cuspLeftSq {P P' : M.FullyDualPair Sm} (w : P.HomData P') :
    w.left ≫ M.leftCuspPath P'.ev P'.coev ≅ M.leftCuspPath P.ev P.coev ≫ w.left :=
  FullyDualPair.sqPaste5 (M.unitorCells _ _ w.left).2.2.2.2.2
    (M.tensorNat (FullyDualPair.sqId w.left).symm w.coevSq) (M.assocInvNat w.left w.right w.left)
    (M.tensorNat w.evSq (FullyDualPair.sqId w.left).symm) (M.tensorUnit.lNat w.left)

/-- The square of the right cusp path (the source of `β`), legs `t`, from `γ`, `δ` and the
pseudonaturality cells of `l•`, `a`, `r` and of the tensor.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 3.14.
Catalogue: qt-def-bicategory-of-coherent-fully-dual-pairs-in-m. -/
def FullyDualPair.HomData.cuspRightSq {P P' : M.FullyDualPair Sm} (w : P.HomData P') :
    w.right ≫ M.rightCuspPath P'.ev P'.coev ≅ M.rightCuspPath P.ev P.coev ≫ w.right :=
  FullyDualPair.sqPaste5 (M.unitorCells _ _ w.right).2.2.2.2.1
    (M.tensorNat w.coevSq (FullyDualPair.sqId w.right).symm) (M.assocNat w.right w.left w.right)
    (M.tensorNat (FullyDualPair.sqId w.right).symm w.evSq) (M.tensorUnit.rNat w.right)

/-- The square of `e_L = c ≫ (R ⊗ q⁻¹) ≫ b_{R,L}`, legs `1_I` and `s ⊗ t`, from `δ`, `τ` and
the naturality of the braiding.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 3.14.
Catalogue: qt-def-bicategory-of-coherent-fully-dual-pairs-in-m. -/
def FullyDualPair.HomData.evLSq {P P' : M.FullyDualPair Sm} (w : P.HomData P') :
    𝟙 M.tensorUnit.unit ≫ (P'.coev ≫ (M.tensorHom (𝟙 P'.right) P'.serreInv) ≫
      (Sm.braiding.bApp P'.right P'.left)) ≅
      (P.coev ≫ (M.tensorHom (𝟙 P.right) P.serreInv) ≫ (Sm.braiding.bApp P.right P.left)) ≫
        (M.tensorHom w.left w.right) :=
  FullyDualPair.sqPaste3 w.coevSq
    (M.tensorNat (FullyDualPair.sqId w.right).symm w.serreInvIso.symm)
    (Sm.braiding.bNat w.right w.left)

/-- The square of `c_L = b_{R,L} ≫ (q ⊗ R) ≫ e`, legs `t ⊗ s` and `1_I`, from the naturality
of the braiding, `κ` and `γ`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 3.14.
Catalogue: qt-def-bicategory-of-coherent-fully-dual-pairs-in-m. -/
def FullyDualPair.HomData.coevLSq {P P' : M.FullyDualPair Sm} (w : P.HomData P') :
    (M.tensorHom w.right w.left) ≫ ((Sm.braiding.bApp P'.right P'.left) ≫
      (M.tensorHom P'.serre (𝟙 P'.right)) ≫ P'.ev) ≅
      ((Sm.braiding.bApp P.right P.left) ≫ (M.tensorHom P.serre (𝟙 P.right)) ≫ P.ev) ≫
        𝟙 M.tensorUnit.unit :=
  FullyDualPair.sqPaste3 (Sm.braiding.bNat w.right w.left)
    (M.tensorNat w.serreIso.symm (FullyDualPair.sqId w.right).symm) w.evSq

variable (M) in
/-- `1_W ⊗ (f ≫ g) ≅ (1_W ⊗ f) ≫ (1_W ⊗ g)`, through the tensorator: it joins `L ⊗ c` and
`L ⊗ c_L` before the counit cell `L ⊗ ε_c` of Figure 5.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 3.12, Figure 5.
Catalogue: qt-def-coherent-fully-dual-pair. -/
def idTensorComp (W : B) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (M.tensorHom (𝟙 W) (f ≫ g)) ≅ (M.tensorHom (𝟙 W) f) ≫ (M.tensorHom (𝟙 W) g) :=
  M.tensorHomIso (λ_ (𝟙 W)).symm (Iso.refl _) ≪≫ (tensorator M.tensor (𝟙 W) (𝟙 W) f g).symm

open scoped Pseudofunctor.StrongTrans in
/-- The 1-cell `L → L` that bounds Figure 5 above: `r•`, `L ⊗ c`, `a•`, `e ⊗ L`, `c ⊗ L`,
`(R ⊗ q⁻¹) ⊗ L`, `b ⊗ L`, `a`, `L ⊗ b`, `L ⊗ (q ⊗ R)`, `L ⊗ e`, `r`, with the legs
`(e ≫ e_L) ⊗ L` and `L ⊗ c_L` kept whole (`e_L = c ≫ (R ⊗ q⁻¹) ≫ b_{R,L}`,
`c_L = b_{R,L} ≫ (q ⊗ R) ≫ e`).
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 3.12, Figure 5.
Catalogue: qt-def-coherent-fully-dual-pair. -/
abbrev FullyDualPair.cuspCounitPath (P : M.FullyDualPair Sm) : P.left ⟶ P.left :=
  @id (P.left ⟶ M.tensorObj P.left M.tensorUnit.unit) (M.tensorUnit.rightUnitor.inv.app P.left) ≫
    (M.tensorHom (𝟙 P.left) P.coev) ≫ M.assocInvApp P.left P.right P.left ≫
    (M.tensorHom (P.ev ≫ P.coev ≫ (M.tensorHom (𝟙 P.right) P.serreInv) ≫
      (Sm.braiding.bApp P.right P.left)) (𝟙 P.left)) ≫
    M.assocApp P.left P.right P.left ≫
    (M.tensorHom (𝟙 P.left) ((Sm.braiding.bApp P.right P.left) ≫
      (M.tensorHom P.serre (𝟙 P.right)) ≫ P.ev)) ≫
    M.tensorUnit.rApp P.left

/-- A 1-cell `(s, t)_fd : ⟨L, R⟩_fd → ⟨L', R'⟩_fd` of `FullyDualPair(M)`: `HomData` whose
constraint isomorphisms `γ, δ, κ, τ` satisfy the naturality equations with respect to the cusp
isomorphisms `α, β`, the (co)units `ε_e, μ_e, ε_c, μ_c` and the witnessing isomorphisms `ψ, φ`:
each of these 2-cells, pasted with the square that `γ, δ, κ, τ` and the structure cells give its
1-cell, is the corresponding 2-cell of `⟨L', R'⟩_fd`. The page names the equations without
printing them; this rendering of each as one such pasting is ours. Not claimed: composition, the
bicategory `FullyDualPair(M)`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 3.14.
Catalogue: qt-def-bicategory-of-coherent-fully-dual-pairs-in-m. -/
structure FullyDualPair.Hom (P P' : M.FullyDualPair Sm) extends P.HomData P' where
  /-- Naturality in `α`. -/
  cuspLeft_nat : FullyDualPair.NatCounit toHomData.cuspLeftSq P.cuspLeft.hom P'.cuspLeft.hom
  /-- Naturality in `β`. -/
  cuspRight_nat : FullyDualPair.NatCounit toHomData.cuspRightSq P.cuspRight.hom P'.cuspRight.hom
  /-- Naturality in `ψ : q⁻¹ ≫ q ≅ 1`. -/
  invHom_nat : FullyDualPair.NatCounit
    (FullyDualPair.sqPaste2 toHomData.serreInvIso.symm toHomData.serreIso.symm)
    P.invHomIso.hom P'.invHomIso.hom
  /-- Naturality in `φ : q ≫ q⁻¹ ≅ 1`. -/
  homInv_nat : FullyDualPair.NatCounit
    (FullyDualPair.sqPaste2 toHomData.serreIso.symm toHomData.serreInvIso.symm)
    P.homInvIso.hom P'.homInvIso.hom
  /-- Naturality in `ε_c`. -/
  coevCounit_nat : FullyDualPair.NatCounit
    (FullyDualPair.sqPaste2 toHomData.coevSq toHomData.coevLSq) P.coevAdj.counit P'.coevAdj.counit
  /-- Naturality in `μ_c`. -/
  coevUnit_nat : FullyDualPair.NatUnit
    (FullyDualPair.sqPaste2 toHomData.coevLSq toHomData.coevSq) P.coevAdj.unit P'.coevAdj.unit
  /-- Naturality in `μ_e`. -/
  evUnit_nat : FullyDualPair.NatUnit
    (FullyDualPair.sqPaste2 toHomData.evLSq toHomData.evSq) P.evAdj.unit P'.evAdj.unit
  /-- Naturality in `ε_e`. -/
  evCounit_nat : FullyDualPair.NatCounit
    (FullyDualPair.sqPaste2 toHomData.evSq toHomData.evLSq) P.evAdj.counit P'.evAdj.counit

/-- The cusp-counits composite (CC1) of Figure 5, a 2-cell `P.cuspCounitPath ⟶ 1_L`: `ε_e ⊗ L`
(the counit of `e_L ⊣ e`), then `a• a ≅ 1`, then `L ⊗ ε_c` (the counit of `c_L ⊣ c`), then
`r• r ≅ 1`. Not claimed: the composite (CC2) of Figure 6 and condition (3) of Def. 3.12,
`(CC1) = (CC2)`, which `IsPrecoherent` does not impose.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 3.12, Figure 5.
Catalogue: qt-def-coherent-fully-dual-pair. -/
def FullyDualPair.cc1 (P : M.FullyDualPair Sm) : P.cuspCounitPath ⟶ 𝟙 P.left :=
  (_ ◁ _ ◁ _ ◁
      ((M.tensor.map₂ (P.evAdj.counit ×ₘ 𝟙 (𝟙 P.left)) ≫ (M.tensorIdIso _ _).hom) ▷ _)) ≫
  (_ ◁ _ ◁ ((_ ◁ (λ_ _).hom) ≫ (α_ _ _ _).inv ≫ ((M.assocCounitIso _ _ _).hom ▷ _) ≫
      (λ_ _).hom)) ≫
  (_ ◁ ((α_ _ _ _).inv ≫ ((M.idTensorComp P.left _ _).inv ▷ _) ≫
      ((M.tensor.map₂ (𝟙 (𝟙 P.left) ×ₘ P.coevAdj.counit) ≫ (M.tensorIdIso _ _).hom) ▷ _) ≫
      (λ_ _).hom)) ≫
  (M.unitorCells P.left P.left (𝟙 P.left)).2.2.2.1.hom

end CategoryTheory.Bicategory.MonoidalBicategory
