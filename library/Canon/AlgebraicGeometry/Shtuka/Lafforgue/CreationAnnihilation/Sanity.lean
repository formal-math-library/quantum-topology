import Canon.AlgebraicGeometry.Shtuka.Lafforgue.CreationAnnihilation
import Canon.NT.Witnesses.RepresentationTheory.GeometricLanglands.Satake.Fusion
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.LinearAlgebra.Contraction

universe w u

open CategoryTheory MonoidalCategory AlgebraicGeometry.Chtouca Limits
open NT.Witnesses.RepresentationTheory.GeometricLanglands.Satake.Fusion (shModel Sh)

noncomputable section

namespace ChtoucaCreationAnnihilationSanity

variable (F : ShriekSheafFormalism.{w} (Type u)) {E LG X I J : Type u} [Field E] [Group LG]

set_option quotPrecheck false in
/-- Helper notation: `W ⊠ U`, as in the module. -/
local notation:70 W:71 " ⊠ᵣ " U:71 => ((Action.res (FGModuleCat _) (MonoidHom.fst _ _)).obj W ⊗
  (Action.res (FGModuleCat _) (MonoidHom.snd _ _)).obj U)

set_option quotPrecheck false in
set_option hygiene false in
/-- Helper notation: `U^{ζ_J}`, as in the module (with `E`, `J`, `LG` named, which keeps
elaboration at the invariants and coinvariants fast). -/
local notation "ζ*" U:max => (Action.res (FGModuleCat E) (Pi.constMonoidHom J LG)).obj U

set_option quotPrecheck false in
set_option hygiene false in
/-- Helper notation: `A ⊠ L = pr₁^*A ⊗ pr₂^*L`, as in the module. -/
local notation:70 A:71 " ⊠ₛ " L:71 =>
  ((F.pull (TypeCat.ofHom (Prod.fst : (I → X) × X → I → X))).obj A ⊗
    (F.pull (TypeCat.ofHom (Prod.snd : (I → X) × X → X))).obj L)

set_option quotPrecheck false in
set_option hygiene false in
/-- Helper notation: the restriction to `(X ∖ N)^I × Δ(X ∖ N)`, as in the module. -/
local notation "legΔ" =>
  TypeCat.ofHom (fun y : (I → X) × X => (Prod.fst y, fun _ : J => Prod.snd y))

/-- The `Ĝ`-invariants `M^Ĝ` of a representation `M` of `LG`, with `LG` acting through
`LG ⧸ Ĝ`; at `M = U^{ζ_J}` it is the module's `V` of (12.18). -/
abbrev invRep (Ĝ : Subgroup LG) [Ĝ.Normal] (M : FDRep E LG) : FDRep E LG :=
  FDRep.of ((Representation.quotientToInvariants (FDRep.ρ M) Ĝ).comp (QuotientGroup.mk' Ĝ))

/-- The inclusion `ι : M^Ĝ ⟶ M`; at `M = U^{ζ_J}` it is the module's `ι` of (12.18). -/
abbrev invIncl (Ĝ : Subgroup LG) [Ĝ.Normal] (M : FDRep E LG) : invRep Ĝ M ⟶ M :=
  Action.Hom.mk (FGModuleCat.ofHom (Submodule.subtype _)) fun _ => rfl

/-- The `Ĝ`-coinvariants `M_Ĝ` of a representation `M` of `LG`, with `LG` acting through
`LG ⧸ Ĝ`; at `M = U^{ζ_J}` it is the module's `V` of (12.19). -/
abbrev coinvRep (Ĝ : Subgroup LG) [Ĝ.Normal] (M : FDRep E LG) : FDRep E LG :=
  FDRep.of ((Representation.quotientToCoinvariants (FDRep.ρ M) Ĝ).comp (QuotientGroup.mk' Ĝ))

/-- The quotient `ν : M ⟶ M_Ĝ`; at `M = U^{ζ_J}` it is the module's `ν` of (12.19). -/
abbrev coinvProj (Ĝ : Subgroup LG) [Ĝ.Normal] (M : FDRep E LG) : M ⟶ coinvRep Ĝ M :=
  Action.Hom.mk (FGModuleCat.ofHom (V := M.V)
    (Representation.Coinvariants.mk ((FDRep.ρ M).comp (Subgroup.subtype Ĝ)))) fun _ => rfl

/-- The invariant vector `1 : 1 ⟶ 1^{ζ_J}` of the trivial representation of `LG^J`. -/
def unitDiag (E LG J : Type u) [Field E] [Group LG] :
    𝟙_ (FDRep E LG) ⟶ ζ* (𝟙_ (FDRep E (J → LG))) where
  hom := 𝟙 _
  comm _ := rfl

/-- The invariant linear form `1 : 1^{ζ_J} ⟶ 1` of the trivial representation. -/
def counitDiag (E LG J : Type u) [Field E] [Group LG] :
    ζ* (𝟙_ (FDRep E (J → LG))) ⟶ 𝟙_ (FDRep E LG) where
  hom := 𝟙 _
  comm _ := rfl

/-- `ℚˣ` acting on `ℚ` by multiplication. -/
def ratUnitsRep : FDRep ℚ ℚˣ :=
  FDRep.of (Representation.ofDistribMulAction ℚ ℚˣ ℚ)

/-- The zero representation of `ℚˣ`. -/
def zeroRep : FDRep ℚ ℚˣ :=
  FDRep.of (Representation.trivial ℚ ℚˣ PUnit)

/-- The point of `PUnit`, as an object of the index category of sheaves on it. -/
abbrev pt : Discrete (ULift.{1} PUnit.{1}) := ⟨⟨PUnit.unit⟩⟩

/-- `S`, the constant sheaf on the point whose stalk is the underlying space of `W`. -/
def underlyingSheaf (Γ : Type) [Group Γ] : FDRep ℚ Γ ⥤ shModel.D PUnit :=
  (Action.forget (FGModuleCat ℚ) Γ ⋙ forget₂ (FGModuleCat ℚ) (ModuleCat ℚ) ⋙
    Functor.const (Discrete (ULift.{1} PUnit.{1})) : FDRep ℚ Γ ⥤ Sh PUnit)

/-- `H = R id_!(·|_univ)` on the point. -/
abbrev Hpt : shModel.D PUnit ⥤ shModel.D PUnit :=
  cohomologySheaf shModel (id : PUnit → PUnit) Set.univ

/-- The fibre `{z ∈ univ | id z = ⋆}` of `id_!` over the point. -/
abbrev Fib : Type := {x : (Set.univ : Set PUnit.{1}) // (x : PUnit) = PUnit.unit}

/-- Every fibre of `id_!` on the point has exactly one element. -/
instance (y : PUnit) : Unique {x : (Set.univ : Set PUnit.{1}) // (x : PUnit) = y} :=
  ⟨⟨⟨⟨PUnit.unit, trivial⟩, rfl⟩⟩, fun _ => Subsingleton.elim _ _⟩

/-- The summand inclusion `M_⋆ ⟶ (id_! M)_⋆ = ⊕_{z ∈ id⁻¹(⋆)} M_z`. -/
abbrev sec (M : shModel.D PUnit) : M.obj pt ⟶ (Hpt.obj M).obj pt :=
  Sigma.ι (fun _ : Fib => M.obj pt) default

/-- The canonical cup product `H(A) ⊗ H(B) ⟶ H(A ⊗ B)` on the point. -/
def cupPt (A B : shModel.D PUnit) : Hpt.obj A ⊗ Hpt.obj B ⟶ Hpt.obj (A ⊗ B) :=
  Discrete.natTrans fun y =>
    ((coproductUniqueIso _).hom ⊗ₘ (coproductUniqueIso _).hom) ≫ (coproductUniqueIso
      (fun _ : {x : (Set.univ : Set PUnit.{1}) // (x : PUnit) = y.as.down} => (A ⊗ B).obj pt)).inv

/-- The trace `H(ℚ) ⟶ ℚ` on the point. -/
def tracePt : Hpt.obj (𝟙_ (shModel.D PUnit)) ⟶ 𝟙_ (shModel.D PUnit) :=
  Discrete.natTrans fun _ => (coproductUniqueIso _).hom

/-- The evaluation `F_{W^{*,θ}} ⊗ F_W ⟶ ℚ`, `f ⊗ w ↦ f(w)`, on the point. -/
def evalPt {Γ : Type} [Group Γ] (θ : Γ ≃* Γ) (W : FDRep ℚ Γ) :
    (intersectionComplexOfRep shModel (underlyingSheaf Γ) id).obj (W.dualTwist θ) ⊗
      (intersectionComplexOfRep shModel (underlyingSheaf Γ) id).obj W ⟶ 𝟙_ (shModel.D PUnit) :=
  Discrete.natTrans fun _ => ModuleCat.ofHom (contractLeft ℚ W)

/-- `⟨1, 1⟩ = 1`: the unit vector followed by the unit form is the identity. -/
lemma unitDiag_comp_counitDiag (E LG J : Type u) [Field E] [Group LG] :
    unitDiag E LG J ≫ counitDiag E LG J = 𝟙 _ :=
  Action.hom_ext _ _ (Category.id_comp _)

/-- Over a one-element index, `ι ≫ Σ φ ≫ (ι)⁻¹` is the component of `φ`. -/
lemma coproductUniqueIso_inv_map_hom {C : Type*} [Category C] {β : Type*} [Unique β]
    {f g : β → C} [HasCoproduct f] [HasCoproduct g] (φ : ∀ b, f b ⟶ g b) :
    (coproductUniqueIso f).inv ≫ Limits.Sigma.map φ ≫ (coproductUniqueIso g).hom = φ default := by
  rw [coproductUniqueIso_inv, Sigma.ι_map_assoc, ← coproductUniqueIso_inv, Iso.inv_hom_id,
    Category.comp_id]

/-- A map through `Σ φ` with every `φ b = 0` is zero. -/
lemma comp_sigmaMap_comp_eq_zero {C : Type*} [Category C] [HasZeroMorphisms C] {β : Type*}
    {f g : β → C} [HasCoproduct f] [HasCoproduct g] {P Q : C} (a : P ⟶ ∐ f)
    (φ : ∀ b, f b ⟶ g b) (hφ : ∀ b, φ b = 0) (c : ∐ g ⟶ Q) :
    a ≫ Limits.Sigma.map φ ≫ c = 0 := by
  have : Limits.Sigma.map φ = 0 :=
    Sigma.hom_ext _ _ fun b => by rw [Sigma.ι_map, hφ, zero_comp, comp_zero]
  rw [this, zero_comp, comp_zero]

/-- Sections of `u₁`, `u₂` tensored together cancel `u₁ ⊗ u₂`. -/
lemma tensorHom_sections_comp {C : Type*} [Category C] [MonoidalCategory C]
    {X₁ X₂ Y₁ Y₂ P Q R : C} (s₁ : X₁ ⟶ Y₁) (s₂ : X₂ ⟶ Y₂) (u₁ : Y₁ ⟶ X₁) (u₂ : Y₂ ⟶ X₂)
    (h₁ : s₁ ≫ u₁ = 𝟙 _) (h₂ : s₂ ≫ u₂ = 𝟙 _) (a : X₁ ⊗ X₂ ⟶ P) (b : P ⟶ Q) (c : Q ⟶ R) :
    (s₁ ⊗ₘ s₂) ≫ ((u₁ ⊗ₘ u₂) ≫ a) ≫ b ≫ c = a ≫ b ≫ c := by
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, h₁, h₂, id_tensorHom_id,
    Category.id_comp]

/-- The cup product of the model at the point, on the one summand. -/
lemma cupPt_app (A B : shModel.D PUnit) : (cupPt A B).app pt =
    ((coproductUniqueIso (fun _ : Fib => A.obj pt)).hom ⊗ₘ
      (coproductUniqueIso (fun _ : Fib => B.obj pt)).hom) ≫
        (coproductUniqueIso (fun _ : Fib => (A ⊗ B).obj pt)).inv := rfl

/-- `H(φ)` of the model at the point is `φ` on the one summand. -/
lemma Hpt_map_app {M N : shModel.D PUnit} (φ : M ⟶ N) :
    (Hpt.map φ).app pt = Limits.Sigma.map (fun _ : Fib => φ.app pt) := rfl

/-- The trace of the model at the point. -/
lemma tracePt_app : tracePt.app pt =
    (coproductUniqueIso (fun _ : Fib => (𝟙_ (shModel.D PUnit)).obj pt)).hom := rfl

/-- For `Ĝ = ⊥`, the inclusion of the `Ĝ`-invariants of a representation `M` is an isomorphism. -/
lemma isIso_invIncl_bot (M : FDRep E LG) : IsIso (invIncl ⊥ M) := by
  have h : Representation.invariants ((FDRep.ρ M).comp (⊥ : Subgroup LG).subtype) = ⊤ := by
    refine eq_top_iff.2 fun v _ => (Representation.mem_invariants _ v).2 fun g => ?_
    rw [Subsingleton.elim g 1, map_one]
    rfl
  have : IsIso (FGModuleCat.ofHom (Submodule.subtype
      (Representation.invariants ((FDRep.ρ M).comp (⊥ : Subgroup LG).subtype)))) :=
    (LinearEquiv.ofTop _ h).toFGModuleCatIso.isIso_hom
  exact Action.isIso_hom_mk _ _

variable (H₀ : FDRep E (I → LG) ⥤ F.D (I → X)) (H₁ : FDRep E ((I → LG) × LG) ⥤ F.D ((I → X) × X))
  (H₂ : FDRep E ((I → LG) × (J → LG)) ⥤ F.D ((I → X) × (J → X))) (W : FDRep E (I → LG))

/-- `C♭_ξ ∘ C♯_x` is `H_{N,I∪{0}}(Id_W ⊠ (ξ ∘ x))`, conjugated by the coalescence isomorphism
`coal₀`.
Catalogue: nt-def-creation-morphism, nt-def-annihilation-morphism. -/
theorem creationMorphism_comp_annihilationMorphism (U : FDRep E (J → LG))
    (x : 𝟙_ (FDRep E LG) ⟶ ζ* U) (ξ : ζ* U ⟶ 𝟙_ (FDRep E LG)) (coal₀ : _) (coal : _) :
    creationMorphism F H₀ H₁ H₂ W U x coal₀ coal ≫
        annihilationMorphism F H₀ H₁ H₂ W U ξ coal₀ coal =
      Iso.hom coal₀ ≫ H₁.map (_ ◁ (Action.res _ _).map (x ≫ ξ)) ≫ Iso.inv coal₀ := by
  simp only [creationMorphism, annihilationMorphism, Category.assoc, Iso.inv_hom_id_assoc,
    Functor.map_comp, whiskerLeft_comp]

/-- If `⟨ξ, x⟩ = 1` (`x ≫ ξ = 𝟙`), then `C♭_ξ ∘ C♯_x = Id`.
Catalogue: nt-def-creation-morphism, nt-def-annihilation-morphism. -/
theorem creationMorphism_comp_annihilationMorphism_of_comp_eq_id (U : FDRep E (J → LG))
    (x : 𝟙_ (FDRep E LG) ⟶ ζ* U) (ξ : ζ* U ⟶ 𝟙_ (FDRep E LG)) (h : x ≫ ξ = 𝟙 _)
    (coal₀ : _) (coal : _) :
    creationMorphism F H₀ H₁ H₂ W U x coal₀ coal ≫
      annihilationMorphism F H₀ H₁ H₂ W U ξ coal₀ coal = 𝟙 _ := by
  simp only [creationMorphism, annihilationMorphism, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp_assoc, ← whiskerLeft_comp, ← Functor.map_comp, h]
  simp only [CategoryTheory.Functor.map_id, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]

/-- For `U = 1`, `x = 1 ∈ 1^{ζ_J}` and `ξ = 1`, `C♭_1 ∘ C♯_1 = Id`.
Catalogue: nt-def-creation-morphism, nt-def-annihilation-morphism. -/
theorem creationMorphism_comp_annihilationMorphism_unit (coal₀ : _) (coal : _) :
    creationMorphism F H₀ H₁ H₂ W (𝟙_ _) (unitDiag E LG J) coal₀ coal ≫
      annihilationMorphism F H₀ H₁ H₂ W (𝟙_ _) (counitDiag E LG J) coal₀ coal = 𝟙 _ := by
  simp only [creationMorphism, annihilationMorphism, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp_assoc, ← whiskerLeft_comp, ← Functor.map_comp]
  erw [unitDiag_comp_counitDiag]
  simp only [CategoryTheory.Functor.map_id, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]

/-- When the `Ĝ`-invariants are spanned by `x` (an isomorphism `e : (U^{ζ_J})^Ĝ ≅ 1` with
`e⁻¹ ≫ ι = x`) and `L = E`, the creation morphism (12.18) is `C♯_x`, with coalescence
isomorphism `H(Id_W ⊠ e) ∘ κ⁻¹ ∘ (coal₀ ⊠ E)`.
Catalogue: nt-con-creation-and-annihilation-morphisms-for-h-0-e-n-i-w-in-the-g. -/
theorem creationMorphismOfInvariants_one (U : FDRep E (J → LG)) (Ĝ : Subgroup LG) [Ĝ.Normal]
    (x : 𝟙_ (FDRep E LG) ⟶ ζ* U) (e : invRep Ĝ (ζ* U) ≅ 𝟙_ (FDRep E LG))
    (he : e.inv ≫ invIncl Ĝ (ζ* U) = x) (coal₀ : _) (κ : _) (coal : _) :
    creationMorphismOfInvariants F H₀ H₁ H₂ W U (𝟙_ (F.D X)) Ĝ coal₀ κ coal =
      creationMorphism F H₀ H₁ H₂ W U x (whiskerRightIso coal₀ _ ≪≫ Iso.symm κ ≪≫
        H₁.mapIso (whiskerLeftIso _ ((Action.res _ _).mapIso e))) coal := by
  subst he
  simp only [creationMorphismOfInvariants, creationMorphism, Iso.trans_hom, whiskerRightIso_hom,
    Iso.symm_hom, Functor.mapIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← H₁.map_comp_assoc, ← whiskerLeft_comp, ← Functor.map_comp, Iso.hom_inv_id_assoc]
  rfl

/-- When the `Ĝ`-coinvariants are spanned by `ξ` (an isomorphism `e : (U^{ζ_J})_Ĝ ≅ 1` with
`ν ≫ e = ξ`) and `L = E`, the annihilation morphism (12.19) is `C♭_ξ`, with coalescence
isomorphism `H(Id_W ⊠ e) ∘ κ⁻¹ ∘ (coal₀ ⊠ E)`.
Catalogue: nt-con-creation-and-annihilation-morphisms-for-h-0-e-n-i-w-in-the-g. -/
theorem annihilationMorphismOfCoinvariants_one (U : FDRep E (J → LG)) (Ĝ : Subgroup LG)
    [Ĝ.Normal] (ξ : ζ* U ⟶ 𝟙_ (FDRep E LG)) (e : coinvRep Ĝ (ζ* U) ≅ 𝟙_ (FDRep E LG))
    (he : coinvProj Ĝ (ζ* U) ≫ e.hom = ξ) (coal₀ : _) (κ : _) (coal : _) :
    annihilationMorphismOfCoinvariants F H₀ H₁ H₂ W U (𝟙_ (F.D X)) Ĝ coal₀ κ coal =
      annihilationMorphism F H₀ H₁ H₂ W U ξ (whiskerRightIso coal₀ _ ≪≫ Iso.symm κ ≪≫
        H₁.mapIso (whiskerLeftIso _ ((Action.res _ _).mapIso e))) coal := by
  subst he
  simp only [annihilationMorphismOfCoinvariants, annihilationMorphism, Iso.trans_inv,
    whiskerRightIso_inv, Iso.symm_inv, Functor.mapIso_inv, whiskerLeftIso_inv, Category.assoc]
  rw [← H₁.map_comp_assoc, ← whiskerLeft_comp, ← Functor.map_comp, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- `(12.19) ∘ (12.18)` is `H_{N,I∪{0}}(Id_W ⊠ (ν ∘ ι))`, for the inclusion `ι` of the
`Ĝ`-invariants and the quotient `ν` onto the `Ĝ`-coinvariants, conjugated by `coal₀ ⊠ L` and the
isomorphisms `κ` (invariants) and `κ'` (coinvariants).
Catalogue: nt-con-creation-and-annihilation-morphisms-for-h-0-e-n-i-w-in-the-g. -/
theorem creationMorphismOfInvariants_comp_annihilationMorphismOfCoinvariants
    (U : FDRep E (J → LG)) (L : F.D X) (Ĝ : Subgroup LG) [Ĝ.Normal] (coal₀ : _) (κ : _) (κ' : _)
    (coal : _) :
    creationMorphismOfInvariants F H₀ H₁ H₂ W U L Ĝ coal₀ κ coal ≫
        annihilationMorphismOfCoinvariants F H₀ H₁ H₂ W U L Ĝ coal₀ κ' coal =
      (Iso.hom coal₀ ▷ _) ≫ Iso.inv κ ≫
        H₁.map (_ ◁ (Action.res _ _).map (invIncl Ĝ (ζ* U) ≫ coinvProj Ĝ (ζ* U))) ≫ Iso.hom κ' ≫
          (Iso.inv coal₀ ▷ _) := by
  simp only [creationMorphismOfInvariants, annihilationMorphismOfCoinvariants, Category.assoc,
    Iso.inv_hom_id_assoc, Functor.map_comp, whiskerLeft_comp]
  rfl

/-- Degenerate case `Ĝ = ⊥`: the invariants are all of `U^{ζ_J}`, `ι` is an isomorphism, and so is
the creation morphism (12.18).
Catalogue: nt-con-creation-and-annihilation-morphisms-for-h-0-e-n-i-w-in-the-g. -/
theorem isIso_creationMorphismOfInvariants_bot (U : FDRep E (J → LG)) (L : F.D X) (coal₀ : _)
    (κ : _) (coal : _) :
    IsIso (creationMorphismOfInvariants F H₀ H₁ H₂ W U L ⊥ coal₀ κ coal) := by
  have := isIso_invIncl_bot (ζ* U)
  change IsIso ((Iso.hom coal₀ ▷ _) ≫ Iso.inv κ ≫ H₁.map (_ ◁ (Action.res (FGModuleCat E)
    (MonoidHom.snd (I → LG) LG)).map (invIncl ⊥ (ζ* U))) ≫ Iso.inv coal)
  infer_instance

/-- For a commutative group and `θ = inversion`, `g` acts on `W^{*,θ}` by `f ↦ f ∘ ρ(g)`.
Catalogue: nt-con-duality-pairing-on-the-cohomology-sheaf-of-chtoucas. -/
theorem dualTwist_inv_ρ_apply {G : Type u} [CommGroup G] (V : FDRep E G) (g : G)
    (f : Module.Dual E V) : (V.dualTwist (MulEquiv.inv G)).ρ g f = f ∘ₗ V.ρ g := by
  change f ∘ₗ V.ρ (g⁻¹)⁻¹ = f ∘ₗ V.ρ g
  rw [inv_inv]

/-- On `ℚˣ` acting on `ℚ` by multiplication, with `θ = inversion`, `2 ∈ ℚˣ` sends `id ∈ ℚ^*` to
`x ↦ 2x`: its value at `1` is `2`, not `1/2` (the contragredient without `θ`).
Catalogue: nt-con-duality-pairing-on-the-cohomology-sheaf-of-chtoucas. -/
theorem dualTwist_ratUnits :
    @id (Module.Dual ℚ ℚ) ((ratUnitsRep.dualTwist (MulEquiv.inv ℚˣ)).ρ (Units.mk0 2 two_ne_zero)
      (LinearMap.id : Module.Dual ℚ ℚ)) 1 = 2 := by
  change (LinearMap.id : Module.Dual ℚ ℚ)
    (((MulEquiv.inv ℚˣ (Units.mk0 2 two_ne_zero))⁻¹ : ℚˣ) • (1 : ℚ)) = 2
  simp only [MulEquiv.inv_apply, inv_inv, Units.smul_mk0, smul_eq_mul, mul_one, LinearMap.id_coe,
    id_eq]

/-- For `θ = id`, `W^{*,θ}` is Mathlib's contragredient representation `Representation.dual`.
Catalogue: nt-con-duality-pairing-on-the-cohomology-sheaf-of-chtoucas. -/
theorem dualTwist_refl {G : Type u} [Group G] (V : FDRep E G) :
    V.dualTwist (MulEquiv.refl G) = FDRep.of (Representation.dual V.ρ) :=
  rfl

/-- `B_{N,I,W}` depends on the evaluation and the trace only through `H(verdier) ≫ trace`:
moving a map `φ : ω ⟶ ω'` of dualising objects from the evaluation to the trace does not change it.
Catalogue: nt-con-duality-pairing-on-the-cohomology-sheaf-of-chtoucas. -/
theorem dualityPairing_comp_dualising {Z B Gr : Type u} (S : FDRep E LG ⥤ F.D Gr) (ε : Z → Gr)
    (p : Z → B) (trunc : Set Z) (θ : LG ≃* LG) (V : FDRep E LG) (ω ω' : F.D Z)
    (cup : (cohomologySheafOfRep F S ε p trunc).obj (V.dualTwist θ) ⊗
        (cohomologySheafOfRep F S ε p trunc).obj V ⟶ (cohomologySheaf F p trunc).obj
          ((intersectionComplexOfRep F S ε).obj (V.dualTwist θ) ⊗
            (intersectionComplexOfRep F S ε).obj V))
    (verdier : (intersectionComplexOfRep F S ε).obj (V.dualTwist θ) ⊗
      (intersectionComplexOfRep F S ε).obj V ⟶ ω) (φ : ω ⟶ ω')
    (trace : (cohomologySheaf F p trunc).obj ω' ⟶ 𝟙_ (F.D B)) :
    dualityPairing F S ε p trunc θ V ω' cup (verdier ≫ φ) trace =
      dualityPairing F S ε p trunc θ V ω cup verdier
        ((cohomologySheaf F p trunc).map φ ≫ trace) := by
  simp only [dualityPairing, Functor.map_comp, Category.assoc]

/-- In the discrete model (`Z = B = Gr = PUnit`, `S` the underlying space, `cup` the canonical map,
`verdier` the evaluation and the trace the canonical isomorphism), `B(f ⊗ w) = f(w)` on the stalk.
Catalogue: nt-con-duality-pairing-on-the-cohomology-sheaf-of-chtoucas. -/
theorem dualityPairing_shModel_tmul {Γ : Type} [Group Γ] (θ : Γ ≃* Γ) (V : FDRep ℚ Γ)
    (f : Module.Dual ℚ V) (v : V) :
    (dualityPairing shModel (underlyingSheaf Γ) id id Set.univ θ V (𝟙_ _) (cupPt _ _)
      (evalPt θ V) tracePt).app pt (sec _ f ⊗ₜ sec _ v) = f v := by
  have h : (sec _ ⊗ₘ sec _) ≫ (cupPt _ _).app pt ≫ (Hpt.map (evalPt θ V)).app pt ≫
      tracePt.app pt = (evalPt θ V).app pt := by
    rw [cupPt_app, Hpt_map_app, tracePt_app]
    exact (tensorHom_sections_comp _ _ _ _ (coproductUniqueIso _).inv_hom_id
      (coproductUniqueIso _).inv_hom_id _ _ _).trans (coproductUniqueIso_inv_map_hom _)
  change ((sec _ ⊗ₘ sec _) ≫ (cupPt _ _).app pt ≫ (Hpt.map (evalPt θ V)).app pt ≫
    tracePt.app pt) (f ⊗ₜ v) = f v
  rw [h]
  exact contractLeft_apply f v

/-- For `ℚˣ` acting on `ℚ` by multiplication and `θ = inversion`, the pairing of the
identity form with `3` in the discrete model is `3`.
Catalogue: nt-con-duality-pairing-on-the-cohomology-sheaf-of-chtoucas. -/
theorem dualityPairing_shModel_ratUnits :
    (dualityPairing shModel (underlyingSheaf ℚˣ) id id Set.univ (MulEquiv.inv ℚˣ) ratUnitsRep
      (𝟙_ _) (cupPt _ _) (evalPt _ _) tracePt).app pt
        (sec _ (LinearMap.id : Module.Dual ℚ ℚ) ⊗ₜ sec _ (3 : ℚ)) = (3 : ℚ) :=
  dualityPairing_shModel_tmul (MulEquiv.inv ℚˣ) ratUnitsRep LinearMap.id (3 : ℚ)

/-- Degenerate case `W = 0`: in the discrete model the pairing is zero on the stalk.
Catalogue: nt-con-duality-pairing-on-the-cohomology-sheaf-of-chtoucas. -/
theorem dualityPairing_shModel_zeroRep (θ : ℚˣ ≃* ℚˣ) :
    (dualityPairing shModel (underlyingSheaf ℚˣ) id id Set.univ θ zeroRep (𝟙_ _) (cupPt _ _)
      (evalPt θ zeroRep) tracePt).app pt = 0 := by
  have h : (evalPt θ zeroRep).app pt = 0 := by
    change ModuleCat.ofHom (contractLeft ℚ zeroRep) = 0
    refine ModuleCat.hom_ext (TensorProduct.ext' fun f v => ?_)
    rw [Subsingleton.elim (α := PUnit) v 0]
    exact (contractLeft_apply f 0).trans (map_zero f)
  change (cupPt _ _).app pt ≫ (Hpt.map (evalPt θ zeroRep)).app pt ≫ tracePt.app pt = 0
  rw [Hpt_map_app]
  exact comp_sigmaMap_comp_eq_zero _ _ (fun _ => h) _

end ChtoucaCreationAnnihilationSanity
