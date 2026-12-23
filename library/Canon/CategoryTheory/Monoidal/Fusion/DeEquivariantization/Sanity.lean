import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantization
import Mathlib.Data.ZMod.Defs
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.RepresentationTheory.Maschke

noncomputable section

universe v u v₁ u₁ v₂ u₂

namespace CategoryTheory

open MonoidalCategory Limits _root_.CategoryTheory.MonObj
  _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction
attribute [local instance] Rep.regularAlgebraMonObj

namespace DeEquivariantizationSanity

namespace W

section Scalar

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (B : C) [MonObj B]

/-- The unit `η : 𝟙 ⟶ B` of an algebra is an algebra map out of the trivial algebra. -/
instance isMonHom_one : IsMonHom η[B] where
  one_hom := by simp
  mul_hom := by simp [tensorHom_def']

/-- A module over the trivial algebra `𝟙` acts by the left unitor. -/
theorem smul_unit (X : C) (i : ModObj (𝟙_ C) X) :
    ModObj.smul (M := 𝟙_ C) (self := i) = (λ_ X).hom := by
  simpa using ModObj.one_smul (M := 𝟙_ C) (self := i) X

/-- The free `B`-module `B ⊗ X`, acting by `B ⊗ (B ⊗ X) ≅ (B ⊗ B) ⊗ X → B ⊗ X`. -/
def freeMod (X : C) : Mod C B where
  X := B ⊗ X
  mod :=
    { smul := (α_ B B X).inv ≫ μ[B] ▷ X
      one_smul := by
        change η[B] ▷ (B ⊗ X) ≫ (α_ _ _ _).inv ≫ μ[B] ▷ X = (λ_ _).hom
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
        monoidal
      mul_smul := by
        change μ[B] ▷ (B ⊗ X) ≫ (α_ _ _ _).inv ≫ μ[B] ▷ X =
          (α_ _ _ _).hom ≫ B ◁ ((α_ _ _ _).inv ≫ μ[B] ▷ X) ≫ (α_ _ _ _).inv ≫ μ[B] ▷ X
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.mul_assoc]
        monoidal }

/-- Extension of scalars along `η : 𝟙 ⟶ B`, the free module functor `X ↦ B ⊗ X`. -/
def freeFunctor : Mod C (𝟙_ C) ⥤ Mod C B where
  obj M := freeMod B M.X
  map {M N} f := Mod.Hom.mk' (M := freeMod B M.X) (N := freeMod B N.X) (B ◁ f.hom) (by
    change ((α_ _ _ _).inv ≫ μ[B] ▷ M.X) ≫ B ◁ f.hom =
      B ◁ B ◁ f.hom ≫ (α_ _ _ _).inv ≫ μ[B] ▷ N.X
    rw [Category.assoc, ← whisker_exchange, associator_inv_naturality_right_assoc])
  map_id M := Mod.hom_ext _ _ (MonoidalCategory.whiskerLeft_id _ _)
  map_comp f g := Mod.hom_ext _ _ (MonoidalCategory.whiskerLeft_comp _ _ _)

/-- The action `B ⊗ N → N` of a `B`-module, typed in `⊗`. -/
def act (N : Mod C B) : B ⊗ N.X ⟶ N.X := γ[B, N.X]

/-- Unit law of `act`. -/
@[reassoc]
theorem act_one (N : Mod C B) : η[B] ▷ N.X ≫ act B N = (λ_ N.X).hom :=
  ModObj.one_smul (M := B) N.X

/-- Associativity of `act`. -/
@[reassoc]
theorem act_assoc (N : Mod C B) :
    B ◁ act B N ≫ act B N = (α_ B B N.X).inv ≫ μ[B] ▷ N.X ≫ act B N :=
  ModObj.assoc_flip (M := B) N.X

/-- A restricted map is `𝟙`-linear. -/
theorem restrict_comm (M : Mod C (𝟙_ C)) (N : Mod C B) (u : M.X ⟶ N.X) :
    ModObj.smul (M := 𝟙_ C) (self := M.mod) ≫ u = 𝟙_ C ◁ u ≫ η[B] ▷ N.X ≫ act B N := by
  rw [smul_unit, act_one]
  simp

/-- An extended map is `B`-linear. -/
theorem extend_comm (M : Mod C (𝟙_ C)) (N : Mod C B) (u : M.X ⟶ N.X) :
    ((α_ B B M.X).inv ≫ μ[B] ▷ M.X) ≫ B ◁ u ≫ act B N =
      B ◁ (B ◁ u ≫ act B N) ≫ act B N := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, act_assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]

/-- Extending a restriction gives back the map. -/
theorem extend_restrict (M : Mod C (𝟙_ C)) (N : Mod C B) (g : B ⊗ M.X ⟶ N.X)
    (h : ((α_ B B M.X).inv ≫ μ[B] ▷ M.X) ≫ g = B ◁ g ≫ act B N) :
    B ◁ ((λ_ M.X).inv ≫ η[B] ▷ M.X ≫ g) ≫ act B N = g := by
  rw [Category.assoc] at h
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← h, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, MonObj.mul_one]
  monoidal

/-- Restricting an extension gives back the map. -/
theorem restrict_extend (M : Mod C (𝟙_ C)) (N : Mod C B) (u : M.X ⟶ N.X) :
    (λ_ M.X).inv ≫ η[B] ▷ M.X ≫ B ◁ u ≫ act B N = u := by
  rw [← whisker_exchange_assoc, act_one]
  simp

/-- Extension is natural in the source. -/
theorem extend_comp {M' M : Mod C (𝟙_ C)} (N : Mod C B) (a : M'.X ⟶ M.X) (b : M.X ⟶ N.X) :
    B ◁ (a ≫ b) ≫ act B N = B ◁ a ≫ B ◁ b ≫ act B N := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- Restriction is natural in the target. -/
theorem restrict_comp (M : Mod C (𝟙_ C)) {N N' : Mod C B} (a : B ⊗ M.X ⟶ N.X)
    (b : N.X ⟶ N'.X) :
    (λ_ M.X).inv ≫ η[B] ▷ M.X ≫ a ≫ b = ((λ_ M.X).inv ≫ η[B] ▷ M.X ≫ a) ≫ b := by
  simp only [Category.assoc]

/-- `Hom_B(B ⊗ X, N) ≃ Hom(X, N)`, restriction along `X ≅ 𝟙 ⊗ X → B ⊗ X`. -/
def freeHomEquiv (M : Mod C (𝟙_ C)) (N : Mod C B) :
    ((freeFunctor B).obj M ⟶ N) ≃ (M ⟶ (Mod.comap (D := C) η[B]).obj N) where
  toFun g := Mod.Hom.mk' (M := M) (N := (Mod.comap (D := C) η[B]).obj N)
    ((λ_ M.X).inv ≫ η[B] ▷ M.X ≫ g.hom) (restrict_comm B M N ((λ_ M.X).inv ≫ η[B] ▷ M.X ≫ g.hom))
  invFun h := Mod.Hom.mk' (M := freeMod B M.X) (N := N) (B ◁ h.hom ≫ act B N)
    (extend_comm B M N h.hom)
  left_inv g := Mod.hom_ext _ _ (extend_restrict B M N g.hom g.isModHom.smul_hom)
  right_inv h := Mod.hom_ext _ _ (restrict_extend B M N h.hom)

/-- The adjunction `(B ⊗ -) ⊣ Res_η`. -/
def freeAdj : freeFunctor B ⊣ Mod.comap (D := C) η[B] :=
  Adjunction.mkOfHomEquiv
    { homEquiv := freeHomEquiv B
      homEquiv_naturality_left_symm := fun {_ _ N} f g =>
        Mod.hom_ext _ _ (extend_comp B N f.hom g.hom)
      homEquiv_naturality_right := fun {M _ _} f g =>
        Mod.hom_ext _ _ (restrict_comp B M f.hom g.hom) }

end Scalar

end W

variable (k : Type u) [Field k] (G : Type u) [Group G]

/-- The trivial representation on `k^{(ℕ)}` is not an object of `Rep(G)`.
Catalogue: qt-con-repr-g-enrichment-of-a-category-with-rep-g-action. -/
theorem not_finiteDimensional_finsupp :
    ¬ Rep.finiteDimensional k G (Rep.trivial k G (ℕ →₀ k)) := fun h => by
  have : Module.Finite k (ℕ →₀ k) := h
  have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ k (ℕ →₀ k))
  exact not_finite ℕ

open scoped MonoidalClosed in
/-- `Rep k G`, enriched over itself, is G-Karoubian: its invariant category is abelian.
Catalogue: qt-def-completeness-and-g-karoubian-property-of-a-repr-g-enriched-c. -/
theorem isGKaroubian_rep : EnrichedOrdinaryCategory.IsGKaroubian k G (Rep.{u} k G) :=
  inferInstanceAs (IsIdempotentComplete (Rep.{u} k G))

/-- Currying `Hom_k(X ⊗ V, Y) ≅ Hom_k(V, Hom_k(X, Y))` in `Repr(G)`,
`f ↦ (v ↦ (x ↦ f (x ⊗ v)))`. -/
def curryIso (X V Y : Rep.{u} k G) :
    (ihom (X ⊗ V)).obj Y ≅ (ihom V).obj ((ihom X).obj Y) :=
  Rep.mkIso
    { toLinearMap := LinearMap.lflip.comp (TensorProduct.lcurry (.id k) X.V V.V Y.V)
      invFun := fun f => TensorProduct.uncurry (.id k) X.V V.V Y.V f.flip
      left_inv := fun f => TensorProduct.ext' fun _ _ => rfl
      right_inv := fun f => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
      isIntertwining' := fun g => by
        refine LinearMap.ext fun f => LinearMap.ext fun v => LinearMap.ext fun x => ?_
        rfl }

open scoped MonoidalClosed in
/-- `Rep k G`, enriched over itself, is complete: `V ⊗ X := X ⊗ V`, with
`Hom(X ⊗ V, Y) ≅ Hom(V, Hom(X, Y))` (currying) natural in `Y ∈ D̄`, i.e. compatible with the
enriched composition.
Catalogue: qt-def-completeness-and-g-karoubian-property-of-a-repr-g-enriched-c. -/
theorem isComplete_rep [Finite G] : EnrichedOrdinaryCategory.IsComplete k G (Rep.{u} k G) := by
  intro X V
  refine ⟨X ⊗ V.obj, fun Y => curryIso k G X V.obj Y, fun {Y Y'} W φ => ?_⟩
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun v t => ?_))
  induction t using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
  | tmul f w => rfl

/-- The empty category, with its (unique) `Repr(G)`-enrichment. -/
instance emptyEnriched : EnrichedOrdinaryCategory (Rep.{u} k G) (Discrete PEmpty.{u + 1}) where
  Hom X _ := X.as.elim
  id X := X.as.elim
  comp X := X.as.elim
  id_comp X := X.as.elim
  comp_id X := X.as.elim
  assoc X := X.as.elim
  homEquiv {X} := X.as.elim
  homEquiv_id X := X.as.elim
  homEquiv_comp {X} := X.as.elim

/-- Degenerate case: the empty `Repr(G)`-enriched category is G-Karoubian.
Catalogue: qt-def-completeness-and-g-karoubian-property-of-a-repr-g-enriched-c. -/
theorem isGKaroubian_empty :
    EnrichedOrdinaryCategory.IsGKaroubian k G (Discrete PEmpty.{u + 1}) :=
  ⟨fun X => X.as.elim⟩

/-- Degenerate case: the empty `Repr(G)`-enriched category is complete.
Catalogue: qt-def-completeness-and-g-karoubian-property-of-a-repr-g-enriched-c. -/
theorem isComplete_empty [Finite G] :
    EnrichedOrdinaryCategory.IsComplete k G (Discrete PEmpty.{u + 1}) :=
  fun X => X.as.elim

open scoped MonoidalClosed in
/-- Exclusion: for `G` nontrivial, the full subcategory of `Rep k G` on the trivial
representations, with Mathlib's induced enrichment (`Hom(X, Y)` the internal hom of `Rep k G`),
is not complete. For `X = k` and `V = Fun(G)`, `Hom(V ⊗ X, k)` carries the trivial action, while
`[Fun(G), Hom(k, k)]` does not (`g` moves `a ↦ a(1)`), so no isomorphism of `Repr(G)` joins them.
Catalogue: qt-def-completeness-and-g-karoubian-property-of-a-repr-g-enriched-c. -/
theorem not_isComplete_trivial [Finite G] [Nontrivial G] :
    ¬ EnrichedOrdinaryCategory.IsComplete k G
      (ObjectProperty.FullSubcategory fun X : Rep.{u} k G => ∀ g, X.ρ g = 1) := by
  classical
  intro h
  let X : ObjectProperty.FullSubcategory fun X : Rep.{u} k G => ∀ g, X.ρ g = 1 :=
    ⟨Rep.trivial k G k, fun _ => rfl⟩
  obtain ⟨VX, e, -⟩ := h X (Rep.FinDim.funAlgebra k G)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let φ : (G → k) →ₗ[k] (k →ₗ[k] k) := (LinearMap.proj 1).smulRight LinearMap.id
  have hfix := Rep.hom_comm_apply (e X).hom g ((e X).inv.hom φ)
  have h1 := congrArg (fun f => f.hom φ) (e X).inv_hom_id
  simp only [Rep.hom_comp] at h1
  have hA (a : VX ⟶[Rep k G] X) : (VX ⟶[Rep k G] X).ρ g a = a := by
    change X.obj.ρ g ∘ₗ a ∘ₗ VX.obj.ρ g⁻¹ = a
    rw [X.property, VX.property]
    rfl
  rw [hA] at hfix
  have h1' : (e X).hom.hom ((e X).inv.hom φ) = φ := h1
  rw [h1'] at hfix
  have := congrArg (fun f : (G → k) →ₗ[k] (k →ₗ[k] k) => f (Pi.single 1 1) 1) hfix
  simp only [φ, Rep.ihom_obj_ρ_def] at this
  erw [Representation.linHom_apply] at this
  have key : ((((LinearMap.proj 1 : (G → k) →ₗ[k] k).smulRight (LinearMap.id : k →ₗ[k] k) ∘ₗ
      TannakaDuality.FiniteGroup.leftRegular g⁻¹) (Pi.single 1 1)) ∘ₗ LinearMap.id) (1 : k) =
        0 := by
    simp [TannakaDuality.FiniteGroup.leftRegular_apply, hg]
  have key₁ : ((LinearMap.proj 1 : (G → k) →ₗ[k] k).smulRight (LinearMap.id : k →ₗ[k] k)
      (Pi.single 1 1)) (1 : k) = 1 := by
    simp
  exact one_ne_zero (key₁.symm.trans (this.trans key))

open scoped MonoidalClosed in
/-- Exclusion: the full subcategory of `Rep k G` on the representations of dimension `2`, with
Mathlib's induced enrichment, is not G-Karoubian: the idempotent `0` of the trivial `k²` does not
split, since a splitting through `Y` would give `𝟙_Y = 0`, i.e. `dim Y = 0`.
Catalogue: qt-def-completeness-and-g-karoubian-property-of-a-repr-g-enriched-c. -/
theorem not_isGKaroubian_finrank_two :
    ¬ EnrichedOrdinaryCategory.IsGKaroubian k G
      (ObjectProperty.FullSubcategory fun X : Rep.{u} k G => Module.finrank k X.V = 2) := by
  intro h
  obtain ⟨Y, i, e, h₁, h₂⟩ := h.idempotents_split ⟨Rep.trivial k G (Fin 2 → k),
    Module.finrank_fin_fun k⟩ (ObjectProperty.homMk 0) (by ext : 1; simp)
  have h3 : 𝟙 Y = i ≫ ObjectProperty.homMk 0 ≫ e := by
    rw [← h₂]
    simp [h₁]
  have h4 := congrArg (fun f => f.hom) h3
  simp at h4
  have hs (v : Y.obj.V) : v = 0 := by
    simpa using congrArg (fun f : Y.obj ⟶ Y.obj => f.hom v) h4
  have : Subsingleton Y.obj.V := ⟨fun a b => (hs a).trans (hs b).symm⟩
  have h2 := Y.property
  rw [Module.finrank_zero_of_subsingleton] at h2
  exact absurd h2 (by norm_num)

open scoped MonoidalClosed in
/-- `D_plain` of `Rep k G` (self-enriched): a morphism `X ⟶ Y` is a `k`-linear map `X → Y`,
not only a `G`-map.
Catalogue: qt-con-karoubi-envelope-idempotent-completion. -/
def forgetGActionHomEquiv (X Y : Rep.{u} k G) :
    ((ForgetEnrichment.of (ModuleCat.{u} k) X : EnrichedOrdinaryCategory.ForgetGAction k G
        (Rep.{u} k G)) ⟶ ForgetEnrichment.of (ModuleCat.{u} k) Y) ≃
      (X.V →ₗ[k] Y.V) where
  toFun f := (ForgetEnrichment.homTo _ f).hom (1 : k)
  invFun φ := ForgetEnrichment.homOf _ (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ φ))
  left_inv _ := ModuleCat.hom_ext (LinearMap.ext_ring (one_smul k _))
  right_inv φ := one_smul k φ

open scoped MonoidalClosed in
/-- `D_plain` of `Rep k G`: a morphism `X ⟶ Y` is exactly a `k`-linear map.
Catalogue: qt-con-karoubi-envelope-idempotent-completion. -/
theorem nonempty_forgetGAction_hom_equiv (X Y : Rep.{u} k G) :
    Nonempty (((ForgetEnrichment.of (ModuleCat.{u} k) X : EnrichedOrdinaryCategory.ForgetGAction k G
        (Rep.{u} k G)) ⟶ ForgetEnrichment.of (ModuleCat.{u} k) Y) ≃
      (X.V →ₗ[k] Y.V)) :=
  ⟨forgetGActionHomEquiv k G X Y⟩

open scoped MonoidalClosed in
/-- The identity of `X` in `D_plain` of `Rep k G` is the identity linear map.
Catalogue: qt-con-karoubi-envelope-idempotent-completion. -/
theorem forgetGActionHomEquiv_id (X : Rep.{u} k G) :
    forgetGActionHomEquiv k G X X (𝟙 _) = LinearMap.id :=
  LinearMap.ext fun x => one_smul k x

open scoped MonoidalClosed in
/-- Degenerate case: for `G` trivial, the morphisms of `D_plain` of `Rep k G` are exactly the
morphisms of `Rep k G` (every linear map is equivariant), through the underlying linear map.
Catalogue: qt-con-karoubi-envelope-idempotent-completion. -/
theorem forgetGAction_hom_bijective_of_subsingleton [Subsingleton G] (X Y : Rep.{u} k G) :
    Function.Bijective fun f : X ⟶ Y => (forgetGActionHomEquiv k G X Y).symm f.hom.toLinearMap := by
  refine ⟨fun f f' h => ?_, fun φ => ?_⟩
  · exact Rep.hom_ext (Representation.IntertwiningMap.ext
      (LinearMap.ext fun x => congrArg (fun l : X.V →ₗ[k] Y.V => l x)
        ((forgetGActionHomEquiv k G X Y).symm.injective h)))
  · refine ⟨Rep.ofHom ⟨forgetGActionHomEquiv k G X Y φ, fun g => ?_⟩, ?_⟩
    · rw [Subsingleton.elim g 1, map_one, map_one]
      rfl
    · exact (forgetGActionHomEquiv k G X Y).symm_apply_apply φ

variable [Finite G]

/-- For `G` nontrivial the unit `k` of `Rep(G)` carries no `Fun(G)`-module structure: an
invariant multiplicative functional `φ` on `Fun(G)` has `φ(δ_g) = φ(δ_1)` and
`φ(δ_1)² = φ(δ_1 δ_g) = 0` for `g ≠ 1`, so `φ(1) = Σ_g φ(δ_g) = 0`.
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
theorem not_isModule_unit [Nontrivial G] :
    IsEmpty (ModObj (Rep.FinDim.funAlgebra k G) (𝟙_ (Rep.FinDim k G))) := by
  classical
  have := Fintype.ofFinite G
  refine ⟨fun i => ?_⟩
  let ι := (Rep.finiteDimensional k G).ι
  let U := 𝟙_ (Rep.FinDim k G)
  let A := Rep.FinDim.funAlgebra k G
  have h1 := congrArg (fun (f : (U ⊗ U : Rep.FinDim k G) ⟶ U) =>
      (ι.map f).hom.toLinearMap ((1 : k) ⊗ₜ[k] (1 : k)))
    (ModObj.one_smul (M := A) U)
  have h2 := fun (a : G → k) (g : G) => congrArg (fun f => f (a ⊗ₜ[k] (1 : k)))
    ((ι.map (ModObj.smul (M := A) (X := U))).hom.isIntertwining' g)
  have h3 := fun (a b : G → k) => congrArg (fun (f : ((A ⊗ A) ⊗ U : Rep.FinDim k G) ⟶ U) =>
      (ι.map f).hom.toLinearMap ((a ⊗ₜ[k] b) ⊗ₜ[k] (1 : k)))
    (ModObj.mul_smul (M := A) U)
  have hη : (Functor.OplaxMonoidal.η (Rep.finiteDimensional k G).ι).hom (1 : k) = 1 := rfl
  simp only [ι, U, A, MonObj.one, MonObj.mul] at h1 h2 h3
  simp [hη] at h1 h2 h3
  set φ : (G → k) → k := fun a => (ModObj.smul (M := A) (X := U)).hom.hom (a ⊗ₜ[k] (1 : k))
    with hφ
  have hsm (a : G → k) (c : k) :
      (ModObj.smul (M := A) (X := U)).hom.hom (a ⊗ₜ[k] c) = c * φ a := by
    rw [← smul_eq_mul, ← map_smul, ← TensorProduct.tmul_smul, smul_eq_mul, _root_.mul_one]
  have hmul (a b : G → k) : φ (a * b) = φ b * φ a := by
    rw [hφ]
    dsimp only
    rw [h3, hsm]
  have hinv (a : G → k) (g : G) : φ (TannakaDuality.FiniteGroup.leftRegular g a) = φ a := h2 a g
  have hδ (g : G) : TannakaDuality.FiniteGroup.leftRegular g (Pi.single 1 (1 : k)) =
      Pi.single g 1 := by
    funext x
    simp [TannakaDuality.FiniteGroup.leftRegular_apply, Pi.single_apply, inv_mul_eq_one,
      eq_comm]
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h0 : φ 0 = 0 := by simp [hφ]
  have hsq : φ (Pi.single 1 1) * φ (Pi.single 1 1) = 0 := by
    have e : (Pi.single 1 (1 : k) : G → k) * Pi.single g 1 = 0 := by
      funext x
      by_cases hx : x = 1 <;> simp [Pi.single_apply, hx, Ne.symm hg]
    have := hmul (Pi.single 1 1) (Pi.single g 1)
    rw [e, h0, ← hδ g, hinv] at this
    exact this.symm
  have hall (h : G) : φ (Pi.single h 1) = 0 := by
    rw [← hδ h, hinv]
    exact mul_self_eq_zero.mp hsq
  have hone : φ 1 = 1 := by
    simpa [hφ] using h1
  have : φ 1 = 0 := by
    rw [← Finset.univ_sum_single (1 : G → k)]
    simp only [Pi.one_apply, hφ, TensorProduct.sum_tmul, map_sum]
    exact Finset.sum_eq_zero fun h _ => hall h
  exact one_ne_zero (hone.symm.trans this)

/-- For `G` nontrivial, `D_G` for `Rep(G)` acting on itself has no object with underlying object
the unit `k`.
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
theorem isEmpty_deEquivariantization_unit [Nontrivial G] :
    IsEmpty {M : DeEquivariantization k G (Rep.FinDim k G) // M.X = 𝟙_ (Rep.FinDim k G)} := by
  refine ⟨fun M => ?_⟩
  obtain ⟨M, hX⟩ := M
  have i := M.mod
  rw [hX] at i
  exact (not_isModule_unit k G).false i

/-- DGNO's canonical central functor `T₀ : Rep(G) ⥤ Z(Rep(G))`, `X ↦ (X, c_{-,X})`
(`Center.ofBraided` for the reverse braiding), making `Rep(G)` a tensor category over itself. -/
def repCentralFunctor : CentralFunctor (Rep.FinDim k G) (Rep.FinDim k G) :=
  let _inst : BraidedCategory (Center (Rep.FinDim k G)) := reverseBraiding (Center _)
  have hβ : ∀ A B : Center (Rep.FinDim k G), (β_ A B).hom.f = (B.2.β A.1).inv := fun A B => by
    show inv (B.2.β A.1).hom = _
    simp
  ⟨@Center.ofBraided (Rep.FinDim k G) _ _ (reverseBraiding (Rep.FinDim k G)),
    { toMonoidal := inferInstance
      braided := fun X Y => by
        apply Center.ext
        simp only [Center.comp_f, Center.ofBraided_μ_f, Center.ofBraided_map_f, hβ]
        exact (Category.id_comp _).trans (Category.comp_id _).symm }⟩

/-- For `G` nontrivial and the canonical central functor `T₀` of `Rep(G)` on itself, the fiber
category `T₀.DeEquivariantization` has no object with underlying object the unit `k`: its algebra
is `Fun(G)`, over which `k` is not a module.
Catalogue: qt-def-de-equivariantization-fiber-category-of-a-tensor-category-ov. -/
theorem isEmpty_centralFunctor_deEquivariantization_unit [Nontrivial G] :
    IsEmpty {M : (repCentralFunctor k G).DeEquivariantization // M.X = 𝟙_ (Rep.FinDim k G)} := by
  refine ⟨fun ⟨M, hX⟩ => ?_⟩
  let f : Rep.FinDim.funAlgebra k G ⟶ (repCentralFunctor k G).algebra := 𝟙 _
  have : IsMonHom f :=
    { one_hom := by
        simp only [f]
        rfl
      mul_hom := by
        change μ[Rep.FinDim.funAlgebra k G] ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫
          (Functor.LaxMonoidal.μ ((repCentralFunctor k G).toFunctor ⋙ Center.forget _) _ _ ≫
            ((repCentralFunctor k G).toFunctor ⋙ Center.forget _).map
              μ[Rep.FinDim.funAlgebra k G])
        rw [Category.comp_id, id_tensorHom_id, Category.id_comp]
        simp only [Functor.LaxMonoidal.comp_μ, Center.forget_μ, Functor.comp_map,
          Center.forget_map]
        erw [Category.id_comp]
        rfl }
  have i := ((Mod.comap (D := Rep.FinDim k G) f).obj M).mod
  change ModObj (Rep.FinDim.funAlgebra k G) M.X at i
  rw [hX] at i
  exact (not_isModule_unit k G).false i

/-- For `G` trivial, evaluation at `1` inverts the unit `k ⟶ Fun(G)`. -/
def evalOne [Subsingleton G] : Rep.FinDim.funAlgebra k G ⟶ 𝟙_ (Rep.FinDim k G) :=
  (Rep.finiteDimensional k G).fullyFaithfulι.preimage
    (Rep.ofHom ⟨LinearMap.proj (R := k) (φ := fun _ : G => k) 1, fun g => by
      ext f
      simp [TannakaDuality.FiniteGroup.leftRegular_apply, Subsingleton.elim (g⁻¹ * 1) 1]⟩)

/-- For `G` trivial the unit `k ⟶ Fun(G)` is an isomorphism. -/
instance isIso_one [Subsingleton G] : IsIso η[Rep.FinDim.funAlgebra k G] :=
  ⟨⟨evalOne k G,
    (Rep.finiteDimensional k G).fullyFaithfulι.map_injective (Rep.hom_ext
      (Representation.IntertwiningMap.ext (LinearMap.ext fun c => by
        simp [evalOne, MonObj.one]; rfl))),
    (Rep.finiteDimensional k G).fullyFaithfulι.map_injective (Rep.hom_ext
      (Representation.IntertwiningMap.ext (LinearMap.ext fun f => by
        funext x
        simp [evalOne, MonObj.one, Subsingleton.elim x 1]; rfl)))⟩⟩

/-- If the unit of an algebra `A` is invertible, `Mod_A(D) ⥤ D` is an equivalence: every
object has a unique `A`-module structure and every morphism is `A`-linear. -/
theorem forget_isEquivalence_of_isIso {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
    {D : Type u₁} [Category.{v₁} D] [MonoidalLeftAction C D] (A : C) [MonObj A] [IsIso η[A]] :
    (Mod.forget (D := D) (A := A)).IsEquivalence := by
  have hs (M : Mod D A) : ModObj.smul (M := A) (X := M.X) = inv η[A] ⊵ₗ M.X ≫ (λₗ M.X).hom := by
    rw [← ModObj.one_smul (M := A) M.X, ← Category.assoc, ← comp_actionHomLeft,
      IsIso.inv_hom_id]
    simp
  have hfaith : (Mod.forget (D := D) (A := A)).Faithful := ⟨fun h => Mod.hom_ext _ _ h⟩
  have hfull : (Mod.forget (D := D) (A := A)).Full := by
    refine ⟨fun {M N} (f : M.X ⟶ N.X) => ⟨Mod.Hom.mk' f ?_, rfl⟩⟩
    rw [hs, hs, Category.assoc, actionUnitIso_hom_naturality, action_exchange_assoc]
  have hess : (Mod.forget (D := D) (A := A)).EssSurj := by
    refine ⟨fun X => ?_⟩
    let _ : ModObj A X := ModObj.ofIso (M := 𝟙_ C) (asIso η[A]) (Iso.refl X)
    exact ⟨⟨X⟩, ⟨Iso.refl X⟩⟩
  exact { faithful := hfaith, full := hfull, essSurj := hess }

/-- For `G` trivial the forgetful functor `D_G ⥤ D` is an equivalence: every object has a unique
`Fun(G) = k`-module structure and every morphism is `Fun(G)`-linear.
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
theorem forget_isEquivalence_of_subsingleton [Subsingleton G] {D : Type u₁} [Category.{v₁} D]
    [MonoidalLeftAction (Rep.FinDim k G) D] :
    (Mod.forget (D := D) (A := Rep.FinDim.funAlgebra k G)).IsEquivalence :=
  forget_isEquivalence_of_isIso (Rep.FinDim.funAlgebra k G)

/-- For `g ≠ 1` the right translation `r_g` of `Fun(G)` is not the identity: it sends `δ_1` to
`δ_{g⁻¹}`. So `G` acts nontrivially on `Fun(G)` and on `D_G`.
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
theorem rightTranslation_ne_id {g : G} (hg : g ≠ 1) :
    Rep.FinDim.rightTranslation k G g ≠ 𝟙 _ := by
  classical
  intro h
  have := congrArg (fun f : Rep.FinDim.funAlgebra k G ⟶ Rep.FinDim.funAlgebra k G =>
    ((Rep.finiteDimensional k G).ι.map f).hom.toLinearMap (Pi.single 1 (1 : k)) g⁻¹) h
  simp [Rep.FinDim.rightTranslation, Rep.funAlgebraRightTranslation, hg] at this

/-- The group `ℤ/2`, written multiplicatively. -/
abbrev G₂ : Type := Multiplicative (ZMod 2)

section Over

variable {k G} {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  (T : CentralFunctor (Rep.FinDim k G) D)

/-- The algebra `A ∈ D` of a tensor category over `Rep(G)` is the image of `Fun(G)` in `Z(D)`.
Catalogue: qt-con-de-equivariantization-of-a-tensor-category-over-a-tannakian. -/
theorem algebra_eq : T.algebra = (T.toFunctor.obj (Rep.FinDim.funAlgebra k G)).1 := rfl

/-- The right action of `A` on a module is natural: `A`-linear maps commute with it.
Catalogue: qt-con-de-equivariantization-of-a-tensor-category-over-a-tannakian. -/
theorem rightAction_naturality {M N : T.DeEquivariantization} (f : M ⟶ N) :
    f.hom ▷ T.algebra ≫ T.rightAction N = T.rightAction M ≫ f.hom := by
  have hβ := (T.toFunctor.obj (Rep.FinDim.funAlgebra k G)).2.naturality f.hom
  have hinv : f.hom ▷ T.algebra ≫ ((T.toFunctor.obj (Rep.FinDim.funAlgebra k G)).2.β N.X).inv =
      ((T.toFunctor.obj (Rep.FinDim.funAlgebra k G)).2.β M.X).inv ≫ T.algebra ◁ f.hom := by
    have := congrArg (fun t => ((T.toFunctor.obj (Rep.FinDim.funAlgebra k G)).2.β M.X).inv ≫ t ≫
      ((T.toFunctor.obj (Rep.FinDim.funAlgebra k G)).2.β N.X).inv) hβ
    simp only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Category.comp_id] at this
    exact this.symm
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hinv).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) f.isModHom.smul_hom.symm).trans
      (Category.assoc _ _ _).symm)))

/-- If `e : 𝟙 ⟶ Y` commutes with a braiding `β : Y ⊗ X ≅ X ⊗ Y` as a morphism out of the
unit of `Z(D)`, then `X ◁ e ≫ β⁻¹ = ρ ≫ λ⁻¹ ≫ e ▷ X`. -/
theorem unit_braiding_inv {Y X : D} (β : Y ⊗ X ≅ X ⊗ Y) (e : 𝟙_ D ⟶ Y)
    (hc : e ▷ X ≫ β.hom = ((λ_ X).hom ≫ (ρ_ X).inv) ≫ X ◁ e) :
    X ◁ e ≫ β.inv = (ρ_ X).hom ≫ (λ_ X).inv ≫ e ▷ X := by
  rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, hc]
  simp

/-- The right action of `A` on a module is unital: `M ⊗ 𝟙 → M ⊗ A → M` is the right unitor.
`η` of `A` is the composite `ε ≫ T(η)` of morphisms of `Z(D)`, so it commutes with the
half-braiding.
Catalogue: qt-con-de-equivariantization-of-a-tensor-category-over-a-tannakian. -/
theorem rightAction_one (M : T.DeEquivariantization) :
    M.X ◁ η[T.algebra] ≫ T.rightAction M = (ρ_ M.X).hom := by
  let u := Functor.LaxMonoidal.ε T.toFunctor ≫ T.toFunctor.map η[Rep.FinDim.funAlgebra k G]
  have hu : η[T.algebra] = u.f := by
    change Functor.LaxMonoidal.ε (T.toFunctor ⋙ Center.forget D) ≫
      (T.toFunctor ⋙ Center.forget D).map η[Rep.FinDim.funAlgebra k G] = _
    simp only [Functor.LaxMonoidal.comp_ε, Center.forget_ε, Functor.comp_map,
      Center.forget_map, Center.comp_f, u]
    erw [Category.id_comp]
    rfl
  have hc : η[T.algebra] ▷ M.X ≫ ((T.toFunctor.obj (Rep.FinDim.funAlgebra k G)).2.β M.X).hom =
      ((λ_ M.X).hom ≫ (ρ_ M.X).inv) ≫ M.X ◁ η[T.algebra] := by
    rw [hu]; exact u.comm M.X
  have h := unit_braiding_inv _ _ hc
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ ModObj.smul (M := T.algebra) (X := M.X)) h).trans ?_)
  have h1 : η[T.algebra] ▷ M.X ≫ ModObj.smul (M := T.algebra) (X := M.X) = (λ_ M.X).hom :=
    ModObj.one_smul (M := T.algebra) M.X
  simp only [Category.assoc, h1, Iso.inv_hom_id, Category.comp_id]

/-- For `G` trivial the forgetful functor from the fiber category `D_G` to `D` is an equivalence.
Catalogue: qt-def-de-equivariantization-fiber-category-of-a-tensor-category-ov. -/
theorem CentralFunctor.forget_isEquivalence_of_subsingleton [Subsingleton G] :
    (Mod.forget (D := D) (A := T.algebra)).IsEquivalence :=
  have : IsIso η[T.algebra] :=
    inferInstanceAs (IsIso (Functor.LaxMonoidal.ε (T.toFunctor ⋙ Center.forget D) ≫
      (T.toFunctor ⋙ Center.forget D).map η[Rep.FinDim.funAlgebra k G]))
  forget_isEquivalence_of_isIso T.algebra

/-- A morphism out of the free module `A ⊗ X` is determined by its restriction along
`X ≅ 𝟙 ⊗ X → A ⊗ X`: `f = (A ◁ f|_X) ≫ γ`.
Catalogue: qt-con-free-a-module-tensor-functor-free-d-d-g. -/
theorem free_hom_eq (X : D) (M : T.DeEquivariantization) (f : T.free.obj X ⟶ M) :
    f.hom = T.algebra ◁ ((λ_ X).inv ≫ η[T.algebra] ▷ X ≫ f.hom) ≫
      ModObj.smul (M := T.algebra) (X := M.X) := by
  have key : ∀ g : T.algebra ⊗ X ⟶ M.X,
      ((α_ T.algebra T.algebra X).inv ≫ μ[T.algebra] ▷ X) ≫ g =
        T.algebra ◁ g ≫ ModObj.smul (M := T.algebra) (X := M.X) →
      g = T.algebra ◁ ((λ_ X).inv ≫ η[T.algebra] ▷ X ≫ g) ≫
        ModObj.smul (M := T.algebra) (X := M.X) := by
    intro g h
    rw [Category.assoc] at h
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← h, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, MonObj.mul_one]
    have e : T.algebra ◁ (λ_ X).inv ≫ (α_ T.algebra (𝟙_ D) X).inv ≫
        (ρ_ T.algebra).hom ▷ X ≫ g = g := by monoidal
    exact e.symm
  exact key f.hom f.isModHom.smul_hom

/-- `Free ⊣ forget`: `Hom_{D_G}(A ⊗ X, M) ≃ Hom_D(X, M)`, restriction along `X ≅ 𝟙 ⊗ X → A ⊗ X`.
Catalogue: qt-con-free-a-module-tensor-functor-free-d-d-g. -/
theorem nonempty_free_homEquiv (X : D) (M : T.DeEquivariantization) :
    Nonempty ((T.free.obj X ⟶ M) ≃ (X ⟶ M.X)) :=
  ⟨{ toFun f := (λ_ X).inv ≫ η[T.algebra] ▷ X ≫ f.hom
     invFun h := Mod.Hom.mk' (M := T.free.obj X) (N := M) (T.algebra ◁ h ≫ W.act T.algebra M)
       (W.extend_comm T.algebra (Mod.mk (A := 𝟙_ D) X) M h)
     left_inv f := Mod.hom_ext _ _ (free_hom_eq T X M f).symm
     right_inv h := W.restrict_extend T.algebra (Mod.mk (A := 𝟙_ D) X) M h }⟩

end Over

section Dim

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (E : Type u₂) [Category.{v₂} E] [Preadditive E] [Linear k E] [MonoidalCategory E]

/-- `FPdim_E(E) = 1` when `FPdim(E) ≠ 0`.
Catalogue: qt-not-relative-dimension-of-a-fusion-category-over-a-symmetric-fus. -/
theorem relFrobeniusPerronDimCat_self (h : frobeniusPerronDimCat k E ≠ 0) :
    MonoidalCategory.relFrobeniusPerronDimCat k E E = 1 :=
  div_self h

/-- `FPdim_E(C) · FPdim(E) = FPdim(C)` when `FPdim(E) ≠ 0`.
Catalogue: qt-not-relative-dimension-of-a-fusion-category-over-a-symmetric-fus. -/
theorem relFrobeniusPerronDimCat_mul (h : frobeniusPerronDimCat k E ≠ 0) :
    MonoidalCategory.relFrobeniusPerronDimCat k C E * frobeniusPerronDimCat k E =
      frobeniusPerronDimCat k C :=
  div_mul_cancel₀ _ h

variable [MonoidalPreadditive C] [MonoidalLinear k C] [LeftRigidCategory C]
  [MonoidalPreadditive E] [MonoidalLinear k E] [LeftRigidCategory E]
  {pivC : ∀ X : C, X ≅ (ᘁ(ᘁX : C) : C)} {pivE : ∀ X : E, X ≅ (ᘁ(ᘁX : E) : E)}

end Dim

section Scalar

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Extension of scalars along the unit `η : 𝟙 ⟶ B` sends `M` to `B ⊗ M` (up to isomorphism).
Catalogue: qt-con-canonical-g-equivariant-tensor-functor-d-f-vec-d-e-vec. -/
theorem ScalarExtension.nonempty_obj_X_iso_unit (B : C) [MonObj B] (Ψ : ScalarExtension C η[B])
    (M : Mod C (𝟙_ C)) : Nonempty ((Ψ.functor.obj M).X ≅ B ⊗ M.X) :=
  let Ψ₀ : ScalarExtension C η[B] := ⟨W.freeFunctor B, W.freeAdj B⟩
  ⟨(Mod.forget _).mapIso ((Ψ.adj.leftAdjointUniq Ψ₀.adj).app M)⟩

end Scalar

/-- Extension of scalars along the right translation `r_g : Fun(G) ⟶ Fun(G)` (a non-unit algebra
automorphism) keeps the underlying object: `Ψ(M) ≅ M` in `D`, `Fun(G)` acting through `r_g⁻¹`.
Catalogue: qt-con-canonical-g-equivariant-tensor-functor-d-f-vec-d-e-vec. -/
theorem ScalarExtension.nonempty_obj_X_iso_rightTranslation {D : Type u₁}
    [Category.{v₁} D] [MonoidalLeftAction (Rep.FinDim k G) D] (g : G)
    (Ψ : ScalarExtension D (Rep.FinDim.rightTranslation k G g))
    (M : DeEquivariantization k G D) : Nonempty ((Ψ.functor.obj M).X ≅ M.X) := by
  let Ψ₀ : ScalarExtension D (Rep.FinDim.rightTranslation k G g) :=
    ⟨(DeEquivariantization.translateEquivalence D g).functor,
      (DeEquivariantization.translateEquivalence D g).toAdjunction⟩
  let e := (Mod.forget _).mapIso ((Ψ.adj.leftAdjointUniq Ψ₀.adj).app M)
  exact ⟨e⟩

/-- The action of `G` on `D_G` sends `g` to `T_g = Res_{r_g⁻¹}`: its functor at `g` is restriction
of scalars along the right translation `r_{g⁻¹}` of `Fun(G)`.
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
theorem deEquivariantization_action_functor_obj {D : Type u₁} [Category.{v₁} D]
    [MonoidalLeftAction (Rep.FinDim k G) D] (g : G) :
    MonoidalOpposite.unmop ((DeEquivariantization.action D).functor.obj ⟨g⟩).of.obj =
      Mod.comap (D := D) (Rep.FinDim.rightTranslation k G g⁻¹) :=
  rfl

/-- The multiplication `T_g ∘ T_h ≅ T_{gh}` of the action of `G` on `D_G` is the identity on the
underlying object of every module.
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
theorem deEquivariantization_action_μ_app_hom {D : Type u₁} [Category.{v₁} D]
    [MonoidalLeftAction (Rep.FinDim k G) D] (g h : G) (M : DeEquivariantization k G D) :
    ((Functor.LaxMonoidal.μ (DeEquivariantization.action D).functor ⟨g⟩ ⟨h⟩).iso.hom.hom.unmop.app
      M).hom = 𝟙 M.X :=
  rfl

/-- For `g ≠ 1` and `Rep(G)` acting on itself, the action of `g` on `D_G` moves the regular
module `Fun(G)`: `T_g(Fun(G))` is acted on by `μ ∘ (r_{g⁻¹} ⊗ 1)`, which is not `μ` (restrict it
along `Fun(G) ≅ Fun(G) ⊗ 𝟙 → Fun(G) ⊗ Fun(G)` to get `r_{g⁻¹} ≠ 𝟙`).
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
theorem deEquivariantization_action_regular_smul_ne {g : G} (hg : g ≠ 1) :
    ModObj.smul (M := Rep.FinDim.funAlgebra k G) (X := Rep.FinDim.funAlgebra k G)
        (self := ((MonoidalOpposite.unmop ((DeEquivariantization.action
          (Rep.FinDim k G)).functor.obj ⟨g⟩).of.obj).obj
            (Mod.regular (Rep.FinDim.funAlgebra k G))).mod) ≠
      ModObj.smul (self := (Mod.regular (Rep.FinDim.funAlgebra k G)).mod) := by
  intro h
  have h' : Rep.FinDim.rightTranslation k G g⁻¹ ▷ Rep.FinDim.funAlgebra k G ≫
      μ[Rep.FinDim.funAlgebra k G] = μ[Rep.FinDim.funAlgebra k G] := h
  apply rightTranslation_ne_id k G (inv_ne_one.mpr hg)
  have e := congrArg (fun f => (ρ_ (Rep.FinDim.funAlgebra k G)).inv ≫
    Rep.FinDim.funAlgebra k G ◁ η[Rep.FinDim.funAlgebra k G] ≫ f) h'
  rw [whisker_exchange_assoc, MonObj.mul_one, ← rightUnitor_inv_naturality_assoc,
    Iso.inv_hom_id, Category.comp_id] at e
  exact e

section Translate

variable {k G} (D : Type u₁) [Category.{v₁} D] [MonoidalLeftAction (Rep.FinDim k G) D]

/-- The autoequivalence `T_g` of `D_G` keeps the underlying object of a module. -/
theorem translate_obj_X (g : G) (M : DeEquivariantization k G D) :
    ((MonoidalOpposite.unmop (DeEquivariantization.translate D g).of.obj).obj M).X = M.X :=
  rfl

/-- On the module `T_g M` the algebra `Fun(G)` acts through the right translation by `g⁻¹`
followed by its action on `M`. -/
theorem translate_obj_smul (g : G) (M : DeEquivariantization k G D) :
    ModObj.smul (M := Rep.FinDim.funAlgebra k G) (X := M.X)
        (self := ((MonoidalOpposite.unmop (DeEquivariantization.translate D g).of.obj).obj
          M).mod) =
      Rep.FinDim.rightTranslation k G g⁻¹ ⊵ₗ M.X ≫ ModObj.smul (self := M.mod) :=
  rfl

/-- The autoequivalence `T_g` of `D_G` does not change the underlying morphism of a morphism of
modules. -/
theorem translate_map_hom (g : G) {M N : DeEquivariantization k G D} (f : M ⟶ N) :
    ((MonoidalOpposite.unmop (DeEquivariantization.translate D g).of.obj).map f).hom = f.hom :=
  rfl

/-- The isomorphism `T_1 ≅ 𝟭` of `translateOneIso` is the identity on the underlying object of
every module, in both directions. -/
theorem translateOneIso_app_hom (M : DeEquivariantization k G D) :
    ((DeEquivariantization.translateOneIso D).hom.app M).hom = 𝟙 M.X ∧
      ((DeEquivariantization.translateOneIso D).inv.app M).hom = 𝟙 M.X :=
  ⟨rfl, rfl⟩

/-- The isomorphism `T_g ∘ T_h ≅ T_{gh}` of `translateMulIso` is the identity on the underlying
object of every module, in both directions. -/
theorem translateMulIso_app_hom (g h : G) (M : DeEquivariantization k G D) :
    ((DeEquivariantization.translateMulIso D g h).hom.app M).hom = 𝟙 M.X ∧
      ((DeEquivariantization.translateMulIso D g h).inv.app M).hom = 𝟙 M.X :=
  ⟨rfl, rfl⟩

/-- Left unit law of the action of `G` on `D_G`: `T_1 ∘ T_g ≅ T_{1g}` is `T_1 ≅ 𝟭` evaluated at
the modules `T_g M`. -/
theorem translateMulIso_one_left (g : G) (M : DeEquivariantization k G D) :
    ((DeEquivariantization.translateMulIso D 1 g).hom.app M).hom =
      ((DeEquivariantization.translateOneIso D).hom.app
        ((Mod.comap (Rep.FinDim.rightTranslation k G g⁻¹)).obj M)).hom :=
  rfl

/-- Right unit law of the action of `G` on `D_G`: `T_g ∘ T_1 ≅ T_{g1}` is `T_g` applied to
`T_1 ≅ 𝟭`. -/
theorem translateMulIso_one_right (g : G) (M : DeEquivariantization k G D) :
    ((DeEquivariantization.translateMulIso D g 1).hom.app M).hom =
      ((MonoidalOpposite.unmop (DeEquivariantization.translate D g).of.obj).map
        ((DeEquivariantization.translateOneIso D).hom.app M)).hom :=
  rfl

/-- The unit of the monoidal functor `g ↦ T_g` is the inverse of `T_1 ≅ 𝟭`. -/
theorem action_ε_app_hom (M : DeEquivariantization k G D) :
    ((Functor.LaxMonoidal.ε (DeEquivariantization.action D).functor).iso.hom.hom.unmop.app M).hom =
      ((DeEquivariantization.translateOneIso D).inv.app M).hom :=
  rfl

/-- An isomorphism of the underlying functors gives an isomorphism of
autoequivalences. -/
def autIso {E : Type u₂} [Category.{v₂} E] {X Y : Autoequivalences E}
    (e : MonoidalOpposite.unmop X.of.obj ≅ MonoidalOpposite.unmop Y.of.obj) : X ≅ Y :=
  Core.isoMk (ObjectProperty.isoMk _ ((mopFunctor _).mapIso e))

/-- The translation by the unit of `G` is isomorphic to the unit of the monoidal category of
autoequivalences of `D_G`, the identity functor. -/
theorem nonempty_translate_one_iso :
    Nonempty (DeEquivariantization.translate (k := k) D (1 : G) ≅
      𝟙_ (Autoequivalences (DeEquivariantization k G D))) :=
  ⟨autIso (DeEquivariantization.translateOneIso D)⟩

/-- The translations compose as the elements of `G` multiply: `T_g ⊗ T_h ≅ T_{gh}` in the
monoidal category of autoequivalences of `D_G`, whose tensor product is the composition
`T_g ∘ T_h`. -/
theorem nonempty_translate_mul_iso (g h : G) :
    Nonempty (DeEquivariantization.translate (k := k) D g ⊗
        DeEquivariantization.translate D h ≅ DeEquivariantization.translate D (g * h)) :=
  ⟨autIso (DeEquivariantization.translateMulIso D g h)⟩

/-- The tensor product of two translations is the composite functor `T_g ∘ T_h`: first `T_h`,
then `T_g`, so that `Fun(G)` acts on the result through `r_{h⁻¹} ∘ r_{g⁻¹}`. -/
theorem translate_tensor_obj_smul (g h : G) (M : DeEquivariantization k G D) :
    ModObj.smul (M := Rep.FinDim.funAlgebra k G) (X := M.X)
        (self := ((MonoidalOpposite.unmop (DeEquivariantization.translate (k := k) D g ⊗
          DeEquivariantization.translate D h).of.obj).obj M).mod) =
      Rep.FinDim.rightTranslation k G g⁻¹ ⊵ₗ M.X ≫ Rep.FinDim.rightTranslation k G h⁻¹ ⊵ₗ M.X ≫
        ModObj.smul (self := M.mod) :=
  rfl

end Translate

section Regular

/-- `r_{g⁻¹}` followed by `r_g` is the identity of `Fun(G)`. -/
theorem rightTranslation_inv_comp (g : G) :
    Rep.FinDim.rightTranslation k G g⁻¹ ≫ Rep.FinDim.rightTranslation k G g = 𝟙 _ := by
  have h := (Rep.FinDim.rightTranslationHom k G).map_mul g g⁻¹
  rw [mul_inv_cancel, map_one] at h
  exact h.symm

/-- `r_g` followed by `r_{g⁻¹}` is the identity of `Fun(G)`. -/
theorem rightTranslation_comp_inv (g : G) :
    Rep.FinDim.rightTranslation k G g ≫ Rep.FinDim.rightTranslation k G g⁻¹ = 𝟙 _ := by
  have h := (Rep.FinDim.rightTranslationHom k G).map_mul g⁻¹ g
  rw [inv_mul_cancel, map_one] at h
  exact h.symm

/-- For `Rep(G)` acting on itself, the translation `T_g` sends the regular module `Fun(G)` to
an isomorphic module: the right translation `r_g` is an isomorphism of modules from
`T_g(Fun(G))`, on which `a` acts as the multiplication by `r_{g⁻¹}(a)`, to `Fun(G)`. -/
theorem nonempty_translate_regular_iso (g : G) :
    Nonempty ((MonoidalOpposite.unmop
        (DeEquivariantization.translate (Rep.FinDim k G) g).of.obj).obj
          (Mod.regular (Rep.FinDim.funAlgebra k G)) ≅
      Mod.regular (Rep.FinDim.funAlgebra k G)) := by
  have key : ∀ a b : G, Rep.FinDim.rightTranslation k G a ≫ Rep.FinDim.rightTranslation k G b
      = 𝟙 _ → (Rep.FinDim.rightTranslation k G a ▷ Rep.FinDim.funAlgebra k G ≫
        μ[Rep.FinDim.funAlgebra k G]) ≫ Rep.FinDim.rightTranslation k G b =
      Rep.FinDim.funAlgebra k G ◁ Rep.FinDim.rightTranslation k G b ≫
        μ[Rep.FinDim.funAlgebra k G] := fun a b hab => by
    rw [Category.assoc, IsMonHom.mul_hom, whiskerRight_comp_tensorHom_assoc, hab,
      id_tensorHom]
  refine ⟨⟨Mod.Hom.mk' (Rep.FinDim.rightTranslation k G g) ?_,
    Mod.Hom.mk' (Rep.FinDim.rightTranslation k G g⁻¹) ?_, ?_, ?_⟩⟩
  · exact key g⁻¹ g (rightTranslation_inv_comp k G g)
  · change μ[Rep.FinDim.funAlgebra k G] ≫ Rep.FinDim.rightTranslation k G g⁻¹ =
      Rep.FinDim.funAlgebra k G ◁ Rep.FinDim.rightTranslation k G g⁻¹ ≫
        Rep.FinDim.rightTranslation k G g⁻¹ ▷ Rep.FinDim.funAlgebra k G ≫
          μ[Rep.FinDim.funAlgebra k G]
    rw [IsMonHom.mul_hom, tensorHom_def', Category.assoc]
  · exact Mod.hom_ext _ _ (rightTranslation_comp_inv k G g)
  · exact Mod.hom_ext _ _ (rightTranslation_inv_comp k G g)

/-- For `g ≠ 1` and `Rep(G)` acting on itself, the translation `T_g` is not the identity on
objects: on `T_g(Fun(G))` the algebra acts by `μ ∘ (r_{g⁻¹} ⊗ 1)`, which is not the
multiplication `μ` by which it acts on the regular module. -/
theorem translate_regular_smul_ne {g : G} (hg : g ≠ 1) :
    ModObj.smul (M := Rep.FinDim.funAlgebra k G) (X := Rep.FinDim.funAlgebra k G)
        (self := ((MonoidalOpposite.unmop (DeEquivariantization.translate
          (Rep.FinDim k G) g).of.obj).obj (Mod.regular (Rep.FinDim.funAlgebra k G))).mod) ≠
      ModObj.smul (self := (Mod.regular (Rep.FinDim.funAlgebra k G)).mod) :=
  deEquivariantization_action_regular_smul_ne k G hg

/-- Test for `DeEquivariantization.translate` over `ℚ` and `ℤ/3 = {1, g, g²}`, `g = ofAdd 1`,
for `Rep(ℤ/3)` acting on itself: on `T_g(Fun(G))` the function `δ_{g²}` acts on the constant
function `1` as `r_{g⁻¹} δ_{g²} = (x ↦ δ_{g²}(x g⁻¹))`, whose value at `1` is
`δ_{g²}(g⁻¹) = δ_{g²}(g²) = 1`.  The identity functor gives `δ_{g²}(1) = 0` there, and the
restriction along `r_g` gives `δ_{g²}(g) = 0`. -/
theorem translate_regular_smul_three :
    (ModObj.smul (M := Rep.FinDim.funAlgebra ℚ (Multiplicative (ZMod 3)))
        (X := Rep.FinDim.funAlgebra ℚ (Multiplicative (ZMod 3)))
        (self := ((MonoidalOpposite.unmop (DeEquivariantization.translate
          (Rep.FinDim ℚ (Multiplicative (ZMod 3))) (Multiplicative.ofAdd 1)).of.obj).obj
            (Mod.regular (Rep.FinDim.funAlgebra ℚ (Multiplicative (ZMod 3))))).mod)).hom.hom
      ((Pi.single (Multiplicative.ofAdd 2) 1 : Multiplicative (ZMod 3) → ℚ) ⊗ₜ[ℚ]
        (1 : Multiplicative (ZMod 3) → ℚ)) 1 = 1 := by
  change ((Rep.FinDim.rightTranslation ℚ (Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1)⁻¹ ▷
      Rep.FinDim.funAlgebra ℚ (Multiplicative (ZMod 3)) ≫
        μ[Rep.FinDim.funAlgebra ℚ (Multiplicative (ZMod 3))]).hom.hom)
      ((Pi.single (Multiplicative.ofAdd 2) 1 : Multiplicative (ZMod 3) → ℚ) ⊗ₜ[ℚ]
        (1 : Multiplicative (ZMod 3) → ℚ)) 1 = 1
  have e : ((Multiplicative.ofAdd 1)⁻¹ : Multiplicative (ZMod 3)) = Multiplicative.ofAdd 2 := rfl
  simp only [ObjectProperty.tensorObj_obj, Rep.tensor_V, Rep.tensor_ρ, Rep.FinDim.rightTranslation,
    Rep.funAlgebraRightTranslation, ObjectProperty.whiskerRight_def, ObjectProperty.homMk_hom,
    MonObj.mul, ObjectProperty.ι_obj, ObjectProperty.ι_δ, Category.id_comp,
    ObjectProperty.FullSubcategory.comp_hom, Rep.hom_comp, ConcreteCategory.hom_ofHom,
    Rep.hom_whiskerRight, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.rTensor_apply, Representation.IntertwiningMap.coe_mk,
    LinearMap.mul'_apply, Pi.mul_apply, LinearMap.funLeft_apply, _root_.one_mul, Pi.one_apply,
    _root_.mul_one]
  rw [e, Pi.single_eq_same]

/-- An endomorphism `f` of the algebra `Fun(G)` is recovered from the action
`μ ∘ (f ⊗ 1)` on the regular module restricted along `f`. -/
theorem eq_of_whiskerRight_comp_mul_eq
    {f f' : Rep.FinDim.funAlgebra k G ⟶ Rep.FinDim.funAlgebra k G}
    (h : f ▷ Rep.FinDim.funAlgebra k G ≫ μ[Rep.FinDim.funAlgebra k G] =
      f' ▷ Rep.FinDim.funAlgebra k G ≫ μ[Rep.FinDim.funAlgebra k G]) : f = f' := by
  have e := congrArg (fun f => (ρ_ (Rep.FinDim.funAlgebra k G)).inv ≫
    Rep.FinDim.funAlgebra k G ◁ η[Rep.FinDim.funAlgebra k G] ≫ f) h
  beta_reduce at e
  rw [whisker_exchange_assoc, MonObj.mul_one, ← rightUnitor_inv_naturality_assoc,
    Iso.inv_hom_id, Category.comp_id, whisker_exchange_assoc, MonObj.mul_one,
    ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id] at e
  exact e

/-- The right translations `r_g` of `Fun(G)` are pairwise different. -/
theorem rightTranslation_injective :
    Function.Injective (Rep.FinDim.rightTranslation k G) := by
  intro a b hab
  by_contra hne
  apply rightTranslation_ne_id k G (g := a * b⁻¹) (fun h => hne (mul_inv_eq_one.mp h))
  have h := (Rep.FinDim.rightTranslationHom k G).map_mul a b⁻¹
  have h' := (Rep.FinDim.rightTranslationHom k G).map_mul b b⁻¹
  rw [mul_inv_cancel, map_one] at h'
  change Rep.FinDim.rightTranslation k G (a * b⁻¹) = _ at h
  rw [h]
  change Rep.FinDim.rightTranslationHom k G a * _ = _
  rw [show Rep.FinDim.rightTranslationHom k G a = Rep.FinDim.rightTranslationHom k G b from hab]
  exact h'.symm

/-- For `g ≠ 1` and `Rep(G)` acting on itself, no isomorphism from the translation `T_g` to the
identity functor of `D_G` is the identity on underlying objects: the isomorphism of
`translateOneIso` exists for the unit of `G` only. -/
theorem not_exists_translate_iso_id {g : G} (hg : g ≠ 1) :
    ¬ ∃ e : Mod.comap (D := Rep.FinDim k G) (Rep.FinDim.rightTranslation k G g⁻¹) ≅ 𝟭 _,
      ∀ M, (e.hom.app M).hom = 𝟙 M.X := by
  rintro ⟨e, he⟩
  have h : (Rep.FinDim.rightTranslation k G g⁻¹ ▷ Rep.FinDim.funAlgebra k G ≫
        μ[Rep.FinDim.funAlgebra k G]) ≫ 𝟙 (Rep.FinDim.funAlgebra k G) =
      Rep.FinDim.funAlgebra k G ◁ 𝟙 (Rep.FinDim.funAlgebra k G) ≫
        μ[Rep.FinDim.funAlgebra k G] := by
    have h0 := IsModHom.smul_hom (A := Rep.FinDim.funAlgebra k G)
      (f := (e.hom.app (Mod.regular (Rep.FinDim.funAlgebra k G))).hom)
    rw [he] at h0
    exact h0
  rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  exact translate_regular_smul_ne k G hg h

/-- The order of the two translations in `translateMulIso` matters: for `Rep(G)` acting on
itself and two elements `g`, `h` of `G` that do not commute, no isomorphism from `T_h ∘ T_g` to
`T_{gh}` is the identity on underlying objects. -/
theorem not_exists_translate_comp_iso_of_mul_ne {g h : G} (hgh : g * h ≠ h * g) :
    ¬ ∃ e : Mod.comap (D := Rep.FinDim k G) (Rep.FinDim.rightTranslation k G g⁻¹) ⋙
          Mod.comap (Rep.FinDim.rightTranslation k G h⁻¹) ≅
        Mod.comap (Rep.FinDim.rightTranslation k G (g * h)⁻¹),
      ∀ M, (e.hom.app M).hom = 𝟙 M.X := by
  rintro ⟨e, he⟩
  have h1 : (Rep.FinDim.rightTranslation k G h⁻¹ ▷ Rep.FinDim.funAlgebra k G ≫
        Rep.FinDim.rightTranslation k G g⁻¹ ▷ Rep.FinDim.funAlgebra k G ≫
          μ[Rep.FinDim.funAlgebra k G]) ≫ 𝟙 (Rep.FinDim.funAlgebra k G) =
      Rep.FinDim.funAlgebra k G ◁ 𝟙 (Rep.FinDim.funAlgebra k G) ≫
        Rep.FinDim.rightTranslation k G (g * h)⁻¹ ▷ Rep.FinDim.funAlgebra k G ≫
          μ[Rep.FinDim.funAlgebra k G] := by
    have h0 := IsModHom.smul_hom (A := Rep.FinDim.funAlgebra k G)
      (f := (e.hom.app (Mod.regular (Rep.FinDim.funAlgebra k G))).hom)
    rw [he] at h0
    exact h0
  rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp] at h1
  have h2 : (Rep.FinDim.rightTranslation k G h⁻¹ ≫ Rep.FinDim.rightTranslation k G g⁻¹) ▷
        Rep.FinDim.funAlgebra k G ≫ μ[Rep.FinDim.funAlgebra k G] =
      Rep.FinDim.rightTranslation k G (g * h)⁻¹ ▷ Rep.FinDim.funAlgebra k G ≫
        μ[Rep.FinDim.funAlgebra k G] := by
    rw [comp_whiskerRight, Category.assoc]
    exact h1
  have h3 := eq_of_whiskerRight_comp_mul_eq k G h2
  have h4 : Rep.FinDim.rightTranslation k G h⁻¹ ≫ Rep.FinDim.rightTranslation k G g⁻¹ =
      Rep.FinDim.rightTranslation k G (g⁻¹ * h⁻¹) :=
    ((Rep.FinDim.rightTranslationHom k G).map_mul g⁻¹ h⁻¹).symm
  rw [h4] at h3
  have h5 := rightTranslation_injective k G h3
  have h6 := congrArg Inv.inv h5
  rw [mul_inv_rev, inv_inv, inv_inv, inv_inv] at h6
  exact hgh h6.symm

/-- Two elements of the symmetric group on three letters that do not commute, so that the
order of the translations matters there: over `ℚ`, for `Rep(S₃)` acting on itself, no
isomorphism from `T_h ∘ T_g` to `T_{gh}` is the identity on underlying objects for the two
transpositions `g = (0 1)` and `h = (1 2)`. -/
theorem not_exists_translate_comp_iso_perm_three :
    ¬ ∃ e : Mod.comap (D := Rep.FinDim ℚ (Equiv.Perm (Fin 3)))
            (Rep.FinDim.rightTranslation ℚ (Equiv.Perm (Fin 3)) (Equiv.swap 0 1)⁻¹) ⋙
          Mod.comap (Rep.FinDim.rightTranslation ℚ (Equiv.Perm (Fin 3)) (Equiv.swap 1 2)⁻¹) ≅
        Mod.comap (Rep.FinDim.rightTranslation ℚ (Equiv.Perm (Fin 3))
          (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹),
      ∀ M, (e.hom.app M).hom = 𝟙 M.X :=
  not_exists_translate_comp_iso_of_mul_ne ℚ (Equiv.Perm (Fin 3)) (by decide)

end Regular

open scoped MonoidalClosed in
/-- `D_plain` of `Rep k G` has morphisms that are not `G`-maps: over `𝔽₂`, for `G = ℤ/2`, the
projection `f ↦ f(1) δ_1` of `Fun(ℤ/2)` is a morphism of `D_plain`, but it does not commute with
the translation by the generator `g` (it kills `δ_g`, not `δ_1`). Catches a `D_plain` whose
morphisms are the `G`-invariant ones (the underlying category `D` of `D̄`), which agrees with the
right one only for `G` trivial.
Catalogue: qt-con-karoubi-envelope-idempotent-completion. -/
theorem exists_forgetGAction_hom_not_equivariant :
    ∃ f : (ForgetEnrichment.of (ModuleCat.{0} (ZMod 2)) ((Rep.regularAlgebra (ZMod 2) G₂).X) :
        EnrichedOrdinaryCategory.ForgetGAction (ZMod 2) G₂ (Rep (ZMod 2) G₂)) ⟶
          ForgetEnrichment.of (ModuleCat.{0} (ZMod 2)) ((Rep.regularAlgebra (ZMod 2) G₂).X),
      forgetGActionHomEquiv (ZMod 2) G₂ ((Rep.regularAlgebra (ZMod 2) G₂).X) ((Rep.regularAlgebra (ZMod 2) G₂).X)
          f ∘ₗ ((Rep.regularAlgebra (ZMod 2) G₂).X).ρ (Multiplicative.ofAdd 1) ≠
        ((Rep.regularAlgebra (ZMod 2) G₂).X).ρ (Multiplicative.ofAdd 1) ∘ₗ
          forgetGActionHomEquiv (ZMod 2) G₂ ((Rep.regularAlgebra (ZMod 2) G₂).X)
            ((Rep.regularAlgebra (ZMod 2) G₂).X) f := by
  classical
  let g : G₂ := Multiplicative.ofAdd 1
  have hg : g ≠ 1 := by decide
  let φ : (G₂ → ZMod 2) →ₗ[ZMod 2] (G₂ → ZMod 2) :=
    (LinearMap.proj (R := ZMod 2) (φ := fun _ : G₂ => ZMod 2) 1).smulRight (Pi.single 1 1)
  refine ⟨(forgetGActionHomEquiv (ZMod 2) G₂ _ _).symm φ, fun h => ?_⟩
  rw [Equiv.apply_symm_apply] at h
  have := congrArg (fun l : (G₂ → ZMod 2) →ₗ[ZMod 2] (G₂ → ZMod 2) => l (Pi.single 1 1) g) h
  simp [φ, g, Rep.regularAlgebra, TannakaDuality.FiniteGroup.leftRegular_apply, hg] at this

namespace Prep

section Extension

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {A B : C} [MonObj A] [MonObj B] (f : A ⟶ B)

omit [MonObj A] in
/-- Associativity of `B` acting on the right of `B` through `f`. -/
theorem mul_f_assoc :
    μ[B] ▷ A ≫ B ◁ f ≫ μ[B] = (α_ B B A).hom ≫ B ◁ (B ◁ f ≫ μ[B]) ≫ μ[B] := by
  rw [← whisker_exchange_assoc, MonObj.mul_assoc, associator_naturality_right_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc]

omit [MonObj A] in
/-- `1 · f(a) = f(a)`. -/
theorem unit_f : (λ_ A).inv ≫ η[B] ▷ A ≫ B ◁ f ≫ μ[B] = f := by
  rw [← whisker_exchange_assoc, MonObj.one_mul]
  simp

omit [MonObj A] in
/-- `f(a) · 1 = f(a)`. -/
theorem f_unit : (ρ_ A).inv ≫ A ◁ η[B] ≫ f ▷ B ≫ μ[B] = f := by
  rw [whisker_exchange_assoc, MonObj.mul_one]
  simp

variable [IsMonHom f] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)]

/-- `B ◁ γ_M`, one of the two actions of `A` on `B ⊗ M`. -/
def extLeft (B : C) (M : Mod C A) : B ⊗ (A ⊗ M.X) ⟶ B ⊗ M.X := B ◁ W.act A M

/-- `A` acting on `B ⊗ M` from the right of `B`, through `f`. -/
def extRight (M : Mod C A) : B ⊗ (A ⊗ M.X) ⟶ B ⊗ M.X :=
  (α_ B A M.X).inv ≫ (B ◁ f ≫ μ[B]) ▷ M.X

/-- `B ⊗_A M`, the coequalizer of the two actions. -/
def extObj (M : Mod C A) : C := coequalizer (extLeft B M) (extRight f M)

/-- The projection `B ⊗ M → B ⊗_A M`. -/
def extπ (M : Mod C A) : B ⊗ M.X ⟶ extObj f M := coequalizer.π _ _

omit [IsMonHom f] [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)] in
/-- The coequalizer condition of `extπ`. -/
@[reassoc]
theorem extπ_condition (M : Mod C A) :
    B ◁ W.act A M ≫ extπ f M =
      (α_ B A M.X).inv ≫ (B ◁ f) ▷ M.X ≫ μ[B] ▷ M.X ≫ extπ f M := by
  have := coequalizer.condition (extLeft B M) (extRight f M)
  simp only [extLeft, extRight, comp_whiskerRight, Category.assoc] at this
  exact this

/-- `X ◁ π` is again a coequalizer. -/
def extIsColimit (X : C) (M : Mod C A) :=
  isColimitOfHasCoequalizerOfPreservesColimit (tensorLeft X) (extLeft B M) (extRight f M)

omit [IsMonHom f] in
/-- Morphisms out of `X ⊗ (B ⊗_A M)` are determined on `X ⊗ B ⊗ M`. -/
theorem ext_hom_ext (X : C) (M : Mod C A) {Z : C} {a b : X ⊗ extObj f M ⟶ Z}
    (h : X ◁ extπ f M ≫ a = X ◁ extπ f M ≫ b) : a = b :=
  Cofork.IsColimit.hom_ext (extIsColimit f X M) h

omit [IsMonHom f] [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)] in
/-- Morphisms out of `B ⊗_A M` are determined on `B ⊗ M`. -/
theorem extπ_hom_ext (M : Mod C A) {Z : C} {a b : extObj f M ⟶ Z}
    (h : extπ f M ≫ a = extπ f M ≫ b) : a = b :=
  coequalizer.hom_ext h

/-- The action of `B` on `B ⊗_A M`. -/
def extAct (M : Mod C A) : B ⊗ extObj f M ⟶ extObj f M :=
  Cofork.IsColimit.desc (extIsColimit f B M) ((α_ B B M.X).inv ≫ μ[B] ▷ M.X ≫ extπ f M) (by
    change B ◁ B ◁ W.act A M ≫ _ = B ◁ ((α_ B A M.X).inv ≫ (B ◁ f ≫ μ[B]) ▷ M.X) ≫ _
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, extπ_condition]
    calc _ = (α_ B B (A ⊗ M.X)).inv ≫ (α_ (B ⊗ B) A M.X).inv ≫
          (μ[B] ▷ A ≫ B ◁ f ≫ μ[B]) ▷ M.X ≫ extπ f M := by monoidal
      _ = _ := by rw [mul_f_assoc]; monoidal)

omit [IsMonHom f] in
/-- `extAct` on the image of `B ⊗ B ⊗ M`. -/
@[reassoc]
theorem extπ_act (M : Mod C A) :
    B ◁ extπ f M ≫ extAct f M = (α_ B B M.X).inv ≫ μ[B] ▷ M.X ≫ extπ f M :=
  Cofork.IsColimit.π_desc' (extIsColimit f B M) _ _

/-- `B ⊗_A M` is a `B`-module. -/
abbrev extMod (M : Mod C A) : Mod C B where
  X := extObj f M
  mod :=
    { smul := extAct f M
      one_smul := by
        change η[B] ▷ extObj f M ≫ extAct f M = (λ_ _).hom
        refine ext_hom_ext f (𝟙_ C) M ?_
        rw [whisker_exchange_assoc, extπ_act, leftUnitor_naturality]
        calc _ = (λ_ (B ⊗ M.X)).hom ≫ ((λ_ B).inv ≫ η[B] ▷ B ≫ μ[B]) ▷ M.X ≫ extπ f M := by
              monoidal
          _ = _ := by rw [MonObj.one_mul]; simp
      mul_smul := by
        change μ[B] ▷ extObj f M ≫ extAct f M =
          (α_ B B _).hom ≫ B ◁ extAct f M ≫ extAct f M
        refine ext_hom_ext f (B ⊗ B) M ?_
        rw [whisker_exchange_assoc, extπ_act, associator_naturality_right_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, extπ_act]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, extπ_act]
        calc _ = (α_ (B ⊗ B) B M.X).inv ≫ (μ[B] ▷ B ≫ μ[B]) ▷ M.X ≫ extπ f M := by
              monoidal
          _ = _ := by simp only [MonObj.mul_assoc]; monoidal }

/-- The unit `M → B ⊗_A M`, `m ↦ 1 ⊗ m`. -/
def extUnit (M : Mod C A) : M.X ⟶ extObj f M := (λ_ M.X).inv ≫ η[B] ▷ M.X ≫ extπ f M

omit [IsMonHom f] in
/-- The unit is `A`-linear, `A` acting on `B ⊗_A M` through `f`. -/
@[reassoc]
theorem extUnit_linear (M : Mod C A) :
    W.act A M ≫ extUnit f M = A ◁ extUnit f M ≫ f ▷ extObj f M ≫ extAct f M := by
  simp only [extUnit, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, extπ_condition,
    whisker_exchange_assoc, extπ_act]
  calc _ = ((λ_ A).inv ≫ η[B] ▷ A ≫ B ◁ f ≫ μ[B]) ▷ M.X ≫ extπ f M := by monoidal
    _ = ((ρ_ A).inv ≫ A ◁ η[B] ≫ f ▷ B ≫ μ[B]) ▷ M.X ≫ extπ f M := by rw [unit_f, f_unit]
    _ = _ := by monoidal

omit [IsMonHom f] in
/-- `B ⊗ M → B ⊗ (B ⊗_A M) → B ⊗_A M` is the projection. -/
@[reassoc]
theorem extUnit_act (M : Mod C A) : B ◁ extUnit f M ≫ extAct f M = extπ f M := by
  simp only [extUnit, MonoidalCategory.whiskerLeft_comp, Category.assoc, extπ_act]
  calc _ = ((ρ_ B).inv ≫ B ◁ η[B] ≫ μ[B]) ▷ M.X ≫ extπ f M := by monoidal
    _ = _ := by rw [MonObj.mul_one]; simp

/-- The descent `B ⊗_A M → N` of `B ⊗ M → B ⊗ N → N`, for `h : M → N` `A`-linear. -/
def extDesc (M : Mod C A) (N : Mod C B) (h : M.X ⟶ N.X)
    (hh : W.act A M ≫ h = A ◁ h ≫ f ▷ N.X ≫ W.act B N) : extObj f M ⟶ N.X :=
  coequalizer.desc (B ◁ h ≫ W.act B N) (by
    change B ◁ W.act A M ≫ _ = ((α_ B A M.X).inv ≫ (B ◁ f ≫ μ[B]) ▷ M.X) ≫ _
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hh]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, W.act_assoc]
    rw [← whisker_exchange_assoc]
    monoidal)

omit [IsMonHom f] [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)] in
/-- `extDesc` on the image of `B ⊗ M`. -/
@[reassoc]
theorem extπ_desc (M : Mod C A) (N : Mod C B) (h : M.X ⟶ N.X)
    (hh : W.act A M ≫ h = A ◁ h ≫ f ▷ N.X ≫ W.act B N) :
    extπ f M ≫ extDesc f M N h hh = B ◁ h ≫ W.act B N :=
  coequalizer.π_desc _ _

/-- Restriction of a `B`-linear `g : B ⊗_A M → N` along the unit. -/
def extHomFwd (M : Mod C A) (N : Mod C B) (g : extObj f M ⟶ N.X)
    (hg : extAct f M ≫ g = B ◁ g ≫ W.act B N) : M ⟶ (Mod.comap (D := C) f).obj N :=
  Mod.Hom.mk' (M := M) (N := (Mod.comap (D := C) f).obj N) (extUnit f M ≫ g) (by
    change W.act A M ≫ extUnit f M ≫ g = A ◁ (extUnit f M ≫ g) ≫ f ▷ N.X ≫ W.act B N
    rw [extUnit_linear_assoc, hg, ← whisker_exchange_assoc]
    simp)

/-- The `B`-linear extension `B ⊗_A M → N` of an `A`-linear `h : M → N`. -/
def extHomInv (M : Mod C A) (N : Mod C B) (h : M.X ⟶ N.X)
    (hh : W.act A M ≫ h = A ◁ h ≫ f ▷ N.X ≫ W.act B N) : extMod f M ⟶ N :=
  Mod.Hom.mk' (M := extMod f M) (N := N) (extDesc f M N h hh) (by
    change extAct f M ≫ _ = B ◁ _ ≫ W.act B N
    refine ext_hom_ext f B M ?_
    rw [extπ_act_assoc, extπ_desc, ← MonoidalCategory.whiskerLeft_comp_assoc, extπ_desc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, W.act_assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc])

omit [IsMonHom f] in
/-- Extending the restriction of `g` gives back `g`. -/
theorem extDesc_unit (M : Mod C A) (N : Mod C B) (g : extObj f M ⟶ N.X)
    (hg : extAct f M ≫ g = B ◁ g ≫ W.act B N) (hh : W.act A M ≫ extUnit f M ≫ g =
      A ◁ (extUnit f M ≫ g) ≫ f ▷ N.X ≫ W.act B N) :
    extDesc f M N (extUnit f M ≫ g) hh = g := by
  refine extπ_hom_ext f M ?_
  rw [extπ_desc, MonoidalCategory.whiskerLeft_comp_assoc, ← hg, extUnit_act_assoc]

omit [IsMonHom f] [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)] in
/-- Restricting the extension of `h` gives back `h`. -/
theorem extUnit_desc (M : Mod C A) (N : Mod C B) (h : M.X ⟶ N.X)
    (hh : W.act A M ≫ h = A ◁ h ≫ f ▷ N.X ≫ W.act B N) :
    extUnit f M ≫ extDesc f M N h hh = h := by
  simp only [extUnit, Category.assoc, extπ_desc]
  rw [← whisker_exchange_assoc, W.act_one]
  simp

/-- `Hom_B(B ⊗_A M, N) ≃ Hom_A(M, N)`. -/
def extHomEquiv (M : Mod C A) (N : Mod C B) :
    (extMod f M ⟶ N) ≃ (M ⟶ (Mod.comap (D := C) f).obj N) where
  toFun g := extHomFwd f M N g.hom g.isModHom.smul_hom
  invFun h := extHomInv f M N h.hom h.isModHom.smul_hom
  left_inv g := Mod.hom_ext _ _ (extDesc_unit f M N g.hom g.isModHom.smul_hom
    (extHomFwd f M N g.hom g.isModHom.smul_hom).isModHom.smul_hom)
  right_inv h := Mod.hom_ext _ _ (extUnit_desc f M N h.hom h.isModHom.smul_hom)

end Extension

section FunVia

variable {Γ Δ : Type u} [Group Γ] [Group Δ] (φ : Γ →* Δ)

/-- `Fun(Δ)` as an object of `Repr(Γ)`, `Γ` acting by left translation through `φ`
(for `φ : Γ → Γ/N` the quotient map, this is `Fun(Γ/N) = Fun(Γ)^N`). -/
abbrev funVia : Rep.{u} k Γ :=
  Rep.of ((TannakaDuality.FiniteGroup.leftRegular (k := k) (G := Δ)).comp φ)

/-- `Fun(Δ)` is an algebra of `Repr(Γ)`: pointwise product and constant unit. -/
instance funViaMonObj : MonObj (funVia k φ) where
  one := Rep.ofHom ⟨Algebra.linearMap k (Δ → k), fun g => by
    ext
    simp only [Representation.trivial, MonoidHom.one_apply, LinearMap.coe_comp,
      Function.comp_apply, Module.End.one_apply, Algebra.linearMap_apply, Pi.algebraMap_apply,
      Algebra.algebraMap_self, map_one, MonoidHom.coe_comp,
      TannakaDuality.FiniteGroup.leftRegular_apply, Pi.one_apply]⟩
  mul := Rep.ofHom ⟨LinearMap.mul' k (Δ → k), fun g => by
    ext x y t
    simp only [Representation.tprod_apply, TensorProduct.AlgebraTensorModule.curry_apply,
      LinearMap.restrictScalars_self, TensorProduct.curry_apply, LinearMap.coe_comp,
      Function.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply, Pi.mul_apply,
      MonoidHom.coe_comp, TannakaDuality.FiniteGroup.leftRegular_apply]⟩
  one_mul := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun x y => ?_))
    funext t
    simp only [Rep.tensorUnit_V, Rep.tensor_V, Rep.tensor_ρ, Rep.tensorUnit_ρ, Rep.hom_comp,
      ConcreteCategory.hom_ofHom, Rep.hom_whiskerRight,
      Representation.IntertwiningMap.comp_toLinearMap,
      Representation.IntertwiningMap.toLinearMap_rTensor, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.rTensor_tmul, Algebra.linearMap_apply, LinearMap.mul'_apply, Pi.mul_apply,
      Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, Rep.hom_hom_leftUnitor,
      Representation.TensorProduct.toLinearMap_lid, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
      Pi.smul_apply, smul_eq_mul]
  mul_one := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun x y => ?_))
    funext t
    simp only [Rep.tensorUnit_V, Rep.tensor_V, Rep.tensor_ρ, Rep.tensorUnit_ρ, Rep.hom_comp,
      ConcreteCategory.hom_ofHom, Rep.hom_whiskerLeft,
      Representation.IntertwiningMap.comp_toLinearMap,
      Representation.IntertwiningMap.toLinearMap_lTensor, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.lTensor_tmul, Algebra.linearMap_apply, LinearMap.mul'_apply, Pi.mul_apply,
      Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, _root_.mul_comm,
      Rep.hom_hom_rightUnitor, Representation.TensorProduct.toLinearMap_rid, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, Pi.smul_apply, smul_eq_mul]
  mul_assoc := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext
      (TensorProduct.ext_threefold fun x y z => ?_))
    funext t
    simp only [Rep.tensor_V, Rep.tensor_ρ, Rep.hom_comp, ConcreteCategory.hom_ofHom,
      Rep.hom_whiskerRight, Representation.IntertwiningMap.comp_toLinearMap,
      Representation.IntertwiningMap.toLinearMap_rTensor, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.rTensor_tmul, LinearMap.mul'_apply, Pi.mul_apply, _root_.mul_assoc,
      Rep.hom_whiskerLeft, Rep.hom_hom_associator,
      Representation.IntertwiningMap.toLinearMap_lTensor,
      Representation.TensorProduct.toLinearMap_assoc, LinearEquiv.coe_coe,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul]

/-- Pullback of functions along `φ`, `Fun(Δ) ⟶ Fun(Γ)`, `x ↦ x ∘ φ`. -/
def funPullback : funVia k φ ⟶ (Rep.regularAlgebra k Γ).X :=
  Rep.ofHom ⟨LinearMap.funLeft k k φ, fun g => by
    ext x t
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.funLeft_apply,
      MonoidHom.coe_comp, TannakaDuality.FiniteGroup.leftRegular_apply, map_mul, map_inv]⟩

/-- The pullback is an algebra map. -/
instance isMonHom_funPullback : IsMonHom (funPullback k φ) where
  one_hom := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun c => ?_))
    funext x
    simp only [Rep.tensorUnit_V, Rep.tensorUnit_ρ, MonObj.one, funPullback, Rep.hom_comp,
      ConcreteCategory.hom_ofHom, Representation.IntertwiningMap.comp_toLinearMap,
      LinearMap.coe_comp, Function.comp_apply, Algebra.linearMap_apply, LinearMap.funLeft_apply,
      Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  mul_hom := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun x y => ?_))
    funext t
    simp only [Rep.tensor_V, Rep.tensor_ρ, MonObj.mul, funPullback, Rep.hom_comp,
      ConcreteCategory.hom_ofHom, Representation.IntertwiningMap.comp_toLinearMap,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.mul'_apply, LinearMap.funLeft_apply,
      Pi.mul_apply, Rep.hom_tensorHom, Representation.IntertwiningMap.toLinearMap_tensor,
      TensorProduct.map_tmul]

end FunVia

/-- The group `ℤ/4`, written multiplicatively. -/
abbrev G₄ : Type := Multiplicative (ZMod 4)

/-- Reduction mod `2`, `ℤ/4 ⟶ ℤ/2 = (ℤ/4)/N` with `N = {0, 2}`. -/
def reduce : G₄ →* G₂ :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (⟨2, rfl⟩ : (2 : ℕ) ∣ 4) (ZMod 2)).toAddMonoidHom

end Prep

namespace Prep

/-- Extension of scalars along an algebra map `f : A ⟶ B`: `M ↦ B ⊗_A M`, the coequalizer of the
two actions of `A` on `B ⊗ M`, left adjoint to restriction.
Catalogue: qt-con-canonical-g-equivariant-tensor-functor-d-f-vec-d-e-vec. -/
def scalarExtension {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : C} [MonObj A]
    [MonObj B] (f : A ⟶ B) [IsMonHom f] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)] :
    ScalarExtension C f where
  functor := Adjunction.leftAdjointOfEquiv (G := Mod.comap (D := C) f) (extHomEquiv f)
    (fun _ _ _ _ _ => Mod.hom_ext _ _ (by exact (Category.assoc _ _ _).symm))
  adj := Adjunction.adjunctionOfEquivLeft _ _

/-- The algebra map `Fun(ℤ/2) ⟶ Fun(ℤ/4)` (pullback along reduction mod `2`) is not an
isomorphism: the indicator of `0 ∈ ℤ/4` is not pulled back from `ℤ/2`.
Catalogue: qt-con-canonical-g-equivariant-tensor-functor-d-f-vec-d-e-vec. -/
theorem funPullback_reduce_not_isIso : ¬ IsIso (funPullback ℚ reduce) := by
  intro h
  obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso (funPullback ℚ reduce)).2
    (Pi.single (1 : G₄) 1 : G₄ → ℚ)
  have h1 := congrFun hx 1
  have h2 := congrFun hx (Multiplicative.ofAdd 2)
  have e : reduce (Multiplicative.ofAdd 2) = 1 := by decide
  simp only [funPullback, ConcreteCategory.hom_ofHom] at h1 h2
  simp [Pi.single_eq_of_ne (show (Multiplicative.ofAdd 2 : G₄) ≠ 1 by decide)] at h1 h2
  exact one_ne_zero (h1.symm.trans h2)

end Prep

end DeEquivariantizationSanity

end CategoryTheory

namespace DeEquivariantizationSanity

open CategoryTheory
attribute [local instance] Rep.regularAlgebraMonObj

/-- DGNO's `Ψ` (Remark 4.33, formula (76)) on `Repr_ℚ(ℤ/4)` acting on itself, along the algebra
inclusion `A_F = Fun(ℤ/4)^N = Fun(ℤ/2) ⊂ A = Fun(ℤ/4)`, `N = {0, 2}`: `Ψ(M) = A ⊗_{A_F} M`, the
coequalizer of the two actions of `A_F` on `A ⊗ M`, left adjoint to restriction. The algebra map
is not an isomorphism (`Prep.funPullback_reduce_not_isIso`).
Catalogue: qt-con-canonical-g-equivariant-tensor-functor-d-f-vec-d-e-vec. -/
def scalarExtension_prepWitness :
    ScalarExtension (Rep ℚ CategoryTheory.DeEquivariantizationSanity.Prep.G₄)
      (CategoryTheory.DeEquivariantizationSanity.Prep.funPullback ℚ
        CategoryTheory.DeEquivariantizationSanity.Prep.reduce) :=
  CategoryTheory.DeEquivariantizationSanity.Prep.scalarExtension _

end DeEquivariantizationSanity

namespace DeEquivariantizationSanity

open CategoryTheory

/-- Test for `Rep.funAlgebraRightTranslation` over `ℚ` and `ℤ/3 = {1, g, g²}`, `g = ofAdd 1`:
`(r_g f)(x) = f(x g)`, so `(r_g δ_{g²})(g) = δ_{g²}(g · g) = δ_{g²}(g²) = 1`. The identity or the
zero map gives `δ_{g²}(g) = 0`, and `r_{g⁻¹}` gives `δ_{g²}(1) = 0`.
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
theorem funAlgebraRightTranslation_apply_three :
    (Rep.funAlgebraRightTranslation ℚ (Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1)).hom
      (Pi.single (Multiplicative.ofAdd 2) 1) (Multiplicative.ofAdd 1) = 1 := by
  have e : (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 : Multiplicative (ZMod 3)) =
      Multiplicative.ofAdd 2 := rfl
  simp only [Rep.funAlgebraRightTranslation, ConcreteCategory.hom_ofHom,
    Representation.IntertwiningMap.coe_mk, LinearMap.funLeft_apply]
  rw [e, Pi.single_eq_same]

/-- Test for `Rep.FinDim.rightTranslation` over `ℚ` and `ℤ/3`, `g = ofAdd 1`: the
endomorphism `r_g` of `Fun(ℤ/3)` in `Rep(ℤ/3)` sends `δ_{g²}` to the function
`x ↦ δ_{g²}(x g)`, whose value at `g` is `δ_{g²}(g²) = 1`. The identity, the zero map and
`r_{g⁻¹}` all give `0` there.
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
theorem finDim_rightTranslation_apply_three :
    (Rep.FinDim.rightTranslation ℚ (Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1)).hom.hom
      (Pi.single (Multiplicative.ofAdd 2) 1) (Multiplicative.ofAdd 1) = 1 := by
  have e : (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 : Multiplicative (ZMod 3)) =
      Multiplicative.ofAdd 2 := rfl
  simp only [Rep.FinDim.rightTranslation, Rep.funAlgebraRightTranslation,
    ObjectProperty.homMk_hom, ConcreteCategory.hom_ofHom, Representation.IntertwiningMap.coe_mk,
    LinearMap.funLeft_apply]
  rw [e, Pi.single_eq_same]

/-- Test for `Rep.FinDim.rightTranslationHom` over `ℚ` and `ℤ/3`, `g = ofAdd 1`: the
homomorphism `G →* End(Fun(G))` sends `g` to `r_g`, and `(r_g δ_{g²})(g) = δ_{g²}(g²) = 1`. The
trivial homomorphism (every `g` to `𝟙`) gives `δ_{g²}(g) = 0`, and `g ↦ r_{g⁻¹}` gives
`δ_{g²}(1) = 0`.
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
theorem rightTranslationHom_apply_three :
    (Rep.FinDim.rightTranslationHom ℚ (Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1)).hom.hom
      (Pi.single (Multiplicative.ofAdd 2) 1) (Multiplicative.ofAdd 1) = 1 := by
  have e : (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 : Multiplicative (ZMod 3)) =
      Multiplicative.ofAdd 2 := rfl
  simp only [Rep.FinDim.rightTranslationHom, MonoidHom.coe_mk, OneHom.coe_mk,
    Rep.FinDim.rightTranslation, Rep.funAlgebraRightTranslation, ObjectProperty.homMk_hom,
    ConcreteCategory.hom_ofHom, Representation.IntertwiningMap.coe_mk, LinearMap.funLeft_apply]
  rw [e, Pi.single_eq_same]

/-- Test for `Rep.FinDim.ofFDRep` over `ℚ` and `ℤ/3`, `g = ofAdd 1`: the functor
`FDRep ℚ (ℤ/3) ⥤ Rep(ℤ/3)` keeps the action: on the left regular representation on `ℚ³` it
gives `(g · δ_1)(g) = δ_1(g⁻¹ g) = 1`. A functor to a constant object or with the trivial action
gives `δ_1(g) = 0`.
Catalogue: qt-con-repr-g-enrichment-of-a-category-with-rep-g-action. -/
theorem ofFDRep_obj_regular_action :
    ((Rep.FinDim.ofFDRep ℚ (Multiplicative (ZMod 3))).obj
        (FDRep.of (TannakaDuality.FiniteGroup.leftRegular (k := ℚ)
          (G := Multiplicative (ZMod 3))))).obj.ρ (Multiplicative.ofAdd 1)
        (Pi.single 1 1) (Multiplicative.ofAdd 1) = 1 := by
  change ((forget₂ (FDRep ℚ (Multiplicative (ZMod 3))) (Rep ℚ (Multiplicative (ZMod 3)))).obj
    (FDRep.of (TannakaDuality.FiniteGroup.leftRegular (k := ℚ)
      (G := Multiplicative (ZMod 3))))).ρ (Multiplicative.ofAdd 1) (Pi.single 1 1)
      (Multiplicative.ofAdd 1) = 1
  erw [FDRep.forget₂_ρ]
  change (Pi.single (M := fun _ : Multiplicative (ZMod 3) => ℚ) 1 1)
    ((Multiplicative.ofAdd 1)⁻¹ * Multiplicative.ofAdd 1) = 1
  rw [inv_mul_cancel, Pi.single_eq_same]

end DeEquivariantizationSanity

namespace DeEquivariantizationSanity

open CategoryTheory MonoidalCategory Limits

section RepG

variable (k : Type u) [Field k] (G : Type u) [Group G]

variable [Finite G]

/-- `Rep(G)` is semisimple when `|G|` is invertible in `k` (Maschke): every monomorphism splits.
Catalogue: qt-con-repr-g-enrichment-of-a-category-with-rep-g-action. -/
theorem isSplitMono_finDim [NeZero (Nat.card G : k)] {V W : Rep.FinDim k G} (f : V ⟶ W) [Mono f] :
    IsSplitMono f := by
  let E := Rep.FinDim.fdRepEquivalence k G
  have : Injective (E.inverse.obj V) := inferInstance
  let r := Injective.factorThru (𝟙 (E.inverse.obj V)) (E.inverse.map f)
  refine ⟨⟨⟨E.fullyFaithfulInverse.preimage r, E.fullyFaithfulInverse.map_injective ?_⟩⟩⟩
  rw [Functor.map_comp, E.fullyFaithfulInverse.map_preimage, Injective.comp_factorThru]
  simp

end RepG

/-- In characteristic dividing `|G|` semisimplicity fails: the constants do not split off
`Fun(ℤ/2)` over `𝔽₂`.
Catalogue: qt-con-repr-g-enrichment-of-a-category-with-rep-g-action. -/
theorem not_isSplitMono_funAlgebra_one :
    ¬ IsSplitMono (MonObj.one (X := Rep.FinDim.funAlgebra (ZMod 2) (Multiplicative (ZMod 2)))) := by
  intro h
  let η' := MonObj.one (X := Rep.FinDim.funAlgebra (ZMod 2) (Multiplicative (ZMod 2)))
  let r : (Multiplicative (ZMod 2) → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (retraction η').hom.hom.toLinearMap
  have hr : r (fun _ => 1) = 1 := by
    have := congrArg (fun f => f.hom.hom (1 : ZMod 2)) (IsSplitMono.id η')
    exact this
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hc := Rep.hom_comm_apply (retraction η').hom g (Pi.single 1 1 : Multiplicative (ZMod 2) → ZMod 2)
  have hs : (fun _ => 1 : Multiplicative (ZMod 2) → ZMod 2) = Pi.single 1 1 + Pi.single g 1 := by
    decide
  have hg : ((Rep.FinDim.funAlgebra (ZMod 2) (Multiplicative (ZMod 2))).obj.ρ g)
      (Pi.single 1 1 : Multiplicative (ZMod 2) → ZMod 2) = Pi.single g 1 := by
    funext x
    revert x
    decide
  have hc' : r (Pi.single g 1) = r (Pi.single 1 1) := by
    rw [← hg]
    exact hc
  rw [hs, map_add, hc', CharTwo.add_self_eq_zero] at hr
  exact zero_ne_one hr

end DeEquivariantizationSanity
