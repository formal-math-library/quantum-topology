import Canon.CategoryTheory.Monoidal.Fusion.RepEnrichedCategory
import Canon.Lemmas.CategoryTheory.Monoidal.SelfActionLinear
import Mathlib.Data.Complex.Basic

/-!
# Tests for the `Repr(G)`-enriched category of a category with an action of `Rep(G)`

`D` is a `k`-linear category with a `k`-linear action of `Rep(G)`, and `D̄` is
`CategoryTheory.repEnrichedCategory k G D`, with hom-objects `Hom(X, Y) = Hom_D(k[G] ⊗ X, Y)`.

* Representability, when `|G|` is invertible in `k`: the maps
  `curry V : Hom_D(V ⊗ X, Y) → Hom_G(V, Hom(X, Y))` are bijective (`curry_bijective`) and natural
  in `V` (`curry_naturality`).
* The enriched structure is the one that these bijections induce: the identity corresponds to
  `𝟙 ⊗ X ≅ X` (`id_eq_curry`) and the composition to
  `(W ⊗ V) ⊗ X ≅ W ⊗ (V ⊗ X) ⟶ W ⊗ Y ⟶ Z` (`curry_tensorHom_comp`).
* The representing objects are unique: a representation with bijections as above is isomorphic
  to the hom-object of `D̄` (`exists_iso_hom`).
* `D` is recovered from `D̄`: the invariants of `Hom(X, Y)` are the morphisms `X ⟶ Y` of `D`
  (`ρ_eq_self_iff`), with their composition (`comp_hom_tmul_invariant`).
* For `Rep(G)` acting on itself, `Hom(𝟙, Y) ≅ Y` (`selfAction_exists_iso`,
  `selfAction_nonempty_iso`); on `Hom(𝟙, 𝟙) ≅ k`
  the identity is `1` and the composition is the multiplication (`selfAction_id_unit_hom_one`,
  `selfAction_comp_unit_hom_one`); for the group of order two over `ℂ` some hom-object has an
  element that is not invariant (`exists_ρ_ne`).
-/

noncomputable section

universe u u₁

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalLeftAction Rep.FinDim
open scoped TensorProduct

namespace Rep.FinDim

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]

theorem regularHom_add (V : FinDim k G) (v v' : V.obj) :
    regularHom V (v + v') = regularHom V v + regularHom V v' := by
  apply hom_ext_leftRegular
  rw [add_hom_apply, regularHom_hom_one, regularHom_hom_one, regularHom_hom_one]

theorem regularHom_smul (V : FinDim k G) (c : k) (v : V.obj) :
    regularHom V (c • v) = c • regularHom V v := by
  apply hom_ext_leftRegular
  rw [smul_hom_apply, regularHom_hom_one, regularHom_hom_one]

/-- The matrix coefficient `V ⟶ k[G]`, `v ↦ ∑ g, ℓ (g⁻¹ v) g`, of a linear form `ℓ` on `V`. -/
def coefficientHom (V : FinDim k G) (ℓ : V.obj →ₗ[k] k) : V ⟶ leftRegular k G :=
  ObjectProperty.homMk (Rep.ofHom
    { toLinearMap := ∑ᶠ g : G,
        LinearMap.toSpanSingleton k (MonoidAlgebra k G) (MonoidAlgebra.single g 1) ∘ₗ ℓ ∘ₗ
          V.obj.ρ g⁻¹
      isIntertwining' := fun h => by
        cases nonempty_fintype G
        refine LinearMap.ext fun v => ?_
        simp only [finsum_eq_sum_of_fintype, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.sum_apply, LinearMap.toSpanSingleton_apply]
        rw [map_sum]
        refine (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_).symm
        have h1 : V.obj.ρ (h * g)⁻¹ (V.obj.ρ h v) = V.obj.ρ g⁻¹ v := by
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, inv_mul_cancel_right]
        rw [map_smul, Equiv.coe_mulLeft, h1]
        congr 1
        exact Representation.ofMulAction_single h g 1 })

theorem coefficientHom_hom_apply [Fintype G] (V : FinDim k G) (ℓ : V.obj →ₗ[k] k) (v : V.obj) :
    (coefficientHom V ℓ).hom.hom v =
      ∑ g : G, ℓ (V.obj.ρ g⁻¹ v) • (MonoidAlgebra.single g 1 : MonoidAlgebra k G) := by
  change (∑ᶠ g : G, LinearMap.toSpanSingleton k (MonoidAlgebra k G) (MonoidAlgebra.single g 1) ∘ₗ
    ℓ ∘ₗ V.obj.ρ g⁻¹) v = _
  simp only [finsum_eq_sum_of_fintype, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.sum_apply, LinearMap.toSpanSingleton_apply]

/-- The matrix coefficients of the coordinates of a basis `b` of `V`, followed by the morphisms
`k[G] ⟶ V`, `g ↦ g (b i)`, add up to `|G|` times the identity of `V`. -/
theorem sum_coefficientHom_comp_regularHom {ι : Type*} [Fintype ι] (V : FinDim k G)
    (b : Module.Basis ι k V.obj) :
    ∑ i, coefficientHom V (b.coord i) ≫ regularHom V (b i) = (Nat.card G : k) • 𝟙 V := by
  cases nonempty_fintype G
  apply ObjectProperty.hom_ext
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_))
  change (∑ i, coefficientHom V (b.coord i) ≫ regularHom V (b i)).hom.hom v =
    ((Nat.card G : k) • 𝟙 V : V ⟶ V).hom.hom v
  rw [sum_hom_apply, smul_hom_apply, id_hom_apply]
  have h0 : ∀ i, (coefficientHom V (b.coord i) ≫ regularHom V (b i)).hom.hom v =
      ∑ g : G, b.coord i (V.obj.ρ g⁻¹ v) • V.obj.ρ g (b i) := fun i => by
    rw [comp_hom_apply, coefficientHom_hom_apply, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, regularHom_hom_single]
  rw [Finset.sum_congr rfl fun i _ => h0 i, Finset.sum_comm]
  have h : ∀ g : G, ∑ i, b.coord i (V.obj.ρ g⁻¹ v) • V.obj.ρ g (b i) = v := fun g => by
    have h1 : ∀ i, b.coord i (V.obj.ρ g⁻¹ v) • V.obj.ρ g (b i) =
        V.obj.ρ g (b.repr (V.obj.ρ g⁻¹ v) i • b i) := fun i => by
      rw [map_smul, Module.Basis.coord_apply]
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← map_sum, b.sum_repr, ← Module.End.mul_apply,
      ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [Finset.sum_congr rfl fun g _ => h g, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]

/-- When `|G|` is invertible in `k`, the identity of `V` is a finite sum of morphisms that factor
through `k[G]`. -/
theorem exists_sum_comp_regularHom [NeZero (Nat.card G : k)] (V : FinDim k G) :
    ∃ (n : ℕ) (p : Fin n → (V ⟶ leftRegular k G)) (v : Fin n → V.obj),
      ∑ i, p i ≫ regularHom V (v i) = 𝟙 V := by
  have : Module.Finite k V.obj := V.property
  refine ⟨_, fun i => (Nat.card G : k)⁻¹ • coefficientHom V ((Module.finBasis k V.obj).coord i),
    Module.finBasis k V.obj, ?_⟩
  simp only [Linear.smul_comp]
  rw [← Finset.smul_sum, sum_coefficientHom_comp_regularHom, smul_smul,
    inv_mul_cancel₀ (NeZero.ne _), one_smul]

variable (k G)

theorem leftRegular_ρ_finsum_single (h : G) :
    (Rep.leftRegular k G).ρ h (∑ᶠ g : G, MonoidAlgebra.single g (1 : k)) =
      ∑ᶠ g : G, MonoidAlgebra.single g (1 : k) := by
  rw [map_finsum _ (Set.toFinite _)]
  have : ∀ g : G, (Rep.leftRegular k G).ρ h (MonoidAlgebra.single g (1 : k)) =
      MonoidAlgebra.single (Equiv.mulLeft h g) (1 : k) := fun g => by
    simp
  simp_rw [this]
  exact finsum_comp_equiv (Equiv.mulLeft h) (f := fun g : G => MonoidAlgebra.single g (1 : k))

/-- The normalised integral of `k[G]`: the morphism `𝟙 ⟶ k[G]` with `1 ↦ |G|⁻¹ ∑ g`. -/
def regularIntegral : 𝟙_ (FinDim k G) ⟶ regular k G :=
  ObjectProperty.homMk (Rep.ofHom
    { toLinearMap := LinearMap.toSpanSingleton k (MonoidAlgebra k G)
        ((Nat.card G : k)⁻¹ • ∑ᶠ g : G, MonoidAlgebra.single g 1)
      isIntertwining' := fun h => by
        refine LinearMap.ext_ring ?_
        simp only [LinearMap.coe_comp, Function.comp_apply, Representation.trivial_apply,
          LinearMap.toSpanSingleton_apply, one_smul, map_smul]
        congr 1
        exact (leftRegular_ρ_finsum_single k G h).symm })

theorem regularIntegral_hom_one :
    (regularIntegral k G).hom.hom (1 : k) =
      ((Nat.card G : k)⁻¹ • ∑ᶠ g : G, MonoidAlgebra.single g 1 : MonoidAlgebra k G) :=
  one_smul _ _

/-- The integral is a section of the counit when `|G|` is invertible in `k`. -/
theorem regularIntegral_counit [NeZero (Nat.card G : k)] :
    regularIntegral k G ≫ regularCounit k G = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext_ring ?_))
  change (regularHom (𝟙_ (FinDim k G)) (1 : k)).hom.hom ((regularIntegral k G).hom.hom (1 : k)) =
    (1 : k)
  cases nonempty_fintype G
  rw [regularIntegral_hom_one, map_smul, finsum_eq_sum_of_fintype, map_sum,
    Finset.sum_congr rfl fun g _ => regularHom_hom_single (𝟙_ (FinDim k G)) (1 : k) g]
  have h1 : ∀ x : G, ((𝟙_ (FinDim k G)).obj.ρ x) (1 : k) = 1 := fun x => rfl
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, ← Nat.card_eq_fintype_card, smul_eq_mul]
  exact inv_mul_cancel₀ (NeZero.ne _)

/-- The counit followed by the integral is the average of the right translations. -/
theorem regularCounit_integral :
    regularCounit k G ≫ regularIntegral k G =
      (Nat.card G : k)⁻¹ • ∑ᶠ g : G, regularTranslation k g := by
  apply hom_ext_leftRegular
  cases nonempty_fintype G
  rw [finsum_eq_sum_of_fintype, smul_hom_apply, sum_hom_apply, comp_hom_apply]
  change (regularIntegral k G).hom.hom ((regularHom (𝟙_ (FinDim k G)) (1 : k)).hom.hom _) =
    (Nat.card G : k)⁻¹ • ∑ g : G, (regularHom (leftRegular k G) _).hom.hom _
  rw [regularHom_hom_one, regularIntegral_hom_one, finsum_eq_sum_of_fintype,
    Finset.sum_congr rfl fun g _ => regularHom_hom_one (leftRegular k G)
      (MonoidAlgebra.single g 1 : MonoidAlgebra k G)]

end Rep.FinDim

namespace CategoryTheory.repEnrichedCategory

section General

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{u} D] [MonoidalLeftAction (Rep.FinDim k G) D]
  [Preadditive D] [Linear k D]
  [∀ V : Rep.FinDim k G, (actionLeft D V).Additive]
  [∀ V : Rep.FinDim k G, (actionLeft D V).Linear k]
  [∀ X : D, (actionRight (C := Rep.FinDim k G) X).Additive]
  [∀ X : D, (actionRight (C := Rep.FinDim k G) X).Linear k]

/-- The morphism `V ⟶ Hom(X, Y)` of `Repr(G)` attached to a morphism `φ : V ⊗ X ⟶ Y` of `D`: it
sends `v` to `k[G] ⊗ X ⟶ V ⊗ X ⟶ Y`, through the morphism `k[G] ⟶ V`, `g ↦ g v`. -/
def curry (V : Rep.FinDim k G) {X Y : D} (φ : V ⊙ₗ X ⟶ Y) :
    V.obj ⟶ (repEnrichedCategory k G D).Hom X Y :=
  Rep.ofHom
    { toLinearMap :=
        { toFun := fun v => regularHom V v ⊵ₗ X ≫ φ
          map_add' := fun v v' => by
            rw [regularHom_add]
            exact (congrArg (· ≫ φ) ((actionRight (C := Rep.FinDim k G) X).map_add)).trans
              (Preadditive.add_comp _ _ _ _ _ φ)
          map_smul' := fun c v => by
            rw [regularHom_smul]
            exact (congrArg (· ≫ φ) ((actionRight (C := Rep.FinDim k G) X).map_smul _ _)).trans
              (Linear.smul_comp _ _ _ c _ φ) }
      isIntertwining' := fun g => by
        refine LinearMap.ext fun v => ?_
        change regularHom V (V.obj.ρ g v) ⊵ₗ X ≫ φ =
          regularTranslation k g ⊵ₗ X ≫ regularHom V v ⊵ₗ X ≫ φ
        rw [← comp_actionHomLeft_assoc]
        congr 2
        change _ = regularHom _ _ ≫ regularHom V v
        rw [regularHom_comp, regularHom_hom_single] }

theorem curry_hom_apply (V : Rep.FinDim k G) {X Y : D} (φ : V ⊙ₗ X ⟶ Y) (v : V.obj) :
    (curry V φ).hom v = regularHom V v ⊵ₗ X ≫ φ :=
  rfl

/-- The maps `curry V` are natural in `V`. -/
theorem curry_naturality {V V' : Rep.FinDim k G} (f : V' ⟶ V) {X Y : D} (φ : V ⊙ₗ X ⟶ Y) :
    curry V' (f ⊵ₗ X ≫ φ) = f.hom ≫ curry V φ := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_))
  change regularHom V' v ⊵ₗ X ≫ f ⊵ₗ X ≫ φ = regularHom V (f.hom.hom v) ⊵ₗ X ≫ φ
  rw [← comp_actionHomLeft_assoc, regularHom_comp]

/-- The morphism `curry k[G] φ` sends the unit of `k[G]` to `φ`. -/
theorem curry_leftRegular_hom_one {X Y : D} (φ : leftRegular k G ⊙ₗ X ⟶ Y) :
    (curry (leftRegular k G) φ).hom (MonoidAlgebra.single 1 1) = φ := by
  change regularHom (leftRegular k G) _ ⊵ₗ X ≫ φ = φ
  have h : regularHom (leftRegular k G) (MonoidAlgebra.single 1 1 : MonoidAlgebra k G) = 𝟙 _ :=
    hom_ext_leftRegular (regularHom_hom_one _ _)
  rw [h, id_actionHomLeft, Category.id_comp]

theorem curry_leftRegular_hom_apply {V : Rep.FinDim k G} {X Y : D}
    (a : V.obj ⟶ (repEnrichedCategory k G D).Hom X Y) (v : V.obj) :
    curry (leftRegular k G) (a.hom v) = (regularHom V v).hom ≫ a := by
  apply (Rep.leftRegularHomEquiv _).injective
  change (curry (leftRegular k G) (a.hom v)).hom (MonoidAlgebra.single 1 1) =
    a.hom ((regularHom V v).hom.hom (MonoidAlgebra.single 1 1))
  rw [regularHom_hom_one]
  exact curry_leftRegular_hom_one _

/-- A representation `H` that represents `V ↦ Hom_D(V ⊗ X, Y)` by bijections natural in `V`
assigns to `p : V ⟶ H` and `v ∈ V` the value at `v` of `curry V φ`, where `φ` corresponds to
`p`. -/
theorem equiv_leftRegularHomEquiv_symm_hom {X Y : D} {H : Rep.{u} k G}
    (e : ∀ V : Rep.FinDim k G, (V.obj ⟶ H) ≃ (V ⊙ₗ X ⟶ Y))
    (he : ∀ {V V' : Rep.FinDim k G} (f : V' ⟶ V) (p : V.obj ⟶ H),
      e V' (f.hom ≫ p) = f ⊵ₗ X ≫ e V p)
    {V : Rep.FinDim k G} (p : V.obj ⟶ H) (v : V.obj) :
    e (leftRegular k G) ((Rep.leftRegularHomEquiv _).symm (p.hom v)) =
      (curry V (e V p)).hom v := by
  rw [curry_hom_apply, ← he]
  congr 1
  apply (Rep.leftRegularHomEquiv _).injective
  refine (LinearEquiv.apply_symm_apply _ _).trans ?_
  change _ = p.hom ((regularHom V v).hom.hom (MonoidAlgebra.single 1 1))
  rw [regularHom_hom_one]

/-- The representing objects are unique: a representation `H` that represents
`V ↦ Hom_D(V ⊗ X, Y)` by bijections natural in `V` is isomorphic in `Repr(G)` to the hom-object
of `D̄`, through the bijection at `k[G]`. -/
theorem exists_iso_hom {X Y : D} {H : Rep.{u} k G}
    (e : ∀ V : Rep.FinDim k G, (V.obj ⟶ H) ≃ (V ⊙ₗ X ⟶ Y))
    (he : ∀ {V V' : Rep.FinDim k G} (f : V' ⟶ V) (p : V.obj ⟶ H),
      e V' (f.hom ≫ p) = f ⊵ₗ X ≫ e V p) :
    ∃ i : H ≅ (repEnrichedCategory k G D).Hom X Y,
      ∀ a : H, i.hom.hom a = e (leftRegular k G) ((Rep.leftRegularHomEquiv _).symm a) := by
  let Ψ : H → (regular k G ⊙ₗ X ⟶ Y) := fun a =>
    e (leftRegular k G) ((Rep.leftRegularHomEquiv _).symm a)
  have key : ∀ (V : Rep.FinDim k G) (p : V.obj ⟶ H) (v : V.obj),
      Ψ (p.hom v) = (curry V (e V p)).hom v :=
    fun V p v => equiv_leftRegularHomEquiv_symm_hom e he p v
  have hΦ : ∀ a : H,
      ((Rep.leftRegularHomEquiv H).symm a).hom (MonoidAlgebra.single 1 1) = a :=
    fun a => (Rep.leftRegularHomEquiv H).apply_symm_apply a
  have hadd : ∀ a a' : H, Ψ (a + a') = Ψ a + Ψ a' := by
    intro a a'
    let F : Rep.FinDim k G :=
      ⟨Rep.free k G (Fin 2), inferInstanceAs (Module.Finite k (Fin 2 →₀ MonoidAlgebra k G))⟩
    let p : F.obj ⟶ H :=
      Rep.freeLift (k := k) (G := G) (A := H) (α := Fin 2) ![a, a']
    have h0 : p.hom (Finsupp.single 0 (MonoidAlgebra.single 1 1)) = a := by
      change (Representation.freeLift H.ρ _)
        (Finsupp.single 0 (MonoidAlgebra.single 1 1)) = _
      rw [Representation.freeLift_single_single]
      simp
    have h1 : p.hom (Finsupp.single 1 (MonoidAlgebra.single 1 1)) = a' := by
      change (Representation.freeLift H.ρ _)
        (Finsupp.single 1 (MonoidAlgebra.single 1 1)) = _
      rw [Representation.freeLift_single_single]
      simp
    have h := key F p (Finsupp.single 0 (MonoidAlgebra.single 1 1) +
      Finsupp.single 1 (MonoidAlgebra.single 1 1))
    rw [map_add, map_add, ← key, ← key, h0, h1] at h
    exact h
  have hsmul : ∀ (c : k) (a : H), Ψ (c • a) = c • Ψ a := by
    intro c a
    have h := key (leftRegular k G) ((Rep.leftRegularHomEquiv _).symm a)
      (c • (MonoidAlgebra.single 1 1 : MonoidAlgebra k G))
    rw [map_smul, map_smul, ← key, hΦ] at h
    exact h
  have hbij : Function.Bijective Ψ :=
    (e (leftRegular k G)).bijective.comp
      (Rep.leftRegularHomEquiv H).symm.bijective
  refine ⟨Rep.mkIso (Representation.Equiv.mk
    (LinearEquiv.ofBijective { toFun := Ψ, map_add' := hadd, map_smul' := hsmul } hbij)
    fun g => LinearMap.ext fun a => ?_), fun a => rfl⟩
  change Ψ (H.ρ g a) = ((repEnrichedCategory k G D).Hom X Y).ρ g (Ψ a)
  have h := key (leftRegular k G) ((Rep.leftRegularHomEquiv _).symm a)
    ((Rep.leftRegular k G).ρ g (MonoidAlgebra.single 1 1))
  rw [Rep.hom_comm_apply, Rep.hom_comm_apply, ← key, hΦ] at h
  exact h

/-- The identity of `X` in `D̄` corresponds to the unit isomorphism `𝟙 ⊗ X ≅ X` of the action. -/
theorem id_eq_curry (X : D) :
    (repEnrichedCategory k G D).id X = curry (𝟙_ (Rep.FinDim k G)) (λₗ X).hom := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext_ring ?_))
  change (1 : k) • repEnrichedIdHom X =
    regularHom (𝟙_ (Rep.FinDim k G)) (1 : k) ⊵ₗ X ≫ (λₗ X).hom
  rw [one_smul]
  rfl

/-- The composition of `D̄` corresponds to the composition
`(W ⊗ V) ⊗ X ≅ W ⊗ (V ⊗ X) ⟶ W ⊗ Y ⟶ Z` of `φ : V ⊗ X ⟶ Y` and `ψ : W ⊗ Y ⟶ Z`. -/
theorem curry_tensorHom_comp {X Y Z : D} (V W : Rep.FinDim k G) (φ : V ⊙ₗ X ⟶ Y)
    (ψ : W ⊙ₗ Y ⟶ Z) :
    (curry V φ ⊗ₘ curry W ψ) ≫ (repEnrichedCategory k G D).comp X Y Z =
      (β_ V.obj W.obj).hom ≫ curry (W ⊗ V) ((αₗ W V X).hom ≫ W ⊴ₗ φ ≫ ψ) := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun v w => ?_))
  change repEnrichedCompHom (regularHom V v ⊵ₗ X ≫ φ) (regularHom W w ⊵ₗ Y ≫ ψ) =
    regularHom (W ⊗ V) (w ⊗ₜ[k] v) ⊵ₗ X ≫ (αₗ W V X).hom ≫ W ⊴ₗ φ ≫ ψ
  have h := actionAssocIso_hom_naturality (regularHom W w) (regularHom V v) (𝟙 X)
  rw [actionHom_id, actionHom_def', actionHom_id] at h
  have h2 : regularComul k G ≫ (regularHom W w ⊗ₘ regularHom V v) =
      regularHom (W ⊗ V) (w ⊗ₜ[k] v) := by
    change regularHom _ _ ≫ _ = _
    rw [regularHom_comp, tensorHom_hom_tmul, regularHom_hom_one, regularHom_hom_one]
  simp only [repEnrichedCompHom, actionHomRight_comp, Category.assoc]
  rw [action_exchange_assoc, ← h2, comp_actionHomLeft_assoc, reassoc_of% h]

omit [∀ X : D, (actionRight (C := Rep.FinDim k G) X).Additive]
  [∀ X : D, (actionRight (C := Rep.FinDim k G) X).Linear k] in
/-- The composite in `D̄` of the elements of the hom-objects that come from morphisms `f` and `g`
of `D` is the one that comes from `f ≫ g`. -/
theorem comp_hom_tmul_invariant {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((repEnrichedCategory k G D).comp X Y Z).hom
        ((regularCounit k G ⊵ₗ X ≫ (λₗ X).hom ≫ f) ⊗ₜ[k]
          (regularCounit k G ⊵ₗ Y ≫ (λₗ Y).hom ≫ g)) =
      regularCounit k G ⊵ₗ X ≫ (λₗ X).hom ≫ f ≫ g := by
  change repEnrichedCompHom (regularCounit k G ⊵ₗ X ≫ (λₗ X).hom ≫ f)
    (regularCounit k G ⊵ₗ Y ≫ (λₗ Y).hom ≫ g) = _
  have h : repEnrichedCompHom (regularCounit k G ⊵ₗ X ≫ (λₗ X).hom ≫ f)
      (regularCounit k G ⊵ₗ Y ≫ (λₗ Y).hom ≫ g) =
      repEnrichedCompHom (repEnrichedIdHom X)
        (regular k G ⊴ₗ f ≫ regularCounit k G ⊵ₗ Y ≫ (λₗ Y).hom ≫ g) := by
    simp only [repEnrichedCompHom, repEnrichedIdHom, actionHomRight_comp, Category.assoc]
  rw [h, repEnrichedIdHom_comp, action_exchange_assoc, actionUnitIso_hom_naturality_assoc]

section Semisimple

variable [NeZero (Nat.card G : k)]

theorem curry_injective (V : Rep.FinDim k G) (X Y : D) :
    Function.Injective
      (curry V : (V ⊙ₗ X ⟶ Y) → (V.obj ⟶ (repEnrichedCategory k G D).Hom X Y)) := by
  intro φ φ' h
  obtain ⟨n, p, v, hp⟩ := exists_sum_comp_regularHom V
  have h1 : ∀ ψ : V ⊙ₗ X ⟶ Y, ψ = ∑ i, p i ⊵ₗ X ≫ (curry V ψ).hom (v i) := fun ψ => by
    have h2 : (∑ i, p i ≫ regularHom V (v i)) ⊵ₗ X = ∑ i, (p i ≫ regularHom V (v i)) ⊵ₗ X :=
      (actionRight (C := Rep.FinDim k G) X).map_sum _ _
    calc ψ = (𝟙 V) ⊵ₗ X ≫ ψ := by rw [id_actionHomLeft, Category.id_comp]
      _ = ∑ i, p i ⊵ₗ X ≫ (curry V ψ).hom (v i) := by
        rw [← hp, h2, Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun i _ => by rw [comp_actionHomLeft_assoc]; rfl
  rw [h1 φ, h1 φ', h]

theorem curry_surjective (V : Rep.FinDim k G) (X Y : D) :
    Function.Surjective
      (curry V : (V ⊙ₗ X ⟶ Y) → (V.obj ⟶ (repEnrichedCategory k G D).Hom X Y)) := by
  intro a
  obtain ⟨n, p, v, hp⟩ := exists_sum_comp_regularHom V
  refine ⟨∑ i, p i ⊵ₗ X ≫ a.hom (v i), ?_⟩
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun w => ?_))
  change regularHom V w ⊵ₗ X ≫ ∑ i, p i ⊵ₗ X ≫ a.hom (v i) = a.hom w
  have h1 : ∀ i, regularHom V w ⊵ₗ X ≫ p i ⊵ₗ X ≫ a.hom (v i) =
      a.hom ((p i ≫ regularHom V (v i)).hom.hom w) := fun i => by
    rw [← comp_actionHomLeft_assoc, regularHom_comp, ← curry_hom_apply,
      curry_leftRegular_hom_apply]
    rfl
  rw [Preadditive.comp_sum, Finset.sum_congr rfl fun i _ => h1 i, ← map_sum, ← sum_hom_apply, hp,
    id_hom_apply]

/-- The hom-object `Hom(X, Y)` represents `V ↦ Hom_D(V ⊗ X, Y)` on `Rep(G)` when `|G|` is
invertible in `k`. -/
theorem curry_bijective (V : Rep.FinDim k G) (X Y : D) :
    Function.Bijective
      (curry V : (V ⊙ₗ X ⟶ Y) → (V.obj ⟶ (repEnrichedCategory k G D).Hom X Y)) :=
  ⟨curry_injective V X Y, curry_surjective V X Y⟩

omit [∀ V : Rep.FinDim k G, (actionLeft D V).Additive]
  [∀ V : Rep.FinDim k G, (actionLeft D V).Linear k] in
theorem average_actionHomLeft_comp {X Y : D} (φ : regular k G ⊙ₗ X ⟶ Y)
    (h : ∀ g : G, regularTranslation k g ⊵ₗ X ≫ φ = φ) :
    (regularCounit k G ≫ regularIntegral k G) ⊵ₗ X ≫ φ = φ := by
  cases nonempty_fintype G
  rw [regularCounit_integral, finsum_eq_sum_of_fintype]
  have h1 : ((Nat.card G : k)⁻¹ • ∑ g : G, regularTranslation k g) ⊵ₗ X =
      (Nat.card G : k)⁻¹ • ∑ g : G, regularTranslation k g ⊵ₗ X :=
    ((actionRight (C := Rep.FinDim k G) X).map_smul _ _).trans
      (congrArg _ ((actionRight (C := Rep.FinDim k G) X).map_sum _ _))
  rw [h1, Linear.smul_comp, Preadditive.sum_comp, Finset.sum_congr rfl fun g _ => h g,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul k,
    smul_smul, inv_mul_cancel₀ (NeZero.ne _), one_smul]

/-- The invariants of the hom-object are the morphisms of `D`: an element `φ` of `Hom(X, Y)` is
fixed by `G` exactly when it is `k[G] ⊗ X ⟶ 𝟙 ⊗ X ≅ X ⟶ Y` for a morphism `f : X ⟶ Y` of `D`,
and this morphism is then unique. -/
theorem ρ_eq_self_iff (X Y : D) (φ : regular k G ⊙ₗ X ⟶ Y) :
    (∀ g : G, ((repEnrichedCategory k G D).Hom X Y).ρ g φ = φ) ↔
      ∃! f : X ⟶ Y, φ = regularCounit k G ⊵ₗ X ≫ (λₗ X).hom ≫ f := by
  constructor
  · intro h
    refine ⟨(λₗ X).inv ≫ regularIntegral k G ⊵ₗ X ≫ φ, ?_, fun f hf => ?_⟩
    · change φ = _
      rw [Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc]
      exact (average_actionHomLeft_comp φ h).symm
    · rw [hf, ← comp_actionHomLeft_assoc, regularIntegral_counit, id_actionHomLeft,
        Category.id_comp, Iso.inv_hom_id_assoc]
  · rintro ⟨f, rfl, -⟩ g
    change regularTranslation k g ⊵ₗ X ≫ _ = _
    rw [← comp_actionHomLeft_assoc, regularTranslation_counit]

end Semisimple

end General

section SelfAction

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]

/-- For `Rep(G)` acting on itself, the hom-object from the unit object to `Y` is `Y`, through
the evaluation at `1 ⊗ 1`. -/
theorem selfAction_exists_iso (Y : Rep.FinDim k G) :
    ∃ e : (repEnrichedCategory k G (Rep.FinDim k G)).Hom (𝟙_ _) Y ≅ Y.obj,
      ∀ f : regular k G ⊗ 𝟙_ (Rep.FinDim k G) ⟶ Y,
        e.hom.hom f =
          f.hom.hom ((MonoidAlgebra.single 1 1 : MonoidAlgebra k G) ⊗ₜ[k] (1 : k)) := by
  let ev : (regular k G ⊗ 𝟙_ (Rep.FinDim k G) ⟶ Y) →ₗ[k] Y.obj :=
    { toFun := fun f =>
        f.hom.hom ((MonoidAlgebra.single 1 1 : MonoidAlgebra k G) ⊗ₜ[k] (1 : k))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hbij : Function.Bijective ev := by
    constructor
    · intro f f' h
      rw [← cancel_epi (ρ_ (regular k G)).inv]
      exact hom_ext_leftRegular h
    · intro y
      refine ⟨(ρ_ (regular k G)).hom ≫ regularHom Y y, ?_⟩
      change (regularHom Y y).hom.hom ((1 : k) • (MonoidAlgebra.single 1 1 : MonoidAlgebra k G)) =
        y
      rw [one_smul, regularHom_hom_one]
  refine ⟨Rep.mkIso (Representation.Equiv.mk (LinearEquiv.ofBijective ev hbij) fun g => ?_),
    fun f => rfl⟩
  refine LinearMap.ext fun f => ?_
  change (regularTranslation k g ▷ 𝟙_ (Rep.FinDim k G) ≫ f).hom.hom
      ((MonoidAlgebra.single 1 1 : MonoidAlgebra k G) ⊗ₜ[k] (1 : k)) =
    Y.obj.ρ g (f.hom.hom ((MonoidAlgebra.single 1 1 : MonoidAlgebra k G) ⊗ₜ[k] (1 : k)))
  rw [comp_hom_apply, whiskerRight_hom_tmul, ← Rep.hom_comm_apply]
  congr 1
  change (regularHom _ _).hom.hom _ ⊗ₜ[k] (1 : k) = _
  rw [regularHom_hom_one]
  simp

/-- For `Rep(G)` acting on itself, the hom-object from the unit object to `Y` is isomorphic to
`Y` as a representation of `G`. -/
theorem selfAction_nonempty_iso (Y : Rep.FinDim k G) :
    Nonempty ((repEnrichedCategory k G (Rep.FinDim k G)).Hom (𝟙_ _) Y ≅ Y.obj) :=
  let ⟨e, _⟩ := selfAction_exists_iso Y
  ⟨e⟩

/-- For `Rep(G)` acting on itself, the identity of the unit object in `D̄` takes the value `1` at
`1 ⊗ 1`. -/
theorem selfAction_id_unit_hom_one :
    (((repEnrichedCategory k G (Rep.FinDim k G)).id (𝟙_ _)).hom (1 : k) :
        regular k G ⊗ 𝟙_ (Rep.FinDim k G) ⟶ 𝟙_ (Rep.FinDim k G)).hom.hom
      ((MonoidAlgebra.single 1 1 : MonoidAlgebra k G) ⊗ₜ[k] (1 : k)) = (1 : k) := by
  change ((1 : k) • (regularCounit k G ▷ 𝟙_ (Rep.FinDim k G) ≫ (λ_ _).hom) :
    regular k G ⊗ 𝟙_ (Rep.FinDim k G) ⟶ 𝟙_ (Rep.FinDim k G)).hom.hom (_ ⊗ₜ[k] (1 : k)) = 1
  rw [one_smul, comp_hom_apply, whiskerRight_hom_tmul, leftUnitor_hom_hom_tmul]
  change (regularHom (𝟙_ (Rep.FinDim k G)) (1 : k)).hom.hom _ • (1 : k) = 1
  rw [regularHom_hom_one, smul_eq_mul, mul_one]

/-- For `Rep(G)` acting on itself, the composition of `D̄` on the endomorphisms of the unit object
is, at `1 ⊗ 1`, the multiplication of `k`. -/
theorem selfAction_comp_unit_hom_one
    (a b : regular k G ⊗ 𝟙_ (Rep.FinDim k G) ⟶ 𝟙_ (Rep.FinDim k G)) :
    (((repEnrichedCategory k G (Rep.FinDim k G)).comp (𝟙_ _) (𝟙_ _) (𝟙_ _)).hom (a ⊗ₜ[k] b) :
        regular k G ⊗ 𝟙_ (Rep.FinDim k G) ⟶ 𝟙_ (Rep.FinDim k G)).hom.hom
      ((MonoidAlgebra.single 1 1 : MonoidAlgebra k G) ⊗ₜ[k] (1 : k)) =
      (a.hom.hom ((MonoidAlgebra.single 1 1 : MonoidAlgebra k G) ⊗ₜ[k] (1 : k)) *
        b.hom.hom ((MonoidAlgebra.single 1 1 : MonoidAlgebra k G) ⊗ₜ[k] (1 : k)) : k) := by
  change (regularComul k G ▷ 𝟙_ (Rep.FinDim k G) ≫ (α_ _ _ _).hom ≫ regular k G ◁ a ≫ b :
    regular k G ⊗ 𝟙_ (Rep.FinDim k G) ⟶ 𝟙_ (Rep.FinDim k G)).hom.hom (_ ⊗ₜ[k] (1 : k)) = _
  rw [comp_hom_apply, comp_hom_apply, comp_hom_apply, whiskerRight_hom_tmul]
  change b.hom.hom ((regular k G ◁ a).hom.hom
    ((α_ (regular k G) (regular k G) (𝟙_ (Rep.FinDim k G))).hom.hom.hom
      ((regularHom (leftRegular k G ⊗ leftRegular k G) _).hom.hom _ ⊗ₜ[k] (1 : k)))) = _
  rw [regularHom_hom_one, associator_hom_hom_tmul, whiskerLeft_hom_tmul]
  have h : (MonoidAlgebra.single 1 1 : MonoidAlgebra k G) ⊗ₜ[k]
      a.hom.hom ((MonoidAlgebra.single 1 1 : MonoidAlgebra k G) ⊗ₜ[k] (1 : k)) =
      a.hom.hom ((MonoidAlgebra.single 1 1 : MonoidAlgebra k G) ⊗ₜ[k] (1 : k)) •
        ((MonoidAlgebra.single 1 1 : MonoidAlgebra k G) ⊗ₜ[k] (1 : k)) := by
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  rw [h, map_smul, smul_eq_mul]

/-- In the enriched category of `Rep(G)` acting on itself, for the group `ℤˣ` of order two over
`ℂ`, the nontrivial element moves an element of a hom-object: the hom-objects are not the
morphism spaces of `Rep(G)` with the trivial action. -/
theorem exists_ρ_ne :
    ∃ (X Y : Rep.FinDim ℂ ℤˣ) (g : ℤˣ)
      (f : ((repEnrichedCategory ℂ ℤˣ (Rep.FinDim ℂ ℤˣ)).Hom X Y).V),
      ((repEnrichedCategory ℂ ℤˣ (Rep.FinDim ℂ ℤˣ)).Hom X Y).ρ g f ≠ f := by
  refine ⟨𝟙_ _, leftRegular ℂ ℤˣ, -1, (ρ_ (leftRegular ℂ ℤˣ)).hom, fun h => ?_⟩
  have h2 := congrArg (fun m : leftRegular ℂ ℤˣ ⊗ 𝟙_ _ ⟶ leftRegular ℂ ℤˣ =>
    m.hom.hom ((MonoidAlgebra.single 1 1 : MonoidAlgebra ℂ ℤˣ) ⊗ₜ[ℂ] (1 : ℂ))) h
  change ((regularTranslation ℂ (-1 : ℤˣ) ▷ 𝟙_ _ ≫ (ρ_ (leftRegular ℂ ℤˣ)).hom :
      leftRegular ℂ ℤˣ ⊗ 𝟙_ _ ⟶ _)).hom.hom (_ ⊗ₜ[ℂ] (1 : ℂ)) =
    (ρ_ (leftRegular ℂ ℤˣ)).hom.hom.hom (_ ⊗ₜ[ℂ] (1 : ℂ)) at h2
  rw [comp_hom_apply, whiskerRight_hom_tmul, rightUnitor_hom_hom_tmul, rightUnitor_hom_hom_tmul,
    one_smul, one_smul] at h2
  change (regularHom _ _).hom.hom _ = _ at h2
  rw [regularHom_hom_one] at h2
  exact absurd ((MonoidAlgebra.single_left_inj one_ne_zero).1 h2) (by decide)

end SelfAction

end CategoryTheory.repEnrichedCategory

end
