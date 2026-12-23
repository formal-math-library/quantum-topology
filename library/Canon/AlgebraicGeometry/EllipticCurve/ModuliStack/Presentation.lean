import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack
import Canon.AlgebraicGeometry.Stack.HomotopyOrbit
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic

universe u

open CategoryTheory Limits Opposite MonoidalCategory MvPolynomial AlgebraicGeometry
open CartesianMonoidalCategory
open scoped TensorProduct LaurentPolynomial MonObj

noncomputable section

namespace AlgebraicGeometry

/-- `𝔾ₘ = Spec R[T, T⁻¹]` over `Spec R`, a group object by Mathlib's Hopf algebra `R[T, T⁻¹]`.
See more: Behrens, Topological modular and automorphic forms, p. 11, prose.
Catalogue: ht-con-presentation-of-mell-away-from-2-and-3-as-a-quotient-stack. -/
abbrev multiplicativeGroupSchemeOver (R : CommRingCat.{u}) : Over (Spec R) :=
  (Spec (.of R[T;T⁻¹])).asOver (Spec R)

end AlgebraicGeometry

namespace WeierstrassCurve

/-- The Weierstrass curve `C_{c₄,c₆} : y² = x³ - 27c₄x - 54c₆`.
See more: Behrens, Topological modular and automorphic forms, p. 11, eq. (1.3.8), prose.
Catalogue: ht-con-weierstrass-equation-of-an-elliptic-curve. -/
def ofC₄C₆ {R : Type u} [CommRing R] (c₄ c₆ : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, -27 * c₄, -54 * c₆⟩

/-- The discriminant `Δ = (c₄³ - c₆²)/1728 = 27 · 6⁻⁶ · (c₄³ - c₆²)` of `C_{c₄,c₆}`, `6 ∈ Rˣ`.
See more: Behrens, Topological modular and automorphic forms, p. 11, prose.
Catalogue: ht-def-discriminant-of-a-weierstrass-curve. -/
def discriminantC₄C₆ {R : Type u} [CommRing R] [Invertible (6 : R)] (c₄ c₆ : R) : R :=
  27 * ⅟(6 : R) ^ 6 * (c₄ ^ 3 - c₆ ^ 2)

variable (k : Type u) [CommRing k]

/-- `k[c₄, c₆, Δ⁻¹]` (`c₄ = X 0`, `c₆ = X 1`), inverting `c₄³ - c₆² = 1728Δ`.
See more: Behrens, Topological modular and automorphic forms, p. 11, prose.
Catalogue: ht-con-presentation-of-mell-away-from-2-and-3-as-a-quotient-stack. -/
abbrev c₄c₆Ring : Type u := Localization.Away (X 0 ^ 3 - X 1 ^ 2 : MvPolynomial (Fin 2) k)

/-- The coaction `c_j ↦ c_j ⊗ T^j` (`j = 4, 6`): the `𝔾ₘ`-action `c_j ↦ λ^j c_j`, `deg c_j = j`.
See more: Behrens, Topological modular and automorphic forms, p. 11, prose.
Catalogue: ht-con-presentation-of-mell-away-from-2-and-3-as-a-quotient-stack. -/
def c₄c₆Coaction : c₄c₆Ring k →ₐ[k] c₄c₆Ring k ⊗[k] k[T;T⁻¹] :=
  IsLocalization.Away.liftAlgHom (x := (X 0 ^ 3 - X 1 ^ 2 : MvPolynomial (Fin 2) k))
    (f := aeval fun i => algebraMap (MvPolynomial (Fin 2) k) (c₄c₆Ring k) (X i) ⊗ₜ
      LaurentPolynomial.T ((![4, 6] : Fin 2 → ℤ) i)) <| by
    have h := (IsLocalization.Away.algebraMap_isUnit (S := c₄c₆Ring k)
      (x := (X 0 ^ 3 - X 1 ^ 2 : MvPolynomial (Fin 2) k))).map
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (B := k[T;T⁻¹]))
    convert h.mul ((LaurentPolynomial.isUnit_T 12).map
      (Algebra.TensorProduct.includeRight (R := k) (A := c₄c₆Ring k))) using 1
    simp only [Fin.isValue, map_sub, map_pow, aeval_X, Matrix.cons_val_zero,
      Algebra.TensorProduct.tmul_pow, LaurentPolynomial.T_pow, Nat.cast_ofNat, Int.reduceMul,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, sub_mul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, one_pow]

/-- The chart `Spec k[c₄, c₆, Δ⁻¹]` over `Spec k`.
See more: Behrens, Topological modular and automorphic forms, p. 11, prose.
Catalogue: ht-con-presentation-of-mell-away-from-2-and-3-as-a-quotient-stack. -/
abbrev c₄c₆Chart : Over (Spec (.of k)) := (Spec (.of (c₄c₆Ring k))).asOver (Spec (.of k))

/-- A right `𝔾ₘ`-action on `Spec k[c₄, c₆, Δ⁻¹]` with comorphism `c_j ↦ c_j ⊗ T^j` (Behrens's
`f_λ`, (1.3.9)). The comorphism pins it, and `C₄C₆GmAction.ofCoaction` constructs it for every `k`.
See more: Behrens, Topological modular and automorphic forms, p. 11, prose.
Catalogue: ht-con-presentation-of-mell-away-from-2-and-3-as-a-quotient-stack. -/
structure C₄C₆GmAction where
  /-- The action `Spec A ×_{Spec k} 𝔾ₘ ⟶ Spec A` with its unit and associativity laws. -/
  toRightActObj : RightActObj (multiplicativeGroupSchemeOver (.of k)) (c₄c₆Chart k)
  act_left : (letI := toRightActObj; RightActObj.act (M := multiplicativeGroupSchemeOver (.of k))
      (X := c₄c₆Chart k)).left = (pullbackSpecIso' k (c₄c₆Ring k) k[T;T⁻¹]).hom ≫
    Spec.map (CommRingCat.ofHom (c₄c₆Coaction k).toRingHom)

/-- The right `𝔾ₘ`-action on `Spec k[c₄, c₆, Δ⁻¹]`, `(c₄, c₆) · λ = (λ⁴c₄, λ⁶c₆)`: `Spec` of
`c₄c₆Coaction` along Mathlib's braided `algSpec : (CommAlgCat k)ᵒᵖ ⥤ Over (Spec k)`. Its unit and
associativity laws are the counit and coassociativity of the coaction, checked on `c₄`, `c₆`.
See more: Behrens, Topological modular and automorphic forms, p. 11, prose.
Catalogue: ht-con-presentation-of-mell-away-from-2-and-3-as-a-quotient-stack. -/
@[instance_reducible]
def C₄C₆GmAction.rightActObj :
    RightActObj (multiplicativeGroupSchemeOver (.of k)) (c₄c₆Chart k) :=
  letI : (algSpec (CommRingCat.of k)).Braided := braidedAlgSpec
  have hext {B : Type u} [CommRing B] [Algebra k B] {f g : c₄c₆Ring k →ₐ[k] B}
      (h : ∀ i, f (algebraMap (MvPolynomial (Fin 2) k) (c₄c₆Ring k) (X i)) =
        g (algebraMap (MvPolynomial (Fin 2) k) (c₄c₆Ring k) (X i))) : f = g :=
    IsLocalization.algHom_ext (Submonoid.powers (X 0 ^ 3 - X 1 ^ 2 : MvPolynomial (Fin 2) k))
      (MvPolynomial.algHom_ext h)
  have hunit : (ρ_ (op (CommAlgCat.of (CommRingCat.of k) (c₄c₆Ring k)))).inv ≫
      _ ◁ (CommAlgCat.ofHom (Bialgebra.counitAlgHom k k[T;T⁻¹])).op ≫
        (CommAlgCat.ofHom (c₄c₆Coaction k)).op = 𝟙 _ := by
    apply Quiver.Hom.unop_inj
    ext1
    refine hext fun i => ?_
    simp only [c₄c₆Coaction, Fin.isValue, unop_comp, unop_tensorObj, unop_tensorUnit,
      Quiver.Hom.unop_op, unop_whiskerLeft, unop_inv_rightUnitor, Category.assoc,
      CommAlgCat.hom_comp, CommAlgCat.coe_tensorObj, CommAlgCat.coe_tensorUnit,
      CommAlgCat.whiskerLeft_hom, ConcreteCategory.hom_ofHom, AlgHom.coe_comp,
      IsLocalization.Away.coe_liftAlgHom, AlgHom.toRingHom_eq_coe, Function.comp_apply,
      IsLocalization.Away.lift_eq, RingHom.coe_coe, aeval_X, Algebra.TensorProduct.map_tmul,
      AlgHom.coe_id, id_eq, Bialgebra.counitAlgHom_apply, LaurentPolynomial.counit_T, unop_id,
      CommAlgCat.hom_id]
    exact (Algebra.TensorProduct.rid k k (c₄c₆Ring k)).apply_symm_apply _
  have hassoc : _ ◁ (CommAlgCat.ofHom (Bialgebra.comulAlgHom k k[T;T⁻¹])).op ≫
      (CommAlgCat.ofHom (c₄c₆Coaction k)).op =
    (α_ (op (CommAlgCat.of (CommRingCat.of k) (c₄c₆Ring k)))
        (op (CommAlgCat.of (CommRingCat.of k) k[T;T⁻¹]))
        (op (CommAlgCat.of (CommRingCat.of k) k[T;T⁻¹]))).inv ≫
      (CommAlgCat.ofHom (c₄c₆Coaction k)).op ▷ _ ≫ (CommAlgCat.ofHom (c₄c₆Coaction k)).op := by
    apply Quiver.Hom.unop_inj
    ext1
    refine hext fun i => ?_
    simp only [unop_tensorObj, CommAlgCat.coe_tensorObj, c₄c₆Coaction, Fin.isValue, unop_comp,
      Quiver.Hom.unop_op, unop_whiskerLeft, CommAlgCat.hom_comp, CommAlgCat.whiskerLeft_hom,
      ConcreteCategory.hom_ofHom, AlgHom.coe_comp, IsLocalization.Away.coe_liftAlgHom,
      AlgHom.toRingHom_eq_coe, Function.comp_apply, IsLocalization.Away.lift_eq, RingHom.coe_coe,
      aeval_X, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, Bialgebra.comulAlgHom_apply,
      LaurentPolynomial.comul_T, unop_whiskerRight, unop_inv_associator, Category.assoc,
      CommAlgCat.associator_hom_hom, CommAlgCat.whiskerRight_hom, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.assoc_tmul]
  have hunit' : (ρ_ ((algSpec (CommRingCat.of k)).obj
        (op (CommAlgCat.of (CommRingCat.of k) (c₄c₆Ring k))))).inv ≫
      _ ◁ (Functor.LaxMonoidal.ε (algSpec (CommRingCat.of k)) ≫ (algSpec (CommRingCat.of k)).map
        (CommAlgCat.ofHom (Bialgebra.counitAlgHom k k[T;T⁻¹])).op) ≫
      Functor.LaxMonoidal.μ (algSpec (CommRingCat.of k))
        (op (CommAlgCat.of (CommRingCat.of k) (c₄c₆Ring k)))
        (op (CommAlgCat.of (CommRingCat.of k) k[T;T⁻¹])) ≫
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (c₄c₆Coaction k)).op = 𝟙 _ := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Functor.LaxMonoidal.μ_natural_right_assoc]
    rw [← Category.assoc (_ ◁ Functor.LaxMonoidal.ε _), ← Category.assoc (ρ_ _).inv,
      Functor.LaxMonoidal.right_unitality_inv, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, hunit, CategoryTheory.Functor.map_id]
  have hassoc' : (algSpec (CommRingCat.of k)).obj
        (op (CommAlgCat.of (CommRingCat.of k) (c₄c₆Ring k))) ◁
      (Functor.LaxMonoidal.μ (algSpec (CommRingCat.of k))
        (op (CommAlgCat.of (CommRingCat.of k) k[T;T⁻¹]))
        (op (CommAlgCat.of (CommRingCat.of k) k[T;T⁻¹])) ≫ (algSpec (CommRingCat.of k)).map
          (CommAlgCat.ofHom (Bialgebra.comulAlgHom k k[T;T⁻¹])).op) ≫
      Functor.LaxMonoidal.μ (algSpec (CommRingCat.of k))
        (op (CommAlgCat.of (CommRingCat.of k) (c₄c₆Ring k)))
        (op (CommAlgCat.of (CommRingCat.of k) k[T;T⁻¹])) ≫
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (c₄c₆Coaction k)).op =
    (α_ _ _ _).inv ≫ (Functor.LaxMonoidal.μ (algSpec (CommRingCat.of k))
        (op (CommAlgCat.of (CommRingCat.of k) (c₄c₆Ring k)))
        (op (CommAlgCat.of (CommRingCat.of k) k[T;T⁻¹])) ≫
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (c₄c₆Coaction k)).op) ▷ _ ≫
      Functor.LaxMonoidal.μ (algSpec (CommRingCat.of k))
        (op (CommAlgCat.of (CommRingCat.of k) (c₄c₆Ring k)))
        (op (CommAlgCat.of (CommRingCat.of k) k[T;T⁻¹])) ≫
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (c₄c₆Coaction k)).op := by
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
      Category.assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
      Functor.LaxMonoidal.μ_natural_left_assoc]
    rw [← CategoryTheory.Functor.map_comp, hassoc, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, ← Functor.LaxMonoidal.associativity_inv_assoc]
  { act := Functor.LaxMonoidal.μ (algSpec (CommRingCat.of k))
        (op (CommAlgCat.of (CommRingCat.of k) (c₄c₆Ring k)))
        (op (CommAlgCat.of (CommRingCat.of k) k[T;T⁻¹])) ≫
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (c₄c₆Coaction k)).op
    act_one {T} x := by
      have h : lift x (1 : T ⟶ multiplicativeGroupSchemeOver (.of k)) =
          x ≫ (ρ_ _).inv ≫ _ ◁ η[multiplicativeGroupSchemeOver (.of k)] := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [lift_fst, Category.assoc, whiskerLeft_fst, rightUnitor_inv_fst,
            Category.comp_id]
        · simp only [lift_snd, Category.assoc, whiskerLeft_snd, rightUnitor_inv_snd_assoc,
            comp_toUnit_assoc, Hom.one_def]
      rw [h, Category.assoc, Category.assoc]
      exact (congrArg (x ≫ ·) hunit').trans (Category.comp_id x)
    act_mul {T} x g h := by
      rw [Hom.mul_def, ← lift_whiskerLeft, ← lift_whiskerRight, ← lift_lift_associator_inv,
        Category.assoc, Category.assoc, Category.assoc]
      have hassoc'' : c₄c₆Chart k ◁ μ[multiplicativeGroupSchemeOver (.of k)] ≫
          Functor.LaxMonoidal.μ (algSpec (CommRingCat.of k))
            (op (CommAlgCat.of (CommRingCat.of k) (c₄c₆Ring k)))
            (op (CommAlgCat.of (CommRingCat.of k) k[T;T⁻¹])) ≫
          (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (c₄c₆Coaction k)).op =
        (α_ (c₄c₆Chart k) _ _).inv ≫ (Functor.LaxMonoidal.μ (algSpec (CommRingCat.of k))
            (op (CommAlgCat.of (CommRingCat.of k) (c₄c₆Ring k)))
            (op (CommAlgCat.of (CommRingCat.of k) k[T;T⁻¹])) ≫
          (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (c₄c₆Coaction k)).op) ▷ _ ≫
          Functor.LaxMonoidal.μ (algSpec (CommRingCat.of k))
            (op (CommAlgCat.of (CommRingCat.of k) (c₄c₆Ring k)))
            (op (CommAlgCat.of (CommRingCat.of k) k[T;T⁻¹])) ≫
          (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (c₄c₆Coaction k)).op := hassoc'
      exact congrArg (lift x (lift g h) ≫ ·) hassoc'' }

/-- The `𝔾ₘ`-action on `Spec k[c₄, c₆, Δ⁻¹]` with comorphism `c_j ↦ c_j ⊗ T^j`, over any `k`.
See more: Behrens, Topological modular and automorphic forms, p. 11, prose.
Catalogue: ht-con-presentation-of-mell-away-from-2-and-3-as-a-quotient-stack. -/
def C₄C₆GmAction.ofCoaction : C₄C₆GmAction k where
  toRightActObj := C₄C₆GmAction.rightActObj k
  act_left := rfl

/-- `Spec(k[c₄, c₆, Δ⁻¹]) // 𝔾ₘ` over `Spec k` for the action `c_j ↦ λ^j c_j`; for `k = ℤ[1/6]`
it presents `(M_ell)_{ℤ[1/6]}`.
See more: Behrens, Topological modular and automorphic forms, p. 11, prose.
Catalogue: ht-con-presentation-of-mell-away-from-2-and-3-as-a-quotient-stack. -/
abbrev C₄C₆GmAction.quotientStack : Type (u + 1) :=
  letI := C₄C₆GmAction.rightActObj k
  Scheme.HomotopyOrbit (multiplicativeGroupSchemeOver (.of k)) (c₄c₆Chart k)

end WeierstrassCurve

namespace AlgebraicGeometry.EllipticCurve

/-- A generalized elliptic curve over `R` (Deligne–Rapoport): a proper flat finitely presented
curve, geometrically connected, whose largest smooth open `C^sm` is a group acting on `C`. Each
geometric fibre is smooth or a Néron `n`-gon: `C^sm(K̄) ≅ K̄ˣ × ℤ/n`, with `n` non-smooth points,
permuted transitively by `C^sm(K̄)` (Deligne–Rapoport's rotation axiom, DR II.1.12(c)), each an
ordinary double point (the fibre's completed local ring there is `K̄⟦x,y⟧/(xy)`), so the fibre
is reduced. The commutativity of `C^sm` (DR II.1.12(a)) is not imposed.
See more: Behrens, Topological modular and automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-deligne-mumford-compactification-of-the-moduli-stack-of-elli. -/
structure Generalized (R : CommRingCat.{u}) where
  /-- The curve `C → Spec R`. -/
  curve : Over (Spec R)
  /-- The smooth locus `C^sm`. -/
  smoothLocus : Over (Spec R)
  /-- The open immersion `C^sm ⟶ C`. -/
  incl : smoothLocus ⟶ curve
  isProper : IsProper curve.hom
  flat : Flat curve.hom
  locallyOfFinitePresentation : LocallyOfFinitePresentation curve.hom
  geometricallyConnected : GeometricallyConnected curve.hom
  [isOpenImmersion : IsOpenImmersion incl.left]
  smooth : SmoothOfRelativeDimension 1 smoothLocus.hom
  le_opensRange {U : Scheme.{u}} (j : U ⟶ curve.left) [IsOpenImmersion j] :
    Smooth (j ≫ curve.hom) → j.opensRange ≤ incl.left.opensRange
  /-- The group law on `C^sm`. -/
  [grpObj : GrpObj smoothLocus]
  /-- The action `C^sm ×_R C ⟶ C`. -/
  [modObj : ModObj smoothLocus curve]
  smul_incl : smoothLocus ◁ incl ≫ ModObj.smul (M := smoothLocus) (X := curve) = μ ≫ incl
  fibre (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec R) :
    (∀ x : Over.mk s ⟶ curve, ∃ y, y ≫ incl = x) ∨ ∃ n : ℕ, 0 < n ∧
      Nonempty ((Over.mk s ⟶ smoothLocus) ≃* Kˣ × Multiplicative (ZMod n)) ∧
      Nat.card {x : Over.mk s ⟶ curve // ¬∃ y, y ≫ incl = x} = n ∧
      (∀ x x' : Over.mk s ⟶ curve, (¬∃ y, y ≫ incl = x) → (¬∃ y, y ≫ incl = x') →
        ∃ g : Over.mk s ⟶ smoothLocus, lift g x ≫ ModObj.smul (M := smoothLocus) = x') ∧
      ∀ x : Over.mk s ⟶ curve, (¬∃ y, y ≫ incl = x) →
        let S := (pullback curve.hom s).presheaf.stalk
          (pullback.lift x.left (𝟙 _)
            (by simp only [Over.mk_left, Over.w, Over.mk_hom, Category.id_comp])
            (IsLocalRing.closedPoint K))
        Nonempty (AdicCompletion (IsLocalRing.maximalIdeal S) S ≃+* MvPowerSeries (Fin 2) K ⧸
          Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K)})

attribute [instance] Generalized.isOpenImmersion Generalized.grpObj Generalized.modObj

/-- A map of generalized elliptic curves: maps of curves and smooth loci, a homomorphism on `C^sm`,
equivariant for the actions.
See more: Behrens, Topological modular and automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-deligne-mumford-compactification-of-the-moduli-stack-of-elli. -/
@[ext]
structure Generalized.Hom {R : CommRingCat.{u}} (C D : Generalized R) where
  /-- The map of curves. -/
  map : C.curve ⟶ D.curve
  /-- Its restriction to the smooth loci. -/
  smoothMap : C.smoothLocus ⟶ D.smoothLocus
  incl_comp : C.incl ≫ map = smoothMap ≫ D.incl
  [isMonHom : IsMonHom smoothMap]
  smul_comp : (smoothMap ⊗ₘ map) ≫ ModObj.smul (M := D.smoothLocus) (X := D.curve) =
    ModObj.smul (M := C.smoothLocus) (X := C.curve) ≫ map

attribute [instance] Generalized.Hom.isMonHom

/-- The category of generalized elliptic curves over `R`.
See more: Behrens, Topological modular and automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-deligne-mumford-compactification-of-the-moduli-stack-of-elli. -/
instance (R : CommRingCat.{u}) : Category (Generalized R) where
  Hom := Generalized.Hom
  id C := ⟨𝟙 _, 𝟙 _, by simp only [Category.comp_id, Category.id_comp],
    by simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.map ≫ g.map, f.smoothMap ≫ g.smoothMap,
    by rw [reassoc_of% f.incl_comp, g.incl_comp, Category.assoc],
    by rw [← tensorHom_comp_tensorHom, Category.assoc, g.smul_comp, reassoc_of% f.smul_comp]⟩
  id_comp f := Generalized.Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id f := Generalized.Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc f g h := Generalized.Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- `M̄_ell(R)`: generalized elliptic curves over `R` with irreducible geometric fibres (smooth or
a Néron `1`-gon: at most one non-smooth `K̄`-point), and their isomorphisms. This is
Deligne–Rapoport's proper Deligne–Mumford `M̄_ell` [DR73]; `n`-gons with `n > 1` are excluded.
See more: Behrens, Topological modular and automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-deligne-mumford-compactification-of-the-moduli-stack-of-elli. -/
abbrev compactifiedModuli (R : CommRingCat.{u}) : Type (u + 1) :=
  Core (ObjectProperty.FullSubcategory fun C : Generalized R =>
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec R),
      Nat.card {x : Over.mk s ⟶ C.curve // ¬∃ y, y ≫ C.incl = x} ≤ 1)

/-- `Ĝ_m(T)`: the `x : T ⟶ 𝔾ₘ` over `Spec R` equal to `1` at every field-valued point.
See more: Behrens, Topological modular and automorphic forms, p. 30, unnumbered.
Catalogue: ht-def-moduli-stack-of-trivialized-elliptic-curves-m-triv-ell. -/
def formalMultiplicativePoints (R : CommRingCat.{u}) (T : Over (Spec R)) :
    Subgroup (T ⟶ multiplicativeGroupSchemeOver R) where
  carrier := {x | ∀ (K : Type u) [Field K] (s : Spec (.of K) ⟶ Spec R) (k : Over.mk s ⟶ T),
    k ≫ x = 1}
  one_mem' := fun K _ s k => MonObj.comp_one k
  mul_mem' := fun {x y} hx hy K _ s k => by rw [MonObj.comp_mul, hx K s k, hy K s k, mul_one]
  inv_mem' := fun {x} hx K _ s k => by rw [GrpObj.comp_inv, hx K s k, inv_one]

/-- `Ĝ_m`, the completion of `𝔾ₘ` at `1`, as the group functor `T ↦ Ĝ_m(T)` on `R`-schemes.
See more: Behrens, Topological modular and automorphic forms, p. 30, unnumbered.
Catalogue: ht-def-moduli-stack-of-trivialized-elliptic-curves-m-triv-ell. -/
def formalMultiplicativeGroup (R : CommRingCat.{u}) : (Over (Spec R))ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (formalMultiplicativePoints R T.unop)
  map {T T'} f := GrpCat.ofHom
    { toFun x := ⟨f.unop ≫ x.1, fun K _ s k => by
        rw [← Category.assoc]; exact x.2 K s (k ≫ f.unop)⟩
      map_one' := Subtype.ext (MonObj.comp_one _)
      map_mul' x y := Subtype.ext (MonObj.comp_mul _ _ _) }
  map_id _ := GrpCat.ext fun x => Subtype.ext (Category.id_comp x.1)
  map_comp f g := GrpCat.ext fun x => Subtype.ext (Category.assoc g.unop f.unop x.1)

attribute [local instance] grpObj

/-- An object of `M^triv_ell(R) = M_ell(R) ×_{M_fg(R)} Spec ℤ(R)`: `E` with `τ : Ê ≅ Ĝ_m`.
See more: Behrens, Topological modular and automorphic forms, p. 30, unnumbered.
Catalogue: ht-def-moduli-stack-of-trivialized-elliptic-curves-m-triv-ell. -/
structure Trivialized (R : CommRingCat.{u}) where
  /-- The elliptic curve. -/
  E : EllipticCurve R
  /-- The trivialization `τ : Ê ≅ Ĝ_m`. -/
  triv : E.formalGroup ≅ formalMultiplicativeGroup R

/-- A map of trivialized elliptic curves: an isomorphism `f : E ≅ E'` with `τ' ∘ f̂ = τ`.
See more: Behrens, Topological modular and automorphic forms, p. 30, unnumbered.
Catalogue: ht-def-moduli-stack-of-trivialized-elliptic-curves-m-triv-ell. -/
@[ext]
structure Trivialized.Hom {R : CommRingCat.{u}} (X Y : Trivialized R) where
  /-- The isomorphism of elliptic curves. -/
  iso : X.E ≅ Y.E
  triv_comp (T : Over (Spec R)) (x : X.E.formalPoints T) (y : Y.E.formalPoints T) :
    (y : T ⟶ Y.E.obj.right) =
        (x : T ⟶ X.E.obj.right) ≫ ((ObjectProperty.ι _).map iso.hom).right →
      (Y.triv.hom.app (op T)).hom y = (X.triv.hom.app (op T)).hom x

/-- `M^triv_ell(R)`: trivialized elliptic curves over `R` and their (iso)morphisms.
See more: Behrens, Topological modular and automorphic forms, p. 30, unnumbered.
Catalogue: ht-def-moduli-stack-of-trivialized-elliptic-curves-m-triv-ell. -/
instance (R : CommRingCat.{u}) : Category (Trivialized R) where
  Hom := Trivialized.Hom
  id X := ⟨Iso.refl _, fun T x y h => by
    obtain rfl : y = x := Subtype.ext (h.trans (by
      simp only [ObjectProperty.ι_obj, Iso.refl_hom, ObjectProperty.ι_map,
        ObjectProperty.FullSubcategory.id_hom, Under.id_right, Category.comp_id]))
    rfl⟩
  comp {X Y Z} f g := ⟨f.iso ≪≫ g.iso, fun T x z h => by
    have hy : ∀ (K : Type u) [Field K] (s : Spec (.of K) ⟶ Spec R) (k : Over.mk s ⟶ T),
        k ≫ (x : T ⟶ X.E.obj.right) ≫ ((ObjectProperty.ι _).map f.iso.hom).right =
          (1 : Over.mk s ⟶ Y.E.obj.right) := by
      intro K _ s k
      have hX : η[X.E.obj.right] = X.E.obj.hom := Classical.choose_spec X.E.property.2.2.2
      have hY : η[Y.E.obj.right] = Y.E.obj.hom := Classical.choose_spec Y.E.property.2.2.2
      rw [← Category.assoc, x.2 K s k, Hom.one_def, Hom.one_def, Category.assoc, hX, hY]
      exact congrArg (_ ≫ ·) (Under.w ((ObjectProperty.ι _).map f.iso.hom))
    rw [g.triv_comp T ⟨_, hy⟩ z (by
      simpa only [ObjectProperty.ι_obj, ObjectProperty.ι_map, Category.assoc, Iso.trans_hom,
        ObjectProperty.FullSubcategory.comp_hom, Under.comp_right] using h),
      f.triv_comp T x ⟨_, hy⟩ rfl]⟩
  id_comp f := Trivialized.Hom.ext (Iso.refl_trans _)
  comp_id f := Trivialized.Hom.ext (Iso.trans_refl _)
  assoc f g h := Trivialized.Hom.ext (Iso.trans_assoc _ _ _)

end AlgebraicGeometry.EllipticCurve

end
