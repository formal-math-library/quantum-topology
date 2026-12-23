import Canon.Lemmas.ComplementaryLemmas.GeneralizedEllipticCurve.ThickLine
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The action of the multiplicative group on the thick line

The multiplicative group scales the coordinate of the projective line with two thickened points.  On
the product with an affine scheme `Spec R` the action is a map of thick lines over `R`, one for each
unit of `R`; the axioms of an action follow from the composition of these maps.

## Main definitions

* `ComplementaryLemmas.ThickLine.torus`: the multiplicative group over `K`.
* `ComplementaryLemmas.ThickLine.curve`: the thick line over `K`.
* `ComplementaryLemmas.ThickLine.unitAt`: the unit that belongs to a point of the multiplicative group.
* `ComplementaryLemmas.ThickLine.smul`: the action.

## Main results

* `ComplementaryLemmas.ThickLine.lift_smul`: the action in terms of units.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open LaurentPolynomial (T)
open WebsterWilliamson
open scoped LaurentPolynomial MonObj TensorProduct

noncomputable section

namespace ComplementaryLemmas.ThickLine

variable (K : Type u) [CommRing K] (R : Type u) [CommRing R] [Algebra K R]

/-- The multiplicative group over `K`, the spectrum of the Laurent polynomials. -/
abbrev torus : Over (Spec (.of K)) := (Spec (.of K[T;T⁻¹])).asOver (Spec (.of K))

/-- The thick line over `K`. -/
def curve : Over (Spec (.of K)) := Over.mk (toBase K K)

/-- The thick line over `R`, as a scheme over `K`. -/
def family : Over (Spec (.of K)) :=
  Over.mk (toBase K R ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)))

/-- Its projection to `Spec R`. -/
def familyBase : family K R ⟶ (Spec (.of R)).asOver (Spec (.of K)) :=
  Over.homMk (toBase K R) rfl

variable {K R}

/-- The map from the thick line over `R` to the one over `K` that multiplies the coordinate by
`w`. -/
def act (w : Rˣ) : family K R ⟶ curve K :=
  Over.homMk (scale (Algebra.ofId K R) w) (scale_toBase _ _)

variable (K R)

/-- The thick line over `R` is the product of `Spec R` and the thick line over `K`. -/
theorem isIso_lift : IsIso (lift (familyBase K R) (act 1)) := by
  have h : IsIso ((Over.forget (Spec (.of K))).map (lift (familyBase K R) (act 1))) := by
    change IsIso (lift (familyBase K R) (act 1)).left
    rw [Over.lift_left]
    exact inferInstanceAs (IsIso (isPullback_scale (Algebra.ofId K R)).flip.isoPullback.hom)
  exact isIso_of_reflects_iso _ (Over.forget (Spec (.of K)))

variable {K R}

/-- The algebra homomorphism that belongs to a point of the multiplicative group. -/
def homAt (g : (Spec (.of R)).asOver (Spec (.of K)) ⟶ torus K) :
    K[T;T⁻¹] →ₐ[K] R :=
  ((Spec.mapMulEquiv (R := K) (S := K[T;T⁻¹]) (T := R)).symm g).ofConv

/-- A point of the multiplicative group is the map of spectra of its algebra homomorphism. -/
theorem specMap_homAt
    (g : (Spec (.of R)).asOver (Spec (.of K)) ⟶ torus K) :
    Spec.map (CommRingCat.ofHom (homAt g).toRingHom) = g.left :=
  congrArg (fun f => f.left) ((Spec.mapMulEquiv (R := K) (S := K[T;T⁻¹])).apply_symm_apply g)

/-- The unit given by a point of the multiplicative group. -/
def unitAt (g : (Spec (.of R)).asOver (Spec (.of K)) ⟶ torus K) :
    Rˣ :=
  Units.map (homAt g : K[T;T⁻¹] →* R) (laurentUnit K)

variable (K R) in
/-- The unit of the group, evaluated at the coordinate. -/
theorem homAt_one : homAt (1 : (Spec (.of R)).asOver (Spec (.of K)) ⟶
    torus K) (T 1) = 1 := by
  rw [homAt, map_one]
  simp

/-- A product in the group, evaluated at the coordinate. -/
theorem homAt_mul
    (g h : (Spec (.of R)).asOver (Spec (.of K)) ⟶ torus K) :
    homAt (g * h) (T 1) = homAt g (T 1) * homAt h (T 1) := by
  rw [homAt, map_mul]
  refine (AlgHom.convMul_apply _ _ _).trans ?_
  rw [LaurentPolynomial.comul_T]
  exact Algebra.TensorProduct.lift_tmul _ _ _ _ _

variable (K R) in
/-- The unit of the group belongs to the unit one. -/
theorem unitAt_one : unitAt (1 : (Spec (.of R)).asOver (Spec (.of K)) ⟶
    torus K) = 1 :=
  Units.ext (homAt_one K R)

/-- The product in the group is the product of units. -/
theorem unitAt_mul
    (g h : (Spec (.of R)).asOver (Spec (.of K)) ⟶ torus K) :
    unitAt (g * h) = unitAt g * unitAt h :=
  Units.ext (homAt_mul g h)

variable (K) in
/-- The action of the multiplicative group on the thick line. -/
def smul : torus K ⊗ curve K ⟶ curve K :=
  haveI := isIso_lift K K[T;T⁻¹]
  inv (lift (familyBase K K[T;T⁻¹]) (act 1)) ≫ act (laurentUnit K)

/-- A point of the group multiplies the coordinate by its unit. -/
theorem lift_smul
    (g : (Spec (.of R)).asOver (Spec (.of K)) ⟶ torus K) (w : Rˣ) :
    lift (familyBase K R ≫ g) (act w) ≫ smul K = act (unitAt g * w) := by
  have h0 (φ : K →ₐ[K] R) : φ = Algebra.ofId K R := Subsingleton.elim _ _
  let f : family K R ⟶ family K K[T;T⁻¹] := Over.homMk (scale (homAt g) w) (by
    refine (scale_toBase_assoc _ _ _).trans (congrArg (toBase K R ≫ ·) ?_)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (homAt g).comp_algebraMap)
  have hf : lift (familyBase K R ≫ g) (act w) = f ≫ lift (familyBase K K[T;T⁻¹]) (act 1) := by
    rw [comp_lift]
    refine congrArg₂ lift (Over.OverMorphism.ext ?_) (Over.OverMorphism.ext ?_)
    · exact ((scale_toBase _ _).trans (congrArg (toBase K R ≫ ·) (specMap_homAt g))).symm
    · refine Eq.trans ?_ (scale_comp _ _ _ _).symm
      rw [h0 ((homAt g).comp _), map_one, mul_one]
      rfl
  have := isIso_lift K K[T;T⁻¹]
  rw [hf, smul, Category.assoc, IsIso.hom_inv_id_assoc]
  refine Over.OverMorphism.ext ((scale_comp _ _ _ _).trans ?_)
  rw [h0 ((homAt g).comp _), mul_comm]
  rfl

/-- The unit of the group acts as the identity. -/
theorem one_smul' : η[torus K] ▷ curve K ≫ smul K =
    (λ_ (curve K)).hom := by
  have h1 : (act (1 : Kˣ)).left = 𝟙 (scheme K K) := scale_id
  have h : act (1 : Kˣ) ≫ (λ_ (curve K)).inv ≫ η ▷ curve K ≫ smul K = act 1 := by
    have := lift_smul (R := K) (1 : _ ⟶ torus K) 1
    rw [unitAt_one, mul_one] at this
    refine Eq.trans ?_ this
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ smul K) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, Category.assoc, whiskerRight_fst, leftUnitor_inv_fst_assoc, lift_fst,
        Hom.one_def, comp_toUnit_assoc, comp_toUnit_assoc]
    · rw [Category.assoc, Category.assoc, whiskerRight_snd, leftUnitor_inv_snd, lift_snd,
        Category.comp_id]
  refine (cancel_epi (λ_ (curve K)).inv).1 ?_
  rw [Iso.inv_hom_id]
  refine Over.OverMorphism.ext ?_
  have := congrArg (fun f => f.left) h
  rw [Over.comp_left, h1] at this
  exact (Category.id_comp _).symm.trans this

variable (K) in
/-- The product of two multiplicative groups is affine. -/
def pairs : (Spec (.of (K[T;T⁻¹] ⊗[K] K[T;T⁻¹]))).asOver (Spec (.of K)) ⟶
    torus K ⊗ torus K :=
  let : (algSpec (CommRingCat.of K)).Braided := braidedAlgSpec
  Functor.OplaxMonoidal.δ (algSpec (.of K)) (.op (.of K K[T;T⁻¹])) (.op (.of K K[T;T⁻¹]))

/-- The comparison map of the product is an isomorphism. -/
instance : IsIso (pairs K) :=
  let : (algSpec (CommRingCat.of K)).Braided := braidedAlgSpec
  inferInstanceAs (IsIso (Functor.OplaxMonoidal.δ (algSpec (.of K)) _ _))

/-- A product in the group acts as the composite. -/
theorem mul_smul' : μ[torus K] ▷ curve K ≫ smul K =
    (α_ _ _ _).hom ≫ torus K ◁ smul K ≫ smul K := by
  let A := K[T;T⁻¹] ⊗[K] K[T;T⁻¹]
  have := isIso_lift K A
  let j := lift (familyBase K A) (act 1) ≫ pairs K ▷ curve K
  let g := pairs K ≫ fst _ _
  let h := pairs K ≫ snd _ _
  have hgh : pairs K = lift g h := (lift_comp_fst_snd _).symm
  have hj : j = lift (familyBase K A ≫ pairs K) (act 1) := lift_whiskerRight _ _ _
  refine (cancel_epi j).1 ?_
  have hl : j ≫ μ[torus K] ▷ curve K ≫ smul K =
      act (unitAt g * unitAt h) := by
    have := lift_smul (g * h) 1
    rw [mul_one, unitAt_mul] at this
    rw [← this, hj, lift_whiskerRight_assoc, Category.assoc, Hom.mul_def, ← hgh]
  have hr : j ≫ (α_ _ _ _).hom ≫ torus K ◁ smul K ≫ smul K =
      act (unitAt g * unitAt h) := by
    have := lift_smul h 1
    rw [mul_one] at this
    rw [← lift_smul, ← this, hj, hgh, comp_lift, lift_lift_associator_hom_assoc,
      lift_whiskerLeft_assoc]
  rw [hl, hr]

/-- The multiplicative group acts on the thick line. -/
instance : ModObj (torus K) (curve K) where
  smul := smul K
  one_smul := one_smul'
  mul_smul := mul_smul'

end ComplementaryLemmas.ThickLine
