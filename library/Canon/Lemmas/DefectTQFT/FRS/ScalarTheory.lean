/-
A theory on the scalar category which reads the numbers on the coupons.
-/
import Canon.DefectTQFT.FRS.Correlator
import Canon.Lemmas.TensorCat.ScalarPoint
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Reading the numbers on coupons

In the category with one object and the scalars as morphisms the unit is a special symmetric
Frobenius algebra all of whose structure maps are `1`.  Multiplying the numbers on the coupons of
a decorated cobordism gives maps between lines; on a cobordism of the construction of Fuchs,
Runkel and Schweigert they multiply by the product of the fields.

## Main definitions

* `DefectTQFT.FRS.ScalarTheory.couponNumber M`: the product of the numbers on the coupons.
* `DefectTQFT.FRS.ScalarTheory.map`, `DefectTQFT.FRS.ScalarTheory.unit`: the maps between lines.

## Main results

* `DefectTQFT.FRS.ScalarTheory.couponNumber_eq_prod`: on a cobordism of the construction the
  number is the product of the fields.
-/

noncomputable section

universe w

open CategoryTheory MonoidalCategory Set DGGPR
open scoped ContDiff Manifold

namespace TensorCat.ScalarPoint

variable {k : Type w} [CommRing k]

/-- The symmetry is the scalar one. -/
instance : BraidedCategory (ScalarPoint k) where
  braiding _ _ := Iso.refl _
  braiding_naturality_right _ _ _ f := (mul_one (f : k)).trans (one_mul (f : k)).symm
  braiding_naturality_left f _ := (mul_one (f : k)).trans (one_mul (f : k)).symm
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl

/-- The object is its own right dual, with pairings `1`. -/
instance : RightRigidCategory (ScalarPoint k) where
  rightDual X :=
    { rightDual := X
      exact :=
        { coevaluation' := (1 : k)
          evaluation' := (1 : k)
          coevaluation_evaluation' := by exact congrArg ((1 : k) * ·) (mul_one (1 : k))
          evaluation_coevaluation' := by exact congrArg ((1 : k) * ·) (mul_one (1 : k)) } }

/-- The object is a Frobenius algebra with all maps `1`. -/
instance (X : ScalarPoint k) : FrobeniusObj X where
  one := (1 : k)
  mul := (1 : k)
  counit := (1 : k)
  comul := (1 : k)
  one_mul := hom_ext (P := X) (Q := X) (mul_one (1 : k))
  mul_one := hom_ext (P := X) (Q := X) (mul_one (1 : k))
  mul_assoc := congrArg ((1 : k) * ·) (mul_one (1 : k)).symm
  counit_comul := mul_one (1 : k)
  comul_counit := mul_one (1 : k)
  comul_assoc := congrArg ((1 : k) * ·) (mul_one (1 : k)).symm
  mul_comul := congrArg ((1 : k) * ·) (mul_one (1 : k)).symm
  mul_comul' := congrArg ((1 : k) * ·) (mul_one (1 : k)).symm

end TensorCat.ScalarPoint

namespace DefectTQFT.FRS.ScalarTheory

open TensorCat ScalarPoint RibbonGraphB

variable {k : Type} [Field k]

/-- A coupon's image and number. -/
def couponData {Y : Type} (w : (unitSquare → Y) × Arrow (ScalarPoint k)) : Set Y × k :=
  (range w.1, scalar w.2.hom)

/-- The product of the numbers on the coupons of `M`, parametrisations of one coupon counted
once. -/
def couponNumber {S T : DecoratedSurface (ScalarPoint k)} (M : DecoratedCobordism S T) : k :=
  ∏ᶠ x ∈ couponData '' M.graph.figure.2, x.2

/-- All surfaces have the line. -/
abbrev obj (_ : DecoratedSurface (ScalarPoint k)) : ModuleCat.{0} k := 𝟙_ (ModuleCat.{0} k)

/-- A cobordism multiplies by its number. -/
def map {S T : DecoratedSurface (ScalarPoint k)} (M : DecoratedCobordism S T) :
    obj S ⟶ obj T :=
  couponNumber M • 𝟙 _

/-- The line of the empty surface is the unit. -/
abbrev unit : 𝟙_ (ModuleCat.{0} k) ≅ obj (k := k) DecoratedSurface.empty :=
  Iso.refl _

theorem fillingVector_eq {S : DecoratedSurface (ScalarPoint k)}
    (M : DecoratedCobordism DecoratedSurface.empty S) :
    fillingVector map unit M = couponNumber M := by
  simp [fillingVector, map]

theorem range_eq_of_isSameCoupon {Y : Type*} {w w' : unitSquare → Y} (h : IsSameCoupon w w') :
    range w' = range w := by
  obtain ⟨ρ, hρ, -, -⟩ := h
  rw [show w' = w ∘ ρ from funext hρ, range_comp, ρ.surjective.range_eq, image_univ]

/-- If the coupons of `M`, read through an injective map, are squares with distinct images and
numbers `a`, the number of `M` is the product of `a`. -/
theorem couponNumber_eq_of_coupons {S T : DecoratedSurface (ScalarPoint k)}
    (M : DecoratedCobordism S T) {Y ι : Type} [Fintype ι] {e : M.toBordismB.carrier → Y}
    (he : Function.Injective e) (a : ι → k) (R : ι → Set Y) (hR : Function.Injective R)
    (hsub : ∀ w ∈ M.graph.figure.2, ∃ i, e '' range w.1 = R i ∧ scalar w.2.hom = a i)
    (hex : ∀ i, ∃ w ∈ M.graph.figure.2, e '' range w.1 = R i ∧ scalar w.2.hom = a i) :
    couponNumber M = ∏ i, a i := by
  let g : Set M.toBordismB.carrier × k → Set Y × k := fun x => (e '' x.1, x.2)
  have hg : Function.Injective g := fun x y h =>
    Prod.ext (he.image_injective (congrArg Prod.fst h)) (congrArg Prod.snd h :)
  have himage : g '' (couponData '' M.graph.figure.2) = range fun i => (R i, a i) := by
    ext x
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      obtain ⟨i, h₁, h₂⟩ := hsub w hw
      exact ⟨i, ((Prod.ext h₁ h₂ : (e '' range w.1, scalar w.2.hom) = (R i, a i))).symm⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨w, hw, h₁, h₂⟩ := hex i
      exact ⟨_, ⟨w, hw, rfl⟩,
        (Prod.ext h₁ h₂ : (e '' range w.1, scalar w.2.hom) = (R i, a i))⟩
  calc couponNumber M = ∏ᶠ x ∈ g '' (couponData '' M.graph.figure.2), x.2 :=
        (finprod_mem_image (f := Prod.snd) (fun x _ y _ h => hg h)).symm
    _ = ∏ᶠ x ∈ range fun i => (R i, a i), x.2 := by rw [himage]
    _ = ∏ᶠ i, a i := finprod_mem_range fun i j h => hR (congrArg Prod.fst h)
    _ = ∏ i, a i := finprod_eq_prod_of_fintype _

section FRS

variable {A : ScalarPoint k} {X : WorldSheet k A}

/-- The number on a coupon of each kind. -/
def kindNumber : CouponKind X → k
  | .bulkField b => scalar (X.bulkField b)
  | .boundaryField b => scalar (X.bdryField b)
  | _ => 1

theorem scalar_morphism (K : CouponKind X) : scalar K.morphism.hom = kindNumber K := by
  cases K with
  | vertex => exact (mul_one _).trans (mul_one _)
  | edge => exact mul_one _
  | pair _ => exact mul_one _
  | bulkField b => exact one_mul _
  | boundaryField b => rfl
  | boundaryVertex x =>
    have h := congrArg (scalar (P := A) (Q := A))
      (ModObj.one_smul (M := A) (X.segmentLabel x).X)
    have h' : scalar (P := A) (Q := A)
        (ModObj.smul (M := A) (X := (X.segmentLabel x).X) : A ⊗ (X.segmentLabel x).X ⟶ _) = 1 :=
      (one_mul _).symm.trans h
    show scalar (boundaryVertexMorphism A (X.segmentLabel x).X) = 1
    simp only [boundaryVertexMorphism, pairMorphism, scalar_comp, scalar_whiskerLeft,
      scalar_whiskerRight, scalar_associator_hom, scalar_leftUnitor_inv]
    exact (congrArg (_ * ·) (congrArg (_ * ·) (congrArg (_ * ·) h'))).trans (by
      show (1 : k) * ((1 * 1) * (1 * 1)) = 1
      simp)

theorem prod_kindNumber {N : Network X} (h : N.IsAssembled) :
    ∏ c, kindNumber (N.kind c) =
      (∏ b, scalar (X.bulkField b)) * ∏ b, scalar (X.bdryField b) := by
  classical
  have hsplit : ∀ K : CouponKind X, kindNumber K =
      (∏ b, if K = .bulkField b then scalar (X.bulkField b) else 1) *
        ∏ b, if K = .boundaryField b then scalar (X.bdryField b) else 1 := by
    rintro (_ | _ | _ | b | _ | b) <;>
      simp [kindNumber, CouponKind.bulkField.injEq, CouponKind.boundaryField.injEq]
  rw [Finset.prod_congr rfl fun c _ => hsplit (N.kind c), Finset.prod_mul_distrib]
  congr 1 <;> rw [Finset.prod_comm] <;> refine Finset.prod_congr rfl fun b _ => ?_
  · obtain ⟨c, hc, hu⟩ := h.2.1 b
    rw [Fintype.prod_eq_single c fun d hd => if_neg fun hb => hd (hu d hb), if_pos hc]
  · obtain ⟨c, hc, hu⟩ := h.2.2.2.1 b
    rw [Fintype.prod_eq_single c fun d hd => if_neg fun hb => hd (hu d hb), if_pos hc]

/-- On a cobordism of the construction the number is the product of all fields. -/
theorem couponNumber_eq_prod {D : Double X}
    {M : DecoratedCobordism DecoratedSurface.empty D.surface} (h : IsFRSCobordism D M) :
    couponNumber M = (∏ b, scalar (X.bulkField b)) * ∏ b, scalar (X.bdryField b) := by
  obtain ⟨-, e, N, he, hN, -, hc⟩ := h
  have hcoupon : ∀ c, scalar (N.colouring.coupon c) = kindNumber (N.kind c) := fun c => by
    obtain ⟨_, _, -, -, -, hm⟩ := hN.1.1 c
    rw [← scalar_morphism, ← hm]
    rfl
  rw [← prod_kindNumber hN.1]
  refine couponNumber_eq_of_coupons M he.injective _
    (fun c => range fun q : unitSquare => (N.plaque c (q : ℝ × ℝ), (0 : ℝ))) (fun c d h => ?_)
    (fun w hw => ?_) fun c => ?_
  · obtain ⟨q, hq⟩ := (congrFun h (N.plaque c (0, 0), (0 : ℝ))).mp
      ⟨⟨(0, 0), by simp [unitSquare]⟩, rfl⟩
    exact (N.plaque_injective d c _ q.2 (0, 0) (by simp [unitSquare])
      (congrArg Prod.fst hq)).1.symm
  · have hw' : (e ∘ w.1, w.2) ∈ N.couponFigure := hc ▸ mem_image_of_mem _ hw
    obtain ⟨c, hf, hs⟩ := hw'
    refine ⟨c, by rw [← range_comp]; exact range_eq_of_isSameCoupon hs, ?_⟩
    rw [← hcoupon, show w.2 = _ from hf]
    rfl
  · have hmem : ((fun q : unitSquare => (N.plaque c (q : ℝ × ℝ), (0 : ℝ))),
        Arrow.mk (N.colouring.coupon c)) ∈ N.couponFigure :=
      ⟨c, rfl, Homeomorph.refl _, fun _ => rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩,
        fun _ _ _ _ h => h⟩
    rw [← hc] at hmem
    obtain ⟨w, hw, hwe⟩ := hmem
    refine ⟨w, hw, by rw [← range_comp]; exact congrArg (fun p => range p.1) hwe, ?_⟩
    rw [← hcoupon, show w.2 = _ from (congrArg Prod.snd hwe :)]
    rfl

end FRS

end DefectTQFT.FRS.ScalarTheory

end
