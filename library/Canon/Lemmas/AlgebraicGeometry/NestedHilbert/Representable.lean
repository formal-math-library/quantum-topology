/-
The nested punctual Hilbert functor is represented by a projective scheme.
-/
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Relative
import Canon.Lemmas.AlgebraicGeometry.NestedHilbert.Coordinates
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# The nested punctual Hilbert scheme

Let `R` be an algebra over `k` with an ideal `𝔪` such that `R/𝔪^N` is free of finite rank.  The
functor of the families of nested pairs of ideals of `R` is represented by a closed subscheme of the
product of two Grassmannians.

## Main results

* `NestedHilbert.exists_isClosedImmersion_isPair`: the closed subscheme.
* `NestedHilbert.exists_functor_iso`: it represents the functor.
-/

open TensorProduct AlgebraicGeometry CategoryTheory CategoryTheory.Limits Grassmannian
open scoped Matrix

universe u

namespace NestedHilbert

variable {k : Type u} [CommRing k] {ι : Type u} [Fintype ι] {R : Type u} [CommRing R]
  {𝔪 : Ideal R} {N a b : ℕ}

/-- The pullback of a point of the Grassmannian. -/
theorem pointsEquiv_basePointMap {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] [Algebra A B] [IsScalarTower k A B] (x : BasePoint (toBase k ι a) A) :
    (pointsEquiv k ι a B (x.map (IsScalarTower.toAlgHom k A B))).1 =
      extendSubmodule B (pointsEquiv k ι a A x).1 :=
  pointsEquiv_map (IsScalarTower.toAlgHom k A B) x (x.map _).2

/-- **The nested pairs form a closed subscheme** of the product of two Grassmannians. -/
theorem exists_isClosedImmersion_isPair (M : R → Matrix ι ι k) (𝔪 : Ideal R) (a b : ℕ) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ pullback (toBase k ι a) (toBase k ι b)), IsClosedImmersion i ∧
      ∀ (A : Type u) [CommRing A] [Algebra k A] (x : BasePoint (toBase k ι a) A)
        (y : BasePoint (toBase k ι b) A),
        (∃ h, h ≫ i = pullback.lift x.1 y.1 (x.2.trans y.2.symm)) ↔
          IsPair M 𝔪 (pointsEquiv k ι a A x).1 (pointsEquiv k ι b A y).1 := by
  classical
  obtain ⟨Z, i, hi, -, h⟩ := exists_projective_of_closedCondition b (toBase k ι a)
    (fun A _ _ x N ↦ IsPair M 𝔪 (pointsEquiv k ι a A x).1 N) fun A _ _ x N hN ↦ by
      have := hN.quotient_properties.2.1
      have := (pointsEquiv k ι a A x).2.quotient_properties.2.1
      obtain ⟨I, hI⟩ := exists_ideal_isPair M 𝔪 (pointsEquiv k ι a A x).1 N
      exact ⟨I, fun B _ _ _ _ ↦ by rw [pointsEquiv_basePointMap]; exact hI B⟩
  exact ⟨Z, i, hi, h⟩

variable [Algebra k R] [DecidableEq ι] {p : R →ₗ[k] ι → k}

/-- **A projective scheme represents the nested punctual Hilbert functor** if `R/𝔪^N` is free of
finite rank: a closed subscheme of the product of two Grassmannians.  The point of a family consists
of the submodules of `A^ι` of its two ideals. -/
theorem exists_functor_iso (hp : Function.Surjective p) (hN : ∀ x, p x = 0 ↔ x ∈ 𝔪 ^ N)
    (a b : ℕ) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ pullback (toBase k ι a) (toBase k ι b))
      (r : functor k 𝔪 N a b ≅ (algSpec (.of k)).rightOp ⋙
        yoneda.obj (Over.mk (i ≫ pullback.fst _ _ ≫ toBase k ι a))), IsClosedImmersion i ∧
      ∀ (A : CommAlgCat.{u} k) (q : (functor k 𝔪 N a b).obj A) (x : BasePoint (toBase k ι a) A)
        (y : BasePoint (toBase k ι b) A),
        (pointsEquiv k ι a A x).1 = image p q.1.1 → (pointsEquiv k ι b A y).1 = image p q.1.2 →
          (r.hom.app A q).left ≫ i = pullback.lift x.1 y.1 (x.2.trans y.2.symm) := by
  obtain ⟨M, hM⟩ := exists_matrix_mul hp hN
  obtain ⟨Z, i, hi, hZ⟩ := exists_isClosedImmersion_isPair M 𝔪 a b
  let X : Over (Spec (.of k)) := Over.mk (i ≫ pullback.fst _ _ ≫ toBase k ι a)
  -- the coordinates of a family
  let x (A : CommAlgCat.{u} k) (q : (functor k 𝔪 N a b).obj A) : BasePoint (toBase k ι a) A :=
    (pointsEquiv k ι a A).symm ⟨_, (q.2.isPair hp hN hM).1⟩
  let y (A : CommAlgCat.{u} k) (q : (functor k 𝔪 N a b).obj A) : BasePoint (toBase k ι b) A :=
    (pointsEquiv k ι b A).symm ⟨_, (q.2.isPair hp hN hM).2.1⟩
  have hx (A : CommAlgCat.{u} k) (q) : (pointsEquiv k ι a A (x A q)).1 = image p q.1.1 :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hy (A : CommAlgCat.{u} k) (q) : (pointsEquiv k ι b A (y A q)).1 = image p q.1.2 :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hT (A : CommAlgCat.{u} k) (q) : ∃ t : (algSpec (.of k)).obj (.op A) ⟶ X,
      t.left ≫ i = pullback.lift (x A q).1 (y A q).1 ((x A q).2.trans (y A q).2.symm) := by
    obtain ⟨t, ht⟩ := (hZ A (x A q) (y A q)).2 (by
      rw [hx, hy]
      exact (q.2.isPair hp hN hM).2.2)
    refine ⟨Over.homMk t ?_, ht⟩
    show t ≫ i ≫ pullback.fst _ _ ≫ toBase k ι a = _
    rw [reassoc_of% ht, pullback.lift_fst_assoc]
    exact (x A q).2
  choose T hT using hT
  -- the point of a family is determined by the two submodules
  have hT' (A : CommAlgCat.{u} k) (q) (x' : BasePoint (toBase k ι a) A)
      (y' : BasePoint (toBase k ι b) A) (h₁ : (pointsEquiv k ι a A x').1 = image p q.1.1)
      (h₂ : (pointsEquiv k ι b A y').1 = image p q.1.2) :
      (T A q).left ≫ i = pullback.lift x'.1 y'.1 (x'.2.trans y'.2.symm) := by
    obtain rfl : x' = x A q := (pointsEquiv k ι a A).injective <|
      Subtype.ext (h₁.trans (hx A q).symm)
    obtain rfl : y' = y A q := (pointsEquiv k ι b A).injective <|
      Subtype.ext (h₂.trans (hy A q).symm)
    exact hT A q
  have hbij (A : CommAlgCat.{u} k) : Function.Bijective (T A) := by
    refine ⟨fun q q' h ↦ ?_, fun t ↦ ?_⟩
    · have h := (hT A q).symm.trans ((congrArg (fun t ↦ t.left ≫ i) h).trans (hT A q'))
      have h₁ : x A q = x A q' := Subtype.ext (by
        simpa only [pullback.lift_fst] using congrArg (· ≫ pullback.fst _ _) h)
      have h₂ : y A q = y A q' := Subtype.ext (by
        simpa only [pullback.lift_snd] using congrArg (· ≫ pullback.snd _ _) h)
      exact Subtype.ext (q.2.ext q'.2 hp hN ((hx A q).symm.trans (h₁ ▸ hx A q'))
        ((hy A q).symm.trans (h₂ ▸ hy A q')))
    · let t' : Spec (.of A) ⟶ Z := t.left
      have ht : t' ≫ i ≫ pullback.fst _ _ ≫ toBase k ι a =
        Spec.map (CommRingCat.ofHom (algebraMap k A)) := Over.w t
      let x' : BasePoint (toBase k ι a) A := ⟨t' ≫ i ≫ pullback.fst _ _, by
        simpa only [Category.assoc] using ht⟩
      let y' : BasePoint (toBase k ι b) A := ⟨t' ≫ i ≫ pullback.snd _ _, by
        simpa only [Category.assoc, pullback.condition] using ht⟩
      have hxy : t' ≫ i = pullback.lift x'.1 y'.1 (x'.2.trans y'.2.symm) :=
        pullback.hom_ext (by rw [pullback.lift_fst, Category.assoc])
          (by rw [pullback.lift_snd, Category.assoc])
      obtain ⟨q, hq, h₁, h₂⟩ := ((hZ A x' y').1 ⟨t', hxy⟩).exists_isFamily
        (pointsEquiv k ι a A x').2 (pointsEquiv k ι b A y').2 hp hN hM
      exact ⟨⟨q, hq⟩, Over.OverMorphism.ext ((cancel_mono i).1
        ((hT' A ⟨q, hq⟩ x' y' h₁.symm h₂.symm).trans hxy.symm))⟩
  refine ⟨Z, i, NatIso.ofComponents (fun A ↦ Equiv.toIso (Equiv.ofBijective (T A) (hbij A)))
    fun {A B} f ↦ ?_, hi, hT'⟩
  let : Algebra A B := f.hom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c ↦ (f.hom.commutes c).symm
  refine ConcreteCategory.hom_ext _ _ fun q ↦ Over.OverMorphism.ext ((cancel_mono i).1 ?_)
  refine (hT' B ((functor k 𝔪 N a b).map f q) ((x A q).map (IsScalarTower.toAlgHom k A B))
    ((y A q).map (IsScalarTower.toAlgHom k A B)) ?_ ?_).trans ?_
  · rw [pointsEquiv_basePointMap, hx]
    exact (image_map p _).symm
  · rw [pointsEquiv_basePointMap, hy]
    exact (image_map p _).symm
  · refine Eq.trans ?_ ((congrArg (Spec.map (CommRingCat.ofHom f.hom.toRingHom) ≫ ·)
      (hT A q).symm).trans (Category.assoc _ _ _).symm)
    exact pullback.hom_ext (by rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]; rfl)
      (by rw [pullback.lift_snd, Category.assoc, pullback.lift_snd]; rfl)

end NestedHilbert
