import Canon.AlgebraicGeometry.Scheme.FunctorOfPoints
import Canon.AlgebraicGeometry.Variety.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
Tests for the functor of points of a scheme over a base: its values on affine schemes over an
affine base, where points are algebra homomorphisms, the points of the affine line, a scheme
without real points, the dependence on the structure morphism, and the Yoneda lemma.
-/

namespace AlgebraicGeometry.Scheme.FunctorOfPointsSanity

universe u

open CategoryTheory Opposite AlgebraicGeometry

/-- The spectrum of a `k`-algebra `A` as a scheme over `Spec k`. -/
noncomputable abbrev specOver (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] :
    Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))

section Affine

variable (k A R : Type u) [CommRing k] [CommRing A] [Algebra k A] [CommRing R] [Algebra k R]

/-- A point of the functor of points, as a morphism of schemes over the base. -/
def toHom {S : Scheme.{u}} {X T : Over S} (a : (functorOfPointsOver X).obj (op T)) : T ⟶ X := a

/-- The `k`-algebra homomorphism of a point of `Spec A` with values in `Spec R`. -/
noncomputable def pointAlgHom (a : specOver k R ⟶ specOver k A) : A →ₐ[k] R :=
  { toRingHom := (Spec.preimage a.left).hom
    commutes' := fun r => by
      have h : a.left ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) =
          Spec.map (CommRingCat.ofHom (algebraMap k R)) := Over.w a
      have h' : Spec.map (CommRingCat.ofHom (algebraMap k A) ≫ Spec.preimage a.left) =
          Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
        rw [Spec.map_comp, Spec.map_preimage]
        exact h
      exact congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of R => f.hom r)
        (Spec.map_injective h') }

/-- The point `Spec φ` of `Spec A` with values in `Spec R` given by a `k`-algebra
homomorphism `φ : A → R`. -/
noncomputable def algHomPoint (φ : A →ₐ[k] R) : specOver k R ⟶ specOver k A :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun r => φ.commutes r))

/-- Value: the `Spec R`-points of `Spec A` over `Spec k` are the `k`-algebra homomorphisms
`A → R`; the homomorphism `φ` gives the point `Spec φ`. -/
noncomputable def algHomEquivPoints :
    (A →ₐ[k] R) ≃ (functorOfPointsOver (specOver k A)).obj (op (specOver k R)) where
  toFun φ := algHomPoint k A R φ
  invFun a := pointAlgHom k A R (toHom a)
  left_inv φ := by
    apply AlgHom.ext
    intro x
    show (Spec.preimage (Spec.map (CommRingCat.ofHom φ.toRingHom))).hom x = φ x
    rw [Spec.preimage_map]
    rfl
  right_inv a := by
    apply Over.OverMorphism.ext
    show Spec.map (CommRingCat.ofHom (Spec.preimage (toHom a).left).hom) = (toHom a).left
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]

/-- Value: the underlying morphism of schemes of the point of a homomorphism `φ` is `Spec φ`. -/
theorem algHomEquivPoints_left (φ : A →ₐ[k] R) :
    (toHom (algHomEquivPoints k A R φ)).left = Spec.map (CommRingCat.ofHom φ.toRingHom) := rfl

end Affine

section General

variable {S : Scheme.{u}} (X : Over S)

/-- Value: an `S`-morphism `g : T' ⟶ T` acts on points by precomposition, `a ↦ g ≫ a`. -/
theorem functorOfPoints_map {T T' : Over S} (g : T' ⟶ T) (a : (functorOfPointsOver X).obj (op T)) :
    toHom ((functorOfPointsOver X).map g.op a) = g ≫ toHom a := rfl

/-- Property: a point is a morphism of schemes compatible with the structure morphisms. -/
theorem toHom_left_comp_hom {T : Over S} (a : (functorOfPointsOver X).obj (op T)) :
    (toHom a).left ≫ X.hom = T.hom := Over.w (toHom a)

/-- Value: every `S`-scheme `T` has exactly one point with values in the base `S` itself, its
structure morphism. -/
theorem functorOfPoints_base (T : Over S) :
    Nonempty ((functorOfPointsOver (Over.mk (𝟙 S))).obj (op T)) ∧
      ∀ a b : (functorOfPointsOver (Over.mk (𝟙 S))).obj (op T), a = b := by
  refine ⟨⟨Over.homMk T.hom (by simp)⟩, fun a b => ?_⟩
  have key : ∀ c : T ⟶ Over.mk (𝟙 S), c.left = T.hom := fun c => by
    have h := Over.w c
    simpa using h
  apply Over.OverMorphism.ext
  exact (key (toHom a)).trans (key (toHom b)).symm

/-- Property (Yoneda): the maps of functors `h_X ⟶ h_Y` are the `S`-morphisms `X ⟶ Y`. -/
noncomputable def functorOfPointsHomEquiv (Y : Over S) :
    (X ⟶ Y) ≃ (functorOfPointsOver X ⟶ functorOfPointsOver Y) :=
  Yoneda.fullyFaithful.homEquiv

/-- Property (Yoneda): an `S`-scheme is determined by its functor of points. -/
theorem nonempty_iso_of_functorOfPoints_iso {Y : Over S}
    (e : functorOfPointsOver X ≅ functorOfPointsOver Y) : Nonempty (X ≅ Y) :=
  ⟨Yoneda.fullyFaithful.preimageIso e⟩

end General

section Examples

open Polynomial

/-- Value: the points of the affine line `Spec k[x]` with values in `Spec R` are the elements of
`R`, the point of `r` being given by the substitution `x ↦ r`. -/
noncomputable def affineLinePoints (k R : Type u) [CommRing k] [CommRing R] [Algebra k R] :
    (functorOfPointsOver (specOver k k[X])).obj (op (specOver k R)) ≃ R :=
  (algHomEquivPoints k k[X] R).symm.trans
    { toFun := fun φ => φ X
      invFun := fun r => aeval r
      left_inv := fun _ => Polynomial.algHom_ext (aeval_X _)
      right_inv := fun r => aeval_X r }

/-- Value: the point of the affine line belonging to `r` is `Spec` of the evaluation at `r`. -/
theorem affineLinePoints_symm_left (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]
    (r : R) : (toHom ((affineLinePoints k R).symm r)).left =
      Spec.map (CommRingCat.ofHom (aeval (R := k) r).toRingHom) := rfl

/-- Non-example: `Spec ℂ`, a scheme over `Spec ℝ`, has no point with values in `Spec ℝ`: there is
no homomorphism of `ℝ`-algebras from `ℂ` to `ℝ`. -/
theorem isEmpty_real_points_specComplex :
    IsEmpty ((functorOfPointsOver (specOver ℝ ℂ)).obj (op (specOver ℝ ℝ))) := by
  refine ⟨fun a => ?_⟩
  let φ : ℂ →ₐ[ℝ] ℝ := (algHomEquivPoints ℝ ℂ ℝ).symm a
  have h : φ Complex.I ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  nlinarith [sq_nonneg (φ Complex.I)]

/-- `Spec ℚ` over `Spec (ℚ × ℚ)` through the first projection. -/
noncomputable abbrev firstPoint : Over (Spec (.of (ℚ × ℚ))) :=
  Over.mk (Spec.map (CommRingCat.ofHom (RingHom.fst ℚ ℚ)))

/-- `Spec ℚ` over `Spec (ℚ × ℚ)` through the second projection. -/
noncomputable abbrev secondPoint : Over (Spec (.of (ℚ × ℚ))) :=
  Over.mk (Spec.map (CommRingCat.ofHom (RingHom.snd ℚ ℚ)))

/-- The set of points depends on the structure morphism and not only on the underlying scheme:
`firstPoint` and `secondPoint` have the same underlying scheme `Spec ℚ`, the first has a point
with values in `firstPoint` and the second has none. -/
theorem functorOfPoints_depends_on_structure :
    firstPoint.left = secondPoint.left ∧
      Nonempty ((functorOfPointsOver firstPoint).obj (op firstPoint)) ∧
        IsEmpty ((functorOfPointsOver secondPoint).obj (op firstPoint)) := by
  refine ⟨rfl, ⟨𝟙 firstPoint⟩, ⟨fun a => ?_⟩⟩
  have h : (toHom a).left ≫ Spec.map (CommRingCat.ofHom (RingHom.snd ℚ ℚ)) =
      Spec.map (CommRingCat.ofHom (RingHom.fst ℚ ℚ)) := Over.w (toHom a)
  have h' : Spec.map (CommRingCat.ofHom (RingHom.snd ℚ ℚ) ≫ Spec.preimage (toHom a).left) =
      Spec.map (CommRingCat.ofHom (RingHom.fst ℚ ℚ)) := by
    rw [Spec.map_comp, Spec.map_preimage]
    exact h
  have h'' := congrArg (fun f : CommRingCat.of (ℚ × ℚ) ⟶ CommRingCat.of ℚ => f.hom (1, 0))
    (Spec.map_injective h')
  have h0 : (Spec.preimage (toHom a).left).hom (0 : ℚ) = 1 := h''
  rw [map_zero] at h0
  exact zero_ne_one h0

end Examples

end AlgebraicGeometry.Scheme.FunctorOfPointsSanity
