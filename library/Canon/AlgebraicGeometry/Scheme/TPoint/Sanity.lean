import Canon.AlgebraicGeometry.Scheme.TPoint
import Canon.AlgebraicGeometry.Scheme.FunctorOfPoints
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Tests for `AlgebraicGeometry.Scheme.pointsFunctor`

* `equivOverHom`, `isoYoneda`: `X(T)` is the set of morphisms `T ⟶ X` in Mathlib's category
  `Over S`, and the functor of points is the functor represented by `X`.
* `map_universalPoint`, `natTransEquiv`: Yoneda's lemma. Every `T`-point is the restriction of
  the universal point along itself, and the natural maps `X(T) → Y(T)` are the morphisms `X ⟶ Y`
  of schemes over `S`.
* `subsingleton_base`, `nonempty_base`: the base `S` has exactly one `T`-point.
* `equivSections`: the `S`-points of `X` are the sections of `X ⟶ S`.
* `affineEquiv`, `affineEquiv_map`: `Spec B`-points of `Spec A` over `Spec R` are the
  `R`-algebra maps `A → B`, and a map `B → B'` of `R`-algebras acts on them by composition. Hence
  the points of the affine line are the elements of `B`, and the points of `Spec ℂ` over `Spec ℝ`
  are the square roots of `-1`: none with values in `ℝ`, two with values in `ℂ`.
* `not_exists_eq_id`: the set of points depends on the structure morphism.
* `isoFunctorOfPointsOver`: this is the library's other functor of points of `X`.
-/

namespace AlgebraicGeometry.Scheme.pointsFunctor

universe u

open CategoryTheory Opposite

section General

variable {S : Scheme.{u}} {X Y T T' : Over S}

/-- The `T`-points of `X` are the morphisms `T ⟶ X` of the category of schemes over `S`. -/
def equivOverHom (X T : Over S) : (pointsFunctor X).obj (op T) ≃ (T ⟶ X) where
  toFun p := Over.homMk p.1 p.2
  invFun f := ⟨f.left, Over.w f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The functor of points of `X` is the functor represented by `X` on the category of schemes
over `S`. -/
def isoYoneda (X : Over S) : pointsFunctor X ≅ yoneda.obj X :=
  NatIso.ofComponents (fun T => (equivOverHom X T.unop).toIso) (fun _ => rfl)

/-- The identity of `X` is an `X`-point of `X`: the universal point. -/
def universalPoint (X : Over S) : (pointsFunctor X).obj (op X) :=
  (equivOverHom X X).symm (𝟙 X)

/-- Every `T`-point is the universal point restricted along itself. -/
theorem map_universalPoint (p : (pointsFunctor X).obj (op T)) :
    (pointsFunctor X).map (equivOverHom X T p).op (universalPoint X) = p :=
  Subtype.ext (Category.comp_id _)

/-- Restriction along `g : T' ⟶ T` is composition with `g` in the category of schemes over
`S`. -/
theorem equivOverHom_map (g : T' ⟶ T) (p : (pointsFunctor X).obj (op T)) :
    equivOverHom X T' ((pointsFunctor X).map g.op p) = g ≫ equivOverHom X T p :=
  rfl

/-- Yoneda's lemma: the natural maps `X(T) → Y(T)` are the morphisms `X ⟶ Y` of schemes over
`S`. -/
def natTransEquiv (X Y : Over S) : (X ⟶ Y) ≃ (pointsFunctor X ⟶ pointsFunctor Y) :=
  Yoneda.fullyFaithful.homEquiv.trans
    ((isoYoneda X).homCongr (isoYoneda Y)).symm

/-- The natural map given by `f : X ⟶ Y` sends a `T`-point `p` of `X` to `p ≫ f`. -/
theorem equivOverHom_natTransEquiv (f : X ⟶ Y) (p : (pointsFunctor X).obj (op T)) :
    equivOverHom Y T ((natTransEquiv X Y f).app (op T) p) = equivOverHom X T p ≫ f :=
  rfl

/-- The base scheme has at most one `T`-point. -/
theorem subsingleton_base (T : Over S) :
    Subsingleton ((pointsFunctor (Over.mk (𝟙 S))).obj (op T)) :=
  ⟨fun p q => Subtype.ext
    (((Category.comp_id p.1).symm.trans p.2).trans ((Category.comp_id q.1).symm.trans q.2).symm)⟩

/-- The structure morphism of `T` is a `T`-point of the base scheme. -/
theorem nonempty_base (T : Over S) : Nonempty ((pointsFunctor (Over.mk (𝟙 S))).obj (op T)) :=
  ⟨⟨T.hom, Category.comp_id _⟩⟩

/-- The `S`-points of `X` are the sections of the structure morphism `X ⟶ S`. -/
def equivSections (X : Over S) :
    (pointsFunctor X).obj (op (Over.mk (𝟙 S))) ≃ {s : S ⟶ X.left // s ≫ X.hom = 𝟙 S} :=
  Equiv.refl _

end General

section Affine

variable (R : Type u) [CommRing R]

/-- The spectrum of an `R`-algebra `A`, as a scheme over `Spec R`. -/
noncomputable def specOver (A : Type u) [CommRing A] [Algebra R A] :
    Over (Spec (CommRingCat.of R)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))

variable {R} in
/-- The morphism `Spec B' ⟶ Spec B` over `Spec R` of a homomorphism `B → B'` of `R`-algebras. -/
noncomputable def specOverMap {B B' : Type u} [CommRing B] [CommRing B'] [Algebra R B]
    [Algebra R B'] (φ : B →ₐ[R] B') : specOver R B' ⟶ specOver R B :=
  Over.homMk (Spec.map (CommRingCat.ofHom (φ : B →+* B'))) (by
    simp only [specOver, Over.mk_left, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap])

variable (A B B' : Type u) [CommRing A] [CommRing B] [CommRing B'] [Algebra R A] [Algebra R B]
  [Algebra R B']

/-- For commutative rings `A` and `B` that are algebras over `R`, the `Spec B`-points of `Spec A`
over `Spec R` are the homomorphisms of `R`-algebras `A → B`. -/
noncomputable def affineEquiv :
    (pointsFunctor (specOver R A)).obj (op (specOver R B)) ≃ (A →ₐ[R] B) where
  toFun p :=
    { (Spec.preimage p.1).hom with
      commutes' := fun r => by
        have h := congrArg Spec.preimage p.2
        simp only [specOver, Over.mk_left, Over.mk_hom, Spec.preimage_comp, Spec.preimage_map] at h
        exact congrArg (fun φ : CommRingCat.of R ⟶ CommRingCat.of B => φ.hom r) h }
  invFun f := ⟨Spec.map (CommRingCat.ofHom (f : A →+* B)), by
    simp only [specOver, Over.mk_left, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap]⟩
  left_inv p := Subtype.ext (Spec.map_preimage _)
  right_inv f := AlgHom.ext fun x => by simp

variable {B B'} in
/-- A homomorphism `φ : B → B'` of `R`-algebras acts on the points of `Spec A` by composition
with `φ`. -/
theorem affineEquiv_map (φ : B →ₐ[R] B')
    (p : (pointsFunctor (specOver R A)).obj (op (specOver R B))) :
    affineEquiv R A B' ((pointsFunctor (specOver R A)).map (specOverMap φ).op p) =
      φ.comp (affineEquiv R A B p) := by
  obtain ⟨f, rfl⟩ := (affineEquiv R A B).symm.surjective p
  rw [Equiv.apply_symm_apply, ← (affineEquiv R A B').symm.injective.eq_iff,
    Equiv.symm_apply_apply]
  refine Subtype.ext ?_
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

/-- The points of the affine line `Spec R[X]` over `Spec R` with values in `Spec B` are the
elements of `B`. -/
noncomputable def affineLineEquiv :
    (pointsFunctor (specOver R (Polynomial R))).obj (op (specOver R B)) ≃ B :=
  (affineEquiv R (Polynomial R) B).trans (Polynomial.aevalEquiv R B).symm

variable {B B'} in
/-- A homomorphism `φ : B → B'` of `R`-algebras sends the point `b` of the affine line to
`φ b`. -/
theorem affineLineEquiv_map (φ : B →ₐ[R] B')
    (p : (pointsFunctor (specOver R (Polynomial R))).obj (op (specOver R B))) :
    affineLineEquiv R B' ((pointsFunctor (specOver R (Polynomial R))).map (specOverMap φ).op p) =
      φ (affineLineEquiv R B p) := by
  change (Polynomial.aevalEquiv R B').symm (affineEquiv R _ B' _) =
    φ ((Polynomial.aevalEquiv R B).symm (affineEquiv R _ B p))
  rw [affineEquiv_map]
  rfl

end Affine

section Complex

/-- `Spec ℂ` over `Spec ℝ` is the scheme of square roots of `-1`: its points with values in
`Spec B`, for a real algebra `B`, are the `b : B` with `b * b = -1`. -/
noncomputable def complexEquiv (B : Type) [CommRing B] [Algebra ℝ B] :
    (pointsFunctor (specOver ℝ ℂ)).obj (op (specOver ℝ B)) ≃ {b : B // b * b = -1} :=
  (affineEquiv ℝ ℂ B).trans Complex.lift.symm

/-- `Spec ℂ` has no point over `Spec ℝ` with values in `Spec ℝ`. -/
theorem isEmpty_real_points_complex :
    IsEmpty ((pointsFunctor (specOver ℝ ℂ)).obj (op (specOver ℝ ℝ))) :=
  (complexEquiv ℝ).isEmpty_congr.2 ⟨fun b => by nlinarith [b.2, mul_self_nonneg b.1]⟩

/-- `Spec ℂ` has exactly two points over `Spec ℝ` with values in `Spec ℂ`: the identity and
complex conjugation. Without the condition on structure morphisms there would be one for every
ring endomorphism of `ℂ`. -/
theorem card_complex_points_complex :
    Nat.card ((pointsFunctor (specOver ℝ ℂ)).obj (op (specOver ℝ ℂ))) = 2 := by
  rw [Nat.card_congr (complexEquiv ℂ)]
  have h : {b : ℂ | b * b = -1} = {Complex.I, -Complex.I} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hb
      have h0 : (b - Complex.I) * (b + Complex.I) = 0 := by
        have hI := Complex.I_mul_I
        linear_combination hb - hI
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact Or.inl (sub_eq_zero.1 h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
    · rintro (rfl | rfl)
      · exact Complex.I_mul_I
      · rw [neg_mul_neg, Complex.I_mul_I]
  change Nat.card {b : ℂ | b * b = -1} = 2
  rw [h, Nat.card_coe_set_eq, Set.ncard_pair]
  intro hI
  have := congrArg Complex.im hI
  norm_num at this

/-- The set of points depends on the structure morphism: when `Spec ℂ` is a scheme over itself
by complex conjugation, the identity is not one of its points with values in `Spec ℂ`. -/
theorem not_exists_eq_id :
    ¬ ∃ p : (pointsFunctor (Over.mk (Spec.map (CommRingCat.ofHom (starRingEnd ℂ))))).obj
        (op (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))), p.1 = 𝟙 _ := by
  rintro ⟨p, hp⟩
  have h1 := p.2
  rw [hp] at h1
  have h2 : CommRingCat.ofHom (starRingEnd ℂ) = 𝟙 (CommRingCat.of ℂ) :=
    Spec.map_eq_id.1 ((Category.id_comp _).symm.trans h1)
  have h3 := congrArg (fun φ : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ => (φ.hom Complex.I).im) h2
  simp only [CommRingCat.hom_ofHom, CommRingCat.hom_id, RingHom.id_apply, Complex.conj_I,
    Complex.neg_im, Complex.I_im] at h3
  norm_num at h3

end Complex

section Library

variable {S : Scheme.{u}}

/-- This functor is the library's functor of points `functorOfPointsOver X`. -/
def isoFunctorOfPointsOver (X : Over S) : pointsFunctor X ≅ functorOfPointsOver X :=
  isoYoneda X

end Library

end AlgebraicGeometry.Scheme.pointsFunctor
