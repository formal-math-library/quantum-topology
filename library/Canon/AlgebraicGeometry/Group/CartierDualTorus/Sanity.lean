import Canon.AlgebraicGeometry.Group.CartierDualTorus
import Canon.AlgebraicGeometry.Group.LatticeTorus
import Canon.AlgebraicGeometry.Group.MultiplicativeGroup
import Canon.Lemmas.AlgebraicGeometry.GroupAlgebraPoints
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Opposite
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Tests for Cartier duality for algebraic tori

* Points: for every `R`-algebra `T`, the group of points of `Hom(A, 𝔾ₘ)` with values in `T` is
  the group of homomorphisms from `A` to the units of `T`, and the morphism of a homomorphism
  `A → B` is composition with it, in the opposite direction.
* The identification: the morphisms of finitely generated `ℤ`-modules are the homomorphisms of
  groups, and over a domain the homomorphisms of group schemes `Hom(B, 𝔾ₘ) → Hom(A, 𝔾ₘ)` are
  the homomorphisms `A → B`; the category of algebraic tori is abelian.
* Special cases: `Hom(ℤ, 𝔾ₘ)` has the units as points; for `A` free with a finite basis the
  points are the families of units indexed by the basis; `Hom(ℤ/n, 𝔾ₘ)` has the `n`-th roots of
  unity as points.
* Values: numbers of points with values in small finite fields; the multiplicative group and
  the group scheme of square roots of one are not isomorphic.
* Over the integers the functor agrees with `AlgebraicGeometry.torusOfLattice` and with
  `AlgebraicGeometry.multiplicativeGroupScheme`.
-/

namespace AlgebraicGeometry.CartierDualTorusSanity

open CategoryTheory Opposite

open scoped MonObj

universe u

section General

variable (R : Type u) [CommRing R]

/-- The underlying scheme of `Hom(A, 𝔾ₘ)` is the spectrum of the group algebra `R[A]`. -/
theorem obj_left (A : FGModuleCat.{u} ℤ) :
    ((cartierDualTorus R).obj (op A)).X.left = Spec (CommRingCat.of (AddMonoidAlgebra R A)) :=
  rfl

/-- On underlying schemes, the morphism `Hom(B, 𝔾ₘ) → Hom(A, 𝔾ₘ)` of a homomorphism
`f : A → B` is the map of spectra of the ring homomorphism `R[A] → R[B]` induced by `f`. -/
theorem map_left {A B : FGModuleCat.{u} ℤ} (f : A ⟶ B) :
    ((cartierDualTorus R).map f.op).hom.hom.left =
      Spec.map (CommRingCat.ofHom
        (AddMonoidAlgebra.mapDomainRingHom R f.hom.hom.toAddMonoidHom)) :=
  rfl

variable (A : FGModuleCat.{u} ℤ) (T : Type u) [CommRing T] [Algebra R T]

/-- For every `R`-algebra `T`, the group of points of `Hom(A, 𝔾ₘ)` with values in `T`, with the
product given by the group law of the group scheme, is the group of homomorphisms from `A` to
the units of `T` with the pointwise product. -/
noncomputable def pointsMulEquiv :
    ((Spec (CommRingCat.of T)).asOver (Spec (CommRingCat.of R)) ⟶
      ((cartierDualTorus R).obj (op A)).X) ≃* (Multiplicative A →* Tˣ) :=
  groupAlgebraPointsMulEquiv R A T

variable {R A T}

/-- The homomorphism of a point sends `v` to the image of the basis element of `v` under the
ring homomorphism `R[A] → T` of the point. -/
theorem pointsMulEquiv_apply
    (x : (Spec (CommRingCat.of T)).asOver (Spec (CommRingCat.of R)) ⟶
      ((cartierDualTorus R).obj (op A)).X) (v : A) :
    (pointsMulEquiv R A T x (Multiplicative.ofAdd v) : T) =
      (Spec.preimage (R := CommRingCat.of (AddMonoidAlgebra R A)) (S := CommRingCat.of T)
        x.left).hom (AddMonoidAlgebra.single v 1) :=
  rfl

/-- A homomorphism `f : A → B` goes to a morphism in the opposite direction: on points, the
morphism `Hom(B, 𝔾ₘ) → Hom(A, 𝔾ₘ)` sends a homomorphism from `B` to the units of `T` to its
composite with `f`. -/
theorem pointsMulEquiv_map {B : FGModuleCat.{u} ℤ} (f : A ⟶ B)
    (x : (Spec (CommRingCat.of T)).asOver (Spec (CommRingCat.of R)) ⟶
      ((cartierDualTorus R).obj (op B)).X) :
    pointsMulEquiv R A T (x ≫ ((cartierDualTorus R).map f.op).hom.hom) =
      (pointsMulEquiv R B T x).comp (AddMonoidHom.toMultiplicative f.hom.hom.toAddMonoidHom) :=
  groupAlgebraPointsMulEquiv_comp f.hom.hom.toAddMonoidHom _ (map_left R f) x

end General

section Identification

/-- The morphisms of the category of finitely generated abelian groups are the homomorphisms of
groups. -/
def addMonoidHomEquiv (A B : FGModuleCat.{u} ℤ) : (A ⟶ B) ≃ (A →+ B) where
  toFun f := f.hom.hom.toAddMonoidHom
  invFun φ := ConcreteCategory.ofHom (C := FGModuleCat.{u} ℤ)
    ({ toFun := φ
       map_add' := φ.map_add
       map_smul' := fun n x => by simpa using map_intCast_smul φ ℤ ℤ n x } : A →ₗ[ℤ] B)
  left_inv f := by ext x; rfl
  right_inv φ := by ext x; rfl

variable (R : Type u) [CommRing R] (A B : FGModuleCat.{u} ℤ)

/-- The homomorphisms of group schemes between the spectra of two group algebras are the
homomorphisms of Hopf algebras between the group algebras, in the opposite direction. -/
noncomputable def bialgHomEquiv :
    (AddMonoidAlgebra R A →ₐc[R] AddMonoidAlgebra R B) ≃
      ((cartierDualTorus R).obj (op B) ⟶ (cartierDualTorus R).obj (op A)) where
  toFun φ := (hopfSpec (CommRingCat.of R)).map (CommHopfAlgCat.ofHom φ).op
  invFun g := ((hopfSpec.fullyFaithful (R := CommRingCat.of R)).preimage
    (X := op (CommHopfAlgCat.of R (AddMonoidAlgebra R B)))
    (Y := op (CommHopfAlgCat.of R (AddMonoidAlgebra R A))) g).unop.hom
  left_inv φ := by
    have := (hopfSpec.fullyFaithful (R := CommRingCat.of R)).preimage_map
      (X := op (CommHopfAlgCat.of R (AddMonoidAlgebra R B)))
      (Y := op (CommHopfAlgCat.of R (AddMonoidAlgebra R A)))
      (CommHopfAlgCat.ofHom φ).op
    show (((hopfSpec.fullyFaithful (R := CommRingCat.of R)).preimage
      ((hopfSpec (CommRingCat.of R)).map (CommHopfAlgCat.ofHom φ).op)).unop).hom = φ
    rw [this]
    rfl
  right_inv g := by
    show (hopfSpec (CommRingCat.of R)).map _ = g
    exact (hopfSpec.fullyFaithful (R := CommRingCat.of R)).map_preimage g

variable [IsDomain R]

/-- Over a domain, the homomorphisms of group schemes `Hom(B, 𝔾ₘ) → Hom(A, 𝔾ₘ)` are the
homomorphisms of groups `A → B`, the morphisms of the category of algebraic tori. -/
noncomputable def homEquiv :
    (A ⟶ B) ≃ ((cartierDualTorus R).obj (op B) ⟶ (cartierDualTorus R).obj (op A)) :=
  (addMonoidHomEquiv A B).trans
    ((AddMonoidAlgebra.mapDomainBialgHomEquiv (R := R) (G := A) (H := B)).trans
      (bialgHomEquiv R A B))

theorem homEquiv_apply (f : A ⟶ B) : homEquiv R A B f = (cartierDualTorus R).map f.op :=
  rfl

/-- Over a domain, every homomorphism of group schemes `Hom(B, 𝔾ₘ) → Hom(A, 𝔾ₘ)` comes from
exactly one homomorphism `A → B`: the functor is full and faithful. -/
theorem map_bijective :
    Function.Bijective fun f : A ⟶ B => (cartierDualTorus R).map f.op :=
  (homEquiv R A B).bijective

end Identification

section SpecialCases

variable (R : Type) [CommRing R] (T : Type) [CommRing T] [Algebra R T]

/-- `Hom(ℤ, 𝔾ₘ)` is the multiplicative group: its group of points with values in `T` is the
group of units of `T`, a point going to the image of the generator `1`. -/
noncomputable def pointsIntMulEquiv :
    ((Spec (CommRingCat.of T)).asOver (Spec (CommRingCat.of R)) ⟶
      ((cartierDualTorus R).obj (op (FGModuleCat.of ℤ ℤ))).X) ≃* Tˣ :=
  (pointsMulEquiv R (FGModuleCat.of ℤ ℤ) T).trans (zpowersMulHom Tˣ).symm

theorem pointsIntMulEquiv_apply
    (x : (Spec (CommRingCat.of T)).asOver (Spec (CommRingCat.of R)) ⟶
      ((cartierDualTorus R).obj (op (FGModuleCat.of ℤ ℤ))).X) :
    pointsIntMulEquiv R T x =
      pointsMulEquiv R (FGModuleCat.of ℤ ℤ) T x (Multiplicative.ofAdd (1 : ℤ)) :=
  rfl

/-- The torsion-free case: for `A` free with a finite basis `b`, the group scheme
`Hom(A, 𝔾ₘ)` is a product of copies of the multiplicative group, one for each element of the
basis. Its group of points with values in `T` is the group of families of units of `T` indexed
by the basis, a point going to its values at the basis elements. -/
noncomputable def pointsBasisMulEquiv {I A : Type} [Finite I] [AddCommGroup A]
    (b : Module.Basis I ℤ A) :
    haveI := Module.Finite.of_basis b
    ((Spec (CommRingCat.of T)).asOver (Spec (CommRingCat.of R)) ⟶
      ((cartierDualTorus R).obj (op (FGModuleCat.of ℤ A))).X) ≃* (I → Tˣ) :=
  haveI := Module.Finite.of_basis b
  (pointsMulEquiv R (FGModuleCat.of ℤ A) T).trans (basisHomMulEquiv Tˣ b)

/-- The finite case: `Hom(ℤ/n, 𝔾ₘ)` is the group scheme of `n`-th roots of unity. Its points
with values in `T` are the `n`-th roots of unity of `T`, a point going to the image of the
generator `1`. -/
noncomputable def pointsZModEquiv (n : ℕ) [NeZero n] :
    ((Spec (CommRingCat.of T)).asOver (Spec (CommRingCat.of R)) ⟶
      ((cartierDualTorus R).obj (op (FGModuleCat.of ℤ (ZMod n)))).X) ≃ rootsOfUnity n T :=
  (pointsMulEquiv R (FGModuleCat.of ℤ (ZMod n)) T).toEquiv.trans (zmodHomEquiv Tˣ n)

theorem pointsZModEquiv_apply (n : ℕ) [NeZero n]
    (x : (Spec (CommRingCat.of T)).asOver (Spec (CommRingCat.of R)) ⟶
      ((cartierDualTorus R).obj (op (FGModuleCat.of ℤ (ZMod n)))).X) :
    (pointsZModEquiv R T n x : Tˣ) =
      pointsMulEquiv R (FGModuleCat.of ℤ (ZMod n)) T x (Multiplicative.ofAdd (1 : ZMod n)) :=
  zmodHomEquiv_apply Tˣ n _

end SpecialCases

section Values

/-- The multiplicative group `Hom(ℤ, 𝔾ₘ)` has two points with values in the field with three
elements. -/
theorem natCard_points_int_zmod_three :
    Nat.card ((Spec (CommRingCat.of (ZMod 3))).asOver (Spec (CommRingCat.of ℤ)) ⟶
      ((cartierDualTorus ℤ).obj (op (FGModuleCat.of ℤ ℤ))).X) = 2 := by
  rw [Nat.card_congr (pointsIntMulEquiv ℤ (ZMod 3)).toEquiv, Nat.card_eq_fintype_card]
  decide

/-- The torus `Hom(ℤ², 𝔾ₘ)`, a product of two copies of the multiplicative group, has four
points with values in the field with three elements. -/
theorem natCard_points_int_sq_zmod_three :
    Nat.card ((Spec (CommRingCat.of (ZMod 3))).asOver (Spec (CommRingCat.of ℤ)) ⟶
      ((cartierDualTorus ℤ).obj (op (FGModuleCat.of ℤ (Fin 2 → ℤ)))).X) = 4 := by
  rw [Nat.card_congr (pointsBasisMulEquiv ℤ (ZMod 3) (Pi.basisFun ℤ (Fin 2))).toEquiv,
    Nat.card_eq_fintype_card]
  decide

/-- The group scheme `Hom(ℤ/2, 𝔾ₘ)` of square roots of one has two points with values in the
field with three elements, `1` and `-1`. -/
theorem natCard_points_zmod_two_zmod_three :
    Nat.card ((Spec (CommRingCat.of (ZMod 3))).asOver (Spec (CommRingCat.of ℤ)) ⟶
      ((cartierDualTorus ℤ).obj (op (FGModuleCat.of ℤ (ZMod 2)))).X) = 2 := by
  rw [Nat.card_congr ((pointsMulEquiv ℤ (FGModuleCat.of ℤ (ZMod 2)) (ZMod 3)).toEquiv.trans
    (zmodHomEquiv (ZMod 3)ˣ 2)), Nat.card_eq_fintype_card]
  decide

/-- The group scheme `Hom(ℤ/2, 𝔾ₘ)` of square roots of one has a single point with values in
the field with two elements. -/
theorem natCard_points_zmod_two_zmod_two :
    Nat.card ((Spec (CommRingCat.of (ZMod 2))).asOver (Spec (CommRingCat.of ℤ)) ⟶
      ((cartierDualTorus ℤ).obj (op (FGModuleCat.of ℤ (ZMod 2)))).X) = 1 := by
  rw [Nat.card_congr ((pointsMulEquiv ℤ (FGModuleCat.of ℤ (ZMod 2)) (ZMod 2)).toEquiv.trans
    (zmodHomEquiv (ZMod 2)ˣ 2)), Nat.card_eq_fintype_card]
  decide

/-- Over the field with three elements as base, the group scheme `Hom(ℤ/3, 𝔾ₘ)` of cube roots
of one has a single point with values in the base field. -/
theorem natCard_points_zmod_three_base_zmod_three :
    Nat.card ((Spec (CommRingCat.of (ZMod 3))).asOver (Spec (CommRingCat.of (ZMod 3))) ⟶
      ((cartierDualTorus (ZMod 3)).obj (op (FGModuleCat.of ℤ (ZMod 3)))).X) = 1 := by
  rw [Nat.card_congr ((pointsMulEquiv (ZMod 3) (FGModuleCat.of ℤ (ZMod 3)) (ZMod 3)).toEquiv.trans
    (zmodHomEquiv (ZMod 3)ˣ 3)), Nat.card_eq_fintype_card]
  decide

end Values

section Properties

/-- The multiplicative group `Hom(ℤ, 𝔾ₘ)` and the group scheme `Hom(ℤ/2, 𝔾ₘ)` of square roots
of one are not isomorphic: with values in the field with five elements the first has four points
and the second two. -/
theorem isEmpty_iso_int_zmod_two :
    IsEmpty ((cartierDualTorus ℤ).obj (op (FGModuleCat.of ℤ ℤ)) ≅
      (cartierDualTorus ℤ).obj (op (FGModuleCat.of ℤ (ZMod 2)))) := by
  refine ⟨fun e => ?_⟩
  have h : Nat.card ((Spec (CommRingCat.of (ZMod 5))).asOver (Spec (CommRingCat.of ℤ)) ⟶
        ((cartierDualTorus ℤ).obj (op (FGModuleCat.of ℤ ℤ))).X) =
      Nat.card ((Spec (CommRingCat.of (ZMod 5))).asOver (Spec (CommRingCat.of ℤ)) ⟶
        ((cartierDualTorus ℤ).obj (op (FGModuleCat.of ℤ (ZMod 2)))).X) :=
    Nat.card_congr (((Grp.forget (Over (Spec (CommRingCat.of ℤ)))).mapIso e).homToEquiv
      (Z := (Spec (CommRingCat.of (ZMod 5))).asOver (Spec (CommRingCat.of ℤ))))
  rw [Nat.card_congr (pointsIntMulEquiv ℤ (ZMod 5)).toEquiv,
    Nat.card_congr ((pointsMulEquiv ℤ (FGModuleCat.of ℤ (ZMod 2)) (ZMod 5)).toEquiv.trans
      (zmodHomEquiv (ZMod 5)ˣ 2)), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  revert h
  decide

/-- The category of algebraic tori, the opposite of the category of finitely generated abelian
groups, is an abelian category. -/
theorem nonempty_abelian : Nonempty (Abelian (FGModuleCat.{u} ℤ)ᵒᵖ) :=
  ⟨inferInstance⟩

end Properties

section Links

variable (Λ : Type) [AddCommGroup Λ] [Module.Finite ℤ Λ]

/-- Over the integers, `Hom(Λ, 𝔾ₘ)` is the torus of the lattice `Λ`. -/
theorem obj_eq_torusOfLattice :
    (cartierDualTorus ℤ).obj (op (FGModuleCat.of ℤ Λ)) = torusOfLattice Λ :=
  rfl

/-- Over the integers, `Hom(ℤ, 𝔾ₘ)` is the multiplicative group. -/
theorem obj_int_eq_multiplicativeGroupScheme :
    (cartierDualTorus ℤ).obj (op (FGModuleCat.of ℤ ℤ)) = multiplicativeGroupScheme :=
  rfl

variable {Λ} {Λ' : Type} [AddCommGroup Λ'] [Module.Finite ℤ Λ'] (f : Λ →+ Λ')

/-- Over the integers, the morphism of a homomorphism of lattices is the homomorphism of their
tori. -/
theorem map_eq_torusOfLattice_map :
    (cartierDualTorus ℤ).map (FGModuleCat.ofHom f.toIntLinearMap).op = torusOfLattice.map f :=
  rfl

end Links

end AlgebraicGeometry.CartierDualTorusSanity
