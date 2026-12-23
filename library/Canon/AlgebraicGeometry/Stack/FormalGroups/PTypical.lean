import Canon.RingTheory.FormalGroup.PTypical
import Canon.RingTheory.FormalGroup.Lazard
import Canon.RingTheory.HopfAlgebra.FormalGroup
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Grothendieck
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nilpotent.Lemmas

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- A formal group `G` over `Spec A` with a coordinate `x` (Goerss's objects of `M_coord` over
`Spec A`): a functor from `A`-algebras to abelian groups, a natural bijection `x : G(B) ≃ Nil(B)`
with `x(0) = 0` (`x : G ≅ Â¹`), and the formal group law `x₁ +_{(G,x)} x₂` over `A` with
`x(g + h) = F(x g, x h)`, the power series evaluated at the nilpotents `x g`, `x h`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Definition 2.40, part 2.
Catalogue: ht-def-p-typical-coordinate. -/
structure CoordinatizedFormalGroup (A : CommRingCat.{u}) where
  /-- The formal group `G`, on `A`-algebras. -/
  toFunctor : Under A ⥤ AddCommGrpCat.{u}
  /-- The coordinate `x : G(B) ≃ Nil(B)`. -/
  coord (B : Under A) : toFunctor.obj B ≃ nilradical B.right
  coord_zero (B : Under A) : (coord B 0 : B.right) = 0
  coord_natural {B C : Under A} (f : B ⟶ C) (g : toFunctor.obj B) :
    (coord C ((toFunctor.map f).hom g) : C.right) = f.right.hom (coord B g)
  /-- The formal group law of `(G, x)`. -/
  law : FormalGroup.FGL A
  coord_add (B : Under A) (g h : toFunctor.obj B) :
    (coord B (g + h) : B.right) = MvPowerSeries.constantCoeff (MvPowerSeries.subst
      (fun i ↦ (MvPowerSeries.C (![(coord B g : B.right), (coord B h : B.right)] i) :
        MvPowerSeries Unit B.right))
      (MvPowerSeries.map B.hom.hom law.toFormalGroup.toPowerSeries))

namespace CoordinatizedFormalGroup

variable {A A' : CommRingCat.{u}}

/-- A morphism `(G, x) → (H, y)` of formal groups with (`p`-typical) coordinates: a homomorphism of
the underlying formal groups; the coordinates play no role.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Definition 2.40, part 2.
Catalogue: ht-def-p-typical-coordinate. -/
abbrev Homomorphism (G H : CoordinatizedFormalGroup A) : Type (u + 1) :=
  G.toFunctor ⟶ H.toFunctor

/-- The coordinate `x` of `G` is `p`-typical: the formal group law `x₁ +_{(G,x)} x₂` over `A` is
`p`-typical (Goerss, Definition 2.40, part 1).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Definition 2.40, part 2.
Catalogue: ht-def-p-typical-coordinate. -/
def IsPTypical (p : ℕ) (G : CoordinatizedFormalGroup A) : Prop :=
  G.law.IsPTypical p

/-- The fibre of `M_coord` over `Spec A`: morphisms are isomorphisms of the underlying formal
groups, not required to preserve coordinates.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 48, prose.
Catalogue: ht-con-the-prestacks-mpfgl-and-mpcoord-of-p-typical-formal-group-la. -/
instance instCategory : Category (CoordinatizedFormalGroup A) where
  Hom G H := G.toFunctor ≅ H.toFunctor
  id _ := Iso.refl _
  comp e e' := e ≪≫ e'
  id_comp e := Iso.refl_trans e
  comp_id e := Iso.trans_refl e
  assoc e e' e'' := Iso.trans_assoc e e' e''

/-- Base change of `(G, x)` along `f : A → A'`: restrict `G` and `x` to `A'`-algebras; the
formal group law is `f_* F`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 48, prose.
Catalogue: ht-con-the-prestacks-mpfgl-and-mpcoord-of-p-typical-formal-group-la. -/
def baseChange (f : A ⟶ A') (G : CoordinatizedFormalGroup A) : CoordinatizedFormalGroup A' where
  toFunctor := Under.map f ⋙ G.toFunctor
  coord B := G.coord ((Under.map f).obj B)
  coord_zero _ := G.coord_zero _
  coord_natural g x := G.coord_natural ((Under.map f).map g) x
  law := (FormalGroup.FGL.baseChange f.hom).obj G.law
  coord_add B g h := G.coord_add ((Under.map f).obj B) g h

/-- Base change along `f : A → A'` as a functor between the fibres of `M_coord`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 48, prose.
Catalogue: ht-con-the-prestacks-mpfgl-and-mpcoord-of-p-typical-formal-group-la. -/
def baseChangeFunctor (f : A ⟶ A') :
    CoordinatizedFormalGroup A ⥤ CoordinatizedFormalGroup A' where
  obj := baseChange f
  map e := Functor.isoWhiskerLeft (Under.map f) e

/-- The underlying formal group of `(G, x)` as a formal group over `Spec A`
(`FormalGroupOverSpec A`, on `CommAlgCat A ≌ Under A`): the coordinate `x` is a global
isomorphism `G ≅ Â¹`, so the cover is `s = {1}`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Definition 2.40, part 2.
Catalogue: ht-def-p-typical-coordinate. -/
def toFormalGroupOverSpec (G : CoordinatizedFormalGroup A) : FormalGroupOverSpec A :=
  have bij {B C : CommAlgCat.{u} A} (f : B ⟶ C) (hf : Function.Bijective f.hom) :
      Function.Bijective (G.toFunctor.map ((commAlgCatEquivUnder A).functor.map f)).hom := by
    have nat (g) : (G.coord _ ((G.toFunctor.map ((commAlgCatEquivUnder A).functor.map f)).hom
        g)).1 = f.hom (G.coord _ g).1 := G.coord_natural _ g
    refine ⟨fun g g' h ↦ (G.coord _).injective (Subtype.ext (hf.1 ?_)), fun z ↦ ?_⟩
    · rw [← nat, ← nat, h]
    · obtain ⟨b, hb⟩ := hf.2 (G.coord _ z).1
      have hn : IsNilpotent b := by
        obtain ⟨n, hn⟩ := mem_nilradical.mp (G.coord _ z).2
        exact ⟨n, hf.1 ((map_pow _ _ _).trans
          ((congrArg (· ^ n) hb).trans (hn.trans (map_zero _).symm)))⟩
      refine ⟨(G.coord ((commAlgCatEquivUnder A).functor.obj B)).symm
        ⟨b, mem_nilradical.mpr hn⟩, (G.coord _).injective (Subtype.ext ?_)⟩
      rw [nat, Equiv.apply_symm_apply]
      exact hb
  { toFunctor := (commAlgCatEquivUnder A).functor ⋙ G.toFunctor
    subsingleton := fun B _ ↦
      (G.coord ((commAlgCatEquivUnder A).functor.obj B)).subsingleton_congr.mpr
        ⟨fun x y ↦ Subtype.ext (Subsingleton.elim (α := B) x.1 y.1)⟩
    locally_formal_line := by
      refine ⟨{1}, by rw [Finset.coe_singleton, Ideal.span_singleton_one], fun B ↦ ?_,
        fun _ _ ↦ ⟨fun B _ ↦ G.coord _, fun B _ ↦ Subtype.ext (G.coord_zero _),
          fun _ _ _ _ f x ↦ G.coord_natural _ x⟩⟩
      have hB := bij (toAwayAlg B 1) ((IsLocalization.atUnit B (algebraMap A B 1)
        (by rw [map_one]; exact isUnit_one) (S := Localization.Away (algebraMap A B 1))).bijective)
      refine ⟨fun x y h ↦ hB.1 (h 1 (Finset.mem_singleton_self 1)), fun z _ ↦ ?_⟩
      obtain ⟨x, hx⟩ := hB.2 (z 1 (Finset.mem_singleton_self 1))
      refine ⟨x, fun a ha ↦ ?_⟩
      obtain rfl := Finset.mem_singleton.mp ha
      exact hx }

end CoordinatizedFormalGroup

/-- The strict functor `A ↦ fgl(A)` on rings, with base change `f_*`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 48, prose.
Catalogue: ht-con-the-prestacks-mpfgl-and-mpcoord-of-p-typical-formal-group-la. -/
def fglFunctor : CommRingCat.{u} ⥤ Cat.{u, u} where
  obj A := Cat.of (FormalGroup.FGL A)
  map f := (FormalGroup.FGL.baseChange f.hom).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The strict functor `A ↦` (formal groups with a coordinate over `Spec A`, and isomorphisms).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 48, prose.
Catalogue: ht-con-the-prestacks-mpfgl-and-mpcoord-of-p-typical-formal-group-la. -/
def coordFunctor : CommRingCat.{u} ⥤ Cat.{u + 1, u + 1} where
  obj A := Cat.of (CoordinatizedFormalGroup A)
  map f := (CoordinatizedFormalGroup.baseChangeFunctor f).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The prestack `M_pfgl` of `p`-typical formal group laws, as a category fibred in groupoids over
affine schemes: the objects `(Spec A, F)` of `M_fgl` with `A` a `ℤ_(p)`-algebra and `F`
`p`-typical.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 48, prose.
Catalogue: ht-con-the-prestacks-mpfgl-and-mpcoord-of-p-typical-formal-group-la. -/
abbrev PTypicalFGLPrestack (p : ℕ) :=
  ObjectProperty.FullSubcategory fun X : (Grothendieck fglFunctor.{u})ᵒᵖ ↦
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → IsUnit (ℓ : X.unop.base)) ∧
      FormalGroup.FGL.IsPTypical p (X.unop.fiber : FormalGroup.FGL X.unop.base)

/-- The prestack `M_pcoord` of formal groups with a `p`-typical coordinate, as a category fibred
in groupoids over affine schemes: the objects `(Spec A, G, x)` of `M_coord` with `A` a
`ℤ_(p)`-algebra and `x` `p`-typical.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 48, prose.
Catalogue: ht-con-the-prestacks-mpfgl-and-mpcoord-of-p-typical-formal-group-la. -/
abbrev PTypicalCoordPrestack (p : ℕ) :=
  ObjectProperty.FullSubcategory fun X : (Grothendieck coordFunctor.{u})ᵒᵖ ↦
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → IsUnit (ℓ : X.unop.base)) ∧
      (X.unop.fiber : CoordinatizedFormalGroup X.unop.base).IsPTypical p

end AlgebraicGeometry

namespace FormalGroup.FGL

variable {R : Type*} [CommRing R]

/-- The action of `λ ∈ Rˣ = 𝔾_m(R)` on formal group laws: `x +_{λF} y = λ⁻¹((λx) +_F (λy))`, the
transport of `F` along `x ↦ λ⁻¹x`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Remark 2.46, first part.
Catalogue: ht-con-grading-on-the-lazard-ring. -/
def rescale (u : Rˣ) (F : FGL R) : FGL R :=
  F.transport (PowerSeries.C (↑u⁻¹ : R) * PowerSeries.X)
    (by simp only [map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, mul_zero])
    (by simp only [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_C, Units.isUnit])

/-- The coordinate change `x ↦ λ⁻¹x`, an isomorphism `F ⟶ λF`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Remark 2.46, first part.
Catalogue: ht-con-grading-on-the-lazard-ring. -/
def rescaleIso (u : Rˣ) (F : FGL R) : F ⟶ F.rescale u :=
  F.transportIso (PowerSeries.C (↑u⁻¹ : R) * PowerSeries.X)
    (by simp only [map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, mul_zero])
    (by simp only [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_C, Units.isUnit])

/-- The `𝔾_m`-action on the groupoid `fgl(R)`; on `φ : F → G` it is
`(λφ)(x) = λ⁻¹φ(λx) : λF → λG`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Remark 2.46, third part.
Catalogue: ht-con-the-gm-action-on-isomorphisms-of-formal-group-laws-and-the-g. -/
def rescaleFunctor (u : Rˣ) : FGL R ⥤ FGL R where
  obj := rescale u
  map {F G} φ := inv (rescaleIso u F) ≫ φ ≫ rescaleIso u G
  map_id _ := by simp only [Category.id_comp, IsIso.inv_hom_id]
  map_comp _ _ := by simp only [Category.assoc, IsIso.hom_inv_id_assoc]

end FormalGroup.FGL

namespace MvPolynomial

variable {ι k S : Type*} [CommRing k] [CommRing S]

/-- The elements of `S` of degree `n` for the `𝔾_m`-action with weights `w` on the generators `a`
of a presentation `π : k[a] → S`: the `x` with `ψ(y) = tⁿ ⊗ x` for a lift `y` of `x`, where
`ψ(a) = t^{w a} ⊗ a`; that is, the image under `π` of Mathlib's weight-`n` homogeneous polynomials
`MvPolynomial.weightedHomogeneousSubmodule k w n`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Remark 2.46, first part.
Catalogue: ht-con-grading-on-the-lazard-ring. -/
def gmGrading (π : MvPolynomial ι k →+* S) (w : ι → ℤ) (n : ℤ) : AddSubgroup S :=
  (weightedHomogeneousSubmodule k w n).toAddSubgroup.map π.toAddMonoidHom

end MvPolynomial

namespace FormalGroup

open MvPolynomial (X)

/-- The weight `i + j - 1` of the generator `a_{ij}` of the Lazard ring.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Remark 2.46, first part.
Catalogue: ht-con-grading-on-the-lazard-ring. -/
def lazardWeight (e : LazardIndex) : ℤ := ((e.1 0 + e.1 1 : ℕ) : ℤ) - 1

/-- The grading on the Lazard ring from the `𝔾_m`-action `λF`: `L_n`, the elements of degree
`n`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Remark 2.46, first part.
Catalogue: ht-con-grading-on-the-lazard-ring. -/
def lazardGrading (n : ℤ) : AddSubgroup LazardRing :=
  MvPolynomial.gmGrading (Ideal.Quotient.mk lazardIdeal) lazardWeight n

/-- The grading on `V = k[u₁, u₂, …]` (`k = ℤ_(p)` in the source, `uᵢ = X i`) from the
`𝔾_m`-action: `uᵢ` has degree `pⁱ - 1`; Mathlib's weight-`n` homogeneous polynomials
`MvPolynomial.weightedHomogeneousSubmodule`. Here `p` is any natural number (the source's
notion is the case `p` prime).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Remark 2.46, second part.
Catalogue: ht-con-grading-of-the-p-typical-generators-u-i. -/
def pTypicalGrading (p : ℕ) (k : Type*) [CommRing k] (n : ℤ) :
    Submodule k (MvPolynomial ℕ+ k) :=
  MvPolynomial.weightedHomogeneousSubmodule k (fun i : ℕ+ ↦ (p : ℤ) ^ (i : ℕ) - 1) n

/-- The ring `W = L[a₀^{±1}, a₁, …]` of the universal isomorphism `φ(x) = Σ aᵢ x^{i+1}`,
`aᵢ = X i`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Remark 2.46, third part.
Catalogue: ht-con-the-gm-action-on-isomorphisms-of-formal-group-laws-and-the-g. -/
abbrev LazardIsoRing : Type := Localization.Away (X 0 : MvPolynomial ℕ LazardRing)

/-- The grading on `W` from the `𝔾_m`-action `λφ`: `a_{ij} ∈ L` has degree `i + j - 1` and `aᵢ`
degree `i`, on the presentation by the `a_{ij}`, the `aᵢ` and `a₀⁻¹` (degree `0`).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Remark 2.46, third part.
Catalogue: ht-con-the-gm-action-on-isomorphisms-of-formal-group-laws-and-the-g. -/
def lazardIsoGrading (n : ℤ) : AddSubgroup LazardIsoRing :=
  MvPolynomial.gmGrading (MvPolynomial.eval₂Hom (Int.castRingHom _) (Sum.elim
      (fun e ↦ algebraMap (MvPolynomial ℕ LazardRing) LazardIsoRing
        (MvPolynomial.C (Ideal.Quotient.mk lazardIdeal (X e))))
      (Sum.elim (fun i ↦ algebraMap (MvPolynomial ℕ LazardRing) LazardIsoRing (X i))
        fun _ : Unit ↦ IsLocalization.Away.invSelf
        (S := LazardIsoRing) (X 0 : MvPolynomial ℕ LazardRing))))
    (Sum.elim lazardWeight (Sum.elim (fun i : ℕ ↦ (i : ℤ)) fun _ ↦ 0)) n

/-- The ring `V[t₀^{±1}, t₁, …]` of the universal isomorphism of `p`-typical laws,
`uᵢ = X (inl i)`, `tᵢ = X (inr i)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Remark 2.46, third part.
Catalogue: ht-con-the-gm-action-on-isomorphisms-of-formal-group-laws-and-the-g. -/
abbrev PTypicalIsoRing (k : Type*) [CommRing k] : Type _ :=
  Localization.Away (X (.inr 0) : MvPolynomial (ℕ+ ⊕ ℕ) k)

/-- The grading on `V[t₀^{±1}, t₁, …]` from the `𝔾_m`-action: `uᵢ`, `tᵢ` have degree `pⁱ - 1`
(`t₀` degree `0`), on the presentation by the `uᵢ`, the `tᵢ` and `t₀⁻¹` (degree `0`).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Remark 2.46, third part.
Catalogue: ht-con-the-gm-action-on-isomorphisms-of-formal-group-laws-and-the-g. -/
def pTypicalIsoGrading (p : ℕ) (k : Type*) [CommRing k] (n : ℤ) :
    AddSubgroup (PTypicalIsoRing k) :=
  MvPolynomial.gmGrading (MvPolynomial.eval₂Hom (algebraMap k _) (Sum.elim
      (Sum.elim (fun i ↦ algebraMap (MvPolynomial (ℕ+ ⊕ ℕ) k) _ (X (Sum.inl i)))
        fun i ↦ algebraMap (MvPolynomial (ℕ+ ⊕ ℕ) k) _ (X (Sum.inr i)))
      fun _ : Unit ↦ IsLocalization.Away.invSelf (S := PTypicalIsoRing k)
        (X (.inr 0) : MvPolynomial (ℕ+ ⊕ ℕ) k)))
    (Sum.elim (Sum.elim (fun i : ℕ+ ↦ (p : ℤ) ^ (i : ℕ) - 1) fun i : ℕ ↦ (p : ℤ) ^ i - 1)
      fun _ ↦ 0) n

end FormalGroup
