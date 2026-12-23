import Canon.AlgebraicGeometry.Spectral.PDivisibleGroup.Deformation
import Canon.Lemmas.ComplementaryLemmas.Spectral.HomotopyMap

/-!
# Extension of scalars for deformations of p-divisible groups

A map `f : A → A'` of `E∞`-rings takes a p-divisible group over `A`, given by the algebras `F(M)` of
functions on its torsion, to one over `A'`. A family of `A`-algebra maps `F(M) → F'(M)` presents
`F'` as the extension of scalars of `F` if `π₀F'(M)` is `π₀F(M)` with scalars extended to `π₀A'`.
Taggings are carried along.

## Main definitions

* `AdicEInfinityRing.Tagging.map`: extension of scalars for taggings.
* `ComplementaryLemmas.CarriesTaggings`: a map of functors over a ring map carries one class of taggings to
  another.
* `ComplementaryLemmas.familyPointsMap`: the effect of algebra maps `F(M) → F'(M)` on points.
-/

universe w v u

open CategoryTheory EInfinityRingSpace Opposite
open CommAlgCat (restrictScalars restrictScalarsCompIso)
open CategoryTheory.Functor (isoWhiskerLeft isoWhiskerRight)

noncomputable section

section Taggings

variable {P : Operad.EInfinityPair.{u}} {R₀ : Type u} [CommRing R₀] {V : Type v} [Category.{w} V]
  {A A' : AdicEInfinityRing P} {G₀ : CommAlgCat.{u} R₀ ⥤ V} {G : CommAlgCat.{u} A.pi0.ring ⥤ V}

/-- The image of a `G₀`-tagging `(I, μ, α)` of `G` over `A` under extension of scalars along
`φ : π₀A → π₀A'`: the `G₀`-tagging `(J, q ∘ μ, α_{π₀A'/J})` of
`G_{A'} = Res_φ ∘ G`, where `J` is an ideal of definition of `π₀A'` containing `φ(I)` and
`q : π₀A/I → π₀A'/J` is induced by `φ`.
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 3.1.5 (Functoriality).
Catalogue: ht-con-functoriality-of-def-g-0-in-the-adic-e-ring. -/
def AdicEInfinityRing.Tagging.map (t : Tagging A G₀ G) (φ : A.pi0.ring →+* A'.pi0.ring)
    (J : Ideal A'.pi0.ring) (hJ : IsIdealOfDefinition J) (h : t.I.map φ ≤ J) :
    Tagging A' G₀ (restrictScalars φ ⋙ G) where
  I := J
  isIdealOfDefinition := hJ
  μ := (Ideal.quotientMap J φ (Ideal.map_le_iff_le_comap.1 h)).comp t.μ
  α := isoWhiskerRight (restrictScalarsCompIso t.μ _ _ fun _ => rfl).symm G₀ ≪≫
    isoWhiskerLeft
      (restrictScalars (Ideal.quotientMap J φ (Ideal.map_le_iff_le_comap.1 h))) t.α ≪≫
    isoWhiskerRight (restrictScalarsCompIso (Ideal.Quotient.mk t.I) _
      ((Ideal.Quotient.mk J).comp φ) fun _ => Ideal.quotientMap_mk) G ≪≫
    isoWhiskerRight (restrictScalarsCompIso φ (Ideal.Quotient.mk J) _ fun _ => rfl).symm G

open AdicEInfinityRing

/-- Let `G` be a functor on `π₀A`-algebras and `G'` one on `π₀A'`-algebras, and let `θ` compare `G'`
with the extension of scalars of `G` along `φ : π₀A → π₀A'`. Then `θ` carries the class `c` of
`G₀`-taggings of `G` to the class `c'` of `G₀`-taggings of `G'`. -/
def ComplementaryLemmas.CarriesTaggings {G' : CommAlgCat.{u} A'.pi0.ring ⥤ V}
    (φ : A.pi0.ring →+* A'.pi0.ring) (θ : G' ⟶ restrictScalars φ ⋙ G)
    (c : Quot (Tagging.Rel (G₀ := G₀) (G := G))) (c' : Quot (Tagging.Rel (G₀ := G₀) (G := G'))) :
    Prop :=
  ∃ (t : Tagging A G₀ G) (t' : Tagging A' G₀ G') (J : Ideal A'.pi0.ring)
    (hJ : IsIdealOfDefinition J) (h : t.I.map φ ≤ J),
    Quot.mk _ t = c ∧ Quot.mk _ t' = c' ∧ t'.IsCompatible θ (t.map φ J hJ h)

end Taggings

namespace ComplementaryLemmas

open Spectral (pi0Hom)

variable {P : Operad.EInfinityPair.{u}} {A B : EInfinityRingSpace P} (f : A ⟶ B) (A₀ : A.Pi0Ring)
  (B₀ : B.Pi0Ring)

/-- The ring `π₀U` of an algebra `U` over `B` is an algebra over `π₀A` in two ways, through `π₀B`
and because `U` is an algebra over `A`. They agree. -/
def componentsRestrict : Under.map f ⋙ pathComponentsFunctor A₀ ⟶
    pathComponentsFunctor B₀ ⋙ restrictScalars (pi0Hom f A₀ B₀) where
  app U :=
    letI : Algebra A₀.ring (PathComponents B₀ U) := Algebra.compHom _ (pi0Hom f A₀ B₀)
    CommAlgCat.ofHom (X := PathComponents A₀ ((Under.map f).obj U)) (Y := PathComponents B₀ U)
      { toFun := fun x => x
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun x => by
          change componentsMap (f ≫ U.hom) (A₀.equiv x) =
            componentsMap U.hom (B₀.equiv (pi0Hom f A₀ B₀ x))
          rw [Spectral.equiv_pi0Hom]
          generalize A₀.equiv x = y
          induction y
          rfl }
  naturality _ _ _ := rfl

variable {p : ℕ} [Fact p.Prime] {F : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩ ⥤ Under A}
  {F' : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩ ⥤ Under B}

/-- Maps `F(M) → F'(M)` of `A`-algebras from a family of algebras over `A` to one over `B` give maps
`π₀F(M) → π₀F'(M)` of `π₀A`-algebras. -/
abbrev familyComponentsMap (η : F ⟶ F' ⋙ Under.map f) : F ⋙ pathComponentsFunctor A₀ ⟶
    F' ⋙ pathComponentsFunctor B₀ ⋙ restrictScalars (pi0Hom f A₀ B₀) :=
  Functor.whiskerRight η (pathComponentsFunctor A₀) ≫
    Functor.whiskerLeft F' (componentsRestrict f A₀ B₀)

/-- The maps `Hom(π₀F'(M), X) → Hom(π₀F(M), X)` that such maps give for commutative `π₀B`-algebras
`X`. They are bijections for every `X` exactly if `π₀F'(M)` is `π₀F(M)` with scalars extended to
`π₀B`. -/
def familyPointsMap (η : F ⟶ F' ⋙ Under.map f) : (familyPoints B₀ p).obj (op F') ⟶
    restrictScalars (pi0Hom f A₀ B₀) ⋙ (familyPoints A₀ p).obj (op F) where
  app X :=
    { app := fun M => TypeCat.ofHom fun x =>
        (familyComponentsMap f A₀ B₀ η).app M.unop ≫ (restrictScalars _).map x
      naturality := fun M N g => by
        ext x
        exact ((familyComponentsMap f A₀ B₀ η).naturality_assoc g.unop
          ((restrictScalars _).map x)).symm }
  naturality _ _ _ := rfl

end ComplementaryLemmas
