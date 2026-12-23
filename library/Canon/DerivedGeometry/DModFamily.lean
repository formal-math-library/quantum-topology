import Canon.DerivedGeometry.DeRham
import Canon.InfinityCat.MappingFibration

/-!
# Limits of D-modules over affine schemes

The points of a prestack `Y` are the affine schemes `S → Y`, and the infinity-categories
`D-mod(S)` form a diagram over them, with pullback along the maps over `Y`; so they do over every
family `p : K ⟶ animatedAlgebras k` of affine schemes.  The points of `S_dR` over `A` are the maps
from the algebra of `S` to `(π₀ A)_red`, so all these points together are the pairs of a point of
`K` and such a map, and the limit of the diagram is formed by the coCartesian sections over them.

## Main definitions

* `DerivedGeometry.deRhamPointsOfFamily e`: the dg points of `Y_dR`, for a prestack `Y` with points
  `e` or for several prestacks together.
* `DerivedGeometry.DModLimit p`: the limit of the `D-mod(S)`, with `dmodLimitProj p`.
* `DerivedGeometry.Prestack.IsPointExtension f ev`: `ev` carries a point `f x` along maps out of
  its algebra.
* `DerivedGeometry.Prestack.deRhamPointsMap g hg`: the map `f_dR` of a map `f`, on dg points.
* `DerivedGeometry.Prestack.dmodToLimit x ev h Y₂ f`: the pullback `f†` along a map `f : Y₁ ⟶ Y₂`
  of prestacks, for `D-mod(Y₁)` as the limit of the `D-mod(S)`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {K : SSet.{u + 1}}

/-- The pairs of a point `x` of `K` and an arrow `p x → A` of animated algebras: the points of
the affine prestacks `Spec (p x)`, all together.

See more: standard textbooks -/
abbrev arrowsFrom (p : K ⟶ animatedAlgebras k) :
    (K ⊗ (ihom (Δ[1] : SSet.{u + 1})).obj (animatedAlgebras k)).Subcomplex :=
  fibreProduct p (InfinityCat.arrowSource (animatedAlgebras k))

/-- The end of the arrow of such a pair. -/
abbrev arrowsFrom.target (p : K ⟶ animatedAlgebras k) :
    (arrowsFrom p : SSet.{u + 1}) ⟶ animatedAlgebras k :=
  (arrowsFrom p).ι ≫ snd _ _ ≫ InfinityCat.arrowTarget _

/-- A point with the identity arrow of its image is a pair. -/
theorem range_arrowsFrom_identity_le (p : K ⟶ animatedAlgebras k) :
    Subcomplex.range (lift (𝟙 K) (p ≫ InfinityCat.constantArrows _)) ≤ arrowsFrom p := by
  rintro d _ ⟨x, rfl⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (InfinityCat.constantArrows_evalAt (animatedAlgebras k) (stdSimplex.obj₀Equiv.symm 0)) d)
    (p.app d x)).symm

/-- A point of `K` with the identity arrow of its image. -/
def arrowsFrom.identity (p : K ⟶ animatedAlgebras k) : K ⟶ (arrowsFrom p : SSet.{u + 1}) :=
  Subcomplex.lift (lift (𝟙 K) (p ≫ InfinityCat.constantArrows _))
    (range_arrowsFrom_identity_le p)

/-- The dg points of the de Rham prestack `Y_dR` of a prestack `Y` with points
`e : E ⟶ animatedAlgebras k`: the pairs of a dg algebra `R`, for an affine scheme `S`, and a point
of `Y` over `(π₀ R)_red`, for a map `(ᶜˡS)_red → Y`.  If `e` holds the points of several prestacks,
these are the dg points of all their de Rham prestacks.  Here `k` is any commutative ring that
contains `ℚ`, where the source has an algebraically closed field of characteristic zero.

See more: gaitsgory-outline-gl2 p.28
Convention: a prestack is given by its points, a simplicial set E over the animated algebras; e need not be a left fibration, so that the points of a family of prestacks form one simplicial set over the animated algebras; the dg algebras present the animated algebras, for k containing ℚ; k may be any such ring, where the source has an algebraically closed field of characteristic zero. -/
abbrev deRhamPointsOfFamily [Algebra ℚ k] {E : SSet.{u + 1}} (e : E ⟶ animatedAlgebras k) :
    (E ⊗ DGAlgebra k).Subcomplex :=
  fibreProduct e (toAnimated k ≫ animatedAlgebras.reducedPoints k)

/-- The dg algebra of such a pair. -/
abbrev deRhamPointsOfFamily.algebra [Algebra ℚ k] {E : SSet.{u + 1}} (e : E ⟶ animatedAlgebras k) :
    (deRhamPointsOfFamily e : SSet.{u + 1}) ⟶ DGAlgebra k :=
  (deRhamPointsOfFamily e).ι ≫ snd _ _

variable [Algebra ℚ k]

/-- The limit of the symmetric monoidal infinity-categories `D-mod(S)` over all affine schemes `S`
over a prestack `Y` with points `p : K ⟶ animatedAlgebras k`, with pullback along the maps over `Y`,
or over any other family `p` of affine schemes.  An object is a family of modules at all the dg
points of all the `S_dR` that sends every map of these points, also one over a map of `K`, to an
equivalence with the base change.  For all the points of `Y` this is `D-mod(Y)`, the sheaves on
`Y_dR`: pullback is an equivalence between the two
(`FurtherNotions.DModFamily.isEquivalence_dmodToLimit_id`). This is the form of section 1.3.1 of
Gaitsgory's paper on the space of rational maps; section 5.2.1 there has the tensor product.  Here
`k` is any commutative ring that contains `ℚ`, where the source has an algebraically closed field of
characteristic zero.

See more: gaitsgory-outline-gl2 p.28
Convention: D-mod(Y) in the equivalent form of the limit of the D-mod(S) over the affine schemes S over Y, a simplicial set K with their algebras p; any family p may stand there; with tensor product, over pointed finite sets; limits of coCartesian sections are taken over the union of the index simplicial sets; k may be any commutative ring that contains ℚ, where the source has an algebraically closed field of characteristic zero. -/
def DModLimit (p : K ⟶ animatedAlgebras k) : SSet.{u + 1} :=
  InfinityCat.coCartesianSections (moduleFamilyProj k)
    (deRhamPointsOfFamily.algebra (arrowsFrom.target p) ▷ InfinityCat.NFin.{u + 1})

/-- The modules of an object of the limit at the dg points, with its finite pointed set. -/
def dmodLimitFamily (p : K ⟶ animatedAlgebras k) :
    DModLimit p ⟶ (ihom (deRhamPointsOfFamily (arrowsFrom.target p) : SSet.{u + 1})).obj
      (moduleFamily k) ⊗ InfinityCat.NFin.{u + 1} :=
  Subcomplex.ι _

/-- The map of the limit of D-modules to pointed finite sets, its pointwise tensor product.

See more: gaitsgory-outline-gl2 p.28
Convention: a symmetric monoidal structure is given as the map of its total simplicial set to pointed finite sets; any family p may stand there, and k may be any commutative ring that contains ℚ, where the source has the points of a prestack over an algebraically closed field of characteristic zero. -/
abbrev dmodLimitProj (p : K ⟶ animatedAlgebras k) : DModLimit p ⟶ InfinityCat.NFin.{u + 1} :=
  dmodLimitFamily p ≫ snd _ _

namespace Prestack

variable {Y : Prestack k}

omit [Algebra ℚ k] in
/-- For points `f` of a prestack, `ev` is their extension along arrows: it sends a pair of a point
`f x` and a map out of its algebra to a point over the end of the map, and `(f x, id)` to `f x`,
coherently.  It exists (`DerivedGeometry.Prestack.exists_isPointExtension`) and is unique up to a
homotopy over the ends of the maps
(`DerivedGeometry.Prestack.IsPointExtension.exists_homotopy`).

See more: standard textbooks -/
def IsPointExtension (f : K ⟶ Y.points)
    (ev : (arrowsFrom (f ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points) : Prop :=
  ev ≫ Y.proj = arrowsFrom.target (f ≫ Y.proj) ∧ arrowsFrom.identity (f ≫ Y.proj) ≫ ev = f

/-- A map of points carries the points over reduced quotients to points over them. -/
theorem range_deRhamPointsMap_le {E : SSet.{u + 1}} {e : E ⟶ animatedAlgebras k}
    (g : E ⟶ Y.points) (hg : g ≫ Y.proj = e) :
    Subcomplex.range ((deRhamPointsOfFamily e).ι ≫ lift (fst _ _ ≫ g) (snd _ _ ≫ toAnimated k)) ≤
      fibreProduct Y.proj (animatedAlgebras.reducedPoints k) := by
  rintro d _ ⟨⟨⟨x, R⟩, hx⟩, rfl⟩
  change Y.proj.app d (g.app d x) =
    (animatedAlgebras.reducedPoints k).app d ((toAnimated k).app d R)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hg d) x
  exact h.trans hx

/-- With their dg algebras these are dg points of `Y_dR`. -/
theorem range_lift_deRhamPointsMap_le {E : SSet.{u + 1}} {e : E ⟶ animatedAlgebras k}
    (g : E ⟶ Y.points) (hg : g ≫ Y.proj = e) :
    Subcomplex.range (lift (Subcomplex.lift _ (range_deRhamPointsMap_le g hg))
      (deRhamPointsOfFamily.algebra e)) ≤ dgPoints (deRham Y) := by
  rintro d _ ⟨x, rfl⟩
  rfl

/-- The map `f_dR : X_dR → Y_dR` of a map `f : X → Y` of prestacks, on dg points.  The points of `X`
are given by `e` and the map `f` by its map `g` of points over the animated algebras.  If `e` holds
the points of several prestacks, these are the maps `f_dR` of their maps to `Y`, all together. -/
def deRhamPointsMap {E : SSet.{u + 1}} {e : E ⟶ animatedAlgebras k} (g : E ⟶ Y.points)
    (hg : g ≫ Y.proj = e) :
    (deRhamPointsOfFamily e : SSet.{u + 1}) ⟶ dgPoints (deRham Y) :=
  Subcomplex.lift _ (range_lift_deRhamPointsMap_le g hg)

/-- The map `f_dR` keeps the dg algebras. -/
theorem deRhamPointsMap_algebra {E : SSet.{u + 1}} {e : E ⟶ animatedAlgebras k}
    (g : E ⟶ Y.points) (hg : g ≫ Y.proj = e) :
    deRhamPointsMap g hg ≫ dgPoints.algebra (deRham Y) = deRhamPointsOfFamily.algebra e :=
  (Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _)

/-- The restriction of a D-module on `Y` respects base change, so it is in the limit. -/
theorem coCartesianSections_le_dmodLimit (x : K ⟶ Y.points)
    (ev : (arrowsFrom (x ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points)
    (h : IsPointExtension x ev) :
    InfinityCat.coCartesianSections (moduleFamilyProj k) (deRhamPointsMap ev h.1 ▷ _ ≫
        dgPoints.algebra (deRham Y) ▷ InfinityCat.NFin.{u + 1}) ≤
      InfinityCat.coCartesianSections (moduleFamilyProj k)
        (deRhamPointsOfFamily.algebra (arrowsFrom.target (x ≫ Y.proj)) ▷
          InfinityCat.NFin.{u + 1}) := by
  rw [← comp_whiskerRight, deRhamPointsMap_algebra ev h.1]

/-- The pullback `f†` of D-modules along a map `f : Y₁ → Y₂` of prestacks, for `D-mod(Y₁)` as the
limit of the `D-mod(S)` over affine schemes `S` over `Y₁`: over all of them, or over those of a
family.  A D-module on `Y₂` is pulled back to `Y₁` and from there to every `S`.  The points `x` of
`Y₁` are the maps `S → Y₁` by Yoneda, and `ev` is what these do to the points of each `S`; since `x`
determines `ev` up to homotopy, another `ev` gives an equivalent functor.  If `f` is not given it is
the identity of `Y₁`.  Here `k` is any commutative ring that contains `ℚ`, where the source has an
algebraically closed field of characteristic zero.  For the identity of `Y₁` and all its points it
is an equivalence: `FurtherNotions.DModFamily.isEquivalence_dmodToLimit_id`.

See more: gaitsgory-outline-gl2 p.28
Convention: D-mod(Y₁) as the limit of the D-mod(S) over all affine schemes S over Y₁, or the limit over any family of them; x holds their maps to Y₁ as points, ev what these do on points: each x has an ev, unique up to homotopy; with tensor products, as a map of total simplicial sets over pointed finite sets; k may be any commutative ring that contains ℚ, where the source has an algebraically closed field of characteristic zero. -/
def dmodToLimit {Y₁ : Prestack k} (x : K ⟶ Y₁.points)
    (ev : (arrowsFrom (x ≫ Y₁.proj) : SSet.{u + 1}) ⟶ Y₁.points) (h : IsPointExtension x ev)
    (Y₂ : Prestack k := Y₁) (f : Y₁ ⟶ Y₂ := by exact 𝟙 _) :
    (DModTensor Y₂ : SSet.{u + 1}) ⟶ DModLimit (x ≫ Y₁.proj) :=
  dmodPullback f ≫ InfinityCat.coCartesianSectionsRestrict _ _ (deRhamPointsMap ev h.1) ≫
    Subcomplex.homOfLE (coCartesianSections_le_dmodLimit x ev h)

/-- For the identity D-modules are restricted to the affine schemes of the family. -/
theorem dmodToLimit_id (x : K ⟶ Y.points)
    (ev : (arrowsFrom (x ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points) (h : IsPointExtension x ev) :
    dmodToLimit x ev h =
      InfinityCat.coCartesianSectionsRestrict _ _ (deRhamPointsMap ev h.1) ≫
        Subcomplex.homOfLE (coCartesianSections_le_dmodLimit x ev h) :=
  (congrArg (· ≫ _) (dmodPullback_id Y)).trans (Category.id_comp _)

end Prestack

end DerivedGeometry

end
