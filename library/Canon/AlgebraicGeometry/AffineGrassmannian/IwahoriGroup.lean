import Canon.AlgebraicGeometry.AffineGrassmannian.LoopAction
import Canon.RepresentationTheory.GeometricLanglands.AffineFlag

/-!
# The Iwahori group as a functor of groups

## Main definitions

* `ComplementaryLemmas.EquivariantCrystal.SubgroupFunctor`: a subgroup `S` of a functor of groups `G`.
* `ComplementaryLemmas.EquivariantCrystal.iwahori`: the Iwahori group as a subgroup of the loop group.
* `ComplementaryLemmas.iwahoriGroup`, `ComplementaryLemmas.affineFlags`: the Iwahori group `I` as a group object
  and the affine flag variety `Fl = LG/I` on which it acts.
* `ComplementaryLemmas.convolutionFlags`: the quotients `Fl = LG/I` and `LG ×^I Fl`.
-/

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra

noncomputable section

namespace ComplementaryLemmas.EquivariantCrystal

/-- A subgroup `S` of a functor of groups `G`: a subgroup `S(R)` of `G(R)` for each algebra `R`,
kept by the maps of algebras. -/
structure SubgroupFunctor {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) where
  /-- The subgroup over an algebra. -/
  carrier (R : CommAlgCat.{u} k) : Subgroup (G.obj R)
  /-- Maps of algebras keep the subgroups. -/
  map_mem {R R' : CommAlgCat.{u} k} (f : R ⟶ R') {g : G.obj R} :
    g ∈ carrier R → G.map f g ∈ carrier R'

namespace SubgroupFunctor

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (S : SubgroupFunctor G)

/-- A subgroup as a functor of groups. -/
def toFunctor : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (S.carrier R)
  map f := GrpCat.ofHom (((G.map f).hom.comp (S.carrier _).subtype).codRestrict (S.carrier _)
    fun g => S.map_mem f g.2)
  map_id R := by ext g; exact Functor.map_id_apply G R g.1
  map_comp f f' := by ext g; exact Functor.map_comp_apply G f f' g.1

/-- The inclusion of a subgroup. -/
def ι : S.toFunctor ⟶ G where
  app R := GrpCat.ofHom (S.carrier R).subtype

end SubgroupFunctor

variable (k : Type u) {H HQ : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing HQ]
  [HopfAlgebra k HQ]

/-- Evaluation of arcs at `t = 0` commutes with change of algebra. -/
theorem evalZero_map {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (a : ArcGroup k H R) :
    ArcGroup.evalZero k H R' ((arcGroupFunctor k H).map f a) =
      pointsMap k H f.hom (ArcGroup.evalZero k H R a) := by
  refine (pointsMap_comp k H _ _ a).symm.trans (Eq.trans ?_ (pointsMap_comp k H _ _ a))
  refine congrArg (fun φ => pointsMap k H φ a) (AlgHom.ext fun x => ?_)
  change PowerSeries.constantCoeff (PowerSeries.mapAlgHom f.hom x) =
    f.hom (PowerSeries.constantCoeff x)
  rw [PowerSeries.mapAlgHom_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rfl

/-- The inclusion of arcs into loops commutes with change of algebra. -/
theorem toLoopGroup_map {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (a : ArcGroup k H R) :
    ArcGroup.toLoopGroup k H R' ((arcGroupFunctor k H).map f a) =
      (loopGroupPresheaf k H).map f (ArcGroup.toLoopGroup k H R a) :=
  (pointsMap_comp k H _ _ a).symm.trans
    ((congrArg (fun φ => pointsMap k H φ a) (ofPowerSeriesAlgHom_mapAlgHom k f).symm).trans
      (pointsMap_comp k H _ _ a))

/-- Change of algebra keeps the Iwahori subgroups. -/
theorem map_mem_iwahoriSubgroup (q : H →ₐc[k] HQ) {R R' : CommAlgCat.{u} k} (f : R ⟶ R')
    {a : ArcGroup k H R} (h : a ∈ iwahoriSubgroup k H q R) :
    (arcGroupFunctor k H).map f a ∈ iwahoriSubgroup k H q R' := by
  obtain ⟨b, hb⟩ := h
  refine ⟨pointsMap k HQ f.hom b, ?_⟩
  rw [evalZero_map, ← hb]
  rfl

/-- The Iwahori group `I_q` as a subgroup of the loop group: the arcs in `G` whose value at `t = 0`
lies in the image of `Q`, for the map of affine group schemes `Q → G` given by `q`.  For a Borel
subgroup `B` this is the Iwahori group `I`, and for the unipotent radical of `B` its pro-unipotent
radical `I⁰`. -/
def iwahori (q : H →ₐc[k] HQ) : SubgroupFunctor (loopGroupPresheaf k H) where
  carrier R := (iwahoriSubgroup k H q R).map (ArcGroup.toLoopGroup k H R)
  map_mem {R R'} f g h := by
    obtain ⟨a, ha, e⟩ := Subgroup.mem_map.1 h
    refine Subgroup.mem_map.2 ⟨(arcGroupFunctor k H).map f a, map_mem_iwahoriSubgroup k q f ha, ?_⟩
    rw [← e]
    exact toLoopGroup_map k f a

end ComplementaryLemmas.EquivariantCrystal

namespace ComplementaryLemmas

open MonoidalCategory EquivariantCrystal

variable (k : Type u) {H HQ : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing HQ]
  [HopfAlgebra k HQ] (q : H →ₐc[k] HQ)

/-- The Iwahori group as a group object. -/
abbrev iwahoriGroup : Grp (CommAlgCat.{u} k ⥤ Type u) :=
  functorGrp (iwahori k q).toFunctor

/-- The affine flag variety `R ↦ G(R((t)))/I(R)`, with the action of the loop group. -/
abbrev affineFlags : CommAlgCat.{u} k ⥤ Type u :=
  cosetFunctor (iwahori k q).ι

/-- The Iwahori group acts on the affine flag variety by left translations. -/
instance : ModObj (iwahoriGroup k q).X (affineFlags k q) :=
  Mod.scalarRestriction (functorGrpMap (iwahori k q).ι) (affineFlags k q)

/-- The Iwahori group acts on the loop group by right translations. -/
instance : RightActObj (iwahoriGroup k q).X (loopGroup k H).X :=
  rightTranslations (iwahori k q).ι

/-- The affine flag variety `Fl = LG/I` and its convolution product `LG ×^I Fl`, which is `Fl × Fl`
by `[g, x] ↦ (g I, g x)`. -/
def convolutionFlags : BalancedQuotient (iwahoriGroup k q).X (loopGroup k H).X (affineFlags k q)
    (affineFlags k q) (affineFlags k q ⊗ affineFlags k q) :=
  cosetQuotient (iwahori k q).ι (affineFlags k q)

end ComplementaryLemmas
