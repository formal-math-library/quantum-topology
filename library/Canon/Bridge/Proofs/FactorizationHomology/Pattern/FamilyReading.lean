/-
Values at families of planes over the surface of a gluing pattern as a disc cocone.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.AttachElements
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.SmoothReading
import Canon.Bridge.Proofs.FactorizationHomology.Reading.UnionModelMap
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.SmoothModel

/-!
# From families of planes to discs in the surface of a gluing pattern

A functor on families of surfaces restricts to disjoint unions of planes. The values at tame
families of planes over a surface compare with those of the restricted cocone, read on tame planes
as morphisms out of unions of planes; over the surface of a gluing pattern this gives the
operations at tame planes of a disc cocone which, when the restricted cocone is universal,
exhibits factorization homology.

## Main definitions

* `FactorizationHomology.Bridge.familyModelMap`: the map of the covers, for any functor.
* `FactorizationHomology.Bridge.restrictedCocone`: the restricted cocone.
* `FactorizationHomology.Bridge.familyLegMap`: its legs against those at families.
* `FactorizationHomology.Bridge.surfaceComparison`: the comparison with the disc cocone.

## Main results

* `FactorizationHomology.Bridge.isFactorizationHomology_surfaceDiscCocone`.
* `FactorizationHomology.Bridge.nonempty_surfaceDiscCocone_distinguished_iso`.
-/

open CategoryTheory Limits MonoidalCategory InfinityCat InfinityCat.OperadicNerve
open PrTensor FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open DiskFunctor

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false))}
  {P' : OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) →
    Prop}
  (G : DiskFunctor.{w, w + 1} hC P')
  (hP : ∀ X : Surface.{w + 1} false, Surface.IsDiskUnion false X →
    P' ((singleFunctor (U := Surface.forget.{w + 1} false)
      (hC := Surface.continuous_comp.{w + 1} false) fun j => Surface.Hom.injective j).obj X))
  (hplanes : ∀ n, P' (planes n))

/-- The restriction to disjoint unions of planes. -/
abbrev unionRestriction :
    DiskFunctor.{w, w + 1} (Surface.continuous_comp.{w + 1} false) (Surface.IsDiskUnion false) :=
  G.comap (singleFunctor fun j => Surface.Hom.injective j) (continuous_singleFunctor_map _) hP

variable (V : {X : Surface.{w + 1} false // Surface.IsDiskUnion false X} → Cat.{w, w + 1})
  (i : ∀ X, V X ⥤ (unionRestriction G hP).obj X) (e : ∀ X, (unionRestriction G hP).obj X ⥤ V X)
  (hie : ∀ X, i X ⋙ e X = 𝟭 (V X)) (hei : ∀ X, e X ⋙ i X = 𝟭 ((unionRestriction G hP).obj X))

/-- The covers map the families of planes to the unions of planes. -/
def familyModelMap : PlaneModelMap G (configModel hplanes)
    ((unionRestriction G hP).conj V i e hie hei) unionModel.{w + 1} :=
  (G.coverModelMap (configModel hplanes) unionModel (singleFunctor fun j => Surface.Hom.injective j)
      (continuous_singleFunctor_map _) hP (fun n => (unionCover n).unionHom)
      configHom_comp_unionHom).comp
    (DiskFunctor.conjModelMap _ V i e hie hei unionModel)

section Legs

variable {S : Surface.{w + 1} false} {E : Type*} [Category E]
  (H : G.PathCocone (Mfld2Op.single S) E)

/-- A cocone at the one member family of a surface, on disjoint unions of planes. -/
abbrev restrictedCocone : ((unionRestriction G hP).conj V i e hie hei).PathCocone S E :=
  (H.comap (M := S) (singleFunctor fun j => Surface.Hom.injective j)
    (continuous_singleFunctor_map _) hP).conj V i e hie hei

theorem unionHom_comp_unionGlue {r : ℕ} (g : PlanesInto S r) :
    (unionCover r).unionHom ≫ (singleFunctor (U := Surface.forget.{w + 1} false)
      (hC := Surface.continuous_comp.{w + 1} false) fun j => Surface.Hom.injective j).map
        (unionGlue g) = g.toHom :=
  Subtype.ext (funext fun i => congrArg (fun f : Surface.plane.{w + 1} false ⟶ S =>
    Sum.inr (⟨(0 : Fin 1), f⟩ : Σ _ : Fin 1, Surface.plane.{w + 1} false ⟶ S))
      (unionIncl_comp_unionGlue g i))

/-- The legs at tame families of planes are those of the restricted cocone after the covers. -/
def familyLegMap :
    LegMap (familyModelMap G hP hplanes V i e hie hei) (smoothModel S hplanes)
      (smoothUnionModel S) (DiscSystem.Map.id _) H (restrictedCocone G hP V i e hie hei H) :=
  ((LegMap.cover (G := G) (D' := configModel hplanes) (D := unionModel.{w + 1})
      (singleFunctor fun j => Surface.Hom.injective j) (continuous_singleFunctor_map _) hP
      (fun n => (unionCover.{w} n).unionHom) configHom_comp_unionHom (smoothUnionModel S)
      (smoothModel S hplanes) (DiscSystem.Map.id _) (fun _ g => unionHom_comp_unionGlue g.planes)
      H).comp
    (LegMap.conj V i e hie hei (smoothUnionModel S)
      (H.comap (M := S) (singleFunctor fun j => Surface.Hom.injective j)
        (continuous_singleFunctor_map _) hP)) :)

end Legs

section Cocone

variable {k : Type w} [CommRing k] {n : ℕ} (P : Surface.GluingPattern n)
  {A : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [Canon.BalancedBraided A.carrier] {K : PlaneCoordinates G A.carrier} (O : PlaneMultiplication K)
  {D : Canon.PresentableLinearCategory.{w, w, w + 1} k}
  (hX : P' (Mfld2Op.single (GluingPattern.markedInterval.surface.{w + 1} P)))
  (ι : D.carrier ≌ G.obj ⟨_, hX⟩)
  {L : ((unionRestriction G hP).conj V i e hie hei).LinearStructure k}
  (hQ : (O.products.transfer (familyModelMap G hP K.mem V i e hie hei)).IsUniversal L)
  (hl : O.products.Laws)

/-- The cocone of the value at the surface, on disjoint unions of planes. -/
abbrev surfaceRestricted : ((unionRestriction G hP).conj V i e hie hei).PathCocone
    (GluingPattern.markedInterval.surface.{w + 1} P) D.carrier :=
  restrictedCocone G hP V i e hie hei ((G.tautCocone ⟨_, hX⟩).postcomp ι.inverse)

variable (hG : ∀ X f, L.IsLinearLeg
  ((surfaceRestricted G hP V i e hie hei P hX ι).cocone.leg X f))

/-- The disc cocone of the value at the surface. -/
abbrev surfaceDiscCocone : Canon.DiscCocone k A.carrier D.carrier (ofPattern P).orientation :=
  smoothDiscCocone P hQ (PlaneProducts.laws_transfer _ _ hl)
    (surfaceRestricted G hP V i e hie hei P hX ι) hG

/-- The values at tame families of planes compare with the disc cocone. -/
def surfaceComparison :
    DiscSystem.Comparison
      (O.surfaceOps ι (smoothModel (GluingPattern.markedInterval.surface.{w + 1} P) K.mem))
      (⟨(surfaceDiscCocone G hP V i e hie hei P O hX ι hQ hl hG).relabel,
        (surfaceDiscCocone G hP V i e hie hei P O hX ι hQ hl hG).fuse,
        (surfaceDiscCocone G hP V i e hie hei P O hX ι hQ hl hG).unit⟩ : DiscSystem.Ops
          (S := DiscSystem.disc (ofPattern P).orientation)
          (surfaceDiscCocone G hP V i e hie hei P O hX ι hQ hl hG).value)
      (DiscSystem.smoothPatternMap.{w + 1} P) (𝟭 _) :=
  ((familyLegMap G hP K.mem V i e hie hei
      ((G.tautCocone ⟨_, hX⟩).postcomp ι.inverse)).comparison O.products).comp
    (smoothComparison P hQ (PlaneProducts.laws_transfer _ _ hl)
      (surfaceRestricted G hP V i e hie hei P hX ι) hG)

include hQ hl in
/-- When the restricted cocone is universal, the disc cocone gives factorization homology. -/
theorem isFactorizationHomology_surfaceDiscCocone
    (hU : L.IsUniversal (surfaceRestricted G hP V i e hie hei P hX ι)) :
    (surfaceDiscCocone G hP V i e hie hei P O hX ι hQ hl hU.isLinearLeg).IsFactorizationHomology :=
  isFactorizationHomology_smoothDiscCocone P hQ (PlaneProducts.laws_transfer _ _ hl)
    (surfaceRestricted G hP V i e hie hei P hX ι) hU

/-- The distinguished object is the value at a family of no tame planes. -/
theorem nonempty_surfaceDiscCocone_distinguished_iso
    (y : (smoothModel (GluingPattern.markedInterval.surface.{w + 1} P) K.mem).system.Y 0) :
    Nonempty ((surfaceDiscCocone G hP V i e hie hei P O hX ι hQ hl hG).distinguished ≅
      (O.surfaceValue ι (smoothModel (GluingPattern.markedInterval.surface.{w + 1} P) K.mem)).obj y
        Fin.elim0) := by
  have h : (DiscSystem.smoothPatternMap.{w + 1} P).toMap 0 y =
      Canon.DiscEmbeddings.empty (ofPattern P).orientation :=
    Subsingleton.elim _ _
  refine ⟨?_⟩
  refine eqToIso ?_ ≪≫
    ((surfaceComparison G hP V i e hie hei P O hX ι hQ hl hG).isoAt y Fin.elim0).symm
  exact congrArg (fun z => Canon.DiscValue.obj
    (surfaceDiscCocone G hP V i e hie hei P O hX ι hQ hl hG).value z Fin.elim0) h.symm

end Cocone

end FactorizationHomology.Bridge

end
