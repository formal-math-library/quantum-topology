/-
The value of a functor on families at a connected surface as a disc cocone.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.AttachElements
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.ReadRestricted
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.SurfaceReading

/-!
# The value at a connected surface as a disc cocone

A functor on families of surfaces gives at a surface the values at its tame families of planes.
Restricted to unions of planes and read along a map of systems from tame planes to the discs of a
topological surface, they are a disc cocone. It is a factorization homology when the surface is
connected and the restricted cocone is universal; its distinguished object is the value at no
planes.

## Main definitions

* `FactorizationHomology.Bridge.valueDiscCocone`: the disc cocone.
* `FactorizationHomology.Bridge.valueComparison`: its comparison with the values at tame planes.

## Main results

* `FactorizationHomology.Bridge.isFactorizationHomology_valueDiscCocone`.
-/

open CategoryTheory Limits MonoidalCategory InfinityCat InfinityCat.OperadicNerve
open PrTensor FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

universe w uM

open DiskFunctor

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false))}
  {P' : OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) →
    Prop}
  (G : DiskFunctor.{w, w + 1} hC P')
  {P₀ : OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) →
    Prop} (h : ∀ X, P₀ X → P' X)
  (h₀ : ∀ X : Surface.{w + 1} false, Surface.IsDiskUnion false X →
    P₀ ((singleFunctor (U := Surface.forget.{w + 1} false)
      (hC := Surface.continuous_comp.{w + 1} false) fun j => Surface.Hom.injective j).obj X))
  (V : {X : Surface.{w + 1} false // Surface.IsDiskUnion false X} → Cat.{w, w + 1})
  (i : ∀ X, V X ⥤ (unionRestriction (G.ofLE h) h₀).obj X)
  (e : ∀ X, (unionRestriction (G.ofLE h) h₀).obj X ⥤ V X)
  (hie : ∀ X, i X ⋙ e X = 𝟭 (V X))
  (hei : ∀ X, e X ⋙ i X = 𝟭 ((unionRestriction (G.ofLE h) h₀).obj X))
  {k : Type w} [CommRing k] {A : Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [Canon.BalancedBraided A.carrier]
  {K : PlaneCoordinates G A.carrier} (O : PlaneMultiplication K)

/-- The products at families of planes, carried to unions of planes. -/
abbrev valueProducts :
    PlaneProducts ((unionRestriction (G.ofLE h) h₀).conj V i e hie hei) unionModel.{w + 1}
      A.carrier :=
  O.products.transfer (familyModelMap G (fun X hX => h _ (h₀ X hX)) K.mem V i e hie hei)

variable {L : ((unionRestriction (G.ofLE h) h₀).conj V i e hie hei).LinearStructure k}
  (hQ : (valueProducts G h h₀ V i e hie hei O).IsUniversal L)
  (hl : O.products.Laws)
  {S : Surface.{w + 1} false} [BoundarylessManifold S.corners S]
  {M : Type uM} [TopologicalSpace M] {o : Canon.SurfaceOrientation M}
  (φ : DiscSystem.Map (DiscSystem.smooth S) (DiscSystem.disc o))
  [∀ r, (FundamentalGroupoid.map (φ.toMap r)).IsEquivalence]
  {D : Canon.PresentableLinearCategory.{w, w, w + 1} k}
  (hS : P' (Mfld2Op.single S)) (ι : D.carrier ≌ G.obj ⟨_, hS⟩)

/-- The values at the surface, on unions of planes. -/
abbrev valueRestricted :
    ((unionRestriction (G.ofLE h) h₀).conj V i e hie hei).PathCocone S D.carrier :=
  restrictedCoconeLE G h h₀ V i e hie hei ((G.tautCocone ⟨_, hS⟩).postcomp ι.inverse)

variable (hG : ∀ X f, L.IsLinearLeg ((valueRestricted G h h₀ V i e hie hei hS ι).cocone.leg X f))

/-- The value at the surface, as a disc cocone. -/
abbrev valueDiscCocone : Canon.DiscCocone k A.carrier D.carrier o :=
  surfaceSmoothDiscCocone hQ (PlaneProducts.laws_transfer _ _ hl) φ
    (valueRestricted G h h₀ V i e hie hei hS ι) hG

/-- The values at tame families of planes compare with the disc cocone. -/
def valueComparison :
    DiscSystem.Comparison
      (O.surfaceOps ι (smoothModel S K.mem))
      (⟨(valueDiscCocone G h h₀ V i e hie hei O hQ hl φ hS ι hG).relabel,
        (valueDiscCocone G h h₀ V i e hie hei O hQ hl φ hS ι hG).fuse,
        (valueDiscCocone G h h₀ V i e hie hei O hQ hl φ hS ι hG).unit⟩ : DiscSystem.Ops
          (S := DiscSystem.disc o) (valueDiscCocone G h h₀ V i e hie hei O hQ hl φ hS ι hG).value)
      φ (𝟭 _) :=
  ((familyLegMap G (fun X hX => h _ (h₀ X hX)) K.mem V i e hie hei
      ((G.tautCocone ⟨_, hS⟩).postcomp ι.inverse)).comparison O.products).comp
    (surfaceSmoothComparison hQ (PlaneProducts.laws_transfer _ _ hl) φ
      (valueRestricted G h h₀ V i e hie hei hS ι) hG)

include hQ hl in
/-- When the restricted cocone is universal and the surface is connected, the disc cocone is a
factorization homology. -/
theorem isFactorizationHomology_valueDiscCocone [ConnectedSpace S]
    (hU : L.IsUniversal (valueRestricted G h h₀ V i e hie hei hS ι)) :
    (valueDiscCocone G h h₀ V i e hie hei O hQ hl φ hS ι
      hU.isLinearLeg).IsFactorizationHomology :=
  isFactorizationHomology_surfaceSmoothDiscCocone hQ (PlaneProducts.laws_transfer _ _ hl) φ
    (valueRestricted G h h₀ V i e hie hei hS ι) hU

omit [BoundarylessManifold S.corners S] in
/-- The distinguished object is the value at no tame planes. -/
theorem nonempty_valueDiscCocone_distinguished_iso
    (y : (smoothModel S K.mem).system.Y 0) :
    Nonempty ((valueDiscCocone G h h₀ V i e hie hei O hQ hl φ hS ι hG).distinguished ≅
      (O.surfaceValue ι (smoothModel S K.mem)).obj y Fin.elim0) := by
  have h' : φ.toMap 0 y = Canon.DiscEmbeddings.empty o := Subsingleton.elim _ _
  refine ⟨eqToIso ?_ ≪≫
    ((valueComparison G h h₀ V i e hie hei O hQ hl φ hS ι hG).isoAt y Fin.elim0).symm⟩
  exact congrArg (fun z => Canon.DiscValue.obj
    (valueDiscCocone G h h₀ V i e hie hei O hQ hl φ hS ι hG).value z Fin.elim0) h'.symm

end FactorizationHomology.Bridge

end
