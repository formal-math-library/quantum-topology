import Canon.DerivedGeometry.ClassifyingStack
import Canon.InfinityCat.EquivalentOver
import Canon.InfinityCat.MappingFibration
import Canon.LanglandsStatement.LocalSystem
import Canon.RingTheory.HopfAlgebra.Center
import Mathlib.GroupTheory.NoncommCoprod

/-!
# Twisting maps on formal neighbourhoods by local systems of the centre

If a prestack `V` acts on a prestack `W`, a local system `τ : X_dR ⟶ V` acts on maps to `W` out of
formal neighbourhoods of moving points of `X`: such a map is moved, at each point of the
neighbourhood, by the value of `τ` there.  For `V = pt/Z` and `W = pt/G`, with `Z`
the centre of `G` acting by multiplication, this is the twist of bundles on the neighbourhood by
a local system of the centre; pullback along it is the twist of their sheaves.

## Main definitions

* `LanglandsStatement.IsCentreInclusion i`: `i` is the inclusion of the centre of `Spec H`.
* `LanglandsStatement.IsCentralAction η ηZ hi m`: `m` is the action of `pt/Z` on `pt/G` induced
  by multiplication.
* `LanglandsStatement.localSystemTwist X m τ q N c hc`: the twist by `τ` of maps to `W` out of a
  family `N` of neighbourhoods.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry InfinityCat WithConv

noncomputable section

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}} {N W W' : Over S}

/-- Post-composition with a map out of `W ×_S N`: the value of a map at a point of `N` is moved
using that point. -/
def postcompAt (g : Over.mk (pullback.fst W.hom N.hom ≫ W.hom) ⟶ W') :
    mappingFibration N W ⟶ mappingFibration N W' :=
  Over.homMk
    { app n := ↾fun x : MappingSimplex N W n ↦
        (⟨x.base, Over.homMk (pullback.lift x.map.left (pullback.snd _ _) (Over.w x.map)) (by
          refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
          exact Over.w x.map) ≫ g⟩ : MappingSimplex N W' n)
      naturality n m θ := by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        refine congrArg (MappingSimplex.mk _) (Eq.trans ?_ (Category.assoc _ _ _))
        refine congrArg (· ≫ g) (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
        · refine (pullback.lift_fst _ _ _).trans ?_
          exact ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
        · refine (pullback.lift_snd _ _ _).trans ?_
          refine ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)).symm
          exact pullback.lift_snd _ _ _ }

end InfinityCat.mappingFibration

namespace LanglandsStatement

variable {k : Type u} [Field k]

section Centre

variable {H Hz : Type u} [CommRing H] [HopfAlgebra k H] [CommRing Hz] [HopfAlgebra k Hz]

/-- The map `i : H → Hz` of Hopf algebras *is the inclusion of the centre* of `G = Spec H` if it
is surjective and its kernel cuts out the scheme-theoretic centre: the points of `Spec Hz` in an
algebra are the points of `G` that stay central after every change of the algebra.

See more: standard textbooks -/
def IsCentreInclusion (i : H →ₐc[k] Hz) : Prop :=
  Function.Surjective i ∧ HopfAlgebra.IsCenterPair.center k (RingHom.ker (i : H →ₐ[k] Hz))

variable (k) in
/-- A point of `Spec Hz` as a point of `Spec H` along a map of Hopf algebras. -/
def restrictPoints (i : H →ₐc[k] Hz) (R : CommAlgCat.{u} k) :
    HopfAlgebra.Points k Hz R →* HopfAlgebra.Points k H R :=
  Units.map
    { toFun := fun f => toConv (f.ofConv.comp (i : H →ₐ[k] Hz))
      map_one' := WithConv.ofConv_injective (AlgHom.ext fun x => by
        simp [AlgHom.convOne_def])
      map_mul' := fun f g => WithConv.ofConv_injective (AlgHom.convMul_comp_bialgHom_distrib f g i) }

variable {i : H →ₐc[k] Hz}

/-- A point of the centre commutes with every point of the group. -/
theorem IsCentreInclusion.commute (hi : IsCentreInclusion i) (R : CommAlgCat.{u} k)
    (z : HopfAlgebra.Points k Hz R) (g : HopfAlgebra.Points k H R) :
    Commute (restrictPoints k i R z) g := by
  refine Units.ext ?_
  have h := (hi.2.2 R (z.1.ofConv.comp (i : H →ₐ[k] Hz))).1
    (fun a ha => by
      rw [AlgHom.comp_apply, show (i : H →ₐ[k] Hz) a = 0 from ha, map_zero])
    R (AlgHom.id k R) g.1
  rwa [AlgHom.id_comp] at h

/-- The product of two functors to groups. -/
def groupProd (G G' : CommAlgCat.{u} k ⥤ GrpCat.{u}) : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (G.obj R × G'.obj R)
  map f := GrpCat.ofHom (MonoidHom.prodMap (G.map f).hom (G'.map f).hom)
  map_id R := by ext p <;> simp
  map_comp f g := by ext p <;> simp

/-- The morphism of classifying prestacks of a map of functors to groups. -/
def classifyingMap {G G' : CommAlgCat.{u} k ⥤ GrpCat.{u}} (α : G ⟶ G') :
    (ClassicalPrestack.classifying G).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.classifying G').toBasedCategory where
  obj a := ⟨a.base, a.point⟩
  map {a b} f := ⟨f.base, α.app _ f.elem, rfl⟩
  map_id a := ActedFunctor.QuotientPoint.Hom.ext rfl (map_one (α.app a.base).hom)
  map_comp {a b c} f g := ActedFunctor.QuotientPoint.Hom.ext rfl (by
    change (α.app c.base).hom (g.elem * G.map g.base f.elem) =
      (α.app c.base).hom g.elem * G'.map g.base ((α.app b.base).hom f.elem)
    rw [map_mul]
    exact congrArg (_ * ·) (ConcreteCategory.congr_hom (α.naturality g.base) f.elem))
  w := rfl

/-- The first projection of the group `G × Z`. -/
def productFst : groupProd (affineGroupFunctor k H) (affineGroupFunctor k Hz) ⟶
    affineGroupFunctor k H where
  app _ := GrpCat.ofHom (MonoidHom.fst _ _)

/-- The second projection of the group `G × Z`. -/
def productSnd : groupProd (affineGroupFunctor k H) (affineGroupFunctor k Hz) ⟶
    affineGroupFunctor k Hz where
  app _ := GrpCat.ofHom (MonoidHom.snd _ _)

/-- Multiplication by the centre, a map of groups `G × Z ⟶ G`. -/
def centreMultiplication (hi : IsCentreInclusion i) :
    groupProd (affineGroupFunctor k H) (affineGroupFunctor k Hz) ⟶
      affineGroupFunctor k H where
  app R := GrpCat.ofHom (MonoidHom.noncommCoprod (MonoidHom.id (HopfAlgebra.Points k H R))
    (restrictPoints k i R) fun g z => (hi.commute R z g).symm)
  naturality R _ f := GrpCat.hom_ext (MonoidHom.ext
    fun (p : HopfAlgebra.Points k H R × HopfAlgebra.Points k Hz R) =>
      (map_mul (HopfAlgebra.pointsMap k H f.hom) p.1 (restrictPoints k i R p.2)).symm)

variable {BG BZ : Prestack k} (η : classifyingPoints k H ⟶ BG.obj)
  (ηZ : classifyingPoints k Hz ⟶ BZ.obj) (hi : IsCentreInclusion i)

/-- The pair of classifying maps on the classifying prestack of `G × Z`, into `BG × BZ`. -/
def classifyingPair :
    (ClassicalPrestack.classifying
        (groupProd (affineGroupFunctor k H) (affineGroupFunctor k Hz))).animatedPoints.left ⟶
      pullback BG.proj BZ.proj :=
  pullback.lift
    ((ClassicalPrestack.animatedPointsMap (classifyingMap productFst)).left ≫ η.left)
    ((ClassicalPrestack.animatedPointsMap (classifyingMap productSnd)).left ≫ ηZ.left)
    (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w η)).trans (Over.w _))).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w ηZ)).trans (Over.w _))).symm)

/-- A map `m : BG × BZ ⟶ BG` over animated algebras *is the action of the centre* `Z` of `G` on
the classifying stack: `η` and `ηZ` exhibit `BG` and `BZ` as the classifying stacks `pt/G` and
`pt/Z`, and on trivial torsors `m` is multiplication: its composite with the classifying maps is
naturally equivalent, by a homotopy over the algebras, to the map of classifying prestacks of the
homomorphism `G × Z ⟶ G`.  This action `pt/G × pt/Z ⟶ pt/G` twists a `G`-bundle by a `Z`-bundle
through the centre.  In characteristic 0 the values on trivial torsors determine it on all of
`pt/G × pt/Z`, and it has the laws of an action of the group stack `pt/Z`.  Here `G` is any affine
group scheme over any field, the source's a reductive group in characteristic 0.

See more: glc-i-construction-functor p.10
Convention: the product of prestacks is the strict fibre product over animated algebras; a homotopy over the algebras is one map out of the cylinder, constant on algebras; an action of the group stack `pt/Z` is given by its map alone: in characteristic 0, the source's case, the values on trivial torsors determine this map up to equivalence, and its unit and associativity laws follow. -/
def IsCentralAction (m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj) : Prop :=
  IsClassifyingStack k H η ∧ IsClassifyingStack k Hz ηZ ∧
    AreNaturallyEquivalentOver BG.proj (classifyingPair η ηZ ≫ m.left)
      ((ClassicalPrestack.animatedPointsMap (classifyingMap (centreMultiplication hi))).left ≫
        η.left)

end Centre

section Twist

variable (X : Over (Spec (CommRingCat.of k))) {W V : Prestack k}
  (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj) (τ : schemeDeRham X ⟶ V)
  {S : SSet.{u + 1}} (q : S ⟶ animatedAlgebras k) (N : Over S)
  (c : N.left ⟶ (schemeDeRham X).points) (hc : c ≫ (schemeDeRham X).proj = N.hom ≫ q)

/-- At a point of `N`, the action of the value of `τ` at the point of the curve under it. -/
def twistAt :
    Over.mk (pullback.fst ((Over.pullback q).obj W.obj).hom N.hom ≫
      ((Over.pullback q).obj W.obj).hom) ⟶ (Over.pullback q).obj W.obj :=
  Over.homMk
    (pullback.lift
      (pullback.lift (pullback.fst _ _ ≫ pullback.fst W.proj _)
        (pullback.snd _ _ ≫ c ≫ Prestack.Hom.points τ)
        (by
          simp only [Category.assoc, Prestack.Hom.points_proj, hc, pullback.condition]
          exact pullback.condition_assoc _) ≫ m.left)
      (pullback.fst _ _ ≫ ((Over.pullback q).obj W.obj).hom)
      (by
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w m)).trans ?_)
        refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
        exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) pullback.condition)).trans
          (Category.assoc _ _ _).symm))
    (pullback.lift_snd _ _ _)

/-- The twist of the maps to `W` out of a family `N` of formal neighbourhoods, given with their
maps `c` to `X_dR`, by a local system `τ : X_dR ⟶ V`, for an action `m` of `V` on `W`: at each
point of a neighbourhood the value is acted on by the value of `τ` there.  For the action of the
centre on `pt/G` this twists bundles on the neighbourhoods by `τ`.  Here `X` is any scheme over
any field, the source's a smooth projective curve in characteristic 0.

See more: glc-i-construction-functor p.10
Convention: the source's twist of representations is pullback along this map; here `V` acts on `W` by any map over animated algebras and the neighbourhoods are any simplicial set over a base. -/
def localSystemTwist : mappingFibration N ((Over.pullback q).obj W.obj) ⟶
    mappingFibration N ((Over.pullback q).obj W.obj) :=
  mappingFibration.postcompAt (twistAt X m τ q N c hc)

end Twist

end LanglandsStatement

end
