import Canon.Geometry.Manifold.Bordism.Local.Locality
import Canon.Geometry.Manifold.Bordism.Local.Locality.SingGL
import Canon.Lemmas.Manifold.LinearFamily
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.CategoryTheory.Functor.Derived.RightDerived

/-!
# The functor from geometric structures to equivariant presheaves

Linear automorphisms of `ℝ^d` act on the trivial family `ℝ^d × U → U`. Restriction along these
families takes simplicial presheaves on `FEmb_d^Δ` to presheaves on cartesian spaces valued in
simplicial sets with an action of the smooth singular simplicial group of `GL(d)`. Composing its
right derived functor with the left derived left adjoint of `ρ` gives the functor `C_d`.

## Main definitions

* `SimplicialGroupAction.smoothSingGL`: the smooth singular simplicial group of `GL(d)`.
* `StructuredManifoldSite.FEmb.equivariantRestriction`: the functor `r`.
* `StructuredManifoldSite.GeometricStructure.equivariantTypeFunctor`: the functor `C_d`.
* `StructuredManifoldSite.GeometricStructure.equivariantTypeFunctorCart`: its form on `FEmbCart_d`.
-/

open CategoryTheory Limits Opposite SimplicialPresheaf MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace SimplicialGroupAction

/-- The smooth singular simplicial group of `GL(d, ℝ)`: its `n`-simplices are the smooth maps from
the extended `n`-simplex to `GL(d, ℝ)`, multiplied pointwise.

See more: grady-pavlov-geometric-cobordism-hypothesis p.21
Convention: the simplices are smooth on extended simplices, as the hom-objects of `FEmb_d^Δ` are; the linear automorphisms of `ℝ^d` stand for the invertible matrices. -/
def smoothSingGL (d : ℕ) : SimplicialObject GrpCat.{0} :=
  ExtendedSimplex.cosimplicial.op ⋙ CartesianSpace.linearGroup d

end SimplicialGroupAction

namespace CategoryTheory.SimplicialCopresheaf

variable {D : Type} [EnrichedCategory SSet.{0} D]

/-- The map that a simplex of a hom-object induces on simplices of that degree. -/
def act (F : SimplicialCopresheaf Dᵒᵖ) {X Y : D} {n : SimplexCategoryᵒᵖ}
    (φ : (Y ⟶[SSet.{0}] X).obj n) (x : (F.toEnrichedFunctor.obj (op X)).obj n) :
    (F.toEnrichedFunctor.obj (op Y)).obj n :=
  ((F.toEnrichedFunctor.map (op X) (op Y)).app n φ).app n (𝟙 n) x

variable (F : SimplicialCopresheaf Dᵒᵖ) {X Y Z : D} {n : SimplexCategoryᵒᵖ}

/-- The identity simplex induces the identity. -/
theorem act_id (u : (𝟙_ SSet.{0}).obj n) (x : (F.toEnrichedFunctor.obj (op X)).obj n) :
    F.act ((eId SSet.{0} X).app n u) x = x :=
  congrArg (fun φ => φ.app n (𝟙 n) x)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (F.toEnrichedFunctor.map_id (op X)) n) u)

/-- A composite of simplices induces the composite. -/
theorem act_comp (φ : (Z ⟶[SSet.{0}] Y).obj n) (ψ : (Y ⟶[SSet.{0}] X).obj n)
    (x : (F.toEnrichedFunctor.obj (op X)).obj n) :
    F.act ((eComp SSet.{0} Z Y X).app n (φ, ψ)) x = F.act φ (F.act ψ x) :=
  congrArg (fun χ => χ.app n (𝟙 n) x) (ConcreteCategory.congr_hom (NatTrans.congr_app
    (F.toEnrichedFunctor.map_comp (op X) (op Y) (op Z)) n)
      ((ψ, φ) : ((Y ⟶[SSet.{0}] X) ⊗ (Z ⟶[SSet.{0}] Y)).obj n))

/-- The simplicial operators commute with the induced maps. -/
theorem map_act {m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (φ : (Y ⟶[SSet.{0}] X).obj n)
    (x : (F.toEnrichedFunctor.obj (op X)).obj n) :
    (F.toEnrichedFunctor.obj (op Y)).map θ (F.act φ x) =
      F.act ((Y ⟶[SSet.{0}] X).map θ φ) ((F.toEnrichedFunctor.obj (op X)).map θ x) := by
  have h₁ := ConcreteCategory.congr_hom
    ((F.toEnrichedFunctor.map (op X) (op Y)).naturality θ) φ
  have h₂ := ConcreteCategory.congr_hom
    (((F.toEnrichedFunctor.map (op X) (op Y)).app n φ).naturality θ (𝟙 n)) x
  simp only [act]
  exact h₂.symm.trans (congrArg (fun χ => χ.app m (𝟙 m)
    ((F.toEnrichedFunctor.obj (op X)).map θ x)) h₁.symm)

/-- Simplicially natural maps commute with the induced maps. -/
theorem app_act {G : SimplicialCopresheaf Dᵒᵖ} (α : F ⟶ G) (φ : (Y ⟶[SSet.{0}] X).obj n)
    (x : (F.toEnrichedFunctor.obj (op X)).obj n) :
    (α.app (op Y)).app n (F.act φ x) = G.act φ ((α.app (op X)).app n x) :=
  congrArg (fun χ => χ.app n (𝟙 n) x)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (α.comm (op X) (op Y)) n) φ)

end CategoryTheory.SimplicialCopresheaf

namespace StructuredManifoldSite

open SimplicialGroupAction CartesianSpace

variable (S : StructuredManifoldSite) (d : ℕ) (j : S.CartesianEmbedding)

/-- The trivial family `ℝ^d × U → U` over a cartesian space. -/
def FEmbCart.trivialFamily (U : CartesianSpace) : S.FEmbCart d :=
  ⟨⟨⟨Arrow.mk (prod.snd : S.embedding.obj (j.fibre d) ⨯ j.obj U ⟶ j.obj U),
      ⟨by
        refine GrothendieckTopology.superset_covering S.topology ?_ (S.topology.top_mem _)
        intro Z f _
        exact ⟨_, f, 𝟙 _, ⟨Sanity.isOpenEmbedding_of_isIso _, j.fibre d, j.obj U, 𝟙 _, Iso.refl _,
          j.isDiffeomorphicEuclidean_fibre d,
          let ⟨e⟩ := U.diffeomorphic; ⟨U.dim, ⟨(j.diffeo U).trans e⟩⟩,
          Sanity.isOpenEmbedding_of_isIso _, by simp⟩, Category.comp_id f⟩,
        let ⟨e⟩ := U.diffeomorphic; ⟨U.dim, ⟨(j.diffeo U).trans e⟩⟩⟩⟩⟩,
    ⟨j.fibre d, j.obj U, j.isDiffeomorphicEuclidean_fibre d,
      let ⟨e⟩ := U.diffeomorphic; ⟨U.dim, ⟨(j.diffeo U).trans e⟩⟩, ⟨Iso.refl _⟩⟩⟩

variable {S d}

/-- The family over `L` of maps `(x, u) ↦ (g(l) x, a u)` between trivial families. -/
def FEmbCart.linearPoint {U V : CartesianSpace} (a : U ⟶ V) (L : CartesianSpace)
    (g : linearFamilies d L) :
    FEmb.BarPoint (FEmbCart.trivialFamily S d j U).obj (FEmbCart.trivialFamily S d j V).obj
      (j.obj L) where
  base := j.map a
  total := j.twist (j.map a) g
  isPoint := ⟨(j.isPullback_twist (j.map a) g).w,
    openEmbeddingSquare_of_isPullback _ (j.isPullback_twist (j.map a) g)⟩

/-- Linear points restrict by restricting the linear family. -/
theorem FEmbCart.linearPoint_restrict {U V : CartesianSpace} (a : U ⟶ V) {L L' : CartesianSpace}
    (f : L' ⟶ L) (g : linearFamilies d L) :
    (FEmbCart.linearPoint j a L g).restrict (j.map f) =
      FEmbCart.linearPoint j a L' ((linearGroup d).map f.op g) :=
  FEmb.BarPoint.ext rfl (j.twist_restrict (j.map a) f g)

/-- The identity and the trivial family give the identity point. -/
theorem FEmbCart.linearPoint_id (U L : CartesianSpace) :
    FEmbCart.linearPoint (d := d) j (𝟙 U) L 1 =
      FEmb.BarPoint.id (FEmbCart.trivialFamily S d j U).obj (j.obj L) :=
  FEmb.BarPoint.ext (j.map_id U) ((congrArg (j.twist · 1) (j.map_id U)).trans (j.twist_id _))

/-- Linear points compose by composing the maps of bases and multiplying the families. -/
theorem FEmbCart.linearPoint_comp {U V W : CartesianSpace} (a : U ⟶ V) (b : V ⟶ W)
    (L : CartesianSpace) (g h : linearFamilies d L) :
    (FEmbCart.linearPoint j a L g).comp (FEmbCart.linearPoint j b L h) =
      FEmbCart.linearPoint j (a ≫ b) L (h * g) :=
  FEmb.BarPoint.ext (j.map_comp a b).symm ((j.twist_comp (j.map a) (j.map b) g h).trans
    (congrArg (j.twist · (h * g)) (j.map_comp a b).symm))

/-- The simplices of `FEmbCart_d^Δ` that the linear families give. -/
abbrev FEmbCart.linearSimplex {U V : CartesianSpace} (a : U ⟶ V) (n : SimplexCategoryᵒᵖ)
    (g : (smoothSingGL d).obj n) :
    ((show FEmbCartDelta S d j from FEmbCart.trivialFamily S d j U) ⟶[SSet.{0}]
      (show FEmbCartDelta S d j from FEmbCart.trivialFamily S d j V)).obj n :=
  FEmbCart.linearPoint j a _ g

variable (S d)

/-- The functor `r` on `FEmbCart_d^Δ`: a presheaf goes to `U ↦ F(ℝ^d × U → U)`, with a smooth
family `g` of linear automorphisms acting by `(g⁻¹)^*`.

See more: grady-pavlov-geometric-cobordism-hypothesis p.21
Convention: presheaves are contravariant, so the left action of `g` is by restriction along its inverse. -/
def FEmbCart.equivariantRestriction :
    SimplicialCopresheaf (FEmbCartDelta S d j)ᵒᵖ ⥤
      (CartesianSpaceᵒᵖ ⥤ SSetWithAction (smoothSingGL d)) where
  obj F :=
    { obj U :=
        { X := F.toEnrichedFunctor.obj (op (FEmbCart.trivialFamily S d j U.unop))
          smul n g x := F.act (FEmbCart.linearSimplex j (𝟙 U.unop) n g⁻¹) x
          one_smul n x := by
            rw [inv_one]
            exact (congrArg (fun φ => F.act φ x)
              (FEmbCart.linearPoint_id j U.unop _)).trans (F.act_id PUnit.unit x)
          mul_smul n g h x := by
            refine Eq.trans ?_ (F.act_comp _ _ x)
            refine congrArg (fun φ => F.act φ x) ?_
            exact ((FEmbCart.linearPoint_comp j (𝟙 U.unop) (𝟙 U.unop) _ g⁻¹ h⁻¹).trans (by
              rw [Category.comp_id, mul_inv_rev]; rfl)).symm
          map_smul n m θ g x := by
            refine (F.map_act θ _ _).trans (congrArg (fun φ => F.act φ _) ?_)
            exact (FEmbCart.linearPoint_restrict j (𝟙 U.unop) _ _).trans
              (congrArg (FEmbCart.linearPoint j (𝟙 U.unop) _)
                (map_inv ((smoothSingGL d).map θ).hom g)) }
      map {U V} a :=
        { hom :=
            { app n := ↾fun x => F.act (FEmbCart.linearSimplex j a.unop n 1) x
              naturality n m θ := by
                ext x
                refine ((F.map_act θ _ x).trans (congrArg (fun φ => F.act φ _) ?_)).symm
                exact (FEmbCart.linearPoint_restrict j a.unop _ _).trans
                  (congrArg (FEmbCart.linearPoint j a.unop _) (map_one _)) }
          comm n g x := by
            refine ((F.act_comp _ _ x).symm.trans (congrArg (fun φ => F.act φ x) ?_)).trans
              (F.act_comp _ _ x)
            refine (FEmbCart.linearPoint_comp j a.unop (𝟙 U.unop) _ 1 g⁻¹).trans ?_
            refine Eq.trans ?_ (FEmbCart.linearPoint_comp j (𝟙 V.unop) a.unop _ g⁻¹ 1).symm
            rw [Category.comp_id, Category.id_comp, one_mul, mul_one] }
      map_id U := SSetWithAction.Hom.ext (by
        ext n x
        exact (congrArg (fun φ => F.act φ x) (FEmbCart.linearPoint_id j U.unop _)).trans
          (F.act_id PUnit.unit x))
      map_comp {U V W} a b := SSetWithAction.Hom.ext (by
        ext n x
        refine Eq.trans (congrArg (fun φ => F.act φ x) ?_) (F.act_comp _ _ x)
        exact ((FEmbCart.linearPoint_comp j b.unop a.unop _ 1 1).trans
          (by rw [mul_one]; rfl)).symm) }
  map α :=
    { app U :=
        { hom := α.app _
          comm n g x := SimplicialCopresheaf.app_act _ α _ x }
      naturality U V a := SSetWithAction.Hom.ext (by
        ext n x
        exact SimplicialCopresheaf.app_act _ α _ x) }

/-- Restriction `q` of presheaves along the inclusion of `FEmbCart_d^Δ` in `FEmb_d^Δ`. -/
def FEmbCart.deltaInclusionRestriction :
    SimplicialCopresheaf (FEmbDelta S d j)ᵒᵖ ⥤ SimplicialCopresheaf (FEmbCartDelta S d j)ᵒᵖ where
  obj F :=
    { toEnrichedFunctor :=
      { obj X := F.toEnrichedFunctor.obj (op X.unop.obj)
        map X Y := F.toEnrichedFunctor.map (op X.unop.obj) (op Y.unop.obj)
        map_id X := F.toEnrichedFunctor.map_id (op X.unop.obj)
        map_comp X Y Z :=
          F.toEnrichedFunctor.map_comp (op X.unop.obj) (op Y.unop.obj) (op Z.unop.obj) } }
  map α := ⟨fun X => α.app (op X.unop.obj), fun X Y => α.comm (op X.unop.obj) (op Y.unop.obj)⟩

/-- The functor `r` on `FEmb_d^Δ`: restriction to `FEmbCart_d^Δ` followed by restriction along
`U ↦ (ℝ^d × U → U)`.

See more: grady-pavlov-geometric-cobordism-hypothesis p.21 -/
def FEmb.equivariantRestriction :
    SimplicialCopresheaf (FEmbDelta S d j)ᵒᵖ ⥤
      (CartesianSpaceᵒᵖ ⥤ SSetWithAction (smoothSingGL d)) :=
  FEmbCart.deltaInclusionRestriction S d j ⋙ FEmbCart.equivariantRestriction S d j

/-- The weak equivalences of `PSh(Cart, sSet^{Sing GL(d)})` with its Čech-local structure: the maps
whose underlying maps of simplicial presheaves induce weak equivalences of mapping spaces into
every injectively fibrant ∞-sheaf.

See more: grady-pavlov-geometric-cobordism-hypothesis p.21
Convention: the equivalences are detected by forgetting the action, as weak equivalences of the projective structure are. -/
def equivariantCechWeakEquivalences :
    MorphismProperty (CartesianSpaceᵒᵖ ⥤ SSetWithAction (smoothSingGL d)) :=
  fun _ _ f => ∀ Z : CartesianSpaceᵒᵖ ⥤ SSet.{0}, injectiveFibrations _ (terminal.from Z) →
    IsInfinitySheaf CartesianSpace.goodOpenCover Z →
      SSet.weakEquivalences (mappingSpacePrecomp (Functor.whiskerRight f SSetWithAction.forget) Z)

/-- The weak equivalences of simplicial presheaves on `FEmbCart_d` localized at good open covers
and at fibrewise local constancy: the maps inducing weak equivalences of mapping spaces into every
injectively fibrant ∞-sheaf that inverts the maps with an invertible map of bases.

See more: grady-pavlov-geometric-cobordism-hypothesis p.19 -/
def FEmbCart.flcWeakEquivalences : MorphismProperty ((S.FEmbCart d)ᵒᵖ ⥤ SSet.{0}) :=
  fun _ _ f => ∀ Z : (S.FEmbCart d)ᵒᵖ ⥤ SSet.{0}, injectiveFibrations _ (terminal.from Z) →
    IsInfinitySheaf (FEmbCart.goodOpenCover S d) Z →
      (∀ ⦃X Y : S.FEmbCart d⦄ (g : X ⟶ Y), IsIso g.hom.hom.hom.right →
        SSet.weakEquivalences (mappingSpacePrecomp
          (Functor.whiskerRight (yoneda.map g) (Functor.const SimplexCategoryᵒᵖ)) Z)) →
      SSet.weakEquivalences (mappingSpacePrecomp f Z)

section

variable [(FEmb.deltaRestriction S d j).IsRightAdjoint]
  [((FEmb.deltaRestriction S d j).leftAdjoint ⋙
    (FEmb.deltaWeakEquivalences S d j).Q).HasLeftDerivedFunctor
      (GeometricStructure.flcWeakEquivalences S d)]
  [(FEmb.equivariantRestriction S d j ⋙
    (equivariantCechWeakEquivalences d).Q).HasRightDerivedFunctor
      (FEmb.deltaWeakEquivalences S d j)]

/-- The functor `C_d = R(r) ∘ L(ρ_!)` on homotopy categories, from simplicial presheaves on `FEmb_d`
localized at Čech covers and at fibrewise local constancy to presheaves on cartesian spaces valued
in simplicial sets with an action of `Sing GL(d)`: the left derived functor of the left adjoint of
`ρ` followed by the right derived functor of `r`. The embedding `j` of the cartesian spaces in the
site, which the source fixes once and for all, is an argument.

This definition is unfinished. In the source it is proved that `ρ` has a left adjoint and that the
two derived functors exist. Here all three are hypotheses, and it is not shown that any site
satisfies them.

See more: grady-pavlov-geometric-cobordism-hypothesis p.59
See more: grady-pavlov-geometric-cobordism-hypothesis p.59
Convention: derived functors are the total ones, between the localisations at the weak equivalences; that they exist is part of Proposition 3.3.13 there and is assumed. -/
def GeometricStructure.equivariantTypeFunctor :
    (GeometricStructure.flcWeakEquivalences S d).Localization ⥤
      (equivariantCechWeakEquivalences d).Localization :=
  ((FEmb.deltaRestriction S d j).leftAdjoint ⋙
      (FEmb.deltaWeakEquivalences S d j).Q).totalLeftDerived
      (GeometricStructure.flcWeakEquivalences S d).Q
      (GeometricStructure.flcWeakEquivalences S d) ⋙
    (FEmb.equivariantRestriction S d j ⋙
      (equivariantCechWeakEquivalences d).Q).totalRightDerived
      (FEmb.deltaWeakEquivalences S d j).Q (FEmb.deltaWeakEquivalences S d j)

end

variable [(SimplicialCopresheaf.restrictUnderlying (FEmbCart.toDelta S d j)).IsRightAdjoint]
  [((SimplicialCopresheaf.restrictUnderlying (FEmbCart.toDelta S d j)).leftAdjoint ⋙
    (FEmbCart.deltaWeakEquivalences S d j).Q).HasLeftDerivedFunctor
      (FEmbCart.flcWeakEquivalences S d)]
  [(FEmbCart.equivariantRestriction S d j ⋙
    (equivariantCechWeakEquivalences d).Q).HasRightDerivedFunctor
      (FEmbCart.deltaWeakEquivalences S d j)]

/-- The functor `C_d` on the site `FEmbCart_d` of trivial projections, by the same construction.

This definition is unfinished like `GeometricStructure.equivariantTypeFunctor`: the left adjoint and
the two derived functors are assumed to exist, and it is not shown that any site satisfies these
hypotheses.

See more: grady-pavlov-geometric-cobordism-hypothesis p.59
See more: grady-pavlov-geometric-cobordism-hypothesis p.59
Convention: derived functors are the total ones, as for `GeometricStructure.equivariantTypeFunctor`. -/
def GeometricStructure.equivariantTypeFunctorCart :
    (FEmbCart.flcWeakEquivalences S d).Localization ⥤
      (equivariantCechWeakEquivalences d).Localization :=
  ((SimplicialCopresheaf.restrictUnderlying (FEmbCart.toDelta S d j)).leftAdjoint ⋙
      (FEmbCart.deltaWeakEquivalences S d j).Q).totalLeftDerived
      (FEmbCart.flcWeakEquivalences S d).Q (FEmbCart.flcWeakEquivalences S d) ⋙
    (FEmbCart.equivariantRestriction S d j ⋙
      (equivariantCechWeakEquivalences d).Q).totalRightDerived
      (FEmbCart.deltaWeakEquivalences S d j).Q (FEmbCart.deltaWeakEquivalences S d j)

end StructuredManifoldSite

end
