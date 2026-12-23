import Canon.Bridge.Proofs.FactorizationHomology.Agree.Sections
import Canon.Lemmas.FactorizationHomology.CubeFamilies
import Canon.Lemmas.FactorizationHomology.FramedOperadCubes
import Canon.Lemmas.FactorizationHomology.RectilinearFamilies
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Other.Proofs.HigherCategory.Quasicategory.CoherentNerveMaps
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SliceFactor

/-!
# Cubes and families of pieces

The category over which an algebra over the little cubes extends to all families of pieces: a
family of single cubes maps to another one by rectilinear morphisms and to a family of pieces by
all morphisms, and nothing maps from families of pieces to families of cubes.

## Main definitions

* `FactorizationHomology.CubeCollage n`, with its coherent nerve `CubeCollage.nerve` and its
  projection `CubeCollage.toGamma` to Segal's category.
* `FactorizationHomology.CubeCollage.toFrOp`, the map forgetting the side of an object, and its
  section `CubeCollage.ofFrOp` on the families of pieces.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- A number of single cubes or a family of pieces. -/
def CubeCollage (n : ℕ) : Type := ℕ ⊕ FrFam.{0} n

/-- Families of pieces form a quasicategory. -/
instance FrOp.quasicategory.{v} : SSet.Quasicategory (FrOp.{v} n) := by
  have : ∀ X Y : FrFam.{v} n, SSet.KanComplex (SimplicialCategory.sHom X Y) := fun X Y =>
    inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj (TopCat.of (X ⟶ Y))))
  exact CategoryTheory.SimplicialNerve.quasicategory

namespace CubeCollage

/-- A number of cubes. -/
def cubesObj (n k : ℕ) : CubeCollage n := Sum.inl k

/-- A family of pieces. -/
def familyObj (X : FrFam.{0} n) : CubeCollage n := Sum.inr X

/-- The family of `k` single cubes. -/
abbrev cubes (n k : ℕ) : FrFam.{0} n := FrFam.of fun _ : Fin k => Sum.inl 1

/-- The family of pieces under an object. -/
def family : CubeCollage n → FrFam.{0} n := Sum.elim (cubes n) id

/-- The objects that are numbers of cubes. -/
def IsCubes (X : CubeCollage n) : Prop := Sum.isLeft (show ℕ ⊕ FrFam.{0} n from X) = true

theorem isCubes_cubesObj (k : ℕ) : IsCubes (cubesObj n k) := rfl

theorem not_isCubes_familyObj (X : FrFam.{0} n) : ¬ IsCubes (familyObj X) := Bool.noConfusion

/-- Between cubes the morphisms are rectilinear, and none goes from pieces to cubes. -/
def IsAllowed (X Y : CubeCollage n) (f : family X ⟶ family Y) : Prop :=
  (IsCubes X → IsCubes Y → FrFam.Hom.IsRectilinear f) ∧ (IsCubes Y → IsCubes X)

theorem isRectilinear_id_cubes (k : ℕ) : FrFam.Hom.IsRectilinear (𝟙 (cubes n k)) :=
  (FactorizationHomology.isRectilinear_id_iff _).2 fun _ => ⟨1, rfl⟩

theorem isAllowed_id (X : CubeCollage n) : IsAllowed X X (𝟙 (family X)) :=
  ⟨fun h _ => by
    rcases X with k | Y
    · exact isRectilinear_id_cubes k
    · exact Bool.noConfusion h, id⟩

theorem IsAllowed.comp {X Y Z : CubeCollage n} {f : family X ⟶ family Y}
    {g : family Y ⟶ family Z} (hf : IsAllowed X Y f) (hg : IsAllowed Y Z g) :
    IsAllowed X Z (f ≫ g) :=
  ⟨fun hX hZ => (hf.1 hX (hg.2 hZ)).comp (hg.1 (hg.2 hZ) hZ), fun hZ => hf.2 (hg.2 hZ)⟩

instance instCategory : Category.{0} (CubeCollage n) where
  Hom X Y := {f : family X ⟶ family Y // IsAllowed X Y f}
  id X := ⟨𝟙 _, isAllowed_id X⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

instance instTopologicalSpaceHom (X Y : CubeCollage n) : TopologicalSpace (X ⟶ Y) :=
  inferInstanceAs (TopologicalSpace {f : family X ⟶ family Y // IsAllowed X Y f})

theorem continuous_comp (X Y Z : CubeCollage n) :
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 :=
  Continuous.subtype_mk ((FrFam.continuous_comp _ _ _).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))) _

instance instEnrichedOrdinaryCategory :
    EnrichedOrdinaryCategory TopCat.{0} (CubeCollage n) where
  Hom X Y := TopCat.of (X ⟶ Y)
  id X := TopCat.ofHom ⟨fun _ => 𝟙 X, continuous_const⟩
  comp X Y Z := TopCat.ofHom ⟨fun p => p.1 ≫ p.2, continuous_comp X Y Z⟩
  id_comp X Y := by ext f; exact Category.id_comp (f : X ⟶ Y)
  comp_id X Y := by ext f; exact Category.comp_id (f : X ⟶ Y)
  assoc W X Y Z := by ext f; exact Category.assoc (f.1 : W ⟶ X) f.2.1 f.2.2
  homEquiv {X Y} :=
    { toFun := fun f => TopCat.ofHom ⟨fun _ => f, continuous_const⟩
      invFun := fun g => g PUnit.unit
      left_inv := fun f => rfl
      right_inv := fun g => by ext; rfl }
  homEquiv_id X := rfl
  homEquiv_comp f g := rfl

instance instSimplicialCategory : SimplicialCategory (CubeCollage n) :=
  TransportEnrichment.enrichedOrdinaryCategory (C := CubeCollage n) TopCat.toSSet
    SingularUnit.unitHomEquiv (fun _ _ => rfl)

instance kanComplex_hom (X Y : CubeCollage n) : SSet.KanComplex (X ⟶[SSet.{0}] Y) :=
  inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj (TopCat.of (X ⟶ Y))))

/-- The morphism of families at a point of a simplex of morphisms. -/
def homAt {X Y : CubeCollage n} {d : SimplexCategoryᵒᵖ} (e : (X ⟶[SSet.{0}] Y).obj d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) : X ⟶ Y :=
  TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d e t

theorem homAt_map {X Y : CubeCollage n} {d d' : SimplexCategoryᵒᵖ} (u : d ⟶ d')
    (e : (X ⟶[SSet.{0}] Y).obj d) (t : stdSimplex ℝ (Fin (d'.unop.len + 1))) :
    homAt ((X ⟶[SSet.{0}] Y).map u e) t = homAt e (stdSimplex.map u.unop t) :=
  rfl

theorem homAt_id (X : CubeCollage n) (d : SimplexCategoryᵒᵖ)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    homAt ((eId SSet.{0} X).app d PUnit.unit) t = 𝟙 X :=
  rfl

theorem homAt_comp {X Y Z : CubeCollage n} {d : SimplexCategoryᵒᵖ}
    (e : (X ⟶[SSet.{0}] Y).obj d) (e' : (Y ⟶[SSet.{0}] Z).obj d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    homAt ((eComp SSet.{0} X Y Z).app d (e, e')) t = homAt e t ≫ homAt e' t := by
  have hc : eComp SSet.{0} X Y Z =
      Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z)) ≫
        TopCat.toSSet.map (eComp TopCat X Y Z) := rfl
  set w' := (Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z))).app d
    (e, e') with hw
  have h1 : (TopCat.toSSet.map (CartesianMonoidalCategory.fst (TopCat.of (X ⟶ Y))
      (TopCat.of (Y ⟶ Z)))).app d w' = e :=
    congrArg (fun φ => φ.app d (e, e'))
      (Functor.Monoidal.μ_fst TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z)))
  have h2 : (TopCat.toSSet.map (CartesianMonoidalCategory.snd (TopCat.of (X ⟶ Y))
      (TopCat.of (Y ⟶ Z)))).app d w' = e' :=
    congrArg (fun φ => φ.app d (e, e'))
      (Functor.Monoidal.μ_snd TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z)))
  change TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Z)) d ((eComp SSet.{0} X Y Z).app d (e, e')) t = _
  rw [hc]
  change (eComp TopCat X Y Z) (TopCat.toSSetObjEquiv _ d w' t) = _
  rw [← h1, ← h2]
  rfl

/-- Simplices of morphisms are determined by their morphisms. -/
theorem homAt_ext {X Y : CubeCollage n} {d : SimplexCategoryᵒᵖ}
    {e e' : (X ⟶[SSet.{0}] Y).obj d} (h : ∀ t, homAt e t = homAt e' t) : e = e' :=
  (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d).injective (ContinuousMap.ext h)

/-- The coherent nerve. -/
def nerve (n : ℕ) : SSet.{0} :=
  SimplicialNerve (ForgetEnrichment SSet.{0} (CubeCollage n))

instance quasicategory_nerve : SSet.Quasicategory (nerve n) := by
  have : ∀ X Y : ForgetEnrichment SSet.{0} (CubeCollage n),
      SSet.KanComplex (X ⟶[SSet.{0}] Y) := fun X Y => kanComplex_hom _ _
  exact CategoryTheory.SimplicialNerve.quasicategory

/-- The finite pointed set under an object. -/
def index (X : CubeCollage n) : Canon.SegalGamma := ⟨(family X).card⟩

/-- The map of pointed sets under a morphism. -/
def indexMap {X Y : CubeCollage n} (f : X ⟶ Y) : index X ⟶ index Y := ⟨FrFam.Hom.index f.1⟩

theorem indexMap_comp {X Y Z : CubeCollage n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    indexMap (f ≫ g) = indexMap f ≫ indexMap g :=
  Canon.SegalGamma.Hom.ext ((FrFam.indexFunctor n).map_comp f.1 g.1)

theorem indexMap_id (X : CubeCollage n) : indexMap (𝟙 X) = 𝟙 (index X) :=
  Canon.SegalGamma.Hom.ext ((FrFam.indexFunctor n).map_id _)

theorem indexMap_homAt_eq {X Y : CubeCollage n} {d : SimplexCategoryᵒᵖ}
    (e : (X ⟶[SSet.{0}] Y).obj d) (t t' : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    indexMap (homAt e t) = indexMap (homAt e t') := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
    isPreconnected_iff_preconnectedSpace.1
      (convex_stdSimplex ℝ (Fin (d.unop.len + 1))).isPreconnected
  refine Canon.SegalGamma.Hom.ext ?_
  exact (((FrFam.isLocallyConstant_hom_index _ _).comp_continuous continuous_subtype_val)
    |>.comp_continuous
      (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d e).continuous).apply_eq_of_preconnectedSpace
        t t'

/-- The projection to Segal's category. -/
def toGamma (n : ℕ) : Canon.CoherentProjection (CubeCollage n) Canon.SegalGamma where
  obj := index
  map e := indexMap (homAt e (stdSimplex.vertex 0))
  map_restrict u e := (congrArg indexMap (homAt_map u e _)).trans (indexMap_homAt_eq e _ _)
  map_id X L := (congrArg indexMap (homAt_id X L _)).trans (indexMap_id X)
  map_comp e e' := (congrArg indexMap (homAt_comp e e' _)).trans (indexMap_comp _ _)

open Canon.coherentNerve in
/-- The vertices that are numbers of cubes. -/
def IsCubesVertex (v : (nerve n) _⦋0⦌) : Prop := IsCubes (point v)

/-- The simplices on numbers of cubes. -/
def cubesPart (n : ℕ) : (nerve n).Subcomplex := (nerve n).fullSubcomplex_o IsCubesVertex

/-- The inclusion of the mapping spaces in those of families of pieces. -/
def homMap (X Y : CubeCollage n) : TopCat.of (X ⟶ Y) ⟶ TopCat.of (family X ⟶ family Y) :=
  TopCat.ofHom ⟨fun f => f.1, continuous_subtype_val⟩

/-- Forgetting the side of an object, as a simplicial functor. -/
def forgetFunctor : EnrichedFunctor SSet.{0} (CubeCollage n) (FrFam.{0} n) where
  obj := family
  map X Y := TopCat.toSSet.map (homMap X Y)
  map_id X := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map f) ?_
    ext u
    rfl
  map_comp X Y Z := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map f) ?_
    ext p
    rfl

/-- The map forgetting the side of the objects. -/
def toFrOp (n : ℕ) : nerve n ⟶ FrOp.{0} n where
  app d := ↾fun S => EnrichedFunctor.comp SSet
    (show EnrichedFunctor SSet.{0} _ (CubeCollage n) from S) forgetFunctor
  naturality d d' f := by
    ext S
    rfl

/-- The morphisms of families of pieces as morphisms of the collage. -/
def familyHomMap (X Y : FrFam.{0} n) :
    TopCat.of (X ⟶ Y) ⟶ TopCat.of (familyObj X ⟶ familyObj Y) :=
  TopCat.ofHom ⟨fun f => ⟨f, fun h => absurd h (not_isCubes_familyObj X),
      fun h => absurd h (not_isCubes_familyObj Y)⟩,
    Continuous.subtype_mk continuous_id _⟩

/-- The families of pieces in the collage, as a simplicial functor. -/
def familyFunctor : EnrichedFunctor SSet.{0} (FrFam.{0} n) (CubeCollage n) where
  obj := familyObj
  map X Y := TopCat.toSSet.map (familyHomMap X Y)
  map_id X := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map f) ?_
    ext u
    rfl
  map_comp X Y Z := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map f) ?_
    ext p
    rfl

/-- The families of pieces in the collage. -/
def ofFrOp (n : ℕ) : FrOp.{0} n ⟶ nerve n where
  app d := ↾fun S => EnrichedFunctor.comp SSet S familyFunctor
  naturality d d' f := by
    ext S
    rfl

theorem ofFrOp_toFrOp : ofFrOp n ≫ toFrOp n = 𝟙 _ :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun S => by
    obtain ⟨o, f, hid, hcomp⟩ := S
    rfl

section Universe

universe w

/-- A family in another universe. -/
def liftHomMap (X Y : FrFam.{0} n) :
    TopCat.of (X ⟶ Y) ⟶ TopCat.of (FrFam.of.{w} X.piece ⟶ FrFam.of.{w} Y.piece) :=
  TopCat.ofHom ⟨fun f => f, continuous_id⟩

/-- A morphism of families in the lowest universe. -/
def lowerHomMap (X Y : FrFam.{w} n) :
    TopCat.of (X ⟶ Y) ⟶ TopCat.of (FrFam.of.{0} X.piece ⟶ FrFam.of.{0} Y.piece) :=
  TopCat.ofHom ⟨fun f => f, continuous_id⟩

/-- Families of pieces in another universe, as a simplicial functor. -/
def liftFunctor : EnrichedFunctor SSet.{0} (FrFam.{0} n) (FrFam.{w} n) where
  obj X := FrFam.of.{w} X.piece
  map X Y := TopCat.toSSet.map (liftHomMap X Y)
  map_id X := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map f) ?_
    ext u
    rfl
  map_comp X Y Z := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map f) ?_
    ext p
    rfl

/-- Families of pieces in the lowest universe, as a simplicial functor. -/
def lowerFunctor : EnrichedFunctor SSet.{0} (FrFam.{w} n) (FrFam.{0} n) where
  obj X := FrFam.of.{0} X.piece
  map X Y := TopCat.toSSet.map (lowerHomMap X Y)
  map_id X := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map f) ?_
    ext u
    rfl
  map_comp X Y Z := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map f) ?_
    ext p
    rfl

/-- The map forgetting the sides, in the universe `w`. -/
def upToFrOp (n : ℕ) : SSet.uliftFunctor.{w, 0}.obj (nerve n) ⟶ FrOp.{w} n where
  app d := ↾fun S => EnrichedFunctor.comp SSet ((toFrOp n).app d S.down) liftFunctor
  naturality d d' f := by
    ext S
    rfl

/-- The families of pieces in the collage, in the universe `w`. -/
def upOfFrOp (n : ℕ) : FrOp.{w} n ⟶ SSet.uliftFunctor.{w, 0}.obj (nerve n) where
  app d := ↾fun S => ULift.up ((ofFrOp n).app d (EnrichedFunctor.comp SSet S lowerFunctor))
  naturality d d' f := by
    ext S
    rfl

theorem upOfFrOp_upToFrOp : upOfFrOp.{w} n ≫ upToFrOp n = 𝟙 _ :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun S => by
    obtain ⟨o, f, hid, hcomp⟩ := S
    rfl

open InfinityCat InfinityCat.Rectification in
/-- Forgetting the sides keeps the maps to pointed sets. -/
theorem upToFrOp_proj : upToFrOp.{w} n ≫ FrOp.proj n =
    SSet.uliftFunctor.map (toGamma n).toNerve ≫ segalNerve.{w} :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun S => by
    refine CategoryTheory.Functor.ext (fun i => rfl) fun i j f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine (congrArg (FrFam.indexFunctor n).map
      ((CoherentNerve.underlying_map _ _).trans (FrFam.homEquiv'_symm_eq _))).trans ?_
    let σ : EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin (d.unop.len + 1))))
        (CubeCollage n) := S.down
    let p : (⟨⟨i⟩⟩ : SimplicialThickening (ULift.{0} (Fin (d.unop.len + 1)))) ⟶ ⟨⟨j⟩⟩ :=
      Canon.CoherentProjection.twoPointPath (J := ULift.{0} (Fin (d.unop.len + 1))) _ _ f.le
    have key : ∀ (e e' : (σ.obj ⟨⟨i⟩⟩ ⟶[SSet.{0}] σ.obj ⟨⟨j⟩⟩).obj (op ⦋0⦌))
        (t t' : stdSimplex ℝ (Fin ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len + 1))), e = e' →
        FrFam.Hom.index (homAt e t).1 = FrFam.Hom.index (homAt e' t').1 := by
      rintro e _ t t' rfl
      exact congrArg Canon.SegalGamma.Hom.toFun (indexMap_homAt_eq e t t')
    exact key ((σ.map _ _).app _ (SimplicialCategory.homEquiv' _ _ p))
      ((σ.map _ _).app _ (ComposableArrows.mk₀ p)) _ _ (congrArg _ (ComposableArrows.ext₀ rfl))

end Universe

/-- A family of pieces as a vertex. -/
def familyVertex (X : FrFam.{0} n) : (nerve n) _⦋0⦌ := (ofFrOp n).app _ (FrOp.vertex X)

theorem point_familyVertex (X : FrFam.{0} n) :
    Canon.coherentNerve.point (familyVertex X) = familyObj X :=
  rfl

theorem not_isCubesVertex_familyVertex (X : FrFam.{0} n) : ¬ IsCubesVertex (familyVertex X) :=
  not_isCubes_familyObj X

end CubeCollage

end FactorizationHomology
