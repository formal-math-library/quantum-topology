import Canon.DerivedGeometry.FreeModule
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.PairIndex
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ProductHomotopyCategory
import Canon.Lemmas.InfinityCat.ComponentsProduct
import Canon.Lemmas.InfinityCat.RestrictionClasses
import Canon.Lemmas.InfinityCat.SpacesProductClasses
import Canon.Lemmas.SSet.LoopSpacesDiscrete

/-!
# Maps out of free modules into a connected module

Adjoining coordinates to pairs is left adjoint to taking a polynomial algebra to its free module
of rank `m`, so a map out of the free module `B^m` into a pair `(A, M)` is a map from `B` to the
functor `R ↦ (A, M)(R, m)`.  This functor is the product of the algebra `A` with the constant
space `M^m`.  If this space is connected, a map from `B` into it is homotopic to one through the
zero section, so the map out of `B^m` factors through the pair of `A` and the zero module.

## Main results

* `DerivedGeometry.exists_comp_through_algebraPart`: the factorisation.
-/

universe u

open CategoryTheory MvPolynomial MonoidalCategory CartesianMonoidalCategory Simplicial
  SimplicialCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

open InfinityCat.MapEdge (cls mapVertex component precompHom)

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

section index

variable {C D E : Type} [Category.{u} C] [Category.{u} D] [Category.{u} E]

/-- The functor of indices of a functor. -/
abbrev opIndexFunctor (F : C ⥤ D) : AsSmall.{u + 1} Cᵒᵖ ⥤ AsSmall.{u + 1} Dᵒᵖ :=
  AsSmall.down ⋙ F.op ⋙ AsSmall.up

/-- The transformation of indices of a natural transformation. -/
def indexTransformation {F G : C ⥤ D} (α : F ⟶ G) : opIndexFunctor G ⟶ opIndexFunctor F :=
  Functor.whiskerLeft AsSmall.down (Functor.whiskerRight (NatTrans.op α) AsSmall.up)

/-- The restrictions of a functor to spaces along functors, on classes. -/
def indexRestrictions (P : opIndex D ⟶ SSet.infinityCategoryOfSpaces.{u}) :
    (C ⥤ D)ᵒᵖ ⥤
      ((truncation 2).obj
        (sHom (opIndex C) SSet.infinityCategoryOfSpaces.{u})).HomotopyCategory where
  obj F := Truncated.HomotopyCategory.mk (mapVertex (opIndexMap F.unop ≫ P))
  map α := (restrictionClasses P).map (indexTransformation α.unop)
  map_id F := (congrArg (restrictionClasses P).map
    (show indexTransformation (𝟙 F.unop) = 𝟙 (opIndexFunctor F.unop) by
      ext X; simp [indexTransformation])).trans ((restrictionClasses P).map_id _)
  map_comp α β := (congrArg (restrictionClasses P).map
    (show indexTransformation (β.unop ≫ α.unop) =
        indexTransformation α.unop ≫ indexTransformation β.unop by
      ext X; simp [indexTransformation])).trans ((restrictionClasses P).map_comp _ _)

/-- The class of a natural transformation in the restrictions of a functor to spaces. -/
abbrev restrictionClass (P : opIndex D ⟶ SSet.infinityCategoryOfSpaces.{u}) {F G : C ⥤ D}
    (α : F ⟶ G) :
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj
        (sHom (opIndex C) SSet.infinityCategoryOfSpaces.{u})) (mapVertex (opIndexMap G ≫ P)) ⟶
      Truncated.HomotopyCategory.mk (mapVertex (opIndexMap F ≫ P)) :=
  (indexRestrictions P).map α.op

/-- The classes of composable transformations compose, in the opposite order. -/
theorem restrictionClass_comp (P : opIndex D ⟶ SSet.infinityCategoryOfSpaces.{u})
    {F G H : C ⥤ D} (α : F ⟶ G) (β : G ⟶ H) :
    restrictionClass P (α ≫ β) = restrictionClass P β ≫ restrictionClass P α :=
  (indexRestrictions P).map_comp β.op α.op

/-- The class of the identity transformation is the identity. -/
theorem restrictionClass_id (P : opIndex D ⟶ SSet.infinityCategoryOfSpaces.{u}) (F : C ⥤ D) :
    restrictionClass P (𝟙 F) = 𝟙 _ :=
  (indexRestrictions P).map_id (op F)

/-- Restricting further is whiskering. -/
theorem precompHom_restrictionClass (P : opIndex D ⟶ SSet.infinityCategoryOfSpaces.{u})
    (H : E ⥤ C) {F G : C ⥤ D} (α : F ⟶ G) :
    precompHom (opIndexMap H) (restrictionClass P α) =
      restrictionClass P (Functor.whiskerLeft H α) :=
  (MapEdge.precompHom_cls _ _ _ _).trans
    (cls_precomp_restrictionClasses P (opIndexFunctor H) (indexTransformation α) _ _)

/-- A transformation of functors to spaces commutes with restriction along transformations. -/
theorem restrictionClass_natural {P Q : opIndex D ⟶ SSet.infinityCategoryOfSpaces.{u}}
    (φ : Truncated.HomotopyCategory.mk (V := (truncation 2).obj
        (sHom (opIndex D) SSet.infinityCategoryOfSpaces.{u})) (mapVertex P) ⟶
      Truncated.HomotopyCategory.mk (mapVertex Q)) {F G : C ⥤ D} (α : F ⟶ G) :
    restrictionClass P α ≫ precompHom (opIndexMap F) φ =
      precompHom (opIndexMap G) φ ≫ restrictionClass Q α := by
  obtain ⟨a, a₀, a₁, rfl⟩ := MapEdge.exists_cls_eq φ
  rw [MapEdge.precompHom_cls, MapEdge.precompHom_cls]
  exact restrictionClasses_natural a a₀ a₁ (indexTransformation α)

/-- A transformation after a functor gives the transformation of the composites. -/
theorem restrictionClass_whiskerRight (P : opIndex E ⟶ SSet.infinityCategoryOfSpaces.{u})
    {F G : C ⥤ D} (α : F ⟶ G) (K : D ⥤ E) :
    restrictionClass (opIndexMap K ≫ P) α = restrictionClass P (Functor.whiskerRight α K) := by
  refine MapEdge.cls_congr ?_
  rw [← Category.assoc]
  refine congrArg (· ≫ P) ((nerveHomotopy_comp_nerveMap_eq_whiskerRight _ _).trans ?_)
  rfl

/-- A morphism into a value at a connected space from a value at a contractible one is unique. -/
theorem subsingleton_homotopyHom_values {p : opIndex C ⟶ SSet.infinityCategoryOfSpaces.{u}}
    {q : opIndex D ⟶ SSet.infinityCategoryOfSpaces.{u}} {a : C} {b : D} (hp : TakesToPoint p a)
    (hq : Subsingleton (π₀ (spaceAt q b))) :
    Subsingleton (homotopyObj (p.app _ (opVertex a)) ⟶ homotopyObj (q.app _ (opVertex b))) := by
  refine ⟨fun v v' => ?_⟩
  revert v v'
  rw [← vertexOf_kanObj, ← vertexOf_kanObj]
  intro v v'
  obtain ⟨v, rfl⟩ := TwoCells.exists_homMk_eq v
  obtain ⟨v', rfl⟩ := TwoCells.exists_homMk_eq v'
  obtain ⟨f, rfl⟩ := SpacesProduct.exists_edgeOfHom_eq v
  obtain ⟨g, rfl⟩ := SpacesProduct.exists_edgeOfHom_eq v'
  obtain ⟨r, ⟨H₁⟩, -⟩ := hp
  let K := kanObj p (op a)
  let ρ : K ⟶ K := ObjectProperty.homMk (toUnit _ ≫ r)
  have hρ : homotopyHom (SpacesProduct.edgeOfHom ρ) =
      homotopyHom (SpacesProduct.edgeOfHom (𝟙 K)) :=
    (homotopyHom_edgeOfHom_eq_iff _ _).2 ⟨H₁⟩
  have hfix : ∀ h : K ⟶ kanObj q (op b), homotopyHom (SpacesProduct.edgeOfHom h) =
      homotopyHom (SpacesProduct.edgeOfHom (ρ ≫ h)) := fun h => by
    rw [← SpacesProduct.homotopyHom_edgeOfHom_comp, hρ, SpacesProduct.homotopyHom_edgeOfHom_comp,
      Category.id_comp]
  have : KanComplex (spaceAt q b) := (kanObj q (op b)).property
  obtain ⟨e⟩ := SSet.nonempty_edge_of_π₀_eq (K := spaceAt q b)
    (a := (r ≫ f.hom).app (op ⦋0⦌) PUnit.unit) (b := (r ≫ g.hom).app (op ⦋0⦌) PUnit.unit)
    (Subsingleton.elim _ _)
  have hconst : ∀ h : 𝟙_ SSet.{u} ⟶ spaceAt q b,
      toUnit (spaceAt p a) ≫ h = SSet.const (h.app (op ⦋0⦌) PUnit.unit) := fun h => by
    ext n x
    exact NatTrans.naturality_apply h (SimplexCategory.const n.unop ⦋0⦌ 0).op PUnit.unit
  refine (hfix f).trans (((homotopyHom_edgeOfHom_eq_iff _ _).2 ⟨{
    h := constantTransformation (spaceAt p a) e
    h₀ := ?_
    h₁ := ?_
    rel := ?_ }⟩).trans (hfix g).symm)
  · exact (ι₀_constantTransformation _ e).trans ((hconst _).symm.trans (Category.assoc _ _ _).symm)
  · exact (ι₁_constantTransformation _ e).trans ((hconst _).symm.trans (Category.assoc _ _ _).symm)
  · ext ⟨⟨n⟩⟩ ⟨⟨x, hx⟩, _⟩
    exact hx.elim

/-- Restriction along the identity functor changes no class. -/
theorem precompHom_opIndexMap_id {P Q : opIndex D ⟶ SSet.infinityCategoryOfSpaces.{u}}
    (θ : Truncated.HomotopyCategory.mk (V := (truncation 2).obj
        (sHom (opIndex D) SSet.infinityCategoryOfSpaces.{u})) (mapVertex P) ⟶
      Truncated.HomotopyCategory.mk (mapVertex Q)) :
    precompHom (opIndexMap (𝟭 D)) θ = θ := by
  obtain ⟨a, a₀, a₁, rfl⟩ := MapEdge.exists_cls_eq θ
  exact (MapEdge.precompHom_cls _ _ _ _).trans (MapEdge.cls_congr rfl)

/-- If a functor `c` has a unit and a counit with a triangle identity, a map out of a restriction
along `c` is the restriction of a transpose followed by the unit. -/
theorem exists_eq_precompHom_comp_unit {j : C ⥤ D} {c : D ⥤ C} (η : 𝟭 D ⟶ c ⋙ j)
    (ε : j ⋙ c ⟶ 𝟭 C)
    (triangle : Functor.whiskerRight η c ≫ Functor.whiskerLeft c ε = 𝟙 c)
    {B : opIndex C ⟶ SSet.infinityCategoryOfSpaces.{u}}
    {M : opIndex D ⟶ SSet.infinityCategoryOfSpaces.{u}}
    (φ : Truncated.HomotopyCategory.mk (V := (truncation 2).obj
        (sHom (opIndex D) SSet.infinityCategoryOfSpaces.{u})) (mapVertex (opIndexMap c ≫ B)) ⟶
      Truncated.HomotopyCategory.mk (mapVertex M)) :
    ∃ ψ : Truncated.HomotopyCategory.mk (V := (truncation 2).obj
        (sHom (opIndex C) SSet.infinityCategoryOfSpaces.{u})) (mapVertex B) ⟶
          Truncated.HomotopyCategory.mk (mapVertex (opIndexMap j ≫ M)),
      φ = precompHom (opIndexMap c) ψ ≫
        restrictionClass (F := 𝟭 D) (G := c ⋙ j) M η := by
  refine ⟨restrictionClass (F := j ⋙ c) (G := 𝟭 C) B ε ≫
    precompHom (f := opIndexMap c ≫ B) (g := M) (opIndexMap j) φ, ?_⟩
  have h₁ : precompHom (opIndexMap c) (restrictionClass (F := j ⋙ c) (G := 𝟭 C) B ε) ≫
      restrictionClass (F := 𝟭 D) (G := c ⋙ j) (opIndexMap c ≫ B) η = 𝟙 _ := by
    rw [precompHom_restrictionClass, restrictionClass_whiskerRight]
    exact (restrictionClass_comp B _ _).symm.trans
      ((congrArg (restrictionClass B) triangle).trans (restrictionClass_id B c))
  have h₂ := restrictionClass_natural φ η
  have h₃ := (MapEdge.precompHom_comp (opIndexMap c) (restrictionClass (F := j ⋙ c) (G := 𝟭 C) B ε)
    (precompHom (f := opIndexMap c ≫ B) (g := M) (opIndexMap j) φ)).trans
      (congrArg (_ ≫ ·) (MapEdge.precompHom_precompHom (opIndexMap c) (opIndexMap j) φ))
  refine Eq.trans ?_ ((congrArg (· ≫ restrictionClass (F := 𝟭 D) (G := c ⋙ j) M η) h₃).trans
    (Category.assoc _ _ _)).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₂))
  exact (Category.id_comp φ).symm.trans
    (congrArg₂ (· ≫ ·) h₁.symm (precompHom_opIndexMap_id φ).symm)

/-- Maps into a constant diagram at a connected space agree, if the source is a point at an
object with a natural map to every object. -/
theorem subsingleton_hom_const {z : C} (ι : (Functor.const C).obj z ⟶ 𝟭 C)
    {B : opIndex C ⟶ SSet.infinityCategoryOfSpaces.{u}} (hB : TakesToPoint B z)
    {M : opIndex D ⟶ SSet.infinityCategoryOfSpaces.{u}} {d : D}
    (hM : Subsingleton (π₀ (spaceAt M d))) :
    Subsingleton (Truncated.HomotopyCategory.mk (V := (truncation 2).obj
        (sHom (opIndex C) SSet.infinityCategoryOfSpaces.{u})) (mapVertex B) ⟶
      Truncated.HomotopyCategory.mk
        (mapVertex (opIndexMap ((Functor.const C).obj d) ≫ M))) := by
  let Q := opIndexMap ((Functor.const C).obj d) ≫ M
  have hfix : restrictionClass Q ι = 𝟙 _ := by
    rw [restrictionClass_whiskerRight]
    exact (congrArg (restrictionClass M) (NatTrans.ext (funext fun _ => rfl) :
      Functor.whiskerRight ι ((Functor.const C).obj d) = 𝟙 _)).trans (restrictionClass_id M _)
  have hred : ∀ θ : Truncated.HomotopyCategory.mk (V := (truncation 2).obj
      (sHom (opIndex C) SSet.infinityCategoryOfSpaces.{u}))
      (mapVertex B) ⟶ Truncated.HomotopyCategory.mk (mapVertex Q),
      θ = restrictionClass B ι ≫ precompHom (opIndexMap ((Functor.const C).obj z)) θ := fun θ => by
    rw [restrictionClass_natural θ ι, hfix, precompHom_opIndexMap_id]
    exact (Category.comp_id _).symm
  refine ⟨fun θ θ' => ((hred θ).trans (congrArg (_ ≫ ·) ?_)).trans (hred θ').symm⟩
  obtain ⟨a, a₀, a₁, rfl⟩ := MapEdge.exists_cls_eq θ
  obtain ⟨a', a'₀, a'₁, rfl⟩ := MapEdge.exists_cls_eq θ'
  have hz : opIndexMap ((Functor.const C).obj z) = SSet.const (opVertex z) :=
    (nerveMap_const (J := AsSmall.{u + 1} Cᵒᵖ) (AsSmall.up.obj (op z))).trans
      (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  have hQ : Subsingleton (π₀ (spaceAt Q z)) := by
    rw [spaceAt_comp]
    exact hM
  rw [hz]
  exact MapEdge.precompHom_const_congr _ a a' a₀ a₁ a'₀ a'₁
    ((subsingleton_homotopyHom_values hB hQ).elim _ _)

/-- If the maps into a restriction along `j` are fixed by an endomorphism of `j` that, after the
unit, factors through a transformation out of the identity, then all maps out of a restriction
along `c` factor through that transformation. -/
theorem exists_eq_comp_restrictionClass {j : C ⥤ D} {c : D ⥤ C} {a : D ⥤ D} (η : 𝟭 D ⟶ c ⋙ j)
    (ε : j ⋙ c ⟶ 𝟭 C)
    (triangle : Functor.whiskerRight η c ≫ Functor.whiskerLeft c ε = 𝟙 c)
    (w : j ⟶ j) (κ : 𝟭 D ⟶ a) (α : a ⟶ c ⋙ j) (hw : η ≫ Functor.whiskerLeft c w = κ ≫ α)
    {B : opIndex C ⟶ SSet.infinityCategoryOfSpaces.{u}}
    {M : opIndex D ⟶ SSet.infinityCategoryOfSpaces.{u}}
    (hfix : ∀ ψ : Truncated.HomotopyCategory.mk (V := (truncation 2).obj
        (sHom (opIndex C) SSet.infinityCategoryOfSpaces.{u})) (mapVertex B) ⟶
          Truncated.HomotopyCategory.mk (mapVertex (opIndexMap j ≫ M)),
      ψ = ψ ≫ restrictionClass (F := j) (G := j) M w)
    (φ : Truncated.HomotopyCategory.mk (V := (truncation 2).obj
        (sHom (opIndex D) SSet.infinityCategoryOfSpaces.{u})) (mapVertex (opIndexMap c ≫ B)) ⟶
      Truncated.HomotopyCategory.mk (mapVertex M)) :
    ∃ x, φ = x ≫ restrictionClass (F := 𝟭 D) (G := a) M κ := by
  obtain ⟨ψ, hψ⟩ := exists_eq_precompHom_comp_unit η ε triangle φ
  refine ⟨precompHom (opIndexMap c) ψ ≫ restrictionClass (F := a) (G := c ⋙ j) M α, hψ.trans ?_⟩
  conv_lhs => rw [hfix ψ]
  rw [MapEdge.precompHom_comp, precompHom_restrictionClass]
  refine ((Category.assoc _ _ _).trans ?_).trans (Category.assoc _ _ _).symm
  refine congrArg (precompHom (opIndexMap c) ψ ≫ ·) ?_
  exact (restrictionClass_comp M _ _).symm.trans
    ((congrArg (restrictionClass M) hw).trans (restrictionClass_comp M _ _))

end index

variable {k : Type u} [CommRing k]

namespace PolynomialModuleCat

variable (k) (m : ℕ)

/-- The functor that takes a polynomial algebra to its free module of rank `m`. -/
abbrev withRank : PolynomialAlgebraCat k ⥤ PolynomialModuleCat k where
  obj R := ⟨R, m⟩
  map f := ⟨f, 1⟩
  map_id _ := rfl
  map_comp f g := hom_ext rfl (by
    change (1 : Matrix (Fin m) (Fin m) _) = (1 : Matrix (Fin m) (Fin m) _).map _ * 1
    rw [Matrix.mul_one, Matrix.map_one _ (map_zero _) (map_one _)])

/-- The basis goes to the coordinates. -/
def coordinateUnit : 𝟭 (PolynomialModuleCat k) ⟶ coordinates k m ⋙ withRank k m where
  app P := ⟨rename (Fin.castAdd _), Matrix.of fun i l => coordinate i l⟩
  naturality P Q f := by
    refine hom_ext ?_ ?_
    · exact AlgHom.ext fun p => (coordinateHom_rename f p).symm
    · refine Matrix.ext fun i l => ?_
      change (f.matrix.map (rename (Fin.castAdd _) : Q.algebra.Ring →ₐ[k]
          (coordinateAlgebra m Q).Ring) *
            (Matrix.of fun i l => coordinate i l :
              Matrix (Fin Q.rank) (Fin m) (coordinateAlgebra m Q).Ring)) i l =
        ((Matrix.of fun i l => coordinate i l :
              Matrix (Fin P.rank) (Fin m) (coordinateAlgebra m P).Ring).map
            (coordinateHom (m := m) f) *
          (1 : Matrix (Fin m) (Fin m) (coordinateAlgebra m Q).Ring)) i l
      rw [Matrix.mul_one, Matrix.map_apply, Matrix.of_apply, coordinateHom_coordinate,
        Matrix.mul_apply]
      rfl

/-- The coordinates of the basis go to zero and one. -/
def counitHom (R : PolynomialAlgebraCat k) :
    (coordinateAlgebra m (⟨R, m⟩ : PolynomialModuleCat k)).Ring →ₐ[k] R.Ring :=
  aeval (Fin.append X fun y : Fin (m * m) =>
    if (finProdFinEquiv.symm y).1 = (finProdFinEquiv.symm y).2 then 1 else 0)

variable {k m}

theorem counitHom_rename (R : PolynomialAlgebraCat k) (p : R.Ring) :
    counitHom k m R (rename (Fin.castAdd _) p) = p := by
  refine AlgHom.congr_fun (φ₁ := (counitHom k m R).comp (rename (Fin.castAdd _)))
    (φ₂ := AlgHom.id k R.Ring) (MvPolynomial.algHom_ext fun i => ?_) p
  simp [counitHom]

theorem counitHom_coordinate (R : PolynomialAlgebraCat k) (i l : Fin m) :
    counitHom k m R (coordinate (P := (⟨R, m⟩ : PolynomialModuleCat k)) i l) =
      if i = l then 1 else 0 := by
  simp [counitHom, coordinate, -finProdFinEquiv_symm_apply]

variable (k m)

/-- The counit of the coordinates. -/
def coordinateCounit : withRank k m ⋙ coordinates k m ⟶ 𝟭 (PolynomialAlgebraCat k) where
  app R := counitHom k m R
  naturality R S f := by
    let f' : R.Ring →ₐ[k] S.Ring := f
    refine coordinateHom_ext (P := (withRank k m).obj R) (fun x => ?_) fun i l => ?_
    · change counitHom k m S
          (coordinateHom (m := m) ((withRank k m).map f) (rename (Fin.castAdd _) (X x))) =
        f' (counitHom k m R (rename (Fin.castAdd _) (X x)))
      rw [coordinateHom_rename, counitHom_rename, counitHom_rename]
    · change counitHom k m S (coordinateHom (m := m) ((withRank k m).map f) (coordinate i l)) =
        f' (counitHom k m R (coordinate (P := (withRank k m).obj R) i l))
      rw [coordinateHom_coordinate, map_sum, counitHom_coordinate, apply_ite f', map_one, map_zero]
      simp only [map_mul, counitHom_coordinate]
      simp [Matrix.one_apply]

/-- The triangle identity of the coordinates. -/
theorem coordinate_triangle :
    Functor.whiskerRight (coordinateUnit k m) (coordinates k m) ≫
        Functor.whiskerLeft (coordinates k m) (coordinateCounit k m) =
      𝟙 (coordinates k m) := by
  refine NatTrans.ext (funext fun P => ?_)
  let η : P ⟶ (withRank k m).obj (coordinateAlgebra m P) := (coordinateUnit k m).app P
  refine coordinateHom_ext (P := P) (fun x => ?_) fun i l => ?_
  · change counitHom k m (coordinateAlgebra m P) (coordinateHom (m := m) (P := P)
        (Q := (withRank k m).obj (coordinateAlgebra m P)) η (rename (Fin.castAdd _) (X x))) =
      rename (Fin.castAdd _) (X x)
    rw [coordinateHom_rename, counitHom_rename]
    rfl
  · change counitHom k m (coordinateAlgebra m P) (coordinateHom (m := m) (P := P)
        (Q := (withRank k m).obj (coordinateAlgebra m P)) η (coordinate i l)) = coordinate i l
    rw [coordinateHom_coordinate, map_sum]
    simp only [map_mul, counitHom_coordinate]
    simp [η, coordinateUnit]
    exact counitHom_rename _ _

/-- The natural map that sends the basis of a free module of rank `m` to zero and puts it back. -/
def withoutBasis : withRank k m ⟶ withRank k m where
  app R := ⟨AlgHom.id k R.Ring, 0⟩
  naturality R S f := by
    refine hom_ext ((AlgHom.id_comp f).trans (AlgHom.comp_id f).symm) ?_
    change (1 : Matrix (Fin m) (Fin m) S.Ring).map (AlgHom.id k S.Ring) *
        (0 : Matrix (Fin m) (Fin m) S.Ring) =
      (0 : Matrix (Fin m) (Fin m) R.Ring).map (show R.Ring →ₐ[k] S.Ring from f) * 1
    rw [Matrix.mul_zero, Matrix.map_zero _ (map_zero _), Matrix.zero_mul]

/-- The inclusion of the pair with the zero module. -/
def zeroInclusion : zeroModule k ⟶ withRank k m where
  app R := ⟨AlgHom.id k R.Ring, 0⟩
  naturality _ _ f := hom_ext ((AlgHom.id_comp f).trans (AlgHom.comp_id f).symm)
    (Matrix.ext fun i => i.elim0)

theorem zeroInclusion_withoutBasis : zeroInclusion k m ≫ withoutBasis k m = zeroInclusion k m :=
  NatTrans.ext (funext fun _ => hom_ext rfl (Matrix.ext fun i => i.elim0))

/-- The pair of no variable and `m` basis vectors. -/
abbrev basisPair : PolynomialModuleCat k := ⟨⟨0⟩, m⟩

/-- The inclusion of the basis. -/
def basisInclusion :
    (Functor.const (PolynomialAlgebraCat k)).obj (basisPair k m) ⟶ withRank k m where
  app R := ⟨rename Fin.elim0, (1 : Matrix (Fin m) (Fin m) R.Ring)⟩
  naturality R S f := by
    refine hom_ext (MvPolynomial.algHom_ext fun i => i.elim0) (Matrix.ext fun i j => ?_)
    simp [withRank, Matrix.mul_apply, Matrix.one_apply]

/-- The map from the algebra in no variables. -/
def initialMap :
    (Functor.const (PolynomialAlgebraCat k)).obj (⟨0⟩ : PolynomialAlgebraCat k) ⟶ 𝟭 _ where
  app _ := rename Fin.elim0
  naturality _ _ _ := MvPolynomial.algHom_ext fun i => i.elim0

/-- The natural map that forgets the module. -/
def killModule : 𝟭 (PolynomialModuleCat k) ⟶ Cotangent.algebraPart k ⋙ zeroModule k where
  app P := ⟨AlgHom.id k P.algebra.Ring, 0⟩
  naturality _ _ _ := hom_ext ((AlgHom.id_comp _).trans (AlgHom.comp_id _).symm)
    (Matrix.ext fun _ j => j.elim0)

/-- The algebra of a pair inside the free module over its algebra with coordinates. -/
def algebraCoordinates :
    Cotangent.algebraPart k ⋙ zeroModule k ⟶ coordinates k m ⋙ withRank k m where
  app _ := ⟨rename (Fin.castAdd _), 0⟩
  naturality _ _ f := hom_ext (AlgHom.ext fun p => (coordinateHom_rename f p).symm)
    (Matrix.ext fun i => i.elim0)

/-- The unit with the basis sent to zero passes through the pair with the zero module. -/
theorem coordinateUnit_withoutBasis :
    coordinateUnit k m ≫ Functor.whiskerLeft (coordinates k m) (withoutBasis k m) =
      killModule k ≫ algebraCoordinates k m := by
  refine NatTrans.ext (funext fun P =>
    hom_ext ((AlgHom.id_comp _).trans (AlgHom.comp_id _).symm) ?_)
  exact Matrix.ext fun i j => by simp [coordinateUnit, withoutBasis, killModule, algebraCoordinates]

/-- The matrices that rename the rows along two inverse equalities are inverse. -/
theorem castMatrix_mul {A : Type u} [CommRing A] [Algebra k A] {n n' : ℕ} (h : n = n') :
    (Matrix.of fun (i : Fin n) (j : Fin n') => if Fin.cast h i = j then (1 : A) else 0).map
        (AlgHom.id k A) *
      (Matrix.of fun (i : Fin n') (j : Fin n) => if Fin.cast h.symm i = j then (1 : A) else 0) =
      1 := by
  subst h
  refine Matrix.ext fun i j => ?_
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- The pair of a polynomial algebra and `m` basis vectors is the coproduct of the algebra and
the basis. -/
def sumBasisIso (R : PolynomialAlgebraCat k) :
    (withRank k m).obj R ≅ ((zeroModule k).obj R).sum (basisPair k m) where
  hom := ⟨AlgHom.id k _, Matrix.of fun (i : Fin m) (j : Fin (0 + m)) =>
    if Fin.cast (Nat.zero_add m).symm i = j then (1 : R.Ring) else 0⟩
  inv := ⟨AlgHom.id k _, Matrix.of fun (i : Fin (0 + m)) (j : Fin m) =>
    if Fin.cast (Nat.zero_add m) i = j then (1 : R.Ring) else 0⟩
  hom_inv_id := hom_ext (AlgHom.id_comp _) (castMatrix_mul k (Nat.zero_add m).symm)
  inv_hom_id := hom_ext (AlgHom.id_comp _) (castMatrix_mul k (Nat.zero_add m))

end PolynomialModuleCat

open PolynomialModuleCat

/-- The values at the pairs with no variable are connected if the value at one basis vector
is. -/
theorem subsingleton_π₀_spaceAt_basisPair
    {M : opIndex (PolynomialModuleCat k) ⟶ SSet.infinityCategoryOfSpaces.{u}}
    (hM : IsProductPreservingModule k M)
    (h₁ : Subsingleton (π₀ (spaceAt M (basisPair k 1)))) :
    ∀ m : ℕ, Subsingleton (π₀ (spaceAt M (basisPair k m))) := by
  intro m
  induction m with
  | zero =>
    obtain ⟨hu⟩ := nonempty_unique_π₀ hM.1
    exact @Unique.instSubsingleton _ hu
  | succ m ih =>
    have h := bijective_mapπ₀_pair (hM.2 (basisPair k m) (basisPair k 1))
    exact ⟨fun x y => h.1 (Prod.ext (@Subsingleton.elim _ ih _ _) (@Subsingleton.elim _ h₁ _ _))⟩

/-- **A map out of a free module into a connected module factors through the zero module.** -/
theorem exists_comp_through_algebraPart (m : ℕ)
    {B : opIndex (PolynomialAlgebraCat k) ⟶ SSet.infinityCategoryOfSpaces.{u}}
    (hB : TakesToPoint B (⟨0⟩ : PolynomialAlgebraCat k))
    {M : opIndex (PolynomialModuleCat k) ⟶ SSet.infinityCategoryOfSpaces.{u}}
    (hM : IsProductPreservingModule k M)
    (h₁ : Subsingleton (π₀ (spaceAt M (basisPair k 1))))
    (φ : Truncated.HomotopyCategory.mk (V := (truncation 2).obj
        (sHom (opIndex (PolynomialModuleCat k)) SSet.infinityCategoryOfSpaces.{u}))
        (mapVertex (opIndexMap (coordinates k m) ≫ B)) ⟶
      Truncated.HomotopyCategory.mk (mapVertex M)) :
    ∃ a, φ = a ≫ restrictionClass M (killModule k) := by
  refine exists_eq_comp_restrictionClass (coordinateUnit k m) (coordinateCounit k m)
    (coordinate_triangle k m) (withoutBasis k m) (killModule k) (algebraCoordinates k m)
    (coordinateUnit_withoutBasis k m) (fun ψ => ?_) φ
  refine SpacesProduct.cls_jointly_injective
    (nerveHomotopy (indexTransformation (zeroInclusion k m)) ≫ M)
    (nerveHomotopy (indexTransformation (basisInclusion k m)) ≫ M)
    (ι₀_nerveHomotopy_comp M _) (ι₁_nerveHomotopy_comp M _) (ι₀_nerveHomotopy_comp M _)
    (ι₁_nerveHomotopy_comp M _) (fun t w => ?_) ?_ (@Subsingleton.elim _
        (subsingleton_hom_const (initialMap k) hB (subsingleton_π₀_spaceAt_basisPair hM h₁ m)) _ _)
  · obtain ⟨R, rfl⟩ : ∃ R : PolynomialAlgebraCat k, opVertex R = t :=
      ⟨((AsSmall.down).obj ((t : ComposableArrows _ 0).obj 0)).unop, ComposableArrows.ext₀ rfl⟩
    have hprod : TakesToProduct M ((zeroInclusion k m).app R) ((basisInclusion k m).app R) := by
      refine takesToProduct_of_iso M (sumBasisIso k m R) ?_ ?_ (hM.2 _ _)
      · exact hom_ext (AlgHom.ext fun p => (rename_id_apply p).symm)
          (Matrix.ext fun i => i.elim0)
      · refine hom_ext (MvPolynomial.algHom_ext fun i => i.elim0) (Matrix.ext fun i j => ?_)
        let i' : Fin m := i
        let j' : Fin (0 + m) := j
        change ((1 : Matrix (Fin m) (Fin m) R.Ring).map (AlgHom.id k R.Ring) *
            (Matrix.of fun (a : Fin m) (b : Fin (0 + m)) =>
              if Fin.cast (Nat.zero_add m).symm a = b then (1 : R.Ring) else 0)) i' j' =
          if j' = Fin.natAdd 0 i' then (1 : R.Ring) else 0
        rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.of_apply,
          show Fin.natAdd 0 i' = Fin.cast (Nat.zero_add m).symm i' from Fin.ext (Nat.zero_add _)]
        exact if_congr eq_comm rfl rfl
    have h := (takesToProduct_iff_isHomotopyProduct M _ _).1 hprod
    let tgt : ULift.{u + 1} Bool → SSet.infinityCategoryOfSpaces.{u} _⦋0⦌ := fun s =>
      match s.down with
      | false => (nerveMap (opIndexFunctor (zeroModule k)) ≫ M).app _ (opVertex R)
      | true => (nerveMap (opIndexFunctor ((Functor.const _).obj (basisPair k m))) ≫ M).app _
          (opVertex R)
    let E : ∀ s, SSet.Edge ((nerveMap (opIndexFunctor (withRank k m)) ≫ M).app _ (opVertex R))
        (tgt s) := fun s =>
      match s with
      | ⟨false⟩ => component (nerveHomotopy (indexTransformation (zeroInclusion k m)) ≫ M)
          (ι₀_nerveHomotopy_comp M _) (ι₁_nerveHomotopy_comp M _) (opVertex R)
      | ⟨true⟩ => component (nerveHomotopy (indexTransformation (basisInclusion k m)) ≫ M)
          (ι₀_nerveHomotopy_comp M _) (ι₁_nerveHomotopy_comp M _) (opVertex R)
    have hv : ∀ F : PolynomialAlgebraCat k ⥤ PolynomialModuleCat k,
        (nerveMap (opIndexFunctor F) ≫ M).app _ (opVertex R) = M.app _ (opVertex (F.obj R)) :=
      fun F => congrArg (M.app _) (opIndexMap_opVertex F R)
    have he : ∀ {F G : PolynomialAlgebraCat k ⥤ PolynomialModuleCat k} (α : F ⟶ G),
        SSet.yonedaEquiv (lift (SSet.const (opVertex R)) (𝟙 Δ[1]) ≫
          nerveHomotopy (indexTransformation α) ≫ M) = M.app _ (opEdge (α.app R)) := fun α => by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact congrArg (M.app _) (component_nerveHomotopy (indexTransformation α) _)
    have hE : DiscreteDiagram.IsHomotopyProduct E :=
      h.congr (hv (withRank k m))
        (by rintro ⟨_ | _⟩ <;> exact hv _)
        (by rintro ⟨_ | _⟩ <;> exact he _)
    refine ⟨fun v v' hv' => (hE w).1 (funext fun s => ?_), fun d => ?_⟩
    · obtain ⟨_ | _⟩ := s
      exacts [congrArg Prod.fst hv', congrArg Prod.snd hv']
    · obtain ⟨v, hv'⟩ := (hE w).2 fun s => match s with
        | ⟨false⟩ => d.1
        | ⟨true⟩ => d.2
      exact ⟨v, Prod.ext (congrFun hv' ⟨false⟩) (congrFun hv' ⟨true⟩)⟩
  · refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (ψ ≫ ·) ?_
    exact (congrArg (restrictionClass M) (zeroInclusion_withoutBasis k m).symm).trans
      (restrictionClass_comp M _ _)

end DerivedGeometry

end
