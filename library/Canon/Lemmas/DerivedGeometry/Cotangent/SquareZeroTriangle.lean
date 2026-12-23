import Canon.DerivedGeometry.Derivation

/-!
# The triangle of the trivial square-zero extension

The triangle `B ⟶ B ⊕ M ⟶ B` of a pair has the algebra, the square-zero extension and the algebra
as vertices, and its long edge is the degenerate edge of the algebra.

## Main results

* `DerivedGeometry.squareZeroTriangle_edge`, `DerivedGeometry.squareZeroTriangle_vertex_one`.
-/

universe u
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
namespace DerivedGeometry
variable (k : Type u) [CommRing k]

open PolynomialModuleCat in
/-- The composite of the two maps of the chain is the identity. -/
theorem squareZeroChain_comp :
    (squareZeroChain k).map' 0 2 = 𝟙 _ := by
  rw [(squareZeroChain k).map'_comp 0 1 2]
  refine NatTrans.ext (funext fun R => ?_)
  have := congrArg (fun t => (NatTrans.op t).app (AsSmall.down.obj R))
    (toDifferentials_comp_ofDifferentials k)
  exact (CategoryTheory.Functor.map_comp AsSmall.up _ _).symm.trans
    ((congrArg AsSmall.up.map this).trans (CategoryTheory.Functor.map_id _ _))

/-- The homotopy is constant on the long edge. -/
theorem squareZeroHomotopy_edge :
    (opIndex (PolynomialAlgebraCat k) ◁ SSet.stdSimplex.δ (1 : Fin 3)) ≫ squareZeroHomotopy k =
      fst _ _ ≫ opIndexMap (PolynomialModuleCat.zeroModule k) := by
  have hδ : ((SimplexCategory.δ (1 : Fin 3)).toOrderHom.monotone.functor ⋙ squareZeroChain k) =
      (CategoryTheory.Functor.const (Fin 2)).obj ((squareZeroChain k).obj (0 : Fin 3)) :=
    ComposableArrows.ext₁ rfl rfl ((squareZeroChain_comp k).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  obtain ⟨y, i⟩ := x
  let y' : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ) d.unop.len := y
  let i' : Fin (d.unop.len + 1) →o Fin 2 := SSet.stdSimplex.asOrderHom i
  change Functor.prod' (i'.monotone.functor ⋙
    ((SimplexCategory.δ (1 : Fin 3)).toOrderHom.monotone.functor ⋙ squareZeroChain k)) y' ⋙
      Functor.uncurry.obj (𝟭 _) = y' ⋙ (squareZeroChain k).obj (0 : Fin 3)
  rw [hδ]
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Category.id_comp (((squareZeroChain k).obj (0 : Fin 3)).map (y'.map f))

/-- The composite of the zero section and the projection is the identity: the long edge of the
triangle is the degenerate edge of the algebra. -/
theorem squareZeroTriangle_edge :
    squareZeroTriangle k ≫ (pre (SSet.stdSimplex.δ (1 : Fin 3))).app _ =
      animatedModules.toAlgebra k ≫ animatedAlgebras.ι k ≫ curry (snd _ _) := by
  have h : animatedModules.toAlgebra k ≫ animatedAlgebras.ι k =
      curry ((opIndexMap (PolynomialModuleCat.zeroModule k) ▷ _) ≫
        (opIndex (PolynomialModuleCat k) ◁ animatedModules.ι k) ≫
        (ihom.ev (opIndex (PolynomialModuleCat k))).app SSet.infinityCategoryOfSpaces.{u}) := by
    rw [← curry_pre_app, ← MonoidalClosed.uncurry_eq, MonoidalClosed.curry_uncurry]
    exact SSet.Subcomplex.lift_ι _ _
  rw [reassoc_of% h, squareZeroTriangle, curry_pre_app, ← curry_natural_left]
  refine Eq.trans ?_ (curry_natural_left _ _)
  rw [whiskerLeft_snd, ← curry_natural_left]
  congr 2
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, squareZeroHomotopy_edge,
    comp_whiskerRight_assoc]
  have e : (α_ (opIndex (PolynomialAlgebraCat k)) (Δ[1] : SSet.{u + 1}) (animatedModules k)).inv ≫
      fst _ _ ▷ animatedModules k = opIndex (PolynomialAlgebraCat k) ◁ snd _ _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [reassoc_of% e]

/-- The homotopy starts and ends at, and passes through, the functors of the chain. -/
theorem squareZeroHomotopy_vertex (i : Fin 3) :
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ squareZeroHomotopy k =
      nerveMap ((squareZeroChain k).obj i) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  let y' : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ) d.unop.len := y
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change ((squareZeroChain k).map (𝟙 i)).app (y'.obj a) ≫
      ((squareZeroChain k).obj i).map (y'.map f) =
    ((squareZeroChain k).obj i).map (y'.map f)
  rw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- A vertex of the triangle is the restriction of the pair along the functor of the chain. -/
theorem squareZeroTriangle_vertex (i : Fin 3) :
    squareZeroTriangle k ≫ SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm i) =
      animatedModules.ι k ≫
        (pre (nerveMap ((squareZeroChain k).obj i) :
          opIndex (PolynomialAlgebraCat k) ⟶ opIndex (PolynomialModuleCat k))).app _ := by
  have e : opIndex (PolynomialAlgebraCat k) ◁ lift (SSet.const
      (SSet.stdSimplex.obj₀Equiv.symm i : (Δ[2] : SSet.{u + 1}) _⦋0⦌)) (𝟙 (animatedModules k)) ≫
        (α_ _ _ _).inv =
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ▷ animatedModules k :=
    CartesianMonoidalCategory.hom_ext _ _
      (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)) (by simp)
  rw [← curry_uncurry (animatedModules.ι k), curry_pre_app, SSet.evalAt, squareZeroTriangle,
    ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
  refine Eq.trans (congrArg (· ≫ (ihom.ev (Δ[2] : SSet.{u + 1})).app (algebraPresheaves k))
    (show _ = lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 (animatedModules k)) ≫
      (Δ[2] : SSet.{u + 1}) ◁ _ from (by rw [lift_whiskerLeft, Category.id_comp]))) ?_
  rw [Category.assoc, whiskerLeft_curry_ihom_ev_app, ← curry_natural_left]
  congr 1
  rw [reassoc_of% e, ← comp_whiskerRight_assoc, squareZeroHomotopy_vertex, uncurry_eq]

/-- The middle vertex of the triangle is the trivial square-zero extension. -/
theorem squareZeroTriangle_vertex_one :
    squareZeroTriangle k ≫ SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm 1) =
      animatedModules.trivialSquareZero k ≫ animatedAlgebras.ι k :=
  (squareZeroTriangle_vertex k 1).trans (SSet.Subcomplex.lift_ι _ _).symm

end DerivedGeometry
