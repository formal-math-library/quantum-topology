import Canon.DerivedGeometry.FibreProductMap
import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductMaps
import Canon.Lemmas.DerivedGeometry.QCohTwistedSheaf
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.Point
import Canon.Lemmas.InfinityCat.PathFibreProduct.OfPath
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests of maps of fibre products of prestacks

The induced map keeps the first point and the path and moves the second point along the given
map; with the identity of the base as target it makes the square to the base commute.  A map to
the fibre product is a pair of maps and a homotopy over the algebras between their composites, and
the two notions are the cases of the constant and of the unchanged homotopy.  Two homotopic points
show that the second factor and not the first is moved and that the path is not forgotten, and a
circle shows that the two components alone do not determine the map.
-/

namespace DerivedGeometry.FibreProductMapSanity

universe u

open CategoryTheory Limits MonoidalCategory Simplicial SSet Opposite Prestack
open Prestack.TwistedSheaf (twoPoints atBit pathHomotopy pathHomotopy_proj ι₀_pathHomotopy
  ι₁_pathHomotopy bit const_app_vertex)

variable {k : Type u} [CommRing k] {X U U' V : Prestack k} (f : X ⟶ V) {g : U ⟶ V} {g' : U' ⟶ V}
  (v : U' ⟶ U) (h : v ≫ g = g')

/-- The first point is kept. -/
theorem mapRight_fst :
    fibreProduct.mapRight f v h ≫ fibreProduct.fst f g = fibreProduct.fst f g' := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  simp only [fibreProduct.mapRight, fibreProduct.fst, InfinityCat.pathFibreProduct.fst,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom, Over.comp_left]
  erw [pullback.lift_fst_assoc]
  exact (Category.assoc _ _ _).trans
    (congrArg (pullback.fst _ _ ≫ ·) ((pullback.lift_fst _ _ _).trans (Category.comp_id _)))

/-- The second point is moved along the map. -/
theorem mapRight_snd :
    fibreProduct.mapRight f v h ≫ fibreProduct.snd f g = fibreProduct.snd f g' ≫ v := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  simp only [fibreProduct.mapRight, fibreProduct.snd, InfinityCat.pathFibreProduct.snd,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom, Over.comp_left]
  erw [pullback.lift_fst_assoc]
  exact (Category.assoc _ _ _).trans
    ((congrArg (pullback.fst _ _ ≫ ·) (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _).symm)

/-- The path is kept. -/
theorem mapRight_homotopy :
    (fibreProduct.mapRight f v h).hom.left ≫
        pullback.snd (InfinityCat.imagesOfPair f.hom g.hom) (VerticalPath.ends V.obj.hom) =
      pullback.snd (InfinityCat.imagesOfPair f.hom g'.hom) (VerticalPath.ends V.obj.hom) := by
  exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- Into the fibre product with the identity of the base, the square to the base commutes. -/
theorem mapRight_snd_id (g : U ⟶ V) :
    fibreProduct.mapRight f g (Category.comp_id g) ≫ fibreProduct.snd f (𝟙 V) =
      fibreProduct.snd f g ≫ g :=
  mapRight_snd f g (Category.comp_id g)

/-- The induced map of the identity is the identity. -/
theorem mapRight_id (g : U ⟶ V) :
    fibreProduct.mapRight f (𝟙 U) (Category.id_comp g) = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  simp only [fibreProduct.mapRight, ObjectProperty.homMk_hom]
  show _ = 𝟙 (pullback (InfinityCat.imagesOfPair f.hom g.hom) (VerticalPath.ends V.obj.hom))
  apply pullback.hom_ext
  · erw [pullback.lift_fst]
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine (congrArg (pullback.fst _ _ ≫ ·) ?_).trans (Category.comp_id _)
    apply pullback.hom_ext
    · erw [pullback.lift_fst]
      simp
    · erw [pullback.lift_snd]
      simp
  · erw [pullback.lift_snd]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The map from a strict cone has the two given components. -/
theorem lift_fst_snd {T : Prestack k} (a : T ⟶ X) (b : T ⟶ U) (h : a ≫ f = b ≫ g) :
    fibreProduct.lift a b h ≫ fibreProduct.fst f g = a ∧
      fibreProduct.lift a b h ≫ fibreProduct.snd f g = b := by
  refine ⟨ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)⟩
  · exact (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)
  · exact (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)

/-- The path of the map from a strict cone is constant. -/
theorem lift_path {T : Prestack k} (a : T ⟶ X) (b : T ⟶ U) (h : a ≫ f = b ≫ g) :
    (fibreProduct.lift a b h).hom.left ≫
        pullback.snd (InfinityCat.imagesOfPair f.hom g.hom) (VerticalPath.ends V.obj.hom) =
      (a ≫ f).hom.left ≫ VerticalPath.refl V.obj.hom :=
  pullback.lift_snd _ _ _

/-- A map to the fibre product with the first point, the moved second point and the path of
`mapRight` is `mapRight`. -/
theorem mapRight_unique (φ : Prestack.fibreProduct f g' ⟶ Prestack.fibreProduct f g)
    (h₁ : φ ≫ fibreProduct.fst f g = fibreProduct.fst f g')
    (h₂ : φ ≫ fibreProduct.snd f g = fibreProduct.snd f g' ≫ v)
    (h₃ : φ.hom.left ≫
        pullback.snd (InfinityCat.imagesOfPair f.hom g.hom) (VerticalPath.ends V.obj.hom) =
      pullback.snd (InfinityCat.imagesOfPair f.hom g'.hom) (VerticalPath.ends V.obj.hom)) :
    φ = fibreProduct.mapRight f v h := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (fun m => m.hom.left)
        (h₁.trans (mapRight_fst f v h).symm)).trans (Category.assoc _ _ _).symm)
    · exact (Category.assoc _ _ _).trans ((congrArg (fun m => m.hom.left)
        (h₂.trans (mapRight_snd f v h).symm)).trans (Category.assoc _ _ _).symm)
  · exact h₃.trans (mapRight_homotopy f v h).symm

/-- The homotopy of the induced map is the given one. -/
theorem mapRight_eval :
    (fibreProduct.mapRight f v h).hom.left ▷ Δ[1] ≫
        InfinityCat.pathFibreProduct.homotopy f.hom g.hom =
      InfinityCat.pathFibreProduct.homotopy f.hom g'.hom :=
  (comp_whiskerRight_assoc _ _ _ _).symm.trans
    (congrArg (fun m => m ▷ Δ[1] ≫ VerticalPath.ev V.obj.hom) (mapRight_homotopy f v h))

/-- The induced maps compose. -/
theorem mapRight_comp {U'' : Prestack k} {g'' : U'' ⟶ V} (v' : U'' ⟶ U') (h' : v' ≫ g' = g'') :
    fibreProduct.mapRight f v' h' ≫ fibreProduct.mapRight f v h =
      fibreProduct.mapRight f (v' ≫ v) (by rw [Category.assoc, h, h']) := by
  refine mapRight_unique f _ _ _ ?_ ?_ ?_
  · rw [Category.assoc, mapRight_fst, mapRight_fst]
  · rw [Category.assoc, mapRight_snd, ← Category.assoc, mapRight_snd, Category.assoc]
  · exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (mapRight_homotopy f v h)).trans (mapRight_homotopy f v' h'))

/-- When the two factors are one, the first point stays and the second moves. -/
theorem mapRight_endo {k : Type u} [CommRing k] {X V : Prestack k} (f : X ⟶ V) (v : X ⟶ X)
    (h : v ≫ f = f) :
    fibreProduct.mapRight f v h ≫ fibreProduct.fst f f = fibreProduct.fst f f ∧
      fibreProduct.mapRight f v h ≫ fibreProduct.snd f f = fibreProduct.snd f f ≫ v :=
  ⟨mapRight_fst f v h, mapRight_snd f v h⟩

/-- Into the square of one map the two components keep their order. -/
theorem lift_square {k : Type u} [CommRing k] {X V T : Prestack k} {f : X ⟶ V} (a b : T ⟶ X)
    (h : a ≫ f = b ≫ f) :
    fibreProduct.lift a b h ≫ fibreProduct.fst f f = a ∧
      fibreProduct.lift a b h ≫ fibreProduct.snd f f = b :=
  lift_fst_snd f a b h

/-- The diagonal is a section of both projections. -/
theorem diagonal_section :
    fibreProduct.lift (𝟙 X) (𝟙 X) rfl ≫ fibreProduct.fst f f = 𝟙 X ∧
      fibreProduct.lift (𝟙 X) (𝟙 X) rfl ≫ fibreProduct.snd f f = 𝟙 X :=
  lift_fst_snd f _ _ _

/-- The map from a strict cone has the constant homotopy. -/
theorem lift_eval {T : Prestack k} (a : T ⟶ X) (b : T ⟶ U) (h : a ≫ f = b ≫ g) :
    (fibreProduct.lift a b h).hom.left ▷ Δ[1] ≫
        InfinityCat.pathFibreProduct.homotopy f.hom g.hom =
      CartesianMonoidalCategory.fst _ _ ≫ (a ≫ f).hom.left :=
  (InfinityCat.pathFibreProduct.lift_projections a.hom b.hom
    (congrArg (fun m => m.hom) h)).2.2

/-- Two maps and a homotopy over the algebras between their composites to the base are the same
as a map to the fibre product. -/
theorem existsUnique_hom {T : Prestack k} (a : T ⟶ X) (b : T ⟶ U)
    (H : T.obj.left ⊗ Δ[1] ⟶ V.obj.left)
    (hH : H ≫ V.obj.hom = CartesianMonoidalCategory.fst _ _ ≫ T.obj.hom)
    (h₀ : SSet.ι₀ ≫ H = (a ≫ f).hom.left) (h₁ : SSet.ι₁ ≫ H = (b ≫ g).hom.left) :
    ∃! φ : T ⟶ Prestack.fibreProduct f g, φ ≫ fibreProduct.fst f g = a ∧
      φ ≫ fibreProduct.snd f g = b ∧
        φ.hom.left ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy f.hom g.hom = H := by
  let φ : T ⟶ Prestack.fibreProduct f g :=
    ObjectProperty.homMk (InfinityCat.pathFibreProduct.ofPath a.hom b.hom H hH h₀ h₁)
  have hφ₁ : φ ≫ fibreProduct.fst f g = a :=
    ObjectProperty.hom_ext _ (InfinityCat.pathFibreProduct.ofPath_fst _ _ _ hH h₀ h₁)
  have hφ₂ : φ ≫ fibreProduct.snd f g = b :=
    ObjectProperty.hom_ext _ (InfinityCat.pathFibreProduct.ofPath_snd _ _ _ hH h₀ h₁)
  have hφ₃ := InfinityCat.pathFibreProduct.ofPath_homotopy (f := f.hom) (g := g.hom)
    a.hom b.hom H hH h₀ h₁
  refine ⟨φ, ⟨hφ₁, hφ₂, hφ₃⟩, fun ψ hψ => ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (InfinityCat.pathFibreProduct.hom_ext ?_ ?_ (hψ.2.2.trans hφ₃.symm)))⟩
  · exact congrArg (fun m => m.hom.left) (hψ.1.trans hφ₁.symm)
  · exact congrArg (fun m => m.hom.left) (hψ.2.1.trans hφ₂.symm)

/-- The map from a strict cone is the only one with its components and the constant homotopy. -/
theorem lift_unique {T : Prestack k} (a : T ⟶ X) (b : T ⟶ U) (h : a ≫ f = b ≫ g)
    (φ : T ⟶ Prestack.fibreProduct f g) (h₁ : φ ≫ fibreProduct.fst f g = a)
    (h₂ : φ ≫ fibreProduct.snd f g = b)
    (h₃ : φ.hom.left ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy f.hom g.hom =
      CartesianMonoidalCategory.fst _ _ ≫ (a ≫ f).hom.left) :
    φ = fibreProduct.lift a b h := by
  obtain ⟨e₁, e₂⟩ := lift_fst_snd f a b h
  exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (InfinityCat.pathFibreProduct.hom_ext
    (congrArg (fun m => m.hom.left) (h₁.trans e₁.symm))
    (congrArg (fun m => m.hom.left) (h₂.trans e₂.symm))
    (h₃.trans (lift_eval f a b h).symm)))

/-- The map from a strict cone is natural in the cone. -/
theorem comp_lift {S T : Prestack k} (c : S ⟶ T) (a : T ⟶ X) (b : T ⟶ U) (h : a ≫ f = b ≫ g) :
    c ≫ fibreProduct.lift a b h =
      fibreProduct.lift (c ≫ a) (c ≫ b) (by rw [Category.assoc, Category.assoc, h]) := by
  refine lift_unique f _ _ _ _ ?_ ?_ ?_
  · rw [Category.assoc, (lift_fst_snd f a b h).1]
  · rw [Category.assoc, (lift_fst_snd f a b h).2]
  · refine (comp_whiskerRight_assoc _ _ _ _).trans
      ((congrArg (_ ≫ ·) (lift_eval f a b h)).trans ?_)
    rw [← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
    rfl

/-- The map from a strict cone followed by the induced map is the map from the moved cone. -/
theorem lift_mapRight {T : Prestack k} (a : T ⟶ X) (b : T ⟶ U') (hab : a ≫ f = b ≫ g') :
    fibreProduct.lift a b hab ≫ fibreProduct.mapRight f v h =
      fibreProduct.lift a (b ≫ v) (by rw [Category.assoc, h, hab]) := by
  refine lift_unique f _ _ _ _ ?_ ?_ ?_
  · rw [Category.assoc, mapRight_fst, (lift_fst_snd f a b hab).1]
  · rw [Category.assoc, mapRight_snd, ← Category.assoc, (lift_fst_snd f a b hab).2]
  · exact (comp_whiskerRight_assoc _ _ _ _).trans
      ((congrArg (_ ≫ ·) (mapRight_eval f v h)).trans (lift_eval f a b hab))

/-- The two homotopic maps of the point into the two joined points differ. -/
theorem atBit_injective : Function.Injective atBit := by
  intro b c e
  have := congrArg (fun m : point ℚ ⟶ twoPoints =>
    (m.hom.left.app (op ⦋0⦌) (groundPoint ℚ).1.1).2) e
  have hv : ∀ b, ((atBit b).hom.left.app (op ⦋0⦌) (groundPoint ℚ).1.1).2 = bit b :=
    fun b => const_app_vertex (A := (point ℚ).obj.left) (bit b) _
  exact congrArg (fun z => (nerveEquiv z).as.down) ((hv b).symm.trans (this.trans (hv c)))

/-- The path from one of two joined points to the other goes to a path with the same start and
the other point as end, not to the constant path at its start. -/
theorem mapRight_joined_point :
    ∃ z : point ℚ ⟶ Prestack.fibreProduct (atBit true) (atBit false),
      (z ≫ fibreProduct.mapRight (atBit true) (atBit false) (Category.comp_id _)) ≫
          fibreProduct.snd (atBit true) (𝟙 twoPoints) = atBit false ∧
        z ≫ fibreProduct.mapRight (atBit true) (atBit false) (Category.comp_id _) ≠
          fibreProduct.lift (𝟙 (point ℚ)) (atBit true)
            ((Category.id_comp _).trans (Category.comp_id _).symm) := by
  obtain ⟨z, ⟨-, hz, -⟩, -⟩ := existsUnique_hom (g := atBit false) (atBit true) (𝟙 (point ℚ))
    (𝟙 (point ℚ)) pathHomotopy pathHomotopy_proj
    (ι₀_pathHomotopy.trans (Category.id_comp _).symm)
    (ι₁_pathHomotopy.trans (Category.id_comp _).symm)
  have e : (z ≫ fibreProduct.mapRight (atBit true) (atBit false) (Category.comp_id _)) ≫
      fibreProduct.snd (atBit true) (𝟙 twoPoints) = atBit false := by
    rw [Category.assoc, mapRight_snd, ← Category.assoc, hz, Category.id_comp]
  refine ⟨z, e, fun he => ?_⟩
  rw [he, (lift_fst_snd _ _ _ _).2] at e
  exact Bool.noConfusion (atBit_injective e)

/-- A circle as a space: the nerve of the group of integers. -/
abbrev circleNerve : SSet.{1} := nerve (SingleObj (Multiplicative (ULift.{1} ℤ)))

/-- The only vertex of the circle. -/
abbrev circleVertex : circleNerve _⦋0⦌ :=
  ComposableArrows.mk₀ (SingleObj.star (Multiplicative (ULift.{1} ℤ)))

/-- The constant prestack with a circle as value. -/
noncomputable def constantCircle : Prestack ℚ :=
  ⟨Over.mk (pullback.fst (stdSimplex.isTerminalObj₀.from (animatedAlgebras ℚ))
      (stdSimplex.isTerminalObj₀.from circleNerve)),
    MorphismProperty.pullback_fst (P := SSet.leftHornInclusions.{1}.rlp) _ _
      (have := HigherCat.kanComplex_nerve_of_groupoid (SingleObj (Multiplicative (ULift.{1} ℤ)))
       InfinityFoundations.leftFibrations_toPoint _)⟩

/-- The base point of the circle. -/
noncomputable def basePoint : point ℚ ⟶ constantCircle :=
  ObjectProperty.homMk (Over.homMk (pullback.lift (𝟙 _) (SSet.const circleVertex)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)) (pullback.lift_fst _ _ _))

/-- The loop `n` of the circle, as an edge. -/
def loopEdge (n : ℤ) : circleNerve _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _)
    (Multiplicative.ofAdd (ULift.up.{1} n))

/-- The loop `n` as a homotopy from the base point to itself. -/
noncomputable def loopHomotopy (n : ℤ) : (point ℚ).obj.left ⊗ Δ[1] ⟶ constantCircle.obj.left :=
  pullback.lift (CartesianMonoidalCategory.fst _ _)
    (CartesianMonoidalCategory.snd _ _ ≫ yonedaEquiv.symm (loopEdge n))
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The components do not determine a map to the fibre product: over a circle every integer gives
one with the components of the diagonal, which is that of zero, and the induced map keeps them
apart. -/
theorem exists_injective_loops :
    ∃ z : ℤ → (point ℚ ⟶ Prestack.fibreProduct basePoint basePoint),
      Function.Injective z ∧
        (∀ n, z n ≫ fibreProduct.fst basePoint basePoint = 𝟙 _ ∧
          z n ≫ fibreProduct.snd basePoint basePoint = 𝟙 _) ∧
        z 0 = fibreProduct.lift (𝟙 _) (𝟙 _) rfl ∧
        Function.Injective fun n =>
          z n ≫ fibreProduct.mapRight basePoint basePoint (Category.comp_id basePoint) := by
  have hv : ∀ x y : (Δ[0] : SSet.{1}) ⟶ circleNerve, x = y := fun x y =>
    yonedaEquiv.injective (ComposableArrows.ext₀ (Subsingleton.elim (α := Unit) _ _))
  have hend : ∀ (j : Fin 2) (n : ℤ),
      SSet.const (X := (point ℚ).obj.left) (stdSimplex.obj₀Equiv.symm j) ≫
          yonedaEquiv.symm (loopEdge n) = SSet.const circleVertex := fun j n =>
    (SSet.const_comp _ _).trans
      (congrArg SSet.const (ComposableArrows.ext₀ (Subsingleton.elim (α := Unit) _ _)))
  have h₀ (n : ℤ) : SSet.ι₀ ≫ loopHomotopy n = (𝟙 _ ≫ basePoint).hom.left := by
    refine Eq.trans ?_ (congrArg (fun m : point ℚ ⟶ constantCircle => m.hom.left)
      (Category.id_comp basePoint)).symm
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (SSet.ι₀ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((SSet.ι₀_fst _).trans (pullback.lift_fst _ _ _).symm))
    · refine (Category.assoc _ _ _).trans ((congrArg (SSet.ι₀ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ?_)
      rw [← Category.assoc]
      exact (congrArg (· ≫ _) (SSet.ι₀_snd _)).trans ((hend 0 n).trans (pullback.lift_snd _ _ _).symm)
  have h₁ (n : ℤ) : SSet.ι₁ ≫ loopHomotopy n = (𝟙 _ ≫ basePoint).hom.left := by
    refine Eq.trans ?_ (congrArg (fun m : point ℚ ⟶ constantCircle => m.hom.left)
      (Category.id_comp basePoint)).symm
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (SSet.ι₁ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((SSet.ι₁_fst _).trans (pullback.lift_fst _ _ _).symm))
    · refine (Category.assoc _ _ _).trans ((congrArg (SSet.ι₁ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ?_)
      rw [← Category.assoc]
      exact (congrArg (· ≫ _) (SSet.ι₁_snd _)).trans ((hend 1 n).trans (pullback.lift_snd _ _ _).symm)
  have hp (n : ℤ) : loopHomotopy n ≫ constantCircle.obj.hom =
      CartesianMonoidalCategory.fst _ _ ≫ (point ℚ).obj.hom :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _).symm
  have hz (n : ℤ) := (existsUnique_hom (g := basePoint) basePoint (𝟙 _) (𝟙 _) (loopHomotopy n)
    (hp n) (h₀ n) (h₁ n)).exists
  choose z hz using hz
  have inj : Function.Injective loopHomotopy := fun m n e => by
    let x : (point ℚ).obj.left _⦋0⦌ := animatedAlgebras.ofAlgebra (k := ℚ) ℚ
    have e' := congrArg (fun H : (point ℚ).obj.left ⊗ Δ[1] ⟶ constantCircle.obj.left =>
      CartesianMonoidalCategory.lift (SSet.const x) (𝟙 _) ≫ H ≫ pullback.snd _ _) e
    simp only [loopHomotopy] at e'
    erw [pullback.lift_snd, pullback.lift_snd, CartesianMonoidalCategory.lift_snd_assoc,
      CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp, Category.id_comp] at e'
    have e'' := congrArg (fun w : ComposableArrows (SingleObj (Multiplicative (ULift.{1} ℤ))) 1 =>
      (⟨_, _, w.hom⟩ : Σ x y : SingleObj (Multiplicative (ULift.{1} ℤ)), x ⟶ y))
      (yonedaEquiv.symm.injective e')
    exact congrArg ULift.down (congrArg Multiplicative.toAdd
      (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj e'').2)).2))
  refine ⟨z, fun m n e => inj ?_, fun n => ⟨(hz n).1, (hz n).2.1⟩, ?_, fun m n e => inj ?_⟩
  · rw [← (hz m).2.2, e, (hz n).2.2]
  · refine lift_unique _ _ _ _ _ (hz 0).1 (hz 0).2.1 ((hz 0).2.2.trans ?_)
    refine Eq.trans ?_ (congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·)
      (congrArg (fun m : point ℚ ⟶ constantCircle => m.hom.left) (Category.id_comp basePoint))).symm
    refine pullback.hom_ext ?_ ?_
    · exact (pullback.lift_fst _ _ _).trans ((Category.comp_id _).symm.trans
        ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _).symm).trans (Category.assoc _ _ _).symm))
    · refine (pullback.lift_snd _ _ _).trans ?_
      refine Eq.trans ?_ ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _).symm).trans
        (Category.assoc _ _ _).symm)
      rw [SSet.comp_const]
      have : yonedaEquiv.symm (loopEdge 0) = SSet.const circleVertex := by
        refine yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
        exact ComposableArrows.ext₁ (Subsingleton.elim (α := Unit) _ _)
          (Subsingleton.elim (α := Unit) _ _) rfl
      rw [this, SSet.comp_const]
  · have key : ∀ j : ℤ, (z j ≫ fibreProduct.mapRight basePoint basePoint
        (Category.comp_id basePoint)).hom.left ▷ Δ[1] ≫
          InfinityCat.pathFibreProduct.homotopy basePoint.hom (𝟙 constantCircle : constantCircle ⟶ _).hom =
        loopHomotopy j := fun j =>
      (comp_whiskerRight_assoc _ _ _ _).trans
        ((congrArg (_ ≫ ·) (mapRight_eval basePoint basePoint (Category.comp_id _))).trans
          (hz j).2.2)
    exact ((key m).symm.trans (congrArg (fun w : point ℚ ⟶ Prestack.fibreProduct basePoint
      (𝟙 constantCircle) => w.hom.left ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy
        basePoint.hom (𝟙 constantCircle : constantCircle ⟶ _).hom) e)).trans (key n)

end DerivedGeometry.FibreProductMapSanity
