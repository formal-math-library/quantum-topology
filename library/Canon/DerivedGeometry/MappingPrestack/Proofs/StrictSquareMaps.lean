import Canon.Bridge.Proofs.InfinityCat.CatLimits.StrictPullback
import Canon.DerivedGeometry.MappingPrestack.Proofs.ConeMaps
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceFibration
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UnionDescent

/-!
# Maps from a point into a strict square

Let `S` be a commutative square in a simplicial category with Kan mapping objects such that the
mapping objects out of `x` go from the first corner to the fibre product of the two arms by a
weak equivalence and one arm is a Kan fibration on them.  Then maps from the square of the
coherent nerve to the arrows out of `x` are, up to weak equivalence, compatible pairs of maps
from the arms.

## Main results

* `CoherentNerve.leftAnodyne_squareCorner`: the first corner is left anodyne.
* `CoherentNerve.isWeakEquivalence_square_precomp`: the square gives a homotopy pullback.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet Limits HomotopicalAlgebra InfinityCat InfinityCat.LeftLocalization
open SSet.modelCategoryQuillen
open SSet.coneSlice (point homSpace)

noncomputable section

namespace CoherentNerve

attribute [local instance 2000] Preorder.smallCategory

/-- The first corner of the square. -/
abbrev squareCorner : (Δ[0] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (SSet.const (stdSimplex.obj₀Equiv.symm 0))

/-- The upper arm of the square: from `(1, 0)` to `(1, 1)`. -/
abbrev upperArm : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)

/-- The lower arm of the square: from `(0, 1)` to `(1, 1)`. -/
abbrev lowerArm : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1))

/-- The two arms have the same end. -/
theorem δ_zero_upperArm :
    stdSimplex.δ (0 : Fin 2) ≫ upperArm.{u} = stdSimplex.δ (0 : Fin 2) ≫ lowerArm.{u} := by
  ext d x <;> refine SSet.stdSimplex.ext _ _ fun l ↦ ?_
  · exact (by decide : ∀ a : Fin 1, (1 : Fin 2) = (0 : Fin 2).succAbove a) _
  · exact (by decide : ∀ a : Fin 1, (0 : Fin 2).succAbove a = (1 : Fin 2)) _

/-- The square deforms to its first corner. -/
theorem leftAnodyne_squareCorner : SSet.leftAnodyne squareCorner.{u} := by
  have : Mono squareCorner.{u} := stdSimplex.isTerminalObj₀.mono_from _
  refine SSet.leftAnodyne_of_deformation _ (stdSimplex.isTerminalObj₀.from _)
    (lift ((fst _ _ ▷ Δ[1]) ≫ squareMin) ((snd _ _ ▷ Δ[1]) ≫ squareMin)) (fst _ _) ?_ ?_ ?_
  · ext d x <;> refine SSet.stdSimplex.ext _ _ fun l ↦ ?_
    · exact min_eq_right (Fin.zero_le _)
    · exact min_eq_right (Fin.zero_le _)
  · ext d x <;> refine SSet.stdSimplex.ext _ _ fun l ↦ ?_
    · exact min_eq_left (Fin.le_last _)
    · exact min_eq_left (Fin.le_last _)
  · ext d x <;> refine SSet.stdSimplex.ext _ _ fun l ↦ ?_
    · exact (min_eq_left (Fin.zero_le _)).symm
    · exact (min_eq_left (Fin.zero_le _)).symm

/-- The square in the universe of the nerve. -/
def squareLift : SSet.uliftFunctor.{max u v, v}.obj ((Δ[1] : SSet.{v}) ⊗ Δ[1]) ⟶
    ((Δ[1] : SSet.{max u v}) ⊗ Δ[1] : SSet.{max u v}) :=
  lift (SSet.uliftFunctor.map (fst _ _) ≫ (Ulift.simplexIso.{max u v} ⦋1⦌).hom)
    (SSet.uliftFunctor.map (snd _ _) ≫ (Ulift.simplexIso.{max u v} ⦋1⦌).hom)

/-- The square back in the universe of the mapping objects. -/
def squareUnlift : ((Δ[1] : SSet.{max u v}) ⊗ Δ[1] : SSet.{max u v}) ⟶
    SSet.uliftFunctor.{max u v, v}.obj ((Δ[1] : SSet.{v}) ⊗ Δ[1]) where
  app d := ↾fun y ↦ ULift.up (show ((Δ[1] : SSet.{v}) ⊗ Δ[1] : SSet.{v}).obj d from
    (((Ulift.simplexIso.{max u v} ⦋1⦌).inv.app d y.1).down,
      ((Ulift.simplexIso.{max u v} ⦋1⦌).inv.app d y.2).down))
  naturality _ _ _ := rfl

/-- Unlifting is a section of lifting. -/
theorem squareUnlift_squareLift : squareUnlift.{v, u} ≫ squareLift.{v, u} = 𝟙 _ := by
  ext d x <;> rfl

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (S : Fin 2 × Fin 2 ⥤ C)

/-- A diagram in the square is a restriction of the square. -/
theorem map_squareLift_strictSquare {K : SSet.{v}} (q : K ⟶ Δ[1] ⊗ Δ[1]) :
    SSet.uliftFunctor.{max u v, v}.map q ≫ squareLift.{v, u} ≫ strictSquare S =
      squareDiagram S q :=
  rfl

variable {B B' : SSet.{max u v}} {K K' : SSet.{v}} {q : K ⟶ Δ[1] ⊗ Δ[1]}
  {e : B ⟶ SSet.uliftFunctor.{max u v, v}.obj K} {j : B ⟶ Δ[1] ⊗ Δ[1]}
  (he : e ≫ SSet.uliftFunctor.map q ≫ squareLift.{v, u} = j) (x : (SimplicialNerve C) _⦋0⦌)

/-- The maps to a corner below a shape of the square as maps from the shape to the arrows out of
the point. -/
def cornerMap (c : Fin 2 × Fin 2) (hc : IsBelow q c) :
    homSpace x (cornerVertex S c) ⟶ mapOver (j ≫ strictSquare S) (sliceEnd x) :=
  cornerCones S q x c hc ≫ coneToSlice (squareDiagram S q) x ≫
    mapOver.precomp e (by rw [← map_squareLift_strictSquare, reassoc_of% he]) (sliceEnd x)

/-- The corner maps are compatible with restriction of shapes. -/
theorem cornerMap_restrict {c : Fin 2 × Fin 2} (hc : IsBelow q c) {q' : K' ⟶ Δ[1] ⊗ Δ[1]}
    {e' : B' ⟶ SSet.uliftFunctor.{max u v, v}.obj K'} {j' : B' ⟶ Δ[1] ⊗ Δ[1]}
    (he' : e' ≫ SSet.uliftFunctor.map q' ≫ squareLift.{v, u} = j') (hc' : IsBelow q' c)
    (f : K' ⟶ K) (hf : f ≫ q = q') (F : B' ⟶ B)
    (hF : F ≫ e = e' ≫ SSet.uliftFunctor.map f) (hFj : F ≫ j = j') :
    cornerMap S he x c hc ≫
        mapOver.precomp F (by rw [reassoc_of% hFj]) (sliceEnd x) =
      cornerMap S he' x c hc' := by
  simp only [cornerMap, Category.assoc]
  rw [SSet.ArrowRetraction.precomp_comp, ← cornerCones_restrict S q x c hc f hf hc',
    Category.assoc (cornerCones S q x c hc), reassoc_of% (coneToSlice_restrict (squareDiagram S q) x
      (SSet.uliftFunctor.{max u v, v}.map f) (map_comp_squareDiagram S q f hf)),
    SSet.ArrowRetraction.precomp_comp]
  refine congrArg (cornerCones S q x c hc ≫ ·) (congrArg (coneToSlice _ x ≫ ·) ?_)
  apply precomp_congr
  exact hF

/-- A smaller corner factors through postcomposition. -/
theorem cornerMap_of_le {c c' : Fin 2 × Fin 2} (h : c ≤ c') (hc : IsBelow q c)
    (hc' : IsBelow q c') :
    cornerMap S he x c hc = whiskerCorner S x h ≫ cornerMap S he x c' hc' := by
  simp only [cornerMap]
  rw [cornerCones_of_le S q x h hc hc', Category.assoc]

/-- The corner maps are weak equivalences when the cones are and the shape is not changed. -/
theorem isWeakEquivalence_cornerMap [IsIso e] {c : Fin 2 × Fin 2} (hc : IsBelow q c)
    (h : Canon.IsWeakEquivalence (cornerCones S q x c hc)) :
    HigherCat.IsWeakEquivalence (cornerMap S he x c hc) := by
  have := isIso_coneToSlice (squareDiagram S q) x
  refine ((HigherCat.Bridge.isWeakEquivalence_iff _).1 h).comp
    (((HigherCat.Bridge.isWeakEquivalence_iff _).1
      (Canon.IsWeakEquivalence.of_isIso _)).comp ?_)
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (Canon.IsWeakEquivalence.of_isIso
      (mapOver.precompIso (asIso e)
      (show e ≫ squareDiagram S q = j ≫ strictSquare S by
        rw [← map_squareLift_strictSquare, reassoc_of% he]) (sliceEnd x)).hom)

/-- The simplices in the universe of the mapping objects. -/
abbrev shapeUnlift (n : SimplexCategory) :
    (stdSimplex.{max u v}.obj n : SSet.{max u v}) ⟶
      SSet.uliftFunctor.{max u v, v}.obj (stdSimplex.{v}.obj n) :=
  (Ulift.simplexIso.{max u v} n).inv

variable [∀ X Y : C, KanComplex (sHom X Y)]

/-- **A strict square with a weak equivalence to the fibre product gives a homotopy pullback.**
Restriction from the square to its two arms is a weak equivalence of maps into the arrows out of
`x` onto the compatible pairs. -/
theorem isWeakEquivalence_square_precomp
    (g : ((Δ[1] : SSet.{max u v}) ⊗ Δ[1] : SSet.{max u v}) ⟶ SimplicialNerve C)
    (hg : g = strictSquare S)
    (hfib : Fibration (eHomWhiskerLeft SSet (point x)
      (S.map (homOfLE (by decide : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1))))))
    {φ : sHom (point x) (S.obj (0, 0)) ⟶ pullback
      (eHomWhiskerLeft SSet (point x)
        (S.map (homOfLE (by decide : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1)))))
      (eHomWhiskerLeft SSet (point x)
        (S.map (homOfLE (by decide : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1)))))}
    (hφ₀ : φ ≫ pullback.fst _ _ = eHomWhiskerLeft SSet (point x)
      (S.map (homOfLE (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0)))))
    (hφ₁ : φ ≫ pullback.snd _ _ = eHomWhiskerLeft SSet (point x)
      (S.map (homOfLE (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1)))))
    (hφ : HigherCat.IsWeakEquivalence φ) :
    HigherCat.IsWeakEquivalence
      (pullback.lift (mapOver.precomp upperArm rfl (sliceEnd x))
        (mapOver.precomp lowerArm rfl (sliceEnd x))
        (by
          rw [SSet.ArrowRetraction.precomp_comp, SSet.ArrowRetraction.precomp_comp]
          apply precomp_congr
          exact δ_zero_upperArm) :
        mapOver g (sliceEnd x) ⟶ pullback
          (mapOver.precomp (stdSimplex.δ (0 : Fin 2))
            (rfl : stdSimplex.δ (0 : Fin 2) ≫ upperArm ≫ g = _) (sliceEnd x))
          (mapOver.precomp (stdSimplex.δ (0 : Fin 2))
            (by rw [reassoc_of% δ_zero_upperArm] :
              stdSimplex.δ (0 : Fin 2) ≫ lowerArm ≫ g = stdSimplex.δ (0 : Fin 2) ≫ upperArm ≫ g)
            (sliceEnd x))) := by
  subst hg
  have hW := leftFibrations_sliceEnd x
  have := fun {A : SSet.{max u v}} (f : A ⟶ SimplicialNerve C) ↦ hW.kanComplex_mapOver f
  have := kanComplex_homSpace x
  have := hfib
  have h₀ : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) := by decide
  have h₁ : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1) := by decide
  have : Fibration (whiskerCorner S x h₀) := @SSet.Ulift.fibration_map.{u, v} _ _ _ hfib
  have : Fibration (mapOver.precomp (stdSimplex.δ (0 : Fin 2))
      (rfl : stdSimplex.δ (0 : Fin 2) ≫ upperArm ≫ strictSquare S = _) (sliceEnd x)) :=
    hW.fibration_precomp _ rfl
  have : PreservesLimitsOfShape WalkingCospan SSet.uliftFunctor.{u, v} :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj CategoryTheory.uliftFunctor.{u, v}))
  -- the shapes and the corners below them
  have bu : IsBelow upperArm.{v} (1, 0) := fun _ _ ↦ ⟨le_rfl, Fin.zero_le _⟩
  have bl : IsBelow lowerArm.{v} (0, 1) := fun _ _ ↦ ⟨Fin.zero_le _, le_rfl⟩
  have be : IsBelow (stdSimplex.δ (0 : Fin 2) ≫ upperArm.{v}) (1, 1) := fun y l ↦ ⟨le_rfl,
    ((by decide : ∀ a : Fin 1, (1 : Fin 2) ≤ (0 : Fin 2).succAbove a) _)⟩
  have bs : IsBelow (𝟙 ((Δ[1] : SSet.{v}) ⊗ Δ[1])) (0, 0) :=
    fun _ _ ↦ ⟨Fin.zero_le _, Fin.zero_le _⟩
  have bc : IsBelow squareCorner.{v} (0, 0) := fun _ _ ↦ ⟨Fin.zero_le _, Fin.zero_le _⟩
  have eu : shapeUnlift ⦋1⦌ ≫ SSet.uliftFunctor.map upperArm ≫ squareLift.{v, u} = upperArm := by
    ext d y <;> rfl
  have el : shapeUnlift ⦋1⦌ ≫ SSet.uliftFunctor.map lowerArm ≫ squareLift.{v, u} = lowerArm := by
    ext d y <;> rfl
  have ee : shapeUnlift ⦋0⦌ ≫ SSet.uliftFunctor.map (stdSimplex.δ (0 : Fin 2) ≫ upperArm) ≫
      squareLift.{v, u} = stdSimplex.δ (0 : Fin 2) ≫ upperArm := by
    ext d y <;> rfl
  have es : squareUnlift.{v, u} ≫ SSet.uliftFunctor.map (𝟙 _) ≫ squareLift.{v, u} = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp, squareUnlift_squareLift]
  have ec : shapeUnlift ⦋0⦌ ≫ SSet.uliftFunctor.map squareCorner ≫ squareLift.{v, u} =
      squareCorner := by
    ext d y <;> rfl
  -- the maps to a corner, as maps out of the shapes
  let α := cornerMap S eu x (1, 0) bu
  let β := cornerMap S el x (0, 1) bl
  let γ : _ ⟶ mapOver (stdSimplex.δ (0 : Fin 2) ≫ upperArm ≫ strictSquare S) (sliceEnd x) :=
    cornerMap S ee x (1, 1) be ≫
      mapOver.precomp (𝟙 _) (by rw [Category.id_comp, Category.assoc]) _
  let κ : _ ⟶ mapOver (strictSquare S) (sliceEnd x) :=
    cornerMap S es x (0, 0) bs ≫ mapOver.precomp (𝟙 _) (by simp) _
  have hα : HigherCat.IsWeakEquivalence α := isWeakEquivalence_cornerMap S eu x bu
    (isWeakEquivalence_cornerCones_edge S x _ rfl bu)
  have hβ : HigherCat.IsWeakEquivalence β := isWeakEquivalence_cornerMap S el x bl
    (isWeakEquivalence_cornerCones_edge S x _ rfl bl)
  have hid : ∀ {A : SSet.{max u v}} (f f' : A ⟶ SimplicialNerve C) (h : 𝟙 A ≫ f = f'),
      HigherCat.IsWeakEquivalence (mapOver.precomp (𝟙 A) h (sliceEnd x)) := fun f f' h ↦
    (HigherCat.Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.of_isIso
      (mapOver.precompIso (Iso.refl _) h (sliceEnd x)).hom)
  have hγ : HigherCat.IsWeakEquivalence γ := (isWeakEquivalence_cornerMap S ee x be
    (isWeakEquivalence_cornerCones_point S x _ rfl be)).comp (hid _ _ _)
  have hc : κ ≫ mapOver.precomp squareCorner rfl (sliceEnd x) = cornerMap S ec x (0, 0) bc := by
    simp only [κ, Category.assoc, SSet.ArrowRetraction.precomp_comp, Category.comp_id]
    exact cornerMap_restrict S es x bs ec bc squareCorner (Category.comp_id _) squareCorner
      (by ext d y <;> rfl) (Category.comp_id _)
  have hκ : HigherCat.IsWeakEquivalence κ := HigherCat.IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_precomp_leftAnodyne (W := Over.mk (sliceEnd x)) hW squareCorner
      leftAnodyne_squareCorner rfl) (by
      show HigherCat.IsWeakEquivalence (κ ≫ mapOver.precomp squareCorner rfl (sliceEnd x))
      rw [hc]
      exact isWeakEquivalence_cornerMap S ec x bc
        (isWeakEquivalence_cornerCones_point S x _ rfl bc))
  let hP := (IsPullback.of_hasPullback
    (eHomWhiskerLeft SSet (point x) (S.map (homOfLE h₀)))
    (eHomWhiskerLeft SSet (point x) (S.map (homOfLE h₁)))).map SSet.uliftFunctor.{u, v}
  -- the arms agree at their common end
  have hγα : whiskerCorner S x h₀ ≫ γ = α ≫ mapOver.precomp (stdSimplex.δ (0 : Fin 2)) rfl _ := by
    have b : IsBelow (stdSimplex.δ (0 : Fin 2) ≫ upperArm.{v}) (1, 0) := fun z l ↦
      le_trans h₀ (be z l)
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [← cornerMap_of_le S ee x h₀ b be,
      ← cornerMap_restrict S eu x bu ee b (stdSimplex.δ 0) rfl (stdSimplex.δ 0)
        (by ext d y; rfl) rfl]
    refine (Category.assoc _ _ _).trans ?_
    rw [SSet.ArrowRetraction.precomp_comp]
    exact congrArg (α ≫ ·) (precomp_congr (Category.id_comp _) _ _)
  have hγβ : whiskerCorner S x h₁ ≫ γ = β ≫ mapOver.precomp (stdSimplex.δ (0 : Fin 2))
      (by rw [reassoc_of% δ_zero_upperArm]) _ := by
    have b : IsBelow (stdSimplex.δ (0 : Fin 2) ≫ upperArm.{v}) (0, 1) := fun z l ↦
      le_trans h₁ (be z l)
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [← cornerMap_of_le S ee x h₁ b be,
      ← cornerMap_restrict S el x bl ee b (stdSimplex.δ 0) δ_zero_upperArm.symm (stdSimplex.δ 0)
        (by ext d y; rfl) δ_zero_upperArm.symm]
    refine (Category.assoc _ _ _).trans ?_
    rw [SSet.ArrowRetraction.precomp_comp]
    exact congrArg (β ≫ ·) (precomp_congr (Category.id_comp _) _ _)
  have hfst : κ ≫ mapOver.precomp upperArm rfl (sliceEnd x) =
      whiskerCorner S x (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0)) ≫ α := by
    have b : IsBelow upperArm.{v} (0, 0) := fun _ _ ↦ ⟨Fin.zero_le _, Fin.zero_le _⟩
    rw [← cornerMap_of_le S eu x _ b bu]
    simp only [κ, Category.assoc, SSet.ArrowRetraction.precomp_comp, Category.comp_id]
    exact cornerMap_restrict S es x bs eu b upperArm (Category.comp_id _) upperArm
      (by ext d y <;> rfl) (Category.comp_id _)
  have hsnd : κ ≫ mapOver.precomp lowerArm rfl (sliceEnd x) =
      whiskerCorner S x (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1)) ≫ β := by
    have b : IsBelow lowerArm.{v} (0, 0) := fun _ _ ↦ ⟨Fin.zero_le _, Fin.zero_le _⟩
    rw [← cornerMap_of_le S el x _ b bl]
    simp only [κ, Category.assoc, SSet.ArrowRetraction.precomp_comp, Category.comp_id]
    exact cornerMap_restrict S es x bs el b lowerArm (Category.comp_id _) lowerArm
      (by ext d y <;> rfl) (Category.comp_id _)
  -- compare the two fibre products
  let T := IsPullback.of_hasPullback
    (mapOver.precomp (stdSimplex.δ (0 : Fin 2))
      (rfl : stdSimplex.δ (0 : Fin 2) ≫ upperArm ≫ strictSquare S = _) (sliceEnd x))
    (mapOver.precomp (stdSimplex.δ (0 : Fin 2))
      (by rw [reassoc_of% δ_zero_upperArm] : stdSimplex.δ (0 : Fin 2) ≫ lowerArm ≫
        strictSquare S = stdSimplex.δ (0 : Fin 2) ≫ upperArm ≫ strictSquare S) (sliceEnd x))
  let ψ := T.lift (SSet.uliftFunctor.{u, v}.map (pullback.fst _ _) ≫ α)
    (SSet.uliftFunctor.{u, v}.map (pullback.snd _ _) ≫ β)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hγα.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ γ) hP.w).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hγβ).trans
          (Category.assoc _ _ _).symm))))))
  have hψ : HigherCat.IsWeakEquivalence ψ :=
    Export.isWeakEquivalence_of_isPullback_cospan hα hβ hγ hγα hγβ hP T
      (T.lift_fst _ _ _) (T.lift_snd _ _ _)
  refine HigherCat.IsWeakEquivalence.of_comp_left hκ ?_
  have e : κ ≫ pullback.lift (mapOver.precomp upperArm rfl (sliceEnd x))
      (mapOver.precomp lowerArm rfl (sliceEnd x)) (by
        rw [SSet.ArrowRetraction.precomp_comp, SSet.ArrowRetraction.precomp_comp]
        apply precomp_congr
        exact δ_zero_upperArm) = SSet.uliftFunctor.{u, v}.map φ ≫ ψ := by
    refine T.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (κ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (hfst.trans ?_))
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (T.lift_fst _ _ _))).symm
      refine Eq.trans (congrArg (· ≫ α) ?_) (Category.assoc _ _ _)
      exact (congrArg SSet.uliftFunctor.map hφ₀.symm).trans (Functor.map_comp _ _ _)
    · refine (Category.assoc _ _ _).trans ((congrArg (κ ≫ ·) (pullback.lift_snd _ _ _)).trans
        (hsnd.trans ?_))
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (T.lift_snd _ _ _))).symm
      refine Eq.trans (congrArg (· ≫ β) ?_) (Category.assoc _ _ _)
      exact (congrArg SSet.uliftFunctor.map hφ₁.symm).trans (Functor.map_comp _ _ _)
  rw [e]
  exact ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
    ((SSet.Ulift.isWeakEquivalence_map_iff φ).2
      ((SSet.Ulift.isWeakEquivalence_iff_higherCat φ).2 hφ))).comp hψ

end CoherentNerve

end
