import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.DerivedGeometry.MappingStack
import Canon.DerivedGeometry.PrestackFibreProduct.Sanity
import Canon.InfinityCat.FibrewisePaths.Sanity
import Canon.InfinityCat.FibrewisePower.Sanity
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.Point
import Canon.Lemmas.InfinityCat.PathFibreProduct.OfPath
import Canon.Lemmas.InfinityCat.PathFibreProductComparison
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests of mapping stacks out of spaces and of loop stacks

Maps into a mapping stack are families of maps parametrised by the space.  The loop stack is the
mapping stack out of a circle made of two arcs, as in the source's description of loops as pairs
of points with two paths between them.  Out of a suspension the mapping stack is the
self-intersection of the constant maps, which gives the iterated description of the sphere
spaces; into the classifying space of a discrete group it is the stack of local systems, computed
for the circle, the torus and the spheres.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet Opposite

namespace DerivedGeometry.Prestack.MappingStackSanity

variable {k : Type u} [CommRing k]

/-- The maps into `Map(K, X)` are the maps from the product with the constant stack `K` to `X`. -/
theorem nonempty_homEquiv (K : SSet.{u + 1}) (X T : Prestack k) :
    Nonempty ((T ⟶ mappingStack K X) ≃
      {Φ : K ⊗ T.points ⟶ X.points // Φ ≫ X.proj = snd _ _ ≫ T.proj}) := by
  obtain ⟨e⟩ := InfinityCat.FibrewisePowerSanity.nonempty_homEquiv K X.obj T.obj
  exact ⟨⟨fun f => e f.hom, fun Φ => ObjectProperty.homMk (e.symm Φ),
    fun f => ObjectProperty.hom_ext _ (e.symm_apply_apply f.hom), fun Φ => e.apply_symm_apply Φ⟩⟩

/-- The mapping stack out of the empty space is the point: every prestack has exactly one map
to it, whatever the target. -/
theorem unique_map_of_empty {K : SSet.{u + 1}} (hK : IsInitial K) (X T : Prestack k) :
    Nonempty (Unique (T ⟶ mappingStack K X)) := by
  obtain ⟨h⟩ := InfinityCat.FibrewisePowerSanity.unique_map_of_empty hK X.obj T.obj
  exact ⟨⟨⟨ObjectProperty.homMk h.default⟩, fun f => ObjectProperty.hom_ext _ (h.uniq f.hom)⟩⟩

/-- The mapping stack out of a point is the prestack itself. -/
theorem nonempty_iso_of_point (X : Prestack k) :
    Nonempty (mappingStack (𝟙_ SSet.{u + 1}) X ≅ X) := by
  obtain ⟨e⟩ := InfinityCat.FibrewisePowerSanity.nonempty_iso_of_point X.obj
  exact ⟨(ObjectProperty.fullyFaithfulι _).preimageIso e⟩

/-- The singular simplicial set of an empty space, in the larger universe, is empty. -/
theorem isEmpty_singular (M : TopCat.{u}) [IsEmpty M] (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((SSet.uliftFunctor.{u + 1, u}.obj (TopCat.toSSet.obj M)).obj n) :=
  ⟨fun x => IsEmpty.false (α := M)
    (TopCat.toSSetObjEquiv M n x.down (stdSimplex.vertex 0))⟩

/-- Out of the empty topological space the mapping stack is the point. -/
theorem unique_map_of_empty_space (M : TopCat.{u}) [IsEmpty M] (X T : Prestack k) :
    Nonempty (Unique (T ⟶ mappingStackOfSpace M X)) :=
  have := isEmpty_singular M
  unique_map_of_empty (IsInitial.ofUniqueHom
    (fun Y => { app n := ↾fun x => isEmptyElim x
                naturality n m f := by ext x; exact isEmptyElim x })
    (fun Y g => by ext n x; exact isEmptyElim x)) X T

/-- Restriction along the identity is the identity. -/
theorem precomp_id (K : SSet.{u + 1}) (X : Prestack k) : mappingStack.precomp (𝟙 K) X = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply InfinityCat.fibrewisePower.hom_ext
  change K ◁ (InfinityCat.fibrewisePower.precomp (𝟙 K) X.obj).left ≫ _ = K ◁ 𝟙 _ ≫ _
  rw [InfinityCat.fibrewisePower.precomp, InfinityCat.fibrewisePower.lift_ev]
  simp

/-- The two ends of the interval. -/
def ends : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ Δ[1] :=
  coprod.desc (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (SSet.const (stdSimplex.obj₀Equiv.symm 1))

/-- A circle: two arcs glued at their ends. -/
abbrev twoArcs : SSet.{u} := pushout (ends.{u}) ends.{u}

/-- The start of a cylinder, after exchanging the factors and mapping the interval. -/
theorem ι₀_braiding (M : SSet.{u}) {C : SSet.{u}} (g : Δ[1] ⟶ C) :
    ι₀ ≫ (β_ M Δ[1]).hom ≫ g ▷ M =
      CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from M ≫
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ g) (𝟙 M) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, whiskerRight_fst, braiding_hom_fst_assoc, ι₀_snd_assoc,
      CartesianMonoidalCategory.lift_fst]
    rw [← Category.assoc (stdSimplex.isTerminalObj₀.from M), SSet.comp_const]
  · simp only [Category.assoc, whiskerRight_snd, braiding_hom_snd, ι₀_fst,
      CartesianMonoidalCategory.lift_snd]

/-- The end of a cylinder, after exchanging the factors and mapping the interval. -/
theorem ι₁_braiding (M : SSet.{u}) {C : SSet.{u}} (g : Δ[1] ⟶ C) :
    ι₁ ≫ (β_ M Δ[1]).hom ≫ g ▷ M =
      CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from M ≫
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ g) (𝟙 M) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, whiskerRight_fst, braiding_hom_fst_assoc, ι₁_snd_assoc,
      CartesianMonoidalCategory.lift_fst]
    rw [← Category.assoc (stdSimplex.isTerminalObj₀.from M), SSet.comp_const]
  · simp only [Category.assoc, whiskerRight_snd, braiding_hom_snd, ι₁_fst,
      CartesianMonoidalCategory.lift_snd]

/-- The two arcs start at one point. -/
theorem start_inl : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫
    pushout.inl ends.{u} ends.{u} = SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ pushout.inr _ _ := by
  have h := coprod.inl ≫= pushout.condition (f := ends.{u}) (g := ends.{u})
  simpa only [ends, coprod.inl_desc_assoc] using h

/-- The two arcs end at one point. -/
theorem end_inl : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫
    pushout.inl ends.{u} ends.{u} = SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ pushout.inr _ _ := by
  have h := coprod.inr ≫= pushout.condition (f := ends.{u}) (g := ends.{u})
  simpa only [ends, coprod.inr_desc_assoc] using h

/-- Maps out of the product with a circle are determined on the two arcs. -/
theorem twoArcs_hom_ext {T Y : SSet.{u}} {a b : twoArcs.{u} ⊗ T ⟶ Y}
    (h₁ : pushout.inl _ _ ▷ T ≫ a = pushout.inl _ _ ▷ T ≫ b)
    (h₂ : pushout.inr _ _ ▷ T ≫ a = pushout.inr _ _ ▷ T ≫ b) : a = b := by
  rw [← cancel_epi (β_ T twoArcs.{u}).hom]
  apply MonoidalClosed.curry_injective
  apply pushout.hom_ext
  · rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
      BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc, h₁]
  · rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
      BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc, h₂]

variable (X : Prestack k)

/-- The evaluation of loops parametrised by the circle. -/
abbrev circleEv : twoArcs.{u + 1} ⊗ (mappingStack twoArcs.{u + 1} X).points ⟶ X.points :=
  InfinityCat.fibrewisePower.ev twoArcs.{u + 1} X.obj

/-- The two paths of a loop parametrised by the circle. -/
def arc (g : (Δ[1] : SSet.{u + 1}) ⟶ twoArcs.{u + 1}) :
    Over.mk (CartesianMonoidalCategory.fst _ _ ≫ (mappingStack twoArcs.{u + 1} X).proj :
      (mappingStack twoArcs.{u + 1} X).points ⊗ Δ[1] ⟶ animatedAlgebras k) ⟶ X.obj :=
  Over.homMk ((β_ _ _).hom ≫ g ▷ _ ≫ circleEv X) (by
    change ((β_ _ _).hom ≫ g ▷ _ ≫ circleEv X) ≫ X.obj.hom = _
    rw [Category.assoc, Category.assoc]
    erw [InfinityCat.fibrewisePower.ev_hom, whiskerRight_snd_assoc, braiding_hom_snd_assoc]
    rfl)

/-- The two arcs start at one point of `X`. -/
theorem ι₀_arc : ι₀ ≫ (arc X (pushout.inl _ _)).left = ι₀ ≫ (arc X (pushout.inr _ _)).left := by
  change ι₀ ≫ (β_ _ _).hom ≫ _ ▷ _ ≫ circleEv X = ι₀ ≫ (β_ _ _).hom ≫ _ ▷ _ ≫ circleEv X
  rw [reassoc_of% ι₀_braiding, reassoc_of% ι₀_braiding, start_inl]

/-- The two arcs end at one point of `X`. -/
theorem ι₁_arc : ι₁ ≫ (arc X (pushout.inl _ _)).left = ι₁ ≫ (arc X (pushout.inr _ _)).left := by
  change ι₁ ≫ (β_ _ _).hom ≫ _ ▷ _ ≫ circleEv X = ι₁ ≫ (β_ _ _).hom ≫ _ ▷ _ ≫ circleEv X
  rw [reassoc_of% ι₁_braiding, reassoc_of% ι₁_braiding, end_inl]

/-- The product of `X` with itself over the ground ring. -/
abbrev square : Prestack k := fibreProduct (toPoint X) (toPoint X)

/-- Two maps to the product agree if they agree in both factors. -/
theorem square_hom_ext {T : SSet.{u + 1}} {a b : T ⟶ (square X).points}
    (h₁ : a ≫ (fibreProduct.fst (toPoint X) (toPoint X)).hom.left =
      b ≫ (fibreProduct.fst (toPoint X) (toPoint X)).hom.left)
    (h₂ : a ≫ (fibreProduct.snd (toPoint X) (toPoint X)).hom.left =
      b ≫ (fibreProduct.snd (toPoint X) (toPoint X)).hom.left) : a = b := by
  have hp : a ≫ (square X).proj = b ≫ (square X).proj := by
    have e := Over.w (fibreProduct.fst (toPoint X) (toPoint X)).hom
    change a ≫ (square X).obj.hom = b ≫ (square X).obj.hom
    rw [← e, reassoc_of% h₁]
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans (h₁.trans (Category.assoc _ _ _).symm)
    · exact (Category.assoc _ _ _).trans (h₂.trans (Category.assoc _ _ _).symm)
  · apply SSet.VerticalPath.hom_ext
    refine Eq.trans (Category.comp_id _).symm (Eq.trans ?_ (Category.comp_id _))
    simp only [Category.assoc]
    have e := fibreProduct.homotopy_proj (toPoint X) (toPoint X)
    exact (whisker_eq (a ▷ Δ[1]) e).trans (by
      rw [whiskerRight_fst_assoc, hp, ← whiskerRight_fst_assoc]
      exact (whisker_eq (b ▷ Δ[1]) e).symm)

/-- The family of paths in the product given by the two arcs. -/
def arcPair : (mappingStack twoArcs.{u + 1} X).points ⊗ Δ[1] ⟶ (square X).points :=
  (InfinityCat.pathFibreProduct.lift (f := (toPoint X).hom) (g := (toPoint X).hom)
    (arc X (pushout.inl _ _)) (arc X (pushout.inr _ _))
    (Over.OverMorphism.ext (by
      exact ((Category.comp_id _).symm.trans (Over.w (arc X (pushout.inl _ _) ≫
        (toPoint X).hom))).trans ((Category.comp_id _).symm.trans (Over.w
        (arc X (pushout.inr _ _) ≫ (toPoint X).hom))).symm))).left

/-- The first factor of the pair of arcs. -/
@[reassoc]
theorem arcPair_fst :
    arcPair X ≫ (fibreProduct.fst (toPoint X) (toPoint X)).hom.left =
      (arc X (pushout.inl _ _)).left := by
  change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ ≫ _ = _
  erw [Limits.pullback.lift_fst_assoc, Limits.pullback.lift_fst]

/-- The second factor of the pair of arcs. -/
@[reassoc]
theorem arcPair_snd :
    arcPair X ≫ (fibreProduct.snd (toPoint X) (toPoint X)).hom.left =
      (arc X (pushout.inr _ _)).left := by
  change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ ≫ _ = _
  erw [Limits.pullback.lift_fst_assoc, Limits.pullback.lift_snd]

/-- The diagonal has both components the identity. -/
theorem diagonal_fst :
    (diagonalOverGround X).hom.left ≫ (fibreProduct.fst (toPoint X) (toPoint X)).hom.left = 𝟙 _ ∧
      (diagonalOverGround X).hom.left ≫ (fibreProduct.snd (toPoint X) (toPoint X)).hom.left =
        𝟙 _ := by
  constructor
  · change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ ≫ _ = _
    erw [Limits.pullback.lift_fst_assoc, Limits.pullback.lift_fst]
    rfl
  · change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ ≫ _ = _
    erw [Limits.pullback.lift_fst_assoc, Limits.pullback.lift_snd]
    rfl

/-- The paths in the product lie over constant paths. -/
theorem arcPair_proj :
    arcPair X ≫ (square X).obj.hom =
      CartesianMonoidalCategory.fst _ _ ≫ (mappingStack twoArcs.{u + 1} X).proj := by
  rw [← Over.w (fibreProduct.fst (toPoint X) (toPoint X)).hom]
  exact (arcPair_fst_assoc X _).trans (Over.w (arc X (pushout.inl _ _)))

/-- From loops parametrised by the circle to loops. -/
def toLoop : mappingStack twoArcs.{u + 1} X ⟶ loopStack X :=
  ObjectProperty.homMk (Over.homMk
    (pullback.lift
      (pullback.lift (ι₀ ≫ (arc X (pushout.inl _ _)).left) (ι₁ ≫ (arc X (pushout.inl _ _)).left)
        (by
          rw [Category.assoc, Category.assoc, Over.w (arc X (pushout.inl _ _))]
          simp))
      (SSet.VerticalPath.curry _ (arcPair X) (arcPair_proj X))
      (by
        apply pullback.hom_ext
        · simp only [InfinityCat.imagesOfPair, Category.assoc]
          erw [pullback.lift_fst, pullback.lift_fst_assoc, SSet.VerticalPath.ends_fst,
            SSet.VerticalPath.comp_source, SSet.VerticalPath.whiskerRight_curry_ev]
          apply square_hom_ext
          · simp only [Category.assoc, (diagonal_fst X).1, arcPair_fst]
            exact whisker_eq _ (Category.comp_id _)
          · simp only [Category.assoc, (diagonal_fst X).2, arcPair_snd]
            exact (Category.comp_id _).trans (ι₀_arc X)
        · simp only [InfinityCat.imagesOfPair, Category.assoc]
          erw [pullback.lift_snd, pullback.lift_snd_assoc, SSet.VerticalPath.ends_snd,
            SSet.VerticalPath.comp_target, SSet.VerticalPath.whiskerRight_curry_ev]
          apply square_hom_ext
          · simp only [Category.assoc, (diagonal_fst X).1, arcPair_fst]
            exact whisker_eq _ (Category.comp_id _)
          · simp only [Category.assoc, (diagonal_fst X).2, arcPair_snd]
            exact (Category.comp_id _).trans (ι₁_arc X)))
    (by
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ _ = _
      erw [pullback.lift_fst_assoc, pullback.lift_fst_assoc]
      rw [Category.assoc]
      erw [Over.w (arc X (pushout.inl _ _))]
      exact ι₀_fst_assoc _ _))

/-- The paths of a loop. -/
abbrev loopPaths : (loopStack X).points ⊗ Δ[1] ⟶ (square X).points :=
  InfinityCat.pathFibreProduct.homotopy (diagonalOverGround X).hom (diagonalOverGround X).hom

/-- The first path of a loop. -/
abbrev path₁ : (loopStack X).points ⊗ Δ[1] ⟶ X.points :=
  loopPaths X ≫ (fibreProduct.fst (toPoint X) (toPoint X)).hom.left

/-- The second path of a loop. -/
abbrev path₂ : (loopStack X).points ⊗ Δ[1] ⟶ X.points :=
  loopPaths X ≫ (fibreProduct.snd (toPoint X) (toPoint X)).hom.left

/-- Both paths of a loop start at its first point and end at its second point. -/
theorem paths_ends :
    ι₀ ≫ path₁ X = (fibreProduct.fst _ _ : loopStack X ⟶ X).hom.left ∧
      ι₀ ≫ path₂ X = (fibreProduct.fst _ _ : loopStack X ⟶ X).hom.left ∧
      ι₁ ≫ path₁ X = (fibreProduct.snd _ _ : loopStack X ⟶ X).hom.left ∧
      ι₁ ≫ path₂ X = (fibreProduct.snd _ _ : loopStack X ⟶ X).hom.left := by
  have h₀ := InfinityCat.FibrewisePathsSanity.homotopy_zero (diagonalOverGround X).hom
    (diagonalOverGround X).hom
  have h₁ := InfinityCat.FibrewisePathsSanity.homotopy_one (diagonalOverGround X).hom
    (diagonalOverGround X).hom
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (reassoc_of% h₀) _ |>.trans ((whisker_eq _ (diagonal_fst X).1).trans (Category.comp_id _))
  · exact (reassoc_of% h₀) _ |>.trans ((whisker_eq _ (diagonal_fst X).2).trans (Category.comp_id _))
  · exact (reassoc_of% h₁) _ |>.trans ((whisker_eq _ (diagonal_fst X).1).trans (Category.comp_id _))
  · exact (reassoc_of% h₁) _ |>.trans ((whisker_eq _ (diagonal_fst X).2).trans (Category.comp_id _))

/-- The circle's family of maps given by the two paths of a loop. -/
def circleDesc : twoArcs.{u + 1} ⟶ (ihom (loopStack X).points).obj X.points :=
  pushout.desc (MonoidalClosed.curry (path₁ X)) (MonoidalClosed.curry (path₂ X)) (by
    have h : ∀ v : (Δ[1] : SSet.{u + 1}) _⦋0⦌,
        (loopStack X).points ◁ (SSet.const v : Δ[0] ⟶ Δ[1]) =
          CartesianMonoidalCategory.fst _ _ ≫
            CartesianMonoidalCategory.lift (𝟙 _) (SSet.const v) := by
      intro v
      apply CartesianMonoidalCategory.hom_ext <;> simp
    apply coprod.hom_ext
    · simp only [ends, coprod.inl_desc_assoc]
      rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left, h]
      exact congrArg MonoidalClosed.curry ((Category.assoc _ _ _).trans
        ((whisker_eq _ ((paths_ends X).1.trans (paths_ends X).2.1.symm)).trans
          (Category.assoc _ _ _).symm))
    · simp only [ends, coprod.inr_desc_assoc]
      rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left, h]
      exact congrArg MonoidalClosed.curry ((Category.assoc _ _ _).trans
        ((whisker_eq _ ((paths_ends X).2.2.1.trans (paths_ends X).2.2.2.symm)).trans
          (Category.assoc _ _ _).symm)))

/-- The circle of a loop, as a family parametrised by the circle. -/
def circleFamily : twoArcs.{u + 1} ⊗ (loopStack X).points ⟶ X.points :=
  (β_ _ _).hom ≫ MonoidalClosed.uncurry (circleDesc X)

/-- On the first arc the circle of a loop is its first path. -/
theorem inl_circleFamily :
    pushout.inl _ _ ▷ (loopStack X).points ≫ circleFamily X = (β_ _ _).hom ≫ path₁ X := by
  rw [circleFamily, BraidedCategory.braiding_naturality_left_assoc,
    ← MonoidalClosed.uncurry_natural_left]
  erw [pushout.inl_desc]
  rw [MonoidalClosed.uncurry_curry]

/-- On the second arc the circle of a loop is its second path. -/
theorem inr_circleFamily :
    pushout.inr _ _ ▷ (loopStack X).points ≫ circleFamily X = (β_ _ _).hom ≫ path₂ X := by
  rw [circleFamily, BraidedCategory.braiding_naturality_left_assoc,
    ← MonoidalClosed.uncurry_natural_left]
  erw [pushout.inr_desc]
  rw [MonoidalClosed.uncurry_curry]

/-- The paths of a loop lie over constant paths. -/
theorem paths_proj : path₁ X ≫ X.proj = CartesianMonoidalCategory.fst _ _ ≫ (loopStack X).proj ∧
    path₂ X ≫ X.proj = CartesianMonoidalCategory.fst _ _ ≫ (loopStack X).proj := by
  have h := fibreProduct.homotopy_proj (diagonalOverGround X) (diagonalOverGround X)
  constructor
  · exact (Category.assoc _ _ _).trans ((whisker_eq _ (Over.w
      (fibreProduct.fst (toPoint X) (toPoint X)).hom)).trans h)
  · exact (Category.assoc _ _ _).trans ((whisker_eq _ (Over.w
      (fibreProduct.snd (toPoint X) (toPoint X)).hom)).trans h)

/-- The circle of a loop stays over its algebra. -/
theorem circleFamily_proj :
    circleFamily X ≫ X.proj = CartesianMonoidalCategory.snd _ _ ≫ (loopStack X).proj := by
  apply twoArcs_hom_ext
  · rw [reassoc_of% inl_circleFamily, whiskerRight_snd_assoc]
    exact (whisker_eq _ ((Category.assoc _ _ _).symm.trans (paths_proj X).1)).trans
      (braiding_hom_fst_assoc _ _ _)
  · rw [reassoc_of% inr_circleFamily, whiskerRight_snd_assoc]
    exact (whisker_eq _ ((Category.assoc _ _ _).symm.trans (paths_proj X).2)).trans
      (braiding_hom_fst_assoc _ _ _)

/-- From loops to loops parametrised by the circle. -/
def ofLoop : loopStack X ⟶ mappingStack twoArcs.{u + 1} X :=
  ObjectProperty.homMk (InfinityCat.fibrewisePower.lift (circleFamily X) (circleFamily_proj X))

/-- Evaluating the circle of a loop on an arc gives the corresponding family. -/
theorem ofLoop_arc (g : (Δ[1] : SSet.{u + 1}) ⟶ twoArcs.{u + 1}) :
    (ofLoop X).hom.left ▷ Δ[1] ≫ (arc X g).left = (β_ _ _).hom ≫ g ▷ _ ≫ circleFamily X := by
  change (ofLoop X).hom.left ▷ Δ[1] ≫ (β_ _ _).hom ≫ g ▷ _ ≫ circleEv X = _
  rw [BraidedCategory.braiding_naturality_left_assoc, whisker_exchange_assoc]
  congr 2
  exact InfinityCat.fibrewisePower.lift_ev (circleFamily X) (circleFamily_proj X)

/-- The paths of the loop of a circle are its arcs. -/
theorem toLoop_paths : (toLoop X).hom.left ▷ Δ[1] ≫ loopPaths X = arcPair X := by
  change (toLoop X).hom.left ▷ Δ[1] ≫ pullback.snd _ _ ▷ Δ[1] ≫ _ = _
  refine (MonoidalCategory.comp_whiskerRight_assoc _ _ _ _).symm.trans ?_
  erw [pullback.lift_snd]
  exact SSet.VerticalPath.whiskerRight_curry_ev _ _ _

/-- The first point of the loop of a circle. -/
theorem toLoop_fst :
    (toLoop X).hom.left ≫ (fibreProduct.fst _ _ : loopStack X ⟶ X).hom.left =
      ι₀ ≫ (arc X (pushout.inl _ _)).left := by
  change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _ = _
  erw [pullback.lift_fst_assoc, pullback.lift_fst]

/-- The second point of the loop of a circle. -/
theorem toLoop_snd :
    (toLoop X).hom.left ≫ (fibreProduct.snd _ _ : loopStack X ⟶ X).hom.left =
      ι₁ ≫ (arc X (pushout.inl _ _)).left := by
  change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.snd _ _ = _
  erw [pullback.lift_fst_assoc, pullback.lift_snd]

/-- A circle is the circle of its loop. -/
theorem toLoop_ofLoop : toLoop X ≫ ofLoop X = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply InfinityCat.fibrewisePower.hom_ext
  change twoArcs.{u + 1} ◁ ((toLoop X).hom.left ≫ _) ≫ _ = twoArcs.{u + 1} ◁ (𝟙 _) ≫ _
  refine (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_comp _ _ _)).trans
    ((Category.assoc _ _ _).trans (Eq.trans ?_
      ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _)).symm))
  refine (whisker_eq _
    (InfinityCat.fibrewisePower.lift_ev (circleFamily X) (circleFamily_proj X))).trans ?_
  apply twoArcs_hom_ext
  · rw [← whisker_exchange_assoc, inl_circleFamily,
      BraidedCategory.braiding_naturality_right_assoc]
    change (β_ _ _).hom ≫ (toLoop X).hom.left ▷ _ ≫ loopPaths X ≫ _ = _
    rw [reassoc_of% toLoop_paths, arcPair_fst]
    exact (β_ _ _).inv_hom_id_assoc _ |>.trans rfl
  · rw [← whisker_exchange_assoc, inr_circleFamily,
      BraidedCategory.braiding_naturality_right_assoc]
    change (β_ _ _).hom ≫ (toLoop X).hom.left ▷ _ ≫ loopPaths X ≫ _ = _
    rw [reassoc_of% toLoop_paths, arcPair_snd]
    exact (β_ _ _).inv_hom_id_assoc _ |>.trans rfl

/-- A loop is the loop of its circle. -/
theorem ofLoop_toLoop : ofLoop X ≫ toLoop X = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  ext1
  change (ofLoop X).hom.left ≫ (toLoop X).hom.left = 𝟙 _
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · refine Eq.trans ((Category.assoc _ _ _).trans (Category.assoc _ _ _)) (Eq.trans ?_
        (congrArg (· ≫ _) (Category.id_comp _)).symm)
      refine (whisker_eq _ (toLoop_fst X)).trans ?_
      rw [← ι₀_comp_assoc, ofLoop_arc, inl_circleFamily, SymmetricCategory.symmetry_assoc,
        (paths_ends X).1]
      rfl
    · refine Eq.trans ((Category.assoc _ _ _).trans (Category.assoc _ _ _)) (Eq.trans ?_
        (congrArg (· ≫ _) (Category.id_comp _)).symm)
      refine (whisker_eq _ (toLoop_snd X)).trans ?_
      rw [← ι₁_comp_assoc, ofLoop_arc, inl_circleFamily, SymmetricCategory.symmetry_assoc,
        (paths_ends X).2.2.1]
      rfl
  · apply SSet.VerticalPath.hom_ext
    refine Eq.trans ?_ (congrArg (· ≫ _) (congrArg (· ▷ Δ[1]) (Category.id_comp _))).symm
    erw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc]
    change (ofLoop X).hom.left ▷ _ ≫ (toLoop X).hom.left ▷ _ ≫ loopPaths X = loopPaths X
    rw [toLoop_paths]
    apply square_hom_ext
    · rw [Category.assoc, arcPair_fst, ofLoop_arc, inl_circleFamily,
        SymmetricCategory.symmetry_assoc]
    · rw [Category.assoc, arcPair_snd, ofLoop_arc, inr_circleFamily,
        SymmetricCategory.symmetry_assoc]

/-- **The loop stack is the mapping stack out of the circle.** -/
theorem nonempty_iso_loopStack : Nonempty (mappingStack twoArcs.{u + 1} X ≅ loopStack X) :=
  ⟨⟨toLoop X, ofLoop X, toLoop_ofLoop X, ofLoop_toLoop X⟩⟩

/-- The base point of a circle is the start of its first arc. -/
theorem toLoop_basePoint :
    (toLoop X ≫ loopStack.basePoint X).hom.left = ι₀ ≫ (arc X (pushout.inl _ _)).left :=
  toLoop_fst X

/-- Two joined points are the two base points of a loop. -/
theorem exists_loop_off_second_point :
    ∃ (X : Prestack k) (z : point k ⟶ loopStack X),
      z ≫ loopStack.basePoint X ≠ z ≫ fibreProduct.snd _ _ := by
  let edge : (Δ[1] : SSet.{u + 1}) ⟶ nerve (Codiscrete (ULift.{u + 1} Bool)) :=
    yonedaEquiv.symm (ComposableArrows.mk₁
      (X₀ := Codiscrete.mk (ULift.up.{u + 1} false))
      (X₁ := Codiscrete.mk (ULift.up.{u + 1} true)) ⟨⟩)
  let J := PrestackFibreProductSanity.joinedPoints k
  let E : (point k).obj.left ⊗ Δ[1] ⟶ J.points :=
    Limits.pullback.lift (CartesianMonoidalCategory.fst _ _)
      (CartesianMonoidalCategory.snd _ _ ≫ edge) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let d := (diagonalOverGround J).hom
  have hG : (E ≫ d.left) ≫ (fibreProduct (toPoint J) (toPoint J)).obj.hom =
      CartesianMonoidalCategory.fst _ _ ≫ (point k).obj.hom :=
    (Category.assoc _ _ _).trans ((congrArg (E ≫ ·) (Over.w d)).trans
      ((Limits.pullback.lift_fst _ _ _).trans (Category.comp_id _).symm))
  have h₀ : SSet.ι₀ ≫ E ≫ d.left =
      (PrestackFibreProductSanity.joinedSect k false).hom.left ≫ d.left :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ d.left) (by
      apply Limits.pullback.hom_ext
      · erw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst]
        exact ι₀_fst _
      · erw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd]
        erw [ι₀_snd_assoc, SSet.const_comp]
        exact congrArg SSet.const (ComposableArrows.ext₀ rfl)))
  have h₁ : SSet.ι₁ ≫ E ≫ d.left =
      (PrestackFibreProductSanity.joinedSect k true).hom.left ≫ d.left :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ d.left) (by
      apply Limits.pullback.hom_ext
      · erw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst]
        exact ι₁_fst _
      · erw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd]
        erw [ι₁_snd_assoc, SSet.const_comp]
        exact congrArg SSet.const (ComposableArrows.ext₀ rfl)))
  refine ⟨J, ObjectProperty.homMk (InfinityCat.pathFibreProduct.ofPath (f := d) (g := d) _ _ _
    hG h₀ h₁), fun h => (PrestackFibreProductSanity.joinedSect_ne_and_exists_section (k := k)).1 ?_⟩
  refine (ObjectProperty.hom_ext _
    (InfinityCat.pathFibreProduct.ofPath_fst _ _ _ hG h₀ h₁)).symm.trans (h.trans ?_)
  exact ObjectProperty.hom_ext _ (InfinityCat.pathFibreProduct.ofPath_snd _ _ _ hG h₀ h₁)

/-- The mapping stack out of a one-point space is the prestack itself. -/
theorem nonempty_iso_of_point_space (M : TopCat.{u}) [Unique M] (X : Prestack k) :
    Nonempty (mappingStackOfSpace M X ≅ X) := by
  let S : SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}.obj (TopCat.toSSet.obj M)
  have hu : ∀ n, Subsingleton (S.obj n) := fun n => ⟨fun x y => ULift.ext _ _
    ((TopCat.toSSetObjEquiv M n).injective (ContinuousMap.ext fun _ => Subsingleton.elim _ _))⟩
  let c : 𝟙_ SSet.{u + 1} ⟶ S :=
    { app n := ↾fun _ => ULift.up ((TopCat.toSSetObjEquiv M n).symm (ContinuousMap.const _ default))
      naturality n m f := by
        refine ConcreteCategory.hom_ext _ _ fun _ => ?_
        exact (hu m).elim _ _ }
  let e : 𝟙_ SSet.{u + 1} ≅ S :=
    { hom := c
      inv := toUnit S
      hom_inv_id := toUnit_unique _ _
      inv_hom_id := by
        apply NatTrans.ext
        funext n
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        exact (hu n).elim _ _ }
  obtain ⟨i⟩ := nonempty_iso_of_point X
  have hcomp : ∀ {A B C : SSet.{u + 1}} (a : A ⟶ B) (b : B ⟶ C),
      InfinityCat.fibrewisePower.precomp b X.obj ≫ InfinityCat.fibrewisePower.precomp a X.obj =
        InfinityCat.fibrewisePower.precomp (a ≫ b) X.obj := by
    intro A B C a b
    apply InfinityCat.fibrewisePower.hom_ext
    simp only [InfinityCat.fibrewisePower.precomp, Over.comp_left,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, InfinityCat.fibrewisePower.lift_ev]
    rw [whisker_exchange_assoc, InfinityCat.fibrewisePower.lift_ev, comp_whiskerRight,
      Category.assoc]
  refine ⟨(⟨mappingStack.precomp e.hom X, mappingStack.precomp e.inv X, ?_, ?_⟩ :
    mappingStack S X ≅ mappingStack (𝟙_ _) X) ≪≫ i⟩
  · refine (ObjectProperty.hom_ext _ ?_).trans (precomp_id S X)
    exact (hcomp e.inv e.hom).trans (congrArg (InfinityCat.fibrewisePower.precomp · X.obj)
      e.inv_hom_id)
  · refine (ObjectProperty.hom_ext _ ?_).trans (precomp_id _ X)
    exact (hcomp e.hom e.inv).trans (congrArg (InfinityCat.fibrewisePower.precomp · X.obj)
      e.hom_inv_id)

/-- Two points. -/
abbrev twoPoints : SSet.{u} := Δ[0] ⨿ Δ[0]

/-- Maps out of the product with two points are determined on the two points. -/
theorem twoPoints_hom_ext {T Y : SSet.{u}} {a b : twoPoints.{u} ⊗ T ⟶ Y}
    (h₁ : coprod.inl ▷ T ≫ a = coprod.inl ▷ T ≫ b)
    (h₂ : coprod.inr ▷ T ≫ a = coprod.inr ▷ T ≫ b) : a = b := by
  rw [← cancel_epi (β_ T twoPoints.{u}).hom]
  apply MonoidalClosed.curry_injective
  apply coprod.hom_ext
  · rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
      BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc, h₁]
  · rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
      BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc, h₂]

/-- The maps into the mapping stack out of two points are the pairs of maps: it is `X ×_k X`, the
case of the sphere of dimension zero. -/
theorem nonempty_homEquiv_two_points (X T : Prestack k) :
    Nonempty ((T ⟶ mappingStack twoPoints.{u + 1} X) ≃ (T ⟶ X) × (T ⟶ X)) := by
  obtain ⟨e⟩ := nonempty_homEquiv twoPoints.{u + 1} X T
  let sec (i : (Δ[0] : SSet.{u + 1}) ⟶ twoPoints.{u + 1}) :
      T.points ⟶ twoPoints.{u + 1} ⊗ T.points :=
    CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _ ≫ i) (𝟙 _)
  have hsec : ∀ i, snd (Δ[0] : SSet.{u + 1}) T.points ≫ sec i = i ▷ T.points := by
    intro i
    apply CartesianMonoidalCategory.hom_ext
    · simp only [sec, Category.assoc, CartesianMonoidalCategory.lift_fst, whiskerRight_fst]
      rw [← Category.assoc]
      exact congrArg (· ≫ i) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · simp [sec]
  have : Epi (snd (Δ[0] : SSet.{u + 1}) T.points) :=
    (IsSplitEpi.mk' ⟨CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _),
      lift_snd _ _⟩).epi
  let desc (f g : T ⟶ X) : twoPoints.{u + 1} ⊗ T.points ⟶ X.points :=
    (β_ _ _).hom ≫ MonoidalClosed.uncurry (coprod.desc
      (MonoidalClosed.curry (CartesianMonoidalCategory.fst _ _ ≫ f.hom.left))
      (MonoidalClosed.curry (CartesianMonoidalCategory.fst _ _ ≫ g.hom.left)))
  have hl : ∀ f g, coprod.inl ▷ T.points ≫ desc f g = snd _ _ ≫ f.hom.left := by
    intro f g
    simp only [desc]
    rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left,
      coprod.inl_desc, MonoidalClosed.uncurry_curry, braiding_hom_fst_assoc]
  have hr : ∀ f g, coprod.inr ▷ T.points ≫ desc f g = snd _ _ ≫ g.hom.left := by
    intro f g
    simp only [desc]
    rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left,
      coprod.inr_desc, MonoidalClosed.uncurry_curry, braiding_hom_fst_assoc]
  refine ⟨e.trans
    { toFun Φ :=
        (ObjectProperty.homMk (Over.homMk (sec coprod.inl ≫ Φ.1) (by
          exact (Category.assoc _ _ _).trans ((whisker_eq _ Φ.2).trans
            ((lift_snd_assoc _ _ _).trans (Category.id_comp _))))),
        ObjectProperty.homMk (Over.homMk (sec coprod.inr ≫ Φ.1) (by
          exact (Category.assoc _ _ _).trans ((whisker_eq _ Φ.2).trans
            ((lift_snd_assoc _ _ _).trans (Category.id_comp _))))))
      invFun p := ⟨desc p.1 p.2, by
        apply twoPoints_hom_ext
        · rw [reassoc_of% hl, whiskerRight_snd_assoc]
          exact whisker_eq _ (Over.w p.1.hom)
        · rw [reassoc_of% hr, whiskerRight_snd_assoc]
          exact whisker_eq _ (Over.w p.2.hom)⟩
      left_inv Φ := Subtype.ext (by
        apply twoPoints_hom_ext
        · exact (hl _ _).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Φ.1) (hsec _)))
        · exact (hr _ _).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Φ.1) (hsec _))))
      right_inv p := Prod.ext
        (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (by
          change sec coprod.inl ≫ desc p.1 p.2 = p.1.hom.left
          rw [← cancel_epi (snd (Δ[0] : SSet.{u + 1}) T.points), ← Category.assoc, hsec, hl])))
        (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (by
          change sec coprod.inr ≫ desc p.1 p.2 = p.2.hom.left
          rw [← cancel_epi (snd (Δ[0] : SSet.{u + 1}) T.points), ← Category.assoc, hsec, hr]))) }⟩

/-- The constant prestack of the classifying space of a group. -/
def constantClassifying (G : Type (u + 1)) [Group G] : Prestack k :=
  ⟨Over.mk (Limits.pullback.fst (stdSimplex.isTerminalObj₀.from (animatedAlgebras k))
      (stdSimplex.isTerminalObj₀.from (nerve (SingleObj G)))),
    MorphismProperty.pullback_fst
      (P := SSet.leftHornInclusions.{u + 1}.rlp) _ _
      (have := HigherCat.kanComplex_nerve_of_groupoid (SingleObj G)
       InfinityFoundations.leftFibrations_toPoint _)⟩

/-- **A value.** For the classifying space of a group `G` the loops over an algebra are the pairs
of elements of `G`: two edges between the only point and itself. -/
theorem nonempty_loops_classifying (G : Type (u + 1)) [Group G]
    (A : (animatedAlgebras k) _⦋0⦌) :
    Nonempty (((Over.mk (SSet.const A : Δ[0] ⟶ animatedAlgebras k)) ⟶
      (loopStack (constantClassifying G : Prestack k)).obj) ≃ G × G) := by
  let X : Prestack k := constantClassifying G
  let T : Over (animatedAlgebras k) := Over.mk (SSet.const A : Δ[0] ⟶ _)
  obtain ⟨i⟩ := nonempty_iso_loopStack X
  obtain ⟨e⟩ := InfinityCat.FibrewisePowerSanity.nonempty_homEquiv twoArcs.{u + 1} X.obj T
  let i' : (loopStack X).obj ≅ (mappingStack twoArcs.{u + 1} X).obj :=
    ((ObjectProperty.ι _).mapIso i).symm
  let e₁ : (T ⟶ (loopStack X).obj) ≃ (T ⟶ (mappingStack twoArcs.{u + 1} X).obj) :=
    (Iso.refl T).homCongr i'
  let π : X.points ⟶ nerve (SingleObj G) :=
    pullback.snd (stdSimplex.isTerminalObj₀.from (animatedAlgebras k))
      (stdSimplex.isTerminalObj₀.from (nerve (SingleObj G)))
  let sec : twoArcs.{u + 1} ⟶ twoArcs.{u + 1} ⊗ T.left :=
    CartesianMonoidalCategory.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  have hfs : fst twoArcs.{u + 1} T.left ≫ sec = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [sec]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let e₂ : {Φ : twoArcs.{u + 1} ⊗ T.left ⟶ X.points // Φ ≫ X.obj.hom = snd _ _ ≫ T.hom} ≃
      (twoArcs.{u + 1} ⟶ nerve (SingleObj G)) :=
    { toFun Φ := sec ≫ Φ.1 ≫ π
      invFun d := ⟨pullback.lift (snd _ _ ≫ T.hom) (fst _ _ ≫ d)
        (stdSimplex.isTerminalObj₀.hom_ext _ _), pullback.lift_fst _ _ _⟩
      left_inv Φ := Subtype.ext (by
        apply pullback.hom_ext
        · exact (pullback.lift_fst _ _ _).trans Φ.2.symm
        · exact (pullback.lift_snd _ _ _).trans
            ((reassoc_of% hfs) (Φ.1 ≫ π)))
      right_inv d := (whisker_eq sec (pullback.lift_snd _ _ _)).trans
        ((lift_fst_assoc _ _ _).trans (Category.id_comp _)) }
  let edge : G → ((Δ[1] : SSet.{u + 1}) ⟶ nerve (SingleObj G)) := fun g =>
    yonedaEquiv.symm (ComposableArrows.mk₁ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _) g)
  let element : ((Δ[1] : SSet.{u + 1}) ⟶ nerve (SingleObj G)) → G := fun x =>
    (yonedaEquiv x : ComposableArrows (SingleObj G) 1).map' 0 1
  have he : ∀ g, element (edge g) = g := fun g => by
    simp only [element, edge]
    rfl
  have hinj : Function.Injective element := fun x y h => by
    apply yonedaEquiv.injective
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine h.trans ?_
    simp
    rfl
  have hpt : ∀ x y : (Δ[0] : SSet.{u + 1}) ⟶ nerve (SingleObj G), x = y := fun x y =>
    yonedaEquiv.injective (ComposableArrows.ext₀ rfl)
  let e₃ : (twoArcs.{u + 1} ⟶ nerve (SingleObj G)) ≃ G × G :=
    { toFun d := (element (pushout.inl _ _ ≫ d), element (pushout.inr _ _ ≫ d))
      invFun p := pushout.desc (edge p.1) (edge p.2) (by apply coprod.hom_ext <;> exact hpt _ _)
      left_inv d := by
        apply pushout.hom_ext
        · exact (pushout.inl_desc _ _ _).trans (hinj (he _))
        · exact (pushout.inr_desc _ _ _).trans (hinj (he _))
      right_inv p := Prod.ext
        ((congrArg element (pushout.inl_desc _ _ _)).trans (he _))
        ((congrArg element (pushout.inr_desc _ _ _)).trans (he _)) }
  exact ⟨e₁.trans (e.trans (e₂.trans e₃))⟩

/-- The constant prestack with two points. -/
def constantBool : Prestack k :=
  ⟨Over.mk (Limits.pullback.fst (stdSimplex.isTerminalObj₀.from (animatedAlgebras k))
      (stdSimplex.isTerminalObj₀.from (nerve (Discrete (ULift.{u + 1} Bool))))),
    MorphismProperty.pullback_fst
      (P := SSet.leftHornInclusions.{u + 1}.rlp) _ _
      (letI : Groupoid.{u + 1} (Discrete (ULift.{u + 1} Bool)) := Groupoid.ofIsGroupoid
       have := HigherCat.kanComplex_nerve_of_groupoid (Discrete (ULift.{u + 1} Bool))
       InfinityFoundations.leftFibrations_toPoint _)⟩

/-- Two maps into a discrete nerve that agree on vertices are equal. -/
theorem discrete_hom_ext {S : SSet.{u}} {α : Type u} {F G : S ⟶ nerve (Discrete α)}
    (h : ∀ x : S _⦋0⦌, (F.app _ x).obj 0 = (G.app _ x).obj 0) : F = G := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine CategoryTheory.Functor.ext (fun i => ?_) (fun _ _ _ => Subsingleton.elim _ _)
  have := h (S.map (SimplexCategory.const ⦋0⦌ n.unop i).op x)
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at this
  exact this

/-- A map to a discrete nerve takes the same value at the two ends of an edge. -/
theorem discrete_edge {α : Type u} {S : SSet.{u}} (F : S ⟶ nerve (Discrete α))
    (e : S _⦋1⦌) : (F.app _ (S.δ 1 e)).obj 0 = (F.app _ (S.δ 0 e)).obj 0 := by
  rw [SSet.δ_naturality_apply, SSet.δ_naturality_apply]
  exact Discrete.ext (Discrete.eq_of_hom
    (CategoryTheory.ComposableArrows.map' (F.app _ e : ComposableArrows (Discrete α) 1) 0 1))

/-- **The topology of the space counts.** A map from the interval to two points is constant, so
there are at most two such maps over one algebra. -/
theorem interval_to_two_points (A : (animatedAlgebras k) _⦋0⦌)
    (f g h : (Over.mk (SSet.const A : Δ[0] ⟶ animatedAlgebras k)) ⟶
      (mappingStackOfSpace TopCat.I.{u} (constantBool : Prestack k)).obj) :
    f = g ∨ g = h ∨ f = h := by
  let X : Prestack k := constantBool
  let T : Over (animatedAlgebras k) := Over.mk (SSet.const A : Δ[0] ⟶ _)
  let S : SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}.obj (TopCat.toSSet.obj TopCat.I.{u})
  obtain ⟨e⟩ := InfinityCat.FibrewisePowerSanity.nonempty_homEquiv S X.obj T
  let π : X.points ⟶ nerve (Discrete (ULift.{u + 1} Bool)) :=
    pullback.snd (stdSimplex.isTerminalObj₀.from (animatedAlgebras k))
      (stdSimplex.isTerminalObj₀.from (nerve (Discrete (ULift.{u + 1} Bool))))
  let pt : TopCat.I.{u} → S _⦋0⦌ := fun x => ULift.up (TopCat.toSSetObj₀Equiv.symm x)
  let sec : S ⟶ S ⊗ T.left :=
    CartesianMonoidalCategory.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  have hfs : fst S T.left ≫ sec = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [sec]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let value : (T ⟶ (mappingStackOfSpace TopCat.I.{u} X).obj) → Bool := fun m =>
    (((sec ≫ (e m).1 ≫ π).app _ (pt 0)).obj 0).as.down
  have hinj : Function.Injective value := by
    intro m m' hm
    apply e.injective
    apply Subtype.ext
    apply pullback.hom_ext
    · exact (e m).2.trans (e m').2.symm
    · suffices key : sec ≫ (e m).1 ≫ π = sec ≫ (e m').1 ≫ π from
        ((reassoc_of% hfs) _).symm.trans ((whisker_eq _ key).trans ((reassoc_of% hfs) _))
      apply discrete_hom_ext
      intro x
      obtain ⟨y, rfl⟩ : ∃ y, pt y = x :=
        ⟨TopCat.toSSetObj₀Equiv x.down, ULift.ext _ _ (Equiv.symm_apply_apply _ _)⟩
      let scale : TopCat.I.{u} ⟶ TopCat.I.{u} := TopCat.ofHom
        ⟨fun t => ULift.up (t.down * y.down), continuous_uliftUp.comp
          (by fun_prop)⟩
      let edge : S _⦋1⦌ := ULift.up ((TopCat.toSSet.map scale).app _
        (yonedaEquiv SSet.stdSimplex.toSSetObjI))
      have h₁ : S.δ 1 edge = pt 0 := by
        apply ULift.ext
        change (TopCat.toSSet.obj _).δ 1 ((TopCat.toSSet.map scale).app _ _) = _
        rw [← SSet.δ_naturality_apply, InfinityCat.δ_one_yonedaEquiv]
        erw [SSet.stdSimplex.toSSetObj_app_const_zero]
        apply TopCat.toSSetObj₀Equiv.injective
        rw [Equiv.apply_symm_apply]
        exact ULift.ext _ _ (zero_mul y.down)
      have h₀ : S.δ 0 edge = pt y := by
        apply ULift.ext
        change (TopCat.toSSet.obj _).δ 0 ((TopCat.toSSet.map scale).app _ _) = _
        rw [← SSet.δ_naturality_apply, InfinityCat.δ_zero_yonedaEquiv]
        erw [SSet.stdSimplex.toSSetObj_app_const_one]
        apply TopCat.toSSetObj₀Equiv.injective
        rw [Equiv.apply_symm_apply]
        exact ULift.ext _ _ (one_mul y.down)
      have a := discrete_edge (sec ≫ (e m).1 ≫ π) edge
      have b := discrete_edge (sec ≫ (e m').1 ≫ π) edge
      rw [h₁, h₀] at a b
      exact a.symm.trans ((Discrete.ext (ULift.ext _ _ hm)).trans b)
  cases hf : value f <;> cases hg : value g <;> cases hh : value h <;>
    first
      | exact Or.inl (hinj (hf.trans hg.symm))
      | exact Or.inr (Or.inl (hinj (hg.trans hh.symm)))
      | exact Or.inr (Or.inr (hinj (hf.trans hh.symm)))

section Suspension

/-- The two ends of the cylinder on a space. -/
def caps (K : SSet.{u}) : K ⨿ K ⟶ K ⊗ Δ[1] := coprod.desc ι₀ ι₁

/-- The collapse of the two ends to two poles. -/
def poles (K : SSet.{u}) : K ⨿ K ⟶ (Δ[0] : SSet.{u}) ⨿ Δ[0] :=
  coprod.map (stdSimplex.isTerminalObj₀.from K) (stdSimplex.isTerminalObj₀.from K)

/-- The suspension of `K`: the cylinder with each end collapsed to a pole.  It is two cones, that is
two cells, glued along `K`. -/
abbrev susp (K : SSet.{u}) : SSet.{u} := pushout (caps K) (poles K)

/-- The spheres: two points, and their iterated suspensions. -/
def sphere (n : ℕ) : SSet.{u} :=
  Nat.rec twoPoints (fun _ S => susp S) n

variable (K : SSet.{u})

/-- The first pole. -/
abbrev south : (Δ[0] : SSet.{u}) ⟶ susp K := coprod.inl ≫ pushout.inr _ _

/-- The second pole. -/
abbrev north : (Δ[0] : SSet.{u}) ⟶ susp K := coprod.inr ≫ pushout.inr _ _

/-- The cylinder starts at the first pole. -/
theorem ι₀_cyl :
    ι₀ ≫ pushout.inl (caps K) (poles K) = stdSimplex.isTerminalObj₀.from K ≫ south K := by
  have h := coprod.inl ≫= pushout.condition (f := caps K) (g := poles K)
  exact (coprod.inl_desc_assoc _ _ _).symm.trans (h.trans (coprod.inl_map_assoc _ _ _))

/-- The cylinder ends at the second pole. -/
theorem ι₁_cyl :
    ι₁ ≫ pushout.inl (caps K) (poles K) = stdSimplex.isTerminalObj₀.from K ≫ north K := by
  have h := coprod.inr ≫= pushout.condition (f := caps K) (g := poles K)
  exact (coprod.inr_desc_assoc _ _ _).symm.trans (h.trans (coprod.inr_map_assoc _ _ _))

/-- Maps out of the product with a suspension are determined on the cylinder and on the poles. -/
theorem susp_hom_ext {T Y : SSet.{u}} {a b : susp K ⊗ T ⟶ Y}
    (h : pushout.inl _ _ ▷ T ≫ a = pushout.inl _ _ ▷ T ≫ b)
    (hs : south K ▷ T ≫ a = south K ▷ T ≫ b) (hn : north K ▷ T ≫ a = north K ▷ T ≫ b) : a = b := by
  rw [← cancel_epi (β_ T (susp K)).hom]
  apply MonoidalClosed.curry_injective
  apply pushout.hom_ext
  · rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
      BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc, h]
  · apply coprod.hom_ext
    · rw [← Category.assoc, ← Category.assoc, ← MonoidalClosed.curry_natural_left,
        ← MonoidalClosed.curry_natural_left, BraidedCategory.braiding_naturality_right_assoc,
        BraidedCategory.braiding_naturality_right_assoc, hs]
    · rw [← Category.assoc, ← Category.assoc, ← MonoidalClosed.curry_natural_left,
        ← MonoidalClosed.curry_natural_left, BraidedCategory.braiding_naturality_right_assoc,
        BraidedCategory.braiding_naturality_right_assoc, hn]

variable {B : SSet.{u}} (X : Over B)

open InfinityCat in
/-- Maps to a power are determined by their evaluations and their composites to the base. -/
theorem power_ext {L Z : SSet.{u}} {z z' : Z ⟶ (fibrewisePower L X).left}
    (h : z ≫ (fibrewisePower L X).hom = z' ≫ (fibrewisePower L X).hom)
    (he : L ◁ z ≫ fibrewisePower.ev L X = L ◁ z' ≫ fibrewisePower.ev L X) : z = z' :=
  congrArg CommaMorphism.left (fibrewisePower.hom_ext
    (f := (Over.homMk z rfl : Over.mk (z ≫ (fibrewisePower L X).hom) ⟶ _))
    (g := Over.homMk z' h.symm) he)

/-- Evaluation of a power at a point of the exponent. -/
def evalAt {L : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ L) : InfinityCat.fibrewisePower L X ⟶ X :=
  Over.homMk (lift (stdSimplex.isTerminalObj₀.from _ ≫ v) (𝟙 _) ≫
    InfinityCat.fibrewisePower.ev L X) (by
      rw [Category.assoc, InfinityCat.fibrewisePower.ev_hom, lift_snd_assoc, Category.id_comp])

/-- Evaluation at a point, after a restriction. -/
theorem snd_evalAt {L Z : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ L) (g : Z ⟶ Δ[0]) :
    snd Z (InfinityCat.fibrewisePower L X).left ≫ (evalAt X v).left =
      (g ≫ v) ▷ _ ≫ InfinityCat.fibrewisePower.ev L X := by
  change snd _ _ ≫ lift _ _ ≫ _ = _
  rw [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, whiskerRight_fst]
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ v) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · simp

/-- The constant maps. -/
abbrev constants : X ⟶ InfinityCat.fibrewisePower K X := InfinityCat.fibrewisePower.const K X

/-- The constant maps are evaluated to their value. -/
theorem constants_ev :
    K ◁ (constants K X).left ≫ InfinityCat.fibrewisePower.ev K X = snd _ _ :=
  InfinityCat.fibrewisePower.lift_ev _ _

/-- The order of the factors used for the cylinder. -/
abbrev toCyl (P : SSet.{u}) : K ⊗ (P ⊗ Δ[1]) ⟶ (K ⊗ Δ[1]) ⊗ P :=
  lift (lift (fst _ _) (snd _ _ ≫ snd _ _)) (snd _ _ ≫ fst _ _)

/-- The order of the factors used for paths. -/
abbrev ofCyl (P : SSet.{u}) : (K ⊗ Δ[1]) ⊗ P ⟶ K ⊗ (P ⊗ Δ[1]) :=
  lift (fst _ _ ≫ fst _ _) (lift (snd _ _) (fst _ _ ≫ snd _ _))

/-- The path of a map out of a suspension, between its values at the poles. -/
def cylPath : (InfinityCat.fibrewisePower (susp K) X).left ⊗ Δ[1] ⟶
    (InfinityCat.fibrewisePower K X).left :=
  (InfinityCat.fibrewisePower.lift (K := K) (X := X)
    (T := Over.mk (fst (InfinityCat.fibrewisePower (susp K) X).left Δ[1] ≫
      (InfinityCat.fibrewisePower (susp K) X).hom))
    (toCyl K _ ≫ pushout.inl _ _ ▷ _ ≫ InfinityCat.fibrewisePower.ev (susp K) X) (by
      rw [Category.assoc, Category.assoc, InfinityCat.fibrewisePower.ev_hom,
        whiskerRight_snd_assoc, lift_snd_assoc, Category.assoc]
      rfl)).left

/-- The path lies over constant paths. -/
theorem cylPath_hom : cylPath K X ≫ (InfinityCat.fibrewisePower K X).hom =
    fst _ _ ≫ (InfinityCat.fibrewisePower (susp K) X).hom :=
  Over.w _

/-- The values of the path. -/
theorem cylPath_ev : K ◁ cylPath K X ≫ InfinityCat.fibrewisePower.ev K X =
    toCyl K _ ≫ pushout.inl _ _ ▷ _ ≫ InfinityCat.fibrewisePower.ev (susp K) X :=
  InfinityCat.fibrewisePower.lift_ev _ _

/-- From maps out of a suspension to pairs of points with a path between their constant maps. -/
def toPaths : InfinityCat.fibrewisePower (susp K) X ⟶
    InfinityCat.pathFibreProduct (constants K X) (constants K X) :=
  InfinityCat.pathFibreProduct.ofPath (evalAt X (south K)) (evalAt X (north K)) (cylPath K X)
    (cylPath_hom K X)
    (by
      refine power_ext X ?_ ?_
      · rw [Category.assoc, cylPath_hom, ι₀_fst_assoc, Category.assoc, Over.w, Over.w]
      · rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          Category.assoc, cylPath_ev, constants_ev, whiskerLeft_snd,
          snd_evalAt X (south K) (stdSimplex.isTerminalObj₀.from K), ← ι₀_cyl, comp_whiskerRight,
          Category.assoc, ← Category.assoc]
        congr 1)
    (by
      refine power_ext X ?_ ?_
      · rw [Category.assoc, cylPath_hom, ι₁_fst_assoc, Category.assoc, Over.w, Over.w]
      · rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          Category.assoc, cylPath_ev, constants_ev, whiskerLeft_snd,
          snd_evalAt X (north K) (stdSimplex.isTerminalObj₀.from K), ← ι₁_cyl, comp_whiskerRight,
          Category.assoc, ← Category.assoc]
        congr 1)

/-- The pairs of points with a path between their constant maps. -/
abbrev Paths : Over B := InfinityCat.pathFibreProduct (constants K X) (constants K X)

/-- The map out of the cylinder given by a path of maps. -/
abbrev cylFamily : (K ⊗ Δ[1]) ⊗ (Paths K X).left ⟶ X.left :=
  ofCyl K _ ≫ K ◁ InfinityCat.pathFibreProduct.homotopy (constants K X) (constants K X) ≫
    InfinityCat.fibrewisePower.ev K X

/-- At its start the cylinder is constant at the first point. -/
theorem ι₀_cylFamily : ι₀ ▷ _ ≫ cylFamily K X =
    snd _ _ ≫ (InfinityCat.pathFibreProduct.fst (constants K X) (constants K X)).left := by
  have : ι₀ ▷ (Paths K X).left ≫ ofCyl K _ = K ◁ ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [cylFamily, reassoc_of% this, ← whiskerLeft_comp_assoc,
    InfinityCat.pathFibreProduct.ι₀_homotopy, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    constants_ev, whiskerLeft_snd]

/-- At its end the cylinder is constant at the second point. -/
theorem ι₁_cylFamily : ι₁ ▷ _ ≫ cylFamily K X =
    snd _ _ ≫ (InfinityCat.pathFibreProduct.snd (constants K X) (constants K X)).left := by
  have : ι₁ ▷ (Paths K X).left ≫ ofCyl K _ = K ◁ ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [cylFamily, reassoc_of% this, ← whiskerLeft_comp_assoc,
    InfinityCat.pathFibreProduct.ι₁_homotopy, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    constants_ev, whiskerLeft_snd]

/-- The map out of the suspension given by two points and a path between their constant maps. -/
def suspDesc : susp K ⟶ (ihom (Paths K X).left).obj X.left :=
  pushout.desc (MonoidalClosed.curry ((β_ _ _).hom ≫ cylFamily K X))
    (coprod.desc
      (MonoidalClosed.curry
        (fst _ _ ≫ (InfinityCat.pathFibreProduct.fst (constants K X) (constants K X)).left))
      (MonoidalClosed.curry
        (fst _ _ ≫ (InfinityCat.pathFibreProduct.snd (constants K X) (constants K X)).left)))
    (by
      apply coprod.hom_ext
      · simp only [caps, poles, coprod.inl_desc_assoc, coprod.inl_map_assoc, coprod.inl_desc]
        rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
          BraidedCategory.braiding_naturality_right_assoc, ι₀_cylFamily]
        simp
      · simp only [caps, poles, coprod.inr_desc_assoc, coprod.inr_map_assoc, coprod.inr_desc]
        rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
          BraidedCategory.braiding_naturality_right_assoc, ι₁_cylFamily]
        simp)

/-- The family parametrised by the suspension. -/
def suspFamily : susp K ⊗ (Paths K X).left ⟶ X.left :=
  (β_ _ _).hom ≫ MonoidalClosed.uncurry (suspDesc K X)

/-- The family on the cylinder. -/
theorem inl_suspFamily :
    pushout.inl _ _ ▷ _ ≫ suspFamily K X = cylFamily K X := by
  rw [suspFamily, BraidedCategory.braiding_naturality_left_assoc,
    ← MonoidalClosed.uncurry_natural_left]
  erw [pushout.inl_desc]
  rw [MonoidalClosed.uncurry_curry, SymmetricCategory.symmetry_assoc]

/-- The family at the first pole. -/
theorem south_suspFamily : south K ▷ _ ≫ suspFamily K X =
    snd _ _ ≫ (InfinityCat.pathFibreProduct.fst (constants K X) (constants K X)).left := by
  rw [suspFamily, BraidedCategory.braiding_naturality_left_assoc,
    ← MonoidalClosed.uncurry_natural_left, south, Category.assoc]
  erw [pushout.inr_desc]
  rw [coprod.inl_desc, MonoidalClosed.uncurry_curry, braiding_hom_fst_assoc]

/-- The family at the second pole. -/
theorem north_suspFamily : north K ▷ _ ≫ suspFamily K X =
    snd _ _ ≫ (InfinityCat.pathFibreProduct.snd (constants K X) (constants K X)).left := by
  rw [suspFamily, BraidedCategory.braiding_naturality_left_assoc,
    ← MonoidalClosed.uncurry_natural_left, north, Category.assoc]
  erw [pushout.inr_desc]
  rw [coprod.inr_desc, MonoidalClosed.uncurry_curry, braiding_hom_fst_assoc]

/-- The family stays over the base. -/
theorem suspFamily_hom : suspFamily K X ≫ X.hom = snd _ _ ≫ (Paths K X).hom := by
  apply susp_hom_ext
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.hom) (inl_suspFamily K X)).trans ?_)
    rw [whiskerRight_snd_assoc]
    refine (Category.assoc _ _ _).trans ((whisker_eq _ ((Category.assoc _ _ _).trans
      (whisker_eq _ (InfinityCat.fibrewisePower.ev_hom K X)))).trans ?_)
    rw [whiskerLeft_snd_assoc, lift_snd_assoc, InfinityCat.pathFibreProduct.homotopy_hom,
      lift_fst_assoc]
  · rw [reassoc_of% south_suspFamily, whiskerRight_snd_assoc]
    exact congrArg (snd _ _ ≫ ·) (Over.w _)
  · rw [reassoc_of% north_suspFamily, whiskerRight_snd_assoc]
    exact congrArg (snd _ _ ≫ ·) (Over.w _)

/-- From pairs of points with a path between their constant maps to maps out of a suspension. -/
def ofPaths : Paths K X ⟶ InfinityCat.fibrewisePower (susp K) X :=
  InfinityCat.fibrewisePower.lift (suspFamily K X) (suspFamily_hom K X)

/-- The values of the map out of a suspension. -/
theorem ofPaths_ev : susp K ◁ (ofPaths K X).left ≫ InfinityCat.fibrewisePower.ev (susp K) X =
    suspFamily K X :=
  InfinityCat.fibrewisePower.lift_ev _ _

/-- Maps out of a suspension are the pairs of points with a path between their constant maps. -/
def suspIso : InfinityCat.fibrewisePower (susp K) X ≅ Paths K X where
  hom := toPaths K X
  inv := ofPaths K X
  hom_inv_id := by
    apply InfinityCat.fibrewisePower.hom_ext
    rw [Over.comp_left, MonoidalCategory.whiskerLeft_comp, Category.assoc, ofPaths_ev]
    change _ = susp K ◁ 𝟙 _ ≫ _
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
    apply susp_hom_ext
    · rw [← whisker_exchange_assoc, inl_suspFamily, cylFamily]
      have : (K ⊗ Δ[1]) ◁ (toPaths K X).left ≫ ofCyl K _ =
          ofCyl K _ ≫ K ◁ (toPaths K X).left ▷ Δ[1] := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [reassoc_of% this, ← whiskerLeft_comp_assoc, toPaths,
        InfinityCat.pathFibreProduct.ofPath_homotopy, cylPath_ev, ← Category.assoc]
      have e : ofCyl K (InfinityCat.fibrewisePower (susp K) X).left ≫ toCyl K _ = 𝟙 _ := by
        apply CartesianMonoidalCategory.hom_ext
        · apply CartesianMonoidalCategory.hom_ext <;> simp
        · simp
      erw [e, Category.id_comp]
    · rw [← whisker_exchange_assoc, south_suspFamily, whiskerLeft_snd_assoc, ← Over.comp_left,
        toPaths, InfinityCat.pathFibreProduct.ofPath_fst,
        snd_evalAt X (south K) (𝟙 _), Category.id_comp]
    · rw [← whisker_exchange_assoc, north_suspFamily, whiskerLeft_snd_assoc, ← Over.comp_left,
        toPaths, InfinityCat.pathFibreProduct.ofPath_snd,
        snd_evalAt X (north K) (𝟙 _), Category.id_comp]
  inv_hom_id := by
    ext1
    refine InfinityCat.pathFibreProduct.hom_ext (f := constants K X) (g := constants K X) ?_ ?_ ?_
    · rw [Over.comp_left, Category.assoc, ← Over.comp_left, toPaths,
        InfinityCat.pathFibreProduct.ofPath_fst, Over.id_left, Category.id_comp]
      change _ ≫ lift _ _ ≫ _ = _
      have : (ofPaths K X).left ≫ lift (stdSimplex.isTerminalObj₀.from _ ≫ south K) (𝟙 _) =
          lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ south K ▷ _ ≫
            susp K ◁ (ofPaths K X).left := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst, whiskerLeft_fst, whiskerRight_fst, lift_fst_assoc]
          rw [← Category.assoc]
          exact congrArg (· ≫ south K) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        · simp
      rw [reassoc_of% this, ofPaths_ev, south_suspFamily, lift_snd_assoc, Category.id_comp]
    · rw [Over.comp_left, Category.assoc, ← Over.comp_left, toPaths,
        InfinityCat.pathFibreProduct.ofPath_snd, Over.id_left, Category.id_comp]
      change _ ≫ lift _ _ ≫ _ = _
      have : (ofPaths K X).left ≫ lift (stdSimplex.isTerminalObj₀.from _ ≫ north K) (𝟙 _) =
          lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ north K ▷ _ ≫
            susp K ◁ (ofPaths K X).left := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst, whiskerLeft_fst, whiskerRight_fst, lift_fst_assoc]
          rw [← Category.assoc]
          exact congrArg (· ≫ north K) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        · simp
      rw [reassoc_of% this, ofPaths_ev, north_suspFamily, lift_snd_assoc, Category.id_comp]
    · rw [Over.comp_left, comp_whiskerRight_assoc, toPaths,
        InfinityCat.pathFibreProduct.ofPath_homotopy, Over.id_left, MonoidalCategory.id_whiskerRight,
        Category.id_comp]
      refine power_ext X ?_ ?_
      · rw [Category.assoc, cylPath_hom, whiskerRight_fst_assoc, Over.w,
          InfinityCat.pathFibreProduct.homotopy_hom]
      · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, cylPath_ev]
        have : K ◁ (ofPaths K X).left ▷ Δ[1] ≫ toCyl K _ =
            toCyl K _ ≫ (K ⊗ Δ[1]) ◁ (ofPaths K X).left := by
          apply CartesianMonoidalCategory.hom_ext
          · apply CartesianMonoidalCategory.hom_ext <;> simp
          · simp
        rw [reassoc_of% this, whisker_exchange_assoc, ofPaths_ev, inl_suspFamily]
        have e : toCyl K (Paths K X).left ≫ ofCyl K _ = 𝟙 _ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [cylFamily, reassoc_of% e]

end Suspension

/-- The inclusion of `X` into its mapping stack as the constant maps. -/
abbrev constantMaps (K : SSet.{u + 1}) (X : Prestack k) : X ⟶ mappingStack K X :=
  ObjectProperty.homMk (InfinityCat.fibrewisePower.const K X.obj)

/-- **Two cells glued along `K`.** The mapping stack out of a suspension is the self-intersection
of the constant maps to the mapping stack out of `K`. -/
theorem nonempty_iso_susp (K : SSet.{u + 1}) (X : Prestack k) :
    Nonempty (mappingStack (susp K) X ≅
      fibreProduct (constantMaps K X) (constantMaps K X)) :=
  ⟨(ObjectProperty.fullyFaithfulι _).preimageIso (suspIso K X.obj)⟩

/-- **The iterated description of the sphere spaces**: the mapping stack out of the sphere is the
self-intersection of the constant maps to the mapping stack out of the sphere of one dimension
less. -/
theorem nonempty_iso_sphere (n : ℕ) (X : Prestack k) :
    Nonempty (mappingStack (sphere.{u + 1} (n + 1)) X ≅
      fibreProduct (constantMaps (sphere.{u + 1} n) X) (constantMaps (sphere.{u + 1} n) X)) :=
  nonempty_iso_susp _ X

section Classifying

variable {G : Type (u + 1)} [Group G]

/-- The element of an edge of the nerve of a group. -/
def elementOf (x : (nerve (SingleObj G)) _⦋1⦌) : G :=
  ComposableArrows.map' x 0 1

/-- Two maps to the nerve of a group that agree on edges are equal. -/
theorem classifying_hom_ext {S : SSet.{u + 1}} {f g : S ⟶ nerve (SingleObj G)}
    (h : ∀ x : S _⦋1⦌, elementOf (f.app _ x) = elementOf (g.app _ x)) : f = g := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine CategoryTheory.Functor.hext (fun i => rfl) fun i j m => heq_of_eq ?_
  have := h (S.map (SimplexCategory.mkOfLe i j (leOfHom m)).op x)
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at this
  exact this

/-- The faces of a triangle in the nerve multiply. -/
theorem elementOf_δ (x : (nerve (SingleObj G)) _⦋2⦌) :
    elementOf ((nerve (SingleObj G)).δ 1 x) =
      elementOf ((nerve (SingleObj G)).δ 0 x) * elementOf ((nerve (SingleObj G)).δ 2 x) :=
  ComposableArrows.map'_comp x 0 1 2

/-- Over a fixed algebra the maps from a family `U` to the mapping stack into the classifying
space of `G` are the maps from `K × U` to that space. -/
def familiesEquiv (K U : SSet.{u + 1}) (A : (animatedAlgebras k) _⦋0⦌) :
    ((Over.mk (SSet.const A : U ⟶ animatedAlgebras k)) ⟶
      (mappingStack K (constantClassifying G : Prestack k)).obj) ≃
      (K ⊗ U ⟶ nerve (SingleObj G)) where
  toFun f := K ◁ f.left ≫ InfinityCat.fibrewisePower.ev K (constantClassifying G : Prestack k).obj ≫
    pullback.snd _ _
  invFun d := InfinityCat.fibrewisePower.lift
    (pullback.lift (snd K U ≫ SSet.const A) d (stdSimplex.isTerminalObj₀.hom_ext _ _))
    (pullback.lift_fst _ _ _)
  left_inv f := by
    apply InfinityCat.fibrewisePower.hom_ext
    refine (InfinityCat.fibrewisePower.lift_ev _ _).trans ?_
    apply pullback.hom_ext
    · refine (pullback.lift_fst _ _ _).trans ?_
      exact ((Category.assoc _ _ _).trans
        ((whisker_eq _ (InfinityCat.fibrewisePower.ev_hom _ _)).trans
          ((whiskerLeft_snd_assoc _ _ _).trans (whisker_eq _ (Over.w f))))).symm
    · exact (pullback.lift_snd _ _ _).trans (Category.assoc _ _ _).symm
  right_inv d := by
    refine (Category.assoc _ _ _).symm.trans ?_
    erw [InfinityCat.fibrewisePower.lift_ev]
    exact pullback.lift_snd _ _ _

/-- A point over an algebra. -/
abbrev pointOver (A : (animatedAlgebras k) _⦋0⦌) : Over (animatedAlgebras k) :=
  Over.mk (SSet.const A : Δ[0] ⟶ animatedAlgebras k)

/-- A path over an algebra. -/
abbrev pathOver (A : (animatedAlgebras k) _⦋0⦌) : Over (animatedAlgebras k) :=
  Over.mk (SSet.const A : Δ[1] ⟶ animatedAlgebras k)

/-- An end of the path over an algebra. -/
def endOver (A : (animatedAlgebras k) _⦋0⦌) (i : Fin 2) : pointOver A ⟶ pathOver A :=
  Over.homMk (SSet.const (stdSimplex.obj₀Equiv.symm i)) (SSet.comp_const _ _)

variable {H : Type (u + 1)} [Group H] (A : (animatedAlgebras k) _⦋0⦌)

/-- The local system given by a homomorphism: a point of the mapping stack out of the classifying
space of `H`. -/
def localSystem (φ : H →* G) : pointOver A ⟶
    (mappingStack (nerve (SingleObj H)) (constantClassifying G : Prestack k)).obj :=
  (familiesEquiv _ Δ[0] A).symm (fst _ _ ≫ nerveMap (SingleObj.mapHom _ _ φ))

/-- The local systems on the classifying space of `H` are the homomorphisms. -/
theorem localSystem_bijective :
    Function.Bijective (localSystem A : (H →* G) → _) := by
  refine (familiesEquiv _ Δ[0] A).symm.bijective.comp
    (g := (familiesEquiv (k := k) (G := G) (nerve (SingleObj H)) Δ[0] A).symm)
    (f := fun φ : H →* G => fst _ Δ[0] ≫ nerveMap (SingleObj.mapHom _ _ φ)) ⟨?_, ?_⟩
  · intro φ ψ h
    have e := (lift_fst_assoc (𝟙 (nerve (SingleObj H))) (stdSimplex.isTerminalObj₀.from _)
      (nerveMap (SingleObj.mapHom _ _ φ))).symm.trans
      ((whisker_eq _ h).trans (lift_fst_assoc _ _ _))
    simp only [Category.id_comp] at e
    ext a
    exact congrArg (fun d : nerve (SingleObj H) ⟶ nerve (SingleObj G) =>
      elementOf (d.app _ (ComposableArrows.mk₁ (X₀ := SingleObj.star H) (X₁ := SingleObj.star H) a))) e
  · intro D
    let d : nerve (SingleObj H) ⟶ nerve (SingleObj G) :=
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ D
    let edgeH (a : H) : (nerve (SingleObj H)) _⦋1⦌ :=
      ComposableArrows.mk₁ (X₀ := SingleObj.star H) (X₁ := SingleObj.star H) a
    refine ⟨MonoidHom.mk' (fun a => elementOf (d.app _ (edgeH a))) fun a b => ?_, ?_⟩
    · let σ : (nerve (SingleObj H)) _⦋2⦌ := ComposableArrows.mk₂
        (X₀ := SingleObj.star H) (X₁ := SingleObj.star H) (X₂ := SingleObj.star H) b a
      have := elementOf_δ (d.app _ σ)
      rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply] at this
      erw [nerve.δ₂_mk₂_eq, nerve.δ₁_mk₂_eq, nerve.δ₀_mk₂_eq] at this
      exact this
    · have hd : fst (nerve (SingleObj H)) Δ[0] ≫ d = D := by
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ D) ?_).trans (Category.id_comp D))
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      refine Eq.trans (whisker_eq _ (classifying_hom_ext fun x => ?_)) hd
      obtain ⟨a, rfl⟩ : ∃ a, edgeH a = x :=
        ⟨ComposableArrows.map' x 0 1, (ComposableArrows.ext₁ (F := x)
          (G := edgeH (ComposableArrows.map' x 0 1)) rfl rfl (by simp; rfl)).symm⟩
      rfl

/-- The local systems over one algebra on the classifying space of `H` correspond to the
homomorphisms from `H`. -/
theorem nonempty_localSystems_equiv :
    Nonempty ((pointOver A ⟶
      (mappingStack (nerve (SingleObj H)) (constantClassifying G : Prestack k)).obj) ≃ (H →* G)) :=
  ⟨(Equiv.ofBijective _ (localSystem_bijective A)).symm⟩

/-- **Local systems up to isomorphism.** Two local systems are joined by a path exactly when
the homomorphisms are conjugate: the stack of local systems is the adjoint quotient. -/
theorem exists_path_iff_conjugate (φ ψ : H →* G) :
    (∃ p : pathOver A ⟶
        (mappingStack (nerve (SingleObj H)) (constantClassifying G : Prestack k)).obj,
      endOver A 0 ≫ p = localSystem A φ ∧ endOver A 1 ≫ p = localSystem A ψ) ↔
      ∃ g : G, ∀ a, ψ a = g * φ a * g⁻¹ := by
  let N := nerve (SingleObj H)
  have restrict : ∀ (i : Fin 2) (p : pathOver A ⟶
      (mappingStack N (constantClassifying G : Prestack k)).obj),
      familiesEquiv N Δ[0] A (endOver A i ≫ p) =
        N ◁ SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ familiesEquiv N Δ[1] A p := by
    intro i p
    change N ◁ (SSet.const _ ≫ p.left) ≫ _ = _
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rfl
  have ends : ∀ (i : Fin 2), N ◁ (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) =
      fst _ _ ≫ lift (𝟙 N) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
    intro i
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  have cancel : ∀ {x y : N ⟶ nerve (SingleObj G)}, fst N Δ[0] ≫ x = fst N Δ[0] ≫ y → x = y :=
    fun {x y} h => by
      have e := (lift_fst_assoc (𝟙 N) (stdSimplex.isTerminalObj₀.from _) x).symm.trans
        ((whisker_eq _ h).trans (lift_fst_assoc _ _ _))
      simpa using e
  constructor
  · rintro ⟨p, hp₀, hp₁⟩
    let D := familiesEquiv N Δ[1] A p
    have h₀ : ι₀ ≫ D = nerveMap (SingleObj.mapHom _ _ φ) := by
      apply cancel
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ D) (ends 0).symm)).trans
        ((restrict 0 p).symm.trans ?_)
      exact (congrArg _ hp₀).trans (Equiv.apply_symm_apply _ _)
    have h₁ : ι₁ ≫ D = nerveMap (SingleObj.mapHom _ _ ψ) := by
      apply cancel
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ D) (ends 1).symm)).trans
        ((restrict 1 p).symm.trans ?_)
      exact (congrArg _ hp₁).trans (Equiv.apply_symm_apply _ _)
    let edgeH (a : H) : N _⦋1⦌ :=
      ComposableArrows.mk₁ (X₀ := SingleObj.star H) (X₁ := SingleObj.star H) a
    let val (a : H) (t : (Δ[1] : SSet.{u + 1}) _⦋1⦌) : G := elementOf (D.app _ (edgeH a, t))
    have triangle : ∀ (a b : H) (t : (Δ[1] : SSet.{u + 1}) _⦋2⦌),
        val (a * b) ((Δ[1] : SSet.{u + 1}).δ 1 t) =
          val a ((Δ[1] : SSet.{u + 1}).δ 0 t) * val b ((Δ[1] : SSet.{u + 1}).δ 2 t) := by
      intro a b t
      let σ : N _⦋2⦌ := ComposableArrows.mk₂
        (X₀ := SingleObj.star H) (X₁ := SingleObj.star H) (X₂ := SingleObj.star H) b a
      have := elementOf_δ (D.app _ (σ, t))
      erw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply] at this
      have e₀ : (N ⊗ Δ[1]).δ 0 (σ, t) = (edgeH a, (Δ[1] : SSet.{u + 1}).δ 0 t) :=
        Prod.ext (nerve.δ₀_mk₂_eq _ _) rfl
      have e₁ : (N ⊗ Δ[1]).δ 1 (σ, t) = (edgeH (a * b), (Δ[1] : SSet.{u + 1}).δ 1 t) :=
        Prod.ext (nerve.δ₁_mk₂_eq _ _) rfl
      have e₂ : (N ⊗ Δ[1]).δ 2 (σ, t) = (edgeH b, (Δ[1] : SSet.{u + 1}).δ 2 t) :=
        Prod.ext (nerve.δ₂_mk₂_eq _ _) rfl
      rw [e₀, e₁, e₂] at this
      exact this
    let e (i j : Fin 2) (h : i ≤ j) : (Δ[1] : SSet.{u + 1}) _⦋1⦌ := stdSimplex.edge 1 i j h
    have low : ∀ a, val a (e 0 0 le_rfl) = φ a := fun a => by
      refine Eq.trans (congrArg (fun t => elementOf (D.app _ (edgeH a, t))) ?_)
        (congrArg (fun d : N ⟶ nerve (SingleObj G) => elementOf (d.app _ (edgeH a))) h₀)
      ext j; fin_cases j <;> rfl
    have high : ∀ a, val a (e 1 1 le_rfl) = ψ a := fun a => by
      refine Eq.trans (congrArg (fun t => elementOf (D.app _ (edgeH a, t))) ?_)
        (congrArg (fun d : N ⟶ nerve (SingleObj G) => elementOf (d.app _ (edgeH a))) h₁)
      ext j; fin_cases j <;> rfl
    have faces : ∀ (i j l : Fin 2) (hij : i ≤ j) (hjl : j ≤ l),
        (Δ[1] : SSet.{u + 1}).δ 0 (stdSimplex.triangle i j l hij hjl) = e j l hjl ∧
        (Δ[1] : SSet.{u + 1}).δ 1 (stdSimplex.triangle i j l hij hjl) = e i l (hij.trans hjl) ∧
        (Δ[1] : SSet.{u + 1}).δ 2 (stdSimplex.triangle i j l hij hjl) = e i j hij := by
      intro i j l hij hjl
      refine ⟨?_, ?_, ?_⟩ <;> ext m <;> fin_cases m <;> rfl
    let g : G := val 1 (e 0 1 (by decide))
    refine ⟨g, fun a => ?_⟩
    obtain ⟨a0, a1, a2⟩ := faces 0 0 1 le_rfl (by decide)
    obtain ⟨b0, b1, b2⟩ := faces 0 1 1 (by decide) le_rfl
    have t₁ := triangle 1 a (stdSimplex.triangle 0 0 1 le_rfl (by decide))
    have t₂ := triangle a 1 (stdSimplex.triangle 0 1 1 (by decide) le_rfl)
    rw [a0, a1, a2, one_mul, low] at t₁
    rw [b0, b1, b2, mul_one, high] at t₂
    exact eq_mul_inv_of_mul_eq (t₂.symm.trans t₁)
  · rintro ⟨g, hg⟩
    let α : SingleObj.mapHom _ _ φ ⟶ SingleObj.mapHom _ _ ψ :=
      SingleObj.natTrans g fun a => by
        change g * φ a = ψ a * g
        rw [hg, inv_mul_cancel_right]
    refine ⟨(familiesEquiv N Δ[1] A).symm (HigherCat.nerveHomotopyMap α), ?_, ?_⟩
    · apply (familiesEquiv N Δ[0] A).injective
      rw [restrict, Equiv.apply_symm_apply, localSystem, Equiv.apply_symm_apply, ends,
        Category.assoc]
      exact whisker_eq _ (HigherCat.nerveHomotopyMap_ι₀ α)
    · apply (familiesEquiv N Δ[0] A).injective
      rw [restrict, Equiv.apply_symm_apply, localSystem, Equiv.apply_symm_apply, ends,
        Category.assoc]
      exact whisker_eq _ (HigherCat.nerveHomotopyMap_ι₁ α)

/-- The group of the circle. -/
abbrev circleGroup : Type (u + 1) := ULift.{u + 1} (Multiplicative ℤ)

/-- **The adjoint quotient.** The local systems on the circle are the elements of `G`, and two of
them are joined by a path exactly when they are conjugate. -/
theorem exists_equiv_localSystems_circle :
    ∃ e : (pointOver A ⟶ (mappingStack (nerve (SingleObj circleGroup.{u}))
        (constantClassifying G : Prestack k)).obj) ≃ G,
      ∀ x y, (∃ p : pathOver A ⟶ (mappingStack (nerve (SingleObj circleGroup.{u}))
          (constantClassifying G : Prestack k)).obj,
        endOver A 0 ≫ p = x ∧ endOver A 1 ≫ p = y) ↔ IsConj (e x) (e y) := by
  let gen : circleGroup.{u} := ULift.up (Multiplicative.ofAdd 1)
  have pow : ∀ x : circleGroup.{u}, gen ^ x.down.toAdd = x := fun x => by
    apply ULift.ext
    apply Multiplicative.toAdd.injective
    simp [gen]
  let e₁ : (circleGroup.{u} →* G) ≃ G :=
    { toFun φ := φ gen
      invFun g := MonoidHom.mk' (fun x => g ^ x.down.toAdd) fun x y => by
        simp only [ULift.mul_down, toAdd_mul, zpow_add]
      left_inv φ := by
        ext x
        simp only [MonoidHom.mk'_apply]
        rw [← map_zpow, pow]
      right_inv g := by simp [gen] }
  let e₀ := Equiv.ofBijective _
    (localSystem_bijective (k := k) (G := G) (H := circleGroup.{u}) A)
  refine ⟨e₀.symm.trans e₁, fun x y => ?_⟩
  obtain ⟨φ, rfl⟩ := e₀.surjective x
  obtain ⟨ψ, rfl⟩ := e₀.surjective y
  refine (exists_path_iff_conjugate A φ ψ).trans ?_
  rw [isConj_iff]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, (hg gen).symm⟩
  · rintro ⟨g, hg⟩
    refine ⟨g, fun a => ?_⟩
    rw [← pow a, map_zpow, map_zpow, ← conj_zpow]
    exact congrArg (· ^ _) hg.symm

/-- The group of the torus. -/
abbrev torusGroup : Type (u + 1) := ULift.{u + 1} (Multiplicative (ℤ × ℤ))

/-- The local systems on a torus are the pairs of commuting elements. -/
theorem nonempty_localSystems_torus :
    Nonempty ((pointOver A ⟶
      (mappingStack (nerve (SingleObj torusGroup.{u})) (constantClassifying G : Prestack k)).obj) ≃
      {p : G × G // Commute p.1 p.2}) := by
  let a : torusGroup.{u} := ULift.up (Multiplicative.ofAdd (1, 0))
  let b : torusGroup.{u} := ULift.up (Multiplicative.ofAdd (0, 1))
  refine ⟨(Equiv.ofBijective _ (localSystem_bijective A)).symm.trans
    { toFun φ := ⟨(φ a, φ b), (Commute.all a b).map φ⟩
      invFun p := MonoidHom.mk'
        (fun x => p.1.1 ^ x.down.toAdd.1 * p.1.2 ^ x.down.toAdd.2) fun x y => by
          simp only [ULift.mul_down, toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
          exact (p.2.zpow_zpow _ _).mul_mul_mul_comm _ _
      left_inv φ := by
        ext x
        simp only [MonoidHom.mk'_apply]
        rw [← map_zpow, ← map_zpow, ← map_mul]
        congr 1
        apply ULift.ext
        apply Multiplicative.toAdd.injective
        simp [a, b]
      right_inv p := by
        ext <;> simp [a, b] }⟩

/-- A model of the sphere: a simplex with its boundary collapsed. -/
abbrev simplexSphere (n : ℕ) : SSet.{u + 1} :=
  pushout (boundary n).ι (stdSimplex.isTerminalObj₀.from (boundary n : SSet.{u + 1}))

/-- Out of a space with one vertex and one edge the mapping stack into a classifying space is the
classifying space. -/
theorem isIso_constantMaps (K : SSet.{u + 1}) (v : (Δ[0] : SSet.{u + 1}) ⟶ K)
    [Subsingleton (K _⦋1⦌)] :
    IsIso (constantMaps K (constantClassifying G : Prestack k)) := by
  let X : Prestack k := constantClassifying G
  let ev := InfinityCat.fibrewisePower.ev K X.obj
  refine ⟨ObjectProperty.homMk (evalAt X.obj v), ?_, ?_⟩
  · apply ObjectProperty.hom_ext
    ext1
    change (constants K X.obj).left ≫ lift _ _ ≫ ev = 𝟙 _
    have : (constants K X.obj).left ≫
        lift (stdSimplex.isTerminalObj₀.from _ ≫ v) (𝟙 _) =
        lift (stdSimplex.isTerminalObj₀.from _ ≫ v) (𝟙 _) ≫ K ◁ (constants K X.obj).left := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, whiskerLeft_fst]
        rw [← Category.assoc]
        exact congrArg (· ≫ v) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      · simp
    rw [reassoc_of% this, constants_ev, lift_snd]
  · apply ObjectProperty.hom_ext
    apply InfinityCat.fibrewisePower.hom_ext
    change K ◁ ((evalAt X.obj v).left ≫ (constants K X.obj).left) ≫ ev = K ◁ 𝟙 _ ≫ ev
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, constants_ev, whiskerLeft_snd,
      MonoidalCategory.whiskerLeft_id, Category.id_comp,
      snd_evalAt X.obj v (stdSimplex.isTerminalObj₀.from K)]
    apply pullback.hom_ext
    · change (_ ≫ ev) ≫ X.obj.hom = ev ≫ X.obj.hom
      rw [Category.assoc, InfinityCat.fibrewisePower.ev_hom, whiskerRight_snd_assoc]
    · refine classifying_hom_ext fun x => ?_
      obtain ⟨s, t⟩ := x
      exact congrArg (fun s => elementOf ((ev ≫ pullback.snd _ _).app _ (s, t)))
        (Subsingleton.elim _ s)

/-- **Local systems on the sphere.** For `n ≥ 2` the stack of local systems on the `n`-sphere is
the classifying space itself: the constant maps are an isomorphism. -/
theorem isIso_constantMaps_sphere (n : ℕ) (hn : 2 ≤ n) :
    IsIso (constantMaps (simplexSphere n) (constantClassifying G : Prestack k)) := by
  let v : (Δ[0] : SSet.{u + 1}) ⟶ simplexSphere n := pushout.inr _ _
  have sq := (IsPushout.of_hasPushout (boundary.{u + 1} n).ι
    (stdSimplex.isTerminalObj₀.from (boundary n : SSet.{u + 1}))).map
      ((CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type (u + 1))).obj (op ⦋1⦌))
  have : Subsingleton ((simplexSphere.{u} n) _⦋1⦌) := by
    suffices h : ∀ x : (simplexSphere.{u} n) _⦋1⦌, ∃ p, v.app _ p = x from
      ⟨fun x y => by
        obtain ⟨p, rfl⟩ := h x
        obtain ⟨q, rfl⟩ := h y
        have hpq : p = q := by
          ext i
          omega
        rw [hpq]⟩
    intro x
    rcases CategoryTheory.Limits.Types.eq_or_eq_of_isPushout sq x with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · have hp : p ∈ (boundary n).obj (op ⦋1⦌) := by
        rw [boundary_obj_eq_univ 1 n (by omega)]; trivial
      exact ⟨_, (ConcreteCategory.congr_hom sq.w ⟨p, hp⟩).symm⟩
    · exact ⟨p, rfl⟩
  exact isIso_constantMaps _ v

end Classifying

section Diagonal

variable {X}

/-- The diagonal is the only map whose two components are the identity. -/
theorem diagonal_unique (X : Prestack k) (d : X ⟶ square X)
    (h₁ : d ≫ fibreProduct.fst _ _ = 𝟙 X) (h₂ : d ≫ fibreProduct.snd _ _ = 𝟙 X) :
    d = diagonalOverGround X := by
  apply ObjectProperty.hom_ext
  ext1
  refine square_hom_ext X ?_ ?_
  · exact (congrArg (fun f : X ⟶ X => f.hom.left) h₁).trans (diagonal_fst X).1.symm
  · exact (congrArg (fun f : X ⟶ X => f.hom.left) h₂).trans (diagonal_fst X).2.symm

/-- A map composed with the diagonal is the pair of it with itself. -/
theorem comp_diagonal {T : Prestack k} (a : T ⟶ X) :
    (a ≫ diagonalOverGround X) ≫ fibreProduct.fst _ _ = a ∧
      (a ≫ diagonalOverGround X) ≫ fibreProduct.snd _ _ = a := by
  constructor <;> rw [Category.assoc] <;> refine (whisker_eq a ?_).trans (Category.comp_id a) <;>
    apply ObjectProperty.hom_ext <;> ext1
  · exact (diagonal_fst X).1
  · exact (diagonal_fst X).2

/-- The diagonal separates maps. -/
theorem diagonal_injective {T : Prestack k} {a b : T ⟶ X}
    (h : a ≫ diagonalOverGround X = b ≫ diagonalOverGround X) : a = b :=
  (comp_diagonal a).1.symm.trans ((congrArg (· ≫ fibreProduct.fst _ _) h).trans (comp_diagonal b).1)

/-- The diagonal commutes with every map. -/
theorem diagonal_natural {Y : Prestack k} (f : X ⟶ Y) :
    (f ≫ diagonalOverGround Y) ≫ fibreProduct.fst _ _ =
        (diagonalOverGround X ≫ fibreProduct.fst _ _) ≫ f ∧
      (f ≫ diagonalOverGround Y) ≫ fibreProduct.snd _ _ =
        (diagonalOverGround X ≫ fibreProduct.snd _ _) ≫ f := by
  obtain ⟨h₁, h₂⟩ := comp_diagonal (𝟙 X)
  rw [Category.id_comp] at h₁ h₂
  rw [(comp_diagonal f).1, (comp_diagonal f).2, h₁, h₂]
  exact ⟨(Category.id_comp f).symm, (Category.id_comp f).symm⟩

/-- One of the two points. -/
def constantBoolPoint (b : Bool) : point k ⟶ (constantBool : Prestack k) :=
  ObjectProperty.homMk (Over.homMk (pullback.lift (𝟙 _)
    (SSet.const (ComposableArrows.mk₀ (Discrete.mk (ULift.up b))))
    (stdSimplex.isTerminalObj₀.hom_ext _ _)) (pullback.lift_fst _ _ _))

/-- **The diagonal of two points is not surjective**: the product over the ground ring has the
pair of the two different points. -/
theorem exists_off_diagonal :
    ¬ Function.Surjective
      (fun a : point k ⟶ (constantBool : Prestack k) => a ≫ diagonalOverGround constantBool) := by
  intro h
  let X : Prestack k := constantBool
  let z : point k ⟶ square X := ObjectProperty.homMk
    (InfinityCat.pathFibreProduct.lift (f := (toPoint X).hom) (g := (toPoint X).hom)
      (constantBoolPoint false).hom (constantBoolPoint true).hom (Over.OverMorphism.ext
        (((Category.comp_id _).symm.trans (Over.w ((constantBoolPoint false).hom ≫ (toPoint X).hom))
          ).trans ((Category.comp_id _).symm.trans
            (Over.w ((constantBoolPoint true).hom ≫ (toPoint X).hom))).symm)))
  obtain ⟨a, ha : a ≫ diagonalOverGround X = z⟩ := h z
  have e : (constantBoolPoint false : point k ⟶ X) = constantBoolPoint true := by
    have h₁ : z ≫ fibreProduct.fst _ _ = constantBoolPoint false := by
      apply ObjectProperty.hom_ext
      ext1
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ _ = _
      erw [pullback.lift_fst_assoc, pullback.lift_fst]
    have h₂ : z ≫ fibreProduct.snd _ _ = constantBoolPoint true := by
      apply ObjectProperty.hom_ext
      ext1
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ _ = _
      erw [pullback.lift_fst_assoc, pullback.lift_snd]
    rw [← h₁, ← h₂, ← ha, (comp_diagonal a).1, (comp_diagonal a).2]
  have := congrArg (fun f : point k ⟶ X => ((((f.hom.left ≫ pullback.snd _ _).app _
    (animatedAlgebras.ofAlgebra (k := k) k)).obj 0).as.down : Bool)) e
  simp only [constantBoolPoint] at this
  erw [pullback.lift_snd, pullback.lift_snd] at this
  exact Bool.false_ne_true this

/-- **The sphere of dimension zero.** Over `X × X` the constant maps from two points are the
diagonal. -/
theorem constants_two_points (X : Prestack k) :
    ∃ i : mappingStack twoPoints.{u + 1} X ⟶ square X, IsIso i ∧
      constantMaps twoPoints.{u + 1} X ≫ i = diagonalOverGround X := by
  let P := InfinityCat.fibrewisePower twoPoints.{u + 1} X.obj
  let e₀ := evalAt X.obj (coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ twoPoints)
  let e₁ := evalAt X.obj (coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ twoPoints)
  let i : P ⟶ (square X).obj := InfinityCat.pathFibreProduct.lift (f := (toPoint X).hom)
    (g := (toPoint X).hom) e₀ e₁ (Over.OverMorphism.ext
      (((Category.comp_id _).symm.trans (Over.w (e₀ ≫ (toPoint X).hom))).trans
        ((Category.comp_id _).symm.trans (Over.w (e₁ ≫ (toPoint X).hom))).symm))
  let p₁ := (fibreProduct.fst (toPoint X) (toPoint X)).hom
  let p₂ := (fibreProduct.snd (toPoint X) (toPoint X)).hom
  let desc : twoPoints.{u + 1} ⊗ (square X).points ⟶ X.points :=
    (β_ _ _).hom ≫ MonoidalClosed.uncurry (coprod.desc
      (MonoidalClosed.curry (fst _ _ ≫ p₁.left)) (MonoidalClosed.curry (fst _ _ ≫ p₂.left)))
  have hl : coprod.inl ▷ _ ≫ desc = snd _ _ ≫ p₁.left := by
    simp only [desc]
    rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left,
      coprod.inl_desc, MonoidalClosed.uncurry_curry, braiding_hom_fst_assoc]
  have hr : coprod.inr ▷ _ ≫ desc = snd _ _ ≫ p₂.left := by
    simp only [desc]
    rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left,
      coprod.inr_desc, MonoidalClosed.uncurry_curry, braiding_hom_fst_assoc]
  have hdesc : desc ≫ X.obj.hom = snd _ _ ≫ (square X).obj.hom := by
    apply twoPoints_hom_ext
    · rw [reassoc_of% hl, whiskerRight_snd_assoc]
      exact whisker_eq _ (Over.w p₁)
    · rw [reassoc_of% hr, whiskerRight_snd_assoc]
      exact whisker_eq _ (Over.w p₂)
  let j : (square X).obj ⟶ P := InfinityCat.fibrewisePower.lift desc hdesc
  have hi : i.left ≫ p₁.left = e₀.left ∧ i.left ≫ p₂.left = e₁.left := by
    constructor
    · change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ _ = _
      erw [pullback.lift_fst_assoc, pullback.lift_fst]
    · change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ _ = _
      erw [pullback.lift_fst_assoc, pullback.lift_snd]
  have move : ∀ {T : SSet.{u + 1}} (f : T ⟶ P.left) (v : (Δ[0] : SSet.{u + 1}) ⟶ twoPoints),
      f ≫ (evalAt X.obj v).left = lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T) ≫ v ▷ T ≫
        twoPoints ◁ f ≫ InfinityCat.fibrewisePower.ev twoPoints X.obj := by
    intro T f v
    change f ≫ lift _ _ ≫ _ = _
    simp only [← Category.assoc]
    congr 1
  have hev : twoPoints.{u + 1} ◁ j.left ≫ InfinityCat.fibrewisePower.ev _ X.obj = desc :=
    InfinityCat.fibrewisePower.lift_ev _ _
  refine ⟨ObjectProperty.homMk i, ⟨ObjectProperty.homMk j, ?_, ?_⟩, diagonal_unique X _ ?_ ?_⟩
  · apply ObjectProperty.hom_ext
    apply InfinityCat.fibrewisePower.hom_ext
    change twoPoints ◁ (i.left ≫ j.left) ≫ _ = twoPoints ◁ 𝟙 _ ≫ _
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hev, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
    apply twoPoints_hom_ext
    · rw [← whisker_exchange_assoc, hl, whiskerLeft_snd_assoc, hi.1]
      exact (snd_evalAt X.obj coprod.inl (𝟙 _)).trans (by rw [Category.id_comp])

    · rw [← whisker_exchange_assoc, hr, whiskerLeft_snd_assoc, hi.2]
      exact (snd_evalAt X.obj coprod.inr (𝟙 _)).trans (by rw [Category.id_comp])

  · apply ObjectProperty.hom_ext
    ext1
    change j.left ≫ i.left = 𝟙 _
    refine square_hom_ext X ?_ ?_
    · refine (Category.assoc _ _ _).trans ((whisker_eq _ hi.1).trans ?_)
      refine (move j.left coprod.inl).trans ?_
      rw [hev, hl, lift_snd_assoc, Category.id_comp]
    · refine (Category.assoc _ _ _).trans ((whisker_eq _ hi.2).trans ?_)
      refine (move j.left coprod.inr).trans ?_
      rw [hev, hr, lift_snd_assoc, Category.id_comp]
  · apply ObjectProperty.hom_ext
    ext1
    change ((constants twoPoints X.obj).left ≫ i.left) ≫ p₁.left = 𝟙 _
    rw [Category.assoc, hi.1, move, constants_ev, whiskerRight_snd, lift_snd]
  · apply ObjectProperty.hom_ext
    ext1
    change ((constants twoPoints X.obj).left ≫ i.left) ≫ p₂.left = 𝟙 _
    rw [Category.assoc, hi.2, move, constants_ev, whiskerRight_snd, lift_snd]

end Diagonal

end DerivedGeometry.Prestack.MappingStackSanity

end
