/-
The maps into the vertex of a slice as sections over an edge.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.ExtendBack
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.EvaluationVertex

/-!
# The maps into the vertex of a slice as sections over an edge

Over the edge of an arrow `f : W ⟶ U` in a class of vertices, the maps from `U` to the vertex of a
slice give arrows of the part of the slice with vertices in the class: they end at the maps and
start at their composites with `f`.

## Main definitions

* `SSet.coneSlice.sectionModel`, with its images and its ends.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite CoherentNerve
open CartesianMonoidalCategory (fst snd lift)
open Canon.coherentNerve (cubeSpace cubeUnit)

universe w v u

noncomputable section

namespace SSet

/-- The map given by a vertex of a space of maps. -/
abbrev sectionVertexMap {P X : SSet.{u}} (b : ((ihom P).obj X) _⦋0⦌) : P ⟶ X :=
  lift (𝟙 P) (stdSimplex.isTerminalObj₀.from P) ≫ uncurry (yonedaEquiv.symm b)

/-- A constant family of maps is the map it repeats. -/
theorem uncurry_const {P X T : SSet.{u}} (b : ((ihom P).obj X) _⦋0⦌) :
    uncurry (SSet.const b : T ⟶ (ihom P).obj X) = fst P T ≫ sectionVertexMap b := by
  have h : (SSet.const b : T ⟶ (ihom P).obj X) =
      stdSimplex.isTerminalObj₀.from T ≫ yonedaEquiv.symm b := by
    rw [show (yonedaEquiv.symm b : (Δ[0] : SSet.{u}) ⟶ _) = SSet.const b from
      yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans (yonedaEquiv_const b).symm),
      comp_const]
  rw [h, uncurry_natural_left, ← Category.assoc, CartesianMonoidalCategory.comp_lift]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A simplex in a part, read on last vertices, has values in the part. -/
theorem cubeUnit_app_mem_cubePart {M : SSet.{u}} {N : M.Subcomplex} {m : SimplexCategoryᵒᵖ}
    {z : M.obj m} (hz : z ∈ N.obj m) :
    (cubeUnit M).app m z ∈ (Canon.coherentNerve.cubePart N).obj m := fun l T ↦
  N.map (stdSimplex.objEquiv.{u} ((Canon.coherentNerve.lastVertex.app m.unop).app l T)).op hz

/-- A value of a map through another is in its range. -/
theorem app_mem_range_of_comp_eq {A B Z Z' : SSet.{u}} {k : Z ⟶ A} {i : A ⟶ B} {j : Z ⟶ Z'}
    {g : Z' ⟶ B} (h : k ≫ i = j ≫ g) {m : SimplexCategoryᵒᵖ} (x : Z.obj m) :
    g.app m (j.app m x) ∈ (Subcomplex.range i).obj m :=
  ⟨k.app m x, ConcreteCategory.congr_hom (NatTrans.congr_app h m) x⟩

namespace coneSlice

open overVertex (fullSlice forget)

variable {C : Type w} [Category.{v} C] [SimplicialCategory C]
  {y : (SimplicialNerve C) _⦋0⦌} {Q : (SimplicialNerve C) _⦋0⦌ → Prop}
  {a a' : (Δ[0] : SSet.{max w v}) ⟶ ((SimplicialNerve C).fullSubcomplex_o Q : SSet.{max w v})}
  (f : point (underVertex a) ⟶ point (underVertex a'))
  (b : ((ihom (Δ[1] : SSet.{max w v})).obj
    ((SimplicialNerve C).fullSubcomplex_o Q : SSet.{max w v})) _⦋0⦌)
  (hf : sectionVertexMap b ≫ ((SimplicialNerve C).fullSubcomplex_o Q).ι = edgeOf f)

/-- Forgetting the vertex gives the edge of the arrow at all times. -/
theorem back_forget :
    (((Δ[1] : SSet.{max w v}) ◁ cubeUnit _) ≫ backCylinder f y) ≫ forget y =
      fst _ _ ≫ edgeOf f := by
  rw [Category.assoc, backCylinder_forget, CartesianMonoidalCategory.whiskerLeft_fst_assoc]

omit f in
/-- A map with images in the class lands in the part of the slice. -/
theorem range_le_fullSlice {Z : SSet.{max w v}} (φ : Z ⟶ overVertex y)
    (g : Z ⟶ ((SimplicialNerve C).fullSubcomplex_o Q : SSet.{max w v}))
    (h : φ ≫ forget y = g ≫ ((SimplicialNerve C).fullSubcomplex_o Q).ι) :
    Subcomplex.range φ ≤ fullSlice y Q := by
  rintro m - ⟨z, rfl⟩
  exact mem_fullSlice_of_forget_mem
    (Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom (NatTrans.congr_app h m) z) (g.app m z).2)

include hf in
theorem range_back_le :
    Subcomplex.range (((Δ[1] : SSet.{max w v}) ◁ cubeUnit _) ≫ backCylinder f y) ≤
      fullSlice y Q :=
  range_le_fullSlice _ (fst _ _ ≫ sectionVertexMap b) (by rw [back_forget, Category.assoc, hf])

/-- The maps into the vertex from the end of an edge, as arrows over the edge. -/
def sectionModel : homSpace (underVertex a') y ⟶
    (ihom (Δ[1] : SSet.{max w v})).obj (fullSlice y Q : SSet.{max w v}) :=
  curry (Subcomplex.lift _ (range_back_le f b hf))

theorem sectionModel_map :
    sectionModel f b hf ≫ (ihom _).map (toPart (fullSlice y Q) le_rfl) = SSet.const b := by
  refine uncurry_injective ?_
  rw [uncurry_natural_right, sectionModel, uncurry_curry, uncurry_const,
    ← cancel_mono ((SimplicialNerve C).fullSubcomplex_o Q).ι, Category.assoc, Category.assoc, hf]
  exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (back_forget f (y := y)) m) z

theorem sectionModel_one :
    sectionModel f b hf ≫ Canon.evalVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) _ =
      fibreUnit a' ≫ (vertexFibre (toPart (fullSlice y Q) le_rfl) a').ι := by
  rw [Canon.comp_evalVertex, sectionModel, uncurry_curry, ← cancel_mono (fullSlice y Q).ι]
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  exact backSimplex_one f _ (fun _ ↦ rfl) _

omit f in
/-- The simplex of a map into the vertex. -/
theorem fibreUnit_app {m : SimplexCategoryᵒᵖ} (z : (homSpace (underVertex a) y).obj m) :
    ((fullSlice y Q).ι.app m ((vertexFibre (toPart (fullSlice y Q) le_rfl) a).ι.app m
      ((fibreUnit a).app m z))) = ofCube ((cubeUnit _).app m z) :=
  rfl

theorem sectionModel_zero :
    sectionModel f b hf ≫ Canon.evalVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) _ =
      precompHom f y ≫ fibreUnit a ≫ (vertexFibre (toPart (fullSlice y Q) le_rfl) a).ι := by
  rw [Canon.comp_evalVertex, sectionModel, uncurry_curry, ← cancel_mono (fullSlice y Q).ι]
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  refine (backSimplex_zero f _ (fun _ ↦ rfl) ((cubeUnit _).app m z)).trans
    (Eq.trans (congrArg ofCube ?_) (fibreUnit_app (a := a) ((precompHom f y).app m z)).symm)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (Canon.coherentNerve.cubeUnit_naturality (precompHom f y)) m) z

include hf in
/-- Maps in parts into which composing with the arrow takes them give arrows landing there. -/
theorem sectionModel_mem_range {P : ∀ A : C, (SimplicialCategory.sHom A (point y)).Subcomplex}
    (hP : ∀ {L} (g : (SimplicialCategory.sHom (point (underVertex a')) (point y)).obj L),
      g ∈ (P _).obj L → sComp (constSimplex f L) g ∈ (P _).obj L)
    {m : SimplexCategoryᵒᵖ} (z : (homSpace (underVertex a') y).obj m)
    (hz : z ∈ (upPart.{w} (P (point (underVertex a')))).obj m) :
    (sectionModel f b hf).app m z ∈ (Subcomplex.range
      ((ihom (Δ[1] : SSet.{max w v})).map (landingIn (Q := Q) P).ι)).obj m := by
  let M' := upPart.{w} (P (point (underVertex a')))
  have hmem : Subcomplex.range (((Δ[1] : SSet.{max w v}) ◁ M'.ι) ≫
      uncurry (sectionModel f b hf)) ≤ landingIn (Q := Q) P := by
    rw [sectionModel, uncurry_curry]
    rintro n - ⟨x, rfl⟩
    exact backSimplex_mem_landing f hP x.1 ((cubeUnit _).app n x.2.1)
      (cubeUnit_app_mem_cubePart (N := M') x.2.2)
  have h : curry (Subcomplex.lift _ hmem) ≫ (ihom _).map (landingIn (Q := Q) P).ι =
      M'.ι ≫ sectionModel f b hf := by
    refine uncurry_injective ?_
    rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, Subcomplex.lift_ι]
  exact app_mem_range_of_comp_eq h (⟨z, hz⟩ : (M' : SSet.{max w v}).obj m)

end coneSlice

end SSet
