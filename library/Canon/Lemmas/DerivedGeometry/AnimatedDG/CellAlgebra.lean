import Canon.Lemmas.DerivedGeometry.AnimatedDG.CellStep
import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.Cells.Tower

/-!
# The semifree algebra of a diagram of polynomial algebras

Over a `ℚ`-algebra a diagram `p` of polynomial algebras of shape `K` has a semifree dg algebra with
one generator of degree `N` for each nondegenerate `N`-simplex of `K` and each variable of its
algebra, and a family of points of `p` in the cycles of its forms on simplices: on a nondegenerate
simplex a variable goes to a filler of the values on the faces minus the generator times the class
of the simplex.

* `DerivedGeometry.cellAlgebra p`: the algebra.
* `DerivedGeometry.cellPoints p`: the family.
* `DerivedGeometry.isSemifree_cellAlgebra`: it is semifree.
-/

universe u

open CategoryTheory Opposite Simplicial MvPolynomial

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {K : SSet.{u}}
  {p : K ⟶ nerve (PolynomialAlgebraCat k)}

section step

variable {R : CommDGAlgCat.{u} k} {N : ℕ} (c : PointsFamilyOn p (K.skeleton N) (cycleAlgebra R))

/-- The cells to attach: a nondegenerate simplex and a variable of its algebra. -/
abbrev DiagramCell (_ : PointsFamilyOn p (K.skeleton N) (cycleAlgebra R)) : Type u :=
  Σ τ : K.nonDegenerate N, Fin (diagramSource p τ.1).arity

/-- The cycle along which a cell is attached. -/
def cellCycle (x : DiagramCell c) : R.obj.carrier :=
  (exists_cellFiller c x.1 x.2).choose

/-- The filler of the faces at a cell. -/
def cellFiller (x : DiagramCell c) : ((tensorForms R).obj (op ⦋N⦌)).obj.carrier :=
  (exists_cellFiller c x.1 x.2).choose_spec.choose

theorem cellCycle_mem (x : DiagramCell c) : cellCycle c x ∈ R.obj.deg ((N : ℤ) - 1) :=
  (exists_cellFiller c x.1 x.2).choose_spec.choose_spec.1

theorem d_cellCycle (x : DiagramCell c) : R.obj.d (cellCycle c x) = 0 :=
  (exists_cellFiller c x.1 x.2).choose_spec.choose_spec.2.1

theorem cellFiller_mem (x : DiagramCell c) :
    cellFiller c x ∈ ((tensorForms R).obj (op ⦋N⦌)).obj.deg 0 :=
  (exists_cellFiller c x.1 x.2).choose_spec.choose_spec.2.2.1

theorem d_cellFiller (x : DiagramCell c) :
    ((tensorForms R).obj (op ⦋N⦌)).obj.d (cellFiller c x) = classTerm R N (cellCycle c x) :=
  (exists_cellFiller c x.1 x.2).choose_spec.choose_spec.2.2.2.1

theorem map_δ_cellFiller (x : DiagramCell c) {M : ℕ} (hM : M + 1 = N) (j : Fin (M + 2)) :
    ((tensorForms R).map (SimplexCategory.δ j ≫ eqToHom (by rw [hM])).op).hom.toAlgHom
      (cellFiller c x) = (faceValue c x.1 x.2 hM j).1 :=
  (exists_cellFiller c x.1 x.2).choose_spec.choose_spec.2.2.2.2 M hM j

/-- The extension by the cells. -/
abbrev diagramCells : CellExtension R :=
  CellExtension.ofCycles R (fun _ : DiagramCell c => N) (cellCycle c) (cellCycle_mem c)
    (d_cellCycle c)

/-- The point at a new simplex and a variable: the filler minus the generator times the class. -/
def cellPoint (x : DiagramCell c) :
    (cycleAlgebra (diagramCells c).total).obj (op ⦋N⦌) :=
  ⟨((tensorFormsHom (diagramCells c).incl).app (op ⦋N⦌)).hom.toAlgHom (cellFiller c x) -
      classTerm (diagramCells c).total N ((diagramCells c).gen x),
    sub_mem (((tensorFormsHom (diagramCells c).incl).app _).hom.map_mem (cellFiller_mem c x))
      (by simpa using classTerm_mem (n := N) ((diagramCells c).gen_mem x)),
    by
      rw [map_sub, ← ((tensorFormsHom (diagramCells c).incl).app _).hom.map_d, d_cellFiller,
        tensorFormsHom_classTerm, d_classTerm, CellExtension.ofCycles_d_gen, sub_self]⟩

theorem exists_nextFamily :
    ∃ c' : PointsFamilyOn p (K.skeleton (N + 1)) (cycleAlgebra (diagramCells c).total),
      c'.mono (K.skeleton.monotone (Nat.le_succ N)) =
          PointsFamily.postcomp (cycleAlgebraMap (diagramCells c).incl) c ∧
        ∀ τ : K.nonDegenerate N, c'.value τ.1 (SSet.mem_skeleton _ _ (by omega)) =
          aeval fun i => cellPoint c ⟨τ, i⟩ := by
  refine PointsFamilyOn.exists_extension
    (PointsFamily.postcomp (cycleAlgebraMap (diagramCells c).incl) c)
    (fun τ => aeval fun i => cellPoint c ⟨τ, i⟩) fun τ l θ h => ?_
  refine PointsFamilyOn.map_comp_of_faces _ τ _ (fun M hM j => algHom_ext fun i => ?_) θ h
  rw [AlgHom.comp_apply, aeval_X]
  refine Subtype.ext ?_
  subst hM
  simp only [eqToHom_refl, Category.comp_id]
  show ((tensorForms _).map (SimplexCategory.δ j).op).hom.toAlgHom
      (((tensorFormsHom (diagramCells c).incl).app (op ⦋M + 1⦌)).hom.toAlgHom
          (cellFiller c ⟨τ, i⟩) -
        classTerm (diagramCells c).total (M + 1) ((diagramCells c).gen ⟨τ, i⟩)) = _
  rw [map_sub, map_δ_classTerm, sub_zero]
  have h₁ := congrArg (fun f : (tensorForms R).obj (op ⦋M + 1⦌) ⟶
      (tensorForms (diagramCells c).total).obj (op ⦋M⦌) => f.hom.toAlgHom (cellFiller c ⟨τ, i⟩))
    ((tensorFormsHom (diagramCells c).incl).naturality (SimplexCategory.δ j).op)
  have h₂ := map_δ_cellFiller c ⟨τ, i⟩ rfl j
  simp only [eqToHom_refl, Category.comp_id] at h₂
  refine h₁.symm.trans ((congrArg _ h₂).trans ?_)
  simp only [faceValue, eqToHom_refl]
  rfl

/-- The family on the next skeleton, in the extension by the cells. -/
def nextFamily : PointsFamilyOn p (K.skeleton (N + 1)) (cycleAlgebra (diagramCells c).total) :=
  (exists_nextFamily c).choose

end step

variable (p) in
/-- The empty family. -/
def emptyFamily (R : CommDGAlgCat.{u} k) : PointsFamilyOn p (K.skeleton 0) (cycleAlgebra R) :=
  have h : ∀ {n : SimplexCategoryᵒᵖ} (σ : ((K.skeleton 0 : K.Subcomplex) : SSet).obj n), False :=
    fun σ => by
      have key : ∀ {A : K.Subcomplex}, A = ⊥ → ∀ {n : SimplexCategoryᵒᵖ} (x : K.obj n),
          x ∈ A.obj n → False := fun hA n x hx => by
        subst hA
        exact hx
      exact key (SSet.skeleton_zero K) σ.1 σ.2
  { point := fun σ => (h σ).elim
    map_point := fun _ σ => (h σ).elim }

variable (p) in
/-- The rule of the cells of a diagram. -/
def diagramTower : CellTower (groundAlgebra k) where
  State N R := PointsFamilyOn p (K.skeleton N) (cycleAlgebra R)
  base := emptyFamily p _
  Cell c := DiagramCell c
  cycle c := cellCycle c
  cycle_mem c := cellCycle_mem c
  d_cycle c := d_cellCycle c
  next c := nextFamily c

variable (p) in
/-- The semifree algebra of a diagram of polynomial algebras. -/
def cellAlgebra : CommDGAlgCat.{u} k :=
  (CellTower.extension (diagramTower p)).total

theorem isSemifree_cellAlgebra : IsSemifree (cellAlgebra p) :=
  CellExtension.isSemifree_total _ (isSemifree_groundAlgebra k)

/-- The family of a stage, in the algebra of the diagram. -/
def stagePoints (N : ℕ) : PointsFamilyOn p (K.skeleton N) (cycleAlgebra (cellAlgebra p)) :=
  PointsFamily.postcomp (cycleAlgebraMap (CellTower.embHom (diagramTower p) N))
    ((diagramTower p).stage N).state

theorem stagePoints_succ_mono (N : ℕ) :
    (stagePoints (p := p) (N + 1)).mono (K.skeleton.monotone (Nat.le_succ N)) = stagePoints N := by
  let T := diagramTower p
  have h := (exists_nextFamily (T.stage N).state).choose_spec.1
  show PointsFamily.postcomp (cycleAlgebraMap (CellTower.embHom T (N + 1)))
    ((nextFamily (T.stage N).state).mono (K.skeleton.monotone (Nat.le_succ N))) = _
  refine (congrArg (fun d => PointsFamily.postcomp
    (cycleAlgebraMap (CellTower.embHom T (N + 1))) d) h).trans ?_
  refine ((PointsFamily.postcomp_comp _ _ _).symm).trans ?_
  exact congrArg (fun t => PointsFamily.postcomp t (T.stage N).state)
    ((cycleAlgebraMap_comp _ _).symm.trans (congrArg cycleAlgebraMap (CellTower.incl_embHom T N)))

theorem stagePoints_value {N M : ℕ} (hNM : N ≤ M) {n : SimplexCategoryᵒᵖ} (σ : K.obj n)
    (h : σ ∈ (K.skeleton N).obj n) :
    (stagePoints (p := p) M).value σ (K.skeleton.monotone hNM _ h) =
      (stagePoints (p := p) N).value σ h := by
  induction M, hNM using Nat.le_induction with
  | base => rfl
  | succ M hM ih =>
    exact (congrArg (fun d : PointsFamilyOn p (K.skeleton M) _ =>
      d.value σ (K.skeleton.monotone hM _ h)) (stagePoints_succ_mono M)).trans ih

variable (p) in
/-- The family of points of a diagram in the cycles of its semifree algebra. -/
def cellPoints : PointsFamily p (cycleAlgebra (cellAlgebra p)) where
  point {n} σ := (stagePoints (p := p) (n.unop.len + 1)).value σ
    (SSet.mem_skeleton (i := n.unop.len) _ σ (Nat.lt_succ_self _))
  map_point {n l} θ σ := by
    rw [← stagePoints_value (Nat.le_add_right (n.unop.len + 1) (l.unop.len + 1)),
      ← stagePoints_value (Nat.le_add_left (l.unop.len + 1) (n.unop.len + 1))]
    exact PointsFamilyOn.map_value _ θ σ _

theorem cellPoints_value {N : ℕ} {n : SimplexCategoryᵒᵖ} (σ : K.obj n)
    (h : σ ∈ (K.skeleton N).obj n) :
    (cellPoints p).point σ = (stagePoints (p := p) N).value σ h := by
  rcases le_total (n.unop.len + 1) N with hN | hN
  · exact (stagePoints_value hN σ _).symm
  · exact stagePoints_value hN σ h

/-- At a nondegenerate simplex a variable goes to the filler minus the generator times the
class. -/
theorem cellPoints_point_X {N : ℕ} (τ : K.nonDegenerate N) (i : Fin (diagramSource p τ.1).arity) :
    (cellPoints p).point (n := op ⦋N⦌) τ.1 (X i) =
      ((cycleAlgebraMap (CellTower.embHom (diagramTower p) (N + 1))).app (op ⦋N⦌)).hom
        (cellPoint ((diagramTower p).stage N).state ⟨τ, i⟩) := by
  rw [cellPoints_value (N := N + 1) (n := op ⦋N⦌) τ.1 (SSet.mem_skeleton _ _ (Nat.lt_succ_self _))]
  show ((cycleAlgebraMap _).app _).hom ((nextFamily ((diagramTower p).stage N).state).value τ.1 _ _)
    = _
  rw [show (nextFamily ((diagramTower p).stage N).state).value τ.1 _ =
    aeval fun i => cellPoint ((diagramTower p).stage N).state ⟨τ, i⟩ from
      (exists_nextFamily ((diagramTower p).stage N).state).choose_spec.2 τ, aeval_X]
  rfl

end DerivedGeometry
