/-
The squares of the outer parts of a step as squares of closed cells.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.CutCell
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.PlaneLifts
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SquareClasses
import Canon.Lemmas.FusionFieldTheory.ClosedCells.FamilyMap

/-!
# Paths of closed cells on the outer parts of a step

Edges of cut surfaces which avoid the intervals of the first direction are paths of closed cells
over four values, and their parts are the restrictions of these paths.  So the squares of an outer
part of a step give a path from that part of the step to the degeneracy of an object and two
squares of paths between it, the parts of the cut shifts and the part of the moving level, all in
the closed cells and their images.

## Main results

* `FusionFieldTheory.Handles.Tower.map_comp_avoidingFamily`,
  `FusionFieldTheory.Handles.Tower.avoidingFamily_comp_map`: restrictions of families.
* `FusionFieldTheory.Handles.Tower.exists_outerPaths`: **the squares of closed cells.**
* `FusionFieldTheory.Handles.Tower.comp_eq_of_outerSquares_forward`,
  `FusionFieldTheory.Handles.Tower.comp_eq_of_outerSquares_reversed`: **their arrows in cells.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory Bundle BordismB HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (lift fst snd)

noncomputable section

namespace FusionFieldTheory

/-- A change of parameters of the closed cells on a family gives those on the changed family. -/
theorem comp_familyLift {W W' : SSet.{0}} (f : W' ⟶ W) {k n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + k)} {K : Fin n → SimplexCategory}
    {γ : W ⟶ (A.obj (1 : ℕ)).obj (op (loopIndex k K))} (h : HasUnitFaceFamily k A K γ)
    {γ' : W' ⟶ (A.obj (1 : ℕ)).obj (op (loopIndex k K))} (hγ : f ≫ γ = γ')
    (h' : HasUnitFaceFamily k A K γ') :
    f ≫ familyLift k A K γ h = familyLift k A K γ' h' := by
  subst hγ
  have hs : HasFaceFamily k (A.map (SegalGamma.unitHom (1 : ℕ))) K (f ≫ γ)
      (f ≫ γ ≫ (A.map (SegalGamma.zeroHom (1 : ℕ))).app _) := by
    rw [← Category.assoc]
    exact h'
  exact (comp_relFamilyLift f k _ _ _ _ h hs).trans
    (relFamilyLift_congr k _ _ rfl (Category.assoc _ _ _).symm hs h')

namespace Handles.Tower

/-- A part of the four values, over objects. -/
def partSide (d : ⦋1⦌ ⟶ ⦋3⦌) : (consFunctor 1).obj (⦋1⦌, zeroIndex 1) ⟶ cutSteps :=
  (consFunctor 1).map ((d, 𝟙 (zeroIndex 1)) :
    ((⦋1⦌, zeroIndex 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋3⦌, zeroIndex 1))

/-- An end of the band over a part. -/
def bandEnd (v : Fin 2) :
    (consFunctor 1).obj (⦋1⦌, zeroIndex 1) ⟶ (consFunctor 1).obj (⦋1⦌, bandIndex) :=
  let θ : zeroIndex 1 ⟶ bandIndex := fun i => match i with
    | 0 => SimplexCategory.const ⦋0⦌ ⦋1⦌ v
  (consFunctor 1).map ((𝟙 ⦋1⦌, θ) :
    ((⦋1⦌, zeroIndex 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋1⦌, bandIndex))

/-- The degeneracy of the band over a part. -/
def bandCollapse :
    (consFunctor 1).obj (⦋1⦌, bandIndex) ⟶ (consFunctor 1).obj (⦋1⦌, zeroIndex 1) :=
  (consFunctor 1).map ((𝟙 ⦋1⦌, toZero bandIndex) :
    ((⦋1⦌, bandIndex) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋1⦌, zeroIndex 1))

/-- An end of a part of a step is the end of the band. -/
theorem loopIndexMap_bandEnd (v : Fin 2) : loopIndexMap 1 (bandEnd v) = partEnd v := by
  funext i
  fin_cases i <;> rfl

/-- The side of the square with the first coordinate `v`, as a map of simplices. -/
def tetrahedronSide (v : Fin 2) : ⦋1⦌ ⟶ ⦋3⦌ :=
  SimplexCategory.Hom.mk (squareVertex.comp ((OrderHom.const _ v).prod OrderHom.id))

/-- The side of the square with the second coordinate `v`, as a map of simplices. -/
def tetrahedronSide' (v : Fin 2) : ⦋1⦌ ⟶ ⦋3⦌ :=
  SimplexCategory.Hom.mk (squareVertex.comp (OrderHom.id.prod (OrderHom.const _ v)))

section Cells

variable {F A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (2 + 1)} (α : F ⟶ A')
  {K K' : Fin 2 → SimplexCategory} {l m : ℕ}

/-- The image of the closed cells on a simplex of cells with unit faces. -/
def avoidingFamily (σ : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 K))) _⦋l⦌)
    (h : HasUnitFaceFamily 1 F K (SSet.yonedaEquiv.symm σ)) :
    (Δ[l] : SSet.{0}) ⟶ (closedCells 1 (n := 2) A').obj (op K) :=
  familyLift 1 F K _ h ≫ (closedCellsMap 1 α).app _

variable {σ : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 K))) _⦋l⦌}
  (h : HasUnitFaceFamily 1 F K (SSet.yonedaEquiv.symm σ))

include h in
/-- A face of a simplex of cells with unit faces has unit faces. -/
theorem hasUnitFaceFamily_face (f : ⦋m⦌ ⟶ ⦋l⦌)
    {τ : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 K))) _⦋m⦌}
    (hτ : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 K))).map f.op σ = τ) :
    HasUnitFaceFamily 1 F K (SSet.yonedaEquiv.symm τ) :=
  ((SSet.yonedaEquiv_symm_naturality_left f σ).trans (congrArg SSet.yonedaEquiv.symm hτ)) ▸
    h.comp (SSet.stdSimplex.map f)

/-- A face of a family of closed cells is the family on the face. -/
theorem map_comp_avoidingFamily (f : ⦋m⦌ ⟶ ⦋l⦌)
    {τ : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 K))) _⦋m⦌}
    (hτ : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 K))).map f.op σ = τ)
    (h' : HasUnitFaceFamily 1 F K (SSet.yonedaEquiv.symm τ)) :
    SSet.stdSimplex.map f ≫ avoidingFamily α σ h = avoidingFamily α τ h' :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (comp_familyLift _ _
    ((SSet.yonedaEquiv_symm_naturality_left f σ).trans (congrArg SSet.yonedaEquiv.symm hτ)) _))

include h in
/-- A restriction of a simplex of cells with unit faces has unit faces. -/
theorem hasUnitFaceFamily_restrict (ψ : K' ⟶ K)
    {τ : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 K'))) _⦋l⦌}
    (hτ : ((F.obj (1 : ℕ)).map (loopIndexMap 1 ψ).op).app (op ⦋l⦌) σ = τ) :
    HasUnitFaceFamily 1 F K' (SSet.yonedaEquiv.symm τ) := by
  have e := h.structureMap ψ
  rwa [show SSet.yonedaEquiv.symm σ ≫ (F.obj (1 : ℕ)).map (loopIndexMap 1 ψ).op =
    SSet.yonedaEquiv.symm τ from SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hτ])] at e

/-- A restriction of a family of closed cells is the family on the restriction. -/
theorem avoidingFamily_comp_map (ψ : K' ⟶ K) {τ : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 K'))) _⦋l⦌}
    (hτ : ((F.obj (1 : ℕ)).map (loopIndexMap 1 ψ).op).app (op ⦋l⦌) σ = τ)
    (h' : HasUnitFaceFamily 1 F K' (SSet.yonedaEquiv.symm τ)) :
    avoidingFamily α σ h ≫ (closedCells 1 (n := 2) A').map ψ.op = avoidingFamily α τ h' := by
  refine (Category.assoc _ _ _).trans ((congrArg (familyLift 1 F K _ h ≫ ·)
    ((closedCellsMap 1 α).naturality ψ.op).symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine eq_familyLift_of_eq (SSet.yonedaEquiv.injective ?_)
    (fun _ => familyLift_structureMap ψ _ h) h'
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hτ]

/-- An end of a family of closed cells on an edge is the closed cell on the end. -/
theorem intervalVertex_comp_avoidingFamily {σ : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 K))) _⦋1⦌}
    (h : HasUnitFaceFamily 1 F K (SSet.yonedaEquiv.symm σ)) (i : Fin 2)
    {p : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 K))) _⦋0⦌}
    (hp : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 K))).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op σ = p)
    (hf : closedCells.HasUnitFaces 1 (n := 2) F K p) :
    intervalVertex i ≫ avoidingFamily α σ h = SSet.const
      (((closedCellsMap 1 α).app (op K)).app (op ⦋0⦌) (closedCells.ofCell 1 (n := 2) F K p hf)) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (intervalVertex_familyLift h i hp hf)).trans
    (SSet.const_comp _ _))

/-- A face of a family of closed cells on an equal simplex is that family. -/
theorem avoidingFamily_congr {τ : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 K))) _⦋l⦌} (e : σ = τ)
    (h' : HasUnitFaceFamily 1 F K (SSet.yonedaEquiv.symm τ)) :
    avoidingFamily α σ h = avoidingFamily α τ h' := by
  subst e
  rfl

/-- The sides of the square of a tetrahedron of cells. -/
theorem lift_comp_avoidingFamily {R : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 K))) _⦋3⦌}
    (h : HasUnitFaceFamily 1 F K (SSet.yonedaEquiv.symm R)) (v : Fin 2) :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) (𝟙 Δ[1]) ≫
        squareToTetrahedron ≫ avoidingFamily α R h =
          avoidingFamily α _ (hasUnitFaceFamily_face h (tetrahedronSide v) rfl) ∧
      lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ≫
        squareToTetrahedron ≫ avoidingFamily α R h =
          avoidingFamily α _ (hasUnitFaceFamily_face h (tetrahedronSide' v) rfl) := by
  constructor
  · rw [← Category.assoc, (lift_comp_squareToTetrahedron v).1]
    exact map_comp_avoidingFamily α h _ rfl _
  · rw [← Category.assoc, (lift_comp_squareToTetrahedron v).2]
    exact map_comp_avoidingFamily α h _ rfl _

/-- **The squares of closed cells** of a path of a part of a step and two tetrahedra of cells at
the part. -/
theorem exists_squarePaths {i : Fin 2} {p : ((F.obj (1 : ℕ)).obj (op stepIndex)) _⦋0⦌}
    {s₁ s₂ : Fin 2 → ((F.obj (1 : ℕ)).obj (op (loopIndex 1 cutSteps))) _⦋1⦌}
    {κ : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 cutSteps))) _⦋1⦌} {d : ⦋1⦌ ⟶ ⦋3⦌}
    {po : ((F.obj (1 : ℕ)).obj (op partObjIndex)) _⦋0⦌}
    {P : ((F.obj (1 : ℕ)).obj (op partIndex)) _⦋1⦌}
    {R₁ R₂ : ((F.obj (1 : ℕ)).obj (op partObjIndex)) _⦋3⦌}
    (hpu : closedCells.HasUnitFaces 1 (n := 2) F ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)) po)
    (hPf : HasUnitFaceFamily 1 F ((consFunctor 1).obj (⦋1⦌, bandIndex))
      (SSet.yonedaEquiv.symm P))
    (hR₁ : HasUnitFaceFamily 1 F ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))
      (SSet.yonedaEquiv.symm R₁))
    (hR₂ : HasUnitFaceFamily 1 F ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))
      (SSet.yonedaEquiv.symm R₂))
    (hP₀ : ((F.obj (1 : ℕ)).obj (op partIndex)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op P =
      ((F.obj (1 : ℕ)).map (partFace d).op).app (op ⦋0⦌) p)
    (hP₁ : ((F.obj (1 : ℕ)).obj (op partIndex)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op P =
      ((F.obj (1 : ℕ)).map partCollapse.op).app (op ⦋0⦌) po)
    (hside : ((F.obj (1 : ℕ)).map (partEnd 0).op).app (op ⦋1⦌) P =
      ((F.obj (1 : ℕ)).map (cutPart d).op).app (op ⦋1⦌) (s₁ i))
    (hR₁₀ : ((F.obj (1 : ℕ)).obj (op partObjIndex)).map (tetrahedronSide 0).op R₁ =
      ((F.obj (1 : ℕ)).obj (op partObjIndex)).map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0).op
        (((F.obj (1 : ℕ)).map (cutPart d).op).app (op ⦋1⦌) (s₁ i.rev)))
    (hR₁r : ((F.obj (1 : ℕ)).obj (op partObjIndex)).map (tetrahedronSide' i.rev).op R₁ =
      ((F.obj (1 : ℕ)).map (cutPart d).op).app (op ⦋1⦌) (s₁ i.rev))
    (hR₁i : ((F.obj (1 : ℕ)).obj (op partObjIndex)).map (tetrahedronSide' i).op R₁ =
      ((F.obj (1 : ℕ)).map (partEnd 1).op).app (op ⦋1⦌) P)
    (hmid : ((F.obj (1 : ℕ)).obj (op partObjIndex)).map (tetrahedronSide 1).op R₁ =
      ((F.obj (1 : ℕ)).obj (op partObjIndex)).map (tetrahedronSide 0).op R₂)
    (hR₂' : ∀ u, ((F.obj (1 : ℕ)).obj (op partObjIndex)).map (tetrahedronSide' u).op R₂ =
      ((F.obj (1 : ℕ)).map (cutPart d).op).app (op ⦋1⦌) (s₂ u))
    (hκ' : ((F.obj (1 : ℕ)).obj (op partObjIndex)).map (tetrahedronSide 1).op R₂ =
      ((F.obj (1 : ℕ)).map (cutPart d).op).app (op ⦋1⦌) κ)
    (h₁ : ∀ u, HasUnitFaceFamily 1 F cutSteps (SSet.yonedaEquiv.symm (s₁ u)))
    (h₂ : ∀ u, HasUnitFaceFamily 1 F cutSteps (SSet.yonedaEquiv.symm (s₂ u)))
    (hκ : HasUnitFaceFamily 1 F cutSteps (SSet.yonedaEquiv.symm κ)) :
    let part := fun γ : Δ[1] ⟶ (closedCells 1 (n := 2) A').obj (op cutSteps) =>
      γ ≫ (closedCells 1 (n := 2) A').map (partSide d).op
    ∃ (hd : closedCells.HasUnitFaces 1 (n := 2) F
          ((consFunctor 1).obj (⦋1⦌, bandIndex))
          (((F.obj (1 : ℕ)).map (partFace d).op).app (op ⦋0⦌) p))
      (c : ((closedCells 1 (n := 2) A').obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) _⦋0⦌)
      (Γ : Δ[1] ⟶ (closedCells 1 (n := 2) A').obj (op ((consFunctor 1).obj (⦋1⦌, bandIndex))))
      (S₁ S₂ : Δ[1] ⊗ Δ[1] ⟶
        (closedCells 1 (n := 2) A').obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))),
      (intervalVertex 0 ≫ Γ = SSet.const
          (((closedCellsMap 1 α).app (op ((consFunctor 1).obj (⦋1⦌, bandIndex)))).app (op ⦋0⦌)
            (closedCells.ofCell 1 (n := 2) F _ _ hd)) ∧
        intervalVertex 1 ≫ Γ = SSet.const
          (((closedCells 1 (n := 2) A').map bandCollapse.op).app (op ⦋0⦌) c) ∧
        Γ ≫ (closedCells 1 (n := 2) A').map (bandEnd 0).op = part (avoidingFamily α _ (h₁ i))) ∧
      (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ S₁ =
          SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) ≫
            part (avoidingFamily α _ (h₁ i.rev)) ∧
        lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i.rev)) ≫ S₁ =
          part (avoidingFamily α _ (h₁ i.rev)) ∧
        lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ S₁ =
          Γ ≫ (closedCells 1 (n := 2) A').map (bandEnd 1).op ∧
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ S₁ =
          lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ S₂) ∧
      (∀ u, lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm u)) ≫ S₂ =
        part (avoidingFamily α _ (h₂ u))) ∧
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ S₂ =
        part (avoidingFamily α _ hκ) := by
  intro part
  have hd : closedCells.HasUnitFaces 1 (n := 2) F ((consFunctor 1).obj (⦋1⦌, bandIndex))
      (((F.obj (1 : ℕ)).map (partFace d).op).app (op ⦋0⦌) p) := by
    rw [← hasUnitFaceFamily_const_iff, ← SSet.yonedaEquiv_symm_zero]
    exact hasUnitFaceFamily_face hPf _ hP₀
  refine ⟨hd, ((closedCellsMap 1 α).app _).app (op ⦋0⦌) (closedCells.ofCell 1 (n := 2) _ _ po hpu),
    avoidingFamily α P hPf, squareToTetrahedron ≫ avoidingFamily α R₁ hR₁,
    squareToTetrahedron ≫ avoidingFamily α R₂ hR₂,
    ⟨intervalVertex_comp_avoidingFamily α hPf 0 hP₀ hd, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, fun u => ?_, ?_⟩
  · refine (intervalVertex_comp_avoidingFamily α hPf 1
      (p := ((F.obj (1 : ℕ)).map (loopIndexMap 1 bandCollapse).op).app (op ⦋0⦌) po)
      (hP₁.trans (by rw [show loopIndexMap 1 bandCollapse = partCollapse from
        loopIndexMap_toZero_part])) (hpu.map_loopIndexMap _)).trans (congrArg SSet.const ?_)
    refine (congrArg _ (closedCells.map_ofCell 1 (n := 2) _ bandCollapse po hpu).symm).trans ?_
    exact congrArg (fun t => t.app (op ⦋0⦌) (closedCells.ofCell 1 (n := 2) _ _ po hpu))
      ((closedCellsMap 1 α).naturality bandCollapse.op)
  · exact (avoidingFamily_comp_map α hPf (bandEnd 0) (by rw [loopIndexMap_bandEnd]; exact hside)
      (hasUnitFaceFamily_restrict (h₁ i) (partSide d) rfl)).trans
      (avoidingFamily_comp_map α (h₁ i) (partSide d) rfl _).symm
  · rw [(lift_comp_avoidingFamily α hR₁ 0).1]
    refine Eq.trans ?_ ((congrArg (SSet.stdSimplex.map _ ≫ ·)
      (avoidingFamily_comp_map α (h₁ i.rev) (partSide d) rfl
        (hasUnitFaceFamily_restrict (h₁ i.rev) (partSide d) rfl))).trans
      (map_comp_avoidingFamily α _ _ hR₁₀.symm (hasUnitFaceFamily_face hR₁ _ rfl))).symm
    rfl
  · rw [(lift_comp_avoidingFamily α hR₁ i.rev).2]
    exact (avoidingFamily_comp_map α (h₁ i.rev) (partSide d) hR₁r.symm _).symm
  · rw [(lift_comp_avoidingFamily α hR₁ i).2]
    exact (avoidingFamily_comp_map α hPf (bandEnd 1)
      (by rw [loopIndexMap_bandEnd]; exact hR₁i.symm) _).symm
  · rw [(lift_comp_avoidingFamily α hR₁ 1).1]
    exact (avoidingFamily_congr α _ hmid _).trans (lift_comp_avoidingFamily α hR₂ 0).1.symm
  · rw [(lift_comp_avoidingFamily α hR₂ u).2]
    exact (avoidingFamily_comp_map α (h₂ u) (partSide d) (hR₂' u).symm _).symm
  · rw [(lift_comp_avoidingFamily α hR₂ 1).1]
    exact (avoidingFamily_comp_map α hκ (partSide d) hκ'.symm _).symm

end Cells

variable {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (2 + 1)} (α : oriented E ⟶ A')

set_option maxHeartbeats 400000 in
/-- **The squares of closed cells.**  An outer part of a step has a path over the band to the
degeneracy of an object, with the part of a first cut shift at the start of the band, and two
squares between its end of the band, the parts of the cut shifts and the part of the moving
level. -/
theorem exists_outerPaths {i : Fin 2} {p : (((oriented E).obj (1 : ℕ)).obj (op stepIndex)) _⦋0⦌}
    {s₁ s₂ : Fin 2 → (((oriented E).obj (1 : ℕ)).obj (op (loopIndex 1 cutSteps))) _⦋1⦌}
    {κ : (((oriented E).obj (1 : ℕ)).obj (op (loopIndex 1 cutSteps))) _⦋1⦌} {d : ⦋1⦌ ⟶ ⦋3⦌}
    (h : HasOuterSquares i p s₁ s₂ κ d)
    (h₁ : ∀ u, HasUnitFaceFamily 1 (oriented E) cutSteps (SSet.yonedaEquiv.symm (s₁ u)))
    (h₂ : ∀ u, HasUnitFaceFamily 1 (oriented E) cutSteps (SSet.yonedaEquiv.symm (s₂ u)))
    (hκ : HasUnitFaceFamily 1 (oriented E) cutSteps (SSet.yonedaEquiv.symm κ)) :
    let part := fun γ : Δ[1] ⟶ (closedCells 1 (n := 2) A').obj (op cutSteps) =>
      γ ≫ (closedCells 1 (n := 2) A').map (partSide d).op
    ∃ (hd : closedCells.HasUnitFaces 1 (n := 2) (oriented E)
          ((consFunctor 1).obj (⦋1⦌, bandIndex))
          ((((oriented E).obj (1 : ℕ)).map (partFace d).op).app (op ⦋0⦌) p))
      (c : ((closedCells 1 (n := 2) A').obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) _⦋0⦌)
      (Γ : Δ[1] ⟶ (closedCells 1 (n := 2) A').obj (op ((consFunctor 1).obj (⦋1⦌, bandIndex))))
      (S₁ S₂ : Δ[1] ⊗ Δ[1] ⟶
        (closedCells 1 (n := 2) A').obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))),
      (intervalVertex 0 ≫ Γ = SSet.const
          (((closedCellsMap 1 α).app (op ((consFunctor 1).obj (⦋1⦌, bandIndex)))).app (op ⦋0⦌)
            (closedCells.ofCell 1 (n := 2) (oriented E) _ _ hd)) ∧
        intervalVertex 1 ≫ Γ = SSet.const
          (((closedCells 1 (n := 2) A').map bandCollapse.op).app (op ⦋0⦌) c) ∧
        Γ ≫ (closedCells 1 (n := 2) A').map (bandEnd 0).op = part (avoidingFamily α _ (h₁ i))) ∧
      (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ S₁ =
          SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) ≫
            part (avoidingFamily α _ (h₁ i.rev)) ∧
        lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i.rev)) ≫ S₁ =
          part (avoidingFamily α _ (h₁ i.rev)) ∧
        lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ S₁ =
          Γ ≫ (closedCells 1 (n := 2) A').map (bandEnd 1).op ∧
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ S₁ =
          lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ S₂) ∧
      (∀ u, lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm u)) ≫ S₂ =
        part (avoidingFamily α _ (h₂ u))) ∧
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ S₂ =
        part (avoidingFamily α _ hκ) := by
  obtain ⟨po, P, R₁, R₂, ⟨hP₀, hP₁, hpo, hP⟩, hside, hR₁, hR₂, h₀, hr, hi, hmid, hS, hend⟩ := h
  exact exists_squarePaths α (hasUnitFaces_of_avoids hpo) (hasUnitFaceFamily_of_avoids hP)
    (hasUnitFaceFamily_of_avoids hR₁) (hasUnitFaceFamily_of_avoids hR₂) hP₀ hP₁ hside h₀ hr hi
    hmid hS hend h₁ h₂ hκ

section Classes

variable {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z}
  (φ₀ : (closedCells 1 (n := 2) A').obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))) ⟶ Z _⦋0⦌)
  (φ₁ : (closedCells 1 (n := 2) A').obj (op ((consFunctor 1).obj (⦋1⦌, bandIndex))) ⟶ Z _⦋1⦌)
  (hend : ∀ v, φ₁ ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op =
    (closedCells 1 (n := 2) A').map (bandEnd v).op ≫ φ₀)
  (hcollapse : (closedCells 1 (n := 2) A').map bandCollapse.op ≫ φ₁ = φ₀ ≫ Z.σ 0)
  {p : (((oriented E).obj (1 : ℕ)).obj (op stepIndex)) _⦋0⦌}
  {s₁ s₂ : Fin 2 → (((oriented E).obj (1 : ℕ)).obj (op (loopIndex 1 cutSteps))) _⦋1⦌}
  {κ : (((oriented E).obj (1 : ℕ)).obj (op (loopIndex 1 cutSteps))) _⦋1⦌} {d : ⦋1⦌ ⟶ ⦋3⦌}
  (h₁ : ∀ u, HasUnitFaceFamily 1 (oriented E) cutSteps (SSet.yonedaEquiv.symm (s₁ u)))
  (h₂ : ∀ u, HasUnitFaceFamily 1 (oriented E) cutSteps (SSet.yonedaEquiv.symm (s₂ u)))
  (hκ : HasUnitFaceFamily 1 (oriented E) cutSteps (SSet.yonedaEquiv.symm κ))
  (hd : closedCells.HasUnitFaces 1 (n := 2) (oriented E) ((consFunctor 1).obj (⦋1⦌, bandIndex))
    ((((oriented E).obj (1 : ℕ)).map (partFace d).op).app (op ⦋0⦌) p))

/-- The class of a part of a path over four values, in cells. -/
abbrev partArrow (d : ⦋1⦌ ⟶ ⦋3⦌)
    (γ : Δ[1] ⟶ (closedCells 1 (n := 2) A').obj (op cutSteps)) : HoArrow Z :=
  (pathArrow ((γ ≫ (closedCells 1 (n := 2) A').map (partSide d).op) ≫ φ₀)).map (constMap Z)

/-- The class of a part of a step, in cells. -/
abbrev stepPartArrow : HoArrow Z :=
  HoArrow.ofEdge (φ₁.app (op ⦋0⦌)
    (((closedCellsMap 1 α).app (op ((consFunctor 1).obj (⦋1⦌, bandIndex)))).app (op ⦋0⦌)
      (closedCells.ofCell 1 (n := 2) (oriented E) _ _ hd)))

variable {x₀ x₁ m₀ m₁ y₀ y₁ : HoPoint hZ} (a₀ : x₀ ⟶ m₀) (a₁ : x₁ ⟶ m₁) (b₀ : m₀ ⟶ y₀)
  (b₁ : m₁ ⟶ y₁) (k : y₀ ⟶ y₁)
  (ha₀ : HoPoint.arrow a₀ = partArrow φ₀ d (avoidingFamily α _ (h₁ 0)))
  (ha₁ : HoPoint.arrow a₁ = partArrow φ₀ d (avoidingFamily α _ (h₁ 1)))
  (hb₀ : HoPoint.arrow b₀ = partArrow φ₀ d (avoidingFamily α _ (h₂ 0)))
  (hb₁ : HoPoint.arrow b₁ = partArrow φ₀ d (avoidingFamily α _ (h₂ 1)))
  (hk : HoPoint.arrow k = partArrow φ₀ d (avoidingFamily α _ hκ))

include hend hcollapse ha₀ ha₁ hb₀ hb₁ hk in
/-- **An outer part of a forward step in cells**: the class of the part followed by the shifts at
the upper level is the shifts at the lower level followed by the moving level. -/
theorem comp_eq_of_outerSquares_forward (h : HasOuterSquares 0 p s₁ s₂ κ d) (f : x₀ ⟶ x₁)
    (hf : HoPoint.arrow f = stepPartArrow α φ₁ hd) : f ≫ a₁ ≫ b₁ = a₀ ≫ b₀ ≫ k := by
  obtain ⟨hd', c, Γ, S₁, S₂, ⟨hΓ₀, hΓ₁, hΓ⟩, ⟨hz, hS₁r, hS₁i, hmid⟩, hS₂, hS₂k⟩ :=
    exists_outerPaths α h h₁ h₂ hκ
  have hu : (Γ ≫ φ₁) ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      (avoidingFamily α _ (h₁ 0) ≫ (closedCells 1 (n := 2) A').map (partSide d).op) ≫ φ₀ := by
    rw [Category.assoc, hend, ← Category.assoc, hΓ]
  have hz' : ∃ z, lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ S₁ ≫ φ₀ =
      SSet.const z := by
    rw [← Category.assoc, hz, Category.assoc]
    exact ⟨_, (congrArg (· ≫ _) (HoPoint.stdSimplex_map_const 0)).trans (SSet.const_comp _ _)⟩
  obtain ⟨z, hz'⟩ := hz'
  refine HoPoint.comp_eq_of_forwardSquares a₀ a₁ b₀ b₁ k (Γ := Γ ≫ φ₁) (S₁ := S₁ ≫ φ₀)
    (S₂ := S₂ ≫ φ₀) (c := φ₀.app (op ⦋0⦌) c) (z := z) ?_ ?_ ?_ ?_ ?_ ?_ ?_ f hf ?_ ?_ ?_
  · rw [← Category.assoc, hΓ₀, SSet.const_comp]
  · rw [← Category.assoc, hΓ₁, SSet.const_comp]
    exact congrArg SSet.const (congrArg (fun t => t.app (op ⦋0⦌) c) hcollapse)
  · exact hz'
  · rw [← Category.assoc, hmid, Category.assoc]
  · rw [← Category.assoc, hS₂, hb₀]
  · rw [← Category.assoc, hS₂, hb₁]
  · rw [← Category.assoc, hS₂k, hk]
  · rw [hu, ha₀]
  · rw [← Category.assoc, hS₁i, Category.assoc, Category.assoc, hend]
  · rw [← Category.assoc, show (1 : Fin 2) = (0 : Fin 2).rev from rfl, hS₁r]
    exact ha₁

include hend hcollapse ha₀ ha₁ hb₀ hb₁ hk in
/-- **An outer part of a reversed step in cells**: the class of the part followed by the shifts at
the lower level and the moving level is the shifts at the upper level. -/
theorem comp_eq_of_outerSquares_reversed (h : HasOuterSquares 1 p s₁ s₂ κ d) (f : x₁ ⟶ x₀)
    (hf : HoPoint.arrow f = stepPartArrow α φ₁ hd) : f ≫ a₀ ≫ b₀ ≫ k = a₁ ≫ b₁ := by
  obtain ⟨hd', c, Γ, S₁, S₂, ⟨hΓ₀, hΓ₁, hΓ⟩, ⟨hz, hS₁r, hS₁i, hmid⟩, hS₂, hS₂k⟩ :=
    exists_outerPaths α h h₁ h₂ hκ
  have hu : (Γ ≫ φ₁) ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      (avoidingFamily α _ (h₁ 1) ≫ (closedCells 1 (n := 2) A').map (partSide d).op) ≫ φ₀ := by
    rw [Category.assoc, hend, ← Category.assoc, hΓ]
  have hz' : ∃ z, lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ S₁ ≫ φ₀ =
      SSet.const z := by
    rw [← Category.assoc, hz, Category.assoc]
    exact ⟨_, (congrArg (· ≫ _) (HoPoint.stdSimplex_map_const 0)).trans (SSet.const_comp _ _)⟩
  obtain ⟨z, hz'⟩ := hz'
  refine HoPoint.comp_eq_of_reversedSquares a₀ a₁ b₀ b₁ k (Γ := Γ ≫ φ₁) (S₁ := S₁ ≫ φ₀)
    (S₂ := S₂ ≫ φ₀) (c := φ₀.app (op ⦋0⦌) c) (z := z) ?_ ?_ ?_ ?_ ?_ ?_ ?_ f hf ?_ ?_ ?_
  · rw [← Category.assoc, hΓ₀, SSet.const_comp]
  · rw [← Category.assoc, hΓ₁, SSet.const_comp]
    exact congrArg SSet.const (congrArg (fun t => t.app (op ⦋0⦌) c) hcollapse)
  · exact hz'
  · rw [← Category.assoc, hmid, Category.assoc]
  · rw [← Category.assoc, hS₂, hb₀]
  · rw [← Category.assoc, hS₂, hb₁]
  · rw [← Category.assoc, hS₂k, hk]
  · rw [hu, ha₁]
  · rw [← Category.assoc, hS₁i, Category.assoc, Category.assoc, hend]
  · rw [← Category.assoc, show (0 : Fin 2) = (1 : Fin 2).rev from rfl, hS₁r]
    exact ha₀

end Classes

end Handles.Tower

end FusionFieldTheory
