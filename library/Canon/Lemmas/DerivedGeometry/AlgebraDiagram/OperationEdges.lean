import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.Algebras
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.ModuleOperations
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.VectRigid.StrictOperators
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.NFinIsofibration
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Universal multilinear maps of modules give coCartesian edges

When over every position the multilinear map of a map of tuples of modules makes its target the
tensor product of the inputs, the map gives a coCartesian edge of connective complexes.

## Main definitions and results

* `DerivedGeometry.coordsTupleHom`: linear maps of coordinates as maps of tuples.
* `DerivedGeometry.isCoCartesianEdge_moduleTupleHom`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [Field k]

section Coordinates

variable {m : ℕ}

/-- A tuple of complexes free on given sets, in degree zero. -/
noncomputable abbrev coordsTuple (I : Fin m → Type u) : SemifreeOperators (groundAlgebra k) :=
  ⟨FinPtd.of.{u} m, fun j => SemifreeModule.free _ fun _ : I j => (0 : ℤ)⟩

theorem coords_d {I : Type u} (x : (SemifreeModule.free (groundAlgebra k).obj
    fun _ : I => (0 : ℤ)).toDGModule.carrier) :
    (SemifreeModule.free (groundAlgebra k).obj fun _ : I => (0 : ℤ)).toDGModule.d x = 0 := by
  show SemifreeModule.extendD _ (fun _ => 0) x = 0
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i c =>
    rw [SemifreeModule.extendD_single, smul_zero, add_zero]
    exact Finsupp.single_zero i

theorem mem_coords_zero {I : Type u} (x : (SemifreeModule.free (groundAlgebra k).obj
    fun _ : I => (0 : ℤ)).toDGModule.carrier) :
    x ∈ (SemifreeModule.free (groundAlgebra k).obj fun _ : I => (0 : ℤ)).toDGModule.deg 0 := by
  intro i
  show (_ : k) ∈ groundDeg k (0 - 0)
  simp [groundDeg]

theorem eq_zero_of_mem_coords {I : Type u} {n : ℤ} (hn : n ≠ 0)
    {x : (SemifreeModule.free (groundAlgebra k).obj fun _ : I => (0 : ℤ)).toDGModule.carrier}
    (hx : x ∈ (SemifreeModule.free (groundAlgebra k).obj fun _ : I => (0 : ℤ)).toDGModule.deg n) :
    x = 0 :=
  Finsupp.ext fun i => eq_zero_of_mem_groundDeg k (n := n - 0) (by rwa [sub_zero]) (hx i)

variable {I J K : Fin m → Type u}

/-- Linear maps of coordinates, as a map of tuples. -/
noncomputable def coordsTupleHom (f : ∀ j, (I j →₀ k) →ₗ[k] (J j →₀ k)) :
    (coordsTuple I : SemifreeOperators (groundAlgebra k)) ⟶ coordsTuple J :=
  ⟨{ algHom := 𝟙 _
     indexHom := 𝟙 _
     maps := fun j => MultilinearMap.ofSemilinear (𝟙 (groundAlgebra k).obj)
       (fun a => (SemifreeModule.free (groundAlgebra k).obj
         fun _ : I a => (0 : ℤ)).toDGModule) j (ModuleTuple.fibre_id j) _ (f j).toAddMonoidHom
       (fun {n u} hu => by
         by_cases hn : n = 0
         · subst hn; exact mem_coords_zero _
         · obtain rfl : u = 0 := eq_zero_of_mem_coords hn hu
           exact (congrArg (· ∈ _) (map_zero (f j).toAddMonoidHom)).mpr (zero_mem _))
       (fun r u => map_smul (f j) (show k from r) _)
       (fun u => (congrArg (f j).toAddMonoidHom (coords_d u)).trans
         ((map_zero (f j).toAddMonoidHom).trans (coords_d _).symm)) }, rfl⟩

theorem coordsTupleHom_toFun (f : ∀ j, (I j →₀ k) →ₗ[k] (J j →₀ k)) (j : Fin m)
    (x : ∀ a, ((coordsTuple I : SemifreeOperators (groundAlgebra k)).obj a).toDGModule.Homog) :
    ((coordsTupleHom f).1.maps j).toFun x = f j (x j).val :=
  rfl

theorem coordsTupleHom_comp (f : ∀ j, (I j →₀ k) →ₗ[k] (J j →₀ k))
    (g : ∀ j, (J j →₀ k) →ₗ[k] (K j →₀ k)) :
    coordsTupleHom f ≫ coordsTupleHom g = coordsTupleHom fun j => (g j).comp (f j) := by
  refine Subtype.ext (ModuleTuple.Hom.ext (Category.id_comp _) (Category.id_comp _) fun j x => ?_)
  let α : FinPtd.of.{u} m ⟶ FinPtd.of m := 𝟙 _
  refine (congrArg (fun c : ℤ => ((c.negOnePow : ℤˣ) : ℤ) • g j (f j (x j).val))
    (Koszul.crossing_id_eq_zero _ _ : Koszul.crossing α _ _ = 0)).trans ?_
  rw [Int.negOnePow_zero, Units.val_one, one_smul]
  rfl

theorem coordsTupleHom_id :
    coordsTupleHom (fun j => (LinearMap.id : (I j →₀ k) →ₗ[k] (I j →₀ k))) = 𝟙 _ :=
  Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl)

/-- Equivalences of coordinates give isomorphisms of tuples. -/
theorem isIso_coordsTupleHom (f : ∀ j, (I j →₀ k) ≃ₗ[k] (J j →₀ k)) :
    IsIso (coordsTupleHom fun j => (f j).toLinearMap) :=
  ⟨coordsTupleHom fun j => (f j).symm.toLinearMap,
    by rw [coordsTupleHom_comp]; simp only [LinearEquiv.symm_comp, coordsTupleHom_id],
    by rw [coordsTupleHom_comp]; simp only [LinearEquiv.comp_symm, coordsTupleHom_id]⟩

end Coordinates

section CoCartesian

variable [CharZero k] {n m : ℕ} {V : Fin n → ModuleCat.{u} k} {W : Fin m → ModuleCat.{u} k}
  (α : FinPtd.of.{u} n ⟶ FinPtd.of m)

/-- The modules over the ground algebra are an inner fibration over pointed finite sets. -/
theorem innerFibration_modProj_ground :
    SSet.InnerFibration (modProj (algebraVertex (groundSemifree k))) :=
  (isSymmetricMonoidal_modProj (groundSemifree k)).isCoCartesianFibration.1

/-- An invertible map of tuples gives a coCartesian edge. -/
theorem isCoCartesianEdge_of_isIso {X Y : SemifreeOperators (groundAlgebra k)} (F : X ⟶ Y)
    [IsIso F] : IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k)))
      ((constantForms (groundSemifree k)).app (op ⦋1⦌) (ComposableArrows.mk₁ F)) := by
  have := innerFibration_modProj_ground (k := k)
  obtain ⟨I⟩ := nerve.nonempty_invStruct_edgeMk F
  have : SSet.Quasicategory NFin.{u + 1} := inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u + 1}))
  exact isCoCartesianEdge_of_invStruct _ ⟨(I.map (constantForms (groundSemifree k))).ofEq rfl⟩

/-- A composite with an invertible map of tuples of a coCartesian map is coCartesian. -/
theorem isCoCartesianEdge_comp_isIso {X Y Z : SemifreeOperators (groundAlgebra k)} (F : X ⟶ Y)
    (G : Y ⟶ Z) [IsIso G] (hF : IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k)))
      ((constantForms (groundSemifree k)).app (op ⦋1⦌) (ComposableArrows.mk₁ F))) :
    IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k)))
      ((constantForms (groundSemifree k)).app (op ⦋1⦌) (ComposableArrows.mk₁ (F ≫ G))) := by
  have hp := innerFibration_modProj_ground (k := k)
  have : SSet.Quasicategory NFin.{u + 1} := inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u + 1}))
  obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff F G (F ≫ G)).2 rfl
  let t := s.map (constantForms (groundSemifree k))
  have h := IsCoCartesianEdge.long_of_triangle (p := modProj (algebraVertex (groundSemifree k))) hp
    t.simplex (t.d₂.symm ▸ hF) (t.d₀.symm ▸ isCoCartesianEdge_of_isIso G)
  exact (congrArg (IsCoCartesianEdge _) t.d₁).mp h

/-- **Universal multilinear maps give coCartesian edges.** -/
theorem isCoCartesianEdge_moduleTupleHom
    (μ : ∀ j, _root_.MultilinearMap k (fun a : fibre α j => V a) (W j))
    (hμ : ∀ j, Function.Bijective (PiTensorProduct.lift (μ j))) :
    IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k)))
      ((constantForms (groundSemifree k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (moduleTupleHom α μ))) := by
  let X : SemifreeOperators (groundAlgebra k) := moduleTuple n V
  let I : Fin m → Type u := fun j => Gens X.obj (fibre α j)
  let B : ∀ j, Module.Basis (I j) k (W j) := fun j =>
    (Basis.piTensorProduct fun a : fibre α j => Module.Free.chooseBasis k (V a)).map
      (LinearEquiv.ofBijective (PiTensorProduct.lift (μ j)) (hμ j))
  let e : ∀ j, (I j →₀ k) ≃ₗ[k] (Module.Free.ChooseBasisIndex k (W j) →₀ k) := fun j =>
    (B j).repr.symm.trans (Module.Free.chooseBasis k (W j)).repr
  let F : X ⟶ coordsTuple I :=
    freeHom (fun _ _ => rfl) α (fun j i => Finsupp.single i (1 : k))
      (fun j i => by
        rw [Finset.sum_eq_zero fun a ha => by rw [genTuple_of_mem i ha]; rfl]
        exact mem_coords_zero _)
      fun j i => coords_d _
  let G : (coordsTuple I : SemifreeOperators (groundAlgebra k)) ⟶ moduleTuple m W :=
    coordsTupleHom fun j => (e j).toLinearMap
  have : IsIso G := isIso_coordsTupleHom e
  have hF : ∀ (j : Fin m) (i : Gens X.obj (fibre α j)),
      (F.1.maps j).toFun (genTuple i) = Finsupp.single i (1 : k) :=
    fun j i => freeHom_gen (X := X) (Y := coordsTuple I) (fun _ _ => rfl) α
      (fun j i => Finsupp.single i (1 : k)) _ _ j i
  have hFG : F ≫ G = moduleTupleHom α μ := by
    refine SemifreeOperators.hom_ext_gen (Category.comp_id _) fun j i => ?_
    have hα : (F ≫ G).1.indexHom = α := Category.comp_id _
    let i' : Gens X.obj (fibre α j) := fun a =>
      i ⟨a.1, (congrArg (fun β => a.1 ∈ fibre β j) hα).mpr a.2⟩
    have hi : genTuple i = genTuple i' := funext fun a => by
      by_cases ha : a ∈ fibre α j
      · rw [genTuple_of_mem i' ha,
          genTuple_of_mem i ((congrArg (fun β => a ∈ fibre β j) hα).mpr ha)]
      · rw [genTuple_of_notMem i' ha,
          genTuple_of_notMem i fun h => ha ((congrArg (fun β => a ∈ fibre β j) hα).mp h)]
    refine ((congrArg (fun y => ((F ≫ G).1.maps j).toFun y) hi).trans ?_).trans
      (congrArg (fun y => ((moduleTupleHom α μ).1.maps j).toFun y) hi).symm
    refine (moduleTuple_comp_toFun F G j _).trans ?_
    change ((crossing α _ _).negOnePow : ℤ) • e j ((F.1.maps j).toFun (genTuple i')) =
      moduleToCoords (W j) (μ j (inputs _ (genTuple i')))
    refine (crossing_smul_eq _ _ _ fun a ha h => absurd (by
      by_cases ha' : a ∈ fibre α j
      · rw [genTuple_of_mem i' ha']; rfl
      · rw [genTuple_of_notMem i' ha']) h).trans ?_
    refine (congrArg (e j) (hF j i')).trans ?_
    refine congrArg (moduleToCoords (W j)) ?_
    refine ((B j).repr_symm_single_one i').trans ?_
    refine ((Module.Basis.map_apply _ _ _).trans
      (congrArg _ (Basis.piTensorProduct_apply _ i'))).trans ?_
    refine (PiTensorProduct.lift.tprod _).trans (congrArg (μ j) (funext fun a => ?_))
    change _ = moduleOfCoords (V a) (genTuple i' a.1).val
    rw [genTuple_of_mem i' a.2]
    exact ((Module.Free.chooseBasis k (V a)).repr_symm_single_one (i' a)).symm
  rw [← hFG]
  refine isCoCartesianEdge_comp_isIso F G ?_
  exact isCoCartesianEdge_strictEdge (groundSemifree k) F (fun _ => Equiv.refl _) fun j i =>
    DGModule.Homog.ext (show ∑ a ∈ fibre α j, (genTuple (M := X.obj) i a).degree = 0 from
        Finset.sum_eq_zero fun a ha => by rw [genTuple_of_mem i ha]; rfl)
      (hF j i)

end CoCartesian

end DerivedGeometry
