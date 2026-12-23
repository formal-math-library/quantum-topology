import Canon.Geometry.Manifold.GeometricStructure.Pseudogroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space


namespace PseudogroupRegimes

open Set Filter Topology

attribute [local instance] AffineEquiv.applyMulAction IsometryEquiv.applyMulAction
  LinearIsometryEquiv.sphereMulAction


theorem piecewiseLinear_of_affineMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {f : E → E} (a : E →ᵃ[ℝ] E) (hf : ∀ x, f x = a x) {u : Set E}
    (hc : ContinuousOn f u) : (piecewiseLinearPregroupoid E).property f u :=
  ⟨hc, fun x _ => isPiecewiseAffineAt_of_eqOn a (fun y _ => hf y) x⟩

theorem addLeft_mem_piecewiseLinearGroupoid {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] (v : E) :
    (Homeomorph.addLeft v).toOpenPartialHomeomorph ∈ (piecewiseLinearGroupoid E).members := by
  show _ ∈ (piecewiseLinearPregroupoid E).groupoid
  exact mem_groupoid_of_pregroupoid.2
    ⟨piecewiseLinear_of_affineMap (AffineEquiv.constVAdd ℝ E v).toAffineMap
        (fun _ => rfl)
        (Homeomorph.addLeft v).toOpenPartialHomeomorph.continuousOn,
      piecewiseLinear_of_affineMap (AffineEquiv.constVAdd ℝ E (-v)).toAffineMap
        (fun _ => rfl)
        (Homeomorph.addLeft v).toOpenPartialHomeomorph.symm.continuousOn⟩


theorem piecewiseLinear_addLeft_euclidean (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    (piecewiseLinearPregroupoid (EuclideanSpace ℝ (Fin n))).property (fun x => v + x) univ :=
  piecewiseLinear_of_affineMap (AffineEquiv.constVAdd ℝ _ v).toAffineMap (fun _ => rfl)
    (continuous_const.add continuous_id).continuousOn

theorem piecewiseLinear_addLeft_seq (v : ℕ → ℝ) :
    (piecewiseLinearPregroupoid (ℕ → ℝ)).property (fun x => v + x) univ :=
  piecewiseLinear_of_affineMap (AffineEquiv.constVAdd ℝ _ v).toAffineMap (fun _ => rfl)
    (continuous_const.add continuous_id).continuousOn

theorem addLeft_mem_piecewiseLinearGroupoid_euclidean (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    (Homeomorph.addLeft v).toOpenPartialHomeomorph ∈
      (piecewiseLinearGroupoid (EuclideanSpace ℝ (Fin n))).members :=
  addLeft_mem_piecewiseLinearGroupoid v

theorem addLeft_mem_piecewiseLinearGroupoid_seq (v : ℕ → ℝ) :
    (Homeomorph.addLeft v).toOpenPartialHomeomorph ∈ (piecewiseLinearGroupoid (ℕ → ℝ)).members :=
  addLeft_mem_piecewiseLinearGroupoid v


theorem affineStructure_locally_euclidean (n : ℕ) (M : Type*) [TopologicalSpace M]
    (S : AffineStructure (EuclideanSpace ℝ (Fin n)) M) (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧
      Nonempty (U ≃ₜ V) := by
  obtain ⟨φ, hφ, hx⟩ := S.exists_mem_source x
  exact ⟨φ.source, S.isOpen_source φ hφ, hx, φ.target, S.isOpen_target φ hφ,
    ⟨φ.toHomeomorphSourceTarget⟩⟩

theorem nonempty_affineStructure_euclidean (n : ℕ) :
    Nonempty (AffineStructure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :=
  ⟨{ atlas := {PartialHomeomorph.refl _}
     isOpen_source := by rintro φ rfl; exact isOpen_univ
     target_subset_closure_interior := by
       rintro φ rfl y -
       show y ∈ closure (interior univ)
       rw [interior_univ, closure_univ]
       exact mem_univ y
     exists_mem_source := fun x => ⟨_, rfl, mem_univ x⟩
     transition := by
       rintro φ rfl ψ rfl x -
       exact ⟨1, Eventually.of_forall fun y =>
         (one_smul (EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) _).symm⟩
     isOpen_target := by rintro φ rfl; exact isOpen_univ }⟩

theorem nonempty_affineStructure_seq : Nonempty (AffineStructure (ℕ → ℝ) (ℕ → ℝ)) :=
  ⟨{ atlas := {PartialHomeomorph.refl _}
     isOpen_source := by rintro φ rfl; exact isOpen_univ
     target_subset_closure_interior := by
       rintro φ rfl y -
       show y ∈ closure (interior univ)
       rw [interior_univ, closure_univ]
       exact mem_univ y
     exists_mem_source := fun x => ⟨_, rfl, mem_univ x⟩
     transition := by
       rintro φ rfl ψ rfl x -
       exact ⟨1, Eventually.of_forall fun y => (one_smul ((ℕ → ℝ) ≃ᵃ[ℝ] (ℕ → ℝ)) _).symm⟩
     isOpen_target := by rintro φ rfl; exact isOpen_univ }⟩


theorem euclideanStructure_locally_euclidean (n : ℕ) (M : Type*) [TopologicalSpace M]
    (S : EuclideanStructure (EuclideanSpace ℝ (Fin n)) M) (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧
      Nonempty (U ≃ₜ V) := by
  obtain ⟨φ, hφ, hx⟩ := S.exists_mem_source x
  exact ⟨φ.source, S.isOpen_source φ hφ, hx, φ.target, S.isOpen_target φ hφ,
    ⟨φ.toHomeomorphSourceTarget⟩⟩

theorem nonempty_euclideanStructure_euclidean (n : ℕ) :
    Nonempty (EuclideanStructure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :=
  ⟨{ atlas := {PartialHomeomorph.refl _}
     isOpen_source := by rintro φ rfl; exact isOpen_univ
     target_subset_closure_interior := by
       rintro φ rfl y -
       show y ∈ closure (interior univ)
       rw [interior_univ, closure_univ]
       exact mem_univ y
     exists_mem_source := fun x => ⟨_, rfl, mem_univ x⟩
     transition := by
       rintro φ rfl ψ rfl x -
       exact ⟨1, Eventually.of_forall fun y =>
         (one_smul (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) _).symm⟩
     isOpen_target := by rintro φ rfl; exact isOpen_univ }⟩

theorem nonempty_euclideanStructure_l2 :
    Nonempty (EuclideanStructure (lp (fun _ : ℕ => ℝ) 2) (lp (fun _ : ℕ => ℝ) 2)) :=
  ⟨{ atlas := {PartialHomeomorph.refl _}
     isOpen_source := by rintro φ rfl; exact isOpen_univ
     target_subset_closure_interior := by
       rintro φ rfl y -
       show y ∈ closure (interior univ)
       rw [interior_univ, closure_univ]
       exact mem_univ y
     exists_mem_source := fun x => ⟨_, rfl, mem_univ x⟩
     transition := by
       rintro φ rfl ψ rfl x -
       exact ⟨1, Eventually.of_forall fun y =>
         (one_smul (lp (fun _ : ℕ => ℝ) 2 ≃ᵢ lp (fun _ : ℕ => ℝ) 2) _).symm⟩
     isOpen_target := by rintro φ rfl; exact isOpen_univ }⟩


end PseudogroupRegimes
