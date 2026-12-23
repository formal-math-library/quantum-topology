/-
The p₁-structure of a reversed surface, and those of a cylinder with both ends incoming.
-/
import Canon.Bordism.Bend
import Canon.Bordism.P1.Cylinder
import Canon.Lemmas.Bordism.P1.EndVector
import Canon.Lemmas.Manifold.P1Structure

/-!
# Reversed p₁-structures and bent cylinders

Turning the line around makes a p₁-structure of a surface one of the reversed surface.  It is the
structure of the end of a cylinder that is bent to the incoming side.

## Main definitions

* `Manifold.P1Lift.reverse α`: the p₁-lift for the reversed orientation.

## Main results

* `BordismB.toFun_bendOut_inl`, `BordismB.toFun_bendOut_inr`: the p₁-structure of a cylinder at the
  two parts of the end of the bent cylinder.
-/

open Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.P1Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {o : Orientation I M}

/-- The p₁-lift for the reversed orientation that turns the line around. -/
def reverse (α : P1Lift o 1) : P1Lift (-o) 1 where
  toFun x := α.toFun x ∘ₗ LinearMap.prodMap (-LinearMap.id) LinearMap.id
  continuous_toFun := α.continuous_toFun.comp (continuous_fst.neg.prodMk continuous_snd)
  add_finrank := α.add_finrank
  det_sign x b := by
    obtain ⟨r, hr, hr', hd⟩ := α.det_sign x b
    refine ⟨-r, neg_ne_zero.2 hr, ?_, ?_⟩
    · have h1 : 0 < -r ↔ ¬ 0 < r := by
        rw [neg_pos, not_lt]
        exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hr⟩
      have h2 : ¬b.orientation = o.toFun x ↔ b.orientation = -o.toFun x := by
        rw [← ne_eq, ne_comm, b.orientation_ne_iff_eq_neg]
        have hn (y : Module.Ray ℝ (TangentSpace I x [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ)) : - -y = y :=
          neg_neg y
        exact ⟨fun h => by rw [h, hn], fun h => by rw [h, hn]⟩
      rw [h1, hr', h2]
      rfl
    · let D : Fin 3 → ℂ := fun j =>
        Fin.append (fun _ : Fin 1 => (-1 : ℂ)) (fun _ => 1) (Fin.cast α.add_finrank.symm j)
      have hD : ∏ j, D j = -1 := by
        rw [show ∏ j, D j = ∏ j, Fin.append (fun _ : Fin 1 => (-1 : ℂ))
          (fun _ : Fin (finrank ℝ E) => 1) j from (finCongr α.add_finrank.symm).prod_comp _,
          Fin.prod_univ_add]
        simp
      have key : ∀ i j, α.toFun x (LinearMap.prodMap (-LinearMap.id : _ →ₗ[ℝ] (Fin 1 → ℝ))
          (LinearMap.id : _ →ₗ[ℝ] TangentSpace I x) (stabilizedFrame α.add_finrank b j)) i =
            D j * α.toFun x (stabilizedFrame α.add_finrank b j) i := fun i j => by
        obtain ⟨j, rfl⟩ := (finSumFinEquiv.trans (finCongr α.add_finrank)).surjective j
        rcases j with a | a
        · have h : α.toFun x (-Pi.single a 1, 0) = -α.toFun x (Pi.single a 1, 0) := by
            rw [← map_neg, Prod.neg_mk, neg_zero]
          simpa [D, stabilizedFrame] using congrFun h i
        · simp [D, stabilizedFrame]
      have h := Matrix.det_mul_row D (Matrix.of fun i j =>
        α.toFun x (stabilizedFrame α.add_finrank b j) i)
      rw [hD, hd] at h
      refine Eq.trans (congrArg Matrix.det (Matrix.ext fun i j => key i j)) (h.trans ?_)
      push_cast
      ring

end Manifold.P1Lift

namespace BordismB

section ends

variable {M M' X : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M'] [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] {c : EuclideanHalfSpace 1 × M → X}
  {c' : EuclideanHalfSpace 1 × M' → X}

/-- The vectors at two joined collars, on the left. -/
theorem stableEndMap_elimCollar_inl
    (h : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ (Manifold.elimCollar c c')) (s : ℝ) (y : M)
    (u : (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 2)) :
    (stableEndMap (Manifold.elimCollar c c') s (Sum.inl y) u : EuclideanSpace ℝ (Fin 3)) =
      stableEndMap c s y u := by
  have h₁ := stableEndMap_comp_prodMap (c := Manifold.elimCollar c c') (f := Sum.inl) s y
    (h.mdifferentiable (by simp) _) ((ContMDiff.inl (n := ∞)).mdifferentiableAt (by simp)) u
  rw [mfderiv_inl_apply] at h₁
  exact h₁.symm

/-- The vectors at two joined collars, on the right. -/
theorem stableEndMap_elimCollar_inr
    (h : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ (Manifold.elimCollar c c')) (s : ℝ)
    (y : M') (u : (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 2)) :
    (stableEndMap (Manifold.elimCollar c c') s (Sum.inr y) u : EuclideanSpace ℝ (Fin 3)) =
      stableEndMap c' s y u := by
  have h₁ := stableEndMap_comp_prodMap (c := Manifold.elimCollar c c') (f := Sum.inr) s y
    (h.mdifferentiable (by simp) _) ((ContMDiff.inr (n := ∞)).mdifferentiableAt (by simp)) u
  rw [mfderiv_inr_apply] at h₁
  exact h₁.symm

/-- With the line turned around an end points the other way. -/
theorem stableEndMap_neg (s : ℝ) (y : M) (u : (Fin 1 → ℝ) × TangentSpace (𝓡 2) y) :
    stableEndMap c s y (-u.1, u.2) = stableEndMap c (-s) y u := by
  simp [stableEndMap]

end ends

section cylinder

variable (M : ClosedOrientedManifold 2)

/-- The vectors at the bent end of a cylinder. -/
theorem stableEndMap_bendOut_inl (y : M.carrier) (u : (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 2)) :
    (stableEndMap (cylinder M).bendOut.inCollar 1 (Sum.inl y) u : EuclideanSpace ℝ (Fin 3)) =
      stableEndMap (cylinder M).outCollar (-1) y (-u.1, u.2) := by
  refine (stableEndMap_elimCollar_inl (cylinder M).bendOut.isLocalDiffeomorph_inCollar 1 y u).trans
    ((stableEndMap_neg (-1) y u).trans ?_).symm
  rw [neg_neg]
  rfl

/-- The vectors at the end of a cylinder that is not bent. -/
theorem stableEndMap_bendOut_inr (y : M.carrier) (u : (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 2)) :
    (stableEndMap (cylinder M).bendOut.inCollar 1 (Sum.inr y) u : EuclideanSpace ℝ (Fin 3)) =
      stableEndMap (cylinder M).inCollar 1 y u :=
  stableEndMap_elimCollar_inr (cylinder M).bendOut.isLocalDiffeomorph_inCollar 1 y u

end cylinder

variable (M : P1Surface)

/-- At the bent end the p₁-structure of the product cylinder is that of the surface with the line
turned around. -/
theorem toFun_bendOut_inl (y : M.manifold.carrier) (u : (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 2)) :
    (P1Cobordism.cylinder M).p1Structure.toFun
        ((cylinder M.manifold).bendOut.inCollar (halfLineMk 0, Sum.inl y))
        (0, stableEndMap (cylinder M.manifold).bendOut.inCollar 1 (Sum.inl y) u) =
      M.p1Structure.reverse.toFun y u :=
  (congrArg (fun v => (P1Cobordism.cylinder M).p1Structure.toFun _ (0, v))
    (stableEndMap_bendOut_inl _ y u)).trans
      ((P1Cobordism.cylinder M).restrict_outCollar y (-u.1, u.2))

/-- At the other end it is that of the surface. -/
theorem toFun_bendOut_inr (y : M.manifold.carrier) (u : (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 2)) :
    (P1Cobordism.cylinder M).p1Structure.toFun
        ((cylinder M.manifold).bendOut.inCollar (halfLineMk 0, Sum.inr y))
        (0, stableEndMap (cylinder M.manifold).bendOut.inCollar 1 (Sum.inr y) u) =
      M.p1Structure.toFun y u :=
  (congrArg (fun v => (P1Cobordism.cylinder M).p1Structure.toFun _ (0, v))
    (stableEndMap_bendOut_inr _ y u)).trans ((P1Cobordism.cylinder M).restrict_inCollar y u)

end BordismB
