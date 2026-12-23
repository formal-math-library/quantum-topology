/-
The linear functions of the residual fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Canon.Lemmas.FieldTheory.BVBFV.Laplacian

/-!
# Linear functions of the residual fields

The pairing with a residual vector of degree `g` is a formal functional of degree `-1 - g`.

## Main results

* `BVBFV.pairingFunctional_mem`, `BVBFV.hasDegree_pairingFunctional`.
-/

universe u w

noncomputable section

namespace BVBFV

variable {V : ℤ → Type u} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {B : GradedSpace.{u}} {R : Type w} [CommRing R] [Algebra ℝ R]

/-- The linear functions of the residual fields are formal functionals. -/
theorem pairingFunctional_mem {g : ℤ} (x : V g) :
    pairingFunctional (R := R) b B x ∈
      formalFunctionals ((GradedSpace.ofDegrees V).prod B) R := by
  have h0 : ∀ (y z : ((GradedSpace.ofDegrees V).prod B).Point)
      (l : List ((GradedSpace.ofDegrees V).prod B).Point),
      pairingFunctional (R := R) b B x (y :: z :: l) = 0 := fun y z l => by
    obtain ⟨i | i, u⟩ := y
    · obtain ⟨h⟩ : ULift.{u} ℤ := i
      rfl
    · rfl
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post y z => ?_⟩
  · rcases pre with _ | ⟨y, _ | ⟨z, pre⟩⟩
    · rcases post with _ | ⟨z, post⟩
      · rcases i with i | i
        · obtain ⟨h⟩ : ULift.{u} ℤ := i
          change V h at v v'
          exact ((congrArg (algebraMap ℝ R) (map_add (b g h x) v v')).trans (map_add _ _ _))
        · exact (add_zero (0 : R)).symm
      · simp [h0]
    · simp [h0]
    · simp [h0]
  · rcases pre with _ | ⟨y, _ | ⟨z, pre⟩⟩
    · rcases post with _ | ⟨z, post⟩
      · rcases i with i | i
        · obtain ⟨h⟩ : ULift.{u} ℤ := i
          change V h at v
          refine Eq.trans ?_ (Algebra.smul_def _ _).symm
          exact (congrArg (algebraMap ℝ R) (map_smul (b g h x) c v)).trans (map_mul _ _ _)
        · exact (smul_zero c).symm
      · simp [h0]
    · simp [h0]
    · simp [h0]
  · rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> simp [h0]

/-- The linear function `b (x, ·)` of a residual vector of degree `g` has degree `-1 - g`. -/
theorem hasDegree_pairingFunctional (hb : IsOddSymplectic b) {g : ℤ} (x : V g) :
    HasDegree (-1 - g) (pairingFunctional (R := R) b B x) := by
  intro l hl
  rcases l with _ | ⟨⟨i | i, v⟩, _ | ⟨z, l⟩⟩ <;> try rfl
  · obtain ⟨h⟩ : ULift.{u} ℤ := i
    change V h at v
    have hh : g + h ≠ -1 := fun hc => hl (by show h + 0 = -1 - g; omega)
    show algebraMap ℝ R (b g h x v) = 0
    rw [hb.2.2.1 g h hh]
    exact map_zero _

end BVBFV
