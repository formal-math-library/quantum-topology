import Canon.CobordismGeneral.Generation.Proofs.Models.Framing
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Homotopy.Basic

/-!
# Framings with the last vector orthogonal to the others

In an independent list the last vector can be sheared along the others until it is orthogonal to
them.  This gives a continuous map of the parameters of a step to themselves, homotopic to the
identity.

## Main definitions

* `CobordismGeneral.Generation.orthLast`: the last vector made orthogonal to the others.

## Main results

* `CobordismGeneral.Generation.orthLast_dotProduct`, `homotopic_orthLast`.
-/

open CategoryTheory Matrix

noncomputable section

namespace CobordismGeneral.Generation

variable {i j k n : ℕ}

/-- The vectors before the last of a framing. -/
def initVectors (B : FramingSpace (j + 1) n) : Fin j → Coord n := Fin.init B.1

/-- The vectors before the last are independent. -/
theorem linearIndependent_initVectors (B : FramingSpace (j + 1) n) :
    LinearIndependent ℝ (initVectors B) :=
  B.2.comp _ (Fin.castSucc_injective j)

/-- The last vector of a framing less a multiple of its projection to the span of the others. -/
def shearedLast (t : ℝ) (B : FramingSpace (j + 1) n) : Fin (j + 1) → Coord n :=
  Fin.snoc (initVectors B)
    (B.1 (Fin.last j) - t • frameProjection (initVectors B) (B.1 (Fin.last j)))

/-- Shearing the last vector keeps the framing independent. -/
theorem linearIndependent_shearedLast (t : ℝ) (B : FramingSpace (j + 1) n) :
    LinearIndependent ℝ (shearedLast t B) := by
  have hi := linearIndependent_initVectors B
  have he : LinearMap.range (frameProjection (initVectors B)) =
      Submodule.span ℝ (Set.range (initVectors B)) :=
    (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.range_subset_iff.2 fun l ↦
        LinearMap.mem_range.2 ⟨_, frameProjection_framing hi l⟩))
      (by rw [finrank_span_eq_card hi, Fintype.card_fin, finrank_range_frameProjection hi])).symm
  have hB : LinearIndependent ℝ (Fin.snoc (initVectors B) (B.1 (Fin.last j))) :=
    (Fin.snoc_init_self B.1).symm ▸ B.2
  refine linearIndependent_finSnoc.2 ⟨hi, fun hmem ↦ (linearIndependent_finSnoc.1 hB).2 ?_⟩
  have hp : t • frameProjection (initVectors B) (B.1 (Fin.last j)) ∈
      Submodule.span ℝ (Set.range (initVectors B)) :=
    Submodule.smul_mem _ _ (he ▸ LinearMap.mem_range_self _ _)
  simpa using Submodule.add_mem _ hmem hp

/-- The sheared framing is continuous in the multiple and the framing. -/
theorem continuous_shearedLast :
    Continuous fun q : ℝ × FramingSpace (j + 1) n ↦ shearedLast q.1 q.2 := by
  have hv : ∀ l, Continuous fun q : ℝ × FramingSpace (j + 1) n ↦ q.2.1 l := fun l ↦
    (continuous_apply l).comp (continuous_subtype_val.comp continuous_snd)
  have hinit : Continuous fun q : ℝ × FramingSpace (j + 1) n ↦ initVectors q.2 :=
    continuous_pi fun l ↦ hv l.castSucc
  exact hinit.finSnoc ((hv _).sub (continuous_fst.smul
    (continuous_frameProjection hinit (fun q ↦ linearIndependent_initVectors q.2) (hv _))))

/-- The framing with the last vector made orthogonal to the others. -/
def orthLast : C(FramingSpace (j + 1) n, FramingSpace (j + 1) n) where
  toFun B := ⟨shearedLast 1 B, linearIndependent_shearedLast 1 B⟩
  continuous_toFun :=
    ((continuous_shearedLast.comp (Continuous.prodMk_right 1)).subtype_mk _)

/-- The vectors before the last are kept. -/
@[simp]
theorem orthLast_castSucc (B : FramingSpace (j + 1) n) (l : Fin j) :
    (orthLast B).1 l.castSucc = B.1 l.castSucc := by
  simp [orthLast, shearedLast, initVectors, Fin.init]

/-- The last vector loses its projection to the span of the others. -/
theorem orthLast_last (B : FramingSpace (j + 1) n) :
    (orthLast B).1 (Fin.last j) =
      B.1 (Fin.last j) - frameProjection (initVectors B) (B.1 (Fin.last j)) := by
  simp [orthLast, shearedLast]

/-- **The last vector is orthogonal to the others.** -/
theorem orthLast_dotProduct (B : FramingSpace (j + 1) n) (l : Fin j) :
    B.1 l.castSucc ⬝ᵥ (orthLast B).1 (Fin.last j) = 0 := by
  have hi := linearIndependent_initVectors B
  rw [orthLast_last]
  exact congrFun (show framingRows (initVectors B) _ = 0 from
    (frameProjection_eq_zero_iff hi).1 (by rw [map_sub, frameProjection_idempotent hi, sub_self])) l

/-- **Making the last vector orthogonal is homotopic to the identity** by straight lines. -/
theorem homotopic_orthLast :
    (ContinuousMap.id (FramingSpace (j + 1) n)).Homotopic orthLast :=
  ⟨{  toFun := fun q ↦ ⟨shearedLast q.1 q.2, linearIndependent_shearedLast _ _⟩
      continuous_toFun := (continuous_shearedLast.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
      map_zero_left := fun B ↦ Subtype.ext (by
        simp only [shearedLast, Set.Icc.coe_zero, zero_smul, sub_zero]
        exact Fin.snoc_init_self B.1)
      map_one_left := fun B ↦ rfl }⟩

end CobordismGeneral.Generation
