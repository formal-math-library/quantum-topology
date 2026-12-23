/-
The squaring model of a double covering branched along a plane.
-/
import Canon.Lemmas.Covering.ProdMap
import Canon.Lemmas.FoxMilnor.Ball.PuncturedBox
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The squaring model

The map `(b, w) ↦ (b, w²)` from `S × {w | ‖w²‖ < r, w ≠ 0}` to `S × (D ∖ 0)`, `D` the disc of
radius `r` of the plane, is a covering map with two sheets and path-connected total space when `S`
is.
-/

open Set Metric Topology

namespace CassonGordon

/-- The plane of complex numbers as the Euclidean plane. -/
noncomputable def complexPlane : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

/-- The square of a complex number as a point of the Euclidean plane. -/
noncomputable def planeSq (w : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  complexPlane (w ^ 2)

theorem continuous_planeSq : Continuous planeSq :=
  complexPlane.continuous.comp (continuous_id.pow 2)

theorem norm_planeSq (w : ℂ) : ‖planeSq w‖ = ‖w‖ ^ 2 := by
  rw [planeSq, LinearIsometryEquiv.norm_map, norm_pow]

theorem planeSq_eq_zero_iff (w : ℂ) : planeSq w = 0 ↔ w = 0 := by
  simp [planeSq]

/-- The squaring of the punctured disc is a covering map. -/
theorem isCoveringMap_planeSq (r : ℝ) :
    IsCoveringMap ((ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}).restrictPreimage planeSq) := by
  have h : IsCoveringMapOn (complexPlane.toHomeomorph ∘ fun w : ℂ => w ^ 2)
      (complexPlane.toHomeomorph.symm ⁻¹' {0}ᶜ) :=
    (isCoveringMapOn_npow (𝕜 := ℂ) 2 (by norm_num)).homeomorph_comp complexPlane.toHomeomorph
  refine (h.mono fun v hv h0 => hv.2 ?_).isCoveringMap_restrictPreimage
  rw [mem_singleton_iff, ← complexPlane.apply_symm_apply v]
  exact (congrArg complexPlane (h0 : complexPlane.symm v = 0)).trans (map_zero _)

/-- The squaring of the punctured disc has two sheets. -/
theorem natCard_preimage_planeSq (r : ℝ) (v : ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0})) :
    Nat.card ((ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}).restrictPreimage planeSq ⁻¹' {v}) =
      2 := by
  obtain ⟨w, hw : w ^ 2 = complexPlane.symm v⟩ := IsAlgClosed.exists_pow_nat_eq
    (complexPlane.symm v.1) (n := 2) two_pos
  have hwv : planeSq w = v := by rw [planeSq, hw, complexPlane.apply_symm_apply]
  have hwv' : planeSq (-w) = v := by rw [planeSq, neg_sq, ← planeSq, hwv]
  have hw0 : w ≠ 0 := fun h => v.2.2 (by rw [← hwv, (planeSq_eq_zero_iff w).2 h]; rfl)
  have hm : ∀ {u : ℂ}, planeSq u = v →
      u ∈ planeSq ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}) := fun {u} hu => by
    rw [mem_preimage, hu]
    exact v.2
  rw [Nat.card_eq_two_iff' ⟨⟨w, hm hwv⟩, Subtype.ext hwv⟩]
  refine ⟨⟨⟨-w, hm hwv'⟩, Subtype.ext hwv'⟩, fun h => hw0 ?_, fun u hu => ?_⟩
  · exact neg_eq_self.1 (congrArg (fun u => u.1.1) h)
  · have h1 : planeSq u.1.1 = planeSq w := (congrArg Subtype.val u.2).trans hwv.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (complexPlane.injective h1) with h2 | h2
    · exact absurd (Subtype.ext (Subtype.ext h2)) hu
    · exact Subtype.ext (Subtype.ext h2)

/-- The punctured disc upstairs is path-connected. -/
theorem pathConnectedSpace_preimage_planeSq {r : ℝ} (hr : 0 < r) :
    PathConnectedSpace ↥(planeSq ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0})) := by
  have h : ∀ w : ℂ, w ∈ planeSq ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}) ↔
      complexPlane w ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (√r) \ {0} := by
    intro w
    simp [norm_planeSq, planeSq_eq_zero_iff, Real.lt_sqrt (norm_nonneg w)]
  have hpc := (FoxMilnor.punctured_product_homology Unit (Real.sqrt_pos.2 hr)).1
  have : PathConnectedSpace ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) (√r) \ {0}) :=
    (Prod.snd_surjective (α := Unit)).pathConnectedSpace continuous_snd
  exact (complexPlane.toHomeomorph.subtype h).symm.surjective.pathConnectedSpace
    (complexPlane.toHomeomorph.subtype h).symm.continuous

variable (S : Type) [TopologicalSpace S] (r : ℝ)

/-- The model covering over `S` times the punctured disc. -/
noncomputable def squareModel :
    S × ↥(planeSq ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0})) →
      S × ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}) :=
  Prod.map id ((ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}).restrictPreimage planeSq)

theorem isCoveringMap_squareModel : IsCoveringMap (squareModel S r) :=
  IsCoveringMap.id.prodMap (isCoveringMap_planeSq r)

omit [TopologicalSpace S] in
theorem natCard_preimage_squareModel (y : S × ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0})) :
    Nat.card (squareModel S r ⁻¹' {y}) = 2 := by
  refine (Nat.card_congr ?_).trans (natCard_preimage_planeSq r y.2)
  exact
    { toFun := fun a => ⟨a.1.2, congrArg Prod.snd (a.2 : squareModel S r a.1 = y)⟩
      invFun := fun w => ⟨(y.1, w.1), Prod.ext rfl w.2⟩
      left_inv := fun a => Subtype.ext (Prod.ext
        (congrArg Prod.fst (a.2 : squareModel S r a.1 = y)).symm rfl)
      right_inv := fun _ => rfl }

end CassonGordon
