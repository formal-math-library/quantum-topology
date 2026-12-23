/-
The classes of the cores on the sum of the homologies of the cables.
-/
import Canon.Lasagna.CabledHomology
import Canon.Lasagna.CabledHomology.Proofs.CoreSlide.Braid
import Canon.Lemmas.Lasagna.TwoHandle.CoreSlide.CoreDiscs

/-!
# Putting classes of cables at the centre of the cores

Labelling the balls of flat cores is a linear map on the sum of the homologies of the cables of a
class, independent of the cores chosen; it keeps the bidegrees of the cabled homology and kills
the braid relators.

## Main results

* `Lasagna.HandleChart.IsCores.mk_eq_mk`: all fillings by flat cores give the same class.
* `Lasagna.HandleChart.IsCores.degree_eq`: their bidegree.
* `Lasagna.HandleChart.exists_coreSum`: the map on the sum; it kills the braid relators.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna.HandleChart

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T}
  {R : Type} [CommRing R] {N : ℕ} {A : Theory.{0} R N} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- **All fillings by flat cores of a cable give the same class.** -/
theorem IsCores.mk_eq_mk (h : IsHandleMaps o T g η) {r r' : ℝ}
    {C C' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hC : H.IsCores r C) (hC' : H.IsCores r' C') (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    (SkeinModule.mk ⟨1, fun _ => cable T k, C, fun _ => d, fun _ => v⟩ : SkeinModule A o _) =
      SkeinModule.mk ⟨1, fun _ => cable T k, C', fun _ => d, fun _ => v⟩ := by
  have hr := hC.1
  have hr' := hC'.1
  obtain ⟨C₀, hC₀⟩ := H.exists_isCores h k (r := min r r' / 2)
    ⟨half_pos (lt_min hr.1 hr'.1), by linarith [min_le_left r r', hr.2, lt_min hr.1 hr'.1]⟩
  rw [← hC₀.mk_eq_of_lt h hC (by linarith [min_le_left r r', hr.1]),
    hC₀.mk_eq_of_lt h hC' (by linarith [min_le_right r r', hr'.1])]

/-- **The bidegree of labelled cores**: that of the label, shifted by `1 - N` for each strand. -/
theorem IsCores.degree_eq {r : ℝ}
    {C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hC : H.IsCores r C) (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    (⟨1, fun _ => cable T k, C, fun _ => d, fun _ => v⟩ : LabelledFilling A o _).degree =
      d + (0, (1 - (N : ℤ)) * ∑ i, ((k.1 i : ℤ) + k.2 i)) := by
  show C.surface.degree N (fun _ : Fin 1 => d) = _
  rw [Surface.degree, hC.2.2.1, eulerCharacteristic_coreCarrier H k hC.1, Strand.card_eq]
  simp

/-- **The classes of the cores on the sum of the homologies of the cables.**  The map does not
depend on the cores and kills the braid relators. -/
theorem exists_coreSum (H : HandleChart o g η T) (h : IsHandleMaps o T g η) (A : Theory.{0} R N)
    (α : Fin m → ℤ) :
    ∃ Φ : CableSum A T α →ₗ[R] SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W),
      (∀ (q : Multiplicity α) (d : ℤ × ℤ) (v : A.space (cable T q.1) d) (r : ℝ)
        (C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T q.1),
        H.IsCores r C →
          Φ (DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2)
              (q, d) v) =
            SkeinModule.mk ⟨1, fun _ => cable T q.1, C, fun _ => d, fun _ => v⟩) ∧
      braidRelators A T α ⊆ LinearMap.ker Φ := by
  choose C hC using fun q : Multiplicity α =>
    H.exists_isCores h q.1 (r := 1 / 2) ⟨by norm_num, by norm_num⟩
  let Φ : CableSum A T α →ₗ[R] SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W) :=
    DirectSum.toModule R _ _ fun q => (SkeinModule.oneBallClass (C q.1)).comp
      (DirectSum.lof R (ℤ × ℤ) (fun p => A.space (cable T q.1.1) p) q.2)
  have hΦ : ∀ (q : Multiplicity α) (d : ℤ × ℤ) (v : A.space (cable T q.1) d),
      Φ (DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) (q, d) v) =
        SkeinModule.mk ⟨1, fun _ => cable T q.1, C q, fun _ => d, fun _ => v⟩ := fun q d v =>
    (DirectSum.toModule_lof (M := fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2)
      R (q, d) v).trans (SkeinModule.oneBallClass_of (C q) d v)
  refine ⟨Φ, fun q d v r C' hC' => (hΦ q d v).trans ((hC q).mk_eq_mk h hC' d v), ?_⟩
  rintro _ ⟨q, b, E, d, v, hE, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hΦ, hΦ, sub_eq_zero]
  exact (hC q).mk_evaluate_isBraid h b hE d v

end Lasagna.HandleChart

end
