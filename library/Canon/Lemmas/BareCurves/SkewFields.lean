/-
Most vector fields near a given one are nowhere tangent to the boundary of a curve.
-/
import Canon.Lemmas.BareCurves.BoundaryCurves
import Canon.Lemmas.BareCurves.CurveValue

/-!
# Directions that are nowhere tangent to the boundary

## Main results

* `BareCurves.ChainSystem.exists_isSkew`: almost all directions are nowhere tangent to the boundary
  of a curve.
-/

open Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {F : Set ℂ} {ι : Type} {part : R3 → ι}
  {J : ℝ → EndoField E X} {i : thickening F → X}

/-- **Skew directions**: almost all directions are nowhere tangent to the boundary of a curve, and
not in a given plane at a given point. -/
theorem ChainSystem.exists_isSkew (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (C : ChainSystem part J i) {u : BareMap (range i)} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
    (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) (t : ℝ) {m x y : R3}
    (hxy : LinearIndependent ℝ ![x, y]) {O : Set R3} (hO : IsOpen O)
    (hO' : (O ∩ ball 0 1).Nonempty) :
    ∃ η ∈ O ∩ ball 0 1, C.IsSkew (t, η) u ∧ LinearIndependent ℝ ![x, y, C.direction (t, η) m] := by
  obtain ⟨n, γ, c, hγ, hc, -, hcs, hcd⟩ := exists_boundaryCurves hi hu u.mapsTo_boundary
  -- the bad directions
  let f : Fin n → ℝ × ℝ → R3 := fun j q => (C.scale (t, c j q.1))⁻¹ •
    (q.2 • deriv (fun s => (c j s : R3)) q.1 - C.direction (t, 0) (c j q.1))
  let g : ℝ × ℝ → R3 := fun q => (C.scale (t, m))⁻¹ • (q.1 • x + q.2 • y - C.direction (t, 0) m)
  have hs0 : ∀ {a : ℝ × ℝ → R3}, ContDiff ℝ 1 a → (∀ q, a q ∈ thickening F) →
      ContDiff ℝ 1 (fun q => C.scale (t, a q)) ∧ ContDiff ℝ 1 fun q => C.direction (t, 0) (a q) :=
    fun {a} ha ha' => by
      have h : ContDiff ℝ 1 fun q => (t, a q) := contDiff_const.prodMk ha
      exact ⟨(C.contDiffOn_scale.of_le (by norm_cast)).comp_contDiff h fun q => ⟨trivial, ha' q⟩,
        (C.contDiffOn_direction.of_le (by norm_cast)).comp_contDiff h fun q => ⟨trivial, ha' q⟩⟩
  have hf : ∀ j, ContDiff ℝ 1 (f j) := fun j => by
    obtain ⟨h1, h2⟩ := hs0 (((hcs j).of_le (by norm_cast)).comp contDiff_fst)
      fun q : ℝ × ℝ => (c j q.1).2
    exact (h1.inv fun q => (C.scale_pos _).ne').smul ((contDiff_snd.smul
      ((((hcs j).iterate_deriv 1).of_le (by norm_cast)).comp contDiff_fst)).sub h2)
  have hg : ContDiff ℝ 1 g := by fun_prop
  have hdim : dimH ((⋃ j, range (f j)) ∪ range g) < Module.finrank ℝ R3 := by
    have h2 : ((Module.finrank ℝ (ℝ × ℝ) : ℕ) : ENNReal) < (Module.finrank ℝ R3 : ℕ) := by
      rw [Nat.cast_lt]
      simp
    rw [dimH_union, dimH_iUnion]
    exact (max_le (iSup_le fun j => (hf j).dimH_range_le) hg.dimH_range_le).trans_lt h2
  obtain ⟨η, hη, hη'⟩ := (dense_compl_of_dimH_lt_finrank hdim).exists_mem_open
    (hO.inter isOpen_ball) hO'
  have key : ∀ {a w : R3}, C.direction (t, η) a = w →
      (C.scale (t, a))⁻¹ • (w - C.direction (t, 0) a) = η := fun {a w} h => by
    rw [← h, C.direction_eq, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (C.scale_pos _).ne',
      one_smul]
  refine ⟨η, hη', fun p hp => ?_, ?_⟩
  · obtain ⟨⟨j, s⟩, ⟨-, rfl⟩, -⟩ := hγ.2 p hp
    have h1 : (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by simp
    refine ⟨c j s, hc j s, (LinearIndependent.pair_iff' fun h =>
      h1 (hu' (γ j s) (h.trans (map_zero _).symm))).2 fun a ha => hη (Or.inl ?_)⟩
    have h2 : ∀ (v w : E) (b : ℝ), b ≠ 0 → w = b • v → a • v = (a * b⁻¹) • w :=
      fun v w b hb hw => by rw [hw, smul_smul, inv_mul_cancel_right₀ hb]
    exact mem_iUnion.2 ⟨j, (s, a * (BorderedRiemannSurface.boundarySpeed (γ j) univ s)⁻¹),
      key (hi.isImmersion.injective_mfderiv (by simp) (c j s) (ha.symm.trans
        ((h2 _ _ _ ((hγ.1 j).2 s).2.2.ne' (hcd j s)).trans (map_smul (mfderiv (𝓡 3) 𝓘(ℝ, E) i
          (c j s)) _ _).symm)))⟩
  · have e : (![x, y, C.direction (t, η) m] : Fin 3 → R3) =
        Fin.snoc (α := fun _ => R3) ![x, y] (C.direction (t, η) m) := by
      ext k
      fin_cases k <;> rfl
    rw [e, linearIndependent_finSnoc]
    refine ⟨hxy, fun h => hη (Or.inr ?_)⟩
    rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at h
    obtain ⟨a, b, h⟩ := h
    exact ⟨(a, b), key h.symm⟩

end BareCurves
