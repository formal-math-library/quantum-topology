import Canon.Geometry.Manifold.Instances.Stiefel.Stable

noncomputable section

namespace StableStiefelManifold

/-- `V_0(ℝ^∞)` is a point: every stage `V_0(ℝⁿ)` is the single empty frame, and the colimit
identifies the empty frame of `ℝⁿ` with that of `ℝⁿ⁺¹`.
Catalogue: ht-def-stable-stiefel-manifold. -/
theorem subsingleton_zero :
    Subsingleton (StableStiefelManifold 0) ∧ Nonempty (StableStiefelManifold 0) := by
  let e : ∀ n, OrthonormalStiefelManifold ℝ (EuclideanSpace ℝ (Fin n)) 0 := fun _ =>
    ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have key : ∀ n (v : OrthonormalStiefelManifold ℝ (EuclideanSpace ℝ (Fin n)) 0),
      ofStage n v = ofStage 0 (e 0) := by
    intro n
    induction n with
    | zero => intro v; rw [Subsingleton.elim v (e 0)]
    | succ n ih =>
      intro v
      rw [Subsingleton.elim v (OrthonormalStiefelManifold.stabilize (e n)), ← ih (e n)]
      exact (Quot.sound ⟨n, e n, rfl, rfl⟩).symm
  refine ⟨⟨fun x y => ?_⟩, ⟨ofStage 0 (e 0)⟩⟩
  obtain ⟨⟨n, v⟩, rfl⟩ := Quot.exists_rep (r := OrthonormalStiefelManifold.StabilizationRel 0) x
  obtain ⟨⟨m, w⟩, rfl⟩ := Quot.exists_rep (r := OrthonormalStiefelManifold.StabilizationRel 0) y
  exact (key n v).trans (key m w).symm

/-- The coordinates in `ℝ^∞` are a well-defined continuous map `V_k(ℝ^∞) → (ℝ^ℕ)ᵏ`: the class of
a frame `v` of `ℝⁿ` has `j`-th coordinate of its `i`-th vector `vᵢ(j)` for `j < n` and `0` for
`j ≥ n`, independently of the stage `n` chosen.
Catalogue: ht-def-stable-stiefel-manifold. -/
theorem exists_continuous_coords (k : ℕ) :
    ∃ f : StableStiefelManifold k → Fin k → ℕ → ℝ, Continuous f ∧
      ∀ (n : ℕ) (v : OrthonormalStiefelManifold ℝ (EuclideanSpace ℝ (Fin n)) k) (i : Fin k)
        (j : ℕ), f (ofStage n v) i j = if h : j < n then v.1 i ⟨j, h⟩ else 0 := by
  let g : (Σ n, OrthonormalStiefelManifold ℝ (EuclideanSpace ℝ (Fin n)) k) → Fin k → ℕ → ℝ :=
    fun a i j => if h : j < a.1 then a.2.1 i ⟨j, h⟩ else 0
  have hg : ∀ a b, OrthonormalStiefelManifold.StabilizationRel k a b → g a = g b := by
    rintro _ _ ⟨n, v, rfl, rfl⟩
    funext i j
    simp only [g, OrthonormalStiefelManifold.stabilize, Function.comp_apply]
    by_cases hj : j < n
    · rw [dif_pos hj, dif_pos (Nat.lt_succ_of_lt hj)]
      have hc : (⟨j, Nat.lt_succ_of_lt hj⟩ : Fin (n + 1)) = Fin.castSucc ⟨j, hj⟩ := rfl
      rw [hc]
      exact (Fin.snoc_castSucc (α := fun _ => ℝ) (p := fun i' => v.1 i i') (x := 0)
        (i := ⟨j, hj⟩)).symm
    · rw [dif_neg hj]
      by_cases hj' : j < n + 1
      · rw [dif_pos hj']
        have hl : (⟨j, hj'⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp; omega)
        rw [hl]
        simp [EuclideanSpace.stageInclusion, PiLp.toLp_apply]
      · rw [dif_neg hj']
  refine ⟨Quot.lift g hg, ?_, fun n v i j => rfl⟩
  refine continuous_quot_lift hg (continuous_sigma fun n => continuous_pi fun i =>
    continuous_pi fun j => ?_)
  by_cases h : j < n
  · simp only [g, dif_pos h]
    exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) ⟨j, h⟩).comp
      ((continuous_apply i).comp continuous_subtype_val)
  · simp only [g, dif_neg h]
    exact continuous_const

/-- Each stage map `V_k(ℝⁿ) → V_k(ℝ^∞)` is continuous for the colimit topology.
Catalogue: ht-def-stable-stiefel-manifold. -/
theorem continuous_ofStage (k n : ℕ) : Continuous (ofStage (k := k) n) :=
  continuous_quot_mk.comp continuous_sigmaMk

/-- Each stage map `V_k(ℝⁿ) → V_k(ℝ^∞)` is injective: distinct orthonormal frames of `ℝⁿ` stay
distinct in the expanding union.
Catalogue: ht-def-stable-stiefel-manifold. -/
theorem ofStage_injective (k n : ℕ) : Function.Injective (ofStage (k := k) n) := by
  obtain ⟨f, -, hf⟩ := exists_continuous_coords k
  intro v w h
  apply Subtype.ext
  funext i
  ext j
  simpa [hf] using congrArg (fun x => f x i (j : ℕ)) h

end StableStiefelManifold
