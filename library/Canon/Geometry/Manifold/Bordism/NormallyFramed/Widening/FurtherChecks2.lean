import Canon.Geometry.Manifold.Bordism.NormallyFramed.Sanity


noncomputable section

namespace Manifold.DFraming

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

theorem finSplit_fst_apply (k m n : ℕ) (h₁ : k ≤ m) (h₂ : m ≤ n)
    (a : EuclideanSpace ℝ (Fin (n - k))) (i : Fin (m - k)) :
    (finSplit k m n h₁ h₂ a).1 i = a ⟨i, by omega⟩ :=
  rfl

theorem finSplit_snd_apply (k m n : ℕ) (h₁ : k ≤ m) (h₂ : m ≤ n)
    (a : EuclideanSpace ℝ (Fin (n - k))) (j : Fin (n - m)) :
    (finSplit k m n h₁ h₂ a).2 j = a ⟨m - k + j, by omega⟩ :=
  rfl

theorem fibre_apply {m : ℕ} (τ : DFraming I M m) (x : M)
    (p : EuclideanSpace ℝ (Fin (m - Module.finrank ℝ E)) × E) :
    τ.fibre x p = (τ.toFraming.toTrivialization ⟨x, p⟩).2 :=
  rfl

theorem fibre_stabilize_apply {m : ℕ} (τ : DFraming I M m) (n : ℕ) (h : m ≤ n) (x : M)
    (a : EuclideanSpace ℝ (Fin (n - Module.finrank ℝ E))) (v : E) :
    (τ.stabilize n h).fibre x (a, v) =
      ((finSplit _ m n τ.finrank_le h).symm
          ((τ.fibre x ((finSplit _ m n τ.finrank_le h a).1, v)).1,
            (finSplit _ m n τ.finrank_le h a).2),
        (τ.fibre x ((finSplit _ m n τ.finrank_le h a).1, v)).2) :=
  rfl

theorem fibre_stabilize_symm_apply {m : ℕ} (τ : DFraming I M m) (n : ℕ) (h : m ≤ n) (x : M)
    (a : EuclideanSpace ℝ (Fin (m - Module.finrank ℝ E)))
    (c : EuclideanSpace ℝ (Fin (n - m))) (v : E) :
    (τ.stabilize n h).fibre x ((finSplit _ m n τ.finrank_le h).symm (a, c), v) =
      ((finSplit _ m n τ.finrank_le h).symm ((τ.fibre x (a, v)).1, c),
        (τ.fibre x (a, v)).2) := by
  rw [fibre_stabilize_apply, ContinuousLinearEquiv.apply_symm_apply]

end Manifold.DFraming

namespace Manifold.NormallyFramedImmersion

open scoped ContDiff

theorem fibre_toDFramingStd_stabilize {k n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin k)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (f : NormallyFramedImmersion I M (Fin (n - k)) (Fin n)) (m : ℕ) (x : M) :
    ((f.stabilize (Fin m)).toDFraming
        ((LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv.symm).toContinuousLinearEquiv.trans
          ((standardSplit (n + m) k (by
              have h := f.finrank_add_card
              simp only [finrank_euclideanSpace_fin, Fintype.card_fin] at h
              omega)).trans
            ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by
              rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin])))
              |>.toContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ _))))
        (finSumFinEquiv.trans (finCongr (by
          have h := f.finrank_add_card
          simp only [finrank_euclideanSpace_fin, Fintype.card_fin] at h
          rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, finrank_euclideanSpace_fin]
          omega)))).fibre x =
      (f.toDFramingStd.stabilize _ (by
          rw [Fintype.card_sum]; exact Nat.le_add_right _ _)).fibre x :=
  LinearEquiv.ext fun p =>
    congrArg Prod.snd (toDFramingStd_stabilize f m x p.1 p.2)

end Manifold.NormallyFramedImmersion
