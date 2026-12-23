import Canon.Geometry.Manifold.Bordism.NormallyFramed.Widening.FurtherChecks


noncomputable section

namespace Manifold.NormallyFramedImmersion

open scoped ContDiff

theorem fibre_toDFramingStd_stabilize_fin {k m n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin k)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (f : NormallyFramedImmersion I M (Fin (m - k)) (Fin m)) (hk : k ≤ m) (h : m ≤ n)
    (g : NormallyFramedImmersion I M (Fin (n - k)) (Fin n))
    (hg : ∀ x j, g.toFun x j = (f.stabilize (Fin (n - m))).toFun x
      ((finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h))).symm j))
    (hν : ∀ i x j, g.normalFrame i x j = (f.stabilize (Fin (n - m))).normalFrame
      ((finSumFinEquiv.trans (finCongr (by omega : m - k + (n - m) = n - k))).symm i) x
      ((finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h))).symm j))
    (x : M) :
    g.toDFramingStd.fibre x =
      (f.toDFramingStd.stabilize (Fintype.card (Fin n)) (by simpa using h)).fibre x :=
  LinearEquiv.ext fun p =>
    congrArg Prod.snd (toDFramingStd_stabilize_fin f hk h g hg hν x p.1 p.2)

end Manifold.NormallyFramedImmersion
