/-
Bordisms of decorated complexes and the smooth bordisms that they triangulate.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Proofs.Comparison
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.EquivalentIff
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.SmoothBordism

/-!
# Realisations of decorated bordisms

## Main result

* `DefectTQFT.DefectBordism.exists_realisation`: in dimension at most three every bordism of
  decorated complexes triangulates a bordism with smooth strata, and two are equivalent exactly when
  these are.
-/

universe u

namespace DefectTQFT

/-- **Realisations of bordisms.**  In dimension at most three, defect data `D` triangulate adjacency
maps `F` for manifolds with smooth strata, decorated complexes `M` and `N` over `D` triangulate
decorated manifolds `X` and `Y`, and every bordism `W` from `M` to `N` triangulates a bordism `R W`
from `X` to `Y`.  Two bordisms are equivalent if and only if a homeomorphism of their realisations
is an orientation-preserving diffeomorphism on every stratum, keeps the labels and commutes with the
parametrisations of the ends on germs of collars. -/
theorem DefectBordism.exists_realisation {n : ℕ} (hn : n + 1 ≤ 3) {D : DefectData.{u} (n + 1)}
    (M N : DefectObj D) : ∃ (F : (adjacencyLevel.{u} (n + 1)).Maps D.Label)
      (X Y : DecoratedClosed F) (a : M.complex.Space ≃ₜ X.carrier)
      (b : N.complex.Space ≃ₜ Y.carrier) (R : DefectBordism M N → DecoratedBord X Y),
      D.IsTriangulationOf F ∧ M.complex.IsLabelledTriangulation X.strat X.label a ∧
        N.complex.IsLabelledTriangulation Y.strat Y.label b ∧
        (∀ W : DefectBordism M N, ∃ h,
          W.toPrebordism.IsTriangulation (R W).toLabelledBord a b h) ∧
        ∀ W W' : DefectBordism M N,
          W.Equivalent W' ↔ (R W).toLabelledBord.Equiv (R W').toLabelledBord := by
  obtain ⟨F, hF⟩ := D.exists_isTriangulationOf (spheresAgreeBelow (hn.trans (by omega)))
  obtain ⟨X, a, ha⟩ := exists_decoratedClosed hF (by omega) M
  obtain ⟨Y, b, hb⟩ := exists_decoratedClosed hF (by omega) N
  choose R h hR using fun W : DefectBordism M N => exists_decoratedBord hF hn W ha hb
  exact ⟨F, X, Y, a, b, R, hF, ha, hb, fun W => ⟨h W, hR W⟩,
    fun W W' => equivalent_iff_equiv hn (hR W) (hR W')⟩

end DefectTQFT
