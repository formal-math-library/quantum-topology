/-
Triangulations of one manifold that are linear in each other.
-/
import Canon.Lemmas.DefectTQFT.Bord.IsoOfTopIso
import Canon.Lemmas.DefectTQFT.SmoothBord.TwoTriangulations
import Canon.Lemmas.OrientedStratified.ExtremeStrata

/-!
# Triangulations of one manifold that are linear in each other

Two complexes that triangulate one manifold with labelled smooth strata are isomorphic when the
coordinates of the second one are affine on the simplices of the first one, for example when the
first one subdivides the second one.

## Main results

* `DefectTQFT.StratifiedComplex.IsLabelledTriangulation.exists_iso`
* `DefectTQFT.DecoratedClosed.exists_iso`
-/

open Set OrientedStratified

universe u v

namespace DefectTQFT

open StratifiedComplex Stratification

/-- Two complexes that triangulate one manifold are isomorphic when one is linear in the other. -/
theorem StratifiedComplex.IsLabelledTriangulation.exists_iso {n c d : ℕ} {L : Fin (n + 1) → Type v}
    {X : Type u} [TopologicalSpace X] {C : ∀ j, Set (Fin j → ℝ)} {K K' : StratifiedComplex L c}
    {S : Stratification C d X} {k : X → Σ i, L i} {h : K.Space ≃ₜ X} {h' : K'.Space ≃ₜ X}
    (hh : K.IsLabelledTriangulation S k h) (hh' : K'.IsLabelledTriangulation S k h')
    (hk : ∀ x, ∃ j, j + c = ((k x).1 : ℕ) ∧ x ∈ S.stratum j)
    (hi : ∀ x, K.IsTop (K.support x.1) → ∀ j (hx : h x ∈ S.stratum j),
      ⟨h x, hx⟩ ∈ interiorPoints (S.strataAtlas j)) {w : ℕ → ℕ → ℝ}
    (hw : ∀ x, (h'.symm (h x)).1 = evalAt K w x) :
    ∃ e : Iso K K', e.toHomeomorph = h.trans h'.symm :=
  (hh.isTopIso hh' hk hi).exists_iso fun x =>
    isAffineSelectionAt_of_evalAt_eq (g' := fun v => Pi.single v 1)
      (fun y z hyz => Subtype.ext ((evalAt_single y).symm.trans (hyz.trans (evalAt_single z)))) _
      (fun y => (evalAt_single _).trans (hw y)) x

/-- Two complexes that triangulate one closed decorated manifold are isomorphic when one is linear
in the other. -/
theorem DecoratedClosed.exists_iso {n : ℕ} {L : Fin (n + 2) → Type u}
    {F : (adjacencyLevel.{u} (n + 1)).Maps L} {X : DecoratedClosed F} {K K' : StratifiedComplex L 1}
    {h : K.Space ≃ₜ X.carrier} {h' : K'.Space ≃ₜ X.carrier}
    (hh : K.IsLabelledTriangulation X.strat X.label h)
    (hh' : K'.IsLabelledTriangulation X.strat X.label h') {w : ℕ → ℕ → ℝ}
    (hw : ∀ x, (h'.symm (h x)).1 = evalAt K w x) :
    ∃ e : Iso K K', e.toHomeomorph = h.trans h'.symm :=
  hh.exists_iso hh' X.mem_stratum (fun _ _ _ _ => mem_interiorPoints_fullSpace _ _) hw

end DefectTQFT
