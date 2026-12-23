/-
Triangulations of decorated manifolds and isomorphisms.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Triangulation
import Canon.Lemmas.DefectTQFT.Bord.TopIsoIsotopy
import Canon.Lemmas.DefectTQFT.SmoothBord.Gluing
import Canon.Lemmas.DefectTQFT.SmoothBord.TwoTriangulations
import Canon.Lemmas.OrientedStratified.ExtremeStrata

/-!
# Triangulations and isomorphisms

Triangulations of decorated manifolds are carried along isomorphisms of the manifolds and
homeomorphisms of the complexes.  Complexes that triangulate isomorphic decorated manifolds are
homeomorphic with labels and orientations.

## Main results

* `DefectTQFT.StratifiedComplex.IsDecoratedTriangulation.trans_isIsoAt`,
  `DefectTQFT.StratifiedComplex.IsDecoratedTriangulation.trans_isTopIso`
* `DefectTQFT.StratifiedComplex.IsDecoratedTriangulation.exists_isTopIso`
-/

open OrientedStratified

universe u v

namespace DefectTQFT.StratifiedComplex.IsDecoratedTriangulation

variable {n : ℕ} {L : Fin (n + 1) → Type v} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {P P' : StratifiedComplex L 0}

/-- A triangulation of a decorated manifold is one of every isomorphic one. -/
theorem trans_isIsoAt {C : ∀ j, Set (Fin j → ℝ)} {M : Decorated C L X} {M' : Decorated C L Y}
    {h : P.Space ≃ₜ X} (hh : P.IsDecoratedTriangulation M h) {k : X ≃ₜ Y}
    (hk : ∀ x, M.IsIsoAt M' k x) : P.IsDecoratedTriangulation M' (h.trans k) where
  labelAt_eq x := (hh.labelAt_eq x).trans (congrArg some (hk (h x)).2.symm)
  hasTopCoordinates {j s} hs ht x hx := (hh.hasTopCoordinates hs ht hx).map_isIsoAt (hk (h x)).1.2
    (.of_forall fun y => by simp)

variable {M : Decorated fullSpace L X} {M' : Decorated fullSpace L Y} {h : P.Space ≃ₜ X}
  {h' : P'.Space ≃ₜ Y}

theorem exists_mem_stratum (M : Decorated fullSpace L X) (x : X) :
    ∃ j, j + 0 = ((M.label x).1 : ℕ) ∧ x ∈ M.stratum j :=
  ⟨_, rfl, M.mem_stratum x⟩

/-- Homeomorphisms that keep labels and orientations keep triangulations. -/
theorem trans_isTopIso (hh : P.IsDecoratedTriangulation M h) {g : P'.Space ≃ₜ P.Space}
    (hg : IsTopIso g) : P'.IsDecoratedTriangulation M (g.trans h) := by
  have hl : ∀ x, P'.labelAt x = some (M.label (h (g x))) := fun x =>
    (hg.labelAt_eq x).symm.trans (hh.labelAt_eq _)
  refine ⟨hl, fun {j s} hs ht x hx => ?_⟩
  subst hx
  have hy : h (g x) ∈ M.stratum j := by
    obtain ⟨y, hy, hc⟩ := ht
    obtain rfl := Option.some_inj.1 (hy.symm.trans (hl x))
    rw [show j = ((M.label (h (g x))).1 : ℕ) by omega]
    exact M.mem_stratum _
  obtain ⟨c, hc, hyc⟩ := (M.strataAtlas j).exists_mem_source ⟨_, hy⟩
  have h1 := hg.isOriented_symm (hh.isPart (exists_mem_stratum M) j) (hh.isOriented hc)
  have hx : g.symm (h.symm (h (g x))) = x := by simp
  obtain ⟨f, hf, hq⟩ := h1 hs ht ⟨_, hy⟩ hyc (congrArg (fun z : P'.Space => P'.support z.1) hx)
    (by simp [fullSpace])
  exact ⟨hy, c, hc, hyc, f, hf, hq⟩

/-- Complexes that triangulate isomorphic decorated manifolds are homeomorphic with labels and
orientations. -/
theorem exists_isTopIso (hh : P.IsDecoratedTriangulation M h)
    (hh' : P'.IsDecoratedTriangulation M' h') (hM : M.Equivalent M') :
    ∃ g : P.Space ≃ₜ P'.Space, IsTopIso g := by
  obtain ⟨k, hk⟩ := hM
  exact ⟨_, (hh.trans_isIsoAt hk).isTopIso hh' (exists_mem_stratum M')
    fun _ _ _ _ => Stratification.mem_interiorPoints_fullSpace _ _⟩

end DefectTQFT.StratifiedComplex.IsDecoratedTriangulation
