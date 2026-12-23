/-
Complexes that are homeomorphic to a sphere.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.SpheresAgree
import Canon.Lemmas.DefectTQFT.SmoothBord.KeepOrReverse
import Canon.Lemmas.DefectTQFT.SmoothSphere.Proofs.SphereComplex

/-!
# Complexes that are homeomorphic to a sphere

A complex modelled on defect data that is homeomorphic to a sphere is homeomorphic to the boundary
of a simplex by a map that keeps the orientation.

## Main results

* `DefectTQFT.isSphere_closed`: the boundary of a simplex is a sphere without decoration.
* `DefectTQFT.exists_isTopIso_joinSphere`: the homeomorphism.
-/

open OrientedStratified FurtherTheory.PointDefects

universe u

namespace DefectTQFT

open StratifiedComplex

variable {n : ℕ}

/-- The boundary of a simplex is a sphere without decoration. -/
theorem isSphere_closed (hn : 0 < n) (o : ℤˣ) : (DefectData.closed.{u} n).IsSphere
    (joinSphere 0 ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ o (empty (bulkLabels.{u} n) (n + 1))) := by
  let J : StratifiedComplex (bulkLabels.{u} (n + 1)) 1 :=
    joinSphere 1 ⟨Fin.last (n + 1), ⟨⟨⟩, rfl⟩⟩ o (empty _ (n + 1 + 1))
  have hJ : ∀ v ∈ J.vertices, IsModelledAt (DefectData.closed.{u} (n + 1)).adjacency J v :=
    isModelledAt_joinSphere_one (D := DefectData.closed.{u} (n + 1))
      (x := ⟨Fin.last (n + 1), ⟨⟨⟩, rfl⟩⟩) (by simp)
      (fun K v hK => (hasInvariantModels _ _ K v hK).1) fun K v o' hlab hlink hor =>
        ⟨_, o', hlab, by simp, .inl ⟨rfl, hor, hlink ▸ ⟨Iso.refl _⟩⟩⟩
  obtain ⟨P, hP⟩ := exists_raise_eq J
  have h1 := equivalent_underlying_raise_iff.1 (show Equivalent (raise P).underlying J by
    rw [hP, underlying_bulk]
    exact ⟨Iso.refl J⟩)
  have h2 : ∀ v ∈ (raise P).vertices,
      IsModelledAt (DefectData.closed.{u} (n + 1)).adjacency (raise P) v := hP.symm ▸ hJ
  refine ⟨(hasInvariantModels (DefectData.closed.{u} n) 0).of_equivalent
    (equivalence_equivalent.symm h1) fun v hv => IsModelledAt.underlying
      (D := tail (DefectData.closed.{u} (n + 1))) (isModelledAt_tail_iff.2 (h2 v ?_)) hn, o,
      (underlying_bulk _).symm ▸ ⟨Iso.refl _⟩⟩
  exact faces_raise.ge (mem_faces.2 (Option.isSome_map.symm.trans (mem_faces.1 hv)))

/-- The underlying manifold of a modelled complex is modelled on the data of plain manifolds. -/
theorem isModelledAt_underlying (hn : 0 < n) {D : DefectData.{u} n}
    {P : StratifiedComplex D.Label 0} (hP : ∀ v ∈ P.vertices, IsModelledAt D.adjacency P v) :
    ∀ v ∈ P.underlying.vertices,
      IsModelledAt (DefectData.closed.{u} n).adjacency P.underlying v := fun v hv =>
  (hP v (mem_faces.2 (Option.isSome_map.symm.trans (mem_faces.1 hv)))).underlying hn

/-- **A modelled complex that is homeomorphic to a sphere** is homeomorphic to the boundary of a
simplex by a map that keeps the orientation. -/
theorem exists_isTopIso_joinSphere (hn : 0 < n) {D : DefectData.{u} n}
    {P : StratifiedComplex D.Label 0} (hP : ∀ v ∈ P.vertices, IsModelledAt D.adjacency P v)
    (h : P.Space ≃ₜ UnitSphere n) : ∃ (o : ℤˣ) (g : P.underlying.Space ≃ₜ (joinSphere 0
      ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ o (empty (bulkLabels.{u} n) (n + 1))).Space), IsTopIso g := by
  obtain ⟨k⟩ := FurtherNotions.DefectData.nonempty_homeomorph_joinSphere (L := bulkLabels.{u} n)
    (c := 0) (y := ⟨⟨⟩, rfl⟩) (o := 1) (n + 1).zero_le
  have : PreconnectedSpace P.underlying.Space := by
    have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere (E := Euc (n + 1)) (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast Nat.succ_lt_succ hn) 0 1)
    exact (h.symm.trans P.underlyingSpace).surjective.denseRange.preconnectedSpace
      (Homeomorph.continuous _)
  let g := P.underlyingSpace.symm.trans (h.trans k.symm)
  rcases isTopIso_or_isTopIso_reverse hn (isModelledAt_underlying hn hP) (isSphere_closed hn 1).1 g
    with hg | hg
  · exact ⟨1, g, hg⟩
  · refine ⟨-1, ?_⟩
    rw [← reverse_joinSphere]
    exact ⟨g, hg⟩

end DefectTQFT
