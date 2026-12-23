/-
Triangulated oriented surfaces whose simplices form a sphere.
-/
import Canon.AlgebraicTopology.TQFT.Defect.LocalModels
import Canon.Lemmas.DefectTQFT.SmoothSphere.CoherentSigns
import Canon.Lemmas.DefectTQFT.SmoothSphere.Proofs.WallFan
import Canon.Lemmas.FurtherTheory.PointDefects.Invariance
import Canon.Lemmas.OrientedStratified.TopStratum
import Canon.Lemmas.FurtherNotions.DefectData.UnderlyingIso
import Canon.Lemmas.FurtherNotions.RTDefect.SphereCycles

/-!
# The underlying sphere of a triangulated surface

A labelled complex that triangulates an oriented surface and has the simplices of a piecewise linear
sphere is a piecewise linear sphere with its signs.

## Main results

* `OrientedStratified.Stratification.HasTopCoordinates.hasSign`
* `DefectTQFT.StratifiedComplex.exists_equivalent_underlying`
-/

open Set Filter Topology SignedModel OrientedStratified

universe u

namespace OrientedStratified.Stratification

/-- Coordinates of the top stratum have the same sign for the orientation of the manifold. -/
theorem HasTopCoordinates.hasSign {X : Type} [TopologicalSpace X] {n : ℕ}
    {M : Stratification fullSpace n X} (hM : M.IsTopOriented) {σ : ℤˣ} {q : X → Fin n → ℝ} {x : X}
    (h : M.HasTopCoordinates n σ q x) : M.orientation.HasSign σ q x := by
  obtain ⟨hx, c, hc, hxc, g, hg, hq⟩ := h
  obtain ⟨d, hd, hxd, hdc⟩ := hM c hc ⟨x, hx⟩ hxc
  refine ⟨d, hd, hxd, g, by rwa [hdc.self_of_nhds], ?_⟩
  have h1 : ∀ᶠ y : M.stratum n in 𝓝 ⟨x, hx⟩, q y = g (d y).2 := by
    filter_upwards [hq, hdc] with y h2 h3
    rw [h2, h3]
  rw [← M.isOpen_stratum_self.nhdsWithin_eq hx]
  exact (eventually_nhds_subtype_iff _ ⟨x, hx⟩ fun y => q y = g (d y).2).1 h1

end OrientedStratified.Stratification

namespace DefectTQFT.StratifiedComplex

open FurtherTheory.PointDefects

/-- A complex with the bulk label only is its underlying manifold. -/
theorem underlying_bulk {n c : ℕ} (P : StratifiedComplex (bulkLabels.{u} n) c) :
    P.underlying = P := by
  refine ext_of_isTop (fun s => ?_) fun s hs => if_pos hs
  rcases hs : P.label s with _ | ⟨i, ⟨⟨⟩, rfl⟩⟩ <;> simp [underlying, hs]

/-- A piecewise linear sphere is a sphere without decoration. -/
theorem isDefectSphere_closed {P : StratifiedComplex (bulkLabels.{u} 3) 1} {o : ℤˣ}
    (h : P.Equivalent (joinSphere 1 ⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩ o (empty (bulkLabels.{u} 3) (3 + 1)))) :
    IsDefectSphere (DefectData.closed.{u} 3).adjacency (i := 0) P := by
  let J : StratifiedComplex (bulkLabels.{u} 3) 1 :=
    joinSphere 1 ⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩ o (empty (bulkLabels.{u} 3) (3 + 1))
  have hJ : Equivalent J.underlying J := by
    rw [underlying_bulk]
    exact ⟨Iso.refl J⟩
  refine FurtherNotions.DefectData.isDefectSphere_of_equivalent (D := DefectData.closed.{u} 3) (i := 0)
    (S := J) (equivalence_equivalent.symm h) ⟨?_, o, hJ⟩
  exact isModelledAt_joinSphere_one (D := DefectData.closed.{u} 3) (x := ⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩)
    (by simp) (fun K v hK => (hasInvariantModels _ _ K v hK).1) fun K v o' hlab hlink hor =>
      ⟨_, o', hlab, by simp, .inl ⟨rfl, hor, hlink ▸ ⟨Iso.refl _⟩⟩⟩

/-- A labelled complex that triangulates an oriented surface and has the simplices of a piecewise
linear sphere is a piecewise linear sphere with its signs. -/
theorem exists_equivalent_underlying {X : Type} [TopologicalSpace X]
    {M : Stratification fullSpace 2 X} (hM : M.IsTopOriented) {L : Fin 3 → Type u}
    {k : X → Σ i, L i} {P : StratifiedComplex (bulkLabels.{u} 3) 1} {o : ℤˣ}
    (h : P.Equivalent (joinSphere 1 ⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩ o (empty (bulkLabels.{u} 3) (3 + 1))))
    {φ : P.Space ≃ₜ X} {S : StratifiedComplex L 0} (hS : S.faces = P.faces)
    (ht : S.IsLabelledTriangulation M k ((congrSpace hS).trans φ)) :
    ∃ o : ℤˣ, Equivalent S.underlying
      (joinSphere 0 ⟨Fin.last 2, ⟨⟨⟩, rfl⟩⟩ o (empty (bulkLabels.{u} 2) (2 + 1))) := by
  have hP := isDefectSphere_closed h
  have hc : ∀ x : P.Space, ∃ ψ : OpenPartialHomeomorph P.Space (EuclideanSpace ℝ (Fin 2)),
      x ∈ ψ.source := fun x => by
    obtain ⟨ψ, hψ⟩ := exists_euclideanChart M.orientation (φ x)
    exact ⟨φ.toOpenPartialHomeomorph.trans ψ, trivial, hψ⟩
  have : PreconnectedSpace P.Space := FurtherNotions.RTDefect.preconnectedSpace
    (D := DefectData.closed.{u} 3) (S := P) hP
  obtain ⟨κ, hκ⟩ := exists_hasSign_simplexCoords (a := M.orientation) (φ := φ) fun v hv => by
    obtain ⟨C⟩ := FurtherNotions.RTDefect.nonempty_cyclicOrder (D := DefectData.closed.{u} 3)
      (S := P) hP hv
    exact exists_isFan C hc
  have hor : ∀ s ∈ P.faces, s.card = 3 → S.orient s = κ * P.orient s := fun s hs h3 => by
    obtain ⟨x, hx⟩ := exists_support_eq (hS ▸ hs : s ∈ S.faces)
    have htop : S.IsTop s := by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hS ▸ hs : s ∈ S.faces)
      have h1 := S.card_le hy
      have h2 := y.1.is_le
      exact ⟨y, hy, by omega⟩
    have h1 := (ht.hasTopCoordinates (j := 2) h3 htop hx).hasSign hM
    exact h1.unique le_rfl (hκ h3 (congrSpace hS x) ((support_eq_of_faces hS _).symm.trans hx))
  have key : ∀ (R : StratifiedComplex (bulkLabels.{u} 3) 1) (o' : ℤˣ), R.faces = P.faces →
      (∀ s, R.IsTop s → R.orient s = κ * P.orient s) →
      Equivalent R (joinSphere 1 ⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩ o' (empty (bulkLabels.{u} 3) (3 + 1))) →
      Equivalent S.underlying
        (joinSphere 0 ⟨Fin.last 2, ⟨⟨⟩, rfl⟩⟩ o' (empty (bulkLabels.{u} 2) (2 + 1))) := by
    intro R o' hR hRo hRe
    refine equivalent_of_bulk (by omega) ?_ ?_ (fun s hs hs' => ?_) (fun s hs hs' => ?_) hRe
    · rw [hR, ← hS]
      ext s
      simp [mem_faces, underlying]
    · ext s
      simp only [mem_faces, joinSphere, joinLabel, StratifiedComplex.empty, Fin.val_last]
      norm_num
      split_ifs <;> simp
    · have h1 : S.underlying.orient s = S.orient s := if_pos hs
      rw [h1, hRo s hs']
      obtain ⟨⟨i, ⟨⟨⟩, rfl⟩⟩, hy, hyc⟩ := hs'
      refine hor s (hR ▸ mem_faces.2 (by rw [hy]; rfl)) ?_
      simpa using hyc
    · refine (if_pos hs).trans (Eq.trans ?_ (if_pos hs').symm)
      simp [StratifiedComplex.empty]
  rcases Int.units_eq_one_or κ with rfl | rfl
  · exact ⟨o, key P o rfl (fun s _ => (one_mul _).symm) h⟩
  · refine ⟨-o, key P.reverse (-o) rfl (fun s hs => ?_) ?_⟩
    · rw [orient_reverse (isTop_reverse.1 hs), neg_one_mul]
    · rw [← reverse_joinSphere]
      exact h.map Iso.reverse

end DefectTQFT.StratifiedComplex
