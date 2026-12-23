/-
The links of the vertices of modelled complexes are spheres.
-/
import Canon.Lemmas.FurtherTheory.PointDefects.Invariance
import Canon.Lemmas.FurtherTheory.RTDefect.JoinSuspension
import Canon.Lemmas.FurtherNotions.DefectData.UnderlyingIso

/-!
# Spheres around vertices

A complex modelled on defect data is a piecewise linear manifold: the links of its vertices are
piecewise linear spheres.

## Main results

* `DefectTQFT.StratifiedComplex.exists_equivalent_underlying_joinSphere`: joins of spheres.
* `DefectTQFT.StratifiedComplex.IsModelledAt.exists_equivalent_underlying_link`: the link of a
  vertex is a sphere.
* `DefectTQFT.StratifiedComplex.isDefectSphere_link_zero`: for a complex of dimension three it is a
  decorated sphere.
-/

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n : ℕ} {L : Fin (n + 1) → Type u}

/-- The join of a sphere in a stratum with a sphere around the stratum is a sphere. -/
theorem exists_equivalent_underlying_joinSphere {i : Fin n} (y : L i.castSucc)
    {S : StratifiedComplex L (i + 1)} (hS : ∃ o : ℤˣ, Equivalent S.underlying
      (joinSphere (i + 1) ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ o (empty (bulkLabels.{u} n) (n + 1)))) (o : ℤˣ)
    {c : ℕ} (hc : c ≤ i + 1) :
    ∃ o' : ℤˣ, Equivalent (joinSphere c ⟨i.castSucc, y⟩ o S).underlying
      (joinSphere c ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ o' (empty (bulkLabels.{u} n) (n + 1))) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hc
  induction k generalizing c with
  | zero =>
    obtain rfl : (i : ℕ) + 1 = c := hk
    obtain ⟨o', e⟩ := hS
    have hinj : Function.Injective fun a : ℕ => 2 * a + 1 := fun a b h => by simpa using h
    obtain ⟨m, -⟩ := exists_iso_map S.underlying hinj.injOn
    have h : Equivalent (joinSphere (i + 1) ⟨i.castSucc, y⟩ (-1) S).underlying S.underlying := by
      rw [show joinSphere (i + 1) ⟨i.castSucc, y⟩ (-1) S = S.map (2 * · + 1) from
        joinSphere_eq_map (x := ⟨i.castSucc, y⟩) S, map_underlying hinj]
      exact ⟨m.symm⟩
    rcases Int.units_eq_one_or o with rfl | rfl
    · have h1 : joinSphere (i + 1) ⟨i.castSucc, y⟩ 1 S =
          (joinSphere (i + 1) ⟨i.castSucc, y⟩ (-1) S).reverse := by
        rw [reverse_joinSphere, neg_neg]
      refine ⟨-o', ?_⟩
      rw [h1, underlying_reverse, ← reverse_joinSphere _ _ o']
      exact (equivalence_equivalent.trans h e).map Iso.reverse
    · exact ⟨o', equivalence_equivalent.trans h e⟩
  | succ k ih =>
    obtain ⟨o', e⟩ := ih (c := c + 1) (by omega) (by omega)
    obtain ⟨K, p, q, hK, eK, eL, hl, -⟩ :=
      exists_isSuspension_joinSphere (x := ⟨i.castSucc, y⟩) (c := c) (by simp; omega) o S
    refine ⟨o', equivalence_equivalent.trans (equivalence_equivalent.symm (eK.map Iso.underlying))
      (hK.underlying.equivalent_joinSphere (by simp; omega) (congrArg (Option.map _) hl)
        (fun h => by simp at h; omega) ?_)⟩
    rw [link_underlying]
    exact equivalence_equivalent.trans (eL.map Iso.underlying) e

/-- The sphere of a region is the boundary of a simplex. -/
theorem underlying_joinSphere_last {c : ℕ} (hc : c ≤ n + 1) (y : L (Fin.last n)) (o : ℤˣ) :
    (joinSphere c ⟨Fin.last n, y⟩ o (empty L (n + 1))).underlying =
      joinSphere c ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ o (empty (bulkLabels.{u} n) (n + 1)) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hc
  have hl (u : Finset ℕ) : (joinSphere c ⟨Fin.last n, y⟩ o (empty L (n + 1))).underlying.label u =
      (joinSphere c ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ o (empty (bulkLabels.{u} n) (n + 1))).label u := by
    rw [label_joinSphere hk]
    change Option.map _ ((joinSphere c ⟨Fin.last n, y⟩ o (empty L (n + 1))).label u) = _
    rw [label_joinSphere hk]
    split_ifs <;> rfl
  refine ext_of_isTop hl fun u hu => ?_
  obtain ⟨hu', ho⟩ := orient_underlying hu
  have h : oddPart u = ∅ := by
    by_contra h
    have := hu'.mem_faces
    rw [mem_faces, label_joinSphere hk] at this
    split_ifs at this <;> cases this
  rw [ho, orient_joinSphere_eq hk hu', orient_joinSphere_eq hk (by simpa only [IsTop, hl] using hu),
    if_pos h, if_pos h]

variable {D : DefectData.{u} n} {c : ℕ}

/-- **Complexes modelled on defect data are manifolds**: the link of a vertex is a sphere. -/
theorem IsModelledAt.exists_equivalent_underlying_link {P : StratifiedComplex D.Label c} {v : ℕ}
    (h : IsModelledAt D.adjacency P v) : ∃ o : ℤˣ, Equivalent (P.link v).underlying
      (joinSphere (c + 1) ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ o (empty (bulkLabels.{u} n) (n + 1))) := by
  obtain ⟨x, o, -, hc, ⟨hx, -, e⟩ | ⟨i, y, ε, S, rfl, hS, -, -, -, e⟩⟩ := h
  · obtain ⟨j, y⟩ := x
    obtain rfl : j = Fin.last n := hx
    exact ⟨o, underlying_joinSphere_last (Nat.succ_le_succ hc) y o ▸ e.map Iso.underlying⟩
  · obtain ⟨S', hS', h⟩ := D.exists_isDefectSphere i y ε
    have hS := FurtherNotions.DefectData.isDefectSphere_of_equivalent
      (class_mk_eq_mk_iff.1 (hS'.trans hS.symm)) h
    obtain ⟨o', e'⟩ := exists_equivalent_underlying_joinSphere y hS.2 o (c := c + 1)
      (by simpa using hc)
    exact ⟨o', equivalence_equivalent.trans (e.map Iso.underlying) e'⟩

/-- The link of a vertex of a modelled complex of dimension three is a decorated sphere. -/
theorem isDefectSphere_link_zero {D : DefectData.{u} 3} {P : StratifiedComplex D.Label 0} {v : ℕ}
    (h : IsModelledAt D.adjacency P v) : IsDefectSphere D.adjacency (i := 0) (P.link v) :=
  ⟨fun _ hw => FurtherTheory.PointDefects.isModelledAt_link h hw,
    h.exists_equivalent_underlying_link⟩

end DefectTQFT.StratifiedComplex
