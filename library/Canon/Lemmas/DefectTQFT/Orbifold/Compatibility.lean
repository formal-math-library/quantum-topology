import Canon.Lemmas.DefectTQFT.Orbifold.MovesInvariance
import Canon.Lemmas.DefectTQFT.Orbifold.SideBordisms
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.Models
import Canon.Lemmas.FurtherTheory.PointDefects.Invariance
import Canon.Lemmas.FurtherTheory.RTDefect.JoinSuspension

/-!
# The two conditions on orbifold data

The labels of an orbifold datum are compatible with the defect data: around each label the data put
the sphere that is transverse to its stratum in the decorated dual of a triangulation.  This is so
exactly when the decorated dual of the boundary of the top simplex is modelled on the data at all of
its points.

## Main results

* `DefectTQFT.OrbifoldLabels.hasLowerSpheres_iff`: the two forms of the compatibility.
* `DefectTQFT.exists_orbifoldDatum_iff`: the labels of orbifold data.
-/

noncomputable section

open Finset Pachner CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u w

namespace StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n}

/-- Isomorphic joins without a plain sphere have isomorphic transverse spheres, up to the signs. -/
theorem equivalent_of_joinSphere_self {L : Fin (n + 1) → Type u} {x : Σ i, L i} {o o' : ℤˣ}
    {S S' : StratifiedComplex L (x.1 + 1)}
    (h : Equivalent (joinSphere (x.1 + 1) x o S) (joinSphere (x.1 + 1) x o' S')) :
    Equivalent (if o = 1 then S.reverse else S) (if o' = 1 then S'.reverse else S') := by
  have hm : ∀ P : StratifiedComplex L (x.1 + 1), Equivalent P (P.map (2 * · + 1)) := fun P =>
    (exists_iso_map P fun a _ b _ h => by simpa using h).nonempty
  rw [joinSphere_self, joinSphere_self] at h
  exact equivalence_equivalent.trans (hm _)
    (equivalence_equivalent.trans h (equivalence_equivalent.symm (hm _)))

/-- Complexes with isomorphic reverses are isomorphic. -/
theorem Equivalent.of_reverse {L : Fin (n + 1) → Type u} {c : ℕ} {S S' : StratifiedComplex L c}
    (h : Equivalent S.reverse S'.reverse) : Equivalent S S' := by
  obtain ⟨e⟩ := h
  have e' := e.reverse
  rw [reverse_reverse_eq, reverse_reverse_eq] at e'
  exact ⟨e'⟩

/-- In a join of spheres that is modelled on defect data the transverse sphere is that of the
data. -/
theorem class_mk_eq_adjacency {i : Fin n} {y : D.Label i.castSucc} {o : ℤˣ}
    {S : StratifiedComplex D.Label (i + 1)} {c k : ℕ} (hi : 0 < (i : ℕ))
    (hk : (i : ℕ) + 1 = c + (k + 1))
    (h : ∀ v ∈ (joinSphere c ⟨i.castSucc, y⟩ o S).vertices,
      IsModelledAt D.adjacency (joinSphere c ⟨i.castSucc, y⟩ o S) v) :
    Class.mk S = D.adjacency i y 1 := by
  induction k generalizing c with
  | zero =>
    obtain rfl : (i : ℕ) = c := by omega
    obtain ⟨-, hl, ho⟩ := isSuspension_joinSphere (x := (⟨i.castSucc, y⟩ : Σ i, D.Label i)) rfl o S
    obtain ⟨x, o', hx, -, h⟩ := h 2 (Option.isSome_iff_exists.2 ⟨_, hl⟩)
    obtain rfl := Option.some_inj.1 (hl.symm.trans hx)
    obtain ⟨h, -⟩ | ⟨i', y', ε, S', hxy, hS', hε, hi', -, e⟩ := h
    · exact absurd h (Fin.castSucc_lt_last i).ne
    · obtain rfl : i = i' := Fin.castSucc_injective _ (congrArg Sigma.fst hxy)
      obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 hxy).2
      obtain rfl := hi' hi
      obtain rfl : o' = o := (mul_one o').symm.trans ((hε rfl).trans ho)
      rw [show (2 : ℕ) = 2 * (0 + 1) from rfl, link_joinSphere hk] at e
      refine (class_mk_eq_mk_iff.2 ?_).trans hS'
      have e' := equivalent_of_joinSphere_self e
      split_ifs at e'
      exacts [e'.of_reverse, e']
  | succ k ih =>
    have hl := label_joinSphere_last (x := (⟨i.castSucc, y⟩ : Σ i, D.Label i)) (o := o) (S := S) hk
    refine ih (c := c + 1) (by omega) fun v hv => ?_
    rw [← link_joinSphere hk] at hv ⊢
    exact FurtherTheory.PointDefects.isModelledAt_link (h _ (mem_faces.2 (by rw [hl]; rfl))) hv

/-- At a point modelled on defect data the transverse sphere is that of the data for the sign of the
point. -/
theorem adjacency_eq_of_point {i : Fin n} (hi : (i : ℕ) = 0) {y : D.Label i.castSucc}
    {P : StratifiedComplex D.Label 0} {v : ℕ} (h : IsModelledAt D.adjacency P v)
    (hl : P.label {v} = some ⟨i.castSucc, y⟩) {T : StratifiedComplex D.Label (i + 1)}
    (e : Equivalent (P.link v) (joinSphere 1 ⟨i.castSucc, y⟩ (P.orient {v}) T)) :
    D.adjacency i y (P.orient {v}) = Class.mk (if P.orient {v} = 1 then T else T.reverse) := by
  obtain ⟨i, hin⟩ := i
  obtain rfl : i = 0 := hi
  obtain ⟨x, o, hx, -, h⟩ := h
  obtain rfl := Option.some_inj.1 (hl.symm.trans hx)
  obtain ⟨h, -⟩ | ⟨i, z, ε, S, hxy, hS, hε, -, ho, e'⟩ := h
  · exact absurd h (Fin.castSucc_lt_last _).ne
  · obtain rfl := Fin.castSucc_injective _ (congrArg Sigma.fst hxy)
    obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 hxy).2
    obtain rfl := ho rfl
    obtain hε : ε = P.orient {v} := (one_mul ε).symm.trans (hε rfl)
    have key := equivalent_of_joinSphere_self
      (x := (⟨(⟨0, hin⟩ : Fin n).castSucc, y⟩ : Σ i, D.Label i))
      (equivalence_equivalent.trans (equivalence_equivalent.symm e') e)
    rw [if_pos rfl] at key
    rw [← hε, ← hS, hε]
    refine class_mk_eq_mk_iff.2 (Equivalent.of_reverse ?_)
    split_ifs at key ⊢
    · exact key
    · rwa [reverse_reverse_eq]

end StratifiedComplex

namespace OrbifoldLabels

variable {m : ℕ} {D : DefectData.{u} (m + 1)} (A : OrbifoldLabels D)

/-- The label of a simplex of the boundary of the top simplex in the dual, and its link there: the
join of a sphere of its stratum with the transverse sphere. -/
theorem exists_equivalent_link (ε : ℤˣ) {s : Finset ℕ} (hs : s.Nonempty)
    (hs' : s ⊂ range (m + 1 + 2)) {x : Σ i, D.Label i}
    (hx : x = A.stratum s.card (natSign (facetSigns m ε) (s.sort (· ≤ ·)))) :
    ∃ o : ℤˣ, (s.card = m + 1 + 1 → o = natSign (facetSigns m ε) (s.sort (· ≤ ·))) ∧
      (A.sphereComplex ε).label {Finset.equivBitIndices.symm s} = some x ∧
      StratifiedComplex.Equivalent
        ((A.sphereComplex ε).link (Finset.equivBitIndices.symm s))
        (StratifiedComplex.joinSphere 1 x o (A.lowerSphere s.card x.1)) := by
  obtain ⟨ω, hω⟩ := exists_isCycleSigns_boundary (m + 1) ε
  have hcard := card_lt_card hs'
  rw [card_range] at hcard
  obtain ⟨o, ho, h⟩ := A.exists_equivalent_natDual_link (c := 0) (N := m + 1) rfl
    (isFiniteComplex_boundary (nonempty_range_iff.2 (Nat.succ_ne_zero _)))
    (mem_boundary.2 hs') hs (by omega)
    (isSphere_link_boundary (mem_boundary.2 hs') (by rw [card_range]; omega))
    (σ := facetSigns m ε) (ω := ω)
    ⟨hω.mem_of_ne_zero, hω.finite, hω.alternating, fun f _ => hω.boundary f, hω.natSign_eq⟩
  have h := h 1 x (by rwa [one_mul])
  simp only [one_mul] at h
  rw [sphereComplex_eq_natDual_boundary]
  exact ⟨o, ho, h⟩

/-- A point of the dual of the boundary of the top simplex with the sign `δ`, and its link. -/
theorem exists_point_link (δ : ℤˣ) : ∃ (ε : ℤˣ) (v : ℕ),
    (A.sphereComplex ε).label {v} = some ⟨0, if δ = 1 then A.pos else A.neg⟩ ∧
      (A.sphereComplex ε).orient {v} = δ ∧
      StratifiedComplex.Equivalent ((A.sphereComplex ε).link v)
        (StratifiedComplex.joinSphere 1 ⟨0, if δ = 1 then A.pos else A.neg⟩ δ
          (A.lowerSphere (m + 1 + 1) 0)) := by
  obtain ⟨s, hs⟩ : ∃ s, s = range (m + 1 + 1) := ⟨_, rfl⟩
  have hc : s.card = m + 1 + 1 := by rw [hs, card_range]
  have hne : s.Nonempty := card_pos.1 (by omega)
  obtain ⟨ε, hε⟩ : ∃ ε, natSign (facetSigns m ε) (s.sort (· ≤ ·)) = δ := by
    refine ⟨δ * (-1) ^ ((range (m + 1 + 2) \ s).sum id), ?_⟩
    rw [natSign, sort_toFinset, inversions_eq_zero (Finset.pairwise_sort _ _), pow_zero, mul_one,
      facetSigns, mul_assoc, Int.units_mul_self, mul_one]
  obtain ⟨o, ho, hl, e⟩ := A.exists_equivalent_link ε hne
    (hs ▸ (range_subset_range.2 (Nat.le_succ _)).ssubset_of_ne fun h => by
      simpa using congrArg card h)
    (x := ⟨0, if δ = 1 then A.pos else A.neg⟩) (by
      rw [hε, hc, stratum, dif_neg (by omega)])
  obtain rfl : o = δ := (ho hc).trans hε
  rw [hc] at e
  refine ⟨ε, _, hl, ?_, e⟩
  rw [sphereComplex_eq_natDual_boundary] at hl ⊢
  rw [A.orient_natDual_singleton ⟨_, hl, by simp⟩, hε, Nat.zero_mul, pow_zero, one_mul]

/-- **The compatibility of the labels.**  Around each label the data put the sphere transverse to
its stratum in a dual exactly when the dual of the boundary of the top simplex, with either sign, is
modelled on the data at all of its points. -/
theorem hasLowerSpheres_iff : A.HasLowerSpheres ↔ ∀ ε, ∀ v ∈ (A.sphereComplex ε).vertices,
    StratifiedComplex.IsModelledAt D.adjacency (A.sphereComplex ε) v := by
  refine ⟨fun hA ε => isModelledAt_sphereComplex hA ε, fun h => ?_⟩
  refine ⟨fun j hj => ?_, fun h0 => ?_, fun h0 => ?_⟩
  rotate_left
  · obtain ⟨ε, v, hl, ho, e⟩ := A.exists_point_link 1
    have := StratifiedComplex.adjacency_eq_of_point (i := ⟨0, h0⟩) (y := A.pos) rfl
      (h ε v (Option.isSome_iff_exists.2 ⟨_, hl⟩)) hl (T := A.lowerSphere (m + 1 + 1) 0) (ho ▸ e)
    rwa [ho, if_pos rfl] at this
  · obtain ⟨ε, v, hl, ho, e⟩ := A.exists_point_link (-1)
    have := StratifiedComplex.adjacency_eq_of_point (i := ⟨0, h0⟩) (y := A.neg) rfl
      (h ε v (Option.isSome_iff_exists.2 ⟨_, hl⟩)) hl (T := A.lowerSphere (m + 1 + 1) 0) (ho ▸ e)
    rwa [ho, if_neg (by decide)] at this
  have hj' := j.isLt
  have hs : (range (m + 1 - j)).Nonempty := nonempty_range_iff.2 (by omega)
  obtain ⟨o, -, hl, e⟩ := A.exists_equivalent_link 1 hs
    ((range_subset_range.2 (by omega)).ssubset_of_ne fun h => by
      have := congrArg card h
      rw [card_range, card_range] at this
      omega) (x := ⟨j.succ, A.label j⟩) (by
      rw [card_range, stratum, dif_pos (by omega), dif_pos (by omega)]
      exact congrArg (fun j : Fin (m + 1) => (⟨j.succ, A.label j⟩ : Σ i, D.Label i))
        (Fin.ext (by simp; omega)))
  have := (FurtherTheory.PointDefects.hasInvariantModels D 1).of_equivalent
    (StratifiedComplex.equivalence_equivalent.symm e) fun _ hv =>
      FurtherTheory.PointDefects.isModelledAt_link
        (h 1 _ (Option.isSome_iff_exists.2 ⟨_, hl⟩)) hv
  rw [card_range] at this
  exact (StratifiedComplex.class_mk_eq_adjacency (i := ⟨j + 1, hj⟩) (y := A.label j)
    (S := A.lowerSphere (m + 1 - j) (j + 1)) (k := j) (Nat.succ_pos _) (by simp; omega) this).symm

end OrbifoldLabels

/-- **An orbifold datum is a compatible and invariant choice of labels.**  The labels `A` are those
of an orbifold datum for the theory `Z` exactly when the data put around each of them the sphere
transverse to its stratum in a dual, and `Z` gives the same vector to the decorated duals of the two
sides of every oriented Pachner move, as bordisms from the empty set to their common boundary. -/
theorem exists_orbifoldDatum_iff {m : ℕ} {D : DefectData.{u} (m + 1)} {k : Type w} [Field k]
    (Z : DefectObj D ⥤ ModuleCat.{w} k) [Z.Braided] (A : OrbifoldLabels D) :
    (∃ O : OrbifoldDatum Z, O.toOrbifoldLabels = A) ↔ A.HasLowerSpheres ∧
      ∀ (S : Finset (Fin (m + 1 + 2))) (ε : ℤˣ) (E : DefectObj D)
        (B B' : DefectBordism (𝟙_ (DefectObj D)) E), S.Nonempty → S ≠ univ →
        E.complex = A.seamComplex S ε → B.complex = A.ballComplex S ε →
        Set.EqOn B.outMap id E.complex.vertices → B'.complex = A.ballComplex Sᶜ (-ε) →
        Set.EqOn B'.outMap id E.complex.vertices → Z.map B.toHom = Z.map B'.toHom := by
  refine ⟨?_, fun ⟨hA, h⟩ => ⟨⟨A, OrbifoldLabels.isModelledAt_sphereComplex hA,
    fun S hS hS' ε => ?_⟩, rfl⟩⟩
  · rintro ⟨O, rfl⟩
    refine ⟨O.toOrbifoldLabels.hasLowerSpheres_iff.2 O.isModelledAt,
      fun S ε E B B' hS hS' hE hB hBo hB' hBo' => ?_⟩
    obtain ⟨E₁, B₁, B₁', hE₁, hB₁, hBo₁, hB₁', hBo₁', h⟩ := O.map_move S hS hS' ε
    obtain rfl : E = E₁ := by
      cases E
      cases E₁
      cases hE.trans hE₁.symm
      rfl
    have hi : ∀ W V : DefectBordism (𝟙_ (DefectObj D)) E,
        Set.EqOn W.inMap V.inMap (𝟙_ (DefectObj D)).complex.vertices := fun _ _ _ hv =>
      absurd hv Bool.false_ne_true
    rw [DefectBordism.toHom_eq_of_complex_eq (hB₁.trans hB.symm) (hi _ _) (hBo₁.trans hBo.symm), h,
      DefectBordism.toHom_eq_of_complex_eq (hB'.trans hB₁'.symm) (hi _ _) (hBo'.trans hBo₁'.symm)]
  · obtain ⟨E, B, B', hE, hB, hBo, hB', hBo'⟩ :=
      OrbifoldLabels.exists_sideBordisms_of_lowerSpheres hA hS
        (by rwa [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]) ε
    exact ⟨E, B, B', hE, hB, fun _ _ => congrFun hBo _, hB', fun _ _ => congrFun hBo' _,
      h S ε E B B' hS hS' hE hB (fun _ _ => congrFun hBo _) hB' fun _ _ => congrFun hBo' _⟩

end DefectTQFT

end
