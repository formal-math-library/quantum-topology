import Canon.Lemmas.DefectTQFT.Orbifold.LinkModel

/-!
# Data that put the transverse spheres of duals around their labels

If defect data put, around each label of an orbifold tuple, the sphere transverse to that stratum
in a decorated dual, then every decorated dual of an oriented complex is modelled on them at the
simplices with spherical links, in the interior and in an end.

## Main definitions

* `DefectTQFT.OrbifoldLabels.HasLowerSpheres`: the data put these spheres around the labels.

## Main results

* `DefectTQFT.OrbifoldLabels.lowerSphere_one`: nothing is transverse to the dual of a vertex.
* `DefectTQFT.OrbifoldLabels.isModelledAt_natDual_of_lowerSpheres`: the models.
-/

noncomputable section

open Finset Pachner

namespace DefectTQFT

universe u

open StratifiedComplex

/-- Over a point the sign of the plain part reverses the transverse sphere, in any dimension. -/
theorem joinSphere_one_reverse {n : ℕ} {L : Fin (n + 1) → Type u} (x : Σ i, L i)
    (hx : (x.1 : ℕ) = 0) (S : StratifiedComplex L (x.1 + 1)) :
    joinSphere 1 x 1 S.reverse = joinSphere 1 x (-1) S := by
  refine ext_of_isTop (fun _ => rfl) fun u hu => ?_
  obtain ⟨y, hy, hc⟩ := id hu
  have hlab : joinLabel 1 x S.reverse u = some y := hy
  refine (if_pos hu).trans ((if_pos ⟨y, hy, hc⟩).trans ?_).symm
  simp only [joinLabel] at hlab
  split_ifs at hlab with h h'
  · exfalso
    simp only [not_or, not_not] at h
    have h1 := card_lt_card h.2.1
    rw [card_range, hx] at h1
    refine h.1 (eq_empty_of_forall_notMem fun w hw => ?_)
    rcases Nat.mod_two_eq_zero_or_one w with hm | hm
    · exact notMem_empty (w / 2) (card_eq_zero.1 (show (evenPart u).card = 0 by omega) ▸
        mem_image.2 ⟨w, mem_filter.2 ⟨hw, hm⟩, rfl⟩)
    · exact notMem_empty (w / 2) (h' ▸ mem_image.2 ⟨w, mem_filter.2 ⟨hw, hm⟩, rfl⟩)
  · have htop : S.IsTop (oddPart u) := by
      refine ⟨y, hlab, ?_⟩
      have hle := S.card_le hlab
      simp only [not_or, not_not] at h
      have he := card_lt_card h.2.1
      rw [card_range] at he
      have h2 : u.card ≤ (evenPart u).card + (oddPart u).card :=
        (card_le_card (subset_of_parts subset_rfl subset_rfl)).trans
          ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
      omega
    rw [if_neg h', if_neg h', orient_reverse htop]
    simp

namespace OrbifoldLabels

variable {n : ℕ} {D : DefectData.{u} n} (A : OrbifoldLabels D)

/-- The data put around the label of each stratum below the top and around both point labels the
sphere that is transverse to it in a dual, reversed at negative points. -/
structure HasLowerSpheres : Prop where
  adjacency_label : ∀ j : Fin n, ∀ h : (j : ℕ) + 1 < n, D.adjacency ⟨j + 1, h⟩ (A.label j) 1 =
    Class.mk (A.lowerSphere (n - j) (j + 1))
  adjacency_pos : ∀ h : 0 < n, D.adjacency ⟨0, h⟩ A.pos 1 = Class.mk (A.lowerSphere (n + 1) 0)
  adjacency_neg : ∀ h : 0 < n,
    D.adjacency ⟨0, h⟩ A.neg (-1) = Class.mk (A.lowerSphere (n + 1) 0).reverse

/-- Nothing is transverse to the dual of a vertex. -/
theorem lowerSphere_one (i : ℕ) :
    A.lowerSphere 1 i = StratifiedComplex.empty D.Label (i + 1) := by
  have hl : ∀ u, A.lowerLabel 1 i u = none := fun u => by
    rw [lowerLabel, if_neg]
    rintro ⟨⟨hne, hmem, -⟩, -⟩
    obtain ⟨m, hm⟩ := hne
    obtain ⟨hs, hs'⟩ := hmem _ (mem_image_of_mem _ hm)
    have := card_lt_card (show Finset.equivBitIndices m ⊂ range 1 from hs)
    rw [card_range] at this
    have := hs'.card_pos
    omega
  refine ext_of_isTop hl fun u hu => ?_
  obtain ⟨x, hx, -⟩ := hu
  rw [show (A.lowerSphere 1 i).label u = none from hl u] at hx
  exact absurd hx.symm (Option.some_ne_none x)

/-- In the dual of an oriented complex a simplex with a spherical link and at most `n` vertices has
a model, if the transverse spheres are put around the labels of positive index. -/
theorem isModelledAt_natDual_of_card_le
    {adj : ∀ i : Fin n, D.Label i.castSucc → ℤˣ → Class D.Label (i + 1)}
    (hadj : ∀ j : Fin n, ∀ h : (j : ℕ) + 1 < n,
      adj ⟨j + 1, h⟩ (A.label j) 1 = Class.mk (A.lowerSphere (n - j) (j + 1)))
    {c N : ℕ} (hNc : N + c = n) {K : Set (Finset ℕ)} (hK : IsFiniteComplex K)
    {σ : Finset ℕ → ℤˣ} {ω : (Fin (N + 1) → ℕ) → ℤ} {s : Finset ℕ} (hs : s ∈ K)
    (hne : s.Nonempty) (hcard : s.card ≤ N + 1) (hn : s.card ≤ n)
    (hlink : IsSphere (N + 1 - s.card) (Pachner.link K s)) (h : IsCycleAround N K s σ ω) :
    IsModelledAt adj (A.natDual c K hK (natSign σ)) (Finset.equivBitIndices.symm s) := by
  obtain ⟨o, hotop, hloc⟩ :=
    A.exists_equivalent_natDual_link (c := c) hNc hK hs hne hcard hlink h
  obtain ⟨hlab, hequiv⟩ := hloc 1 (A.stratum s.card (natSign σ (s.sort (· ≤ ·))))
    (by rw [one_mul])
  simp only [one_mul] at hlab hequiv
  have hp0 := hne.card_pos
  have hst : A.stratum s.card (natSign σ (s.sort (· ≤ ·))) =
      ⟨Fin.succ ⟨n - s.card, by omega⟩, A.label _⟩ := by
    rw [stratum, dif_pos hn, dif_pos hp0]
  rw [hst] at hlab hequiv
  set j : Fin n := ⟨n - s.card, by omega⟩
  have horient (hi : (j : ℕ) + 1 = c) :
      (A.natDual c K hK (natSign σ)).orient {Finset.equivBitIndices.symm s} = o := by
    have hc1 : n - s.card + 1 = c := hi
    rw [A.orient_natDual_singleton ⟨_, hlab, by
        rw [card_singleton]; show 1 + c = n - s.card + 1 + 1; omega⟩, hotop (by omega),
      show c * (n + 1 - s.card + 1) = c * (c + 1) by rw [show n + 1 - s.card = c by omega],
      (Nat.even_mul_succ_self c).neg_one_pow, one_mul]
  refine ⟨⟨j.succ, A.label j⟩, o, hlab, ?_, ?_⟩
  · show c ≤ n - s.card + 1
    omega
  · rcases Nat.lt_or_ge 1 s.card with h2 | h1
    · have hj : (j : ℕ) + 1 < n := by show n - s.card + 1 < n; omega
      refine Or.inr ⟨⟨j + 1, hj⟩, A.label j, 1, A.lowerSphere (n - j) (j + 1), rfl,
        (hadj j hj).symm, fun hi => ?_, fun _ => rfl, fun h0 => absurd h0 (Nat.succ_ne_zero _), ?_⟩
      · rw [horient hi, mul_one]
      · rw [show n - (j : ℕ) = s.card by show n - (n - s.card) = s.card; omega]
        exact hequiv
    · have hp1 : s.card = 1 := by omega
      refine Or.inl ⟨Fin.ext (by show n - s.card + 1 = n; omega), fun hi => (horient hi).symm, ?_⟩
      rw [hp1, lowerSphere_one] at hequiv
      exact hequiv

/-- In the dual of an oriented complex every simplex with a spherical link has a model, if the
data put the transverse spheres around the labels. -/
theorem isModelledAt_natDual_of_lowerSpheres (hA : A.HasLowerSpheres)
    (hn : 0 < n) {c N : ℕ} (hNc : N + c = n) (hc : c ≤ 1) {K : Set (Finset ℕ)}
    (hK : IsFiniteComplex K) {σ : Finset ℕ → ℤˣ} {ω : (Fin (N + 1) → ℕ) → ℤ} {s : Finset ℕ}
    (hs : s ∈ K) (hne : s.Nonempty) (hcard : s.card ≤ N + 1)
    (hlink : IsSphere (N + 1 - s.card) (Pachner.link K s)) (h : IsCycleAround N K s σ ω) :
    IsModelledAt D.adjacency (A.natDual c K hK (natSign σ)) (Finset.equivBitIndices.symm s) := by
  rcases Nat.lt_or_ge n s.card with hge | hle
  swap
  · exact A.isModelledAt_natDual_of_card_le hA.adjacency_label hNc hK hs hne hcard hle hlink h
  obtain rfl : c = 0 := by omega
  obtain ⟨o, hotop, hloc⟩ :=
    A.exists_equivalent_natDual_link (c := 0) hNc hK hs hne hcard hlink h
  obtain ⟨hlab, hequiv⟩ := hloc 1 (A.stratum s.card (natSign σ (s.sort (· ≤ ·))))
    (by rw [one_mul])
  simp only [one_mul] at hlab hequiv
  have hp' : s.card = N + 1 := by omega
  have hst : ∀ ε : ℤˣ, A.stratum s.card ε = ⟨0, if ε = 1 then A.pos else A.neg⟩ := fun ε => by
    rw [stratum, dif_neg (by omega : ¬s.card ≤ n)]
  have horient' := A.orient_natDual_singleton (σ := σ) ⟨_, hlab, by rw [hst, card_singleton]; simp⟩
  rw [zero_mul, pow_zero, one_mul, ← hotop hp'] at horient'
  rw [← hotop hp', hst] at hlab hequiv
  rw [show s.card = n + 1 by omega] at hequiv
  rcases Int.units_eq_one_or o with ho | ho
  · rw [ho] at hlab hequiv horient'
    rw [if_pos rfl] at hlab hequiv
    exact ⟨⟨0, A.pos⟩, 1, hlab, Nat.zero_le _, Or.inr ⟨⟨0, hn⟩, A.pos, 1,
      A.lowerSphere (n + 1) 0, rfl, (hA.adjacency_pos hn).symm,
      fun _ => by rw [one_mul, horient'],
      fun _ => rfl, fun _ => rfl, hequiv⟩⟩
  · rw [ho] at hlab hequiv horient'
    rw [if_neg (by decide)] at hlab hequiv
    refine ⟨⟨0, A.neg⟩, 1, hlab, Nat.zero_le _, Or.inr ⟨⟨0, hn⟩, A.neg, -1,
      (A.lowerSphere (n + 1) 0).reverse, rfl, (hA.adjacency_neg hn).symm,
      fun _ => by rw [one_mul, horient'], fun h => absurd h (lt_irrefl 0),
      fun _ => rfl, ?_⟩⟩
    refine equivalence_equivalent.trans hequiv ?_
    have := joinSphere_one_reverse (⟨0, A.neg⟩ : Σ i, D.Label i) rfl (A.lowerSphere (n + 1) 0)
    exact (congrArg (Equivalent _) this).mpr (equivalence_equivalent.refl _)

end OrbifoldLabels

end DefectTQFT

end
