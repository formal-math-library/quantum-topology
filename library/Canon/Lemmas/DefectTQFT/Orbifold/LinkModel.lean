import Canon.Lemmas.DefectTQFT.Orbifold.Filling
import Canon.Lemmas.DefectTQFT.Orbifold.JoinShape
import Canon.Lemmas.DefectTQFT.Orbifold.Link

/-!
# The local models of a decorated dual

Signs of a complex that cancel around a simplex give the signs of a cycle on its link. So where
the link is a sphere, the link of the barycentre in the decorated dual is the join of a sphere of
the dual stratum with the transverse sphere, and the dual is modelled on any defect data for
which the dual of the boundary of the simplex is.

Everything here serves the proof that the orbifold of a defect theory is a closed theory.

## Main definitions

* `DefectTQFT.IsCycleAround d K s σ ω`: signs whose cycle cancels at the ridges containing `s`.

## Main results

* `DefectTQFT.OrbifoldLabels.exists_equivalent_natDual_link`: the local shape.
* `DefectTQFT.OrbifoldLabels.isModelledAt_natDual`: the comparison with the boundary of a simplex.
-/

noncomputable section

open Finset Pachner

namespace DefectTQFT

universe u

/-- Signs `σ` on the simplices with `d + 1` vertices of `K` with their values `ω` on orderings,
which alternate and cancel at the ridges containing `s`. -/
structure IsCycleAround (d : ℕ) (K : Set (Finset ℕ)) (s : Finset ℕ) (σ : Finset ℕ → ℤˣ)
    (ω : (Fin (d + 1) → ℕ) → ℤ) : Prop where
  /-- Only orderings of simplices of `K` carry a value. -/
  mem_of_ne_zero : ∀ g, ω g ≠ 0 → Function.Injective g ∧ univ.image g ∈ K
  /-- Finitely many orderings carry a value. -/
  finite : (Function.support ω).Finite
  /-- Reordering multiplies by the sign. -/
  alternating : ∀ g (τ : Equiv.Perm (Fin (d + 1))), ω (g ∘ τ) = (Equiv.Perm.sign τ : ℤ) * ω g
  /-- The values cancel at the ridges containing `s`. -/
  boundary : ∀ h : Fin d → ℕ, s ⊆ univ.image h → ∑ᶠ x, ω (Fin.cons x h) = 0
  /-- The values are those of the signs. -/
  natSign_eq : ∀ g, Function.Injective g → univ.image g ∈ K →
    ((natSign σ (List.ofFn g) : ℤˣ) : ℤ) = ω g

/-- Links in the boundary of a simplex are spheres. -/
theorem isSphere_link_boundary {d : ℕ} {t s : Finset ℕ} (hs : s ∈ boundary t)
    (hd : s.card + d + 1 = t.card) : IsSphere d (Pachner.link (boundary t) s) := by
  obtain ⟨h, h'⟩ := mem_boundary.1 hs
  have e : Pachner.link (boundary t) s = boundary (t \ s) := by
    ext r
    simp only [mem_link, mem_boundary, union_subset_iff, subset_sdiff]
    exact ⟨fun ⟨hd, ⟨_, ht⟩, hn⟩ => ⟨⟨ht, hd.symm⟩, fun hc => hn (sdiff_le_iff.1 hc)⟩,
      fun ⟨⟨ht, hd⟩, hn⟩ => ⟨hd.symm, ⟨h, ht⟩, fun hc => hn (sdiff_le_iff.2 hc)⟩⟩
  rw [e]
  exact isSphere_boundary (by rw [card_sdiff_of_subset h]; omega)

/-- An oriented filling has such signs around each simplex outside the boundary. -/
theorem IsCycleAround.of_isOrientation {d : ℕ} {B K : Set (Finset ℕ)} {σ : Finset ℕ → ℤˣ}
    {ω : (Fin (d + 1) → ℕ) → ℤ} (h : IsOrientation d B K ω)
    (hσ : ∀ g, Function.Injective g → univ.image g ∈ K →
      ((natSign σ (List.ofFn g) : ℤˣ) : ℤ) = ω g)
    (hB : ∀ {t u : Finset ℕ}, t ∈ B → u ⊆ t → u ∈ B) {s : Finset ℕ} (hs : s ∉ B) :
    IsCycleAround d K s σ ω :=
  ⟨h.mem_of_ne_zero, h.finite, h.alternating, fun f hf => h.boundary f fun hm => hs (hB hm hf),
    hσ⟩

/-- The sign of a listing that starts with a vertex. -/
theorem natSign_cons_shift (σ : Finset ℕ → ℤˣ) {a : ℕ} {l : List ℕ} (hl : l.Nodup) :
    natSign (fun F => natSign σ (a :: F.sort (· ≤ ·))) l = natSign σ (a :: l) := by
  have h := natSign_append σ (w₁ := [a]) (List.nodup_singleton a) hl
  rw [List.singleton_append] at h
  rw [h, natSign, show ([a] : List ℕ).toFinset.sort (· ≤ ·) = [a] by simp]
  simp only [List.singleton_append, inversions, List.countP_nil, add_zero, pow_zero, one_mul]
  exact mul_comm _ _

/-- Around a vertex of `s` the signs descend to the link of the vertex. -/
theorem IsCycleAround.link {d : ℕ} {K : Set (Finset ℕ)} {s : Finset ℕ} {σ : Finset ℕ → ℤˣ}
    {ω : (Fin (d + 1 + 1) → ℕ) → ℤ} {a : ℕ}
    (h : IsCycleAround (d + 1) K (insert a s) σ ω) :
    IsCycleAround d (Pachner.link K {a}) s (fun F => natSign σ (a :: F.sort (· ≤ ·)))
      (fun g => ω (Fin.cons a g)) where
  mem_of_ne_zero g hg := by
    obtain ⟨hi, hm⟩ := h.mem_of_ne_zero _ hg
    obtain ⟨hr, hi'⟩ := Fin.cons_injective_iff.1 hi
    refine ⟨hi', disjoint_singleton_left.2 (by simpa [mem_image, eq_comm] using hr), ?_⟩
    convert hm using 1
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  finite := h.finite.preimage (Fin.cons_right_injective (α := fun _ => ℕ) a).injOn
  alternating g τ := by
    have := h.alternating (Fin.cons a g) (Equiv.Perm.decomposeFin.symm (0, τ))
    rw [Equiv.Perm.decomposeFin.symm_sign, if_pos rfl, one_mul] at this
    rw [← this]
    congr 1
    funext i
    induction i using Fin.cases with
    | zero => simp [Equiv.Perm.decomposeFin_symm_apply_zero]
    | succ i => simp [Equiv.Perm.decomposeFin_symm_apply_succ]
  boundary f hf := by
    have hswap : ∀ x, ω (Fin.cons a (Fin.cons x f)) = -ω (Fin.cons x (Fin.cons a f)) := fun x => by
      have := h.alternating (Fin.cons x (Fin.cons a f)) (Equiv.swap 0 1)
      rw [Equiv.Perm.sign_swap (by simp)] at this
      have e : (Fin.cons x (Fin.cons a f) : Fin (d + 1 + 1) → ℕ) ∘ Equiv.swap 0 1 =
          Fin.cons a (Fin.cons x f) := by
        funext i
        induction i using Fin.cases with
        | zero => simp
        | succ i =>
          induction i using Fin.cases with
          | zero => simp
          | succ j =>
            rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
              (by simp [Fin.ext_iff])]
            rfl
      rw [e] at this
      simpa using this
    simp only [hswap, finsum_neg_distrib]
    rw [h.boundary (Fin.cons a f), neg_zero]
    refine insert_subset ?_ (hf.trans fun x hx => ?_)
    · exact mem_image.2 ⟨0, mem_univ _, by simp⟩
    · obtain ⟨i, -, hi⟩ := mem_image.1 hx
      exact mem_image.2 ⟨i.succ, mem_univ _, by simpa using hi⟩
  natSign_eq g hg hm := by
    obtain ⟨hd, hm'⟩ := hm
    rw [disjoint_singleton_left] at hd
    rw [natSign_cons_shift σ (List.nodup_ofFn.2 hg), ← h.natSign_eq (Fin.cons a g)
      (Fin.cons_injective_iff.2 ⟨by simpa [mem_image, eq_comm] using hd, hg⟩)]
    · rw [List.ofFn_cons]
    · convert hm' using 1
      ext x
      simp [Fin.exists_fin_succ, eq_comm]

/-- Around `s`, listed as `w`, the signs descend to a cycle on the link of `s`. -/
theorem IsCycleAround.exists_isCycleSigns_link : ∀ (w : List ℕ) {N d : ℕ} {K : Set (Finset ℕ)}
    {σ : Finset ℕ → ℤˣ} {ω : (Fin (N + 1) → ℕ) → ℤ}, w.Nodup → N = w.length + d →
    IsCycleAround N K w.toFinset σ ω →
    ∃ ω', IsCycleSigns d (Pachner.link K w.toFinset)
      (fun F => natSign σ (w ++ F.sort (· ≤ ·))) ω'
  | [], N, d, K, σ, ω, _, hN, h => by
    simp only [List.length_nil, zero_add] at hN
    subst hN
    refine ⟨ω, ⟨⟨fun g hg => ⟨(h.mem_of_ne_zero g hg).1, disjoint_empty_left _, ?_⟩, h.finite,
      h.alternating, fun f => h.boundary f (empty_subset _)⟩, fun g hg hm => ?_⟩⟩
    · simpa using (h.mem_of_ne_zero g hg).2
    · have he : ∀ F : Finset ℕ, natSign σ ([] ++ F.sort (· ≤ ·)) = σ F := fun F => by
        rw [List.nil_append, natSign, sort_toFinset,
          inversions_eq_zero (Finset.pairwise_sort _ _), pow_zero, mul_one]
      simp only [he]
      exact h.natSign_eq g hg (by simpa using hm.2)
  | a :: w, N, d, K, σ, ω, hw, hN, h => by
    obtain ⟨ha, hw'⟩ := List.nodup_cons.1 hw
    rw [List.length_cons, Nat.add_right_comm] at hN
    subst hN
    rw [List.toFinset_cons] at h ⊢
    obtain ⟨ω', h'⟩ := exists_isCycleSigns_link w hw' rfl h.link
    rw [link_link K (by simpa using ha), ← insert_eq] at h'
    refine ⟨ω', ⟨h'.toIsTopCycle, fun g hg hm => ?_⟩⟩
    rw [← h'.natSign_eq g hg hm]
    refine congrArg Units.val ?_
    change natSign σ (a :: (w ++ (List.ofFn g).toFinset.sort (· ≤ ·))) * _ =
      natSign (fun F => natSign σ (a :: F.sort (· ≤ ·)))
        (w ++ (List.ofFn g).toFinset.sort (· ≤ ·)) * _
    rw [toFinset_ofFn, natSign_cons_shift σ (List.nodup_append'.2 ⟨hw', sort_nodup _ _,
      fun x h1 h2 => disjoint_left.1 hm.1 (by simp [h1]) ((mem_sort _).1 h2)⟩)]

namespace OrbifoldLabels

variable {n : ℕ} {D : DefectData.{u} n} (A : OrbifoldLabels D)

/-- The sign at the barycentre of a simplex. -/
theorem orient_natDual_singleton {c : ℕ} {K : Set (Finset ℕ)} {hK : IsFiniteComplex K}
    {σ : Finset ℕ → ℤˣ} {s : Finset ℕ}
    (h : (A.natDual c K hK (natSign σ)).IsTop {Finset.equivBitIndices.symm s}) :
    (A.natDual c K hK (natSign σ)).orient {Finset.equivBitIndices.symm s} =
      (-1) ^ (c * (n + 1 - s.card + 1)) * natSign σ (s.sort (· ≤ ·)) := by
  refine (if_pos h).trans ?_
  have e : natChainOf {Finset.equivBitIndices.symm s} = {s} := by
    rw [natChainOf, image_singleton, Equiv.apply_symm_apply]
  rw [e, sort_singleton, List.map_singleton, Equiv.apply_symm_apply, flagSign]
  simp [dualCell, flagList]

/-- Where the link of a simplex is a sphere, the link of its barycentre in the dual is the join
of a sphere of its stratum with the transverse sphere, with one sign that follows the signs. -/
theorem exists_equivalent_natDual_link {c N : ℕ} (hNc : N + c = n) {K : Set (Finset ℕ)}
    (hK : IsFiniteComplex K) {σ : Finset ℕ → ℤˣ} {ω : (Fin (N + 1) → ℕ) → ℤ} {s : Finset ℕ}
    (hs : s ∈ K) (hne : s.Nonempty) (hcard : s.card ≤ N + 1)
    (hlink : IsSphere (N + 1 - s.card) (Pachner.link K s)) (h : IsCycleAround N K s σ ω) :
    ∃ o : ℤˣ, (s.card = N + 1 → o = natSign σ (s.sort (· ≤ ·))) ∧
      ∀ (e : ℤˣ) (x : Σ i, D.Label i),
        x = A.stratum s.card (e * natSign σ (s.sort (· ≤ ·))) →
        (A.natDual c K hK (natSign fun F => e * σ F)).label {Finset.equivBitIndices.symm s} =
            some x ∧
          StratifiedComplex.Equivalent
            ((A.natDual c K hK (natSign fun F => e * σ F)).link (Finset.equivBitIndices.symm s))
            (StratifiedComplex.joinSphere (c + 1) x (e * o) (A.lowerSphere s.card x.1)) := by
  classical
  set κ : ℤˣ := (-1) ^ (c * (n + s.card)) * (-1) ^ (s.card * (n + 1 + c + s.card)) with hκ
  have hplain : ∀ (e : ℤˣ) F, plainSign n c (fun F => e * σ F) s F =
      e * (κ * natSign σ (s.sort (· ≤ ·) ++ F.sort (· ≤ ·))) := fun e F => by
    rw [plainSign, natSign_mul, hκ]
    ac_rfl
  have hloc : ∀ (e : ℤˣ) (x : Σ i, D.Label i),
      x = A.stratum s.card (e * natSign σ (s.sort (· ≤ ·))) →
      (A.natDual c K hK (natSign fun F => e * σ F)).label {Finset.equivBitIndices.symm s} =
          some x ∧
        (x.1 : ℕ) = n + 1 - s.card ∧
        StratifiedComplex.Equivalent
          ((A.natDual c K hK (natSign fun F => e * σ F)).link (Finset.equivBitIndices.symm s))
          (StratifiedComplex.joinPlain (c + 1) x (Pachner.link K s) hlink.isFiniteComplex
            (fun F => e * (κ * natSign σ (s.sort (· ≤ ·) ++ F.sort (· ≤ ·))))
            (A.lowerSphere s.card x.1)) := by
    intro e x hx
    have hx' : x = A.stratum s.card (natSign (fun F => e * σ F) (s.sort (· ≤ ·))) := by
      rw [natSign_mul]; exact hx
    obtain ⟨hl, i, -⟩ := A.exists_iso_natDual_link (c := c) hK (fun F => e * σ F) hs hne
      (by omega) hx'
    refine ⟨hl, by rw [hx, A.stratum_fst_val hne.card_pos (by omega)], ⟨?_⟩⟩
    have := funext (hplain e)
    rw [this] at i
    exact i
  rcases Nat.lt_or_ge s.card (N + 1) with hlt | hge
  · obtain ⟨d, hd⟩ : ∃ d, N = s.card + d := ⟨N - s.card, by omega⟩
    obtain ⟨ω', hω'⟩ := IsCycleAround.exists_isCycleSigns_link (s.sort (· ≤ ·))
      (sort_nodup _ _) (d := d) (by rw [length_sort]; exact hd)
      (by rwa [sort_toFinset] : IsCycleAround N K (s.sort (· ≤ ·)).toFinset σ ω)
    rw [sort_toFinset] at hω'
    have hsph : IsSphere (d + 1) (Pachner.link K s) := by
      rwa [show d + 1 = N + 1 - s.card by omega]
    obtain ⟨x₁, hx₁⟩ : ∃ x, x = A.stratum s.card (1 * natSign σ (s.sort (· ≤ ·))) := ⟨_, rfl⟩
    obtain ⟨o, ho⟩ := StratifiedComplex.exists_equivalent_joinSphere (c := c + 1) (x := x₁)
      (S := A.lowerSphere s.card x₁.1) (d := d) (by
        obtain ⟨-, hv, -⟩ := hloc 1 x₁ hx₁
        omega) hsph hω'
    refine ⟨κ * o, fun he => absurd he (by omega), fun e x hx => ?_⟩
    obtain ⟨hl, hv, hi⟩ := hloc e x hx
    obtain rfl : x = x₁ := by rw [hx, hx₁]; exact A.stratum_eq (by omega) _ _
    refine ⟨hl, ?_⟩
    have := StratifiedComplex.equivalence_equivalent.trans hi (by
      simp only [← mul_assoc]
      exact ho (e * κ))
    rwa [mul_assoc] at this
  · refine ⟨natSign σ (s.sort (· ≤ ·)), fun _ => rfl, fun e x hx => ?_⟩
    obtain ⟨hl, hv, hi⟩ := hloc e x hx
    refine ⟨hl, StratifiedComplex.equivalence_equivalent.trans hi ?_⟩
    have hlk : Pachner.link K s = boundary (range (x.1 + 1 - (c + 1) + 1)) := by
      rw [show (x.1 : ℕ) + 1 - (c + 1) + 1 = 1 by omega]
      obtain ⟨Δ, hΔ, -⟩ := id hlink
      ext t
      refine ⟨fun ht => ?_, fun ht => ?_⟩
      · have := hlink.card_le ht
        rw [card_eq_zero.1 (by omega : t.card = 0)]
        exact (nonempty_range_iff.2 one_ne_zero).empty_ssubset
      · rw [card_eq_zero.1 (show t.card = 0 by
          have := card_lt_card (show t ⊂ range 1 from ht); rw [card_range] at this; omega)]
        exact hlink.isFiniteComplex.empty_mem
    have hκ1 : κ = 1 := by
      have hp : s.card = N + 1 := by omega
      have h2 : ∀ a : ℕ, ((-1 : ℤˣ)) ^ (a * 2) = 1 := fun a => by
        rw [mul_comm, pow_mul, Int.units_sq, one_pow]
      rw [hκ, show c * (n + s.card) = c * (2 * N + 1 + c) by rw [hp, ← hNc]; ring,
        show s.card * (n + 1 + c + s.card) = (N + 1) * (N + 1 + c) * 2 by rw [hp, ← hNc]; ring,
        h2, mul_one]
      rcases Nat.even_or_odd c with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show (k + k) * (2 * N + 1 + (k + k)) = k * (2 * N + 1 + (k + k)) * 2 by ring, h2]
      · rw [show (2 * k + 1) * (2 * N + 1 + (2 * k + 1)) = (2 * k + 1) * (N + k + 1) * 2 by ring,
          h2]
    obtain ⟨j⟩ := StratifiedComplex.exists_iso_joinPlain_rename (c := c + 1) (x := x)
      (S := A.lowerSphere s.card x.1) hlink.isFiniteComplex Function.injective_id
      (by rw [Pachner.rename_id, hlk]
          exact isFiniteComplex_boundary (nonempty_range_iff.2 (Nat.succ_ne_zero _)))
      (σ := fun F => e * (κ * natSign σ (s.sort (· ≤ ·) ++ F.sort (· ≤ ·))))
      (σ' := fun F => e * natSign σ (s.sort (· ≤ ·)) *
        (-1) ^ ((range (x.1 + 1 - (c + 1) + 1) \ F).sum id))
      (fun F hF hFc => by
        rw [card_eq_zero.1 (show F.card = 0 by omega), hκ1, one_mul, image_empty, sort_empty,
          List.append_nil, show (x.1 : ℕ) + 1 - (c + 1) + 1 = 1 by omega]
        simp [relabelSign])
    rw [← StratifiedComplex.joinPlain_boundary]
    have key : ∀ (P : Set (Finset ℕ)) (hP : IsFiniteComplex P), P = Pachner.link K s →
        StratifiedComplex.Equivalent
          (StratifiedComplex.joinPlain (c + 1) x P hP
            (fun F => e * (κ * natSign σ (s.sort (· ≤ ·) ++ F.sort (· ≤ ·))))
            (A.lowerSphere s.card x.1))
          (StratifiedComplex.joinPlain (c + 1) x (boundary (range (x.1 + 1 - (c + 1) + 1)))
            (isFiniteComplex_boundary (nonempty_range_iff.2 (Nat.succ_ne_zero _)))
            (fun F => e * natSign σ (s.sort (· ≤ ·)) *
              (-1) ^ ((range (x.1 + 1 - (c + 1) + 1) \ F).sum id))
            (A.lowerSphere s.card x.1)) → StratifiedComplex.Equivalent
          (StratifiedComplex.joinPlain (c + 1) x (Pachner.link K s) hlink.isFiniteComplex
            (fun F => e * (κ * natSign σ (s.sort (· ≤ ·) ++ F.sort (· ≤ ·))))
            (A.lowerSphere s.card x.1))
          (StratifiedComplex.joinPlain (c + 1) x (boundary (range (x.1 + 1 - (c + 1) + 1)))
            (isFiniteComplex_boundary (nonempty_range_iff.2 (Nat.succ_ne_zero _)))
            (fun F => e * natSign σ (s.sort (· ≤ ·)) *
              (-1) ^ ((range (x.1 + 1 - (c + 1) + 1) \ F).sum id))
            (A.lowerSphere s.card x.1)) := by
      rintro P hP rfl h'
      exact h'
    simp only [Pachner.rename_id, hlk] at j
    exact key _ _ hlk.symm ⟨j⟩

/-- A dual is modelled on the defect data around a simplex with a spherical link, when the duals
of the boundary of the simplex on `N + 2` vertices with both signs are. -/
theorem isModelledAt_natDual {c N : ℕ} (hNc : N + c = n)
    (hA : ∀ (ε : ℤˣ), ∀ v ∈ (A.natDual c (boundary (range (N + 2)))
        (isFiniteComplex_boundary (nonempty_range_iff.2 (Nat.succ_ne_zero _)))
        (natSign fun F => ε * (-1) ^ ((range (N + 2) \ F).sum id))).vertices,
      StratifiedComplex.IsModelledAt D.adjacency (A.natDual c (boundary (range (N + 2)))
        (isFiniteComplex_boundary (nonempty_range_iff.2 (Nat.succ_ne_zero _)))
        (natSign fun F => ε * (-1) ^ ((range (N + 2) \ F).sum id))) v)
    {K : Set (Finset ℕ)} (hK : IsFiniteComplex K) {σ : Finset ℕ → ℤˣ}
    {ω : (Fin (N + 1) → ℕ) → ℤ} {s : Finset ℕ} (hs : s ∈ K) (hne : s.Nonempty)
    (hcard : s.card ≤ N + 1) (hlink : IsSphere (N + 1 - s.card) (Pachner.link K s))
    (h : IsCycleAround N K s σ ω) :
    StratifiedComplex.IsModelledAt D.adjacency (A.natDual c K hK (natSign σ))
      (Finset.equivBitIndices.symm s) := by
  classical
  set p := s.card with hp
  have he : Function.Injective (fun i : Fin (N + 2) => (i : ℕ)) := Fin.val_injective
  have hb := Away.isTopCycle_simplexCycle he
  rw [show univ.image (fun i : Fin (N + 2) => (i : ℕ)) = range (N + 2) by
    ext x; simp [Fin.exists_iff]] at hb
  change Away.IsTopCycle N (boundary (range (N + 2))) _ at hb
  obtain ⟨σ₁, hσ₁⟩ := exists_isCycleSigns hb fun g hg hm => by
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin (N + 2)),
        (fun i : Fin (N + 1) => ((σ i.succ : Fin (N + 2)) : ℕ)) = g := by
      have hlt : ∀ i, g i < N + 2 := fun i =>
        mem_range.1 ((show _ ⊂ range (N + 2) from hm).subset (mem_image_of_mem g (mem_univ i)))
      have hc : (univ.image fun i => (⟨g i, hlt i⟩ : Fin (N + 2))).card < N + 2 :=
        lt_of_le_of_lt card_image_le (by simp)
      obtain ⟨z, -, hz⟩ := exists_mem_notMem_of_card_lt_card
        (t := (univ : Finset (Fin (N + 2)))) (hc.trans_le (by simp))
      have hinj : Function.Injective (Fin.cons z fun i => (⟨g i, hlt i⟩ : Fin (N + 2))) :=
        Fin.cons_injective_iff.2 ⟨by simpa [eq_comm] using hz,
          fun a b hab => hg (congrArg Fin.val hab)⟩
      exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), funext fun i => by simp⟩
    rw [Away.simplexCycle, sum_eq_single σ, if_pos hσ, Int.units_natAbs]
    · intro τ _ hτ
      refine if_neg fun hh => hτ (Equiv.ext (Fin.cases ?_ fun j =>
        he ((congrFun hh j).trans (congrFun hσ j).symm)))
      obtain ⟨j, hj⟩ := τ.surjective (σ 0)
      induction j using Fin.cases with
      | zero => exact hj
      | succ j =>
        exact absurd (σ.injective ((he ((congrFun hh j).trans (congrFun hσ j).symm)).symm.trans hj))
          (Fin.succ_ne_zero j)
    · exact fun hh => absurd (mem_univ _) hh
  obtain ⟨o₁, ho₁⟩ := hσ₁.exists_boundary_range
  set σ₀ : Finset ℕ → ℤˣ := fun F => o₁ * (-1) ^ ((range (N + 2) \ F).sum id) with hσ₀
  have hσeq : ∀ g : Fin (N + 1) → ℕ, Function.Injective g →
      univ.image g ∈ boundary (range (N + 2)) →
      natSign σ₀ (List.ofFn g) = natSign σ₁ (List.ofFn g) := fun g hg hm => by
    obtain ⟨i, hi, -, he'⟩ := exists_erase_of_mem_boundary (d := N + 1) (card_range _) hm
    have hi' : univ.image g = (range (N + 2)).erase i :=
      he' (by simp [card_image_of_injective _ hg])
    rw [natSign, natSign, toFinset_ofFn, hi', ho₁ i (mem_range.1 hi), hσ₀]
    simp only [sdiff_erase_self hi, sum_singleton, id_eq]
  set s₀ := range p with hs₀
  have hs₀m : s₀ ∈ boundary (range (N + 2)) :=
    ⟨range_subset_range.2 (by omega),
      fun hh => by have := card_le_card hh; simp [hs₀] at this; omega⟩
  have hlink₀ : IsSphere (N + 1 - s₀.card) (Pachner.link (boundary (range (N + 2))) s₀) :=
    isSphere_link_boundary hs₀m (by rw [hs₀, card_range, card_range]; omega)
  have hcyc₀ : IsCycleAround N (boundary (range (N + 2))) s₀ σ₀ _ :=
    ⟨hσ₁.mem_of_ne_zero, hσ₁.finite, hσ₁.alternating, fun f _ => hσ₁.boundary f, fun g hg hm => by
      rw [hσeq g hg hm, hσ₁.natSign_eq g hg hm]⟩
  obtain ⟨o, hotop, hloc⟩ := A.exists_equivalent_natDual_link (c := c) (N := N) hNc hK hs hne
    hcard hlink h
  obtain ⟨o₀, ho₀top, hloc₀⟩ := A.exists_equivalent_natDual_link (c := c) (N := N) hNc
    (isFiniteComplex_boundary (nonempty_range_iff.2 (Nat.succ_ne_zero _))) hs₀m
    (nonempty_range_iff.2 (by rw [hp]; exact hne.card_pos.ne')) (by simpa [hs₀] using hcard)
    hlink₀ hcyc₀
  have hsign : p = N + 1 → o * o₀ * natSign σ₀ (s₀.sort (· ≤ ·)) = natSign σ (s.sort (· ≤ ·)) :=
    fun hpn => by
      rw [ho₀top (by simpa [hs₀] using hpn), hotop hpn, mul_assoc, Int.units_mul_self, mul_one]
  obtain ⟨x, hx⟩ : ∃ x, x = A.stratum p (1 * natSign σ (s.sort (· ≤ ·))) := ⟨_, rfl⟩
  have hx₀ : x = A.stratum s₀.card (o * o₀ * natSign σ₀ (s₀.sort (· ≤ ·))) := by
    rw [hx, hs₀, card_range, one_mul]
    rcases Nat.lt_or_ge p (N + 1) with hlt | hge
    · exact A.stratum_eq (by omega) _ _
    · rw [← hs₀, hsign (by omega)]
  obtain ⟨hl, hi⟩ := hloc 1 x hx
  obtain ⟨hl₀, hi₀⟩ := hloc₀ (o * o₀) x hx₀
  simp only [one_mul] at hl hi
  set P₀ := A.natDual c (boundary (range (N + 2)))
    (isFiniteComplex_boundary (nonempty_range_iff.2 (Nat.succ_ne_zero _)))
    (natSign fun F => o * o₀ * σ₀ F) with hP₀
  have hmod : StratifiedComplex.IsModelledAt D.adjacency P₀
      (Finset.equivBitIndices.symm s₀) := by
    have := hA (o * o₀ * o₁)
    simp only [hσ₀, ← mul_assoc] at hP₀
    rw [hP₀]
    refine this _ ?_
    rw [← hP₀]
    change (P₀.label {_}).isSome
    rw [hl₀]
    rfl
  refine hmod.of_equivalent (hl.trans hl₀.symm) (fun htop => ?_) ?_
  · obtain ⟨y, hy, hy1⟩ := htop
    obtain rfl : x = y := Option.some_inj.1 (hl₀.symm.trans hy)
    have hv : (x.1 : ℕ) = n + 1 - p := by rw [hx, A.stratum_fst_val hne.card_pos (by omega)]
    rw [A.orient_natDual_singleton ⟨x, hl, hy1⟩, A.orient_natDual_singleton ⟨x, hy, hy1⟩,
      natSign_mul, hsign (by rw [card_singleton] at hy1; omega)]
    simp [hs₀, hp]
  · refine StratifiedComplex.equivalence_equivalent.trans hi
      (StratifiedComplex.equivalence_equivalent.symm ?_)
    rw [hs₀, card_range] at hi₀
    rwa [show o * o₀ * o₀ = o by rw [mul_assoc, Int.units_mul_self, mul_one]] at hi₀

end OrbifoldLabels

end DefectTQFT
