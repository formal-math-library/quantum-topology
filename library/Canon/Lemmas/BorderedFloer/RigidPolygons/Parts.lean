/-
The parts of a union of faces that is not linked.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Connect
import Canon.Lemmas.BorderedFloer.CodeGluing.Split

/-!
# Parts of a union of faces

A union of faces of a bordered code that is not linked falls into two parts, each with all corners
of the union at a crossing or none.  By the Euler count, turns and bigon corners of a part away
from the extra point are zero modulo four.  So where they are few one part has none.

## Main definitions

* `BorderedFloer.RigidPolygons.IsPart`: the parts.

## Main results

* `BorderedFloer.RigidPolygons.exists_isPart`: a union of faces that is not linked has two.
* `BorderedFloer.RigidPolygons.exists_idle_part`: where turns are few, one has none.
-/

open HeegaardFloer BorderedFloer.CodeGluing

namespace BorderedFloer.RigidPolygons

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {P S R : Finset (Fin m × ZMod 4)}

/-- The set `R` is a union of faces of `S` with all corners of `S` at a crossing or none. -/
structure IsPart (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (S R : Finset (Fin m × ZMod 4)) :
    Prop where
  /-- It lies in `S`. -/
  subset : R ⊆ S
  /-- It is closed under passing to the next corner. -/
  closed : ∀ d, faceNext edge d ∈ R ↔ d ∈ R
  /-- It has the corners of `S` at the crossings that it meets. -/
  mem : ∀ p j k, (p, j) ∈ R → (p, k) ∈ S → (p, k) ∈ R

/-- The rest of `S` is a part too. -/
theorem IsPart.sdiff (h : IsPart edge S R) (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S) :
    IsPart edge S (S \ R) where
  subset := Finset.sdiff_subset
  closed d := by simp [hS, h.closed]
  mem p j k hj hk := by
    rw [Finset.mem_sdiff] at hj ⊢
    exact ⟨hk, fun hR => hj.2 (h.mem p k j hR hj.1)⟩

/-- At a crossing a part has the corners of `S` or none. -/
theorem IsPart.filter_eq (h : IsPart edge S R) (p : Fin m) :
    (Finset.univ.filter fun j => (p, j) ∈ R) = Finset.univ.filter (fun j => (p, j) ∈ S) ∨
      (Finset.univ.filter fun j => (p, j) ∈ R) = ∅ := by
  refine (Finset.eq_empty_or_nonempty _).symm.imp_left fun ⟨j, hj⟩ => ?_
  exact Finset.filter_congr fun k _ =>
    ⟨fun hk => h.subset hk, fun hk => h.mem p j k (Finset.mem_filter.1 hj).2 hk⟩

/-- **A union of faces that is not linked has two parts.** -/
theorem exists_isPart (h : IsLoopCode p₀ edge low P) (hS : IsFaceUnion edge P S)
    (hopp : ∀ p j, (p, j) ∈ S → (p, j + 2) ∈ S → (p, j + 1) ∈ S ∨ (p, j + 3) ∈ S)
    (hlink : ¬IsLinked edge S) : ∃ R, IsPart edge S R ∧ R.Nonempty ∧ (S \ R).Nonempty := by
  classical
  unfold IsLinked at hlink
  push Not at hlink
  obtain ⟨Q, hQ, d, hd, hQd, a, ha, hQa⟩ := hlink
  refine ⟨S.filter Q, ⟨Finset.filter_subset _ _, fun c => ?_, fun p j k hj hk => ?_⟩,
    ⟨d, Finset.mem_filter.2 ⟨hd, hQd⟩⟩, a, by simp [ha, hQa]⟩
  · rw [Finset.mem_filter, Finset.mem_filter, hS.1]
    exact and_congr_right fun hc => ⟨of_faceNext h.edge_edge hS.1 hQ hc,
      hQ c hc _ ((hS.1 c).2 hc) (Or.inr (Or.inr rfl))⟩
  · obtain ⟨hjS, hjQ⟩ := Finset.mem_filter.1 hj
    refine Finset.mem_filter.2 ⟨hk, ?_⟩
    have hnext : ∀ i, (p, i) ∈ S → (p, i + 1) ∈ S → Q (p, i) → Q (p, i + 1) := fun i h1 h2 =>
      hQ _ h1 _ h2 (Or.inr (Or.inl (by simp)))
    have hprev : ∀ i, (p, i) ∈ S → (p, i + 3) ∈ S → Q (p, i) → Q (p, i + 3) := fun i h1 h2 =>
      hQ _ h1 _ h2 (Or.inl (by rw [add_assoc, show (3 : ZMod 4) + 1 = 0 by decide, add_zero]))
    have key : ∀ j k : ZMod 4, k = j ∨ k = j + 1 ∨ k = j + 3 ∨ k = j + 2 := by decide
    rcases key j k with rfl | rfl | rfl | rfl
    · exact hjQ
    · exact hnext j hjS hk hjQ
    · exact hprev j hjS hk hjQ
    · rcases hopp p j hjS hk with h1 | h3
      · have := hnext (j + 1) h1 (by rwa [add_assoc]) (hnext j hjS h1 hjQ)
        rwa [add_assoc] at this
      · have e : j + 3 + 3 = j + 2 := by rw [add_assoc]; rfl
        exact e ▸ hprev (j + 3) h3 (e ▸ hk) (hprev j hjS h3 hjQ)

/-- Without corners at the extra point, turns and bigon corners of a part are zero modulo four. -/
theorem IsPart.card_mod (hR : IsPart edge S R) (h : IsLoopCode p₀ edge low P)
    (hS : IsFaceUnion edge P S) (h3 : ∀ p, p ≠ p₀ → cornerCount S p ≠ 3)
    (hopp : ∀ p j, (p, j) ∈ S → (p, j + 2) ∈ S → (p, j + 1) ∈ S ∨ (p, j + 3) ∈ S)
    (hJ : pointLabels p₀ R = ∅) :
    ((turns p₀ R).card + (bigonCorners edge R).card) % 4 = 0 := by
  have hu : IsFaceUnion edge P R := ⟨hR.closed, fun d hd => hS.2 d (hR.subset hd)⟩
  have he := euler_bordered h hu (fun p hp => by
      rcases hR.filter_eq p with e | e
      · rw [cornerCount, e]
        exact h3 p hp
      · simp [cornerCount, e])
    fun p j _ hj hj2 => (hopp p j (hR.subset hj) (hR.subset hj2)).imp (hR.mem p j _ hj)
      (hR.mem p j _ hj)
  obtain ⟨r, hr⟩ := even_card_ends h hu
  have hex : excess ∅ = 0 := by decide
  rw [hJ, hex, Finset.card_empty] at he
  simp only [zero_ne_one, if_false] at he
  omega

/-- **A union of faces of index one that is not linked has a part without corners at the extra
point, turns and bigons.** -/
theorem exists_idle_part (h : IsLoopCode p₀ edge low P) (hS : IsFaceUnion edge P S)
    (h3 : ∀ p, p ≠ p₀ → cornerCount S p ≠ 3)
    (hopp : ∀ p j, (p, j) ∈ S → (p, j + 2) ∈ S → (p, j + 1) ∈ S ∨ (p, j + 3) ∈ S)
    (hlink : ¬IsLinked edge S) (htb : (turns p₀ S).card + (bigonCorners edge S).card =
      if pointLabels p₀ S = ∅ then 4 else 2) :
    ∃ R, IsPart edge S R ∧ R.Nonempty ∧ pointLabels p₀ R = ∅ ∧ turns p₀ R = ∅ ∧
      bigonCorners edge R = ∅ := by
  obtain ⟨R, hR, hne, hne'⟩ := exists_isPart h hS hopp hlink
  have hR' := hR.sdiff hS.1
  have hturns : ∀ {R}, IsPart edge S R → turns p₀ R ⊆ turns p₀ S := fun {R} hR p hp => by
    obtain ⟨-, hp₀, h1⟩ := Finset.mem_filter.1 hp
    refine Finset.mem_filter.2 ⟨Finset.mem_univ p, hp₀, ?_⟩
    rcases hR.filter_eq p with e | e
    · rwa [cornerCount, e] at h1
    · simp [cornerCount, e] at h1
  have hcard : (turns p₀ R).card + (turns p₀ (S \ R)).card ≤ (turns p₀ S).card := by
    rw [← Finset.card_union_of_disjoint]
    · exact Finset.card_le_card (Finset.union_subset (hturns hR) (hturns hR'))
    · refine Finset.disjoint_left.2 fun p h1 h2 => ?_
      obtain ⟨j, hj⟩ := Finset.card_pos.1 (one_pos.trans_eq (Finset.mem_filter.1 h1).2.2.symm)
      obtain ⟨k, hk⟩ := Finset.card_pos.1 (one_pos.trans_eq (Finset.mem_filter.1 h2).2.2.symm)
      obtain ⟨hkS, hkR⟩ := Finset.mem_sdiff.1 (Finset.mem_filter.1 hk).2
      exact hkR (hR.mem p j k (Finset.mem_filter.1 hj).2 hkS)
  have hbigon : (bigonCorners edge R).card + (bigonCorners edge (S \ R)).card =
      (bigonCorners edge S).card := by
    rw [← Finset.card_union_of_disjoint]
    · rw [bigonCorners, bigonCorners, ← Finset.filter_union,
        Finset.union_sdiff_of_subset hR.subset, bigonCorners]
    · exact Finset.disjoint_filter_filter Finset.disjoint_sdiff
  have hlabel : pointLabels p₀ R = ∅ ∨ pointLabels p₀ (S \ R) = ∅ := by
    refine (hR.filter_eq p₀).symm.imp id fun e => Finset.filter_eq_empty_iff.2 fun j _ hj => ?_
    obtain ⟨hjS, hjR⟩ := Finset.mem_sdiff.1 hj
    exact hjR (by simpa [hjS] using Finset.ext_iff.1 e j)
  have hsub : pointLabels p₀ S = ∅ → ∀ {R}, IsPart edge S R → pointLabels p₀ R = ∅ :=
    fun hJ {R} hR => Finset.subset_empty.1 (hJ ▸ Finset.monotone_filter_right _ fun j _ hj =>
      hR.subset hj)
  by_contra! hno
  have hfour : ∀ {R}, IsPart edge S R → R.Nonempty → pointLabels p₀ R = ∅ →
      4 ≤ (turns p₀ R).card + (bigonCorners edge R).card := fun {R} hR hne hJ => by
    have hmod := hR.card_mod h hS h3 hopp hJ
    have hpos : (turns p₀ R).card + (bigonCorners edge R).card ≠ 0 := fun h0 =>
      (hno R hR hne hJ (Finset.card_eq_zero.1 (by omega))).ne_empty
        (Finset.card_eq_zero.1 (by omega))
    omega
  split_ifs at htb with hJ
  · have h1 := hfour hR hne (hsub hJ hR)
    have h2 := hfour hR' hne' (hsub hJ hR')
    omega
  · rcases hlabel with h1 | h1
    · have := hfour hR hne h1
      omega
    · have := hfour hR' hne' h1
      omega

end BorderedFloer.RigidPolygons
