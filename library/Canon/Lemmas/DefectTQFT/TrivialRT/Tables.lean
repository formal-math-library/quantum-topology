/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Bord.IsoComp
import Canon.Lemmas.DefectTQFT.Bord.MapLaws
import Canon.Lemmas.DefectTQFT.Bord.StarEdge

/-!
# Equivalences read off tables

A complex with few vertices is known from its labels and a function that gives the signs of its
top simplices; renamings and the starring of edges can then be checked by computation.

Everything here is a helper for the examples of defect spheres.

## Main results

* `StratifiedComplex.IsTabulated`: a bound for the vertices and a formula for the signs.
* `StratifiedComplex.exists_equivalent_starList`: starring a list of edges.
* `StratifiedComplex.IsTabulated.equivalent`: equivalence by a renaming.
-/

open Finset

namespace DefectTQFT.StratifiedComplex

universe u

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- The sets of at most `m` members of `U`. -/
def smallSubsets (U : Finset ℕ) (m : ℕ) : Finset (Finset ℕ) :=
  (range (m + 1)).biUnion fun i => U.powersetCard i

/-- The vertices of `P` are among `U` and its top simplices have the signs `g`. -/
def IsTabulated (P : StratifiedComplex L c) (U : Finset ℕ) (g : Finset ℕ → ℤˣ) : Prop :=
  P.vertices ⊆ U ∧ ∀ u, P.IsTop u → P.orient u = g u

theorem IsTabulated.mem_smallSubsets {P : StratifiedComplex L c} {U : Finset ℕ}
    {g : Finset ℕ → ℤˣ} (h : P.IsTabulated U g) {u : Finset ℕ} (hu : u ∈ P.faces) :
    u ∈ smallSubsets U (n + 1 - c) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hu
  have := P.card_le hx
  have := x.1.is_le
  exact mem_biUnion.2 ⟨u.card, mem_range.2 (by omega),
    mem_powersetCard.2 ⟨fun v hv => h.1 (mem_vertices_of_mem hu hv), rfl⟩⟩

/-- The signs of a starred complex. -/
def starSign (g : Finset ℕ → ℤˣ) (p q w : ℕ) (u : Finset ℕ) : ℤˣ :=
  if w ∈ u then g (starParent p q w u) * relabelSign (starRenaming p q w u) u else g u

theorem IsTabulated.starEdge {P : StratifiedComplex L c} {U : Finset ℕ} {g : Finset ℕ → ℤˣ}
    (h : P.IsTabulated U g) {p q w : ℕ} (hpq : p ≠ q) (hw : w ∉ U)
    (hedge : (P.label {p, q}).isSome) :
    Equivalent P (P.starEdge p q w) ∧
      (P.starEdge p q w).IsTabulated (insert w U) (starSign g p q w) := by
  have hw' : w ∉ P.vertices := fun hv => hw (h.1 hv)
  refine ⟨⟨isoStarEdge hpq hw' (mem_faces.2 hedge)⟩, fun v hv => ?_, fun u hu => ?_⟩
  · have hv' := mem_vertexFinset.2 hv
    rw [vertexFinset_starEdge hpq hw' (mem_faces.2 hedge), mem_insert, mem_vertexFinset] at hv'
    rcases hv' with rfl | hv'
    · simp
    · simp [mem_coe.1 (h.1 hv')]
  · obtain ⟨x, hx, hc⟩ := id hu
    rw [label_starEdge, starLabel] at hx
    split_ifs at hx with hs
    have htop : P.IsTop (starParent p q w u) := by
      refine ⟨x, hx, ?_⟩
      have := P.card_le hx
      have := card_le_card_starParent (w := w) hs
      omega
    by_cases hwu : w ∈ u
    · rw [orient_starEdge_of_mem hu hwu, h.2 _ htop, starSign, if_pos hwu]
    · rw [orient_starEdge_of_notMem hu hwu, starSign, if_neg hwu,
        h.2 _ (starParent_of_notMem hwu ▸ htop)]

/-- The labels after a list of edges is starred, the last entry first. -/
def starLabels (lab : Finset ℕ → Option (Σ i, L i)) :
    List (ℕ × ℕ × ℕ) → Finset ℕ → Option (Σ i, L i)
  | [], u => lab u
  | (p, q, w) :: l, u =>
    if {p, q} ⊆ u then none else starLabels lab l (starParent p q w u)

/-- The vertices after a list of edges is starred. -/
def starVertices (U : Finset ℕ) : List (ℕ × ℕ × ℕ) → Finset ℕ
  | [] => U
  | (_, _, w) :: l => insert w (starVertices U l)

/-- The signs after a list of edges is starred. -/
def starSigns (g : Finset ℕ → ℤˣ) : List (ℕ × ℕ × ℕ) → Finset ℕ → ℤˣ
  | [], u => g u
  | (p, q, w) :: l, u => starSign (starSigns g l) p q w u

/-- Every edge of the list can be starred. -/
def CanStar (lab : Finset ℕ → Option (Σ i, L i)) (U : Finset ℕ) : List (ℕ × ℕ × ℕ) → Prop
  | [] => True
  | (p, q, w) :: l =>
    CanStar lab U l ∧ p ≠ q ∧ w ∉ starVertices U l ∧ (starLabels lab l {p, q}).isSome

instance decidableCanStar (lab : Finset ℕ → Option (Σ i, L i)) (U : Finset ℕ) :
    ∀ l : List (ℕ × ℕ × ℕ), Decidable (CanStar lab U l)
  | [] => inferInstanceAs (Decidable True)
  | (p, q, w) :: l =>
    have := decidableCanStar lab U l
    inferInstanceAs (Decidable (CanStar lab U l ∧ p ≠ q ∧ w ∉ starVertices U l ∧
      (starLabels lab l {p, q}).isSome))

/-- A tabulated complex is equivalent to each of its starred ones. -/
theorem exists_equivalent_starList {P : StratifiedComplex L c} {U : Finset ℕ}
    {g : Finset ℕ → ℤˣ} (h : P.IsTabulated U g) :
    ∀ l : List (ℕ × ℕ × ℕ), CanStar P.label U l →
      ∃ Q : StratifiedComplex L c, Equivalent P Q ∧
        Q.label = starLabels P.label l ∧ Q.IsTabulated (starVertices U l) (starSigns g l)
  | [], _ => ⟨P, equivalence_equivalent.refl _, rfl, h⟩
  | (p, q, w) :: l, ⟨hl, hpq, hw, he⟩ => by
    obtain ⟨Q, hQ, hlab, htab⟩ := exists_equivalent_starList h l hl
    obtain ⟨he', htab'⟩ := htab.starEdge hpq hw (by rw [hlab]; exact he)
    refine ⟨Q.starEdge p q w, equivalence_equivalent.trans hQ he', funext fun u => ?_, htab'⟩
    rw [label_starEdge, starLabel, hlab]
    rfl

/-- Two tabulated complexes that correspond under a renaming are equivalent. -/
theorem IsTabulated.equivalent {P R : StratifiedComplex L c} {U V : Finset ℕ}
    {gP gR : Finset ℕ → ℤˣ} (hP : P.IsTabulated U gP) (hR : R.IsTabulated V gR) (f : ℕ → ℕ)
    (hf : ∀ a ∈ U, ∀ b ∈ U, f a = f b → a = b)
    (h1 : ∀ u ∈ smallSubsets U (n + 1 - c),
      (P.label u).isSome → R.label (u.image f) = P.label u)
    (h2 : ∀ t ∈ smallSubsets V (n + 1 - c), (R.label t).isSome →
      (P.label (U.filter (f · ∈ t))).isSome ∧ (U.filter (f · ∈ t)).image f = t)
    (h3 : ∀ u ∈ smallSubsets U (n + 1 - c), (P.label u).any (fun x => u.card + c == x.1 + 1) →
      gR (u.image f) = gP u * relabelSign f u) :
    Equivalent P R := by
  have hinj : Set.InjOn f P.vertices := fun a ha b hb => hf a (hP.1 ha) b (hP.1 hb)
  have h : R = P.map f := by
    refine eq_map hinj (fun u hu => h1 u (hP.mem_smallSubsets hu) hu)
      (fun t ht => ⟨_, h2 t (hR.mem_smallSubsets ht) ht⟩) fun u hu => ?_
    have hu' := hu.mem_faces
    obtain ⟨x, hx, hc⟩ := id hu
    have hR' : R.IsTop (u.image f) := by
      refine ⟨x, (h1 u (hP.mem_smallSubsets hu') hu').trans hx, ?_⟩
      rwa [card_image_of_injOn (hinj.mono (coe_subset_vertices hu'))]
    rw [hR.2 _ hR', hP.2 _ hu, h3 u (hP.mem_smallSubsets hu') (by simp [hx, hc])]
  obtain ⟨e, -⟩ := exists_iso_map P hinj
  exact h ▸ ⟨e⟩

end DefectTQFT.StratifiedComplex
