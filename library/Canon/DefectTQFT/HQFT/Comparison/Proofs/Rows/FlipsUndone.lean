/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rows.Rest
import Canon.Lemmas.StateSum.CornerFrame
import Canon.Lemmas.StateSum.Graded.Moves
import Canon.Lemmas.FurtherProofs.StateSum.FlipBackOrder

/-!
# Every flip over a label family is undone

For labels that resolve the degrees of a tetrahedron, a flip of any order and either sign and the
flip undone give the identity at the old diagonal.  The corners are named by their places round
the quadrilateral, the order of two places being that of their corners; the odd exchange of the
places `1` and `3` keeps both diagonals, so one order of places serves both signs.

## Main results

* `FieldTheoryResults.HQFTRows.isUndoneAt`: every flip is undone.
-/

open Function CategoryTheory MonoidalCategory StateSum TensorNetwork TensorCat
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages TetraSystem

universe w' v' u u₁ v₁

noncomputable section

namespace FieldTheoryResults.HQFTRows

/-- The place of a face is the place missing from its corners. -/
theorem missing_place (σ : Equiv.Perm (Fin 4)) :
    2 - (σ 1 + σ 2 + σ 3) = σ 0 ∧ 2 - (σ 0 + σ 2 + σ 3) = σ 1 ∧
      2 - (σ 0 + σ 1 + σ 3) = σ 2 ∧ 2 - (σ 0 + σ 1 + σ 2) = σ 3 := by
  revert σ
  decide +kernel

/-- Increasing corners that avoid one corner are those of the face opposite it. -/
theorem eq_succAbove_of_avoid : ∀ a b c j : Fin 4, a < b → b < c → a ≠ j → b ≠ j → c ≠ j →
    a = j.succAbove 0 ∧ b = j.succAbove 1 ∧ c = j.succAbove 2 := by
  intro a b c j hab hbc ha hb hc
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq ha
  obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hb
  obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hc
  rw [(Fin.strictMono_succAbove j).lt_iff_lt] at hab hbc
  obtain rfl : a = 0 := by omega
  obtain rfl : b = 1 := by omega
  obtain rfl : c = 2 := by omega
  exact ⟨rfl, rfl, rfl⟩

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {G : Type w'} [Group G] [DecidableEq G]
  {γ : Grading G C} {J : Type*} [Fintype J] [DecidableEq J] {S S' : J → C} {deg : J → G}
  (hS : Graded.IsLabelFamily k γ deg S) (D : ∀ j, TraceDual tr (S j) (S' j))
  {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
  {B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)} {B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b)}
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
  (hdim : ∀ j, tr (S j) (𝟙 (S j)) ≠ 0) {st : J → J → J → Finset I₀}
  (hδ : ∀ a b c i i', i ∈ st a b c → i' ∈ st a b c →
    tr (S b) (B a b c i ≫ B' a b c i') = (if i = i' then 1 else 0) ∧
      tr (S b) (B a b c i' ≫ B' a b c i) = if i = i' then 1 else 0)
  (hst : ∀ a b c i, i ∉ st a b c → B a b c i = 0 ∧ B' a b c i = 0)
  (hinv : ∀ j, Graded.Covers γ deg S (deg j)⁻¹)
  {T : Fin 4 → Fin 4 → G} (hT : ∀ a b c, T a c = T a b * T b c)
  (hcov : ∀ a b, Graded.Covers γ deg S (T a b))

section Places

variable [L : LinearOrder (Fin 4)] (τ : Equiv.Perm (Fin 4))
  (hτ : ∀ p q : Fin 4, L.lt p q ↔ (τ p).val < (τ q).val)

include hS D hinv hT hτ in
omit [DecidableEq G] [Fintype J] [DecidableEq J] [Fintype I₀] [DecidableEq I₀] in
/-- The object of a labelled pair of places has the degree of the pair. -/
theorem mem_component_edgeObject (χ : Fin 4 → Fin 4 → J) {p q : Fin 4} (hpq : p ≠ q)
    (h : (τ p).val < (τ q).val → deg (χ p q) = T (τ q) (τ p))
    (h' : (τ q).val < (τ p).val → deg (χ q p) = T (τ p) (τ q)) :
    γ.component (T (τ q) (τ p)) (edgeObject S S' χ p q) := by
  have hi := inv_eq_of_trans hT
  rcases lt_or_gt_of_ne (fun e => hpq (τ.injective (Fin.ext e))) with hlt | hlt
  · rw [edgeObject_of_lt S S' χ ((hτ p q).2 hlt), ← h hlt]
    exact hS.mem _
  · rw [edgeObject_of_gt S S' χ ((hτ q p).2 hlt), ← hi, ← h' hlt]
    exact (hS.dual S' D hinv).mem _

include hS D hcyc hB hdim hδ hinv hT hcov hτ in
/-- **A flip undone, the corners named by their places.** -/
theorem sum_weightAt_mul_weightAt (e01 e12 e23 e03 x x' : J) (A : Finset J)
    (hA : ∀ j, j ∈ A ↔ deg j =
      if (τ 0).val < (τ 2).val then T (τ 2) (τ 0) else T (τ 0) (τ 2))
    (hdeg : ∀ (j : J) (p q : Fin 4), (τ p).val < (τ q).val → s(p, q) ≠ s(0, 2) →
      deg (placeLabels e01 j e12 e23 x e03 p q) = T (τ q) (τ p))
    (s t s' t' : I₀)
    (hs : x = x' → ∀ a b c : Fin 4, (τ a).val < (τ b).val → (τ b).val < (τ c).val →
      a ≠ 0 → b ≠ 0 → c ≠ 0 →
        let χ := placeLabels e01 x e12 e23 x e03
        s ∈ st (χ b c) (χ a c) (χ a b) ∧ s' ∈ st (χ b c) (χ a c) (χ a b))
    (ht : x = x' → ∀ a b c : Fin 4, (τ a).val < (τ b).val → (τ b).val < (τ c).val →
      a ≠ 2 → b ≠ 2 → c ≠ 2 →
        let χ := placeLabels e01 x e12 e23 x e03
        t ∈ st (χ b c) (χ a c) (χ a b) ∧ t' ∈ st (χ b c) (χ a c) (χ a b)) :
    ∑ j ∈ A, tr (S j) (𝟙 (S j)) * ∑ i, ∑ l,
        (labelledEdges S S' D (placeLabels e01 j e12 e23 x e03)).weightAt
            (labelledState S S' D (placeLabels e01 j e12 e23 x e03) B B' (statesFour s i t l))
            false (id : Fin 4 → Fin 4) Function.injective_id *
          (labelledEdges S S' D (placeLabels e01 j e12 e23 x' e03)).weightAt
            (labelledState S S' D (placeLabels e01 j e12 e23 x' e03) B B' (statesFour s' i t' l))
            true (id : Fin 4 → Fin 4) Function.injective_id =
      if x = x' ∧ s = s' ∧ t = t' then (tr (S x) (𝟙 (S x)))⁻¹ else 0 := by
  have hi := inv_eq_of_trans hT
  have hobj : ∀ (χ : Fin 4 → Fin 4 → J) (p q : Fin 4), p ≠ q →
      tr (edgeObject S S' χ p q) (𝟙 _) =
        if (τ p).val < (τ q).val then tr (S (χ p q)) (𝟙 _) else tr (S (χ q p)) (𝟙 _) := by
    intro χ p q hpq
    rcases lt_or_gt_of_ne (fun e => hpq (τ.injective (Fin.ext e))) with hlt | hlt
    · rw [edgeObject_of_lt S S' χ ((hτ p q).2 hlt), if_pos hlt]
    · rw [edgeObject_of_gt S S' χ ((hτ q p).2 hlt),
        if_neg (lt_asymm hlt), ← (D _).tr_id_eq hcyc]
  have htr02 : ∀ j m, tr _ (𝟙 ((labelledEdges S S' D
      (placeLabels e01 j e12 e23 m e03)).obj 0 2)) = tr (S j) (𝟙 (S j)) := fun j m =>
    (hobj _ 0 2 (by decide)).trans (by split_ifs <;> rfl)
  have htr13 : ∀ j m, tr _ (𝟙 ((labelledEdges S S' D
      (placeLabels e01 j e12 e23 m e03)).obj 1 3)) = tr (S m) (𝟙 (S m)) := fun j m =>
    (hobj _ 1 3 (by decide)).trans (by split_ifs <;> rfl)
  -- the two families of objects of the diagonals
  have hfam : ∀ {p q : Fin 4}, p ≠ q → ∀ χ : J → Fin 4 → Fin 4 → J,
      (∀ j, χ j p q = j ∧ χ j q p = j) →
      ∃ d : J → G, Graded.IsLabelFamily k γ d (fun j => edgeObject S S' (χ j) p q) ∧
        (∀ g, Graded.Covers γ deg S g →
          Graded.Covers γ d (fun j => edgeObject S S' (χ j) p q) g) ∧
        d = if (τ p).val < (τ q).val then deg else fun j => (deg j)⁻¹ := by
    intro p q hpq χ hχ
    rcases lt_or_gt_of_ne (fun e => hpq (τ.injective (Fin.ext e))) with hlt | hlt
    · rw [show (fun j => edgeObject S S' (χ j) p q) = S from funext fun j => by
        rw [edgeObject_of_lt S S' _ ((hτ p q).2 hlt), (hχ j).1]]
      exact ⟨deg, hS, fun g hg => hg, (if_pos hlt).symm⟩
    · rw [show (fun j => edgeObject S S' (χ j) p q) = S' from funext fun j => by
        rw [edgeObject_of_gt S S' _ ((hτ q p).2 hlt), (hχ j).2]]
      exact ⟨_, hS.dual S' D hinv, fun g hg => hS.covers_dual S' D hinv hg,
        (if_neg (lt_asymm hlt)).symm⟩
  obtain ⟨d, hd, hdcov, hdeq⟩ := hfam (p := 0) (q := 2) (by decide)
    (fun j => placeLabels e01 j e12 e23 x e03) (fun j => ⟨rfl, rfl⟩)
  obtain ⟨d', hd', -, -⟩ := hfam (p := 1) (q := 3) (by decide)
    (fun m => placeLabels e01 x e12 e23 m e03) (fun j => ⟨rfl, rfl⟩)
  have hmem : ∀ {p q : Fin 4}, p ≠ q → s(p, q) ≠ s(0, 2) → γ.component (T (τ q) (τ p))
      (edgeObject S S' (placeLabels e01 x e12 e23 x e03) p q) := fun hpq hne =>
    mem_component_edgeObject hS D hinv hT τ hτ _ hpq (fun h => hdeg x _ _ h hne)
      (fun h => hdeg x _ _ h (by rwa [Sym2.eq_swap]))
  have hfibre : A = Graded.fibre d (T (τ 2) (τ 0)) := by
    ext j
    rw [hA, Graded.mem_fibre, hdeq]
    split_ifs
    · rfl
    · rw [← hi (τ 2) (τ 0)]
      exact ⟨fun e => by show (deg j)⁻¹ = _; rw [e, hi, hi], fun e => by
        change (deg j)⁻¹ = _ at e
        rw [← inv_inv (deg j), e, hi]⟩
  have hcompl := Graded.sum_fibre_smul_sum_comp hd tr (hdcov _ (hcov (τ 2) (τ 0)))
    (X := (labelledEdges S S' D (placeLabels e01 x e12 e23 x e03)).obj 1 2 ⊗
      (labelledEdges S S' D (placeLabels e01 x e12 e23 x e03)).obj 0 1)
    (hT (τ 2) (τ 1) (τ 0) ▸ γ.tensor_mem (hmem (p := 1) (q := 2) (by decide) (by decide))
      (hmem (p := 0) (q := 1) (by decide) (by decide)))
    (fun j i => (labelledState S S' D (placeLabels e01 j e12 e23 x e03) B B' (fun _ _ _ => i)
      0 1 2 (by decide) (by decide) (by decide)).1)
    (fun j i => (labelledState S S' D (placeLabels e01 j e12 e23 x e03) B B' (fun _ _ _ => i)
      0 1 2 (by decide) (by decide) (by decide)).2)
    (fun j _ => isDualPair_labelledState S S' D (placeLabels e01 j e12 e23 x e03) B B' hB hcyc
      (fun i _ _ _ => i) (x := (0 : Fin 4)) (y := 1) (z := 2) (by decide) (by decide) (by decide)
      fun _ _ _ _ _ _ => ⟨Equiv.refl _, fun _ => rfl⟩)
  have hpair : ∀ (r a b c : Fin 4) (w w' : I₀) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      ({a, b, c} : Finset (Fin 4)) = Finset.univ.erase r →
      (∀ p q o : Fin 4, (τ p).val < (τ q).val → (τ q).val < (τ o).val →
        p ≠ r → q ≠ r → o ≠ r →
          let χ := placeLabels e01 x e12 e23 x e03
          w ∈ st (χ q o) (χ p o) (χ p q) ∧ w' ∈ st (χ q o) (χ p o) (χ p q)) →
      tr _ ((labelledState S S' D (placeLabels e01 x e12 e23 x e03) B B' (fun _ _ _ => w)
          a b c hab hac hbc).1 ≫
        (labelledState S S' D (placeLabels e01 x e12 e23 x e03) B B' (fun _ _ _ => w')
          a b c hab hac hbc).2) = if w = w' then 1 else 0 := by
    intro r a b c w w' hab hac hbc hr hw
    refine tr_labelledState S S' D B B' _ hcyc hab hac hbc fun p q o hpq hqo hset => ?_
    have hne : ∀ y ∈ ({p, q, o} : Set (Fin 4)), y ≠ r := fun y hy => by
      rw [hset] at hy
      exact (Finset.mem_erase.1 (hr ▸ (by simpa using hy : y ∈ ({a, b, c} : Finset (Fin 4))))).1
    obtain ⟨h₁, h₂⟩ := hw p q o ((hτ _ _).1 hpq) ((hτ _ _).1 hqo) (hne p (by simp))
      (hne q (by simp)) (hne o (by simp))
    exact hδ _ _ _ w w' h₁ h₂
  have h := sum_negWeightAt_mul_posWeightAt S S' D B B' hcyc hB e01 e12 e23 e03 x x' A
    (hfibre ▸ hcompl) (fun m => hd'.exists_smul_id_eq m) (fun m m' hm => hd'.eq_zero m m' hm)
    (by rw [htr13]; exact hdim x) s t s' t'
    (fun e => hpair 0 1 2 3 s s' _ _ _ (by decide) (hs e))
    (fun e => hpair 2 0 1 3 t t' _ _ _ (by decide) (ht e))
  simpa only [htr02, htr13] using h

include hcyc hB hsep hτ in
omit [RightRigidCategory C] [PivotalCategoryB C] [Group G] [DecidableEq G] [Fintype J]
  [DecidableEq J] [DecidableEq I₀] in
/-- The weight of the tetrahedron of a flip is the weight in the places. -/
theorem edgeWeight_eq_weightAt {V : Type*} {N : ℕ} (f : Flip V N) (σ : Bool)
    (hσ : f.positive = xor σ (decide (Equiv.Perm.sign τ = -1))) (E : Fin 4 → Fin 4 → J)
    (χ : Fin 4 → Fin 4 → J) (F : Fin 4 → I₀) (a b c d : I₀)
    (hE : ∀ p q, (τ p).val < (τ q).val → E (τ p) (τ q) = χ p q)
    (hF : ∀ p, F (τ p) = ![a, b, c, d] p) :
    f.edgeWeight (categoryLabelModel tr S B B' hB).gp (categoryLabelModel tr S B B' hB).gn E F =
      (labelledEdges S S' D χ).weightAt (labelledState S S' D χ B B' (statesFour a b c d)) σ
        (id : Fin 4 → Fin 4) Function.injective_id := by
  rw [weightAt_id_labelledState S S' D B B' hcyc hB hsep σ τ hτ, ← hσ]
  obtain ⟨m₀, m₁, m₂, m₃⟩ := missing_place τ.symm
  have hs : ∀ u, ![a, b, c, d] (τ.symm u) = F u := fun u => by
    rw [← hF, τ.apply_symm_apply]
  have hl : ∀ u v : Fin 4, u.val < v.val → χ (τ.symm u) (τ.symm v) = E u v := fun u v huv => by
    rw [← hE _ _ (by simpa using huv), τ.apply_symm_apply, τ.apply_symm_apply]
  simp only [statesFour, m₀, m₁, m₂, m₃, hs, hl 0 1 (by decide), hl 0 2 (by decide),
    hl 1 2 (by decide), hl 2 3 (by decide), hl 1 3 (by decide), hl 0 3 (by decide)]
  unfold Flip.edgeWeight
  cases f.positive <;> rfl

end Places

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The labels at the places, by the kind of the pair. -/
theorem placeLabels_apply {J : Type*} (lab : Fin 4 → Fin 4 → J) (hlab : ∀ u v, lab u v = lab v u)
    (j y : J) {p q : Fin 4} (hpq : p ≠ q) :
    placeLabels (lab 0 1) j (lab 1 2) (lab 2 3) y (lab 0 3) p q =
      if s(p, q) = s(0, 2) then j else if s(p, q) = s(1, 3) then y else lab p q := by
  fin_cases p <;> fin_cases q <;>
    first
      | exact absurd rfl hpq
      | rfl
      | exact hlab _ _

include hS D hcyc hB hsep hdim hδ hst hinv hT hcov in
/-- **A flip of any order and sign is undone** when the labels resolve the products of the degrees
of its tetrahedron. -/
theorem isUndoneAt {V : Type*} {N : ℕ} (f : Flip V N) :
    IsUndoneAt f (categoryLabelModel tr S B B' hB).gp (categoryLabelModel tr S B B' hB).gn
      (fun g => Finset.univ.filter fun j => deg j = g) st (fun j => tr (S j) (𝟙 (S j))) T := by
  intro e he x hx s t s' t' hs ht hs' ht'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he hx
  obtain ⟨τ, h0, h2, hsgn, h13, hup⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 0 = f.order 0 ∧
      τ 2 = f.order 2 ∧ f.positive = decide (Equiv.Perm.sign τ = -1) ∧
      s(τ 1, τ 3) = s(f.order 1, f.order 3) ∧
      ((τ 1 = f.order 1 ∧ τ 3 = f.order 3) ∨ (τ 1 = f.order 3 ∧ τ 3 = f.order 1)) := by
    by_cases h : f.positive = decide (Equiv.Perm.sign f.order = -1)
    · exact ⟨f.order, rfl, rfl, h, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · refine ⟨f.order * Equiv.swap 1 3, congrArg f.order (by decide),
        congrArg f.order (by decide), ?_, ?_, Or.inr ⟨congrArg f.order (by decide),
        congrArg f.order (by decide)⟩⟩
      · rw [map_mul, Equiv.Perm.sign_swap (show (1 : Fin 4) ≠ 3 by decide)]
        rcases Int.units_eq_one_or (Equiv.Perm.sign f.order) with hu | hu <;>
          rw [hu] at h ⊢ <;> revert h <;> cases f.positive <;> decide
      · show s(f.order _, f.order _) = _
        rw [show Equiv.swap (1 : Fin 4) 3 1 = 3 by decide,
          show Equiv.swap (1 : Fin 4) 3 3 = 1 by decide, Sym2.eq_swap]
  let lab : Fin 4 → Fin 4 → J := fun p q => e (min (τ p) (τ q)) (max (τ p) (τ q))
  set x₀ := e (min (f.order 1) (f.order 3)) (max (f.order 1) (f.order 3)) with hx₀
  have hcomm : ∀ u v, lab u v = lab v u := fun u v => by simp only [lab, min_comm, max_comm]
  have hlab : ∀ p q, (τ p).val < (τ q).val → lab p q = e (τ p) (τ q) := fun p q h => by
    simp only [lab, min_eq_left (Fin.le_def.2 h.le), max_eq_right (Fin.le_def.2 h.le)]
  have hlab13 : lab 1 3 = x₀ := by
    rcases Sym2.eq_iff.1 h13 with ⟨e₁, e₃⟩ | ⟨e₁, e₃⟩ <;>
      simp only [lab, hx₀, e₁, e₃, min_comm, max_comm]
  have hiff : ∀ p q u v, s(τ p, τ q) = s(τ u, τ v) ↔ s(p, q) = s(u, v) := fun p q u v =>
    (Sym2.map.injective τ.injective).eq_iff (a := s(p, q)) (b := s(u, v))
  have hnew : ∀ j p q, (τ p).val < (τ q).val → f.newLabels e j (τ p) (τ q) =
      placeLabels (lab 0 1) j (lab 1 2) (lab 2 3) x₀ (lab 0 3) p q := by
    intro j p q h
    rw [placeLabels_apply lab hcomm j x₀ (by rintro rfl; exact lt_irrefl _ h), Flip.newLabels,
      ← h0, ← h2]
    simp only [hiff]
    split_ifs with h₁ h₂
    · rfl
    · rw [← hlab13, ← hlab p q h]
      rcases Sym2.eq_iff.1 h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact hcomm _ _
    · exact (hlab p q h).symm
  have hback : ∀ j p q, (τ p).val < (τ q).val →
      f.back.newLabels (f.newLabels e j) x (τ p) (τ q) =
        placeLabels (lab 0 1) j (lab 1 2) (lab 2 3) x (lab 0 3) p q := by
    intro j p q h
    have hne : p ≠ q := by rintro rfl; exact lt_irrefl _ h
    rw [Flip.newLabels, (back_order_ends f).1, (back_order_ends f).2, ← h13,
      placeLabels_apply lab hcomm j x hne, hnew j p q h, placeLabels_apply lab hcomm j x₀ hne]
    simp only [hiff]
    by_cases h₁ : s(p, q) = s((1 : Fin 4), 3)
    · rw [if_pos h₁, if_neg (by rw [h₁]; decide), if_pos h₁]
    · simp only [if_neg h₁]
  have hface : ∀ (r a b c : Fin 4), (τ a).val < (τ b).val → (τ b).val < (τ c).val →
      a ≠ r → b ≠ r → c ≠ r → s(a, b) ≠ s(0, 2) → s(a, c) ≠ s(0, 2) → s(b, c) ≠ s(0, 2) →
      ∀ m, ![placeLabels (lab 0 1) x₀ (lab 1 2) (lab 2 3) x₀ (lab 0 3) b c,
        placeLabels (lab 0 1) x₀ (lab 1 2) (lab 2 3) x₀ (lab 0 3) a c,
        placeLabels (lab 0 1) x₀ (lab 1 2) (lab 2 3) x₀ (lab 0 3) a b] m =
          faceSides e (τ r) m := by
    intro r a b c hab hbc ha hb hc h₁ h₂ h₃
    obtain ⟨ea, eb, ec⟩ := eq_succAbove_of_avoid (τ a) (τ b) (τ c) (τ r) (Fin.lt_def.2 hab)
      (Fin.lt_def.2 hbc) (τ.injective.ne ha) (τ.injective.ne hb) (τ.injective.ne hc)
    have hsame : ∀ p q, (τ p).val < (τ q).val → s(p, q) ≠ s(0, 2) →
        placeLabels (lab 0 1) x₀ (lab 1 2) (lab 2 3) x₀ (lab 0 3) p q = e (τ p) (τ q) := by
      intro p q h hne
      rw [← hnew x₀ p q h, Flip.newLabels, if_neg]
      rw [← h0, ← h2, hiff]
      exact hne
    intro m
    fin_cases m
    · show placeLabels _ _ _ _ _ _ b c = _
      rw [hsame b c hbc h₃, eb, ec]; rfl
    · show placeLabels _ _ _ _ _ _ a c = _
      rw [hsame a c (hab.trans hbc) h₂, ea, ec]; rfl
    · show placeLabels _ _ _ _ _ _ a b = _
      rw [hsame a b hab h₁, ea, eb]; rfl
  have hdeg : ∀ (j : J) (p q : Fin 4), (τ p).val < (τ q).val → s(p, q) ≠ s(0, 2) →
      deg (placeLabels (lab 0 1) j (lab 1 2) (lab 2 3) x₀ (lab 0 3) p q) = T (τ q) (τ p) := by
    intro j p q h hne
    rw [← hnew j p q h, Flip.newLabels, if_neg (by rw [← h0, ← h2, hiff]; exact hne)]
    exact he _ _ (Fin.lt_def.2 h) (by rw [← h0, ← h2]; exact fun e' => hne ((hiff p q 0 2).1 e'))
  have key := sum_weightAt_mul_weightAt (L := LinearOrder.lift' τ τ.injective) hS D hcyc hB
    hdim hδ hinv hT hcov τ (fun p q => Fin.lt_def) (lab 0 1) (lab 1 2) (lab 2 3) (lab 0 3) x₀ x
    (Finset.univ.filter fun j => deg j =
      T (max (f.order 0) (f.order 2)) (min (f.order 0) (f.order 2)))
    (fun j => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← h0, ← h2]
      by_cases h : (τ 0).val < (τ 2).val
      · rw [if_pos h, max_eq_right (Fin.le_def.2 h.le), min_eq_left (Fin.le_def.2 h.le)]
      · rw [if_neg h, max_eq_left (Fin.le_def.2 (not_lt.1 h)),
          min_eq_right (Fin.le_def.2 (not_lt.1 h))])
    hdeg s t s' t'
    (fun hxx a b c hab hbc ha hb hc => by
      have hz : ∀ p q : Fin 4, p ≠ 0 → q ≠ 0 → s(p, q) ≠ s(0, 2) := by decide
      have h := hface 0 a b c hab hbc ha hb hc (hz a b ha hb) (hz a c ha hc) (hz b c hb hc)
      have h' : faceSides (f.back.newLabels e x) (lowerFace f.order false) =
          faceSides e (lowerFace f.order false) := by
        rw [← hxx, hx₀]; exact faceSides_back_self f e false
      rw [h'] at hs'
      rw [h0] at h
      have g₀ := h 0
      have g₁ := h 1
      have g₂ := h 2
      simp only [Matrix.cons_val] at g₀ g₁ g₂
      dsimp only
      rw [g₀, g₁, g₂]
      exact ⟨hs, hs'⟩)
    (fun hxx a b c hab hbc ha hb hc => by
      have hz : ∀ p q : Fin 4, p ≠ 2 → q ≠ 2 → s(p, q) ≠ s(0, 2) := by decide
      have h := hface 2 a b c hab hbc ha hb hc (hz a b ha hb) (hz a c ha hc) (hz b c hb hc)
      have h' : faceSides (f.back.newLabels e x) (lowerFace f.order true) =
          faceSides e (lowerFace f.order true) := by
        rw [← hxx, hx₀]; exact faceSides_back_self f e true
      rw [h'] at ht'
      rw [h2] at h
      have g₀ := h 0
      have g₁ := h 1
      have g₂ := h 2
      simp only [Matrix.cons_val] at g₀ g₁ g₂
      dsimp only
      rw [g₀, g₁, g₂]
      exact ⟨ht, ht'⟩)
  refine Eq.trans (Finset.sum_congr rfl fun j _ =>
    congrArg _ (sum_states_eq_univ hB hst f _ s t _)) ?_
  refine Eq.trans ?_ (ite_eq_and_comm (fun y => (tr (S y) (𝟙 (S y)))⁻¹))
  refine Eq.trans (Finset.sum_congr rfl fun j _ => congrArg _ ?_) key
  have hF : ∀ (u w i l : I₀) p, faceStates f u w i l (τ p) =
      (if τ 1 = f.order 1 then ![u, i, w, l] else ![u, l, w, i]) p := by
    intro u w i l p
    rcases hup with ⟨e₁, e₃⟩ | ⟨e₁, e₃⟩
    · rw [if_pos e₁]
      fin_cases p <;>
        simp [h0, h2, e₁, e₃, faceStates, lowerFace, upperFace, f.order.injective.eq_iff]
    · rw [if_neg (e₁ ▸ f.order.injective.ne (by decide))]
      fin_cases p <;>
        simp [h0, h2, e₁, e₃, faceStates, lowerFace, upperFace, f.order.injective.eq_iff]
  have hpos : f.back.positive = xor true (decide (Equiv.Perm.sign τ = -1)) := by
    show (!f.positive) = _
    rw [hsgn, Bool.true_xor]
  have hpos' : f.positive = xor false (decide (Equiv.Perm.sign τ = -1)) := by
    rw [hsgn, Bool.false_xor]
  by_cases h₁ : τ 1 = f.order 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => congrArg₂ (· * ·) ?_ ?_
    · exact edgeWeight_eq_weightAt (L := LinearOrder.lift' τ τ.injective) D hcyc hB hsep τ
        (fun p q => Fin.lt_def) f false hpos' _ _ _ s i t l (hnew j)
        (fun p => (hF s t i l p).trans (by rw [if_pos h₁]))
    · exact edgeWeight_eq_weightAt (L := LinearOrder.lift' τ τ.injective) D hcyc hB hsep τ
        (fun p q => Fin.lt_def) f.back true hpos _ _ _ s' i t' l (hback j)
        (fun p => (hF s' t' i l p).trans (by rw [if_pos h₁]))
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) ?_ ?_
    · exact edgeWeight_eq_weightAt (L := LinearOrder.lift' τ τ.injective) D hcyc hB hsep τ
        (fun p q => Fin.lt_def) f false hpos' _ _ _ s l t i (hnew j)
        (fun p => (hF s t i l p).trans (by rw [if_neg h₁]))
    · exact edgeWeight_eq_weightAt (L := LinearOrder.lift' τ τ.injective) D hcyc hB hsep τ
        (fun p q => Fin.lt_def) f.back true hpos _ _ _ s' l t' i (hback j)
        (fun p => (hF s' t' i l p).trans (by rw [if_neg h₁]))

end FieldTheoryResults.HQFTRows

end
