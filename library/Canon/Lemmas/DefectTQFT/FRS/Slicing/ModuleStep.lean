/-
The invariant of a planar diagram with a line at a height, and events beside the tail.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.ModuleCount
import Canon.Lemmas.DefectTQFT.FRS.Slicing.ModulePlane

/-!
# Filling up to a height

Up to a height a planar diagram with a line is described by a word whose last end is absorbed into
the tail, when its morphism fills the row there by the word and its counts of colourings are those
of the word on the row and the first point of the tail.  An event beside the tail that reads as a
path continues the word.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.IsFilledTo`: the description.

## Main results

* `DefectTQFT.FrobeniusNetwork.exists_filled_beside`: events beside the tail.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj Set Autonomous
open TangleB.RibbonCat (signedObj)

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

/-- A list along which a property persists is a part without it followed by a part with it. -/
theorem exists_split_pairwise {α : Type*} {P : α → Prop} :
    ∀ {l : List α}, l.Pairwise (fun x y => P x → P y) →
      ∃ a b, l = a ++ b ∧ (∀ x ∈ a, ¬ P x) ∧ ∀ x ∈ b, P x
  | [], _ => ⟨[], [], rfl, by simp, by simp⟩
  | x :: l, h => by
    obtain ⟨hx, hl⟩ := List.pairwise_cons.1 h
    by_cases hP : P x
    · exact ⟨[], x :: l, rfl, by simp, fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        exacts [hP, hx y hy hP]⟩
    · obtain ⟨a, b, rfl, ha, hb⟩ := exists_split_pairwise hl
      exact ⟨x :: a, b, rfl, List.forall_mem_cons.2 ⟨hP, ha⟩, hb⟩

/-- A split of a list by a property has the length of the first part as its threshold. -/
theorem length_eq_of_split {α : Type*} {P : α → Prop} {l a b : List α} (hl : l = a ++ b)
    (ha : ∀ x ∈ a, ¬ P x) (hb : ∀ x ∈ b, P x) {m : ℕ}
    (hm : ∀ i : Fin l.length, P l[i.1] ↔ m ≤ i.1) (hml : m ≤ l.length) : a.length = m := by
  subst hl
  refine le_antisymm (le_of_not_gt fun hlt => ?_) (le_of_not_gt fun hlt => ?_)
  · have h := (hm ⟨m, by simp; omega⟩).2 le_rfl
    rw [List.getElem_append_left hlt] at h
    exact ha _ (List.getElem_mem hlt) h
  · have h := (hm ⟨a.length, by simp at hml ⊢; omega⟩).1 (by
      rw [List.getElem_append_right le_rfl]
      exact hb _ (List.getElem_mem _))
    exact absurd h (not_le.2 hlt)

/-- A threshold of a list split by a property. -/
theorem getElem_split_iff {α : Type*} {P : α → Prop} {l a b : List α} (hl : l = a ++ b)
    (ha : ∀ x ∈ a, ¬ P x) (hb : ∀ x ∈ b, P x) (i : Fin l.length) :
    P l[i.1] ↔ a.length ≤ i.1 := by
  subst hl
  rcases lt_or_ge i.1 a.length with h | h
  · rw [List.getElem_append_left h]
    exact iff_of_false (ha _ (List.getElem_mem _)) (not_le.2 h)
  · rw [List.getElem_append_right h]
    exact iff_of_true (hb _ (List.getElem_mem _)) h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (A : C) [FrobeniusObj A] {u v v' : List (C × Bool)}
  (Absorbs : ∀ τ : List (C × Bool), (A ⊗ listObj signedObj u ⟶ listObj signedObj τ) → Prop)

/-- The morphism `f` fills its row by an absorbed word that has the counts `K`, read on the row
and the first point of the tail; the tail consists of the points with `onTail`. -/
def IsFilledTo (f : listObj signedObj u ⟶ listObj signedObj v) (onTail : Fin v.length → Prop)
    (K : (Fin v.length → Bool) → ℕ) : Prop :=
  ∃ (τ : List (C × Bool)) (φ : A ⊗ listObj signedObj u ⟶ listObj signedObj τ) (m : ℕ)
    (w : Word (m + 1)), Absorbs τ φ ∧ τ ≠ [] ∧ Fills A f τ w φ ∧
      (∀ i, onTail i ↔ m ≤ i.1) ∧
      ∀ h (S : Col (m + 1)), List.ofFn (ofCol S) = (List.ofFn h).take (m + 1) → K h = w.count S

open Classical in
/-- **An event beside the tail.** -/
theorem exists_filled_beside {f : listObj signedObj u ⟶ listObj signedObj v}
    {τ : List (C × Bool)} {φ : A ⊗ listObj signedObj u ⟶ listObj signedObj τ} {m : ℕ}
    {w : Word (m + 1)} (habs : Absorbs τ φ) (hτ : τ ≠ []) (hf : Fills A f τ w φ)
    {K : (Fin v.length → Bool) → ℕ}
    (hK : ∀ h (S : Col (m + 1)), List.ofFn (ofCol S) = (List.ofFn h).take (m + 1) →
      K h = w.count S)
    {l l' : List Bool} (hl : l.length = m) (hv : v = row A l ++ τ) (hv' : v' = row A l' ++ τ)
    {G : listObj signedObj (row A l) ⟶ listObj signedObj (row A l')} {π : Path m l'.length}
    (hG : Reads A G (π.eval A)) {a r p q : ℕ} {M : List Bool → List Bool → Prop}
    (hM : ∀ ν ν', M ν ν' → ν.length = p ∧ ν'.length = q) (hm : a + p + r = m)
    (hk : ∀ H T, π.kernel H T =
      if PassiveAdmits a r M (List.ofFn (ofCol H)) (List.ofFn (ofCol T)) then 1 else 0)
    {F : listObj signedObj v ⟶ listObj signedObj v'}
    (hF : F = (castIso signedObj hv).hom ≫ (appIso signedObj (row A l) τ).hom ≫
      G ▷ listObj signedObj τ ≫ (appIso signedObj (row A l') τ).inv ≫
        (castIso signedObj hv').inv)
    {onTail' : Fin v'.length → Prop} (htail : ∀ i, onTail' i ↔ l'.length ≤ i.1)
    {Kn : (Fin v.length → Bool) → (Fin v'.length → Bool) → ℕ}
    (hKn : ∀ h t, Kn h t =
      if PassiveAdmits a (r + τ.length) M (List.ofFn h) (List.ofFn t) then 1 else 0) :
    IsFilledTo A Absorbs (f ≫ F) onTail' fun t => ∑ h, K h * Kn h t := by
  refine ⟨τ, φ, l'.length, w.append π.shift, habs, hτ, ?_, htail, fun t S hS => ?_⟩
  · rw [hF]
    exact hf.beside hl rfl hv hv' hG
  obtain ⟨u₀, b, rfl⟩ := Col.exists_eq_snoc S
  rw [ofFn_ofCol_snoc] at hS
  have hlen' : v'.length = l'.length + τ.length := by simp [hv']
  obtain ⟨β, σ, hβσ, hβ⟩ : ∃ β σ, List.ofFn t = β ++ σ ∧ β.length = l'.length :=
    ⟨_, _, (List.take_append_drop l'.length _).symm, by simp [hlen']⟩
  have hσ : σ.length = τ.length := by
    have := congrArg List.length hβσ
    simp [hlen', hβ] at this
    omega
  obtain ⟨x, σ, rfl⟩ := List.exists_cons_of_ne_nil (show σ ≠ [] from fun h0 => hτ
    (List.length_eq_zero_iff.1 (by rw [← hσ, h0]; rfl)))
  rw [hβσ, List.take_append, List.take_of_length_le (by omega), hβ, Nat.add_sub_cancel_left] at hS
  simp only [List.take_succ_cons, List.take_zero] at hS
  obtain ⟨hu₀, hb⟩ := List.append_inj' hS rfl
  simp only [List.cons.injEq, and_true] at hb
  subst hb
  rw [Word.count_append, Path.count_shift, Path.count_eq_sum]
  refine sum_eq_sum_start (b :: σ) (by simp [hv, hl, ← hσ]) _ _ (fun h hne => ?_)
    fun h u₁ hu₁ => ?_
  · refine mul_eq_zero_of_right _ ((hKn h t).trans (if_neg fun hP => ?_))
    obtain ⟨α, σ', hh, hα⟩ : ∃ α σ', List.ofFn h = α ++ σ' ∧ α.length = m :=
      ⟨_, _, (List.take_append_drop m _).symm, by simp [hv, hl]⟩
    have hσ' : σ'.length = τ.length := by
      have := congrArg List.length hh
      simp [hv, hl, hα] at this
      omega
    rw [hh, hβσ] at hP
    obtain ⟨-, rfl⟩ := (passiveAdmits_append_iff hM (hα.trans hm.symm) hσ' hσ).1 hP
    obtain ⟨T, hT⟩ := exists_col_list α hα
    exact hne T (by rw [hh, hT])
  · obtain ⟨S', hS'⟩ := exists_col_list (n := m + 1) (List.ofFn (ofCol u₁) ++ [b]) (by simp)
    rw [hK h S' (by rw [hS', hu₁]; simp [List.take_append]), hKn, hk, hu₁, hβσ, ← hu₀]
    congr 1
    · exact congrArg w.count (ofFn_ofCol_injective (hS'.trans (ofFn_ofCol_snoc u₁ b).symm))
    · exact if_congr ((passiveAdmits_append_iff hM ((List.length_ofFn).trans hm.symm) hσ
        hσ).trans (and_iff_left rfl)) rfl rfl

end DefectTQFT.FrobeniusNetwork

end
