import Canon.Lemmas.Braid.Basic

/-!
# An induction on words of braid generators

A property of lists of Artin generators that holds for the lists with at most one letter equal to
the last generator, and that passes to the letters of a signed word from its proper sublists and
from the sublists of another word of the same braid, holds for all lists:
`Braid.forall_list_of_count_last_le_one`.

A list with two letters equal to the last generator has a factor `j Z j` in which all letters of
`Z` are below `j` and at most one of them is `j - 1` (`Braid.exists_eq_append_cons_append_cons`).
If `Z` has no letter `j - 1`, the word `P j Z j⁻¹ Q` represents the braid of the shorter word
`P Z Q`; if `Z = U (j - 1) V`, the positive word `P j U (j - 1) V j Q` represents the braid of
`P U (j - 1) j (j - 1) V Q`, a word of the same length whose letters have a smaller sum.
-/

namespace Braid

variable {n : ℕ}

/-- Among the occurrences of a letter that occurs twice in a list there are two consecutive
ones. -/
theorem exists_eq_append_cons_append_cons_of_two_le_count {α : Type*} [DecidableEq α]
    {w : List α} {i : α} (h : 2 ≤ w.count i) :
    ∃ P Z Q : List α, w = P ++ i :: (Z ++ i :: Q) ∧ i ∉ Z := by
  have hi : i ∈ w := List.count_pos_iff.1 (by omega)
  obtain ⟨P, R, rfl, hP⟩ := List.eq_append_cons_of_mem hi
  have hR : i ∈ R := by
    rw [List.count_append, List.count_cons_self, List.count_eq_zero.2 hP] at h
    exact List.count_pos_iff.1 (by omega)
  obtain ⟨Z, Q, rfl, hZ⟩ := List.eq_append_cons_of_mem hR
  exact ⟨P, Z, Q, rfl, hZ⟩

/-- A list of letters `0, …, k - 1` in which the largest letter `i` of the list occurs twice has
a factor `j Z j` such that all letters of `Z` are below `j` and at most one of them is
`j - 1`. -/
theorem exists_eq_append_cons_append_cons {k : ℕ} (w : List (Fin k)) (i : Fin k)
    (hle : ∀ a ∈ w, a ≤ i) (h : 2 ≤ w.count i) :
    ∃ (P Z Q : List (Fin k)) (j : Fin k), w = P ++ j :: (Z ++ j :: Q) ∧ (∀ a ∈ Z, a < j) ∧
      ∀ c ∈ Z, c.1 + 1 = j.1 → Z.count c ≤ 1 := by
  induction hN : w.length using Nat.strong_induction_on generalizing w i with
  | _ N ih =>
    obtain ⟨P, Z, Q, rfl, hZ⟩ := exists_eq_append_cons_append_cons_of_two_le_count h
    have hlt : ∀ a ∈ Z, a < i := fun a ha =>
      lt_of_le_of_ne (hle a (by simp [ha])) fun hai => hZ (hai ▸ ha)
    by_cases hc : ∀ c ∈ Z, c.1 + 1 = i.1 → Z.count c ≤ 1
    · exact ⟨P, Z, Q, i, rfl, hlt, hc⟩
    · push Not at hc
      obtain ⟨c, -, hci, hcount⟩ := hc
      have hlen : Z.length < N := by
        rw [← hN]
        simp only [List.length_append, List.length_cons]
        omega
      obtain ⟨P', Z', Q', j, rfl, hlt', hc'⟩ := ih Z.length hlen Z c
        (fun a ha => by
          have := hlt a ha
          rw [Fin.lt_def] at this
          rw [Fin.le_def]
          omega) (by omega) rfl
      exact ⟨P ++ i :: P', Z', Q' ++ i :: Q, j, by simp, hlt', hc'⟩

namespace BraidGroup

/-- The braid of a positive word is the product of its generators. -/
theorem mk_mk_map_true (L : List (Fin (n - 1))) :
    mk n (FreeGroup.mk (L.map fun a => (a, true))) = (L.map σ).prod := by
  induction L with
  | nil => exact map_one _
  | cons a L ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, ← ih, ← mk_of, ← map_mul]
    rfl

/-- A generator commutes with the braid of a positive word all of whose letters are at least two
below it. -/
theorem commute_σ_prod_map_σ {j : Fin (n - 1)} {Z : List (Fin (n - 1))}
    (hZ : ∀ a ∈ Z, a.1 + 2 ≤ j.1) : Commute (σ j) (Z.map σ).prod := by
  refine Commute.list_prod_right _ _ fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  exact (σ_comm (hZ a ha)).symm

end BraidGroup

open BraidGroup in
/-- An induction on words of braid generators.  A property of lists of Artin generators that
holds for the lists with at most one letter equal to the last generator, and that holds for the
letters of a signed word `x` as soon as it holds for the proper sublists of the letters of `x`
and for all sublists of the letters of a word `x'` of the same braid, holds for all lists. -/
theorem forall_list_of_count_last_le_one {n : ℕ} (C : List (Fin (n - 1)) → Prop)
    (hbase : ∀ v : List (Fin (n - 1)), (∀ t : Fin (n - 1), t.1 + 2 = n → v.count t ≤ 1) → C v)
    (hret : ∀ x x' : List (Fin (n - 1) × Bool),
      Braid.BraidGroup.mk n (FreeGroup.mk x) = Braid.BraidGroup.mk n (FreeGroup.mk x') →
      (∀ u : List (Fin (n - 1)), u.Sublist (x'.map Prod.fst) → C u) →
      (∀ u : List (Fin (n - 1)), u.Sublist (x.map Prod.fst) → u ≠ x.map Prod.fst → C u) →
      C (x.map Prod.fst)) :
    ∀ v, C v := by
  have hfst : ∀ L : List (Fin (n - 1)), (L.map fun a => (a, true)).map Prod.fst = L := fun L => by
    simp [Function.comp_def]
  have hmk : ∀ L₁ L₂ : List (Fin (n - 1) × Bool),
      mk n (FreeGroup.mk (L₁ ++ L₂)) = mk n (FreeGroup.mk L₁) * mk n (FreeGroup.mk L₂) :=
    fun L₁ L₂ => by rw [← FreeGroup.mul_mk, map_mul]
  have hpos : ∀ L₁ L₂ : List (Fin (n - 1)), ((L₁ ++ L₂).map σ).prod =
      (L₁.map σ).prod * (L₂.map σ).prod := fun L₁ L₂ => by
    rw [List.map_append, List.prod_append]
  have key : ∀ N S : ℕ, ∀ v : List (Fin (n - 1)), v.length = N →
      (v.map Fin.val).sum = S → C v := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ihN =>
      intro S
      induction S using Nat.strong_induction_on with
      | _ S ihS =>
        intro v hN hS
        -- proper sublists are shorter
        have hproper : ∀ u : List (Fin (n - 1)), u.Sublist v → u ≠ v → C u := fun u hu hne =>
          ihN u.length (by
            rw [← hN]
            exact lt_of_le_of_ne hu.length_le fun h => hne (hu.eq_of_length h)) _ u rfl rfl
        by_cases hb : ∀ t : Fin (n - 1), t.1 + 2 = n → v.count t ≤ 1
        · exact hbase v hb
        push Not at hb
        obtain ⟨t, ht, hcount⟩ := hb
        obtain ⟨P, Z, Q, j, rfl, hlt, hc⟩ := exists_eq_append_cons_append_cons v t
          (fun a _ => by
            rw [Fin.le_def]
            have := a.2
            omega) (by omega)
        by_cases hZ : ∀ a ∈ Z, a.1 + 2 ≤ j.1
        · -- no letter `j - 1` between the two letters `j`
          have hcomm := commute_σ_prod_map_σ hZ
          have hx := hret
            ((P.map fun a => (a, true)) ++ ([(j, true)] ++ ((Z.map fun a => (a, true)) ++
              ([(j, false)] ++ Q.map fun a => (a, true)))))
            ((P ++ (Z ++ Q)).map fun a => (a, true)) ?_ ?_ ?_
          · simpa [Function.comp_def] using hx
          · rw [hmk, hmk, hmk, hmk, mk_mk_map_true, mk_mk_map_true, mk_mk_map_true,
              mk_mk_map_true, hpos, hpos]
            have h1 : mk n (FreeGroup.mk [(j, true)]) = σ j := rfl
            have h2 : mk n (FreeGroup.mk [(j, false)]) = (σ j)⁻¹ := rfl
            rw [h1, h2, ← mul_assoc (σ j), hcomm.eq, mul_assoc, mul_inv_cancel_left]
          · intro u hu
            rw [hfst] at hu
            refine ihN u.length ?_ _ u rfl rfl
            rw [← hN]
            have := hu.length_le
            simp only [List.length_append, List.length_cons] at this ⊢
            omega
          · intro u hu hne
            refine hproper u ?_ ?_
            · simpa [Function.comp_def] using hu
            · simpa [Function.comp_def] using hne
        · -- one letter `j - 1` between the two letters `j`
          push Not at hZ
          obtain ⟨c, hcZ, hcj⟩ := hZ
          have hcj' : c.1 + 1 = j.1 := by
            have := hlt c hcZ
            rw [Fin.lt_def] at this
            omega
          have hcount' := hc c hcZ hcj'
          obtain ⟨U, V, rfl⟩ := List.append_of_mem hcZ
          rw [List.count_append, List.count_cons_self] at hcount'
          have hfar : ∀ a : Fin (n - 1), a < j → a ≠ c → a.1 + 2 ≤ j.1 := fun a haj hac => by
            rw [Fin.lt_def] at haj
            have : a.1 ≠ c.1 := fun h => hac (Fin.ext h)
            omega
          have hU : ∀ a ∈ U, a.1 + 2 ≤ j.1 := fun a ha =>
            hfar a (hlt a (by simp [ha])) fun hac =>
              (List.count_eq_zero.1 (by omega : U.count c = 0)) (hac ▸ ha)
          have hV : ∀ a ∈ V, a.1 + 2 ≤ j.1 := fun a ha =>
            hfar a (hlt a (by simp [ha])) fun hac =>
              (List.count_eq_zero.1 (by omega : V.count c = 0)) (hac ▸ ha)
          have hcU := commute_σ_prod_map_σ hU
          have hcV := commute_σ_prod_map_σ hV
          have hx := hret
            ((P ++ j :: (U ++ c :: V ++ j :: Q)).map fun a => (a, true))
            ((P ++ (U ++ c :: j :: c :: (V ++ Q))).map fun a => (a, true)) ?_ ?_ ?_
          · rwa [hfst] at hx
          · rw [mk_mk_map_true, mk_mk_map_true]
            simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
              mul_assoc]
            congr 1
            calc σ j * ((U.map σ).prod * (σ c * ((V.map σ).prod * (σ j * (Q.map σ).prod))))
                = (U.map σ).prod * (σ j * σ c * σ j) * ((V.map σ).prod * (Q.map σ).prod) := by
                  rw [← mul_assoc (σ j), hcU.eq, ← mul_assoc (V.map σ).prod, ← hcV.eq]
                  simp only [mul_assoc]
              _ = (U.map σ).prod * (σ c * (σ j * (σ c * ((V.map σ).prod * (Q.map σ).prod)))) := by
                  rw [← σ_braid hcj']
                  simp only [mul_assoc]
          · intro u hu
            rw [hfst] at hu
            by_cases hu' : u = P ++ (U ++ c :: j :: c :: (V ++ Q))
            · refine ihS ((u.map Fin.val).sum) ?_ u ?_ rfl
              · rw [← hS, hu']
                simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
                omega
              · rw [← hN, hu']
                simp only [List.length_append, List.length_cons]
                omega
            · refine ihN u.length ?_ _ u rfl rfl
              rw [← hN]
              have h1 := lt_of_le_of_ne hu.length_le fun h => hu' (hu.eq_of_length h)
              simp only [List.length_append, List.length_cons] at h1 ⊢
              omega
          · intro u hu hne
            rw [hfst] at hu hne
            exact hproper u hu hne
  exact fun v => key _ _ v rfl rfl

end Braid
