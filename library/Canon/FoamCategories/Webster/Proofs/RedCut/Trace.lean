/-
Traces along a black last strand between the corners of red orders.
-/
import Canon.FoamCategories.Webster.Proofs.RedCut.OrderLevel
import Canon.FoamCategories.Webster.Proofs.StrandTrace
import Canon.Lemmas.FloerLinks.Webster.Moves.CornerTrace

/-!
# Traces on the cut algebra

The corner of an order of red colours modulo the cut ideal is a level of a tower of `T^λ`, and a
black strand added at the right is the shift of the tower. So the traces of the added strands of
`T^λ` give a trace with dual bases between the corners of an order at `n + 1` and at `n` strands.

## Main statements

* `FloerLinks.Webster.RedCut.exists_isCornerTrace_of_nodup`: the trace.
-/

noncomputable section

universe u v

open Canon Canon.KLR Canon.KLR.SizeAlgebra
open Canon.Stendhal (finP finContent)
open Canon.Stendhal.Components (levelIdem shift shift_apply_add shift_apply_eq_zero)
open Canon.TensorProductAlgebra (addStrand)
open scoped Classical

namespace FloerLinks.Webster.RedCut

variable {I : Type u} [Fintype I] {D : Canon.CartanDatum I} {k : Type v} [Field k]
  (P : KLRParameters D k)

/-- **The traces of all the strands of one colour added to a level**, with dual bases of what
has the strand at the bottom and of what has it at the top. -/
theorem exists_levelTrace {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) (n : ℕ) (i : I) :
    ∃ E : Canon.Stendhal.Components P lam →+ Canon.Stendhal.Components P lam,
      (∀ A B, E (shift P lam i A * B) = A * E B ∧ E (B * shift P lam i A) = E B * A) ∧
      ∃ (m : ℕ) (b b' : Fin m → Canon.Stendhal.Components P lam),
        (∀ Y, Y * shift P lam i (levelIdem P lam n) = Y →
          ∑ s, b s * shift P lam i (levelIdem P lam n * E (b' s * Y)) = Y) ∧
        ∀ Y, shift P lam i (levelIdem P lam n) * Y = Y →
          ∑ s, shift P lam i (levelIdem P lam n * E (Y * b s)) * b' s = Y := by
  choose ε hε m b b' hb hb' using fun ν => hasStrandTraces P lam ν i
  let ι := {ν : I →₀ ℕ // KLR.size ν + ℓ = n}
  have : Finite ι := Finite.of_injective (fun ν => finContent (ℓ := ℓ) ν.1 ν.2) fun ν μ e =>
    Subtype.ext (Canon.Stendhal.Components.finContent_injective e)
  have : Fintype ι := Fintype.ofFinite _
  let single (ν : I →₀ ℕ) (x : TensorProductAlgebra P lam (ν + Finsupp.single i 1)) :
      Canon.Stendhal.Components P lam := Pi.single (ν + Finsupp.single i 1) x
  let eq := Fintype.equivFin (Σ ν : ι, Fin (m ν.1))
  let c : (Σ ν : ι, Fin (m ν.1)) → Canon.Stendhal.Components P lam :=
    fun s => single s.1.1 (b _ s.2)
  let c' : (Σ ν : ι, Fin (m ν.1)) → Canon.Stendhal.Components P lam :=
    fun s => single s.1.1 (b' _ s.2)
  refine ⟨AddMonoidHom.mk' (fun B ν => ε ν (B (ν + Finsupp.single i 1)))
      (fun A B => funext fun ν => map_add (ε ν) _ _),
    fun A B => ⟨funext fun ν => ?_, funext fun ν => ?_⟩,
    _, fun s => c (eq.symm s), fun s => c' (eq.symm s),
    fun Y hY => ?_, fun Y hY => ?_⟩
  · show ε ν (shift P lam i A (ν + _) * _) = _
    rw [shift_apply_add, (hε ν (A ν) _).1]
    rfl
  · show ε ν (_ * shift P lam i A (ν + _)) = _
    rw [shift_apply_add, (hε ν (A ν) _).2]
    rfl
  all_goals
    rw [← Equiv.sum_comp eq]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sigma, AddMonoidHom.mk'_apply]
    refine Canon.Stendhal.Components.ext_shift (i := i) (fun μ hμ => ?_) fun ν => ?_
    · simp only [Finset.sum_apply, Pi.mul_apply, shift_apply_eq_zero hμ, mul_zero, zero_mul,
        Finset.sum_const_zero]
      rw [← hY, Pi.mul_apply, shift_apply_eq_zero hμ]
      simp only [mul_zero, zero_mul]
    have hY' := congrFun hY (ν + Finsupp.single i 1)
    rw [Pi.mul_apply, shift_apply_add, levelIdem] at hY'
    simp only [Finset.sum_apply, Pi.mul_apply, shift_apply_add, levelIdem]
    by_cases h : KLR.size ν + ℓ = n
    swap
    · rw [if_neg h, map_zero] at hY'
      simp only [if_neg h, zero_mul, map_zero, mul_zero, Finset.sum_const_zero] at hY' ⊢
      exact hY'
    rw [if_pos h] at hY'
    simp only [if_pos h, one_mul]
    rw [Finset.sum_eq_single (⟨ν, h⟩ : ι) _ (fun hn => absurd (Finset.mem_univ _) hn)]
  · simp only [c, c', single, Pi.single_eq_same]
    exact hb ν _ hY'
  · intro μ _ hμ
    refine Finset.sum_eq_zero fun s _ => ?_
    have hne : ν + Finsupp.single i 1 ≠ μ.1 + Finsupp.single i 1 := fun e =>
      hμ (Subtype.ext (add_right_cancel e).symm)
    simp only [c, c', single, Pi.single_eq_of_ne hne, zero_mul]
  · simp only [c, c', single, Pi.single_eq_same]
    exact hb' ν _ hY'
  · intro μ _ hμ
    refine Finset.sum_eq_zero fun s _ => ?_
    have hne : ν + Finsupp.single i 1 ≠ μ.1 + Finsupp.single i 1 := fun e =>
      hμ (Subtype.ext (add_right_cancel e).symm)
    simp only [c, c', single, Pi.single_eq_of_ne hne, mul_zero]

variable {L ℓ : ℕ} {lam : Fin L → I → ℕ} {f : Fin ℓ ↪ Fin L} {n : ℕ}

omit [Fintype I] in
/-- The order is without repetition. -/
theorem nodup_orderList : (orderList (I := I) f).Nodup :=
  (List.nodup_finRange ℓ).map fun _ _ e => f.injective (Sum.inr_injective e)

omit [Fintype I] in
/-- Every list of red colours without repetition is the order of an embedding. -/
theorem exists_orderList_eq {σ : List (I ⊕ Fin L)} (hσ : σ.Nodup)
    (hred : ∀ c ∈ σ, c ∈ redColours I L) :
    ∃ (ℓ : ℕ) (f : Fin ℓ ↪ Fin L), orderList (I := I) f = σ := by
  choose g hg using fun m : Fin σ.length => hred _ (σ.get_mem m)
  refine ⟨_, ⟨g, fun a b e => hσ.injective_get (by rw [← hg a, ← hg b, e])⟩, ?_⟩
  exact (List.map_congr_left fun m _ => hg m).trans (List.map_get_finRange σ)

/-- The idempotent of an order. -/
theorem orderCorner_mul_self :
    orderCorner P lam f n * orderCorner P lam f n = orderCorner P lam f n := by
  rw [orderCorner, ← map_mul, cornerIdem_mul_self]

/-- The map takes the idempotent of the order to that of the level. -/
theorem orderLevel_orderCorner :
    orderLevel P lam f n (orderCorner P lam f n) = levelIdem P (lam ∘ f) n := by
  have h := orderLevel_corner_mul_mul (P := P) (lam := lam) (f := f) (n := n) 1
  rw [mul_one, orderCorner_mul_self] at h
  rw [h]
  show orderLevel P lam f n (cutMap (finP P lam) (redColours I L) n 1) = _
  rw [orderLevel_cutMap, map_one, map_one, Canon.Stendhal.Components.levelMap_one]

/-- The values lie in the level. -/
theorem levelIdem_mul_orderLevel (u : CutAlgebra (finP P lam) (redColours I L) n) :
    levelIdem P (lam ∘ f) n * orderLevel P lam f n u = orderLevel P lam f n u := by
  rw [← orderLevel_corner_mul_mul u, ← orderLevel_orderCorner, ← orderLevel_mul]
  simp only [← mul_assoc, orderCorner_mul_self]

/-- **A trace with dual bases between the corners of an order** along a black last strand. -/
theorem exists_isCornerTrace_cutAddLast (i : I) :
    ∃ (ε : CutAlgebra (finP P lam) (redColours I L) (n + 1) →+
        CutAlgebra (finP P lam) (redColours I L) n) (m : ℕ)
      (b b' : Fin m → CutAlgebra (finP P lam) (redColours I L) (n + 1)),
      IsCornerTrace (cutAddLast (finP P lam) (redColours I L) n (Sum.inl i))
        (orderCorner P lam f (n + 1)) (orderCorner P lam f n) ε b b' := by
  set Ψ := orderLevel P lam f n
  set Ψ' := orderLevel P lam f (n + 1)
  set e := orderCorner P lam f n with he
  set e' := orderCorner P lam f (n + 1) with he'
  set j := cutAddLast (finP P lam) (redColours I L) n (Sum.inl i)
  set sh := shift P (lam ∘ f) i
  set Λ := levelIdem P (lam ∘ f) n
  set Λ' := levelIdem P (lam ∘ f) (n + 1)
  have hee : e * e = e := orderCorner_mul_self P
  have hee' : e' * e' = e' := orderCorner_mul_self P
  have hpiece : IsPiece (redColours I L) (orderList (I := I) f) (Sum.inl i) (orderList f) :=
    ⟨nodup_orderList, Or.inl ⟨by simp, rfl⟩⟩
  have hje : j e * e' = j e ∧ e' * j e = j e := by
    rw [he, he', cutAddLast_cutMap, hpiece.addLast_eq, ← map_mul, ← map_mul, mul_assoc,
      ← (commute_cornerIdem_colour n _).eq, ← mul_assoc, cornerIdem_mul_self]
    exact ⟨rfl, rfl⟩
  have hjl : ∀ a, e * a = a → e' * j a = j a := fun a ha => by
    rw [← ha, map_mul, ← mul_assoc, hje.2]
  have hjr : ∀ a, a * e = a → j a * e' = j a := fun a ha => by
    rw [← ha, map_mul, mul_assoc, hje.1]
  have hΨj : ∀ a, Ψ' (j a) = sh (Ψ a) := orderLevel_cutAddLast i
  have hΛc : ∀ x, x * Λ = Λ * x := fun x =>
    (Canon.Stendhal.Components.commute_levelIdem x).eq.symm
  have hΛ'c : ∀ x, x * Λ' = Λ' * x := fun x =>
    (Canon.Stendhal.Components.commute_levelIdem x).eq.symm
  have hΛsh : ∀ x, Λ' * sh x = sh (Λ * x) := Canon.Stendhal.Components.levelIdem_mul_shift i
  have hΛΨ : ∀ u, Λ * Ψ u = Ψ u := levelIdem_mul_orderLevel P
  have hΛΨ' : ∀ u, Λ' * Ψ' u = Ψ' u := levelIdem_mul_orderLevel P
  have hΨe : Ψ e = Λ := orderLevel_orderCorner P
  have hΨmul : ∀ u v, Ψ (u * e * v) = Ψ u * Ψ v := orderLevel_mul
  have hΨmul' : ∀ u v, Ψ' (u * e' * v) = Ψ' u * Ψ' v := orderLevel_mul
  have hΛΛ : Λ * Λ = Λ := by simpa only [hΨe] using hΛΨ e
  obtain ⟨E, hE, m, B, B', hB, hB'⟩ := exists_levelTrace P (lam ∘ f) n i
  choose g hg hgΨ using exists_orderLevel_eq (P := P) (lam := lam) (f := f) (n := n)
  choose g' hg' hgΨ' using exists_orderLevel_eq (P := P) (lam := lam) (f := f) (n := n + 1)
  have hgl : ∀ x, e * g x = g x := fun x => by
    rw [← hg x, ← mul_assoc, ← mul_assoc, hee]
  have hgr : ∀ x, g x * e = g x := fun x => by rw [← hg x, mul_assoc, hee]
  have hgl' : ∀ x, e' * g' x = g' x := fun x => by
    rw [← hg' x, ← mul_assoc, ← mul_assoc, hee']
  have hgr' : ∀ x, g' x * e' = g' x := fun x => by rw [← hg' x, mul_assoc, hee']
  have eq_of : ∀ {a c}, e * a * e = a → e * c * e = c → Ψ a = Ψ c → a = c := fun ha hc h =>
    sub_eq_zero.1 (eq_zero_of_orderLevel (by rw [mul_sub, sub_mul, ha, hc])
      (by rw [map_sub, h, sub_self]))
  have eq_of' : ∀ {a c}, e' * a = a → a * e' = a → e' * c = c → c * e' = c → Ψ' a = Ψ' c →
      a = c := fun ha ha' hc hc' h =>
    sub_eq_zero.1 (eq_zero_of_orderLevel (by rw [mul_sub, sub_mul, ha, ha', hc, hc'])
      (by rw [map_sub, h, sub_self]))
  have hgadd : ∀ x y, g (x + y) = g x + g y := fun x y => eq_of (hg _)
    (by rw [mul_add, add_mul, hg, hg]) (by rw [map_add, hgΨ, hgΨ, hgΨ, mul_add])
  refine ⟨AddMonoidHom.mk' (fun u => g (E (Ψ' u)))
      (fun u w => by rw [map_add, map_add, hgadd]), m,
    fun s => g' (B s) * j e, fun s => j e * g' (B' s), ?_⟩
  have hleft : ∀ a, e * a = a → a * e = a → ∀ y,
      g (E (Ψ' (j a * y))) = a * g (E (Ψ' y)) := fun a ha ha' y => by
    refine eq_of (hg _) (by rw [← mul_assoc, ha, mul_assoc, hgr]) ?_
    rw [← hjr a ha', hΨmul', hΨj, (hE _ _).1, hgΨ]
    conv_rhs => rw [← ha', hΨmul, hgΨ, ← mul_assoc, hΛc, mul_assoc]
  have hright : ∀ a, e * a = a → a * e = a → ∀ y,
      g (E (Ψ' (y * j a))) = g (E (Ψ' y)) * a := fun a ha ha' y => by
    refine eq_of (hg _) (by rw [← mul_assoc, hgl, mul_assoc, ha']) ?_
    rw [← hjl a ha, ← mul_assoc, hΨmul', hΨj, (hE _ _).2, hgΨ]
    conv_rhs => rw [← ha, ← mul_assoc, hΨmul, hgΨ, mul_assoc]
  have hjee : j e * j e = j e := by rw [← map_mul, hee]
  have hΨb : ∀ s, Ψ' (g' (B s) * j e) = B s * sh Λ := fun s => by
    rw [← hgr' (B s), hΨmul', hgΨ', hΨj, hΨe, ← hΛ'c, mul_assoc,
      hΛsh, hΛΛ]
  have hΨb' : ∀ s, Ψ' (j e * g' (B' s)) = sh Λ * B' s := fun s => by
    rw [← hjr e hee, hΨmul', hgΨ', hΨj, hΨe, ← mul_assoc, hΛ'c,
      hΛsh, hΛΛ]
  refine
    { mul_idem := hje.1
      idem_mul := hje.2
      map_mul_left := hleft
      map_mul_right := hright
      left_mem := fun s => ⟨by rw [← mul_assoc, hgl'], by rw [mul_assoc, hjee]⟩
      right_mem := fun s => ⟨by rw [← mul_assoc, hjee], by rw [mul_assoc, hgr']⟩
      sum_left := fun y hy hy' => ?_
      sum_right := fun y hy hy' => ?_ }
  · have hye : y * e' = y := by rw [← hy', mul_assoc, hje.1]
    have hY : Ψ' y * sh Λ = Ψ' y := by
      rw [← hΨe, ← hΨj, ← hΨmul', mul_assoc, hje.2, hy']
    refine eq_of' ?_ ?_ hy hye ?_
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [← mul_assoc, ← mul_assoc, hgl']
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => (mul_assoc _ _ _).trans
        (congrArg (_ * ·) (hjr _ (hgr _)))
    · conv_rhs => rw [← hB _ hY]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      show Ψ' (g' (B s) * j e * j (g (E (Ψ' (j e * g' (B' s) * y))))) = _
      rw [mul_assoc, ← map_mul, hgl, ← hgr' (B s), hΨmul', hΨj, hgΨ, hgΨ',
        ← hgr' (B' s), ← mul_assoc, hΨmul', hΨb', mul_assoc (sh Λ), (hE _ _).1,
        ← mul_assoc, hΛΛ, ← hΛ'c, mul_assoc, hΛsh, ← mul_assoc, hΛΛ]
  · have hye : e' * y = y := by rw [← hy, ← mul_assoc, hje.2]
    have hY : sh Λ * Ψ' y = Ψ' y := by
      rw [← hΨe, ← hΨj, ← hΨmul', hje.1, hy]
    refine eq_of' ?_ ?_ hye hy' ?_
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => (mul_assoc _ _ _).symm.trans
        (congrArg (· * _) (hjl _ (hgl _)))
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by rw [mul_assoc, mul_assoc, hgr']
    · conv_rhs => rw [← hB' _ hY]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      show Ψ' (j (g (E (Ψ' (y * (g' (B s) * j e))))) * (j e * g' (B' s))) = _
      rw [← mul_assoc (j (g _)), ← map_mul, hgr, ← hjr _ (hgr _), hΨmul', hΨj, hgΨ,
        hgΨ', ← hgl' (B s), ← mul_assoc y, ← mul_assoc y, mul_assoc (y * e'), hΨmul', hΨb,
        ← mul_assoc (Ψ' y), (hE _ _).2, hΛc, ← mul_assoc Λ, hΛΛ, ← mul_assoc, hΛ'c, hΛsh,
        ← mul_assoc, hΛΛ]

/-- The trace for an order given as a list without repetition. -/
theorem exists_isCornerTrace_of_nodup {σ : List (I ⊕ Fin L)} (hσ : σ.Nodup)
    (hred : ∀ c ∈ σ, c ∈ redColours I L) (i : I) :
    ∃ (ε : CutAlgebra (finP P lam) (redColours I L) (n + 1) →+
        CutAlgebra (finP P lam) (redColours I L) n) (m : ℕ)
      (b b' : Fin m → CutAlgebra (finP P lam) (redColours I L) (n + 1)),
      IsCornerTrace (cutAddLast (finP P lam) (redColours I L) n (Sum.inl i))
        (cutMap (finP P lam) (redColours I L) (n + 1)
          (cornerIdem (finP P lam) (n + 1) (orderLists (redColours I L) σ)))
        (cutMap (finP P lam) (redColours I L) n
          (cornerIdem (finP P lam) n (orderLists (redColours I L) σ))) ε b b' := by
  obtain ⟨ℓ, f, rfl⟩ := exists_orderList_eq hσ hred
  exact exists_isCornerTrace_cutAddLast P i

end FloerLinks.Webster.RedCut

end
