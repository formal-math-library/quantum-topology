/-
Diagrams beside the box pass through the box.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.PairBlockValue
import Canon.FoamCategories.Webster.Proofs.CupFirst.CrossingBeside

/-!
# The other strands pass through the box

In every order that keeps the ends of a box at the first place among themselves, a diagram of the
other strands has in the block of the row the value of that diagram beside the unit of the box in
its order. So it commutes with the diagrams of the box placed in front.

## Main statements

* `FloerLinks.Webster.CupFirst.val_algebraValue_restBelow`: the value of a diagram beside the
  box.
* `FloerLinks.Webster.CupFirst.algebraValue_restBelow_mul_pairBlock`: it passes through.
* `FloerLinks.Webster.CupFirst.heq_topValue`: elements above depend on the other labels alone.
-/

noncomputable section

universe u v

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.CupFirst

open Canon.Stendhal (Triple RedAlgebra redUnit isIdempotentElem_redUnit)
open FloerLinks.Webster.Stendhal (boxLabels)
open FoamCat.Webster KLR KLR.CupCap QuantumGroup RedKLR
open RedStrip (colourValue algebraValue CutBlock)
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

section Juxtaposed

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  {P : Canon.KLRParameters D k} {l : ℕ}

/-- Equal labels have the same algebras of coloured strands. -/
theorem exists_equiv_of_labels_eq {n : ℕ} {lam lam' : Fin n → I → ℕ} (e : lam' = lam) {μ : I →₀ ℕ}
    {r : RedAlgebra P lam μ} {r' : RedAlgebra P lam' μ} (hr : HEq r r') :
    ∃ O : RedAlgebra P lam' μ ≃ₐ[k] RedAlgebra P lam μ,
      (∀ s, O (Canon.KLR.e _ s) = Canon.KLR.e _ s) ∧
      (∀ a, O (Canon.KLR.x _ _ a) = Canon.KLR.x _ _ a) ∧
      (∀ a, O (Canon.KLR.tau _ _ a) = Canon.KLR.tau _ _ a) ∧
      O (redUnit P lam' μ) = redUnit P lam μ ∧ O r' = r := by
  subst e
  exact ⟨AlgEquiv.refl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, (eq_of_heq hr).symm⟩

variable {Lam : Fin (l + 2) → I → ℕ} {μ g : I →₀ ℕ} {π : Equiv.Perm (Fin (l + 2))}
  {π₂ : Equiv.Perm (Fin 2)}
  (hπ : ∀ c : Fin 2, π (Fin.castLE (Nat.le_add_left 2 l) c) =
    Fin.castLE (Nat.le_add_left 2 l) (π₂ c))
  (hrest : ∀ m : Fin (l + 2), 2 ≤ (m : ℕ) → π m = m)
  (O : RedAlgebra P (boxLabels (Lam ∘ ⇑π⁻¹) (0 : Fin (l + 1))) g ≃ₐ[k]
    RedAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g)
  (he : ∀ s, O (Canon.KLR.e _ s) =
    Canon.KLR.e _ (Canon.KLR.seqMap (orderColour I π₂) (mapDomain_redContent g π₂) s))
  (O' : RedAlgebra P ((Lam ∘ ⇑π⁻¹) ∘ gapSkip (0 : Fin (l + 1))) μ ≃ₐ[k]
    RedAlgebra P (Lam ∘ gapSkip (0 : Fin (l + 1))) μ)
  (he' : ∀ s, O' (Canon.KLR.e _ s) = Canon.KLR.e _ s)
  (hx' : ∀ a, O' (Canon.KLR.x _ _ a) = Canon.KLR.x _ _ a)
  (ht' : ∀ a, O' (Canon.KLR.tau _ _ a) = Canon.KLR.tau _ _ a)

include hπ hrest he he' hx' ht' in
/-- The change of order keeps diagrams beside the box. -/
theorem orderIso_boxJoin_one
    (y : RedAlgebra P ((Lam ∘ ⇑π⁻¹) ∘ gapSkip (0 : Fin (l + 1))) μ) :
    orderIso P Lam (μ + g) π (boxJoin 0 (Lam ∘ ⇑π⁻¹) P μ g (1 ⊗ₜ y)) =
      boxJoin 0 Lam P μ g (1 ⊗ₜ O' y) := by
  have hee : ∀ s t, orderIso P Lam (μ + g) π (boxJoin 0 (Lam ∘ ⇑π⁻¹) P μ g
        (Canon.KLR.e _ s ⊗ₜ Canon.KLR.e _ t)) =
      boxJoin 0 Lam P μ g (O (Canon.KLR.e _ s) ⊗ₜ O' (Canon.KLR.e _ t)) := by
    intro s t
    rw [he, he', boxJoin_tmul, boxJoin_tmul, embedIso_e, embedIso_e, embedIso_e, embedIso_e,
      Canon.KLR.juxtapose_e, Canon.KLR.juxtapose_e, Canon.KLR.weightCast_e,
      Canon.KLR.weightCast_e, orderIso_e]
    refine congrArg _ (Canon.KLR.Seq.ext ?_)
    show (s.1.map _ ++ t.1.map _).map _ = (s.1.map _).map _ ++ _
    rw [List.map_append, List.map_map, List.map_map, List.map_map]
    exact congrArg₂ (· ++ ·) (List.map_congr_left fun c _ => orderColour_boxColour hπ c)
      (List.map_congr_left fun c _ => orderColour_restColour hrest c)
  have he1 : ∀ t, orderIso P Lam (μ + g) π (boxJoin 0 (Lam ∘ ⇑π⁻¹) P μ g
        (1 ⊗ₜ Canon.KLR.e _ t)) =
      boxJoin 0 Lam P μ g (1 ⊗ₜ O' (Canon.KLR.e _ t)) := by
    intro t
    rw [← map_one O,
      ← Canon.KLR.sum_e (Canon.Stendhal.extParams P (boxLabels (Lam ∘ ⇑π⁻¹) (0 : Fin (l + 1))))]
    simp only [map_sum, TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun s _ => hee s t
  have h1 : orderIso P Lam (μ + g) π (boxJoin 0 (Lam ∘ ⇑π⁻¹) P μ g (1 ⊗ₜ 1)) =
      boxJoin 0 Lam P μ g (1 ⊗ₜ O' 1) := by
    rw [← Canon.KLR.sum_e (Canon.Stendhal.extParams P ((Lam ∘ ⇑π⁻¹) ∘ gapSkip (0 : Fin (l + 1))))]
    simp only [map_sum, TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun t _ => he1 t
  induction y using Canon.KLR.induction with
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, map_smul, map_smul, h1,
      map_smul O', TensorProduct.tmul_smul, map_smul]
  | e t => exact he1 t
  | x p =>
    rw [← mul_one (Canon.KLR.x _ _ p), map_mul O', hx', boxJoin_mul_x, boxJoin_mul_x, map_mul,
      orderIso_x, h1]
  | tau p =>
    rw [← mul_one (Canon.KLR.tau _ _ p), map_mul O', ht', boxJoin_mul_tau, boxJoin_mul_tau, map_mul,
      orderIso_tau, h1]
  | add a b ha hb =>
    rw [TensorProduct.tmul_add, map_add, map_add, ha, hb, map_add O', TensorProduct.tmul_add,
      map_add]
  | mul a b ha hb =>
    rw [← mul_one (1 : RedAlgebra P (boxLabels (Lam ∘ ⇑π⁻¹) (0 : Fin (l + 1))) g),
      boxJoin_mul_tmul, map_mul, ha, hb, ← boxJoin_mul_tmul, one_mul, map_mul O']

end Juxtaposed

variable {I : Type u} [Fintype I] {k : Type v} [Field k] {C : CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsParameterPolynomials C Q)] {w : List I} {l : ℕ}

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The value of a diagram beside the box, in an order that keeps the box. -/
theorem val_algebraValue_restBelow (hQ : IsParameterPolynomials C Q)
    (Lam : Fin (l + 2) → I → ℕ) {Lam' : Fin (l + 2) → I → ℕ} {μ g : I →₀ ℕ} {ν : Multiset I}
    {π : Equiv.Perm (Fin (l + 2))} {π₂ : Equiv.Perm (Fin 2)}
    (hπ : ∀ c : Fin 2, π (Fin.castLE (Nat.le_add_left 2 l) c) =
      Fin.castLE (Nat.le_add_left 2 l) (π₂ c))
    (hrest : ∀ m : Fin (l + 2), 2 ≤ (m : ℕ) → π m = m)
    (h : Lam' = Lam ∘ ⇑π⁻¹)
    (hν : Finsupp.toMultiset μ = ν)
    (hg : Finsupp.toMultiset g = capContent C w Lam' (0 : Fin (l + 1)))
    (hμg : Finsupp.toMultiset (μ + g) = ν + capContent C w Lam' (0 : Fin (l + 1)))
    (r : RedAlgebra hQ.toOther (Lam ∘ gapSkip (0 : Fin (l + 1))) μ)
    (r' : RedAlgebra hQ.toOther (Lam' ∘ gapSkip (0 : Fin (l + 1))) μ) (hr : HEq r r') :
    (algebraValue hQ Lam hμg π h (restBelow C Q w Lam' hν hg hQ r')).val =
      colourValue hQ.toOther Lam (μ + g) (boxJoin 0 Lam hQ.toOther μ g
        ((∑ z : Triple g 2, Canon.KLR.e _ (orderSeq g π₂ z)) ⊗ₜ
          (redUnit hQ.toOther (Lam ∘ gapSkip (0 : Fin (l + 1))) μ * r *
            redUnit hQ.toOther (Lam ∘ gapSkip (0 : Fin (l + 1))) μ))) := by
  subst h
  have h₂ : boxLabels (Lam ∘ ⇑π⁻¹) (0 : Fin (l + 1)) = boxLabels Lam 0 ∘ ⇑π₂⁻¹ := by
    have hinv : ∀ c : Fin 2, π⁻¹ (Fin.castLE (Nat.le_add_left 2 l) c) =
        Fin.castLE (Nat.le_add_left 2 l) (π₂⁻¹ c) := fun c =>
      Equiv.Perm.inv_eq_iff_eq.2 (by rw [hπ, Equiv.Perm.coe_inv, Equiv.apply_symm_apply])
    have hb : ∀ (L : Fin (l + 2) → I → ℕ) (c : Fin 2),
        boxLabels L (0 : Fin (l + 1)) c = L (Fin.castLE (Nat.le_add_left 2 l) c) := fun L c => by
      fin_cases c <;> rfl
    funext c
    rw [Function.comp_apply, hb, hb, Function.comp_apply, hinv]
  have h₃ : (Lam ∘ ⇑π⁻¹) ∘ gapSkip (0 : Fin (l + 1)) = Lam ∘ gapSkip (0 : Fin (l + 1)) :=
    funext fun c => congrArg Lam (Equiv.Perm.inv_eq_iff_eq.2
      (hrest _ (by
      rw [gapSkip_val]
      split_ifs with hc
      · exact absurd hc (Nat.not_lt_zero _)
      · omega)).symm)
  obtain ⟨O, he, hx, ht, -⟩ := exists_orderEquiv_algebraValue hQ (boxLabels Lam 0) hg π₂ h₂
  obtain ⟨O', he', hx', ht', hu, hrr⟩ := exists_equiv_of_labels_eq (P := hQ.toOther) h₃ hr
  set u := redUnit hQ.toOther (boxLabels (Lam ∘ ⇑π⁻¹) (0 : Fin (l + 1))) g with hu_def
  set u' := redUnit hQ.toOther ((Lam ∘ ⇑π⁻¹) ∘ gapSkip (0 : Fin (l + 1))) μ with hu'_def
  have huu : u * u = u := (isIdempotentElem_redUnit _ _ _).eq
  have huu' : u' * u' = u' := (isIdempotentElem_redUnit _ _ _).eq
  set X := boxJoin 0 (Lam ∘ ⇑π⁻¹) hQ.toOther μ g (u ⊗ₜ (u' * r' * u')) with hX
  have hXX : redUnit hQ.toOther (Lam ∘ ⇑π⁻¹) _ * X * redUnit hQ.toOther (Lam ∘ ⇑π⁻¹) _ = X := by
    obtain ⟨hl, hr₂⟩ := redUnit_boxJoin_redUnit (P := hQ.toOther) (Lam := Lam ∘ ⇑π⁻¹)
      (μ' := μ) (g' := g) (j := (0 : Fin (l + 1))) rfl
    have hJ : boxJoin 0 (Lam ∘ ⇑π⁻¹) hQ.toOther μ g (u ⊗ₜ u') * X = X ∧
        X * boxJoin 0 (Lam ∘ ⇑π⁻¹) hQ.toOther μ g (u ⊗ₜ u') = X := by
      constructor <;> rw [hX, ← boxJoin_mul_tmul, huu]
      · rw [← mul_assoc, ← mul_assoc, huu']
      · rw [mul_assoc _ u' u', huu']
    calc _ = redUnit hQ.toOther (Lam ∘ ⇑π⁻¹) _ *
          (boxJoin 0 (Lam ∘ ⇑π⁻¹) hQ.toOther μ g (u ⊗ₜ u') * X *
            boxJoin 0 (Lam ∘ ⇑π⁻¹) hQ.toOther μ g (u ⊗ₜ u')) *
          redUnit hQ.toOther (Lam ∘ ⇑π⁻¹) _ := by rw [hJ.1, hJ.2]
      _ = X := by
        rw [← mul_assoc, ← mul_assoc, mul_assoc _ _ (redUnit _ _ _), hl, hr₂, hJ.1, hJ.2]
  rw [restBelow_eq, belowValue, LinearMap.comp_apply, AlgHom.toLinearMap_apply, toBelow_apply]
  have key := val_algebraValue_cornerValue hQ Lam hμg π (x := X)
    (r := StendhalAlgebra.ofOther hQ (Lam ∘ ⇑π⁻¹) hμg (cornerValue hQ.toOther (Lam ∘ ⇑π⁻¹) _ X))
    (DFunLike.congr_fun (StendhalAlgebra.toOther_comp_ofOther hQ hμg) _).symm
  rw [key, hXX]
  refine congrArg _ ?_
  have hfix : u' * (u' * r' * u') = u' * r' * u' := by rw [← mul_assoc, ← mul_assoc, huu']
  rw [hX, ← mul_one u, ← hfix, boxJoin_mul_tmul, map_mul,
    orderIso_boxJoin hπ hrest O he hx ht u, orderIso_boxJoin_one hπ hrest O he O' he' hx' ht',
    ← boxJoin_mul_tmul, mul_one, map_mul O', map_mul O', hu, hrr, hu_def, redUnit, map_sum]
  simp only [he]
  rw [← mul_assoc, ← mul_assoc, (isIdempotentElem_redUnit _ _ μ).eq]
  rfl

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- **Diagrams beside the box pass through it in every order.** -/
theorem algebraValue_restBelow_mul_pairBlock (hQ : IsParameterPolynomials C Q)
    (Lam : Fin (l + 2) → I → ℕ) {Lam' : Fin (l + 2) → I → ℕ} {μ g : I →₀ ℕ} {ν : Multiset I}
    {π : Equiv.Perm (Fin (l + 2))} {π₂ : Equiv.Perm (Fin 2)}
    (hπ : ∀ c : Fin 2, π (Fin.castLE (Nat.le_add_left 2 l) c) =
      Fin.castLE (Nat.le_add_left 2 l) (π₂ c))
    (hrest : ∀ m : Fin (l + 2), 2 ≤ (m : ℕ) → π m = m)
    (h : Lam' = Lam ∘ ⇑π⁻¹)
    (hν : Finsupp.toMultiset μ = ν)
    (hg₁ : Finsupp.toMultiset g = capContent C w Lam (0 : Fin (l + 1)))
    (hg : Finsupp.toMultiset g = capContent C w Lam' (0 : Fin (l + 1)))
    (hμg₁ : Finsupp.toMultiset (μ + g) = ν + capContent C w Lam (0 : Fin (l + 1)))
    (hμg : Finsupp.toMultiset (μ + g) = ν + capContent C w Lam' (0 : Fin (l + 1)))
    (r : RedAlgebra hQ.toOther (Lam ∘ gapSkip (0 : Fin (l + 1))) μ)
    (r' : RedAlgebra hQ.toOther (Lam' ∘ gapSkip (0 : Fin (l + 1))) μ) (hr : HEq r r')
    (z : CutBlock hQ.toOther (boxLabels Lam (0 : Fin (l + 1))) g)
    (hz : RedStrip.blockUnit hQ.toOther (boxLabels Lam (0 : Fin (l + 1))) g 1 * z = z)
    (hz' : z * RedStrip.blockUnit hQ.toOther (boxLabels Lam (0 : Fin (l + 1))) g π₂ = z) :
    (algebraValue hQ Lam hμg₁ 1 rfl (restBelow C Q w Lam hν hg₁ hQ r)).val *
        pairBlock hQ.toOther Lam μ g z =
      pairBlock hQ.toOther Lam μ g z *
        (algebraValue hQ Lam hμg π h (restBelow C Q w Lam' hν hg hQ r')).val := by
  obtain ⟨a, rfl⟩ := colourValue_surjective z
  rw [val_algebraValue_restBelow hQ Lam hπ hrest h hν hg hμg r r' hr]
  refine (congrArg (· * _) (val_algebraValue_restBelow (π := 1) (π₂ := 1) hQ Lam (Lam' := Lam)
    (fun _ => rfl) (fun _ _ => rfl) rfl hν hg₁ hμg₁ r r HEq.rfl)).trans ?_
  rw [pairBlock_colourValue, boxRowHom_apply]
  simp only [← map_mul, Algebra.TensorProduct.tmul_mul_tmul]
  set u' := redUnit hQ.toOther (Lam ∘ gapSkip (0 : Fin (l + 1))) μ
  have huu' : u' * u' = u' := (isIdempotentElem_redUnit _ _ _).eq
  rw [mul_assoc (u' * r), huu', ← mul_assoc u', ← mul_assoc u', huu']
  -- both sides are the value of the box beside one diagram of the other strands
  have hfix : u' * (u' * r * u') = u' * r * u' := by rw [← mul_assoc, ← mul_assoc, huu']
  have key : ∀ b, colourValue hQ.toOther Lam (μ + g)
      (boxJoin 0 Lam hQ.toOther μ g (b ⊗ₜ (u' * r * u'))) =
      pairBlock hQ.toOther Lam μ g (colourValue hQ.toOther (boxLabels Lam (0 : Fin (l + 1))) g b) *
        colourValue hQ.toOther Lam (μ + g) (boxJoin 0 Lam hQ.toOther μ g (1 ⊗ₜ (u' * r * u'))) :=
    fun b => by
      rw [pairBlock_colourValue, boxRowHom_apply, ← map_mul, ← boxJoin_mul_tmul, mul_one, hfix]
  rw [key, key (a * _), map_mul, map_mul (colourValue hQ.toOther _ g) a]
  refine congrArg₂ (fun x y => pairBlock hQ.toOther Lam μ g x * y) ?_ rfl
  rw [map_sum, map_sum, ← RedStrip.blockUnit_eq_sum, ← RedStrip.blockUnit_eq_sum, hz, hz']

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Elements above agree along equal labels of the other strands. -/
theorem heq_topValue (hQ : IsParameterPolynomials C Q)
    {Lam Lam' : Fin (l + 2) → I → ℕ}
    (h₃ : Lam ∘ gapSkip (0 : Fin (l + 1)) = Lam' ∘ gapSkip (0 : Fin (l + 1)))
    {μ : I →₀ ℕ} {ν : Multiset I} (hν : Finsupp.toMultiset μ = ν)
    (r : RedAlgebra hQ.toOther (Lam ∘ gapSkip (0 : Fin (l + 1))) μ)
    (r' : RedAlgebra hQ.toOther (Lam' ∘ gapSkip (0 : Fin (l + 1))) μ) (hr : HEq r r') :
    HEq (topValue Q Lam hν hQ r) (topValue Q Lam' hν hQ r') := by
  unfold topValue
  revert r r'
  generalize Lam ∘ gapSkip (0 : Fin (l + 1)) = L at h₃ ⊢
  subst h₃
  intro r r' hr
  rw [eq_of_heq hr]

end FloerLinks.Webster.CupFirst

end

