/-
The bracket of a rotational Gauss code as the evaluation of a swept picture of the diagram
turned over.
-/
import Canon.Bridge.Proofs.Hennings.HalfTurns
import Canon.Bridge.Proofs.Hennings.SweepValue
import Canon.Other.Proofs.Lemmas.HopfAlgebra.RMatrixSlide

/-!
# The bracket as the evaluation of a sweep

Turn a diagram over about a vertical axis and reverse all its components. The beads of the
calculus of the reverse structure `(R₂₁⁻¹, v⁻¹)`, read through the antipode, are then the beads
of the Hennings algorithm, up to powers of the balancing element that telescope along every
component.

## Main results

* `Hennings.prod_telescope`: the telescoping product.
* `Hennings.exists_sliced_eq_bracket`: the evaluation of the sweep is the bracket.
-/

noncomputable section

open scoped TensorProduct
open HopfAlgebra Canon Canon.BeadCalculus Canon.BeadCalculus.Sweep

namespace Hennings

/-- A product of conjugates by consecutive powers telescopes. -/
theorem prod_telescope {H : Type*} [Monoid H] (G : Hˣ) :
    ∀ {N : ℕ} (a : Fin (N + 1) → ℤ) (z y : Fin N → H),
      (∀ q, y q = ↑(G ^ (-a q.succ)) * z q * ↑(G ^ a q.castSucc)) →
        ((List.finRange N).reverse.map y).prod =
          ↑(G ^ (-a (Fin.last N))) * ((List.finRange N).reverse.map z).prod * ↑(G ^ a 0)
  | 0, a, _, _, _ => by
    rw [show a (Fin.last 0) = a 0 from rfl, List.finRange_zero]
    simp
  | N + 1, a, z, y, h => by
    have ih := prod_telescope G (fun q => a q.castSucc) (fun q => z q.castSucc)
      (fun q => y q.castSucc) fun q => by
        rw [h q.castSucc, Fin.succ_castSucc]
    rw [List.finRange_succ_last]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.map_cons, List.prod_cons, ← List.map_reverse, List.map_map]
    simp only [Function.comp_def] at ih ⊢
    rw [ih, h (Fin.last N), Fin.succ_last, Fin.castSucc_zero]
    simp only [mul_assoc]
    congr 2
    rw [← mul_assoc ((G ^ a (Fin.last N).castSucc : Hˣ) : H), ← Units.val_mul, ← zpow_add,
      add_neg_cancel, zpow_zero, Units.val_one, one_mul]

/-- Beads that are `1` can be left out of a product. -/
theorem prod_map_eq_prod_filterMap {H α β : Type*} [Monoid H] (F : α → Option β) (b : β → H)
    (z : α → H) (hz : ∀ q, z q = (F q).elim 1 b) :
    ∀ l : List α, (l.map z).prod = ((l.filterMap F).map b).prod
  | [] => rfl
  | q :: l => by
    rw [List.map_cons, List.prod_cons, prod_map_eq_prod_filterMap F b z hz l, hz q]
    cases hq : F q <;> simp [hq]

variable {n m : ℕ} {N : Fin n → ℕ}

/-- The passages of the `i`-th curve through the crossings, against its direction, with over and
under exchanged. -/
def passages (P : Picture N (Fin m)) (i : Fin n) : List (Fin m × Bool) :=
  (List.finRange (N i)).filterMap fun q => (P.kind ⟨i, q.rev⟩).map fun co => (co.1, !co.2)

section Runs

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The antipode reverses the order of a run. -/
theorem antipode_runProd (g : Ev N → H) (a : Ev N) :
    ∀ j, antipode k (runProd g a j) =
      ((List.range j).map fun l => antipode k (g (succEv^[l + 1] a))).prod
  | 0 => by simp [runProd, antipode_one]
  | j + 1 => by
    rw [runProd, antipode_mul_antidistrib, antipode_runProd g a j, List.range_succ]
    simp

/-- The antipode of a full run, in the direction against the curve. -/
theorem antipode_runProd_full (g : Ev N → H) (i : Fin n) (hi : 0 < N i) :
    antipode k (runProd g ⟨i, ⟨N i - 1, by omega⟩⟩ (N i)) =
      ((List.finRange (N i)).reverse.map fun q => antipode k (g ⟨i, q.rev⟩)).prod := by
  rw [antipode_runProd, List.finRange_reverse, List.map_map]
  congr 1
  refine List.ext_getElem (by simp) fun l h1 h2 => ?_
  have hl : l < N i := by simpa using h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Function.comp_apply,
    Fin.rev_rev]
  congr 2
  rw [iterate_succEv]
  refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
  show (N i - 1 + (l + 1)) % N i = l
  rw [show N i - 1 + (l + 1) = l + N i by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hl]

end Runs

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}

/-- What one crossing event gives after the antipode. -/
theorem antipode_leg_eq {G : Hˣ} (hG : Hopf.IsPivotalElem k (G : H)) (h : ℤ) (x : H) :
    antipode k (BeadState.leg (k := k) (decide (h % 2 = 1)) x) =
      ↑(G ^ (-(h / 2))) * antipodePow k G (h + 1) x * ↑(G ^ (h / 2)) := by
  rw [← antipodePow_antipode hG, antipodePow]
  rcases Int.emod_two_eq_zero_or_one h with h0 | h1
  · simp only [h0, BeadState.leg]
    simp [mul_assoc, ← Units.val_mul]
  · simp only [h1, BeadState.leg]
    simp [mul_assoc, ← Units.val_mul]

/-- The turn of an extremum gives a power of the balancing element. -/
theorem antipode_turnValue {G : Hˣ} (hG : Hopf.IsPivotalElem k (G : H))
    (hv : Canon.IsRibbonElement R v) (hg : balancedElement hv = (G : H)) {t : ℤ}
    (ht : t = 1 ∨ t = -1 ∨ t = 0) : antipode k (turnValue hv t) = ↑(G ^ (-t)) := by
  have hS : antipode k (G : H) = ↑G⁻¹ := by simpa using antipode_zpow hG 1
  have hS' : antipode k ((G⁻¹ : Hˣ) : H) = ↑G := by simpa using antipode_zpow hG (-1)
  rcases ht with rfl | rfl | rfl <;> simp [turnValue, hg, hS, hS', antipode_one]

/-- A trace law moves powers of a pivotal unit past the antipode of an element. -/
theorem apply_antipode_mul_zpow {G : Hˣ} (hG : Hopf.IsPivotalElem k (G : H)) {lam : H →ₗ[k] k}
    (hχ : Canon.IsAdInvariant (lam ∘ₗ antipode k)) (j : ℤ) (y : H) :
    lam (antipode k y * ↑(G ^ j)) = lam (↑(G ^ j) * antipode k y) := by
  have h := hχ.mul_comm ((G ^ (-j) : Hˣ) : H) y
  simpa only [LinearMap.comp_apply, antipode_mul_antidistrib, antipode_zpow hG, neg_neg] using h

variable {ι : Type*} [Fintype ι]

/-- The evaluation, with the reverse structure and `λ ∘ S`, of the sweep of the picture of a
diagram turned over and reversed is the bracket of the code of the diagram: `a i` counts the full
turns of the tangent before and after every event, `ho` and `hu` the half-turns at the
crossings. -/
theorem exists_sliced_eq_bracket {G : Hˣ} (hG : Hopf.IsPivotalElem k (G : H))
    (hv : Canon.IsRibbonElement R v) (hg : balancedElement hv = (G : H)) (lam : H →ₗ[k] k)
    (hχ : Canon.IsAdInvariant (lam ∘ₗ antipode k)) (s t : ι → H)
    (hR : R = ∑ j, s j ⊗ₜ[k] t j) (pos : Fin m → Bool) (W : Fin n → ℤ)
    (code : Fin n → List (Fin m × Bool × ℤ)) (ho hu : Fin m → ℤ)
    (hcode : ∀ i, ∀ p ∈ code i, p.2.2 = if p.2.1 then ho p.1 else hu p.1)
    {P : Picture N (Fin m)} {w : List (SlicedTangle.Slice (Fin n) (SlicedTangle.NoCoupon (Fin n)))}
    (hP : Steps P w [] Finset.univ Finset.univ) (hN : ∀ i, 0 < N i)
    (hpass : ∀ i, passages P i = (code i).map fun p => (p.1, p.2.1))
    (honce : ∀ (c : Fin m) (o : Bool),
      ((List.finRange n).flatMap fun i => (code i).map fun p => (p.1, p.2.1)).countP
        (fun p => decide (p = (c, o))) = 1)
    (ho' hu' : Fin m → ℤ)
    (hdiff : ∀ c, hu c + (if pos c then 1 else 0) - ho c =
      hu' c + (if P.leftOver c then 1 else 0) - ho' c)
    (a : ∀ i, Fin (N i + 1) → ℤ) (hW : ∀ i, a i (Fin.last (N i)) = a i 0 + W i)
    (hcross : ∀ i q c o, P.kind ⟨i, Fin.rev q⟩ = some (c, o) →
      P.up ⟨i, q.rev⟩ = decide ((if o then hu' c else ho' c) % 2 = 1) ∧
        a i q.castSucc = (if o then hu' c else ho' c) / 2 ∧ a i q.succ = a i q.castSucc)
    (hturn : ∀ i q, P.kind ⟨i, Fin.rev q⟩ = none →
      (P.turn ⟨i, q.rev⟩ = 1 ∨ P.turn ⟨i, q.rev⟩ = -1 ∨ P.turn ⟨i, q.rev⟩ = 0) ∧
        a i q.succ = a i q.castSucc + P.turn ⟨i, q.rev⟩) :
    ∃ d : SlicedTangle (Fin n) (SlicedTangle.NoCoupon (Fin n)) [] [], d.slices = w ∧
      adInvariantEvaluation hv.reverse (lam ∘ₗ antipode k) hχ d =
        bracket lam G s t pos W code := by
  classical
  obtain ⟨d, hd, hval⟩ := hP.exists_sliced hv.reverse hχ hN
  refine ⟨d, hd, hval.trans ?_⟩
  set z : Fin n → H := fun i => ((G ^ (1 - W i) : Hˣ) : H)
  set cd : Fin n → List (Fin m × Bool) := fun i => (code i).map fun p => (p.1, p.2.1)
  let T : (Fin m → H × H) → Fin m → H × H := fun f c =>
    (antipodePow k G (ho' c + 1) (f c).1, antipodePow k G (hu' c + 1) (f c).2)
  have hgr : balancedElement hv.reverse = (G : H) := by
    rw [IsRibbonElement.balancedElement_reverse hv, hg]
  have step : ∀ f : Fin m → H × H, ∏ i, curveValue
      ((lam ∘ₗ antipode k) ∘ₗ LinearMap.mulLeft k (antipode k (balancedElement hv.reverse)))
      (P.value hv.reverse f) i = codeValue lam z cd (T f) := by
    intro f
    refine Finset.prod_congr rfl fun i _ => ?_
    let y : Fin (N i) → H := fun q => antipode k (P.value hv.reverse f ⟨i, q.rev⟩)
    let b : Fin m × Bool → H := fun p => if p.2 then (T f p.1).1 else (T f p.1).2
    let F : Fin (N i) → Option (Fin m × Bool) := fun q =>
      (P.kind ⟨i, q.rev⟩).map fun co => (co.1, !co.2)
    have hy : ∀ q, y q = ↑(G ^ (-a i q.succ)) * (F q).elim 1 b * ↑(G ^ a i q.castSucc) := by
      intro q
      simp only [y, Picture.value, F]
      cases hk : P.kind ⟨i, q.rev⟩ with
      | none =>
        obtain ⟨ht, he⟩ := hturn i q hk
        simp only [Option.map_none, Option.elim_none, mul_one]
        rw [antipode_turnValue hG hv.reverse hgr ht, ← Units.val_mul, ← zpow_add, he]
        congr 2
        ring
      | some co =>
        obtain ⟨c, o⟩ := co
        obtain ⟨hu'', h1, h2⟩ := hcross i q c o hk
        simp only [Option.map_some, Option.elim_some, b, T, h2, h1, hu'']
        cases o <;> simp [antipode_leg_eq hG]
    set Z := ((List.finRange (N i)).reverse.map fun q => (F q).elim 1 b).prod with hZ
    have hw : antipode k (runProd (P.value hv.reverse f) ⟨i, ⟨N i - 1, by have := hN i; omega⟩⟩
        (N i)) = ↑(G ^ (-a i (Fin.last (N i)))) * Z * ↑(G ^ a i 0) := by
      rw [antipode_runProd_full _ i (hN i)]
      exact prod_telescope G (a i) _ y hy
    have hZ' : Z = ((cd i).reverse.map b).prod := by
      rw [hZ, prod_map_eq_prod_filterMap F b _ (fun _ => rfl), List.filterMap_reverse]
      congr 3
      exact hpass i
    rw [curveValue, dif_pos (hN i)]
    set w' := runProd (P.value hv.reverse f) ⟨i, ⟨N i - 1, by have := hN i; omega⟩⟩ (N i)
    have hZS : Z = ↑(G ^ a i (Fin.last (N i))) * antipode k w' * ↑(G ^ (-a i 0)) := by
      rw [hw]
      simp [mul_assoc, ← Units.val_mul]
    have hS : antipode k (antipode k (G : H)) = (G : H) := by
      rw [hG.antipode_antipode, mul_assoc, hG.mul_antipode_cancel, mul_one]
    have hZS' : Z = antipode k (↑(G ^ a i 0) * w' * ↑(G ^ (-a i (Fin.last (N i))))) := by
      rw [hZS, antipode_mul_antidistrib, antipode_mul_antidistrib, antipode_zpow hG,
        antipode_zpow hG, neg_neg, mul_assoc]
    show lam (antipode k (antipode k (balancedElement hv.reverse) * w')) = lam (z i * _)
    rw [← hZ', antipode_mul_antidistrib, hgr, hS, hw]
    calc lam (↑(G ^ (-a i (Fin.last (N i)))) * Z * ↑(G ^ a i 0) * ↑G)
        = lam (antipode k (↑(G ^ a i 0) * w' * ↑(G ^ (-a i (Fin.last (N i)))) *
            ↑(G ^ a i (Fin.last (N i)))) * ↑(G ^ (a i 0 + 1))) := by
          congr 1
          rw [antipode_mul_antidistrib _ ((G ^ a i (Fin.last (N i)) : Hˣ) : H), antipode_zpow hG,
            ← hZS', zpow_add_one, Units.val_mul]
          simp only [mul_assoc]
      _ = _ := by
          rw [apply_antipode_mul_zpow hG hχ, antipode_mul_antidistrib, antipode_zpow hG, ← hZS',
            ← mul_assoc, ← Units.val_mul, ← zpow_add]
          congr 4
          rw [hW i]
          ring
  rw [Finset.sum_congr rfl fun f _ => step f, bracket_eq_sum_codeValue hG lam s t pos W code ho hu
    hcode]
  let g : Fin m → ι ⊕ H × H → H × H := fun c =>
    Sum.elim (fun j => (antipodePow k G (ho c) (t j),
        antipodePow k G (hu c + if pos c then 1 else 0) (s j)))
      fun e => (antipodePow k G (ho' c + 1) e.1, antipodePow k G (hu' c + 1) e.2)
  let T₁ : Fin m → Finset (ι ⊕ H × H) := fun _ => Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let T₂ : Fin m → Finset (ι ⊕ H × H) := fun c =>
    (crossingLegs hv.reverse (P.leftOver c)).map ⟨Sum.inr, Sum.inr_injective⟩
  have key := sum_piFinset_eq_of_tensor (C := Fin m) (κ := ι ⊕ H × H) (codeValue lam z cd)
    (fun c f => exists_linearMap_codeValue lam z cd c (honce c) f) g T₁ T₂ fun c => by
      simp only [T₁, T₂, Finset.sum_map, Function.Embedding.coeFn_mk, g, Sum.elim_inl,
        Sum.elim_inr]
      calc _ = turnTensor G R (ho c) (hu c + if pos c then 1 else 0) := by
            simp [turnTensor, hR, Canon.tensorFlip]
        _ = turnTensor G R (ho' c + 1) (hu' c + 1 + if P.leftOver c then 1 else 0) :=
            turnTensor_eq_of_sub_eq hG hv.isUniversalRMatrix (by linarith [hdiff c])
        _ = _ := by
            rw [← map_antipodePowLin_crossingElement_reverse hG hv, crossingElement_eq_sum]
            simp [map_sum]
  have e₁ : ∑ f : Fin m → ι, codeValue lam z cd (fun c => g c (Sum.inl (f c))) =
      ∑ f ∈ Fintype.piFinset T₁, codeValue lam z cd fun c => g c (f c) := by
    refine Finset.sum_nbij (fun f c => Sum.inl (f c)) (fun f _ => by simp [T₁])
      (fun f _ f' _ e => funext fun c => Sum.inl_injective (congrFun e c)) (fun f hf => ?_)
      fun f _ => rfl
    simp only [Finset.mem_coe, Fintype.mem_piFinset, T₁, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hf
    choose j hj using hf
    exact ⟨j, by simp, funext hj⟩
  have e₂ : ∑ f ∈ Fintype.piFinset (fun c => crossingLegs hv.reverse (P.leftOver c)),
        codeValue lam z cd (T f) =
      ∑ f ∈ Fintype.piFinset T₂, codeValue lam z cd fun c => g c (f c) := by
    refine Finset.sum_nbij (fun f c => Sum.inr (f c))
      (fun f hf => by simpa [T₂] using hf)
      (fun f _ f' _ e => funext fun c => Sum.inr_injective (congrFun e c)) (fun f hf => ?_)
      fun f _ => rfl
    simp only [Finset.mem_coe, Fintype.mem_piFinset, T₂, Finset.mem_map,
      Function.Embedding.coeFn_mk] at hf
    choose j hj hj' using hf
    exact ⟨j, by simpa using hj, funext hj'⟩
  exact e₂.trans (key.symm.trans e₁.symm)

end Hennings

end
