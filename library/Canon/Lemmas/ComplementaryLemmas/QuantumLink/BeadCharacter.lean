import Canon.Hadic.UniversalInvariant
import Canon.Lemmas.ComplementaryLemmas.QuantumLink.Character
import Canon.Lemmas.Hadic.SlotElement
import Canon.Lemmas.Links3.Hopf.BeadProduct

/-!
# Products of beads seen by characters

Characters of a topological Hopf algebra, one for each strand, turn a product of beads into a
product of numbers: each crossing contributes the value of the characters of its two strands on the
universal R-matrix or on its inverse.
-/

open PowerSeries TensorProduct Hadic Diagram.Sliced

namespace ComplementaryLemmas.QuantumLink

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The product of characters, one for each factor of a tensor power. -/
noncomputable def powerCharacter {n : ℕ} (χ : Fin n → A →ₐ[k⟦X⟧] k⟦X⟧) :
    (⨂[k⟦X⟧] _ : Fin n, A) →ₐ[k⟦X⟧] k⟦X⟧ :=
  PiTensorProduct.liftAlgHom ((MultilinearMap.mkPiAlgebra k⟦X⟧ (Fin n) k⟦X⟧).compLinearMap
    fun i => (χ i).toLinearMap) (by simp) (by simp [Finset.prod_mul_distrib])

theorem powerCharacter_tprod {n : ℕ} (χ : Fin n → A →ₐ[k⟦X⟧] k⟦X⟧) (x : Fin n → A) :
    powerCharacter χ (PiTensorProduct.tprod k⟦X⟧ x) = ∏ i, χ i (x i) := by
  simp [powerCharacter, PiTensorProduct.liftAlgHom]

theorem powerCharacter_single {n : ℕ} (χ : Fin n → A →ₐ[k⟦X⟧] k⟦X⟧) (i : Fin n) (x : A) :
    powerCharacter χ (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) i x) = χ i x := by
  rw [PiTensorProduct.singleAlgHom_apply, powerCharacter_tprod, Finset.prod_eq_single i]
  · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
  · intro j _ hj
    rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj, map_one]
  · simp

/-- The linear form `χ₁ ⊗̂ ⋯ ⊗̂ χₙ` on a completed tensor power is an algebra map. -/
theorem completedPowerForm_eq_completionLift {n : ℕ} (χ : Fin n → A →ₐ[k⟦X⟧] k⟦X⟧) :
    completedPowerForm k (fun i => (χ i).toLinearMap) =
      (completionLift k (powerCharacter χ)).toLinearMap :=
  completion_linearMap_ext k fun x => by
    rw [completedPowerForm, completionLinearLift_toCompletion, AlgHom.toLinearMap_apply,
      completionLift_toCompletion]
    refine LinearMap.congr_fun (PiTensorProduct.ext (MultilinearMap.ext fun y => ?_) :
      _ = (powerCharacter χ).toLinearMap) x
    simp [powerCharacter_tprod]

/-- Whether the antipode is applied to a bead. -/
def isAnti : Bead → Bool
  | Sum.inl (_, _, _, a) => a
  | Sum.inr _ => false

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
  {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A}

/-- The content of a slot seen by the character of its strand. -/
theorem powerCharacter_slotMap (hS : IsAntipode k Δ ε S) (χ : ℕ → A →ₐ[k⟦X⟧] k⟦X⟧) {n i : ℕ}
    (hi : i < n) (b : Bead) (x : A) :
    powerCharacter (fun i : Fin n => χ i) (Hopf.slotMap k⟦X⟧ S n (some (i, b)) x) =
      legCharacter hS (χ i) (isAnti b) x := by
  have h := powerCharacter_single (fun i : Fin n => χ i) ⟨i, hi⟩
  rcases b with ⟨c, s, inv, a | a⟩ | m <;> simp only [Hopf.slotMap, hi, ↓reduceDIte] <;> exact h _

/-- Characters turn a product of beads into a product over the slots. -/
theorem completedPowerForm_beadProduct (hS : IsAntipode k Δ ε S) (χ : ℕ → A →ₐ[k⟦X⟧] k⟦X⟧) {n : ℕ}
    {code : List (List Bead)} {slots : List (ℕ × Bead)} (hslots : Hopf.beadSlots code = slots)
    (hc : ∀ s ∈ slots, s.1 < n) (R : completedTensor k A A) (g : A) :
    completedPowerForm k (fun i : Fin n => (χ i).toLinearMap) (beadProduct k S R g n code) =
      ∏ p : Fin slots.length, completionLift k (powerCharacter fun p : Fin slots.length =>
        legCharacter hS (χ slots[p].1) (isAnti slots[p].2))
          (slotElement k R (Ring.inverse R) g (Ring.inverse g) slots.length slots p) := by
  have key : completedPowerForm k (fun i : Fin n => (χ i).toLinearMap) ∘ₗ
      completionLinearMap k (PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S n slots.length slots)) =
      (completionLift k (powerCharacter fun p : Fin slots.length =>
        legCharacter hS (χ slots[p].1) (isAnti slots[p].2))).toLinearMap := by
    rw [completedPowerForm_eq_completionLift fun i : Fin n => χ i]
    refine completion_linearMap_ext k fun x => ?_
    rw [LinearMap.comp_apply, completionLinearMap_toCompletion, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, completionLift_toCompletion, completionLift_toCompletion]
    refine LinearMap.congr_fun (f := (powerCharacter fun i : Fin n => χ i).toLinearMap ∘ₗ
      PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S n slots.length slots))
      (PiTensorProduct.ext (MultilinearMap.ext fun y => ?_) :
      _ = (powerCharacter _).toLinearMap) x
    rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
      LinearMap.comp_apply, lift_beadMul_tprod_eq_prod, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, powerCharacter_tprod, map_list_prod, List.map_ofFn, List.prod_ofFn]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Function.comp_apply, List.getElem?_eq_getElem p.isLt]
    exact powerCharacter_slotMap hS χ (hc _ (List.getElem_mem p.isLt)) _ _
  rw [beadProduct_eq_prod_slotElement k S R g hslots rfl]
  refine (LinearMap.congr_fun key _).trans ?_
  rw [AlgHom.toLinearMap_apply, map_list_prod, List.map_ofFn, List.prod_ofFn]
  rfl

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- A two-tensor placed in two slots, seen by the characters of the slots. -/
theorem completionLift_placePair {N : ℕ} (ψ : Fin N → A →ₐ[k⟦X⟧] k⟦X⟧) (p q : Fin N)
    (x : completedTensor k A A) :
    completionLift k (powerCharacter ψ) (completionLinearMap k (placePair k N p q) x) =
      pairCharacter k (ψ p) (ψ q) x := by
  have h : (completionLift k (powerCharacter ψ)).toLinearMap ∘ₗ
      completionLinearMap k (placePair k N p q) = (pairCharacter k (ψ p) (ψ q)).toLinearMap :=
    completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, Hadic.tmul, completionLinearMap_toCompletion,
        AlgHom.toLinearMap_apply, completionLift_toCompletion, AlgHom.toLinearMap_apply]
      refine Eq.trans ?_ (pairCharacter_tmul k (ψ p) (ψ q) a b).symm
      rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul, powerCharacter_single,
        powerCharacter_single]
  exact LinearMap.congr_fun h x

/-- The sign with which the first leg of a crossing and its second leg are counted: `1` at a
`crossPos` whose strands run in the same vertical direction, with a change of sign for a `crossNeg`
and for strands in opposite directions. -/
def legSign : Bead → Bead → ℤ
  | Sum.inl (c, false, inv, a), Sum.inl (c', true, _, a') =>
    if c' = c then (if inv then -1 else 1) * (if a = a' then 1 else -1) else 0
  | _, _ => 0

open Published3.Links.BeadProduct in
/-- Characters turn a product of beads into a product over the pairs of legs of the crossings. -/
theorem completedPowerForm_beadProduct_eq (hS : IsAntipode k Δ ε S) (hR : IsUniversalRMatrix k Δ R)
    {n : ℕ} {χ : ℕ → A →ₐ[k⟦X⟧] k⟦X⟧} {u : ℕ → ℕ → k⟦X⟧ˣ}
    (hu : ∀ i < n, ∀ j < n, pairCharacter k (χ i) (χ j) R = u i j) {g : A} (hg : IsUnit g)
    (hχ : ∀ i < n, χ i g = 1) {code : List (List Bead)}
    (hc : ∀ s ∈ Hopf.beadSlots code, s.1 < n)
    (hleg : ∀ i c s inv a, (i, Sum.inl (c, s, inv, a)) ∈ Hopf.beadSlots code →
      (Hopf.beadSlots code).countP (isLeg c true) = 1) :
    completedPowerForm k (fun i : Fin n => (χ i).toLinearMap) (beadProduct k S R g n code) =
      (((Hopf.beadSlots code).map fun s => ((Hopf.beadSlots code).map fun t =>
        u s.1 t.1 ^ legSign s.2 t.2).prod).prod : k⟦X⟧ˣ) := by
  obtain ⟨slots, hslots⟩ : ∃ slots, Hopf.beadSlots code = slots := ⟨_, rfl⟩
  rw [hslots] at hc hleg ⊢
  rw [completedPowerForm_beadProduct hS χ hslots hc]
  rw [← Fin.prod_univ_fun_getElem slots, Units.coe_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hp : slots[p.val]? = some slots[p] := List.getElem?_eq_getElem p.isLt
  have hpn : slots[p].1 < n := hc _ (List.getElem_mem p.isLt)
  rcases hs : slots[p] with ⟨i, ⟨c, _ | _, inv, a⟩ | m⟩ <;> rw [hs] at hp hpn
  · have hone := hleg i c false inv a (hs ▸ List.getElem_mem p.isLt)
    obtain ⟨q, j, inv', a', hq⟩ := exists_slot hone
    have hq' : slots[q] = (j, Sum.inl (c, true, inv', a')) := hq
    rw [slotElement_of_firstLeg k _ _ _ _ p q hp (secondLegSlot_eq hone (by simp [hq, isLeg])),
      completionLift_placePair, hs, hq']
    have hqn := hc _ (List.getElem_mem q.isLt)
    rw [hq] at hqn
    refine (pairCharacter_legs hS hR (hu i hpn j hqn) inv a a').trans (congrArg Units.val ?_)
    rw [← Fin.prod_univ_fun_getElem slots, Finset.prod_eq_single q]
    · rw [hq]
      exact congrArg (u i j ^ ·) (if_pos rfl).symm
    · intro r _ hr
      rcases ht : slots[r.val] with ⟨l, ⟨c', _ | _, inv'', a''⟩ | m⟩
      · exact zpow_zero _
      · refine (congrArg (u i l ^ ·) (if_neg fun h => hr ?_)).trans (zpow_zero _)
        exact Fin.ext (index_unique hone r.isLt q.isLt (by simp [ht, isLeg, h])
          (by simp [hq, isLeg]))
      · exact zpow_zero _
    · exact fun h => absurd (Finset.mem_univ q) h
  · rw [slotElement_of_secondLeg k _ _ _ _ p hp, map_one]
    simp [legSign]
  · rw [slotElement_of_bead k _ _ _ _ p hp, completionLift_toCompletion, powerCharacter_single, hs]
    have h := map_mul (χ i) (Ring.inverse g) g
    rw [Ring.inverse_mul_cancel g hg, map_one, hχ i hpn, mul_one] at h
    cases m <;> simp [legSign, isAnti, legCharacter_false, hχ i hpn, ← h]

end ComplementaryLemmas.QuantumLink
