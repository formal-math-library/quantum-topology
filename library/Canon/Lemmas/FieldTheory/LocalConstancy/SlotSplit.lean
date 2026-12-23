/-
Arrays on a power of Euclidean space split at one place.
-/
import Canon.Lemmas.Analysis.JetTensor
import Canon.Lemmas.FieldTheory.BV.Slot
import Canon.Lemmas.FieldTheory.LocalConstancy.LinearLifting

/-!
# Splitting arrays at one place

A power of Euclidean space is the product of one factor and the others, and a smooth array is a
sum of arrays made of a map in that factor and a word of indices at the other places.

## Main results

* `BVTheory.sum_insertSlot_extractSlot`: the decomposition.
* `BVTheory.projectForm_insertSlot_tmul`: the projection of a product.
* `BVTheory.slotOperator_insertSlot_tmul`: the operator in that place on a product.
* `BVTheory.isDistribution_formFunctional_project`: bounded forms give functionals.
-/

open scoped Manifold ContDiff Topology
open Set Function JetBoundedForm JetTensor

noncomputable section

namespace BVTheory

/-- A smooth map composed with linear maps of the source and of the values. -/
def transfer {X Y V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (B : V →L[ℝ] W) (ψ : Y →L[ℝ] X) : smoothMaps X V →ₗ[ℝ] smoothMaps Y W where
  toFun g := ⟨fun y => B (g.1 (ψ y)),
    B.contDiff.comp ((show ContDiff ℝ ∞ g.1 from g.2).comp ψ.contDiff)⟩
  map_add' g g' := Subtype.ext <| funext fun y => map_add B (g.1 (ψ y)) (g'.1 (ψ y))
  map_smul' c g := Subtype.ext <| funext fun y => map_smul B c (g.1 (ψ y))

/-- The jets of a composite with linear maps are bounded by the jets of the map. -/
theorem exists_norm_transfer_le {X Y V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (B : V →L[ℝ] W) (ψ : Y →L[ℝ] X) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (g : smoothMaps X V) (y : Y) (c : ℝ), 0 ≤ c →
      (∀ i ≤ N, ‖iteratedFDeriv ℝ i g.1 (ψ y)‖ ≤ c) →
        ∀ i ≤ N, ‖iteratedFDeriv ℝ i (transfer B ψ g).1 y‖ ≤ K * c := by
  refine ⟨‖B‖ * max 1 ‖ψ‖ ^ N, by positivity, fun g y c hc hb i hi => ?_⟩
  have hd : ContDiff ℝ ∞ g.1 := g.2
  show ‖iteratedFDeriv ℝ i (B ∘ (g.1 ∘ ψ)) y‖ ≤ _
  refine (B.norm_iteratedFDeriv_comp_left (n := i) (N := ∞) (hd.comp ψ.contDiff).contDiffAt
    (WithTop.coe_le_coe.2 le_top)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hd _ (WithTop.coe_le_coe.2 le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_fin, mul_comm]
  exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) i).trans
    (pow_le_pow_right₀ (le_max_left _ _) hi)) (hb i hi) (norm_nonneg _) (by positivity)

variable {n k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {A : FieldOp E}

/-- The places other than the `i`-th. -/
abbrev Rest (i : Fin k) : Type :=
  {j : Fin k // j ≠ i}

/-- A point of the power split at the `i`-th place. -/
def splitMap (n : ℕ) (i : Fin k) : (Fin k → EuclideanSpace ℝ (Fin n)) →L[ℝ]
    (Fin 1 → EuclideanSpace ℝ (Fin n)) × (Rest i → EuclideanSpace ℝ (Fin n)) :=
  (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj i).prod
    (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.1)

/-- A point of the power put together from the `i`-th and the other places. -/
def joinMap (n : ℕ) (i : Fin k) :
    (Fin 1 → EuclideanSpace ℝ (Fin n)) × (Rest i → EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (Fin k → EuclideanSpace ℝ (Fin n)) :=
  ContinuousLinearMap.pi fun j => if h : j = i then
      (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)
    else (ContinuousLinearMap.proj ⟨j, h⟩).comp (ContinuousLinearMap.snd ℝ _ _)

/-- A word put together from the `i`-th letter and the others. -/
def joinWord (i : Fin k) (a : Fin 1 → Fin E.size) (γ : Rest i → Fin E.size) :
    Fin k → Fin E.size :=
  fun j => if h : j = i then a 0 else γ ⟨j, h⟩

/-- The coordinates of a joined point. -/
theorem joinMap_apply (i : Fin k) (p : (Fin 1 → EuclideanSpace ℝ (Fin n)) ×
    (Rest i → EuclideanSpace ℝ (Fin n))) (j : Fin k) :
    joinMap n i p j = if h : j = i then p.1 0 else p.2 ⟨j, h⟩ := by
  unfold joinMap
  by_cases h : j = i <;> simp [h]

/-- Joining after splitting gives the point back. -/
theorem joinMap_splitMap (i : Fin k) (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    joinMap n i (splitMap n i x) = x := funext fun j => by
  rw [joinMap_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- Splitting after joining gives the point back. -/
theorem splitMap_joinMap (i : Fin k) (p : (Fin 1 → EuclideanSpace ℝ (Fin n)) ×
    (Rest i → EuclideanSpace ℝ (Fin n))) : splitMap n i (joinMap n i p) = p := by
  refine Prod.ext (funext fun l => ?_) (funext fun j => ?_)
  · show joinMap n i p i = _
    rw [joinMap_apply, dif_pos rfl, Fin.fin_one_eq_zero l]
  · show joinMap n i p j.1 = _
    rw [joinMap_apply, dif_neg j.2]

/-- The letters of a joined word. -/
theorem joinWord_self (i : Fin k) (a : Fin 1 → Fin E.size) (γ : Rest i → Fin E.size) :
    (fun _ : Fin 1 => joinWord i a γ i) = a :=
  funext fun l => by simp [joinWord, Fin.fin_one_eq_zero l]

/-- The other letters of a joined word. -/
theorem joinWord_rest (i : Fin k) (a : Fin 1 → Fin E.size) (γ : Rest i → Fin E.size) :
    (fun j : Rest i => joinWord i a γ j.1) = γ :=
  funext fun j => by simp [joinWord, j.2]

/-- The values of the array with given letters off the `i`-th place. -/
def insertWord (i : Fin k) (γ : Rest i → Fin E.size) :
    ((Fin 1 → Fin E.size) → ℝ) →L[ℝ] ((Fin k → Fin E.size) → ℝ) :=
  ContinuousLinearMap.pi fun α => if (fun j : Rest i => α j.1) = γ then
    ContinuousLinearMap.proj (fun _ : Fin 1 => α i) else 0

/-- The array on the power of a map on the split power and letters off the `i`-th place. -/
def insertSlot (i : Fin k) (γ : Rest i → Fin E.size) :
    smoothMaps ((Fin 1 → EuclideanSpace ℝ (Fin n)) × (Rest i → EuclideanSpace ℝ (Fin n)))
      ((Fin 1 → Fin E.size) → ℝ) →ₗ[ℝ] smoothArrays E k :=
  transfer (insertWord i γ) (splitMap n i)

/-- The values of an array at given letters off the `i`-th place, on the split power. -/
def extractSlot (i : Fin k) (γ : Rest i → Fin E.size) :
    smoothArrays E k →ₗ[ℝ] smoothMaps ((Fin 1 → EuclideanSpace ℝ (Fin n)) ×
      (Rest i → EuclideanSpace ℝ (Fin n))) ((Fin 1 → Fin E.size) → ℝ) :=
  transfer (ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (joinWord i a γ))
    (joinMap n i)

/-- The components of an inserted map. -/
theorem insertSlot_apply (i : Fin k) (γ : Rest i → Fin E.size)
    (f : smoothMaps ((Fin 1 → EuclideanSpace ℝ (Fin n)) × (Rest i → EuclideanSpace ℝ (Fin n)))
      ((Fin 1 → Fin E.size) → ℝ)) (x : Fin k → EuclideanSpace ℝ (Fin n))
    (α : Fin k → Fin E.size) : (insertSlot i γ f).1 x α =
      if (fun j : Rest i => α j.1) = γ then f.1 (splitMap n i x) fun _ => α i else 0 := by
  show insertWord i γ (f.1 (splitMap n i x)) α = _
  unfold insertWord
  split_ifs with h <;> simp [h]

/-- **An array is the sum of its parts with given letters off the `i`-th place.** -/
theorem sum_insertSlot_extractSlot (i : Fin k) (w : smoothArrays E k) :
    ∑ γ, insertSlot i γ (extractSlot i γ w) = w := Subtype.ext <| funext fun x => funext fun α => by
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_eq_single (fun j : Rest i => α j.1) (fun γ _ hγ => by
      rw [insertSlot_apply, if_neg (Ne.symm hγ)]) (fun h => absurd (Finset.mem_univ _) h),
    insertSlot_apply, if_pos rfl]
  show w.1 (joinMap n i (splitMap n i x))
    (joinWord i (fun _ => α i) fun j : Rest i => α j.1) = _
  rw [joinMap_splitMap]
  refine congrArg (w.1 x) (funext fun j => ?_)
  unfold joinWord
  split_ifs with h
  · rw [h]
  · rfl

/-- The part of an inserted map at given letters. -/
theorem extractSlot_insertSlot (i : Fin k) (γ δ : Rest i → Fin E.size)
    (f : smoothMaps ((Fin 1 → EuclideanSpace ℝ (Fin n)) × (Rest i → EuclideanSpace ℝ (Fin n)))
      ((Fin 1 → Fin E.size) → ℝ)) :
    extractSlot i γ (insertSlot i δ f) = if γ = δ then f else 0 :=
  Subtype.ext <| funext fun p => funext fun a => by
    show (insertSlot i δ f).1 (joinMap n i p) (joinWord i a γ) = _
    rw [insertSlot_apply, joinWord_rest, joinWord_self, splitMap_joinMap]
    split_ifs <;> rfl

/-- The projection to the sections of the bundle, as a linear map of smooth arrays. -/
def projectForm : smoothArrays E k →ₗ[ℝ] smoothArrays E k where
  toFun g := ⟨E.projectKernel g.1,
    isSmoothKernel_iff_contDiff.1 (isSmoothKernel_smoothArrays g).projectKernel⟩
  map_add' g g' := Subtype.ext <| funext fun x => funext fun α => by
    simp [FieldBundle.projectKernel, mul_add, Finset.sum_add_distrib]
  map_smul' c g := Subtype.ext <| funext fun x => funext fun α => by
    simp [FieldBundle.projectKernel, Finset.mul_sum, mul_left_comm]

/-- The factor off the `i`-th place in the projection of a product. -/
def restFactor (i : Fin k) (γ δ : Rest i → Fin E.size)
    (g : smoothMaps (Rest i → EuclideanSpace ℝ (Fin n)) ℝ) :
    smoothMaps (Rest i → EuclideanSpace ℝ (Fin n)) ℝ :=
  ⟨fun y => g.1 y * ∏ j, E.proj (y j) (δ j) (γ j),
    show ContDiff ℝ ∞ fun y => g.1 y * ∏ j, E.proj (y j) (δ j) (γ j) from
      (show ContDiff ℝ ∞ g.1 from g.2).mul (contDiff_prod fun j _ =>
        (E.contMDiff_proj (δ j) (γ j)).contDiff.comp (contDiff_apply ℝ _ j))⟩

/-- **The projection of a product** is a sum of products with projected first factor. -/
theorem projectForm_insertSlot_tmul (i : Fin k) (γ : Rest i → Fin E.size) (u : smoothArrays E 1)
    (g : smoothMaps (Rest i → EuclideanSpace ℝ (Fin n)) ℝ) :
    projectForm (insertSlot i γ (tmul u g)) =
      ∑ δ, insertSlot i δ (tmul (projectForm u) (restFactor i γ δ g)) := by
  refine Subtype.ext <| funext fun x => funext fun α => ?_
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_eq_single (fun j : Rest i => α j.1) (fun δ _ hδ => by
      rw [insertSlot_apply, if_neg (Ne.symm hδ)]) (fun h => absurd (Finset.mem_univ _) h),
    insertSlot_apply, if_pos rfl]
  show ∑ β : Fin k → Fin E.size, (∏ j, E.proj (x j) (α j) (β j)) *
      (insertSlot i γ (tmul u g)).1 x β =
    (g.1 (fun j => x j.1) * ∏ j : Rest i, E.proj (x j.1) (α j.1) (γ j)) *
      ∑ b : Fin 1 → Fin E.size, (∏ l : Fin 1, E.proj (x i) (α i) (b l)) * u.1 (fun _ => x i) b
  let e := (Equiv.funSplitAt i (Fin E.size)).symm
  have he : ∀ c (ρ : Rest i → Fin E.size), e (c, ρ) i = c := fun c ρ => by simp [e]
  have he' : ∀ c (ρ : Rest i → Fin E.size) (j : Rest i), e (c, ρ) j.1 = ρ j := fun c ρ j => by
    simp [e, j.2]
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm,
    Finset.sum_eq_single γ (fun ρ _ hρ => Finset.sum_eq_zero fun c _ => by
      rw [insertSlot_apply, if_neg fun h => hρ ((funext fun j => (he' c ρ j).symm).trans h),
        mul_zero]) (fun h => absurd (Finset.mem_univ _) h),
    Finset.mul_sum, ← (Equiv.funUnique (Fin 1) (Fin E.size)).symm.sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [insertSlot_apply, if_pos (funext fun j => he' c γ j), he,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    Finset.prod_subtype (Finset.univ.erase i) (p := fun j => j ≠ i) (by simp), he]
  simp only [he', Finset.univ_unique, Finset.prod_singleton]
  show _ * (g.1 (fun j => x j.1) * u.1 (fun _ => x i) fun _ => c) = _
  rw [show (Equiv.funUnique (Fin 1) (Fin E.size)).symm c = fun _ => c from rfl]
  ring

/-- The sign of an operator of degree one in the `i`-th place against the other letters, together
with their parity. -/
def slotSign (i : Fin k) (γ : Rest i → Fin E.size) : ℝ :=
  (-1 : ℝ) ^ (∑ j ∈ Finset.univ.filter (fun j : Rest i => j.1 < i), E.degree (γ j)) *
    (-1 : ℝ) ^ (∑ j, E.degree (γ j))

/-- The sign squares to one. -/
theorem slotSign_mul_self (i : Fin k) (γ : Rest i → Fin E.size) :
    slotSign i γ * slotSign i γ = 1 := by
  have h : ∀ z : ℤ, (-1 : ℝ) ^ z * (-1 : ℝ) ^ z = 1 := fun z => by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]
    norm_num
  rw [slotSign, mul_mul_mul_comm, h, h, one_mul]

/-- The operator with the sign of the degree in the `i`-th place, as a linear map of smooth
arrays. -/
def slotOperator (hA : IsFieldOperator 1 A) (i : Fin k) :
    smoothArrays E k →ₗ[ℝ] smoothArrays E k where
  toFun g := ⟨applyAt 1 A i (parity g.1), isSmoothKernel_iff_contDiff.1
    (hA.isSmoothKernel_applyAt 1 i (isSmoothKernel_smoothArrays g).parity)⟩
  map_add' g g' := Subtype.ext <| by
    show applyAt 1 A i (parity (g.1 + g'.1)) = _
    rw [show parity (g.1 + g'.1) = parity g.1 + parity g'.1 from by
      funext x α; simp [parity, mul_add],
      hA.applyAt_add 1 i (isSmoothKernel_smoothArrays g).parity
        (isSmoothKernel_smoothArrays g').parity]
    rfl
  map_smul' c g := Subtype.ext <| by
    show applyAt 1 A i (parity (c • g.1)) = _
    rw [show parity (c • g.1) = c • parity g.1 from by funext x α; simp [parity, mul_left_comm],
      hA.applyAt_smul 1 i c (isSmoothKernel_smoothArrays g).parity]
    rfl

/-- **The operator in the `i`-th place on a product** acts on the first factor. -/
theorem slotOperator_insertSlot_tmul (hA : IsFieldOperator 1 A) (i : Fin k)
    (γ : Rest i → Fin E.size) (u : smoothArrays E 1)
    (g : smoothMaps (Rest i → EuclideanSpace ℝ (Fin n)) ℝ) :
    slotOperator hA i (insertSlot i γ (tmul u g)) =
      slotSign i γ • insertSlot i γ (tmul (linearOperator hA u) g) := by
  obtain ⟨r, hr⟩ := hA.isDiffOp
  refine Subtype.ext <| funext fun x => funext fun α => ?_
  let v : EuclideanSpace ℝ (Fin n) → Fin E.size → ℝ :=
    fun y c => parity u.1 (fun _ => y) fun _ => c
  have hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v :=
    contMDiff_pi_space.2 fun c => (contMDiff_pi_space.1
      (isSmoothKernel_smoothArrays u).parity _).comp (contMDiff_pow_iff.2 fun _ => contMDiff_id)
  let ρ : Rest i → Fin E.size := fun j => α j.1
  let K : ℝ := (-1 : ℝ) ^ (∑ j, E.degree (γ j)) * g.1 fun j => x j.1
  have hslot : slotField i x α (parity (insertSlot i γ (tmul u g)).1) =
      (if ρ = γ then K else 0) • v := by
    funext y c
    have hρ : (fun j : Rest i => update α i c j.1) = ρ :=
      funext fun j => update_of_ne j.2 _ _
    show (-1 : ℝ) ^ E.wordDegree (update α i c) *
      (insertSlot i γ (tmul u g)).1 (update x i y) (update α i c) =
        (if ρ = γ then K else 0) * v y c
    rw [insertSlot_apply, hρ]
    split_ifs with h
    · have hx2 : (splitMap n i (update x i y)).2 = fun j : Rest i => x j.1 :=
        funext fun j => show update x i y j.1 = x j.1 from update_of_ne j.2 y x
      have hx1 : (splitMap n i (update x i y)).1 = fun _ => y :=
        funext fun _ => show update x i y i = y from update_self i y x
      have hdeg : E.wordDegree (update α i c) = E.degree c + ∑ j, E.degree (γ j) := by
        rw [FieldBundle.wordDegree, Fintype.sum_eq_add_sum_subtype_ne _ i, update_self, ← h]
        simp [ρ, fun j : Rest i => j.2]
      show (-1 : ℝ) ^ E.wordDegree (update α i c) *
        ((tmul u g).1 (splitMap n i (update x i y)) fun _ => update α i c i) = K * v y c
      rw [hdeg, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), update_self, tmul_apply, hx1, hx2]
      simp [K, v, parity, FieldBundle.wordDegree]
      ring
    · ring
  have hlin : (linearOperator hA u).1 (fun _ => x i) (fun _ => α i) = A v (x i) (α i) := by
    show applyAt 1 A (0 : Fin 1) (parity u.1) (fun _ => x i) (fun _ => α i) = _
    rw [applyAt_eq]
    have e : slotField (0 : Fin 1) (fun _ : Fin 1 => x i) (fun _ => α i) (parity u.1) = v := by
      funext y c
      simp only [slotField, v]
      congr 1
      · funext j; rw [Fin.fin_one_eq_zero j, update_self]
      · funext j; rw [Fin.fin_one_eq_zero j, update_self]
    simp [e]
  show applyAt 1 A i (parity (insertSlot i γ (tmul u g)).1) x α =
    slotSign i γ * (insertSlot i γ (tmul (linearOperator hA u) g)).1 x α
  rw [applyAt_eq, hslot, hr.map_smul _ v hv, insertSlot_apply]
  simp only [Pi.smul_apply, smul_eq_mul, one_mul]
  split_ifs with h
  · have hsum : ∑ j ∈ Finset.univ.filter (· < i), E.degree (α j) =
        ∑ j ∈ Finset.univ.filter (fun j : Rest i => j.1 < i), E.degree (γ j) := by
      rw [← h]
      refine (Finset.sum_bij (fun j _ => j.1) (fun j hj => by simpa using hj)
        (fun a _ b _ e => Subtype.ext e) (fun j hj => ⟨⟨j, ne_of_lt (by simpa using hj)⟩,
          by simpa using hj, rfl⟩) fun j _ => rfl).symm
    show _ = slotSign i γ * (g.1 (fun j : Rest i => x j.1) *
      (linearOperator hA u).1 (fun _ => x i) fun _ => α i)
    rw [hsum, hlin, slotSign]
    simp only [K]
    ring
  · ring

/-- A form bounded by jets, composed with the projection, is a functional. -/
theorem isDistribution_formFunctional_project {H : smoothArrays E k →ₗ[ℝ] ℝ}
    {L : Set (Fin k → EuclideanSpace ℝ (Fin n))} (hL : IsCompact L) {N : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ g c, 0 ≤ c → (∀ i ≤ N, ∀ x ∈ L, ‖iteratedFDeriv ℝ i g.1 x‖ ≤ c) → |H g| ≤ K * c) :
    IsDistribution (formFunctional (H.comp projectForm)) ∧
      distSupport (formFunctional (H.comp projectForm)) ⊆ L := by
  have hval : ∀ s (hs : IsSmoothKernel s), formFunctional (H.comp projectForm) s =
      formFunctional H (E.projectKernel s) := fun s hs => by
    let g : smoothArrays E k := ⟨s, isSmoothKernel_iff_contDiff.1 hs⟩
    rw [show s = g.1 from rfl, formFunctional_apply,
      show E.projectKernel g.1 = (projectForm g).1 from rfl, formFunctional_apply]
    rfl
  refine isDistribution_of_localised hL (fun s t hs ht => ?_) (fun c s hs => ?_)
    (fun s hs => dif_neg hs) (fun φ hφ h1 s hs => ?_) (fun s hs => ?_) fun m σ hσ => ?_
  · let gs : smoothArrays E k := ⟨s, isSmoothKernel_iff_contDiff.1 hs⟩
    let gt : smoothArrays E k := ⟨t, isSmoothKernel_iff_contDiff.1 ht⟩
    rw [show s + t = (gs + gt).1 from rfl, show s = gs.1 from rfl, show t = gt.1 from rfl,
      formFunctional_apply, formFunctional_apply, formFunctional_apply, map_add]
  · let gs : smoothArrays E k := ⟨s, isSmoothKernel_iff_contDiff.1 hs⟩
    rw [show c • s = (c • gs).1 from rfl, show s = gs.1 from rfl,
      formFunctional_apply, formFunctional_apply, map_smul, smul_eq_mul]
  · rw [hval s hs, hval _ (hs.mul_fun hφ), projectKernel_mul_fun]
    let g : smoothArrays E k := ⟨E.projectKernel s, isSmoothKernel_iff_contDiff.1 hs.projectKernel⟩
    let g' : smoothArrays E k := ⟨φ • E.projectKernel s,
      isSmoothKernel_iff_contDiff.1 (hs.projectKernel.mul_fun hφ)⟩
    show formFunctional H g'.1 = formFunctional H g.1
    rw [formFunctional_apply, formFunctional_apply]
    refine sub_eq_zero.1 ((map_sub H g' g).symm.trans (abs_nonpos_iff.1
      ((hbd _ 0 le_rfl fun i _ x hx => ?_).trans_eq (mul_zero K))))
    have he : (g' - g).1 =ᶠ[𝓝 x] fun _ => 0 := (h1 x hx).mono fun y hy => by
      show φ y • E.projectKernel s y - E.projectKernel s y = 0
      rw [hy]; simp
    rw [(he.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
  · rw [hval s hs, hval _ hs.projectKernel, projectKernel_projectKernel]
  · have hσ' : ∀ t, IsSmoothKernel (σ t) := fun t =>
      hσ.comp (contMDiff_const.prodMk contMDiff_id)
    simp only [fun t => hval (σ t) (hσ' t)]
    refine JetBoundedForm.contDiff_apply_family (P := EuclideanSpace ℝ (Fin m))
      (S := fun q => E.projectKernel (σ q.1) q.2)
      (H := fun g : (Fin k → EuclideanSpace ℝ (Fin n)) → (Fin k → Fin E.size) → ℝ =>
        formFunctional H g) (N := N) hL hK (fun g g' hg hg' => ?_) (fun c g hg => ?_)
      (fun g hg c hc hb => ?_) ?_
    · show formFunctional H ((⟨g, hg⟩ + ⟨g', hg'⟩ : smoothArrays E k)).1 =
        formFunctional H (⟨g, hg⟩ : smoothArrays E k).1 +
          formFunctional H (⟨g', hg'⟩ : smoothArrays E k).1
      rw [formFunctional_apply, formFunctional_apply, formFunctional_apply, map_add]
    · show formFunctional H ((c • ⟨g, hg⟩ : smoothArrays E k)).1 =
        c * formFunctional H (⟨g, hg⟩ : smoothArrays E k).1
      rw [formFunctional_apply, formFunctional_apply, map_smul, smul_eq_mul]
    · show |formFunctional H (⟨g, hg⟩ : smoothArrays E k).1| ≤ K * c
      rw [formFunctional_apply]
      exact hbd _ c hc hb
    · refine contMDiff_family_iff_contDiff.1 (contMDiff_pi_space.2 fun α => ?_)
      simp only [FieldBundle.projectKernel]
      exact contMDiff_finsetSum fun β _ => (contMDiff_finsetProd fun j _ =>
        (E.contMDiff_proj (α j) (β j)).comp ((contMDiff_pow_apply j).comp contMDiff_snd)).mul
          (contMDiff_pi_space.1 hσ β)

end BVTheory
