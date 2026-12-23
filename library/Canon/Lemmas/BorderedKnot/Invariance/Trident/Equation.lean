/-
The equation of the corrected bijection of a trident.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Trident.Linear
import Canon.Lemmas.BorderedKnot.Invariance.Trident.Routes
import Canon.Lemmas.BorderedKnot.Invariance.Trident.WindowDefect
import Canon.Lemmas.BorderedKnot.SliceAlgebraGenerators

/-!
# The corrected bijection carries one side of a trident to the other

On one input both sides of a trident are maps of algebras into matrices, so the elements on which
the corrected bijection carries one to the other form a subring.  It contains the idempotents and
the letters at every point, by the window at the strand and by the two routes elsewhere, and
hence is everything.  Without input this is the window, and longer inputs give nothing.

## Main results

* `BorderedKnot.TridentWindow.trident_equation`: the equation.
-/

namespace BorderedKnot.TridentWindow

open DDWindow SliceState SliceAlgebra Duality DAOperations Coefficients

attribute [local instance] Classical.propDecidable

variable {m k o : ℕ} {S T : Finset ℕ} {p u : Bool}

/-- An element of a point with monomial weights. -/
theorem pureOf_single {t v : ℕ} (ht : 1 ≤ t) {b : Bool} (hv : v = 1 ∧ b = false ∨ v = 2)
    (x y : IdemState m k) :
    (pureOf x y (Pi.single t (v : ℤ)) (if b then {t} else ∅) : SliceAlgebra m k S) =
      place (t - 1) 1 x y [v] [b] := by
  have hJ : spreadGens (t - 1) 1 [b] = (if b then {t} else ∅ : Finset ℕ) := by
    ext a
    rw [mem_spreadGens_letter ht]
    cases b <;> simp
  rw [place, elemOf, hJ]
  refine pureOf_eq _ _ _ _ _ fun a => ?_
  rw [spreadWt_letter ht]
  rcases hv with ⟨rfl, rfl⟩ | rfl <;> (try cases b) <;> by_cases ha : a = t <;>
    simp [ha]

/-- A nonzero letter has data. -/
theorem isData_of_letter_ne_zero {t v : ℕ} (ht : 1 ≤ t) {b : Bool}
    (hv : v = 1 ∧ b = false ∨ v = 2) {x y : IdemState m k}
    (h : (place (t - 1) 1 x y [v] [b] : SliceAlgebra m k S) ≠ 0) :
    IsData S x y (spreadWt (t - 1) 1 [v]) (spreadGens (t - 1) 1 [b]) := by
  rw [place, elemOf] at h
  rcases hq : PureElement.ofData (S := S) x y
      (fun a => spreadWt (t - 1) 1 [v] a - if a ∈ spreadGens (t - 1) 1 [b] then 2 else 0)
      (spreadGens (t - 1) 1 [b]) with _ | q
  · exact absurd (by rw [hq]; rfl) h
  obtain ⟨h1, h2, hw, hg⟩ := PureElement.data_of_ofData hq
  have hle : ∀ a, (if a ∈ spreadGens (t - 1) 1 [b] then 2 else 0) ≤ spreadWt (t - 1) 1 [v] a := by
    intro a
    rw [if_congr (mem_spreadGens_letter ht b a) rfl rfl, spreadWt_letter ht]
    rcases hv with ⟨rfl, rfl⟩ | rfl <;> (try cases b) <;> by_cases ha : a = t <;> simp [ha]
  refine ⟨fun a => ?_, fun a => ?_, fun a ha => ?_, hg ▸ q.gens_subset⟩
  · have := q.min_le a
    have := hle a
    simp only [h1, h2, hw] at *
    split_ifs at * <;> omega
  · have := q.parity a
    have := hle a
    simp only [h1, h2, hw, Int.even_iff] at *
    split_ifs at * <;> omega
  · have := q.support a ha
    have := hle a
    simp only [hw] at *
    by_cases e : a ∈ spreadGens (t - 1) 1 [b]
    · have := Finset.mem_Icc.1 (Finset.mem_inter.1 (q.gens_subset (hg.symm ▸ e))).2
      omega
    · rw [if_neg e] at *
      omega

/-- The correction lies between the idempotents below its ends. -/
theorem idem_mul_perturbation (g g' : TridentGen m k o false) :
    basisElem (PureElement.idem g.below) * perturbation T p u g g' = perturbation T p u g g' := by
  refine idem_mul_of_left fun q hq => ?_
  unfold perturbation at hq
  split_ifs at hq
  · rw [place, elemOf] at hq
    exact (PureElement.data_of_ofData (coeff_ofOption_eq_one hq).2).1
  · exact absurd rfl (ne_zero_of_coeff hq)

/-- The correction lies between the idempotents below its ends. -/
theorem perturbation_mul_idem (g g' : TridentGen m k o false) :
    perturbation T p u g g' * basisElem (PureElement.idem g'.below) = perturbation T p u g g' := by
  refine mul_idem_of_right fun q hq => ?_
  unfold perturbation at hq
  split_ifs at hq
  · rw [place, elemOf] at hq
    exact (PureElement.data_of_ofData (coeff_ofOption_eq_one hq).2).2.1
  · exact absurd rfl (ne_zero_of_coeff hq)

variable (hom : o + 3 ≤ m + 2)
  (hL : (maximumPoints (o + maxPos false) u S).image
    (Equiv.swap (o + crossPos false) (o + crossPos false + 1)) = T)
  (hR : (maximumPoints (o + maxPos true) u S).image
    (Equiv.swap (o + crossPos true) (o + crossPos true + 1)) = T)
include hom

/-- The defect of the corrected bijection on one input. -/
noncomputable def defectMatrix (p : Bool) (a : SliceAlgebra m k S) :
    Matrix (TridentGen m k o false) (TridentGen m k o false) (SliceAlgebra (m + 2) (k + 1) T) :=
  let F := sideMatrix hL p a
  let G := (sideMatrix hR (!p) a).submatrix (flipSide hom) (flipSide hom)
  F + G + F * (Matrix.of (perturbation T p u)) + (Matrix.of (perturbation T p u)) * G

/-- The defect on one input, by entries. -/
theorem defectMatrix_apply (a : SliceAlgebra m k S) (g g' : TridentGen m k o false) :
    defectMatrix hom hL hR p a g g' = sideMap hL p g g' a +
        sideMap hR (!p) (flipSide hom g) (flipSide hom g') a +
          ∑ z, sideMap hL p g z a * perturbation T p u z g' +
        ∑ z, perturbation T p u g z * sideMap hR (!p) (flipSide hom z) (flipSide hom g') a := by
  simp [defectMatrix, sideMatrix, Matrix.mul_apply]

/-- The defect of the unit is zero. -/
theorem defectMatrix_one (hS : S ⊆ Finset.Icc 1 m) :
    defectMatrix hom hL hR p (1 : SliceAlgebra m k S) = 0 := by
  funext g g'
  simp only [defectMatrix, sideMatrix_one _ hS hom, Matrix.submatrix_diagonal_equiv,
    Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
    Function.comp_apply, idem_mul_perturbation]
  rw [(flipSide_spec hom g').1, perturbation_mul_idem]
  by_cases h : g = g'
  · subst h
    simp [(flipSide_spec hom g).1, ZModModule.add_self]
  · simp [h, ZModModule.add_self]

/-- Elements without defect are closed under products. -/
theorem defectMatrix_mul (hS : S ⊆ Finset.Icc 1 m) {a b : SliceAlgebra m k S}
    (ha : defectMatrix hom hL hR p a = 0) (hb : defectMatrix hom hL hR p b = 0) :
    defectMatrix hom hL hR p (a * b) = 0 := by
  simp only [defectMatrix, sideMatrix_mul _ hS hom,
    Matrix.submatrix_mul _ _ _ _ _ (flipSide hom).bijective] at ha hb ⊢
  generalize sideMatrix hL p a = Fa, sideMatrix hL p b = Fb,
    (sideMatrix hR (!p) a).submatrix (flipSide hom) (flipSide hom) = Ga,
    (sideMatrix hR (!p) b).submatrix (flipSide hom) (flipSide hom) = Gb,
    Matrix.of (perturbation T p u) = H at ha hb ⊢
  have two : ∀ M : Matrix (TridentGen m k o false) (TridentGen m k o false)
      (SliceAlgebra (m + 2) (k + 1) T), M + M = 0 := fun M => by
    funext i j
    exact ZModModule.add_self _
  have e1 : Fa * (Fb + Gb + Fb * H + H * Gb) + (Fa + Ga + Fa * H + H * Ga) * Gb =
      Fa * Fb + Ga * Gb + Fa * Fb * H + H * (Ga * Gb) +
        ((Fa * Gb + Fa * Gb) + (Fa * H * Gb + Fa * H * Gb)) := by
    simp only [mul_add, add_mul, Matrix.mul_assoc]
    abel
  rw [ha, hb, two, two, mul_zero, zero_mul, add_zero, add_zero] at e1
  exact e1.symm

omit hom in
include hL in
/-- Points of upward strands elsewhere stay upward. -/
theorem liftPoint_mem {t : ℕ} (hto : t ≠ o + 1) (h : t ∈ S) : liftPoint o t ∈ T := by
  rw [← hL, DDWindow.mem_image_swap]
  simp only [liftPoint, maximumPoints, crossPos, maxPos, Bool.false_eq_true, if_false]
  refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨t, h, ?_⟩)
  rw [Equiv.swap_apply_of_ne_of_ne (by split_ifs <;> omega) (by split_ifs <;> omega)]
  unfold shiftUp
  split_ifs <;> omega

/-- A letter has no defect. -/
theorem defectMatrix_place (hS : S ⊆ Finset.Icc 1 m) {t v : ℕ} (ht : t ∈ Finset.Icc 1 m)
    {b : Bool} (hv : v = 1 ∧ b = false ∨ v = 2) (x y : IdemState m k) :
    defectMatrix hom hL hR p (place (t - 1) 1 x y [v] [b]) = 0 := by
  obtain ⟨ht1, htm⟩ := Finset.mem_Icc.1 ht
  funext g g'
  rw [defectMatrix_apply]
  by_cases hz : (place (t - 1) 1 x y [v] [b] : SliceAlgebra m k S) = 0
  · simp [hz]
  by_cases hto : t = o + 1
  · subst hto
    exact window_defect_strand hom hL hR hS x y hv g g'
  have hpc : ∀ a b : Corner, partnerCorner a = partnerCorner b ↔ a = b := by
    intro a b
    cases a <;> cases b <;> simp [partnerCorner]
  have hflip : ∀ z z' : TridentGen m k o false,
      sideMap hR (!p) (flipSide hom z) (flipSide hom z') (place (t - 1) 1 x y [v] [b]) =
        sideMap hL p z z' (place (t - 1) 1 x y [v] [b]) := fun z z' => by
    obtain ⟨hb, ha, -, hc⟩ := flipSide_spec hom z
    obtain ⟨hb', ha', -, hc'⟩ := flipSide_spec hom z'
    have hc1 : (flipSide hom z).1.1.corner = partnerCorner z.1.1.corner := congrArg Prod.fst hc
    have hc1' : (flipSide hom z').1.1.corner = partnerCorner z'.1.1.corner :=
      congrArg Prod.fst hc'
    rw [sideMap_point hR hom _ _ x y hv ht1 htm hto, sideMap_point hL hom _ _ x y hv ht1 htm hto,
      hb, hb', ha, ha', hc1, hc1', if_congr (and_congr_right fun _ =>
        and_congr_right fun _ => hpc _ _) rfl rfl]
  simp only [hflip, sideMap_point hL hom _ _ x y hv ht1 htm hto]
  rw [ZModModule.add_self, zero_add]
  exact letter_perturbation_comm (upAt_trident hL) (liftPoint_mem hL hto) hom ht1 htm hto
    (isData_of_letter_ne_zero ht1 hv hz) g g'

/-- An idempotent has no defect. -/
theorem defectMatrix_idem (hS : S ⊆ Finset.Icc 1 m) (x : IdemState m k) :
    defectMatrix hom hL hR p (idempotent x : SliceAlgebra m k S) = 0 := by
  funext g g'
  rw [defectMatrix_apply]
  simp only [idempotent, sideMap_idem _ hS hom, (flipSide hom).injective.eq_iff,
    fun z : TridentGen m k o false => (flipSide_spec hom z).1,
    fun z : TridentGen m k o false => (flipSide_spec hom z).2.1]
  rw [ZModModule.add_self, zero_add,
    Finset.sum_eq_single g (fun z _ hne => by rw [if_neg fun e => hne e.1.symm, zero_mul])
      (by simp),
    Finset.sum_eq_single g' (fun z _ hne => by rw [if_neg fun e => hne e.1, mul_zero]) (by simp)]
  simp only [true_and, Matrix.zero_apply]
  by_cases h : g.above = g'.above
  · rw [h]
    split_ifs
    · rw [idem_mul_perturbation, perturbation_mul_idem, ZModModule.add_self]
    · simp
  · have h0 : perturbation T p u g g' = 0 := by
      rw [perturbation, if_neg fun e => h e.2.2]
    simp [h0]

/-- The corrected bijection has no defect on one input. -/
theorem defectMatrix_eq_zero (hS : S ⊆ Finset.Icc 1 m) (a : SliceAlgebra m k S) :
    defectMatrix hom hL hR p a = 0 := by
  have hadd : ∀ a b : SliceAlgebra m k S,
      defectMatrix hom hL hR p a = 0 → defectMatrix hom hL hR p b = 0 →
        defectMatrix hom hL hR p (a + b) = 0 := fun a b ha hb => by
    rw [show defectMatrix hom hL hR p (a + b) =
      defectMatrix hom hL hR p a + defectMatrix hom hL hR p b from ?_, ha, hb, add_zero]
    funext g g'
    simp only [Matrix.add_apply, defectMatrix_apply, map_add, add_mul, mul_add,
      Finset.sum_add_distrib]
    abel
  have hzero : defectMatrix hom hL hR p (0 : SliceAlgebra m k S) = 0 := by
    funext g g'
    simp [defectMatrix_apply]
  have hsum : ∀ (ι : Type) (s : Finset ι) (f : ι → SliceAlgebra m k S),
      (∀ i ∈ s, defectMatrix hom hL hR p (f i) = 0) →
        defectMatrix hom hL hR p (∑ i ∈ s, f i) = 0 := fun ι s f h =>
    Finset.sum_induction f (fun a => defectMatrix hom hL hR p a = 0) hadd hzero h
  have hmem : a ∈ (⊤ : Subring (SliceAlgebra m k S)) := Subring.mem_top a
  rw [← closure_generators_eq_top] at hmem
  induction hmem using Subring.closure_induction with
  | zero => exact hzero
  | one => exact defectMatrix_one hom hL hR hS
  | add a b _ _ ha hb => exact hadd a b ha hb
  | neg a _ ha => rwa [ZModModule.neg_eq_self]
  | mul a b _ _ ha hb => exact defectMatrix_mul hom hL hR hS ha hb
  | mem a ha =>
    rcases ha with (((⟨x, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
    · exact defectMatrix_idem hom hL hR hS x
    · refine hsum _ _ _ fun x _ => ?_
      have e := pureOf_single (S := S) (Finset.mem_Icc.1 (Finset.mem_coe.1 ht)).1 (b := false)
        (Or.inr rfl) x x
      simp only [Nat.cast_ofNat, Bool.false_eq_true, if_false] at e
      rw [e]
      exact defectMatrix_place hom hL hR hS (Finset.mem_coe.1 ht) (Or.inr rfl) x x
    · refine hsum _ _ _ fun x _ => hsum _ _ _ fun y _ => ?_
      split_ifs
      · have e := pureOf_single (S := S) (Finset.mem_Icc.1 (Finset.mem_coe.1 ht)).1 (b := false)
          (Or.inl ⟨rfl, rfl⟩) x y
        simp only [Nat.cast_one, Bool.false_eq_true, if_false] at e
        rw [e]
        exact defectMatrix_place hom hL hR hS (Finset.mem_coe.1 ht) (Or.inl ⟨rfl, rfl⟩) x y
      · exact hzero
    · refine hsum _ _ _ fun x _ => hsum _ _ _ fun y _ => ?_
      split_ifs
      · have e := pureOf_single (S := S) (Finset.mem_Icc.1 (Finset.mem_coe.1 ht)).1 (b := false)
          (Or.inl ⟨rfl, rfl⟩) x y
        simp only [Nat.cast_one, Bool.false_eq_true, if_false] at e
        rw [e]
        exact defectMatrix_place hom hL hR hS (Finset.mem_coe.1 ht) (Or.inl ⟨rfl, rfl⟩) x y
      · exact hzero
    · refine hsum _ _ _ fun x _ => ?_
      have ht' := hS (Finset.mem_coe.1 ht)
      have e := pureOf_single (S := S) (Finset.mem_Icc.1 ht').1 (b := true) (Or.inr rfl) x x
      simp only [Nat.cast_ofNat, if_true] at e
      rw [e]
      exact defectMatrix_place hom hL hR hS ht' (Or.inr rfl) x x

omit hom in
/-- The corrected bijection carries the operations of one side to those of the other. -/
theorem trident_equation (p u : Bool) (hom : o + 3 ≤ m + 2) (hS : S ⊆ Finset.Icc 1 m)
    (hL : (maximumPoints (o + maxPos false) u S).image
      (Equiv.swap (o + crossPos false) (o + crossPos false + 1)) = T)
    (hR : (maximumPoints (o + maxPos true) u S).image
      (Equiv.swap (o + crossPos true) (o + crossPos true + 1)) = T)
    (g : TridentGen m k o false) (as : List (PureElement m k S)) (g' : TridentGen m k o false) :
    (sideOp p false u hL + otherOp (!p) u hom hR +
      compose (sideOp p false u hL) (correction p u T) +
      compose (correction p u T) (otherOp (!p) u hom hR) + boundary (correction p u T) :
        Family (TridentGen m k o false) (m + 2) (k + 1) T m k S) g as g' = 0 := by
  have hB : boundary (correction (S := S) p u T) g as g' =
      if as = [] then differential (perturbation T p u g g') else 0 := by
    rw [boundary, show evalAt (correction (S := S) p u T) g g' (barD mulCoef diffCoef as) = 0 from
      toFinsupp.injective (by
        rw [evalAt_eq_spread, map_zero]
        exact spread_barD_eq_zero _ _ _ (fun a r => map_zero _) as), add_zero]
    rcases as with _ | ⟨a, r⟩ <;> simp [correction]
  have hFh : compose (sideOp p false u hL) (correction p u T) g as g' =
      ∑ z, sideOp p false u hL g as z * perturbation T p u z g' :=
    splitSum_of_snd _ as fun v a w => Finset.sum_eq_zero fun z _ => mul_zero _
  have hhG : compose (correction p u T) (otherOp (!p) u hom hR) g as g' =
      ∑ z, perturbation T p u g z * otherOp (!p) u hom hR z as g' :=
    splitSum_of_fst _ as fun a v w => Finset.sum_eq_zero fun z _ => zero_mul _
  simp only [Pi.add_apply, hFh, hhG, hB]
  rcases as with _ | ⟨a, _ | ⟨a', r⟩⟩
  · rw [if_pos rfl]
    exact window_defect_nil hom hL hR g g'
  · rw [if_neg (List.cons_ne_nil _ _), add_zero]
    have h := congrFun (congrFun (defectMatrix_eq_zero (p := p) hom hL hR hS (basisElem a)) g) g'
    rw [defectMatrix_apply] at h
    simp only [sideMap_basisElem] at h
    exact h
  · rw [if_neg (List.cons_ne_nil _ _), add_zero]
    simp only [otherOp, sideOp_eq_zero_of_long _ _ _ (show 2 ≤ (a :: a' :: r).length by simp)]
    simp

end BorderedKnot.TridentWindow
