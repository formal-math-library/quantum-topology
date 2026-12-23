/-
Every integral expression in composite fields has a functional.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualTensor
import Canon.Lemmas.QuantisationTheory.BVBFV.TermProduct
import Canon.Lemmas.FieldTheoryResults.BVBFV.Polarisation
import Canon.Lemmas.FieldTheoryResults.BVBFV.RegularFunctional

/-!
# The functional of an integral expression

An integral expression in composite fields has a value on each list of residual variables followed
by composite fields.  These are the values of a formal functional: on the composite fields it is the
polarisation of the expression in the order of its factors.

## Main result

* `FieldTheoryResults.BVBFV.exists_isExpression`.

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open _root_.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n m d k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- The representation and the word of a boundary field. -/
def pointWord : (boundarySpace n N ι aPart).Point → WordKind ι
  | ⟨Sum.inl r, _⟩ => r.2.2.elim
  | ⟨Sum.inr c, _⟩ => (c.1, c.2.1)

/-- The form degree of a boundary field. -/
def pointDegree : (boundarySpace n N ι aPart).Point → ℕ
  | ⟨Sum.inl r, _⟩ => r.2.2.elim
  | ⟨Sum.inr c, _⟩ => c.2.2

/-- A boundary field at the point `i` of the configuration `y`. -/
def pointFactor (i : Fin m) (y : Fin m → N) :
    (boundarySpace n N ι aPart).Point → HomForm (PowerVector n m)
  | ⟨Sum.inl r, _⟩ => r.2.2.elim
  | ⟨Sum.inr c, α⟩ => ⟨c.2.2, pointForm i
      (show ↥(sideForms n N (bif c.1 then aPart else aPartᶜ) c.2.2) from α).1 y⟩

variable [T2Space N] [CompactSpace N]

/-- The factor in front of the integral of an expression on fields of the words `W` and the form
degrees `D`: the weights `u` of the words and the sign that puts the parameters in front. -/
def slotWeight (n m d : ℕ) (u : Fin k → WordKind ι → ℂ) (W : Fin k → WordKind ι) (D : Fin k → ℕ) :
    ℂ :=
  (∏ a, u a (W a)) *
    ((((∑ a, (compositeDegree n (W a).1 (W a).2.1.length - (D a : ℤ)) *
      ((m * n + d + ∑ b ∈ Finset.univ.filter (fun b => b < a), D b : ℕ) : ℤ)).negOnePow :
        ℤˣ) : ℤ) : ℂ)

/-- The value of an expression on boundary fields in the order of its slots. -/
def slotValue (oN : Manifold.Orientation (𝓡 n) N) (u : Fin k → WordKind ι → ℂ)
    (place : Fin k → Fin m) (L : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ)
    (v : Fin k → (boundarySpace n N ι aPart).Point) : ℂ :=
  slotWeight n m d u (fun a => pointWord (v a)) (fun a => pointDegree (v a)) *
    configurationIntegral (emptyOrientation n) oN fun (_ : Fin 0 → Empty) y w =>
      (wedgeValue (⟨d, L y⟩ :: List.ofFn fun a => pointFactor (place a) y (v a))
        (fun r => (w r).2) : ℂ)

omit [T2Space N] [CompactSpace N] in
/-- A boundary field at a point of a configuration is a smooth form there. -/
theorem exists_pointFactor (x : (boundarySpace n N ι aPart).Point) :
    ∃ (q : ℕ) (α : (x : N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ),
      Manifold.IsSmoothForm (𝓡 n) α ∧
        ∀ {m : ℕ} (i : Fin m) (y : Fin m → N), pointFactor i y x = ⟨q, pointForm i α y⟩ := by
  obtain ⟨r | c, α⟩ := x
  · exact r.2.2.elim
  · exact ⟨c.2.2, (show ↥(sideForms n N (bif c.1 then aPart else aPartᶜ) c.2.2) from α).1,
      (show ↥(sideForms n N (bif c.1 then aPart else aPartᶜ) c.2.2) from α).2.1, fun i y => rfl⟩

/-- A form with logarithmic corners times boundary fields is integrable. -/
theorem isConfigurationIntegrable_slot (oN : Manifold.Orientation (𝓡 n) N) (place : Fin k → Fin m)
    {L : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} (hL : IsLogForm L)
    (v : Fin k → (boundarySpace n N ι aPart).Point) :
    IsConfigurationIntegrable (emptyOrientation n) oN fun (_ : Fin 0 → Empty) y w =>
      (wedgeValue (⟨d, L y⟩ :: List.ofFn fun a => pointFactor (place a) y (v a))
        (fun r => (w r).2) : ℂ) := by
  choose q α hα hv using fun a => exists_pointFactor (v a)
  let Ls : List (Σ d : ℕ, (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin d]→L[ℝ] ℝ) :=
    ⟨d, L⟩ :: List.ofFn fun a => ⟨q a, pointForm (place a) (α a)⟩
  have hLs : ∀ f ∈ Ls, IsLogForm f.2 := by
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact hL
    · obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hf
      exact isLogForm_pointForm _ (hα a)
  have h := isConfigurationIntegrable_of_isLogForm oN
    (isLogForm_wedgeForm Ls hLs (0 * (n + 1) + m * n))
  convert h using 1
  funext x y w
  simp only [wedgeForm_apply, Ls, List.map_cons, List.map_ofFn, Function.comp_def, hv]

/-- The values of an updated family as a list. -/
private theorem ofFn_update_take_drop {α : Type*} (f : Fin k → α) (j : Fin k) (x : α) :
    List.ofFn (update f j x) = (List.ofFn f).take j ++ x :: (List.ofFn f).drop (j + 1) := by
  rw [show List.ofFn (update f j x) = (List.ofFn f).set j x from ?_,
    List.set_eq_take_append_cons_drop, if_pos (by simp)]
  refine List.ext_getElem (by simp) fun i h _ => ?_
  simp [List.getElem_set, update_apply, Fin.ext_iff, eq_comm]

section Linear

variable (oN : Manifold.Orientation (𝓡 n) N) (u : Fin k → WordKind ι → ℂ) (place : Fin k → Fin m)
    {L : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ}

/-- The value with one field replaced. -/
theorem exists_slotValue_update (v : Fin k → (boundarySpace n N ι aPart).Point) (j : Fin k)
    (c : FieldKind ι) : ∃ z : ℂ, ∀ α : ↥(sideForms n N (bif c.1 then aPart else aPartᶜ) c.2.2),
      slotValue oN u place L (update v j ⟨Sum.inr c, α⟩) = z *
        configurationIntegral (emptyOrientation n) oN fun (_ : Fin 0 → Empty) y w =>
          (wedgeValue ((⟨d, L y⟩ :: (List.ofFn fun a => pointFactor (place a) y (v a)).take j) ++
            ⟨c.2.2, pointForm (place j) α.1 y⟩ ::
              (List.ofFn fun a => pointFactor (place a) y (v a)).drop (j + 1))
                (fun r => (w r).2) : ℂ) := by
  refine ⟨slotWeight n m d u (update (fun a => pointWord (v a)) j (c.1, c.2.1))
    (update (fun a => pointDegree (v a)) j c.2.2), fun α => ?_⟩
  have hw : (fun a => pointWord (update v j ⟨Sum.inr c, α⟩ a)) =
      update (fun a => pointWord (v a)) j (c.1, c.2.1) :=
    funext fun a => apply_update (fun _ => pointWord) v j _ a
  have hd : (fun a => pointDegree (update v j ⟨Sum.inr c, α⟩ a)) =
      update (fun a => pointDegree (v a)) j c.2.2 :=
    funext fun a => apply_update (fun _ => pointDegree) v j _ a
  have hf : ∀ y : Fin m → N, (fun a => pointFactor (place a) y (update v j ⟨Sum.inr c, α⟩ a)) =
      update (fun a => pointFactor (place a) y (v a)) j ⟨c.2.2, pointForm (place j) α.1 y⟩ :=
    fun y => funext fun a => apply_update (fun a => pointFactor (place a) y) v j _ a
  rw [slotValue, hw, hd]
  refine congrArg (_ * ·) (congrArg _ (funext fun x => funext fun y => funext fun w => ?_))
  rw [hf, ofFn_update_take_drop, List.cons_append]

/-- The integrand with one field replaced is integrable. -/
theorem isConfigurationIntegrable_slot_update (hL : IsLogForm L)
    (v : Fin k → (boundarySpace n N ι aPart).Point) (j : Fin k) (c : FieldKind ι)
    (α : ↥(sideForms n N (bif c.1 then aPart else aPartᶜ) c.2.2)) :
    IsConfigurationIntegrable (emptyOrientation n) oN fun (_ : Fin 0 → Empty) y w =>
      (wedgeValue ((⟨d, L y⟩ :: (List.ofFn fun a => pointFactor (place a) y (v a)).take j) ++
        ⟨c.2.2, pointForm (place j) α.1 y⟩ ::
          (List.ofFn fun a => pointFactor (place a) y (v a)).drop (j + 1))
            (fun r => (w r).2) : ℂ) := by
  have h := isConfigurationIntegrable_slot oN place hL (update v j ⟨Sum.inr c, α⟩)
  convert h using 1
  funext x y w
  rw [show (fun a => pointFactor (place a) y (update v j ⟨Sum.inr c, α⟩ a)) =
      update (fun a => pointFactor (place a) y (v a)) j ⟨c.2.2, pointForm (place j) α.1 y⟩ from
    funext fun a => apply_update (fun a => pointFactor (place a) y) v j _ a,
    ofFn_update_take_drop, List.cons_append]

/-- The value is additive in each field. -/
theorem slotValue_update_add (hL : IsLogForm L) (v : Fin k → (boundarySpace n N ι aPart).Point)
    (j : Fin k) (i : (boundarySpace n N ι aPart).Index)
    (α α' : (boundarySpace n N ι aPart).space i) :
    slotValue oN u place L (update v j ⟨i, α + α'⟩) =
      slotValue oN u place L (update v j ⟨i, α⟩) + slotValue oN u place L (update v j ⟨i, α'⟩) := by
  obtain r | c := i
  · exact r.2.2.elim
  obtain ⟨z, hz⟩ := exists_slotValue_update oN u place (L := L) v j c
  have hi := isConfigurationIntegrable_slot_update oN place hL v j c
  refine (hz _).trans (Eq.trans ?_ (congrArg₂ (· + ·) (hz α) (hz α')).symm)
  rw [← mul_add, ← configurationIntegral_add (hi α) (hi α')]
  refine congrArg (z * ·) (congrArg _ (funext fun x => funext fun y => funext fun w => ?_))
  rw [← Complex.ofReal_add, ← _root_.BVBFV.wedgeValue_add]
  rfl

/-- The value is homogeneous in each field. -/
theorem slotValue_update_smul (v : Fin k → (boundarySpace n N ι aPart).Point)
    (j : Fin k) (i : (boundarySpace n N ι aPart).Index) (r : ℝ)
    (α : (boundarySpace n N ι aPart).space i) :
    slotValue oN u place L (update v j ⟨i, r • α⟩) =
      r • slotValue oN u place L (update v j ⟨i, α⟩) := by
  obtain s | c := i
  · exact s.2.2.elim
  obtain ⟨z, hz⟩ := exists_slotValue_update oN u place (L := L) v j c
  refine (hz _).trans (Eq.trans ?_ (congrArg (r • ·) (hz α)).symm)
  rw [Complex.real_smul, mul_left_comm]
  refine congrArg (z * ·) (Eq.trans ?_ (Supplements.configurationIntegral_const_mul _ _))
  refine congrArg _ (funext fun x => funext fun y => funext fun w => ?_)
  rw [← Complex.ofReal_mul, ← _root_.BVBFV.wedgeValue_smul]
  rfl

/-- The value of an expression on lists of fields. -/
def slotList (oN : Manifold.Orientation (𝓡 n) N) (u : Fin k → WordKind ι → ℂ)
    (place : Fin k → Fin m) (L : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ)
    (l : List (boundarySpace n N ι aPart).Point) : ℂ :=
  if h : l.length = k then slotValue oN u place L fun a => l.get (a.cast h.symm) else 0

/-- Its value on a list of the right length. -/
theorem slotList_ofFn (v : Fin k → (boundarySpace n N ι aPart).Point) :
    slotList oN u place L (List.ofFn v) = slotValue oN u place L v := by
  rw [slotList, dif_pos (List.length_ofFn)]
  exact congrArg _ (funext fun a => by simp)

/-- Its value on other lists. -/
theorem slotList_of_length_ne {l : List (boundarySpace n N ι aPart).Point} (h : l.length ≠ k) :
    slotList oN u place L l = 0 :=
  dif_neg h

/-- The polarised value of an expression is a formal function of the fields. -/
theorem polarisation_slotList_mem (hL : IsLogForm L) :
    polarisation (slotList (aPart := aPart) oN u place L) ∈
      formalFunctions (boundarySpace n N ι aPart) ℂ := by
  refine polarisation_mem_formalFunctions (fun pre post i α α' => ?_) fun pre post i r α => ?_
  · obtain ⟨k', w, j, hw⟩ := exists_append_cons_eq_ofFn_update pre post
      (⟨i, α⟩ : (boundarySpace n N ι aPart).Point)
    rw [hw, hw, hw]
    by_cases h : k' = k
    · subst h
      rw [slotList_ofFn, slotList_ofFn, slotList_ofFn, slotValue_update_add oN u place hL]
    · rw [slotList_of_length_ne, slotList_of_length_ne, slotList_of_length_ne, add_zero] <;>
        simpa using h
  · obtain ⟨k', w, j, hw⟩ := exists_append_cons_eq_ofFn_update pre post
      (⟨i, α⟩ : (boundarySpace n N ι aPart).Point)
    rw [hw, hw]
    by_cases h : k' = k
    · subst h
      rw [slotList_ofFn, slotList_ofFn, slotValue_update_smul]
    · rw [slotList_of_length_ne, slotList_of_length_ne, smul_zero] <;> simpa using h

end Linear

/-- **Every integral expression has a functional**, if its form has logarithmic corners, so that the
integrals converge.  Its dependence on the residual fields may be any formal function. -/
theorem exists_isExpression (oN : Manifold.Orientation (𝓡 n) N)
    {E : List (compositeSpace n N ι ρ aPart deg).Point → ℂ}
    (hE : E ∈ formalFunctions (compositeSpace n N ι ρ aPart deg) ℂ)
    (hE' : ∀ l, (∃ x ∈ l, CompositeIndex.block? x.1 ≠ none) → E l = 0) (I : Fin k → WordKind ι)
    (place : Fin k → Fin m) {L : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ}
    (hL : IsLogForm L) :
    ∃ F : List (compositeSpace n N ι ρ aPart deg).Point → ℂ,
      IsExpression oN (fun r => E (r.map residualVariable)) I place L F := by
  let u : Fin k → WordKind ι → ℂ := fun a => wordWeight n (I a).1 (I a).2.1.get
  refine ⟨withResidual E (polarisation (slotList oN u place L)), mul_mem hE
    (comap_mem fieldProjection (polarisation_slotList_mem oN u place hL)), fun r k' c q β => ?_⟩
  rw [variableList_eq_append, withResidual_append hE']
  refine congrArg (_ * ·) ((polarisation_ofFn _ _).trans ?_)
  by_cases h : k' = k
  · subst h
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [slotList_ofFn, mul_assoc]
    refine congrArg (_ * ·) (Eq.trans ?_ (mul_assoc _ _ _))
    rfl
  · have : IsEmpty (Fin k' ≃ Fin k) := ⟨fun e => h (Fin.equiv_iff_eq.1 ⟨e⟩)⟩
    refine (Finset.sum_eq_zero fun π _ => ?_).trans (Finset.sum_of_isEmpty _).symm
    rw [slotList_of_length_ne _ _ _ (by simpa using h), mul_zero]

end FieldTheoryResults.BVBFV
