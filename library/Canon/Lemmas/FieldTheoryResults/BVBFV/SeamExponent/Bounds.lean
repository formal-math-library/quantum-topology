/-
The pairing along a seam of sums over graphs vanishes on many variables in no component.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualImage
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.ManyFields
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.SlotRight

/-!
# Many variables in no component along a seam

Take sums over graphs on both sides of a seam, in which residual coordinates of the first piece and
fields of one letter of the second one lie in no component of one boundary vertex and its leaf.  The
integral over the fields on the seam vanishes at each order in the vertices as soon as these
variables and the residual coordinates of the second piece are many together: the insertions at the
vertices and at the other boundary fields carry boundedly many of them.

## Main results

* `QuantisationTheory.BVBFV.countP_isResidualVariable_le`: a residual coordinate is carried by one
  insertion.
* `BVBFV.coeff_eq_zero_of_isSeamIntegral_markedSum`: **the integral vanishes.**
-/

open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {l : List (G.variables ι).Point} {inA : Bool}

/-- The letters of a list are those of the two parts of the boundary. -/
theorem letterCount_eq (l : List (G.variables ι).Point) :
    letterCount l = (l.map (sideWeight true)).sum + (l.map (sideWeight false)).sum := by
  rw [letterCount, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  unfold sideWeight
  rcases CompositeIndex.block? x.1 with _ | ⟨_ | _, I⟩ <;> simp

/-- Composite fields have at most all the letters. -/
theorem sum_compositeWeight_le (l : List (G.variables ι).Point) :
    (l.map compositeWeight).sum ≤ letterCount l := by
  refine List.sum_le_sum fun x _ => ?_
  unfold compositeWeight
  rcases CompositeIndex.block? x.1 with _ | ⟨b, I⟩
  · exact Nat.zero_le _
  · dsimp only [Option.getD_some]
    split_ifs <;> omega

/-- Residual coordinates have no letters. -/
theorem sum_sideWeight_of_residual (h : ∀ x ∈ l, isResidualVariable x) (b : Bool) :
    (l.map (sideWeight b)).sum = 0 := by
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  have hx := h x hx
  unfold isResidualVariable at hx
  unfold sideWeight
  rw [Option.isNone_iff_eq_none.1 hx]

/-- Fields of one letter in one part of the boundary have one letter each. -/
theorem sum_sideWeight_of_letter (h : ∀ x ∈ l, isLetterVariable inA x) (b : Bool) :
    (l.map (sideWeight b)).sum = if inA = b then l.length else 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    unfold isLetterVariable at hx
    unfold sideWeight
    split at hx
    next c I e =>
      obtain ⟨rfl, hI⟩ := of_decide_eq_true hx
      split_ifs <;> simp [hI, add_comm]
    next => simp at hx

/-- Fields of one letter are no composite fields. -/
theorem sum_compositeWeight_of_letter (h : ∀ x ∈ l, isLetterVariable inA x) :
    (l.map compositeWeight).sum = 0 := by
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  have hx := h x hx
  unfold isLetterVariable at hx
  unfold compositeWeight
  split at hx
  next c I e => exact if_pos (of_decide_eq_true hx).2
  next => simp at hx

/-- Fields of one letter are no residual coordinates. -/
theorem countP_isResidualVariable_of_letter (h : ∀ x ∈ l, isLetterVariable inA x) :
    l.countP isResidualVariable = 0 :=
  List.countP_eq_zero.2 fun x hx hr => by
    have hx := h x hx
    unfold isResidualVariable at hr
    unfold isLetterVariable at hx
    rw [Option.isNone_iff_eq_none.1 hr] at hx
    exact Bool.false_ne_true hx

/-- **Each residual coordinate is carried by one insertion**, at a bulk vertex or at a boundary
field. -/
theorem countP_isResidualVariable_le {k : ℕ} {τ : Fin k → V.Monomial}
    {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hP : IsGraph V G τ l P) :
    l.countP isResidualVariable ≤ ∑ v, V.arity (τ v) + letterCount l := by
  classical
  rw [← card_filter_get, ← Finset.card_image_of_injective _
    (Sum.inr_injective (α := HalfEdge V G τ l))]
  refine (Finset.card_le_card fun x hx => ?_).trans
    ((Finset.card_image_le (s := Finset.univ) (f := P)).trans ?_)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨g, hg⟩ := (hP.2.2 a (by
      simpa [isResidualVariable, Option.isNone_iff_eq_none] using ha)).exists
    exact Finset.mem_image.2 ⟨g, Finset.mem_univ _, hg⟩
  · rw [Finset.card_univ, Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Nat.add_le_add_left (sum_blockAt_le (List.Sublist.refl l)) _

/-- **Too many residual coordinates** for the vertices and the boundary fields. -/
theorem coeff_markedSum_eq_zero_of_manyResidual [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M]
    [CompactSpace M] [T2Space N] [CompactSpace N] {oM : Manifold.Orientation (𝓡∂ (n + 1)) M}
    {oN : Manifold.Orientation (𝓡 n) N} {K : ℕ} (ys l : List (G.variables ι).Point)
    (h : K * maxArity V + letterCount (ys ++ l) < (ys ++ l).countP isResidualVariable) :
    PowerSeries.coeff K (markedSum oM oN V ys l) = 0 := by
  classical
  set L := ys.map (·, PairMark.single) ++ l.map (·, PairMark.free) with hL
  rw [markedSum, ← hL, seamMarked, markedState, PowerSeries.coeff_mk]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun P hP => ?_)
  exfalso
  have h1 := countP_isResidualVariable_le (Finset.mem_filter.1 hP).2.1
  have h2 := sum_arity_le (V := V) τ
  rw [show L.map Prod.fst = ys ++ l by simp [hL, Function.comp_def]] at h1
  omega

end QuantisationTheory.BVBFV

namespace BVBFV

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M} {ι : Type} [Fintype ι]
  {W₂ : ResidualSpace M₂} {W₁ : ResidualSpace M₁} {V₂ : Interaction n M₂.M ι}
  {V₁ : Interaction n M₁.M ι} {P a : List (W₂.gaugeData.variables ι).Point}
  {Q ys c : List (W₁.gaugeData.variables ι).Point} {w : StateRing} {K : ℕ}

/-- **The integral along a seam of two sums over graphs vanishes** at each order on many residual
coordinates `P` of the first piece and fields `Q` of the second one in no component, together with
residual coordinates `ys` of the second piece. -/
theorem coeff_eq_zero_of_isSeamIntegral_markedSum
    (hw : IsSeamIntegral G (markedSum M₂.orientation M₂.boundaryOrientation V₂ P)
      (markedSum M₁.orientation M₁.boundaryOrientation V₁ Q) a (ys ++ c) w)
    (hP : ∀ x ∈ P, isResidualVariable x) (hQ : ∀ x ∈ Q, isLetterVariable true x)
    (ha : ∀ x ∈ a, ¬ isResidualVariable x) (hys : ∀ x ∈ ys, isResidualVariable x)
    (h : 3 * (K * (maxArity V₂ + maxArity V₁) + letterCount a + letterCount c) <
      P.length + Q.length + ys.length) :
    PowerSeries.coeff K w = 0 := by
  refine (isSeamIntegral_iff.1 hw).coeff_eq_zero fun k i => ?_
  by_contra hne
  push Not at hne
  obtain ⟨⟨p₂, β₂, K₂, hK₂, h₂⟩, p₁, β₁, K₁, hK₁, h₁⟩ := hne
  set S₂ : List (W₂.gaugeData.variables ι).Point := sideVariables W₂.deg false i β₂
  set S₁ : List (W₁.gaugeData.variables ι).Point := sideVariables W₁.deg true i β₁
  have hS₂ : ∀ x ∈ S₂, isLetterVariable false x := fun x hx => by
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx
    rfl
  have hS₁ : ∀ x ∈ S₁, isLetterVariable true x := fun x hx => by
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx
    rfl
  have l₂ : S₂.length = k := List.length_ofFn
  have l₁ : S₁.length = k := List.length_ofFn
  have e₁ := mt (coeff_markedSum_eq_zero_of_residual P (S₂ ++ a)) h₂
  have e₂ := mt (coeff_markedSum_eq_zero_of_manyLetters false P (S₂ ++ a)) h₂
  have e₃ := mt (coeff_markedSum_eq_zero_of_letter true Q (S₁ ++ (ys ++ c))) h₁
  have e₄ := mt (coeff_markedSum_eq_zero_of_manyResidual Q (S₁ ++ (ys ++ c))) h₁
  have g₁ := sum_compositeWeight_le P
  have g₂ := sum_compositeWeight_le a
  have g₃ : a.countP isResidualVariable = 0 := List.countP_eq_zero.2 ha
  have g₄ := Nat.mul_le_mul_right (maxArity V₂) hK₂
  have g₅ := Nat.mul_le_mul_right (maxArity V₁) hK₁
  rw [List.countP_eq_length.2 hP] at e₁
  rw [List.countP_eq_length.2 hQ] at e₃
  simp only [letterCount_eq, List.map_append, List.sum_append, List.countP_append,
    sum_sideWeight_of_residual hP, sum_sideWeight_of_residual hys, sum_sideWeight_of_letter hQ,
    sum_sideWeight_of_letter hS₂, sum_sideWeight_of_letter hS₁, sum_compositeWeight_of_letter hS₂,
    countP_isResidualVariable_of_letter hS₂, g₃, List.countP_eq_length.2 hP,
    List.countP_eq_length.2 hS₂, List.countP_eq_length.2 hys, l₂, l₁, mul_add, Bool.not_true,
    Bool.not_false, if_true, if_false, Bool.false_eq_true, reduceCtorEq] at e₁ e₂ e₃ e₄ h g₁ g₂
  omega

end BVBFV

end
