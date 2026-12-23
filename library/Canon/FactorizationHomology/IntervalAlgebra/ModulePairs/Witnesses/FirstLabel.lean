/-
The first labels on an interval are the algebra that the monoid of first labels gives.
-/
import Canon.FactorizationHomology.IntervalAlgebra.AssocRL.Witnesses.FirstLabel
import Canon.FactorizationHomology.IntervalAlgebra.ModulePairs
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence

/-!
# The algebra on an interval of the monoid of first labels

The monoid of first labels, with itself as a module at each side, is an algebra over `AssocRL` in sets
with the cartesian product.  The algebra on an interval `J` that it gives sends a disc-like open subset
to the set of labellings of its components, and an inclusion to the map that labels a component of the
larger set by the first label in it.

## Main results

* `ComparisonTheorems.IntervalAlgebra.isAlgebraOf_firstLabel`
* `ComparisonTheorems.IntervalAlgebra.not_isAlgebraOf_reverse`: it is not the algebra that the opposite
  monoid gives.
-/

open CategoryTheory SSet Simplicial Set InfinityCat FactorizationHomology

namespace ComparisonTheorems.IntervalAlgebra

open AssocRL FactorizationHomology.IntervalOp

variable {S : Type} {J : Set ℝ}

/-- The constant labelling of `U` by `a` has the label `s` at `t` when `t` lies in `U` and `a` is
`s`. -/
theorem constLabelling_eq_some_iff {U : Set ℝ} {a : Option S} {t : ℝ} {s : S} :
    (constLabelling U a).1 t = some s ↔ t ∈ U ∧ a = some s := by
  by_cases ht : t ∈ U
  · rw [constLabelling_apply a ht, and_iff_right ht]
  · rw [(constLabelling U a).2.eq_none ht]
    simp [ht]

/-- For intervals in one interval, the first label along the line is the first in the list of the
labels. -/
theorem firstLab_eq_constLabelling {X Y : IntervalFam.{0} J} (f : X ⟶ Y) (j : Fin Y.card)
    (x : ∀ i, f.1.map i = some j → Option S) :
    firstLab (Y.mem j) (famRel f.1.map j fun i hi => constLabelling (X.mem i) (x i hi)) =
      (constLabelling (Y.mem j) (firstOf f.1.map j (f.1.fibre j) x)).1 := by
  have hY : (Y.mem j).OrdConnected := (Y.down.2 j).2.2.2.1
  have key : ∀ t' ∈ Y.mem j, ∀ s, firstOf f.1.map j (f.1.fibre j) x = some s →
      IsFirst (Y.mem j) (famRel f.1.map j fun i hi => constLabelling (X.mem i) (x i hi)) t' s := by
    intro t' ht' s hs
    obtain ⟨l₁, i, l₂, hl, ⟨hi, hxi⟩, hl₁⟩ := firstOf_eq_some_iff.1 hs
    obtain ⟨t, ht⟩ := (X.down.2 i).2.2.1
    have hp := f.2.2 j
    rw [hl, List.pairwise_append] at hp
    refine ⟨t, hY.uIcc_subset (f.2.1 i j hi ht) ht', ⟨i, hi, constLabelling_eq_some_iff.2 ⟨ht, hxi⟩⟩,
      fun u s' hut _ ⟨i', hi', hu⟩ => ?_⟩
    obtain ⟨hu, hxi'⟩ := constLabelling_eq_some_iff.1 hu
    have hmem := f.1.mem_fibre.2 hi'
    rw [hl, List.mem_append, List.mem_cons] at hmem
    obtain h | rfl | h := hmem
    · exact nomatch (hl₁ i' h hi').symm.trans hxi'
    · exact Option.some_inj.1 (hxi'.symm.trans hxi)
    · exact absurd (List.rel_of_pairwise_cons hp.2.1 h t ht u hu) hut.not_gt
  funext t'
  refine Option.ext fun s => ?_
  rw [firstLab_eq_some_iff, constLabelling_eq_some_iff]
  refine ⟨fun h => ?_, fun ⟨ht', hs⟩ => key t' ht' s hs⟩
  obtain ⟨t, ht, ⟨i, hi, hit⟩, -⟩ := id h
  refine ⟨ht right_mem_uIcc, ?_⟩
  cases h₀ : firstOf f.1.map j (f.1.fibre j) x with
  | none =>
    exact nomatch (firstOf_eq_none_iff.1 h₀ i (f.1.mem_fibre.2 hi) hi).symm.trans
      (constLabelling_eq_some_iff.1 hit).2
  | some s₀ => exact congrArg some ((key t' (ht right_mem_uIcc) s₀ h₀).unique h)

variable (S J)

/-- The labels of families of intervals, as constant labellings of the intervals. -/
noncomputable def constants : IntervalFam.toOperators.{0} J ⋙ firstLabels S ⟶
    IntervalFam.toFam J ⋙ Fam.labelFunctor S J where
  app X := ⟨some, fun j x => constLabelling (X.mem j) (x j rfl)⟩
  naturality _ _ f := TypeProd.hom_ext (funext fun i => Option.bind_fun_some (f.1.map i))
    fun j x => Subtype.ext (firstLab_eq_constLabelling f j fun i hi => x i (by
      change (f.1.map i).bind some = _
      rw [hi]
      rfl)).symm

/-- A labelling of an interval is constant. -/
theorem isIso_constants_app (X : IntervalFam.{0} J) : IsIso ((constants S J).app X) := by
  refine TypeProd.isIso_of_bijective _ rfl fun j => ?_
  obtain ⟨-, ⟨t, ht⟩, hX, -⟩ := (X.down.2 j).2
  refine ⟨fun x y h => funext fun i => funext fun hi => ?_, fun g => ⟨fun _ _ => g.1 t, ?_⟩⟩
  · obtain rfl := Option.some.inj hi
    exact (constLabelling_apply (x i rfl) ht).symm.trans ((congrArg (fun g => g.1 t) h).trans
      (constLabelling_apply (y i rfl) ht))
  · refine Subtype.ext (funext fun u => ?_)
    by_cases hu : u ∈ X.mem j
    · exact (constLabelling_apply (g.1 t) hu).trans (g.2.2 t u (hX.uIcc_subset ht hu))
    · exact ((constLabelling (X.mem j) (g.1 t)).2.eq_none hu).trans (g.2.eq_none hu).symm

theorem areNaturallyEquivalentOver_firstLabels : AreNaturallyEquivalentOver TypeProd.proj
    (nerveMap (IntervalFam.toOperators.{0} J) ≫ nerveMap (firstLabels S))
    (IntervalFam.discs J ≫ firstLabel S J) := by
  have := TypeProd.isCoCartesianFibration_proj.1
  exact areNaturallyEquivalentOver_of_transformation (nerveHomotopy (constants S J))
    (ι₀_nerveHomotopy _) (ι₁_nerveHomotopy _)
    ((nerveHomotopy_comp_nerveMap_eq_whiskerRight (constants S J) TypeProd.index).trans
      (nerveHomotopy_id (IntervalFam.toOperators.{0} J ⋙ Operators.forget)))
    ((isInvertibleTransformation_nerveHomotopy_iff _).2 (isIso_constants_app S J))

/-- The algebra on an interval that the monoid of first labels gives, with itself as a module at each
side, is the labelling of components with the product along the interval. -/
theorem isAlgebraOf_firstLabel :
    IsAlgebraOf J TypeProd.proj (nerveMap (firstLabels S)) (firstLabel S J) :=
  ⟨isOperadMap_firstLabels S, isSymMonFunctor_firstLabel S J, fun U U' h => by
    obtain ⟨k, I, I', hI, hd, rfl, rfl⟩ := id h
    exact isInvertibleEdge_map_inclEdge_firstLabel
      (fun i => ⟨(hI i).1, (hI i).2.1, (hI i).2.2.1⟩) hd _ _ _,
    areNaturallyEquivalentOver_firstLabels S J⟩

variable {J}

/-- An open interval inside `(-1, 1)` is a basic interval of `J`. -/
theorem isBasic_Ioo (hJ : Ioo (-1) 1 ⊆ J) {a b : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    IsBasic J (Ioo a b) :=
  ⟨(Ioo_subset_Ioo ha hb).trans hJ, nonempty_Ioo.2 hab, ordConnected_Ioo, ⟨Ioo a b, isOpen_Ioo,
    (inter_eq_left.2 ((Ioo_subset_Ioo ha hb).trans hJ)).symm⟩,
    fun h => (isCompact_Ioo_iff.1 h).not_gt hab⟩

/-- An open interval inside `(-1, 1)` has the colour `M`. -/
theorem colour_Ioo (hJ : Ioo (-1) 1 ⊆ J) {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) :
    IntervalFam.colour J (Ioo a b) = .M := by
  rw [IntervalFam.colour, if_neg, if_neg]
  · rintro ⟨x, hx, h⟩
    have := h.2 (hJ (show (x + 1) / 2 ∈ Ioo (-1) 1 by constructor <;> linarith [hx.1, hx.2]))
    linarith [hx.2]
  · rintro ⟨x, hx, h⟩
    have := h.2 (hJ (show (x - 1) / 2 ∈ Ioo (-1) 1 by constructor <;> linarith [hx.1, hx.2]))
    linarith [hx.1]

/-- The labelling of components with the product along the interval is not the algebra that the
opposite monoid gives, with `L` and `R` exchanged. -/
theorem not_isAlgebraOf_reverse (hJ : Ioo (-1) 1 ⊆ J) : ¬ IsAlgebraOf J TypeProd.proj
    (nerveMap (Operators.reverse ⋙ firstLabels Bool)) (firstLabel Bool J) := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨α, hα⟩ := TypeProd.exists_iso_of_areNaturallyEquivalentOver
    (F := IntervalFam.toOperators.{0} J ⋙ Operators.reverse ⋙ firstLabels Bool)
    (G := IntervalFam.toOperators.{0} J ⋙ firstLabels Bool)
    (CatTransfer.areNaturallyEquivalentOver_trans TypeProd.isCoCartesianFibration_proj h
      (CatTransfer.areNaturallyEquivalentOver_symm TypeProd.isCoCartesianFibration_proj
        (areNaturallyEquivalentOver_firstLabels Bool J)))
  let X : IntervalFam.{0} J := ⟨2, ![⟨Ioo (-1) 0, isBasic_Ioo hJ le_rfl (by simp) (by simp)⟩,
    ⟨Ioo 0 1, isBasic_Ioo hJ (by simp) (by simp) le_rfl⟩]⟩
  let Y : IntervalFam.{0} J := ⟨1, fun _ => ⟨Ioo (-1) 1, isBasic_Ioo hJ le_rfl (by simp) le_rfl⟩⟩
  have hX : ∀ i : Fin 2, X.colours.colour i = .M := Fin.forall_fin_two.2
    ⟨colour_Ioo hJ le_rfl (by simp), colour_Ioo hJ (by simp) le_rfl⟩
  let f : X ⟶ Y := ⟨⟨(fun _ => some 0, fun _ => [0, 1]), fun j =>
      ⟨(by decide : ([0, 1] : List (Fin 2)).Nodup),
        fun i => ⟨fun _ => congrArg some (Subsingleton.elim (α := Fin 1) 0 j),
          fun _ => (by decide : ∀ i : Fin 2, i ∈ [0, 1]) i⟩,
        fun i _ => ⟨.inl (hX i), fun h => absurd ((hX i).symm.trans h) (by decide),
          fun h => absurd ((hX i).symm.trans h) (by decide)⟩⟩⟩,
    fun i _ _ => (Fin.forall_fin_two.2 ⟨Ioo_subset_Ioo_right (by simp),
      Ioo_subset_Ioo_left (by simp)⟩ : ∀ i : Fin 2, X.mem i ⊆ Ioo (-1) 1) i,
    fun _ => List.pairwise_pair.2 fun x hx x' hx' => hx.2.trans hx'.1⟩
  exact isEmpty_iso_reverse (IntervalFam.toOperators J) f (by decide : (1 : Fin 2) ≠ 0)
    (j := (0 : Fin 1)) rfl α hα

end ComparisonTheorems.IntervalAlgebra
