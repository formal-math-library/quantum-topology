/-
The summands and the entries of the tensor product of two complexes of tangles.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.AboveFunctoriality
import Canon.Lemmas.BarNatan.JonesWenzl.StackFunctors

/-!
# Entries of a product of two complexes of tangles

A summand of `BarNatan.stackComplex` is a stack of a summand of each factor, and the entry
between two of them is `d ⊗ 1` plus the sign of the upper degree times `1 ⊗ d`.

## Main results

* `BarNatan.stackComplex_d_apply`: this formula.
* `BarNatan.summandId_stackComplex`: the entries of the identity of a product.
* `BarNatan.stackComplexMapIso`, `BarNatan.nonempty_homotopyEquiv_stackComplex`: the product
  respects isomorphisms and homotopy equivalences of both factors.
-/

open CategoryTheory Limits

noncomputable section

namespace BarNatan

variable {R : Type} [CommRing R] {a b c : ℕ}

section Bilinear

variable {X X' : ShiftedDotted R (b + c)} {Y Y' : ShiftedDotted R (a + b)}

/-- Stacking on a zero upper morphism gives zero. -/
theorem stackMap_zero_left (g : Y ⟶ Y') : stackMap (0 : X ⟶ X') g = 0 :=
  (AddMonoidHom.mk' (fun f : X ⟶ X' => stackMap f g) fun f f' => stackMap_add_left f f' g).map_zero

/-- Stacking on a zero lower morphism gives zero. -/
theorem stackMap_zero_right (f : X ⟶ X') : stackMap f (0 : Y ⟶ Y') = 0 :=
  (AddMonoidHom.mk' (fun g : Y ⟶ Y' => stackMap f g) (stackMap_add_right f)).map_zero

/-- Stacking commutes with integer multiples of the upper morphism. -/
theorem stackMap_zsmul_left (m : ℤ) (f : X ⟶ X') (g : Y ⟶ Y') :
    stackMap (m • f) g = m • stackMap f g :=
  map_zsmul (AddMonoidHom.mk' (fun f : X ⟶ X' => stackMap f g) fun f f' =>
    stackMap_add_left f f' g) m f

/-- Stacking commutes with integer multiples of the lower morphism. -/
theorem stackMap_zsmul_right (m : ℤ) (f : X ⟶ X') (g : Y ⟶ Y') :
    stackMap f (m • g) = m • stackMap f g :=
  map_zsmul (AddMonoidHom.mk' (fun g : Y ⟶ Y' => stackMap f g) (stackMap_add_right f)) m g

end Bilinear

variable {sh : ComplexShape ℤ} {X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
  {Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh}

/-- The upper one of a choice of summands of two factors. -/
def upperSummand (z : ∀ i, ComplexSummand (stackFamily X Y i)) : ComplexSummand X := z 0

/-- The lower one of a choice of summands of two factors. -/
def lowerSummand (z : ∀ i, ComplexSummand (stackFamily X Y i)) : ComplexSummand Y := z 1

/-- A summand of each factor as a choice of summands. -/
def pairSummand (x : ComplexSummand X) (y : ComplexSummand Y) :
    ∀ i, ComplexSummand (stackFamily X Y i)
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y

/-- A choice of summands is determined by its two members. -/
theorem summands_ext {z w : ∀ i, ComplexSummand (stackFamily X Y i)}
    (h₀ : upperSummand z = upperSummand w) (h₁ : lowerSummand z = lowerSummand w) : z = w := by
  funext i
  match i with
  | ⟨0, _⟩ => exact h₀
  | ⟨1, _⟩ => exact h₁

/-- The contents of the two holes at a choice of summands, as a pair. -/
def summandSlotsIso (z : ∀ i, ComplexSummand (stackFamily X Y i)) :
    (fun i => ((stackFamily X Y i).X (z i).1).X (z i).2) ≅
      stackSlots ((X.X (upperSummand z).1).X (upperSummand z).2)
        ((Y.X (lowerSummand z).1).X (lowerSummand z).2) where
  hom
    | ⟨0, _⟩ => 𝟙 _
    | ⟨1, _⟩ => 𝟙 _
  inv
    | ⟨0, _⟩ => 𝟙 _
    | ⟨1, _⟩ => 𝟙 _
  hom_inv_id := by
    funext i
    match i with
    | ⟨0, _⟩ => exact Category.id_comp (𝟙 ((X.X (upperSummand z).1).X (upperSummand z).2))
    | ⟨1, _⟩ => exact Category.id_comp (𝟙 ((Y.X (lowerSummand z).1).X (lowerSummand z).2))
  inv_hom_id := by
    funext i
    match i with
    | ⟨0, _⟩ => exact Category.id_comp (𝟙 ((X.X (upperSummand z).1).X (upperSummand z).2))
    | ⟨1, _⟩ => exact Category.id_comp (𝟙 ((Y.X (lowerSummand z).1).X (lowerSummand z).2))

/-- The value of stacking at a choice of summands is the stack of the upper and the lower one. -/
def stackSummandIso (z : ∀ i, ComplexSummand (stackFamily X Y i)) :
    (stackOp a b c R).obj (fun i => ((stackFamily X Y i).X (z i).1).X (z i).2) ≅
      stackObj ((X.X (upperSummand z).1).X (upperSummand z).2)
        ((Y.X (lowerSummand z).1).X (lowerSummand z).2) :=
  (stackOp a b c R).mapIso (summandSlotsIso z)

/-- Morphisms of the two holes go to stacked morphisms of the two summands. -/
theorem map_comp_stackSummandIso (z w : ∀ i, ComplexSummand (stackFamily X Y i))
    (φ : (fun i => ((stackFamily X Y i).X (z i).1).X (z i).2) ⟶
      fun i => ((stackFamily X Y i).X (w i).1).X (w i).2)
    (f : (X.X (upperSummand z).1).X (upperSummand z).2 ⟶
      (X.X (upperSummand w).1).X (upperSummand w).2)
    (g : (Y.X (lowerSummand z).1).X (lowerSummand z).2 ⟶
      (Y.X (lowerSummand w).1).X (lowerSummand w).2) (h₀ : φ 0 = f) (h₁ : φ 1 = g) :
    (stackOp a b c R).map φ ≫ (stackSummandIso w).hom =
      (stackSummandIso z).hom ≫ stackMap f g := by
  subst h₀ h₁
  refine ((stackOp a b c R).map_comp _ _).symm.trans
    (Eq.trans (congrArg (stackOp a b c R).map ?_) ((stackOp a b c R).map_comp _ _))
  exact stackSlots_hom_ext ((Category.comp_id (φ 0)).trans (Category.id_comp (φ 0)).symm)
    ((Category.comp_id (φ 1)).trans (Category.id_comp (φ 1)).symm)

/-- The two degrees of a summand of a product add up to its degree. -/
theorem upperSummand_add_lowerSummand {r : ℤ} (z : AboveIndex (stackFamily X Y) r) :
    ((upperSummand z.1).1 : ℤ) + (lowerSummand z.1).1 = r :=
  (Fin.sum_univ_two fun i => ((z.1 i).1 : ℤ)).symm.trans z.2

/-- The entry between two stacks of summands: the differential of the upper factor, and that of
the lower one with the sign of the upper degree. -/
def stackEntry (x x' : ComplexSummand X) (y y' : ComplexSummand Y) :
    stackObj ((X.X x.1).X x.2) ((Y.X y.1).X y.2) ⟶
      stackObj ((X.X x'.1).X x'.2) ((Y.X y'.1).X y'.2) :=
  stackMap (summandD X x x') (summandId Y y y') +
    ((x.1 : ℤ).negOnePow : ℤ) • stackMap (summandId X x x') (summandD Y y y')

/-- The entries of the operation of stacking. -/
theorem aboveEntry_stackFamily (z w : ∀ i, ComplexSummand (stackFamily X Y i)) :
    aboveEntry (stackOp a b c R) (stackFamily X Y) z w ≫ (stackSummandIso _).hom =
      (stackSummandIso _).hom ≫
        stackEntry (upperSummand z) (upperSummand w) (lowerSummand z) (lowerSummand w) := by
  rw [aboveEntry, Fin.sum_univ_two, Preadditive.add_comp, Preadditive.zsmul_comp,
    Preadditive.zsmul_comp, stackEntry, Preadditive.comp_add, Preadditive.comp_zsmul]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· • ·) ?_ ?_)
  · rw [operationSign_eq_negOnePow, show Finset.univ.filter (· < (0 : Fin 2)) = ∅ by decide,
      Finset.sum_empty, Int.negOnePow_zero, Units.val_one, one_smul]
    exact map_comp_stackSummandIso z w _ _ _ (if_pos rfl) (if_neg (by decide))
  · rw [operationSign_eq_negOnePow, show Finset.univ.filter (· < (1 : Fin 2)) = {0} by decide,
      Finset.sum_singleton]
    rfl
  · exact map_comp_stackSummandIso z w _ _ _ (if_neg (by decide)) (if_pos rfl)

variable {hc : StepsByOne sh} {hX : boundedAbove X} {hY : boundedAbove Y}

/-- **The differential of a product on its summands.** -/
theorem stackComplex_d_apply {r s : ℤ} (z : AboveIndex (stackFamily X Y) r)
    (w : AboveIndex (stackFamily X Y) s) :
    (stackComplex hc X Y hX hY).d r s z w ≫ (stackSummandIso _).hom =
      (stackSummandIso _).hom ≫ stackEntry (upperSummand z.1) (upperSummand w.1)
        (lowerSummand z.1) (lowerSummand w.1) := by
  classical
  rw [← aboveEntry_stackFamily]
  refine congrArg (· ≫ (stackSummandIso _).hom) ?_
  by_cases h : sh.Rel r s
  · exact congrFun (congrFun (boundedAboveOperation_d _ hc h) z) w
  · obtain ⟨e, -, he⟩ := hc.exists_rel_iff
    have h0 : aboveEntry (stackOp a b c R) (stackFamily X Y) z.1 w.1 = 0 := by
      by_contra hne
      refine h ((he r s).2 ?_)
      have := aboveEntry_ne_zero isSlotAdditive_stackOp (fun i j => (he i j).1) hne
      rwa [z.2, w.2] at this
    rw [h0, (stackComplex hc X Y hX hY).shape r s h]
    rfl

/-- **The identity of a product on its summands.** -/
theorem summandId_stackComplex (u v : ComplexSummand (stackComplex hc X Y hX hY)) :
    summandId (stackComplex hc X Y hX hY) u v ≫ (stackSummandIso _).hom =
      (stackSummandIso _).hom ≫ stackMap (summandId X (upperSummand u.2.1) (upperSummand v.2.1))
        (summandId Y (lowerSummand u.2.1) (lowerSummand v.2.1)) := by
  classical
  by_cases h : u = v
  · subst h
    rw [summandId, dif_pos rfl, summandId, dif_pos rfl, summandId, dif_pos rfl]
    simp only [eqToHom_refl]
    exact (Category.id_comp (stackSummandIso u.2.1).hom).trans
      ((Category.comp_id (stackSummandIso u.2.1).hom).symm.trans
        (congrArg ((stackSummandIso u.2.1).hom ≫ ·) (stackMap_id _ _).symm))
  · rw [summandId, dif_neg h]
    refine zero_comp.trans ?_
    by_cases h₀ : upperSummand u.2.1 = upperSummand v.2.1
    · have h₁ : lowerSummand u.2.1 ≠ lowerSummand v.2.1 := fun h₁ => h (by
        obtain ⟨⟨r, hr⟩, z⟩ := u
        obtain ⟨⟨s, hs⟩, w⟩ := v
        have hzw : z.1 = w.1 := summands_ext h₀ h₁
        obtain rfl : r = s := z.2.symm.trans ((congrArg
          (fun p : ∀ i, ComplexSummand (stackFamily X Y i) => ∑ i, ((p i).1 : ℤ)) hzw).trans w.2)
        obtain rfl : z = w := Subtype.ext hzw
        rfl)
      rw [summandId.eq_def Y, dif_neg h₁, stackMap_zero_right]
      exact comp_zero.symm
    · rw [summandId.eq_def X, dif_neg h₀, stackMap_zero_left]
      exact comp_zero.symm

variable (hc hX hY)

/-- Isomorphic factors give isomorphic products. -/
def stackComplexMapIso {X' : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
    {Y' : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh} (hX' : boundedAbove X')
    (hY' : boundedAbove Y') (e : X ≅ X') (e' : Y ≅ Y') :
    stackComplex hc X Y hX hY ≅ stackComplex hc X' Y' hX' hY' :=
  boundedAboveMapIso _ _ _ hc fun
    | ⟨0, _⟩ => e
    | ⟨1, _⟩ => e'

/-- **Homotopy equivalent factors give homotopy equivalent products.** -/
theorem nonempty_homotopyEquiv_stackComplex
    {X' : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
    {Y' : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh} (hX' : boundedAbove X')
    (hY' : boundedAbove Y') (e : Nonempty (HomotopyEquiv X X'))
    (e' : Nonempty (HomotopyEquiv Y Y')) :
    Nonempty (HomotopyEquiv (stackComplex hc X Y hX hY) (stackComplex hc X' Y' hX' hY')) :=
  nonempty_homotopyEquiv_boundedAboveOperation _ _ _ hc fun
    | ⟨0, _⟩ => e
    | ⟨1, _⟩ => e'

end BarNatan

end
