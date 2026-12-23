import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Core
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Grading.Degree
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.Involution
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.Scaling

/-!
# Good functions of the `A`-space split by their degrees at the holes

The monomials of every chart are graded, so a good function splits, chart by chart and therefore
globally, into graded good functions. The involution at the holes of negative degree reduces
every degree of a graded good function to a non-negative one.

## Main definitions

* `chartDegree`: the degree of the exponent of a monomial of a chart.
* `reflect`, `negHoles`: the action of the involutions on degrees.

## Main results

* `sum_filter_degree_ne_eq_zero`.
* `exists_decomposition_laurent`, `exists_decomposition_laurent_extended`.
* `isGraded_of_mem_goodLaurent`, `reduce_to_nonneg`.
* `isGraded_curveValue`, `isGraded_canonicalX`.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

section Charts

/-- The degree in `Γ` of the exponent `m` of a monomial in the chart of `w`. -/
def chartDegree (w : List E) (m : E → ℤ) : Γ.Hole → ℤ :=
  fun p => monomialDegree (flips Γ w) m (flipsHole Γ w p)

/-- A monomial in the coordinates of a chart is graded of the degree of its exponent. -/
theorem isGraded_chartMonomial (w : List E) (m : E → ℤ) :
    IsGraded Γ (chartDegree Γ w m) (∏ e, aAtlas Γ w e ^ m e) := by
  have h : chartDegree Γ w m = ∑ e, m e • edgeDegree Γ (flipsHole Γ w) e := by
    funext p
    rw [chartDegree, monomialDegree_eq_sum, Finset.sum_apply, Finset.sum_apply]
    rfl
  rw [h]
  exact IsGraded.prod _ fun e _ => (isGraded_aAtlas Γ w e).zpow (m e)

/-- An integer is graded of degree zero. -/
theorem isGraded_intCast (c : ℤ) :
    IsGraded Γ 0 (c : FractionRing (MvPolynomial E ℤ)) :=
  ⟨fun v => by simp, fun σ => by simp⟩

/-- An integer multiple of a graded function is graded of the same degree. -/
theorem IsGraded.intCast_mul {D : Γ.Hole → ℤ} {f : FractionRing (MvPolynomial E ℤ)}
    (hf : IsGraded Γ D f) (c : ℤ) :
    IsGraded Γ D ((c : FractionRing (MvPolynomial E ℤ)) * f) :=
  zero_add D ▸ (isGraded_intCast Γ c).mul hf

open Classical in
/-- A sum of graded terms, gathered by degree. -/
theorem exists_gather {ι : Type*} (s : Finset ι) (x : ι → FractionRing (MvPolynomial E ℤ))
    (δ : ι → Γ.Hole → ℤ) (P : (Γ.Hole → ℤ) → FractionRing (MvPolynomial E ℤ) → Prop)
    (hzero : ∀ D, P D 0) (hadd : ∀ D a b, P D a → P D b → P D (a + b))
    (h : ∀ i ∈ s, P (δ i) (x i)) :
    ∃ c : (Γ.Hole → ℤ) →₀ FractionRing (MvPolynomial E ℤ),
      (∀ D, P D (c D)) ∧ c.sum (fun _ y => y) = ∑ i ∈ s, x i := by
  refine ⟨∑ i ∈ s, Finsupp.single (δ i) (x i), fun D => ?_, ?_⟩
  · rw [Finsupp.finsetSum_apply]
    refine Finset.sum_induction _ (P D) (hadd D) (hzero D) fun i hi => ?_
    by_cases hD : δ i = D
    · subst hD
      simpa using h i hi
    · simpa [Finsupp.single_eq_of_ne (Ne.symm hD)] using hzero D
  · rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]
    exact Finset.sum_congr rfl fun i _ => Finsupp.sum_single_index rfl

/-- In a chart the terms of another degree of a homogeneous Laurent polynomial add up to zero. -/
theorem sum_filter_degree_ne_eq_zero (w : List E) (P : LPoly E) (D : Γ.Hole → ℤ)
    (h : IsHomogeneous Γ D (evalLP (aAtlas Γ w) P)) :
    ∑ m ∈ P.coeff.support.filter (fun m => chartDegree Γ w m ≠ D),
      (P.coeff m : FractionRing (MvPolynomial E ℤ)) * ∏ e, aAtlas Γ w e ^ m e = 0 := by
  classical
  set x := fun m : E → ℤ =>
    (P.coeff m : FractionRing (MvPolynomial E ℤ)) * ∏ e, aAtlas Γ w e ^ m e with hx
  have hall : ∀ m, IsHomogeneous Γ (chartDegree Γ w m) (x m) := fun m =>
    (IsGraded.intCast_mul Γ (isGraded_chartMonomial Γ w m) _).homogeneous
  set c : (Γ.Hole → ℤ) →₀ FractionRing (MvPolynomial E ℤ) :=
    ∑ m ∈ P.coeff.support, Finsupp.single (chartDegree Γ w m) (x m) with hc
  have hchom : ∀ D', IsHomogeneous Γ D' (c D') := fun D' => by
    rw [hc, Finsupp.finsetSum_apply]
    refine Finset.sum_induction _ _ (fun _ _ => IsHomogeneous.add) .zero fun m _ => ?_
    by_cases hD : chartDegree Γ w m = D'
    · subst hD
      simpa using hall m
    · simpa [Finsupp.single_eq_of_ne (Ne.symm hD)] using (IsHomogeneous.zero (Γ := Γ) (D := D'))
  have hsum : c.sum (fun _ y => y) = evalLP (aAtlas Γ w) P := by
    rw [hc, ← Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]
    exact Finset.sum_congr rfl fun m _ => Finsupp.sum_single_index rfl
  have hD : c = Finsupp.single D (evalLP (aAtlas Γ w) P) := by
    refine IsHomogeneous.finsupp_eq Γ _ _ hchom (fun D' => ?_) ?_
    · by_cases hD : D' = D
      · subst hD
        simpa using h
      · simpa [Finsupp.single_eq_of_ne hD] using (IsHomogeneous.zero (Γ := Γ) (D := D'))
    · rw [hsum, Finsupp.sum_single_index rfl]
  have hcD : c D = ∑ m ∈ P.coeff.support.filter (fun m => chartDegree Γ w m = D), x m := by
    rw [hc, Finsupp.finsetSum_apply, Finset.sum_filter]
    exact Finset.sum_congr rfl fun m _ => Finsupp.single_apply
  rw [hD, Finsupp.single_eq_same] at hcD
  have := Finset.sum_filter_add_sum_filter_not P.coeff.support
    (fun m => chartDegree Γ w m = D) x
  rw [← hcD] at this
  exact add_left_cancel (this.trans (add_zero _).symm)

/-- The Laurent polynomials of a chart split into graded ones. -/
theorem exists_decomposition_chart (w : List E) {f : FractionRing (MvPolynomial E ℤ)}
    (hf : f ∈ Subring.closure (Set.range (aAtlas Γ w) ∪ Set.range fun e => (aAtlas Γ w e)⁻¹)) :
    ∃ c : (Γ.Hole → ℤ) →₀ FractionRing (MvPolynomial E ℤ),
      (∀ D, c D ∈ Subring.closure (Set.range (aAtlas Γ w) ∪
          Set.range fun e => (aAtlas Γ w e)⁻¹) ∧ IsGraded Γ D (c D)) ∧
        c.sum (fun _ y => y) = f := by
  obtain ⟨a, rfl⟩ := (mem_subring_closure_iff_sum _ (aAtlas_ne_zero Γ w) f).1 hf
  refine exists_gather Γ a.support _ (fun m => chartDegree Γ w m)
    (fun D g => g ∈ Subring.closure (Set.range (aAtlas Γ w) ∪
      Set.range fun e => (aAtlas Γ w e)⁻¹) ∧ IsGraded Γ D g)
    (fun D => ⟨zero_mem _, .zero⟩) (fun D a b ha hb => ⟨add_mem ha.1 hb.1, ha.2.add hb.2⟩)
    fun m _ => ?_
  simp only [zsmul_eq_mul]
  rw [Finsupp.prod_fintype m (fun e k => aAtlas Γ w e ^ k) fun e => zpow_zero _]
  refine ⟨mul_mem (intCast_mem _ _) ?_,
    IsGraded.intCast_mul Γ (isGraded_chartMonomial Γ w m) _⟩
  exact (Subsemiring.closure_le (t := (Subring.closure _).toSubsemiring)).2 Subring.subset_closure
    (prod_mem fun e _ => zpow_mem_closure _ e (m e))

end Charts

section Good

/-- A good Laurent polynomial on the charts of the ribbon graphs is, in one way, a sum of graded
good Laurent polynomials. -/
theorem exists_decomposition_laurent {f : FractionRing (MvPolynomial E ℤ)}
    (hf : f ∈ goodLaurent (aAtlas Γ)) :
    ∃ c : (Γ.Hole → ℤ) →₀ FractionRing (MvPolynomial E ℤ),
      (∀ D, c D ∈ goodLaurent (aAtlas Γ) ∧ IsGraded Γ D (c D)) ∧
        c.sum (fun _ y => y) = f := by
  simp only [mem_goodLaurent_aAtlas] at hf ⊢
  obtain ⟨c, hc, hs⟩ := exists_decomposition_chart Γ [] (hf [])
  refine ⟨c, fun D => ⟨fun w => ?_, (hc D).2⟩, hs⟩
  obtain ⟨c', hc', hs'⟩ := exists_decomposition_chart Γ w (hf w)
  rw [IsHomogeneous.finsupp_eq Γ c c' (fun D => (hc D).2.homogeneous)
    (fun D => (hc' D).2.homogeneous) (hs.trans hs'.symm)]
  exact (hc' D).1

/-- A homogeneous good Laurent polynomial is graded: the involutions multiply it by powers of
the horocycle lengths. -/
theorem isGraded_of_mem_goodLaurent {f : FractionRing (MvPolynomial E ℤ)} {D : Γ.Hole → ℤ}
    (hf : f ∈ goodLaurent (aAtlas Γ)) (hD : IsHomogeneous Γ D f) : IsGraded Γ D f := by
  classical
  obtain ⟨c, hc, hs⟩ := exists_decomposition_laurent Γ hf
  have h := IsHomogeneous.finsupp_eq Γ (Finsupp.single D f) c (fun D' => ?_)
    (fun D' => (hc D').2.homogeneous) (by rw [Finsupp.sum_single_index rfl, hs])
  · have := (hc D).2
    rwa [← h, Finsupp.single_eq_same] at this
  · by_cases h : D' = D
    · subst h
      simpa using hD
    · simpa [Finsupp.single_eq_of_ne h] using (IsHomogeneous.zero (Γ := Γ) (D := D'))

/-- The degree with the signs at the holes of `σ` changed. -/
def reflect (σ : Finset Γ.Hole) (D : Γ.Hole → ℤ) : Γ.Hole → ℤ :=
  fun p => if p ∈ σ then -D p else D p

/-- Changing the signs twice changes nothing. -/
theorem reflect_reflect (σ : Finset Γ.Hole) (D : Γ.Hole → ℤ) :
    reflect Γ σ (reflect Γ σ D) = D := by
  funext p
  by_cases h : p ∈ σ <;> simp [reflect, h]

/-- An involution changes the signs of the degrees at its holes. -/
theorem IsGraded.decorationInvolution {D : Γ.Hole → ℤ} {f : FractionRing (MvPolynomial E ℤ)}
    (hf : IsGraded Γ D f) (σ : Finset Γ.Hole) :
    IsGraded Γ (reflect Γ σ D) (FockGoncharov.decorationInvolution Γ σ f) := by
  classical
  rw [hf.involution σ]
  have h := (IsGraded.prod σ fun p _ => (isGraded_horocycleLength Γ p).zpow (D p)).mul hf
  convert h using 1
  funext q
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', reflect]
  split_ifs <;> ring

/-- The trivial involution. -/
theorem decorationInvolution_empty_apply (f : FractionRing (MvPolynomial E ℤ)) :
    FockGoncharov.decorationInvolution Γ ∅ f = f := by
  refine RingHom.congr_fun (f := (FockGoncharov.decorationInvolution Γ ∅).toRingHom)
    (g := RingHom.id _) ?_ f
  refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial E ℤ))
    (MvPolynomial.ringHom_ext (fun n => by simp) fun e => ?_)
  show FockGoncharov.decorationInvolution Γ ∅ (coord e) = coord e
  rw [decorationInvolution_apply_coord, twist_empty]

/-- Good functions of the extended atlas are good on the charts of the ribbon graphs. -/
theorem mem_goodLaurent_aAtlas_of_extended {f : FractionRing (MvPolynomial E ℤ)}
    (hf : f ∈ goodLaurent (extendedAAtlas Γ)) : f ∈ goodLaurent (aAtlas Γ) :=
  decorationInvolution_empty_apply Γ f ▸ (mem_goodLaurent_extendedAAtlas Γ).1 hf ∅

/-- The images of the components are the components of the image. -/
theorem component_image (σ : Finset Γ.Hole)
    (c c' : (Γ.Hole → ℤ) →₀ FractionRing (MvPolynomial E ℤ))
    (hc : ∀ D, IsGraded Γ D (c D)) (hc' : ∀ D, IsGraded Γ D (c' D))
    (h : FockGoncharov.decorationInvolution Γ σ (c.sum fun _ y => y) = c'.sum fun _ y => y)
    (D : Γ.Hole → ℤ) :
    FockGoncharov.decorationInvolution Γ σ (c D) = c' (reflect Γ σ D) := by
  let e : (Γ.Hole → ℤ) ≃ (Γ.Hole → ℤ) :=
    ⟨reflect Γ σ, reflect Γ σ, reflect_reflect Γ σ, reflect_reflect Γ σ⟩
  let d := (c.mapRange (FockGoncharov.decorationInvolution Γ σ) (map_zero _)).equivMapDomain e
  have hd : ∀ D, d D = FockGoncharov.decorationInvolution Γ σ (c (reflect Γ σ D)) := fun D => by
    simp [d, e]
  have key := IsHomogeneous.finsupp_eq Γ d c' (fun D => ?_) (fun D => (hc' D).homogeneous) ?_
  · rw [← key, hd, reflect_reflect]
  · rw [hd]
    have := ((hc (reflect Γ σ D)).decorationInvolution Γ σ).homogeneous
    rwa [reflect_reflect] at this
  · rw [← h, Finsupp.sum_equivMapDomain, Finsupp.sum_mapRange_index fun _ => rfl,
      map_finsuppSum]

/-- A good Laurent polynomial of the extended atlas is a sum of graded ones. -/
theorem exists_decomposition_laurent_extended {f : FractionRing (MvPolynomial E ℤ)}
    (hf : f ∈ goodLaurent (extendedAAtlas Γ)) :
    ∃ c : (Γ.Hole → ℤ) →₀ FractionRing (MvPolynomial E ℤ),
      (∀ D, c D ∈ goodLaurent (extendedAAtlas Γ) ∧ IsGraded Γ D (c D)) ∧
        c.sum (fun _ y => y) = f := by
  obtain ⟨c, hc, hs⟩ :=
    exists_decomposition_laurent Γ (mem_goodLaurent_aAtlas_of_extended Γ hf)
  refine ⟨c, fun D => ⟨(mem_goodLaurent_extendedAAtlas Γ).2 fun σ => ?_, (hc D).2⟩, hs⟩
  obtain ⟨c', hc', hs'⟩ :=
    exists_decomposition_laurent Γ ((mem_goodLaurent_extendedAAtlas Γ).1 hf σ)
  rw [component_image Γ σ c c' (fun D => (hc D).2) (fun D => (hc' D).2) (by rw [hs, hs'])]
  exact (hc' _).1

/-- Two involutions compose to the involution at the holes in exactly one of the two sets. -/
theorem decorationInvolution_symmDiff (σ τ : Finset Γ.Hole)
    (f : FractionRing (MvPolynomial E ℤ)) :
    FockGoncharov.decorationInvolution Γ σ (FockGoncharov.decorationInvolution Γ τ f) =
      FockGoncharov.decorationInvolution Γ (symmDiff σ τ) f := by
  refine RingHom.congr_fun (f := (FockGoncharov.decorationInvolution Γ σ).toRingHom.comp
    (FockGoncharov.decorationInvolution Γ τ).toRingHom)
    (g := (FockGoncharov.decorationInvolution Γ (symmDiff σ τ)).toRingHom) ?_ f
  refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial E ℤ))
    (MvPolynomial.ringHom_ext (fun n => by simp) fun e => ?_)
  show FockGoncharov.decorationInvolution Γ σ
      (FockGoncharov.decorationInvolution Γ τ (coord e)) =
    FockGoncharov.decorationInvolution Γ (symmDiff σ τ) (coord e)
  rw [decorationInvolution_apply_coord, decorationInvolution_apply_coord]
  refine (map_twist Γ (FockGoncharov.decorationInvolution Γ σ).toRingHom τ coord e).trans ?_
  show twist Γ τ (fun e => FockGoncharov.decorationInvolution Γ σ (coord e)) e = _
  rw [funext (decorationInvolution_apply_coord Γ σ),
    twist_twist Γ τ σ coord (horocycleLength_coord_ne Γ), symmDiff_comm]

/-- The involutions keep the good Laurent polynomials of the extended atlas. -/
theorem decorationInvolution_mem_goodLaurent {f : FractionRing (MvPolynomial E ℤ)}
    (hf : f ∈ goodLaurent (extendedAAtlas Γ)) (σ : Finset Γ.Hole) :
    FockGoncharov.decorationInvolution Γ σ f ∈ goodLaurent (extendedAAtlas Γ) := by
  rw [mem_goodLaurent_extendedAAtlas] at hf ⊢
  exact fun τ => decorationInvolution_symmDiff Γ τ σ f ▸ hf _

/-- The holes where a degree is negative. -/
def negHoles (D : Γ.Hole → ℤ) : Finset Γ.Hole :=
  Finset.univ.filter fun p => D p < 0

/-- The involution at the holes of negative degree leads to the absolute values. -/
theorem reflect_negHoles (D : Γ.Hole → ℤ) : reflect Γ (negHoles Γ D) D = fun p => |D p| := by
  funext p
  by_cases h : D p < 0
  · simp [reflect, negHoles, h, abs_of_neg h]
  · simp [reflect, negHoles, h, abs_of_nonneg (not_lt.1 h)]

/-- The involution at the holes of negative degree takes a graded good function of the extended
atlas to one of non-negative degree. -/
theorem reduce_to_nonneg {f : FractionRing (MvPolynomial E ℤ)} {D : Γ.Hole → ℤ}
    (hf : f ∈ goodLaurent (extendedAAtlas Γ)) (hD : IsGraded Γ D f) :
    FockGoncharov.decorationInvolution Γ (negHoles Γ D) f ∈ goodLaurent (extendedAAtlas Γ) ∧
      IsGraded Γ (fun p => |D p|) (FockGoncharov.decorationInvolution Γ (negHoles Γ D) f) :=
  ⟨decorationInvolution_mem_goodLaurent Γ hf _,
    reflect_negHoles Γ D ▸ hD.decorationInvolution Γ (negHoles Γ D)⟩

end Good

section Canonical

variable {Γ} (l : XTropicalPoint Γ)

/-- The function of the curves of a point is graded; its degree at a hole is the number of ends
there. -/
theorem isGraded_curveValue :
    IsGraded Γ (fun p => |l.holeSum p|)
      (l.curveValue (coord : E → FractionRing (MvPolynomial E ℤ))) := by
  classical
  set f := l.curveValue (coord : E → FractionRing (MvPolynomial E ℤ))
  obtain ⟨c, hc, hs⟩ := exists_decomposition_chart Γ []
    ((Subsemiring.closure_le (t := (Subring.closure _).toSubsemiring)).2 Subring.subset_closure
      (IXFlip.curveValue_mem_closure l (aAtlas Γ [])))
  have hD : IsHomogeneous Γ (fun p => |l.holeSum p|) f := fun v => by
    rw [IXFlip.map_curveValue l (scale Γ v) coord,
      IXFlip.curveValue_scaled l coord
        (fun p => (2 : FractionRing (MvPolynomial E ℤ)) ^ v p)
        (fun p => zpow_ne_zero _ (two_ne_zero_ratFun (E := E))) _ (fun d => ?_)
        (fun e => (IsPositiveIn.coord e).ne_zero_of_coord), mul_comm]
    · congr 1
      rw [← Finset.prod_congr rfl fun p _ => (zpow_natCast _ _)]
      simp only [← zpow_mul, Int.natCast_natAbs]
      induction (Finset.univ : Finset Γ.Hole) using Finset.induction_on with
      | empty => simp
      | insert p s hp ih =>
        rw [Finset.prod_insert hp, Finset.sum_insert hp, ih,
          zpow_add₀ (two_ne_zero_ratFun (E := E)), mul_comm (v p)]
    · show scale Γ v (coord d.1) = _
      rw [scale_coord, holeExp, zpow_add₀ (two_ne_zero_ratFun (E := E))]
      obtain ⟨e, b⟩ := d
      cases b <;> simp [otherEnd] <;> ring
  have h := IsHomogeneous.finsupp_eq Γ (Finsupp.single (fun p => |l.holeSum p|) f) c (fun D => ?_)
    (fun D => (hc D).2.homogeneous) (by rw [Finsupp.sum_single_index rfl, hs]; rfl)
  · have h' := (hc fun p => |l.holeSum p|).2
    rwa [← h, Finsupp.single_eq_same] at h'
  · by_cases hD' : D = fun p => |l.holeSum p|
    · subst hD'
      simpa using hD
    · simpa [Finsupp.single_eq_of_ne hD'] using (IsHomogeneous.zero (Γ := Γ) (D := D))

/-- The holes of negative degree of a point are its reversed holes. -/
theorem negHoles_holeSum : negHoles Γ l.holeSum = l.reversedHoles :=
  rfl

/-- The canonical function of a point is graded of the degree given by the sums around the
holes. -/
theorem isGraded_canonicalX : IsGraded Γ l.holeSum (canonicalX Γ l) := by
  have h := (isGraded_curveValue l).decorationInvolution Γ l.reversedHoles
  rw [← reflect_negHoles Γ l.holeSum, negHoles_holeSum, reflect_reflect] at h
  rwa [IXFlip.canonicalX_eq_decorationInvolution]

end Canonical

end ConjectureProofs.FGDuality
