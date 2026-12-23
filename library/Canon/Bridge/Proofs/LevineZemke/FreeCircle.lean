/-
Khovanov's chains at a free circle, and products of two dots there.
-/
import Canon.Bridge.Proofs.LevineZemke.GaussianChains

/-!
# A free circle among the dots

At a free circle the chains split by its label, and the differential and the dots elsewhere
respect the splitting.  So if a dot there times one combination of dots plus another combination
acts as zero on homology, then so does the first combination, and a combination of dots that acts
as zero has no coefficients.

## Main results

* `Canon.LinkHomology.eqOnHomology_zero_of_free`: what a free circle splits off.
* `Canon.LinkHomology.mul_add_mul_eq_zero_of_free`: two linear forms whose product acts as zero.
-/

noncomputable section

namespace Canon.LinkHomology

open UnorientedDiagram KhovanovGenerator

section operators

variable (R : Type*) [CommRing R] (D : LinkDiagram) (l : Fin D.numFreeCircles)

/-- The part of a chain where the free circle has the label `1`. -/
def onePart : Module.End R (Chains R D) :=
  supportProjection R D.toUnorientedDiagram fun g => g.label (.inr l) = .one

open scoped Classical in
/-- The label `x` of the free circle lowered to `1`. -/
def lowerLabel : Module.End R (Chains R D) :=
  LinearMap.pi fun g => if g.label (.inr l) = .one then
    LinearMap.proj (R := R) (φ := fun _ : KhovanovGenerator D.toUnorientedDiagram => R)
      ⟨g.state, Function.update g.label (.inr l) .x⟩ else 0

variable {R D l}

theorem onePart_apply (v : Chains R D) (g : KhovanovGenerator D.toUnorientedDiagram) :
    onePart R D l v g = if g.label (.inr l) = .one then v g else 0 :=
  supportProjection_apply v g

theorem lowerLabel_apply (v : Chains R D) (g : KhovanovGenerator D.toUnorientedDiagram) :
    lowerLabel R D l v g = if g.label (.inr l) = .one then
      v ⟨g.state, Function.update g.label (.inr l) .x⟩ else 0 := by
  classical
  rw [lowerLabel, LinearMap.pi_apply]
  split_ifs <;> simp

/-- Lowering undoes the dot on the part of label `1`. -/
theorem lowerLabel_mul_pointDot :
    lowerLabel R D l * pointDot R D (.inr l) = onePart R D l := by
  classical
  refine LinearMap.ext fun v => funext fun ⟨B, y⟩ => ?_
  simp only [Module.End.mul_apply, lowerLabel_apply, pointDot_apply, onePart_apply]
  show (if y (Sum.inr l) = .one then _ else _) = _
  by_cases h : y (Sum.inr l) = .one
  · simp only [h, if_true, markedCircle, Sum.elim_inr, Function.update_self, Function.update_idem]
    rw [← h, Function.update_eq_self]
  · simp [h]

/-- The dot undoes lowering on the part of label `x`. -/
theorem pointDot_mul_lowerLabel :
    pointDot R D (.inr l) * lowerLabel R D l = 1 - onePart R D l := by
  classical
  refine LinearMap.ext fun v => funext fun ⟨B, y⟩ => ?_
  simp only [Module.End.mul_apply, lowerLabel_apply, pointDot_apply, LinearMap.sub_apply,
    Module.End.one_apply, Pi.sub_apply, onePart_apply, markedCircle, Sum.elim_inr,
    Function.update_idem]
  rcases (show y (Sum.inr l) = .one ∨ y (Sum.inr l) = .x by cases y (Sum.inr l) <;> simp) with h | h
  · simp [h]
  · rw [if_pos h, Function.update_self, if_pos rfl, if_neg (by simp [h]), sub_zero, ← h,
      Function.update_eq_self]

theorem onePart_mul_self : onePart R D l * onePart R D l = onePart R D l :=
  LinearMap.ext fun v => funext fun g => by
    simp only [Module.End.mul_apply, onePart_apply]
    split_ifs <;> rfl

theorem onePart_mul_lowerLabel : onePart R D l * lowerLabel R D l = lowerLabel R D l :=
  LinearMap.ext fun v => funext fun g => by
    simp only [Module.End.mul_apply, onePart_apply, lowerLabel_apply]
    split_ifs <;> rfl

theorem lowerLabel_mul_onePart : lowerLabel R D l * onePart R D l = 0 := by
  classical
  refine LinearMap.ext fun v => funext fun g => ?_
  simp [lowerLabel_apply, onePart_apply]

/-- A dot elsewhere respects the splitting. -/
theorem commute_pointDot_onePart {q : MarkedPoint D.toUnorientedDiagram} (hq : q ≠ .inr l) :
    Commute (pointDot R D q) (onePart R D l) := by
  classical
  refine LinearMap.ext fun v => funext fun ⟨B, y⟩ => ?_
  have hne : (Sum.inr l : D.Circle B) ≠ markedCircle q B := by
    rcases q with x | k
    · exact Sum.inr_ne_inl
    · exact fun e => hq (congrArg Sum.inr (Sum.inr_injective e).symm)
  simp only [Module.End.mul_apply, pointDot_apply, onePart_apply,
    Function.update_of_ne hne]
  split_ifs <;> rfl

/-- A dot elsewhere commutes with lowering. -/
theorem commute_pointDot_lowerLabel {q : MarkedPoint D.toUnorientedDiagram} (hq : q ≠ .inr l) :
    Commute (pointDot R D q) (lowerLabel R D l) := by
  classical
  refine LinearMap.ext fun v => funext fun ⟨B, y⟩ => ?_
  have hne : (Sum.inr l : D.Circle B) ≠ markedCircle q B := by
    rcases q with x | k
    · exact Sum.inr_ne_inl
    · exact fun e => hq (congrArg Sum.inr (Sum.inr_injective e).symm)
  simp only [Module.End.mul_apply, pointDot_apply, lowerLabel_apply,
    Function.update_of_ne hne, Function.update_of_ne hne.symm, Function.update_comm hne]
  split_ifs <;> rfl

/-- The entries of the differential do not see the label of a free circle that is kept. -/
theorem edgeCoeff_update_free (a : Fin D.numCrossings)
    (g g' : KhovanovGenerator D.toUnorientedDiagram) (b : KhovanovLabel)
    (h : g.label (.inr l) = g'.label (.inr l)) :
    edgeCoeff (0 : R) 0 a ⟨g.state, Function.update g.label (.inr l) b⟩
      ⟨g'.state, Function.update g'.label (.inr l) b⟩ = edgeCoeff 0 0 a g g' := by
  classical
  have hag : AgreeAwayFrom a
      (⟨g.state, Function.update g.label (.inr l) b⟩ : KhovanovGenerator D.toUnorientedDiagram)
      ⟨g'.state, Function.update g'.label (.inr l) b⟩ ↔ AgreeAwayFrom a g g' := by
    simp only [AgreeAwayFrom, circleThrough, ne_eq, reduceCtorEq, not_false_eq_true,
      Function.update_of_ne]
    refine and_congr Iff.rfl ⟨fun e i => ?_, fun e i => ?_⟩
    · by_cases hi : i = l
      · exact hi ▸ h
      · simpa [Function.update_of_ne, hi] using e i
    · by_cases hi : i = l
      · simp [hi]
      · simpa [Function.update_of_ne, hi] using e i
  unfold edgeCoeff
  simp only [circleThrough, ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne]
  simp only [hag]
  split_ifs <;> first | rfl | simp_all

/-- An entry of the differential keeps the label of a free circle. -/
theorem label_free_of_differentialCoeff_ne_zero {g g' : KhovanovGenerator D.toUnorientedDiagram}
    (h : differentialCoeff (0 : R) 0 g g' ≠ 0) : g.label (.inr l) = g'.label (.inr l) := by
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at ha with hs
  · by_contra hne
    exact ha (mul_eq_zero_of_right _ (if_neg fun e : AgreeAwayFrom a g g' => hne (e.2 l)))
  · exact absurd rfl ha

/-- The differential respects the splitting. -/
theorem khovanovDifferential_comp_onePart :
    khovanovDifferential R D ∘ₗ onePart R D l = onePart R D l ∘ₗ khovanovDifferential R D := by
  classical
  refine LinearMap.ext fun v => funext fun g' => ?_
  simp only [LinearMap.comp_apply, khovanovDifferential, bracketDifferential, onePart_apply,
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [show (if g'.label (Sum.inr l) = .one then
      ∑ g, differentialCoeff (0 : R) 0 g g' * v g else 0) =
      ∑ g, if g'.label (Sum.inr l) = .one then differentialCoeff (0 : R) 0 g g' * v g else 0 by
    split_ifs <;> simp]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hne : differentialCoeff (0 : R) 0 g g' = 0
  · simp [hne]
  · rw [label_free_of_differentialCoeff_ne_zero hne, mul_ite, mul_zero]

/-- The differential commutes with lowering. -/
theorem khovanovDifferential_comp_lowerLabel :
    khovanovDifferential R D ∘ₗ lowerLabel R D l =
      lowerLabel R D l ∘ₗ khovanovDifferential R D := by
  classical
  refine LinearMap.ext fun v => funext fun g' => ?_
  simp only [LinearMap.comp_apply, khovanovDifferential, bracketDifferential, lowerLabel_apply,
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_ite, mul_zero]
  split_ifs with h
  · let τ := Function.Involutive.toPerm
      (flipAt (D := D.toUnorientedDiagram) (.inr l)) (flipAt_flipAt _)
    refine Eq.trans ?_ (Equiv.sum_comp τ _)
    refine Finset.sum_congr rfl fun g _ => ?_
    show _ = differentialCoeff (0 : R) 0 (flipAt (.inr l) g) _ * v (flipAt (.inr l) g)
    by_cases hg : g.label (Sum.inr l) = .one
    · have hflip : flipAt (.inr l) g = ⟨g.state, Function.update g.label (.inr l) .x⟩ := by
        simp [flipAt, markedCircle, hg, exchangeLabel]
      rw [hflip, if_pos hg]
      congr 1
      unfold differentialCoeff
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs
      · rw [edgeCoeff_update_free a g g' .x (hg.trans h.symm)]
      · rfl
    · rw [if_neg hg]
      refine (mul_eq_zero_of_left ?_ _).symm
      by_contra hne
      have e := label_free_of_differentialCoeff_ne_zero (l := l) hne
      cases hy : g.label (Sum.inr l) <;> simp_all [flipAt, markedCircle, exchangeLabel]
  · refine Finset.sum_eq_zero fun g _ => ?_
    split_ifs with hg
    · refine mul_eq_zero_of_left ?_ _
      by_contra hne
      exact h ((label_free_of_differentialCoeff_ne_zero hne).symm.trans hg)
    · rfl

/-- **What a free circle splits off.**  If the dot there times `Λ` plus `N` acts as zero on
homology, and both respect the splitting, then `Λ` acts as zero. -/
theorem eqOnHomology_zero_of_free (hD : D.IsPlanar) {Λ N : Module.End R (Chains R D)}
    (hΛd : Commute Λ (pointDot R D (.inr l))) (hΛP : Commute Λ (onePart R D l))
    (hND : Commute N (lowerLabel R D l))
    (h : EqOnHomology R (pointDot R D (.inr l) * Λ + N) 0) : EqOnHomology R Λ 0 := by
  have h₁ : EqOnHomology R (Λ * onePart R D l) 0 := by
    have := (h.comp_right (khovanovDifferential_comp_onePart (l := l))).comp_left
      (khovanovDifferential_comp_lowerLabel (l := l))
    rw [LinearMap.zero_comp, LinearMap.comp_zero] at this
    refine (EqOnHomology.of_eq ?_).trans this
    show _ = lowerLabel R D l * ((pointDot R D (.inr l) * Λ + N) * onePart R D l)
    rw [← mul_assoc, mul_add, ← mul_assoc, lowerLabel_mul_pointDot, ← hΛP.eq, ← hND.eq,
      add_mul, mul_assoc Λ, mul_assoc N, lowerLabel_mul_onePart, onePart_mul_self, mul_zero,
      add_zero]
  have h₂ := (h₁.comp_right (khovanovDifferential_comp_lowerLabel (l := l))).comp_left
    (khovanovDifferential_comp_pointDot R D hD (.inr l))
  rw [LinearMap.zero_comp, LinearMap.comp_zero] at h₂
  refine (EqOnHomology.of_eq ?_).trans ((h₁.add h₂).trans (EqOnHomology.of_eq (add_zero 0)))
  show Λ = Λ * onePart R D l + pointDot R D (.inr l) * (Λ * onePart R D l * lowerLabel R D l)
  rw [mul_assoc Λ, onePart_mul_lowerLabel, ← mul_assoc, ← hΛd.eq, mul_assoc,
    pointDot_mul_lowerLabel, ← mul_add, add_sub_cancel, mul_one]

end operators

/-- The signed dot squares to zero. -/
theorem signedDot_mul_self {R : Type*} [CommRing R] (X : DrawnDiagram)
    (p : MarkedPoint X.diagram.toUnorientedDiagram) : signedDot R X p * signedDot R X p = 0 := by
  classical
  have h : pointDot R X.diagram p * pointDot R X.diagram p = 0 := by
    refine LinearMap.ext fun v => funext fun ⟨B, y⟩ => ?_
    simp only [Module.End.mul_apply, pointDot_apply, Function.update_self]
    split_ifs <;> simp_all
  rw [signedDot, smul_mul_smul_comm, h, smul_zero]

/-- Squares of the variables act as zero. -/
theorem componentAction_sq_mul {R : Type*} [CommRing R] (X : DrawnDiagram)
    (k : Fin X.link.numComponents) (q : MvPolynomial (Fin X.link.numComponents) ℤ) :
    componentAction R X (MvPolynomial.X k * (MvPolynomial.X k * q)) = 0 := by
  rw [← mul_assoc, map_mul, map_mul, componentAction_X, signedDot_mul_self, zero_mul]

/-- The point of a component without crossings is its free circle. -/
theorem componentPoint_eq_inr (X : DrawnDiagram) {i : Fin X.link.numComponents}
    (hi : ∀ x, (X.drawing.strand x).1 ≠ i) :
    componentPoint X i = .inr (X.drawing.freeCircle.symm ⟨i, hi⟩) := by
  have h := pointComponent_componentPoint X i
  rcases hp : componentPoint X i with x | k <;> rw [hp] at h
  · exact absurd h (hi _)
  · exact congrArg Sum.inr (X.drawing.freeCircle.eq_symm_apply.2 (Subtype.ext h))

/-- A combination of signed dots that acts as zero on homology has no coefficients. -/
theorem eq_zero_of_eqOnHomology_componentAction (X : DrawnDiagram)
    {e : Fin X.link.numComponents → ℤ}
    (h : EqOnHomology GaussianInt (componentAction GaussianInt X (∑ i, e i • MvPolynomial.X i)) 0) :
    e = 0 := by
  by_contra he
  obtain ⟨z, hz, hne⟩ := exists_smul_signedDotSum_notMem_range X he
  obtain ⟨u, hu⟩ := h (ClarkMorrisonWalker.gaussianChain _ z)
    ((ClarkMorrisonWalker.khovanovDifferential_gaussianChain z).trans
      ((congrArg _ hz).trans (map_zero _)))
  refine hne 1 one_ne_zero ⟨ClarkMorrisonWalker.realChain _ u, ?_⟩
  rw [one_smul, ← ClarkMorrisonWalker.realChain_khovanovDifferential, hu, LinearMap.zero_apply,
    sub_zero, ClarkMorrisonWalker.componentAction_gaussianChain,
    ClarkMorrisonWalker.realChain_gaussianChain]

open MvPolynomial in
/-- **Two linear forms whose product acts as zero**: at a component without crossings the
coefficients of the products of its variable with the others vanish. -/
theorem mul_add_mul_eq_zero_of_free (X : DrawnDiagram) {l : Fin X.link.numComponents}
    (hl : ∀ x, (X.drawing.strand x).1 ≠ l) (a b : Fin X.link.numComponents → ℤ)
    (h : EqOnHomology GaussianInt
      (componentAction GaussianInt X ((∑ i, a i • MvPolynomial.X i) * ∑ i, b i • MvPolynomial.X i))
      0)
    {j : Fin X.link.numComponents} (hj : j ≠ l) : a l * b j + b l * a j = 0 := by
  classical
  set k := X.drawing.freeCircle.symm ⟨l, hl⟩
  have hl' : componentPoint X l = .inr k := componentPoint_eq_inr X hl
  let A : MvPolynomial (Fin X.link.numComponents) ℤ := ∑ i, (if i = l then 0 else a i) • MvPolynomial.X i
  let B : MvPolynomial (Fin X.link.numComponents) ℤ := ∑ i, (if i = l then 0 else b i) • MvPolynomial.X i
  let e : Fin X.link.numComponents → ℤ := fun i =>
    if i = l then 0 else a l * b i + b l * a i
  set s : ℤ := if windingColour X (componentPoint X l) then -1 else 1
  have hsum : ∀ c : Fin X.link.numComponents → ℤ, ∑ i, c i • MvPolynomial.X i =
      c l • MvPolynomial.X l + ∑ i, (if i = l then 0 else c i) • (MvPolynomial.X i :
        MvPolynomial (Fin X.link.numComponents) ℤ) := fun c => by
    rw [← Finset.sum_ite_eq' Finset.univ l (fun i => c i • MvPolynomial.X i) |>.trans
      (if_pos (Finset.mem_univ l)), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have he : ∑ i, e i • (MvPolynomial.X i : MvPolynomial (Fin X.link.numComponents) ℤ) =
      a l • B + b l • A := by
    simp only [A, B, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [e]; split_ifs <;> simp [add_smul, mul_smul]
  set L := componentAction GaussianInt X (∑ i, e i • MvPolynomial.X i) with hL
  have hcomm : ∀ {q : MarkedPoint X.diagram.toUnorientedDiagram}, q ≠ .inr k →
      Commute (signedDot GaussianInt X q) (onePart GaussianInt X.diagram k) ∧
        Commute (signedDot GaussianInt X q) (lowerLabel GaussianInt X.diagram k) := fun hq =>
    ⟨(commute_pointDot_onePart hq).smul_left _, (commute_pointDot_lowerLabel hq).smul_left _⟩
  have hpt : ∀ i, i ≠ l → componentPoint X i ≠ .inr k := fun i hi e' => hi (by
    rw [← pointComponent_componentPoint X i, e', ← hl', pointComponent_componentPoint])
  have hact : ∀ c : Fin X.link.numComponents → ℤ,
      componentAction GaussianInt X (∑ i, (if i = l then 0 else c i) • MvPolynomial.X i) =
        ∑ i, (if i = l then 0 else c i) • signedDot GaussianInt X (componentPoint X i) := fun c =>
    by simp only [map_sum, map_zsmul, componentAction_X]
  have hcA : ∀ c : Fin X.link.numComponents → ℤ, ∀ P, (∀ q, q ≠ .inr k →
      Commute (signedDot GaussianInt X q) P) → Commute (componentAction GaussianInt X
        (∑ i, (if i = l then 0 else c i) • MvPolynomial.X i)) P := fun c P hP => by
    rw [hact]
    refine Commute.sum_left _ _ _ fun i _ => ?_
    split_ifs with hi
    · rw [zero_smul]; exact Commute.zero_left P
    · exact (hP _ (hpt i hi)).smul_left _
  have hee : (fun i => if i = l then 0 else e i) = e := funext fun i => by
    simp only [e]; split_ifs <;> rfl
  have hLP : Commute L (onePart GaussianInt X.diagram k) := by
    have := hcA e _ fun q hq => (hcomm hq).1
    rwa [show (∑ i, (if i = l then 0 else e i) • MvPolynomial.X i :
      MvPolynomial (Fin X.link.numComponents) ℤ) = ∑ i, e i • MvPolynomial.X i from
        Finset.sum_congr rfl fun i _ => by rw [congrFun hee i]] at this
  have hND : Commute (s • (componentAction GaussianInt X (A * B)))
      (lowerLabel GaussianInt X.diagram k) := by
    rw [map_mul]
    exact ((hcA a _ fun q hq => (hcomm hq).2).mul_left (hcA b _ fun q hq => (hcomm hq).2)).smul_left _
  have hdot : signedDot GaussianInt X (componentPoint X l) =
      s • pointDot GaussianInt X.diagram (.inr k) := by
    show (if windingColour X (componentPoint X l) then (-1 : ℤ) else 1) • _ = _
    simp only [s, hl']
  have hs : s * s = 1 := by simp only [s]; split_ifs <;> rfl
  have hLd : Commute L (pointDot GaussianInt X.diagram (.inr k)) := by
    have h1 : Commute L (componentAction GaussianInt X (MvPolynomial.X l)) :=
      (Commute.all (∑ i, e i • MvPolynomial.X i) (MvPolynomial.X l)).map (componentAction GaussianInt X)
    rw [componentAction_X, hdot] at h1
    have h2 := h1.smul_right s
    rwa [smul_smul, hs, one_smul] at h2
  have hzero : EqOnHomology GaussianInt L 0 := by
    refine eqOnHomology_zero_of_free (isPlanar_diagram X) hLd hLP hND ?_
    have h' := h.zsmul s
    rw [smul_zero] at h'
    refine (EqOnHomology.of_eq ?_).trans h'
    have hexp : (∑ i, a i • MvPolynomial.X i) * ∑ i, b i • MvPolynomial.X i =
        (a l * b l) • (MvPolynomial.X l * (MvPolynomial.X l * 1)) +
          (MvPolynomial.X l * ∑ i, e i • MvPolynomial.X i + A * B) := by
      rw [hsum a, hsum b, he]
      simp only [zsmul_eq_mul, Int.cast_mul]
      show _ = _ + (_ + A * B)
      simp only [A, B, zsmul_eq_mul]
      ring
    rw [hexp, map_add, map_zsmul, componentAction_sq_mul, smul_zero, zero_add, map_add,
      map_mul (componentAction GaussianInt X) (MvPolynomial.X l), componentAction_X, hdot,
      smul_add, smul_mul_assoc, smul_smul, hs, one_smul]
  have := congrFun (eq_zero_of_eqOnHomology_componentAction X hzero) j
  simpa only [e, if_neg hj, Pi.zero_apply] using this

end Canon.LinkHomology

end
