/-
Coupons on the lines graded by `ℤ/2` in the 3-sphere.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Coaction
import Canon.Lemmas.DefectTQFT.Orbifold.SphereDual.Shows
import Canon.Lemmas.FurtherTheory.Orbifold.GradedDatum
import Canon.Lemmas.RibbonDiagram.CouponArrows

/-!
# Coupons on the lines graded by `ℤ/2`

The lines dual to the boundary of the 4-simplex, with the label of the lines graded by `ℤ/2`, can be
given any coupons. The weights of the three sheets at such a line act on it by diagonal matrices.

## Main results

* `DefectTQFT.SphereDual.exists_hom_tetrahedra`: labels of the tetrahedra for these lines.
* `DefectTQFT.SphereDual.actions_signed`: the actions of the weights of the three sheets at a line.
* `DefectTQFT.SphereDual.weight_eq_of_signed_eq`: a diagonal matrix determines its weights.
* `DefectTQFT.SphereDual.card_eq_or_mem_couponArrows`: the coupons of networks on the discs there.
-/

noncomputable section

namespace DefectTQFT.SphereDual

open CategoryTheory FurtherTheory.SignedModel MonoidalCategory MonObj RelationModel RibbonGraphB
  SpecialOrbifoldDatum

attribute [local instance] RelationModel.braided RelationModel.rightRigid

/-- For lines graded by `ℤ/2` there are labels of all tetrahedra, maps of spaces of dimension 16. -/
theorem exists_hom_tetrahedra : ∃ f : ∀ s : SphereModel.bordism.toTriangulation.Simplex 3,
    tensorList ((legFaces (SphereModel.bordism.sign s) false).map fun _ => twoLine) ⟶
      tensorList ((legFaces (SphereModel.bordism.sign s) true).map fun _ => twoLine),
    ∀ s, Fintype.card (Arrow.mk (f s)).left.ι = 16 := by
  refine ⟨fun s _ _ => 0, fun s => ?_⟩
  have h : tensorList ((legFaces (SphereModel.bordism.sign s) false).map fun _ => twoLine) =
      twoLine ⊗ twoLine := by
    rcases Int.units_eq_one_or (SphereModel.bordism.sign s) with h | h <;> rw [h] <;> rfl
  exact congrArg (fun X : HMat => Fintype.card X.ι) h

/-- **The weights `c` of a sheet at a line** `012` graded by `ℤ/2`, for the sheets `12`, `02` and
`01`: in the line `(p, q)` they have the degrees `q`, `p + q` and `p`. -/
theorem actions_signed (c : Fin 2 → ZMod 4) (i : Fin 3) :
    (![actRightBy (actFactorSnd twoBimodule.actRight) (signed fun a => {(a, c a)}),
      actLeftBy twoBimodule.actLeft (signed fun a => {(a, c a)}),
      actRightBy (actFactorFst twoBimodule.actRight) (signed fun a => {(a, c a)})] i :
        twoLine ⟶ twoLine) =
      signed (X := twoLine) (Y := twoLine)
        fun p : Fin 2 × Fin 2 => {(p, ![c p.2, c (p.1 + p.2), c p.1] i)} := by
  have h6 : IsSigned η[twoAlg] _ := isSigned_of_isRel (isRel_rel _)
  have h10 : IsSigned twoBimodule.actLeft _ := isSigned_of_isRel (isRel_rel _)
  have h11 : IsSigned twoBimodule.actRight _ := isSigned_of_isRel (isRel_rel _)
  fin_cases i
  on_goal 1 => change (ρ_ twoLine).inv ≫ twoLine ◁ (η[twoAlg] ≫ signed fun a => {(a, c a)}) ≫
    twoLine ◁ ((λ_ twoAlg).inv ≫ η[twoAlg] ▷ twoAlg) ≫ twoBimodule.actRight = _
  on_goal 2 => change (λ_ twoLine).inv ≫ (η[twoAlg] ≫ signed fun a => {(a, c a)}) ▷ twoLine ≫
    twoBimodule.actLeft = _
  on_goal 3 => change (ρ_ twoLine).inv ≫ twoLine ◁ (η[twoAlg] ≫ signed fun a => {(a, c a)}) ≫
    twoLine ◁ ((ρ_ twoAlg).inv ≫ twoAlg ◁ η[twoAlg]) ≫ twoBimodule.actRight = _
  all_goals apply eq_of_isSigned
  all_goals repeat' with_reducible_and_instances (first
    | apply IsSigned.comp
    | apply IsSigned.whiskerLeft
    | apply IsSigned.whiskerRight
    | assumption
    | exact isSigned_signed _
    | exact isSigned_of_isRel (isRel_leftUnitor_inv _)
    | exact isSigned_of_isRel (isRel_rightUnitor_inv _))
  all_goals revert c; decide +kernel

/-- A diagonal matrix of powers of `i` determines the exponents. -/
theorem weight_eq_of_signed_eq {X : HMat} {u v : X.ι → ZMod 4}
    (h : signed (X := X) (Y := X) (fun p => {(p, u p)}) = signed fun p => {(p, v p)}) (p : X.ι) :
    u p = v p := by
  have key : ∀ a : ZMod 4, quarter a = ![1, Complex.I, -1, -Complex.I] a := by
    intro a
    fin_cases a <;> simp [quarter, ZMod.val, pow_succ]
  have h1 : quarter (u p) = quarter (v p) := by
    simpa [signed, coeff] using congrFun (congrFun h p) p
  rw [key, key] at h1
  generalize u p = a at h1 ⊢
  generalize v p = b at h1 ⊢
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; norm_num [Complex.ext_iff] at h1)

/-- **The coupons of networks on the discs at a line** graded by `ℤ/2`: those of the coactions and
actions go from or to a space of dimension 8, all others are in the networks. -/
theorem card_eq_or_mem_couponArrows {l : twoAlg ⊗ twoLine ⟶ twoLine}
    {r s : twoLine ⊗ twoAlg ⟶ twoLine} {p : Fin 3 → Prop} [DecidablePred p]
    {N : Fin 3 → RibbonDiagramB HMat (FreeMonoidalCategory.of (twoAlg, true))
      (FreeMonoidalCategory.of (twoAlg, true))}
    {E : RibbonDiagramB HMat (FreeMonoidalCategory.of (twoLine, true))
      (FreeMonoidalCategory.of (twoLine, true))}
    (hE :
      let a := FreeMonoidalCategory.of (twoAlg, true)
      let b := FreeMonoidalCategory.of (twoLine, true)
      let id := RibbonDiagramB.id b
      let left (r : twoAlg ⊗ twoLine ⟶ twoLine) (N : RibbonDiagramB HMat a a) :=
        (RibbonDiagramB.coupon b (a.tensor b) (coLeft (A := twoAlg) r)).comp
          ((N.tensor id).comp (RibbonDiagramB.coupon (a.tensor b) b r))
      let right (r : twoLine ⊗ twoAlg ⟶ twoLine) (N : RibbonDiagramB HMat a a) :=
        (RibbonDiagramB.coupon b (b.tensor a) (coRight (A := twoAlg) r)).comp
          ((id.tensor N).comp (RibbonDiagramB.coupon (b.tensor a) b r))
      let network (i : Fin 3) := if p i then ![right r, left l, right s] i (N i) else id
      id.comp (((network 0).comp ((network 1).comp (network 2))).comp id) = id.comp (E.comp id))
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow HMat} (hw : w ∈ E.figure.2) :
    (Fintype.card w.2.left.ι = 8 ∨ Fintype.card w.2.right.ι = 8) ∨
      ∃ i, p i ∧ w.2 ∈ (N i).couponArrows := by
  replace hE := congrArg RibbonDiagramB.couponArrows hE
  simp only [RibbonDiagramB.couponArrows, Set.empty_union, Set.union_empty, Matrix.cons_val] at hE
  rcases hE.ge ((RibbonDiagramB.arrows_figure E).le ⟨w, hw, rfl⟩) with hx | hx | hx <;>
    split_ifs at hx with hp
  all_goals simp only [RibbonDiagramB.couponArrows, Set.empty_union, Set.union_empty] at hx
  any_goals exact hx.elim
  all_goals
    obtain h | h | h := hx
    · exact .inl (.inr (congrArg (fun x => Fintype.card x.right.ι) h))
    · exact .inr ⟨_, hp, h⟩
    · exact .inl (.inl (congrArg (fun x => Fintype.card x.left.ι) h))

end DefectTQFT.SphereDual
