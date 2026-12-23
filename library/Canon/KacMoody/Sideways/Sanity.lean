/-
Tests for the sideways crossings of the 2-category of Khovanov and Lauda.
-/
import Canon.KacMoody.Sideways
import Canon.KacMoody.Grading
import Canon.Lemmas.KacMoody.TwoColour

/-!
# Tests for the sideways crossings

The tests are about `KacMoody.U.sidewaysCrossings` of `Canon/KacMoody/Sideways.lean`.

* The two sideways crossings are the classes of the diagrams `σ` and `σ'` that occur in the
  mixed relations `KacMoody.extendedRel` of `U`, and so are their general forms in every 2-category
  presented with these generators.
* For `i ≠ j` they are inverse to each other, so `E_j F_i 1_λ` and `F_i E_j 1_λ` are isomorphic.
* For `i = j` they are inverse to each other up to the sign `-1` where the relations have no
  further terms: the composite on `E_i F_i 1_λ` is `-1` when `⟨h_i, λ⟩ ≤ 0`, the composite on
  `F_i E_i 1_λ` is `-1` when `⟨h_i, λ⟩ ≥ 0`.
* Both have degree zero for the grading `KacMoody.U.grading`: the degrees of the cup, of the
  crossing and of the cap add up to zero.
* Bending the other strand gives the same 2-morphisms. The crossing of two downward strands is
  the crossing of two upward strands rotated by the cups and caps of the first duality
  (`downCross`) or of the second (`downCross'`); the two agree in `U` by the cyclicity relation.
  The first sideways crossing is also the cup `1 ⇒ F_j E_j` on the right, the downward crossing
  `F_i F_j ⇒ F_j F_i` in the middle and the cap `E_j F_j ⇒ 1` on the left; the second is also
  the cup `1 ⇒ E_j F_j` on the left, the downward crossing `F_j F_i ⇒ F_i F_j` in the middle and
  the cap `F_j E_j ⇒ 1` on the right. The proofs slide the outer cup and cap past the layers
  beside them by the interchange law and remove two zigzags.
* For `sl₂ × sl₂` neither of the two sideways crossings of the two different colours at the
  weight `(1, -1)` is zero: the tensor product of the two-dimensional representations of the
  two factors (`Canon/Lemmas/KacMoody/TwoColour.lean`) gives a multiplicative linear form on the
  2-morphisms that is `1` on identities.
-/

namespace KacMoody.Sideways

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

variable {I : Type u} {X : Type v} [AddCommGroup X]

section Link

variable {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)

variable [Fact (IsBubbleCompatible α h Q c)]

/-- The sideways crossings of `U` for the colours `i`, `j` are the classes of the diagrams
`σ_{ji,λ}` and `σ'_{ji,λ}` of the mixed relations of `U`, and so are their general forms in
every 2-category presented with these generators. -/
theorem U_sidewaysCrossings_eq_sigma (i j : I) (lam nu : X) (hν : lam - α i + α j = nu) :
    U.sidewaysCrossings k α h Q c i j lam nu hν =
        (cell _ _ (sigma k α lam j i) (by exact sigma_mem_cells lam j i),
          cell _ _ (sigma' k α lam j i) (by exact sigma'_mem_cells lam j i)) ∧
      sidewaysPair (k := k) (R := R) i j lam nu hν =
        (cell _ _ (sigma k α lam j i) (by exact sigma_mem_cells lam j i),
          cell _ _ (sigma' k α lam j i) (by exact sigma'_mem_cells lam j i)) :=
  ⟨rfl, rfl⟩

end Link

section Inverse

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)

variable [Fact (IsBubbleCompatible α h Q c)]

/-- For `i ≠ j` the two sideways crossings of `U` are inverse to each other: both composites
are identities. -/
theorem U_sidewaysCrossings_comp (i j : I) (hij : i ≠ j) (lam nu : X)
    (hν : lam - α i + α j = nu) :
    (U.sidewaysCrossings k α h Q c i j lam nu hν).1 ≫
          (U.sidewaysCrossings k α h Q c i j lam nu hν).2 = 𝟙 _ ∧
      (U.sidewaysCrossings k α h Q c i j lam nu hν).2 ≫
          (U.sidewaysCrossings k α h Q c i j lam nu hν).1 = 𝟙 _ := by
  have hR : ∀ lam x y, extendedRel k α h c lam x y ⊆
      coreRel k α Q lam x y ∪ extendedRel k α h c lam x y := fun _ _ _ => Set.subset_union_right
  constructor
  · have hmem : sigma k α lam j i * sigma' k α lam j i - 1 ∈
        extendedRel k α h c lam [(1, j), (-1, i)] [(1, j), (-1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨j, i, hij.symm, rfl, rfl, rfl⟩))))))))
    exact cell_eq_cell_iff.2 (mem_ideal_of_mem (hR _ _ _ hmem)
      (extendedRel_subset_cells h c lam _ _ hmem))
  · have hmem : sigma' k α lam j i * sigma k α lam j i - 1 ∈
        extendedRel k α h c lam [(-1, i), (1, j)] [(-1, i), (1, j)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨j, i, hij.symm, rfl, rfl, rfl⟩)))))))))
    exact cell_eq_cell_iff.2 (mem_ideal_of_mem (hR _ _ _ hmem)
      (extendedRel_subset_cells h c lam _ _ hmem))

/-- For `i ≠ j` the 1-morphisms `E_j F_i 1_λ` and `F_i E_j 1_λ` of `U` are isomorphic, by the
sideways crossings. -/
theorem U_nonempty_iso_E_F (i j : I) (hij : i ≠ j) (lam nu : X) (hν : lam - α i + α j = nu) :
    ∃ e : (U.F k α h Q c i lam (lam - α i) rfl ≫ U.E k α h Q c j (lam - α i) nu hν) ≅
        (U.E k α h Q c j lam (lam + α j) rfl ≫
          U.F k α h Q c i (lam + α j) nu (by rw [← hν]; abel)),
      e.hom = (U.sidewaysCrossings k α h Q c i j lam nu hν).1 ∧
        e.inv = (U.sidewaysCrossings k α h Q c i j lam nu hν).2 :=
  ⟨⟨_, _, (U_sidewaysCrossings_comp k α h Q c i j hij lam nu hν).1,
    (U_sidewaysCrossings_comp k α h Q c i j hij lam nu hν).2⟩, rfl, rfl⟩

/-- For `i = j` and `⟨h_i, λ⟩ ≤ 0` the composite of the two sideways crossings of `U` on
`E_i F_i 1_λ` is minus the identity: the relation `1 = -σ ; σ' + ⋯` has no further terms. -/
theorem U_sidewaysCrossings_comp_self_of_nonpos (i : I) (lam nu : X) (hd : h i lam ≤ 0)
    (hν : lam - α i + α i = nu) :
    (U.sidewaysCrossings k α h Q c i i lam nu hν).1 ≫
        (U.sidewaysCrossings k α h Q c i i lam nu hν).2 = -𝟙 _ := by
  have hmem : 1 + sigma k α lam i i * sigma' k α lam i i -
      ∑ f₁ ∈ Finset.range (h i lam).toNat, ∑ f₂ ∈ Finset.range ((h i lam).toNat - f₁),
        gen k α lam [] (Gen.dot i) [(-1, i)] ^ f₁ * gen k α lam [] (Gen.counit i) [] *
          ccwBubble k α h c lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - f₁ - f₂) ∈
      extendedRel k α h c lam [(1, i), (-1, i)] [(1, i), (-1, i)] :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))))))))))
  have h3 := mem_ideal_of_mem
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
    (Set.mem_union_right _ hmem) (extendedRel_subset_cells h c lam _ _ hmem)
  rw [Int.toNat_of_nonpos hd, Finset.range_zero, Finset.sum_empty, sub_zero] at h3
  have h4 : sigma k α lam i i * sigma' k α lam i i - -1 =
      1 + sigma k α lam i i * sigma' k α lam i i := by
    rw [sub_neg_eq_add, add_comm]
  exact cell_eq_cell_iff
    (f := U.F k α h Q c i lam (lam - α i) rfl ≫ U.E k α h Q c i (lam - α i) nu hν)
    (g := U.F k α h Q c i lam (lam - α i) rfl ≫ U.E k α h Q c i (lam - α i) nu hν)
    (hm := mul_mem_cells (sigma_mem_cells lam i i) (sigma'_mem_cells lam i i))
    (hn := neg_mem (one_mem_cells _ _)) |>.2 (by rw [h4]; exact h3)

/-- For `i = j` and `⟨h_i, λ⟩ ≥ 0` the composite of the two sideways crossings of `U` on
`F_i E_i 1_λ` is minus the identity: the relation `1 = -σ' ; σ + ⋯` has no further terms. -/
theorem U_sidewaysCrossings_comp_self_of_nonneg (i : I) (lam nu : X) (hd : 0 ≤ h i lam)
    (hν : lam - α i + α i = nu) :
    (U.sidewaysCrossings k α h Q c i i lam nu hν).2 ≫
        (U.sidewaysCrossings k α h Q c i i lam nu hν).1 = -𝟙 _ := by
  have hmem : 1 + sigma' k α lam i i * sigma k α lam i i -
      ∑ g₁ ∈ Finset.range (-h i lam).toNat, ∑ g₂ ∈ Finset.range ((-h i lam).toNat - g₁),
        gen k α lam [(-1, i)] (Gen.dot i) [] ^ g₁ * gen k α lam [] (Gen.lcounit i) [] *
          cwBubble k α h c lam i g₂ * gen k α lam [] (Gen.unit i) [] *
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - g₁ - g₂) ∈
      extendedRel k α h c lam [(-1, i), (1, i)] [(-1, i), (1, i)] :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (⟨i, rfl, rfl, rfl⟩)))))))))))))
  have h3 := mem_ideal_of_mem
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
    (Set.mem_union_right _ hmem) (extendedRel_subset_cells h c lam _ _ hmem)
  rw [Int.toNat_of_nonpos (neg_nonpos.2 hd), Finset.range_zero, Finset.sum_empty, sub_zero] at h3
  have h4 : sigma' k α lam i i * sigma k α lam i i - -1 =
      1 + sigma' k α lam i i * sigma k α lam i i := by
    rw [sub_neg_eq_add, add_comm]
  exact cell_eq_cell_iff
    (f := U.E k α h Q c i lam (lam + α i) rfl ≫
      U.F k α h Q c i (lam + α i) nu (by rw [← hν]; abel))
    (g := U.E k α h Q c i lam (lam + α i) rfl ≫
      U.F k α h Q c i (lam + α i) nu (by rw [← hν]; abel))
    (hm := mul_mem_cells (sigma'_mem_cells lam i i) (sigma_mem_cells lam i i))
    (hn := neg_mem (one_mem_cells _ _)) |>.2 (by rw [h4]; exact h3)

/-- For `i = j` and `⟨h_i, λ⟩ = 0` the 1-morphisms `E_i F_i 1_λ` and `F_i E_i 1_λ` of `U` are
isomorphic, by the first sideways crossing and the opposite of the second. -/
theorem U_nonempty_iso_E_F_self (i : I) (lam nu : X) (hd : h i lam = 0)
    (hν : lam - α i + α i = nu) :
    ∃ e : (U.F k α h Q c i lam (lam - α i) rfl ≫ U.E k α h Q c i (lam - α i) nu hν) ≅
        (U.E k α h Q c i lam (lam + α i) rfl ≫
          U.F k α h Q c i (lam + α i) nu (by rw [← hν]; abel)),
      e.hom = (U.sidewaysCrossings k α h Q c i i lam nu hν).1 ∧
        e.inv = -(U.sidewaysCrossings k α h Q c i i lam nu hν).2 :=
  ⟨⟨_, _, by
      rw [Preadditive.comp_neg, U_sidewaysCrossings_comp_self_of_nonpos k α h Q c i lam nu hd.le,
        neg_neg], by
      rw [Preadditive.neg_comp, U_sidewaysCrossings_comp_self_of_nonneg k α h Q c i lam nu hd.ge,
        neg_neg]⟩, rfl, rfl⟩

end Inverse

section Degree

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

/-- Both sideways crossings of `U` have degree zero for the grading of `U`, for all colours
`i` and `j`. -/
theorem U_sidewaysCrossings_mem_deg_zero (i j : I) (lam nu : X) (hν : lam - α i + α j = nu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (U.sidewaysCrossings k α h Q c i j lam nu hν).1 ∈ Grading.deg _ _ 0 ∧
      (U.sidewaysCrossings k α h Q c i j lam nu hν).2 ∈ Grading.deg _ _ 0 :=
  ⟨mk_mem_grading_deg _ _ _ (sigma_mem_homogeneousPart (leftDeg C h) hα lam j i),
    mk_mem_grading_deg _ _ _ (sigma'_mem_homogeneousPart hα lam j i)⟩

end Degree

section Bent

variable (k : Type w) [CommRing k] (α : I → X)

/-- The crossing of two downward strands from `F_i F_j 1_μ` to `F_j F_i 1_μ`: the crossing
`E_i E_j ⇒ E_j E_i` of two upward strands rotated by the cups `1 ⇒ F E` and the caps `E F ⇒ 1`
of the first duality. -/
def downCross (mu : X) (i j : I) : PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  gen k α mu [] (Gen.unit j) [(-1, i), (-1, j)] *
    gen k α mu [(-1, j)] (Gen.unit i) [(1, j), (-1, i), (-1, j)] *
    gen k α mu [(-1, j), (-1, i)] (Gen.cross i j) [(-1, i), (-1, j)] *
    gen k α mu [(-1, j), (-1, i), (1, j)] (Gen.counit i) [(-1, j)] *
    gen k α mu [(-1, j), (-1, i)] (Gen.counit j) []

/-- The crossing of two downward strands is a span of diagrams from `F_i F_j` to `F_j F_i`. -/
theorem downCross_mem_cells (mu : X) (i j : I) :
    downCross k α mu i j ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      mu [(-1, i), (-1, j)] [(-1, j), (-1, i)] :=
  mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells
    (gen_unit_mem_cells mu [] j [(-1, i), (-1, j)])
    (gen_unit_mem_cells mu [(-1, j)] i [(1, j), (-1, i), (-1, j)]))
    (gen_cross_mem_cells mu [(-1, j), (-1, i)] i j [(-1, i), (-1, j)]))
    (gen_counit_mem_cells mu [(-1, j), (-1, i), (1, j)] i [(-1, j)]))
    (gen_counit_mem_cells mu [(-1, j), (-1, i)] j [])

/-- The crossing of two downward strands from `F_i F_j 1_μ` to `F_j F_i 1_μ` obtained with the
second duality: the crossing `E_i E_j ⇒ E_j E_i` of two upward strands rotated by the cups
`1 ⇒ E F` and the caps `F E ⇒ 1`. -/
def downCross' (mu : X) (i j : I) : PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  gen k α mu [(-1, i), (-1, j)] (Gen.lunit i) [] *
    gen k α mu [(-1, i), (-1, j), (1, i)] (Gen.lunit j) [(-1, i)] *
    gen k α mu [(-1, i), (-1, j)] (Gen.cross i j) [(-1, j), (-1, i)] *
    gen k α mu [(-1, i)] (Gen.lcounit j) [(1, i), (-1, j), (-1, i)] *
    gen k α mu [] (Gen.lcounit i) [(-1, j), (-1, i)]

/-- The crossing of two downward strands obtained with the second duality is a span of diagrams
from `F_i F_j` to `F_j F_i`. -/
theorem downCross'_mem_cells (mu : X) (i j : I) :
    downCross' k α mu i j ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      mu [(-1, i), (-1, j)] [(-1, j), (-1, i)] :=
  mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells
    (gen_lunit_mem_cells mu [(-1, i), (-1, j)] i [])
    (gen_lunit_mem_cells mu [(-1, i), (-1, j), (1, i)] j [(-1, i)]))
    (gen_cross_mem_cells mu [(-1, i), (-1, j)] i j [(-1, j), (-1, i)]))
    (gen_lcounit_mem_cells mu [(-1, i)] j [(1, i), (-1, j), (-1, i)]))
    (gen_lcounit_mem_cells mu [] i [(-1, j), (-1, i)])

/-- The first sideways crossing with the strand of colour `j` bent instead, for a crossing `d`
of downward strands from `F_i F_j` to `F_j F_i` over the weight `λ + α_j`: the cup
`1 ⇒ F_j E_j` on the right of `E_j F_i`, then `d` in the middle of `E_j F_i F_j E_j`, then the
cap `E_j F_j ⇒ 1` on the left of `E_j F_j F_i E_j`. -/
def bentFst (lam : X) (i j : I) (d : PreCell k (Letter I) (Gen I X (LeftGen I X))) :
    PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  gen k α lam [(1, j), (-1, i)] (Gen.unit j) [] * whisk k [(1, j)] [(1, j)] d *
    gen k α lam [] (Gen.counit j) [(-1, i), (1, j)]

/-- The bent form of the first sideways crossing is a span of diagrams from `E_j F_i` to
`F_i E_j`. -/
theorem bentFst_mem_cells (lam : X) (i j : I)
    {d : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hd : d ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (act α (1, j) lam) [(-1, i), (-1, j)] [(-1, j), (-1, i)]) :
    bentFst k α lam i j d ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      lam [(1, j), (-1, i)] [(-1, i), (1, j)] := by
  have h1 : gen k α lam [(1, j), (-1, i)] (Gen.unit j) [] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, j), (-1, i)] [(1, j), (-1, i), (-1, j), (1, j)] :=
    gen_unit_mem_cells lam [(1, j), (-1, i)] j []
  have h2 : whisk k [(1, j)] [(1, j)] d ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, j), (-1, i), (-1, j), (1, j)] [(1, j), (-1, j), (-1, i), (1, j)] :=
    whisk_mem_cells (a := lam) (x := [(-1, i), (-1, j)]) (y := [(-1, j), (-1, i)]) [(1, j)]
      [(1, j)] hd
  have h3 : gen k α lam [] (Gen.counit j) [(-1, i), (1, j)] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, j), (-1, j), (-1, i), (1, j)] [(-1, i), (1, j)] :=
    gen_counit_mem_cells lam [] j [(-1, i), (1, j)]
  exact mul_mem_cells (mul_mem_cells h1 h2) h3

/-- The second sideways crossing with the strand of colour `j` bent instead, for a crossing `d`
of downward strands from `F_j F_i` to `F_i F_j` over the weight `λ + α_j`: the cup
`1 ⇒ E_j F_j` on the left of `F_i E_j`, then `d` in the middle of `E_j F_j F_i E_j`, then the
cap `F_j E_j ⇒ 1` on the right of `E_j F_i F_j E_j`. -/
def bentSnd (lam : X) (i j : I) (d : PreCell k (Letter I) (Gen I X (LeftGen I X))) :
    PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  gen k α lam [] (Gen.lunit j) [(-1, i), (1, j)] * whisk k [(1, j)] [(1, j)] d *
    gen k α lam [(1, j), (-1, i)] (Gen.lcounit j) []

/-- The bent form of the second sideways crossing is a span of diagrams from `F_i E_j` to
`E_j F_i`. -/
theorem bentSnd_mem_cells (lam : X) (i j : I)
    {d : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hd : d ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (act α (1, j) lam) [(-1, j), (-1, i)] [(-1, i), (-1, j)]) :
    bentSnd k α lam i j d ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      lam [(-1, i), (1, j)] [(1, j), (-1, i)] := by
  have h1 : gen k α lam [] (Gen.lunit j) [(-1, i), (1, j)] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(-1, i), (1, j)] [(1, j), (-1, j), (-1, i), (1, j)] :=
    gen_lunit_mem_cells lam [] j [(-1, i), (1, j)]
  have h2 : whisk k [(1, j)] [(1, j)] d ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, j), (-1, j), (-1, i), (1, j)] [(1, j), (-1, i), (-1, j), (1, j)] :=
    whisk_mem_cells (a := lam) (x := [(-1, j), (-1, i)]) (y := [(-1, i), (-1, j)]) [(1, j)]
      [(1, j)] hd
  have h3 : gen k α lam [(1, j), (-1, i)] (Gen.lcounit j) [] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, j), (-1, i), (-1, j), (1, j)] [(1, j), (-1, i)] :=
    gen_lcounit_mem_cells lam [(1, j), (-1, i)] j []
  exact mul_mem_cells (mul_mem_cells h1 h2) h3

variable {k α}

/-- Whiskering a one-layer diagram over the weight `mu` reached from `lam` by the word `v`. -/
theorem whisk_gen (u v u' v' : List (Letter I)) (g : X → Gen I X (LeftGen I X)) (lam mu : X)
    (hv : wordAct (act α) v lam = mu) :
    whisk k u v (gen k α mu u' g v') = gen k α lam (u ++ u') g (v' ++ v) := by
  subst hv
  simp only [gen, whisk_ι, wordAct_append]

variable {R : X → List (Letter I) → List (Letter I) →
  Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

/-- In a 2-category presented with the generators of Khovanov and Lauda in which the cup
`1 ⇒ F_j E_j` and the cap `E_j F_j ⇒ 1` satisfy the zigzag identity on `E_j`, the diagram `σ`
with the strand of colour `i` bent and its form with the strand of colour `j` bent differ by a
relation. -/
theorem bentFst_sub_sigma_mem_ideal
    (hR : ∀ (mu : X) (j : I), gen k α mu [(1, j)] (Gen.unit j) [] *
      gen k α mu [] (Gen.counit j) [(1, j)] - 1 ∈ R mu [(1, j)] [(1, j)])
    (lam : X) (i j : I) :
    bentFst k α lam i j (downCross k α (act α (1, j) lam) i j) - sigma k α lam j i ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
        [(1, j), (-1, i)] [(-1, i), (1, j)] := by
  have hreg1 : wordAct (act α) [(1, j), (-1, i), (-1, j), (1, j)] lam =
      wordAct (act α) [(-1, i), (1, j)] lam := by
    simp only [wordAct_cons, wordAct_nil, act_one, act_neg_one]
    abel
  have hreg2 : wordAct (act α) [(-1, j), (1, j)] lam = lam := by
    simp only [wordAct_cons, wordAct_nil, act_one, act_neg_one]
    abel
  -- the zigzag relation over any base weight
  have hz : ∀ mu : X, gen k α mu [(1, j)] (Gen.unit j) [] *
      gen k α mu [] (Gen.counit j) [(1, j)] - 1 ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R mu
        [(1, j)] [(1, j)] := fun mu =>
    mem_ideal_of_mem (hR mu j) (sub_mem (mul_mem_cells (gen_unit_mem_cells mu [(1, j)] j [])
      (gen_counit_mem_cells mu [] j [(1, j)])) (one_mem_cells _ _))
  -- the layers of the diagrams
  have c1 : gen k α lam [(1, j), (-1, i)] (Gen.unit j) [] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, j), (-1, i)] [(1, j), (-1, i), (-1, j), (1, j)] :=
    gen_unit_mem_cells lam [(1, j), (-1, i)] j []
  have c2 : gen k α lam [(1, j)] (Gen.unit j) [(-1, i), (-1, j), (1, j)] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, j), (-1, i), (-1, j), (1, j)] [(1, j), (-1, j), (1, j), (-1, i), (-1, j), (1, j)] :=
    gen_unit_mem_cells lam [(1, j)] j [(-1, i), (-1, j), (1, j)]
  have c3 : gen k α lam [] (Gen.unit i) [(1, j), (-1, i), (-1, j), (1, j)] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, j), (-1, i), (-1, j), (1, j)] [(-1, i), (1, i), (1, j), (-1, i), (-1, j), (1, j)] :=
    gen_unit_mem_cells lam [] i [(1, j), (-1, i), (-1, j), (1, j)]
  have c4 : gen k α lam [(-1, i)] (Gen.cross i j) [(-1, i), (-1, j), (1, j)] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(-1, i), (1, i), (1, j), (-1, i), (-1, j), (1, j)]
        [(-1, i), (1, j), (1, i), (-1, i), (-1, j), (1, j)] :=
    gen_cross_mem_cells lam [(-1, i)] i j [(-1, i), (-1, j), (1, j)]
  have c5 : gen k α lam [(-1, i), (1, j)] (Gen.counit i) [(-1, j), (1, j)] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(-1, i), (1, j), (1, i), (-1, i), (-1, j), (1, j)] [(-1, i), (1, j), (-1, j), (1, j)] :=
    gen_counit_mem_cells lam [(-1, i), (1, j)] i [(-1, j), (1, j)]
  have c6 : gen k α lam [(-1, i)] (Gen.counit j) [(1, j)] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(-1, i), (1, j), (-1, j), (1, j)] [(-1, i), (1, j)] :=
    gen_counit_mem_cells lam [(-1, i)] j [(1, j)]
  have cN := mul_mem_cells (mul_mem_cells c3 c4) c5
  have cM := mul_mem_cells cN c6
  -- the cap on the left passes the layers on its right
  have hn : gen k α (wordAct (act α) [(1, j), (-1, i), (-1, j), (1, j)] lam) []
      (Gen.counit j) [] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (wordAct (act α) [(1, j), (-1, i), (-1, j), (1, j)] lam) [(1, j), (-1, j)] [] :=
    gen_counit_mem_cells _ [] j []
  have hA := exchange_mem_ideal (R := R) cM hn
  rw [whisk_gen _ _ _ _ _ lam _ rfl, whisk_gen _ _ _ _ _ lam _ hreg1.symm, whisk_nil,
    map_mul, map_mul, map_mul, whisk_gen _ _ _ _ _ lam lam rfl,
    whisk_gen _ _ _ _ _ lam lam rfl, whisk_gen _ _ _ _ _ lam lam rfl,
    whisk_gen _ _ _ _ _ lam lam rfl] at hA
  simp only [List.append_nil, List.nil_append, List.cons_append] at hA
  -- the zigzag of the cap on the left with the cup of the downward crossing
  have hB := whisk_mem_ideal (R := R) (a := lam) (x := [(1, j)]) (y := [(1, j)]) []
    [(-1, i), (-1, j), (1, j)] (hz _)
  rw [map_sub, map_mul, map_one, whisk_gen _ _ _ _ _ lam _ rfl,
    whisk_gen _ _ _ _ _ lam _ rfl] at hB
  simp only [List.append_nil, List.nil_append, List.cons_append] at hB
  -- the cup on the right passes the layers on its left
  have cm : gen k α lam [] (Gen.unit j) [] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [] [(-1, j), (1, j)] :=
    gen_unit_mem_cells lam [] j []
  have cs : sigma k α lam j i ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (wordAct (act α) [] lam) [(1, j), (-1, i)] [(-1, i), (1, j)] :=
    sigma_mem_cells lam j i
  have hC := exchange_mem_ideal (R := R) cm cs
  rw [whisk_nil, whisk_gen _ _ _ _ _ lam lam rfl, whisk_gen _ _ _ _ _ lam lam rfl, sigma,
    map_mul, map_mul, whisk_gen _ _ _ _ _ lam lam hreg2, whisk_gen _ _ _ _ _ lam lam hreg2,
    whisk_gen _ _ _ _ _ lam lam hreg2] at hC
  simp only [List.append_nil, List.nil_append, List.cons_append] at hC
  -- the zigzag of the cup on the right with the cap of the downward crossing
  have hD := whisk_mem_ideal (R := R) (a := lam) (x := [(1, j)]) (y := [(1, j)]) [(-1, i)] []
    (hz lam)
  rw [map_sub, map_mul, map_one, whisk_gen _ _ _ _ _ lam lam rfl,
    whisk_gen _ _ _ _ _ lam lam rfl] at hD
  simp only [List.append_nil, List.nil_append, List.cons_append] at hD
  -- the difference of the two diagrams is a combination of these four relations
  have hmu : act α (1, j) lam = wordAct (act α) [(1, j)] lam := rfl
  rw [bentFst, downCross, sigma, hmu, map_mul, map_mul, map_mul, map_mul,
    whisk_gen _ _ _ _ _ lam _ rfl, whisk_gen _ _ _ _ _ lam _ rfl, whisk_gen _ _ _ _ _ lam _ rfl,
    whisk_gen _ _ _ _ _ lam _ rfl, whisk_gen _ _ _ _ _ lam _ rfl]
  simp only [List.append_nil, List.nil_append, List.cons_append]
  have hA' := mul_mem_ideal_of_mem_cells' (mul_mem_cells c1 c2) hA
  have hB' := mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' c1 hB) cM
  have hC' := mul_mem_ideal_of_mem_cells hC c6
  have hD' := mul_mem_ideal_of_mem_cells' (sigma_mem_cells (k := k) (α := α) (regEx := leftReg)
    (domEx := leftDom) (codEx := leftCod) lam j i) hD
  rw [sigma] at hD'
  have h4 := add_mem (sub_mem (sub_mem hB' hA') hC') hD'
  convert h4 using 1
  noncomm_ring


/-- In a 2-category presented with the generators of Khovanov and Lauda in which the cup
`1 ⇒ E_j F_j` and the cap `F_j E_j ⇒ 1` satisfy the zigzag identity on `E_j`, the diagram `σ'`
with the strand of colour `i` bent and its form with the strand of colour `j` bent differ by a
relation. -/
theorem bentSnd_sub_sigma'_mem_ideal
    (hR : ∀ (mu : X) (j : I), gen k α mu [] (Gen.lunit j) [(1, j)] *
      gen k α mu [(1, j)] (Gen.lcounit j) [] - 1 ∈ R mu [(1, j)] [(1, j)])
    (lam : X) (i j : I) :
    bentSnd k α lam i j (downCross' k α (act α (1, j) lam) j i) - sigma' k α lam j i ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
        [(-1, i), (1, j)] [(1, j), (-1, i)] := by
  have hreg1 : wordAct (act α) [(1, j), (-1, i)] lam = wordAct (act α) [(-1, i), (1, j)] lam := by
    simp only [wordAct_cons, wordAct_nil, act_one, act_neg_one]
    abel
  have hreg2 : wordAct (act α) [(-1, j), (1, j)] lam = lam := by
    simp only [wordAct_cons, wordAct_nil, act_one, act_neg_one]
    abel
  -- the zigzag relation over any base weight
  have hz : ∀ mu : X, gen k α mu [] (Gen.lunit j) [(1, j)] *
      gen k α mu [(1, j)] (Gen.lcounit j) [] - 1 ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R mu
        [(1, j)] [(1, j)] := fun mu =>
    mem_ideal_of_mem (hR mu j) (sub_mem (mul_mem_cells (gen_lunit_mem_cells mu [] j [(1, j)])
      (gen_lcounit_mem_cells mu [(1, j)] j [])) (one_mem_cells _ _))
  -- the layers of the diagrams
  have c1 : gen k α lam [] (Gen.lunit j) [(-1, i), (1, j)] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(-1, i), (1, j)] [(1, j), (-1, j), (-1, i), (1, j)] :=
    gen_lunit_mem_cells lam [] j [(-1, i), (1, j)]
  have c2 : gen k α lam [(1, j), (-1, j), (-1, i)] (Gen.lunit j) [(1, j)] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, j), (-1, j), (-1, i), (1, j)] [(1, j), (-1, j), (-1, i), (1, j), (-1, j), (1, j)] :=
    gen_lunit_mem_cells lam [(1, j), (-1, j), (-1, i)] j [(1, j)]
  have c3 : gen k α lam [(1, j), (-1, j), (-1, i), (1, j)] (Gen.lunit i) [] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, j), (-1, j), (-1, i), (1, j)] [(1, j), (-1, j), (-1, i), (1, j), (1, i), (-1, i)] :=
    gen_lunit_mem_cells lam [(1, j), (-1, j), (-1, i), (1, j)] i []
  have c4 : gen k α lam [(1, j), (-1, j), (-1, i)] (Gen.cross j i) [(-1, i)] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, j), (-1, j), (-1, i), (1, j), (1, i), (-1, i)]
        [(1, j), (-1, j), (-1, i), (1, i), (1, j), (-1, i)] :=
    gen_cross_mem_cells lam [(1, j), (-1, j), (-1, i)] j i [(-1, i)]
  have c5 : gen k α lam [(1, j), (-1, j)] (Gen.lcounit i) [(1, j), (-1, i)] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, j), (-1, j), (-1, i), (1, i), (1, j), (-1, i)] [(1, j), (-1, j), (1, j), (-1, i)] :=
    gen_lcounit_mem_cells lam [(1, j), (-1, j)] i [(1, j), (-1, i)]
  have c6 : gen k α lam [(1, j)] (Gen.lcounit j) [(-1, i)] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, j), (-1, j), (1, j), (-1, i)] [(1, j), (-1, i)] :=
    gen_lcounit_mem_cells lam [(1, j)] j [(-1, i)]
  have cN := mul_mem_cells (mul_mem_cells c3 c4) c5
  have cM := mul_mem_cells cN c6
  -- the cap on the right passes the layers on its left
  have cm : gen k α lam [] (Gen.lcounit j) [] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(-1, j), (1, j)] [] :=
    gen_lcounit_mem_cells lam [] j []
  have cM' : gen k α lam [(1, j), (-1, j), (-1, i), (1, j)] (Gen.lunit i) [] *
        gen k α lam [(1, j), (-1, j), (-1, i)] (Gen.cross j i) [(-1, i)] *
        gen k α lam [(1, j), (-1, j)] (Gen.lcounit i) [(1, j), (-1, i)] *
        gen k α lam [(1, j)] (Gen.lcounit j) [(-1, i)] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (wordAct (act α) [(-1, j), (1, j)] lam) [(1, j), (-1, j), (-1, i), (1, j)]
        [(1, j), (-1, i)] := by
    rw [hreg2]
    exact cM
  have hA := exchange_mem_ideal (R := R) cm cM'
  rw [whisk_nil, whisk_gen _ _ _ _ _ lam lam rfl, whisk_gen _ _ _ _ _ lam lam rfl,
    map_mul, map_mul, map_mul, whisk_gen _ _ _ _ _ lam lam hreg2,
    whisk_gen _ _ _ _ _ lam lam hreg2, whisk_gen _ _ _ _ _ lam lam hreg2,
    whisk_gen _ _ _ _ _ lam lam hreg2] at hA
  simp only [List.append_nil, List.nil_append, List.cons_append] at hA
  -- the zigzag of the cap on the right with the cup of the downward crossing
  have hB := whisk_mem_ideal (R := R) (a := lam) (x := [(1, j)]) (y := [(1, j)])
    [(1, j), (-1, j), (-1, i)] [] (hz lam)
  rw [map_sub, map_mul, map_one, whisk_gen _ _ _ _ _ lam lam rfl,
    whisk_gen _ _ _ _ _ lam lam rfl] at hB
  simp only [List.append_nil, List.nil_append, List.cons_append] at hB
  -- the cup on the left passes the layers on its right
  have cn : gen k α (wordAct (act α) [(-1, i), (1, j)] lam) [] (Gen.lunit j) [] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (wordAct (act α) [(-1, i), (1, j)] lam) [] [(1, j), (-1, j)] :=
    gen_lunit_mem_cells _ [] j []
  have hC := exchange_mem_ideal (R := R) (sigma'_mem_cells (k := k) (α := α) lam j i) cn
  rw [whisk_nil, whisk_gen _ _ _ _ _ lam _ rfl, whisk_gen _ _ _ _ _ lam _ hreg1, sigma',
    map_mul, map_mul, whisk_gen _ _ _ _ _ lam lam rfl, whisk_gen _ _ _ _ _ lam lam rfl,
    whisk_gen _ _ _ _ _ lam lam rfl] at hC
  simp only [List.append_nil, List.nil_append, List.cons_append] at hC
  -- the zigzag of the cup on the left with the cap of the downward crossing
  have hD := whisk_mem_ideal (R := R) (a := lam) (x := [(1, j)]) (y := [(1, j)]) [] [(-1, i)]
    (hz _)
  rw [map_sub, map_mul, map_one, whisk_gen _ _ _ _ _ lam _ rfl,
    whisk_gen _ _ _ _ _ lam _ rfl] at hD
  simp only [List.append_nil, List.nil_append, List.cons_append] at hD
  -- the difference of the two diagrams is a combination of these four relations
  have hmu : act α (1, j) lam = wordAct (act α) [(1, j)] lam := rfl
  rw [bentSnd, downCross', sigma', hmu, map_mul, map_mul, map_mul, map_mul,
    whisk_gen _ _ _ _ _ lam _ rfl, whisk_gen _ _ _ _ _ lam _ rfl, whisk_gen _ _ _ _ _ lam _ rfl,
    whisk_gen _ _ _ _ _ lam _ rfl, whisk_gen _ _ _ _ _ lam _ rfl]
  simp only [List.append_nil, List.nil_append, List.cons_append]
  have hA' := mul_mem_ideal_of_mem_cells' (mul_mem_cells c1 c2) hA
  have hB' := mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' c1 hB) cM
  have hC' := mul_mem_ideal_of_mem_cells hC c6
  have hD' := mul_mem_ideal_of_mem_cells' (sigma'_mem_cells (k := k) (α := α) lam j i) hD
  rw [sigma'] at hD'
  have h4 := add_mem (add_mem (add_mem hA' hB') hC') hD'
  convert h4 using 1
  noncomm_ring


variable (k α) (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)

variable [Fact (IsBubbleCompatible α h Q c)]

/-- In `U` the two rotations of the crossing of two upward strands agree: the crossing of
downward strands from `F_i F_j 1_μ` to `F_j F_i 1_μ` obtained with the cups and caps of the
first duality is the one obtained with those of the second duality. -/
theorem U_downCross_eq (i j : I) (mu nu : X) (hν : mu - α j - α i = nu) :
    cell (U.F k α h Q c j mu (mu - α j) rfl ≫ U.F k α h Q c i (mu - α j) nu hν)
        (U.F k α h Q c i mu (mu - α i) rfl ≫
          U.F k α h Q c j (mu - α i) nu (by rw [← hν]; abel))
        (downCross k α mu i j) (downCross_mem_cells k α mu i j) =
      cell _ _ (downCross' k α mu i j) (by exact downCross'_mem_cells k α mu i j) := by
  have hmem : downCross k α mu i j - downCross' k α mu i j ∈
      extendedRel k α h c mu [(-1, i), (-1, j)] [(-1, j), (-1, i)] :=
    Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, rfl⟩)))
  exact cell_eq_cell_iff
    (f := U.F k α h Q c j mu (mu - α j) rfl ≫ U.F k α h Q c i (mu - α j) nu hν)
    (g := U.F k α h Q c i mu (mu - α i) rfl ≫
      U.F k α h Q c j (mu - α i) nu (by rw [← hν]; abel))
    (hm := downCross_mem_cells k α mu i j) (hn := downCross'_mem_cells k α mu i j) |>.2
    (mem_ideal_of_mem (Set.mem_union_right _ hmem) (extendedRel_subset_cells h c mu _ _ hmem))

/-- Bending the other strand gives the same 2-morphism of `U`: the first sideways crossing,
from `E_j F_i 1_λ` to `F_i E_j 1_λ`, is also the composite of the cup `1 ⇒ F_j E_j` on the
right, the crossing of downward strands `F_i F_j ⇒ F_j F_i` in the middle and the cap
`E_j F_j ⇒ 1` on the left. -/
theorem U_sidewaysCrossings_fst_eq_bent (i j : I) (lam nu : X) (hν : lam - α i + α j = nu) :
    (U.sidewaysCrossings k α h Q c i j lam nu hν).1 =
      cell _ _ (bentFst k α lam i j (downCross k α (act α (1, j) lam) i j))
        (by exact bentFst_mem_cells k α lam i j (downCross_mem_cells k α _ i j)) := by
  have key := bentFst_sub_sigma_mem_ideal
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
    (fun mu j => Set.mem_union_left _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨j, rfl, rfl, rfl⟩))))))))) lam i j
  exact (cell_eq_cell_iff
    (f := U.F k α h Q c i lam (lam - α i) rfl ≫ U.E k α h Q c j (lam - α i) nu hν)
    (g := U.E k α h Q c j lam (lam + α j) rfl ≫
      U.F k α h Q c i (lam + α j) nu (by rw [← hν]; abel))
    (hm := bentFst_mem_cells k α lam i j (downCross_mem_cells k α _ i j))
    (hn := sigma_mem_cells lam j i) |>.2 key).symm

/-- Bending the other strand gives the same 2-morphism of `U`: the second sideways crossing,
from `F_i E_j 1_λ` to `E_j F_i 1_λ`, is also the composite of the cup `1 ⇒ E_j F_j` on the
left, the crossing of downward strands `F_j F_i ⇒ F_i F_j` in the middle and the cap
`F_j E_j ⇒ 1` on the right. -/
theorem U_sidewaysCrossings_snd_eq_bent (i j : I) (lam nu : X) (hν : lam - α i + α j = nu) :
    (U.sidewaysCrossings k α h Q c i j lam nu hν).2 =
      cell _ _ (bentSnd k α lam i j (downCross k α (act α (1, j) lam) j i))
        (by exact bentSnd_mem_cells k α lam i j (downCross_mem_cells k α _ j i)) := by
  have key := bentSnd_sub_sigma'_mem_ideal
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
    (fun mu j => Set.mem_union_right _ (Or.inl ⟨j, rfl, rfl, rfl⟩)) lam i j
  have hmem : downCross k α (act α (1, j) lam) j i - downCross' k α (act α (1, j) lam) j i ∈
      extendedRel k α h c (act α (1, j) lam) [(-1, j), (-1, i)] [(-1, i), (-1, j)] :=
    Or.inr (Or.inr (Or.inr (Or.inl ⟨j, i, rfl, rfl, rfl⟩)))
  have hcyc := whisk_mem_ideal
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) (a := lam)
    (x := [(-1, j), (-1, i)]) (y := [(-1, i), (-1, j)]) [(1, j)] [(1, j)]
    (mem_ideal_of_mem (Set.mem_union_right _ hmem) (extendedRel_subset_cells h c _ _ _ hmem))
  have c1 : gen k α lam [] (Gen.lunit j) [(-1, i), (1, j)] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(-1, i), (1, j)] [(1, j), (-1, j), (-1, i), (1, j)] :=
    gen_lunit_mem_cells lam [] j [(-1, i), (1, j)]
  have c7 : gen k α lam [(1, j), (-1, i)] (Gen.lcounit j) [] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, j), (-1, i), (-1, j), (1, j)] [(1, j), (-1, i)] :=
    gen_lcounit_mem_cells lam [(1, j), (-1, i)] j []
  have h5 := add_mem (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' c1 hcyc) c7) key
  have h6 : bentSnd k α lam i j (downCross k α (act α (1, j) lam) j i) - sigma' k α lam j i ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) lam
        [(-1, i), (1, j)] [(1, j), (-1, i)] := by
    convert h5 using 1
    rw [bentSnd, bentSnd, map_sub]
    noncomm_ring
  exact (cell_eq_cell_iff
    (f := U.E k α h Q c j lam (lam + α j) rfl ≫
      U.F k α h Q c i (lam + α j) nu (by rw [← hν]; abel))
    (g := U.F k α h Q c i lam (lam - α i) rfl ≫ U.E k α h Q c j (lam - α i) nu hν)
    (hm := bentSnd_mem_cells k α lam i j (downCross_mem_cells k α _ j i))
    (hn := sigma'_mem_cells lam j i) |>.2 h6).symm

end Bent

section Example

/-- In the 2-category of Khovanov and Lauda of `sl₂ × sl₂` over a field (two colours, weights
`ℤ × ℤ`, simple roots `(2, 0)` and `(0, 2)`, simple coroots the two coordinates, the matrix `Q`
with `1` off the diagonal, bubble parameters `1`), neither of the two sideways crossings
between `E_2 F_1 1_λ` and `F_1 E_2 1_λ` at the weight `λ = (1, -1)` is zero. -/
theorem U_sidewaysCrossings_ne_zero (k : Type w) [Field k] :
    (U.sidewaysCrossings k TwoColour.root TwoColour.coroot (TwoColour.Q 1) (fun _ _ => 1)
        false true (1, -1) (-1, 1) rfl).1 ≠ 0 ∧
      (U.sidewaysCrossings k TwoColour.root TwoColour.coroot (TwoColour.Q 1) (fun _ _ => 1)
        false true (1, -1) (-1, 1) rfl).2 ≠ 0 := by
  have hc : ∀ (lam : ℤ × ℤ) (i j : Bool),
      (((fun _ _ => 1 : ℤ × ℤ → Bool → kˣ) (lam + TwoColour.root j) i : kˣ) : k) =
        (if i = j then 1 else 1) * ((fun _ _ => 1 : ℤ × ℤ → Bool → kˣ) lam i : kˣ) := by
    intro lam i j
    simp
  have hcomp := (U_sidewaysCrossings_comp k TwoColour.root TwoColour.coroot (TwoColour.Q 1)
    (fun _ _ => 1) false true (by decide) (1, -1) (-1, 1) rfl).1
  have h1 := congrArg (TwoColour.characterU (fun _ => 0) (fun _ _ => 1) (1 : k) (one_mul 1)
    (fun _ _ => 1) hc _ _) hcomp
  rw [TwoColour.characterU_comp] at h1
  have h2 : TwoColour.characterU (fun _ => 0) (fun _ _ => 1) (1 : k) (one_mul 1)
      (fun _ _ => 1) hc _ _ (𝟙 (U.F k TwoColour.root TwoColour.coroot (TwoColour.Q 1)
        (fun _ _ => 1) false (1, -1) ((1, -1) - TwoColour.root false) rfl ≫
        U.E k TwoColour.root TwoColour.coroot (TwoColour.Q 1) (fun _ _ => 1) true
          ((1, -1) - TwoColour.root false) (-1, 1) rfl)) = 1 :=
    character_id _ (by
      show Supported (act TwoColour.root) TwoColour.support (1, -1) [(1, true), (-1, false)]
      simp [wordAct, act, TwoColour.root, TwoColour.support])
  rw [h2] at h1
  constructor
  · intro h0
    rw [h0, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  · intro h0
    rw [h0, map_zero, mul_zero] at h1
    exact zero_ne_one h1

end Example

end KacMoody.Sideways
