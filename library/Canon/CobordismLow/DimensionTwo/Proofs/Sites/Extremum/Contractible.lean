import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.ContractionClass

/-!
# The extrema of one slot and class form a contractible space

The simplices of extrema with margins map to all by a weak equivalence.  On them the intervals are
squeezed by the cubes of the margins, the squeezed families contract to quadratic models, and
these are deformed to the standard one.  Hence the families with an extremum form of one slot and
one convex class of labels form a contractible space.

## Main definitions

* `CobordismLow.Sites.contractSweep`, `CobordismLow.Sites.contractFamily`: the contraction of the
  families with margins, and the models at its end.

## Main results

* `CobordismLow.Sites.isContractible_extremumPart`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat

noncomputable section

namespace CobordismLow.Sites

variable {ε : ℝ} {C : Set (ℝ × ℝ)} {d : Local.Index 2}
  {β : Fin (Bridge.toCanonGamma.obj d.1).card} {θ : ∀ i, Fin ((d.2.unop i).len + 1) →o Fin 2}
  (hε : ε = 1 ∨ ε = -1) (hθ : ∀ i, θ i 0 = 0 ∧ θ i (Fin.last _) = 1)

/-- The contraction of the squeezed members along their margins. -/
def contractSweep :
    Sweep (extremumMargins ε C d β θ).marked (extremumPart ε C d β θ : SSet.{0}) where
  value _ z b w := ⟨z.1.1.2.contracted hε z.2 (b := ⦋b⦌) w,
    z.1.1.2.isExtremumAt_contracted hε z.2 w⟩
  map_value _ z b c α w := Subtype.ext <|
    (z.1.1.2.contracted_comp hε z.2 (b := ⦋b⦌) (e := ⦋c⦌) w α).symm
  value_map _ _ f z b w := Subtype.ext <|
    IsExtremumAt.contracted_map f z.1.1 (ρ := z.1.2) (hε := hε) z.2
      ((extremumMargins ε C d β θ).marked.map f z).2 (b := ⦋b⦌) w

/-- The models at the end of the contraction. -/
def contractFamily : QuadraticFamily ε C θ (extremumMargins ε C d β θ).marked where
  data _ z := z.1.1.2.contractModel z.2
  admissible _ z := z.1.1.2.isAdmissible_contractModel hε hθ z.2
  tilt_eq_zero _ z s := z.1.1.2.contractModel_tilt z.2 s
  sameAt _ _ f z s := IsExtremumAt.sameAt_contractModel f z.1.1 (ρ := z.1.2) z.2
    ((extremumMargins ε C d β θ).marked.map f z).2 s

include hε hθ in
/-- **The extrema of one slot and one convex class of labels form a contractible space.** -/
theorem isContractible_extremumPart (hC : Convex ℝ C) {c : ℝ × ℝ} (hc : c ∈ C) :
    Canon.IsContractibleSSet (extremumPart ε C d β θ : SSet.{0}) := by
  set R := extremumMargins ε C d β θ
  have hne : (ε • dotForm) (Pi.single 1 1) (Pi.single 1 1) ≠ 0 := by
    rcases hε with rfl | rfl <;> simp [dotForm_apply]
  set v := standardVertex (d := d) β hε hθ
    (l := labelOfValues (ε • dotForm) c) (by rwa [normalValues_labelOfValues hne])
  obtain ⟨r, hr⟩ := R.exists_allows v (stdSimplex.vertex 0)
  let w : R.marked _⦋0⦌ := ⟨(v, ContinuousMap.const _ r), fun s ↦ by
    rwa [show s = stdSimplex.vertex 0 from
      @Subsingleton.elim _ (inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))) _ _]⟩
  let δ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, R.marked.obj L → C(Canon.TopologicalSimplex L.unop.len, ℝ) :=
    fun _ z ↦ cubeRate z.1.2
  have hδ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (z : R.marked.obj L) s, δ z s ∈ Ioc (0 : ℝ) 1 :=
    fun _ z ↦ cubeRate_mem z.2
  have hsq := (isHomotopic_squeezeMap R.proj δ hδ fun _ _ f z ↦ rfl).symm
  have hcon : Canon.IsHomotopic (squeezeMap R.proj δ hδ fun _ _ f z ↦ rfl)
      ((contractFamily hε hθ).map β) :=
    (contractSweep hε).isHomotopic (fun L z ↦ Subtype.ext (z.1.1.2.contracted_zero hε z.2))
      fun L z ↦ Subtype.ext (z.1.1.2.contracted_one hε hθ z.2)
  have hq : Canon.IsHomotopic R.proj (SSet.const v) :=
    hsq.trans (hcon.trans ((contractFamily hε hθ).isHomotopic_const hε hθ hC _))
  refine IsContractibleSSet.of_isWeakEquivalence (SSet.const v)
    (isWeakEquivalence_of_marked_deformation (SSet.const v) R.isWeakEquivalence_proj
      (SSet.const w) (SSet.stdSimplex.isTerminalObj₀.from R.marked) (.of_eq
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
      ((IsHomotopic.of_eq (SSet.comp_const _ _)).trans hq.symm))
    ((congrArg Canon.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).mpr
      (Canon.IsWeakEquivalence.id (Δ[0] : SSet.{0})))

end CobordismLow.Sites
