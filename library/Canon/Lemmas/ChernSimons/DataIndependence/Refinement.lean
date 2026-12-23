/-
The cochain of universal data for a fixed cocycle of the level.
-/
import Canon.ChernSimons.Classical.UniversalData
import Canon.Lemmas.ChernSimons.Universal.LevelCochain

/-!
# The cochain of universal data for a fixed cocycle

Universal data at a level have a cocycle on their base whose class is that of the level.  After a
change of the cochain by an integral cochain the cocycle is the pullback of any chosen cocycle of
the level by a classifying map, so that two universal data can be compared.

## Main results

* `ChernSimons.UniversalData.Refinement`: a cochain for a chosen cocycle of the level.
* `ChernSimons.UniversalData.nonempty_refinement`: there is one.
-/

open Bundle MulOpposite AlgebraicTopology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : singularCohomologyB ℤ BG ℤ 4}

/-- An equivariant map of the universal bundle of the data to `EG`, the map of the bases, and a
real cochain that is the one of the data modulo the integers and has for coboundary the
Chern–Weil form less the pullback of the cocycle `α`. -/
structure Refinement (D : UniversalData I G ξ lam) (α : singularCocyclesB ℤ BG ℤ 4) where
  /-- The equivariant map. -/
  lift : C(D.bundle.E, EG)
  /-- It commutes with the action of the group. -/
  lift_smul (g : G) (p : D.bundle.E) : lift (op g • p) = g⁻¹ • lift p
  /-- The map of the bases. -/
  base : C(D.B, BG)
  /-- It is covered by the equivariant map. -/
  base_proj (p : D.bundle.E) : base (D.bundle.proj p) = ξ (lift p)
  /-- The cochain. -/
  cochain : (SmoothSimplex D.IB D.B 3 →₀ ℤ) →+ ℝ
  /-- It is the cochain of the data modulo the integers. -/
  coe_cochain (x : SmoothSimplex D.IB D.B 3 →₀ ℤ) :
    (cochain x : AddCircle (1 : ℝ)) = D.cochain x
  /-- Its coboundary is the form less the pullback of the cocycle. -/
  cochain_boundary (C : SmoothSimplex D.IB D.B 4 →₀ ℤ) :
    cochain (chainBoundary 3 C) =
      chainIntegral D.IB D.chernWeilForm C - (pulledCochain D.IB base α.1 C : ℝ)

/-- Universal data have a cochain for every cocycle of the level. -/
theorem nonempty_refinement (D : UniversalData I G ξ lam) {α : singularCocyclesB ℤ BG ℤ 4}
    (hα : (Submodule.Quotient.mk α : singularCohomologyB ℤ BG ℤ 4) = lam) :
    Nonempty (D.Refinement α) := by
  obtain ⟨γ, ⟨-, -, f, hf, hc⟩, α₀, hα₀, ψ, hψ⟩ := D.cocycle_class
  obtain ⟨β, hβ⟩ : α.1 - α₀.1 ∈ singularCoboundariesB ℤ BG ℤ 4 :=
    (Submodule.Quotient.eq
      ((singularCoboundariesB ℤ BG ℤ 4).submoduleOf (singularCocyclesB ℤ BG ℤ 4))).1
        (hα.trans hα₀.symm)
  have hb : ∀ C : SmoothSimplex D.IB D.B 4 →₀ ℤ,
      pulledCochain D.IB γ β (chainBoundary 3 C) =
        pulledCochain D.IB γ α.1 C - pulledCochain D.IB γ α₀.1 C := by
    intro C
    have h := linearCombination_coboundary_eq_chainBoundary (I := D.IB)
      (singularCochainMap ℤ ℤ 3 γ β) C
    rw [← singularCochainMap_singularCoboundary, hβ, toSingularChain, Finsupp.lmapDomain_apply,
      Finsupp.linearCombination_mapDomain] at h
    refine h.symm.trans ?_
    simp [Finsupp.linearCombination_apply, mul_sub, Finsupp.sum_sub, map_sub]
  have hψ' : ∀ C : SmoothSimplex D.IB D.B 4 →₀ ℤ,
      ψ (chainBoundary 3 C) = D.cocycle.1 C - pulledCochain D.IB γ α₀.1 C :=
    fun C => DFunLike.congr_fun hψ C
  exact ⟨{
    lift := f
    lift_smul := fun g p => by
      have := hf g⁻¹ p
      exact (congrArg f (congrArg (fun a : G => op a • p) (inv_inv g).symm)).trans this
    base := γ
    base_proj := fun p => (hc p).symm
    cochain := D.cochain + (Int.castAddHom ℝ).comp (ψ - pulledCochain D.IB γ β).toAddMonoidHom
    coe_cochain := fun x => by
      show ((D.cochain x + ((ψ x - pulledCochain D.IB γ β x : ℤ) : ℝ) : ℝ) : AddCircle (1 : ℝ)) = _
      rw [AddCircle.coe_add, add_eq_left]
      exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨ψ x - pulledCochain D.IB γ β x, by simp⟩
    cochain_boundary := fun C => by
      show D.cochain (chainBoundary 3 C) + ((ψ (chainBoundary 3 C) -
        pulledCochain D.IB γ β (chainBoundary 3 C) : ℤ) : ℝ) = _
      rw [D.cochain_boundary, hψ', hb]
      push_cast
      ring }⟩

end ChernSimons.UniversalData
