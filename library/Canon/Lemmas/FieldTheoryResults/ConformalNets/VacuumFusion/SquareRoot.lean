/-
The `1 ⊠ 1` isomorphism in terms of functionals.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.FusedStandardForm
import Canon.Lemmas.VonNeumann.StandardForm.ConeDistance

/-!
# The `1 ⊠ 1` isomorphism in terms of square roots

In `L²` of an algebra a positive functional `φ` has a square root, the vector `v` of the cone with
`φ x = ⟪v, x v⟫`. The `1 ⊠ 1` isomorphism carries square roots to square roots: for `ξ` completely
positive and `η` in the cone, `ξ ⊠ η` goes to the square root of its functional on the algebra of
the upper half circle. No other morphism of sectors does this.

## Main definitions

* `VonNeumannAlgebra.StandardForm.IsSquareRoot`: square roots of functionals.
* `FieldTheoryResults.ConformalNets.CarriesSquareRoots`: morphisms that carry square roots to square roots.

## Main results

* `VonNeumannAlgebra.StandardForm.IsSquareRoot.unique`: there is at most one square root.
* `FieldTheoryResults.ConformalNets.isPositiveUnitary_iff_carriesSquareRoots`: only the positive unitary
  carries square roots to square roots.
* `FieldTheoryResults.ConformalNets.VacuumFusion.carriesSquareRoots_iff`: it is the `1 ⊠ 1` isomorphism.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra.StandardForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- `v` is the square root of the functional `φ` in the standard form `S`. -/
def IsSquareRoot (S : StandardForm M) (φ : M.toStarSubalgebra → ℂ) (v : S.space) : Prop :=
  v ∈ S.cone ∧ ∀ x, φ x = ⟪v, S.rep x v⟫_ℂ

/-- **A functional has at most one square root.** -/
theorem IsSquareRoot.unique {S : StandardForm M} {φ : M.toStarSubalgebra → ℂ} {v w : S.space}
    (hv : S.IsSquareRoot φ v) (hw : S.IsSquareRoot φ w) : v = w := by
  obtain ⟨x, -, h⟩ := S.exists_norm_sub_sq_le hv.1 hw.1
  rw [← hv.2, ← hw.2, sub_self, Complex.zero_re] at h
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h.antisymm (sq_nonneg _))))

end VonNeumannAlgebra.StandardForm

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- The morphism `f` from the fusion of two vacuum sectors to the vacuum sector of the fused defect
carries square roots to square roots: the product of two positive vectors goes to the square root of
its functional on the algebra of the upper half circle. -/
def CarriesSquareRoots (O : Operations) {A B C : FiniteNet} (D : Defect A B) (E : Defect B C)
    (f : (⟨A, C, O.comp D E, O.comp D E, O.horizontal (O.vacuum D) (O.vacuum E)⟩ : SectorObj) ⟶
      ⟨A, C, O.comp D E, O.comp D E, O.vacuum (O.comp D E)⟩) : Prop :=
  (SectorObj.upperFunctor.map f = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) ∧
      SectorObj.lowerFunctor.map f = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj)) ∧
    ∀ v ∈ positiveProducts O D E, (O.standard (O.comp D E)).IsSquareRoot
      (fun x => ⟪v, (O.horizontal (O.vacuum D) (O.vacuum E)).sector.upper _
        BiInterval.isUpper_standard x v⟫_ℂ) ((O.vacuumIso (O.comp D E)).symm (f.toCLM v))

variable {O : Operations} {A B C : FiniteNet} {D : Defect A B} {E : Defect B C}
  {f g : (⟨A, C, O.comp D E, O.comp D E, O.horizontal (O.vacuum D) (O.vacuum E)⟩ : SectorObj) ⟶
    ⟨A, C, O.comp D E, O.comp D E, O.vacuum (O.comp D E)⟩}

/-- A positive unitary carries square roots to square roots. -/
theorem IsPositiveUnitary.carriesSquareRoots (h : IsPositiveUnitary O D E f) :
    CarriesSquareRoots O D E f := by
  refine ⟨h.1, fun v hv => ⟨h.mem_cone hv, fun x => ?_⟩⟩
  obtain ⟨W, hW⟩ := h.2.1
  obtain ⟨w, hw⟩ := (O.vacuumIso (O.comp D E)).surjective (f.toCLM v)
  have e := ((isBimoduleUnitary_of_hom h.1.1 h.1.2 hW).1 x v).trans ((congrArg _ ((hW v).symm.trans
    hw.symm)).trans ((O.isBimoduleUnitary_vacuumIso (O.comp D E)).1 x w).symm)
  refine (W.inner_map_map _ _).symm.trans ?_
  rw [← hw, LinearIsometryEquiv.symm_apply_apply, ← hW v, ← hw]
  exact (congrArg _ e).trans ((O.vacuumIso (O.comp D E)).inner_map_map _ _)

/-- One morphism at most carries square roots to square roots. -/
theorem CarriesSquareRoots.unique (hf : CarriesSquareRoots O D E f)
    (hg : CarriesSquareRoots O D E g) : f = g :=
  Operations.sectorHom_eq (hf.1.1.trans hg.1.1.symm) (hf.1.2.trans hg.1.2.symm) <|
    DFunLike.congr_fun <| ContinuousLinearMap.ext_on dense_positiveProducts fun v hv =>
      (O.vacuumIso (O.comp D E)).symm.injective ((hf.2 v hv).unique (hg.2 v hv))

/-- **The positive unitary is the only morphism that carries square roots to square roots.** -/
theorem isPositiveUnitary_iff_carriesSquareRoots :
    IsPositiveUnitary O D E f ↔ CarriesSquareRoots O D E f := by
  obtain ⟨g, hg⟩ := exists_isPositiveUnitary O D E
  exact ⟨fun h => h.carriesSquareRoots, fun h => h.unique hg.carriesSquareRoots ▸ hg⟩

/-- **The `1 ⊠ 1` isomorphism is the only morphism that carries square roots to square roots.** -/
theorem VacuumFusion.carriesSquareRoots_iff (Ω : VacuumFusion O) :
    CarriesSquareRoots O D E f ↔ f = Ω.hom D E :=
  isPositiveUnitary_iff_carriesSquareRoots.symm.trans (Ω.isPositiveUnitary_iff D E f)

end FieldTheoryResults.ConformalNets

end
