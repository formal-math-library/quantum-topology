import Canon.Lemmas.ClassicalLanglands.DModule.PullbackOperator
import Canon.Lemmas.ClassicalLanglands.SixOperations.FibreChartExists
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenComponents
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamTopSection
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferLeftRigidity

/-!
# The top cohomology of Hom out of `D_{X→Y}` is `D_{Y←X}`

Let `f : X ⟶ Y` be smooth of relative dimension `d` between smooth schemes over an algebraically
closed field of characteristic zero. In a fibre chart both `H^d Hom(D_{X→Y}, I D_X)`, for an
injective resolution `I`, and `D_{Y←X}` are generated from the right by one section with the same
annihilator and the same left translates, so they are isomorphic there, and, the automorphisms of
`D_{Y←X}` being constants, everywhere.

## Main results

* `ClassicalLanglands.SixOperations.nonempty_isoOn_topBimodule_transferBimoduleLeft`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands.SixOperations

attribute [local instance] sectionsAlgebra

open SheafRightQuotient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) {d : ℕ}
  [SmoothOfRelativeDimension d f.left]
  {I : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
  (η : HomologicalComplex.single (SheafOfModules.{u} (differentialOperatorSheaf X))
    (ComplexShape.up ℤ) 0 ⟶ I)
  [∀ M, QuasiIso (η.app M)] (hI : ∀ M q, Injective ((I.obj M).X q))

/-- **The top cohomology of Hom out of the transfer bimodule of a smooth morphism is the left
transfer bimodule**, given that the fibre charts present the transfer bimodule. -/
theorem nonempty_isoOn_topBimodule_transferBimoduleLeft
    (h : ∀ x : X.left, ∃ (U : Opens X.left) (_ : x ∈ U)
      (e : ((transferBimodule f).overInverseImage (functionSetting_isSheaf f)).carrier.obj (op U))
      (a : Fin d → (differentialOperatorSheaf X).obj.obj (op U)),
      IsPresentedBy ((transferBimodule f).overInverseImage (functionSetting_isSheaf f)) e a ∧
        (∀ i i', Commute (a i) (a i')) ∧ IsLocallyRightRegular (differentialOperatorSheaf X) a)
    (hpres : ∀ c : FibreChart f d,
      IsPresentedBy ((transferBimodule f).overInverseImage (functionSetting_isSheaf f))
        (pullbackOperator f c.source) c.ops) :
    Nonempty (RelativeBimodule.IsoOn (topBimodule η hI h) (transferBimoduleLeft f) ⊤) := by
  let T := (transferBimodule f).overInverseImage (functionSetting_isSheaf f)
  refine RelativeBimodule.nonempty_isoOn_top_of_local (inverseImageScalars f)
    (commute_constantOn_inverseImageScalars f)
    ((topFunctor T I d).obj (SheafOfModules.unit (differentialOperatorSheaf X))).isSheaf
    (formRelativeAction f).isSheaf
    (fun Z hZ => Scheme.isOpen_of_mem_irreducibleComponents_of_smooth X.hom hZ) (fun x => ?_)
    fun x => ?_
  · obtain ⟨c, hx, -, -⟩ := exists_fibreChart_subset f d (W := ⊤) (W' := ⊤) (x := x) trivial trivial
    obtain ⟨v, hgen, hann, htr⟩ :=
      exists_topSection η hI (hpres c) c.commute_ops c.isLocallyRightRegular_ops h
    refine ⟨c.source, hx, RelativeBimodule.nonempty_isoOn_of_rightGenerated
      (e₁ := v) (e₂ := c.leftGenerator)
      ((topFunctor T I d).obj (SheafOfModules.unit (differentialOperatorSheaf X))).isSheaf
      (formRelativeAction f).isSheaf
      (fun W hW r y hy =>
        (hann hW r y hy).trans (c.moduleGerm_leftGenerator_eq_zero_iff hW r hy).symm)
      hgen c.isRightGeneratedBy_leftGenerator fun W hW s y hy => ?_⟩
    obtain ⟨W', hW', b, hy', hb, hT, hleft⟩ :=
      c.exists_translate_leftGenerator (functionSetting_isSheaf f) hW s hy
    exact ⟨W', hW', hy', b, htr (hW'.trans hW) _ b hb hT, hleft⟩
  · obtain ⟨c, hx, -, -⟩ := exists_fibreChart_subset f d (W := ⊤) (W' := ⊤) (x := x) trivial trivial
    exact ⟨c.source, hx, fun U hU hirr hne a => c.existsUnique_eq_scalar hU hirr hne a⟩

end ClassicalLanglands.SixOperations
