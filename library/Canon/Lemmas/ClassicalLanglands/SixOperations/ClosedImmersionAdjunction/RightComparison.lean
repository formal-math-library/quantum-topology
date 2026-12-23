import Canon.ClassicalLanglands.DModule.DirectImage
import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.Lemmas.ClassicalLanglands.DModule.AdaptedCover
import Canon.Lemmas.ClassicalLanglands.DModule.TransferImmersion
import Canon.Lemmas.ClassicalLanglands.LocalFrame.CoordinateCount
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Derived

/-!
# The right adjoint of a closed direct image is the extraordinary inverse image

For an immersion `f : X ⟶ Y` of smooth schemes the dimension of `X` at a point is at most that of
`Y`. If on each part of `X` where both are constant `D_{Y←X}` is presented by pullbacks of as many
sections of `D_Y` as the difference, and `D_{X→Y}` is there the top cohomology of its
homomorphisms, the derived functor of `M ↦ Hom(D_{Y←X}, f⁻¹M)` is `f^!` on objects bounded above.

## Main results

* `ClassicalLanglands.SixOperations.le_of_mem_dimensionPairLocus`
* `ClassicalLanglands.SixOperations.nonempty_minusEmbeddingRestrictionShriekIso`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite ComplexShape DerivedGeometry
  DerivedCategory

namespace ClassicalLanglands.SixOperations

open RelativeBimodule SheafRightQuotient

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) [IsImmersion f.left]

omit [CharZero k] in
/-- An immersion does not lower dimensions. -/
theorem le_of_mem_dimensionPairLocus {p : ℕ × ℕ} {x : X.left}
    (hx : x ∈ dimensionPairLocus f p) : p.1 ≤ p.2 := by
  have hz : f.left x ∈ f.left.coborderRange := subset_coborder ⟨x, rfl⟩
  obtain ⟨U, hU, hxU, hle, h⟩ := exists_adapted_affineOpen f le_rfl hz
  rcases h with hbot | ⟨hV, hπ, r, d, c, hker⟩
  · have hz' : x ∈ f.left ⁻¹ᵁ U := hxU
    rw [hbot] at hz'
    exact hz'.elim
  · obtain ⟨c', -⟩ := exists_coordinateSystem_deriv f c hπ hker
    have := smooth_sections (X := Y) hU
    have := smooth_sections (X := X) hV
    have hY := le_dimensionLocus_of_coordinateSystem hU (c.reindex finSumFinEquiv) hxU
    have hX := le_dimensionLocus_of_coordinateSystem hV c' (show x ∈ f.left ⁻¹ᵁ U from hxU)
    have h₁ : p.1 = r := by_contra fun h => ((pairwise_disjoint_dimensionLocus X h).le
      (show x ∈ dimensionLocus X p.1 ⊓ dimensionLocus X r from ⟨hx.1, hX⟩)).elim
    have h₂ : p.2 = r + d := by_contra fun h => ((pairwise_disjoint_dimensionLocus Y h).le
      (show f.left x ∈ dimensionLocus Y p.2 ⊓ dimensionLocus Y (r + d) from ⟨hx.2, hY⟩)).elim
    omega

variable [QuasiCompact X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf Y))).IsLeftAdjoint]
  (hT' : TopCat.Presheaf.IsSheaf (transferBimodule f).carrier.presheaf)
  (h : ∀ p, IsPresentedByPullbacks (transferBimoduleLeft f) (dimensionPairLocus f p) (p.2 - p.1))

/-- **`RHom(D_{Y←X}, f⁻¹-) ≅ f^!` on objects bounded above**, from the two local inputs. -/
theorem nonempty_minusEmbeddingRestrictionShriekIso
    (hiso : ∀ p, dimensionPairLocus f p ≠ ⊥ →
      ∀ {I : SheafOfModules.{u} (restrictSheafRing (dimensionPairLocus f p)
          (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)) ⥤
        CochainComplex (SheafOfModules.{u} (restrictSheafRing (dimensionPairLocus f p)
          (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))) ℤ}
      (η : HomologicalComplex.single _ (up ℤ) 0 ⟶ I) [∀ M, QuasiIso (η.app M)]
      (hI : ∀ M q, Injective ((I.obj M).X q)),
      Nonempty (IsoOn (topBimodule η hI (h p).exists_presentation)
        (((transferBimodule f).overInverseImage hT').restrictSheafOpen
          (id_comp_inclusion' (dimensionPairLocus f p))) ⊤)) :
    Nonempty ((TStructure.t (C := SheafOfModules.{u} (differentialOperatorSheaf Y))).minus.ι ⋙
        kInjectiveDerived (transferBimoduleLeft f).embeddingRestriction ≅
      (TStructure.t (C := SheafOfModules.{u} (differentialOperatorSheaf Y))).minus.ι ⋙
        shriekPullback f) := by
  have : CompactSpace X.left := compactSpace_of_quasiCompact X
  have : CompactSpace X.left.toTopCat := compactSpace_of_quasiCompact X
  let (p : ℕ × ℕ) := HasDerivedCategory.standard (SheafOfModules.{u}
    (restrictSheafRing (dimensionPairLocus f p) (differentialOperatorSheaf X)))
  let hdisj := pairwise_disjoint_dimensionPairLocus f
  let hcov := iSup_dimensionPairLocus f
  obtain ⟨e⟩ := nonempty_minusEmbeddingRestrictionIso (T := transferBimoduleLeft f) hdisj hcov
    (constantsHom Y) hT' h hiso
  exact ⟨Functor.isoWhiskerLeft _ ((Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft _ ((componentShiftZeroIso hdisj hcov).symm ≪≫
        componentShiftCongr hdisj hcov (fun p hp => by
          obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 hp
          have := le_of_mem_dimensionPairLocus f hx
          change (0 : ℤ) = ((p.2 - p.1 : ℕ) : ℤ) + ((p.1 : ℤ) - p.2)
          omega) ≪≫
        (componentShiftAddIso hdisj hcov (fun p => ((p.2 - p.1 : ℕ) : ℤ))
          fun p => (p.1 : ℤ) - p.2).symm) ≪≫
      (Functor.associator _ _ _).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e _ ≪≫
    Functor.associator _ _ _⟩

end ClassicalLanglands.SixOperations

end
