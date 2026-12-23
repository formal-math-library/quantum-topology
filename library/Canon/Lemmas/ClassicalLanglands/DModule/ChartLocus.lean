import Canon.ClassicalLanglands.DModule.CharacteristicVariety
import Canon.Lemmas.ClassicalLanglands.DModule.Cotangent
import Canon.Lemmas.ClassicalLanglands.DModule.LocusLocalization

/-!
# The characteristic variety in the charts of the cotangent bundle

For a coherent `D_X`-module on a smooth scheme in characteristic zero the characteristic variety
meets each chart in the characteristic locus of the sections, so it is closed.

## Main results

* `ClassicalLanglands.characteristicLocus_restrict`.
* `ClassicalLanglands.cotangentChart_preimage_characteristicVariety`.
* `ClassicalLanglands.isClosed_characteristicVariety`.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace

attribute [local instance] sectionsAlgebra operatorsRing symbolRingCommRing

/-- The characteristic locus depends on the action alone. -/
theorem characteristicLocus_congr {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    {U : X.left.Opens} {N : Type u} [AddCommGroup N] {m m' : Module (differentialOperatorsOn X U) N}
    (h : ∀ P x, m.smul P x = m'.smul P x) :
    @characteristicLocus _ _ X U N _ m = @characteristicLocus _ _ X U N _ m' :=
  congrArg (fun m => @characteristicLocus _ _ X U N _ m) (Module.ext' _ _ h)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

section Family

variable {L L' : ∀ U : X.left.Opens, Set (PrimeSpectrum (SymbolRing X U))}
  (hL : ∀ (U : X.left.affineOpens) (g : Γ(X.left, U.1)), L (X.left.basicOpen g) =
    PrimeSpectrum.comap (restrictSymbols X (X.left.basicOpen_le g)) ⁻¹' L U.1)

include hL

/-- Subsets of the charts that are compatible with basic opens are compatible with inclusions. -/
theorem eq_preimage_comap_restrictSymbols {U V : X.left.affineOpens} (h : V.1 ≤ U.1) :
    L V.1 = PrimeSpectrum.comap (restrictSymbols X h) ⁻¹' L U.1 := by
  ext q
  obtain ⟨f, g, e, hxf⟩ := exists_basicOpen_le_affine_inter V.2 U.2 (cotangentChartBase X V q)
    ⟨cotangentChartBase_mem X V q, h (cotangentChartBase_mem X V q)⟩
  let W : X.left.affineOpens := ⟨X.left.basicOpen f, V.2.basicOpen f⟩
  obtain ⟨r, rfl⟩ := exists_comap_restrictSymbols_eq (V := W) (X.left.basicOpen_le f) hxf
  have hU : ∀ {W : X.left.Opens} (_ : W = X.left.basicOpen g) (hW : W ≤ U.1),
      L W = PrimeSpectrum.comap (restrictSymbols X hW) ⁻¹' L U.1 := by
    rintro _ rfl _
    exact hL U g
  rw [Set.mem_preimage, comap_restrictSymbols_comap]
  exact (Set.ext_iff.1 (hL V f) r).symm.trans
    (Set.ext_iff.1 (hU e ((X.left.basicOpen_le f).trans h)) r)

/-- The union of such subsets meets each chart in the given subset. -/
theorem cotangentChart_preimage_iUnion (h : ∀ U, L' U = L U) (U : X.left.affineOpens) :
    cotangentChart X U ⁻¹' (⋃ V : X.left.affineOpens, cotangentChart X V '' L' V.1) = L U.1 := by
  obtain rfl : L' = L := funext h
  ext p
  refine ⟨fun hp => ?_, fun hp => Set.mem_iUnion.2 ⟨U, p, hp, rfl⟩⟩
  obtain ⟨V, q, hq, e⟩ := Set.mem_iUnion.1 hp
  obtain ⟨W, hV, hU, r, rfl, rfl⟩ := cotangentChart_eq_iff.1 e
  have hr : r ∈ L' W.1 := by
    rw [eq_preimage_comap_restrictSymbols hL hV]
    exact hq
  rwa [eq_preimage_comap_restrictSymbols hL hU] at hr

end Family

variable {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

theorem characteristicLocus_sectionsModule_basicOpen (hM : IsCoherentDModule M)
    (U : X.left.affineOpens) (g : Γ(X.left, U.1)) :
    characteristicLocus X (X.left.basicOpen g) (sectionsModule X M (X.left.basicOpen g)) =
      PrimeSpectrum.comap (restrictSymbols X (X.left.basicOpen_le g)) ⁻¹'
        characteristicLocus X U.1 (sectionsModule X M U.1) :=
  have := hM.finite U.2
  characteristicLocus_basicOpen (isCoherentDModule_iff_forall_finite.1 hM).1 U.2 g

/-- The characteristic loci of a coherent module on affine opens are compatible. -/
theorem characteristicLocus_restrict (hM : IsCoherentDModule M) {U V : X.left.affineOpens}
    (h : V.1 ≤ U.1) :
    characteristicLocus X V.1 (dSections M V.1) =
      PrimeSpectrum.comap (restrictSymbols X h) ⁻¹'
        characteristicLocus X U.1 (dSections M U.1) := by
  have e := eq_preimage_comap_restrictSymbols
    (L := fun U => characteristicLocus X U (sectionsModule X M U))
    (characteristicLocus_sectionsModule_basicOpen hM) h
  exact (characteristicLocus_congr fun _ _ => rfl).trans
    (e.trans (congrArg _ (characteristicLocus_congr fun _ _ => rfl)))

/-- In each chart the characteristic variety of a coherent module is the characteristic locus of
its sections. -/
theorem cotangentChart_preimage_sectionsModule (hM : IsCoherentDModule M)
    (U : X.left.affineOpens) :
    cotangentChart X U ⁻¹' characteristicVariety M =
      characteristicLocus X U.1 (sectionsModule X M U.1) :=
  cotangentChart_preimage_iUnion (L' := fun U => characteristicLocus X U (dSections M U))
    (L := fun U => characteristicLocus X U (sectionsModule X M U))
    (characteristicLocus_sectionsModule_basicOpen hM)
    (fun _ => characteristicLocus_congr fun _ _ => rfl) U

/-- In each chart the characteristic variety of a coherent module is its characteristic locus. -/
theorem cotangentChart_preimage_characteristicVariety (hM : IsCoherentDModule M)
    (U : X.left.affineOpens) :
    cotangentChart X U ⁻¹' characteristicVariety M =
      characteristicLocus X U.1 (dSections M U.1) :=
  (cotangentChart_preimage_sectionsModule hM U).trans (characteristicLocus_congr fun _ _ => rfl)

omit [CharZero k] [Smooth X.hom] in
/-- The characteristic locus of a finitely generated module is closed. -/
theorem isClosed_characteristicLocus {U : X.left.Opens} (hU : IsCompact (U : Set X.left))
    (N : Type u) [AddCommGroup N] [Module (differentialOperatorsOn X U) N]
    [Module.Finite (differentialOperatorsOn X U) N] : IsClosed (characteristicLocus X U N) := by
  obtain ⟨F, hF⟩ := exists_isGoodFiltration N hU
  rw [characteristicLocus_eq_zeroLocus_symbolAnnihilator hF]
  exact PrimeSpectrum.isClosed_zeroLocus _

/-- The characteristic variety of a coherent module is closed in `T*X`. -/
theorem isClosed_characteristicVariety (hM : IsCoherentDModule M) :
    IsClosed (characteristicVariety M) := by
  rw [← isOpen_compl_iff]
  refine isOpen_of_forall_cotangentChart fun U => ?_
  rw [Set.preimage_compl, cotangentChart_preimage_sectionsModule hM, isOpen_compl_iff]
  have := hM.finite U.2
  exact isClosed_characteristicLocus U.2.isCompact _

end ClassicalLanglands
