import Canon.Lemmas.ClassicalLanglands.Connection.GlobalFunctions
import Canon.Lemmas.ClassicalLanglands.LocalSystemCohomology.AffineDifferentials
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.PointDuality

/-!
# De Rham cohomology of the trivial representation on a projective curve

On a smooth projective curve the horizontal sections of the trivial bundle of a local system over a
field are the constants, and by duality the de Rham cohomology in degree two is one-dimensional.

## Main results

* `LocalSystemCohomology.nonempty_horizontalSections_unit_equiv`.
* `LocalSystemCohomology.nonempty_deRhamCohomology_two_equiv`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood AlgebraicGeometry.SchemeTorsor
  TensorProduct
open ClassicalLanglands hiding associatedBundle

namespace LocalSystemCohomology

/-- If the functions are the constants and each section is a unique multiple of `s` by a function,
it is a unique multiple by a constant. -/
theorem bijective_smul_sectionsEquiv {A : CommRingCat.{u}} {Y : Scheme.{u}} (f : Y ⟶ Spec A)
    (hf : Function.Bijective (Scheme.Modules.globalScalars f)) {M : Y.Modules} {s : Γ(M, ⊤)}
    (hs : Function.Bijective fun b : Γ(Y, ⊤) => b • s) :
    Function.Bijective fun a : A => a • sectionsEquiv f M s :=
  (funext fun a => sectionsEquiv_smul f M a s) ▸ (sectionsEquiv f M).bijective.comp (hs.comp hf)

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- The functions on a projective curve over a ring are the constants. -/
theorem bijective_globalScalars_snd (R : CommAlgCat.{u} k) :
    Function.Bijective (Scheme.Modules.globalScalars (R := CommRingCat.of R)
      ((CartesianMonoidalCategory.snd X
        ((algSpec (CommRingCat.of k)).obj (op R))).left ≫ 𝟙 _)) := by
  let S := (algSpec (CommRingCat.of k)).obj (op R)
  have := CurveBridge.isIntegral X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  have : IsAffine S.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  exact (Category.comp_id (CartesianMonoidalCategory.snd X S).left).symm ▸
    (bijective_appTop_snd (IsPullback.of_hasPullback X.hom S.hom)
      (bijective_appTop_of_universallyClosed X.hom)).comp
        (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.symm.bijective

variable {H : Type u} [CommRing H] [HopfAlgebra k H]
  (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))

/-- The constant section of the trivial bundle of a local system. -/
def constantSection : A.bundleSections (FDComod.unitObj k H) :=
  sectionsEquiv (A := CommRingCat.of A.toBunPoint.algebra) _ _ (A.toBunPoint.torsor.oneSection ⊤)

omit [IsAlgClosed k] in
/-- The constant section is horizontal. -/
theorem constantSection_mem : constantSection A ∈ A.horizontalSections (FDComod.unitObj k H) :=
  LinearMap.mem_ker.2 (covariantDerivative_oneSection A.connection _)

/-- Every section of the trivial bundle is a unique multiple of the constant one. -/
theorem bijective_smul_constantSection :
    Function.Bijective fun r : A.toBunPoint.algebra => r • constantSection A :=
  bijective_smul_sectionsEquiv _ (bijective_globalScalars_snd A.toBunPoint.algebra)
    (A.toBunPoint.torsor.bijective_smul_oneSection ⊤)

/-- **The horizontal sections of the trivial bundle are the constants.** -/
theorem nonempty_horizontalSections_unit_equiv :
    Nonempty (A.toBunPoint.algebra ≃ₗ[A.toBunPoint.algebra]
      A.horizontalSections (FDComod.unitObj k H)) := by
  refine ⟨LinearEquiv.ofBijective (LinearMap.toSpanSingleton A.toBunPoint.algebra _
    ⟨_, constantSection_mem A⟩) ⟨fun r r' h => ?_, fun s => ?_⟩⟩
  · exact (bijective_smul_constantSection A).1 (congrArg Subtype.val h)
  · exact ((bijective_smul_constantSection A).2 s.1).imp fun r hr => Subtype.ext hr

/-- A module over a field whose dual is one-dimensional is one-dimensional. -/
theorem nonempty_equiv_of_dual {K : Type u} [CommRing K] (hK : IsField K) {Q : Type u}
    [AddCommGroup Q] [Module K Q] (e : K ≃ₗ[K] Module.Dual K Q) : Nonempty (Q ≃ₗ[K] K) := by
  obtain ⟨F, rfl⟩ : ∃ F : Field K, F.toCommRing = ‹CommRing K› := ⟨hK.toField, rfl⟩
  have : Module.Finite K Q := (Module.finite_dual_iff K).1 (Module.Finite.equiv e)
  exact ⟨LinearEquiv.ofFinrankEq _ _ (Subspace.dual_finrank_eq.symm.trans e.finrank_eq.symm)⟩

/-- Multiplication is a perfect pairing of a field with itself. -/
theorem bijective_mul (K : Type u) [Field K] : Function.Bijective (LinearMap.mul K K) := by
  have h : ⇑(LinearMap.mul K K) = (LinearMap.ringLmapEquivSelf K K K).symm :=
    funext fun a => LinearMap.ext fun b => mul_comm a b
  exact h ▸ (LinearMap.ringLmapEquivSelf K K K).symm.bijective

/-- **On a smooth projective curve the second cohomology of the trivial representation is
one-dimensional.** -/
theorem nonempty_deRhamCohomology_two_equiv [CharZero k] (hA : IsField A.toBunPoint.algebra) :
    Nonempty (A.deRhamCohomology (FDComod.unitObj k H) 2 ≃ₗ[A.toBunPoint.algebra]
      A.toBunPoint.algebra) := by
  obtain ⟨e⟩ := nonempty_horizontalSections_unit_equiv A
  obtain ⟨f⟩ := A.nonempty_horizontalSections_equiv_dual (V := FDComod.unitObj k H)
    (V' := FDComod.unitObj k H) (LinearMap.mul k k) hA
    (fun v w => by simp [FDComod.unitObj, SquareRoot.pairTensor_tmul]) (bijective_mul k)
  exact nonempty_equiv_of_dual hA (e.trans f)

end LocalSystemCohomology
