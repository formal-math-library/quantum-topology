import Canon.Geometry.Manifold.Analytic.Subanalytic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Basic


open scoped Manifold ContDiff
open Set TopologicalSpace CategoryTheory Limits

namespace WeaklyConstructibleWidening

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M] [ChartedSpace H M]

theorem isWeaklyRConstructible_constantSheaf [I.Boundaryless] [FiniteDimensional ℝ E]
    [T2Space M] [IsManifold I ω M] (k : Type) [Field k] (A : ModuleCat.{0} k) :
    TopCat.Sheaf.IsWeaklyRConstructible I
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} k)).obj A) := by
  have hpull : ∀ {X Y : TopCat.{0}} (f : X ⟶ Y),
      constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} k) ⋙
          TopCat.Sheaf.pullback (ModuleCat.{0} k) f ≅
        constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} k) := fun f =>
    ((constantSheafAdj _ _ isTerminalTop).comp
        (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) f)).leftAdjointUniq
      ((constantSheafAdj _ _ isTerminalTop).ofNatIsoRight (Iso.refl _))
  have hloc : ∀ {X : TopCat.{0}} (G : X.Sheaf (ModuleCat.{0} k)) (B : ModuleCat.{0} k),
      (G ≅ (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} k)).obj B) →
        G.IsLocallyConstant := by
    intro X G B e x
    exact ⟨⊤, trivial, Sheaf.isConstant_of_iso _
      ((⊤ : Opens X).sheafRestrict.mapIso e ≪≫
        ((⊤ : Opens X).isOpenEmbedding.sheafPullbackIso (ModuleCat.{0} k)).symm.app _ ≪≫
          (hpull (⊤ : Opens X).inclusion').app B)⟩
  have : IsEmpty (⊥ : Opens M) := ⟨fun n => n.2⟩
  refine ⟨PUnit, fun _ => univ, locallyFinite_of_finite _, fun _ p => ?_, iUnion_const _,
    fun _ => hloc _ A ((hpull _).app A)⟩
  refine ⟨univ, isOpen_univ, trivial, 1, fun _ => univ, fun _ => ∅, fun _ => ?_, fun _ => ?_,
    by ext; simp⟩
  · exact ⟨E, H, M, inferInstance, inferInstance, inferInstance, inferInstance, I, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, id, fun _ => trivial,
      contMDiff_id, (Homeomorph.Set.univ M).symm.isProperMap.comp isProperMap_id, range_id⟩
  · exact ⟨E, H, (⊥ : Opens M), inferInstance, inferInstance, inferInstance, inferInstance, I,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, Subtype.val,
      fun _ => trivial, contMDiff_subtype_val,
      (continuous_subtype_val.codRestrict _).isProperMap, by simp⟩

theorem isWeaklyRConstructible_constantSheaf_zmod_two :
    TopCat.Sheaf.IsWeaklyRConstructible 𝓘(ℝ, ℝ)
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of ℝ)) (ModuleCat.{0} (ZMod 2))).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))) :=
  isWeaklyRConstructible_constantSheaf 𝓘(ℝ, ℝ) (ZMod 2) _

theorem not_nonempty_ringEquiv_zmod_two_complex : ¬ Nonempty (ZMod 2 ≃+* ℂ) := by
  rintro ⟨e⟩
  have : Infinite ℂ := Infinite.of_injective ((↑) : ℕ → ℂ) Nat.cast_injective
  have : Finite ℂ := Finite.of_equiv (ZMod 2) e.toEquiv
  exact not_finite ℂ

theorem isWeaklyRConstructible_constantSheaf_complex :
    TopCat.Sheaf.IsWeaklyRConstructible 𝓘(ℝ, ℝ)
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of ℝ)) (ModuleCat.{0} ℂ)).obj
        (ModuleCat.of ℂ ℂ)) :=
  isWeaklyRConstructible_constantSheaf 𝓘(ℝ, ℝ) ℂ _

end WeaklyConstructibleWidening
