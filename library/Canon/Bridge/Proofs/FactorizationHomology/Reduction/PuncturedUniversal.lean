/-
The universal cocone on a closed connected surface with a puncture.
-/
import Canon.Other.Proofs.Category.RigidCompactlyGenerated
import Canon.Other.Proofs.FactorizationHomology.PunctureInterval
import Canon.Other.Proofs.Lemmas.FactorizationHomology.DiscConnectivity
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Manifold.SurfaceOrientationRestrict
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The universal cocone on a punctured closed surface

Off the centre of a disc a closed connected surface is connected and without boundary, so its
spaces of discs are path connected and the models on discs give a universal cocone there, whose
value at the disc beside the puncture has a conservative cocontinuous right adjoint.

* `FactorizationHomology.Bridge.exists_isUniversal_punctured`: the universal cocone.
-/

open CategoryTheory Limits MonoidalCategory Canon
open MonoidalLeftAction hiding curriedAction

universe w v u

namespace FactorizationHomology.Bridge

attribute [local instance 1100] Abelian.hasCoequalizers

/-- The universal cocone of a punctured closed surface, in an abelian presentable category, with a
conservative cocontinuous right adjoint of its value at the marked disc. -/
theorem exists_isUniversal_punctured {k : Type w} [Field k] {A : Type u} [Category.{v} A]
    [Abelian A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    [BraidedCategory A] [BalancedBraided A] [IsRigidCompactlyGenerated k A]
    [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (hsurface : manifoldInterior 2 S = Set.univ) (o : SurfaceOrientation S)
    (d : DiscEmbeddings o 1) :
    ∃ (E : Type (max u v)) (_ : Category.{v} E) (_ : Abelian E) (_ : Linear k E)
      (_ : IsLocallyPresentable.{v} E)
      (σ : DiscCocone k A ({ carrier := E } : PresentableLinearCategory.{w, v, max u v} k)
        (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl))
      (G : E ⥤ A) (_ : σ.oneDisc d.punctureInterval.disc ⊣ G),
      σ.IsUniversal ∧ PreservesColimitsOfSize.{v, v} G ∧ G.ReflectsIsomorphisms := by
  have hpre : manifoldInterior 2 ({d.centrePoint}ᶜ : Set S) = Set.univ :=
    Set.eq_univ_of_forall fun x => by
      have : Nonempty ({d.centrePoint}ᶜ : Set S) := ⟨x⟩
      obtain ⟨c, hc⟩ : (x : S) ∈ manifoldInterior 2 S := hsurface ▸ Set.mem_univ _
      exact ⟨((isClosed_singleton (x := d.centrePoint)).isOpen_compl.isOpenEmbedding_subtypeVal
        |>.toOpenPartialHomeomorph Subtype.val).trans c, by simp [hc]⟩
  have hch : ∀ x, ∃ c ∈ o.charts, x ∈ c.source :=
    fun x => o.exists_chart x (hsurface ▸ Set.mem_univ x)
  choose c _ hcs using hch
  let _ : ChartedSpace ℂ S :=
    { atlas := Set.range c, chartAt := c, mem_chart_source := hcs,
      chart_mem_atlas := fun x => Set.mem_range_self x }
  have : PreconnectedSpace ({d.centrePoint}ᶜ : Set S) :=
    Subtype.preconnectedSpace (by
      rw [Set.compl_eq_univ_sdiff]
      exact isPreconnected_diff_singleton (by rw [Complex.rank_real_complex]; norm_num)
        isOpen_univ isPreconnected_univ _)
  have : ConnectedSpace ({d.centrePoint}ᶜ : Set S) :=
    { toNonempty := ⟨d.punctureInterval.disc.1 (0, Classical.arbitrary _)⟩ }
  have := fun r => pathConnectedSpace_discEmbeddings hpre
    (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r
  have := IsRigidCompactlyGenerated.isLocallyFinitelyPresentable (k := k) (C := A)
  have : IsLocallyPresentable.{v} A := ⟨⟨_, Cardinal.fact_isRegular_aleph0, inferInstance⟩⟩
  have := IsRigidCompactlyGenerated.preservesColimits_tensorLeft (k := k) (C := A)
  have hunit := IsRigidCompactlyGenerated.isFinitelyPresentable_unit (k := k) (C := A)
  have hrigid := IsRigidCompactlyGenerated.hasDuals_of_compact (k := k) (C := A)
  exact ModuleCocone.exists_isUniversal_adjunction (k := k)
    (o := o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) hunit
    (IsRigidCompactlyGenerated.isFinitelyPresentable_tensor (k := k) (C := A))
    (fun X hX => (hrigid X hX).2) d.punctureInterval.toPushOffDisc d.punctureInterval.disc

end FactorizationHomology.Bridge
