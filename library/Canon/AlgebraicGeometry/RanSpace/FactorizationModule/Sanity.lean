import Canon.AlgebraicGeometry.RanSpace.FactorizationModule
import Canon.InfinityCat.CompactlyGenerated.Sanity
import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.Presentable
import Canon.Lemmas.ComplementaryLemmas.FrameAlgebra
import Canon.Lemmas.FoundationalLemmas.PrL.AdjointFunctors
import Canon.Lemmas.InfinityCat.RightAdjointAccessible.Detection

/-!
# Tests for compactly generated factorization categories

The constant family at `V` is compactly generated exactly when `V` is.  So it is for the subsets of
`ℕ` with intersection, and not for the extended nonnegative reals with the minimum.  A factorization
functor that preserves compactness, out of a compactly generated factorization category, has right
adjoints that preserve filtered colimits.
-/

namespace SSet.UnitalFactorizationCategory

universe w u

open CategoryTheory Simplicial ComplementaryLemmas InfinityCat
open scoped ENNReal

variable {P : Type u} {V : PresentableBase.{w, u}}

/-- The constant family at `V` is compactly generated exactly when `V` is. -/
theorem isCompactlyGenerated_vect_iff [Nonempty P] :
    IsCompactlyGenerated (LaxFactorizationCategory.vect P V) ↔
      InfinityCat.IsCompactlyGenerated.{w}
        (PrLTensor.moduleCategory V (regularModule PrLTensor.proj V)) := by
  have key (S : Finset P) :
      InfinityCat.IsCompactlyGenerated.{w} ((LaxFactorizationCategory.vect P V).obj S).obj ↔
        InfinityCat.IsCompactlyGenerated.{w}
          (PrLTensor.moduleCategory V (regularModule PrLTensor.proj V)) := by
    obtain ⟨F, hF⟩ := LaxFactorizationCategory.exists_isEquivalence_vect P V S
    exact and_congr ⟨fun _ => hF.1, fun _ => hF.2.1⟩ (hF.isPresentableRelativeTo_iff _).symm
  obtain ⟨p⟩ := ‹Nonempty P›
  exact ⟨fun h => (key {p}).1 (h {p} (Finset.singleton_nonempty p)), fun h S _ => (key S).2 h⟩

/-- The constant family at a frame is compactly generated exactly when the frame is. -/
theorem isCompactlyGenerated_frame_iff [Nonempty P] {L : Type u} [Order.Frame L]
    (hL : InfinityCat.IsPresentable.{w} (nerve L)) :
    IsCompactlyGenerated (LaxFactorizationCategory.vect P (FrameAlgebra.algebra hL)) ↔
      InfinityCat.IsCompactlyGenerated.{w} (nerve L) := by
  obtain ⟨F, hF⟩ := FrameAlgebra.exists_isEquivalence hL
  exact isCompactlyGenerated_vect_iff.trans
    (and_congr ⟨fun _ => hF.1, fun _ => hF.2.1⟩ (hF.isPresentableRelativeTo_iff _).symm)

/-- The constant family at the subsets of `ℕ`, with intersection, is compactly generated. -/
theorem isCompactlyGenerated_subsets (P : Type) [Nonempty P] : IsCompactlyGenerated
    (LaxFactorizationCategory.vect P
      (FrameAlgebra.algebra PresentableCategorySanity.isPresentable_nerve_set_nat.1)) :=
  (isCompactlyGenerated_frame_iff _).2 CompactlyGeneratedSanity.isCompactlyGenerated_set_nat

/-- The constant family at the extended nonnegative reals, with the minimum, is not compactly
generated. -/
theorem not_isCompactlyGenerated_ennreal (P : Type) [Nonempty P] : ¬ IsCompactlyGenerated
    (LaxFactorizationCategory.vect P (FrameAlgebra.algebra
      CompactlyGeneratedSanity.isPresentable_and_not_isCompactlyGenerated_ennreal.1)) := fun h =>
  CompactlyGeneratedSanity.isPresentable_and_not_isCompactlyGenerated_ennreal.2
    ((isCompactlyGenerated_frame_iff _).1 h)

/-- Not every factorization category is compactly generated. -/
theorem exists_not_isCompactlyGenerated :
    ∃ (V : PresentableBase.{1, 0}) (C : LaxFactorizationCategory Unit V),
      ¬ IsCompactlyGenerated C :=
  ⟨_, _, not_isCompactlyGenerated_ennreal Unit⟩

/-- **Right adjoints**: if a factorization functor `Φ` out of a compactly generated factorization
category preserves compactness, its functor of each nonempty set has a right adjoint that preserves
filtered colimits. -/
theorem exists_rightAdjoint {C₁ C₂ : LaxFactorizationCategory P V} (h : IsCompactlyGenerated C₁)
    {Φ : FactorizationFunctor C₁ C₂} (hΦ : Φ.PreservesCompactness) {S : Finset P}
    (hS : S.Nonempty) : ∃ G : C₂.obj S ⟶ C₁.obj S, Nonempty (InfinityCat.Adjunction (Φ.app S) G) ∧
      ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ (C₂.obj S).obj)
        (c : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K →
          SSet.IsColimitCocone c → MapsToColimit G.hom c := by
  have : (C₁.obj S).obj.Quasicategory := (C₁.obj S).property
  have : (C₂.obj S).obj.Quasicategory := (C₂.obj S).property
  obtain ⟨G, ⟨adj⟩⟩ := (FoundationalLemmas.PrL.preservesSmallColimits_iff_exists_adjunction
    (X := ⟨_, inferInstance, C₁.isPresentable_obj S⟩)
    (Y := ⟨_, inferInstance, C₂.isPresentable_obj S⟩) (Φ.app S).hom).1 (Φ.preservesSmallColimits S)
  obtain ⟨-, hcol, -, T, -, hT, hgen⟩ := h S hS
  refine ⟨G, ⟨adj⟩, fun K hK p c hfil hc => ?_⟩
  exact InfinityCat.Adjunction.mapsToColimit_of_detectsInvertible adj le_rfl hT
    (fun s hs => hΦ S hS s (hT s hs)) (DetectsInvertible.of_generates fun x =>
      let ⟨K, _, _, c, _, hp, hc, hx⟩ := hgen x
      ⟨K, coconeCylinder c, hx ▸ isColimitCocone_of_sset hc, fun k =>
        (congrArg (fun φ => φ.app _ k ∈ T) (ι₀_coconeCylinder c)).mpr (hp k)⟩) hfil hc (hcol K hK _)

end SSet.UnitalFactorizationCategory
