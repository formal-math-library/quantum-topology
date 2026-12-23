/-
The eight handle values of standard values are connected.
-/
import Canon.BordismPresentation.Generators
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.BordismPresentation.Generators.ExtraTorus
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid.Cells

/-!
# The eight handle values are in one piece

A single handle and a ball are connected, so the eight handle values of standard values are in
one piece; a class with a 3-torus added is therefore none of them.

## Main results

* `BordismPresentation.GeneratorsWitnesses.AreFoldedHandles.isOnePiece`: the four folded
  products of a connected surface are in one piece.
* `BordismPresentation.GeneratorsWitnesses.isOnePiece_of_isStandard`: the eight handle values of
  standard values are in one piece.
-/

open CategoryTheory Bicategory BordismB
open Set

open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.GeneratorsWitnesses

variable {X Y : ClosedOrientedManifold 1}

/-- A space onto the inside of which the product of a connected surface folds, and in which
that inside is dense, is connected. -/
theorem connectedSpace_of_isFoldMap {P : BordismB X Y} {Q : BordismB Y X}
    {R : Q.carrier → P.carrier} {Ω : Type} [TopologicalSpace Ω] [T2Space Ω] {Ω₀ : Set Ω}
    {double : (glue P Q).carrier → Ω} {k : ℝ × P.carrier → Ω}
    (h : IsFoldMap P Q R Ω₀ double k)
    (hd : Dense Ω₀) [ConnectedSpace P.carrier] : ConnectedSpace Ω := by
  obtain ⟨hk, hb, -⟩ := h
  have hc := ((isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 2)).prod
    (isConnected_univ (α := P.carrier))).image k hk
  have hu : k '' (Icc (-1) 2 ×ˢ univ) = univ := by
    refine eq_univ_of_forall fun w =>
      ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn hk).isClosed.closure_subset_iff.2
        ?_ (hd w)
    rw [← hb.image_eq]
    exact image_mono (prod_mono Ioo_subset_Icc_self (subset_univ _))
  exact connectedSpace_iff_univ.2 (hu ▸ hc)

/-- The folded product of a connected surface from the cylinder is in one piece. -/
theorem isOnePiece_of_isFoldUnit {P : BordismB X Y} {Q : BordismB Y X} {R : Q.carrier → P.carrier}
    {a : TwoBordism.Class (cylinder X) (glue P Q)} (h : IsFoldUnit P Q R a)
    [ConnectedSpace P.carrier] : IsOnePiece a := by
  obtain ⟨W', k, hW', hk, -⟩ := h
  intro W hW
  have := connectedSpace_of_isFoldMap hk ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).dense_interior
  obtain ⟨ψ, -⟩ := TwoBordism.Class.mk_eq_mk_iff.1 (hW'.trans hW.symm)
  exact ψ.surjective.connectedSpace ψ.continuous

/-- The folded product of a connected surface towards the cylinder is in one piece. -/
theorem isOnePiece_of_isFoldCounit {P : BordismB X Y} {Q : BordismB Y X}
    {R : Q.carrier → P.carrier} {a : TwoBordism.Class (glue P Q) (cylinder X)}
    (h : IsFoldCounit P Q R a) [ConnectedSpace P.carrier] : IsOnePiece a := by
  obtain ⟨W', k, hW', hk, -⟩ := h
  intro W hW
  have := connectedSpace_of_isFoldMap hk ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).dense_interior
  obtain ⟨ψ, -⟩ := TwoBordism.Class.mk_eq_mk_iff.1 (hW'.trans hW.symm)
  exact ψ.surjective.connectedSpace ψ.continuous

/-- The four folded products of a connected surface are in one piece. -/
theorem AreFoldedHandles.isOnePiece {P : BordismB X Y} {Q : BordismB Y X}
    {η : TwoBordism.Class (cylinder X) (glue P Q)} {ε : TwoBordism.Class (glue Q P) (cylinder Y)}
    {η' : TwoBordism.Class (glue P Q) (cylinder X)}
    {ε' : TwoBordism.Class (cylinder Y) (glue Q P)} (h : AreFoldedHandles P Q η ε η' ε')
    [ConnectedSpace P.carrier] :
    IsOnePiece η ∧ IsOnePiece ε ∧ IsOnePiece η' ∧ IsOnePiece ε' := by
  obtain ⟨R, -, h₁, h₂, h₃, h₄⟩ := h
  have : ConnectedSpace Q.carrier := R.symm.surjective.connectedSpace R.symm.continuous
  exact ⟨isOnePiece_of_isFoldUnit h₁, isOnePiece_of_isFoldCounit h₂,
    isOnePiece_of_isFoldCounit h₃, isOnePiece_of_isFoldUnit h₄⟩

/-- Standard values give each of the eight handle generators a class in one piece. -/
theorem isOnePiece_of_isStandard {D : ModularObjectData (BordismBicat 1)} (h : IsStandard D) :
    (IsOnePiece D.eta ∧ IsOnePiece D.epsilon ∧ IsOnePiece D.etaDagger ∧
        IsOnePiece D.epsilonDagger) ∧
      IsOnePiece D.nu ∧ IsOnePiece D.mu ∧ IsOnePiece D.nuDagger ∧ IsOnePiece D.muDagger := by
  obtain ⟨hobj, ⟨P, h, hc, hm, hu, -⟩, hP, hU⟩ := h
  obtain ⟨-, ι, κ, hι, hκ, -⟩ := BordismBicat.isCirclePseudomonoid_iff_isCircleCells.1 h
  obtain ⟨-, -, W, ι₀, hW, hW', -⟩ := hι
  obtain ⟨-, -, V, κ₀, hV, hV', -⟩ := hκ
  have cW := hW.connectedSpace
  have cV := hV.connectedSpace
  obtain ⟨obj, mul, comul, unit, counit⟩ := D
  simp only at hobj hm hu
  subst hobj
  obtain rfl := eq_of_heq (hm.symm.trans hW')
  obtain rfl := eq_of_heq (hu.symm.trans hV')
  exact ⟨AreFoldedHandles.isOnePiece hP, AreFoldedHandles.isOnePiece hU⟩

end BordismPresentation.GeneratorsWitnesses
