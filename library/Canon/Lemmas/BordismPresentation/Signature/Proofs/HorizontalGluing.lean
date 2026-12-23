/-
Horizontal gluings of representatives of 2-morphisms.
-/
import Canon.Lemmas.Bordism.TwoHGlue
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.CornerPatch
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.HorizontalAssembly
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.RimEngine
import Canon.Lemmas.BordismPresentation.Signature.Proofs.TwoHomExists

/-!
# Horizontal gluings of representatives

Representatives `x : f → f'` and `y : g → g'` of 2-morphisms are glued over collared gluings of
their sources and of their targets: the bounding 4-manifold is made of those of `x` and `y` glued
along the cylinder over the bounding surface of the middle object, with the rim of the cylinder
smoothed.

## Main results

* `BordismB.CSig.exists_isCollaredHGluing`: the representative.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace BordismB.CSig

open BordismPresentation.Signature (IsCollaredHGluing exists_bounding_of_rimPatch)

variable {A B C : Obj} {f f' : Hom A B} {g g' : Hom B C} {h h' : Hom A C}
  {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
  {b₁ : f'.bordism.carrier → h'.bordism.carrier} {b₂ : g'.bordism.carrier → h'.bordism.carrier}
  {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
  {l₁ : f'.bounding.carrier → h'.bounding.carrier} {l₂ : g'.bounding.carrier → h'.bounding.carrier}

/-- **Collared horizontal gluings of representatives exist.** -/
theorem exists_isCollaredHGluing (hh : f.IsCollaredGluing g h a₁ a₂ k₁ k₂)
    (hh' : f'.IsCollaredGluing g' h' b₁ b₂ l₁ l₂) (x : TwoHom f f') (y : TwoHom g g') :
    ∃ (z : TwoHom h h') (j : x.bordism.carrier → z.bordism.carrier)
      (j' : y.bordism.carrier → z.bordism.carrier)
      (i : x.bounding.carrier → z.bounding.carrier)
      (i' : y.bounding.carrier → z.bounding.carrier),
      IsCollaredHGluing a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x y z j j' i i' := by
  obtain ⟨Z, j, j', hZ⟩ := TwoBordism.exists_isHorizontalGluing hh.isGluing.1 hh'.isGluing.1
    x.bordism y.bordism
  obtain ⟨V, iS, iIn, iX, iOut, iT, hV⟩ := exists_isClosedUpBordism Z
  obtain ⟨β, γ, hJ⟩ := exists_isJoinedClosedUp hh.isGluing hh'.isGluing x y hZ hV
  obtain ⟨R, _, _, _, D, χ, ΞA, ΞB, q, hχ, hA, hB, hover, R₀, hR₀, hcov⟩ :=
    hJ.exists_rimPatch hh hh' hZ hV
  have hcyl : (TwoBordism.cylinder B.bounding.reverse).orientation =
      -(TwoBordism.cylinder B.bounding).orientation :=
    Manifold.Orientation.prod_neg _ _
  have hoff : ∀ p : (TwoBordism.cylinder B.bounding).carrier,
      p ∉ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary (TwoBordism.cylinder B.bounding).carrier →
      p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ∉ range B.bounding.outEnd := fun p hp =>
    ⟨fun h => hp (mem_boundary_cylinder_iff.2 (Or.inl h)),
      fun h => hp (mem_boundary_cylinder_iff.2 (Or.inr (Or.inl h))),
      fun h => hp (mem_boundary_cylinder_iff.2 (Or.inr (Or.inr h)))⟩
  have hin : ∀ p : (TwoBordism.cylinder B.bounding).carrier,
      p ∉ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary (TwoBordism.cylinder B.bounding).carrier →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ y.inclIn p ∧
        (TwoBordism.cylinder B.bounding.reverse).orientation.PreservesAt (-y.closed.orientation)
          y.inclIn p := fun p hp => by
    obtain ⟨h0, h1, h2⟩ := hoff p hp
    obtain ⟨hd, ho⟩ := y.isClosedUp.locally_in h0 h1 h2
    exact ⟨hd, hcyl ▸ ho.neg_neg⟩
  have := V.boundarylessManifold
  obtain ⟨W, i, i', hW, hl, hr⟩ := exists_bounding_of_rimPatch
    (oF := (TwoBordism.cylinder B.bounding.reverse).orientation) (hJ.isFreeSides hh hh' hZ hV)
    (x.continuous_incl_and_cover).1.2.2.2.1 x.isClosedUp.injective_out
    (fun p hp => x.isClosedUp.locally_out (hoff p hp).1 (hoff p hp).2.1 (hoff p hp).2.2)
    (y.continuous_incl_and_cover).1.2.1 y.isClosedUp.injective_in hin
    x.bounding.isLocalDiffeomorph_collar x.bounding.injective_collar x.bounding.reverses_collar
    x.bounding.boundary_eq y.bounding.isLocalDiffeomorph_collar y.bounding.injective_collar
    y.bounding.reverses_collar y.bounding.boundary_eq hχ hA hB hover hR₀ hcov
  exact hJ.exists_isCollaredHGluing hh hh' hZ hV W hW
    (fun d hd => hl d ((offInner_inclOut x).symm ▸ hd))
    fun e he => hr e ((offInner_inclIn y).symm ▸ he)

end BordismB.CSig

end
