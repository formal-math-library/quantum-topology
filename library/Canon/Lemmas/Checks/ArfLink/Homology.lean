import Canon.Lemmas.Checks.ArfLink.SimpleCurves
import Canon.Lemmas.Checks.Knot.LinkingNumber

/-!
# Closed curves and the first homology modulo two

The first homology with coefficients in `ZMod 2` of a path connected space is its abelianised
fundamental group modulo two.  So the linking parity of two curves of the 3-sphere is their linking
number modulo two.

## Main results

* `Checks.ArfLink.exists_equiv_range_homologyMap`: the class of a closed curve.
* `Checks.ArfLink.linkingParity_eq_sphereLinkingNumber`: the linking parity.
-/

open FundamentalGroup SeifertArf Set Metric Knot
open scoped TensorProduct Manifold

noncomputable section

namespace Checks.ArfLink

variable {X : Type} [TopologicalSpace X]

/-- **Closed curves and the first homology modulo two.**  For a path connected space, the first
homology with coefficients in `ZMod 2` is the abelianised fundamental group modulo two; a closed
curve carries the homology of the circle onto the span of the class of any element of the
fundamental group that represents it. -/
theorem exists_equiv_range_homologyMap [PathConnectedSpace X] (x : X) :
    ∃ Φ : (ZMod 2 ⊗[ℤ] Additive (Abelianization (FundamentalGroup X x))) ≃ₗ[ZMod 2]
        AlgebraicTopology.singularHomology (ZMod 2) 1 X,
      ∀ (C : C(Circle, X)) (g : FundamentalGroup X x), RepresentsLoop g C →
        LinearMap.range (homologyMap C) =
          Submodule.span (ZMod 2) {Φ (1 ⊗ₜ Additive.ofMul (Abelianization.of g))} :=
  ⟨Hurewicz.hurewiczLinearEquiv (A₀ := ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))
    ULift.moduleEquiv x, fun _ g h => (range_homologyMap_eq_span h).trans (congrArg
      (fun y => Submodule.span (ZMod 2) {y})
        ((Hurewicz.hurewiczLinearEquiv_tmul _ x 1 g).trans (one_smul (ZMod 2) _)).symm)⟩

/-- **The linking parity is the linking number modulo two.**  For two components of a link of the
3-sphere. -/
theorem linkingParity_eq_sphereLinkingNumber {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {i j : Fin n} (hij : i ≠ j)
    {D : C(Circle, ↥(range (L i))ᶜ)} (hD : ∀ t : ℝ, (D (Circle.exp t)).1 = L j t) :
    linkingParity (range (L i)) D = (L.sphereLinkingNumber i j : ZMod 2) := by
  have := Link.pathConnectedSpace_compl_range_sphere L i
  obtain ⟨e, -, he⟩ := LinkingNumber.exists_homology_addEquiv (L := L) hij
  obtain ⟨Φ, hΦ⟩ := exists_equiv_range_homologyMap (D 1)
  let a : Additive (Abelianization (FundamentalGroup ↥(range (L i))ᶜ (D 1))) ≃+ ℤ :=
    (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) (D 1)).trans e
  have ha : a (Additive.ofMul (Abelianization.of (circleClass D))) = L.sphereLinkingNumber i j := by
    rw [← he D hD, LinkingNumber.loopClass_eq_of_path D (circleLoop D) fun _ => rfl]
    exact congrArg e (Hurewicz.hurewiczAddEquiv_apply _ _ _)
  let c : (ZMod 2 ⊗[ℤ] Additive (Abelianization (FundamentalGroup ↥(range (L i))ᶜ (D 1)))) ≃ₗ[ℤ]
      ZMod 2 :=
    (TensorProduct.congr (LinearEquiv.refl ℤ (ZMod 2)) a.toIntLinearEquiv).trans
      (TensorProduct.rid ℤ (ZMod 2))
  have hc : c (1 ⊗ₜ Additive.ofMul (Abelianization.of (circleClass D))) =
      (L.sphereLinkingNumber i j : ZMod 2) := by
    show a (Additive.ofMul (Abelianization.of (circleClass D))) • (1 : ZMod 2) = _
    rw [ha, zsmul_one]
  have h0 : homologyMap D = 0 ↔ (L.sphereLinkingNumber i j : ZMod 2) = 0 := by
    rw [← LinearMap.range_eq_bot, hΦ D _ (representsLoop_circleClass D),
      Submodule.span_singleton_eq_bot, LinearEquiv.map_eq_zero_iff, ← hc,
      LinearEquiv.map_eq_zero_iff]
  unfold linkingParity
  split_ifs with h
  · exact (h0.1 h).symm
  · exact ((Fin.exists_fin_two.1 ⟨(L.sphereLinkingNumber i j : ZMod 2), rfl⟩).resolve_left
      fun h' => h (h0.2 h')).symm

end Checks.ArfLink
