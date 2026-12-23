import Canon.Lemmas.ClassicalLanglands.DModule.DirectImageHolonomic
import Canon.Lemmas.ClassicalLanglands.DModule.Inequality
import Canon.Lemmas.ClassicalLanglands.DModule.Serre
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.LocalizationProperties
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.SameOrder

/-!
# A criterion for direct images to be holonomic

Let `W` be an open subset meeting every affine open in a quasi-compact set, and `M` a
quasi-coherent D-module whose sections on affine opens are determined by their restrictions to
`W`, as for a direct image from `W`. If each point of `W` has a chart with holonomic sections,
then `M` is holonomic.

## Main results

* `ClassicalLanglands.hasCharDimLE_of_coordinateSystem`: the bound does not see the coordinates.
* `ClassicalLanglands.isHolonomicDModule_of_injective_restriction`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace Opposite

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- On an affine open the bound on the characteristic variety does not depend on the
coordinates. -/
theorem hasCharDimLE_of_coordinateSystem {W : X.left.Opens} (hW : IsAffineOpen W) {n n' : ℕ}
    (c : CoordinateSystem k Γ(X.left, W) (Fin n)) (c' : CoordinateSystem k Γ(X.left, W) (Fin n'))
    {N : Type*} [AddCommGroup N] [Module (differentialOperatorsOn X W) N] {d : ℕ}
    (h : (differentialFrameOn X hW c).HasCharDimLE N d) :
    (differentialFrameOn X hW c').HasCharDimLE N d :=
  DifferentialFrame.HasCharDimLE.of_orderLT_eq
    (RingHom.ext fun a => (coe_differentialFrameOn_coeff X hW c a).trans
      (coe_differentialFrameOn_coeff X hW c' a).symm)
    (fun _ => AddSubgroup.ext fun _ =>
      (belowDegree_orderFiltration hW c).symm.trans (belowDegree_orderFiltration hW c')) h

/-- The bound passes to a basic open subset, whatever the coordinates there. -/
theorem hasCharDimLE_dSections_of_eq_basicOpen (hM : isQuasicoherentDModule X M)
    {U V : X.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (c' : CoordinateSystem k Γ(X.left, V) (Fin n))
    (g : Γ(X.left, U)) (e : V = X.left.basicOpen g)
    (h : (differentialFrameOn X hU c).HasCharDimLE (dSections M U) n) :
    (differentialFrameOn X hV c').HasCharDimLE (dSections M V) n := by
  subst e
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  exact hasCharDimLE_of_coordinateSystem hV (basicOpenCoordinates X hU g c) c'
    ((isModuleLocalization_restriction X hU c g M hM).hasCharDimLE h)

variable [Smooth X.hom]

/-- **Holonomicity of a module determined on an open subset.** -/
theorem isHolonomicDModule_of_injective_restriction (hM : isQuasicoherentDModule X M)
    {W : X.left.Opens}
    (hW : ∀ U : X.left.Opens, IsAffineOpen U → IsCompact ((U ⊓ W : X.left.Opens) : Set X.left))
    (hinj : ∀ U : X.left.Opens, IsAffineOpen U →
      Function.Injective (restrictModule X M (inf_le_left : U ⊓ W ≤ U)))
    (h : ∀ x ∈ W, ∃ (U : X.left.affineOpens) (m : ℕ)
      (c : CoordinateSystem k Γ(X.left, U.1) (Fin m)), x ∈ U.1 ∧
        (differentialFrameOn X U.2 c).HasCharDimLE (dSections M U.1) m) :
    IsHolonomicDModule M := by
  have key : ∀ {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
      (c : CoordinateSystem k Γ(X.left, U) (Fin n)),
      (differentialFrameOn X hU c).HasCharDimLE (dSections M U) n := by
    intro U hU n c
    let := Module.compHom (dSections M (U ⊓ W))
      (restrictOperators X (inf_le_left : U ⊓ W ≤ U)).toRingHom
    have hV := hasCharDimLE_dSections_of_le hU c (M := M) (inf_le_left : U ⊓ W ≤ U) (hW U hU)
      fun x hx => by
        obtain ⟨U', m, c', hxU', hc'⟩ := h x hx.2
        obtain ⟨g, hgle, hxg⟩ := hU.exists_basicOpen_le (V := U ⊓ W ⊓ U'.1) ⟨x, hx, hxU'⟩ hx.1
        obtain ⟨g', f, e, hxf⟩ := exists_basicOpen_le_affine_inter (hU.basicOpen g) U'.2 x
          ⟨hxg, hxU'⟩
        obtain ⟨g₂, hg₂, hxg₂⟩ : ∃ g₂ : Γ(X.left, U),
            X.left.basicOpen g₂ = X.left.basicOpen g' ∧ x ∈ X.left.basicOpen g₂ := by
          obtain ⟨g₂, hg₂⟩ := hU.basicOpen_basicOpen_is_basicOpen g g'
          exact ⟨g₂, hg₂, hg₂ ▸ hxf⟩
        obtain rfl : m = n := coordinateSystem_card_eq U'.2 c' hxU'
          (@le_dimensionLocus_of_coordinateSystem k _ X U hU (smooth_sections hU) n c x hx.1)
        refine ⟨g₂, ?_, hxg₂, hasCharDimLE_dSections_of_eq_basicOpen hM U'.2 (hU.basicOpen g₂) c'
          (basicOpenCoordinates X hU g₂ c) f (hg₂.trans e) hc'⟩
        exact hg₂.trans_le ((X.left.basicOpen_le g').trans (hgle.trans inf_le_left))
    let e : dSections M U →ₗ[differentialOperatorsOn X U] dSections M (U ⊓ W) :=
      { restrictModule X M (inf_le_left : U ⊓ W ≤ U) with
        map_smul' := fun P s => restrictModule_smul X M (inf_le_left : U ⊓ W ≤ U) P s }
    have := isNoetherianRing_sections (X := X) hU
    exact hV.of_injective e (hinj U hU)
  refine isHolonomicDModule_iff.2 ⟨⟨hM, fun x => ?_⟩, fun U m c => key U.2 c⟩
  obtain ⟨U, -, hxU, m, ⟨c⟩⟩ := exists_affineOpens_coordinateSystem_le (k := k)
    (W := ⊤) (x := x) trivial
  exact ⟨U.1, hxU, U.2, (key U.2 c).1⟩

end ClassicalLanglands
