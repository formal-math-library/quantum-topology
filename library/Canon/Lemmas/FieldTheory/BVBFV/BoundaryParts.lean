import Canon.FieldTheory.BVBFV.AbelianBF
import Canon.Lemmas.Manifold.DifferentialForm.OpensSheaf
import Canon.Manifold.DeRham

/-!
# Boundary fields as forms on the parts of the boundary

Abelian `BF` theory has the boundary fields `Ω(∂₁M) ⊕ Ω(∂₂M)`.  `BVBFV.boundaryFields` takes for
`Ω(∂₁M)` the smooth forms on the whole boundary that vanish outside `∂₁M`.  As `∂₁M` is open and
closed, restriction identifies them with the smooth forms on the manifold `∂₁M`, and the exterior
derivative goes along.

## Main results

* `BVBFV.exists_formsOn_equiv_smoothForms`: one part of the boundary.
* `BVBFV.exists_boundaryFields_equiv_smoothForms`: the boundary fields.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} (P : PolarisedManifold n)

/-- The smooth forms on the boundary that vanish outside an open and closed part are, by
restriction, the smooth forms on this part, a manifold of its own; the exterior derivative goes
along. -/
theorem exists_formsOn_equiv_smoothForms (U : Opens P.N) (hU : IsClopen (U : Set P.N)) (q : ℕ) :
    ∃ e : formsOn P U q ≃ₗ[ℝ] Manifold.smoothForms (𝓡 n) U q,
      (∀ η, (e η).1 = Manifold.pullback (𝓡 n) (𝓡 n) (Subtype.val : U → P.N) η.1) ∧
      ∀ η, Manifold.extDeriv (𝓡 n) (e η).1 = Manifold.pullback (𝓡 n) (𝓡 n) (Subtype.val : U → P.N)
        (formsOnDeriv P U hU q η).1 := by
  classical
  let L : formsOn P U q →ₗ[ℝ] Manifold.smoothForms (𝓡 n) U q :=
    { toFun := fun η => ⟨Manifold.pullback (𝓡 n) (𝓡 n) (Subtype.val : U → P.N) η.1,
        η.2.1.pullback contMDiff_subtype_val⟩
      map_add' := fun η ζ => Subtype.ext (Manifold.pullback_add _ _ _)
      map_smul' := fun c η => Subtype.ext (Manifold.pullback_smul _ _ _) }
  have hL : Function.Bijective L := by
    refine ⟨fun η ζ h => Subtype.ext (funext fun x => ?_), fun ζ => ?_⟩
    · by_cases hx : x ∈ U
      · have := congrFun (congrArg Subtype.val h) ⟨x, hx⟩
        exact ((Manifold.pullback_subtypeVal_apply U η.1 ⟨x, hx⟩).symm.trans this).trans
          (Manifold.pullback_subtypeVal_apply U ζ.1 ⟨x, hx⟩)
      · rw [η.2.2 x hx, ζ.2.2 x hx]
    · let Z : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ := fun x =>
        if h : x ∈ U then
          (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from ζ.1 ⟨x, h⟩) else 0
      have hZ : Manifold.pullback (𝓡 n) (𝓡 n) (Subtype.val : U → P.N) Z = ζ.1 := by
        funext x
        rw [Manifold.pullback_subtypeVal_apply]
        exact dif_pos x.2
      have hZ0 : ∀ x ∉ U, Z x = 0 := fun x hx => dif_neg hx
      refine ⟨⟨Z, Manifold.isSmoothForm_iff_forall_restrict.2 fun x => ?_, hZ0⟩, Subtype.ext hZ⟩
      by_cases hx : x ∈ U
      · exact ⟨U, hx, hZ ▸ ζ.2⟩
      · refine ⟨⟨(U : Set P.N)ᶜ, hU.compl.isOpen⟩, hx, ?_⟩
        rw [show Manifold.pullback (𝓡 n) (𝓡 n)
            (Subtype.val : (⟨(U : Set P.N)ᶜ, hU.compl.isOpen⟩ : Opens P.N) → P.N) Z = 0 from
          funext fun y => (Manifold.pullback_subtypeVal_apply _ Z y).trans (hZ0 _ y.2)]
        exact Manifold.isSmoothForm_zero
  exact ⟨LinearEquiv.ofBijective L hL, fun _ => rfl, fun η =>
    Manifold.extDeriv_pullback η.2.1 contMDiff_subtype_val⟩

/-- **The boundary fields are `Ω(∂₁M) ⊕ Ω(∂₂M)`.**  By restriction, the component with the index
`Sum.inl q` is the space of smooth forms of degree `q` on the manifold `∂₁M` and the one with
`Sum.inr q` the space of those on `∂₂M`. -/
theorem exists_boundaryFields_equiv_smoothForms (q : ℕ) :
    (∃ e : (boundaryFields P).space (Sum.inl q) ≃
        Manifold.smoothForms (𝓡 n) (Opens.mk P.aPart P.isClopen_aPart.isOpen) q,
      ∀ η : formsOn P P.aPart q, (e η).1 = Manifold.pullback (𝓡 n) (𝓡 n) Subtype.val η.1) ∧
    ∃ e : (boundaryFields P).space (Sum.inr q) ≃
        Manifold.smoothForms (𝓡 n) (Opens.mk P.bPart P.isClopen_aPart.compl.isOpen) q,
      ∀ η : formsOn P P.bPart q, (e η).1 = Manifold.pullback (𝓡 n) (𝓡 n) Subtype.val η.1 := by
  obtain ⟨e₁, h₁, -⟩ := exists_formsOn_equiv_smoothForms P ⟨P.aPart, P.isClopen_aPart.isOpen⟩
    P.isClopen_aPart q
  obtain ⟨e₂, h₂, -⟩ := exists_formsOn_equiv_smoothForms P
    ⟨P.bPart, P.isClopen_aPart.compl.isOpen⟩ P.isClopen_aPart.compl q
  exact ⟨⟨e₁.toEquiv, h₁⟩, e₂.toEquiv, h₂⟩

end BVBFV
