/-
The components used to absorb twists: parametrisations and classes.
-/
import Canon.Lemmas.Bordism.Components
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Interior
import Canon.Lemmas.BordismPresentation.Signature.FourBound.SignatureTwist

/-!
# Parts of closed manifolds

An open and closed part of a closed manifold over any model is parametrised by a closed manifold
over Euclidean space; a class of signature zero of closed 4-manifolds is a twist class once
the twist classes and one further class generate.

## Main results

* `BordismPresentation.Signature.exists_closedParam`.
* `BordismPresentation.Signature.mem_twistClasses_of_signatureHom_eq_zero`.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

open BordismB

/-- An open and closed part of a closed oriented manifold over any model is, by an injective
orientation-preserving local diffeomorphism, a closed oriented manifold over `ℝⁿ`. -/
theorem exists_closedParam {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {P : Type} [TopologicalSpace P] [T2Space P] [CompactSpace P] [ChartedSpace H P]
    [IsManifold I ∞ P] [BoundarylessManifold I P] {n : ℕ} (hn : Module.finrank ℝ E = n)
    (o : Manifold.Orientation I P) {D : Set P} (hD : IsClopen D) :
    ∃ (L : ClosedOrientedManifold n) (e : L.carrier → P),
      IsLocalDiffeomorph (𝓡 n) I ∞ e ∧ Injective e ∧ L.orientation.Preserves o e ∧
        range e = D := by
  let C : Opens P := ⟨D, hD.isOpen⟩
  have : CompactSpace C := isCompact_iff_compactSpace.1 hD.isClosed.isCompact
  have : BoundarylessManifold I C := ⟨fun x =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2
      BoundarylessManifold.isInteriorPoint⟩
  obtain ⟨M, _, _, _, oM, Φ, hΦ⟩ :=
    Manifold.exists_euclidean_oriented I hn C (o.restrictOpens C)
  have : T2Space M := Φ.symm.toHomeomorph.isEmbedding.t2Space
  have : CompactSpace M := Φ.toHomeomorph.compactSpace
  refine ⟨{ carrier := M, orientation := oM }, Subtype.val ∘ Φ.symm,
    fun m => (Φ.symm.isLocalDiffeomorph m).comp _ _ (Manifold.isLocalDiffeomorph_subtype_val C _),
    Subtype.val_injective.comp Φ.symm.injective, fun m => ?_,
    (Φ.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe⟩
  exact (o.restrictOpens_preserves C _).comp (Manifold.Orientation.Preserves.diffeomorph_symm hΦ m)
    ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
    (Φ.symm.mdifferentiable (by simp) _)

/-- **A class of signature zero is a twist class**, once the twist classes and one class `c`
generate the classes of the connected closed 4-manifolds. -/
theorem mem_twistClasses_of_signatureHom_eq_zero {c : BordismGroup 4}
    (hgen : ∀ M : ClosedOrientedManifold 4, ConnectedSpace M.carrier →
      BordismGroup.mk M ∈ Filling.twistClasses ⊔ AddSubgroup.zmultiples c)
    {θ : BordismGroup 4} (h : signatureHom θ = 0) : θ ∈ Filling.twistClasses := by
  have hall : ∀ x, x ∈ Filling.twistClasses ⊔ AddSubgroup.zmultiples c := fun x => by
    obtain ⟨M, rfl⟩ := BordismGroup.exists_eq_mk x
    induction M using ClosedOrientedManifold.induction_on_components with
    | hdiff M N φ hφ hM => rwa [← mk_eq_mk_of_diffeomorph φ hφ]
    | hempty => rw [BordismGroup.mk_empty]; exact zero_mem _
    | hsum C N hC hN => rw [BordismGroup.mk_sum]; exact add_mem (hgen C hC) hN
  have hsplit : ∀ x, ∃ t ∈ Filling.twistClasses, ∃ n : ℤ, x = t + n • c ∧
      signatureHom x = n * signatureHom c := fun x => by
    obtain ⟨t, ht, _, ⟨n, rfl⟩, hx⟩ := AddSubgroup.mem_sup.1 (hall x)
    refine ⟨t, ht, n, hx.symm, ?_⟩
    rw [← hx, map_add, show signatureHom t = 0 from Filling.twistClasses_le_ker_signatureHom ht,
      zero_add]
    exact (map_zsmul signatureHom n c).trans (smul_eq_mul _ _)
  obtain ⟨P, -, hP⟩ := exists_connected_signatureHom_eq_one
  obtain ⟨_, -, k, -, hk⟩ := hsplit (BordismGroup.mk P)
  obtain ⟨t, ht, n, hn, hn'⟩ := hsplit θ
  rw [h] at hn'
  rcases mul_eq_zero.1 hn'.symm with rfl | hc
  · rwa [hn, zero_smul, add_zero]
  · rw [hP, hc, mul_zero] at hk
    exact absurd hk one_ne_zero

end BordismPresentation.Signature

end
