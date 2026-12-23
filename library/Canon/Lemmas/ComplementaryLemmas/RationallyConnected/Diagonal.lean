import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Constant maps and the diagonal

## Main results

* `ComplementaryLemmas.RationallyConnected.eq_of_forall_isClosed`: a map from a connected Noetherian scheme
  whose values are closed points is constant.
* `ComplementaryLemmas.RationallyConnected.apply_eq_apply_of_universallyClosed`: a map from a connected
  proper scheme over a field to an affine scheme is constant.
* `ComplementaryLemmas.RationallyConnected.subsingleton_of_isDominant`: if the pairs of equal closed points
  are dense in the product of a scheme with itself, the scheme is a point.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace ComplementaryLemmas.RationallyConnected

/-- A continuous map from a connected Noetherian sober space to closed points is constant. -/
theorem eq_of_forall_isClosed {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [NoetherianSpace S] [QuasiSober S] [PreconnectedSpace S] {r : S → X} (hr : Continuous r)
    (h : ∀ s, IsClosed {r s}) (s t : S) : r s = r t := by
  have hA : IsClosed (r ⁻¹' {r t}) := (h t).preimage hr
  have hc : ∀ Z ∈ irreducibleComponents S, ∀ a ∈ Z, ∀ b ∈ Z, r a = r b := by
    intro Z hZ
    obtain ⟨z, hz⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
    have : ∀ a ∈ Z, r a = r z := fun a ha ↦ by
      have := (hz.specializes ha).map hr
      exact (h z).closure_eq.subset (specializes_iff_mem_closure.mp this)
    exact fun a ha b hb ↦ (this a ha).trans (this b hb).symm
  have hB : (r ⁻¹' {r t})ᶜ = ⋃₀ {Z ∈ irreducibleComponents S | Z ⊆ (r ⁻¹' {r t})ᶜ} := by
    refine Set.Subset.antisymm (fun a ha ↦ ?_) (Set.sUnion_subset fun Z hZ ↦ hZ.2)
    refine ⟨irreducibleComponent a, ⟨irreducibleComponent_mem_irreducibleComponents a,
      fun b hb hb' ↦ ha ?_⟩, mem_irreducibleComponent⟩
    exact (hc _ (irreducibleComponent_mem_irreducibleComponents a) _ mem_irreducibleComponent _
      hb).trans hb'
  have hA' : IsOpen (r ⁻¹' {r t}) := by
    rw [← isClosed_compl_iff, hB, Set.sUnion_eq_biUnion]
    exact Set.Finite.isClosed_biUnion
      ((NoetherianSpace.finite_irreducibleComponents (α := S)).subset fun Z hZ ↦ hZ.1)
      fun Z hZ ↦ isClosed_of_mem_irreducibleComponents Z hZ.1
  have := (IsClopen.eq_univ ⟨hA, hA'⟩ ⟨t, rfl⟩).symm ▸ Set.mem_univ s
  exact this

/-- A map from a connected Noetherian scheme that is universally closed over a field to an affine
scheme is constant. -/
theorem apply_eq_apply_of_universallyClosed {κ : Type u} [Field κ] {F Y : Scheme.{u}}
    (t : F ⟶ Spec (.of κ)) [UniversallyClosed t] [NoetherianSpace F] [ConnectedSpace F] [IsAffine Y]
    (h : F ⟶ Y) (a b : F) : h a = h b := by
  have hint := isIntegral_appTop_of_universallyClosed t
  have hfield : IsField Γ(Spec (.of κ), ⊤) :=
    (Scheme.ΓSpecIso (.of κ)).commRingCatIsoToRingEquiv.toMulEquiv.isField (Field.toIsField κ)
  have := Ring.isField_iff_isSimpleOrder_ideal.mp hfield
  have hcl (x : PrimeSpectrum Γ(F, ⊤)) : IsClosed ({x} : Set (PrimeSpectrum Γ(F, ⊤))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
      (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' _ hint x.asIdeal
        ⟨(x.2.comap t.appTop.hom).ne_top,
          fun J hJ ↦ (eq_bot_or_eq_top J).resolve_left (ne_bot_of_gt hJ)⟩)
  have := eq_of_forall_isClosed F.toSpecΓ.continuous (fun s ↦ hcl _) a b
  have hh : h = F.toSpecΓ ≫ Spec.map h.appTop ≫ Y.isoSpec.inv := by
    rw [← Scheme.toSpecΓ_naturality_assoc]
    simp
  rw [hh, Scheme.Hom.comp_apply, this, ← Scheme.Hom.comp_apply]

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}

/-- If pairs of equal closed points are dense in `X ×_k X`, then `X` is a point. -/
theorem subsingleton_of_isDominant {f : X ⟶ Spec (.of k)} [LocallyOfFiniteType f] [IsSeparated f]
    {P : Scheme.{u}} (Φ : P ⟶ pullback f f) (hΦ : IsDominant Φ)
    (hP : LocallyOfFiniteType (Φ ≫ pullback.fst f f ≫ f))
    (H : ∀ w, IsClosed {w} → pullback.fst f f (Φ w) = pullback.snd f f (Φ w)) :
    Subsingleton X := by
  have : JacobsonSpace P := LocallyOfFiniteType.jacobsonSpace (Φ ≫ pullback.fst f f ≫ f)
  have hdiag : IsClosed (Set.range (pullback.diagonal f)) :=
    (pullback.diagonal f).isClosedEmbedding.isClosed_range
  have hmem (w : P) (hw : IsClosed {w}) : Φ w ∈ Set.range (pullback.diagonal f) := by
    have h₁ := pointOfClosedPoint_comp (Φ ≫ pullback.fst f f ≫ f) w hw
    have h₂ := pointOfClosedPoint_apply (Φ ≫ pullback.fst f f ≫ f) w hw
    set q := pointOfClosedPoint (Φ ≫ pullback.fst f f ≫ f) w hw
    have h₃ {Z : Scheme.{u}} (r : P ⟶ Z) (a) : (q ≫ r) a = r w := by
      rw [Scheme.Hom.comp_apply, h₂]
    have hq : q ≫ Φ ≫ pullback.fst f f = q ≫ Φ ≫ pullback.snd f f :=
      ext_of_apply_closedPoint_eq f (by simpa using h₁) (by simpa [pullback.condition] using h₁)
        ((h₃ _ _).trans ((H w hw).trans (h₃ (Φ ≫ pullback.snd f f) _).symm))
    have hq' : q ≫ Φ = (q ≫ Φ ≫ pullback.fst f f) ≫ pullback.diagonal f := by
      apply pullback.hom_ext
      · simp
      · simp [hq]
    obtain ⟨a⟩ : Nonempty (Spec (.of k)) := inferInstanceAs (Nonempty (PrimeSpectrum k))
    refine ⟨(q ≫ Φ ≫ pullback.fst f f) a, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← hq', h₃]
  have hall : Φ ⁻¹' Set.range (pullback.diagonal f) = Set.univ := by
    rw [← Set.univ_subset_iff, ← closure_closedPoints]
    exact closure_minimal hmem (hdiag.preimage Φ.continuous)
  have : Surjective (pullback.diagonal f) := ⟨by
    rw [← Set.range_eq_univ, ← hdiag.closure_eq, ← Set.univ_subset_iff,
      ← Φ.denseRange.closure_range]
    exact closure_mono (Set.range_subset_iff.mpr fun w ↦ hall.superset (Set.mem_univ w))⟩
  have : UniversallyInjective f := (UniversallyInjective.iff_diagonal f).mpr this
  exact f.injective.subsingleton

end ComplementaryLemmas.RationallyConnected
