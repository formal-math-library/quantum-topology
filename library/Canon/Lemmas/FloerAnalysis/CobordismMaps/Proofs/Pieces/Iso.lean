/-
Diffeomorphisms of pieces over the identities of the ends.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Reparam
import Canon.Lemmas.FloerAnalysis.Naturality.BasedDiffeomorphism
import Canon.Lemmas.Manifold.MorseInvariance
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Diffeomorphisms of pieces over the identities

A piece is isomorphic to itself, and an equivalence of based cobordisms carries every function to
one on the other cobordism with an isomorphism of the pieces over the identities of the ends.

## Main results

* `FloerAnalysis.Piece.IsIso.refl`, `IsIso.trans`, `IsReparamIso.refl`,
  `IsReparamIso.trans_isIso`;
* `FloerAnalysis.BasedCobordism.IsEquiv.exists_isIso`: transport of functions.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace FloerAnalysis

namespace Piece

variable {X X' : BasedThreeManifold}

/-- A piece is isomorphic to itself over the identities. -/
theorem IsIso.refl (P : Piece X X') :
    P.IsIso P (BasedDiffeomorphism.id X) (BasedDiffeomorphism.id X') :=
  ⟨Diffeomorph.refl (𝓡∂ 4) P.cob.bordism.carrier ∞,
    Orientation.Preserves.id P.cob.bordism.orientation, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, ContinuousMap.HomotopicRel.refl _⟩

/-- An isomorphism of pieces is one up to a change of the value. -/
theorem IsIso.isReparamIso {Y Y' : BasedThreeManifold} {P : Piece X X'} {P' : Piece Y Y'}
    {d : BasedDiffeomorphism X Y} {d' : BasedDiffeomorphism X' Y'} (h : P.IsIso P' d d') :
    P.IsReparamIso P' d d' :=
  ⟨id, contDiff_id, fun _ => by simp, rfl, rfl, h⟩

/-- A piece is isomorphic to itself up to a change of the value. -/
theorem IsReparamIso.refl (P : Piece X X') :
    P.IsReparamIso P (BasedDiffeomorphism.id X) (BasedDiffeomorphism.id X') :=
  (IsIso.refl P).isReparamIso

/-- Isomorphisms of pieces compose. -/
theorem IsIso.trans {Y Y' Z Z' : BasedThreeManifold} {P : Piece X X'} {P' : Piece Y Y'}
    {P'' : Piece Z Z'} {d : BasedDiffeomorphism X Y} {d' : BasedDiffeomorphism X' Y'}
    {e : BasedDiffeomorphism Y Z} {e' : BasedDiffeomorphism Y' Z'} (h : P.IsIso P' d d')
    (h' : P'.IsIso P'' e e') : P.IsIso P'' (e.comp d) (e'.comp d') := by
  obtain ⟨ψ, hψ, hi, ho, hf, ha⟩ := h
  obtain ⟨χ, hχ, ki, ko, kf, ka⟩ := h'
  refine ⟨ψ.trans χ, hχ.comp hψ (χ.contMDiff.mdifferentiable (by simp))
    (ψ.contMDiff.mdifferentiable (by simp)), fun x => ?_, fun y => ?_, fun x => ?_, ?_⟩
  · show χ (ψ _) = _
    rw [hi, ki, BasedDiffeomorphism.comp_apply]
  · show χ (ψ _) = _
    rw [ho, ko, BasedDiffeomorphism.comp_apply]
  · show P''.fn (χ (ψ x)) = _
    rw [kf, hf]
  · obtain ⟨H⟩ := ha
    exact ContinuousMap.HomotopicRel.trans ⟨H.compContinuousMap ⟨χ, χ.continuous⟩⟩ ka

/-- An isomorphism up to a change of the value composes with an isomorphism. -/
theorem IsReparamIso.trans_isIso {Y Y' Z Z' : BasedThreeManifold} {P : Piece X X'}
    {P' : Piece Y Y'} {P'' : Piece Z Z'} {d : BasedDiffeomorphism X Y}
    {d' : BasedDiffeomorphism X' Y'} {e : BasedDiffeomorphism Y Z}
    {e' : BasedDiffeomorphism Y' Z'} (h : P.IsReparamIso P' d d') (h' : P'.IsIso P'' e e') :
    P.IsReparamIso P'' (e.comp d) (e'.comp d') :=
  let ⟨φ, hφ, hd, h0, h1, hi⟩ := h
  ⟨φ, hφ, hd, h0, h1, hi.trans h'⟩

/-- An isomorphism over the identities carries heights to heights. -/
theorem IsIso.isHeight {Y Y' : BasedThreeManifold} {P : Piece X X'} {P' : Piece Y Y'}
    {d : BasedDiffeomorphism X Y} {d' : BasedDiffeomorphism X' Y'} (h : P.IsIso P' d d')
    (hP' : P'.IsHeight) : P.IsHeight := by
  obtain ⟨ψ, -, hi, ho, hf, -⟩ := h
  have e : P'.fn ∘ ψ = P.fn := funext hf
  have hloc : ∀ x, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ ψ x := ψ.isLocalDiffeomorph
  have hcrit : ∀ x, IsCriticalPoint (𝓡∂ 4) P.fn x → IsCriticalPoint (𝓡∂ 4) P'.fn (ψ x) := fun x hx =>
    (isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hloc x)
      ((hP'.contMDiff _).mdifferentiableAt (by simp))).1 (e ▸ hx)
  have hint : ∀ x, IsCriticalPoint (𝓡∂ 4) P.fn x → (𝓡∂ 4).IsInteriorPoint x := fun x hx =>
    ((hloc x).isInteriorPoint_iff (by simp)).2 (hP'.isInteriorPoint _ (hcrit x hx))
  refine ⟨e ▸ hP'.contMDiff.comp ψ.contMDiff, fun x => hf x ▸ hP'.mem_Icc _, fun x => ?_,
    fun x => ?_, hint, fun x hx => ?_⟩
  · rw [← hf x, hP'.eq_zero_iff]
    refine ⟨fun ⟨y, hy⟩ => ?_, fun ⟨y, hy⟩ => ⟨d y, by rw [← hy, hi]⟩⟩
    obtain ⟨y', rfl⟩ : ∃ y', d y' = y := d.toDiffeomorph.surjective y
    exact ⟨y', ψ.injective ((hi y').trans hy)⟩
  · rw [← hf x, hP'.eq_one_iff]
    refine ⟨fun ⟨y, hy⟩ => ?_, fun ⟨y, hy⟩ => ⟨d' y, by rw [← hy, ho]⟩⟩
    obtain ⟨y', rfl⟩ : ∃ y', d' y' = y := d'.toDiffeomorph.surjective y
    exact ⟨y', ψ.injective ((ho y').trans hy)⟩
  · rw [← e]
    exact (isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hloc x)
      (Filter.Eventually.of_forall fun y => hP'.contMDiff y) (hint x hx)
      (hP'.isInteriorPoint _ (hcrit x hx))).2 (hP'.nondegenerate _ (hcrit x hx))

end Piece

/-- An equivalence carries every function to one on the other cobordism, over the identities. -/
theorem BasedCobordism.IsEquiv.exists_isIso {X X' : BasedThreeManifold}
    {W W' : BasedCobordism X X'} (h : W.IsEquiv W') (g : W'.bordism.carrier → ℝ) :
    ∃ f : W.bordism.carrier → ℝ, Piece.IsIso ⟨W, f⟩ ⟨W', g⟩ (BasedDiffeomorphism.id X)
      (BasedDiffeomorphism.id X') :=
  let ⟨ψ, ho, hi, he, ha⟩ := h
  ⟨g ∘ ψ, ψ, ho, hi, he, fun _ => rfl, ha⟩

end FloerAnalysis
