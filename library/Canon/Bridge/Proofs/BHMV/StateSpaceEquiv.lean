/-
The spaces `V_p` in the two parts of the library.
-/
import Canon.Bridge.Proofs.BHMV.ExtendedValue
import Canon.Bridge.Proofs.Bordism.GluedLinks
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaInvariance

/-!
# The spaces `V_p` in the two parts of the library

For `θ` the invariant of closed linked bordisms of the other part of the library, the space `V_p(S)` here is
the space of its universal construction there, with the vector of a filling going to the vector
of its linked bordism from the empty surface.

## Main definitions

* `WRT.fillingLinked`: the linked bordism of a manifold with boundary `S` and a link.
* `WRT.stateSpaceEquiv`: the isomorphism.

## Main results

* `WRT.thetaValue_congr`: `θ` respects equivalence.
* `WRT.isGluedValue_iff`: glued values are values of `θ` on composites.
* `WRT.stateSpaceEquiv_mk`: the vectors correspond.
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace WRT

variable {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
  {θ : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty → ℂ}
  (hθ : ∀ W, Canon.LinkedBordism.IsThetaValue p A W (θ W))
include hp hA hθ

/-- Equivalent closed linked bordisms have one value. -/
theorem thetaValue_congr
    {x y : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty}
    (h : x.IsEquivalent y) : θ x = θ y :=
  ((Canon.exists_bhmv_tqft_proved p hp A hA).1 y).unique ((hθ x).of_isEquivalent h) (hθ y)

/-- The value here is the value of the closed linked bordism. -/
theorem IsExtendedValue.eq_thetaValue {E E' : ExtendedSurface} [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] {X : ExtendedBordismB E E'}
    {K : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier} {z : ℂ}
    (hz : IsExtendedValue p A X K z) : z = θ (closedLinked X K) :=
  ((Canon.exists_bhmv_tqft_proved p hp A hA).1 _).unique
    (hz.isThetaValue_closedLinked hp hA) (hθ _)

omit hp hA hθ in
/-- The linked bordism from the empty surface of a manifold with boundary `S` and a link. -/
def fillingLinked {S E : ExtendedSurface} [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) :
    Canon.LinkedBordism Canon.ExtendedSurface.empty S.toOther :=
  (M.toLinked L).withEmptySource

omit hp hA hθ in
/-- Gluing a linked bordism onto a filling gives the filling by the gluing. -/
theorem fillingLinked_comp_isEquivalent {S S' E : ExtendedSurface} [IsEmpty E.surface.carrier]
    {M : ExtendedBordismB E S} {W : ExtendedBordismB S S'} {X : ExtendedBordismB E S'}
    {j₁ : M.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W.toBordismB.carrier → X.toBordismB.carrier} (h : M.IsGluing W X j₁ j₂)
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier}
    {K : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier}
    {LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier}
    (hLX : (LX : Set X.toBordismB.carrier) =
      j₁ '' (L : Set M.toBordismB.carrier) ∪ j₂ '' (K : Set W.toBordismB.carrier)) :
    ((fillingLinked M L).comp (W.toLinked K)).IsEquivalent (fillingLinked X LX) :=
  (Canon.LinkedBordism.withEmptySource_comp _ _).trans
    (h.toLinked_comp_isEquivalent hLX).withEmptySource

/-- A value of a gluing is the value of `θ` on the composite. -/
theorem isGluedValue_iff {S E E' : ExtendedSurface} [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] {M : ExtendedBordismB E S}
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier} {N : ExtendedBordismB S E'}
    {K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier} {z : ℂ} :
    IsGluedValue p A M L N K z ↔
      z = θ ((fillingLinked M L).comp (N.toLinked K).withEmptyTarget) := by
  have key : ∀ {X : ExtendedBordismB E E'} {LX : Skein.FramedLink _ X.toBordismB.carrier} {j₁ j₂},
      M.IsGluing N X j₁ j₂ → (LX : Set X.toBordismB.carrier) =
        j₁ '' (L : Set M.toBordismB.carrier) ∪ j₂ '' (K : Set N.toBordismB.carrier) →
      θ ((fillingLinked M L).comp (N.toLinked K).withEmptyTarget) = θ (closedLinked X LX) :=
    fun hg hLX => thetaValue_congr hp hA hθ
      ((Canon.LinkedBordism.comp_withEmptyTarget _ _).trans
        (fillingLinked_comp_isEquivalent hg hLX).withEmptyTarget)
  constructor
  · rintro ⟨X, LX, j₁, j₂, hg, hLX, hz⟩
    rw [key hg hLX]
    exact hz.eq_thetaValue hp hA hθ
  · rintro rfl
    obtain ⟨X, LX, j₁, j₂, hg, hLX⟩ := M.exists_gluing_links N L K
    refine ⟨X, LX, j₁, j₂, hg, hLX, ?_⟩
    obtain ⟨z, hz⟩ := exists_isExtendedValue p A X LX
    rwa [key hg hLX, ← hz.eq_thetaValue hp hA hθ]

omit hp hA hθ in
/-- Every linked bordism from the empty surface to `S` is, up to equivalence, that of a filling. -/
theorem exists_fillingLinked_isEquivalent {S : ExtendedSurface}
    (x : Canon.LinkedBordism Canon.ExtendedSurface.empty S.toOther) :
    ∃ F : Filling S, (haveI := F.1.2; fillingLinked F.2.1 F.2.2).IsEquivalent x := by
  obtain ⟨x', hx'⟩ := Canon.LinkedBordism.exists_withEmptySource_isEquivalent
    ExtendedSurface.toOther_empty x
  obtain ⟨M, L, hML⟩ := ExtendedBordismB.exists_toLinked_isEquivalent x'
  exact ⟨⟨⟨ExtendedSurface.empty, inferInstance⟩, M, L⟩, hML.symm.withEmptySource.trans hx'⟩

omit hp hA hθ in
/-- Every linked bordism from `S` to the empty surface is, up to equivalence, that of a bordism
to a surface without points. -/
theorem exists_test_isEquivalent {S : ExtendedSurface}
    (y : Canon.LinkedBordism S.toOther Canon.ExtendedSurface.empty) :
    ∃ (E' : ExtendedSurface) (_ : IsEmpty E'.surface.carrier) (N : ExtendedBordismB S E')
      (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier),
      (N.toLinked K).withEmptyTarget.IsEquivalent y := by
  obtain ⟨y', hy'⟩ := Canon.LinkedBordism.exists_withEmptyTarget_isEquivalent
    ExtendedSurface.toOther_empty y
  obtain ⟨N, K, hNK⟩ := ExtendedBordismB.exists_toLinked_isEquivalent y'
  exact ⟨ExtendedSurface.empty, inferInstance, N, K, hNK.symm.withEmptyTarget.trans hy'⟩

omit hp hA hθ in
/-- The map of formal combinations of fillings to the space of the other part of the library. -/
def fillingVector (θ : Canon.LinkedBordism Canon.ExtendedSurface.empty
    Canon.ExtendedSurface.empty → ℂ) (S : ExtendedSurface) :
    (Filling S →₀ ℂ) →ₗ[ℂ] Canon.bhmvSpace θ S.toOther :=
  Finsupp.linearCombination ℂ fun F =>
    haveI := F.1.2; Canon.bhmvSpace.vector θ (fillingLinked F.2.1 F.2.2)

/-- Equivalent linked bordisms have one vector. -/
theorem vector_congr {T : Canon.ExtendedSurface}
    {x y : Canon.LinkedBordism Canon.ExtendedSurface.empty T} (h : x.IsEquivalent y) :
    Canon.bhmvSpace.vector θ x = Canon.bhmvSpace.vector θ y :=
  Canon.universalSpace.ext_evaluate fun t => by
    show Canon.universalSpace.evaluate t (Canon.universalSpace.vector _ x) =
      Canon.universalSpace.evaluate t (Canon.universalSpace.vector _ y)
    rw [Canon.universalSpace.evaluate_vector, Canon.universalSpace.evaluate_vector]
    exact thetaValue_congr hp hA hθ (h.comp (Canon.LinkedBordism.IsEquivalent.refl t))

omit hp hA hθ in
/-- The value of a vector of the other part of the library on a test. -/
def testValue {T : Canon.ExtendedSurface}
    (y : Canon.LinkedBordism T Canon.ExtendedSurface.empty) :
    Canon.bhmvSpace θ T →ₗ[ℂ] ℂ :=
  Canon.universalSpace.evaluate y

omit hp hA hθ in
/-- On the vector of a linked bordism it is the value of the composite. -/
theorem testValue_vector {T : Canon.ExtendedSurface}
    (y : Canon.LinkedBordism T Canon.ExtendedSurface.empty)
    (x : Canon.LinkedBordism Canon.ExtendedSurface.empty T) :
    testValue (θ := θ) y (Canon.bhmvSpace.vector θ x) = θ (x.comp y) := by
  show Finsupp.linearCombination ℂ (fun (b : Canon.LinkedBordism Canon.ExtendedSurface.empty T)
    (a : Canon.LinkedBordism T Canon.ExtendedSurface.empty) => θ (b.comp a))
      (Finsupp.single x 1) y = _
  rw [Finsupp.linearCombination_single, one_smul]

omit hp hA hθ in
/-- The functional of a test on combinations of fillings. -/
theorem testValue_fillingVector {S : ExtendedSurface}
    (y : Canon.LinkedBordism S.toOther Canon.ExtendedSurface.empty) (f : Filling S →₀ ℂ) :
    testValue y (fillingVector θ S f) = Finsupp.linearCombination ℂ
      (fun F : Filling S => haveI := F.1.2; θ ((fillingLinked F.2.1 F.2.2).comp y)) f := by
  refine LinearMap.congr_fun (f := (testValue y).comp (fillingVector θ S))
    (Finsupp.lhom_ext fun F c => ?_) f
  rw [LinearMap.comp_apply, fillingVector, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, map_smul, testValue_vector]

/-- Its kernel is the kernel of the definition. -/
theorem ker_fillingVector (S : ExtendedSurface) :
    LinearMap.ker (fillingVector θ S) = stateKernel p A S := by
  ext f
  simp only [LinearMap.mem_ker, stateKernel, Submodule.mem_iInf]
  constructor
  · rintro hf E' N K ⟨z, hz⟩
    have := E'.2
    have hzZ : z = fun F : Filling S => haveI := F.1.2
        θ ((fillingLinked F.2.1 F.2.2).comp (N.toLinked K).withEmptyTarget) := funext fun F => by
      have := F.1.2
      rcases hz F with h | ⟨h, -⟩
      · exact (isGluedValue_iff hp hA hθ).1 h
      · exact absurd ⟨_, (isGluedValue_iff hp hA hθ).2 rfl⟩ h
    show Finsupp.linearCombination ℂ z f = 0
    rw [hzZ, ← testValue_fillingVector, hf, map_zero]
  · intro hf
    refine Canon.universalSpace.ext_evaluate fun y => Eq.trans (b := (0 : ℂ)) ?_
      (map_zero (Canon.universalSpace.evaluate y)).symm
    show testValue y (fillingVector θ S f) = 0
    obtain ⟨E', hE', N, K, hy⟩ := exists_test_isEquivalent y
    refine (testValue_fillingVector y f).trans ?_
    have h : (fun F : Filling S => haveI := F.1.2; θ ((fillingLinked F.2.1 F.2.2).comp y)) =
        fun F : Filling S => haveI := F.1.2
          θ ((fillingLinked F.2.1 F.2.2).comp (N.toLinked K).withEmptyTarget) :=
      funext fun F => have := F.1.2; thetaValue_congr hp hA hθ
        ((Canon.LinkedBordism.IsEquivalent.refl _).comp hy.symm)
    rw [h]
    exact hf ⟨E', hE'⟩ N K ⟨_, fun F => Or.inl ((haveI := F.1.2; isGluedValue_iff hp hA hθ).2 rfl)⟩

/-- Every vector of the other part of the library comes from fillings. -/
theorem fillingVector_surjective (S : ExtendedSurface) :
    Function.Surjective (fillingVector θ S) := by
  refine LinearMap.range_eq_top.1 (top_le_iff.1 ?_)
  refine le_of_eq_of_le Canon.universalSpace.span_vector.symm (Submodule.span_le.2 ?_)
  rintro _ ⟨x, rfl⟩
  obtain ⟨F, hF⟩ := exists_fillingLinked_isEquivalent x
  refine ⟨Finsupp.single F 1, ?_⟩
  refine ((Finsupp.linearCombination_single ℂ (1 : ℂ) F).trans (one_smul _ _)).trans ?_
  exact vector_congr hp hA hθ hF

/-- The space `V_p(S)` is the space of the universal construction of the other part of the library. -/
def stateSpaceEquiv (S : ExtendedSurface) :
    StateSpace p A S ≃ₗ[ℂ] Canon.bhmvSpace θ S.toOther :=
  (Submodule.quotEquivOfEq _ _ (ker_fillingVector hp hA hθ S).symm).trans
    ((fillingVector θ S).quotKerEquivOfSurjective (fillingVector_surjective hp hA hθ S))

/-- The vectors correspond. -/
@[simp] theorem stateSpaceEquiv_mk {S E : ExtendedSurface} [IsEmpty E.surface.carrier]
    (M : ExtendedBordismB E S) (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) :
    stateSpaceEquiv hp hA hθ S (StateSpace.mk p A M L) =
      Canon.bhmvSpace.vector θ (fillingLinked M L) := by
  exact (Finsupp.linearCombination_single ℂ (1 : ℂ) _).trans (one_smul _ _)

end WRT
