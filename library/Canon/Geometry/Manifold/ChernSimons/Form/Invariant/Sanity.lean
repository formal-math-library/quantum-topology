/-
Tests of the Chern–Simons invariant.
-/
import Canon.Geometry.Manifold.ChernSimons.Form.Invariant
import Canon.Geometry.Manifold.ChernSimons.Form.Invariant.Witnesses.ClosedAction
import Canon.Lemmas.FurtherTheory.ChernSimons.TorusTransgression

/-!
# Tests of the Chern–Simons invariant

The invariant is unique; on a bundle with a section every section computes it; two connections have
invariants that differ by the integral of their Chern–Simons form; it changes sign with the
orientation and is kept by maps of bundles.  Over a closed three-manifold it is the value of the
action of universal Chern–Simons data, and the connections of the rotating potential on the
three-torus take all values `c² / 2π`.
-/

noncomputable section

namespace PrincipalBundle.ChernSimonsInvariantSanity

open Bundle MulOpposite Manifold AlgebraicTopology ChernSimons
open scoped Manifold ContDiff Real
open ChernSimons.TrivialisedFields (product isSmooth_product)
open ChernSimons.CircleAction

set_option maxSynthPendingDepth 3

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {k : ℕ} {pol : LieGroup.invariantForms I G (k + 1)} {U : UniversalClass pol}
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * k + 1))) M] [IsManifold (𝓡 (2 * k + 1)) ∞ M]
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G M} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth (𝓡 (2 * k + 1)) I IP}
  {o : Manifold.Orientation (𝓡 (2 * k + 1)) M} {Θ Θ' : P.connections I IP hP}
  {S S' : AddCircle (1 : ℝ)}

/-- The invariant does not depend on the choices. -/
theorem isChernSimonsInvariant_unique (h : P.IsChernSimonsInvariant U o Θ S)
    (h' : P.IsChernSimonsInvariant U o Θ S') : S = S' :=
  h.unique h'

/-- On a bundle with a section the integral of the Chern–Simons form, pulled back by any section, is
the invariant. -/
theorem isChernSimonsInvariant_iff_section {s : M → P.E} (hs : ContMDiff (𝓡 (2 * k + 1)) IP ∞ s)
    (hsec : ∀ x, P.proj (s x) = x) :
    P.IsChernSimonsInvariant U o Θ S ↔ S = (Manifold.integral (𝓡 (2 * k + 1)) o
      (Manifold.pullback (𝓡 (2 * k + 1)) IP s (P.chernSimonsForm I IP pol Θ)) : ℝ) :=
  isChernSimonsInvariant_iff hs hsec

/-- The invariants of two connections differ by the integral of their Chern–Simons form. -/
theorem isChernSimonsInvariant_add_integral (h : P.IsChernSimonsInvariant U o Θ S)
    {β : (x : M) → TangentSpace (𝓡 (2 * k + 1)) x [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ}
    (hβ : Manifold.pullback IP (𝓡 (2 * k + 1)) P.proj β = LieGroup.chernSimonsForm (𝒜 := ⊤) pol
      ⟨Θ.1, AffineSubspace.mem_top _ _ _⟩ ⟨Θ'.1, AffineSubspace.mem_top _ _ _⟩) :
    P.IsChernSimonsInvariant U o Θ' (S + (Manifold.integral (𝓡 (2 * k + 1)) o β : ℝ)) :=
  h.add_integral hβ

/-- Reversing the orientation changes the sign. -/
theorem isChernSimonsInvariant_neg (h : P.IsChernSimonsInvariant U o Θ S) :
    P.IsChernSimonsInvariant U (-o) Θ (-S) :=
  h.neg

/-- Over the empty manifold the invariant is zero. -/
theorem isChernSimonsInvariant_of_isEmpty [IsEmpty M] :
    P.IsChernSimonsInvariant U o Θ S ↔ S = 0 := by
  rw [isChernSimonsInvariant_iff (s := fun x => isEmptyElim x) (fun x => isEmptyElim x)
    fun x => isEmptyElim x, integral_of_isEmpty, AddCircle.coe_zero]

variable {M' : Type} [TopologicalSpace M'] [T2Space M'] [CompactSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * k + 1))) M'] [IsManifold (𝓡 (2 * k + 1)) ∞ M']
  {EP' HP' : Type} [NormedAddCommGroup EP'] [NormedSpace ℝ EP'] [TopologicalSpace HP']
  {IP' : ModelWithCorners ℝ EP' HP'} {P' : PrincipalBundle.{0} G M'} [ChartedSpace HP' P'.E]
  [IsManifold IP' ∞ P'.E] {hP' : P'.IsSmooth (𝓡 (2 * k + 1)) I IP'}
  {o' : Manifold.Orientation (𝓡 (2 * k + 1)) M'} {A : P'.connections I IP' hP'}

/-- A map of bundles over an orientation-preserving diffeomorphism keeps the invariant of the
connection that it pulls back; over the identity this is gauge invariance. -/
theorem isChernSimonsInvariant_pullback (h : P.IsChernSimonsInvariant U o Θ S)
    (Φ : M' ≃ₘ⟮𝓡 (2 * k + 1), 𝓡 (2 * k + 1)⟯ M) (hΦ : o'.Preserves o Φ) {Λ : P'.E → P.E}
    (hΛ : Λ ∈ connectionMaps Θ.1 A.1) (hΛΦ : ∀ p, P.proj (Λ p) = Φ (P'.proj p)) :
    P'.IsChernSimonsInvariant U o' A S :=
  h.pullback Φ hΦ hΛ hΛΦ

end General

section Three

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G M} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth (𝓡 3) I IP}

/-- Over a closed three-manifold the invariant is the value of the action of universal Chern–Simons
data. -/
theorem isClosedActionValue_of_isChernSimonsInvariant {o : Manifold.Orientation (𝓡 3) M}
    {Θ : P.connections I IP hP} {S : AddCircle (1 : ℝ)}
    (h : P.IsChernSimonsInvariant (k := 1)
      ((FurtherTheory.UniversalCocycle.ofLevel D).universalClass (k := 1) rfl) o Θ S) :
    D.IsClosedActionValue o Θ.1 S :=
  h.isClosedActionValue

end Three

/-- The connection of the rotating potential of amplitude `c` on the three-torus has the invariant
`c² / 2π`, and no other. -/
theorem isChernSimonsInvariant_torus (D : UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle)
      (Submodule.Quotient.mk (CircleLevel.windingSquare MilnorJoin.isPrincipalBundle_proj)))
    (c : ℝ) (S : AddCircle (1 : ℝ)) :
    (product Circle (FlatTorus 3)).IsChernSimonsInvariant (k := 1)
      (hP := isSmooth_product (𝓡 1) Circle (𝓡 3))
      ((FurtherTheory.UniversalCocycle.ofLevel D).universalClass (k := 1) rfl)
      (FlatTorus.orientation 3) ⟨torusConnection c, isConnection_torusConnection _⟩ S ↔
    S = ((c ^ 2 / (2 * π) : ℝ) : AddCircle (1 : ℝ)) := by
  have key {S : AddCircle (1 : ℝ)} (h : (product Circle (FlatTorus 3)).IsChernSimonsInvariant (k := 1)
      (hP := isSmooth_product (𝓡 1) Circle (𝓡 3))
      ((FurtherTheory.UniversalCocycle.ofLevel D).universalClass (k := 1) rfl)
      (FlatTorus.orientation 3) ⟨torusConnection c, isConnection_torusConnection _⟩ S) :
      S = ((c ^ 2 / (2 * π) : ℝ) : AddCircle (1 : ℝ)) := by
    obtain ⟨-, ⟨F, x, f, hf, hfF⟩, h₁⟩ := h.isClosedActionValue
    exact (h₁ F x f hf hfF).symm.trans
      ((isClosedActionValue_torusConnection D (form_eq_levelForm D) c).2.2 F x f hf hfF)
  refine ⟨key, ?_⟩
  rintro rfl
  have h := (isChernSimonsInvariant_iff (hQ := isSmooth_product (𝓡 1) Circle (𝓡 3))
    (U := (FurtherTheory.UniversalCocycle.ofLevel D).universalClass (k := 1) rfl)
    (o := FlatTorus.orientation 3) (Θ := ⟨torusConnection c, isConnection_torusConnection _⟩)
    (s := unitSection) contMDiff_unitSection fun _ => rfl).2 rfl
  rwa [key h] at h

end PrincipalBundle.ChernSimonsInvariantSanity

end
