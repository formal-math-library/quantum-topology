/-
The surgery formula of a simple Lie algebra in the two parts of the library.
-/
import Canon.Bridge.Proofs.Braid.LabelledClosure
import Canon.Bridge.Proofs.QuantumLie.SimpleDatum
import Canon.Bridge.Proofs.QuantumLie.Value
import Canon.Bridge.Proofs.Surgery.FramedPresentation
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.Braid.ClosureSurgery
import Canon.Lemmas.Knot.LinkingInertia
import Canon.Lemmas.QuantumInvariant.HighestWeightSumExists
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyColourInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkColourValue

/-!
# The surgery formula at a root of unity in the two parts of the library

A framed closure of a word is a framed link of space of which the invariant coloured by the Kirby
colour, evaluated at `ζ`, is the value in the other part of the library; so the surgery formula on a closed word
that presents a manifold is the number of the colour `Ω_g(ζ)` of a link that presents its copy.

## Main statements

* `WRT.Lie.isColourValue_kirbyValue_kink`: the unknots framed `±1`.
* `WRT.Lie.exists_isLinkColourValue_kirbyValue`: framed closures.
* `WRT.Lie.exists_isKirbyColourValue_surgeryValue`: surgery presentations.
* `WRT.Lie.exists_isColourModule_superset`: the modules of the box exist, with any further
  dominant weights among their colours.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric QuantumGroup QuantumInvariant

namespace WRT

namespace Lie

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ζ : ℂˣ} {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {w₀ : List I}

/-- The invariants of the unknots with framing `±1` coloured by the Kirby colour, evaluated at
`ζ`, are those of the other part of the library. -/
theorem isColourValue_kirbyValue_kink (hmod : IsColourModule C (ζ : ℂ) ρ col w₀)
    (hd : ∃ i, C.d i = 1) (ε : ℤˣ) :
    C.toOther.IsColourValue ζ (Canon.BraidGroup.σ (n := 2) 0 ^ (ε : ℤ)) (fun _ => ())
      (fun _ : Unit => C.toOther.kirbyCandidate ζ)
      (IsStrongKirbyLevel.kirbyValue C (ζ : ℂ) ρ col (braiding C ratParam ρ ρ w₀)
        ([(0, decide (ε = 1))] : List (Fin (2 - 1) × Bool))) := by
  have hD := C.isFiniteType_toOther (CartanDatum.IsLongestWord.isFiniteType C hmod.2.1)
  set w : List (Fin (2 - 1) × Bool) := [(0, decide (ε = 1))] with hw
  have h1 : ∀ c c' : ReshetikhinTuraev.Component w, c = c' := by
    intro c c'
    obtain ⟨a, rfl⟩ := ReshetikhinTuraev.Component.mk_surjective w c
    obtain ⟨a', rfl⟩ := ReshetikhinTuraev.Component.mk_surjective w c'
    exact Braid.component_kink_eq _ a a'
  let e : ReshetikhinTuraev.Component w ≃ Unit :=
    ⟨fun _ => (), fun _ => ReshetikhinTuraev.Component.mk w 0, fun c => h1 _ c, fun _ => rfl⟩
  have hσ : Canon.BraidGroup.ofWord w = Canon.BraidGroup.σ (n := 2) 0 ^ (ε : ℤ) := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp [hw, Canon.BraidGroup.ofWord, Canon.BraidGroup.σ]
    · exact (zpow_one _).symm
    · exact (zpow_neg_one _).symm
  have h := (isColourValue_kirbyValue hmod.1 hmod.2.1 hd w ζ hmod.2.2).rename hD e
  rw [hσ] at h
  exact h

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {m : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {e : Fin m → ReshetikhinTuraev.Component w}

/-- A framed closure of a word is a framed link of space whose value coloured by the Kirby colour
is the invariant of the word evaluated at `ζ`. -/
theorem exists_isLinkColourValue_kirbyValue (hmod : IsColourModule C (ζ : ℂ) ρ col w₀)
    (hd : ∃ i, C.d i = 1) (h : Braid.IsFramedClosure w L e) :
    ∃ (F : Canon.SpatialFramedLink) (a : Fin m ≃ Fin F.numComponents),
      L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F a).toSphere ∧
        C.toOther.IsLinkColourValue ζ F (fun _ => C.toOther.kirbyCandidate ζ)
          (IsStrongKirbyLevel.kirbyValue C (ζ : ℂ) ρ col (braiding C ratParam ρ ρ w₀) w) := by
  have hD := C.isFiniteType_toOther (CartanDatum.IsLongestWord.isFiniteType C hmod.2.1)
  obtain ⟨L₀, v, hv, g, hiso, hlab, heg, hfr⟩ := h.exists_isLabelledClosure
  refine ⟨⟨L₀.toPeriodOne, v, hv⟩, Equiv.refl (Fin m),
    Knot.IntFramedLink.isotopicB_of_toLink ?_ fun i => hfr i, hD, n, _, g, hlab, ?_⟩
  · refine hiso.trans (Knot.Link.IsotopicB.of_eq ?_)
    exact (congrArg Knot.Link.toSphere (Knot.Link.ofPeriodOne_toPeriodOne L₀)).symm
  · have h' := (isColourValue_kirbyValue hmod.1 hmod.2.1 hd w ζ hmod.2.2).rename hD
      (Equiv.ofBijective e h.bijective).symm
    have hcomp : (Equiv.ofBijective e h.bijective).symm ∘ ReshetikhinTuraev.Component.mk w = g :=
      funext fun p => (Equiv.symm_apply_eq _).2 (heg p).symm
    rw [hcomp] at h'
    exact h'

/-- The surgery formula on a closed word that gives a manifold is the number of the colour of a
framed link presenting every bundled copy of the manifold. -/
theorem exists_isKirbyColourValue_surgeryValue (hmod : IsColourModule C (ζ : ℂ) ρ col w₀)
    (hd : ∃ i, C.d i = 1)
    (hpos : IsStrongKirbyLevel.kirbyValue C (ζ : ℂ) ρ col (braiding C ratParam ρ ρ w₀)
      ([(0, true)] : List (Fin (2 - 1) × Bool)) ≠ 0)
    (hneg : IsStrongKirbyLevel.kirbyValue C (ζ : ℂ) ρ col (braiding C ratParam ρ ρ w₀)
      ([(0, false)] : List (Fin (2 - 1) × Bool)) ≠ 0)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    (hs : Braid.IsClosureSurgery w M o) {T : Canon.ClosedOrientedManifold 3}
    (hT : o.Diffeomorphic (Manifold.Orientation.ofOther T.orientation)) :
    ∃ F : Canon.SpatialFramedLink, T.IsPresentedBy F ∧
      F.IsKirbyColourValue C.toOther ζ (C.toOther.kirbyCandidate ζ)
        (IsValue.surgeryValue C (ζ : ℂ) ρ col (braiding C ratParam ρ ρ w₀) w) := by
  obtain ⟨m, L, e, hcl, hsur⟩ := hs
  obtain ⟨F, a, hLF, hy⟩ := exists_isLinkColourValue_kirbyValue hmod hd hcl
  refine ⟨F, hsur.isPresentedBy_other hT hLF rfl fun i => rfl, _,
    fun ε => IsStrongKirbyLevel.kirbyValue C (ζ : ℂ) ρ col (braiding C ratParam ρ ρ w₀)
      ([(0, decide (ε = 1))] : List (Fin (2 - 1) × Bool)), hy,
    fun ε => ⟨?_, isColourValue_kirbyValue_kink hmod hd ε⟩, ?_⟩
  · rcases Int.units_eq_one_or ε with rfl | rfl
    · simpa using hpos
    · simpa using hneg
  · rw [IsValue.surgeryValue, hcl.posInertia_linkingMatrix, hcl.negInertia_linkingMatrix,
      ← hLF.posInertia_linkingMatrix_eq, ← hLF.negInertia_linkingMatrix_eq,
      Knot.IntFramedLink.posInertia_linkingMatrix_ofPeriodOne,
      Knot.IntFramedLink.negInertia_linkingMatrix_ofPeriodOne]
    simp

/-- Colour modules exist in which a given finite set of dominant weights are colours. -/
theorem exists_isColourModule_superset (hC : C.IsFiniteType) (ζ : ℂˣ) (hw₀ : C.IsLongestWord w₀)
    (s : Finset (I → ℤ)) (hs : ∀ μ ∈ s, C.IsDominant μ) :
    ∃ (N : ℕ)
      (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
        Matrix (Fin N) (Fin N) (RatFunc ℂ))
      (col : Fin N → I → ℤ), IsColourModule C (ζ : ℂ) ρ col w₀ ∧ ↑s ⊆ Set.range col := by
  classical
  have hfin : (IsStrongKirbyLevel.box C (ζ : ℂ)).Finite :=
    Set.Finite.subset (Set.Finite.pi fun _ : I =>
      Set.finite_Ico (0 : ℤ) (2 * (orderOf ((ζ : ℂ) ^ (2 * C.index)) : ℤ) * C.index))
      fun _ hμ i _ => hμ i
  obtain ⟨N, ρ, col, hρ, hcol⟩ := exists_isHighestWeightSum C ratParam hC
    (pow_index_pow_ne_one C ratParam hC not_isOfFinOrder_ratFuncX) (hfin.toFinset ∪ s)
    fun μ hμ => by
      rcases Finset.mem_union.1 hμ with h | h
      · exact fun i => ((Set.Finite.mem_toFinset _).1 h i).1
      · exact hs μ h
  exact ⟨N, ρ, col, ⟨hρ, hw₀, fun μ hμ =>
    (hcol μ).1 (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hμ))⟩,
    fun μ hμ => (hcol μ).1 (Finset.mem_union_right _ hμ)⟩

end Lie

end WRT

end
