import Canon.CobordismProgram.BaseChange.Proofs.ThomInvariance
import Canon.CobordismProgram.Excision.Proofs.Comparison
import Canon.CobordismProgram.Excision.Proofs.ThomFamily
import Canon.CobordismProgram.InfiniteLoop.Proofs.StableInvariance
import Canon.Lemmas.Topology.PrincipalBundle
import Mathlib.Topology.LocalAtTarget

/-!
# The family of the parts of the Madsen–Tillmann spectrum is continuous

An equivariant deformation of a principal bundle moves the base, so the inclusion of the part of
the Madsen–Tillmann spectrum over the smaller set is a stable weak equivalence and the inclusion
of the members a levelwise one. The members over the finite subcomplexes exhaust.

## Main results

* `CobordismProgram.Excision.exists_homotopy_of_deformsInto`
* `CobordismProgram.Excision.isContinuousFamily_thomFamily`
-/

open CategoryTheory Set Topology CobordismLow CobordismProgram.MadsenTillmann
open scoped unitInterval
open Topology.RelCWComplex (cell)

noncomputable section

namespace CobordismProgram.Excision

variable {G P X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace P] [TopologicalSpace X]
  [MulAction G P] {π : P → X}

/-- An equivariant deformation of a principal bundle is one of the base. -/
theorem exists_homotopy_of_deformsInto (h : IsPrincipalBundle G π) {A V : Set X}
    (hd : DeformsInto G π A V) :
    ∃ H : C(I × V, X), (∀ x, H (0, x) = x) ∧ (∀ q, H q ∈ V) ∧ (∀ x, H (1, x) ∈ A) ∧
      ∀ q : I × V, (q.2 : X) ∈ A → H q ∈ A := by
  obtain ⟨-, L, hLc, hL, hV, h₀, h₁, hA⟩ := hd
  let q : I × {p : P // π p ∈ V} → I × V := fun r => (r.1, ⟨π r.2.1, r.2.2⟩)
  have hsurj : Function.Surjective q := fun ⟨t, x, hx⟩ => by
    obtain ⟨p, rfl⟩ := h.surjective x
    exact ⟨(t, ⟨p, hx⟩), rfl⟩
  have hq : IsQuotientMap q :=
    (IsOpenQuotientMap.id.prodMap (h.isOpenQuotientMap.restrictPreimage V)).isQuotientMap
  have hfac : Function.FactorsThrough (fun r => π (L r)) q := by
    rintro ⟨t, p, hp⟩ ⟨t', p', hp'⟩ e
    obtain rfl : t = t' := congrArg Prod.fst e
    obtain ⟨g, rfl⟩ := h.exists_smul_eq (congrArg (fun r : I × V => (r.2 : X)) e)
    show π (L (t, ⟨p, hp⟩)) = π (L (t, ⟨g • p, hp'⟩))
    rw [hL t g p hp hp', h.map_smul]
  let Q : C(I × {p : P // π p ∈ V}, I × V) := ⟨q, hq.continuous⟩
  let K : C(I × {p : P // π p ∈ V}, X) := ⟨fun r => π (L r), h.continuous.comp hLc⟩
  have hQ : IsQuotientMap Q := hq
  let H := hQ.lift K hfac
  have hH : ∀ r, H (q r) = π (L r) := fun r =>
    congrArg (fun ψ : C(I × {p : P // π p ∈ V}, X) => ψ r) (hQ.lift_comp K hfac)
  refine ⟨H, fun x => ?_, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨⟨t, p⟩, e⟩ := hsurj (0, x)
    obtain rfl : t = 0 := congrArg Prod.fst e
    rw [← e, hH, h₀]
    exact congrArg (fun r : I × V => (r.2 : X)) e
  · obtain ⟨r, rfl⟩ := hsurj x
    rw [hH]
    exact hV r
  · obtain ⟨⟨t, p⟩, e⟩ := hsurj (1, x)
    obtain rfl : t = 1 := congrArg Prod.fst e
    rw [← e, hH]
    exact h₁ p
  · obtain ⟨r, rfl⟩ := hsurj x
    rw [hH]
    exact hA r hx

variable {d : ℕ} (θ : C(X, TopCat.infiniteGrassmannian d)) (j : ℕ) [T2Space X]
  [CWComplex (univ : Set X)]

/-- **The family of the parts of the Madsen–Tillmann spectrum is continuous.** -/
theorem isContinuousFamily_thomFamily (h : IsPrincipalBundle G π) :
    IsContinuousFamily G π (thomFamily θ j) where
  mono := thomFamily_mono θ j
  inter := thomFamily_inter θ j
  deform A V hd hle := by
    obtain ⟨H, h₀, hV, h₁, hA⟩ := exists_homotopy_of_deformsInto h hd
    have hw : Local.IsLocal (gammaDiagramMap (partMono θ j hd.1)) :=
      Local.isLocal_of_levelwise fun e => isWeakEquivalence_infiniteLoopGammaMap _
        (weakEquivalences_partMono_of_deformation θ j hd.1 H h₀ hV h₁ hA) e.1
    refine Local.IsLocal.of_comp_left (Local.isLocal_of_isIso (thomFamilyIso θ j A).hom) ?_
    exact (congrArg Local.IsLocal (gammaDiagramMap_partMono_comp θ j hd.1)).mp
      (hw.comp (Local.isLocal_of_isIso (thomFamilyIso θ j V).hom))
  exhaust := by
    have := Local.Sub.isIso_ι_full (gammaDiagram (spectrumShift (madsenTillmann θ) j))
    rw [iUnion_thomFamily_cellUnion θ j]
    exact Local.isLocal_of_isIso _

end CobordismProgram.Excision
