/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Khovanov.Odd.EdgeDegree
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# The bigrading of odd Khovanov homology

Ozsváth, Rasmussen and Szabó take the homology of the whole complex `C(D)` of a diagram and split it
by a homological and a quantum grading.  The library takes the homology of each bidegree by itself.
Here the chains of the bidegrees are shown to be a decomposition of `C(D)`, and the homology of the
whole complex to be the direct sum of the homology of the bidegrees.

## Main results

* `Checks.OddBigrading.isInternal_chainPiece`: the complex is the direct sum of its bidegrees.
* `Checks.OddBigrading.bijective_toTotal`: its homology is the direct sum of those of the bidegrees.
-/

namespace Checks.OddBigrading

open Diagram OddKhovanov KhovanovOdd KhovanovB

section Graded

variable {R M T : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The homology of an endomorphism `d`: its kernel modulo the part of its range that lies there. -/
abbrev TotalHomology (d : M →ₗ[R] M) : Type _ :=
  LinearMap.ker d ⧸ (LinearMap.range d).comap (LinearMap.ker d).subtype

/-- The classes of the kernel in a submodule `Q` modulo the image of a submodule `P`. -/
abbrev PartHomology (d : M →ₗ[R] M) (P Q : Submodule R M) : Type _ :=
  ↥(LinearMap.ker d ⊓ Q) ⧸ (P.map d).comap (LinearMap.ker d ⊓ Q).subtype

/-- A class of the kernel in a submodule is a class of the kernel. -/
def partToTotal (d : M →ₗ[R] M) (P Q : Submodule R M) : PartHomology d P Q →ₗ[R] TotalHomology d :=
  Submodule.mapQ _ _ (Submodule.inclusion inf_le_left) fun _ hx =>
    LinearMap.map_le_range (p := P) hx

variable [DecidableEq T] {P : T → Submodule R M} {d : M →ₗ[R] M} {ρ : T → T}

/-- An endomorphism that takes degree `ρ t` to degree `t` takes components to components. -/
theorem decompose_apply [DirectSum.Decomposition P] (hρ : Function.Bijective ρ)
    (hd : ∀ t, ∀ x ∈ P (ρ t), d x ∈ P t) (x : M) (t : T) :
    (DirectSum.decompose P (d x) t : M) = d (DirectSum.decompose P x (ρ t)) := by
  induction x using DirectSum.Decomposition.inductionOn P with
  | zero => simp
  | @homogeneous s x =>
    obtain ⟨s, rfl⟩ := hρ.2 s
    rcases eq_or_ne s t with rfl | h
    · rw [DirectSum.decompose_of_mem_same P (hd _ _ x.2), DirectSum.decompose_of_mem_same P x.2]
    · rw [DirectSum.decompose_of_mem_ne P (hd _ _ x.2) h,
        DirectSum.decompose_of_mem_ne P x.2 (hρ.1.ne h), map_zero]
  | add x y hx hy => simp [DirectSum.decompose_add, hx, hy]

/-- The homology of a graded endomorphism is the direct sum of its parts in the single degrees. -/
theorem bijective_partToTotal (hP : DirectSum.IsInternal P) (hρ : Function.Bijective ρ)
    (hd : ∀ t, ∀ x ∈ P (ρ t), d x ∈ P t) :
    Function.Bijective (DirectSum.toModule R T (TotalHomology d) fun t =>
      partToTotal d (P (ρ t)) (P t)) := by
  let := hP.chooseDecomposition
  have hker : ∀ x ∈ LinearMap.ker d, ∀ t, (DirectSum.decompose P x t : M) ∈ LinearMap.ker d := by
    intro x hx t
    obtain ⟨t, rfl⟩ := hρ.2 t
    rw [LinearMap.mem_ker, ← decompose_apply hρ hd, LinearMap.mem_ker.1 hx]
    simp
  let S : (DirectSum T fun t => ↥(LinearMap.ker d ⊓ P t)) →ₗ[R] LinearMap.ker d :=
    DirectSum.toModule R T _ fun t => Submodule.inclusion inf_le_left
  have hS : ∀ w t, DirectSum.decompose P (S w : M) t = (w t : M) := by
    intro w t
    induction w using DirectSum.induction_on with
    | zero => simp
    | of s x =>
      have hx : S (DirectSum.of _ s x) = Submodule.inclusion inf_le_left x :=
        DirectSum.toModule_lof (φ := fun t => Submodule.inclusion inf_le_left) R s x
      rw [hx, Submodule.coe_inclusion]
      rcases eq_or_ne s t with rfl | h
      · rw [DirectSum.decompose_of_mem_same P x.2.2, DirectSum.of_eq_same]
      · rw [DirectSum.decompose_of_mem_ne P x.2.2 h, DirectSum.of_eq_of_ne _ _ _ h.symm]
        rfl
    | add x y hx hy => simp [DirectSum.decompose_add, hx, hy]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨w, rfl⟩ := (DirectSum.lmap_surjective fun t => Submodule.mkQ
      (((P (ρ t)).map d).comap (LinearMap.ker d ⊓ P t).subtype)).2
        (fun t => Submodule.mkQ_surjective _) z
    have hw : Submodule.mkQ ((LinearMap.range d).comap (LinearMap.ker d).subtype) (S w) = 0 := by
      rw [← hz, ← LinearMap.comp_apply, ← LinearMap.comp_apply]
      congr 1
      refine DirectSum.linearMap_ext R fun t => LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, DirectSum.lmap_lof, DirectSum.toModule_lof, S]
      rfl
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 hw
    refine DFinsupp.ext fun t => (Submodule.Quotient.mk_eq_zero _).2 ?_
    refine ⟨DirectSum.decompose P y (ρ t), SetLike.coe_mem _, ?_⟩
    rw [← decompose_apply hρ hd, hy]
    exact hS w t
  · intro z
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ z
    classical
    have h : (⟨x, hx⟩ : LinearMap.ker d) = ∑ t ∈ (DirectSum.decompose P x).support,
        ⟨DirectSum.decompose P x t, hker x hx t⟩ :=
      Subtype.ext (by simp [DirectSum.sum_support_decompose])
    rw [h, map_sum, ← LinearMap.mem_range]
    refine sum_mem fun t _ => ⟨DirectSum.lof R T _ t (Submodule.mkQ _
      ⟨DirectSum.decompose P x t, hker x hx t, SetLike.coe_mem _⟩), ?_⟩
    rw [DirectSum.toModule_lof]
    rfl

end Graded

variable {R : Type*} [CommRing R] {D : PD}

/-- **The bigrading of the complex.**  The chains of a diagram are the direct sum of the chains of
the single bidegrees. -/
theorem isInternal_chainPiece (o : D.Orientation) :
    DirectSum.IsInternal fun p : ℤ × ℤ => chainPiece R D o p.1 p.2 := by
  let deg : EnhancedState D → ℤ × ℤ := fun x =>
    (x.height - (Finset.univ.filter fun c => D.sign o c = -1).card,
      x.qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card)
  have hmem : ∀ (p : ℤ × ℤ) (f : ChainGroup R D), f ∈ chainPiece R D o p.1 p.2 ↔
      ∀ x, (chainBasis R D).repr f x ≠ 0 → deg x = p := fun p f => by
    rw [mem_chainPiece_iff]
    refine forall₂_congr fun x _ => ?_
    rw [Prod.ext_iff]
    simp only [deg]
    omega
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun p => ?_) ?_
  · rw [Submodule.disjoint_def]
    intro f hf hf'
    have hle : (⨆ (q) (_ : q ≠ p), chainPiece R D o q.1 q.2) ≤
        (Finsupp.supported R R {x | deg x ≠ p}).comap (chainBasis R D).repr.toLinearMap :=
      iSup₂_le fun q hq g hg => (Finsupp.mem_supported' R _).2 fun x hx => by
        by_contra h
        exact hq (((hmem q g).1 hg x h).symm.trans (not_not.1 hx))
    refine (chainBasis R D).repr.map_eq_zero_iff.1 (Finsupp.ext fun x => ?_)
    by_contra h
    exact h ((Finsupp.mem_supported' R _).1 (hle hf') x (not_not.2 ((hmem p f).1 hf x h)))
  · rw [eq_top_iff, ← (chainBasis R D).span_eq, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    refine Submodule.mem_iSup_of_mem (deg x) ((hmem _ _).2 fun y hy => ?_)
    rw [Module.Basis.repr_self, Finsupp.single_apply] at hy
    exact congrArg deg (of_not_not fun h => hy (if_neg (Ne.symm h)))

/-- The rank of the complex: every resolution contributes one generator for each set of its
circles. -/
theorem finrank_chainGroup [Nontrivial R] :
    Module.finrank R (ChainGroup R D) = ∑ s : D.State, 2 ^ Fintype.card (D.Circle s) := by
  rw [Module.finrank_eq_card_basis (chainBasis R D),
    Fintype.card_congr (EnhancedState.equivSigma D), Fintype.card_sigma]
  simp

/-- The class of a cycle of one bidegree in the homology of the whole complex. -/
noncomputable def toTotal (o : D.Orientation) (a : Arrows D) (ε : OddKhovanov.Edge D → ℤˣ)
    (p : ℤ × ℤ) : homology R D o a ε p.1 p.2 →ₗ[R] TotalHomology (differential R a ε) :=
  partToTotal (differential R a ε) (chainPiece R D o (p.1 - 1) p.2) (chainPiece R D o p.1 p.2)

/-- **The bigrading of the homology.**  The homology of the whole complex is the direct sum of the
homology in the single bidegrees. -/
theorem bijective_toTotal (o : D.Orientation) (a : Arrows D) (ε : OddKhovanov.Edge D → ℤˣ) :
    Function.Bijective
      (DirectSum.toModule R (ℤ × ℤ) (TotalHomology (differential R a ε)) (toTotal o a ε)) :=
  bijective_partToTotal (ρ := fun p => (p.1 - 1, p.2)) (isInternal_chainPiece o)
    ⟨fun p q h => by simpa [Prod.ext_iff] using h, fun p => ⟨(p.1 + 1, p.2), by simp⟩⟩
    fun p x hx => by
      have h := map_differential_chainPiece_le o a ε _ _ (Submodule.mem_map_of_mem hx)
      rwa [sub_add_cancel] at h

end Checks.OddBigrading
