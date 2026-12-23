import Canon.Lemmas.FoundationalLemmas.StrictSpectrum.Stages
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The reduced cone of a Hausdorff space

The reduced cone of a based Hausdorff space is Hausdorff, it contracts to its tip, and the sections
of positive height are closed subspaces.

## Main definitions

* `AdditionalLemmas.StrictLoops.cone Z`: the reduced cone, based at its tip.
* `AdditionalLemmas.StrictLoops.coneShrink`: its contraction.

## Main results

* `AdditionalLemmas.StrictLoops.isClosedEmbedding_conePoint`: a section is a closed subspace.
-/

noncomputable section

universe u

open scoped unitInterval Topology
open Topology Set
open FoundationalLemmas.StrictSpectrum (Based)

namespace AdditionalLemmas.StrictLoops

variable (Z : Based.{u})

/-- The part of the cylinder that becomes the tip of the reduced cone. -/
def tipSet : Set (Z.carrier × I) :=
  {p | p.1 = Z.base ∨ p.2 = 0}

theorem isClosed_tipSet : IsClosed (tipSet Z) :=
  (isClosed_singleton.preimage continuous_fst).union (isClosed_singleton.preimage continuous_snd)

/-- The relation that collapses `tipSet`. -/
def coneSetoid : Setoid (Z.carrier × I) where
  r p q := p = q ∨ (p ∈ tipSet Z ∧ q ∈ tipSet Z)
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, fun h => h.imp Eq.symm And.symm, ?_⟩
    rintro p q r (rfl | h) (rfl | h')
    exacts [Or.inl rfl, Or.inr h', Or.inr h, Or.inr ⟨h.1, h'.2⟩]

/-- The points of the reduced cone. -/
def ConePoints : Type u :=
  Quotient (coneSetoid Z)

instance : TopologicalSpace (ConePoints Z) :=
  inferInstanceAs (TopologicalSpace (Quotient (coneSetoid Z)))

variable {Z}

/-- The point of the cone over a point of the cylinder. -/
def conePoint (p : Z.carrier × I) : ConePoints Z :=
  Quotient.mk (coneSetoid Z) p

theorem continuous_conePoint : Continuous (conePoint (Z := Z)) :=
  continuous_quotient_mk'

theorem exists_conePoint (x : ConePoints Z) : ∃ p, conePoint p = x :=
  Quotient.exists_rep x

theorem isOpen_iff_preimage {U : Set (ConePoints Z)} : IsOpen U ↔ IsOpen (conePoint ⁻¹' U) :=
  isOpen_coinduced

theorem isClosed_iff_preimage {F : Set (ConePoints Z)} :
    IsClosed F ↔ IsClosed (conePoint ⁻¹' F) := by
  rw [← isOpen_compl_iff, ← isOpen_compl_iff, isOpen_iff_preimage, preimage_compl]

theorem conePoint_eq_iff {p q : Z.carrier × I} :
    conePoint p = conePoint q ↔ p = q ∨ (p ∈ tipSet Z ∧ q ∈ tipSet Z) :=
  Quotient.eq

theorem conePoint_eq_of_mem {p q : Z.carrier × I} (hp : p ∈ tipSet Z) (hq : q ∈ tipSet Z) :
    conePoint p = conePoint q :=
  conePoint_eq_iff.2 (Or.inr ⟨hp, hq⟩)

/-- An open set of the cylinder that contains or avoids `tipSet` is open in the cone. -/
theorem isOpen_image_conePoint {U : Set (Z.carrier × I)} (hU : IsOpen U)
    (h : tipSet Z ⊆ U ∨ Disjoint (tipSet Z) U) : IsOpen (conePoint '' U) := by
  have e : conePoint ⁻¹' (conePoint '' U) = U := by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro p ⟨q, hq, hqp⟩
    rcases conePoint_eq_iff.1 hqp with rfl | ⟨h₁, h₂⟩
    · exact hq
    · exact h.elim (fun h => h h₂) fun h => (disjoint_left.1 h h₁ hq).elim
  rw [isOpen_iff_preimage, e]
  exact hU

/-- The tip and a point off the tip have disjoint neighbourhoods in the cylinder. -/
theorem exists_separating {q : Z.carrier × I} (hq : q ∉ tipSet Z) :
    ∃ U V : Set (Z.carrier × I), IsOpen U ∧ IsOpen V ∧ tipSet Z ⊆ U ∧ q ∈ V ∧ Disjoint U V := by
  obtain ⟨hq₁, hq₂⟩ := not_or.1 hq
  obtain ⟨A, B, hA, hB, hzA, hzB, hAB⟩ := t2_separation (Ne.symm hq₁)
  obtain ⟨C, D, hC, hD, hC0, hDt, hCD⟩ := t2_separation (Ne.symm hq₂)
  refine ⟨Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' C, B ×ˢ D, (hA.preimage continuous_fst).union
    (hC.preimage continuous_snd), hB.prod hD, ?_, ⟨hzB, hDt⟩, ?_⟩
  · rintro p (h | h)
    · exact Or.inl (show p.1 ∈ A by rwa [h])
    · exact Or.inr (show p.2 ∈ C by rwa [h])
  · rw [disjoint_left]
    rintro p (h | h) hp
    · exact disjoint_left.1 hAB h hp.1
    · exact disjoint_left.1 hCD h hp.2

theorem disjoint_image_conePoint {U V : Set (Z.carrier × I)} (hUV : Disjoint U V)
    (h : Disjoint (tipSet Z) V) : Disjoint (conePoint '' U) (conePoint '' V) := by
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
  rcases conePoint_eq_iff.1 hqp with rfl | ⟨h₁, -⟩
  · exact disjoint_left.1 hUV hp hq
  · exact disjoint_left.1 h h₁ hq

instance : T2Space (ConePoints Z) := by
  have key : ∀ p q : Z.carrier × I, q ∉ tipSet Z → p ≠ q → ∃ u v : Set (ConePoints Z),
      IsOpen u ∧ IsOpen v ∧ conePoint p ∈ u ∧ conePoint q ∈ v ∧ Disjoint u v := by
    intro p q hq hpq
    obtain ⟨U, V, hU, hV, htU, hqV, hUV⟩ := exists_separating hq
    have htV : Disjoint (tipSet Z) V := hUV.mono_left htU
    by_cases hp : p ∈ tipSet Z
    · exact ⟨_, _, isOpen_image_conePoint hU (Or.inl htU), isOpen_image_conePoint hV (Or.inr htV),
        mem_image_of_mem _ (htU hp), mem_image_of_mem _ hqV, disjoint_image_conePoint hUV htV⟩
    · obtain ⟨U', V', hU', hV', hpU', hqV', hUV'⟩ := t2_separation hpq
      have hd : ∀ W : Set (Z.carrier × I), Disjoint (tipSet Z) (W ∩ (tipSet Z)ᶜ) := fun W =>
        disjoint_left.2 fun _ h h' => h'.2 h
      have hc := (isClosed_tipSet Z).isOpen_compl
      exact ⟨_, _, isOpen_image_conePoint (hU'.inter hc) (Or.inr (hd _)),
        isOpen_image_conePoint (hV'.inter hc) (Or.inr (hd _)), mem_image_of_mem _ ⟨hpU', hp⟩,
        mem_image_of_mem _ ⟨hqV', hq⟩,
        disjoint_image_conePoint (hUV'.mono inter_subset_left inter_subset_left) (hd _)⟩
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨p, rfl⟩ := exists_conePoint x
  obtain ⟨q, rfl⟩ := exists_conePoint y
  have hpq : p ≠ q := fun h => hxy (congrArg _ h)
  by_cases hq : q ∈ tipSet Z
  · have hp : p ∉ tipSet Z := fun hp => hxy (conePoint_eq_of_mem hp hq)
    obtain ⟨u, v, hu, hv, hqu, hpv, huv⟩ := key q p hp hpq.symm
    exact ⟨v, u, hv, hu, hpv, hqu, huv.symm⟩
  · exact key p q hq hpq

variable (Z) in
/-- The reduced cone of a based Hausdorff space, based at its tip. -/
def cone : Based.{u} :=
  ⟨ConePoints Z, conePoint (Z.base, 0)⟩

theorem conePoint_eq_base {p : Z.carrier × I} (hp : p ∈ tipSet Z) : conePoint p = (cone Z).base :=
  conePoint_eq_of_mem hp (Or.inl rfl)

/-- A section of positive height is a closed subspace of the cone. -/
theorem isClosedEmbedding_conePoint {h : I} (h0 : h ≠ 0) :
    IsClosedEmbedding fun z : Z.carrier => conePoint (z, h) := by
  refine .of_continuous_injective_isClosedMap
    (continuous_conePoint.comp (continuous_id.prodMk continuous_const)) (fun z z' e => ?_)
    fun F hF => ?_
  · rcases conePoint_eq_iff.1 e with e | ⟨h₁, h₂⟩
    · exact congrArg Prod.fst e
    · exact (h₁.resolve_right h0).trans (h₂.resolve_right h0).symm
  · have hs : IsClosed (F ×ˢ ({h} : Set I)) := hF.prod isClosed_singleton
    rw [isClosed_iff_preimage]
    by_cases hb : Z.base ∈ F
    · have e : conePoint ⁻¹' ((fun z : Z.carrier => conePoint (z, h)) '' F) =
          F ×ˢ ({h} : Set I) ∪ tipSet Z := by
        ext p
        constructor
        · rintro ⟨z, hz, e⟩
          rcases conePoint_eq_iff.1 e with rfl | ⟨-, h₂⟩
          · exact Or.inl ⟨hz, rfl⟩
          · exact Or.inr h₂
        · rintro (⟨hw, hp⟩ | hp)
          · exact ⟨p.1, hw, congrArg conePoint (Prod.ext rfl hp.symm)⟩
          · exact ⟨Z.base, hb, conePoint_eq_of_mem (Or.inl rfl) hp⟩
      rw [e]
      exact hs.union (isClosed_tipSet Z)
    · have e : conePoint ⁻¹' ((fun z : Z.carrier => conePoint (z, h)) '' F) =
          F ×ˢ ({h} : Set I) := by
        ext p
        constructor
        · rintro ⟨z, hz, e⟩
          rcases conePoint_eq_iff.1 e with rfl | ⟨h₁, -⟩
          · exact ⟨hz, rfl⟩
          · exact (hb ((h₁.resolve_right h0 : z = Z.base) ▸ hz)).elim
        · rintro ⟨hw, hp⟩
          exact ⟨p.1, hw, congrArg conePoint (Prod.ext rfl hp.symm)⟩
      rw [e]
      exact hs

variable (Z) in
/-- The contraction of the cone to its tip. -/
def coneShrink : C((cone Z).carrier × I, (cone Z).carrier) :=
  let g : Z.carrier × I → C(I, ConePoints Z) := fun p =>
    ⟨fun s => conePoint (p.1, p.2 * σ s), continuous_conePoint.comp (by fun_prop)⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _ <|
    continuous_conePoint.comp (by fun_prop :
      Continuous fun p : (Z.carrier × I) × I => (p.1.1, p.1.2 * σ p.2))
  have hr : ∀ p q : Z.carrier × I, (coneSetoid Z).r p q → g p = g q := by
    have tip : ∀ p ∈ tipSet Z, ∀ s : I, (p.1, p.2 * σ s) ∈ tipSet Z := by
      rintro p (hp | hp) s
      · exact Or.inl hp
      · exact Or.inr (by rw [hp, zero_mul])
    rintro p q (rfl | ⟨hp, hq⟩)
    · rfl
    · exact ContinuousMap.ext fun s => conePoint_eq_of_mem (tip p hp s) (tip q hq s)
  ⟨fun p => Quotient.lift (s := coneSetoid Z) g hr p.1 p.2,
    continuous_eval.comp ((continuous_quot_lift hr hg).prodMap continuous_id)⟩

theorem coneShrink_conePoint (p : Z.carrier × I) (s : I) :
    coneShrink Z (conePoint p, s) = conePoint (p.1, p.2 * σ s) :=
  rfl

theorem coneShrink_zero (x : (cone Z).carrier) : coneShrink Z (x, 0) = x := by
  obtain ⟨p, rfl⟩ := exists_conePoint x
  rw [coneShrink_conePoint, unitInterval.symm_zero, mul_one]

theorem coneShrink_one (x : (cone Z).carrier) : coneShrink Z (x, 1) = (cone Z).base := by
  obtain ⟨p, rfl⟩ := exists_conePoint x
  rw [coneShrink_conePoint, unitInterval.symm_one, mul_zero]
  exact conePoint_eq_base (Or.inr rfl)

theorem coneShrink_base (s : I) : coneShrink Z ((cone Z).base, s) = (cone Z).base :=
  (coneShrink_conePoint (Z.base, 0) s).trans (conePoint_eq_base (Or.inl rfl))

end AdditionalLemmas.StrictLoops
