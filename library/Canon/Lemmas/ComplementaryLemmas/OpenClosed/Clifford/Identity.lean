/-
The amplitude of a disjoint union of cylinders and half-strips.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Amplitude
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Orbit
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.PlaneParts

/-!
# The amplitude of an identity

The boundary of a half-strip runs from its incoming to its outgoing string and back, and a cylinder
has no boundary-sector curves. So the kernel of the identity is an amplitude of a disjoint union of
cylinders and half-strips.

## Main definitions and results

* `ComplementaryLemmas.Clifford.idKernel`: the kernel of the identity.
* `ComplementaryLemmas.Clifford.isAmplitude_idKernel`: it is an amplitude.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.Clifford

open OpenClosedTopologicalFieldTheory OpenClosedBorderedSurface _root_.OpenClosedTFT

section Kernel

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- The kernel of the identity. -/
def idKernel : Kernel I I := fun z => if z.1 = z.2 then 1 else 0

omit [Fintype I] in
theorem add_single_eq_iff (x y : I → ZMod 2) (i : I) :
    x + Pi.single i 1 = y ↔ x = y + Pi.single i 1 := by
  have h : (Pi.single i 1 : I → ZMod 2) + Pi.single i 1 = 0 := by
    rw [← Pi.single_add, add_self, Pi.single_zero]
  constructor
  · rintro rfl
    rw [add_assoc, h, add_zero]
  · rintro rfl
    rw [add_assoc, h, add_zero]

/-- The multiplications at the two ends of a boundary-sector curve of a half-strip. -/
theorem actIn_idKernel (i : I) (c : Bool) :
    actIn i c (idKernel : Kernel I I) = actOut i c idKernel := by
  funext ⟨x, y⟩
  rw [actIn_apply, actOut_apply]
  change _ * (if x + Pi.single i 1 = y then 1 else 0) = _ * if x = y + Pi.single i 1 then 1 else 0
  by_cases h : x + Pi.single i 1 = y
  · rw [if_pos h, if_pos ((add_single_eq_iff x y i).1 h), ← h, after_add, after_single,
      if_neg (lt_irrefl i), add_zero, Pi.add_apply, Pi.single_eq_same, add_assoc (x i), add_self,
      add_zero]
  · rw [if_neg h, if_neg fun h' => h ((add_single_eq_iff x y i).2 h'), mul_zero, mul_zero]

theorem norm_idKernel : norm (idKernel : Kernel I I) = 2 ^ Fintype.card I := by
  rw [norm, Fintype.sum_prod_type]
  simp [idKernel, ZMod.card]

end Kernel

variable {L : Type*} {m : ℕ} {a : Fin m → Option (L × L)} {S : OpenClosedBorderedSurface.{0} L}
  {inc out : Fin m → Fin S.n}

/-- A circle of the boundary contains every connected part of the boundary that meets it. -/
theorem subset_of_ends {k : Fin S.n} (hk : (S.piece k).ends = ∅) {A : Set S.W}
    (hA : IsPreconnected A) (hAb : A ⊆ (𝓡∂ 2).boundary S.W)
    (h : (A ∩ (S.piece k).carrier).Nonempty) : A ⊆ (S.piece k).carrier := by
  have hP := S.isPieceOf k
  revert hk hP h
  rcases S.piece k with ⟨C, δ | ⟨x, y⟩⟩
  · rintro - ⟨z, hz, hzC⟩ ⟨x, hx, rfl⟩
    have h1 : connectedComponentIn ((𝓡∂ 2).boundary S.W) x =
        connectedComponentIn ((𝓡∂ 2).boundary S.W) z := connectedComponentIn_eq hzC
    change A ⊆ connectedComponentIn _ x
    rw [h1]
    exact hA.subset_connectedComponentIn hz hAb
  · exact fun hk => absurd hk (insert_nonempty x {y}).ne_empty

/-- **The amplitude of an identity.** -/
theorem isAmplitude_idKernel (h : IsEnumeration S a a inc out) (hS : IsIdentity S a inc out) :
    IsAmplitude S inc out (idKernel : Kernel (Open a) (Open a)) := by
  obtain ⟨U, hU, hd, hu, hU'⟩ := hS
  obtain ⟨π, hπ, -⟩ := exists_run h
  have hsub : ∀ {k i z}, z ∈ (S.piece k).carrier → z ∈ U i → (S.piece k).carrier ⊆ U i :=
    fun {k i z} hz hzi =>
      (isConnected_carrier S k).isPreconnected.subset_isClopen (hU i) ⟨z, hz, hzi⟩
  have hidx : ∀ {i j z}, z ∈ U i → z ∈ U j → i = j := fun {i j z} hi hj =>
    by_contra fun hij => (hd i j hij).le_bot ⟨hi, hj⟩
  have hconn : ∀ i, (a i).isSome → IsPreconnected ((𝓡∂ 2).boundary S.W ∩ U i) := fun i hi => by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hi
    have h1 := (hU' i).2.2
    rw [hs] at h1
    obtain ⟨φ⟩ := h1
    exact isPreconnected_square (hU i).isOpen φ
  have hmeet : ∀ {i k}, (S.piece k).carrier ⊆ U i →
      (((𝓡∂ 2).boundary S.W ∩ U i) ∩ (S.piece k).carrier).Nonempty := fun {i k} hk => by
    obtain ⟨z, hz⟩ := (isConnected_carrier S k).nonempty
    exact ⟨z, ⟨carrier_subset_boundary S k hz, hk hz⟩, hz⟩
  -- the run of the boundary of a half-strip
  have hrun : ∀ i : Open a, π (.inl i) = .inr i ∧ π (.inr i) = .inl i := by
    intro i
    have hcyc : π.SameCycle (.inl i) (.inr i) :=
      (mem_orbit h hπ (hconn i.1 i.2) inter_subset_left (s := .inl i) (hmeet (hU' i.1).1)
        (q := stringOf inc out (.inr i)) (hmeet (hU' i.1).2.1)).sameCycle h
    have hstay : ∀ s : Open a ⊕ Open a, (S.piece (stringOf inc out s)).carrier ⊆ U i.1 →
        π s = .inl i ∨ π s = .inr i := by
      intro s hs
      obtain ⟨k, -, ⟨z, hz, hzk⟩, w, hw, hwk⟩ := (hπ s _).2 rfl
      have hwi := hsub hzk (hs (leaveEnd_subset s hz)) hwk
      have hw' := enterEnd_subset (π s) hw
      generalize π s = t at hw'
      rcases t with j | j
      · exact Or.inl (congrArg _ (Subtype.ext (hidx ((hU' j.1).1 hw') hwi)))
      · exact Or.inr (congrArg _ (Subtype.ext (hidx ((hU' j.1).2.1 hw') hwi)))
    have h1 : π (.inl i) = .inr i := (hstay (.inl i) (hU' i.1).1).resolve_left fun h1 =>
      Sum.inl_ne_inr (hcyc.eq_of_left h1)
    exact ⟨h1, (hstay (.inr i) (hU' i.1).2.1).resolve_right fun h2 =>
      Sum.inl_ne_inr (π.injective (h1.trans h2.symm))⟩
  -- no boundary-sector curve is a circle
  have hloop : ¬ HasLoop S := by
    rintro ⟨k, hk, hke⟩
    obtain ⟨z, hz⟩ := (isConnected_carrier S k).nonempty
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hu.superset (mem_univ z))
    rcases hai : a i with _ | s
    · have h1 := (hU' i).2.2
      rw [hai] at h1
      obtain ⟨φ⟩ := h1
      obtain ⟨A, hA, hAU⟩ := exists_cylinder (hU i).isOpen φ
      have hAb : ∀ c, A c ⊆ (𝓡∂ 2).boundary S.W ∩ U i := fun c => hAU ▸ subset_iUnion A c
      -- there is no room for three circles
      have hcirc : ∀ q, (S.piece q).ends = ∅ → (S.piece q).carrier ⊆ U i →
          ∃ c, (A c).Nonempty ∧ A c ⊆ (S.piece q).carrier := fun q hq hqU => by
        obtain ⟨w, hw, hwq⟩ := hmeet hqU
        obtain ⟨c, hc⟩ := mem_iUnion.1 (hAU ▸ hw)
        exact ⟨c, ⟨w, hc⟩, subset_of_ends hq (hA c) ((hAb c).trans inter_subset_left) ⟨w, hc, hwq⟩⟩
      have hne : ∀ {q q' c}, (S.piece q).ends = ∅ → (A c).Nonempty → A c ⊆ (S.piece q).carrier →
          A c ⊆ (S.piece q').carrier → q = q' := fun {q q' c} hq hc h1 h2 => by
        by_contra hqq
        obtain ⟨w, hw⟩ := hc
        have h3 := (S.meet q q' hqq w ⟨h1 hw, h2 hw⟩).1
        rw [hq] at h3
        exact h3
      have hi₁ := (h.2.2.1 i).2.2
      have hi₂ := (h.2.2.2.1 i).2.2
      rw [hai] at hi₁ hi₂
      obtain ⟨c₁, hc₁, h₁⟩ := hcirc _ hi₁ (hU' i).1
      obtain ⟨c₂, hc₂, h₂⟩ := hcirc _ hi₂ (hU' i).2.1
      obtain ⟨c₃, hc₃, h₃⟩ := hcirc _ hke (hsub hz hi)
      have h12 : c₁ ≠ c₂ := by
        rintro rfl
        exact OpenClosedAnnulusStrip.not_both_directions
          ⟨(h.2.2.1 i).2.1, hne hi₁ hc₁ h₁ h₂ ▸ (h.2.2.2.1 i).2.1⟩
      have h13 : c₁ ≠ c₃ := by
        rintro rfl
        exact hk (hne hi₁ hc₁ h₁ h₃ ▸ (h.2.2.1 i).1)
      have h23 : c₂ ≠ c₃ := by
        rintro rfl
        exact hk (hne hi₂ hc₂ h₂ h₃ ▸ (h.2.2.2.1 i).1)
      exact (by decide : ∀ c₁ c₂ c₃ : Bool, c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ → False) _ _ _ h12 h13 h23
    · have h1 := mem_orbit h hπ (hconn i (by rw [hai]; rfl)) inter_subset_left
        (s := .inl ⟨i, by rw [hai]; rfl⟩) (hmeet (hU' i).1) (hmeet (hsub hz hi))
      exact (h1.ends_nonempty h).ne_empty hke
  refine ⟨fun s t hst => ?_, fun h1 => absurd h1 hloop, fun _ => norm_idKernel⟩
  rw [← (hπ s t).1 hst]
  rcases s with i | i
  · rw [(hrun i).1]
    exact actIn_idKernel i true
  · rw [(hrun i).2]
    exact (actIn_idKernel i false).symm

end ComplementaryLemmas.Clifford
