/-
The exponents of the loop words of a closed braid are the linking numbers of its closure.
-/
import Canon.Bridge.Proofs.Lescop.KnotExteriorLongitude
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Braid.ClosureGroup
import Canon.Knot.LinkingNumber

/-!
# The exponents of the loop words of a closed braid

Colour the generators of the free group on the strands by the components of the closure of a
braid word.  The loop word of a strand, read in a commutative group, is the combination of the
colours with the linking numbers of the component as coefficients, the writhe of the component
standing for its linking number with itself: the loop word is the inverse of the blackboard
parallel and the generators are inverse meridians.

## Main results

* `Braid.IsClosedBraidFrom.toAdd_lift_loopWord`.
-/

noncomputable section

open scoped Manifold
open Metric FundamentalGroup ReshetikhinTuraev

namespace Knot.Link

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A homomorphism of the group of a link to a commutative group with given values at the
meridians. -/
theorem exists_monoidHom_meridian_eq {A : Type*} [AddCommGroup A] (x : L.complement)
    (a : Fin n → A) :
    ∃ ξ : FundamentalGroup L.complement x →* Multiplicative A,
      ∀ i g, L.IsMeridian i g → ξ g = Multiplicative.ofAdd (a i) := by
  obtain ⟨ψ, -, -, hψ⟩ := L.exists_monoidHom_meridian x
  refine ⟨(AddMonoidHom.toMultiplicative
    (Fintype.linearCombination ℤ a).toAddMonoidHom).comp ψ, fun i g hg => ?_⟩
  rw [MonoidHom.comp_apply, hψ i g hg]
  exact congrArg Multiplicative.ofAdd (Fintype.linearCombination_apply_single ℤ a i 1 |>.trans
    (one_smul ℤ _))

end Knot.Link

namespace Braid

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  {g : Fin n → Fin m} {A : Type*} [AddCommGroup A]

/-- The exponents of the loop words of a word with letters. -/
theorem IsClosedBraidFrom.toAdd_lift_loopWord_of_ne_nil (hw : w ≠ [])
    (hL : IsClosedBraidFrom w f L) (hg : ∀ p, (strandPerm w).SameCycle (f (g p)) p)
    (a : Fin m → A) (c : Fin m) {k : Fin n} (hk : (strandPerm w).SameCycle (f c) k) :
    (FreeGroup.lift (fun p => Multiplicative.ofAdd (a (g p)))
        (Dichromatic.loopWord w k)).toAdd =
      ∑ j, L.toSphere.linkingMatrix
        (fun i => linkingMatrix w (Component.mk w (f i)) (Component.mk w (f i))) c j • a j := by
  have := L.toSphere.pathConnectedSpace_complement_sphere
  obtain ⟨T, hT, hlk⟩ := Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toSphere
    fun i => linkingMatrix w (Component.mk w (f i)) (Component.mk w (f i))
  set x := T.basePoint c
  obtain ⟨E, hmer, hpar⟩ := hL.exists_mulEquiv_parallel hw x
  obtain ⟨q, hq⟩ := hpar T hT hlk c k hk
  obtain ⟨ξ, hξ⟩ := L.toSphere.exists_monoidHom_meridian_eq x fun j => -a j
  have hlift : ξ.comp (E.toMonoidHom.comp (PresentedGroup.mk (Set.range (artinRelator w)))) =
      FreeGroup.lift fun p => Multiplicative.ofAdd (a (g p)) := FreeGroup.ext_hom _ _ fun p => by
    rw [FreeGroup.lift_apply_of]
    have h := hξ (g p) _ (hmer (g p) p (hg p))
    rwa [map_inv, inv_eq_iff_eq_inv, ← ofAdd_neg, neg_neg] at h
  let P : ∀ i, Path (T.basePoint i) x :=
    Function.update (fun i => PathConnectedSpace.somePath _ _) c q
  have h := T.toAdd_parallel_eq_sum hT P ξ c
  rw [show P c = q from Function.update_self _ _ _, hq, map_inv, toAdd_inv,
    ← DFunLike.congr_fun hlift] at *
  rw [funext hlk] at h
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
  refine neg_injective (h.trans ?_)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hξ j _ ⟨T, hT, P j, rfl⟩, toAdd_ofAdd, smul_neg]

/-- **The exponents of the loop words of a closed braid.** -/
theorem IsClosedBraidFrom.toAdd_lift_loopWord (hL : IsClosedBraidFrom w f L)
    (hg : ∀ p, (strandPerm w).SameCycle (f (g p)) p) (a : Fin m → A) (c : Fin m)
    {k : Fin n} (hk : (strandPerm w).SameCycle (f c) k) :
    (FreeGroup.lift (fun p => Multiplicative.ofAdd (a (g p)))
        (Dichromatic.loopWord w k)).toAdd =
      ∑ j, L.toSphere.linkingMatrix
        (fun i => linkingMatrix w (Component.mk w (f i)) (Component.mk w (f i))) c j • a j := by
  rcases ne_or_eq w [] with hw | rfl
  · exact hL.toAdd_lift_loopWord_of_ne_nil hw hg a c hk
  rw [loopWord_nil, map_one, toAdd_one]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · refine (Finset.sum_eq_zero fun j _ => ?_).symm
    obtain ⟨c₀, -, huniq⟩ := hL.1 (f c)
    obtain rfl : j = c := by
      refine (huniq j ?_).trans (huniq c (Equiv.Perm.SameCycle.refl _ _)).symm
      show (strandPerm _).SameCycle (f j) (f c)
      rw [show f j = f c from Fin.ext (by omega)]
    simp [Knot.Link.linkingMatrix, linkingMatrix_self_nil hL.1]
  · let i : Fin (n - 1) := ⟨0, by omega⟩
    obtain ⟨L', hL', hiso⟩ := hL.exists_isotopic_append_cancel i true
    rw [List.nil_append, Bool.not_true] at hL'
    have h := hL'.toAdd_lift_loopWord_of_ne_nil (List.cons_ne_nil _ _) (g := g)
      (fun p => by
        rw [show strandPerm [(i, true), (i, false)] = _ from strandPerm_cancel i true]
        exact hg p) a c (k := k) (by
        rw [show strandPerm [(i, true), (i, false)] = _ from strandPerm_cancel i true]
        exact hk)
    rw [show Dichromatic.loopWord [(i, true), (i, false)] k = 1 from loopWord_cancel i _,
      map_one, toAdd_one] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rcases eq_or_ne c j with rfl | hcj
    · simp [Knot.Link.linkingMatrix, linkingMatrix_self_nil hL.1,
        linkingMatrix_self_cancel hL.1 i c]
    · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hcj, Knot.Link.linkingMatrix_apply_of_ne _ _ hcj,
        hiso.toSphere.sphereLinkingNumber_eq c j]

end Braid

end
