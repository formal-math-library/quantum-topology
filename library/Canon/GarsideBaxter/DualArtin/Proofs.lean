import Canon.GarsideBaxter.DualArtin.Statements
import Canon.Lemmas.GarsideBaxter.DualArtin.Induction
import Canon.Lemmas.GarsideBaxter.DualArtin.OfLift

/-!
# The dual presentation of an affine Artin group: proof

The surjection from the Artin group onto the dual Artin group has an inverse, which sends the
generator of a reflection to the lift of its positive root.
-/

namespace GarsideBaxter

open CoxeterSystem

/-- **The dual presentation of affine Artin groups, proved.**

Route: Elementary, not that of McCammond and Sulway, who embed both groups in braided
crystallographic groups. Hurwitz transitivity on the factorisations of `w` gives the surjection
from the Artin group (`GarsideBaxter.DualArtinGroup.exists_braidGroupHom_surjective`). The
inverse (`GarsideBaxter.DualArtinGroup.exists_equiv_of_lift`) sends `[r]` to the lift of the
positive root of `r`: the value of a signed lift, read in half
cones that the skew form of the word of `w` selects (`GarsideBaxter.IsRootLift`). Moving the first
letter of the word to the end transports these lifts by a generator
(`GarsideBaxter.isRootLift_rotate`). By induction on the word the lifts of the members of every
shortest factorisation exist and multiply to the product of the generators along the word
(`GarsideBaxter.hasLifts_of_isIrreducibleAffine`): some member has, in its orbit under `w`, a
root that changes sign, so in a rotated word it is the first letter and the other members
factorise the rest of the word, whose product has finite order. -/
theorem exists_dualArtinGroup_equiv_proved {B W : Type*} [Finite B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : M.IsIrreducibleAffine) {w : W}
    (hw : IsCoxeterElement cs w) :
    ∃ hS : ∀ i, cs.simple i ∈ reflectionInterval cs w,
      ∃ φ : M.BraidGroup ≃* DualArtinGroup cs w,
        ∀ i, φ (M.braidGenerator i) =
          DualArtinGroup.of cs w ⟨cs.simple i, cs.isReflection_simple i, hS i⟩ := by
  classical
  have := Fintype.ofFinite B
  obtain ⟨l, hl, hmem, hprod⟩ := hw
  set f : IntervalReflection cs w → M.BraidGroup := fun r =>
    if h : ∃ g, IsLift M l (cs.mulEquiv r.1) g then h.choose else 1
  have hf : ∀ {r : IntervalReflection cs w} {g}, IsLift M l (cs.mulEquiv r.1) g → f r = g :=
    fun {r g} hg => by
      simp only [f, dif_pos (⟨g, hg⟩ : ∃ g, IsLift M l (cs.mulEquiv r.1) g)]
      exact (Exists.choose_spec (⟨g, hg⟩ : ∃ g, IsLift M l (cs.mulEquiv r.1) g)).unique hg
  have hfact : ∀ L : List (IntervalReflection cs w),
      IsReducedFactorization cs w (L.map Subtype.val) → (L.map f).prod = braidLift M l := by
    intro L hL
    obtain ⟨G, hG, hGprod⟩ := hasLifts_of_isIrreducibleAffine hM hl hmem
      (F := L.map fun r => cs.mulEquiv r.1)
      (fun t ht => by
        obtain ⟨⟨r, ⟨u, i, rfl⟩, hr⟩, -, rfl⟩ := List.mem_map.1 ht
        exact ⟨cs.mulEquiv u, i, by simp [mulEquiv_simple, M.toCoxeterSystem_simple]⟩)
      (by
        rw [← mulEquiv_wordProd cs, hprod]
        refine Eq.trans ?_ (congrArg cs.mulEquiv hL.prod_eq)
        rw [map_list_prod, List.map_map]
        rfl)
      (by
        have := hL.length_eq.trans
          ((congrArg (reflectionLength cs) hprod.symm).trans (reflectionLength_wordProd cs hl))
        simpa using this)
    have hGL : L.map f = G := by
      rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
      exact (List.forall₂_map_left_iff.1 hG).imp fun r g hg => hf hg
    rw [hGL, hGprod]
  refine DualArtinGroup.exists_equiv_of_lift hl hprod hmem f _ hfact fun r i hri => hf ?_
  simpa [hri, mulEquiv_simple] using isLift_simple (hmem i)

end GarsideBaxter
