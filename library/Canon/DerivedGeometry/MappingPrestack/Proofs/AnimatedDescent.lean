import Canon.DerivedGeometry.MappingPrestack.Proofs.BinaryDescent
import Canon.Lemmas.DerivedGeometry.EtaleLift.ToAnimatedPiZero
import Canon.Lemmas.DerivedGeometry.MappingPrestack.DescentTransfer
import Canon.Lemmas.DerivedGeometry.MappingPrestack.EmptyCover

/-!
# Descent of arrows out of an animated algebra along covers by basic opens

When dg algebras over a field of characteristic zero model animated algebras, maps into the
arrows out of an animated algebra descend along every finite cover of an animated algebra by
basic opens: covers by two are tested on dg algebras and the empty cover is that of a final
object.

## Main results

* `DerivedGeometry.restricts_unitArrows_slice`: descent along finite covers.
* `DerivedGeometry.restricts_unitArrows_spec`: the same for affine prestacks.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- Maps into the arrows out of an animated algebra descend along two elements with sum one. -/
theorem restricts_unitArrows_pair_slice (hT : InfinityCat.IsEquivalence (toAnimated k))
    (t s : (animatedAlgebras k) _⦋0⦌)
    (g h : pointRing (animatedAlgebras.piZero k) (𝟙 _) s) (hgh : g + h = 1) :
    Restricts (subι (sliceEnd s)
      (InfinityCat.fullSubcomplex _ (unitArrows (animatedAlgebras.piZero k) ![g, h])))
      (Over.mk (sliceEnd t)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra (k := k)
  refine restricts_unitArrows_of_baseEquivalence (π' := dgAlgebraPiZero k) _ hT
    toAnimatedPiZeroIso (fun e ↦ naturalOnEdges_toAnimatedPiZeroIso e)
    (leftFibrations_sliceEnd t) ![g, h] fun x φ ↦ ?_
  obtain ⟨c, -, -, hc⟩ := exists_isStronglyInitial_slice (animatedAlgebras.piZero k) t
  obtain ⟨y, hy⟩ := exists_isStronglyInitial_pullback_of_isEquivalence hT
    (leftFibrations_sliceEnd t) hc
  obtain ⟨T, hT'⟩ : ∃ T, (pullback.snd (sliceEnd t) (toAnimated k)).app _ y = dgVertex T :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  obtain ⟨v, hv, -, hvi⟩ := exists_isStronglyInitial_slice (dgAlgebraPiZero k) (dgVertex T)
  have e : (fun j ↦ φ.hom (![g, h] j)) = ![φ.hom g, φ.hom h] := by
    funext j
    fin_cases j <;> rfl
  rw [e]
  exact restricts_of_isStronglyInitial (W := Over.mk (sliceEnd (dgVertex T)))
    (leftFibrations_sliceEnd _) (MorphismProperty.of_isPullback
      (P := SSet.leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _)
      (leftFibrations_sliceEnd t)) hvi hy (hT'.trans hv.symm) _
    (restricts_unitArrows_pair T x _ _ ((map_add φ.hom g h).symm.trans
      ((congrArg φ.hom hgh).trans (map_one φ.hom))))

/-- **Descent along covers by basic opens.** When dg algebras model animated algebras, maps into
the arrows out of an animated algebra descend along every finite cover by basic opens. -/
theorem restricts_unitArrows_slice (hT : InfinityCat.IsEquivalence (toAnimated k))
    (t s : (animatedAlgebras k) _⦋0⦌) (n : ℕ)
    (f : Fin n → pointRing (animatedAlgebras.piZero k) (𝟙 _) s)
    (hf : Ideal.span (Set.range f) = ⊤) :
    Restricts (subι (sliceEnd s)
      (InfinityCat.fullSubcomplex _ (unitArrows (animatedAlgebras.piZero k) f)))
      (Over.mk (sliceEnd t)) :=
  have := animatedAlgebras.quasicategory k
  restricts_unitArrows_of_binary _ (leftFibrations_sliceEnd t)
    (fun s' hs' ↦ restricts_empty_slice t s' hs') (restricts_unitArrows_pair_slice hT t) s n f hf

/-- Maps into an affine prestack descend along every finite cover by basic opens. -/
theorem restricts_unitArrows_spec (hT : InfinityCat.IsEquivalence (toAnimated k))
    (A s : (animatedAlgebras k) _⦋0⦌) (n : ℕ)
    (f : Fin n → pointRing (animatedAlgebras.piZero k) (𝟙 _) s)
    (hf : Ideal.span (Set.range f) = ⊤) :
    Restricts (subι (sliceEnd s)
      (InfinityCat.fullSubcomplex _ (unitArrows (animatedAlgebras.piZero k) f)))
      (Prestack.Spec A).obj := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨c, hc, -, hci⟩ := exists_isStronglyInitial_slice (animatedAlgebras.piZero k) A
  exact restricts_of_isStronglyInitial (W := Over.mk (sliceEnd A)) (leftFibrations_sliceEnd A)
    (Prestack.Spec A).2 hci (HomInitial.isStronglyInitial_identity A)
    ((Prestack.Spec.proj_identityPoint A).trans hc.symm) _
    (restricts_unitArrows_slice hT A s n f hf)

end DerivedGeometry

end
