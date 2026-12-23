import Canon.Lemmas.DerivedGeometry.IndProper.SubprestackAdjointable

/-!
# Left adjointability of a locus from torsion sheaves

Suppose that over the changes of a point of `Y` there are classes of sheaves kept by pullback,
such as the sheaves vanishing on the complement of a closed locus, such that every sheaf on the
locus extends to one in the class and restriction to the locus is bijective on morphisms out of
these.  Then the extensions are universal arrows, and they are kept by every change of the point.

## Main results

* `DerivedGeometry.Prestack.hasKeptUniversalArrows_of_torsion`: the criterion.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite

noncomputable section

namespace DerivedGeometry.Prestack

open subprestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)] {Y : Prestack k} {S : Set (Y.points _⦋0⦌)}
  (hS : ∀ a b, SSet.Edge a b → a ∈ S → b ∈ S)
  (P : ∀ ⦃U : Prestack k⦄, (U ⟶ Y) → ObjectProperty (qcohHo.obj (op U)))

/-- **A locus is left adjointable at a point when sheaves on it are the restrictions of sheaves
in a class kept by pullback, fully faithfully, over the point and all its changes.** -/
theorem hasKeptUniversalArrows_of_torsion
    (hP : ∀ ⦃U U' : Prestack k⦄ (t : U ⟶ Y) (r : U' ⟶ U) (N : qcohHo.obj (op U)),
      P t N → P (r ≫ t) ((sheafPullback r).obj N)) {A : (animatedAlgebras k) _⦋0⦌} (t : Spec A ⟶ Y)
    (hext : ∀ M : qcohHo.obj (op (subprestack _ (preimage_closed hS t))),
      ∃ N, P t N ∧
        Nonempty ((sheafPullback (subprestackMap _ (preimage_closed hS t))).obj N ≅ M))
    (hff : ∀ (A' : (animatedAlgebras k) _⦋0⦌) (t' : Spec A' ⟶ Y) (N : qcohHo.obj (op (Spec A'))),
      P t' N → ∀ W, Function.Bijective
        fun φ : N ⟶ W => (sheafPullback (subprestackMap _ (preimage_closed hS t'))).map φ) :
    HasKeptUniversalArrows (subprestackMap _ hS) t := by
  refine hasKeptUniversalArrows_subprestackMap hS t fun M => ?_
  obtain ⟨N, hN, ⟨e⟩⟩ := hext M
  refine ⟨N, e.inv, fun W => ?_, fun A' r => fun W => ?_⟩
  · exact (Iso.homCongr e (Iso.refl _)).bijective.comp (hff A t N hN W) |> fun h => by
      convert h using 2 with φ
      simp
  · have h := hff A' (r ≫ t) _ (hP t r N hN) W
    let e' := (eqToIso (CategoryTheory.Functor.congr_obj
      (sheafPullback_square (change_ι hS t r)) N)).symm ≪≫
        (sheafPullback (change hS t r)).mapIso e
    exact (Iso.homCongr e' (Iso.refl _)).bijective.comp h |> fun h' => by
      convert h' using 2 with φ
      simp [e']

end DerivedGeometry.Prestack

end
