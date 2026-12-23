/-
Intersection Floer homology does not see the position, given the homology of the classes.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.PairSum
import Canon.Lemmas.BorderedFloer.CurvePairing.Positions

/-!
# Independence of the position

Pulled tight positions of one collection have the type D structures of the words of that collection.
So, once the classes of every admissible pair of pulled tight curves have the expected homology,
two admissible positions of two collections have Floer homologies of one dimension.

## Main statements

* `BorderedFloer.CurvePairing.exists_isTypeDOfCurves`: essential curves have a type D structure.
* `BorderedFloer.CurvePairing.nonempty_floerHomology_equiv`: independence of the position.
-/

noncomputable section

namespace BorderedFloer.CurvePairing

open PuncturedTorus CurveUniqueness CurveFloer

/-- A collection of essential curves has a type D structure in the first parametrisation. -/
theorem exists_isTypeDOfCurves {r : ℕ} {C : Fin r → DecoratedCurve}
    (hne : ∀ c (x : ℝ × ℝ), ¬ IsFreelyHomotopic (C c).curve fun _ => x) :
    ∃ (k : Fin r → ℕ) (N : TypeD ((c : Fin r) × (Fin (k c + 1) × Fin (C c).rank))),
      IsTypeDOfCurves N C (Homeomorph.refl (ℝ × ℝ)) := by
  choose k w hw hhom using fun c => exists_isReducedWord (C c).isImmersed.1 (hne c)
  refine ⟨k, wordTypeD w hw fun c => (C c).monodromy,
    ⟨rfl, 1, 0, 0, 1, by norm_num, fun x i j => ?_⟩,
    k, w, wordTypeD w hw fun c => (C c).monodromy, fun c => ⟨hw c, hhom c⟩, fun _ => rfl, rfl,
    CurveExistence.isHomotopyEquivalent_refl _⟩
  simp

/-- A curve with a pulled tight position is not null-homotopic. -/
theorem not_isFreelyHomotopic_const_of_isImage {c d : DecoratedCurve} (h : c.IsImage id d)
    (x : ℝ × ℝ) : ¬ IsFreelyHomotopic c.curve fun _ => x := fun hx => by
  obtain ⟨ht, -, -, ⟨h, -⟩ | ⟨h, -⟩⟩ := h
  · exact ht.1 x (isFreelyHomotopic_trans (isFreelyHomotopic_symm h) hx)
  · refine ht.1 x ?_
    have := isFreelyHomotopic_reverse (isFreelyHomotopic_trans (isFreelyHomotopic_symm h) hx)
    simpa using this

/-- The homology of two collections in admissible position has finite dimension. -/
theorem finiteDimensional_bigonHomology {r r' : ℕ} (D : Fin r → DecoratedCurve)
    (D' : Fin r' → DecoratedCurve) (h : IsAdmissiblePair D D') :
    FiniteDimensional (ZMod 2) (bigonHomology D D' h) := by
  have : ∀ i : Fin r × Fin r', Finite (intersectionParameters (D i.1).curve (D' i.2).curve) :=
    fun i => (finite_intersectionParameters (D i.1).isImmersed (D' i.2).isImmersed
      (h i.1 i.2).1).to_subtype
  have : Finite (FloerBasis D D') := inferInstance
  have : FiniteDimensional (ZMod 2) (LinearMap.ker (floerDifferential D D' h)) :=
    FiniteDimensional.finiteDimensional_submodule _
  exact Module.Finite.quotient _ ((LinearMap.range (floerDifferential D D' h)).submoduleOf
    (LinearMap.ker (floerDifferential D D' h)))

variable
  (hclass : ∀ (c c' : DecoratedCurve) [Fintype (intersectionParameters c.curve c'.curve)],
    c.IsPulledTight → c'.IsPulledTight → IsTransverse c.curve c'.curve →
      ¬ BoundsImmersedAnnulus c.curve c'.curve →
        ∀ L : LiftedPair c.curve c'.curve, HasClassHomology L)

include hclass in
/-- Floer homology of pulled tight collections in admissible position is the homology of the
morphisms from a type D structure of the contragredient of the first to one of the second. -/
theorem finrank_floerHomology_eq_of_isPulledTight {r r' : ℕ} {D : Fin r → DecoratedCurve}
    {D' : Fin r' → DecoratedCurve} (hD : ∀ c, (D c).IsPulledTight) (hD' : ∀ c, (D' c).IsPulledTight)
    (h : IsAdmissiblePair D D') {G G' : Type*} [Fintype G] [DecidableEq G] [Fintype G']
    [DecidableEq G'] {N : TypeD G} {N' : TypeD G'}
    (hN : IsTypeDOfCurves N (fun a => contragredient (D a)) (Homeomorph.refl (ℝ × ℝ)))
    (hN' : IsTypeDOfCurves N' D' (Homeomorph.refl (ℝ × ℝ))) :
    Module.finrank (ZMod 2) (bigonHomology D D' h) =
      Module.finrank (ZMod 2) (homology (morphismDiff N N')) := by
  have : ∀ i : Fin r × Fin r', Fintype (intersectionParameters (D i.1).curve (D' i.2).curve) :=
    fun i => (finite_intersectionParameters (D i.1).isImmersed (D' i.2).isImmersed
      (h i.1 i.2).1).fintype
  let L : ∀ i : Fin r × Fin r', LiftedPair (D i.1).curve (D' i.2).curve := fun i =>
    (nonempty_liftedPair (D i.1).isImmersed.1 (D' i.2).isImmersed.1).some
  exact finrank_floerHomology_eq_morphismHomology h L
    (fun i => hclass _ _ (hD i.1) (hD' i.2) (h i.1 i.2).1 (h i.1 i.2).2 (L i)) hN hN'

include hclass in
/-- Two admissible pulled tight positions of two collections have isomorphic Floer homologies. -/
theorem nonempty_floerHomology_equiv {r r' : ℕ} {C D E : Fin r → DecoratedCurve}
    {C' D' E' : Fin r' → DecoratedCurve} (hD : ∀ c, (C c).IsImage id (D c))
    (hD' : ∀ c, (C' c).IsImage id (D' c)) (hE : ∀ c, (C c).IsImage id (E c))
    (hE' : ∀ c, (C' c).IsImage id (E' c)) (h : IsAdmissiblePair D D') (h' : IsAdmissiblePair E E') :
    Nonempty (bigonHomology D D' h ≃ₗ[ZMod 2] bigonHomology E E' h') := by
  classical
  obtain ⟨k, N, hN⟩ := exists_isTypeDOfCurves fun c =>
    not_isFreelyHomotopic_const_of_isImage (isImage_contragredient (hD c))
  obtain ⟨k', N', hN'⟩ := exists_isTypeDOfCurves fun c =>
    not_isFreelyHomotopic_const_of_isImage (hD' c)
  have e := finrank_floerHomology_eq_of_isPulledTight hclass (fun c => (hD c).1)
    (fun c => (hD' c).1) h (isTypeDOfCurves_of_isImage (fun c => isImage_contragredient (hD c)) hN)
    (isTypeDOfCurves_of_isImage hD' hN')
  have e' := finrank_floerHomology_eq_of_isPulledTight hclass (fun c => (hE c).1)
    (fun c => (hE' c).1) h' (isTypeDOfCurves_of_isImage (fun c => isImage_contragredient (hE c)) hN)
    (isTypeDOfCurves_of_isImage hE' hN')
  have := finiteDimensional_bigonHomology D D' h
  have := finiteDimensional_bigonHomology E E' h'
  exact ⟨LinearEquiv.ofFinrankEq _ _ (e.trans e'.symm)⟩

end BorderedFloer.CurvePairing
