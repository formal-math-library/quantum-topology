/-
The bidegrees of coloured homology beside a negative curl.
-/
import Canon.Khovanov.ColouredHomology
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlSigns
import Canon.Lemmas.BarNatan.JonesWenzl.QuantumShift

/-!
# Bidegrees beside a negative curl

Let the complex of a coloured code be that of the code with a negative curl on a component of
colour `m`, moved by `-(m + m ^ 2)` in the quantum and by `-m ^ 2` in the homological degree.
With the shifts by the signs of the crossings the homologies are then equal up to `m (m - 1)` in
the quantum degree.

## Main results

* `Diagram.PD.nonempty_colouredHomology_iso_of_curlAt`: this comparison.
-/

open CategoryTheory BarNatan

noncomputable section

namespace Diagram

namespace PD

attribute [local instance] additive_mapMat

/-- **The homology beside a negative curl**, from the complexes. -/
theorem nonempty_colouredHomology_iso_of_curlAt {R : Type} [CommRing R] {P : PD}
    {o : P.Orientation} {k : ℕ} (e : P.Component ≃ Fin k) (n : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (cut : P.CutPoints o) (t : P.Dart ⊕ Fin P.loops)
    (ht : ∀ a, t = Sum.inl a → o.out a = true) {j : Fin k} (hj : e (curlTarget t) = j)
    {X Y : ∀ l, CochainComplex (Mat_ (ShiftedDotted R (n l + n l))) ℤ}
    (hX : ∀ l, boundedAbove (X l)) (hY : ∀ l, boundedAbove (Y l))
    (φ : Nonempty (cutCableComplex e n hn cut Y hY ≅
      shiftedComplex (ShiftedDotted.shiftBy R 0 (-((n j : ℤ) + n j * n j)))
        (-((n j : ℤ) * n j)) (Or.inl rfl)
        (cutCableComplex ((curlComponentEquiv t).trans e) n hn (curlCutPoints t cut ht) X hX)))
    (i q : ℤ) :
    Nonempty (boxedHomology ((curlComponentEquiv t).trans e) n hn (curlCutPoints t cut ht) X hX
        i q ≅
      boxedHomology e n hn cut Y hY i (q + (n j : ℤ) * ((n j : ℤ) - 1))) := by
  have : Limits.HasFiniteBiproducts (ModuleCat.{0} R) := Abelian.hasFiniteBiproducts
  obtain ⟨φ⟩ := φ
  subst hj
  set s : ℤ := -((n (e (curlTarget t)) : ℤ) + n (e (curlTarget t)) * n (e (curlTarget t))) with hs
  set a : ℤ := -((n (e (curlTarget t)) : ℤ) * n (e (curlTarget t))) with ha
  let p : ℤ := cableNumPositive P o (colourMult e n)
  let r : ℤ := cableNumNegative P o (colourMult e n)
  obtain ⟨ψ⟩ := ShiftedDotted.nonempty_homology_lift_tqftPart_shiftedComplex s a
    (q + (n (e (curlTarget t)) : ℤ) * ((n (e (curlTarget t)) : ℤ) - 1) - p + 2 * r)
    (cutCableComplex ((curlComponentEquiv t).trans e) n hn (curlCutPoints t cut ht) X hX)
    (i + r)
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) (i + r)
  let T := (Mat_.lift ((ShiftedDotted.tqftPart R ⋙ GradedObject.eval
    (q + (n (e (curlTarget t)) : ℤ) * ((n (e (curlTarget t)) : ℤ) - 1) - p + 2 * r)))
    ).mapHomologicalComplex (ComplexShape.up ℤ)
  have key : ∀ (p' r' : ℤ), p' = p →
      r' = r + (n (e (curlTarget t)) : ℤ) * n (e (curlTarget t)) →
      Nonempty ((((Mat_.lift (ShiftedDotted.tqftPart R ⋙ GradedObject.eval (q - p' + 2 *
          r'))).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
            (cutCableComplex ((curlComponentEquiv t).trans e) n hn (curlCutPoints t cut ht) X hX)
          ).homology (i + r') ≅
        boxedHomology e n hn cut Y hY i
          (q + (n (e (curlTarget t)) : ℤ) * ((n (e (curlTarget t)) : ℤ) - 1))) := by
    rintro p' r' rfl rfl
    rw [show q - p + 2 * (r + (n (e (curlTarget t)) : ℤ) * n (e (curlTarget t))) =
        q + (n (e (curlTarget t)) : ℤ) * ((n (e (curlTarget t)) : ℤ) - 1) - p + 2 * r - s by
      rw [hs]; ring,
      show i + (r + (n (e (curlTarget t)) : ℤ) * n (e (curlTarget t))) = i + r - a by
      rw [ha]; ring]
    exact ⟨ψ.symm ≪≫ F.mapIso (T.mapIso φ.symm)⟩
  exact key _ _ (congrArg Nat.cast (cableNumPositive_curlAt t e n ht))
    ((congrArg Nat.cast (cableNumNegative_curlAt t e n ht)).trans (Nat.cast_add _ _ |>.trans
      (by rw [Nat.cast_mul])))

end PD

end Diagram

end
