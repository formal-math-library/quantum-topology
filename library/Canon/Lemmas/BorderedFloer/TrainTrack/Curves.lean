/-
The type D structures of decorated curves are those of train tracks.
-/
import Canon.Lemmas.BorderedFloer.CurveTwist.Sums
import Canon.Lemmas.BorderedFloer.CurveUniqueness.WellDefined
import Canon.Lemmas.BorderedFloer.TrainTrack.Existence
import Canon.Lemmas.BorderedFloer.TrainTrack.Structure
import Canon.Lemmas.BorderedFloer.TrainTrack.Transvections

/-!
# Decorated curves as train tracks

Hanselman, Rasmussen and Watson turn a decorated curve `(γ, k, A)` into a type D structure by a
train track.  The curve is moved until it meets `α` and `β` as rarely as possible and is replaced by
`k` parallel copies; `A` is written as a product of elementary matrices, and each of them becomes a
crossover arrow between two copies.  The train track has an extended type D structure, whose
coefficients count its smooth paths through the square, and the type D structure of the decorated
curve is the one that underlies it.  `BorderedFloer.IsTypeDOfCurves`, which reads the coefficients
from a reduced word of steps, is this type D structure.

## Main definitions

* `BorderedFloer.ParallelTrack.Draws`: the train tracks of a decorated curve.

## Main results

* `BorderedFloer.ParallelTrack.draws_of_factorisation`: crossover arrows from elementary matrices.
* `BorderedFloer.ParallelTrack.exists_draws`: train tracks exist.
* `BorderedFloer.isTypeDOfCurves_iff_parallelTrack`: collections of decorated curves, for every
  choice of train tracks.
* `BorderedFloer.isTypeDOfCurves_iff_exists_parallelTrack`: the same for some choice.
* `BorderedFloer.DecoratedCurve.isTypeDOfCurves_parallelTrack`: one decorated curve.
-/

noncomputable section

namespace BorderedFloer

open CurvePairing CurveTwist CurveUniqueness PuncturedTorus

/-- The train track draws the closed curve `γ` with the local system `A`: its curve is freely
homotopic to `γ`, and the matrix that its crossover arrows define once round the curve is similar to
`A`.

See more: hrw-bordered-floer-homology p.50 ; hrw-bordered-floer-homology p.51 -/
def ParallelTrack.Draws {n : ℕ} (T : ParallelTrack n) (γ : ℝ → ℝ × ℝ)
    (A : GL (Fin n) (ZMod 2)) : Prop :=
  IsFreelyHomotopic γ T.curve ∧ ∃ P : GL (Fin n) (ZMod 2), P.1 * T.localSystem = A.1 * P.1

/-- **Crossover arrows from elementary matrices.**  Let `A = P₁ ⋯ Pₗ` with elementary matrices that
have one entry off the diagonal.  The parallel copies of a curve with one arrow for every factor,
from the copy `j` to the copy `i` for an entry at `(i, j)`, passed in the order `Pₗ, …, P₁`, draw
the curve with the local system `A`.  With the arrows from `i` to `j` in this order, as p.51 of the
source prints them, the count of p.50 gives the inverse of `A`. -/
theorem ParallelTrack.draws_of_factorisation {n : ℕ} {T : ParallelTrack n} {γ : ℝ → ℝ × ℝ}
    (hγ : IsFreelyHomotopic γ T.curve) {A : GL (Fin n) (ZMod 2)} {l : List (Fin n × Fin n)}
    (hA : A.1 = (l.map fun a => Matrix.transvection a.1 a.2 1).prod)
    (hT : (List.ofFn T.arrows).flatten = (l.map Prod.swap).reverse) : T.Draws γ A := by
  have h : T.localSystem = A.1.transpose := by
    have h1 : ∀ a : Fin n × Fin n, (Matrix.transvection a.1 a.2 (1 : ZMod 2)).transpose =
        Matrix.transvection a.2 a.1 1 := fun a => by simp [Matrix.transvection]
    ext p q
    rw [localSystem, StrandPath.natCast_card, arrowMatrix, hT, hA, Matrix.transpose_list_prod,
      List.map_reverse, List.map_map, List.map_map]
    simp only [Function.comp_def, h1, Prod.fst_swap, Prod.snd_swap]
  obtain ⟨P, hP⟩ := Matrix.exists_mul_eq_transpose_mul A.1.transpose
  exact ⟨hγ, P, by rw [h, hP, Matrix.transpose_transpose]⟩

/-- **Every decorated curve that is not null-homotopic has a train track.** -/
theorem ParallelTrack.exists_draws {n : ℕ} {γ : ℝ → ℝ × ℝ} (hγ : IsClosedCurve γ)
    (hne : ∀ x, ¬ IsFreelyHomotopic γ fun _ => x) (A : GL (Fin n) (ZMod 2)) :
    ∃ T : ParallelTrack n, T.Draws γ A := by
  obtain ⟨l, hl, hA⟩ := TrainTrack.exists_prod_transvection A
  obtain ⟨T, hT, harrows⟩ := exists_isFreelyHomotopic hγ hne (l.map Prod.swap).reverse
    fun a ha => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
      exact (hl b hb).symm
  exact ⟨T, draws_of_factorisation hT hA.symm harrows⟩

variable {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G} {r : ℕ} {C : Fin r → DecoratedCurve}
  {H : ℝ × ℝ ≃ₜ ℝ × ℝ}

/-- **The type D structure of a collection of decorated curves is the direct sum of those that
underlie its train tracks**, whichever train tracks are chosen, one for each component carried back
by the change of parametrisation. -/
theorem isTypeDOfCurves_iff_parallelTrack (hH : IsTorusChange H)
    (T : ∀ c, ParallelTrack (C c).rank)
    (hT : ∀ c, (T c).Draws (fun t => H.symm ((C c).curve t)) (C c).monodromy) :
    IsTypeDOfCurves N C H ↔
      N.IsHomotopyEquivalent (sumTypeD fun c => (T c).extendedTypeD.underlying) := by
  choose w hw hγ hs using fun c => (T c).exists_isReducedWord
  have hw' : ∀ c, IsReducedWord (w c) ∧
      IsFreelyHomotopic (fun t => H.symm ((C c).curve t)) (wordCurve (w c)) := fun c =>
    ⟨hw c, isFreelyHomotopic_trans (hT c).1 (hγ c)⟩
  have h : (sumTypeD fun c => (T c).extendedTypeD.underlying).IsHomotopyEquivalent
      (sumTypeD fun c => wordPiece (hw c) (C c).monodromy) := isHomotopyEquivalent_sumTypeD fun c =>
    (T c).isHomotopyEquivalent_wordPiece (hw c) (hs c) (hT c).2
  exact ⟨fun hN => isHomotopyEquivalent_of_isTypeDOfCurves hN
      ⟨hH, _, w, _, hw', fun _ => rfl, rfl, h⟩,
    fun hN => ⟨hH, _, w, _, hw', fun _ => rfl, rfl,
      CurveExistence.isHomotopyEquivalent_trans hN h⟩⟩

/-- **The type D structures of a collection of decorated curves are those of its train tracks**,
which exist as soon as the collection has a type D structure. -/
theorem isTypeDOfCurves_iff_exists_parallelTrack : IsTypeDOfCurves N C H ↔
    IsTorusChange H ∧ ∃ T : ∀ c, ParallelTrack (C c).rank,
      (∀ c, (T c).Draws (fun t => H.symm ((C c).curve t)) (C c).monodromy) ∧
        N.IsHomotopyEquivalent (sumTypeD fun c => (T c).extendedTypeD.underlying) := by
  refine ⟨fun hN => ?_, fun ⟨hH, T, hT, hN⟩ => (isTypeDOfCurves_iff_parallelTrack hH T hT).2 hN⟩
  obtain ⟨hH, k, w, -, hw, -⟩ := id hN
  choose T hT using fun c => ParallelTrack.exists_draws
    (isClosedCurve_of_isFreelyHomotopic (hw c).2).1 (fun x hx => holonomy_wordCurve_ne_one (hw c).1
      ((isNullHomotopic_iff (isClosedCurve_wordCurve (w c))).1
        ⟨x, isFreelyHomotopic_trans (isFreelyHomotopic_symm (hw c).2) hx⟩)) (C c).monodromy
  exact ⟨hH, T, hT, (isTypeDOfCurves_iff_parallelTrack hH T hT).1 hN⟩

/-- **The type D structure of one decorated curve** is the one that underlies its train track. -/
theorem DecoratedCurve.isTypeDOfCurves_parallelTrack {c : DecoratedCurve} {T : ParallelTrack c.rank}
    (hT : T.Draws c.curve c.monodromy) : IsTypeDOfCurves T.extendedTypeD.underlying
      (fun _ : Fin 1 => c) (Homeomorph.refl (ℝ × ℝ)) := by
  refine (isTypeDOfCurves_iff_parallelTrack (C := fun _ : Fin 1 => c)
    (H := Homeomorph.refl (ℝ × ℝ)) ⟨rfl, 1, 0, 0, 1, by simp, by simp⟩ (fun _ => T)
    fun _ => hT).2 ?_
  exact isHomotopyEquivalent_of_renaming (Equiv.uniqueSigma fun _ : Fin 1 => T.Crossing).symm
    (fun _ => rfl) fun x y =>
      Matrix.blockDiagonal'_apply_eq (fun _ : Fin 1 => T.extendedTypeD.underlying.δ) 0 x y

end BorderedFloer
