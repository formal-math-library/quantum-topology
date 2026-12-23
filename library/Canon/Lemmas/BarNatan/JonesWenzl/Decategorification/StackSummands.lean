/-
The summands of a complex with a diagram stacked on top.
-/
import Canon.Khovanov.JonesWenzlProjector.Stacking
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.NonzeroSummands
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.Vanishing
import Canon.Lemmas.BarNatan.JonesWenzl.StackDiagrams

/-!
# Summands of `A ⊗ P` for a diagram `A`

The summands of the product of the complex of a single smoothing with a complex bounded above
correspond to those of the complex, degree by degree, as no summand lies in a zero chain object;
the diagram of each is the stacked diagram, its circles are those of the factors and those formed
by the stacking, and its shift is unchanged.

## Main results

* `BarNatan.ShiftedDotted.id_ne_zero`: shifted smoothings are not zero objects.
* `BarNatan.exists_stack_diagram_summandEquiv`: the correspondence.
-/

open CategoryTheory

namespace BarNatan

variable {R : Type} [CommRing R]

variable {c : ComplexShape ℤ} {a b : ℕ}

/-- The complex of a single smoothing has one summand in a nonzero object, the smoothing
unshifted in degree zero. -/
theorem exists_complexSummand_diagramComplex [Nontrivial R] {k : ℕ} (O : Smoothing k) :
    ∃ s₀ : ComplexSummand (diagramComplex R c O),
      ((diagramComplex R c O).X s₀.1).X s₀.2 = ShiftedDotted.of R O 0 ∧
        (s₀.1 : ℤ) = 0 ∧ ∀ s, s = s₀ := by
  obtain ⟨⟨p, i⟩, h0, hX, huniq⟩ := diagramComplex_summands (R := R) c O
  refine ⟨⟨⟨p, not_isZero_of_summand i⟩, i⟩, hX, h0, fun s => ?_⟩
  obtain ⟨⟨q, hq⟩, j⟩ := s
  cases huniq ⟨q, j⟩
  rfl

/-- The summands of a diagram stacked on a complex correspond to those of the complex, with the
same degree and shift, the composite diagram and the circles of the stack. -/
theorem exists_stack_diagram_summandEquiv [Nontrivial R] {d : ℕ} (hc : StepsByOne c)
    (O : Smoothing (b + d)) (P : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) c)
    (hP : boundedAbove P) :
    ∃ φ : (Σ r, ((stackComplex hc (diagramComplex R c O) P
        (boundedAbove_diagramComplex R c O) hP).X r).ι) ≃ Σ p, (P.X p).ι,
      ∀ s, (φ s).1 = s.1 ∧
        (((stackComplex hc (diagramComplex R c O) P
          (boundedAbove_diagramComplex R c O) hP).X s.1).X s.2).shift =
            ((P.X (φ s).1).X (φ s).2).shift ∧
        (((stackComplex hc (diagramComplex R c O) P
          (boundedAbove_diagramComplex R c O) hP).X s.1).X s.2).smoothing.toDiagram =
            ((P.X (φ s).1).X (φ s).2).smoothing.toDiagram.comp O.toDiagram ∧
        (((stackComplex hc (diagramComplex R c O) P
          (boundedAbove_diagramComplex R c O) hP).X s.1).X s.2).smoothing.loopCount =
            O.loopCount + ((P.X (φ s).1).X (φ s).2).smoothing.loopCount +
              ((P.X (φ s).1).X (φ s).2).smoothing.toDiagram.loops O.toDiagram := by
  obtain ⟨s₀, hX, h0, huniq⟩ := exists_complexSummand_diagramComplex (R := R) (c := c) O
  let Ω := stackFamily (a := a) (diagramComplex R c O) P
  let mk : ∀ (p : ℤ) (i : (P.X p).ι), AboveIndex Ω p := fun p i =>
    ⟨Fin.cases (motive := fun i => ComplexSummand (Ω i)) s₀
      (fun j => Fin.cases (motive := fun j : Fin 1 => ComplexSummand (Ω j.succ))
        ⟨⟨p, not_isZero_of_summand i⟩, i⟩ (fun j => j.elim0) j), by
      rw [Fin.sum_univ_two]
      show (s₀.1 : ℤ) + p = p
      rw [h0, zero_add]⟩
  have hdeg : ∀ (r : ℤ) (x : AboveIndex Ω r), ((x.1 1).1 : ℤ) = r := by
    intro r x
    have h1 := x.2
    have h2 : x.1 0 = s₀ := huniq _
    rw [Fin.sum_univ_two, h2, h0, zero_add] at h1
    exact h1
  let φ : (Σ r, ((stackComplex hc (diagramComplex R c O) P
      (boundedAbove_diagramComplex R c O) hP).X r).ι) ≃ Σ p, (P.X p).ι :=
    { toFun := fun s => ⟨((s.2.1 1).1 : ℤ), (s.2.1 1).2⟩
      invFun := fun t => ⟨t.1, mk t.1 t.2⟩
      left_inv := fun s => by
        refine Sigma.subtype_ext (hdeg s.1 s.2) (funext fun i => ?_)
        fin_cases i
        · exact (huniq _).symm
        · rfl
      right_inv := fun t => rfl }
  refine ⟨φ, fun s => ⟨hdeg s.1 s.2, ?_⟩⟩
  have h2 : s.2.1 0 = s₀ := huniq _
  have hX0 : ((diagramComplex R c O).X (s.2.1 0).1).X (s.2.1 0).2 = ShiftedDotted.of R O 0 := by
    rw [h2, hX]
  obtain ⟨hd, hl⟩ := stackArcs_smoothing (a := a) (b := b) (c := d)
    (fun i => Cob3Dotl.smoothing R (((Ω i).X (s.2.1 i).1).X (s.2.1 i).2).obj.obj)
  refine ⟨?_, ?_, ?_⟩
  · show ∑ i, (((Ω i).X (s.2.1 i).1).X (s.2.1 i).2).obj.shift = _
    rw [Fin.sum_univ_two]
    show (((diagramComplex R c O).X (s.2.1 0).1).X (s.2.1 0).2).obj.shift + _ = _
    rw [hX0]
    exact zero_add _
  · refine hd.trans (congrArg (TemperleyLiebB.Diagram.comp _) ?_)
    show Smoothing.toDiagram (((diagramComplex R c O).X (s.2.1 0).1).X (s.2.1 0).2).smoothing = _
    rw [hX0]
    rfl
  · refine hl.trans ?_
    show (((diagramComplex R c O).X (s.2.1 0).1).X (s.2.1 0).2).smoothing.loopCount + _ +
      TemperleyLiebB.Diagram.loops _ (Smoothing.toDiagram
        (((diagramComplex R c O).X (s.2.1 0).1).X (s.2.1 0).2).smoothing) = _
    rw [hX0]
    rfl

end BarNatan
