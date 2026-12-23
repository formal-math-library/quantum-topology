import Canon.CobordismProgram.CalabiYau
import Canon.Lemmas.CobordismProgram.CalabiYau.RingTarget
import Canon.Lemmas.HigherCat.AdjunctionNamed

/-!
# Counits in the 2-category of the free module of rank one

A triangle identity makes the counit of an adjunction invertible, so when `1` is the only unit it
is `1`.  A lift whose value on a disc with a cut circle is another element is no counit.

## Main results

* `CobordismProgram.ringTarget.value_eq_one_of_isCounitArrow`
* `CobordismProgram.ringTarget.discValue_eq_one_of_isCounitLift`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Bundle

noncomputable section

namespace CobordismProgram.ringTarget

variable {M : Type} [CommMonoid M] [Subsingleton Mˣ]

/-- A counit has the value `1`. -/
theorem value_eq_one_of_isCounitArrow (hY : IsCompleteNFoldSegal ((ringTarget M).obj (1 : ℕ)))
    {t : ((pairLevels ((ringTarget M).obj (1 : ℕ)) _⦋2⦌) _⦋0⦌) _⦋0⦌}
    {e : HoArrow (pairLevels ((ringTarget M).obj (1 : ℕ)) _⦋1⦌)}
    (h : IsCounitArrow ((ringTarget M).obj (1 : ℕ)) hY t e) : value e 0 1 = 1 := by
  obtain ⟨-, a, ω, η, ε, W, v, h, hW, -, -, hv, hqv⟩ := h
  let Y := pairLevels ((ringTarget M).obj (1 : ℕ))
  let φ : twoObjects ((ringTarget M).obj (1 : ℕ)) a ⟶ Y :=
    twoObjectsFst ((ringTarget M).obj (1 : ℕ)) a
  have h' : UnitCounitCellOf Y (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω)
      (η.map (φ.app (op ⦋1⦌))) (ε.map (φ.app (op ⦋1⦌))) :=
    (show UnitCounitCellOf (twoObjects ((ringTarget M).obj (1 : ℕ)) a) ω η ε from h).map φ
  obtain ⟨T, T', η', ε', lη, εl, ηr, rε, -, -, -, -, -, -, -, -, -, -, -,
    ⟨D, -, -, hD2, -, hD1⟩, -, -, -, z, hz, hz'⟩ := h'
  have hz0 : value z 0 1 = 1 :=
    eq_one_of_mul_right ((value_of_isComposite hz' 0 1).symm.trans (value_id _ 0 1))
  have hr : value rε 0 1 = 1 :=
    eq_one_of_mul_left ((value_of_isComposite hz 0 1).symm.trans hz0)
  have hD : value D 0 1 * value D 1 2 = 1 :=
    (value_zero_two D).symm.trans
      ((value_map_δ D 1).symm.trans ((congrArg (fun u => value u 0 1) hD1).trans hr))
  have hε : value (ε.map (φ.app (op ⦋1⦌))) 0 1 = 1 :=
    (congrArg (fun u => value u 0 1) hD2).symm.trans
      ((value_map_δ D 2).trans (eq_one_of_mul_right hD))
  have hv1 : value v 0 1 = 1 := by
    rw [value_of_isComposite hqv 0 1, value_of_isIso (hW.map _), mul_one]
    exact hε
  exact eq_one_of_mul_left ((value_of_isComposite hv 0 1).symm.trans hv1)

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- **A counit lift gives `1` on every disc with a cut circle.** -/
theorem discValue_eq_one_of_isCounitLift {hC : IsSymmetricMonoidalComplete (ringTarget M)}
    {x : (circleLifts E (ringTarget M) hC) _⦋0⦌} (h : IsCounitLift E (ringTarget M) hC x)
    (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
    (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌)
    (hcut : IsCircleCut E k T) :
    entry ((((ringTarget M).obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
      ((coherentNat.evalAt (F := (Functor.const (Ends × UnitalArrowShape)).obj
          (roundDiscs E : SSet.{0}))
        (G := unitalCellIndex ⋙ Functor.uncurry.obj (ringTarget M))
        (none, ⟨(1, none), Or.inl rfl⟩) k).app _
          ((circleLifts.family E (ringTarget M) hC).app _ x))) 0 1 0 1 = 1 := by
  obtain ⟨v, q, e, ⟨-, u, -, hu⟩, -, he, hc⟩ := h k T hcut
  have h1 := value_eq_one_of_isCounitArrow (hC.2 (1 : ℕ)) hc
  rw [value_of_isComposite he, value_of_isComposite hu] at h1
  exact (value_ofEdge _ 0 1).symm.trans (eq_one_of_mul_left (eq_one_of_mul_right h1))

end CobordismProgram.ringTarget
