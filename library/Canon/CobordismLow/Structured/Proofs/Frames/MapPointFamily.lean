import Canon.CobordismLow.Structured.Proofs.Frames.Pairing

/-!
# Families of equivariant maps on classes

An injective equivariant map of spaces of points is injective on classes, and a continuous
family of equivariant maps moves classes continuously in the class and the parameter.

## Main definitions

* `CobordismLow.mapPointFamily`: a family of equivariant maps on classes, as one map.
-/

open CategoryTheory Opposite Set Canon Canon.Bordism

namespace CobordismLow

variable {n : ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P] [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) Q]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) Q]

/-- An injective equivariant map is injective on classes. -/
theorem mapPoint_injective {c : C(P, Q)}
    (hc : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) x, c (g • x) = g • c x)
    (hinj : Function.Injective c) : Function.Injective (mapPoint (n := n) c hc) := by
  intro v w h
  induction v using Quotient.inductionOn with | _ x =>
  induction w using Quotient.inductionOn with | _ y =>
  obtain ⟨g, h₁, h₂⟩ := Quotient.exact h
  exact Quotient.sound ⟨g, hinj ((hc g _).trans h₁), h₂⟩

variable {T : Type} [TopologicalSpace T]

/-- A member of a family of maps. -/
def familyAt (L : C(T × P, Q)) (t : T) : C(P, Q) :=
  L.comp ⟨fun x ↦ (t, x), continuous_const.prodMk continuous_id⟩

/-- A continuous family of equivariant maps on classes, as one map. -/
noncomputable def mapPointFamily (L : C(T × P, Q))
    (hL : ∀ t (g : Matrix.orthogonalGroup (Fin n) ℝ) x, familyAt L t (g • x) = g • familyAt L t x) :
    C(T × (structureClassType n P).Value, (structureClassType n Q).Value) where
  toFun q := mapPoint (familyAt L q.1) (hL q.1) q.2
  continuous_toFun := by
    refine (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_class).continuous_comp_iff.1 ?_
    exact continuous_quotient_mk'.comp
      ((L.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))

end CobordismLow
