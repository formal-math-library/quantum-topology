/-
The weighted differential mod two is fixed by the framing and capping paths.
-/
import Canon.Lemmas.ContactCurves.ConormalDGA.Differential
import Canon.Lemmas.KnotContact.DualField.WeightUnique

/-!
# Independence of capping operators mod two

For a fixed Seifert field, fixed capping paths and a fixed dual field the sum over classes of discs,
with its monomials in `λ`, `μ` and `U`, depends on the capping operators and on the representatives
of the classes only through signs.

## Main results

* `ContactCurves.ConormalDGA.map_eq_of_isSumOverClasses_hasWeight`: two such sums have one
  image under an additive map that forgets signs.
-/

noncomputable section

namespace ContactCurves.ConormalDGA

open KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {N : ℝ → Space}

/-- The monomial of a class of discs does not depend on its representative, and the sums for two
families of capping operators differ in signs alone. -/
theorem map_eq_of_isSumOverClasses_hasWeight {B : Type*} [AddCommMonoid B]
    (φ : FreeAlgebra Coefficient (ReebChord K) →+ B)
    (hφ : ∀ (v : Fin 3 →₀ ℤ) (σ : ℤˣ) (x : FreeAlgebra Coefficient (ReebChord K)),
      φ ((AddMonoidAlgebra.single v (σ : ℤ) : Coefficient) • x) =
        φ ((AddMonoidAlgebra.single v (1 : ℤ) : Coefficient) • x))
    {hN : IsSeifertNormal K N} {path : ∀ c : ReebChord K, CappingCoord K N c} {w : Space → Space}
    {hw : IsDualField K w} {cap cap' : ∀ c : ReebChord K, CappingOperator J c}
    {word : ConeDisc K J → FreeAlgebra Coefficient (ReebChord K)}
    (hword : ∀ D E : ConeDisc K J, D.IsSame E → word E = word D) {c : ReebChord K}
    {x x' : FreeAlgebra Coefficient (ReebChord K)}
    (h : IsSumOverClasses (fun D : ConeDisc K J => D.positive = c ∧ D.IsRigid)
      ConeDisc.IsSame (fun D σ m => D.HasSign cap σ ∧ D.HasWeight hN path hw m) word x)
    (h' : IsSumOverClasses (fun D : ConeDisc K J => D.positive = c ∧ D.IsRigid)
      ConeDisc.IsSame (fun D σ m => D.HasSign cap' σ ∧ D.HasWeight hN path hw m) word x') :
    φ x = φ x' := by
  obtain ⟨n, D, σ, m, hD, hinj, hall, rfl⟩ := h
  obtain ⟨n', D', σ', m', hD', hinj', hall', rfl⟩ := h'
  choose f hf _ using fun i => hall' (D i) (hD i).1
  choose g hg _ using fun j => hall (D' j) (hD' j).1
  let e : Fin n ≃ Fin n' := ⟨f, g,
    fun i => hinj _ _ (isSame_trans (hg (f i)) (hf i)),
    fun j => hinj' _ _ (isSame_trans (hf (g j)) (hg j))⟩
  simp only [map_sum, hφ]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [show m i = m' (e i) from
      (D i).hasWeight_eq (hD i).2.2 (ConeDisc.hasWeight_of_isSame (hf i) (hD' (f i)).2.2),
    show word (D i) = word (D' (e i)) from hword _ _ (hf i)]

end ContactCurves.ConormalDGA

end
