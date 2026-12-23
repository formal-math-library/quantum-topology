/-
Lemmas only: a cube of circle algebras over two elements as the reduced Khovanov complex.
-/
import Canon.Khovanov.Reduced
import Canon.Lemmas.FloerApplications.CharTwoKhovanov.EdgeElement
import Canon.Lemmas.Khovanov.Incidence

/-!
# Cubes of circle algebras over the field with two elements

Let polynomials `z s c` in the arcs of a diagram code `D` act along the edges of the cube between
the algebras of the circles, with Khovanov's degrees.  Over a field every one of them is a scalar
times the merge or the split, and over the field with two elements, when none of them is zero on
homology, the cube is the reduced Khovanov complex with no change of basis and no hypothesis on
the squares.

## Main declarations

* `FarFloer.CharTwoKhovanov.labelChain`: families of polynomials as chains of the reduced complex.
* `FarFloer.CharTwoKhovanov.labelChain_eq_zero_iff`: its kernel.
* `FarFloer.CharTwoKhovanov.labelChain_edges`: it carries the edges to the reduced differential.
-/

open MvPolynomial Function KhovanovB Diagram Dowlin

namespace FarFloer.CharTwoKhovanov

variable {K : Type} [Field K] {D : PD}

/-- The chain of the reduced complex given by a polynomial in the arcs at every state: the
coefficients of the square-free monomials of the labels. -/
noncomputable def labelChain (pt : D.Edge) :
    (D.State → MvPolynomial D.Edge K) →ₗ[K] (ReducedState D pt → K) where
  toFun r x := coeff (labelExp x.1.label) (rename (D.circleOf x.1.state) (r x.1.state))
  map_add' r r' := funext fun x => by simp
  map_smul' a r := funext fun x => by simp

/-- The kernel of `labelChain`: at every state, the squares and the marked circle. -/
theorem labelChain_eq_zero_iff (pt : D.Edge) (r : D.State → MvPolynomial D.Edge K) :
    labelChain pt r = 0 ↔ ∀ s, rename (D.circleOf s) (r s) ∈
      squareIdeal K (D.Circle s) ⊔ Ideal.span {X (D.circleOf s pt)} := by
  refine ⟨fun h s => (mem_sup_span_X_iff _ _).2 fun ℓ hℓ => ?_, fun h => funext fun x => ?_⟩
  · exact congrFun h ⟨⟨s, ℓ⟩, hℓ⟩
  · exact (mem_sup_span_X_iff _ _).1 (h x.1.state) x.1.label x.2

/-- The two ends of every edge of the cube differ by a merge or a split at the crossing. -/
theorem mergeOrSplit (s : D.State) (c : D.Crossing) (hs : s c = false) :
    CubeCommutes.MergeOrSplit (D.circleOf s) (D.circleOf (update s c true)) (D.edgeOf (c, 0))
      (D.edgeOf (c, 2)) :=
  CubeCommutes.mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) (fun s c hs => D.isPlanar.circleOf_merge_or_split s c hs)
    s _ c hs rfl

/-- **A cube of circle algebras over two elements is the reduced Khovanov complex.** -/
theorem labelChain_edges (z : D.State → D.Crossing → MvPolynomial D.Edge (ZMod 2))
    (hhom : ∀ s c, s c = false → (rename (D.circleOf (update s c true)) (z s c)).IsHomogeneous
      (if D.circleOf s (D.edgeOf (c, 0)) = D.circleOf s (D.edgeOf (c, 2)) then 1 else 0))
    (hwd : ∀ s c, s c = false → ∀ r : MvPolynomial D.Edge (ZMod 2),
      rename (D.circleOf s) r ∈ squareIdeal (ZMod 2) (D.Circle s) →
        rename (D.circleOf (update s c true)) (r * z s c) ∈
          squareIdeal (ZMod 2) (D.Circle (update s c true)))
    (hne : ∀ s c, s c = false →
      rename (D.circleOf (update s c true)) (z s c) ∉
        squareIdeal (ZMod 2) (D.Circle (update s c true)))
    (pt : D.Edge) (r : D.State → MvPolynomial D.Edge (ZMod 2)) :
    labelChain pt
        (fun t => ∑ c, if t c = true then r (update t c false) * z (update t c false) c else 0) =
      reducedDifferential (ZMod 2) D pt (labelChain pt r) := by
  classical
  refine funext fun y => ?_
  have key : ∀ (s t : D.State) (c : D.Crossing), s c = false → update s c true = t →
      ∀ ℓ' : D.Circle t → Bool, ℓ' (D.circleOf t pt) = false →
      coeff (labelExp ℓ') (rename (D.circleOf t) (r s * z s c)) =
        ∑ ℓ : {ℓ : D.Circle s → Bool // ℓ (D.circleOf s pt) = false},
          coeff (labelExp ℓ.1) (rename (D.circleOf s) (r s)) *
            ((CubeCommutes.edgeSign s c * CubeCommutes.edgeCoeff (D.circleOf s) (D.circleOf t)
              (D.edgeOf (c, 0)) (D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
              ℓ.1 ℓ' : ℤ) : ZMod 2) := by
    intro s t c hc ht ℓ' hℓ'
    subst ht
    have hz := rename_eq_edgeFactor (mergeOrSplit s c hc) (hhom s c hc) (hwd s c hc) (hne s c hc)
    rw [coeff_rename_mul (mergeOrSplit s c hc) (D.circleOf_surjective s)
      (D.circleOf_surjective _) (a := 1) (by rw [one_smul]; exact hz) (hwd s c hc) pt (r s) hℓ',
      one_mul]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hone : ((CubeCommutes.edgeSign s c : ℤ) : ZMod 2) = 1 := by
      rw [CubeCommutes.edgeSign, Int.cast_pow, Int.cast_neg, Int.cast_one,
        show (-1 : ZMod 2) = 1 by decide, one_pow]
    rw [Int.cast_mul, hone, one_mul]
  obtain ⟨⟨t, ℓ'⟩, hℓ'⟩ := y
  let e : (Σ s : D.State, {ℓ : D.Circle s → Bool // ℓ (D.circleOf s pt) = false}) ≃
      ReducedState D pt :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun x => ⟨x.1.state, x.1.label, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  show coeff (labelExp ℓ') (rename (D.circleOf t)
      (∑ c, if t c = true then r (update t c false) * z (update t c false) c else 0)) =
    ∑ x, labelChain pt r x * (incidence D x.1 ⟨t, ℓ'⟩ : ZMod 2)
  simp only [incidence_eq_planarCube D.isPlanar, PlanarCube.incidence,
    CubeCommutes.cubeIncidence_eq, Int.cast_sum, Finset.mul_sum, map_sum, coeff_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← e.sum_comp, Fintype.sum_sigma]
  by_cases hc : t c = true
  · have hback : update (update t c false) c true = t := by
      rw [update_idem, ← hc, update_eq_self]
    rw [if_pos hc, key _ t c (update_self ..) hback ℓ' hℓ',
      Fintype.sum_eq_single (update t c false)]
    · refine Finset.sum_congr rfl fun ℓ _ => ?_
      show _ = labelChain pt r (e ⟨_, ℓ⟩) * _
      rw [CubeCommutes.edgeEntry, if_pos ⟨update_self .., hback.symm⟩]
      rfl
    · intro s hs
      refine Finset.sum_eq_zero fun ℓ _ => ?_
      rw [CubeCommutes.edgeEntry, if_neg, mul_zero, Int.cast_zero, mul_zero]
      rintro ⟨h1, h2⟩
      refine hs ?_
      change t = update s c true at h2
      rw [h2, update_idem, ← h1]
      exact (update_eq_self c s).symm
  · rw [if_neg hc, map_zero, coeff_zero]
    refine (Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun ℓ _ => ?_).symm
    rw [CubeCommutes.edgeEntry, if_neg, mul_zero, Int.cast_zero, mul_zero]
    rintro ⟨-, h2⟩
    change t = update s c true at h2
    exact hc (by rw [h2, update_self])

end FarFloer.CharTwoKhovanov
