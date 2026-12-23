/-
The 2-morphisms given by product 4-manifolds.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.ZeroUnique
import Canon.Lemmas.Manifold.SignatureDeform

/-!
# Products with a segment have signature weight zero

In the componentwise-signature bordism bicategory the identities, the associators and the unitors
are bordisms whose bounding 4-manifold is the product of a segment and the bounding 3-manifold of
the source.  Such a product has signature zero, and this distinguishes its 2-morphism from all
others over the same bordism.

## Main results

* `BordismB.Bounding.hasZeroSignature_of_homotopy`: a bounding 4-manifold that can be deformed into
  its boundary has signature zero.
* `BordismB.CSig.TwoClass.mk_eq_iff_of_homeomorph_prod`: the 2-morphism of a bordism with a product
  4-manifold.
-/

open scoped Manifold ContDiff
open Set Module

namespace BordismB

/-- A bounding 4-manifold that can be deformed into its boundary has signature zero on every
component: a deformation keeps each component. -/
theorem Bounding.hasZeroSignature_of_homotopy {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {P : Type}
    [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] {o : Manifold.Orientation I P}
    (W : Bounding I P o) (hE : finrank ℝ E = 3) {r : C(W.carrier, W.carrier)}
    (hr : ∀ x, r x ∈ ((𝓡∂ 1).prod I).boundary W.carrier) (F : (ContinuousMap.id _).Homotopy r) :
    W.HasZeroSignature := by
  intro U hU
  obtain ⟨s, hs⟩ := W.exists_isSignature_restrictOpens hE U hU
  have hF (x : U) : ∀ t : unitInterval, F (t, x.1) ∈ U :=
    eq_univ_iff_forall.1 (IsClopen.eq_univ (s := {t : unitInterval | F (t, x.1) ∈ U})
      (IsClopen.preimage ⟨hU, U.isOpen⟩ (by fun_prop)) ⟨0, by simp⟩)
  have h1 (x : W.carrier) : F (1, x) ∈ ((𝓡∂ 1).prod I).boundary W.carrier := by
    rw [F.apply_one]
    exact hr x
  have h0 := hs.eq_zero_of_homotopy ⟨fun x => ⟨F (1, x.1), hF x 1⟩, by fun_prop⟩ (fun x => by
      rw [ModelWithCorners.boundary_open]
      exact h1 x.1)
    { toFun := fun p => ⟨F (p.1, p.2.1), hF p.2 p.1⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x => Subtype.ext (F.apply_zero x.1)
      map_one_left := fun x => rfl }
  exact h0 ▸ hs

namespace CSig

variable {A B : Obj} {f g : Hom A B}

/-- **Signature zero names the products.**  Let `x` be a bordism whose bounding 4-manifold is the
product of the segment and the bounding 3-manifold of its source, which lies at the bottom.  Then
`x` represents the 2-morphism `c` exactly when `c` has signature weight zero and lies over the class
of `x` without its bounding 4-manifold. -/
theorem TwoClass.mk_eq_iff_of_homeomorph_prod (x : TwoHom f g)
    (e : Icc (0 : ℝ) 1 × f.bounding.carrier ≃ₜ x.bounding.carrier)
    (he : ∀ w, e (0, w) = x.boundaryIncl (x.inclSource w)) {c : TwoClass f g} :
    mk x = c ↔ TwoBordism.Class.mk x.bordism = c.bordismClass ∧ c.HasZeroSignature := by
  have hx : (mk x).HasZeroSignature := ⟨x, rfl, x.bounding.hasZeroSignature_of_homotopy (by simp)
    (r := ⟨fun p => e (0, (e.symm p).2), by fun_prop⟩) (fun p => by
      rw [x.bounding.boundary_eq]
      exact ⟨_, by simp [Manifold.halfLineMk], (he _).symm⟩)
    { toFun := fun p => e (unitInterval.symm p.1 * (e.symm p.2).1, (e.symm p.2).2)
      continuous_toFun := by fun_prop
      map_zero_left := fun p => by simp
      map_one_left := fun p => by simp }⟩
  refine ⟨fun h => h ▸ ⟨rfl, hx⟩, fun h => ?_⟩
  exact (existsUnique_hasZeroSignature f g _).unique ⟨h.1, hx⟩ ⟨rfl, h.2⟩

end CSig

end BordismB
