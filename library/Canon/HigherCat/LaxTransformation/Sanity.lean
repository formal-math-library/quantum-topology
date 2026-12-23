import Canon.HigherCat.LaxTransformation
import Canon.HigherCat.MonoidalFun.Sanity
import Canon.Lemmas.HigherCat.LaxArrowDelooping
import Canon.Lemmas.HigherCat.LaxArrowDeloopingValue
import Canon.Lemmas.HigherCat.LaxArrowTrivial
import Canon.Lemmas.HigherCat.LaxArrowValue
import Mathlib.Algebra.Order.Monoid.Submonoid

/-!
# Tests for lax arrows and lax transformations

* The grids: `(1, 1)` is the free 2-cell, with two objects, two arrows and one 2-cell, and
  `(0, 1)` is a point; morphisms of multi-indices that agree as cells of the walking cell have
  the same map of grids.
* The orientation of the lax Gray tensor product: for an edge `x ⟶ y` tensored with an arrow the
  2-cell runs from `x ⊗ arrow` followed by the edge at the end `1` to the edge at the end `0`
  followed by `y ⊗ arrow`, as for the components of a lax transformation.
* Preordered monoids: there is a lax transformation between the theories of powers of `c₀` and
  of `c₁` exactly when `c₀ ≤ c₁`, so lax transformations point from their source to their
  target and need not be invertible.
* Two-categories: for the delooping of an ordered group, with one object and the order as
  2-morphisms, there is a lax transformation from `φ` to `ψ` exactly when there is a 2-morphism
  from `ψ a` to `φ a` for every arrow `a`; so the squares are filled in this direction, and need
  not be filled by invertible 2-morphisms.
-/

namespace HigherCat

namespace LaxTransformationSanity

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace BasedComplex

universe u

/-- The grid `(1, 1)` has two vertices, two edges and a 2-cell. -/
theorem card_pasting_one_one :
    Fintype.card ((pasting 2).obj fun _ => ⦋1⦌).cell = 5 := by decide +kernel

/-- The grid `(0, 1)` is a point. -/
theorem card_pasting_zero_one :
    Fintype.card ((pasting 2).obj fun i => if i = 0 then ⦋0⦌ else ⦋1⦌).cell = 1 := by
  decide +kernel

/-- Morphisms of multi-indices that give the same cell of the walking cell give the same map of
grids: over an object of one direction the later directions are collapsed. -/
theorem pasting_map_eq_of_cellRel {n : ℕ} {l k : Fin n → SimplexCategory} (f g : l ⟶ k)
    (h : CellRel f g) : (pasting n).map f = (pasting n).map g := by
  induction n with
  | zero => obtain ⟨i, -⟩ := h; exact i.elim0
  | succ n ih =>
    obtain ⟨i, hle, c, hc⟩ := h
    have h0 : f 0 = g 0 := hle 0 (Fin.zero_le i)
    change rowMap (f 0).toOrderHom ((pasting n).map fun j => f j.succ) =
      rowMap (g 0).toOrderHom ((pasting n).map fun j => g j.succ)
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · have hE : edgeMat (f 0).toOrderHom = 0 := by
        ext a b
        simp [edgeMat, edgeCoeff, hc, SimplexCategory.const]
      refine BasedComplex.hom_ext ?_
      simp only [rowMap, ← h0, hE, Matrix.zero_kronecker]
    · have hrel : CellRel (fun j => f j.succ) (fun j => g j.succ) :=
        ⟨i', fun j hj => hle j.succ (Fin.succ_le_succ_iff.2 hj), c, hc⟩
      rw [ih _ _ hrel, h0]

/-- The boundary of an edge tensored with an arrow: the edge at the end `0` and the arrow at the
target of the edge make up the target, the arrow at the source and the edge at the end `1` the
source. -/
theorem bdry_square :
    let A := row 1 point
    let e : A.cell := Sum.inr (0, ())
    let B := (withArrow.obj A).bdry (e, 2)
    B (e, 0) = 1 ∧ B (Sum.inl 1, 2) = 1 ∧ B (Sum.inl 0, 2) = -1 ∧ B (e, 1) = -1 := by
  decide +kernel

/-- The boundary of a boundary is zero in the free 2-cell and in its tensor product with an
arrow. -/
theorem bdry_mul_bdry :
    let A := (pasting 2).obj fun _ => ⦋1⦌
    A.bdry * A.bdry = 0 ∧ (withArrow.obj A).bdry * (withArrow.obj A).bdry = 0 := by
  decide +kernel

/-- In every dimension and for every target, the functor constant at a point has a lax
transformation to itself. -/
theorem nonempty_laxTransformation_point {n : ℕ} {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (Z : A ⟶ pointGamma n) (F : pointGamma n ⟶ C) :
    Nonempty (LaxTransformation (symmMonoidalFun.ofNatTrans (Z ≫ F))
      (symmMonoidalFun.ofNatTrans (Z ≫ F))) :=
  ⟨LaxTransformation.ofPoint Z F⟩

/-- Between functors to a preordered monoid given by the powers of `c₀` and of `c₁`, lax
transformations exist exactly when `c₀ ≤ c₁`. -/
theorem nonempty_laxTransformation_pow_iff {M : Type u} [CommMonoid M] [Preorder M]
    [MulLeftMono M] (c₀ c₁ : M) :
    Nonempty (LaxTransformation
      (symmMonoidalFun.ofNatTrans (orderedGamma.powTrans c₀))
      (symmMonoidalFun.ofNatTrans (orderedGamma.powTrans c₁))) ↔ c₀ ≤ c₁ := by
  refine ⟨fun ⟨Q⟩ => ?_, fun h => ⟨?_⟩⟩
  · have h := Q.element_le (gammaConst.ofElement 1 (op (zeroIndex 1)) (ULift.up 1))
    have e : ∀ c : M, orderedGamma.element ((symmMonoidalFun.evalObj (orderedGamma M)
        (gammaConst.ofElement 1 (op (zeroIndex 1)) (ULift.up 1))).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans (orderedGamma.powTrans c))) = c := fun c => by
      rw [MonoidalFunSanity.evalObj_ofNatTrans]
      exact (MonoidChain.ofTuple_step _ (0 : Fin 1)).trans (pow_one c)
    rwa [e, e] at h
  · simpa using orderedGamma.powTransformation (𝟙 _) h

/-- The reversed order of the integers is no lax transformation. -/
theorem not_nonempty_laxTransformation_one_zero :
    ¬ Nonempty (LaxTransformation
      (symmMonoidalFun.ofNatTrans
        (orderedGamma.powTrans.{0} (Multiplicative.ofAdd (1 : ℤ))))
      (symmMonoidalFun.ofNatTrans (orderedGamma.powTrans.{0} (Multiplicative.ofAdd (0 : ℤ))))) :=
  fun h => absurd ((nonempty_laxTransformation_pow_iff _ _).1 h) (by decide)

/-- The squares of a lax transformation are filled by 2-morphisms from the second functor to the
first: between the functors that homomorphisms `φ`, `ψ` define on the delooping of `R`, with only
identity 2-morphisms, with values in the delooping of `M`, with a 2-morphism from `a` to `b` when
`b - a` is in `Q`, there is a lax transformation exactly when there are 2-morphisms from `ψ a` to
`φ a` for all `a`. -/
theorem nonempty_laxTransformation_ofHom_iff {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    (R : AddSubmonoid N) (Q : AddSubmonoid M) (φ ψ : N →+ M) :
    Nonempty (LaxTransformation (symmMonoidalFun.ofNatTrans (orderedDelooping.ofHom R Q φ))
      (symmMonoidalFun.ofNatTrans (orderedDelooping.ofHom R Q ψ))) ↔ ∀ a ∈ R, φ a - ψ a ∈ Q := by
  refine ⟨fun ⟨Z⟩ a ha => orderedDelooping.sub_mem Z.source_eq Z.target_eq ⟨a, ha⟩,
    fun h => ⟨⟨symmMonoidalFun.ofNatTrans (orderedDelooping.toLaxArrow h), ?_, ?_⟩⟩⟩ <;>
  · rw [symmMonoidalFun.postcompObj_ofNatTrans, symmMonoidalFun.postcompObj_ofNatTrans,
      orderedDelooping.toLaxArrow_end]
    rfl

/-- On the natural numbers with values in the ordered integers, the identity has a lax
transformation to zero. -/
theorem nonempty_laxTransformation_id_zero :
    Nonempty (LaxTransformation
      (symmMonoidalFun.ofNatTrans (orderedDelooping.ofHom (AddSubmonoid.nonneg ℤ)
        (AddSubmonoid.nonneg ℤ) (AddMonoidHom.id ℤ)))
      (symmMonoidalFun.ofNatTrans (orderedDelooping.ofHom (AddSubmonoid.nonneg ℤ)
        (AddSubmonoid.nonneg ℤ) (0 : ℤ →+ ℤ)))) :=
  (nonempty_laxTransformation_ofHom_iff _ _ _ _).2 fun a ha => by simpa using ha

/-- There is none from zero to the identity. -/
theorem not_nonempty_laxTransformation_zero_id :
    ¬ Nonempty (LaxTransformation
      (symmMonoidalFun.ofNatTrans (orderedDelooping.ofHom (AddSubmonoid.nonneg ℤ)
        (AddSubmonoid.nonneg ℤ) (0 : ℤ →+ ℤ)))
      (symmMonoidalFun.ofNatTrans (orderedDelooping.ofHom (AddSubmonoid.nonneg ℤ)
        (AddSubmonoid.nonneg ℤ) (AddMonoidHom.id ℤ)))) := fun h => by
  have h' := (nonempty_laxTransformation_ofHom_iff _ _ _ _).1 h 1
    (show (0 : ℤ) ≤ 1 by decide)
  exact absurd (show (0 : ℤ) ≤ 0 - 1 from h') (by decide)

end LaxTransformationSanity

end HigherCat
