/-
The pieces of tensor products and of squares, read in the bordism bicategory.
-/
import Canon.Lemmas.BordismPresentation.Signature.Forget.SquareCells
import Canon.Lemmas.BordismPresentation.Signature.Forget.Tensorator

/-!
# Pieces of tensor products

The summands of the bordism of a tensor product keep their collars, and the comparison of a
tensor product with the disjoint union moves none of their points.  So a piece which is matched
behind a square in a bicategory of bordisms and in `BordismB.BordismBicat m` is matched alike.

## Main results

* `BordismB.MonoidalCells.sumInl_collars`, `sumInr_collars`: the summands keep the collars.
* `BordismB.MonoidalCells.exists_tensorCmp_keepsCollars`: strict comparisons of tensor products.
* `BordismB.MonoidalCells.isEmpty_hom_id_unit`: the identity of the unit has no points.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismB

namespace MonoidalCells

open TwoBordism (Class)
open Oriented Oriented.CobBicat

variable {m : ℕ} {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold m}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : MonoidalCells m M obj hom hom₂) {a a' b b' c : M.carrier}
  {X X' Y Y' : (BordismBicat m).carrier}

include K

/-- The identity of the unit has no points. -/
theorem isEmpty_hom_id_unit : IsEmpty (hom (𝟙 M.monoidal.tensorUnit.unit)).carrier := by
  obtain ⟨k, -⟩ := K.hom_id M.monoidal.tensorUnit.unit
  refine ⟨fun w => ?_⟩
  have x := (k.symm w).2
  rw [K.obj_unit] at x
  exact isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) x

/-- Points of the collars are read as points of the collars. -/
theorem bordPoint_collars (hx : obj a = X) (hy : obj b = Y) (f : a ⟶ b) :
    (∀ t x, ∃ x', K.bordPoint hx hy ((hom f).inCollar (t, x)) =
      (K.bordism hx hy f).inCollar (t, x')) ∧
    (∀ t y, ∃ y', K.bordPoint hx hy ((hom f).outCollar (t, y)) =
      (K.bordism hx hy f).outCollar (t, y')) ∧
    (∀ t x', ∃ x, (K.bordism hx hy f).inCollar (t, x') =
      K.bordPoint hx hy ((hom f).inCollar (t, x))) ∧
    (∀ t y', ∃ y, (K.bordism hx hy f).outCollar (t, y') =
      K.bordPoint hx hy ((hom f).outCollar (t, y))) ∧
    Function.Injective (K.bordPoint hx hy (f := f)) := by
  subst hx hy
  exact ⟨fun _ x => ⟨x, rfl⟩, fun _ y => ⟨y, rfl⟩, fun _ x => ⟨x, rfl⟩, fun _ y => ⟨y, rfl⟩,
    fun _ _ h => h⟩

/-- The first summand of the bordism of a tensor product keeps the collars. -/
theorem sumInl_collars (f : a ⟶ b) (g : a' ⟶ b') :
    (∀ t x, ∃ y, K.sumInl f g ((hom f).inCollar (t, x)) =
      (hom (M.monoidal.tensorHom f g)).inCollar (t, y)) ∧
    ∀ t x, ∃ y, K.sumInl f g ((hom f).outCollar (t, x)) =
      (hom (M.monoidal.tensorHom f g)).outCollar (t, y) := by
  suffices key : ∀ {X X' Y Y' : (BordismBicat m).carrier} (hx : obj a = X) (hx' : obj a' = X')
      (hy : obj b = Y) (hy' : obj b' = Y'),
      (∀ t x, ∃ y, K.sumInl f g ((hom f).inCollar (t, x)) =
        (hom (M.monoidal.tensorHom f g)).inCollar (t, y)) ∧
      ∀ t x, ∃ y, K.sumInl f g ((hom f).outCollar (t, x)) =
        (hom (M.monoidal.tensorHom f g)).outCollar (t, y) from key rfl rfl rfl rfl
  intro X X' Y Y' hx hx' hy hy'
  obtain ⟨q, -, hq, hl, -⟩ := K.exists_tensorDiffeo hx hx' hy hy' f g
  obtain ⟨-, -, hi, ho, hinj⟩ := K.bordPoint_collars (K.obj_tensor_eq hx hx')
    (K.obj_tensor_eq hy hy') (M.monoidal.tensorHom f g)
  obtain ⟨hfi, hfo, -⟩ := K.bordPoint_collars hx hy f
  refine ⟨fun t x => ?_, fun t x => ?_⟩
  · obtain ⟨x', hx'⟩ := hfi t x
    obtain ⟨y, hy⟩ := hi t (Sum.inl x')
    refine ⟨y, hinj (q.toDiffeomorph.injective ((hl _).trans ?_))⟩
    exact (congrArg Sum.inl hx').trans (((congrArg q hy).symm.trans (hq.1 _)).symm)
  · obtain ⟨x', hx'⟩ := hfo t x
    obtain ⟨y, hy⟩ := ho t (Sum.inl x')
    refine ⟨y, hinj (q.toDiffeomorph.injective ((hl _).trans ?_))⟩
    exact (congrArg Sum.inl hx').trans (((congrArg q hy).symm.trans (hq.2 _)).symm)

/-- The second summand of the bordism of a tensor product keeps the collars. -/
theorem sumInr_collars (f : a ⟶ b) (g : a' ⟶ b') :
    (∀ t x, ∃ y, K.sumInr f g ((hom g).inCollar (t, x)) =
      (hom (M.monoidal.tensorHom f g)).inCollar (t, y)) ∧
    ∀ t x, ∃ y, K.sumInr f g ((hom g).outCollar (t, x)) =
      (hom (M.monoidal.tensorHom f g)).outCollar (t, y) := by
  suffices key : ∀ {X X' Y Y' : (BordismBicat m).carrier} (hx : obj a = X) (hx' : obj a' = X')
      (hy : obj b = Y) (hy' : obj b' = Y'),
      (∀ t x, ∃ y, K.sumInr f g ((hom g).inCollar (t, x)) =
        (hom (M.monoidal.tensorHom f g)).inCollar (t, y)) ∧
      ∀ t x, ∃ y, K.sumInr f g ((hom g).outCollar (t, x)) =
        (hom (M.monoidal.tensorHom f g)).outCollar (t, y) from key rfl rfl rfl rfl
  intro X X' Y Y' hx hx' hy hy'
  obtain ⟨q, -, hq, -, hr⟩ := K.exists_tensorDiffeo hx hx' hy hy' f g
  obtain ⟨-, -, hi, ho, hinj⟩ := K.bordPoint_collars (K.obj_tensor_eq hx hx')
    (K.obj_tensor_eq hy hy') (M.monoidal.tensorHom f g)
  obtain ⟨hgi, hgo, -⟩ := K.bordPoint_collars hx' hy' g
  refine ⟨fun t x => ?_, fun t x => ?_⟩
  · obtain ⟨x', hx'⟩ := hgi t x
    obtain ⟨y, hy⟩ := hi t (Sum.inr x')
    refine ⟨y, hinj (q.toDiffeomorph.injective ((hr _).trans ?_))⟩
    exact (congrArg Sum.inr hx').trans (((congrArg q hy).symm.trans (hq.1 _)).symm)
  · obtain ⟨x', hx'⟩ := hgo t x
    obtain ⟨y, hy⟩ := ho t (Sum.inr x')
    refine ⟨y, hinj (q.toDiffeomorph.injective ((hr _).trans ?_))⟩
    exact (congrArg Sum.inr hx').trans (((congrArg q hy).symm.trans (hq.2 _)).symm)

/-- A tensor product of strict comparisons is the mapping cylinder of an isomorphism which keeps
the collars and carries summands to summands. -/
theorem exists_tensorCmp_keepsCollars {hx : obj a = X} {hx' : obj a' = X'} {hy : obj b = Y}
    {hy' : obj b' = Y'} {f : a ⟶ b} {g : a' ⟶ b'}
    {f' : BordismB (CobBicat.as X) (CobBicat.as Y)}
    {g' : BordismB (CobBicat.as X') (CobBicat.as Y')}
    {φ : CollarDiffeo (K.bordism hx hy f) f'} {χ : CollarDiffeo (K.bordism hx' hy' g) g'}
    (hφ : KeepsCollars φ) (hχ : KeepsCollars χ) {i : K.bord hx hy f ≅ f'}
    {j : K.bord hx' hy' g ≅ g'} (hi : i.hom = Class.ofDiffeo φ) (hj : j.hom = Class.ofDiffeo χ) :
    ∃ Φ : CollarDiffeo (K.bordism (K.obj_tensor_eq hx hx') (K.obj_tensor_eq hy hy')
          (M.monoidal.tensorHom f g) : BordismB ((CobBicat.as X).sum (CobBicat.as X'))
            ((CobBicat.as Y).sum (CobBicat.as Y'))) (f'.sum g'),
      (K.tensorCmp i j).hom = Class.ofDiffeo Φ ∧ KeepsCollars Φ ∧
      (∀ p, Φ (K.bordPoint _ _ (K.sumInl f g p)) = Sum.inl (φ (K.bordPoint hx hy p))) ∧
      ∀ p, Φ (K.bordPoint _ _ (K.sumInr f g p)) = Sum.inr (χ (K.bordPoint hx' hy' p)) := by
  obtain ⟨q, hqc, hq, hl, hr⟩ := K.exists_tensorDiffeo hx hx' hy hy' f g
  refine ⟨q.trans (φ.sum χ), ?_, hq.trans (hφ.sum hχ), fun p => ?_, fun p => ?_⟩
  · exact (congrArg₂ Class.vcomp hqc ((congrArg₂ Class.sum hi hj).trans
      (Class.sum_ofDiffeo φ χ))).trans (Class.vcomp_ofDiffeo _ _)
  · exact congrArg (φ.sum χ) (hl p)
  · exact congrArg (φ.sum χ) (hr p)

/-- A piece of bordisms read between other manifolds is a piece. -/
theorem isPieceMap_bordPoint (hx : obj a = X) (hy : obj b = Y) {f : a ⟶ b}
    {M₀ N₀ : ClosedOrientedManifold m} {A B : BordismB M₀ N₀} {Θ : A.carrier → B.carrier}
    {i : (K.bordism hx hy f).carrier → A.carrier} {i' : (K.bordism hx hy f).carrier → B.carrier}
    {j : (hom f).carrier → A.carrier} {j' : (hom f).carrier → B.carrier}
    (hj : ∀ p, j p = i (K.bordPoint hx hy p)) (hj' : ∀ p, j' p = i' (K.bordPoint hx hy p))
    (h : IsPieceMap Θ (K.bordism hx hy f) i i') : IsPieceMap Θ (hom f) j j' := by
  subst hx hy
  rw [show j = i from funext hj, show j' = i' from funext hj']
  exact h

omit K in
/-- Outside wider collars is outside narrower collars. -/
theorem not_mem_collar_of_le {L W : Type*} {c : EuclideanHalfSpace 1 × L → W} {ε δ : ℝ}
    (h : ε ≤ δ) {w : W} (hw : w ∉ c '' {q | q.1.1 0 < δ}) : w ∉ c '' {q | q.1.1 0 < ε} :=
  fun ⟨q, hq, e⟩ => hw ⟨q, lt_of_lt_of_le (show q.1.1 0 < ε from hq) h, e⟩

end MonoidalCells

end BordismB
