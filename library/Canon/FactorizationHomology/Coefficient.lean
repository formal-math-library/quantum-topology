/-
Balanced braided monoidal categories as algebras over the oriented little disks.
-/
import Canon.FactorizationHomology.DiskCells
import Canon.PrTensor.AlgebraCells
import Canon.TensorCat.Ribbon

/-!
# The disk algebra of a balanced braided monoidal category

A `Disk₂^or`-algebra in locally presentable `k`-linear categories is a balanced braided
monoidal category: the binary product labelled by a fixed embedding of two disks in a disk is
the tensor product, and the isotopies of embeddings give the associator, the unitors, the
braiding and the balancing.  This file fixes the embeddings and the isotopies and says when a
map from the ∞-category of oriented disks to `PrTensor.PrOp k` is the algebra of a given
balanced braided monoidal category.

## Main definitions

* The standard operations of the little disks: the multiplication `Disk2Op.mulMap` (two planes
  embedded as the left and the right half-plane), the unit `Disk2Op.unitMap`, the isotopies of
  associativity `Disk2Op.assocIsotopy` and of the units `Disk2Op.unitIsotopy`, the half-turn
  `Disk2Op.braidIsotopy` and the full turn `Disk2Op.rotationIsotopy`, both counterclockwise.
* `FactorizationHomology.IsDiskAlgebraOf 𝔸 A θ`: the map `𝔸` is the algebra of `(A, θ)`.
-/

universe w u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite
open InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology

namespace Disk2Op

open IncreasingMap

/-- Vertical strips: `m` planes embedded in `n` planes, the `i`-th in the `index i`-th by
`(x, y) ↦ (a i x, y)`; strips in the same plane are kept apart by their first coordinates. -/
def strips {m n : ℕ} (index : Fin m → Fin n) (a : Fin m → IncreasingMap)
    (h : ∀ i i', i < i' → index i = index i' → ∀ x y, a i x ≠ a i' y) : PlanesEmbedding m n where
  index := index
  map i := PlaneMap.prod (a i) IncreasingMap.id
  smooth i := PlaneMap.contDiff_prod (a i).contDiff IncreasingMap.id.contDiff
  injective i := PlaneMap.injective_prod (a i).injective IncreasingMap.id.injective
  positive i p := by
    rw [PlaneMap.det_fderiv_prod (a i).differentiable IncreasingMap.id.differentiable]
    exact mul_pos ((a i).deriv_pos _) (IncreasingMap.id.deriv_pos _)
  apart i i' hii' hi p q e :=
    h i i' hii' hi (p 0) (q 0) (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e)

/-- Each of `n` planes turned by the angle `θ`, counterclockwise. -/
def turn (n : ℕ) (θ : ℝ) : PlanesEmbedding n n where
  index := id
  map _ := PlaneMap.rot θ
  smooth _ := PlaneMap.contDiff_rot θ
  injective _ := PlaneMap.injective_rot θ
  positive _ p := by rw [PlaneMap.det_fderiv_rot]; exact one_pos
  apart _ _ h hi := absurd hi h.ne

/-- The unit: the empty family embedded in the plane. -/
def unitMap : PlanesEmbedding 0 1 where
  index := Fin.elim0
  map i := i.elim0
  smooth i := i.elim0
  injective i := i.elim0
  positive i := i.elim0
  apart i := i.elim0

/-- The multiplication: the first of two planes as the left half-plane, by
`(x, y) ↦ (-exp (-x), y)`, and the second as the right half-plane, by `(x, y) ↦ (exp x, y)`. -/
def mulMap : PlanesEmbedding 2 1 :=
  strips (fun _ => 0) ![negExp, exp] fun i i' h _ x y => by
    obtain ⟨rfl, rfl⟩ := fin_two_lt h
    exact ((negExp_neg x).trans (exp_pos y)).ne

/-- The multiplication of the first two of three planes, the third being kept. -/
def mulLeftMap : PlanesEmbedding 3 2 :=
  strips ![0, 0, 1] ![negExp, exp, .id] fun i i' h hi x y => by
    rcases fin_three_lt h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ((negExp_neg x).trans (exp_pos y)).ne
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)

/-- The multiplication of the last two of three planes, the first being kept. -/
def mulRightMap : PlanesEmbedding 3 2 :=
  strips ![0, 1, 1] ![.id, negExp, exp] fun i i' h hi x y => by
    rcases fin_three_lt h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact ((negExp_neg x).trans (exp_pos y)).ne

/-- The unit on the left: one plane sent to the second of two by the identity. -/
def unitLeftMap : PlanesEmbedding 1 2 :=
  strips (fun _ => 1) (fun _ => .id) fun _ _ h _ => absurd h (by omega)

/-- The unit on the right: one plane sent to the first of two by the identity. -/
def unitRightMap : PlanesEmbedding 1 2 :=
  strips (fun _ => 0) (fun _ => .id) fun _ _ h _ => absurd h (by omega)

/-- The exchange of two planes. -/
def swapMap : PlanesEmbedding 2 2 :=
  strips ![1, 0] (fun _ => .id) fun i i' h hi => by
    obtain ⟨rfl, rfl⟩ := fin_two_lt h
    exact absurd hi (by decide)

/-- The associativity isotopy: the straight path from the embedding of three planes that
multiplies the first two first to the one that multiplies the last two first.  At the time `t`
the planes are the vertical strips to the left of `t - 1`, between `t - 1` and `t`, and to the
right of `t`. -/
def assocIsotopy (t : unitInterval) : PlanesEmbedding 3 1 :=
  strips (fun _ => 0)
    (fun i => mix t ((![negExp, exp, .id] i).comp (![negExp, exp] (![0, 0, 1] i)))
      ((![IncreasingMap.id, negExp, exp] i).comp (![negExp, exp] (![0, 1, 1] i))))
    fun i i' h _ x y => by
      have ht0 := t.2.1
      have ht1 := t.2.2
      rcases fin_three_lt h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ((mix_lt (negExp_comp_negExp_lt x) (negExp_neg x)).trans
          (lt_mix (exp_comp_negExp_gt y) (negExp_comp_exp_gt y))).ne
      · refine ((mix_lt (negExp_comp_negExp_lt x) (negExp_neg x)).trans
          (lt_of_le_of_lt ?_ (lt_mix (exp_pos y) (exp_comp_exp_gt y)))).ne
        nlinarith
      · exact ((mix_lt (exp_comp_negExp_lt x) (negExp_comp_exp_lt x)).trans
          (lt_mix (exp_pos y) (exp_comp_exp_gt y))).ne

/-- The unit isotopy towards the half-plane of `a`: the straight path from the identity of the
plane to `(x, y) ↦ (a x, y)`. -/
def unitIsotopy (a : IncreasingMap) (t : unitInterval) : PlanesEmbedding 1 1 :=
  strips (fun _ => 0) (fun _ => mix t .id a) fun _ _ h _ => absurd h (by omega)

/-- The braiding isotopy, from the multiplication to the exchange followed by the
multiplication: at the time `t` the plane is turned by `πt` and each of the two by `-πt`
before, so that the first half-plane passes below the second, counterclockwise, to the
right. -/
def braidIsotopy (t : unitInterval) : PlanesEmbedding 2 1 :=
  (turn 2 (-(Real.pi * t))).comp (mulMap.comp (turn 1 (Real.pi * t)))

/-- The rotation loop: the rotations of the plane by the angles `2πt`. -/
def rotationIsotopy (t : unitInterval) : PlanesEmbedding 1 1 :=
  turn 1 (2 * Real.pi * t)

theorem continuous_strips {m : ℕ} (a : unitInterval → Fin m → IncreasingMap) (i : Fin m)
    (ha : Continuous fun q : unitInterval × ℝ => a q.1 i q.2) :
    Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin 2) =>
      PlaneMap.prod (a q.1 i) IncreasingMap.id q.2 := by
  unfold PlaneMap.prod
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j
  · exact ha.comp (continuous_fst.prodMk
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
        continuous_snd))
  · exact (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
      continuous_snd

theorem continuous_assocIsotopy (i : Fin 3) :
    Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin 2) =>
      (assocIsotopy q.1).map i q.2 :=
  continuous_strips (fun t i => mix t ((![negExp, exp, .id] i).comp (![negExp, exp] (![0, 0, 1] i)))
    ((![IncreasingMap.id, negExp, exp] i).comp (![negExp, exp] (![0, 1, 1] i)))) i
    (continuous_mix _ _)

theorem continuous_unitIsotopy (a : IncreasingMap) (i : Fin 1) :
    Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin 2) =>
      (unitIsotopy a q.1).map i q.2 :=
  continuous_strips (fun t _ => mix t .id a) i (continuous_mix _ _)

theorem continuous_rot_comp {X : Type*} [TopologicalSpace X] {a : X → ℝ}
    {g : X → EuclideanSpace ℝ (Fin 2)} (ha : Continuous a) (hg : Continuous g) :
    Continuous fun x => PlaneMap.rot (a x) (g x) :=
  Continuous.comp (g := fun q : ℝ × EuclideanSpace ℝ (Fin 2) => PlaneMap.rot q.1 q.2)
    (f := fun x => (a x, g x)) PlaneMap.continuous_rot (ha.prodMk hg)

theorem continuous_braidIsotopy (i : Fin 2) :
    Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin 2) =>
      (braidIsotopy q.1).map i q.2 := by
  have hπ : Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin 2) => Real.pi * (q.1 : ℝ) :=
    continuous_const.mul (continuous_subtype_val.comp continuous_fst)
  exact continuous_rot_comp hπ
    ((mulMap.smooth i).continuous.comp (continuous_rot_comp hπ.neg continuous_snd))

theorem continuous_rotationIsotopy (i : Fin 1) :
    Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin 2) =>
      (rotationIsotopy q.1).map i q.2 := by
  have hπ : Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin 2) =>
      2 * Real.pi * (q.1 : ℝ) :=
    continuous_const.mul (continuous_subtype_val.comp continuous_fst)
  exact continuous_rot_comp hπ continuous_snd

/-- The 2-simplex of the multiplication of the first two of three planes, then the multiplication. -/
def mulLeftCell : (Disk2Op.{u} false false : SSet.{u + 1}) _⦋2⦌ :=
  compositeSimplex mulLeftMap mulMap

/-- The 2-simplex of the multiplication of the last two of three planes, then the multiplication. -/
def mulRightCell : (Disk2Op.{u} false false : SSet.{u + 1}) _⦋2⦌ :=
  compositeSimplex mulRightMap mulMap

/-- The 2-simplex of the associativity isotopy. -/
def assocCell : (Disk2Op.{u} false false : SSet.{u + 1}) _⦋2⦌ :=
  homotopySimplex assocIsotopy (fun _ => rfl) continuous_assocIsotopy

/-- The 2-simplex of the unit on the left, then the multiplication. -/
def unitLeftCell : (Disk2Op.{u} false false : SSet.{u + 1}) _⦋2⦌ :=
  compositeSimplex unitLeftMap mulMap

/-- The 2-simplex of the isotopy from the identity of the plane to the right half-plane. -/
def leftUnitCell : (Disk2Op.{u} false false : SSet.{u + 1}) _⦋2⦌ :=
  homotopySimplex (unitIsotopy .exp) (fun _ => rfl) (continuous_unitIsotopy .exp)

/-- The 2-simplex of the unit on the right, then the multiplication. -/
def unitRightCell : (Disk2Op.{u} false false : SSet.{u + 1}) _⦋2⦌ :=
  compositeSimplex unitRightMap mulMap

/-- The 2-simplex of the isotopy from the identity of the plane to the left half-plane. -/
def rightUnitCell : (Disk2Op.{u} false false : SSet.{u + 1}) _⦋2⦌ :=
  homotopySimplex (unitIsotopy .negExp) (fun _ => rfl) (continuous_unitIsotopy .negExp)

/-- The 2-simplex of the exchange of two planes, then the multiplication. -/
def swapMulCell : (Disk2Op.{u} false false : SSet.{u + 1}) _⦋2⦌ :=
  compositeSimplex swapMap mulMap

/-- The 2-simplex of the half-turn that exchanges the two half-planes. -/
def halfTurnCell : (Disk2Op.{u} false false : SSet.{u + 1}) _⦋2⦌ :=
  homotopySimplex braidIsotopy (fun _ => rfl) continuous_braidIsotopy

/-- The 2-simplex of the loop of rotations. -/
def fullTurnCell : (Disk2Op.{u} false false : SSet.{u + 1}) _⦋2⦌ :=
  homotopySimplex rotationIsotopy (fun _ => rfl) continuous_rotationIsotopy

/-- The ten 2-simplices of the structure of a balanced braided monoidal category, in this
order: the two iterated multiplications and their associativity, the unit on the left and its
isotopy, the unit on the right and its isotopy, the exchange and the half-turn, the full
turn.  Together with the multiplication and the unit embedding they are the standard generating
paths of the framed little discs, in the model of `Disk2Op`.

See more: standard notion (an auxiliary list: the standard isotopies of associativity, units, braiding and rotation of the framed little discs, with the composites of the standard embeddings at their ends, as 2-simplices)
Convention: associativity and the units are straight isotopies of half-planes, the braiding is the half-turn and the twist the full turn, both counterclockwise.
-/
def relationCells : Fin 10 → (Disk2Op.{u} false false : SSet.{u + 1}) _⦋2⦌ :=
  ![mulLeftCell, mulRightCell, assocCell, unitLeftCell, leftUnitCell, unitRightCell,
    rightUnitCell, swapMulCell, halfTurnCell, fullTurnCell]

end Disk2Op

end FactorizationHomology

namespace FactorizationHomology

variable {k : Type w} [CommRing k]

open PrTensor PrTensor.PrOp PrTensor.PrOp.Fam in
/-- The map `F` sends the edge `e` and the ten 2-simplices `c 0`, …, `c 9` to the structure of
the balanced braided monoidal category `(A, θ)`: `θ` is a twist, the tensor product is
cocontinuous and linear in each variable, `e` goes to the unit object and `c 9` to `θ`; the
pairs `(c 0, c 1)`, `(c 3, c 4)`, `(c 5, c 6)` and `(c 7, c 8)`, read as composites of the
tensor product, give together with `c 2` the associator, the inverses of the two unitors and
the braiding. -/
def IsBalancedBraidedImage {X : SSet.{w + 2}} (F : X ⟶ PrTensor.PrOp.{w} k)
    (A : CategoryTheory.Pr.{w, w, w+1} k) [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
    (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) (e : X _⦋1⦌) (c : Fin 10 → X _⦋2⦌) : Prop :=
  let v : Fin 10 → (PrTensor.PrOp.{w} k) _⦋2⦌ := fun i => F.app _ (c i)
  TensorCat.IsTwist θ ∧ v 9 = homotopy (twistCell A θ) ∧
  ∃ tensor : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)),
    F.app _ e = edge (unitHom A) ∧
    (∃ (h : Fam.triple A A A ⟶ Fam.single A)
      (a : h ⟶ tensorLeftHom A tensor ≫ tensorHom A tensor),
        v 0 = triangle (tensorLeftHom A tensor) (tensorHom A tensor) a ∧
          IsCompositeCell (v 1) (v 2) (tensorRightHom A tensor)
            (tensorHom A tensor) (a ≫ associatorCell A tensor)) ∧
    IsCompositeCell (v 3) (v 4) (unitLeftHom A) (tensorHom A tensor)
      (Groupoid.inv (leftUnitorCell A tensor)) ∧
    IsCompositeCell (v 5) (v 6) (unitRightHom A) (tensorHom A tensor)
      (Groupoid.inv (rightUnitorCell A tensor)) ∧
    IsCompositeCell (v 7) (v 8) (Hom.swap A A) (tensorHom A tensor)
      (braidingCell A tensor)

/-- The map `𝔸` from the ∞-category of oriented disks to the ∞-operad of locally presentable
`k`-linear categories *is the `Disk₂^or`-algebra of* the balanced braided monoidal category
`(A, θ)`: it is an algebra over the oriented disks, a symmetric monoidal functor, its value on
the plane is `A`, and it sends the standard operations of the little disks to the structure of
`A`:

* the embedding of two planes as the left and the right half-plane to the tensor product
  `(x, y) ↦ x ⊗ y`, and the embedding of the empty family to the unit object;
* the straight isotopy between the two embeddings of three planes as vertical strips, obtained
  by multiplying the first two or the last two planes first, to the associator; the straight
  isotopies from the identity of the plane to its embeddings as the right and as the left
  half-plane to the inverses of the left and of the right unitor;
* the isotopy that exchanges the two half-planes by a half-turn counterclockwise, the first
  plane passing below the second, to the braiding `β_ x y : x ⊗ y ⟶ y ⊗ x`;
* the loop of the rotations of the plane by the angles from `0` to `2π`, counterclockwise, to
  the twist `θ`.

In particular `θ` satisfies the balancing axiom and the tensor product of `A` is cocontinuous
and linear in each variable.

See more: bzbj-integrating-quantum-groups p.3 ; bzbj-quantum-character-varieties p.11 ; bzbj-quantum-character-varieties p.12
Convention: the values of `𝔸` on the standard embeddings are the tensor product functor and the unit object of `A` themselves, not functors isomorphic to them; the braiding is the half-turn counterclockwise and `θ` the full turn counterclockwise; oriented disks without boundary. -/
def IsDiskAlgebraOf (𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrTensor.PrOp.{w} k)
    (A : CategoryTheory.Pr.{w, w, w+1} k) [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
    (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) : Prop :=
  IsDiskAlgebra false false (PrTensor.PrOp.proj k) 𝔸 ∧
    IsBalancedBraidedImage 𝔸 A θ (Disk2Op.embeddingEdge Disk2Op.unitMap) Disk2Op.relationCells

end FactorizationHomology
