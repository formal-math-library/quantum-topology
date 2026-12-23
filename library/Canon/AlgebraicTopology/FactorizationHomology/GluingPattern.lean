import Canon.RingTheory.HopfAlgebra.BraidedDual
import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendCrossing
import Canon.Surface.GluingPattern
import Canon.CategoryTheory.Monoidal.Module.TwistedBimodule
import Canon.AlgebraicTopology.FactorizationHomology.Marked
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Gluing patterns and their algebras

A gluing pattern of rank `n` presents a punctured surface as a disc with `n` handles
(Ben-Zvi, Brochier and Jordan, *Integrating quantum groups over surfaces*, Section 5).  For a
braided category with coend algebra `F_A`, a gluing pattern `P` gives a multiplication on
`F_A^{⊗n}`, in which two factors cross by the linked crossing, the nested crossing or the
braiding, according to the position of their handles.

## Main definitions

* `GluingPattern n`: the gluing patterns of rank `n`; `GluingPattern.null`, `GluingPattern.sum`,
  `GluingPattern.annulus`, `GluingPattern.puncturedTorus` and `GluingPattern.ofGenus` are the
  patterns of the disc, of a disjoint union, of the annulus, of the punctured torus and of the
  surfaces of genus `g`.
* `GluingPattern.OneVertexCiliatedGraph`, `GluingPattern.toCiliatedGraph`: a gluing pattern as a
  ciliated fat graph with one vertex.
* `GluingPattern.tensorPowUnit`, `GluingPattern.algebraMul`: the unit and the multiplication of
  the algebra `a_P` of a gluing pattern on `F_A^{⊗n}`.
* `CoiledGluingPattern n`: a gluing pattern with an integer on each handle, and
  `CoiledGluingPattern.algebraMul`, its multiplication on `F_A^{⊗n}`.
-/
noncomputable section

open CategoryTheory MonoidalCategory

/-- The gluing patterns of rank `n`, `Surface.GluingPattern n`, under their name in this file:
the combinatorial presentations of a punctured surface as a disc with `n` handles.

Convention: a pattern is the combinatorial datum alone, the bijection of `Surface.GluingPattern n`; the punctured surface is not an argument: it is determined by the pattern, as `Σ(P)` (`GluingPattern.markedInterval P`), and `P` is a gluing pattern for `S` when `Σ(P)` is `S`. -/
abbrev GluingPattern (n : ℕ) : Type := Surface.GluingPattern n

namespace GluingPattern

variable {n m : ℕ}

/-- The bijection of a gluing pattern: the handle `H_i` (indices from `0`) has its first foot at
the boundary interval `P.foot (inl i)` and its second at `P.foot (inr i)`. -/
abbrev foot (P : GluingPattern n) : Fin n ⊕ Fin n ≃ Fin (2 * n) := P.toEquiv

@[simp]
theorem foot_mk (e : Fin n ⊕ Fin n ≃ Fin (2 * n)) (h : ∀ i, e (.inl i) < e (.inr i)) :
    foot ⟨e, h⟩ = e :=
  rfl

theorem lt (P : GluingPattern n) (i : Fin n) : P.foot (.inl i) < P.foot (.inr i) := P.lt' i

/-- The null gluing pattern, of rank `0`: the empty map.  It presents the disc. -/
def null : GluingPattern 0 := ⟨finSumFinEquiv.trans (finCongr rfl), fun i => i.elim0⟩

/-- The disjoint union `P ⊔ Q` of two gluing patterns: the handles and the feet of `P` come
first, in their order, followed by those of `Q`. -/
def sum (P : GluingPattern n) (Q : GluingPattern m) : GluingPattern (n + m) where
  toEquiv := ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
    (Equiv.sumSumSumComm _ _ _ _)).trans (((P.foot.sumCongr Q.foot).trans finSumFinEquiv).trans
      (finCongr (Nat.mul_add 2 n m).symm))
  lt' i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp only [Fin.lt_def, Equiv.trans_apply,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd]
    exacts [Fin.lt_def.mp (P.lt i), Nat.add_lt_add_left (Fin.lt_def.mp (Q.lt i)) _]

/-- The disjoint union of `k` copies of a gluing pattern. -/
def rep (P : GluingPattern m) : (k : ℕ) → GluingPattern (m * k)
  | 0 => null
  | k + 1 => (rep P k).sum P

/-- The gluing pattern of the annulus: one handle, whose feet are the two boundary intervals. -/
def annulus : GluingPattern 1 := ⟨finSumFinEquiv.trans (finCongr rfl), by decide⟩

/-- The gluing pattern of the punctured torus: two linked handles, the first with its feet at
the first and third boundary intervals, the second at the second and fourth. -/
def puncturedTorus : GluingPattern 2 where
  toEquiv := { toFun := Sum.elim ![0, 1] ![2, 3], invFun := ![.inl 0, .inl 1, .inr 0, .inr 1]
               left_inv := by intro x; revert x; decide
               right_inv := by intro x; revert x; decide }
  lt' := by decide

/-- The gluing pattern of the surface of genus `g` with `r + 1` boundary components: `g`
punctured tori followed by `r` annuli. -/
def ofGenus (g r : ℕ) : GluingPattern (2 * g + r) :=
  (puncturedTorus.rep g).sum (one_mul r ▸ annulus.rep r)

/-- The position of two handles of a gluing pattern relative to each other, without its sign:
linked, nested or unlinked. -/
inductive HandlePosition | linked | nested | unlinked deriving DecidableEq

/-- The position of the handles `H_i` and `H_j` of `P`, without its sign.  Of the two, let the
handle with feet `a < a'` be the one whose first foot comes first, and let `b < b'` be the feet
of the other: the handles are unlinked if `a' < b`, nested if `b' < a'` and linked otherwise,
when `a < b < a' < b'`.  For `i = j` the value is `linked`. -/
def handlePosition (P : GluingPattern n) (i j : Fin n) : HandlePosition :=
  let ab := if P.foot (.inl i) < P.foot (.inl j) then (i, j) else (j, i)
  if P.foot (.inr ab.1) < P.foot (.inl ab.2) then .unlinked
  else if P.foot (.inr ab.2) < P.foot (.inr ab.1) then .nested else .linked

/-- A ciliated fat graph with one vertex and `k` half-edges, given by the pairing of its
half-edges into edges: a fixed-point-free involution of `Fin k`.

Convention: the `k` half-edges at the one vertex are numbered `0, …, k - 1` in their cyclic order, starting at the cilium, so the cyclic order cut at the cilium is the order of `Fin k`; the edges are the orbits of the fixed-point-free involution `pair`. For a pattern: its `2 n` feet, paired by handles. -/
structure OneVertexCiliatedGraph (k : ℕ) where
  pair : Equiv.Perm (Fin k)
  involutive : Function.Involutive pair
  ne_self (h : Fin k) : pair h ≠ h

/-- The ciliated fat graph with one vertex of a gluing pattern: its half-edges are the `2 n`
feet, in their order, and its edges are the handles, each pairing its two feet. -/
def toCiliatedGraph (P : GluingPattern n) : OneVertexCiliatedGraph (2 * n) where
  pair := (P.foot.symm.trans (Equiv.sumComm _ _)).trans P.foot
  involutive h := by
    simp only [Equiv.trans_apply, Equiv.sumComm_apply, Equiv.symm_apply_apply, Sum.swap_swap,
      Equiv.apply_symm_apply]
  ne_self h := by
    obtain ⟨x, rfl⟩ := P.foot.surjective h
    cases x <;> simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumComm_apply,
      Sum.swap_inl, Sum.swap_inr, ne_eq, EmbeddingLike.apply_eq_iff_eq, reduceCtorEq,
      not_false_eq_true]

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The tensor power `F^{⊗k}`, bracketed to the left: `F^{⊗0} = 𝟙` and `F^{⊗(k+1)} = F^{⊗k} ⊗ F`. -/
def tensorPow (F : C) : ℕ → C
  | 0 => 𝟙_ C
  | k + 1 => tensorPow F k ⊗ F

/-- A factor of the `j`-th copy of `F` passes `F^{⊗k}` from the left to the right, crossing the
copies `0, …, k - 1` in turn, the copy `i` by `c i j`. -/
def passAcross {F : C} (c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)) (j : ℕ) :
    (k : ℕ) → F ⊗ tensorPow F k ⟶ tensorPow F k ⊗ F
  | 0 => (ρ_ F).hom ≫ (λ_ F).inv
  | k + 1 => (α_ F _ F).inv ≫ (passAcross c j k ▷ F) ≫ (α_ _ F F).hom ≫
      (tensorPow F k ◁ c k j) ≫ (α_ _ F F).inv

/-- The multiplication on `F^{⊗k}` with product `m i` on the `i`-th copy and crossings `c`: in
`(x ⊗ u) (y ⊗ v)`, with `u, v` in the last copy, `u` passes `y` by `passAcross`, then the first
`k - 1` copies are multiplied in the same way and the last by `m`. -/
def tensorPowMul {F : C} (m : ℕ → (F ⊗ F ⟶ F)) (c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)) :
    (k : ℕ) → tensorPow F k ⊗ tensorPow F k ⟶ tensorPow F k
  | 0 => (λ_ _).hom
  | k + 1 => (α_ _ F _).hom ≫ (tensorPow F k ◁ ((α_ F _ F).inv ≫ (passAcross c k k ▷ F) ≫
      (α_ _ F F).hom)) ≫ (α_ _ _ _).inv ≫ (tensorPowMul m c k ⊗ₘ m k)

/-- The unit `η ⊗ ⋯ ⊗ η : 𝟙 ⟶ F^{⊗k}` of the tensor power of an object with a unit `η`; for
`F = F_A` with its unit, this is the unit of the algebra `a_P` of a gluing pattern of rank `k`.
See more: bzbj-integrating-quantum-groups p.36
See more: bzbj-integrating-quantum-groups p.37
Convention: the passage writes the object and the product of `a_P`; the unit, implicit in the word algebra, is the `n`-fold tensor power of the unit of `F_A`. This declaration is that tensor power for any morphism `η` from the unit object; `GluingPattern.algebraUnit` applies it to the unit of `F_A`. -/
def tensorPowUnit {F : C} (η : 𝟙_ C ⟶ F) : (k : ℕ) → 𝟙_ C ⟶ tensorPow F k
  | 0 => 𝟙 _
  | k + 1 => (λ_ _).inv ≫ (tensorPowUnit η k ⊗ₘ η)

variable [BraidedCategory C]

/-- The crossing of the handles `H_i, H_j` of `P` (indices from `0`), given a linked crossing `L`
and a nested crossing `N` of `F`. Write `a < a'` for the feet of `H_i` and `b < b'` for those of
`H_j`. The crossing is `L` if `a < b < a' < b'` (positively linked) and `L⁻¹` if `b < a < b' < a'`
(negatively linked); `N` if `a < b < b' < a'` (positively nested) and `N⁻¹` if `b < a < a' < b'`
(negatively nested); the braiding of `F ⊗ F` if `a < a' < b < b'` (positively unlinked) and its
inverse if `b < b' < a < a'` (negatively unlinked). For `i = j` and out of range it is the
identity. -/
def crossing (P : GluingPattern n) {F : C} (L N : F ⊗ F ≅ F ⊗ F) (i j : ℕ) : F ⊗ F ⟶ F ⊗ F :=
  if h : i < n ∧ j < n then
    let a := P.foot (.inl ⟨i, h.1⟩)
    let a' := P.foot (.inr ⟨i, h.1⟩)
    let b := P.foot (.inl ⟨j, h.2⟩)
    let b' := P.foot (.inr ⟨j, h.2⟩)
    if a < b ∧ b < a' ∧ a' < b' then L.hom
    else if b < a ∧ a < b' ∧ b' < a' then L.inv
    else if a < b ∧ b < b' ∧ b' < a' then N.hom
    else if b < a ∧ a < a' ∧ a' < b' then N.inv
    else if a < a' ∧ a' < b ∧ b < b' then (β_ F F).hom
    else if b < b' ∧ b' < a ∧ a < a' then (β_ F F).inv
    else 𝟙 _
  else 𝟙 _

end GluingPattern

namespace CategoryTheory.BraidedCategory.CoendAlgebra

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The morphism `μ` is the multiplication of the coend algebra `F_A` twisted `k` times: on the
components `(V* ⊗ V) ⊗ (W* ⊗ W)` the pair `V* ⊗ V` crosses `W*` by the braiding, as for the
multiplication of `F_A`, and then the `k`-th power of the monodromy of `V` and `W` is applied
before the map `ι` of `V ⊗ W`. -/
def IsTwistedMul (A : CoendAlgebra C) (k : ℤ) (μ : A.X ⊗ A.X ⟶ A.X) : Prop :=
  ∀ (V W : C) [HasRightDual V] [HasRightDual W], (A.ι V ⊗ₘ A.ι W) ≫ μ =
    (α_ (Vᘁ ⊗ V) Wᘁ W).inv ≫ (β_ (Vᘁ ⊗ V) Wᘁ).hom ▷ W ≫ (α_ Wᘁ (Vᘁ ⊗ V) W).hom ≫
      Wᘁ ◁ (α_ Vᘁ V W).hom ≫ (α_ Wᘁ Vᘁ (V ⊗ W)).inv ≫
      (Wᘁ ⊗ Vᘁ) ◁ (monodromyAut C V W ^ k).hom ≫
      @CoendAlgebra.ι C _ _ _ A (V ⊗ W) hasRightDualTensor

end CategoryTheory.BraidedCategory.CoendAlgebra

namespace GluingPattern

variable {n : ℕ} {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The multiplication of the algebra `a_P` on `F_A^{⊗n}`, for the coend algebra `F_A` and a
gluing pattern `P` of rank `n`: `tensorPowMul` with the multiplication of `F_A` on every factor,
a factor of the `j`-th copy passing one of the `i`-th copy, `i < j`, by the crossing of the handles
`H_i, H_j`: the linked crossing `L`, the nested crossing `N` or the braiding `U = β`, according to
the position of the two handles, or its inverse when `P(j) < P(i)`.
See more: bzbj-integrating-quantum-groups p.36
See more: bzbj-integrating-quantum-groups p.37 -/
def algebraMul (P : GluingPattern n) (A : BraidedCategory.CoendAlgebra C)
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] :
    tensorPow A.X n ⊗ tensorPow A.X n ⟶ tensorPow A.X n :=
  tensorPowMul (fun _ => A.mul) (P.crossing A.linkedCrossing A.nestedCrossing) n

/-- The unit of the algebra `a_P`: the unit of `F_A` in every factor. -/
def algebraUnit (_ : GluingPattern n) (A : BraidedCategory.CoendAlgebra C) :
    𝟙_ C ⟶ tensorPow A.X n :=
  tensorPowUnit A.one n

end GluingPattern

/-- A coiling of rank `n`: an integer for each of the `n` handles of a gluing pattern. -/
abbrev Coiling (n : ℕ) : Type := Fin n → ℤ

/-- A coiled gluing pattern of rank `n`: a gluing pattern of rank `n` together with a coiling,
an integer for each of its handles. -/
structure CoiledGluingPattern (n : ℕ) where
  pattern : GluingPattern n
  coiling : Coiling n

namespace CoiledGluingPattern

variable {n : ℕ}

/-- The gluing pattern of the annulus with the integer `k` on its handle. -/
def annulus (k : ℤ) : CoiledGluingPattern 1 := ⟨GluingPattern.annulus, fun _ => k⟩

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The multiplication on `F_A^{⊗n}` of a coiled gluing pattern: that of its gluing pattern, with
the multiplication of the `i`-th factor twisted by the integer of the `i`-th handle, where
`tw k` is a multiplication of `F_A` twisted `k` times. -/
def algebraMul (Q : CoiledGluingPattern n) (A : BraidedCategory.CoendAlgebra C)
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] (tw : (k : ℤ) → {μ : A.X ⊗ A.X ⟶ A.X // A.IsTwistedMul k μ}) :
    GluingPattern.tensorPow A.X n ⊗ GluingPattern.tensorPow A.X n ⟶ GluingPattern.tensorPow A.X n :=
  GluingPattern.tensorPowMul (fun i => if h : i < n then (tw (Q.coiling ⟨i, h⟩)).1 else A.mul)
    (Q.pattern.crossing A.linkedCrossing A.nestedCrossing) n

end CoiledGluingPattern

namespace CategoryTheory.DualCowedge

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [LeftRigidCategory C]

/-- The morphism `τ : F ⊗ m ⟶ m ⊗ F` is the field goal transform of the object `m`, for a
cowedge `F` of the objects `X ⊗ *X`: on the component of `X` the factor `*X` crosses `m` by the
braiding and then `X` crosses `m` by the inverse braiding, so that `m` passes between the two. -/
def IsFieldGoalTransform (c : Limits.Cowedge (leftDualBifunctor C)) (m : C)
    (τ : c.pt ⊗ m ⟶ m ⊗ c.pt) : Prop :=
  ∀ X : C, (c.π X ▷ m) ≫ τ = (α_ X (ᘁX) m).hom ≫ (X ◁ (β_ (ᘁX) m).hom) ≫
    (α_ X m (ᘁX)).inv ≫ ((β_ m X).inv ▷ (ᘁX)) ≫ (α_ m X (ᘁX)).hom ≫ (m ◁ c.π X)

end CategoryTheory.DualCowedge
