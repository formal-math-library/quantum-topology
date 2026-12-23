/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.LoopQuotientSheaf
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The twisted product `Gr ×̃ Gr` as a quotient

The twisted product `LG ×^{L⁺G} Gr` is the quotient of the pairs `(g, x)` of a loop and a coset by
the arcs, `(g h, x) ~ (g, h x)`.  The quotient is first formed over each algebra and then
sheafified for the fppf topology.

## Main definitions

* `AlgebraicGeometry.twistedCosetFunctor`: the quotient over each algebra.
* `AlgebraicGeometry.twistedSquareSheaf`, `AlgebraicGeometry.twistedSquare`: `Gr ×̃ Gr`.
-/

noncomputable section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

variable (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- Two pairs of a loop and a coset give the same point of the twisted product: an arc `h` carries
the one to the other, `(g h, x) ~ (g, h x)`. -/
def TwistedRel (R : CommAlgCat.{u} k)
    (p q : LoopGroup k H R × AffineGrassmannian k H R) : Prop :=
  ∃ h : ArcGroup k H R, p.1 = q.1 * ArcGroup.toLoopGroup k H R h ∧
    q.2 = ArcGroup.toLoopGroup k H R h • p.2

theorem equivalence_twistedRel (R : CommAlgCat.{u} k) : Equivalence (TwistedRel k H R) where
  refl _ := ⟨1, by simp, by simp⟩
  symm := fun ⟨h, h₁, h₂⟩ => ⟨h⁻¹, by rw [h₁, map_inv]; group, by
    rw [h₂, map_inv, inv_smul_smul]⟩
  trans := fun ⟨h, h₁, h₂⟩ ⟨h', h₁', h₂'⟩ => ⟨h' * h,
    by rw [h₁, h₁', map_mul, mul_assoc], by rw [h₂', h₂, map_mul, mul_smul]⟩

/-- The setoid of `TwistedRel`. -/
def twistedSetoid (R : CommAlgCat.{u} k) :
    Setoid (LoopGroup k H R × AffineGrassmannian k H R) :=
  ⟨TwistedRel k H R, equivalence_twistedRel k H R⟩

theorem loopCosetFunctor_map_smul {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (g : LoopGroup k H R)
    (x : AffineGrassmannian k H R) :
    (loopCosetFunctor k H).map φ (g • x) =
      (HSMul.hSMul (α := LoopGroup k H S) (β := AffineGrassmannian k H S)
        ((loopGroupPresheaf k H).map φ g) ((loopCosetFunctor k H).map φ x) :
          AffineGrassmannian k H S) := by
  induction x using QuotientGroup.induction_on with
  | H a => exact congrArg (QuotientGroup.mk) (map_mul ((loopGroupPresheaf k H).map φ).hom g a)

theorem loopGroupFunctor_map_toLoopGroup {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (h : ArcGroup k H R) :
    (loopGroupPresheaf k H).map φ (ArcGroup.toLoopGroup k H R h) =
      ArcGroup.toLoopGroup k H S ((arcGroupFunctor k H).map φ h) :=
  (congrArg (fun f => f.hom h) ((arcGroupToLoopGroup k H).naturality φ)).symm

theorem TwistedRel.map {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    {p q : LoopGroup k H R × AffineGrassmannian k H R} (hpq : TwistedRel k H R p q) :
    TwistedRel k H S ((loopGroupPresheaf k H).map φ p.1, (loopCosetFunctor k H).map φ p.2)
      ((loopGroupPresheaf k H).map φ q.1, (loopCosetFunctor k H).map φ q.2) := by
  obtain ⟨h, h₁, h₂⟩ := hpq
  refine ⟨(arcGroupFunctor k H).map φ h, ?_, ?_⟩
  · rw [h₁, ← loopGroupFunctor_map_toLoopGroup]
    exact map_mul ((loopGroupPresheaf k H).map φ).hom _ _
  · rw [h₂, ← loopGroupFunctor_map_toLoopGroup]
    exact loopCosetFunctor_map_smul k H φ _ _

/-- The **quotient prestack** of the pairs of a loop and a coset by the arc group: over each algebra
`R` the set `LG(R) ×^{L⁺G(R)} (LG(R)/L⁺G(R))`, an arc `h` acting by `(g, x) ↦ (g h⁻¹, h x)`.  It is
the building block of the twisted product, which is the sheaf `twistedSquareSheaf` associated with
it.  The group `G = Spec H` is any affine group scheme over any commutative ring `k`, where the
source has a reductive group over an algebraically closed field.

See more: ben-zvi-sakellaridis-venkatesh-relative p.152, ben-zvi-sakellaridis-venkatesh-relative p.46
Convention: the quotient is formed over each algebra and not sheafified; the arcs act freely, so its values are sets in place of groupoids. -/
def twistedCosetFunctor : CommAlgCat.{u} k ⥤ Type u where
  obj R := Quotient (twistedSetoid k H R)
  map {R S} φ := TypeCat.ofHom (Quotient.map
    (fun p => ((loopGroupPresheaf k H).map φ p.1, (loopCosetFunctor k H).map φ p.2))
    fun _ _ h => h.map k H φ)
  map_id R := ConcreteCategory.hom_ext _ _ fun a => by
    induction a using Quotient.inductionOn with
    | h p => exact congrArg (Quotient.mk _) (Prod.ext (by simp; rfl) (by simp; rfl))
  map_comp f f' := ConcreteCategory.hom_ext _ _ fun a => by
    induction a using Quotient.inductionOn with
    | h p => exact congrArg (Quotient.mk _) (Prod.ext (by simp; rfl) (by simp; rfl))

/-- The **twisted product** `Gr ×̃ Gr = LG ×^{L⁺G} Gr` as a sheaf on affine schemes over `k`: the
fppf sheaf associated with the pairs of a loop and a coset modulo the arc group.  The group is
constant, `G = Spec H` over `k`, where the first source also has smooth group schemes over `k⟦t⟧`
that do not come from `k`; it need not be smooth, and `k` may be any commutative ring, where the
source has a field.  For a smooth group it is a sheaf for the fpqc topology too
(`AlgebraicGeometry.isSheaf_affineFpqcTopology_twistedSquareSheaf`), so it is the fpqc quotient.

See more: zhu-intro-affine-grassmannians p.14, zhu-intro-affine-grassmannians p.6, ben-zvi-sakellaridis-venkatesh-relative p.152
Convention: quotients are taken for the fppf topology, as on the last of these pages and for `loopQuotientSheaf`; for a smooth group, which the first source assumes, this is the quotient for the fpqc topology. -/
def twistedSquareSheaf : Sheaf (affineFppfTopology (CommRingCat.of k)) (Type (u + 1)) :=
  (presheafToSheaf _ _).obj (unopUnop _ ⋙ twistedCosetFunctor k H ⋙ uliftFunctor.{u + 1})

/-- The **twisted product** `Gr ×̃ Gr = LG ×^{L⁺G} Gr`: the functor of points, on commutative
`k`-algebras, of the sheaf of pairs of a loop and a coset modulo the arc group.  As for the sheaf,
`G` is a constant group, smooth or not, over any commutative ring `k`; the source has smooth group
schemes over `k⟦t⟧` for a field `k`.

See more: zhu-intro-affine-grassmannians p.14, zhu-intro-affine-grassmannians p.5
Convention: quotients are taken for the fppf topology, as for `loopQuotientSheaf`; a sheaf on affine schemes over `k` is read as a covariant functor on algebras in the universe of `k`. -/
abbrev twistedSquare : CommAlgCat.{u} k ⥤ Type (u + 1) :=
  opOp _ ⋙ (twistedSquareSheaf k H).obj

/-- The point `[g, x L⁺G]` of the twisted product given by two loops. -/
def twistedSquarePoint (R : CommAlgCat.{u} k) (g x : LoopGroup k H R) :
    (twistedSquare k H).obj R :=
  (toSheafify (affineFppfTopology (CommRingCat.of k))
    (unopUnop _ ⋙ twistedCosetFunctor k H ⋙ uliftFunctor.{u + 1})).app (op (op R))
      (ULift.up (Quotient.mk (twistedSetoid k H R) (g, AffineGrassmannian.ofLoop k H R x)))

end AlgebraicGeometry
