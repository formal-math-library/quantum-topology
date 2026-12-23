/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.BeilinsonDrinfeld

/-!
# Factorisation of Beilinson–Drinfeld Grassmannians

For a map `φ : J → I` of finite sets, the open locus `U_φ ⊆ X^J` consists of the tuples whose
coordinates over different elements of `I` are disjoint.  Over it a trivialised torsor splits into
the parts near the blocks `J_i = φ⁻¹(i)`: the part of the block `i` agrees with the given torsor
away from the other blocks and is trivialised away from the block itself.

## Main definitions

* `AlgebraicGeometry.BeilinsonDrinfeld.IsBlockSeparated`: a point lies in `U_φ`.
* `AlgebraicGeometry.BeilinsonDrinfeld.separatedGrassmannian`: `Gr_J` over `U_φ`.
* `AlgebraicGeometry.BeilinsonDrinfeld.blockProduct`: the product of the `Gr_{J_i}` over `U_φ`.
* `AlgebraicGeometry.BeilinsonDrinfeld.IsFactorisation`: an isomorphism between the two is the
  factorisation isomorphism.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace AlgebraicGeometry.BeilinsonDrinfeld

variable {k : CommRingCat.{u}} (X : Over (Spec k)) [IsSeparated X.hom] (G : Over (Spec k))
  [GrpObj G] {I J : Type u} [Finite I] [Finite J] (φ : J → I)

variable {X} in
/-- A point of `X^J` lies in the open set `U_φ`: the graphs of two coordinates over different
elements of `I` are disjoint.

See more: zhu-intro-affine-grassmannians p.44 -/
def IsBlockSeparated {T : Over (Spec k)} (x : T ⟶ power X J) : Prop :=
  ∀ j j' : J, φ j ≠ φ j' →
    Disjoint (Set.range (graph (coord x j)).left) (Set.range (graph (coord x j')).left)

variable {X} {φ} in
omit [IsSeparated X.hom] [Finite I] in
theorem IsBlockSeparated.comp {T T' : Over (Spec k)} {x : T ⟶ power X J}
    (h : IsBlockSeparated φ x) (f : T' ⟶ T) : IsBlockSeparated φ (f ≫ x) := by
  intro j j' hne
  refine Set.disjoint_left.2 fun z hz hz' => ?_
  have key : ∀ l, z ∈ Set.range (graph (coord (f ≫ x) l)).left →
      (X ◁ f).left z ∈ Set.range (graph (coord x l)).left := by
    rintro l ⟨t, rfl⟩
    refine ⟨f.left t, ?_⟩
    rw [coord_comp]
    exact (congrArg (fun g => g.left t) (graph_comp_whiskerLeft f (coord x l))).symm
  exact Set.disjoint_left.1 (h j j' hne) (key j hz) (key j' hz')

variable {X} in
/-- The restriction of a point of `X^J` to the block of `i`. -/
def blockCoords {T : Over (Spec k)} (x : T ⟶ power X J) (i : I) :
    T ⟶ power X {j // φ j = i} :=
  x ≫ powerMap X Subtype.val

variable {X} in
/-- The point of `X^J` put together from points `x i` of the powers `X^{J_i}` of the blocks
`J_i = φ⁻¹(i)`: its coordinate `j` is that of `x (φ j)`. This identifies `∏ X^{J_i}` with `X^J`.

See more: zhu-intro-affine-grassmannians p.44 -/
def joinBlocks {T : Over (Spec k)} (x : ∀ i, T ⟶ power X {j // φ j = i}) : T ⟶ power X J :=
  tuple fun j => coord (x (φ j)) ⟨j, rfl⟩

omit [IsSeparated X.hom] [Finite I] in
theorem joinBlocks_comp {T T' : Over (Spec k)} (f : T' ⟶ T)
    (x : ∀ i, T ⟶ power X {j // φ j = i}) :
    joinBlocks φ (fun i => f ≫ x i) = f ≫ joinBlocks φ x :=
  power_hom_ext fun j => by simp [joinBlocks]

variable {X φ} in
omit [IsSeparated X.hom] [Finite I] in
theorem IsBlockSeparated.joinBlocks_comp {T T' : Over (Spec k)}
    {x : ∀ i, T ⟶ power X {j // φ j = i}} (h : IsBlockSeparated φ (joinBlocks φ x))
    (f : T' ⟶ T) : IsBlockSeparated φ (joinBlocks φ fun i => f ≫ x i) :=
  (BeilinsonDrinfeld.joinBlocks_comp X φ f x).symm ▸ h.comp f

/-- The restriction `Gr_J |_{U_φ}` of the Beilinson–Drinfeld Grassmannian to the locus where the
blocks are disjoint.

See more: zhu-intro-affine-grassmannians p.44 -/
def separatedGrassmannian : CommAlgCat.{u} k ⥤ Type (u + 1) where
  obj R := {a : Point X G J ((algSpec k).rightOp.obj R).unop // IsBlockSeparated φ a.x}
  map f := ↾fun a => ⟨a.1.map ((algSpec k).rightOp.map f).unop, a.2.comp _⟩
  map_id R := by
    ext a
    exact (grassmannian X G J).map_id_apply R a.1
  map_comp f g := by
    ext a
    exact (grassmannian X G J).map_comp_apply f g a.1

/-- The restriction to `U_φ` of the product over `k` of the Grassmannians of the blocks
`J_i = φ⁻¹(i)`: families of points of the `Gr_{J_i}` whose coordinates, put together, lie in
`U_φ`.

See more: zhu-intro-affine-grassmannians p.44 -/
def blockProduct : CommAlgCat.{u} k ⥤ Type (u + 1) where
  obj R := {b : ∀ i, Point X G {j // φ j = i} ((algSpec k).rightOp.obj R).unop //
    IsBlockSeparated φ (joinBlocks φ fun i => (b i).x)}
  map {R S} f := ↾fun b => ⟨fun i => (b.1 i).map ((algSpec k).rightOp.map f).unop,
    IsBlockSeparated.joinBlocks_comp b.2 _⟩
  map_id R := by
    ext b i
    exact (grassmannian X G _).map_id_apply R (b.1 i)
  map_comp f g := by
    ext b i
    exact (grassmannian X G _).map_comp_apply f g (b.1 i)

variable {X G} in
/-- The point `b` of `Gr_{J_i}` is the part of the point `a` of `Gr_J` near the block of `i`: it
has the coordinates of the block, and on the open complement `V` of the graphs of the other
coordinates the two torsors are isomorphic compatibly with their trivialisations on the
complement of all graphs.  As `b` is trivialised away from its own block, this describes `b` as
glued from the torsor of `a` near the block and the trivial torsor elsewhere.

See more: zhu-intro-affine-grassmannians p.44 -/
def IsBlockPart (i : I) {T : Over (Spec k)} (a : Point X G J T)
    (b : Point X G {j // φ j = i} T) : Prop :=
  ∃ hx : b.x = blockCoords φ a.x i,
    let V := offGraphs (a.x ≫ powerMap X (Subtype.val : {j // φ j ≠ i} → J))
    a.cls.pullbackOpen (openInclusion V)
        (le_rfl : V.ι ⁻¹ᵁ offGraphs a.x ≤ V.ι ⁻¹ᵁ offGraphs a.x) =
      b.cls.pullbackOpen (openInclusion V) (V.ι.preimage_mono
        (hx ▸ offGraphs_le_powerMap Subtype.val a.x : offGraphs a.x ≤ offGraphs b.x))

variable {X G φ} in
/-- An isomorphism of `Gr_J |_{U_φ}` with the product of the `Gr_{J_i}` over `U_φ` is the
**factorisation isomorphism** `c_φ` if it sends every point to the family of its parts near the
blocks, that is, if it is given by gluing torsors modified near the separate blocks.

See more: zhu-intro-affine-grassmannians p.44
Convention: the gluing is expressed by what it does on the complement of the other blocks, which determines each glued torsor together with its trivialisation away from its block. -/
def IsFactorisation (c : separatedGrassmannian X G φ ≅ blockProduct X G φ) : Prop :=
  ∀ (R : CommAlgCat.{u} k) (a : (separatedGrassmannian X G φ).obj R) (i : I),
    IsBlockPart φ i a.1 ((c.hom.app R a).1 i)

end AlgebraicGeometry.BeilinsonDrinfeld
