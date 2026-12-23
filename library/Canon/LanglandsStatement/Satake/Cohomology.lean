import Canon.CategoryTheory.StableSystem.Descent
import Canon.LanglandsStatement.GysinMap
import Canon.LanglandsStatement.Satake.DeterminantClass
import Canon.LanglandsStatement.Satake.SatakeCategory
import Canon.LanglandsStatement.Satake.WeightFunctor
import Canon.Lemmas.LanglandsSatake.Fibre.AmbientFundamentalClass

/-!
# Cohomology on the Satake category

The cohomology `H(A) = ⊕ₑ Hᵉ(A)` of an object of the Satake category is the colimit over the
levels `n` of the total de Rham pushforward to the point of its members, along the Gysin maps of
fundamental classes of the inclusions of the ambient varieties. It is graded by degree; its part
of weight `l` is the summand `F_l` of degree `⟨2ρ, l⟩`, cut out by two filtrations: the classes
that restrict to zero on the boundary `S_{<l}` of the semi-infinite orbit `S_l` and come from
cohomology with support in the closure of the opposite orbit. The first Chern class of the
determinant line acts on it by cup product.

## Main definitions

* `MatrixRealisation.cohomology`, `MatrixRealisation.cohomologyGrading`.
* `MatrixRealisation.weightSubspace`, `MatrixRealisation.cohomologyWeightPart`.
* `MatrixRealisation.cohomologyCupMap`: the action of the determinant class by cup product.
-/

noncomputable section

universe t w v v' z u' u

namespace CategoryTheory

open Limits

/-- A grading of a functor, read on a composite with it. -/
def Functor.Grading.precomp {k : Type t} [CommRing k] {C : Type u'} [Category.{v} C] {D : Type u}
    [Category.{v'} D] {ω : C ⥤ ModuleCat.{t} k} {ι : Type*} (g : ω.Grading ι) (G : D ⥤ C) :
    (G ⋙ ω).Grading ι where
  part A := g.part (G.obj A)
  independent A := g.independent (G.obj A)
  iSup_eq_top A := g.iSup_eq_top (G.obj A)
  map_mem f := g.map_mem (G.map f)

namespace StableSystemCat

variable {R : Type w} [CommRing R] {C : ℕ → Type u'} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {D : Type u} [Category.{v'} D]
  {k : Type t} [CommRing k] (H : ∀ n, C n ⥤ ModuleCat.{t} k)
  (τ : ∀ n, H n ⟶ F n ⋙ H (n + 1))

/-- The germs in given submodules, read on a composite with the descended functor. -/
def germsInPrecomp (G : D ⥤ StableSystemCat R F) (A : D)
    (S : ∀ n, Submodule k ((H n).obj (StableSystem.obj (G.obj A) n))) :
    Submodule k ((G ⋙ descend (R := R) H τ).obj A) :=
  germsIn H τ (G.obj A) S

end StableSystemCat

end CategoryTheory

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
open scoped DirectSum

namespace LanglandsStatement

attribute [local instance] SheafOfModules.hasExt

/-- The classes of `H^e(X, M)` that come from the cohomology `H_T^e(X, M)` with support in a closed
subset `T`, that of the `!`-restriction of `M` to `T`. On the components of dimension `n` this is
`Ext^{n+e}((O_n)_T, M)`, which maps to `Ext^{n+e}(O_n, M)` by the restriction `O_n ⟶ (O_n)_T`. -/
def classesWithSupport {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
    [Smooth X.hom] {T : Set X.left} (hT : IsClosed T) (e : ℤ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Submodule k ((pointPushforward X e).obj M) :=
  LinearMap.range (LinearMap.piMap fun n : ℕ =>
    IntExt.precomp (k := k) (restrictToClosed (structureModuleOfDim X n) hT) M ((n : ℤ) + e))

namespace MatrixRealisation

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))

open Classical in
/-- The map from a level to the next: the Gysin map of a fundamental class of the inclusion, of
`γ n` itself when it is one. Every inclusion has a fundamental class, and two of them differ by an
automorphism of the structure sheaf. -/
def levelTransition (n : ℕ) : totalPointPushforward (ρ.latticeAmbient n k) ⟶
    pushforwardDModule (ρ.ambientInclusion n k) ⋙
      totalPointPushforward (ρ.latticeAmbient (n + 1) k) :=
  if IsFundamentalClass (γ n) then totalGysinMap (γ n)
  else totalGysinMap (ρ.exists_isFundamentalClass_ambientInclusion n).choose_spec.choose

/-- For a fundamental class the transition is its Gysin map. -/
theorem levelTransition_eq {n : ℕ} (h : IsFundamentalClass (γ n)) :
    ρ.levelTransition γ n = totalGysinMap (γ n) :=
  if_pos h

/-- In all cases the transition is the Gysin map of some fundamental class. -/
theorem exists_levelTransition_eq (n : ℕ) :
    ∃ (e : ℕ) (g : Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
      e), IsFundamentalClass g ∧ ρ.levelTransition γ n = totalGysinMap g := by
  by_cases h : IsFundamentalClass (γ n)
  · exact ⟨_, _, h, ρ.levelTransition_eq γ h⟩
  · exact ⟨_, _, (ρ.exists_isFundamentalClass_ambientInclusion n).choose_spec.choose_spec,
      if_neg h⟩

/-- The **cohomology functor** `H(A) = ⊕ₑ Hᵉ(A)` on the Satake category: the colimit over the
levels of the total de Rham pushforwards to the point of the members, along the Gysin maps of
fundamental classes of the inclusions of the levels, of the classes `γ n` where these are
fundamental.

See more: zhu-intro-affine-grassmannians p.63
Convention: the hypercohomology of a module on the ind-variety is this colimit, each level mapped to the next by a fundamental class of the inclusion, which is unique up to an automorphism of the structure sheaf; `γ` only says which one. -/
def cohomology : ρ.SatakeCategory P ⥤ ModuleCat.{u} k :=
  (ρ.IsSatakeSystem P).ι ⋙ StableSystemCat.descend (R := k)
    (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (fun n => totalPointPushforward (ρ.latticeAmbient n k)) (ρ.levelTransition γ)

theorem levelTransition_mem_part (n : ℕ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))) (e : ℤ)
    (x : (totalPointPushforward (ρ.latticeAmbient n k)).obj M)
    (hx : x ∈ (totalPointPushforwardGrading (ρ.latticeAmbient n k)).part M e) :
    ((ρ.levelTransition γ n).app M).hom x ∈
      (totalPointPushforwardGrading (ρ.latticeAmbient (n + 1) k)).part
        ((pushforwardDModule (ρ.ambientInclusion n k)).obj M) e := by
  obtain ⟨y, rfl⟩ := hx
  unfold levelTransition
  split_ifs <;> exact ⟨_, (DirectSum.lmap_lof (fun e => ((gysinMap _ e).app M).hom) e y).symm⟩

/-- The grading by degree on stable systems. -/
abbrev systemGrading :
    (StableSystemCat.descend (R := k)
    (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (fun n => totalPointPushforward (ρ.latticeAmbient n k))
      (ρ.levelTransition γ)).Grading ℤ :=
  StableSystemCat.descendGrading (R := k)
    (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (fun n => totalPointPushforward (ρ.latticeAmbient n k))
    (ρ.levelTransition γ) (fun n => totalPointPushforwardGrading (ρ.latticeAmbient n k))
    (fun n M e x hx => ρ.levelTransition_mem_part γ n M e x hx)

/-- The grading of the cohomology functor by degree.

See more: zhu-intro-affine-grassmannians p.70 -/
def cohomologyGrading : (ρ.cohomology P γ).Grading ℤ :=
  (ρ.systemGrading γ).precomp (ρ.IsSatakeSystem P).ι

omit [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] in
/-- The summand `F_l = H_c^*(S_l, -)` of cohomology at level `n` under the decomposition by
semi-infinite orbits, in the degree `⟨2ρ, l⟩` in which it lies: the classes that belong to both
filtrations at `l`. They restrict to zero on the boundary `S_{<l}`, the closure of `S_l` without
`S_l`, and they come from cohomology with support in the closure of `S_l⁻`, the orbit of `t^l` for
the opposite Borel subgroup, which has the same torus and the negatives of the roots. On a Satake
module restriction to the closure of `S_l` identifies these classes with `F_l`, and `H^e` is the
direct sum of the subspaces of all `l` with `⟨2ρ, l⟩ = e`.

See more: zhu-intro-affine-grassmannians p.66, zhu-intro-affine-grassmannians p.67
Convention: the summand is `Fil_{≥l} ∩ Fil'_{≤l}` in the degree `⟨2ρ, l⟩`, where the filtrations are complementary and all of `H_c^*(S_l, A)` lies, for `A` in `Sat_G`, on `Gr_G` up to level `n`, closed in the ambient variety; for other `A`, and groups without opposite Borel subgroup, a default. -/
def weightSubspace (n : ℕ) (l : X →+ ℤ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))) :
    Submodule k ((pointPushforward (ρ.latticeAmbient n k) (l P.twoRho)).obj M) :=
  LinearMap.ker ((deRhamRestriction (ρ.latticeAmbient n k)
      (ρ.isClosed_semiInfiniteClosure_diff_cell P n l) (l P.twoRho)).app M).hom ⊓
    ⨅ (P' : HopfAlgebra.BorelTorus k H X) (_ : P'.torus = P.torus)
      (_ : ∀ α, α ∈ P'.positiveRoots ↔ -α ∈ P.positiveRoots),
      classesWithSupport (ρ.latticeAmbient n k) (ρ.isClosed_semiInfiniteClosure P' n l)
        (l P.twoRho) M

omit [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] in
/-- The subspace of weight `l` in the sum of all degrees. -/
def weightSubspaceTotal (n : ℕ) (l : X →+ ℤ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))) :
    Submodule k ((totalPointPushforward (ρ.latticeAmbient n k)).obj M) :=
  (ρ.weightSubspace P n l M).map
    (DirectSum.lof k ℤ (fun e => ((pointPushforward (ρ.latticeAmbient n k) e).obj M : Type u))
      (l P.twoRho))

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
/-- The part of weight `l` of the cohomology of an object, the summand `F_l(A)` of `H(A)`: the
germs which lie, from some level on, in the image of `F_l` in the degree `⟨2ρ, l⟩`, among the
classes there that belong to both filtrations at `l`.

See more: zhu-intro-affine-grassmannians p.66 -/
def cohomologyWeightPart (A : ρ.SatakeCategory P) (l : X →+ ℤ) :
    Submodule k ((ρ.cohomology P γ).obj A) :=
  StableSystemCat.germsInPrecomp (R := k)
    (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (fun n => totalPointPushforward (ρ.latticeAmbient n k))
    (ρ.levelTransition γ) (ρ.IsSatakeSystem P).ι A
    fun n => ρ.weightSubspaceTotal P n l (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n)

variable {a : ℕ}
  (c : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient n k))
    (structureModule (ρ.latticeAmbient n k)) a)

/-- The family `c` satisfies the projection formula along the inclusions of the levels: pushforward
to the next level carries the cup product by `c n` to the cup product by `c (n + 1)`, as it does
when each `c n` is the restriction of the next, so that `c` is a class on the ind-variety.

See more: standard notion (projection formula: i_*(i^*c ∪ x) = c ∪ i_*x)
Convention: pushforward from a level to the next is the transition map of `cohomology`. -/
def CommutesWithCup : Prop :=
  ∀ n, pointPushforwardCup (ρ.latticeAmbient n k) (c n) ≫ ρ.levelTransition γ n =
    ρ.levelTransition γ n ≫ Functor.whiskerLeft (pushforwardDModule (ρ.ambientInclusion n k))
      (pointPushforwardCup (ρ.latticeAmbient (n + 1) k) (c (n + 1)))

variable {γ}

/-- The **action of the determinant class** on the cohomology functor, by cup product at every
level (Ben-Zvi, Sakellaridis and Venkatesh, Relative Langlands duality, p. 141). The class is the
first Chern class of the relative determinant line on `Gr`, whose fibre at a lattice `L` of the
`j`-th representation is `det(L/(L ∩ Λ₀)) ⊗ det(Λ₀/(L ∩ Λ₀))⁻¹`.

See more: zhu-intro-affine-grassmannians p.71
Convention: one class of `H^*(Gr)` acts, `c_1` of the line `det(L/(L ∩ Λ₀)) ⊗ det(Λ₀/(L ∩ Λ₀))⁻¹`, minus that of the very ample `O(1)`. It comes from the ambient ind-variety; what acts is its restriction to `Gr`. Its restrictions to the levels always act compatibly with the pushforwards, which is `hc`. -/
def cohomologyCupMap {j : Fin ρ.count}
    (hc : ρ.CommutesWithCup γ fun n => ρ.determinantClass j n) :
    ρ.cohomology P γ ⟶ ρ.cohomology P γ :=
  Functor.whiskerLeft (ρ.IsSatakeSystem P).ι
    (StableSystemCat.descendMap (R := k)
    (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
      (fun n => pointPushforwardCup (ρ.latticeAmbient n k) (ρ.determinantClass j n)) hc)

end MatrixRealisation

end LanglandsStatement

end
