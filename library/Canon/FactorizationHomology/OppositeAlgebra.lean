/-
The opposite algebra of an E₁-algebra.
-/
import Canon.FactorizationHomology.IntervalAlgebra

/-!
# The opposite algebra of an `E₁`-algebra

An `E₁`-algebra in a symmetric monoidal ∞-category `V` is a locally constant algebra on the
`1`-disks of the real line: a map `B` to `V` from the simplicial set of finite families of
disc-like open subsets of the line.  The embeddings of two intervals in a third form two
classes, according to which of the two lies on the left, and the reflection `x ↦ -x` of the
line exchanges them.  It induces an involution of the operad of `1`-disks, and the opposite
algebra of `B` is the restriction of `B` along this involution: the same underlying object
and unit, and the multiplication with its two factors exchanged.

## Main definitions

* `FactorizationHomology.oppositeAlgebra.reflectionFunctor`: the functor on the finite families
  of disc-like open subsets of the line that replaces every member `U` by `-U`.
* `FactorizationHomology.oppositeAlgebra.reflection`: its nerve, the involution of the operad
  of `1`-disks of the line.
* `FactorizationHomology.oppositeAlgebra B`: the opposite algebra of `B`.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat

namespace FactorizationHomology

namespace IntervalOp

/-- The image under the reflection `x ↦ -x` of a non-empty open interval of the real line is
a non-empty open interval. -/
theorem IsBasic.neg_preimage {U : Set ℝ} (h : IsBasic Set.univ U) :
    IsBasic Set.univ ((fun x : ℝ => -x) ⁻¹' U) := by
  obtain ⟨hne, hord, ho⟩ := isBasic_univ_iff.1 h
  obtain ⟨x, hx⟩ := hne
  have hx' : -x ∈ (fun x : ℝ => -x) ⁻¹' U := by
    rw [Set.mem_preimage, neg_neg]
    exact hx
  exact isBasic_univ_iff.2 ⟨⟨-x, hx'⟩,
    hord.preimage_anti fun _ _ hab => neg_le_neg hab, ho.preimage continuous_neg⟩

/-- The image under the reflection `x ↦ -x` of a disc-like open subset of the real line is
disc-like. -/
theorem IsDiscLike.neg_preimage {U : Set ℝ} (h : IsDiscLike Set.univ U) :
    IsDiscLike Set.univ ((fun x : ℝ => -x) ⁻¹' U) := by
  obtain ⟨k, I, hI, hd, rfl⟩ := h
  exact ⟨k, fun i => (fun x : ℝ => -x) ⁻¹' I i, fun i => (hI i).neg_preimage,
    fun _ _ hij => (hd hij).preimage _, Set.preimage_iUnion⟩

end IntervalOp

namespace oppositeAlgebra

/-- The functor on the finite families of disc-like open subsets of the real line given by the
reflection `x ↦ -x`: every member `U` of a family is replaced by `-U`, the set of the `x` with
`-x ∈ U`, and the maps of index sets are kept.  A member that lies to the left of another is
sent to one that lies to its right. -/
def reflectionFunctor : IntervalOp.Fam.{u} Set.univ ⥤ IntervalOp.Fam.{u} Set.univ where
  obj X := IntervalOp.Fam.of fun i =>
    ⟨(fun x : ℝ => -x) ⁻¹' X.mem i, (X.down.2 i).2.neg_preimage⟩
  map f := IntervalOp.Fam.homMk f.down.1
    ⟨fun i i' j hi hi' hne => (f.down.2.1 i i' j hi hi' hne).preimage _,
      fun i j hi => Set.preimage_mono (f.down.2.2 i j hi)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The involution of the operad of the `1`-disks of the real line induced by the reflection
`x ↦ -x`: the map of the simplicial set of finite families of disc-like open subsets of the
line to itself that replaces every member `U` of a family by `-U`.  It lies over the nerve of
pointed finite sets, and it exchanges the two classes of embeddings of two intervals in a
third: those with the first interval on the left and those with the first interval on the
right. -/
def reflection : (IntervalOp.{u} Set.univ).1 ⟶ (IntervalOp.{u} Set.univ).1 :=
  nerveMap reflectionFunctor

end oppositeAlgebra

variable {V : SSet.{u + 1}}

/-- The *opposite algebra* `B^op` of an `E₁`-algebra `B` in a symmetric monoidal ∞-category
`V`.  The algebra is a map `B` to `V` from the simplicial set of finite families of disc-like
open subsets of the real line, and `B^op` is its restriction along the involution `τ` of the
operad of `1`-disks of the line that the reflection `x ↦ -x` induces: the value of `B^op` on a
family `(U_i)` is the value of `B` on the family `(-U_i)`, and its value on an inclusion is the
value of `B` on the reflected inclusion.

The space of embeddings of two intervals in a third has two contractible components, one where
the first interval lies on the left and one where it lies on the right, and `τ` exchanges
them; `τ ∘ τ` is the identity.  So `B^op` has the underlying object of `B`, its value on the
line, and the unit of `B`, and the multiplication of `B^op`, its value on the inclusion of two
intervals `I₁` and `I₂` in an interval `I` with `I₁` on the left, is the multiplication of `B`
with the two factors exchanged: the value of `B` on the inclusion of `-I₁` and `-I₂` in `-I`,
where `-I₂` lies on the left.

See more: ben-zvi-francis-nadler-integral-transforms p.36
Convention: the E₁ operad is presented by the 1-disks of the real line, an E₁-algebra by a locally constant algebra on them (`IsE1Algebra`), and the involution τ that swaps the two components of E₁(2) by the reflection x ↦ -x; τ*B is defined for every map `B` to any `V`, presentable or not. -/
def oppositeAlgebra (B : (IntervalOp.{u} Set.univ).1 ⟶ V) : (IntervalOp.{u} Set.univ).1 ⟶ V :=
  oppositeAlgebra.reflection ≫ B

end FactorizationHomology
