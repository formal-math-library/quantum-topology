import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval
import Canon.BarNatan.FormalComplex
import Canon.BarNatan.PlanarArcDiagram
import Canon.BarNatan.PlanarOperation
import Canon.Lemmas.BarNatan.PlanarArcDiagram

/-!
# The operation of a planar arc diagram on formal complexes

Bar-Natan lets a planar arc diagram with `d` holes act on `d` formal complexes of cobordisms "in
the manner of a tensor product": the chain objects are the formal direct sums of the values of
the diagram at all choices of one chain object from each complex, graded by the total degree,
and the differential is the signed sum of the differentials of the factors.  This is
`BarNatan.PlanarArcDiagram.complexOp`; the diagram enters through its wiring diagram, by
`BarNatan.ArcDiagram.complexOp`.

The construction is carried out for an arbitrary functor `F : (∀ i, C i) ⥤ C'` out of a product
of preadditive categories indexed by a finite linearly ordered type (the slots, or holes) into a
preadditive category: `BarNatan.complexOperation F Ω` for formal complexes `Ω i` over the
additive closures `Mat_ (C i)`.  It is meant for functors additive in each slot, such as the
operation `BarNatan.ArcDiagram.coblOp` of a planar arc diagram on cobordisms; for these the
prescribed differential squares to zero.
-/

open CategoryTheory

namespace BarNatan

universe v v' u u'

section Flat

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- The chain objects of a complex `K` of formal direct sums in the degrees of a finite set `S`,
put together as one formal direct sum: its summands are indexed by the pairs `(p, j)` of a
degree `p` in `S` and a summand `j` of the chain object `K.X p`. -/
abbrev flatObj (K : CochainComplex (Mat_ A) ℤ) (S : Finset ℤ) : Mat_ A :=
  ⟨Σ p : S, (K.X p).ι, fun x => (K.X x.1).X x.2⟩

/-- The differentials of a complex `K` of formal direct sums between the degrees of a finite set
`S`, put together as one matrix of morphisms on `flatObj K S`: the entry from `(p, j)` to
`(q, j')` is the entry from `j` to `j'` of the differential of `K` from degree `p` to degree
`q`, which is zero unless `q = p + 1`. -/
def flatD (K : CochainComplex (Mat_ A) ℤ) (S : Finset ℤ) : flatObj K S ⟶ flatObj K S :=
  fun x y => K.d x.1 y.1 x.2 y.2

end Flat

section Operation

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C']

/-- The sign with which the differential of the slot `i` enters the differential of a tensor-type
complex, on the summand of multidegree `r`: it is `(-1)` to the sum of the degrees `r l` of the
slots `l` before `i`. -/
def operationSign (r : ι → ℤ) (i : ι) : ℤ :=
  (-1) ^ (∑ l ∈ Finset.univ.filter (· < i), r l).natAbs

/-- The entry, between two summands, of the differential that a functor `F` on a product
category induces on a family of complexes of formal direct sums.  A summand `x` chooses in every
slot `l` a degree and a summand of the chain object of `Ω l` in that degree.  The entry from `x`
to `y` is the sum over the slots `i` of the sign `operationSign` of `i` on the multidegree of
`x`, times `F.map` of the family of morphisms that has in the slot `i` the entry of the
differential of `Ω i` between the summands chosen by `x` and `y`, and in every other slot the
entry of the identity matrix between them (the identity if `x` and `y` choose the same summand
there, and zero otherwise). -/
noncomputable def operationEntry (F : (∀ i, C i) ⥤ C')
    (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ) (S : ι → Finset ℤ)
    (x y : ∀ i, (flatObj (Ω i) (S i)).ι) :
    F.obj (fun i => (flatObj (Ω i) (S i)).X (x i)) ⟶
      F.obj (fun i => (flatObj (Ω i) (S i)).X (y i)) :=
  ∑ i, operationSign (fun l => ((x l).1 : ℤ)) i •
    F.map ((fun l => if l = i then flatD (Ω l) (S l) (x l) (y l)
        else (𝟙 (flatObj (Ω l) (S l)) : Mat_.Hom _ _) (x l) (y l) :
        ∀ l, (flatObj (Ω l) (S l)).X (x l) ⟶ (flatObj (Ω l) (S l)).X (y l)) :
      (fun l => (flatObj (Ω l) (S l)).X (x l)) ⟶ (fun l => (flatObj (Ω l) (S l)).X (y l)))

/-- The chain object in degree `r` that a functor `F` on a product category induces on a family
of complexes of formal direct sums, with the degrees of the slot `i` taken from the finite set
`S i`: the formal direct sum, over all choices `x` of a degree and a summand in every slot whose
degrees add up to `r`, of the values of `F` at the chosen summands. -/
abbrev operationObj (F : (∀ i, C i) ⥤ C') (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ)
    (S : ι → Finset ℤ) (r : ℤ) : Mat_ C' :=
  ⟨{x : ∀ i, (flatObj (Ω i) (S i)).ι // ∑ i, ((x i).1 : ℤ) = r},
    fun x => F.obj (fun i => (flatObj (Ω i) (S i)).X (x.1 i))⟩

/-- The matrix of the entries `operationEntry` from the chain object in degree `r` to the chain
object in degree `r + 1`. -/
noncomputable def operationD (F : (∀ i, C i) ⥤ C') (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ)
    (S : ι → Finset ℤ) (r : ℤ) : operationObj F Ω S r ⟶ operationObj F Ω S (r + 1) :=
  fun x y => operationEntry F Ω S x.1 y.1

/-- The tensor-type complex that a functor `F` on a product category induces on a family `Ω` of
complexes of formal direct sums, with the degrees of the slot `i` taken from the finite set
`S i`: the chain objects are `operationObj` and the differentials are `operationD`.  If these
matrices do not compose to zero, all differentials are set to zero. -/
noncomputable def operationComplex (F : (∀ i, C i) ⥤ C')
    (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ) (S : ι → Finset ℤ) :
    CochainComplex (Mat_ C') ℤ :=
  haveI : Decidable (∀ n, operationD F Ω S n ≫ operationD F Ω S (n + 1) = 0) :=
    Classical.propDecidable _
  CochainComplex.of (operationObj F Ω S)
    (fun r => if ∀ n, operationD F Ω S n ≫ operationD F Ω S (n + 1) = 0
      then operationD F Ω S r else 0)
    (fun r => by
      split_ifs with h
      · exact h r
      · exact Limits.zero_comp)

/-- The set of degrees in which a formal complex has a nonzero chain object is finite. -/
theorem finite_nonzeroDegrees {V : Type u} [Category.{v} V] [Preadditive V]
    [Limits.HasZeroObject V] (K : Kom V) :
    {p : ℤ | ¬ Limits.IsZero (K.obj.X p)}.Finite := by
  obtain ⟨a, b, h⟩ := K.property
  refine (Set.finite_Icc a b).subset fun p hp => ?_
  by_contra hcon
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hcon
  exact hp (h p hcon)

/-- The finite set of the degrees in which a formal complex has a nonzero chain object. -/
noncomputable def nonzeroDegrees {V : Type u} [Category.{v} V] [Preadditive V]
    [Limits.HasZeroObject V] (K : Kom V) : Finset ℤ :=
  Set.Finite.toFinset (s := {p : ℤ | ¬ Limits.IsZero (K.obj.X p)}) (finite_nonzeroDegrees K)

/-- A tensor-type complex built from finite sets of degrees has finite length. -/
theorem finiteLength_operationComplex (F : (∀ i, C i) ⥤ C')
    (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ) (S : ι → Finset ℤ) :
    finiteLength (Mat_ C') (operationComplex F Ω S) := by
  have hbound : ∀ (r : ℤ) (x : (operationObj F Ω S r).ι),
      |r| ≤ ∑ i, ∑ p ∈ S i, |p| := by
    intro r x
    rw [← x.2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact Finset.single_le_sum (f := fun p : ℤ => |p|) (fun p _ => abs_nonneg p) (x.1 i).1.2
  refine ⟨-∑ i, ∑ p ∈ S i, |p|, ∑ i, ∑ p ∈ S i, |p|, fun r hr => ?_⟩
  have hempty : IsEmpty (operationObj F Ω S r).ι := by
    refine ⟨fun x => ?_⟩
    have := hbound r x
    rw [abs_le] at this
    omega
  change Limits.IsZero (operationObj F Ω S r)
  exact ⟨fun _ => ⟨⟨⟨fun i => isEmptyElim i⟩, fun _ => by ext i; exact isEmptyElim i⟩⟩,
    fun _ => ⟨⟨⟨fun _ j => isEmptyElim j⟩, fun _ => by ext _ j; exact isEmptyElim j⟩⟩⟩

/-- The operation on formal complexes induced by a functor `F : (∀ i, C i) ⥤ C'` on a product
of preadditive categories: it sends a family of formal complexes `Ω i` over the additive
closures `Mat_ (C i)` to a formal complex over `Mat_ C'`, formed like a tensor product of
complexes.

* The chain object in degree `r` is the formal direct sum of the objects
  `F (Ω₁^{r₁}, …, Ω_d^{r_d})` over all multidegrees with `r₁ + ⋯ + r_d = r`, where `F` is
  applied to formal direct sums summand by summand.
* On the summand of multidegree `(r₁, …, r_d)` the differential is the sum over the slots `i`
  of `(-1)^(r₁ + ⋯ + r_{i-1})` times `F` applied to the differential of `Ω i` in the slot `i`
  and to identities in the other slots, where `F` is applied to matrices entry by entry.

Multidegrees in which some chain object is a zero object are left out of the sums, and if the
prescribed maps do not compose to zero, which cannot happen when `F` is additive in each slot,
all differentials are zero. -/
noncomputable def complexOperation (F : (∀ i, C i) ⥤ C') (Ω : ∀ i, Kom (Mat_ (C i))) :
    Kom (Mat_ C') :=
  ⟨operationComplex F (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)),
    finiteLength_operationComplex F _ _⟩

end Operation

/-- The complex that a planar wiring diagram `D` makes of formal complexes `Ω i` over the additive
closures `Mat_ (Cob3l (ks i))`, one for every hole: the formal complex over `Mat_ (Cob3l k)`
formed like a tensor product of complexes from the operation `D.coblOp hD` of `D` on the cobordism
categories. -/
noncomputable def ArcDiagram.complexOp {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
    (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable) (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i)))) :
    Kom (Mat_ (Cob3l k)) :=
  complexOperation (D.coblOp hD) Ω

/-- The **operation of a planar arc diagram on formal complexes of cobordisms**, the complex
`D(Ω₁, …, Ω_d)`: for a planar arc diagram `D` with `d` holes, the hole `i` with `ks i` marked
points and the outer circle with `k`, and formal complexes `Ω i` over the additive closures
`Mat_ (Cob3l (ks i))`, it is the formal complex over `Mat_ (Cob3l k)` formed like a tensor
product of complexes from the operation of `D` on the cobordism categories.

* The chain object in degree `r` is the formal direct sum of the objects
  `D(Ω₁^{r₁}, …, Ω_d^{r_d})` over all multidegrees with `r₁ + ⋯ + r_d = r`, where `D` is applied
  to formal direct sums summand by summand, placing smoothings into its holes.
* On the summand of multidegree `(r₁, …, r_d)` the differential is the sum over the holes `i`
  of `(-1)^(r₁ + ⋯ + r_{i-1})` times `D` applied to the differential of `Ω i` in the hole `i`
  and to identities in the other holes, where `D` is applied to matrices of morphisms entry by
  entry.

The diagram enters through its wiring diagram only, that is, through the arcs between its marked
points and the number of its closed arcs: the cobordisms of `Cob3l` are abstract surfaces, for
which the regions in which the closed arcs of `D` and its pieces not joined to the rest lie play
no role.

Convention: multidegrees in which some chain object is a zero object are left out of the sums; the construction for functors beneath sets all differentials to zero if the prescribed maps do not compose to zero, which does not happen here, the operation of D on cobordisms being additive in each hole.

See more: bar-natan-tangles-cobordisms p.24 -/
noncomputable def PlanarArcDiagram.complexOp {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
    (D : PlanarArcDiagram (Fin d) ks k) (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i)))) :
    Kom (Mat_ (Cob3l k)) :=
  D.toArcDiagram.complexOp D.planar Ω

end BarNatan
