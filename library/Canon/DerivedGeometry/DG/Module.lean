import Canon.AlgebraicTopology.Quasicategory.DGAlgebra

/-!
# Differential graded modules

A dg module over a dg algebra `A` is a graded module with a differential of degree `-1` that is
a derivation with respect to the differential of `A`.  Degrees are homological, as for
`DGAlgCat`: the cohomological degree `i` is the homological degree `-i`.

## Main definitions

* `DerivedGeometry.DGModule A`: the dg modules over `A`;
* `DerivedGeometry.DGModule.Homog`: the homogeneous elements, with their degrees;
* `DerivedGeometry.DGModule.slot`: replacing one member of a tuple of homogeneous elements;
* `DerivedGeometry.DGModule.self`: a dg algebra as a module over itself.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry

variable {k : Type v} [CommRing k]

/-- A *differential graded module* over a dg algebra `A`: a left module over the underlying
algebra of `A` that is the direct sum of its pieces `deg n`, `n ∈ ℤ`, with
`A_m · M_n ⊆ M_{m+n}`, and a differential of degree `-1` with square zero and
`d (a x) = (d a) x + (-1)^m a (d x)` for `a` of degree `m`.

See more: loday-vallette-algebraic-operads p.40 ; loday-vallette-algebraic-operads p.41
Convention: modules are left modules, so the sign of the source's rule for right modules falls on `a (d x)`; degrees run over all integers, and the module over the scalars is the one restricted along `k → A`. -/
structure DGModule (A : DGAlgCat.{u} k) where
  /-- The underlying module. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module A.carrier carrier]
  /-- The piece of degree `n`. -/
  deg : ℤ → AddSubgroup carrier
  /-- The module is the direct sum of its pieces. -/
  isInternal : DirectSum.IsInternal deg
  /-- The action adds degrees. -/
  smul_mem : ∀ {m n : ℤ} {a : A.carrier} {x : carrier}, a ∈ A.deg m → x ∈ deg n →
    a • x ∈ deg (m + n)
  /-- The differential. -/
  d : carrier →+ carrier
  /-- The differential lowers degrees by one. -/
  d_mem : ∀ {n : ℤ} {x : carrier}, x ∈ deg n → d x ∈ deg (n - 1)
  /-- The differential has square zero. -/
  d_d : ∀ x, d (d x) = 0
  /-- The Leibniz rule. -/
  d_smul : ∀ {m : ℤ} {a : A.carrier} (x : carrier), a ∈ A.deg m →
    d (a • x) = A.d a • x + (m.negOnePow : ℤ) • (a • d x)

namespace DGModule

variable {A : DGAlgCat.{u} k}

instance (M : DGModule A) : AddCommGroup M.carrier :=
  M.addCommGroup

instance (M : DGModule A) : Module A.carrier M.carrier :=
  M.module

/-- A dg algebra as a module over itself.

See more: standard textbooks -/
def self (A : DGAlgCat.{u} k) : DGModule A where
  carrier := A.carrier
  deg n := (A.deg n).toAddSubgroup
  isInternal := by
    classical
    exact DirectSum.Decomposition.isInternal A.deg
  smul_mem ha hx := SetLike.GradedMul.mul_mem ha hx
  d := A.d.toAddMonoidHom
  d_mem hx := A.d_mem hx
  d_d := A.d_d
  d_smul x ha := A.d_mul x ha

/-- A homogeneous element of a dg module, together with its degree. -/
@[ext] structure Homog (M : DGModule A) where
  /-- The degree. -/
  degree : ℤ
  /-- The element. -/
  val : M.carrier
  /-- The element has the degree. -/
  mem : val ∈ M.deg degree

namespace Homog

variable {M : DGModule A}

lemma smul_val_mem (x : M.Homog) {e : ℤ} (a : A.carrier) (ha : a ∈ A.deg e) :
    a • x.val ∈ M.deg (e + x.degree) :=
  M.smul_mem ha x.mem

lemma d_val_mem (x : M.Homog) : M.d x.val ∈ M.deg (x.degree - 1) :=
  M.d_mem x.mem

/-- The product of a homogeneous scalar of degree `e` and a homogeneous element. -/
def smul (x : M.Homog) {e : ℤ} (a : A.carrier) (ha : a ∈ A.deg e) : M.Homog :=
  ⟨e + x.degree, a • x.val, x.smul_val_mem a ha⟩

/-- The differential of a homogeneous element. -/
def boundary (x : M.Homog) : M.Homog :=
  ⟨x.degree - 1, M.d x.val, x.d_val_mem⟩

@[simp] lemma smul_degree (x : M.Homog) {e : ℤ} (a : A.carrier) (ha : a ∈ A.deg e) :
    (x.smul a ha).degree = e + x.degree := rfl

@[simp] lemma smul_val (x : M.Homog) {e : ℤ} (a : A.carrier) (ha : a ∈ A.deg e) :
    (x.smul a ha).val = a • x.val := rfl

@[simp] lemma boundary_degree (x : M.Homog) : x.boundary.degree = x.degree - 1 := rfl

@[simp] lemma boundary_val (x : M.Homog) : x.boundary.val = M.d x.val := rfl

end Homog

/-- A tuple of homogeneous elements with the member at `a` replaced. -/
abbrev slot {p : ℕ} {M : Fin p → DGModule A} (x : ∀ b, (M b).Homog) (a : Fin p)
    (z : (M a).Homog) : ∀ b, (M b).Homog :=
  Function.update x a z

lemma degree_slot {p : ℕ} {M : Fin p → DGModule A} (x : ∀ b, (M b).Homog) (a : Fin p)
    (z : (M a).Homog) :
    (fun b => (slot x a z b).degree) = Function.update (fun b => (x b).degree) a z.degree := by
  funext b
  rcases eq_or_ne b a with rfl | h
  · simp
  · simp [h]

end DGModule

end DerivedGeometry
