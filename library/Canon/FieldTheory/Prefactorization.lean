/-
Prefactorization algebras with values in cochain complexes.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Topology.Sets.Opens

/-!
# Prefactorization algebras

A prefactorization algebra on a space assigns an object to every open subset and a product to
every finite family of pairwise disjoint opens inside a larger one, associatively and
symmetrically. Here the values are cochain complexes of modules, so the products are chain maps
of degree zero and the symmetry carries the Koszul sign.

The data are given by the extension maps, the products of two disjoint opens and the unit; the
products of finite families are derived from these.

## Main definitions

* `PrefactorizationAlgebra R X`: prefactorization algebras on `X` in cochain complexes of
  `R`-modules.
* `PrefactorizationAlgebra.prod`: the product of a finite family of pairwise disjoint opens.
-/

universe v u w

open CategoryTheory TopologicalSpace

/-- A prefactorization algebra on `X` with values in cochain complexes of `R`-modules. This is the
same as a complex for every open and a product for every finite family of pairwise disjoint opens
inside a larger one, with the compatibilities of the source
(`PrefactorizationAlgebra.existsUnique_finiteProducts`). With modules in degree zero it is the
definition of the source, by linear maps out of tensor products over finite families
(`PrefactorizationAlgebra.bijOn_toAlgebra`).

The data kept are those of at most two opens: a chain map for every inclusion, functorially, a
product for every two disjoint opens inside a third, which is natural, associative, graded
commutative and a chain map on the tensor product, and a unit on the empty set.

See more: costello-gwilliam-factorization-algebra p.1
See more: costello-gwilliam-factorization-algebra p.2
Convention: values are cochain complexes of modules over a commutative ring, where the source has vector spaces; products of finite families, the empty one included, are given by their binary and nullary cases via associativity; the symmetry of unordered families carries the Koszul sign. -/
structure PrefactorizationAlgebra (R : Type u) [CommRing R] (X : Type w) [TopologicalSpace X]
    where
  /-- The complex of an open subset. -/
  obj : Opens X → CochainComplex (ModuleCat.{v} R) ℤ
  /-- The map of an inclusion. -/
  extend {U V : Opens X} (h : U ≤ V) : obj U ⟶ obj V
  extend_refl (U : Opens X) : extend (le_refl U) = 𝟙 (obj U)
  extend_trans {U V W : Opens X} (h : U ≤ V) (h' : V ≤ W) :
    extend h ≫ extend h' = extend (h.trans h')
  /-- The product of two disjoint opens inside a third. -/
  mul {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q r : ℤ}
    (hr : p + q = r) : (obj U).X p →ₗ[R] (obj V).X q →ₗ[R] (obj W).X r
  /-- The unit, the product of the empty family in the empty set. -/
  one : (obj ⊥).X 0
  d_mul {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q r : ℤ}
    (hr : p + q = r) (a : (obj U).X p) (b : (obj V).X q) :
    (obj W).d r (r + 1) (mul hU hV h hr a b) =
      mul hU hV h (by omega) ((obj U).d p (p + 1) a) b +
        p.negOnePow • mul hU hV h (by omega) a ((obj V).d q (q + 1) b)
  extend_mul {U V W W' : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) (hW : W ≤ W')
    {p q r : ℤ} (hr : p + q = r) (a : (obj U).X p) (b : (obj V).X q) :
    (extend hW).f r (mul hU hV h hr a b) = mul (hU.trans hW) (hV.trans hW) h hr a b
  mul_extend {U' U V' V W : Opens X} (hU' : U' ≤ U) (hV' : V' ≤ V) (hU : U ≤ W) (hV : V ≤ W)
    (h : Disjoint U V) {p q r : ℤ} (hr : p + q = r) (a : (obj U').X p) (b : (obj V').X q) :
    mul hU hV h hr ((extend hU').f p a) ((extend hV').f q b) =
      mul (hU'.trans hU) (hV'.trans hV) (h.mono hU' hV') hr a b
  mul_comm {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q r : ℤ}
    (hr : p + q = r) (a : (obj U).X p) (b : (obj V).X q) :
    mul hU hV h hr a b = (p * q).negOnePow • mul hV hU h.symm (by omega) b a
  mul_assoc {U V W S S' T : Opens X} (hU : U ≤ S) (hV : V ≤ S) (hUV : Disjoint U V)
    (hV' : V ≤ S') (hW : W ≤ S') (hVW : Disjoint V W) (hS : S ≤ T) (hWT : W ≤ T)
    (hSW : Disjoint S W) (hUT : U ≤ T) (hS' : S' ≤ T) (hUS' : Disjoint U S')
    {p q r pq qr t : ℤ} (hpq : p + q = pq) (hqr : q + r = qr) (ht : pq + r = t)
    (a : (obj U).X p) (b : (obj V).X q) (c : (obj W).X r) :
    mul hS hWT hSW ht (mul hU hV hUV hpq a b) c =
      mul hUT hS' hUS' (by omega) a (mul hV' hW hVW hqr b c)
  one_mul {U W : Opens X} (hU : U ≤ W) {p : ℤ} (a : (obj U).X p) :
    mul bot_le hU disjoint_bot_left (zero_add p) one a = (extend hU).f p a

namespace PrefactorizationAlgebra

variable {R : Type u} [CommRing R] {X : Type w} [TopologicalSpace X]
  (F : PrefactorizationAlgebra.{v} R X)

/-- The unit is closed, being its own square. -/
theorem d_one : (F.obj ⊥).d 0 1 F.one = 0 := by
  have h := F.d_mul (le_refl ⊥) (le_refl ⊥) disjoint_bot_left (zero_add 0) F.one F.one
  rw [Int.negOnePow_zero, one_smul, F.one_mul, F.mul_comm (le_refl ⊥) (le_refl ⊥)
    disjoint_bot_left _ ((F.obj ⊥).d 0 (0 + 1) F.one) F.one, mul_zero, Int.negOnePow_zero,
    one_smul, F.one_mul, F.extend_refl] at h
  simpa using h

/-- The product `m` of a finite family of pairwise disjoint opens `U i` inside `W`: the unit for
the empty family, and otherwise the product of the first open with the union of the others. These
are the structure maps of the source, compatible for families inside families
(`PrefactorizationAlgebra.finiteProducts_prod`). For structure maps of the source on modules, placed
in degree zero, the products of the algebra that they give are these linear maps out of tensor
products: `PrefactorizationAlgebra.StructureMaps.prod_toAlgebra`.

See more: costello-gwilliam-factorization-algebra p.1 -/
noncomputable def prod : ∀ {k : ℕ} (U : Fin k → Opens X) {W : Opens X} (_ : ∀ i, U i ≤ W)
    (_ : Pairwise fun i j => Disjoint (U i) (U j)) {p : Fin k → ℤ} {r : ℤ} (_ : ∑ i, p i = r)
    (_ : ∀ i, (F.obj (U i)).X (p i)), (F.obj W).X r
  | 0, _, _, _, _, _, _, hr, _ =>
    (F.extend bot_le).f _ (((F.obj ⊥).XIsoOfEq (by simpa using hr)).hom F.one)
  | k + 1, U, W, hU, h, p, r, hr, a =>
    F.mul (U := U 0) (V := ⨆ i : Fin k, U i.succ) (W := W) (p := p 0)
      (q := ∑ i : Fin k, p i.succ) (r := r) (hU 0) (iSup_le fun i => hU i.succ)
      (disjoint_iSup_iff.2 fun i => h (Fin.succ_ne_zero i).symm)
      ((Fin.sum_univ_succ p).symm.trans hr) (a 0)
      (prod (k := k) (fun i => U i.succ) (W := ⨆ i : Fin k, U i.succ)
        (fun i => le_iSup (fun j => U j.succ) i)
        (fun _ _ hij => h fun e => hij (Fin.succ_injective _ e))
        (p := fun i => p i.succ) (r := ∑ i : Fin k, p i.succ) rfl (fun i => a i.succ))

end PrefactorizationAlgebra
