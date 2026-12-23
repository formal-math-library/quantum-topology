import Canon.DerivedGeometry.DG.OperatorCategory
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.GlobalMultilinear

/-!
# Global sections of tuples of K-flat complexes

Global sections take a tuple of K-flat complexes of quasi-coherent sheaves on a scheme over `k`
to the tuple of their dg modules of sections over the algebra of functions, compatibly with
multilinear maps and their composition.

## Main definitions

* `AlgebraicGeometry.Scheme.KFlatTuple.globalSections`: the functor to tuples of dg modules.
-/

universe u

open CategoryTheory Opposite InfinityCat DerivedGeometry DerivedGeometry.Koszul DirectSum

noncomputable section

namespace AlgebraicGeometry.Scheme.KFlatTuple

variable {k : Type u} [CommRing k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

attribute [local instance] functionsAlgebraStructure

/-- The modules of global sections of a tuple. -/
abbrev sectionsTuple (A : KFlatTuple P) : ModuleTuple.{u} k where
  alg := CommDGAlgCat.ofAlgebra k (functionsAlgebra A.base.obj)
  index := FinPtd.of A.arity
  obj a := sectionsModule A.base.obj (A.complex a).obj

/-- The map of global sections of a map of tuples. -/
def sectionsTupleMap {A B : KFlatTuple P} (f : A ⟶ B) : sectionsTuple A ⟶ sectionsTuple B where
  algHom := ObjectProperty.homMk (DGModule.degreeZeroHom (functionsMap f.base))
  indexHom := f.index
  maps j := sectionsMultilinear (c := fun a => f.index a = some j)
    (K' := fun a => (A.complex a).obj) f.base (f.map j) (fun _ => mem_fibre)

theorem sectionsTupleMap_id (A : KFlatTuple P) : sectionsTupleMap (𝟙 A) = 𝟙 (sectionsTuple A) := by
  refine ModuleTuple.Hom.ext ?_ rfl fun j x => ?_
  · exact ObjectProperty.hom_ext _ rfl
  let := uniqueFiber j
  show DirectSum.of (fun n : ℤ => (sectionsComplex (A.complex j).obj ⊤).X (-n)) _
    (GradedSection.component (homogSection (x j)) _) = (x j).val
  have hS : ∑ a ∈ fibre (some : Fin A.arity → Option (Fin A.arity)) j, (x a).degree =
      (x j).degree := by
    rw [Finset.sum_eq_single j (fun b hb hne => absurd
      (Option.some_injective _ (mem_fibre.1 hb)) hne) (fun h => absurd (mem_fibre.2 rfl) h)]
  obtain ⟨y, hy⟩ := exists_val_eq (x j)
  rw [homogSection_eq (x j) y rfl hy, hy]
  have key : ∀ D, D = (x j).degree →
      DirectSum.of (fun n : ℤ => (sectionsComplex (A.complex j).obj ⊤).X (-n)) D
        (GradedSection.component (⟨-(x j).degree, y⟩ : GradedSection (A.complex j).obj ⊤) (-D)) =
      DirectSum.of (fun n : ℤ => (sectionsComplex (A.complex j).obj ⊤).X (-n)) (x j).degree y := by
    rintro D rfl
    exact congrArg _ (GradedSection.component_self _)
  exact key _ hS

/-- The Koszul exponent of negated degrees over a subtype is the crossing exponent. -/
theorem koszulExponent_neg_eq_crossing {p q : ℕ} (α : Fin p → Option (Fin q))
    (S : Finset (Fin p)) {c : Fin p → Prop} [DecidablePred c] (hc : ∀ a, a ∈ S ↔ c a)
    {κ : Type} [LinearOrder κ] (π : {a // c a} → κ) (v : κ → Fin q) (hv : StrictMono v)
    (hπ : ∀ a, α a.1 = some (v (π a))) (d : Fin p → ℤ) :
    ComplexMultilinearMap.koszulExponent π (fun a => -d a.1) = crossing α S d := by
  rw [ComplexMultilinearMap.koszulExponent, crossing, Finset.sum_subtype S hc,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_subtype S hc]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [crosses_iff (hπ a) (hπ b), neg_mul_neg, hv.lt_iff_lt, ← Subtype.coe_lt_coe,
    mul_comm (d b.1)]

theorem sectionsTupleMap_comp {A B C : KFlatTuple P} (f : A ⟶ B) (g : B ⟶ C) :
    sectionsTupleMap (f ≫ g) = sectionsTupleMap f ≫ sectionsTupleMap g := by
  refine ModuleTuple.Hom.ext ?_ rfl fun l x => ?_
  · exact ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun r => rfl))
  let S := fibre (fun a => (f.index a).bind g.index) l
  let T := fibre g.index l
  let e := fiberEquiv f.index g.index l
  let X := tupleSections (c := fun a => (f.index a).bind g.index = some l)
    (K' := fun a => (A.complex a).obj) x
  let Y := tupleSections (c := fun j => g.index j = some l)
    (K' := fun j => (B.complex j).obj) (MultilinearMap.values (sectionsTupleMap f).maps x)
  have hpre : IsPreimage f.index T S :=
    isPreimage_fibre (m := (FinPtd.of A.arity : FinPtd.{u})) (n := FinPtd.of B.arity) (l := FinPtd.of C.arity)
      f.index g.index l
  have hY : ComplexMultilinearMap.innerValues
      (K := fun i : {i // (f.index i).bind g.index = some l} => (A.complex i.1).obj)
      e (fun j => f.map j.1) ⊤ X = Y := by
    funext j
    refine (ComplexMultilinearMap.out_eq _ _ _
      (sum_degree_tupleSections (c := fun a => f.index a = some j.1)
        (K' := fun a => (A.complex a).obj) (fun _ => mem_fibre) x)).trans ?_
    exact (homogSection_eq (((sectionsTupleMap f).maps j.1).value x)
      ((f.map j.1).app ⊤ (tupleSections (K' := fun a => (A.complex a).obj) x) _) rfl rfl).symm
  have hsign : (ComplexMultilinearMap.koszulExponent (fun i => (e.symm i).1)
      fun i => (X i).1).negOnePow =
        (crossing f.index S fun a => (x a).degree).negOnePow :=
    congrArg Int.negOnePow (koszulExponent_neg_eq_crossing f.index S (fun _ => mem_fibre)
      (fun i => (e.symm i).1) Subtype.val (fun _ _ h => h)
      (fun i => fiberEquiv_symm_fst f.index g.index l i) fun a => (x a).degree)
  have key : ∀ D, D = ∑ a ∈ S, (x a).degree →
      DirectSum.of (fun n : ℤ => (sectionsComplex (C.complex l).obj ⊤).X (-n))
        (∑ a ∈ S, (x a).degree)
        ((ComplexMultilinearMap.koszulExponent (fun i => (e.symm i).1)
          fun i => (X i).1).negOnePow • (g.map l).app ⊤
            (ComplexMultilinearMap.innerValues
              (K := fun i : {i // (f.index i).bind g.index = some l} => (A.complex i.1).obj)
              e (fun j => f.map j.1) ⊤ X) (-∑ a ∈ S, (x a).degree)) =
      ((crossing f.index S fun a => (x a).degree).negOnePow : ℤ) •
        DirectSum.of (fun n : ℤ => (sectionsComplex (C.complex l).obj ⊤).X (-n)) D
          ((g.map l).app ⊤ Y (-D)) := by
    rintro D rfl
    rw [hsign, hY, Units.smul_def]
    exact map_zsmul (DirectSum.of (fun n : ℤ => (sectionsComplex (C.complex l).obj ⊤).X (-n)) _) _ _
  exact key _ (hpre.sum fun a => (x a).degree)

variable (P)

/-- Global sections of tuples, as tuples of dg modules over the algebras of functions. -/
@[simps]
def globalSections : KFlatTuple P ⥤ ModuleTuple.{u} k where
  obj := sectionsTuple
  map := sectionsTupleMap
  map_id := sectionsTupleMap_id
  map_comp := sectionsTupleMap_comp

end AlgebraicGeometry.Scheme.KFlatTuple
