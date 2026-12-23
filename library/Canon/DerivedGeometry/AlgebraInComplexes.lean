import Canon.DerivedGeometry.ConnectiveComplexes
import Canon.DerivedGeometry.DG.ConstantForms
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Commutative algebras as algebra objects in complexes

Over a field a commutative algebra `A` is a semifree complex in degree zero, free on a basis, and
its iterated products are multilinear chain maps.  So `A` gives, functorially, a tuple of
complexes over every pointed finite set with multilinear maps along every pointed map: a strict
commutative algebra.

## Main definitions

* `DerivedGeometry.algebraOperators k`: the functor
  `(A, {*, 1, …, n}) ↦ (A, …, A)` to tuples of complexes with multilinear maps;
* `DerivedGeometry.algebraDiagram k`: the map taking a commutative algebra to its diagram of
  connective complexes on pointed finite sets.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [Field k]

/-- The complex underlying a commutative algebra: free on a basis, in degree zero. -/
noncomputable abbrev algebraComplex (A : CommAlgCat.{u} k) :
    SemifreeModule (groundAlgebra k).obj :=
  SemifreeModule.free _ fun _ : Module.Free.ChooseBasisIndex k A => (0 : ℤ)

variable (A : CommAlgCat.{u} k)

/-- The element of the algebra given by coordinates. -/
noncomputable def ofCoords : (algebraComplex A).toDGModule.carrier →+ A :=
  show (Module.Free.ChooseBasisIndex k A →₀ k) →+ A from
    (Module.Free.chooseBasis k A).repr.symm.toLinearMap.toAddMonoidHom

/-- The coordinates of an element of the algebra. -/
noncomputable def toCoords : A →+ (algebraComplex A).toDGModule.carrier :=
  show A →+ (Module.Free.ChooseBasisIndex k A →₀ k) from
    (Module.Free.chooseBasis k A).repr.toLinearMap.toAddMonoidHom

lemma ofCoords_toCoords (a : A) : ofCoords A (toCoords A a) = a :=
  (Module.Free.chooseBasis k A).repr.symm_apply_apply a

lemma toCoords_ofCoords (x : (algebraComplex A).toDGModule.carrier) :
    toCoords A (ofCoords A x) = x :=
  (Module.Free.chooseBasis k A).repr.apply_symm_apply x

lemma ofCoords_smul (z : (algebraComplex A).toDGModule.Homog) {e : ℤ}
    (r : (groundAlgebra k).obj.carrier) (hr : r ∈ (groundAlgebra k).obj.deg e) :
    ofCoords A (z.smul r hr).val = (show k from r) • ofCoords A z.val :=
  map_smul (Module.Free.chooseBasis k A).repr.symm (show k from r)
    (show Module.Free.ChooseBasisIndex k A →₀ k from z.val)

/-- A homogeneous element outside degree zero vanishes. -/
lemma val_eq_zero {z : (algebraComplex A).toDGModule.Homog} (h : z.degree ≠ 0) : z.val = 0 := by
  refine Finsupp.ext fun i => eq_zero_of_mem_groundDeg k (n := z.degree - 0) ?_ (z.mem i)
  rwa [sub_zero]

/-- Every element of degree zero. -/
lemma toCoords_mem (a : A) : toCoords A a ∈ (algebraComplex A).toDGModule.deg 0 := by
  intro i
  show (_ : k) ∈ groundDeg k (0 - 0)
  simp [groundDeg]

/-- The differential vanishes. -/
lemma algebraComplex_d (x : (algebraComplex A).toDGModule.carrier) :
    (algebraComplex A).toDGModule.d x = 0 := by
  show SemifreeModule.extendD _ (fun _ => 0) x = 0
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i c =>
    rw [SemifreeModule.extendD_single, smul_zero, add_zero]
    exact Finsupp.single_zero i

variable {A} {B : CommAlgCat.{u} k} {p : ℕ}

/-- The product of the inputs at the positions of `S`. -/
noncomputable def inputProduct (S : Finset (Fin p))
    (x : Fin p → (algebraComplex A).toDGModule.Homog) : A :=
  ∏ a ∈ S, ofCoords A (x a).val

lemma inputProduct_eq_zero {S : Finset (Fin p)}
    {x : Fin p → (algebraComplex A).toDGModule.Homog} {a : Fin p} (ha : a ∈ S)
    (h : (x a).degree ≠ 0) : inputProduct S x = 0 :=
  Finset.prod_eq_zero ha (by rw [val_eq_zero A h, map_zero])

lemma inputProduct_slot {S : Finset (Fin p)} {a : Fin p} (ha : a ∈ S)
    (x : Fin p → (algebraComplex A).toDGModule.Homog) (z : (algebraComplex A).toDGModule.Homog) :
    inputProduct S (DGModule.slot x a z) = ofCoords A z.val * inputProduct (S.erase a) x := by
  rw [inputProduct, inputProduct, ← Finset.mul_prod_erase _ _ ha,
    show DGModule.slot x a z a = z from Function.update_self a z x]
  congr 1
  refine Finset.prod_congr rfl fun b hb => ?_
  rw [show DGModule.slot x a z b = x b from
    Function.update_of_ne (Finset.ne_of_mem_erase hb) z x]

/-- The multilinear map that multiplies the inputs and applies a map of algebras. -/
noncomputable def productMap (g : A ⟶ B) (S : Finset (Fin p)) :
    MultilinearMap (𝟙 (groundAlgebra k).obj)
      (fun _ : Fin p => (algebraComplex A).toDGModule) S (algebraComplex B).toDGModule where
  toFun x := toCoords B (g.hom (inputProduct S x))
  mem' x := by
    by_cases h : ∃ a ∈ S, (x a).degree ≠ 0
    · obtain ⟨a, ha, h⟩ := h
      rw [inputProduct_eq_zero ha h, map_zero, map_zero]
      exact zero_mem _
    · push Not at h
      rw [Finset.sum_eq_zero h]
      exact toCoords_mem B _
  congr' h := congrArg (fun t => toCoords B (g.hom t))
    (Finset.prod_congr rfl fun a ha => by rw [h a ha])
  map_add' {a} ha x n u v hu hv := by
    simp only [inputProduct_slot ha, map_add, add_mul]
  map_smul' {a} ha x e r hr := by
    rcases eq_or_ne e 0 with rfl | he
    · rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, inputProduct_slot ha]
      rw [ofCoords_smul, smul_mul_assoc, inputProduct, inputProduct, Finset.mul_prod_erase _
        (fun b => ofCoords A (x b).val) ha, map_smul]
      exact map_smul (Module.Free.chooseBasis k B).repr (show k from r) _
    · have hr0 : r = 0 := eq_zero_of_mem_groundDeg k he hr
      subst hr0
      rw [inputProduct_slot ha, ofCoords_smul]
      refine Eq.trans (?_ : _ = (0 : (algebraComplex B).toDGModule.carrier)) ?_
      · simp
      · exact (smul_zero _).symm.trans (congrArg (_ • ·)
          (zero_smul k (show Module.Free.ChooseBasisIndex k B →₀ k from
            toCoords B (g.hom (inputProduct S x)))).symm)
  d_apply' x := by
    rw [algebraComplex_d]
    refine (Finset.sum_eq_zero fun a ha => ?_).symm
    rw [inputProduct_slot ha, DGModule.Homog.boundary_val, algebraComplex_d]
    simp

@[simp]
lemma productMap_apply (g : A ⟶ B) (S : Finset (Fin p))
    (x : Fin p → (algebraComplex A).toDGModule.Homog) :
    (productMap g S).toFun x = toCoords B (g.hom (inputProduct S x)) := rfl

/-- Composing products of products gives the product of all inputs. -/
lemma productMap_comp {C : CommAlgCat.{u} k} {q : ℕ} (g : A ⟶ B) (g' : B ⟶ C)
    {α : Fin p → Option (Fin q)} {T : Finset (Fin q)} {S : Finset (Fin p)}
    (hS : IsPreimage α T S) (x : Fin p → (algebraComplex A).toDGModule.Homog) :
    (MultilinearMap.comp (fun j => productMap g (fibre α j)) (productMap g' T) hS).toFun x =
      toCoords C ((g ≫ g').hom (inputProduct S x)) := by
  change ((crossing α S fun a => (x a).degree).negOnePow : ℤ) •
    toCoords C (g'.hom (∏ j ∈ T, ofCoords B (toCoords B (g.hom (inputProduct (fibre α j) x))))) = _
  have hprod : ∏ j ∈ T, ofCoords B (toCoords B (g.hom (inputProduct (fibre α j) x))) =
      g.hom (inputProduct S x) := by
    simp only [ofCoords_toCoords, inputProduct, map_prod]
    rw [← Finset.prod_biUnion]
    · refine Finset.prod_congr ?_ fun _ _ => rfl
      ext a
      simp [hS a]
    · intro j _ j' _ hjj
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha ha'
      rw [mem_fibre] at ha ha'
      exact hjj (Option.some_injective _ (ha.symm.trans ha'))
  rw [hprod]
  by_cases h : ∃ a ∈ S, (x a).degree ≠ 0
  · obtain ⟨a, ha, h⟩ := h
    simp [inputProduct_eq_zero ha h]
  · push Not at h
    rw [show crossing α S (fun a => (x a).degree) = 0 from Finset.sum_eq_zero fun a ha =>
      Finset.sum_eq_zero fun b hb => by simp [h a ha]]
    simp

/-- The product of one input is that input. -/
lemma productMap_id_singleton {S : Finset (Fin p)} {j : Fin p} (hS : S = {j})
    (x : Fin p → (algebraComplex A).toDGModule.Homog) :
    (productMap (𝟙 A) S).toFun x = (x j).val := by
  subst hS
  rw [productMap_apply, inputProduct, Finset.prod_singleton]
  exact toCoords_ofCoords A _

variable (A) in
/-- The tuple `(A, …, A)` at the positions of a pointed finite set. -/
noncomputable abbrev algebraTuple (s : FinPtd.{u + 1}) : SemifreeOperators (groundAlgebra k) :=
  ⟨FinPtd.of s.card, fun _ => algebraComplex A⟩

variable (k)

/-- The functor that takes a commutative algebra `A` and a pointed finite set to the tuple
`(A, …, A)` of complexes, and a map of algebras and a pointed map to the products over the
fibres. -/
noncomputable def algebraOperators :
    CommAlgCat.{u} k × FinPtd.{u + 1} ⥤ SemifreeOperators (groundAlgebra k) where
  obj P := algebraTuple P.1 P.2
  map {P Q} F :=
    ⟨{ algHom := 𝟙 _, indexHom := F.2, maps := fun j => productMap F.1 (fibre F.2 j) }, rfl⟩
  map_id P := Subtype.ext <| ModuleTuple.Hom.ext rfl rfl fun j x =>
    productMap_id_singleton (A := P.1) (ModuleTuple.fibre_id (n := FinPtd.of.{u} P.2.card) j) x
  map_comp {P Q W} F G := Subtype.ext <| ModuleTuple.Hom.ext (Category.id_comp _).symm rfl
    fun l x => by
      let α : (FinPtd.of.{u} P.2.card) ⟶ FinPtd.of Q.2.card := F.2
      let β : (FinPtd.of.{u} Q.2.card) ⟶ FinPtd.of W.2.card := G.2
      exact (productMap_comp F.1 G.1 (isPreimage_fibre α β l) x).symm

theorem algebraOperators_toFinPtd :
    algebraOperators k ⋙ SemifreeOperators.toFinPtd (groundAlgebra k) = CategoryTheory.Prod.snd _ _ :=
  rfl

/-- The chains of algebras and pointed finite sets, as chains of pairs, and then of complexes. -/
noncomputable def algebraChains :
    NFin.{u + 1} ⊗ (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶
      nerve (SemifreeOperators (groundAlgebra k)) where
  app d := ↾fun (y : ComposableArrows FinPtd.{u + 1} d.unop.len ×
      ComposableArrows (CommAlgCat.{u} k) d.unop.len) =>
    (Functor.prod' y.2 y.1 ⋙ algebraOperators k :
      ComposableArrows (SemifreeOperators (groundAlgebra k)) d.unop.len)
  naturality _ _ _ := rfl

/-- The complexes of an algebra are connective. -/
theorem homologyVanishes_algebraComplex (A : CommAlgCat.{u} k) {i : ℤ} (hi : i ≠ 0) :
    (algebraComplex A).toDGModule.HomologyVanishes i := by
  rintro x ⟨hx, -⟩
  rw [show x = 0 from val_eq_zero A (z := ⟨i, x, hx⟩) hi]
  exact zero_mem _

theorem range_algebraChains_le :
    SSet.Subcomplex.range (algebraChains k ≫ constantForms (groundSemifree k)) ≤
      connectiveVect k := by
  rintro d _ ⟨y, rfl⟩ v a i hi
  exact homologyVanishes_algebraComplex k _ hi.ne

/-- The diagram of a commutative algebra in connective complexes: over a pointed finite set
`{*, 1, …, n}` the tuple `(A, …, A)`, and along a pointed map the products over its fibres.

See more: standard textbooks
Convention: the complex of `A` is free on a chosen basis, in degree zero; the coordinates of that basis identify it with `A`, and under them the maps are the products of `A`. -/
noncomputable def algebraDiagram :
    (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶
      (ihom NFin.{u + 1}).obj (connectiveVect k : SSet.{u + 1}) :=
  curry (SSet.Subcomplex.lift (algebraChains k ≫ constantForms (groundSemifree k))
    (range_algebraChains_le k))

end DerivedGeometry
