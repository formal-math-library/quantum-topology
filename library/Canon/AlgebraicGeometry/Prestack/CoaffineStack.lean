import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.DerivedGeometry.DG.ConstantForms
import Canon.DerivedGeometry.DGCategory
import Canon.DerivedGeometry.DeRhamPrestack
import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.Algebras
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.LanglandsSpectral.SL.ConnectiveAlgebraInclusion
import Mathlib.Algebra.DirectSum.Internal

/-!
# Coaffine stacks

A commutative algebra `A` over a field, graded by weights `0, 1, 2, …`, has a shear: the
coconnective dg algebra `A♮` that is `A` with the elements of weight `n` in cohomological degree `n`
and with zero differential.  It is a commutative dg algebra exactly when products of two elements of
odd weight vanish.  The coaffine stack `Spec A♮` is the functor that it represents on affine derived
schemes: over a connective commutative dg algebra `B` its points are the maps `A♮ ⟶ B`.

## Main definitions

* `ComplementaryLemmas.WeightedAlgebra k`: commutative algebras with nonnegative weights, with the maps
  that keep weights;
* `ComplementaryLemmas.WeightedAlgebra.shear k`: the shear, as a functor to the commutative algebra
  objects of complexes;
* `ComplementaryLemmas.WeightedAlgebra.coaffineStack A`: the coaffine stack.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace ComplementaryLemmas

/-- A commutative algebra over `k` with a grading by nonnegative weights for which the product of
two elements of odd weight is zero.

See more: ben-zvi-sakellaridis-venkatesh-relative p.133
Convention: the condition on odd weights holds when all weights are even, as in the source's example; it is what makes the shear a commutative dg algebra, where elements of odd degree anticommute. -/
structure WeightedAlgebra (k : Type u) [Field k] where
  /-- The algebra. -/
  carrier : Type u
  [commRing : CommRing carrier]
  [algebra : Algebra k carrier]
  /-- The elements of a weight. -/
  weight : ℕ → Submodule k carrier
  [gradedAlgebra : GradedAlgebra weight]
  /-- Products of two elements of odd weight vanish. -/
  odd_mul_odd {m n : ℕ} (hm : Odd m) (hn : Odd n) {x y : carrier} (hx : x ∈ weight m)
    (hy : y ∈ weight n) : x * y = 0

namespace WeightedAlgebra

variable {k : Type u} [Field k]

instance (A : WeightedAlgebra k) : CommRing A.carrier :=
  A.commRing

instance (A : WeightedAlgebra k) : Algebra k A.carrier :=
  A.algebra

instance (A : WeightedAlgebra k) : GradedAlgebra A.weight :=
  A.gradedAlgebra

/-- The maps of algebras that keep weights. -/
instance : Category (WeightedAlgebra k) where
  Hom A B := {f : A.carrier →ₐ[k] B.carrier // ∀ n, ∀ x ∈ A.weight n, f x ∈ B.weight n}
  id A := ⟨AlgHom.id k A.carrier, fun _ _ hx => hx⟩
  comp f g := ⟨g.1.comp f.1, fun n x hx => g.2 n _ (f.2 n x hx)⟩

/-- The homological degree in the shear of the elements of a weight. -/
def degree (n : ℕ) : ℤ :=
  -(n : ℤ)

theorem degree_zero : degree 0 = 0 := by
  simp [degree]

theorem degree_add (m n : ℕ) : degree (m + n) = degree m + degree n := by
  simp only [degree]
  push_cast
  ring

theorem degree_injective : Function.Injective degree := fun m n h => by
  simp only [degree] at h
  omega

theorem odd_of_odd_degree {n : ℕ} (h : Odd (degree n)) : Odd n := by
  by_contra hn
  obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.1 hn
  exact Int.not_odd_iff_even.2 ⟨_, degree_add m m⟩ h

variable (A : WeightedAlgebra k)

/-- A basis of elements with weights. -/
noncomputable def basis :
    Module.Basis (Σ n, Module.Free.ChooseBasisIndex k (A.weight n)) k A.carrier :=
  (DirectSum.Decomposition.isInternal A.weight).collectedBasis fun n =>
    Module.Free.chooseBasis k (A.weight n)

/-- The complex of the shear: free on the basis, an element of weight `n` in cohomological degree
`n`, with zero differential. -/
noncomputable def complex : SemifreeModule (groundAlgebra k).obj :=
  SemifreeModule.free _ fun i : Σ n, Module.Free.ChooseBasisIndex k (A.weight n) => degree i.1

/-- The element of the algebra given by coordinates. -/
noncomputable def ofCoords : A.complex.toDGModule.carrier →+ A.carrier :=
  show ((Σ n, Module.Free.ChooseBasisIndex k (A.weight n)) →₀ k) →+ A.carrier from
    A.basis.repr.symm.toLinearMap.toAddMonoidHom

/-- The coordinates of an element of the algebra. -/
noncomputable def toCoords : A.carrier →+ A.complex.toDGModule.carrier :=
  show A.carrier →+ ((Σ n, Module.Free.ChooseBasisIndex k (A.weight n)) →₀ k) from
    A.basis.repr.toLinearMap.toAddMonoidHom

theorem ofCoords_toCoords (a : A.carrier) : A.ofCoords (A.toCoords a) = a :=
  A.basis.repr.symm_apply_apply a

theorem toCoords_ofCoords (x : A.complex.toDGModule.carrier) : A.toCoords (A.ofCoords x) = x :=
  A.basis.repr.apply_symm_apply x

theorem ofCoords_smul (z : A.complex.toDGModule.Homog) {e : ℤ}
    (r : (groundAlgebra k).obj.carrier) (hr : r ∈ (groundAlgebra k).obj.deg e) :
    A.ofCoords (z.smul r hr).val = (show k from r) • A.ofCoords z.val :=
  map_smul A.basis.repr.symm (show k from r)
    (show (Σ n, Module.Free.ChooseBasisIndex k (A.weight n)) →₀ k from z.val)

/-- The differential vanishes. -/
theorem complex_d (x : A.complex.toDGModule.carrier) : A.complex.toDGModule.d x = 0 := by
  show SemifreeModule.extendD _ (fun _ => 0) x = 0
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i c =>
    rw [SemifreeModule.extendD_single, smul_zero, add_zero]
    exact Finsupp.single_zero i

/-- An element of weight `n` has the degree of that weight. -/
theorem toCoords_mem {n : ℕ} {a : A.carrier} (ha : a ∈ A.weight n) :
    A.toCoords a ∈ A.complex.toDGModule.deg (degree n) := by
  rintro ⟨m, i⟩
  show A.basis.repr a ⟨m, i⟩ ∈ groundDeg k (degree n - degree m)
  by_cases h : n = m
  · subst h
    simp [groundDeg]
  · rw [basis, DirectSum.IsInternal.collectedBasis_repr_of_mem_ne _ _ h ha]
    exact zero_mem _

/-- A homogeneous element is zero or has the weight that belongs to its degree. -/
theorem eq_zero_or_mem (z : A.complex.toDGModule.Homog) :
    z.val = 0 ∨ ∃ n : ℕ, z.degree = degree n ∧ A.ofCoords z.val ∈ A.weight n := by
  by_cases h : ∃ n : ℕ, z.degree = degree n
  · obtain ⟨n, hn⟩ := h
    refine Or.inr ⟨n, hn, ?_⟩
    have hz : ∀ i : Σ n, Module.Free.ChooseBasisIndex k (A.weight n), i.1 ≠ n →
        (show (Σ n, Module.Free.ChooseBasisIndex k (A.weight n)) →₀ k from z.val) i = 0 :=
      fun i hi => eq_zero_of_mem_groundDeg k (n := z.degree - degree i.1)
        (fun e => hi (degree_injective ((sub_eq_zero.1 e).symm.trans hn))) (z.mem i)
    show A.basis.repr.symm (show (Σ n, Module.Free.ChooseBasisIndex k (A.weight n)) →₀ k from
      z.val) ∈ A.weight n
    rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
    obtain rfl : i.1 = n := by
      by_contra h
      exact Finsupp.mem_support_iff.1 hi (hz i h)
    exact DirectSum.IsInternal.collectedBasis_mem _ _ i
  · push Not at h
    exact Or.inl (Finsupp.ext fun i => eq_zero_of_mem_groundDeg k (n := z.degree - degree i.1)
      (fun e => h i.1 (sub_eq_zero.1 e)) (z.mem i))

variable {A} {B C : WeightedAlgebra k} {p q : ℕ}

/-- The product of the inputs at the positions of `S`. -/
noncomputable def inputProduct (S : Finset (Fin p)) (x : Fin p → A.complex.toDGModule.Homog) :
    A.carrier :=
  ∏ a ∈ S, A.ofCoords (x a).val

/-- A product of homogeneous inputs is zero or has the weight that belongs to their total degree. -/
theorem inputProduct_eq_zero_or_mem (S : Finset (Fin p))
    (x : Fin p → A.complex.toDGModule.Homog) : inputProduct S x = 0 ∨
      ∃ n : ℕ, ∑ a ∈ S, (x a).degree = degree n ∧ inputProduct S x ∈ A.weight n := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Or.inr ⟨0, degree_zero.symm, SetLike.GradedOne.one_mem⟩
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, inputProduct, Finset.prod_insert ha, ← inputProduct]
    rcases ih with h | ⟨n, hn, h⟩
    · exact Or.inl (by rw [h, mul_zero])
    rcases A.eq_zero_or_mem (x a) with h' | ⟨m, hm, h'⟩
    · exact Or.inl (by rw [h', map_zero, zero_mul])
    · exact Or.inr ⟨m + n, by rw [hn, hm, degree_add], SetLike.GradedMul.mul_mem h' h⟩

/-- Regrouping inputs does not change the sign of their product: when two inputs of odd degree
change places, the product is zero. -/
theorem crossing_smul_inputProduct (α : Fin p → Option (Fin q)) (S : Finset (Fin p))
    (x : Fin p → A.complex.toDGModule.Homog) :
    ((crossing α S fun a => (x a).degree).negOnePow : ℤ) • inputProduct S x =
      inputProduct S x := by
  by_cases h : Even (crossing α S fun a => (x a).degree)
  · rw [Int.negOnePow_even _ h, Units.val_one, one_smul]
  suffices inputProduct S x = 0 by rw [this, smul_zero]
  obtain ⟨a, ha, b, hb, hab, hodd⟩ : ∃ a ∈ S, ∃ b ∈ S, a < b ∧
      Odd ((x a).degree * (x b).degree) := by
    by_contra hc
    push Not at hc
    refine h (Finset.even_sum _ fun a ha => Finset.even_sum _ fun b hb => ?_)
    split_ifs with hcr
    · exact Int.not_odd_iff_even.1 (hc a ha b hb hcr.1)
    · exact Even.zero
  have key : A.ofCoords (x a).val * A.ofCoords (x b).val = 0 := by
    rcases A.eq_zero_or_mem (x a) with h | ⟨m, hm, h⟩
    · rw [h, map_zero, zero_mul]
    rcases A.eq_zero_or_mem (x b) with h' | ⟨n, hn, h'⟩
    · rw [h', map_zero, mul_zero]
    rw [hm, hn, Int.odd_mul] at hodd
    exact A.odd_mul_odd (odd_of_odd_degree hodd.1) (odd_of_odd_degree hodd.2) h h'
  rw [inputProduct, ← Finset.mul_prod_erase S _ ha,
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hab.ne', hb⟩), ← mul_assoc, key, zero_mul]

theorem inputProduct_slot {S : Finset (Fin p)} {a : Fin p} (ha : a ∈ S)
    (x : Fin p → A.complex.toDGModule.Homog) (z : A.complex.toDGModule.Homog) :
    inputProduct S (DGModule.slot x a z) = A.ofCoords z.val * inputProduct (S.erase a) x := by
  rw [inputProduct, inputProduct, ← Finset.mul_prod_erase _ _ ha,
    show DGModule.slot x a z a = z from Function.update_self a z x]
  congr 1
  refine Finset.prod_congr rfl fun b hb => ?_
  rw [show DGModule.slot x a z b = x b from Function.update_of_ne (Finset.ne_of_mem_erase hb) z x]

/-- The multilinear map that multiplies the inputs and applies a map of algebras. -/
noncomputable def productMap (g : A ⟶ B) (S : Finset (Fin p)) :
    MultilinearMap (𝟙 (groundAlgebra k).obj) (fun _ : Fin p => A.complex.toDGModule) S
      B.complex.toDGModule where
  toFun x := B.toCoords (g.1 (inputProduct S x))
  mem' x := by
    rcases inputProduct_eq_zero_or_mem S x with h | ⟨n, hn, h⟩
    · rw [h, map_zero, map_zero]
      exact zero_mem _
    · rw [hn]
      exact B.toCoords_mem (g.2 n _ h)
  congr' h := congrArg (fun t => B.toCoords (g.1 t))
    (Finset.prod_congr rfl fun a ha => by rw [h a ha])
  map_add' {a} ha x n u v hu hv := by
    simp only [inputProduct_slot ha, map_add, add_mul]
  map_smul' {a} ha x e r hr := by
    rcases eq_or_ne e 0 with rfl | he
    · rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, inputProduct_slot ha]
      rw [ofCoords_smul, smul_mul_assoc, inputProduct, inputProduct, Finset.mul_prod_erase _
        (fun b => A.ofCoords (x b).val) ha, map_smul]
      exact map_smul B.basis.repr (show k from r) _
    · have hr0 : r = 0 := eq_zero_of_mem_groundDeg k he hr
      subst hr0
      rw [inputProduct_slot ha, ofCoords_smul]
      refine Eq.trans (?_ : _ = (0 : B.complex.toDGModule.carrier)) ?_
      · exact (congrArg (fun t => B.toCoords (g.1 (t * _))) (zero_smul k _)).trans (by simp)
      · exact (smul_zero _).symm.trans (congrArg (_ • ·)
          (zero_smul k (show (Σ n, Module.Free.ChooseBasisIndex k (B.weight n)) →₀ k from
            B.toCoords (g.1 (inputProduct S x)))).symm)
  d_apply' x := by
    rw [complex_d]
    refine (Finset.sum_eq_zero fun a ha => ?_).symm
    rw [inputProduct_slot ha, DGModule.Homog.boundary_val, complex_d]
    simp

/-- Composing products of products gives the product of all inputs. -/
theorem productMap_comp (g : A ⟶ B) (g' : B ⟶ C) {α : Fin p → Option (Fin q)}
    {T : Finset (Fin q)} {S : Finset (Fin p)} (hS : IsPreimage α T S)
    (x : Fin p → A.complex.toDGModule.Homog) :
    (MultilinearMap.comp (fun j => productMap g (fibre α j)) (productMap g' T) hS).toFun x =
      C.toCoords ((g ≫ g').1 (inputProduct S x)) := by
  change ((crossing α S fun a => (x a).degree).negOnePow : ℤ) •
    C.toCoords (g'.1 (∏ j ∈ T, B.ofCoords (B.toCoords (g.1 (inputProduct (fibre α j) x))))) = _
  have hprod : ∏ j ∈ T, B.ofCoords (B.toCoords (g.1 (inputProduct (fibre α j) x))) =
      g.1 (inputProduct S x) := by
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
  rw [hprod, ← map_zsmul, ← map_zsmul, ← map_zsmul, crossing_smul_inputProduct]
  rfl

/-- The product of one input is that input. -/
theorem productMap_id_singleton {S : Finset (Fin p)} {j : Fin p} (hS : S = {j})
    (x : Fin p → A.complex.toDGModule.Homog) : (productMap (𝟙 A) S).toFun x = (x j).val := by
  subst hS
  show A.toCoords (inputProduct {j} x) = _
  rw [inputProduct, Finset.prod_singleton]
  exact A.toCoords_ofCoords _

variable (A) in
/-- The tuple `(A, …, A)` at the positions of a pointed finite set. -/
noncomputable abbrev tuple (s : FinPtd.{u + 1}) : SemifreeOperators (groundAlgebra k) :=
  ⟨FinPtd.of s.card, fun _ => A.complex⟩

variable (k)

/-- The functor that takes an algebra `A` and a pointed finite set to the tuple `(A, …, A)` of
complexes, and a map of algebras and a pointed map to the products over the fibres. -/
noncomputable def operators :
    WeightedAlgebra k × FinPtd.{u + 1} ⥤ SemifreeOperators (groundAlgebra k) where
  obj P := P.1.tuple P.2
  map {P Q} F :=
    ⟨{ algHom := 𝟙 _, indexHom := F.2, maps := fun j => productMap F.1 (fibre F.2 j) }, rfl⟩
  map_id P := Subtype.ext <| ModuleTuple.Hom.ext rfl rfl fun j x =>
    productMap_id_singleton (A := P.1) (ModuleTuple.fibre_id (n := FinPtd.of.{u} P.2.card) j) x
  map_comp {P Q W} F G := Subtype.ext <| ModuleTuple.Hom.ext (Category.id_comp _).symm rfl
    fun l x => by
      let α : (FinPtd.of.{u} P.2.card) ⟶ FinPtd.of Q.2.card := F.2
      let β : (FinPtd.of.{u} Q.2.card) ⟶ FinPtd.of W.2.card := G.2
      exact (productMap_comp F.1 G.1 (isPreimage_fibre α β l) x).symm

/-- The shears, as tuples of complexes over the pairs of a pointed finite set and an algebra. -/
noncomputable def family :
    NFin.{u + 1} ⊗ (nerve (WeightedAlgebra k) : SSet.{u + 1}) ⟶ (Vect k : SSet.{u + 1}) :=
  { app := fun d => ↾fun (y : ComposableArrows FinPtd.{u + 1} d.unop.len ×
        ComposableArrows (WeightedAlgebra k) d.unop.len) =>
      (Functor.prod' y.2 y.1 ⋙ operators k :
        ComposableArrows (SemifreeOperators (groundAlgebra k)) d.unop.len)
    naturality := fun _ _ _ => rfl } ≫ constantForms (groundSemifree k)

/-- The complexes of the algebras lie over the pointed finite set. -/
theorem family_comp_proj : family k ≫ vectProj k = fst _ _ := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (constantForms_comp_toNFin (groundSemifree k))).trans ?_
  rfl

variable {k}

/-- An inert map gives a coCartesian edge between the tuples of an algebra. -/
theorem isCoCartesianEdge_family [CharZero k] (A : WeightedAlgebra k) {a b : FinPtd.{u + 1}}
    (α : a ⟶ b) (hα : FinPtd.IsInert α) : IsCoCartesianEdge (vectProj k)
      ((family k).app (op ⦋1⦌) (ComposableArrows.mk₁ α, ComposableArrows.mk₁ (𝟙 A))) := by
  let F : (A.tuple a : SemifreeOperators (groundAlgebra k)) ⟶ A.tuple b :=
    (operators k).map (X := (A, a)) (Y := (A, b)) (𝟙 A, α)
  have hval : (family k).app (op ⦋1⦌) (ComposableArrows.mk₁ α, ComposableArrows.mk₁ (𝟙 A)) =
      (constantForms (groundSemifree k)).app (op ⦋1⦌) (ComposableArrows.mk₁ F) :=
    congrArg ((constantForms (groundSemifree k)).app (op ⦋1⦌))
      (ComposableArrows.ext₁ (F := (Functor.prod' (ComposableArrows.mk₁ (𝟙 A))
        (ComposableArrows.mk₁ α) ⋙ operators k :
          ComposableArrows (SemifreeOperators (groundAlgebra k)) 1)) rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
  choose s hs hu using hα
  have hfib : ∀ j : Fin b.card, fibre F.1.indexHom j = {s j} := fun j => by
    ext i
    exact ⟨fun h => Finset.mem_singleton.2 (hu j i ((mem_fibre (α := α)).1 h)),
      fun h => (mem_fibre (α := α)).2 (Finset.mem_singleton.1 h ▸ hs j)⟩
  refine (congrArg (IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k)))) hval).mpr ?_
  have key := @isCoCartesianEdge_constantForms_app k _ (groundSemifree k) (A.tuple a) (A.tuple b)
    _ F s hfib
  refine key (fun _ => Equiv.refl _) (fun _ _ => rfl) fun j i => ?_
  refine (productMap_id_singleton (A := A) (j := s j) (hfib j) _).trans ?_
  exact congrArg DGModule.Homog.val
    (genTuple_gensSingleEquiv (A.tuple a).obj (s j) (hfib j) i)

/-- The shears are commutative algebra objects. -/
theorem range_family_le [CharZero k] : SSet.Subcomplex.range (curry (family k)) ≤
    operadAlgebras (𝟙 NFin.{u + 1}) (vectProj k) := by
  refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun v => ?_)
  · rw [← curry_natural_right, family_comp_proj]
    exact (congrArg curry (Category.comp_id _).symm).trans
      (Monadicity.curry_fst_eq_const (𝟙 NFin.{u + 1}))
  obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective v
  refine (congrArg (IsOperadMap _ _) (Monadicity.homVertexEquiv_symm_curry_app
    (family k) (nerveEquiv.symm A))).mpr ?_
  have hFq : (lift (𝟙 NFin.{u + 1}) (SSet.const (nerveEquiv.symm A)) ≫ family k) ≫
      vectProj k = 𝟙 NFin.{u + 1} := by
    rw [Category.assoc, family_comp_proj, lift_fst]
  refine ⟨hFq, fun e he => ?_⟩
  obtain ⟨a, b, α, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hc : (SSet.const (nerveEquiv.symm A) :
      NFin.{u + 1} ⟶ (nerve (WeightedAlgebra k) : SSet.{u + 1})).app (op ⦋1⦌)
        (ComposableArrows.mk₁ α) = ComposableArrows.mk₁ (𝟙 A) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hsec := (lift_comp_app (𝟙 NFin.{u + 1}) (SSet.const (nerveEquiv.symm A))
    (family k) (op ⦋1⦌) (ComposableArrows.mk₁ α)).trans
      (congrArg (fun t => (family k).app (op ⦋1⦌) (ComposableArrows.mk₁ α, t)) hc)
  refine ⟨?_, ?_⟩
  · exact (congrArg NFin.IsInertEdge
      (comp_app_of_comp_eq hFq (op ⦋1⦌) (ComposableArrows.mk₁ α))).mpr he.1
  · exact (congrArg (IsCoCartesianEdge (vectProj k)) hsec).mpr (isCoCartesianEdge_family A α he.1)

variable (k) in
/-- The **shear** `A♮` of a commutative algebra `A` with nonnegative weights: the commutative dg
algebra that is `A` with the elements of weight `n` in cohomological degree `n` and with zero
differential.  It is functorial in maps that keep weights.

See more: ben-zvi-sakellaridis-venkatesh-relative p.133
Convention: weights are counted so that nonnegative ones give a coconnective algebra, as on the cited page; the general shear of its p. 35 puts the part on which the group acts with weight `i` in cohomological degree `-i`. -/
noncomputable def shear [CharZero k] : (nerve (WeightedAlgebra k) : SSet.{u + 1}) ⟶
    commutativeAlgebras (vectProj k) :=
  SSet.Subcomplex.lift (curry (family k)) range_family_le

/-- The **coaffine stack** `Spec A♮` of a commutative algebra `A` with nonnegative weights over a
field of characteristic zero: the functor of points represented by its shear `A♮`.  The points over
a connective commutative dg algebra `B` form the space of maps `A♮ ⟶ B` of commutative dg algebras.

See more: ben-zvi-sakellaridis-venkatesh-relative p.133
See more: standard textbooks
Convention: commutative dg algebras are the commutative algebra objects of the infinity-category of complexes, so maps between them are derived; a functor to spaces is given by its left fibration over the connective ones, the algebras of affine derived schemes. -/
noncomputable def coaffineStack [CharZero k] (A : WeightedAlgebra k) :
    SSet.LFib (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) :=
  ⟨Over.mk ((pointFibreProduct (LanglandsSpectral.connectiveAlgebrasMap k)
    ((shear k).app _ (nerveEquiv.symm A))).ι ≫ fst _ _),
    have : SSet.InnerFibration (vectProj k) :=
      let : Algebra ℚ k := DivisionRing.toRatAlgebra
      (isSymmetricMonoidal_modProj (groundSemifree k)).isCoCartesianFibration.1
    have := quasicategory_commutativeAlgebras (q := vectProj k)
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (isPullback_fibreProduct _ _).flip (altSlice.leftFibrations_forget _)⟩

end WeightedAlgebra

end ComplementaryLemmas
