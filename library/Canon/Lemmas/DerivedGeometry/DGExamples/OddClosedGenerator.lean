import Canon.DerivedGeometry.DG.Algebra
import Canon.Lemmas.DerivedGeometry.DGExamples.OddGenerator
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology

/-!
# An animated algebra with a homotopy group in degree one

The dual numbers with `ε` in degree one and no differential are semifree on one odd generator;
the homotopy groups of their animated algebra are `ℚ` in degrees zero and one and vanish above.

* `DerivedGeometry.DGExamples.closedOddVertex`: this animated algebra.
* `DerivedGeometry.DGExamples.nontrivial_homotopyGroup_one`,
  `DerivedGeometry.DGExamples.subsingleton_homotopyGroup_closedOdd`: its homotopy groups.
* `DerivedGeometry.DGExamples.finiteType_piZero_closedOdd`,
  `DerivedGeometry.DGExamples.finite_homotopyGroup_closedOdd`: they are finitely generated.
-/

noncomputable section

namespace DerivedGeometry.DGExamples

open CategoryTheory Simplicial Opposite CommDGAlgCat animatedAlgebras

/-- The dual numbers with `ε` in degree `1` and differential zero. -/
def closedOddDual : CommDGAlgCat.{0} ℚ where
  obj :=
    { carrier := DualNumber ℚ
      deg := oddGrading
      d := 0
      d_mem := fun _ => zero_mem _
      d_d := fun _ => rfl
      d_mul := fun _ _ => by simp }
  property {_ _ _ _} hx hy := oddDual.property hx hy

/-- They are semifree on one odd generator. -/
theorem isSemifree_closedOddDual : IsSemifree closedOddDual := by
  classical
  let J := {e : PUnit.{1} →₀ ℕ // ∀ i : PUnit.{1}, Odd 1 → e i ≤ 1}
  let v : J → DualNumber ℚ := fun e => orderedMonomial (fun _ : PUnit.{1} => DualNumber.eps) e.1
  have hv : ∀ e : J, v e = DualNumber.eps ^ (e.1 PUnit.unit) := fun e => by
    simp only [v, orderedMonomial]
    by_cases h : e.1 PUnit.unit = 0
    · have : e.1 = 0 := Finsupp.ext fun _ => h
      simp [this]
    · have : e.1.support = {PUnit.unit} := by ext; simpa using h
      simp [this]
  let f : Fin 2 ≃ J :=
    { toFun := fun j => ⟨Finsupp.single PUnit.unit j.1, fun _ _ => by
        rw [Finsupp.single_eq_same]; omega⟩
      invFun := fun e => ⟨e.1 PUnit.unit, Nat.lt_succ_of_le (e.2 _ odd_one)⟩
      left_inv := fun j => by ext; simp
      right_inv := fun e => Subtype.ext (Finsupp.ext fun i => by simp) }
  have hl : LinearIndependent ℚ v := by
    rw [← linearIndependent_equiv f, Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_two, Function.comp_apply, hv] at hg
    have h0 := congrArg TrivSqZeroExt.fst hg
    have h1 := congrArg TrivSqZeroExt.snd hg
    simp [f] at h0 h1
    exact Fin.forall_fin_two.2 ⟨h0, h1⟩
  have hs : ⊤ ≤ Submodule.span ℚ (Set.range v) := fun x _ => by
    have : x = x.fst • v (f 0) + x.snd • v (f 1) := by
      rw [hv, hv]
      ext <;> simp [f]
    rw [this]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  exact ⟨PUnit, inferInstance, fun _ => DualNumber.eps, fun _ => 1, fun _ => oddEps_mem,
    fun _ _ => DualNumber.eps_mul_eps,
    Module.Basis.mk hl hs, fun e => Module.Basis.mk_apply hl hs e⟩

/-- Their vertex among semifree algebras. -/
def closedOddAlgebra : (DGAlgebra ℚ) _⦋0⦌ :=
  CoherentNerve.ofOrderFunctor ((Functor.const (ULift.{0} (Fin 1))).obj
    (show (semifreeAlgebras ℚ).Obj from ⟨closedOddDual, isSemifree_closedOddDual⟩))

/-- Their animated algebra. -/
def closedOddVertex : (animatedAlgebras ℚ) _⦋0⦌ :=
  (toAnimated ℚ).app (op ⦋0⦌) closedOddAlgebra

/-- Every element is a cycle. -/
theorem closedOdd_d (x : closedOddDual.obj.carrier) : closedOddDual.obj.d x = 0 :=
  rfl

/-- The homotopy group of degree one is not zero. -/
theorem nontrivial_homotopyGroup_one :
    Nontrivial (homotopyGroup 1 closedOddVertex (0 : Fin 1)) := by
  let c : homogeneousCycles closedOddDual ((1 : ℕ) : ℤ) :=
    ⟨(DualNumber.eps : DualNumber ℚ), oddEps_mem, rfl⟩
  have hc : toHomologyModule closedOddDual ((1 : ℕ) : ℤ) c ≠ 0 := fun h => by
    obtain ⟨w, -, hw⟩ := (toHomologyModule_eq_zero_iff c).1 h
    exact one_ne_zero ((congrArg TrivSqZeroExt.snd hw).symm : (1 : ℚ) = 0)
  let e := homotopyGroupEquiv closedOddAlgebra (0 : Fin 1) 1
  exact ⟨⟨e (toHomologyModule closedOddDual ((1 : ℕ) : ℤ) c), 0,
    fun h => hc (e.injective (h.trans e.map_zero.symm))⟩⟩

/-- The homotopy groups of degree at least two vanish. -/
theorem subsingleton_homotopyGroup_closedOdd {n : ℕ} (hn : 1 < n) :
    Subsingleton (homotopyGroup n closedOddVertex (0 : Fin 1)) := by
  suffices h : Subsingleton (closedOddDual.homologyModule (n : ℤ)) from
    @Function.Injective.subsingleton _ _ _
      (homotopyGroupEquiv closedOddAlgebra (0 : Fin 1) n).symm.injective h
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := toHomologyModule_surjective (A := closedOddDual) _ x
  obtain ⟨b, rfl⟩ := toHomologyModule_surjective (A := closedOddDual) _ y
  have h : ∀ c : homogeneousCycles closedOddDual (n : ℤ), c = 0 := fun c =>
    Subtype.ext ((Submodule.mem_bot ℚ).1
      ((oddGrading_eq_bot (n := (n : ℤ)) (by omega) (by omega)).le c.2.1))
  rw [h a, h b]

/-- The algebra of components is of finite type over the rationals. -/
theorem finiteType_piZero_closedOdd :
    Algebra.FiniteType ℚ ((piZeroChain closedOddVertex).obj (0 : Fin 1)) :=
  Algebra.FiniteType.of_surjective (Algebra.ofId ℚ _) fun c => by
    obtain ⟨a, rfl⟩ := surjective_piZeroClass closedOddAlgebra (0 : Fin 1) c
    obtain ⟨q, hq⟩ := a.2.1
    refine ⟨q, ?_⟩
    have ha : a = algebraMap ℚ (zeroCycles closedOddDual) q := Subtype.ext hq.symm
    exact ((congrArg (piZeroClass closedOddAlgebra (0 : Fin 1)) ha).trans
      ((piZeroClass closedOddAlgebra (0 : Fin 1)).commutes q)).symm

/-- In degrees zero and one every cycle is a multiple of one. -/
theorem exists_generator {n : ℕ} (hn : n ≤ 1) :
    ∃ g : homogeneousCycles closedOddDual (n : ℤ),
      ∀ c : homogeneousCycles closedOddDual (n : ℤ),
        ∃ a : zeroCycles closedOddDual, c.1 = g.1 * a.1 := by
  have key : ∀ y : DualNumber ℚ, y.fst = 0 →
      y = DualNumber.eps * algebraMap ℚ (DualNumber ℚ) y.snd := fun y hy => by
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.snd_mul, hy]
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · exact ⟨homogeneousOfZero 1, fun c => ⟨⟨c.1, c.2⟩, (one_mul _).symm⟩⟩
  · exact ⟨⟨(DualNumber.eps : DualNumber ℚ), oddEps_mem, rfl⟩, fun c =>
      ⟨algebraMap ℚ (zeroCycles closedOddDual) (show DualNumber ℚ from c.1).snd,
        key _ (mem_oddGrading_one.1 c.2.1)⟩⟩

set_option synthInstance.maxHeartbeats 100000 in
/-- If every cycle of degree `n` is a multiple of one by a cycle of degree zero, a single class
generates the homotopy group over the components. -/
theorem finite_homotopyGroup_of_generator {k : Type} [CommRing k] [Algebra ℚ k]
    {m : SimplexCategoryᵒᵖ} (σ : (DGAlgebra k).obj m) (i : Fin (m.unop.len + 1)) (n : ℕ)
    (g : homogeneousCycles (simplexAlgebra σ i).1 (n : ℤ))
    (hg : ∀ c : homogeneousCycles (simplexAlgebra σ i).1 (n : ℤ),
      ∃ a : zeroCycles (simplexAlgebra σ i).1, c.1 = g.1 * a.1) :
    Module.Finite ((piZeroChain ((toAnimated k).app m σ)).obj i)
      (homotopyGroup n ((toAnimated k).app m σ) i) := by
  refine Module.Finite.of_surjective (LinearMap.toSpanSingleton
    ((piZeroChain ((toAnimated k).app m σ)).obj i) _
      (homotopyGroupEquiv σ i n (toHomologyModule (simplexAlgebra σ i).1 (n : ℤ) g))) fun x => ?_
  obtain ⟨h, rfl⟩ := (homotopyGroupEquiv σ i n).surjective x
  obtain ⟨c, rfl⟩ := toHomologyModule_surjective (A := (simplexAlgebra σ i).1) (n : ℤ) h
  obtain ⟨a, ha⟩ := hg c
  have e : toHomologyModule (simplexAlgebra σ i).1 (n : ℤ) c =
      zeroCycleClass (simplexAlgebra σ i).1 a •
        toHomologyModule (simplexAlgebra σ i).1 (n : ℤ) g :=
    (congrArg _ (Subtype.ext ha)).trans (toHomologyModule_mul (n : ℤ) g a)
  refine ⟨piZeroEquiv σ i (zeroCycleClass (simplexAlgebra σ i).1 a), ?_⟩
  rw [e]
  exact (homotopyGroupEquiv_smul σ i n _ _).symm

/-- In each degree a single class generates the homotopy group over the components. -/
theorem finite_homotopyGroup_closedOdd (n : ℕ) :
    Module.Finite ((piZeroChain closedOddVertex).obj (0 : Fin 1))
      (homotopyGroup n closedOddVertex (0 : Fin 1)) := by
  by_cases hn : 1 < n
  · have := subsingleton_homotopyGroup_closedOdd hn
    exact Module.Finite.of_finite
  obtain ⟨g, hg⟩ := exists_generator (n := n) (by omega)
  unfold closedOddVertex
  exact finite_homotopyGroup_of_generator (m := op ⦋0⦌) closedOddAlgebra (0 : Fin 1) n g hg

end DerivedGeometry.DGExamples

end
