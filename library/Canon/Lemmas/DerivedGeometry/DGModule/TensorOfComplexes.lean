import Canon.DerivedGeometry.AmpleSheaf
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.InertMaps
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeDualMaps
import Canon.Lemmas.DerivedGeometry.DGModule.TensorColours

/-!
# The tensor product of complexes, on generators

The tensor product of two semifree modules in the infinity-category of modules is their tensor
product as dg modules.  Over the ground ring this is the complex on the pairs of generators with
added degrees and the Koszul rule for the differential.

## Main results

* `DerivedGeometry.isTensorOf_pairTensor`: the tensor product of two modules.
* `DerivedGeometry.pairTensor_differential`: the differential over the ground ring.
* `DerivedGeometry.exists_isTensorOf_complex`: the tensor product of two complexes.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat SSet DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A strict edge lies over its map of positions. -/
theorem modProj_strictEdge {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {X Y : SemifreeOperators R.1} (F : X ⟶ Y) :
    (modProj (algebraVertex R)).app _ (strictEdge R F).edge =
      ComposableArrows.mk₁ ((SemifreeOperators.toFinPtd R.1).map F) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (constantForms_comp_toNFin R) (op ⦋1⦌))
    (ComposableArrows.mk₁ F)).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem constantForms_oneOperators {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (M : SemifreeModule R.1.obj) :
    (constantForms R).app (op ⦋0⦌) (nerveEquiv.symm (oneOperators R M)) = (moduleObject R M).1 :=
  Subtype.ext (congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌))
    (ComposableArrows.ext₀ (F := _) (G := _) rfl))

/-- An edge with its end renamed. -/
theorem exists_edge_of_eq {V : SSet.{u + 1}} {a b c : V _⦋0⦌} (e : Edge a b) (h : b = c) :
    ∃ e' : Edge a c, e'.edge = e.edge := by
  subst h
  exact ⟨e, rfl⟩

/-- Over the ground ring a multilinear map that sends the generators in one input to generators
relabels the combinations there. -/
theorem apply_slot_eq_mapDomain {p : ℕ} {P : Fin p → SemifreeModule (groundAlgebra k).obj}
    {S : Finset (Fin p)} {T : SemifreeModule (groundAlgebra k).obj}
    (μ : MultilinearMap (𝟙 (groundAlgebra k).obj) (fun a => (P a).toDGModule) S T.toDGModule)
    {a : Fin p} (ha : a ∈ S) (x : ∀ b, ((P b).toDGModule).Homog) (g : (P a).basis → T.basis)
    (hg : ∀ j, μ.toFun (DGModule.slot x a ((P a).gen j)) = (T.gen (g j)).val)
    {n : ℤ} (l : (P a).basis →₀ k) (hl : l ∈ (P a).degSubgroup n) :
    μ.toFun (DGModule.slot x a ⟨n, l, hl⟩) = (l.mapDomain g : T.basis →₀ k) := by
  have hdec : (⟨l, hl⟩ : (P a).toDGModule.deg n) = ∑ j ∈ l.support,
      ⟨Finsupp.single j (l j), (P a).single_mem (hl j) (sub_add_cancel _ _)⟩ := by
    refine Subtype.ext ?_
    rw [AddSubgroup.val_finsetSum]
    exact l.sum_single.symm
  refine (congrArg (μ.inSlot ha x n) hdec).trans ((map_sum _ _ _).trans ?_)
  refine Finset.sum_congr rfl fun j hj => ?_
  have hn : n - (P a).degree j = 0 := by
    by_contra h
    exact Finsupp.mem_support_iff.1 hj (eq_zero_of_mem_groundDeg k h (hl j))
  have hr : l j ∈ (groundAlgebra k).obj.deg 0 := hn ▸ hl j
  let y := DGModule.slot x a ((P a).gen j)
  have e : DGModule.slot y a ((y a).smul (l j) hr) = DGModule.slot x a
      ⟨n, Finsupp.single j (l j), (P a).single_mem (hl j) (sub_add_cancel _ _)⟩ := by
    rw [show y a = (P a).gen j from Function.update_self _ _ _, DGModule.slot,
      show y = Function.update x a ((P a).gen j) from rfl, Function.update_idem]
    refine congrArg (Function.update x a) (DGModule.Homog.ext ?_ ?_)
    · exact (zero_add _).trans (sub_eq_zero.1 hn).symm
    · change l j • Finsupp.single j (1 : k) = Finsupp.single j (l j)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  refine (congrArg μ.toFun e).symm.trans ((μ.map_smul' ha y (l j) hr).trans ?_)
  rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
  refine (congrArg _ (hg j)).trans ?_
  change l j • Finsupp.single (g j) (1 : k) = Finsupp.single (g j) (l j)
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The differential of the tensor product of two complexes, on pairs of generators. -/
theorem pairTensor_differential (M N : SemifreeModule (groundSemifree k).1.obj) (i : M.basis)
    (j : N.basis) :
    (pairTensor M N).differential (pairGens M N i j Finset.univ) =
      ((M.differential i).mapDomain fun i' => pairGens M N i' j Finset.univ) +
        ((M.degree i).negOnePow : ℤ) •
          ((N.differential j).mapDomain fun j' => pairGens M N i j' Finset.univ) := by
  let P := (pairTuple M N).obj
  let μ := semifreeTensorMap (𝟙 (groundAlgebra k).obj) P Finset.univ
  let g : Gens P Finset.univ := pairGens M N i j Finset.univ
  have hμ : μ.toFun (genTuple g) = _ := semifreeTensorMap_genTuple _ P Finset.univ g
  refine (SemifreeModule.d_gen (M := pairTensor M N) g).symm.trans
    ((congrArg _ hμ).symm.trans ((μ.d_apply' _).trans ((Fin.sum_univ_two _).trans ?_)))
  have g0 : genTuple g 0 = M.gen i := genTuple_of_mem g (Finset.mem_univ _)
  have g1 : genTuple g 1 = N.gen j := genTuple_of_mem g (Finset.mem_univ _)
  have b0 : (genTuple g 0).boundary = ⟨M.degree i - 1, M.differential i,
      fun b => M.differential_mem i b⟩ := by
    rw [g0]
    exact DGModule.Homog.ext rfl (M.d_gen i)
  have b1 : (genTuple g 1).boundary = ⟨N.degree j - 1, N.differential j,
      fun b => N.differential_mem j b⟩ := by
    rw [g1]
    exact DGModule.Homog.ext rfl (N.d_gen j)
  have B0 : before (Finset.univ : Finset (Fin 2)) 0 (fun c => (genTuple g c).degree) = 0 := by
    rw [before, Fin.sum_univ_two]
    simp
  have B1 : before (Finset.univ : Finset (Fin 2)) 1 (fun c => (genTuple g c).degree) =
      M.degree i := by
    rw [before, Fin.sum_univ_two]
    simp only [show (0 : Fin 2) < 1 by decide, show ¬ (1 : Fin 2) < 1 by decide, if_true, if_false,
      add_zero]
    exact congrArg DGModule.Homog.degree g0
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [B0, b0, Int.negOnePow_zero, Units.val_one, one_smul]
    refine apply_slot_eq_mapDomain (P := P) μ (a := 0) (Finset.mem_univ _) _
      (fun i' => pairGens M N i' j Finset.univ) (fun i' => ?_) _ _
    refine (μ.congr' fun (c : Fin 2) _ => ?_).trans (semifreeTensorMap_genTuple _ P
      Finset.univ (pairGens M N i' j Finset.univ))
    match c with
    | 0 =>
      refine (Function.update_self (0 : Fin 2) _ _).trans ?_
      exact (genTuple_pairGens M N i' j (Finset.mem_univ _) (Finset.mem_univ _)).1.symm
    | 1 =>
      refine ((Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide) _ _).trans g1).trans ?_
      exact (genTuple_pairGens M N i' j (Finset.mem_univ _) (Finset.mem_univ _)).2.symm
  · rw [B1, b1]
    refine congrArg (((M.degree i).negOnePow : ℤ) • ·) ?_
    refine apply_slot_eq_mapDomain (P := P) μ (a := 1) (Finset.mem_univ _) _
      (fun j' => pairGens M N i j' Finset.univ) (fun j' => ?_) _ _
    refine (μ.congr' fun (c : Fin 2) _ => ?_).trans (semifreeTensorMap_genTuple _ P
      Finset.univ (pairGens M N i j' Finset.univ))
    match c with
    | 0 =>
      refine ((Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide) _ _).trans g0).trans ?_
      exact (genTuple_pairGens M N i j' (Finset.mem_univ _) (Finset.mem_univ _)).1.symm
    | 1 =>
      refine (Function.update_self (1 : Fin 2) _ _).trans ?_
      exact (genTuple_pairGens M N i j' (Finset.mem_univ _) (Finset.mem_univ _)).2.symm

variable [Algebra ℚ k]

/-- A strict map into one module that sends tuples of generators to generators gives a coCartesian
edge. -/
theorem exists_edge_of_gens {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {X : SemifreeOperators R.1} {T : SemifreeModule R.1.obj} (F : X ⟶ oneOperators R T)
    (b : ∀ j, ((oneOperators R T).obj j).basis ≃ Gens X.obj (fibre F.1.indexHom j))
    (hb : ∀ j i, (F.1.maps j).value (genTuple (b j i)) = ((oneOperators R T).obj j).gen i) :
    ∃ e : Edge ((constantForms R).app (op ⦋0⦌) (nerveEquiv.symm X)) (moduleObject R T).1,
      IsCoCartesianEdge (modProj (algebraVertex R)) e.edge ∧
        (modProj (algebraVertex R)).app _ e.edge =
          ComposableArrows.mk₁ ((SemifreeOperators.toFinPtd R.1).map F) := by
  obtain ⟨e, he⟩ := exists_edge_of_eq (strictEdge R F) (constantForms_oneOperators T)
  refine ⟨e, ?_, ?_⟩
  · rw [he]
    exact isCoCartesianEdge_strictEdge R F b hb
  · rw [he]
    exact modProj_strictEdge F

/-- **The tensor product of two modules** in the infinity-category is that of dg modules. -/
theorem isTensorOf_pairTensor {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (M N : SemifreeModule R.1.obj) :
    IsTensorOf (modProj (algebraVertex R)) ![(moduleObject R M).1, (moduleObject R N).1]
      (moduleObject R (pairTensor M N)).1 := by
  refine ⟨(constantForms R).app (op ⦋0⦌) (nerveEquiv.symm (pairTuple M N)), fun i => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := exists_tupleProjection_gensEquiv (pairTuple M N) i
    obtain ⟨e, he, he'⟩ := exists_edge_of_gens _ b hb
    fin_cases i
    · exact ⟨e, he, he'⟩
    · exact ⟨e, he, he'⟩
  · obtain ⟨b, hb⟩ := exists_pairMul_gensEquiv M N
    exact exists_edge_of_gens _ b hb

/-- **The tensor product of two complexes** is the complex on the pairs of generators, with added
degrees and the differential `d(x ⊗ y) = dx ⊗ y + (-1)^|x| x ⊗ dy`. -/
theorem exists_isTensorOf_complex (M N : SemifreeModule (groundSemifree k).1.obj) :
    ∃ (T : SemifreeModule (groundSemifree k).1.obj) (e : M.basis × N.basis ≃ T.basis),
      IsTensorOf (vectProj k) ![(moduleObject (groundSemifree k) M).1,
          (moduleObject (groundSemifree k) N).1] (moduleObject (groundSemifree k) T).1 ∧
        ∀ i j, T.degree (e (i, j)) = M.degree i + N.degree j ∧
          T.differential (e (i, j)) = (M.differential i).mapDomain (fun i' => e (i', j)) +
            ((M.degree i).negOnePow : ℤ) •
              (N.differential j).mapDomain fun j' => e (i, j') :=
  ⟨pairTensor M N,
    { toFun := fun p => pairGens M N p.1 p.2 Finset.univ
      invFun := fun g => (g ⟨0, Finset.mem_univ _⟩, g ⟨1, Finset.mem_univ _⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => pairGens_ext rfl rfl },
    isTensorOf_pairTensor M N, fun i j => ⟨pairTensor_degree M N i j,
      pairTensor_differential M N i j⟩⟩

end DerivedGeometry
