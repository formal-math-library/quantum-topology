import Canon.Lemmas.DerivedGeometry.DG.MultilinearPostcomp
import Canon.Lemmas.DerivedGeometry.DG.TupleTensorEdges
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint

/-!
# CoCartesian edges to free modules on one generator

Along a pointed map over whose target position a tuple of semifree modules has one tuple of
generators, of degree `m`, the tensor product is free on one generator of degree `m`.  So the
tuple has a coCartesian edge over that map to the free module.

## Main results

* `DerivedGeometry.exists_edge_to_free`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : {A : CommDGAlgCat.{u} k // IsSemifree A}}
  {n : ℕ} (M : Fin n → SemifreeModule R.1.obj) {m : ℤ}

/-- A module with one generator is free on it. -/
theorem exists_quasiIso_free {A : DGAlgCat.{u} k} (T : SemifreeModule A)
    (hT : ∀ i j : T.basis, i = j) (i₀ : T.basis) (hm : T.degree i₀ = m) :
    ∃ g : T.toDGModule ⟶ (SemifreeModule.free A fun _ : PUnit.{u + 1} => m).toDGModule,
      DGModule.quasiIsomorphisms A g := by
  let F := SemifreeModule.free A fun _ : PUnit.{u + 1} => m
  let v : T.basis → F.toDGModule.carrier := fun _ => (F.gen PUnit.unit).val
  have hd0 : ∀ i, T.differential i = 0 := fun i => Finsupp.ext fun j => by
    by_contra h
    exact lt_irrefl _ ((hT j i) ▸ T.rank_lt i j h : T.rank i < T.rank i)
  have hdeg : ∀ i, T.degree i = m := fun i => hT i₀ i ▸ hm
  let g := T.lift (N := F.toDGModule) v (fun i => by rw [hdeg i]; exact (F.gen PUnit.unit).mem)
    fun i => by
      rw [hd0, map_zero]
      exact (F.d_gen PUnit.unit).trans rfl
  have hg : ∀ (c : A.carrier), g.toLinearMap (Finsupp.single i₀ c : T.basis →₀ A.carrier) =
      (Finsupp.single PUnit.unit c : PUnit.{u + 1} →₀ A.carrier) := fun c =>
    (Finsupp.linearCombination_single _ _ _).trans
      ((Finsupp.smul_single' _ _ _).trans (congrArg _ (mul_one _)))
  have hx : ∀ x : T.basis →₀ A.carrier, x = Finsupp.single i₀ (x i₀) := fun x =>
    Finsupp.ext fun j => by rw [hT j i₀, Finsupp.single_eq_same]
  have hy : ∀ y : PUnit.{u + 1} →₀ A.carrier, y = Finsupp.single PUnit.unit (y PUnit.unit) :=
    fun y => Finsupp.ext fun j => Finsupp.single_eq_same.symm
  refine ⟨g, DGModule.quasiIsomorphisms_of_bijective ⟨fun x x' h => ?_, fun y => ?_⟩
    fun d y hd => ?_⟩
  · refine (hx x).trans (Eq.trans ?_ (hx x').symm)
    exact congrArg _ (Finsupp.single_injective PUnit.unit ((hg _).symm.trans
      ((congrArg g.toLinearMap (hx x).symm).trans (h.trans
        ((congrArg g.toLinearMap (hx x')).trans (hg _))))))
  · exact ⟨_, (hg _).trans (hy y).symm⟩
  · exact ⟨_, T.single_mem (hd PUnit.unit) (by rw [hdeg]; exact sub_add_cancel d m),
      (hg _).trans (hy y).symm⟩

/-- The tuple of modules `M`, as a vertex of the modules over `R`. -/
abbrev operatorsVertex : (Mod (algebraVertex R) : SSet.{u + 1}) _⦋0⦌ :=
  (constantForms R).app (op ⦋0⦌) (ComposableArrows.mk₀ ⟨FinPtd.of n, M⟩)

/-- One free module, as a vertex of the modules over `R`. -/
abbrev freeVertex (m : ℤ) : (Mod (algebraVertex R) : SSet.{u + 1}) _⦋0⦌ :=
  (constantForms R).app (op ⦋0⦌) (ComposableArrows.mk₀ ⟨FinPtd.of 1,
    fun _ => SemifreeModule.free R.1.obj fun _ : PUnit.{u + 1} => m⟩)

end DerivedGeometry

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {R : {A : CommDGAlgCat.{u} k // IsSemifree A}}
  {n : ℕ} (M : Fin n → SemifreeModule R.1.obj) {m : ℤ}

/-- Over a pointed map whose fibre has one tuple of generators, of degree `m`, a tuple has a
coCartesian edge to the free module on one generator of degree `m`. -/
theorem exists_edge_to_free (α : FinPtd.of.{u} n ⟶ FinPtd.of 1)
    (hS : ∀ i j : Gens M (fibre α (0 : Fin 1)), i = j) (i₀ : Gens M (fibre α (0 : Fin 1)))
    (hm : ∑ a : fibre α (0 : Fin 1), (M a.1).degree (i₀ a) = m) :
    ∃ e : SSet.Edge (operatorsVertex M) (freeVertex (R := R) m),
      IsCoCartesianEdge (modProj (algebraVertex R)) e.edge ∧
        (modProj (algebraVertex R)).app _ e.edge =
          ComposableArrows.mk₁ (show FinPtd.of.{u + 1} n ⟶ FinPtd.of 1 from α) := by
  obtain ⟨g, hg⟩ := exists_quasiIso_free (semifreeTensor (𝟙 R.1.obj) M (fibre α (0 : Fin 1)))
    hS i₀ hm
  have h01 : ∀ j : Fin 1, fibre α j = fibre α 0 := fun j => by rw [Subsingleton.elim j 0]
  let f : ∀ j : Fin 1, (semifreeTensor (𝟙 R.1.obj) M (fibre α j)).toDGModule ⟶
      (SemifreeModule.free R.1.obj fun _ : PUnit.{u + 1} => m).toDGModule := fun j =>
    match j with | 0 => g
  let F : (⟨FinPtd.of n, M⟩ : SemifreeOperators R.1) ⟶
      ⟨FinPtd.of 1, fun _ => SemifreeModule.free R.1.obj fun _ : PUnit.{u + 1} => m⟩ :=
    ⟨⟨𝟙 R.1, α,
      fun j => MultilinearMap.postcompHom (semifreeTensorMap (𝟙 R.1.obj) M (fibre α j)) (f j)⟩, rfl⟩
  refine ⟨SSet.Edge.mk ((constantForms R).app (op ⦋1⦌) (ComposableArrows.mk₁ F)) ?_ ?_, ?_, ?_⟩
  · exact ((constantForms R).naturality_apply _ _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))
  · exact ((constantForms R).naturality_apply _ _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))
  · refine IsCoCartesianEdge.of_isPullback (Prestack.isPullback_mod (algebraVertex R)) ?_
    refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mp
      (SemifreeTuples.isCoCartesianEdge_edge_of_tensor (S := R) M
        (fun _ : Fin 1 => SemifreeModule.free R.1.obj fun _ : PUnit.{u + 1} => m)
        (InducedCategory.homMk F.1) f (fun j => ?_) fun j x => rfl)
    · exact SemifreeTuples.edge_eq_constantForms F
    · match j with | 0 => exact hg
  · refine (CoherentNerve.toNerveApp_ofOrderFunctor _ 1 _).trans ?_
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact (levelExtension_indexHom F _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

end DerivedGeometry
