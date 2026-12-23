/-
Finite semisimple categories as objects of their 2-category.
-/
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.DirectSum
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.Splitting
import Canon.Lemmas.Bicategory.Presemisimple.EndSimple
import Canon.Lemmas.Bicategory.VectFiniteSemisimple
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjointChain
import Canon.Lemmas.TensorCat.SemisimpleExact

/-!
# Adjoints and simple objects in the 2-category of finite semisimple categories

Over an algebraically closed field every linear functor of finite semisimple categories has
adjoints on both sides, and the category of finite-dimensional vector spaces is, up to
equivalence, the only object with simple identity.

## Main results

* `CategoryTheory.FinSemisimpleLinCat.hasAdjoints`
* `CategoryTheory.FinSemisimpleLinCat.nonempty_equivalence_of_simple_id`: two objects with
  simple identity are equivalent.
* `CategoryTheory.FinSemisimpleLinCat.simple_id_fgModuleCat`: vector spaces are simple.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple CategoryTheory.Bicategory

universe v u

namespace CategoryTheory.FinSemisimpleLinCat

variable {k : Type v} [Field k] [IsAlgClosed k] {C D : FinSemisimpleLinCat.{v, v, u} k}

/-- A finite semisimple category is finite abelian and semisimple. -/
theorem isFiniteAbelian_and_isSemisimple (C : FinSemisimpleLinCat.{v, v, u} k) :
    TensorCat.IsFiniteAbelian k C.carrier ∧ TensorCat.IsSemisimple C.carrier := by
  obtain ⟨I, _, X, -, -, -, hd⟩ :=
    IsFiniteSemisimpleCategory.exists_homOrthogonal_family (C := C) k
  have hreg : ∀ {A B : C.carrier} (f : A ⟶ B), ∃ g : B ⟶ A, f ≫ g ≫ f = f :=
    fun f => IsFiniteSemisimpleCategory.exists_regular k f
  have hfin : ∀ A B : C.carrier, Module.Finite k (A ⟶ B) :=
    IsFiniteSemisimpleCategory.finiteDimensional_hom
  refine ⟨SemisimpleAbelian.isFiniteAbelian_of_regular k hreg hfin X fun A hA => ?_,
    SemisimpleAbelian.isSemisimple_of_regular k hreg fun A => hfin A A⟩
  obtain ⟨d⟩ := hd A
  by_contra! h
  exact hA (d.total.symm.trans (Finset.sum_eq_zero fun a _ => by rw [h (d.idx a) (d.ι a), comp_zero]))

/-- An adjunction of functors as an adjunction of 1-morphisms. -/
def adjunctionOfFunctor {F : C ⟶ D} {G : D ⟶ C} (adj : F.functor ⊣ G.functor) :
    Bicategory.Adjunction F G where
  unit := ofNatTrans (F := 𝟙 C) (G := F ≫ G) adj.unit
  counit := ofNatTrans (F := G ≫ F) (G := 𝟙 D) adj.counit
  left_triangle := by
    rw [leftZigzag_eq]
    refine hom₂_ext fun X => ?_
    change F.functor.map (adj.unit.app X) ≫ 𝟙 _ ≫ adj.counit.app (F.functor.obj X) = 𝟙 _ ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp]
    exact adj.left_triangle_components X
  right_triangle := by
    rw [rightZigzag_eq]
    refine hom₂_ext fun X => ?_
    change adj.unit.app (G.functor.obj X) ≫ 𝟙 _ ≫ G.functor.map (adj.counit.app X) = 𝟙 _ ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp]
    exact adj.right_triangle_components X

/-- Every linear functor between finite semisimple categories has adjoints on both sides. -/
theorem hasAdjoints (F : C ⟶ D) : HasAdjoints F := by
  obtain ⟨_, _⟩ := isFiniteAbelian_and_isSemisimple C
  obtain ⟨_, _⟩ := isFiniteAbelian_and_isSemisimple D
  have hF : TensorCat.IsRightExactLinear k F.functor := ⟨inferInstance, inferInstance,
    TensorCat.preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k F.functor⟩
  obtain ⟨G, ⟨adj⟩, hGa, hGl, -⟩ :=
    TensorCat.IsFiniteAbelian.exists_rightAdjoint_of_isSemisimple hF
  obtain ⟨L, ⟨adj'⟩, hLa, hLl, -⟩ :=
    TensorCat.IsFiniteAbelian.exists_leftAdjoint_of_isSemisimple hF
  exact ⟨⟨{ functor := G }, ⟨adjunctionOfFunctor (G := ({ functor := G } : D ⟶ C)) adj⟩⟩,
    ⟨{ functor := L }, ⟨adjunctionOfFunctor (F := ({ functor := L } : D ⟶ C)) adj'⟩⟩⟩

/-- A finite semisimple category with simple identity functor has only one simple object up to
isomorphism, with scalar endomorphisms. -/
theorem exists_unique_family_of_simple_id [Simple (𝟙 C)] :
    ∃ S : C, 𝟙 S ≠ 0 ∧ (∀ f : S ⟶ S, ∃ c : k, f = c • 𝟙 S) ∧
      ∀ A : C, Nonempty (Decomposition (fun _ : PUnit.{1} => S) A) := by
  classical
  obtain ⟨I, _, X, o, h0, hs, hd⟩ :=
    IsFiniteSemisimpleCategory.exists_homOrthogonal_family (C := C) k
  have : Module.Finite k (End (𝟙 C)) := finite_hom (𝟙 C) (𝟙 C)
  have := isFiniteSemisimpleCategory_hom C C
  have hsub : ∀ i j : I, j = i := fun i j => by
    by_contra hji
    let t : ∀ i', X i' ⟶ X i' := fun i' => if i' = i then 𝟙 _ else 0
    obtain ⟨τ, hτ⟩ := exists_natTrans_of_additive hd (𝟭 C.carrier) (𝟭 C.carrier) t
      fun u => natural_of_scalar o hs (𝟙 C) (𝟙 C) t u
    obtain ⟨c, hc⟩ := (bijective_algebraMap_end_of_simple k (𝟙 C)).surjective (ofNatTrans τ)
    have hc' : ∀ i', τ.app (X i') = c • 𝟙 (X i') := fun i' => by
      rw [Algebra.algebraMap_eq_smul_one] at hc
      exact (congrArg (fun s : 𝟙 C ⟶ 𝟙 C => NatTrans.app s (X i')) hc).symm
    have hi := hc' i
    have hj := hc' j
    rw [hτ] at hi hj
    simp only [t, if_pos rfl] at hi
    simp only [t, if_neg hji] at hj
    obtain rfl : c = 0 := TensorCat.smul_id_injective k (h0 j) (hj.symm.trans (zero_smul k _).symm)
    exact h0 i (hi.trans (zero_smul k _))
  obtain ⟨i₀⟩ : Nonempty I := by
    by_contra h
    rw [not_nonempty_iff] at h
    refine Simple.not_isZero (𝟙 C) (isZero_of_forall_isZero _ fun A => ?_)
    obtain ⟨d⟩ := hd A
    refine (IsZero.iff_id_eq_zero _).2 ?_
    exact d.total.symm.trans (Finset.sum_eq_zero fun a _ => (h.false (d.idx a)).elim)
  refine ⟨X i₀, h0 i₀, hs i₀, fun A => ?_⟩
  obtain ⟨d⟩ := hd A
  refine Decomposition.nonempty_of_sum_comp_eq_id
    (fun x y hxy => absurd (Subsingleton.elim x y) hxy) (fun _ => hs i₀) (fun _ => PUnit.unit)
    (fun a => d.π a ≫ eqToHom (congrArg X (hsub i₀ (d.idx a))))
    (fun a => eqToHom (congrArg X (hsub i₀ (d.idx a)).symm) ≫ d.ι a) ?_
  simp [d.total]

/-- Two finite semisimple categories with simple identity functors are equivalent objects. -/
theorem nonempty_equivalence_of_simple_id [Simple (𝟙 C)] [Simple (𝟙 D)] :
    Nonempty (Bicategory.Equivalence C D) := by
  obtain ⟨S, hS0, hSs, hSd⟩ := exists_unique_family_of_simple_id (C := C)
  obtain ⟨T, hT0, hTs, hTd⟩ := exists_unique_family_of_simple_id (C := D)
  obtain ⟨F, hFa, hFl, -⟩ := exists_equivalence_of_families (k := k)
    (X := fun _ : PUnit.{1} => S) (fun x y hxy => absurd (Subsingleton.elim x y) hxy)
    (fun _ => bijective_algebraMap_end hS0 hSs) (fun _ => T)
    (fun x y hxy => absurd (Subsingleton.elim x y) hxy)
    (fun _ => bijective_algebraMap_end hT0 hTs) hSd hTd
  have : F.inverse.Additive := F.toAdjunction.right_adjoint_additive
  have : F.inverse.Linear k := TensorCat.linear_rightAdjoint F.toAdjunction
  let f : C ⟶ D := { functor := F.functor }
  let g : D ⟶ C := { functor := F.inverse }
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (Hom.isoMk (F := 𝟙 C) (G := f ≫ g) F.unitIso)
    (Hom.isoMk (F := g ≫ f) (G := 𝟙 D) F.counitIso)⟩

/-- A finite semisimple category generated by a non-zero object with scalar endomorphisms has
simple identity functor. -/
theorem simple_id_of_generator (S : C) (h0 : 𝟙 S ≠ 0) (hs : ∀ f : S ⟶ S, ∃ c : k, f = c • 𝟙 S)
    (hd : ∀ A : C, Nonempty (Decomposition (fun _ : PUnit.{1} => S) A)) : Simple (𝟙 C) := by
  have := isFiniteSemisimpleCategory_hom C C
  obtain ⟨J, _, Y, oY, hY0, hYs, hdY⟩ :=
    IsFiniteSemisimpleCategory.exists_homOrthogonal_family (C := C ⟶ C) k
  obtain ⟨-, hsimple, -, -⟩ := isSemisimple_of_forall_decomposition oY hYs hY0 hdY
  obtain ⟨d⟩ := hdY (𝟙 C)
  have hend : ∀ α : 𝟙 C ⟶ 𝟙 C, ∃ c : k, α = c • 𝟙 (𝟙 C) := fun α => by
    obtain ⟨c, hc⟩ := hs (NatTrans.app α S)
    exact ⟨c, natTrans_ext_of_additive (P := 𝟭 C.carrier) (Q := 𝟭 C.carrier) hd fun _ => hc⟩
  obtain ⟨j, ⟨e⟩⟩ := d.exists_iso_of_scalarEnd hend
    (fun h => h0 (congrArg (fun t : 𝟙 C ⟶ 𝟙 C => NatTrans.app t S) h)) hY0
  have := hsimple j
  exact Simple.of_iso e

/-- The category of finite-dimensional vector spaces, as a finite semisimple category. -/
noncomputable abbrev fgModuleCatObject (k : Type v) [Field k] :
    FinSemisimpleLinCat.{v, v, v + 1} k where
  carrier := FGModuleCat.{v} k
  homFinite := ⟨fun _ _ => inferInstance⟩
  finiteSemisimple := isFiniteSemisimpleCategory_fgModuleCat k

/-- The category of finite-dimensional vector spaces is a simple object. -/
theorem simple_id_fgModuleCat (k : Type v) [Field k] [IsAlgClosed k] :
    Simple (𝟙 (fgModuleCatObject k)) := by
  have := simple_fgModuleCat_self k
  have := isFiniteSemisimpleCategory_fgModuleCat k
  have : Module.Finite k (End (FGModuleCat.of k k)) :=
    IsFiniteSemisimpleCategory.finiteDimensional_hom (k := k) (FGModuleCat.of k k) _
  refine simple_id_of_generator (C := fgModuleCatObject k) (FGModuleCat.of k k) (id_nonzero _) (fun f => ?_)
    fun A => ?_
  · obtain ⟨c, hc⟩ := (bijective_algebraMap_end_of_simple k (FGModuleCat.of k k)).surjective f
    exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩
  · obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := isSemisimpleObject_fgModuleCat k A
    have he : ∀ i, Nonempty (S i ≅ FGModuleCat.of k k) := fun i =>
      have := hS i
      nonempty_iso_fgModuleCat_self k (S i)
    refine Decomposition.nonempty_of_sum_comp_eq_id (k := k)
      (fun x y hxy => absurd (Subsingleton.elim x y) hxy) (fun _ f => ?_)
      (fun _ : Fin n => PUnit.unit) (fun i => e.inv ≫ b.π i ≫ (he i).some.hom)
      (fun i => (he i).some.inv ≫ b.ι i ≫ e.hom) ?_
    · obtain ⟨c, hc⟩ := (bijective_algebraMap_end_of_simple k (FGModuleCat.of k k)).surjective f
      exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩
    · have key := congrArg (fun t => e.inv ≫ t ≫ e.hom) (IsBilimit.total hb)
      simpa [Preadditive.sum_comp, Preadditive.comp_sum] using key

end CategoryTheory.FinSemisimpleLinCat
