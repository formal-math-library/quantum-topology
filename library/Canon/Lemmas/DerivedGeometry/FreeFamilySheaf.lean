import Canon.DerivedGeometry.DG.Coherent
import Canon.Lemmas.DerivedGeometry.AnimatedDG.SemifreeHom
import Canon.Lemmas.DerivedGeometry.DG.FreeSection
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology
import Canon.Lemmas.DerivedGeometry.StructureSheaf

/-!
# Free sheaves on generators of given degrees

For a family of integers `deg` the free modules on generators of these degrees form a
quasi-coherent sheaf on every prestack.  A free module has zero differential on its generators, so
its homology is that of the algebra in each coordinate: the sheaf may be unbounded below or have
infinitely generated homology, according to the family.

## Main definitions and results

* `DerivedGeometry.Prestack.freeFamilySheaf Y deg`, with
  `DerivedGeometry.Prestack.tupleOf_freeFamilySheaf`.
* `DerivedGeometry.homologyVanishes_free_of_acyclic`,
  `DerivedGeometry.hasFiniteHomology_free_of_acyclic`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {A : DGAlgCat.{u} k} {ι : Type u} (deg : ι → ℤ)

/-- The differential of a free module acts on the coefficients. -/
theorem free_d_apply (x : ι →₀ A.carrier) (i : ι) :
    (show ι →₀ A.carrier from (SemifreeModule.free A deg).toDGModule.d x) i = A.d (x i) := by
  classical
  change (SemifreeModule.extendD A (fun _ : ι => (0 : ι →₀ A.carrier)) x) i = _
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [map_add, Finsupp.add_apply, hy, hz]
  | single j c =>
    rw [SemifreeModule.extendD_single, smul_zero, add_zero, Finsupp.single_apply,
      Finsupp.single_apply]
    split <;> simp

/-- The coefficients of a cycle are cycles. -/
theorem d_apply_of_mem_cycles {n : ℤ} {x : ι →₀ A.carrier}
    (hx : x ∈ (SemifreeModule.free A deg).toDGModule.cycles n) (i : ι) : A.d (x i) = 0 := by
  refine (free_d_apply deg x i).symm.trans ?_
  exact congrArg (fun z : ι →₀ A.carrier => z i) hx.2

/-- A multiple of a generator has the sum of the degrees. -/
theorem single_mem_deg_free {n : ℤ} {i : ι} {c : A.carrier} (hc : c ∈ A.deg (n - deg i)) :
    (Finsupp.single i c : ι →₀ A.carrier) ∈ (SemifreeModule.free A deg).toDGModule.deg n := by
  classical
  suffices ∀ j : ι, (Finsupp.single i c : ι →₀ A.carrier) j ∈ A.deg (n - deg j) from this
  intro j
  rw [Finsupp.single_apply]
  split
  · next hij => exact hij ▸ hc
  · exact zero_mem _

/-- The differential of a multiple of a generator. -/
theorem free_d_single (i : ι) (c : A.carrier) :
    (show ι →₀ A.carrier from
      (SemifreeModule.free A deg).toDGModule.d (Finsupp.single i c : ι →₀ A.carrier)) =
        Finsupp.single i (A.d c) := by
  classical
  refine Finsupp.ext fun j => (free_d_apply deg _ j).trans ?_
  rw [Finsupp.single_apply, Finsupp.single_apply]
  split <;> simp

/-- A multiple of a generator whose coefficient bounds is a boundary. -/
theorem single_mem_boundaries_free {n : ℤ} {i : ι} {c : A.carrier}
    (h : ∃ b ∈ A.deg (n - deg i + 1), A.d b = c) :
    (Finsupp.single i c : ι →₀ A.carrier) ∈
      (SemifreeModule.free A deg).toDGModule.boundaries n := by
  obtain ⟨b, hb, rfl⟩ := h
  refine ⟨(Finsupp.single i b : ι →₀ A.carrier), single_mem_deg_free deg ?_, free_d_single deg i b⟩
  rwa [show n + 1 - deg i = n - deg i + 1 by ring]

/-- A free module has no homology in degree `n` when the algebra is acyclic in every degree
`n - deg i`. -/
theorem homologyVanishes_free_of_acyclic {n : ℤ}
    (h : ∀ i, ∀ a ∈ A.deg (n - deg i), A.d a = 0 → ∃ b ∈ A.deg (n - deg i + 1), A.d b = a) :
    (SemifreeModule.free A deg).toDGModule.HomologyVanishes n := by
  intro x hx
  change ι →₀ A.carrier at x
  rw [← Finsupp.sum_single x]
  exact AddSubgroup.sum_mem _ fun i _ => single_mem_boundaries_free deg
    (h i (x i) (hx.1 i) (d_apply_of_mem_cycles deg hx i))

/-- A free module has finitely generated homology in degree `n` when finitely many generators
have that degree and the algebra is acyclic in the other degrees `n - deg i`. -/
theorem hasFiniteHomology_free_of_acyclic {n : ℤ} (hfin : {i | deg i = n}.Finite)
    (h : ∀ i, deg i ≠ n → ∀ a ∈ A.deg (n - deg i), A.d a = 0 →
      ∃ b ∈ A.deg (n - deg i + 1), A.d b = a) :
    (SemifreeModule.free A deg).toDGModule.HasFiniteHomology n := by
  classical
  refine ⟨hfin.toFinset.image fun i => (Finsupp.single i (1 : A.carrier) : ι →₀ A.carrier), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    refine ⟨single_mem_deg_free deg ?_, ?_⟩
    · rw [show n - deg i = 0 from sub_eq_zero.2 (hfin.mem_toFinset.1 hi).symm]
      exact SetLike.one_mem_graded A.deg
    · exact (free_d_single deg i 1).trans
        ((congrArg _ (DGAlgCat.d_unit A)).trans (Finsupp.single_zero _))
  · intro x hx
    change ι →₀ A.carrier at x
    rw [← Finsupp.sum_single x]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    have hd := d_apply_of_mem_cycles deg hx i
    by_cases hi : deg i = n
    · refine AddSubgroup.mem_sup_left (AddSubgroup.subset_closure ⟨x i, ?_, hd, _,
        Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hi), ?_⟩)
      · have := hx.1 i
        rwa [show (SemifreeModule.free A deg).degree i = n from hi, sub_self] at this
      · show x i • (Finsupp.single i (1 : A.carrier)) = Finsupp.single i (x i)
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    · exact AddSubgroup.mem_sup_right
        (single_mem_boundaries_free deg (h i hi (x i) (hx.1 i) hd))

namespace Prestack

variable [Algebra ℚ k] (Y : Prestack k)

theorem freeFamilySheaf_mem :
    ((homVertexEquiv _ _ (dgPoints.algebra Y ≫ freeSection deg), NFin.pt.{u + 1} 1) :
      ((ihom (dgPoints Y : SSet.{u + 1})).obj (moduleFamily k) ⊗ NFin.{u + 1}) _⦋0⦌) ∈
        (QCohTensor Y).obj (op ⦋0⦌) :=
  vertex_mem_QCohTensor Y _ _
    (by rw [Category.assoc, freeSection_toAlgebra, Category.comp_id])
    (by rw [Category.assoc, freeSection_toNFin, SSet.comp_const])
    (fun _ => isCoCartesianEdge_freeSection deg _)

/-- The sheaf that at each dg point is free on generators of the given degrees. -/
def freeFamilySheaf : (QCoh Y : SSet.{u + 1}) _⦋0⦌ :=
  ⟨⟨_, freeFamilySheaf_mem deg Y⟩, (vertex_mem_fibre_iff _ _ _).2 rfl⟩

/-- The module of the free sheaf at a dg point. -/
theorem tupleOf_freeFamilySheaf (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    tupleOf ((evaluation Y y).app _ (freeFamilySheaf deg Y).1).1 =
      freeSectionTuple deg (simplexAlgebra ((dgPoints.algebra Y).app _ y) 0) := by
  refine (congrArg tupleOf ((evaluation_eq_section Y y (freeFamilySheaf deg Y).1).trans
    (congrArg (fun s : (dgPoints Y : SSet.{u + 1}) ⟶ moduleFamily k => s.app (op ⦋0⦌) y)
      ((homVertexEquiv _ _).symm_apply_apply (dgPoints.algebra Y ≫ freeSection deg))))).trans ?_
  rfl

/-- Where the algebra of the point has homotopy in degree zero alone, its cycles of every other
degree bound. -/
theorem exists_bound_of_subsingleton (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (h : ∀ n : ℕ, 0 < n →
      Subsingleton (animatedAlgebras.homotopyGroup n (Y.proj.app _ y.1.1) (0 : Fin 1)))
    {m : ℤ} (hm : m ≠ 0) :
    ∀ a ∈ (simplexAlgebra ((dgPoints.algebra Y).app _ y) (0 : Fin 1)).1.obj.deg m,
      (simplexAlgebra ((dgPoints.algebra Y).app _ y) (0 : Fin 1)).1.obj.d a = 0 →
      ∃ b ∈ (simplexAlgebra ((dgPoints.algebra Y).app _ y) (0 : Fin 1)).1.obj.deg (m + 1),
        (simplexAlgebra ((dgPoints.algebra Y).app _ y) (0 : Fin 1)).1.obj.d b = a := by
  intro a ha hd
  rcases lt_or_gt_of_ne hm with hm | hm
  · obtain ⟨G⟩ :=
      FreeGenerators.nonempty_of_isSemifree (simplexAlgebra ((dgPoints.algebra Y).app _ y) 0).2
    exact ⟨0, zero_mem _, by rw [G.eq_zero_of_neg hm ha, map_zero]⟩
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
    have h' := h n (by omega)
    rw [show Y.proj.app _ y.1.1 = (toAnimated k).app _ ((dgPoints.algebra Y).app _ y) from y.2] at h'
    have := (homotopyGroupEquiv ((dgPoints.algebra Y).app _ y) (0 : Fin 1) n).injective.subsingleton
    obtain ⟨b, hb, hba⟩ := (CommDGAlgCat.toHomologyModule_eq_zero_iff
      (A := (simplexAlgebra ((dgPoints.algebra Y).app _ y) (0 : Fin 1)).1) ⟨a, ha, hd⟩).1
        (Subsingleton.elim _ _)
    exact ⟨b, hb, hba⟩

end Prestack

end DerivedGeometry

end
