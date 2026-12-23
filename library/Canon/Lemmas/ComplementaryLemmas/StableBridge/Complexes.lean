import Canon.Lemmas.ComplementaryLemmas.StableBridge.CompactGeneration
import Canon.Lemmas.ComplementaryLemmas.StableBridge.TStructures
import Canon.Lemmas.DerivedGeometry.DGModule.CellQuotientHomology
import Canon.Lemmas.DerivedGeometry.DGModule.ConnectiveCover
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleOrthogonal
import Canon.Lemmas.DerivedGeometry.SheafSuspensions
import Canon.Lemmas.DerivedGeometry.StableSheaves.PointGenerator

/-!
# The infinity-category of complexes

The complexes over a ring that contains the rational numbers, and more generally the modules over a
semifree commutative algebra, form a presentable stable infinity-category.  The ring is a compact
generator, and the modules without homology in negative degrees are the connective part of a
t-structure.

See more: Lurie, *Higher algebra*, Section 7.1.1.

## Main definitions and results

* `ComplementaryLemmas.isPresentable_moduleCategory`, `ComplementaryLemmas.isCompactlyGenerated_moduleCategory`.
* `ComplementaryLemmas.isTStructure_moduleCategory`: the standard t-structure.
* `ComplementaryLemmas.complexTStructure`: the same by degrees, with
  `ComplementaryLemmas.complexTStructure_le_iff` and `ComplementaryLemmas.complexTStructure_ge_iff`.
* `ComplementaryLemmas.isCompactObject_unitObject`, `ComplementaryLemmas.unitObject_mem_heart`: the unit.
* `ComplementaryLemmas.exists_le_not_ge`: a complex that is not bounded below.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet InfinityCat DerivedGeometry
open DerivedGeometry.SemifreeModule (basis toDGModule IsCellQuotient mapBasis)
open FurtherNotions.PerfectModules (nullSquare isPushoutSquare_nullSquare exists_isEmpty_basis
  isStableCategory_moduleCategory)

attribute [local instance 2000] Preorder.smallCategory

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

omit [Algebra ℚ k] in
/-- The module of the object of a module. -/
theorem moduleOf_moduleObject (M : SemifreeModule R.1.obj) :
    moduleOf R (moduleObject R M) = M := by
  rw [← toModuleCategory_vertexOf, moduleOf]
  change (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
    (semifreeModules R).Obj from (moduleNerveIso R).inv.app _
      ((moduleNerveIso R).hom.app _ (CoherentNerve.vertexOf _))).obj ⟨⟨0⟩⟩ = M
  rw [Iso.hom_inv_id_app_apply]
  rfl

/-- Isomorphic objects have vanishing homology in the same degrees. -/
theorem homologyVanishes_of_hoIso {x y : (moduleCategory R) _⦋0⦌} (e : hoObj x ≅ hoObj y) {n : ℤ}
    (hx : (moduleOf R x).toDGModule.HomologyVanishes n) :
    (moduleOf R y).toDGModule.HomologyVanishes n := by
  obtain ⟨g, h, hgh⟩ := exists_maps_of_retract e.symm.retract
  exact hx.of_maps g h hgh

/-- The cofibre square of a quotient by cells. -/
theorem exists_pushoutSquare_cellQuotient {L K P : SemifreeModule R.1.obj} {h : L.basis → K.basis}
    {hdeg : ∀ i, K.degree (h i) = L.degree i}
    {hδ : ∀ i, K.differential (h i) = Finsupp.mapDomain h (L.differential i)}
    {q : K.toDGModule ⟶ P.toDGModule} {e : P.basis → K.basis}
    (hq : IsCellQuotient (mapBasis h hdeg hδ) q h e) :
    ∃ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ moduleCategory R,
      IsZeroVertex _ (z.app _ (unitSquareVertex 0 1)) ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
      z.app _ (unitSquareVertex 0 0) = moduleObject R L ∧
      z.app _ (unitSquareVertex 1 0) = moduleObject R K ∧
      z.app _ (unitSquareVertex 1 1) = moduleObject R P := by
  have := quasicategory_moduleCategory R
  obtain ⟨Z, _⟩ := exists_isEmpty_basis R
  let L' : (semifreeModules R).Obj := L
  let K' : (semifreeModules R).Obj := K
  let P' : (semifreeModules R).Obj := P
  let S := nullSquare (L := L') (K := K') (P := P') Z hq.incl_comp_proj
  have hv : ∀ a b, (CoherentNerve.strictSquare S ≫ (moduleNerveIso R).hom).app _
      (unitSquareVertex a b) = moduleObject R (S.obj (a, b)) := fun a b ↦
    (congrArg ((moduleNerveIso R).hom.app _) ((CoherentNerve.eq_vertexOf_obj _).trans
      (congrArg CoherentNerve.vertexOf rfl))).trans (toModuleCategory_vertexOf _)
  exact ⟨CoherentNerve.strictSquare S ≫ (moduleNerveIso R).hom,
    isZeroVertex_app_iso (moduleNerveIso R) (FurtherNotions.PerfectModules.isZeroVertex_of_isEmpty Z _
      rfl), (isPushoutSquare_comp_iso_iff _ _).2 (isPushoutSquare_nullSquare Z hq),
    hv 0 0, hv 1 0, hv 1 1⟩

/-- **Every complex is an extension** of one without homology from degree zero on by one without
homology in negative degrees. -/
theorem exists_coexactTriangle_connective (x : (moduleCategory R) _⦋0⦌) :
    ∃ F, IsCoexactTriangle (moduleCategory R) F ∧ squareCorner (moduleCategory R) F 1 0 = x ∧
      (∀ n < 0, (moduleOf R (squareCorner (moduleCategory R) F 0 0)).toDGModule.HomologyVanishes
        n) ∧
      ∀ n, 0 ≤ n → (moduleOf R (squareCorner (moduleCategory R) F 1 1)).toDGModule.HomologyVanishes
        n := by
  have := quasicategory_moduleCategory R
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
  obtain ⟨L, f, hlow, hiso, -, -⟩ :=
    DGModule.exists_semifree_connectiveCover M.toDGModule 0 (IsSemifree.deg_eq_bot R.2)
  obtain ⟨K, h, hinj, hdeg, hδ, r, hir, hr⟩ := SemifreeModule.exists_cylinder f
  obtain ⟨P, q, e, hq⟩ := SemifreeModule.exists_cellQuotient h hinj hdeg hδ
  obtain ⟨z, h₀₁, hpo, h₀₀, h₁₀, h₁₁⟩ := exists_pushoutSquare_cellQuotient hq
  obtain ⟨j⟩ := FurtherNotions.PerfectModules.nonempty_iso_of_quasiIsomorphisms hr
  obtain ⟨z', hx, hk, hpo'⟩ :=
    exists_square_corner_eq z 1 0 (eqToIso (congrArg hoObj h₁₀) ≪≫ j)
  refine ⟨diagramVertex z', ?_⟩
  simp only [IsCoexactTriangle, squareCorner, homOfVertex_diagramVertex_eq]
  refine ⟨⟨isZeroVertex_of_iso (hk _).some h₀₁, hpo' hpo⟩, hx, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · refine homologyVanishes_of_hoIso (hk _).some ?_
    rw [h₀₀, moduleOf_moduleObject]
    exact hlow n hn
  · refine homologyVanishes_of_hoIso (hk _).some ?_
    rw [h₁₁, moduleOf_moduleObject]
    refine hq.homologyVanishes_of_comp hr hir (hiso n hn).1 fun x hx hb ↦ ?_
    rcases hn.lt_or_eq with hn' | rfl
    · exact (hiso (n - 1) (by omega)).2 x hx hb
    · exact hlow _ (by omega) hx

/-- **Suspension shifts homology by one.** -/
theorem homologyVanishes_iff_of_isSuspension {x y : (moduleCategory R) _⦋0⦌}
    (h : InfinityCat.IsSuspension (moduleCategory R) x y) (n : ℤ) :
    (moduleOf R y).toDGModule.HomologyVanishes (n + 1) ↔
      (moduleOf R x).toDGModule.HomologyVanishes n := by
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
  obtain ⟨N, rfl⟩ := exists_eq_moduleObject y
  rw [moduleOf_moduleObject, moduleOf_moduleObject]
  have key := SheafSuspensions.homologyVanishes_iff_of_isSuspension (v := algebraVertex R) h n
  exact ⟨fun hN ↦ key.1 (fun _ ↦ hN) (0 : Fin 1), fun hM ↦ key.2 (fun _ ↦ hM) (0 : Fin 1)⟩

variable (R) in
/-- **The standard t-structure on complexes**: the complexes without homology in negative degrees
and those without homology in positive degrees. -/
theorem isTStructure_moduleCategory : IsTStructure (moduleCategory R)
    {x | ∀ i < 0, (moduleOf R x).toDGModule.HomologyVanishes i}
    {x | ∀ i, 0 < i → (moduleOf R x).toDGModule.HomologyVanishes i} where
  isStableCategory := isStableCategory_moduleCategory R
  connective_of_iso := fun ⟨e⟩ hx n hn ↦ homologyVanishes_of_hoIso e (hx n hn)
  coconnective_of_iso := fun ⟨e⟩ hx n hn ↦ homologyVanishes_of_hoIso e (hx n hn)
  connective_suspension h hx n hn := by
    have := (homologyVanishes_iff_of_isSuspension h (n - 1)).2 (hx _ (by omega))
    rwa [sub_add_cancel] at this
  coconnective_loop h hy n hn :=
    (homologyVanishes_iff_of_isSuspension h n).1 (hy _ (by omega))
  hom_subsingleton {x y y'} hx hy h := by
    obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
    obtain ⟨N, rfl⟩ := exists_eq_moduleObject y'
    refine subsingleton_hoHom_of_homologyVanishes (fun _ i hi ↦ ?_) fun _ i hi ↦ ?_
    · exact moduleOf_moduleObject M ▸ hx i hi
    · exact moduleOf_moduleObject N ▸
        (homologyVanishes_iff_of_isSuspension h i).1 (hy _ (by omega))
  exists_triangle x := by
    obtain ⟨F, hF, hx, hP, hw⟩ := exists_coexactTriangle_connective x
    obtain ⟨y, hy⟩ := exists_isSuspension (isStableCategory_moduleCategory R)
      (squareCorner (moduleCategory R) F 1 1)
    refine ⟨F, hF, hx, hP, y, fun n hn ↦ ?_, hy⟩
    have := (homologyVanishes_iff_of_isSuspension hy (n - 1)).2 (hw _ (by omega))
    rwa [sub_add_cancel] at this

variable (R) in
/-- The standard t-structure on complexes, by cohomological degrees. -/
def complexTStructure : SSet.TStructure (moduleCategory R) :=
  tStructure (isTStructure_moduleCategory R)

/-- **The complexes of cohomological degree at most `n`** have no homology below `-n`. -/
theorem complexTStructure_le_iff (n : ℤ) (x : (moduleCategory R) _⦋0⦌) :
    (complexTStructure R).le n x ↔ ∀ i < -n, (moduleOf R x).toDGModule.HomologyVanishes i := by
  refine Iff.symm ((mem_iff_exists_isShift (isStableCategory_moduleCategory R)
    (R := fun n x ↦ ∀ i < -n, (moduleOf R x).toDGModule.HomologyVanishes i)
    (fun ⟨e⟩ hx i hi ↦ homologyVanishes_of_hoIso e (hx i hi)) (fun {n x y} h ↦ ?_) n x).trans ?_)
  · refine ⟨fun hx i hi ↦ ?_, fun hy i hi ↦
      (homologyVanishes_iff_of_isSuspension h i).1 (hy _ (by omega))⟩
    have := (homologyVanishes_iff_of_isSuspension h (i - 1)).2 (hx _ (by omega))
    rwa [sub_add_cancel] at this
  · simp only [neg_zero]
    exact Iff.rfl

/-- **The complexes of cohomological degree at least `n`** have no homology above `-n`. -/
theorem complexTStructure_ge_iff (n : ℤ) (x : (moduleCategory R) _⦋0⦌) :
    (complexTStructure R).ge n x ↔ ∀ i, -n < i → (moduleOf R x).toDGModule.HomologyVanishes i := by
  refine Iff.symm ((mem_iff_exists_isShift (isStableCategory_moduleCategory R)
    (R := fun n x ↦ ∀ i, -n < i → (moduleOf R x).toDGModule.HomologyVanishes i)
    (fun ⟨e⟩ hx i hi ↦ homologyVanishes_of_hoIso e (hx i hi)) (fun {n x y} h ↦ ?_) n x).trans ?_)
  · refine ⟨fun hx i hi ↦ ?_, fun hy i hi ↦
      (homologyVanishes_iff_of_isSuspension h i).1 (hy _ (by omega))⟩
    have := (homologyVanishes_iff_of_isSuspension h (i - 1)).2 (hx _ (by omega))
    rwa [sub_add_cancel] at this
  · simp only [neg_zero]
    exact Iff.rfl

variable (R) in
/-- The complexes form a presentable infinity-category. -/
theorem isPresentable_moduleCategory : SSet.IsPresentable.{u} (moduleCategory R) :=
  have ⟨_, h⟩ := SheafSuspensions.exists_isPresentable_modules R
  h.sset

variable (R) in
/-- The ring is a compact object of the modules over it. -/
theorem isCompactObject_unitObject : SSet.IsCompactObject.{u} (unitObject R) :=
  (StableSheaves.isCompactGenerator_unit R).1

variable (R) in
/-- **The complexes form a compactly generated infinity-category.** -/
theorem isCompactlyGenerated_moduleCategory : SSet.IsCompactlyGenerated.{u} (moduleCategory R) := by
  have hC := isStableCategory_moduleCategory R
  obtain ⟨_, hco, hloc, -⟩ := isPresentable_moduleCategory R
  refine ⟨isStable_of_isStableCategory hC, hco, {unitObject R}, inferInstance, ?_, ?_⟩
  · rintro _ rfl
    exact isCompactObject_unitObject R
  · exact (generates_iff hC _).1 ((FurtherNotions.Generation.isCompactGenerator_iff hC hco hloc _).1
      (StableSheaves.isCompactGenerator_unit R)).2

omit [Algebra ℚ k] in
/-- The differential of a free complex is zero. -/
theorem free_d {I : Type u} (d : I → ℤ)
    (x : (SemifreeModule.free (groundAlgebra k).obj d).toDGModule.carrier) :
    (SemifreeModule.free (groundAlgebra k).obj d).toDGModule.d x = 0 := by
  change SemifreeModule.extendD _ (fun _ ↦ 0) x = 0
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i c =>
    rw [SemifreeModule.extendD_single, smul_zero, add_zero]
    exact Finsupp.single_zero i

omit [Algebra ℚ k] in
/-- **The homology of a free complex** vanishes exactly in the degrees without generators. -/
theorem homologyVanishes_free_iff [Nontrivial k] {I : Type u} (d : I → ℤ) (n : ℤ) :
    (SemifreeModule.free (groundAlgebra k).obj d).toDGModule.HomologyVanishes n ↔
      ∀ i, d i ≠ n := by
  refine ⟨fun h i hi ↦ ?_, fun h x hx ↦ ?_⟩
  · let x : I →₀ k := Finsupp.single i 1
    have hx : (show (SemifreeModule.free (groundAlgebra k).obj d).toDGModule.carrier from x) ∈
        (SemifreeModule.free (groundAlgebra k).obj d).toDGModule.cycles n := by
      refine ⟨SemifreeModule.single_mem _ (m := 0) ?_ (by simpa using hi), free_d d _⟩
      show (1 : k) ∈ groundDeg k 0
      simp [groundDeg]
    obtain ⟨y, -, hy⟩ := h hx
    have h₀ : (0 : I →₀ k) = x := (free_d d y).symm.trans hy
    simpa [x] using DFunLike.congr_fun h₀ i
  · obtain rfl : x = 0 := Finsupp.ext fun j ↦
      eq_zero_of_mem_groundDeg k (sub_ne_zero.2 (h j).symm) (hx.1 j)
    exact zero_mem _

/-- A free complex has cohomological degree at most `n` exactly when its generators have. -/
theorem complexTStructure_le_free_iff [Nontrivial k] {I : Type u} (d : I → ℤ) (n : ℤ) :
    (complexTStructure (groundSemifree k)).le n
      (moduleObject (groundSemifree k) (SemifreeModule.free (groundAlgebra k).obj d)) ↔
        ∀ i, -n ≤ d i := by
  rw [complexTStructure_le_iff, moduleOf_moduleObject]
  exact ⟨fun h i ↦ le_of_not_gt fun hi ↦ (homologyVanishes_free_iff d _).1 (h _ hi) i rfl,
    fun h j hj ↦ (homologyVanishes_free_iff d j).2 fun i ↦ (hj.trans_le (h i)).ne'⟩

/-- A free complex has cohomological degree at least `n` exactly when its generators have. -/
theorem complexTStructure_ge_free_iff [Nontrivial k] {I : Type u} (d : I → ℤ) (n : ℤ) :
    (complexTStructure (groundSemifree k)).ge n
      (moduleObject (groundSemifree k) (SemifreeModule.free (groundAlgebra k).obj d)) ↔
        ∀ i, d i ≤ -n := by
  rw [complexTStructure_ge_iff, moduleOf_moduleObject]
  exact ⟨fun h i ↦ le_of_not_gt fun hi ↦ (homologyVanishes_free_iff d _).1 (h _ hi) i rfl,
    fun h j hj ↦ (homologyVanishes_free_iff d j).2 fun i ↦ ((h i).trans_lt hj).ne⟩

/-- **The unit lies in the heart** and is not zero. -/
theorem unitObject_mem_heart [Nontrivial k] :
    (complexTStructure (groundSemifree k)).le 0 (unitObject (groundSemifree k)) ∧
      (complexTStructure (groundSemifree k)).ge 0 (unitObject (groundSemifree k)) ∧
        ¬ (complexTStructure (groundSemifree k)).ge 1 (unitObject (groundSemifree k)) :=
  ⟨(complexTStructure_le_free_iff _ 0).2 fun _ ↦ by simp,
    (complexTStructure_ge_free_iff _ 0).2 fun _ ↦ by simp,
    fun h ↦ by simpa using (complexTStructure_ge_free_iff _ 1).1 h PUnit.unit⟩

/-- **A complex that is not bounded below**: the sum of the shifts of the unit by `0`, `1`, `2` and
so on. -/
theorem exists_le_not_ge [Nontrivial k] : ∃ x, (complexTStructure (groundSemifree k)).le 0 x ∧
    ∀ n, ¬ (complexTStructure (groundSemifree k)).ge n x := by
  refine ⟨moduleObject (groundSemifree k) (SemifreeModule.free (groundAlgebra k).obj
    fun i : ULift.{u} ℕ ↦ (i.down : ℤ)), (complexTStructure_le_free_iff _ 0).2 fun _ ↦ by simp,
    fun n hn ↦ ?_⟩
  have := (complexTStructure_ge_free_iff _ n).1 hn ⟨(-n).toNat + 1⟩
  push_cast at this
  omega

end ComplementaryLemmas
