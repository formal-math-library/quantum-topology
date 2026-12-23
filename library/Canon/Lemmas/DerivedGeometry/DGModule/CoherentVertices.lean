import Canon.DerivedGeometry.DG.CoherentModules
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.ModuleMaps
import Canon.Lemmas.DerivedGeometry.DGModule.Shift

/-!
# Vertices and edges of the coherent modules

A coherent semifree module is a vertex of the coherent modules, an edge of modules between two of
them an edge of coherent modules, and even shifts keep coherence. Over the ground ring the free
module on one generator is coherent and has non-zero homology in degree zero.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat SSet DerivedGeometry.DGModule

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (P : SemifreeModule R.1.obj)

/-- An even shift of a coherent module is coherent. -/
theorem SemifreeModule.isCoherent_shift_even (h : P.toDGModule.IsCoherent) (q : ℤ) :
    (P.shift (2 * q)).toDGModule.IsCoherent := by
  have he : Even (2 * q) := even_two_mul q
  have hd : P.shiftDifferential (2 * q) = P.differential := funext fun i => by
    refine Finsupp.ext fun b => ?_
    simp [SemifreeModule.shiftDifferential, SemifreeModule.suspend, Twist.twistPow, he,
      Int.negOnePow_even _ he]
  have hmem : ∀ (n : ℤ) (x : P.basis →₀ R.1.obj.carrier),
      x ∈ (P.shift (2 * q)).degSubgroup n ↔ x ∈ P.degSubgroup (n - 2 * q) := fun n x => by
    refine forall_congr' fun (i : P.basis) => ?_
    show x i ∈ R.1.obj.deg (n - (P.degree i + 2 * q)) ↔ _
    rw [show n - (P.degree i + 2 * q) = n - 2 * q - P.degree i by ring]
  have hD : ∀ x : P.basis →₀ R.1.obj.carrier,
      (P.shift (2 * q)).toDGModule.d x = P.toDGModule.d x := fun x => by
    show SemifreeModule.extendD _ (P.shiftDifferential (2 * q)) x =
      SemifreeModule.extendD _ P.differential x
    rw [hd]
  have hc : ∀ n (x : P.basis →₀ R.1.obj.carrier),
      x ∈ (P.shift (2 * q)).toDGModule.cycles n ↔ x ∈ P.toDGModule.cycles (n - 2 * q) :=
    fun n x => and_congr (hmem n x) (Iff.of_eq (congrArg (· = 0) (hD x)))
  have hb : ∀ n (x : P.basis →₀ R.1.obj.carrier),
      x ∈ (P.shift (2 * q)).toDGModule.boundaries n ↔
        x ∈ P.toDGModule.boundaries (n - 2 * q) := fun n x => by
    refine AddSubgroup.mem_map.trans (Iff.trans ?_ AddSubgroup.mem_map.symm)
    refine exists_congr fun (y : P.basis →₀ R.1.obj.carrier) => and_congr ?_ ?_
    · show y ∈ (P.shift (2 * q)).degSubgroup (n + 1) ↔ y ∈ P.degSubgroup (n - 2 * q + 1)
      rw [hmem, show n + 1 - 2 * q = n - 2 * q + 1 by ring]
    · exact Iff.of_eq (congrArg (· = x) (hD y))
  obtain ⟨⟨a, b, hab⟩, hfin⟩ := h
  refine ⟨⟨a + 2 * q, b + 2 * q, fun n hn (x : P.basis →₀ R.1.obj.carrier) hx =>
    (hb n x).2 (hab (n - 2 * q) (by omega) ((hc n x).1 hx))⟩, fun n => ?_⟩
  obtain ⟨s, hs, hgen⟩ := hfin (n - 2 * q)
  refine ⟨s, fun x hx => (hc n x).2 (hs hx), fun (x : P.basis →₀ R.1.obj.carrier) hx => ?_⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 (hgen ((hc n x).1 hx))
  exact add_mem (AddSubgroup.mem_sup_left hy) (AddSubgroup.mem_sup_right ((hb n z).2 hz))

/-- A semifree module that is coherent, as a vertex of the coherent modules. -/
noncomputable def coherentVertex (h : P.toDGModule.IsCoherent) : (coherentModules R) _⦋0⦌ :=
  ⟨moduleObject R P, fun v => by
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    show (moduleCategory R).map (𝟙 _) (moduleObject R P) ∈ coherentModuleObjects R
    exact (ConcreteCategory.congr_hom ((moduleCategory R).map_id _) (moduleObject R P)).symm ▸
      fun _ => h⟩

/-- A vertex of the coherent modules is a coherent object. -/
theorem coherentModules_vertex_mem (x : (coherentModules R) _⦋0⦌) : x.1 ∈ coherentModuleObjects R := by
  have h : (moduleCategory R).map (𝟙 _) x.1 ∈ coherentModuleObjects R := x.2 (𝟙 _)
  have e : (moduleCategory R).map (𝟙 (op ⦋0⦌)) x.1 = x.1 :=
    ConcreteCategory.congr_hom ((moduleCategory R).map_id (op ⦋0⦌)) x.1
  exact e ▸ h

/-- An edge of modules between coherent ones, as an edge of coherent modules. -/
noncomputable def coherentEdge {x y : (coherentModules R) _⦋0⦌} (e : SSet.Edge x.1 y.1) :
    SSet.Edge x y :=
  SSet.Edge.mk ⟨e.edge, fun v => by
    rw [SimplexCategory.eq_const_of_zero v]
    generalize v.toOrderHom 0 = i
    match i with
    | 0 =>
      rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 from
        SimplexCategory.Hom.ext _ _ (by ext a; fin_cases a; rfl)]
      exact (congrArg (· ∈ coherentModuleObjects R) e.src_eq).mpr (coherentModules_vertex_mem x)
    | 1 =>
      rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 from
        SimplexCategory.Hom.ext _ _ (by ext a; fin_cases a; rfl)]
      exact (congrArg (· ∈ coherentModuleObjects R) e.tgt_eq).mpr (coherentModules_vertex_mem y)⟩
    (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)


/-- The ground ring, as a semifree algebra. -/
noncomputable abbrev groundModel : {R : CommDGAlgCat.{0} ℚ // IsSemifree R} :=
  ⟨groundAlgebra ℚ, isSemifree_groundAlgebra ℚ⟩

/-- The free module on one generator over the ground ring. -/
noncomputable abbrev groundLine : SemifreeModule groundModel.1.obj :=
  SemifreeModule.unit _

/-- Its elements outside degree zero vanish. -/
theorem groundLine_eq_zero {n : ℤ} (hn : n ≠ 0) {x : PUnit.{1} →₀ ℚ}
    (hx : x ∈ groundLine.degSubgroup n) : x = 0 :=
  Finsupp.ext fun i => eq_zero_of_mem_groundDeg ℚ (show n - 0 ≠ 0 by omega) (hx i)

/-- It is coherent. -/
theorem isCoherent_groundLine : groundLine.toDGModule.IsCoherent := by
  refine ⟨⟨0, 0, fun n hn (x : PUnit.{1} →₀ ℚ) hx => ?_⟩, fun n => ?_⟩
  · rw [groundLine_eq_zero (show n ≠ 0 by omega) hx.1]
    exact zero_mem _
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨{(groundLine.gen PUnit.unit).val}, ?_, fun (x : PUnit.{1} →₀ ℚ) _ => ?_⟩
    · rw [Finset.coe_singleton, Set.singleton_subset_iff]
      refine ⟨(groundLine.gen PUnit.unit).mem, ?_⟩
      exact (groundLine.d_gen PUnit.unit).trans rfl
    · refine AddSubgroup.mem_sup_left (AddSubgroup.subset_closure
        ⟨x PUnit.unit, by simp [groundDeg], rfl, _, Finset.mem_singleton_self _, ?_⟩)
      show x PUnit.unit • (Finsupp.single PUnit.unit (1 : ℚ) : PUnit.{1} →₀ ℚ) = x
      exact Finsupp.ext fun i => by simp
  · refine ⟨∅, by simp, fun (x : PUnit.{1} →₀ ℚ) hx => ?_⟩
    rw [groundLine_eq_zero hn hx.1]
    exact zero_mem _

/-- Its homology of degree zero is not zero. -/
instance nontrivial_groundLine : Nontrivial (groundLine.toDGModule.homology 0) := by
  let v : groundLine.toDGModule.cycles 0 := ⟨(groundLine.gen PUnit.unit).val,
    (groundLine.gen PUnit.unit).mem, (groundLine.d_gen PUnit.unit).trans rfl⟩
  refine nontrivial_of_ne (QuotientAddGroup.mk v : groundLine.toDGModule.homology 0) 0 fun h => ?_
  have hv : v.1 ∈ groundLine.toDGModule.boundaries 0 := (QuotientAddGroup.eq_zero_iff v).1 h
  obtain ⟨x, hx, e⟩ := AddSubgroup.mem_map.1 hv
  have h0 : x = (0 : PUnit.{1} →₀ ℚ) := groundLine_eq_zero (by norm_num) hx
  replace e := ((congrArg groundLine.toDGModule.d h0).trans (map_zero groundLine.toDGModule.d)).symm.trans e
  exact one_ne_zero (α := ℚ) ((DFunLike.congr_fun
    (show (0 : PUnit.{1} →₀ ℚ) = Finsupp.single PUnit.unit 1 from e) PUnit.unit).trans
      Finsupp.single_eq_same).symm

end DerivedGeometry
