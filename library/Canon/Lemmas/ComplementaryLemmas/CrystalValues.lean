import Canon.Lemmas.DerivedGeometry.BaseChange.ModuleTransport
import Canon.Lemmas.DerivedGeometry.IndCoherent.QCohColimits
import Canon.Lemmas.DerivedGeometry.IndProper.ValueTransport
import Canon.Lemmas.DerivedGeometry.SheafSuspensions
import Canon.Lemmas.InfinityCat.CompactOrthogonal
import Canon.Lemmas.InfinityCat.HomotopyOfTStructure
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.PointHeart
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.StableModules

/-!
# The homology of the values of crystals

The value of a crystal at a point of `X_dR` is exact and keeps colimits.  So the crystals whose
value has no homology in degree `n` are closed under extensions and filtered colimits.  A complex
over a field has no homology in degree `n` if its base change to a dg algebra with `H₀ ≠ 0` has
none.  So for a crystal on the point this can be read over any such algebra.

## Main results

* `ComplementaryLemmas.valueVanishes_of_isCoexactTriangle`: extensions.
* `ComplementaryLemmas.isClosedUnderFilteredColimits_valueVanishes`: filtered colimits.
* `ComplementaryLemmas.homologyVanishes_of_baseChange_ground`: base change from a field.
* `ComplementaryLemmas.valueVanishes_point_of_nontrivial`: crystals on the point.
-/

universe u

open CategoryTheory Limits Pretriangulated Simplicial Opposite SSet MonoidalCategory
open DerivedGeometry InfinityCat LanglandsStatement SatakeTheory

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [Field k]

section BaseChange

variable (B : CommDGAlgCat.{u} k) [Nontrivial B.zeroHomology]

/-- A dg algebra over a field whose homology in degree zero is not zero has a linear functional that
is one at the unit, and zero on the differentials and outside degree zero. -/
theorem exists_functional_dgAlgebra : ∃ f : B.obj.carrier →ₗ[k] k, f 1 = 1 ∧
    (∀ b, f (B.obj.d b) = 0) ∧ ∀ m ≠ 0, ∀ b ∈ B.obj.deg m, f b = 0 := by
  have h₁ : (1 : B.obj.carrier) ∉ (B.obj.deg 1).map B.obj.d := by
    rintro ⟨b, hb, hdb⟩
    refine one_ne_zero (α := B.zeroHomology) ?_
    rw [← map_one B.toZeroHomology]
    exact Ideal.Quotient.eq_zero_iff_mem.2 ⟨b, hb, hdb⟩
  obtain ⟨g, hg, hle⟩ := Submodule.exists_le_ker_of_notMem h₁
  let f := (g 1)⁻¹ • g ∘ₗ GradedAlgebra.proj B.obj.deg 0
  have hf (m : ℤ) (hm : m ≠ 0) (b) (hb : b ∈ B.obj.deg m) : f b = 0 := by
    simp [f, GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne B.obj.deg hb hm]
  have hf₀ (b) (hb : b ∈ B.obj.deg 0) : f b = (g 1)⁻¹ * g b := by
    simp [f, GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same B.obj.deg hb]
  refine ⟨f, (hf₀ 1 SetLike.GradedOne.one_mem).trans (inv_mul_cancel₀ hg), fun b => ?_, hf⟩
  induction b using DirectSum.Decomposition.inductionOn B.obj.deg with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | @homogeneous m b =>
    obtain rfl | hm := eq_or_ne m 1
    · rw [hf₀ _ (B.obj.d_mem b.2), LinearMap.mem_ker.1 (hle ⟨b, b.2, rfl⟩), mul_zero]
    · exact hf (m - 1) (sub_ne_zero.2 hm) _ (B.obj.d_mem b.2)

variable {B}

open SemifreeModule Twist in
/-- **Base change from a field detects homology:** a complex over a field has no homology in a
degree if its base change to a dg algebra with `H₀ ≠ 0` has none. -/
theorem homologyVanishes_of_baseChange_ground (φ : (groundAlgebra k).obj ⟶ B.obj)
    (M : SemifreeModule (groundAlgebra k).obj) {n : ℤ}
    (h : (M.baseChange φ).toDGModule.HomologyVanishes n) : M.toDGModule.HomologyVanishes n := by
  obtain ⟨f, h₁, hd, h₀⟩ := exists_functional_dgAlgebra B
  have hφ (c : k) : φ.toAlgHom c = algebraMap k _ c := φ.toAlgHom.commutes c
  have hc (b : B.obj.carrier) (c : k) : f (b * φ.toAlgHom c) = f b * c := by
    rw [hφ, ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have ht (b : B.obj.carrier) : f (twist B.obj b) = f b := by
    induction b using DirectSum.Decomposition.inductionOn B.obj.deg with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | @homogeneous m b =>
      rw [twist_apply b.2]
      obtain rfl | hm := eq_or_ne m 0
      · simp
      · rw [map_zsmul, h₀ m hm b b.2, smul_zero]
  have hk (c : k) : twist (groundAlgebra k).obj c = c := by
    rw [twist_apply (n := 0) (show c ∈ groundDeg k 0 by simp [groundDeg])]
    simp
  let ρ : (M.basis →₀ B.obj.carrier) →+ (M.basis →₀ k) :=
    Finsupp.mapRange.addMonoidHom f.toAddMonoidHom
  have hρ (w : M.basis →₀ B.obj.carrier) :
      ρ (extendD B.obj (fun i => (M.differential i).mapRange φ.toAlgHom (map_zero _)) w) =
        extendD (groundAlgebra k).obj M.differential (ρ w) := by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | single i b =>
      have hi (c : B.obj.carrier) : ρ (Finsupp.single i c) = Finsupp.single i (f c) :=
        Finsupp.mapRange_single (hf := map_zero f)
      rw [hi, extendD_single, extendD_single, map_add, hi, hd]
      refine congrArg₂ (· + ·) rfl (Finsupp.ext fun j => (hc _ _).trans ?_)
      rw [ht, hk]
      rfl
  rintro x ⟨hx, hdx⟩
  obtain ⟨w, hw, hdw⟩ := h (show M.toBaseChange φ x ∈ _ from ⟨M.toBaseChange_mem φ hx,
    (M.toBaseChange_d φ x).symm.trans ((congrArg _ hdx).trans (map_zero _))⟩)
  refine ⟨ρ w, fun i => ?_, (hρ w).symm.trans ((congrArg ρ hdw).trans (Finsupp.ext fun i => ?_))⟩
  · obtain hi | hi := eq_or_ne (n + 1 - M.degree i) 0
    · rw [hi]
      simp [groundDeg]
    · exact (h₀ _ hi _ (hw i)).symm ▸ zero_mem _
  · refine (congrArg f (hφ _)).trans ?_
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h₁, smul_eq_mul, mul_one]

end BaseChange

variable [CharZero k]

/-- The homology of modules in one degree is read on the maps from a compact module. -/
theorem exists_isCardinalCompact_homologyVanishes (v : (DGAlgebra k) _⦋0⦌) (n : ℤ) :
    ∃ c : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌, IsCardinalCompact.{u} Cardinal.aleph0 c ∧
      ∀ x : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌,
        (∀ a, ((tupleOf x.1.1).obj a).toDGModule.HomologyVanishes n) ↔
          Subsingleton (hoObj c ⟶ hoObj x) := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  refine ⟨moduleObject R ((SemifreeModule.unit R.1.obj).shift n),
    StableSheaves.isCardinalCompact_shift_unit R n, fun x => ?_⟩
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
  refine (moduleOf_vanishes_iff (moduleObject R M) n).trans ?_
  let : Preadditive (hoFunctor.obj (moduleCategory R)) :=
    hoPreadditive (StableSheaves.isStableCategory_moduleCategory R)
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
    inferInstanceAs (HasBinaryBiproducts (StableModules R))
  rw [moduleOf_moduleObject, DGModule.homologyVanishes_iff_subsingleton]
  exact (hoUnitHomologyEquiv n M).toEquiv.subsingleton_congr.symm

section Values

variable {X : ClassicalPrestack k} {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌} {n : ℤ}

variable (X y n) in
/-- The homology of the value of a crystal in one degree is read on the maps from a compact
module. -/
theorem exists_isCardinalCompact_valueVanishes :
    ∃ c : (underlying (modProj ((Prestack.dgPoints.algebra X.deRham).app _ y)) : SSet.{u + 1}) _⦋0⦌,
      IsCardinalCompact.{u} Cardinal.aleph0 c ∧
        ∀ F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌, ValueVanishes X F y n ↔
          Subsingleton (hoObj c ⟶ hoObj ((Prestack.underlyingEvaluation X.deRham y).app _ F)) := by
  obtain ⟨c, hc, h⟩ := exists_isCardinalCompact_homologyVanishes
    ((Prestack.dgPoints.algebra X.deRham).app _ y) n
  refine ⟨c, hc, fun F => Iff.trans ?_ (h _)⟩
  unfold ValueVanishes
  rw [tupleOf_sectionValue_eq]
  rfl

/-- **The values of crystals are exact:** if the outer terms of a cofibre sequence of crystals have
no homology in degree `n` at a point, neither has the middle one. -/
theorem valueVanishes_of_isCoexactTriangle
    {T : ((ihom (Δ[1] ⊗ Δ[1])).obj (Prestack.QCoh X.deRham : SSet.{u + 1})) _⦋0⦌}
    (hT : IsCoexactTriangle (Prestack.QCoh X.deRham : SSet.{u + 1}) T)
    (h₀ : ValueVanishes X (squareCorner _ T 0 0) y n)
    (h₁ : ValueVanishes X (squareCorner _ T 1 1) y n) :
    ValueVanishes X (squareCorner _ T 1 0) y n := by
  obtain ⟨c, -, hc⟩ := exists_isCardinalCompact_valueVanishes X y n
  rw [hc] at h₀ h₁ ⊢
  have hC := (SheafSuspensions.qcoh_stable_colimits X.deRham).1
  have hD := StableSheaves.isStableCategory_underlying
    ((Prestack.dgPoints.algebra X.deRham).app _ y)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hC) (hD := hD)
    (Prestack.preservesSmallColimits_underlyingEvaluation X.deRham y)
  let V := StableHomotopy.map hC hD (Prestack.underlyingEvaluation X.deRham y)
  obtain ⟨a, b, d, h⟩ : ∃ (a : stableObj hC (squareCorner _ T 0 0) ⟶
      stableObj hC (squareCorner _ T 1 0)) (b : _ ⟶ stableObj hC (squareCorner _ T 1 1))
      (d : _ ⟶ (stableObj hC (squareCorner _ T 0 0))⟦(1 : ℤ)⟧),
      Triangle.mk a b d ∈ distTriang (StableHomotopy hC) := by
    let := hoPreadditive hC
    let := suspensionHasShift hC
    have := hC.quasicategory
    have := hasZeroObject_hoFunctor hC.exists_zero
    have := additive_shiftFunctor_hoFunctor hC
    let := cofiberPretriangulated hC (suspensionShiftIso hC)
    exact exists_distTriang_of_isCoexactTriangle (φ := suspensionShiftIso hC) (fun _ => Iff.rfl)
      hC hT
  have h₂ (f : stableObj hD c ⟶ V.obj (stableObj hC (squareCorner _ T 1 0))) : f = 0 := by
    obtain ⟨q, hq⟩ := Triangle.coyoneda_exact₂ _ (V.map_distinguished _ h) f (h₁.elim _ _)
    exact hq.trans ((congrArg (· ≫ V.map a) (h₀.elim q (0 : stableObj hD c ⟶ _))).trans zero_comp)
  exact (subsingleton_iff_forall_eq _).2 h₂

variable (X y n) in
/-- **The crystals whose values have no homology in degree `n` at a point are closed under filtered
colimits.** -/
theorem isClosedUnderFilteredColimits_valueVanishes :
    IsClosedUnderFilteredColimits.{u} (Prestack.QCoh X.deRham : SSet.{u + 1})
      {F | ValueVanishes X F y n} := by
  intro K hK p c hf hc hp
  obtain ⟨s, hs, h⟩ := exists_isCardinalCompact_valueVanishes X y n
  have := (StableSheaves.isStableCategory_underlying
    ((Prestack.dgPoints.algebra X.deRham).app _ y)).quasicategory
  obtain ⟨c', h₁, -, h₂⟩ :=
    Prestack.preservesSmallColimits_underlyingEvaluation X.deRham y K hK p c hc
  refine (h _).2 ?_
  rw [← h₁]
  exact isClosedUnderFilteredColimits_of_compact.{u} {s} (fun _ hx => hx ▸ hs) K hK _ c' hf h₂
    (fun i _ hx => hx ▸ (h _).1 (hp i)) s rfl

/-- Along a map from a dg point over the field to one over an algebra with `H₀ ≠ 0`, the value of a
crystal keeps its homology. -/
theorem valueVanishes_of_edge_ground {F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}
    {y' : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge y y')
    {S : {R : CommDGAlgCat.{u} k // IsSemifree R}} [Nontrivial S.1.zeroHomology]
    (h₀ : (Prestack.dgPoints.algebra X.deRham).app _ y = algebraVertex (groundSemifree k))
    (h₁ : (Prestack.dgPoints.algebra X.deRham).app _ y' = algebraVertex S)
    (h : ValueVanishes X F y' n) : ValueVanishes X F y n := by
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq (R := groundSemifree k) (S := S)
    ((e.map (Prestack.dgPoints.algebra X.deRham)).ofEq h₀ h₁)
  obtain ⟨M, hM⟩ := Prestack.exists_valueTuple_eq F h₀
  unfold ValueVanishes at h ⊢
  rw [tupleOf_sectionValue_eq] at h ⊢
  rw [← e.tgt_eq] at h
  rw [hM]
  exact fun _ => homologyVanishes_of_baseChange_ground φ.hom M
    ((Prestack.forall_homologyVanishes_valueTuple_iff F φ hφ.symm (e.src_eq.symm ▸ hM) n).1 h)

end Values

/-- **A crystal on the point has no homology in degree `n`** if its value over some algebra with
`H₀ ≠ 0` has none. -/
theorem valueVanishes_point_of_nontrivial
    {V : (Prestack.QCoh (affineSpacePrestack k 0).deRham : SSet.{u + 1}) _⦋0⦌}
    {y y' : (Prestack.dgPoints (affineSpacePrestack k 0).deRham : SSet.{u + 1}) _⦋0⦌}
    {S : {R : CommDGAlgCat.{u} k // IsSemifree R}} [Nontrivial S.1.zeroHomology]
    (h₀ : (Prestack.dgPoints.algebra (affineSpacePrestack k 0).deRham).app _ y =
      algebraVertex (groundSemifree k))
    (h₁ : (Prestack.dgPoints.algebra (affineSpacePrestack k 0).deRham).app _ y' = algebraVertex S)
    {n : ℤ} (h : ValueVanishes (affineSpacePrestack k 0) V y' n) :
    ValueVanishes (affineSpacePrestack k 0) V y n := by
  obtain ⟨e⟩ := nonempty_edge_point (y' := y') h₀
  exact valueVanishes_of_edge_ground e h₀ h₁ h

end ComplementaryLemmas
