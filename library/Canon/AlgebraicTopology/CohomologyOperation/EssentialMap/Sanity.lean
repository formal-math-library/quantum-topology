import Canon.AlgebraicTopology.CohomologyOperation.EssentialMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Connected.TotallyDisconnected

open Metric

namespace MooreSpace.Sanity

section Essential

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A constant map is not essential. -/
theorem not_essential_const (y : Y) : ¬ (ContinuousMap.const X y).Essential :=
  fun h => h (ContinuousMap.nullhomotopic_of_constant y)

/-- No map into a contractible space is essential (e.g. the non-constant identity of `[0, 1]`). -/
theorem not_essential_of_contractibleSpace [ContractibleSpace Y] (f : C(X, Y)) :
    ¬ f.Essential :=
  fun h => h (by simpa using (id_nullhomotopic Y).comp_left f)

/-- The identity of the discrete two-point space `S⁰ = Bool` is essential. -/
theorem essential_id_bool : (ContinuousMap.id Bool).Essential := by
  rintro ⟨b, ⟨F⟩⟩
  have h : F (0, !b) = F (1, !b) :=
    PreconnectedSpace.constant (f := fun t => F (t, !b)) inferInstance
      ((map_continuous F).comp (continuous_id.prodMk continuous_const))
  rw [F.apply_zero, F.apply_one] at h
  simp at h

/-- Degenerate case: the identity of the empty space is essential (there is no constant map). -/
theorem essential_id_empty : (ContinuousMap.id Empty).Essential := by
  rintro ⟨y, _⟩
  exact y.elim

end Essential

variable (n : ℕ) [NeZero n]

/-- The point `(1, 0)` of the attaching sphere `Sⁿ ⊂ ℂ × ℝⁿ⁻¹`. -/
noncomputable def onePt : sphere (0 : MooreSpace.Ambient n) 1 :=
  ⟨((1 : ℂ), 0), by simp [Prod.norm_def]⟩

/-- The point `(-1, 0)` of the attaching sphere `Sⁿ ⊂ ℂ × ℝⁿ⁻¹`. -/
noncomputable def negOnePt : sphere (0 : MooreSpace.Ambient n) 1 :=
  ⟨((-1 : ℂ), 0), by simp [Prod.norm_def]⟩

/-- The cell of `M(ℤ/m, n)` has dimension `n + 1`. -/
theorem finrank_ambient : Module.finrank ℝ (MooreSpace.Ambient n) = n + 1 := by
  have := NeZero.ne n
  rw [Module.finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  omega

/-- `M(ℤ/1, n)` is contractible (its reduced homology `ℤ/1` vanishes): attaching a cell along a
degree-one map gives a disc. -/
theorem contractibleSpace_one : ContractibleSpace (MooreSpace 1 n) := by
  have hw : ∀ z : ℂ, MooreSpace.winding 1 z = z := by
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · simp [MooreSpace.winding]
    · have h : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by simpa using hz
      simp only [MooreSpace.winding, ContinuousMap.coe_mk, pow_one]
      field_simp
  have ha : ∀ x, MooreSpace.attachingMap 1 n x = x := fun x =>
    Subtype.ext (Prod.ext (hw x.1.1) rfl)
  let e : MooreSpace 1 n ≃ₜ closedBall (0 : MooreSpace.Ambient n) 1 :=
    { toFun := Quot.lift (Sum.elim (fun s => ⟨s.1, sphere_subset_closedBall s.2⟩) id) (by
        rintro _ _ ⟨x⟩
        exact Subtype.ext (congrArg Subtype.val (ha x)).symm)
      invFun := MooreSpace.cellMap 1 n
      left_inv := by
        intro q
        induction q using Quot.ind with
        | mk a =>
          rcases a with s | b
          · exact (Quot.sound (MooreSpace.Rel.glue (m := 1) s)).trans (by rw [ha])
          · rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_quot_lift _
        (Continuous.sumElim (continuous_subtype_val.subtype_mk _) continuous_id)
      continuous_invFun := (MooreSpace.cellMap 1 n).continuous }
  have : ContractibleSpace (closedBall (0 : MooreSpace.Ambient n) 1) :=
    (convex_closedBall (0 : MooreSpace.Ambient n) 1).contractibleSpace
      ⟨0, mem_closedBall_self zero_le_one⟩
  exact e.contractibleSpace

/-- In `M(ℤ/2, n)` the boundary of the cell is wrapped twice around `Sⁿ`: the boundary points
`(1, 0)` and `(-1, 0)` of the cell become the same point. -/
theorem cellMap_two_onePt_eq_negOnePt :
    MooreSpace.cellMap 2 n ⟨(onePt n).1, sphere_subset_closedBall (onePt n).2⟩ =
      MooreSpace.cellMap 2 n ⟨(negOnePt n).1, sphere_subset_closedBall (negOnePt n).2⟩ := by
  have h : MooreSpace.attachingMap 2 n (onePt n) = MooreSpace.attachingMap 2 n (negOnePt n) :=
    Subtype.ext (Prod.ext (by simp [MooreSpace.attachingMap, MooreSpace.winding, onePt,
      negOnePt]) rfl)
  exact (Quot.sound (MooreSpace.Rel.glue (m := 2) (onePt n))).trans
    ((congrArg (fun x => Quot.mk (MooreSpace.Rel 2 n) (Sum.inl x)) h).trans
      (Quot.sound (MooreSpace.Rel.glue (m := 2) (negOnePt n))).symm)

omit [NeZero n] in
/-- The attaching map is sensitive to `m`: the degree-`0` self-map `attachingMap 0 n` of `Sⁿ` is
not surjective, as it misses `(-1, 0) ∈ Sⁿ`. -/
theorem negOnePt_not_mem_range_attachingMap_zero :
    negOnePt n ∉ Set.range (MooreSpace.attachingMap 0 n) := by
  rintro ⟨p, hp⟩
  have key : ‖(p : MooreSpace.Ambient n).1‖ = -1 := by
    simpa [MooreSpace.attachingMap, MooreSpace.winding, negOnePt] using
      congrArg (fun q : sphere (0 : MooreSpace.Ambient n) 1 =>
        ((q : MooreSpace.Ambient n).1).re) hp
  linarith [norm_nonneg (p : MooreSpace.Ambient n).1]

end MooreSpace.Sanity
