/-
Tests for birational charts over the rationals on the moduli space of framed local systems.
-/
import Canon.FockGoncharov.HigherTeichmuller.BirationalChart
import Canon.Lemmas.FockGoncharov.Atlas.BirationalChart
import Canon.Lemmas.FockGoncharov.DiscChart
import Canon.Lemmas.FockGoncharov.PointModels
import Canon.Lemmas.FockGoncharov.TetrahedralSystem
import Canon.Lemmas.Surface.TetrahedralSphereType
import Canon.Lemmas.Surface.TypeCompact
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Real.Basic

/-!
# Tests for `FockGoncharov.IsBirationalChartOverRat`

* The sphere with four punctures cut into the faces of a tetrahedron: the coordinates are a
  birational chart over `ℚ` for every `m`.
* Four lines in the plane with their cross-ratio: a chart that misses a point of the torus.  A disc
  with three marked points needs no coordinate, one with four marked points needs one.
* Failing examples: a chart defined over `ℚ(i)` alone, coordinates that do not separate, generic
  systems with automorphisms, and four lines of one cross-ratio, which are not dense.
* Consequence: over every field each point of an open part of the torus is the coordinate of
  exactly one isomorphism class of generic systems.
-/

namespace FockGoncharov.BirationalChartSanity

open Surface Matrix
open scoped MatrixGroups Topology

/-- The real example: the tetrahedron. -/
theorem isBirationalChartOverRat_tetrahedron (m : ℕ) (hm : 0 < m) :
    IsBirationalChartOverRat (m := m) (P := TetrahedralSphere.corners) fun _ _ =>
      HasCoordinates TetrahedralSphere.triangulation TetrahedralSystem.edgeOrientation := by
  have : CompactSpace TetrahedralSphere.Space := TetrahedralSphere.isOfType_space.compactSpace
  refine isBirationalChartOverRat_hasCoordinates hm (fun e => ?_)
    fun q => exists_isMate TetrahedralSphere.isOfType_space _ q
  rw [TetrahedralSphere.triangulation_side]
  fin_cases e <;> rfl

/-- **The systems with coordinates are dense**, with their framings: every system on the sphere with
four punctures is a limit of systems with coordinates. -/
theorem exists_isLimit_tetrahedron {m : ℕ} (L : FramedLocalSystem ℂ m TetrahedralSphere.corners) :
    ∃ Lseq : ℕ → FramedLocalSystem ℂ m TetrahedralSphere.corners,
      FramedLocalSystem.IsLimit Lseq L ∧
      ∀ k, ∃ x, HasCoordinates TetrahedralSphere.triangulation TetrahedralSystem.edgeOrientation
        (Lseq k) x := by
  have : CompactSpace TetrahedralSphere.Space := TetrahedralSphere.isOfType_space.compactSpace
  refine exists_isLimit_hasCoordinates (fun e => ?_)
    (fun q => exists_isMate TetrahedralSphere.isOfType_space _ q) L
  rw [TetrahedralSphere.triangulation_side]
  fin_cases e <;> rfl

/-- Four lines in the plane have their cross-ratio as a birational coordinate: it takes every
value in the torus but `-1`, where two of the lines meet. -/
theorem isBirationalChartOverRat_crossRatio :
    IsBirationalChartOverRat (m := 2) (P := FourLineModel.punctures) (I := Unit)
      fun _ _ L x => FourLineModel.HasCrossRatio L (x ()) where
  injective_classes K _ _ :=
    ⟨fun L x h _ => h.1,
      fun L L' x x' h h' =>
        ⟨fun e => funext fun _ => (h.2.2.of_isIsomorphic e).eq h'.2.2,
          fun e => h.2.2.isIsomorphic (e ▸ h'.2.2)⟩,
      fun L L' x h e => ⟨h.1, h.2.1, h.2.2.of_isIsomorphic e⟩⟩
  eq_one K _ _ L x h η hη := h.2.2.eq_one hη
  exists_matrices := by
    open MvPolynomial in
    refine ⟨inferInstance, fun _ _ _ => 1, fun p _ => ![!![1, 0; 0, 1], !![-1, 0; 1, 1],
      !![0, 1; 1, 0], !![X (), 1; 1, 0]] (FourLineModel.index p), X () + 1, fun e => ?_,
      fun K _ _ x hx hΔ =>
      ⟨FourLineModel.system (x ()), ⟨hx (), by simpa using hΔ, FourLineModel.hasLines_system _⟩,
        fun a b γ => ⟨1, by simp, by simp [FourLineModel.system]⟩,
        fun p z => ⟨FourLineModel.frames (x ()) (FourLineModel.index p), ?_, rfl⟩⟩, fun L => ?_⟩
    · simpa using congrArg (eval fun _ : Unit => (1 : ℚ)) e
    · beta_reduce
      generalize FourLineModel.index p = k
      ext i j
      fin_cases k <;> fin_cases i <;> fin_cases j <;>
        simp [FourLineModel.frames, GeneralLinearGroup.mkOfDetNeZero]
    · obtain ⟨Lseq, hlim, ht⟩ := FourLineModel.exists_isLimit_hasCrossRatio L
      exact ⟨Lseq, hlim, fun k =>
        ⟨fun _ => (ht k).choose, (ht k).choose_spec, by simpa using (ht k).choose_spec.2.1⟩⟩
  map K K' _ _ _ _ φ L L' A B x hL hL' h :=
    ⟨(map_ne_zero φ).2 h.1, by simpa using (map_ne_zero φ).2 h.2.1, h.2.2.map φ hL hL'⟩

/-- A chart without coordinates defined over the fields with a square root of `-1` alone is not
defined over `ℚ`. -/
theorem not_isBirationalChartOverRat_gaussian :
    ¬ IsBirationalChartOverRat (m := 2) (P := (∅ : Finset PEmpty)) (I := Empty)
      fun K _ _ _ => ∃ z : K, z * z = -1 := by
  intro h
  obtain ⟨-, A, B, Δ, hΔ, hAB, -⟩ := h.exists_matrices
  obtain ⟨L, ⟨z, hz⟩, -⟩ := hAB ℝ Empty.elim (fun i => i.elim) fun e => hΔ <|
    MvPolynomial.funext fun q => (algebraMap ℚ ℝ).injective <| by
      rw [Subsingleton.elim q Empty.elim, map_zero, map_zero, ← e,
        Subsingleton.elim (Empty.elim : Empty → ℝ) (algebraMap ℚ ℝ ∘ Empty.elim),
        MvPolynomial.aeval_algebraMap_apply, MvPolynomial.aeval_eq_eval]
  nlinarith [mul_self_nonneg z]

/-- Coordinates that do not separate the classes are no chart. -/
theorem not_isBirationalChartOverRat_notSeparated :
    ¬ IsBirationalChartOverRat (m := 2) (P := (∅ : Finset PEmpty)) (I := Unit)
      fun _ _ _ x => x () ≠ 0 := by
  intro h
  obtain ⟨-, A, B, Δ, hΔ, hAB, -⟩ := h.exists_matrices
  obtain ⟨x, hx⟩ : ∃ x : Unit → ℚ, MvPolynomial.eval x (Δ * MvPolynomial.X ()) ≠ 0 := by
    by_contra! hc
    exact mul_ne_zero hΔ (MvPolynomial.X_ne_zero ())
      (MvPolynomial.funext fun y => (hc y).trans (map_zero _).symm)
  rw [map_mul, mul_ne_zero_iff, MvPolynomial.eval_X] at hx
  obtain ⟨L, hL, -⟩ := hAB ℚ x (fun _ => hx.2) fun e => hx.1
    ((congrArg (fun f => MvPolynomial.eval₂ f x Δ) (Subsingleton.elim (RingHom.id ℚ) _)).trans e)
  have e := ((h.injective_classes ℚ).2.1 L L x (2 • x) hL (by simpa using hx.2)).1
    (isIsomorphic_of_isEmpty L L)
  have e' := congrFun e ()
  simp at e'
  exact hx.2 (by linarith)

/-- A point, whose systems have all of `PGL₂` as automorphisms, has no chart. -/
theorem not_isBirationalChartOverRat_automorphisms :
    ¬ IsBirationalChartOverRat (m := 2) (P := (∅ : Finset PUnit)) (I := Empty)
      fun _ _ _ _ => True := by
  intro h
  let L : FramedLocalSystem ℚ 2 (∅ : Finset PUnit) :=
    constantSystem fun p => absurd p.2 (Finset.notMem_empty _)
  let u : GL (Fin 2) ℚ := GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp [det_fin_two])
  have e := congrFun (h.eq_one ℚ L Empty.elim trivial _
    (isIsomorphism_of_subsingleton L L (ProjGenLinGroup.mk u))) ⟨PUnit.unit, by simp⟩
  obtain ⟨c, hc⟩ := GeneralLinearGroup.center_eq_range_scalar (n := Fin 2) (R := ℚ) ▸
    ProjGenLinGroup.mk_eq_one.1 e
  have h01 := congrArg (fun g : GL (Fin 2) ℚ => (g : Matrix (Fin 2) (Fin 2) ℚ) 0 1) hc
  simp [u, GeneralLinearGroup.mkOfDetNeZero] at h01

/-- On the closed disc with three marked points the systems with three different lines are a chart
without coordinates. -/
theorem isBirationalChartOverRat_triangle :
    IsBirationalChartOverRat (m := 2) (P := FurtherNotions.MarkedDisc.corners) (I := Empty)
      fun _ _ L _ => Function.Injective (FurtherNotions.MarkedDisc.centreFlag L) :=
  FurtherNotions.MarkedDisc.isBirationalChartOverRat_triangle

/-- On the closed disc with four marked points a chart needs a coordinate: whatever the generic
systems are, without coordinates they are one class, and no class is dense. -/
theorem not_isBirationalChartOverRat_disc (ψ : ∀ (K : Type) [Field K],
      FramedLocalSystem K 2 FourLineModel.punctures → (Empty → K) → Prop) :
    ¬ IsBirationalChartOverRat ψ :=
  FourLineModel.not_isBirationalChartOverRat ψ

/-- So four lines of one cross-ratio are no chart. -/
theorem not_isBirationalChartOverRat_closedPoint :
    ¬ IsBirationalChartOverRat (m := 2) (P := FourLineModel.punctures) (I := Empty)
      fun _ _ L _ => FourLineModel.IsStandard L :=
  not_isBirationalChartOverRat_disc _

/-- Over every field of characteristic zero the coordinates are a bijection from classes of
generic systems onto an open part of the torus. -/
theorem exists_unique_class {m : ℕ} {M : Type*} [TopologicalSpace M] {P : Finset M} {I : Type}
    {ψ : ∀ (K : Type) [Field K], FramedLocalSystem K m P → (I → K) → Prop}
    (h : IsBirationalChartOverRat ψ) :
    ∃ Δ : MvPolynomial I ℚ, Δ ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (x : I → K),
      (∀ i, x i ≠ 0) → MvPolynomial.aeval x Δ ≠ 0 →
        ∃ L, ψ K L x ∧ ∀ L', ψ K L' x ↔ L.IsIsomorphic L' := by
  obtain ⟨-, A, B, Δ, hΔ, hAB, -⟩ := h.exists_matrices
  refine ⟨Δ, hΔ, fun K _ _ x hx hx' => ?_⟩
  obtain ⟨L, hL, -⟩ := hAB K x hx hx'
  exact ⟨L, hL, fun L' => ⟨fun hL' => ((h.injective_classes K).2.1 L L' x x hL hL').2 rfl,
    fun hiso => (h.injective_classes K).2.2 L L' x hL hiso⟩⟩

end FockGoncharov.BirationalChartSanity
