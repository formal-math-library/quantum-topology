/-
The annulus with one special point on each circle and a local system with monodromy.
-/
import Canon.FockGoncharov.HigherTeichmuller.FramingActions
import Canon.Lemmas.FockGoncharov.Atlas.CornerFlag
import Canon.Lemmas.FockGoncharov.DualFlag
import Canon.Lemmas.FockGoncharov.PunctureMonodromy
import Canon.Lemmas.Skein.AnnulusTopCharts
import Canon.Lemmas.TopManifold.Boundary
import Canon.Skein.Muller.Witnesses.AnnulusTriangles
import Mathlib.Tactic

/-!
# The annulus with two special points

The round annulus with radii `1` and `2` has one special point on each circle and is cut into two
triangles, both counterclockwise in the plane.  A local system transports by `φ` of the change of
`log z`.

## Main definitions and statements

* `FockGoncharov.FramingActionsAnnulus.triangulation`, `FockGoncharov.FramingActionsAnnulus.system`.
* `FockGoncharov.FramingActionsAnnulus.isCornerFlag_iff`: the flags at the corners.
* `FockGoncharov.FramingActionsAnnulus.isRotationImage_iff`,
  `FockGoncharov.FramingActionsAnnulus.isComponentRotationImage_iff`: each special point comes once
  around its circle, so its flag is multiplied by the monodromy: of the clockwise turn on the
  outer circle, of the counterclockwise turn on the inner one.
* `FockGoncharov.FramingActionsAnnulus.mark_notMem_component`: the two circles are two components.
-/

open CategoryTheory HigherTeichmuller Filter Topology Set Surface Surface.CutExamples FockGoncharov
open FockGoncharov.UnipotentPuncture (origin windingSystem)
open Skein.AnnulusTriangles (point strip toComplex toComplex_point exists_point_eq lowMark
  highMark squarePoint squarePoint_mem closedFace continuous_closedFace closedFace_mem_marks_iff
  exists_closedFace_eq closedFace_eq_iff sideLeTwo_side lowMark_ne_highMark)
open scoped MatrixGroups Manifold Real

noncomputable section

namespace FockGoncharov.FramingActionsAnnulus

universe v

/-- The special points. -/
def marks : Finset CutExamples.Annulus :=
  Finset.cons lowMark {highMark} (by simpa using lowMark_ne_highMark)

/-- The special points as a set. -/
theorem coe_marks : (marks : Set CutExamples.Annulus) = {lowMark, highMark} := by
  simp [marks]

/-- The two triangles. -/
def triangulation :
    IdealTriangulation ↥((marks : Set CutExamples.Annulus)ᶜ) (Fin 2) (Fin 4) :=
  IdealTriangulation.ofClosed (marks : Set CutExamples.Annulus) Skein.AnnulusTriangles.side
    (by decide) sideLeTwo_side closedFace continuous_closedFace
    (fun _ _ => exists_closedFace_eq _)
    (fun f x => coe_marks.symm ▸ closedFace_mem_marks_iff f x) closedFace_eq_iff

/-- The round picture is continuous. -/
theorem continuous_toComplex : Continuous toComplex :=
  Skein.AnnulusTriangles.contMDiff_toComplex.continuous

/-- The round picture avoids the origin. -/
theorem toComplex_ne_zero (p : CutExamples.Annulus) : toComplex p ≠ 0 := by
  obtain ⟨q, -, hq, rfl⟩ := exists_point_eq p
  rw [toComplex_point hq]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith [hq.2])) (Complex.exp_ne_zero _)

/-- The outer special point is at `2`. -/
theorem toComplex_lowMark : toComplex lowMark = 2 := by
  rw [lowMark, toComplex_point (by simp [strip])]
  simp

/-- The inner special point is at `1`. -/
theorem toComplex_highMark : toComplex highMark = 1 := by
  rw [highMark, toComplex_point (by simp [strip])]
  norm_num

/-- The round picture into the punctured plane. -/
def toPunctured : C(↥((marks : Set CutExamples.Annulus)ᶜ), ↥((origin : Set ℂ)ᶜ)) :=
  ⟨fun z => ⟨toComplex z, by simpa using toComplex_ne_zero z⟩,
    (continuous_toComplex.comp continuous_subtype_val).subtype_mk
      fun z => by simpa using toComplex_ne_zero z⟩

variable {K : Type v} [Field K] {m : ℕ} (φ : Multiplicative ℂ →* PGL(m, K))

/-- The circle of a special point: `0` the outer, `1` the inner. -/
def markIndex (p : marks) : Fin 2 :=
  open Classical in if (p : CutExamples.Annulus) = lowMark then 0 else 1

/-- Transport by `φ` of the change of the logarithm, with the flags that are `φ (log z) • Φ`
near the two special points, for the principal logarithm. -/
def system (Φ : Fin 2 → Flag K m) : FramedLocalSystem K m marks where
  localSystem := FundamentalGroupoid.map toPunctured ⋙ windingSystem φ
  flag p z := φ (.ofAdd (Complex.log (toComplex z))) • Φ (markIndex p)
  flag_flat p := by
    refine ⟨toComplex ⁻¹' {w | 0 < w.re}, ?_, fun x y γ hγ => ?_⟩
    · refine ((isOpen_lt continuous_const Complex.continuous_re).preimage
        continuous_toComplex).mem_nhds ?_
      rcases Finset.mem_cons.1 p.2 with h | h
      · simp [h, toComplex_lowMark]
      · simp [Finset.mem_singleton.1 h, toComplex_highMark]
    · show _ = φ (.ofAdd (Complex.pathLogChange Subtype.val (γ.map toPunctured.continuous))) • _
      have e : Complex.pathLogChange Subtype.val (γ.map toPunctured.continuous) =
          Complex.log (toComplex y) - Complex.log (toComplex x) := by
        refine (Complex.logChange_eq (ℓ := fun t => Complex.log (toComplex (γ t))) ?_
          fun t => Complex.exp_log (toComplex_ne_zero _)).trans (by simp)
        exact (continuous_toComplex.comp
          (continuous_subtype_val.comp γ.continuous)).clog fun t => Or.inl (hγ t)
      rw [e, smul_smul, ← map_mul, ← ofAdd_add, sub_add_cancel]

/-- The logarithm along the strip. -/
def stripLog (q : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (Real.log (2 - q 1) : ℂ) + ((2 * π * q 0 : ℝ) : ℂ) * Complex.I

/-- It is a logarithm of the round picture. -/
theorem exp_stripLog {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ strip) :
    Complex.exp (stripLog q) = toComplex (point q) := by
  rw [toComplex_point hq, stripLog, Complex.exp_add, ← Complex.ofReal_exp,
    Real.exp_log (by linarith [hq.2])]

/-- The affine maps of the triangles are continuous. -/
theorem continuous_squarePoint (f : Fin 2) :
    Continuous fun z : idealTriangle => squarePoint f (z : Fin 3 → ℝ) := by
  have hc : ∀ i : Fin 3, Continuous fun z : idealTriangle => (z : Fin 3 → ℝ) i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  fin_cases f <;>
    exact (PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;>
        first | exact hc 1 | exact hc 2 | exact continuous_const.sub (hc 2) |
          exact (hc 1).add (hc 2))

/-- The logarithm in the face `f`. -/
def faceLog (f : Fin 2) (z : idealTriangle) : ℂ :=
  stripLog (squarePoint f z.1)

/-- The logarithm in a face is continuous. -/
theorem continuous_faceLog (f : Fin 2) : Continuous (faceLog f) := by
  have h : ∀ i : Fin 2, Continuous fun z : idealTriangle => squarePoint f z.1 i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
      (continuous_squarePoint f)
  refine (Complex.continuous_ofReal.comp ((continuous_const.sub (h 1)).log fun z e => ?_)).add
    ((Complex.continuous_ofReal.comp (continuous_const.mul (h 0))).mul continuous_const)
  have := ((squarePoint_mem z.2.1).2 : squarePoint f z.1 1 ∈ Icc (0 : ℝ) 1).2
  simp only [Pi.sub_apply] at e
  linarith

/-- The characteristic maps of the faces in the annulus. -/
theorem faceMap_coe (f : Fin 2) (z : idealTriangle) :
    (triangulation.faceMap f z : CutExamples.Annulus) = point (squarePoint f z.1) :=
  IdealTriangulation.ofClosed_faceMap_coe _ _ _ _ _ _ _ _ _ f z

/-- It is a logarithm of the round picture along the face. -/
theorem exp_faceLog (f : Fin 2) (z : idealTriangle) :
    Complex.exp (faceLog f z) = toComplex (triangulation.faceMap f z : CutExamples.Annulus) := by
  rw [faceMap_coe, faceLog, exp_stripLog (squarePoint_mem z.2.1).2]

/-- The circle of each corner. -/
def vertex : Fin 2 → Fin 3 → Fin 2 :=
  ![![0, 0, 1], ![0, 1, 1]]

/-- The sheet of each corner. -/
def sheet : Fin 2 → Fin 3 → Fin 2 :=
  ![![0, 1, 0], ![1, 1, 0]]

/-- The special point of each circle. -/
def mark : Fin 2 → CutExamples.Annulus :=
  ![lowMark, highMark]

/-- Both special points are marked. -/
theorem mark_mem (a : Fin 2) : mark a ∈ marks := by
  fin_cases a <;> simp [mark, marks]

/-- The index of the special point of a circle is that circle. -/
theorem markIndex_mark (a : Fin 2) : markIndex ⟨mark a, mark_mem a⟩ = a := by
  fin_cases a <;> simp [markIndex, mark, lowMark_ne_highMark.symm]

/-- A marked point is the special point of its circle. -/
theorem eq_mark (p : marks) : p = ⟨mark (markIndex p), mark_mem _⟩ := by
  refine Subtype.ext ?_
  rcases Finset.mem_cons.1 p.2 with h | h
  · simp [markIndex, h, mark]
  · simp [markIndex, Finset.mem_singleton.1 h, mark, lowMark_ne_highMark.symm]

/-- The vertices of the triangles in the strip. -/
theorem squarePoint_single (f : Fin 2) (i : Fin 3) :
    squarePoint f (Pi.single i 1) = !₂[((sheet f i : ℕ) : ℝ), ((vertex f i : ℕ) : ℝ)] := by
  ext j
  fin_cases f <;> fin_cases i <;> fin_cases j <;> simp [squarePoint, sheet, vertex]

/-- The vertices of the triangles go to the special points. -/
theorem closedFace_single (f : Fin 2) (i : Fin 3) :
    closedFace f ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩ = mark (vertex f i) := by
  show point (squarePoint f (Pi.single i 1)) = _
  rw [squarePoint_single]
  fin_cases f <;> fin_cases i <;> simp [sheet, vertex, mark, lowMark, highMark, point]

/-- Each corner of a face tends to the special point of its circle. -/
theorem tendsto_corner (f : Fin 2) (i : Fin 3) :
    Tendsto (fun z => (triangulation.faceMap f z : CutExamples.Annulus))
      (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ))) (𝓝 (mark (vertex f i))) := by
  have ht : Tendsto (fun z : idealTriangle => toSimplex z)
      (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ)))
      (𝓝 ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩) := by
    rw [IsInducing.subtypeVal.nhds_eq_comap, tendsto_comap_iff]
    exact tendsto_comap
  rw [← closedFace_single]
  exact ((continuous_closedFace f).tendsto _).comp ht

/-- The transport in a face is given by the change of its logarithm. -/
theorem transport_face (Φ : Fin 2 → Flag K m) (f : Fin 2) (z y : idealTriangle) :
    transport (system φ Φ).localSystem
      ((trianglePath z y).map (triangulation.faceC f).continuous) =
      φ (.ofAdd (faceLog f y - faceLog f z)) := by
  show φ (.ofAdd (Complex.pathLogChange Subtype.val
    (((trianglePath z y).map (triangulation.faceC f).continuous).map toPunctured.continuous))) = _
  congr 2
  refine (Complex.logChange_eq (ℓ := fun t => faceLog f (trianglePath z y t))
    ((continuous_faceLog f).comp (trianglePath z y).continuous) fun t => exp_faceLog f _).trans ?_
  simp

/-- **The flag at a corner**, seen from a point of its face. -/
theorem isCornerFlag_iff (Φ : Fin 2 → Flag K m) (f : Fin 2) (i : Fin 3) (y : idealTriangle)
    (G : Flag K m) :
    IsCornerFlag triangulation (system φ Φ) f i y G ↔
      G = φ (.ofAdd (faceLog f y - (sheet f i : ℕ) * (2 * π * Complex.I))) • Φ (vertex f i) := by
  have hev : ∀ᶠ z in comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ)),
      Complex.log (toComplex (triangulation.faceMap f z : CutExamples.Annulus)) =
        faceLog f z - (sheet f i : ℕ) * (2 * π * Complex.I) := by
    have hc : Continuous fun x : Fin 3 → ℝ => squarePoint f x 0 := by
      fin_cases f <;> simp [squarePoint] <;> fun_prop
    have ht : Tendsto (fun z : idealTriangle => squarePoint f z.1 0)
        (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ))) (𝓝 ((sheet f i : ℕ) : ℝ)) := by
      have := (hc.tendsto (Pi.single i 1)).comp (tendsto_comap (f := (Subtype.val :
        idealTriangle → Fin 3 → ℝ)))
      rw [squarePoint_single] at this
      simpa [Function.comp_def] using this
    filter_upwards [ht.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))]
      with z hz
    rw [Real.dist_eq, abs_lt] at hz
    have hπ := Real.pi_pos
    have him : (faceLog f z - (sheet f i : ℕ) * (2 * π * Complex.I)).im =
        2 * π * (squarePoint f z.1 0 - (sheet f i : ℕ)) := by
      simp [faceLog, stripLog]
      ring
    rw [← exp_faceLog, ← (Complex.exp_periodic.sub_int_mul_eq ((sheet f i : ℕ) : ℤ)),
      Int.cast_natCast, Complex.log_exp]
    · rw [him]; nlinarith
    · rw [him]; nlinarith
  have h : IsCornerFlag triangulation (system φ Φ) f i y
      (φ (.ofAdd (faceLog f y - (sheet f i : ℕ) * (2 * π * Complex.I))) • Φ (vertex f i)) := by
    refine ⟨⟨mark (vertex f i), mark_mem _⟩, tendsto_corner f i, hev.mono fun z hz => ?_⟩
    rw [transport_face]
    show _ = _ • φ _ • _
    rw [hz, markIndex_mark, smul_smul, ← map_mul, ← ofAdd_add]
    congr 3
    ring
  exact ⟨fun h' => h'.unique h, fun e => e ▸ h⟩

/-- The flags of two systems agree near a special point exactly when their flags there do. -/
theorem eventually_flag_iff (Φ Ψ : Fin 2 → Flag K m) (a : Fin 2) :
    (∀ᶠ z in comap Subtype.val (𝓝 (mark a)),
      (system φ Ψ).flag ⟨mark a, mark_mem a⟩ z = (system φ Φ).flag ⟨mark a, mark_mem a⟩ z) ↔
      Ψ a = Φ a := by
  refine ⟨fun h => ?_, fun h => Eventually.of_forall fun z => ?_⟩
  · have hv : ∀ c : Fin 2, ∃ f i, vertex f i = c := by decide
    obtain ⟨f, i, rfl⟩ := hv a
    have := neBot_corner i
    obtain ⟨z, hz⟩ := ((tendsto_comap_iff.2 (tendsto_corner f i) : Tendsto
      (fun z => triangulation.faceMap f z) _ (comap Subtype.val _)).eventually h).exists
    simpa [system, markIndex_mark] using hz
  · simp [system, markIndex_mark, h]

/-- The two boundary intervals. -/
theorem isBoundaryEdge_iff (f : Fin 2) (k : Fin 3) :
    triangulation.IsBoundaryEdge (triangulation.side f k) ↔
      (f, k) = (0, 0) ∨ (f, k) = (1, 1) := by
  show (∃! q : Fin 2 × Fin 3, Skein.AnnulusTriangles.side q.1 q.2 =
    Skein.AnnulusTriangles.side f k) ↔ _
  revert f k
  unfold ExistsUnique
  decide

/-- Both special points are boundary points. -/
theorem mark_mem_boundary (p : marks) :
    (p : CutExamples.Annulus) ∈ TopManifold.boundary 2 CutExamples.Annulus := by
  rw [TopManifold.boundary_eq_modelBoundary]
  exact Skein.AnnulusTriangles.compl_opens_subset_boundary
    (Skein.AnnulusTriangles.compl_opens.symm ▸ coe_marks ▸ Finset.mem_coe.2 p.2)

/-- The middle of each boundary interval lies on the circle of its special point. -/
theorem mid_coe (a : Fin 2) :
    (triangulation.faceMap a (triangleMid (a.castSucc)) : CutExamples.Annulus) ∈
      connectedComponentIn (TopManifold.boundary 2 CutExamples.Annulus) (mark a) := by
  rw [TopManifold.boundary_eq_modelBoundary]
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · rw [show mark 0 = annulusPt 0 by simp [mark, lowMark, point, annulusPt, projIcc_left]; rfl,
      connectedComponentIn_boundary_annulusPt, faceMap_coe]
    exact ⟨2 * π * squarePoint 0 (triangleMid 0).1 0, by
      simp [point, annulusPt, squarePoint, triangleMid, sideAt, projIcc_left]; rfl⟩
  · rw [show mark 1 = annulusTopPt 0 by
        simp [mark, highMark, point, annulusTopPt, projIcc_right]; rfl,
      connectedComponentIn_boundary_annulusTopPt, faceMap_coe]
    exact ⟨2 * π * squarePoint 1 (triangleMid 1).1 0, by
      simp [point, annulusTopPt, squarePoint, triangleMid, sideAt, projIcc_right]; rfl⟩

/-- The two special points lie on two components. -/
theorem mark_notMem_component {a b : Fin 2} (h : a ≠ b) :
    mark b ∉ connectedComponentIn (TopManifold.boundary 2 CutExamples.Annulus) (mark a) := by
  rw [TopManifold.boundary_eq_modelBoundary]
  intro hb
  have h0 : ∀ c, mark c ∈ (𝓡∂ 2).boundary CutExamples.Annulus := fun c =>
    TopManifold.boundary_eq_modelBoundary (n := 2) (X := CutExamples.Annulus) ▸
      mark_mem_boundary ⟨mark c, mark_mem c⟩
  have := annulusHeight_eq_of_mem_connectedComponentIn (h0 a) hb
  fin_cases a <;> fin_cases b <;>
    simp [mark, lowMark, highMark, point, annulusHeight_equiv, projIcc_left, projIcc_right]
      at h this

/-- A boundary interval lies on the component of its own special point only. -/
theorem mem_component_iff {a : Fin 2} (f : Fin 2) :
    (triangulation.faceMap f (triangleMid f.castSucc) : CutExamples.Annulus) ∈
      connectedComponentIn (TopManifold.boundary 2 CutExamples.Annulus) (mark a) ↔ f = a := by
  refine ⟨fun h => ?_, fun h => h ▸ mid_coe f⟩
  by_contra hne
  have h' := connectedComponentIn_eq (mid_coe f)
  rw [← connectedComponentIn_eq h] at h'
  refine mark_notMem_component hne ?_
  rw [h']
  exact mem_connectedComponentIn (mark_mem_boundary ⟨mark a, mark_mem a⟩)

/-- The rotation condition on a boundary interval. -/
theorem exists_cornerFlag_iff (Φ Ψ : Fin 2 → Flag K m) :
    ((∃ G, IsCornerFlag triangulation (system φ Φ) 0 (0 + 1) (triangleMid 0) G ∧
        IsCornerFlag triangulation (system φ Ψ) 0 0 (triangleMid 0) G) ↔
      Ψ 0 = φ (.ofAdd (-(2 * π * Complex.I))) • Φ 0) ∧
    ((∃ G, IsCornerFlag triangulation (system φ Φ) 1 (1 + 1) (triangleMid 1) G ∧
        IsCornerFlag triangulation (system φ Ψ) 1 1 (triangleMid 1) G) ↔
      Ψ 1 = φ (.ofAdd (2 * π * Complex.I)) • Φ 1) := by
  simp only [isCornerFlag_iff, show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show vertex 0 0 = 0 from rfl, show vertex 0 1 = 0 from rfl, show vertex 1 1 = 1 from rfl,
    show vertex 1 2 = 1 from rfl, show sheet 0 0 = 0 from rfl, show sheet 0 1 = 1 from rfl,
    show sheet 1 1 = 1 from rfl, show sheet 1 2 = 0 from rfl, exists_eq_left]
  constructor
  all_goals
    rw [eq_comm, ← smul_left_cancel_iff (φ (.ofAdd (faceLog _ _ - _ * (2 * π * Complex.I))))⁻¹,
      inv_smul_smul, smul_smul, ← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add, eq_comm]
    simp [sub_eq_add_neg, add_comm, add_left_comm]
    exact eq_comm

/-- **The rotation**: a full turn clockwise on the outer circle, counterclockwise on the inner. -/
theorem isRotationImage_iff {Φ Ψ : Fin 2 → Flag K m} :
    IsRotationImage triangulation (system φ Φ) (system φ Ψ) ↔
      Ψ 0 = φ (.ofAdd (-(2 * π * Complex.I))) • Φ 0 ∧
      Ψ 1 = φ (.ofAdd (2 * π * Complex.I)) • Φ 1 := by
  rw [← (exists_cornerFlag_iff φ Φ Ψ).1, ← (exists_cornerFlag_iff φ Φ Ψ).2]
  refine ⟨fun h => ⟨h.2.2 0 0 ((isBoundaryEdge_iff 0 0).2 (Or.inl rfl)),
    h.2.2 1 1 ((isBoundaryEdge_iff 1 1).2 (Or.inr rfl))⟩, fun h => ⟨rfl,
    fun p hp => absurd (mark_mem_boundary p) hp, fun f k hb => ?_⟩⟩
  rcases (isBoundaryEdge_iff f k).1 hb with e | e <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
  · exact h.1
  · exact h.2

/-- The rotation at one circle turns its flag and leaves the other. -/
theorem isComponentRotationImage_iff {Φ Ψ : Fin 2 → Flag K m} (a : Fin 2) :
    IsComponentRotationImage triangulation (mark a) (system φ Φ) (system φ Ψ) ↔
      (∀ b, b ≠ a → Ψ b = Φ b) ∧
      (a = 0 → Ψ 0 = φ (.ofAdd (-(2 * π * Complex.I))) • Φ 0) ∧
      (a = 1 → Ψ 1 = φ (.ofAdd (2 * π * Complex.I)) • Φ 1) := by
  rw [← (exists_cornerFlag_iff φ Φ Ψ).1, ← (exists_cornerFlag_iff φ Φ Ψ).2]
  have hb0 := (isBoundaryEdge_iff 0 0).2 (Or.inl rfl)
  have hb1 := (isBoundaryEdge_iff 1 1).2 (Or.inr rfl)
  refine ⟨fun h => ⟨fun b hb => (eventually_flag_iff φ Φ Ψ b).1
      (h.2.1 ⟨mark b, mark_mem b⟩ (mark_notMem_component hb.symm)),
    fun e => h.2.2 0 0 hb0 ((mem_component_iff 0).2 e.symm),
    fun e => h.2.2 1 1 hb1 ((mem_component_iff 1).2 e.symm)⟩,
    fun h => ⟨rfl, fun p hp => ?_, fun f k hb hm => ?_⟩⟩
  · rw [eq_mark p] at hp ⊢
    refine (eventually_flag_iff φ Φ Ψ _).2 (h.1 _ fun e => hp ?_)
    rw [e]
    exact mem_connectedComponentIn (mark_mem_boundary ⟨mark a, mark_mem a⟩)
  · rcases (isBoundaryEdge_iff f k).1 hb with e | e <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
    · exact h.2.1 ((mem_component_iff 0).1 hm).symm
    · exact h.2.2 ((mem_component_iff 1).1 hm).symm

/-- Two shears move the vertical line to different lines. -/
theorem shift_smul_ne {a b : ℂ} (h : a ≠ b) :
    UnipotentPuncture.shift (.ofAdd a) • ((permGL Fin.revPerm : GL (Fin 2) ℂ) : Flag ℂ 2) ≠
      UnipotentPuncture.shift (.ofAdd b) • ((permGL Fin.revPerm : GL (Fin 2) ℂ) : Flag ℂ 2) := by
  intro e
  have e' := congrArg ((UnipotentPuncture.shift (.ofAdd b))⁻¹ • ·) e
  simp only [smul_smul, ← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add, neg_add_cancel, ofAdd_zero,
    map_one, one_smul] at e'
  have hb := (projGenLinGroup_smul_flag_eq_iff
    (Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, -b + a; 0, 1] (by simp [Matrix.det_fin_two]))
    _).1 e' (show id (0 : Fin 2) < id 1 by decide)
  simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, permGL, Matrix.mul_apply, Fin.sum_univ_two] at hb
  rw [show Fin.revPerm (1 : Fin 2) = id 0 from by decide,
    show Fin.revPerm (0 : Fin 2) = id 1 from by decide, Matrix.one_apply_eq,
    Matrix.one_apply_eq] at hb
  simp at hb
  exact h (by linear_combination hb)

end FockGoncharov.FramingActionsAnnulus
