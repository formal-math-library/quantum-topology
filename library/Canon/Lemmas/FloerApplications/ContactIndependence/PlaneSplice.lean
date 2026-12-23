/-
Splicing disks at triangles between three parabolas.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.DiscAsTriangle
import Canon.Lemmas.FloerApplications.ContactIndependence.GluedOver
import Canon.Lemmas.FloerApplications.ContactIndependence.GraphTori
import Canon.Lemmas.FloerApplications.Signs.Triangle.GluedRepresentatives

/-!
# Splicing disks at triangles of the plane

The graphs of `0` and `±√3 x (1 - x)` meet pairwise at `0`, at the angles of the three lines of
`PlaneTriangle`, and at `1`.  The parity of the angles differs at the two crossings, so the disks
between them have odd index.  Spliced late at the constant triangle at `0` each gives a
representative over a class of triangles.  The one with first corner `1` is again a triangle at
which disks of the middle pair can be spliced.

## Main results

* `FarFloer.ContactIndependence.TrianglePlane.exists_first_splice`, `exists_last_splice`: the disks
  of the first and the last pair can be spliced at the constant triangle.
* `FarFloer.ContactIndependence.TrianglePlane.exists_middle_splice`: disks of the middle pair can be
  spliced at a triangle with either first corner.
* `FarFloer.ContactIndependence.TrianglePlane.exists_archSystem`: systems for the three graphs.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Complex HeegaardFloer SingularInstanton
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation (scalarMul scalarMul_apply scalarL diagI IsGeneric IsTamedPath
  standardForm isTamingForm_standardForm exists_isSignSystem_insertion lead stabilise
  stabilise_level isFraming_stabilise sectionSubmodule targetSubmodule zero_mem_stripForms)
open FarFloer.ContactIndependence.TriangleOrientation (glueIncoming glueOutgoing glueCorner
  stripPointAtCorner)

noncomputable section

namespace FarFloer.ContactIndependence.TrianglePlane

/-- The angle of the tangent of the parabola. -/
def archAngle (x : ℝ) : ℝ :=
  Real.arctan (Real.sqrt 3 * (1 - 2 * x))

theorem hasDerivAt_arch (x : ℝ) : HasDerivAt arch (Real.sqrt 3 * (1 - 2 * x)) x := by
  have h := ((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1)).const_mul (Real.sqrt 3)
  exact h.congr_deriv (by simp only [id_eq]; ring)

theorem contDiff_arch : ContDiff ℝ ∞ arch :=
  contDiff_const.mul (contDiff_id.mul (contDiff_const.sub contDiff_id))

theorem isSlope_zero : IsSlope (fun _ => 0) fun _ => 0 :=
  ⟨contDiff_const, contDiff_const, fun x => by simp⟩

theorem isSlope_arch : IsSlope arch archAngle :=
  ⟨contDiff_arch, (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_id))).arctan,
    fun x => by
      rw [(hasDerivAt_arch x).deriv, archAngle, Real.sin_arctan, Real.cos_arctan]
      ring⟩

theorem isSlope_neg_arch : IsSlope (fun x => -arch x) fun x => π - archAngle x :=
  ⟨contDiff_arch.neg, contDiff_const.sub isSlope_arch.smooth_angle, fun x => by
    rw [Real.sin_pi_sub, Real.cos_pi_sub, deriv.fun_neg, neg_mul_neg]
    exact isSlope_arch.sin_eq x⟩

theorem archAngle_zero : archAngle 0 = π / 3 := by
  simp [archAngle]

theorem archAngle_one : archAngle 1 = -(π / 3) := by
  simp [archAngle, show (1 : ℝ) - 2 = -1 by norm_num, Real.arctan_neg]

theorem eq_of_arch_eq_zero {x : ℝ} (h : arch x = 0) : x = 0 ∨ x = 1 := by
  rcases mul_eq_zero.1 h with h | h
  · simp at h
  · rcases mul_eq_zero.1 h with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)

theorem isGeneric_thirds {k : ℤ} (hk : ¬ (3 : ℤ) ∣ k) :
    IsGeneric (d := 1) fun _ => (k : ℝ) * (π / 3) := fun _ n h => hk ⟨n, by
  have : (k : ℝ) = ((3 * n : ℤ) : ℝ) := by
    push_cast
    exact mul_right_cancel₀ (Real.pi_ne_zero) (by linarith)
  exact_mod_cast this⟩

theorem isGeneric_archTriple :
    (∀ x, (0 : ℝ) = arch x → IsGeneric (d := 1) fun _ => 0 - archAngle x) ∧
    (∀ x, arch x = -arch x → IsGeneric (d := 1) fun _ => archAngle x - (π - archAngle x)) ∧
    ∀ x, (0 : ℝ) = -arch x → IsGeneric (d := 1) fun _ => 0 - (π - archAngle x) := by
  refine ⟨fun x h => ?_, fun x h => ?_, fun x h => ?_⟩ <;>
    rcases eq_of_arch_eq_zero (x := x) (by linarith) with rfl | rfl <;>
    simp only [archAngle_zero, archAngle_one]
  · convert isGeneric_thirds (k := -1) (by norm_num) using 2; push_cast; ring
  · convert isGeneric_thirds (k := 1) (by norm_num) using 2; push_cast; ring
  · convert isGeneric_thirds (k := -1) (by norm_num) using 2; push_cast; ring
  · convert isGeneric_thirds (k := -5) (by norm_num) using 2; push_cast; ring
  · convert isGeneric_thirds (k := -2) (by norm_num) using 2; push_cast; ring
  · convert isGeneric_thirds (k := -4) (by norm_num) using 2; push_cast; ring

/-- The frames of the three graphs. -/
def archTriple : Signs.FramedTriple (d := 1) (graphSet fun _ => 0) (graphSet arch)
    (graphSet fun x => -arch x) where
  ab := graphTori isSlope_zero isSlope_arch isGeneric_archTriple.1
  bc := graphTori isSlope_arch isSlope_neg_arch isGeneric_archTriple.2.1
  ac := graphTori isSlope_zero isSlope_neg_arch isGeneric_archTriple.2.2
  frame_α _ _ := rfl
  frame_β _ _ := rfl
  frame_γ _ _ := rfl

theorem extendsLocally_archTriple : archTriple.ExtendsLocally :=
  ⟨extendsLocally_graphTori _ _ _, extendsLocally_graphTori _ _ _, extendsLocally_graphTori _ _ _⟩

theorem isTamedTriangleFamily_arch : Signs.IsTamedTriangleFamily (graphSet fun _ => 0)
    (graphSet arch) (graphSet fun x => -arch x) flatFamily where
  contDiffOn := isTamedTriangleFamily_flat.contDiffOn
  sq := isTamedTriangleFamily_flat.sq
  tamed q := ⟨standardForm 1, isTamingForm_standardForm 1,
    fun _ _ w hw => (isTamingForm_standardForm 1).pos w hw, fun T hT hq u hu w hw => by
      rcases hT with rfl | rfl | rfl
      exacts [standardForm_graphSet isSlope_zero hq hu hw,
        standardForm_graphSet isSlope_arch hq hu hw,
        standardForm_graphSet isSlope_neg_arch hq hu hw]⟩
  static := isTamedTriangleFamily_flat.static

/-- The parities of the angles at the two crossings. -/
theorem endParity_archTriple :
    Signs.endParity (archTriple.ab.angle (axisPoint 0)) = 1 ∧
    Signs.endParity (archTriple.ab.angle (axisPoint 1)) = 0 ∧
    Signs.endParity (archTriple.bc.angle (axisPoint 0)) = 1 ∧
    Signs.endParity (archTriple.bc.angle (axisPoint 1)) = 0 ∧
    Signs.endParity (archTriple.ac.angle (axisPoint 0)) = 1 ∧
    Signs.endParity (archTriple.ac.angle (axisPoint 1)) = 0 := by
  have key : ∀ (k m : ℤ), (m : ℝ) ≤ k / 3 → (k : ℝ) / 3 < m + 1 →
      Signs.endParity (d := 1) (fun _ => (k : ℝ) * (π / 3)) = (m : ZMod 2) := fun k m h h' => by
    have e : (k : ℝ) * (π / 3) / π = k / 3 := by field_simp
    simp [Signs.endParity, e, Int.floor_eq_iff.2 ⟨h, h'⟩]
  simp only [archTriple, graphTori, axisPoint, ofReal_re, archAngle_zero, archAngle_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert key (-1) (-1) (by norm_num) (by norm_num) using 2
    · funext k; push_cast; ring
    · rfl
  · convert key 1 0 (by norm_num) (by norm_num) using 2
    · funext k; push_cast; ring
    · rfl
  · convert key (-1) (-1) (by norm_num) (by norm_num) using 2
    · funext k; push_cast; ring
    · rfl
  · convert key (-5) (-2) (by norm_num) (by norm_num) using 2
    · funext k; push_cast; ring
    · rfl
  · convert key (-2) (-1) (by norm_num) (by norm_num) using 2
    · funext k; push_cast; ring
    · rfl
  · convert key (-4) (-2) (by norm_num) (by norm_num) using 2
    · funext k; push_cast; ring
    · rfl

/-! ### The constant triangle -/

/-- The class of the constant triangle at the common crossing `0`. -/
def archClass : TriangleClass (graphSet fun _ => 0) (graphSet arch) (graphSet fun x => -arch x)
    (axisPoint 0) (axisPoint 0) (axisPoint 0) :=
  Quot.mk _ ⟨ContinuousMap.const _ (axisPoint 0), fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => axisPoint_mem rfl, fun _ _ _ _ => axisPoint_mem (by simp [arch]),
    fun _ _ _ _ => axisPoint_mem (by simp [arch])⟩

theorem axisPoint_zero : axisPoint 0 = 0 :=
  funext fun _ => ofReal_zero

theorem tangentVectors_lineAt_zero {g θ : ℝ → ℝ} (h : IsSlope g θ) (hg : g 0 = 0) :
    (tangentVectors (lineAt (θ 0)) (0 : Fin 1 → ℂ) : Set (Fin 1 → ℂ)) =
      tangentVectors (graphSet g) (0 : Fin 1 → ℂ) := by
  rw [← image_lineFrame (θ := θ 0) (lineForm _).map_zero, ← axisPoint_zero,
    ← image_graphFrame h (axisPoint_mem hg)]
  simp [axisPoint]

theorem isOverTriangle_arch :
    IsOverTriangle (planeRep turningPotential) flatFamily archClass := by
  obtain ⟨-, h2, h3, h4, h5, h6, h7, h8⟩ := isOverTriangle_flat
  rw [← axisPoint_zero] at h6 h7 h8
  refine ⟨⟨_, _, rfl, fun p _ => ?_⟩, h2, h3, h4, fun t => ?_, h6, h7, h8⟩
  · simp [planeRep, StripRep.map, diskExtension, axisPoint_zero]
  · have hα := tangentVectors_lineAt_zero isSlope_zero rfl
    have hβ := tangentVectors_lineAt_zero isSlope_arch (by simp [arch])
    have hγ := tangentVectors_lineAt_zero isSlope_neg_arch (by simp [arch])
    rw [archAngle_zero] at hβ
    rw [archAngle_zero, show π - π / 3 = 2 * (π / 3) by ring] at hγ
    obtain ⟨a, b, c⟩ := h5 t
    exact ⟨a.trans hα, fun ht => (b ht).trans hβ, fun ht => (c ht).trans hγ⟩

theorem exists_turningAngle_cornerPoint : ∃ R : ℝ, ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -R →
    turningAngle (cornerPoint q) = π / 3 * (2 - q.1) := by
  obtain ⟨R₀, hR₀⟩ := exists_forall_norm_cornerPoint_lt (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨max 1 R₀, fun q hq hqR => ?_⟩
  have hn := hR₀ q (by linarith [le_max_right 1 R₀])
  rw [turningAngle, cornerCut_eq_one ((norm_fst_le _).trans hn.le) ((norm_snd_le _).trans hn.le),
    cornerCoordinate_cornerPoint (by linarith [le_max_left 1 R₀]) hq.1]
  ring

theorem cornerRep_flat_potential (q : ℝ × ℝ) :
    (cornerRep (planeRep turningPotential) flatFamily).potential q =
      Signs.cornerPotential turningPotential q := by
  show (scaleBy _ (frameStructure (planeRep turningPotential) flatFamily (cornerPoint q))).comp _ =
    _
  rw [frameStructure_flat]
  rfl

/-- The constant triangle is rigid, so the empty border frames its operator. -/
theorem exists_framing_arch : ∃ b : StripBorder 1,
    b.IsFraming (triangleOperator (planeRep turningPotential) flatFamily) (triangleSections 1)
      (triangleTargets 1) (triangleForms 1) :=
  ⟨_, Signs.isFraming_of_bijOn bijOn_flat⟩

/-! ### Splicing -/

/-- The disk of the first pair, from `1` to `0`. -/
abbrev firstDisk : StripRep 1 (Fin 1 → ℂ) := sideRep (fun _ => 0) (fun _ => 0) arch archAngle 1 0

/-- The disk of the middle pair, from `a` to `0`. -/
abbrev middleDisk (a : ℝ) : StripRep 1 (Fin 1 → ℂ) :=
  sideRep arch archAngle (fun x => -arch x) (fun x => π - archAngle x) a 0

/-- The disk of the last pair, from `0` to `1`. -/
abbrev lastDisk : StripRep 1 (Fin 1 → ℂ) :=
  sideRep (fun _ => 0) (fun _ => 0) (fun x => -arch x) (fun x => π - archAngle x) 0 1

theorem sideRep_at {g θ g' θ' : ℝ → ℝ} {a b z : ℝ} {p : ℝ × ℝ} (hz : move a b p.2 = z)
    (h : g z = 0) (h' : g' z = 0) :
    (sideRep g θ g' θ' a b).map p = axisPoint z ∧
      (sideRep g θ g' θ' a b).frame p = scalarMul (exp ((θ' z + (θ z - θ' z) * p.1 : ℝ) * I)) ∧
      (sideRep g θ g' θ' a b).potential p = diagI fun _ => θ z - θ' z :=
  ⟨map_sideRep hz h h', by simp [sideRep, StripRep.frame, hz],
    by simp [sideRep, StripRep.potential, hz, diagI_const]⟩

theorem firstDisk_late {p : ℝ × ℝ} (hp : 1 ≤ p.2) : firstDisk.map p = 0 ∧
    firstDisk.frame p = scalarMul (exp ((π / 3 * (1 - p.1) : ℝ) * I)) ∧
    firstDisk.potential p = diagI fun _ => -(π / 3) := by
  obtain ⟨e1, e2, e3⟩ := sideRep_at (g := fun _ => 0) (θ := fun _ => 0) (g' := arch)
    (θ' := archAngle) ((move_sides 1 0).2 hp) rfl (by simp [arch])
  rw [archAngle_zero] at e2 e3
  refine ⟨e1.trans axisPoint_zero, e2.trans ?_, e3.trans ?_⟩
  · congr 4; ring
  · congr 1; funext k; ring

theorem middleDisk_late (a : ℝ) {p : ℝ × ℝ} (hp : 1 ≤ p.2) : (middleDisk a).map p = 0 ∧
    (middleDisk a).frame p = scalarMul (exp ((π / 3 * (2 - p.1) : ℝ) * I)) ∧
    (middleDisk a).potential p = diagI fun _ => -(π / 3) := by
  obtain ⟨e1, e2, e3⟩ := sideRep_at (g := arch) (θ := archAngle) (g' := fun x => -arch x)
    (θ' := fun x => π - archAngle x) ((move_sides a 0).2 hp) (by simp [arch]) (by simp [arch])
  rw [archAngle_zero] at e2 e3
  refine ⟨e1.trans axisPoint_zero, e2.trans ?_, e3.trans ?_⟩
  · congr 4; ring
  · congr 1; funext k; ring

theorem lastDisk_early {p : ℝ × ℝ} (hp : p.2 ≤ 0) : lastDisk.map p = 0 ∧
    lastDisk.frame p = scalarMul (exp ((2 * (π / 3) * (1 - p.1) : ℝ) * I)) ∧
    lastDisk.potential p = diagI fun _ => -(2 * (π / 3)) := by
  obtain ⟨e1, e2, e3⟩ := sideRep_at (g := fun _ => 0) (θ := fun _ => 0) (g' := fun x => -arch x)
    (θ' := fun x => π - archAngle x) ((move_sides 0 1).1 hp) rfl (by simp [arch])
  rw [archAngle_zero] at e2 e3
  refine ⟨e1.trans axisPoint_zero, e2.trans ?_, e3.trans ?_⟩
  · congr 4; ring
  · congr 1; funext k; ring

theorem exists_isTriangleStatic_arch : ∃ R : ℝ, 2 ≤ R ∧
    IsTriangleStatic (planeRep turningPotential) flatFamily flatPlanePath flatPlanePath
      flatPlanePath R ∧
    (∀ p ∈ HeegaardFloer.strip,
      (p.2 ≤ -R → turningPotential p = diagI fun _ => -(π / 3)) ∧
      (R ≤ p.2 → turningPotential p = diagI fun _ => -(2 * (π / 3)))) ∧
    ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -R →
      Signs.cornerPotential turningPotential q = diagI (fun _ => -(π / 3)) ∧
        turningAngle (cornerPoint q) = π / 3 * (2 - q.1) := by
  obtain ⟨R, -, hR, hR2, hc⟩ := exists_turningPotential_static
  obtain ⟨R', hR'⟩ := exists_turningAngle_cornerPoint
  have hp : ∀ p ∈ HeegaardFloer.strip,
      (p.2 ≤ -max R R' → turningPotential p = diagI fun _ => -(π / 3)) ∧
      (max R R' ≤ p.2 → turningPotential p = diagI fun _ => -(2 * (π / 3))) := fun p hp =>
    ⟨fun h => (hR p.1 hp.1 p.2).1 (by linarith [le_max_left R R']),
      fun h => (hR p.1 hp.1 p.2).2 ((le_max_left R R').trans h)⟩
  have hq : ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -max R R' →
      Signs.cornerPotential turningPotential q = diagI (fun _ => -(π / 3)) ∧
        turningAngle (cornerPoint q) = π / 3 * (2 - q.1) := fun q hq h =>
    ⟨hc q.1 hq.1 q.2 (by linarith [le_max_left R R']),
      hR' q hq (by linarith [le_max_right R R'])⟩
  refine ⟨max R R', hR2.trans (le_max_left _ _), ⟨by linarith [le_max_left R R'],
    fun s hs t ht => ?_⟩, hp, hq⟩
  have hm : ∀ u : ℝ, (s, u) ∈ HeegaardFloer.strip := fun u => ⟨hs, mem_univ _⟩
  have hR1 : 1 ≤ max R R' := by linarith [le_max_left R R']
  refine ⟨⟨rfl, ?_, ?_, rfl⟩, ⟨rfl, ?_, ?_, rfl⟩, rfl, ?_, ?_, rfl⟩
  · show scalarMul (exp (turningAngle (s, t) * I)) = scalarMul (exp (turningAngle (s, _) * I))
    rw [turningAngle_end.1 (show t ≤ -1 by linarith),
      turningAngle_end.1 (show -max R R' ≤ -1 by linarith)]
  · show turningPotential (s, t) = turningPotential (s, _)
    rw [(hp _ (hm t)).1 ht, (hp _ (hm _)).1 le_rfl]
  · show scalarMul (exp (turningAngle (s, -t) * I)) = scalarMul (exp (turningAngle (s, _) * I))
    rw [turningAngle_end.2 (show 1 ≤ -t by linarith),
      turningAngle_end.2 (show (1 : ℝ) ≤ max R R' by linarith)]
  · show turningPotential (s, -t) = turningPotential (s, _)
    rw [(hp _ (hm (-t))).2 (show max R R' ≤ -t by linarith), (hp _ (hm _)).2 le_rfl]
  · show scalarMul (exp (turningAngle (cornerPoint (s, t)) * I)) =
      scalarMul (exp (turningAngle (cornerPoint (s, _)) * I))
    rw [(hq _ (hm t) ht).2, (hq _ (hm _) le_rfl).2]
  · rw [cornerRep_flat_potential, cornerRep_flat_potential, (hq _ (hm t) ht).1,
      (hq _ (hm _) le_rfl).1]

/-- Late enough the disk of the first pair spliced at the constant triangle lies over a class. -/
theorem exists_glued_first : ∃ T₀ : ℝ, ∀ T ≥ T₀,
    ∃ χ : TriangleClass (graphSet fun _ => 0) (graphSet arch) (graphSet fun x => -arch x)
        (axisPoint 1) (axisPoint 0) (axisPoint 0),
      IsOverTriangle (glueIncoming firstDisk (planeRep turningPotential) T) flatFamily χ := by
  obtain ⟨R, hR2, -, hp, -⟩ := exists_isTriangleStatic_arch
  obtain ⟨φ, h⟩ := exists_isOver_sideRep (a := 1) (b := 0) isSlope_zero isSlope_arch
    (by simp [arch]) (by simp [arch])
  refine ⟨R + 2, fun T hT => ?_⟩
  obtain ⟨u, hu, hv⟩ := exists_whitneyDisk_sideRep (θ := fun _ => 0) (θ' := archAngle)
    (g := fun _ => 0) (g' := arch) (a := 1) (b := 0) continuous_const contDiff_arch.continuous
    (by simp [arch]) (by simp [arch]) (2 * T)
  have hw := isWhitneyTriangle_of_static_top (Tγ := graphSet fun x => -arch x) hu
    (axisPoint_mem (by simp [arch])) fun s hs t ht => by
      rw [hv _ ⟨hs, mem_univ _⟩, (firstDisk_late (p := (s, t + 2 * T)) (by
        show (1 : ℝ) ≤ t + 2 * T; linarith)).1, axisPoint_zero]
  refine ⟨Quot.mk _ ⟨u, hw⟩, Signs.isOverTriangle_glueIncoming isOverTriangle_arch h
    (by linarith) (fun p hps h h' => ?_) ⟨u, hw, rfl, fun p hps => ?_⟩⟩
  · obtain ⟨e1, e2, e3⟩ := firstDisk_late (p := (p.1, p.2 + 2 * T)) (by
      show (1 : ℝ) ≤ p.2 + 2 * T; linarith)
    refine ⟨e1.symm, ?_, ((hp p hps).1 (by linarith)).trans e3.symm⟩
    rw [e2]
    show scalarMul (exp (turningAngle p * I)) = _
    rw [turningAngle_end.1 (show p.2 ≤ -1 by linarith)]
  · rw [FloerAnalysis.Orientation.diskExtension_stripPoint_eq, hv p hps.1]
    show (if p.2 ≤ -T then _ else (0 : Fin 1 → ℂ)) = _
    split_ifs with h
    · rfl
    · exact (firstDisk_late (p := (p.1, p.2 + 2 * T)) (by
        show (1 : ℝ) ≤ p.2 + 2 * T; linarith)).1.symm

/-- Late enough the disk of the last pair spliced at the constant triangle lies over a class. -/
theorem exists_glued_last : ∃ T₀ : ℝ, ∀ T ≥ T₀,
    ∃ χ : TriangleClass (graphSet fun _ => 0) (graphSet arch) (graphSet fun x => -arch x)
        (axisPoint 0) (axisPoint 0) (axisPoint 1),
      IsOverTriangle (glueOutgoing (planeRep turningPotential) lastDisk T) flatFamily χ := by
  obtain ⟨R, hR2, -, hp, -⟩ := exists_isTriangleStatic_arch
  obtain ⟨φ, h⟩ := exists_isOver_sideRep (a := 0) (b := 1) isSlope_zero isSlope_neg_arch
    (by simp [arch]) (by simp [arch])
  refine ⟨R + 2, fun T hT => ?_⟩
  obtain ⟨u, hu, hv⟩ := exists_whitneyDisk_sideRep (θ := fun _ => 0)
    (θ' := fun x => π - archAngle x) (g := fun _ => 0) (g' := fun x => -arch x) (a := 0) (b := 1)
    continuous_const contDiff_arch.neg.continuous (by simp [arch]) (by simp [arch]) (-(2 * T))
  have hw := isWhitneyTriangle_of_static_bottom (Tβ := graphSet arch) hu
    (axisPoint_mem (by simp [arch])) fun s hs t ht => by
      rw [hv _ ⟨hs, mem_univ _⟩, (lastDisk_early (p := (s, t + -(2 * T))) (by
        show t + -(2 * T) ≤ 0; linarith)).1, axisPoint_zero]
  refine ⟨Quot.mk _ ⟨u, hw⟩, Signs.isOverTriangle_glueOutgoing isOverTriangle_arch h
    (by linarith) (fun p hps h h' => ?_) ⟨u, hw, rfl, fun p hps => ?_⟩⟩
  · obtain ⟨e1, e2, e3⟩ := lastDisk_early (p := (p.1, p.2 - 2 * T)) (by
      show p.2 - 2 * T ≤ 0; linarith)
    refine ⟨e1.symm, ?_, ((hp p hps).2 (by linarith)).trans e3.symm⟩
    rw [e2]
    show scalarMul (exp (turningAngle p * I)) = _
    rw [turningAngle_end.2 (show 1 ≤ p.2 by linarith)]
  · rw [FloerAnalysis.Orientation.diskExtension_stripPoint_eq, hv p hps.1, ← sub_eq_add_neg]
    show (if T ≤ p.2 then _ else (0 : Fin 1 → ℂ)) = _
    split_ifs with h
    · rfl
    · exact (lastDisk_early (p := (p.1, p.2 - 2 * T)) (by
        show p.2 - 2 * T ≤ 0; linarith)).1.symm

theorem coe_stripPoint_eq (s : Icc (0 : ℝ) 1) (t : ℝ) :
    (StripPath.stripPoint (t, s) : ℂ) = stripPoint ((s : ℝ), t) := by
  rw [StripPath.coe_stripPoint]
  simp only [StripPath.stripPair, HeegaardFloer.stripPoint, HeegaardFloer.stripMap]
  ring_nf

theorem stripPoint_mem_closedBall {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    stripPoint p ∈ Metric.closedBall (0 : ℂ) 1 :=
  coe_stripPoint_eq ⟨p.1, hp.1.1⟩ p.2 ▸ (StripPath.stripPoint _).2

/-- The disk of the middle pair from `a`, moved to the time `-2 T` of the middle corner, is a
triangle. -/
theorem exists_whitneyTriangle_middle {a T : ℝ} (ha : arch a = 0) (hT : 1 ≤ T) :
    ∃ u : C(Metric.closedBall (0 : ℂ) 1, Fin 1 → ℂ),
      IsWhitneyTriangle (graphSet fun _ => 0) (graphSet arch) (graphSet fun x => -arch x)
        (axisPoint 0) (axisPoint a) (axisPoint 0) u ∧
      ∀ p ∈ triangleStrip, diskExtension u (stripPoint p) =
        if (cornerCoordinate p).2 ≤ -T then (middleDisk a).map (stripPointAtCorner T p) else 0 := by
  obtain ⟨u, hu, hv⟩ := exists_whitneyDisk_sideRep (θ := archAngle)
    (θ' := fun x => π - archAngle x) (g := arch) (g' := fun x => -arch x) (a := a) (b := 0)
    contDiff_arch.continuous contDiff_arch.neg.continuous (by simp [ha]) (by simp [arch]) (2 * T)
  have hs0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t → stripForm u (s, t) = axisPoint 0 :=
    fun s hs t ht => by
      rw [hv _ ⟨hs, mem_univ _⟩, (middleDisk_late a (p := (s, t + 2 * T)) (by
        show (1 : ℝ) ≤ t + 2 * T; linarith)).1, axisPoint_zero]
  refine ⟨_, isWhitneyTriangle_comp_turn (Tα := graphSet fun _ => (0 : ℝ)) hu (axisPoint_mem rfl)
    hs0, fun p hps => ?_⟩
  have hz := stripPoint_mem_closedBall hps
  rw [show diskExtension (u.comp turnI) (stripPoint p) = u (turnI ⟨_, hz⟩) from dif_pos hz]
  have hval : ∀ s : Icc (0 : ℝ) 1, ∀ t : ℝ, u (StripPath.stripPoint (t, s)) =
      (middleDisk a).map ((s : ℝ), t + 2 * T) := fun s t => by
    rw [← StripPath.stripArc_apply, StripPath.stripArc_eq_stripForm]
    exact hv _ ⟨s.2, mem_univ _⟩
  split_ifs with hle
  · obtain ⟨hs1, hsp⟩ := Signs.stripPoint_eq_of_cornerCoordinate hps.1.1
      (show (cornerCoordinate p).2 < 0 by linarith)
    have e : turnI ⟨_, hz⟩ = StripPath.stripPoint ((cornerCoordinate p).2, ⟨_, hs1⟩) := by
      refine Subtype.ext ?_
      show I * stripPoint p = _
      rw [coe_stripPoint_eq, hsp, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
    rw [e, hval]
    rfl
  rcases StripPath.eq_or_mem_range (turnI ⟨_, hz⟩) with e | e | ⟨⟨t, s⟩, e⟩
  · have e' : I * stripPoint p = -I := congrArg Subtype.val e
    have h0 : stripPoint p = -1 :=
      mul_left_cancel₀ I_ne_zero (e'.trans (mul_neg_one I).symm)
    have h00 : stripPoint ((0 : ℝ), (0 : ℝ)) = -1 := by
      rw [← coe_stripPoint_eq ⟨0, left_mem_Icc.2 zero_le_one⟩ 0, StripPath.coe_stripPoint]
      exact Signs.coe_stripPointIn_zero (s := ⟨0, left_mem_Icc.2 zero_le_one⟩) rfl
    exact absurd (stripPoint_injOn hps.1 (show ((0 : ℝ), (0 : ℝ)) ∈ HeegaardFloer.strip from
      ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩) (h0.trans h00.symm)) hps.2
  · rw [e, hu.2.1 _ rfl, axisPoint_zero]
  · rw [← e, hval]
    rcases le_or_gt 1 (t + 2 * T) with h | h
    · exact (middleDisk_late a (p := ((s : ℝ), t + 2 * T)) h).1
    exfalso
    have hq0 : ((s : ℝ), t).2 < 0 := show t < 0 by linarith
    have e' : stripPoint ((s : ℝ), t) = I * stripPoint p := by
      rw [← coe_stripPoint_eq]
      exact congrArg Subtype.val e
    have hpq : p = cornerPoint ((s : ℝ), t) := stripPoint_injOn hps.1
      (Signs.cornerPoint_mem_triangleStrip hq0 s.2).1 (by
        rw [Signs.stripPoint_eq_of_halfPlanePoint (add_one_ne_zero hq0)
          (halfPlanePoint_cornerPoint hq0), e', ← mul_assoc, neg_mul, I_mul_I, neg_neg,
          one_mul])
    rw [hpq, cornerCoordinate_cornerPoint hq0 s.2] at hle
    exact hle (show t ≤ -T by linarith)

/-- A disk of the middle pair, spliced late at a triangle that is near the middle corner the
constant one, lies over a class. -/
theorem exists_glued_middle {x : Fin 1 → ℂ} {a R : ℝ} (ha : arch a = 0)
    {ψ : TriangleClass (graphSet fun _ => 0) (graphSet arch) (graphSet fun x => -arch x)
      x (axisPoint 0) (axisPoint 0)} {r : StripRep 1 (Fin 1 → ℂ)}
    (hr : IsOverTriangle r flatFamily ψ)
    (hst : IsTriangleStatic r flatFamily flatPlanePath flatPlanePath flatPlanePath R)
    (hn : ∀ p : ℝ × ℝ, |p.2| < 1 → r.map p = 0 ∧
      r.frame p = scalarMul (exp (turningAngle p * I)) ∧ r.potential p = turningPotential p) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ∃ χ : TriangleClass (graphSet fun _ => 0) (graphSet arch) (graphSet fun x => -arch x)
        x (axisPoint a) (axisPoint 0),
        IsOverTriangle (glueCorner r (middleDisk a) flatPlanePath T) flatFamily χ := by
  obtain ⟨R', hR2, -, -, hq⟩ := exists_isTriangleStatic_arch
  obtain ⟨φ, h⟩ := exists_isOver_sideRep (a := a) (b := 0) isSlope_arch isSlope_neg_arch
    (by simp [ha]) (by simp [arch])
  obtain ⟨Tc, hTc⟩ := Signs.exists_isOverTriangle_glueCorner (r' := middleDisk a)
    (y' := axisPoint a) (isTamedPath_graph isSlope_arch isSlope_neg_arch).1 hr h hst
  obtain ⟨Rs, -, hRs⟩ := Signs.exists_forall_cornerCoordinate_small
  refine ⟨max (max (R' + 2) Tc) (Rs + 1), fun T hT => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hT
  obtain ⟨⟨hTR, hTc'⟩, hTs⟩ := hT
  obtain ⟨u, hu, hv⟩ := exists_whitneyTriangle_middle (a := a) (T := T) ha (by linarith)
  obtain ⟨u', hu', -, hv'⟩ := hr.1
  have hnear : ∀ {p}, p ∈ triangleStrip → (cornerCoordinate p).2 < -T + 1 → |p.2| < 1 :=
    fun hp h => (hRs _ hp (by linarith)).2.2.2.trans (by norm_num)
  -- one of the two maps stands at the origin
  have hor : ∀ z, u' z = 0 ∨ u z = 0 := fun z => by
    rcases StripPath.eq_or_mem_range z with rfl | rfl | ⟨⟨t, s⟩, rfl⟩
    · exact Or.inr ((hu.1 _ rfl).trans axisPoint_zero)
    · exact Or.inl ((hu'.2.2.1 _ rfl).trans axisPoint_zero)
    by_cases h0 : ((s : ℝ), t) = (0 : ℝ × ℝ)
    · obtain ⟨hs, rfl⟩ := Prod.mk.injEq .. ▸ h0
      refine Or.inl ((hu'.2.1 _ ?_).trans axisPoint_zero)
      rw [StripPath.coe_stripPoint]
      exact Signs.coe_stripPointIn_zero hs
    have hp : ((s : ℝ), t) ∈ triangleStrip := ⟨⟨s.2, mem_univ _⟩, h0⟩
    have e := hv _ hp
    have e' := hv' _ hp
    rw [← coe_stripPoint_eq, Pinch.diskExtension_coe] at e e'
    by_cases hle : (cornerCoordinate ((s : ℝ), t)).2 ≤ -T
    · exact Or.inl (e'.symm.trans (hn _ (hnear hp (by linarith))).1)
    · exact Or.inr (e.trans (if_neg hle))
  have hsum : ∀ z, (u' + u) z = u' z + u z := fun z => rfl
  have hmem : ∀ {S : Set (Fin 1 → ℂ)} {z}, u' z ∈ S → u z ∈ S → (u' + u) z ∈ S := by
    intro S z h h'
    rcases hor z with e | e <;> rw [hsum, e]
    · rwa [zero_add]
    · rwa [add_zero]
  have hw : IsWhitneyTriangle (graphSet fun _ => 0) (graphSet arch) (graphSet fun x => -arch x)
      x (axisPoint a) (axisPoint 0) (u' + u) :=
    ⟨fun z hz => by rw [hsum, hu'.1 z hz, hu.1 z hz, axisPoint_zero, add_zero],
      fun z hz => by rw [hsum, hu'.2.1 z hz, hu.2.1 z hz, axisPoint_zero, zero_add],
      fun z hz => by rw [hsum, hu'.2.2.1 z hz, hu.2.2.1 z hz, axisPoint_zero, add_zero],
      fun z h h' => hmem (hu'.2.2.2.1 z h h') (hu.2.2.2.1 z h h'),
      fun z h h' h'' => hmem (hu'.2.2.2.2.1 z h h' h'') (hu.2.2.2.2.1 z h h' h''),
      fun z h h' h'' => hmem (hu'.2.2.2.2.2 z h h' h'') (hu.2.2.2.2.2 z h h' h'')⟩
  refine ⟨Quot.mk _ ⟨_, hw⟩, hTc T hTc' (fun p hps hpT => ?_) _ ⟨_, hw, rfl, fun p hps => ?_⟩⟩
  · obtain ⟨hm, hcc, -, -⟩ := hRs p hps (by linarith)
    obtain ⟨hc1, hc2⟩ := hq _ hm (by linarith)
    obtain ⟨n1, n2, n3⟩ := hn p (hnear hps hpT)
    rw [hcc] at hc2
    by_cases hle : (cornerCoordinate p).2 ≤ -T
    · exact ⟨if_pos hle, if_pos hle, if_pos hle⟩
    have hlate : 1 ≤ (stripPointAtCorner T p).2 := by
      show (1 : ℝ) ≤ (cornerCoordinate p).2 + 2 * T
      linarith
    obtain ⟨e1, e2, e3⟩ := middleDisk_late a hlate
    refine ⟨(if_neg hle).trans (n1.trans e1.symm), (if_neg hle).trans (n2.trans ?_),
      (if_neg hle).trans (n3.trans ?_)⟩
    · rw [e2, hc2]
      rfl
    · rw [Signs.cornerPotential, hcc] at hc1
      have hlead : lead (middleDisk a) flatPlanePath (stripPointAtCorner T p) = Gauge.mulI 1 :=
        ContinuousLinearMap.ext fun v => by
          show (exp _)⁻¹ • I • exp _ • v = I • v
          rw [smul_comm _ I, smul_smul (_⁻¹), inv_mul_cancel₀ (exp_ne_zero _), one_smul]
      have hsq : (Gauge.mulI 1 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) * Gauge.mulI 1 = -1 :=
        ContinuousLinearMap.ext fun v => by
          show I • I • v = -v
          rw [smul_smul, I_mul_I, neg_one_smul]
      have hc0 : conj (cornerDerivative (cornerCoordinate p)) ≠ 0 := by
        simpa using Signs.cornerDerivative_ne_zero (q := cornerCoordinate p) (by linarith)
      rw [hlead, e3, ← hc1, ← ContinuousLinearMap.mul_def, ← mul_assoc,
        Signs.scaleBy_mul_scaleBy hsq, inv_mul_cancel₀ hc0, Signs.scaleBy_one, one_mul]
  · have hz := stripPoint_mem_closedBall hps
    have e := hv p hps
    have e' := hv' p hps
    rw [show diskExtension u (stripPoint p) = u ⟨_, hz⟩ from dif_pos hz] at e
    rw [show diskExtension u' (stripPoint p) = u' ⟨_, hz⟩ from dif_pos hz] at e'
    rw [show diskExtension (u' + u) (stripPoint p) = u' ⟨_, hz⟩ + u ⟨_, hz⟩ from dif_pos hz, e,
      ← e']
    show (if (cornerCoordinate p).2 ≤ -T then (middleDisk a).map (stripPointAtCorner T p)
      else r.map p) = _
    split_ifs with hle
    · rw [(hn p (hnear hps (by linarith))).1, zero_add]
    · rw [add_zero]

/-- The disk from `1` to `0` spliced at the constant triangle: a triangle with first corner `1`. -/
abbrev secondTriangle (T : ℝ) : StripRep 1 (Fin 1 → ℂ) :=
  glueIncoming firstDisk (planeRep turningPotential) T

theorem secondTriangle_late {T : ℝ} {p : ℝ × ℝ} (hp : -T < p.2) :
    (secondTriangle T).map p = (planeRep turningPotential).map p ∧
      (secondTriangle T).frame p = (planeRep turningPotential).frame p ∧
      (secondTriangle T).coframe p = (planeRep turningPotential).coframe p ∧
      (secondTriangle T).potential p = (planeRep turningPotential).potential p :=
  ⟨if_neg (not_le.2 hp), if_neg (not_le.2 hp), if_neg (not_le.2 hp), if_neg (not_le.2 hp)⟩

theorem exists_isTriangleStatic_second {T : ℝ} (hT : 1 ≤ T) : ∃ R : ℝ,
    IsTriangleStatic (secondTriangle T) flatFamily flatPlanePath flatPlanePath flatPlanePath R ∧
    ∀ s ∈ Icc (0 : ℝ) 1, (cornerRep (secondTriangle T) flatFamily).frame (s, -R) =
      scalarMul (exp ((π / 3 * (2 - s) : ℝ) * I)) := by
  obtain ⟨R₁, hR₁, hst, -, hq⟩ := exists_isTriangleStatic_arch
  obtain ⟨R₂, hR₂⟩ := exists_forall_norm_cornerPoint_lt one_pos
  obtain ⟨R, hR1, hR2, hR3⟩ : ∃ R, R₁ ≤ R ∧ R₂ ≤ R ∧ 2 * T + 1 ≤ R :=
    ⟨max R₁ (max R₂ (2 * T + 1)), by simp⟩
  have hc : ∀ q : ℝ × ℝ, q.2 ≤ -R → -T < (cornerPoint q).2 := fun q h => by
    linarith [(abs_lt.1 ((norm_snd_le _).trans_lt (hR₂ q (by linarith)))).1]
  have hcorner : ∀ q : ℝ × ℝ, q.2 ≤ -R →
      (cornerRep (secondTriangle T) flatFamily).potential q =
        (cornerRep (planeRep turningPotential) flatFamily).potential q := fun q h => by
    obtain ⟨e1, e2, e3, e4⟩ := secondTriangle_late (hc q h)
    show (scaleBy _ (frameStructure (secondTriangle T) flatFamily (cornerPoint q))).comp
      ((secondTriangle T).potential (cornerPoint q)) = _
    rw [Signs.frameStructure_congr_point e1 e2 e3, e4]
    rfl
  refine ⟨R, ⟨by linarith, fun s hs t ht => ?_⟩, fun s hs => ?_⟩
  · obtain ⟨-, ⟨a1, a2, a3, -⟩, b1, b2, b3, -⟩ := hst.2 s hs t (by linarith)
    obtain ⟨-, ⟨a1', a2', a3', -⟩, b1', b2', b3', -⟩ := hst.2 s hs (-R) (by linarith)
    rw [neg_neg] at a1' a2' a3'
    obtain ⟨e1, e2, -, e4⟩ := secondTriangle_late (T := T) (p := (s, -t))
      (show -T < -t by linarith)
    obtain ⟨f1, f2, -, f4⟩ := secondTriangle_late (T := T) (p := (s, R)) (show -T < R by linarith)
    obtain ⟨g1, g2, -, -⟩ := secondTriangle_late (hc (s, t) ht)
    obtain ⟨h1, h2, -, -⟩ := secondTriangle_late (hc (s, -R) le_rfl)
    refine ⟨?_, ⟨e1.trans (a1.trans (a1'.symm.trans f1.symm)),
      e2.trans (a2.trans (a2'.symm.trans f2.symm)), e4.trans (a3.trans (a3'.symm.trans f4.symm)),
      rfl⟩, g1.trans (b1.trans (b1'.symm.trans h1.symm)),
      g2.trans (b2.trans (b2'.symm.trans h2.symm)), ?_, rfl⟩
    · have e : ∀ u ≤ -R, (secondTriangle T).map (s, u) = firstDisk.map (s, u + 2 * T) ∧
          (secondTriangle T).frame (s, u) = firstDisk.frame (s, u + 2 * T) ∧
          (secondTriangle T).potential (s, u) = firstDisk.potential (s, u + 2 * T) := fun u hu =>
        have h : (s, u).2 ≤ -T := show u ≤ -T by linarith
        ⟨if_pos h, if_pos h, if_pos h⟩
      obtain ⟨d1, d2, d3⟩ := isStaticBeyond_sideRep (g := fun _ => 0) (θ := fun _ => 0)
        (g' := arch) (θ' := archAngle) (a := 1) (b := 0) (le_refl 1) s (t + 2 * T) (-R + 2 * T)
        (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
        (le_abs.2 (Or.inr (by linarith))) (le_abs.2 (Or.inr (by linarith)))
      obtain ⟨e1, e2, e3⟩ := e t ht
      obtain ⟨f1, f2, f3⟩ := e (-R) le_rfl
      exact ⟨e1.trans (d1.trans f1.symm), e2.trans (d2.trans f2.symm),
        e3.trans (d3.trans f3.symm), rfl⟩
    · rw [hcorner _ ht, hcorner _ le_rfl]
      exact b3.trans b3'.symm
  · refine (secondTriangle_late (hc (s, -R) le_rfl)).2.1.trans ?_
    show scalarMul (exp (turningAngle (cornerPoint (s, -R)) * I)) = _
    rw [(hq _ ⟨hs, mem_univ _⟩ (show -R ≤ -R₁ by linarith)).2]

/-! ### Framings of the disks -/

/-- The disk between two crossings of graphs has a framing with an even number of unknowns; the
number of equations is the change of the parity of the angles. -/
theorem exists_even_framing {g θ g' θ' : ℝ → ℝ} {a b : ℝ} (h : IsSlope g θ) (h' : IsSlope g' θ')
    (hg : ∀ x, g x = g' x → IsGeneric (d := 1) fun _ => θ x - θ' x) (ha : g a = 0 ∧ g' a = 0)
    (hb : g b = 0 ∧ g' b = 0) :
    ∃ (φ : WhitneyClass (graphSet g) (graphSet g') (axisPoint a) (axisPoint b)) (c : StripBorder 1),
      (sideRep g θ g' θ' a b).IsOver φ ∧ Even c.m ∧
      Signs.endParity ((graphTori h h' hg).angle (axisPoint a)) =
        Signs.endParity ((graphTori h h' hg).angle (axisPoint b)) + c.n ∧
      c.IsFraming ((sideRep g θ g' θ' a b).operator flatPlanePath) (stripSections 1)
        (stripTargets 1) (stripForms 1) := by
  obtain ⟨φ, hφ⟩ := exists_isOver_sideRep h h' ha hb
  have hJ := isTamedPath_graph h h'
  have hF := extendsLocally_graphTori h h' hg
  obtain ⟨c, hc⟩ := hJ.exists_framing hF hφ
  obtain ⟨hm, hn⟩ := stabilise_level c c.m
  refine ⟨φ, stabilise c c.m, hφ, ⟨c.m, hm⟩, ?_, isFraming_stabilise (U0 := sectionSubmodule 1)
    (T0 := targetSubmodule 1) zero_mem_stripForms hc c.m⟩
  rw [hn, add_comm c.n]
  exact Signs.endParity_eq_add hJ hF hφ hc

theorem exists_framing_first :
    ∃ (φ : WhitneyClass (graphSet fun _ => 0) (graphSet arch) (axisPoint 1) (axisPoint 0))
      (b : StripBorder 1), firstDisk.IsOver φ ∧ Even b.m ∧ (b.n : ZMod 2) = 1 ∧
      b.IsFraming (firstDisk.operator flatPlanePath) (stripSections 1) (stripTargets 1)
        (stripForms 1) := by
  obtain ⟨φ, b, h, hm, hn, hb⟩ := exists_even_framing (a := 1) (b := 0) isSlope_zero isSlope_arch
    isGeneric_archTriple.1 (by simp [arch]) (by simp [arch])
  have h0 : ∀ c : ZMod 2, 0 = 1 + c → c = 1 := by decide
  exact ⟨φ, b, h, hm, h0 _ (endParity_archTriple.2.1 ▸ endParity_archTriple.1 ▸ hn), hb⟩

theorem exists_framing_last :
    ∃ (φ : WhitneyClass (graphSet fun _ => 0) (graphSet fun x => -arch x) (axisPoint 0)
        (axisPoint 1)) (b : StripBorder 1), lastDisk.IsOver φ ∧ Even b.m ∧ (b.n : ZMod 2) = 1 ∧
      b.IsFraming (lastDisk.operator flatPlanePath) (stripSections 1) (stripTargets 1)
        (stripForms 1) := by
  obtain ⟨φ, b, h, hm, hn, hb⟩ := exists_even_framing (a := 0) (b := 1) isSlope_zero
    isSlope_neg_arch isGeneric_archTriple.2.2 (by simp [arch]) (by simp [arch])
  obtain ⟨-, -, -, -, r0, r1⟩ := endParity_archTriple
  have h0 : ∀ c : ZMod 2, 1 = 0 + c → c = 1 := by decide
  exact ⟨φ, b, h, hm, h0 _ (r0 ▸ r1 ▸ hn), hb⟩

theorem exists_framing_middle {a : ℝ} {k : ZMod 2} (hk : a = 0 ∧ k = 0 ∨ a = 1 ∧ k = 1) :
    ∃ (φ : WhitneyClass (graphSet arch) (graphSet fun x => -arch x) (axisPoint a) (axisPoint 0))
      (b : StripBorder 1), (middleDisk a).IsOver φ ∧ Even b.m ∧ (b.n : ZMod 2) = k ∧
      b.IsFraming ((middleDisk a).operator flatPlanePath) (stripSections 1) (stripTargets 1)
        (stripForms 1) := by
  obtain ⟨φ, b, h, hm, hn, hb⟩ := exists_even_framing (a := a) (b := 0) isSlope_arch
    isSlope_neg_arch isGeneric_archTriple.2.1
    (by rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [arch]) (by simp [arch])
  refine ⟨φ, b, h, hm, ?_, hb⟩
  obtain ⟨-, -, h0, h1, -, -⟩ := endParity_archTriple
  change Signs.endParity (archTriple.bc.angle _) = Signs.endParity (archTriple.bc.angle _) + _ at hn
  generalize (b.n : ZMod 2) = c at hn ⊢
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact left_eq_add.1 hn
  · rw [h0, h1] at hn
    revert c
    decide

/-! ### Triangles at which disks can be spliced -/

/-- **The disk of the first pair can be spliced at the constant triangle.** -/
theorem exists_first_splice : ∃ R : ℝ, firstDisk.IsStaticBeyond R ∧
    IsTriangleStatic (planeRep turningPotential) flatFamily flatPlanePath flatPlanePath
      flatPlanePath R ∧
    (∀ s ∈ Icc (0 : ℝ) 1, firstDisk.frame (s, R) = (planeRep turningPotential).frame (s, -R)) ∧
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ∃ χ : TriangleClass (graphSet fun _ => 0) (graphSet arch) (graphSet fun x => -arch x)
        (axisPoint 1) (axisPoint 0) (axisPoint 0),
        IsOverTriangle (glueIncoming firstDisk (planeRep turningPotential) T) flatFamily χ := by
  obtain ⟨R, -, hst, -, -⟩ := exists_isTriangleStatic_arch
  refine ⟨R, isStaticBeyond_sideRep hst.1, hst, fun s hs => ?_, exists_glued_first⟩
  rw [(firstDisk_late (p := (s, R)) hst.1).2.1]
  show _ = scalarMul (exp (turningAngle (s, -R) * I))
  rw [turningAngle_end.1 (neg_le_neg hst.1)]

/-- **The disk of the last pair can be spliced at the constant triangle.** -/
theorem exists_last_splice : ∃ R : ℝ, lastDisk.IsStaticBeyond R ∧
    IsTriangleStatic (planeRep turningPotential) flatFamily flatPlanePath flatPlanePath
      flatPlanePath R ∧
    (∀ s ∈ Icc (0 : ℝ) 1, (planeRep turningPotential).frame (s, R) = lastDisk.frame (s, -R)) ∧
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ∃ χ : TriangleClass (graphSet fun _ => 0) (graphSet arch) (graphSet fun x => -arch x)
        (axisPoint 0) (axisPoint 0) (axisPoint 1),
        IsOverTriangle (glueOutgoing (planeRep turningPotential) lastDisk T) flatFamily χ := by
  obtain ⟨R, -, hst, -, -⟩ := exists_isTriangleStatic_arch
  refine ⟨R, isStaticBeyond_sideRep hst.1, hst, fun s hs => ?_, exists_glued_last⟩
  rw [(lastDisk_early (p := (s, -R)) (neg_nonpos.2 (zero_le_one.trans hst.1))).2.1]
  show scalarMul (exp (turningAngle (s, R) * I)) = _
  rw [turningAngle_end.2 hst.1]

/-- **Disks of the middle pair can be spliced at a triangle with either first corner** `x`: a framed
one, static and with the frame of the disk at the middle corner. -/
theorem exists_middle_splice {x : Fin 1 → ℂ} {a : ℝ} (hx : x = axisPoint 0 ∨ x = axisPoint 1)
    (ha : arch a = 0) :
    ∃ (ψ : TriangleClass (graphSet fun _ => 0) (graphSet arch) (graphSet fun x => -arch x)
        x (axisPoint 0) (axisPoint 0)) (r : StripRep 1 (Fin 1 → ℂ)) (b : StripBorder 1) (R : ℝ),
      IsOverTriangle r flatFamily ψ ∧
      b.IsFraming (triangleOperator r flatFamily) (triangleSections 1) (triangleTargets 1)
        (triangleForms 1) ∧
      (middleDisk a).IsStaticBeyond R ∧
      IsTriangleStatic r flatFamily flatPlanePath flatPlanePath flatPlanePath R ∧
      (∀ s ∈ Icc (0 : ℝ) 1, (middleDisk a).frame (s, R) = (cornerRep r flatFamily).frame (s, -R)) ∧
      ∃ T₀ : ℝ, ∀ T ≥ T₀,
        ∃ χ : TriangleClass (graphSet fun _ => 0) (graphSet arch) (graphSet fun x => -arch x)
          x (axisPoint a) (axisPoint 0),
          IsOverTriangle (glueCorner r (middleDisk a) flatPlanePath T) flatFamily χ := by
  obtain ⟨ψ, r, R, hr, hst, hfr, hn⟩ :
      ∃ (ψ : TriangleClass (graphSet fun _ => 0) (graphSet arch) (graphSet fun x => -arch x)
          x (axisPoint 0) (axisPoint 0)) (r : StripRep 1 (Fin 1 → ℂ)) (R : ℝ),
        IsOverTriangle r flatFamily ψ ∧
        IsTriangleStatic r flatFamily flatPlanePath flatPlanePath flatPlanePath R ∧
        (∀ s ∈ Icc (0 : ℝ) 1, (cornerRep r flatFamily).frame (s, -R) =
          scalarMul (exp ((π / 3 * (2 - s) : ℝ) * I))) ∧
        ∀ p : ℝ × ℝ, |p.2| < 1 → r.map p = 0 ∧
          r.frame p = scalarMul (exp (turningAngle p * I)) ∧
            r.potential p = turningPotential p := by
    rcases hx with rfl | rfl
    · obtain ⟨R, -, hst, -, hq⟩ := exists_isTriangleStatic_arch
      refine ⟨archClass, planeRep turningPotential, R, isOverTriangle_arch, hst, fun s hs => ?_,
        fun _ _ => ⟨rfl, rfl, rfl⟩⟩
      show scalarMul (exp (turningAngle (cornerPoint (s, -R)) * I)) = _
      rw [(hq _ ⟨hs, mem_univ _⟩ le_rfl).2]
    · obtain ⟨T₀, hT₀⟩ := exists_glued_first
      obtain ⟨ψ, hψ⟩ := hT₀ (max T₀ 1) (le_max_left _ _)
      obtain ⟨R, hst, hfr⟩ := exists_isTriangleStatic_second (le_max_right T₀ 1)
      refine ⟨ψ, _, R, hψ, hst, hfr, fun p hp => ?_⟩
      obtain ⟨e1, e2, -, e4⟩ := secondTriangle_late (T := max T₀ 1) (p := p)
        (by linarith [(abs_lt.1 hp).1, le_max_right T₀ 1])
      exact ⟨e1, e2, e4⟩
  have hK : Signs.IsComplexFamily (X := Fin 1 → ℂ) flatFamily := fun _ _ _ _ => rfl
  obtain ⟨_, _, hG, -⟩ := Signs.exists_triangle_gauge (Jab := flatPlanePath)
    (Jbc := flatPlanePath) (Jac := flatPlanePath) extendsLocally_archTriple hr hK
  obtain ⟨b, -, hb, -⟩ := hG.exists_framing_windowed hr hK
  refine ⟨ψ, r, b, R, hr, hb, isStaticBeyond_sideRep hst.1, hst, fun s hs => ?_,
    exists_glued_middle ha hr hst hn⟩
  rw [hfr s hs, (middleDisk_late a (p := (s, R)) hst.1).2.1]

/-- **Systems for the three parabolas exist** in which the first corner `1` is even. -/
theorem exists_archSystem :
    ∃ (oab : CoherentOrientation {J | IsTamedPath (graphSet fun _ => 0) (graphSet arch) J}
        (graphSet fun _ => 0) (graphSet arch))
      (obc : CoherentOrientation {J | IsTamedPath (graphSet arch) (graphSet fun x => -arch x) J}
        (graphSet arch) (graphSet fun x => -arch x))
      (oac : CoherentOrientation
        {J | IsTamedPath (graphSet fun _ => 0) (graphSet fun x => -arch x) J}
        (graphSet fun _ => 0) (graphSet fun x => -arch x)),
      Nonempty (TriangleOrientation oab obc oac flatPlanePath flatPlanePath flatPlanePath
        {K | Signs.IsTamedTriangleFamily (graphSet fun _ => 0) (graphSet arch)
          (graphSet fun x => -arch x) K} {x | (x : Fin 1 → ℂ) 0 = 1}) := by
  obtain ⟨s, hs, hins⟩ := exists_isSignSystem_insertion 1
  obtain ⟨sgn, hsgn⟩ := Signs.exists_isTriangleSignSystem hs hins
  obtain ⟨o₀, ho₀⟩ := Signs.exists_triangleDeterminantOrientation extendsLocally_archTriple
    hsgn.isModelSign
  have hd := Signs.isTriangleDegree_endParity extendsLocally_archTriple hs hins ho₀
    (Signs.hasTriangleGlueLaws extendsLocally_archTriple hs hsgn) (fun _ h => h) (fun _ h => h)
    (fun _ h => h) (isTamedPath_graph isSlope_zero isSlope_arch) flatPlanePath flatPlanePath
  refine ⟨_, _, _, ⟨.ofDegree o₀ hd fun x hx => ?_⟩⟩
  have h1 : Signs.endParity (archTriple.ab.angle x) = 0 := by
    rw [show (x : Fin 1 → ℂ) = axisPoint 1 from funext fun k => by
      rw [Subsingleton.elim k 0, axisPoint, ofReal_one]; exact hx]
    exact endParity_archTriple.2.1
  exact h1 ▸ hd.corner x

end FarFloer.ContactIndependence.TrianglePlane

end
