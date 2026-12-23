/-
Tests for cusp tori, developing holonomy and represented curves.
-/
import Canon.Hyperbolic.PleatingLocus
import Canon.KnotResurgence.CuspLoop.Sanity
import Canon.KnotResurgence.ShapeHolonomy
import Canon.Lemmas.ComplementaryLemmas.DevelopingHolonomy.Conjugate
import Canon.Lemmas.ComplementaryLemmas.DevelopingHolonomy.FigureEight
import Canon.Lemmas.ComparisonTheorems.PeripheralEquation.Represented
import Canon.Lemmas.KnotResurgence.FigureEightCurl
import Canon.Lemmas.KnotResurgence.FigureEightCuspTorus
import Canon.Lemmas.KnotResurgence.FigureEightHolonomy
import Canon.Lemmas.KnotResurgence.FigureEightMeridians
import Canon.Lemmas.KnotResurgence.GluingEquations.DevelopingHolonomy
import Canon.Lemmas.KnotResurgence.LabelledGluing
import Canon.Lemmas.SpineCalculus.CuspTorus
import Canon.Lemmas.ThreeDIndex.MoveWitness
import Canon.Lemmas.TuraevViro.GluingExamples
import Canon.ThreeDIndex.PeripheralClass
import Mathlib.Analysis.Convex.PathConnected

/-!
# Tests: cusp tori, developing holonomy, represented curves

* The cusp tori make up the truncation surface, are closed and pairwise disjoint, each point of a
  truncation triangle lies in that of the cusp of its vertex, and they are non-empty exactly at
  ideal vertices; the centres of tetrahedra lie in none, and the doubled tetrahedron has four.
* Developing holonomy is invariant under conjugation.  The gluing `swapped` has trivial holonomy
  exactly for reciprocal shapes; `labelled` with the shapes `4/3`, `3/4` has as holonomy the
  translation by minus the winding of its labels, and not the trivial one.  Shapes of the
  figure-eight triangulation that develop have parameters with product one around every edge, which
  the shapes `-1` have not.
* The regular shapes of the figure-eight triangulation develop with the holonomy of its complete
  hyperbolic structure.  The holonomies of given shapes are one conjugacy class, and shapes of an
  oriented ideal triangulation have one exactly when they solve the gluing equations.
* The cusp torus of the figure-eight triangulation is a torus; its short loop represents a simple
  meridian, with its direction, and no longitude.  With a full turn too many it represents nothing,
  though its curve is still freely homotopic to the meridian.
* On an oriented triangulation a loop run through twice represents nothing, as around the corner of
  a folded cusp triangle, where the loop run through once represents a curve.
* A cusp loop represents each of its simple curves; what it represents is closed under homotopy in
  the cusp tori and lies in the torus of the cusp of the loop.
* Loops that represent curves are simple as normal curves.
* An essential curve has one flattening equation: all loops that represent it have the same
  combinatorial flattenings.
-/

noncomputable section

namespace TuraevViro.GluedTetrahedra.ShapeHolonomySanity

open scoped MatrixGroups unitInterval OnePoint
open IdealExamples Hyperbolic Hyperbolic.SiteCells FigureEightCusp

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-! ### Cusp tori -/

/-- The cusps at whose truncation triangles a point lies. -/
def cuspsThrough (T : GluedTetrahedra M) : GluedSpace T.side T.perm T.ideal → Set T.Cusp :=
  Quot.lift (fun p => {h | ∃ a, T.ideal p.1 a ∧ T.cuspAt p.1 a = h ∧ (p.2 : Fin 4 → ℝ) a = 2 / 3})
    fun p q ⟨f, hp, h0, hq, hqp⟩ => by
      ext h
      have hne : ∀ a, (p.2 : Fin 4 → ℝ) a = 2 / 3 → a ≠ (T.side (f, false)).2 := fun a ha e => by
        rw [e, h0] at ha
        norm_num at ha
      have hcusp : ∀ a, a ≠ (T.side (f, false)).2 →
          T.cuspAt p.1 a = T.cuspAt q.1 (T.perm f a) :=
        fun a ha => Quot.sound ⟨f, hp, ha, by rw [hq]⟩
      have hideal : ∀ a, a ≠ (T.side (f, false)).2 →
          (T.ideal q.1 (T.perm f a) ↔ T.ideal p.1 a) := fun a ha => by
        rw [hq, hp]
        exact T.ideal_perm f a ha
      constructor
      · rintro ⟨a, hi, rfl, ha⟩
        exact ⟨T.perm f a, (hideal a (hne a ha)).2 hi, (hcusp a (hne a ha)).symm, by
          rw [hqp]
          simp [ha]⟩
      · rintro ⟨c, hi, rfl, hc⟩
        rw [hqp] at hc
        obtain ⟨a, rfl⟩ := (T.perm f).surjective c
        simp at hc
        exact ⟨a, (hideal a (hne a hc)).1 hi, hcusp a (hne a hc), hc⟩

/-- The cusps through the image of a point of a tetrahedron. -/
theorem mem_cuspsThrough_homeo (h : T.Cusp) (t : T.Tet) (p : truncatedTetrahedron (T.ideal t)) :
    h ∈ cuspsThrough T (T.homeo.symm (T.homeo (Quot.mk _ ⟨t, p⟩))) ↔
      ∃ a, T.ideal t a ∧ T.cuspAt t a = h ∧ (p : Fin 4 → ℝ) a = 2 / 3 := by
  have e : T.homeo.symm (T.homeo (Quot.mk _ ⟨t, p⟩)) = Quot.mk _ ⟨t, p⟩ :=
    T.homeo.symm_apply_apply _
  exact iff_of_eq (congrArg (fun y => h ∈ cuspsThrough T y) e)

/-- A point lies in the cusp torus of a cusp when that is one of the cusps through it. -/
theorem mem_cuspTorus_iff (h : T.Cusp) (x : M) :
    x ∈ T.cuspTorus h ↔ h ∈ cuspsThrough T (T.homeo.symm x) := by
  constructor
  · rintro ⟨t, p, a, hi, hh, ha, rfl⟩
    exact (mem_cuspsThrough_homeo h t p).2 ⟨a, hi, hh, ha⟩
  · intro hx
    induction hp : T.homeo.symm x using Quot.ind with
    | _ p =>
      rw [hp] at hx
      obtain ⟨a, hi, hh, ha⟩ := hx
      exact ⟨p.1, p.2, a, hi, hh, ha, by rw [← Homeomorph.apply_symm_apply T.homeo x, hp]⟩

/-- Property: a point of the truncation triangle at an ideal vertex lies in the torus of the cusp
of that vertex and of no other. -/
theorem mem_cuspTorus_iff_eq (h : T.Cusp) (t : T.Tet) (a : Fin 4) (hi : T.ideal t a)
    (p : truncatedTetrahedron (T.ideal t)) (ha : (p : Fin 4 → ℝ) a = 2 / 3) :
    T.homeo (Quot.mk _ ⟨t, p⟩) ∈ T.cuspTorus h ↔ h = T.cuspAt t a := by
  rw [mem_cuspTorus_iff, mem_cuspsThrough_homeo]
  refine ⟨?_, fun e => ⟨a, hi, e.symm, ha⟩⟩
  rintro ⟨b, -, rfl, hb⟩
  rw [show b = a from ?_]
  by_contra hne
  have hs : (p : Fin 4 → ℝ) b + (p : Fin 4 → ℝ) a ≤ 1 := by
    rw [← p.2.1.2, ← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => p.2.1.1 i
  rw [ha, hb] at hs
  norm_num at hs

/-- Property: different cusps have disjoint tori. -/
theorem disjoint_cuspTorus {h h' : T.Cusp} (hne : h ≠ h') :
    Disjoint (T.cuspTorus h) (T.cuspTorus h') := by
  refine Set.disjoint_left.2 fun x ⟨t, p, a, hi, hh, ha, hx⟩ hx' => hne ?_
  rw [← hx, mem_cuspTorus_iff_eq h' t a hi p ha] at hx'
  exact hh.symm.trans hx'.symm

/-- Property: the four cusp tori of the doubled tetrahedron are disjoint. -/
theorem disjoint_cuspTorus_doubled :
    ∀ {h h' : doubled.Cusp}, h ≠ h' →
      Disjoint (doubled.cuspTorus h) (doubled.cuspTorus h') :=
  disjoint_cuspTorus

/-- Link: the cusp tori together are the truncation surface. -/
theorem iUnion_cuspTorus : ⋃ h, T.cuspTorus h = T.truncationSurface := by
  refine Set.ext fun y => ⟨fun hy => ?_, fun ⟨t, a, p, hi, ha, hy⟩ =>
    Set.mem_iUnion.2 ⟨T.cuspAt t a, t, p, a, hi, rfl, ha, hy⟩⟩
  obtain ⟨h, t, p, a, hi, -, ha, hy⟩ := Set.mem_iUnion.1 hy
  exact ⟨t, a, p, hi, ha, hy⟩

/-- Property: every cusp torus is closed. -/
theorem isClosed_cuspTorus (h : T.Cusp) : IsClosed (T.cuspTorus h) := by
  have e : T.cuspTorus h = T.homeo.symm ⁻¹' {y | h ∈ cuspsThrough T y} :=
    Set.ext fun x => mem_cuspTorus_iff h x
  rw [e, Homeomorph.isClosed_preimage]
  refine (isQuotientMap_quot_mk (r := GlueStep T.side T.perm T.ideal)).isClosed_preimage.1
    (isClosed_sigma_iff.2 fun t => ?_)
  have e' : Sigma.mk t ⁻¹' (Quot.mk (GlueStep T.side T.perm T.ideal) ⁻¹'
      {y | h ∈ cuspsThrough T y}) = ⋃ a : Fin 4, {p : truncatedTetrahedron (T.ideal t) |
        (T.ideal t a ∧ T.cuspAt t a = h) ∧ (p : Fin 4 → ℝ) a = 2 / 3} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, cuspsThrough, Set.mem_iUnion, and_assoc]
  refine (congrArg IsClosed e').mpr ?_
  exact isClosed_iUnion_of_finite fun a => isClosed_const.inter
    (isClosed_eq ((continuous_apply a).comp continuous_subtype_val) continuous_const)

/-- Property: a cusp torus is non-empty exactly when its cusp is at an ideal vertex. -/
theorem nonempty_cuspTorus_iff (h : T.Cusp) :
    (T.cuspTorus h).Nonempty ↔ ∃ t a, T.ideal t a ∧ T.cuspAt t a = h :=
  ⟨fun ⟨_, t, _, a, hi, hh, _⟩ => ⟨t, a, hi, hh⟩, fun ⟨t, a, hi, hh⟩ =>
    ⟨_, t, ⟨cornerPoint a, cornerPoint_mem a _⟩, a, hi, hh, by simp [cornerPoint], rfl⟩⟩

/-- Non-example: the centre of a tetrahedron lies in no cusp torus. -/
theorem centre_notMem_cuspTorus (h : T.Cusp) (t : T.Tet) : T.centre t ∉ T.cuspTorus h := by
  intro hx
  rw [mem_cuspTorus_iff] at hx
  obtain ⟨a, -, -, ha⟩ := (mem_cuspsThrough_homeo h t
    ⟨towardsSide 0 0, towardsSide_mem 0 0 _⟩).1 hx
  simp [towardsSide] at ha
  norm_num at ha

/-- Value: the doubled tetrahedron has four cusps, one for each number of a vertex. -/
theorem cuspAt_doubled_eq_iff (t t' : Bool) (a b : Fin 4) :
    doubled.cuspAt t a = doubled.cuspAt t' b ↔ a = b := by
  refine ⟨fun h => cusp_doubled h, ?_⟩
  rintro rfl
  obtain ⟨f, hf⟩ := exists_ne a
  have h : ∀ s, doubled.cuspAt s a = doubled.cuspAt true a := fun s => by
    cases s
    · exact Quot.sound ⟨f, rfl, hf.symm, rfl⟩
    · rfl
  rw [h t, h t']

/-- Example: the corner at the vertex `0` of the doubled tetrahedron is in the torus of that
vertex and not in that of the vertex `1`. -/
theorem corner_doubled :
    doubled.homeo (Quot.mk _ ⟨false, ⟨cornerPoint 0, cornerPoint_mem 0 _⟩⟩) ∈
        doubled.cuspTorus (doubled.cuspAt false 0) ∧
      doubled.homeo (Quot.mk _ ⟨false, ⟨cornerPoint 0, cornerPoint_mem 0 _⟩⟩) ∉
        doubled.cuspTorus (doubled.cuspAt false 1) := by
  have h : ∀ c, doubled.homeo (Quot.mk _ ⟨false, ⟨cornerPoint 0, cornerPoint_mem 0 _⟩⟩) ∈
      doubled.cuspTorus c ↔ c = doubled.cuspAt false 0 := fun c =>
    mem_cuspTorus_iff_eq (T := doubled) c false 0 trivial _ (by simp [cornerPoint])
  exact ⟨(h _).2 rfl, fun h1 => absurd ((cuspAt_doubled_eq_iff _ _ _ _).1 ((h _).1 h1))
    (by decide)⟩

/-! ### Developing holonomy -/

/-- Property: conjugates of a holonomy of the developing map are holonomies. -/
theorem hasDevelopingHolonomy_conj {x₀ : M} {z : T.Tet → ℂ}
    {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : T.HasDevelopingHolonomy z ρ) (C : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    T.HasDevelopingHolonomy z ((MulAut.conj C).toMonoidHom.comp ρ) :=
  ComplementaryLemmas.DevelopingHolonomy.conj h C

/-- A matrix with trivial class acts trivially at infinity. -/
theorem moebiusAtInfinity_of_coe_eq_one {A : SL(2, ℂ)}
    (h : (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = 1) (p : OnePoint ℂ) :
    moebiusAtInfinity A p = p := by
  have h1 : moebius A = moebius 1 := by
    rw [map_one]
    exact (congrArg pslIsometry h).trans (map_one _)
  rw [moebiusAtInfinity_eq_of_moebius_eq h1, Hyperbolic.moebiusAtInfinity_one]

/-- Paths from the first centre to both centres of `swapped`. -/
def swappedPaths (t : Bool) : Path.Homotopic.Quotient (swapped.centre false) (swapped.centre t) :=
  match t with
  | false => Path.Homotopic.Quotient.mk (Path.refl _)
  | true => Path.Homotopic.Quotient.mk (swapped.crossingPath (0 : Fin 4))

/-- Value: two tetrahedra glued by the transposition `(0 1)` develop with trivial holonomy exactly
when their shapes are reciprocal, the transposition exchanging `∞` and `0`. -/
theorem hasDevelopingHolonomy_swapped_iff (z : Bool → ℂ) :
    swapped.HasDevelopingHolonomy z
      (1 : FundamentalGroup _ (swapped.centre false) →*
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ↔
      z false ≠ 0 ∧ z false ≠ 1 ∧ z true = (z false)⁻¹ := by
  obtain ⟨J, hJi, hJ0, hJw⟩ := exists_reciprocal
  constructor
  · rintro ⟨hz, γ, g, hg⟩
    refine ⟨(hz false).1, (hz false).2, ?_⟩
    set N := (g true)⁻¹ * g false
    have hN : ∀ f b : Fin 4, b ≠ f → moebiusAtInfinity N (idealVertices (z false) b) =
        idealVertices (z true) (Equiv.swap 0 1 b) := fun f b hb => by
      obtain ⟨A, hA, hv⟩ := hg f
      have e := hv b hb
      rw [moebiusAtInfinity_mul, moebiusAtInfinity_of_coe_eq_one (hA.trans rfl)] at e
      rw [moebiusAtInfinity_mul]
      exact (congrArg _ e).trans (moebiusAtInfinity_inv_apply _ _)
    have h0 : moebiusAtInfinity N ∞ = ((0 : ℂ) : OnePoint ℂ) := hN 1 0 (by decide)
    have h1 : moebiusAtInfinity N ((0 : ℂ) : OnePoint ℂ) = ∞ := hN 0 1 (by decide)
    have h2 : moebiusAtInfinity N ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) :=
      hN 0 2 (by decide)
    have h3 : moebiusAtInfinity N (z false : OnePoint ℂ) = (z true : OnePoint ℂ) :=
      hN 0 3 (by decide)
    have hJ1 : moebiusAtInfinity J ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
      rw [hJw 1 one_ne_zero, inv_one]
    have hJN := moebiusAtInfinity_eq_self_of_three (N := J * N)
      (by rw [moebiusAtInfinity_mul, h0, hJ0]) (by rw [moebiusAtInfinity_mul, h1, hJi])
      (by rw [moebiusAtInfinity_mul, h2, hJ1]) (z false : OnePoint ℂ)
    rw [moebiusAtInfinity_mul, h3, hJw _ (hz true).1] at hJN
    exact inv_eq_iff_eq_inv.1 (OnePoint.coe_injective hJN)
  · rintro ⟨h0, h1, hz⟩
    refine ⟨fun t => ?_, swappedPaths, fun t => if t then 1 else J, fun f => ⟨1, ?_, ?_⟩⟩
    · cases t
      · exact ⟨h0, h1⟩
      · exact ⟨by rw [hz]; exact inv_ne_zero h0, by rw [hz]; simpa using h1⟩
    · rfl
    · intro b _
      show moebiusAtInfinity (1 * J) (idealVertices (z false) b) =
        moebiusAtInfinity 1 (idealVertices (z true) (Equiv.swap 0 1 b))
      rw [one_mul, Hyperbolic.moebiusAtInfinity_one, hz]
      fin_cases b <;>
        simp [idealVertices, hJi, hJ0, hJw _ h0, hJw 1 one_ne_zero, Equiv.swap_apply_def]

/-- The base point of `labelled`, where the labels average to their mean. -/
theorem labelMap_centre (t : Bool) : labelMap (labelled.centre t) = 0 := by
  show ((∑ b, towardsSide 0 0 b * label t b - 3 / 2 : ℝ) : UnitAddCircle) = 0
  rw [show ∑ b, towardsSide 0 0 b * label t b - 3 / 2 = 0 by
    cases t <;> simp [towardsSide, label, Fin.sum_univ_four] <;> norm_num]
  rfl

/-- The real path `P` lifts the labels along `L`. -/
def Lifts {a b : ℝ} {x y : GluedSpace labelledSide labelledPerm fun _ _ => True}
    (P : Path a b) (L : Path x y) : Prop :=
  ∀ s, ((P s : ℝ) : UnitAddCircle) = labelMap (L s)

/-- The rise of the labels across each face. -/
def rise (f : Fin 4) : ℝ :=
  -shift f

/-- The lift of the labels along the path through a face. -/
def crossingLift (f : Fin 4) : Path (0 : ℝ) (rise f) :=
  (Path.segment 0 (1 / 2 - label (labelledSide (f, false)).1 (labelledSide (f, false)).2 / 3)).trans
    (Path.segment _ (rise f))

theorem lifts_crossing (f : Fin 4) : Lifts (crossingLift f) (labelled.crossingPath f) := by
  have hside : ∀ (t : Bool) (a : Fin 4) (s : I),
      labelMap (labelled.towardsSideMap t a s) = (((s : ℝ) * (1 / 2 - label t a / 3) : ℝ) :
        UnitAddCircle) := fun t a s => by
    show ((∑ b, towardsSide a s b * label t b - 3 / 2 : ℝ) : UnitAddCircle) = _
    congr 1
    cases t <;> fin_cases a <;> simp [towardsSide, label, Fin.sum_univ_four] <;> ring
  have hend : ∀ f : Fin 4, rise f = (1 / 2 - label (labelledSide (f, false)).1
      (labelledSide (f, false)).2 / 3) - (1 / 2 - label (labelledSide (f, true)).1
        (labelledSide (f, true)).2 / 3) := fun f => by
    fin_cases f <;> simp [rise, shift, label]
  have hint : ∀ f : Fin 4, ((rise f : ℝ) : UnitAddCircle) = 0 := fun f => by
    fin_cases f <;> simp [rise, shift, AddCircle.coe_period]
  intro s
  simp only [crossingLift, crossingPath, Path.trans_apply]
  split_ifs with h
  · rw [Path.segment_apply]
    refine Eq.trans ?_ (hside _ _ _).symm
    congr 1
    simp [AffineMap.lineMap_apply]
  · rw [Path.segment_apply, Path.symm_apply]
    refine Eq.trans ?_ (hside _ _ _).symm
    rw [← add_zero (((_ * (1 / 2 - label (labelledSide (f, true)).1
      (labelledSide (f, true)).2 / 3) : ℝ)) : UnitAddCircle), ← hint f, ← AddCircle.coe_add]
    congr 1
    simp only [AffineMap.lineMap_apply_ring, unitInterval.coe_symm_eq]
    linear_combination (2 * (s : ℝ) - 2) * hend f

theorem Lifts.trans {a b c : ℝ} {x y z : GluedSpace labelledSide labelledPerm fun _ _ => True}
    {P : Path a b} {Q : Path b c} {L : Path x y} {L' : Path y z} (h : Lifts P L)
    (h' : Lifts Q L') : Lifts (P.trans Q) (L.trans L') := fun s => by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [h _, h' _]

theorem Lifts.symm {a b : ℝ} {x y : GluedSpace labelledSide labelledPerm fun _ _ => True}
    {P : Path a b} {L : Path x y} (h : Lifts P L) : Lifts P.symm L.symm := fun _ => h _

theorem Lifts.translate {a b : ℝ} {x y : GluedSpace labelledSide labelledPerm fun _ _ => True}
    {P : Path a b} {L : Path x y} (h : Lifts P L) {a' b' : ℝ} (f : Fin 4) (ha : a' = a + rise f)
    (hb : b' = b + rise f) :
    Lifts ((P.map (f := fun w => w + rise f) (continuous_add_const _)).cast ha hb) L := fun s => by
  show ((P s + rise f : ℝ) : UnitAddCircle) = _
  rw [AddCircle.coe_add, h s]
  fin_cases f <;> simp [rise, shift, AddCircle.coe_period]

theorem lifts_refl (t : Bool) : Lifts (Path.refl 0) (Path.refl (labelled.centre t)) :=
  fun _ => (labelMap_centre t).symm

/-- Paths from the first centre to both centres of `labelled`. -/
def labelledPaths (t : Bool) :
    Path.Homotopic.Quotient (labelled.centre false) (labelled.centre t) :=
  match t with
  | false => Path.Homotopic.Quotient.mk (Path.refl _)
  | true => Path.Homotopic.Quotient.mk (labelled.crossingPath (1 : Fin 4))

/-- Along the loop through each face the labels translate by their shift. -/
theorem labelHom_crossingLoop (f : Fin 4) :
    labelHom (labelled.centre false) (labelMap_centre false)
        (labelled.crossingLoop labelledPaths f) =
      (translationMatrix (shift f : ℂ) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
  have hneg : (shift f : ℂ) = (-(rise f : ℝ) : ℂ) := by simp [rise]
  rw [hneg]
  have h0 : rise 1 = 0 := by simp [rise, shift]
  have l1 : Lifts ((crossingLift 1).cast rfl h0.symm) (labelled.crossingPath (1 : Fin 4)) :=
    lifts_crossing 1
  fin_cases f
  · exact labelHom_of_lift _ (((Path.refl _).trans (labelled.crossingPath (0 : Fin 4))).trans
        (Path.refl _).symm) (m := 1) (by simp [rise, shift])
      (((Path.refl 0).trans (crossingLift 0)).trans ((Path.refl (rise 0)).symm))
      (((lifts_refl false).trans (lifts_crossing 0)).trans fun s => by
        show ((rise 0 : ℝ) : UnitAddCircle) = labelMap (labelled.centre _)
        rw [labelMap_centre]
        simp [rise, shift, AddCircle.coe_period])
  · exact labelHom_of_lift _ (((Path.refl _).trans (labelled.crossingPath (1 : Fin 4))).trans
        (labelled.crossingPath (1 : Fin 4)).symm) (m := 0) (by simp [rise, shift])
      ((((Path.refl 0).trans ((crossingLift 1).cast rfl h0.symm)).trans
        ((crossingLift 1).cast rfl h0.symm).symm).cast rfl h0)
      (((lifts_refl false).trans l1).trans l1.symm)
  · have h2 : rise 2 = 0 := by simp [rise, shift]
    have l2 : Lifts ((crossingLift 2).cast rfl h2.symm) (labelled.crossingPath (2 : Fin 4)) :=
      lifts_crossing 2
    exact labelHom_of_lift _ (((Path.refl _).trans (labelled.crossingPath (2 : Fin 4))).trans
        (labelled.crossingPath (1 : Fin 4)).symm) (m := 0) (by simp [rise, shift])
      ((((Path.refl 0).trans ((crossingLift 2).cast rfl h2.symm)).trans
        ((crossingLift 1).cast rfl h0.symm).symm).cast rfl h2)
      (((lifts_refl false).trans l2).trans l1.symm)
  · exact labelHom_of_lift _ (((labelled.crossingPath (1 : Fin 4)).trans
        (labelled.crossingPath (3 : Fin 4))).trans (labelled.crossingPath (1 : Fin 4)).symm)
      (m := 1) (by simp [rise, shift])
      ((((crossingLift 1).cast rfl h0.symm).trans (crossingLift 3)).trans
        ((((crossingLift 1).cast rfl h0.symm).symm.map (f := fun w => w + rise 3)
          (continuous_add_const _)).cast (zero_add _).symm (zero_add _).symm))
      ((l1.trans (lifts_crossing 3)).trans (l1.symm.translate 3 _ _))

/-- The shapes of `labelled`: `4/3` and `3/4`. -/
def labelledShapes (t : Bool) : ℂ :=
  if t then 3 / 4 else 4 / 3

/-- Example: `labelled` develops with the vertices at their labels, and across a face the
positions on the first side go to those on the second by the holonomy. -/
theorem hasDevelopingHolonomy_labelled :
    labelled.HasDevelopingHolonomy labelledShapes
      (labelHom (labelled.centre false) (labelMap_centre false)) := by
  obtain ⟨g, hg⟩ := IdealExamples.exists_labelling
  refine ⟨fun t => by cases t <;> norm_num [labelledShapes], labelledPaths, g,
    fun f => ⟨translationMatrix (shift f : ℂ), (labelHom_crossingLoop f).symm, fun b hb => ?_⟩⟩
  show moebiusAtInfinity (translationMatrix (shift f : ℂ) * g (labelledSide (f, false)).1)
      (idealVertices (labelledShapes (labelledSide (f, false)).1) b) =
    moebiusAtInfinity (g (labelledSide (f, true)).1)
      (idealVertices (labelledShapes (labelledSide (f, true)).1) (labelledPerm f b))
  rw [moebiusAtInfinity_mul]
  refine (congrArg _ (hg _ b)).trans (Eq.trans ?_ (hg _ (labelledPerm f b)).symm)
  rw [moebiusAtInfinity_translationMatrix, label_perm f hb]
  push_cast
  rfl

/-- Non-example: its holonomy is not trivial. -/
theorem not_hasDevelopingHolonomy_labelled_one :
    ¬labelled.HasDevelopingHolonomy labelledShapes
      (1 : FundamentalGroup _ (labelled.centre false) →*
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
  rintro ⟨-, γ, g, hg⟩
  obtain ⟨A, hA, hv⟩ := hg (0 : Fin 4)
  have e := hv (1 : Fin 4) (by decide)
  rw [moebiusAtInfinity_mul, moebiusAtInfinity_of_coe_eq_one (hA.trans rfl)] at e
  have e' := (moebiusAtInfinity_inv_apply _ _).symm.trans
    ((congrArg (moebiusAtInfinity (g false)⁻¹) e).trans (moebiusAtInfinity_inv_apply _ _))
  simp [idealVertices] at e'

/-! ### The developing map of the figure-eight triangulation -/

/-- Example: the complete structure of the figure-eight triangulation develops. -/
theorem exists_hasDevelopingHolonomy_figureEight :
    ∃ ρ : FundamentalGroup _ (figureEight.centre false) →*
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      figureEight.HasDevelopingHolonomy (fun _ => ω) ρ :=
  FigureEightHolonomy.exists_hasDevelopingHolonomy

/-- Example: the regular shapes of the figure-eight triangulation develop with the holonomy of a
complete hyperbolic structure of finite volume. -/
theorem exists_isHolonomy_figureEight :
    ∃ (S : CompleteStructure ↥(⋃ h, figureEight.cuspTorus h)ᶜ)
      (x₀ : ↥(⋃ h, figureEight.cuspTorus h)ᶜ)
      (ρ : FundamentalGroup _ x₀.1 →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      S.volume < ⊤ ∧
        S.IsHolonomy (ρ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀)) ∧
        figureEight.HasDevelopingHolonomy (fun _ => ω) ρ :=
  ComplementaryLemmas.DevelopingHolonomy.exists_isHolonomy_figureEight

/-- Property: shapes determine the holonomy of their developing map up to conjugation. -/
theorem hasDevelopingHolonomy_iff_conj {x₀ : M} {z : T.Tet → ℂ}
    {ρ ρ' : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : T.HasDevelopingHolonomy z ρ) :
    T.HasDevelopingHolonomy z ρ' ↔ ∃ C, ρ' = (MulAut.conj C).toMonoidHom.comp ρ :=
  ⟨ComplementaryLemmas.DevelopingHolonomy.exists_eq_conj h,
    fun ⟨C, hC⟩ => hC ▸ hasDevelopingHolonomy_conj h C⟩

/-- Property: shapes of an oriented ideal triangulation develop exactly when they solve the gluing
equations. -/
theorem exists_hasDevelopingHolonomy_iff [PathConnectedSpace M] (h : T.IsOrientedIdeal) (x₀ : M)
    (z : T.Tet → ℂ) :
    (∃ ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      T.HasDevelopingHolonomy z ρ) ↔ (∀ t, z t ≠ 0 ∧ z t ≠ 1) ∧
        ∀ e, ∏ t, ∏ j, UpperHalfSpace.edgeParameters (z t) j ^ T.edgeCount e t j = 1 :=
  TuraevViro.GluedTetrahedra.exists_hasDevelopingHolonomy_iff h x₀ z

/-- Example: shapes of the figure-eight triangulation develop with one class of holonomies. -/
theorem hasDevelopingHolonomy_figureEight_iff
    {x₀ : GluedSpace figureEightSide figureEightPerm fun _ _ => True} {z : Bool → ℂ}
    {ρ ρ' : FundamentalGroup _ x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : figureEight.HasDevelopingHolonomy z ρ) :
    figureEight.HasDevelopingHolonomy z ρ' ↔ ∃ C, ρ' = (MulAut.conj C).toMonoidHom.comp ρ :=
  hasDevelopingHolonomy_iff_conj h

/-- Property: when shapes of the figure-eight triangulation develop, the parameters around each
edge multiply to one. -/
theorem prod_edgeParameters_of_hasDevelopingHolonomy
    {x₀ : GluedSpace figureEightSide figureEightPerm fun _ _ => True} {z : Bool → ℂ}
    {ρ : FundamentalGroup _ x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : figureEight.HasDevelopingHolonomy z ρ) (e : figureEight.Edge) :
    ∏ t, ∏ j, UpperHalfSpace.edgeParameters (z t) j ^ figureEight.edgeCount e t j = 1 :=
  FigureEightHolonomy.prod_edgeParameters_eq_one h e

/-- Non-example: two shapes `-1` develop with no holonomy. -/
theorem not_hasDevelopingHolonomy_figureEight
    {x₀ : GluedSpace figureEightSide figureEightPerm fun _ _ => True}
    (ρ : FundamentalGroup _ x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    ¬figureEight.HasDevelopingHolonomy (fun _ => (-1 : ℂ)) ρ := by
  intro h
  have := FigureEightHolonomy.first_edge h
  norm_num at this

/-! ### Represented curves -/

/-- Example: a loop represents each of its simple curves. -/
theorem represents_simpleRealization (L : T.CuspLoop) {x : M} {γ : Path x x}
    (h : L.IsSimpleRealization γ) : L.Represents γ.circleMap :=
  SpineCalculus.represents_of_isSimpleRealization h γ.circleMap_exp

/-- Example: a loop that meets each triangle at most once represents some curve. -/
theorem exists_represents (L : T.CuspLoop)
    (h : Function.Injective fun i => ((L.step i).1, (L.step i).2 0) := by decide +revert) :
    ∃ μ, L.Represents μ := by
  obtain ⟨x, γ, hγ⟩ := L.exists_isRealization
  exact ⟨_, represents_simpleRealization L (CuspLoop.isSimpleRealization_of_injective h hγ)⟩

/-- Property: what a loop represents is closed under homotopy through loops in the cusp tori. -/
theorem represents_of_homotopicWith (L : T.CuspLoop) {μ ν : C(Circle, M)} (h : L.Represents μ)
    (h' : μ.HomotopicWith ν fun l => ∀ θ, ∃ c, l θ ∈ T.cuspTorus c) : L.Represents ν := by
  obtain ⟨x, γ, c, hr, hc, hh⟩ := h
  exact ⟨x, γ, c, hr, hc, hh.trans h'⟩

/-- Property: a represented curve lies in the torus of the cusp of the loop. -/
theorem mem_cuspTorus_of_represents (L : T.CuspLoop) {μ : C(Circle, M)} (h : L.Represents μ)
    (θ : Circle) : μ θ ∈ T.cuspTorus (T.cuspAt (L.step 0).1 ((L.step 0).2 0)) := by
  obtain ⟨x, γ, c, hr, hc, ⟨H⟩⟩ := SpineCalculus.exists_realization_of_represents h
  set S := T.cuspTorus (T.cuspAt (L.step 0).1 ((L.step 0).2 0))
  let F : I × I → M := fun p => H (p.1, Circle.exp (2 * Real.pi * p.2))
  have hF : Continuous F := H.continuous.comp (by fun_prop)
  have hin : ∀ p, ∃ c, F p ∈ T.cuspTorus c := fun p => H.prop p.1 _
  have hopen : IsOpen (F ⁻¹' S) := by
    rw [← isClosed_compl_iff]
    have e : (F ⁻¹' S)ᶜ = ⋃ c : {c // c ≠ T.cuspAt (L.step 0).1 ((L.step 0).2 0)},
        F ⁻¹' T.cuspTorus c.1 := by
      ext p
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion]
      refine ⟨fun hp => ?_, fun ⟨⟨d, hd⟩, hp⟩ hp' => Set.disjoint_left.1
        (disjoint_cuspTorus hd) hp hp'⟩
      obtain ⟨d, hd⟩ := hin p
      exact ⟨⟨d, fun e => hp (show F p ∈ S by rw [e] at hd; exact hd)⟩, hd⟩
    rw [e]
    exact isClosed_iUnion_of_finite fun d => (isClosed_cuspTorus d.1).preimage hF
  have h00 : F (0, 0) ∈ S := by
    show H (0, Circle.exp (2 * Real.pi * (0 : I))) ∈ S
    rw [H.apply_zero, hc]
    refine ⟨(L.step 0).1, ⟨CuspLoop.segmentPoint (L.step 0).2 0,
      CuspLoop.segmentPoint_mem _ _ _⟩, (L.step 0).2 0, L.ideal_step 0, rfl,
      by simp [CuspLoop.segmentPoint], ?_⟩
    exact (hr 0 0).symm.trans ((congrArg γ.extend (show _ = (0 : ℝ) by simp)).trans
      (γ.extend_zero.trans γ.source.symm))
  have huniv : F ⁻¹' S = Set.univ :=
    IsClopen.eq_univ ⟨(isClosed_cuspTorus _).preimage hF, hopen⟩ ⟨_, h00⟩
  obtain ⟨s, rfl⟩ := Path.exists_exp_eq θ
  have h1 : F (1, s) ∈ S := Set.eq_univ_iff_forall.1 huniv (1, s)
  rw [← H.apply_one]
  exact h1

/-- Non-example: no loop represents the constant curve at a centre. -/
theorem not_represents_centre (L : T.CuspLoop) (t : T.Tet) :
    ¬L.Represents (ContinuousMap.const Circle (T.centre t)) := fun h =>
  centre_notMem_cuspTorus _ t (mem_cuspTorus_of_represents L h 1)

/-- Non-example: the centres of the doubled tetrahedron lie in none of its cusp tori. -/
theorem centre_notMem_cuspTorus_doubled :
    ∀ (h : doubled.Cusp) (t : doubled.Tet), doubled.centre t ∉ doubled.cuspTorus h :=
  centre_notMem_cuspTorus

/-- Property: what a loop of the doubled tetrahedron represents lies in the torus of its cusp. -/
theorem mem_cuspTorus_of_represents_doubled :
    ∀ (L : doubled.CuspLoop)
      {μ : C(Circle, GluedSpace (Equiv.prodComm (Fin 4) Bool) (fun _ => 1) fun _ _ => True)},
      L.Represents μ → ∀ θ : Circle,
        μ θ ∈ doubled.cuspTorus (doubled.cuspAt (L.step 0).1 ((L.step 0).2 0)) :=
  fun L _ h θ => mem_cuspTorus_of_represents L h θ

/-- Example: `labelled` develops with the holonomy given by its labels, whichever proof says
that the label of the base point is zero. -/
theorem forall_hasDevelopingHolonomy_labelled :
    ∀ h : labelMap (labelled.centre false) = 0,
      labelled.HasDevelopingHolonomy labelledShapes (labelHom (labelled.centre false) h) :=
  fun _ => hasDevelopingHolonomy_labelled

/-! ### The torus of the figure-eight triangulation -/

open FigureEightTorus

/-- Value: the figure-eight triangulation has a single cusp torus, its truncation surface. -/
theorem cuspTorus_figureEight (h : figureEight.Cusp) :
    figureEight.cuspTorus h = figureEight.truncationSurface := by
  obtain ⟨x, hx⟩ := CuspLoopSanity.isOneCusped_figureEight.2.1
  have hc : ∀ c : figureEight.Cusp, c = Quot.mk _ x := Quot.ind fun y =>
    (Quot.eqvGen_sound (hx y)).symm
  have : Subsingleton figureEight.Cusp := ⟨fun a b => (hc a).trans (hc b).symm⟩
  refine Set.Subset.antisymm ?_ ?_ <;> rw [← iUnion_cuspTorus]
  · exact Set.subset_iUnion _ h
  · exact Set.iUnion_subset fun c => by rw [Subsingleton.elim c h]

/-- Example: the cusp torus of the figure-eight triangulation is a torus. -/
theorem nonempty_cuspTorus_homeomorph_torus (h : figureEight.Cusp) :
    Nonempty (figureEight.cuspTorus h ≃ₜ AddCircle (4 : ℝ) × AddCircle (1 : ℝ)) :=
  ⟨(Homeomorph.setCongr (cuspTorus_figureEight h)).trans torusHomeo⟩

/-- The segments of the short loop run along the line with first coordinate `1 / 2`. -/
theorem flat_shortLoop (i : Fin 2) (u : I) :
    flat ⟨(shortLoop.step i).1, ⟨CuspLoop.segmentPoint (shortLoop.step i).2 u,
        CuspLoop.segmentPoint_mem _ _ _⟩⟩ =
      (((1 / 2 : ℝ) : AddCircle (4 : ℝ)),
        ((((i : ℕ) + (u : ℝ)) / 2 : ℝ) : AddCircle (1 : ℝ))) := by
  rw [flat_eq _ (a := (shortLoop.step i).2 0) (by simp [CuspLoop.segmentPoint])]
  fin_cases i
  · refine Prod.ext (congrArg (fun w : ℝ => (w : AddCircle (4 : ℝ))) ?_)
      (congrArg (fun w : ℝ => (w : AddCircle (1 : ℝ))) ?_) <;>
      simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
        Matrix.vecTail, Equiv.Perm.one_def, flatU, flatV, cornerU, cornerV, CuspLoop.segmentPoint,
        Fin.sum_univ_four] <;> ring
  · refine Prod.ext (congrArg (fun w : ℝ => (w : AddCircle (4 : ℝ))) ?_)
      ((coe_add_int_mul 1 _ 1).symm.trans (congrArg (fun w : ℝ => (w : AddCircle (1 : ℝ))) ?_))
    all_goals
      simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
        Matrix.vecTail, ofValues, flatU, flatV, cornerU, cornerV, CuspLoop.segmentPoint,
        Fin.sum_univ_four]
      ring

/-- The curve on the cusp torus with coordinates `φ θ`. -/
def curveOn (φ : C(Circle, AddCircle (4 : ℝ) × AddCircle (1 : ℝ))) :
    C(Circle, GluedSpace figureEightSide figureEightPerm fun _ _ => True) :=
  ⟨fun θ => (torusHomeo.symm (φ θ)).1, by fun_prop⟩

/-- The simple closed curve `θ ↦ (1 / 2, θ)`, a meridian. -/
def meridianCurve : C(Circle, GluedSpace figureEightSide figureEightPerm fun _ _ => True) :=
  curveOn ⟨fun θ => (((1 / 2 : ℝ) : AddCircle (4 : ℝ)),
    (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm θ), by fun_prop⟩

/-- The same curve run backwards. -/
def meridianBack : C(Circle, GluedSpace figureEightSide figureEightPerm fun _ _ => True) :=
  curveOn ⟨fun θ => (((1 / 2 : ℝ) : AddCircle (4 : ℝ)),
    -(AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm θ), by fun_prop⟩

/-- The simple closed curve `θ ↦ (4 θ, 1 / 2)`, a longitude. -/
def longitudeCurve : C(Circle, GluedSpace figureEightSide figureEightPerm fun _ _ => True) :=
  curveOn ⟨fun θ => ((AddCircle.homeomorphCircle (four_ne_zero : (4 : ℝ) ≠ 0)).symm θ,
    ((1 / 2 : ℝ) : AddCircle (1 : ℝ))), by fun_prop⟩

/-- The circle parameter of a real number. -/
theorem homeomorphCircle_symm_exp (s : ℝ) :
    (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm (Circle.exp (2 * Real.pi * s)) =
      (s : AddCircle (1 : ℝ)) := by
  rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
    div_one]

/-- A real function on the interval with integer values is constant. -/
theorem eq_of_coe_eq_zero {f : I → ℝ} (hf : Continuous f)
    (h : ∀ s, (f s : UnitAddCircle) = 0) (a b : I) : f a = f b := by
  have hm : ∀ s, f s ∈ AddSubgroup.zmultiples (1 : ℝ) := fun s =>
    (QuotientAddGroup.eq_zero_iff _).1 (h s)
  exact congrArg Subtype.val (PreconnectedSpace.constant inferInstance
    (hf.subtype_mk hm) (x := a) (y := b))

/-- A loop homotopic to the once-around circle winds once. -/
theorem eq_one_of_homotopy (H : C(I × I, UnitAddCircle)) (hper : ∀ t, H (t, 0) = H (t, 1))
    (h0 : ∀ s : I, H (0, s) = ((s : ℝ) : UnitAddCircle)) {n : ℤ} {c : ℝ}
    (h1 : ∀ s : I, H (1, s) = ((n * s + c : ℝ) : UnitAddCircle)) : n = 1 := by
  have hp := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).isCoveringMap
  set L := hp.liftHomotopy H ⟨fun s : I => (s : ℝ), continuous_subtype_val⟩ h0
  have hL : ∀ p, (L p : UnitAddCircle) = H p := fun p =>
    congrFun (hp.liftHomotopy_lifts H _ h0) p
  have hz : ∀ s : I, L (0, s) = (s : ℝ) := fun s => hp.liftHomotopy_zero H _ h0 s
  have e1 := eq_of_coe_eq_zero (f := fun t => L (t, 1) - L (t, 0)) (by fun_prop)
    (fun t => by rw [AddCircle.coe_sub, hL, hL, hper, sub_self]) 0 1
  have e2 := eq_of_coe_eq_zero (f := fun s => L (1, s) - (n * (s : ℝ) + c)) (by fun_prop)
    (fun s => by rw [AddCircle.coe_sub, hL, h1, sub_self]) 0 1
  simp only [hz, Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, zero_add, mul_one, sub_zero] at e1 e2
  exact_mod_cast (show (n : ℝ) = 1 by linarith)

/-- The meridian as a closed path. -/
def meridianPath : Path (meridianCurve 1) (meridianCurve 1) where
  toFun s := meridianCurve (Circle.exp (2 * Real.pi * s))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The meridian is a simple curve of the short loop. -/
theorem isSimpleRealization_meridianPath : shortLoop.IsSimpleRealization meridianPath := by
  refine CuspLoop.isSimpleRealization_of_injective (by decide) fun i u => ?_
  have hi : ((i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ i.2
  have hw : ((i : ℕ) + (u : ℝ)) / 2 ∈ I :=
    ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) u.2.1) two_pos.le,
      (div_le_one two_pos).2 (by linarith [u.2.2])⟩
  have hm : toSpace ⟨(shortLoop.step i).1, ⟨CuspLoop.segmentPoint (shortLoop.step i).2 u,
      CuspLoop.segmentPoint_mem _ _ _⟩⟩ ∈ figureEight.truncationSurface :=
    (toSpace_mem_iff _).2 ⟨(shortLoop.step i).2 0, by simp [CuspLoop.segmentPoint]⟩
  rw [show (((i : ℕ) : ℝ) + (u : ℝ)) / ((1 : ℕ) + 1) = ((i : ℕ) + (u : ℝ)) / 2 by norm_num,
    meridianPath.extend_apply hw]
  refine congrArg Subtype.val ((Homeomorph.symm_apply_eq torusHomeo).2 ?_ : _ = (⟨_, hm⟩ : _))
  rw [torusHomeo_apply, flat_shortLoop]
  exact Prod.ext rfl (homeomorphCircle_symm_exp _)

/-- Example: the short loop of the figure-eight triangulation represents a simple meridian of
its cusp torus. -/
theorem represents_meridianCurve :
    Function.Injective meridianCurve ∧ shortLoop.Represents meridianCurve :=
  ⟨fun _ _ h => (AddCircle.homeomorphCircle one_ne_zero).symm.injective
      (congrArg Prod.snd (torusHomeo.symm.injective (Subtype.ext h))),
    SpineCalculus.represents_of_isSimpleRealization isSimpleRealization_meridianPath fun _ => rfl⟩

/-- The segments of the loop next to the short one run along the line with first coordinate
`3 / 2`. -/
theorem flat_sideLoop (i : Fin 2) (u : I) :
    flat ⟨(FigureEightCusp.sideLoop.step i).1,
        ⟨CuspLoop.segmentPoint (FigureEightCusp.sideLoop.step i).2 u,
          CuspLoop.segmentPoint_mem _ _ _⟩⟩ =
      (((3 / 2 : ℝ) : AddCircle (4 : ℝ)),
        ((((i : ℕ) + (u : ℝ)) / 2 : ℝ) : AddCircle (1 : ℝ))) := by
  rw [flat_eq _ (a := (FigureEightCusp.sideLoop.step i).2 0) (by simp [CuspLoop.segmentPoint])]
  fin_cases i
  all_goals refine Prod.ext (congrArg (fun w : ℝ => (w : AddCircle (4 : ℝ))) ?_) ?_
  · simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail, ofValues, flatU, cornerU, CuspLoop.segmentPoint, Fin.sum_univ_four]
    ring
  · refine (coe_add_int_mul 1 _ (-1)).symm.trans
      (congrArg (fun w : ℝ => (w : AddCircle (1 : ℝ))) ?_)
    simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail, ofValues, flatV, cornerV, CuspLoop.segmentPoint, Fin.sum_univ_four]
    ring
  · simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail, ofValues, flatU, cornerU, CuspLoop.segmentPoint, Fin.sum_univ_four]
    ring
  · refine congrArg (fun w : ℝ => (w : AddCircle (1 : ℝ))) ?_
    simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail, ofValues, flatV, cornerV, CuspLoop.segmentPoint, Fin.sum_univ_four]
    ring

/-- Example: the loop next to the short one represents the same meridian. -/
theorem sideLoop_represents_meridianCurve : FigureEightCusp.sideLoop.Represents meridianCurve := by
  let c : C(I × Circle, GluedSpace figureEightSide figureEightPerm fun _ _ => True) :=
    ⟨fun p => (torusHomeo.symm (((3 / 2 - (p.1 : ℝ) : ℝ) : AddCircle (4 : ℝ)),
      (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm p.2)).1, by fun_prop⟩
  let γ : Path (c (0, 1)) (c (0, 1)) :=
    { toFun := fun s => c (0, Circle.exp (2 * Real.pi * s))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hγ : FigureEightCusp.sideLoop.IsRealization γ := fun i u => by
    have hi : ((i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ i.2
    have hw : ((i : ℕ) + (u : ℝ)) / 2 ∈ I :=
      ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) u.2.1) two_pos.le,
        (div_le_one two_pos).2 (by linarith [u.2.2])⟩
    have hm : toSpace ⟨(FigureEightCusp.sideLoop.step i).1,
        ⟨CuspLoop.segmentPoint (FigureEightCusp.sideLoop.step i).2 u,
          CuspLoop.segmentPoint_mem _ _ _⟩⟩ ∈ figureEight.truncationSurface :=
      (toSpace_mem_iff _).2
        ⟨(FigureEightCusp.sideLoop.step i).2 0, by simp [CuspLoop.segmentPoint]⟩
    rw [show (((i : ℕ) : ℝ) + (u : ℝ)) / ((1 : ℕ) + 1) = ((i : ℕ) + (u : ℝ)) / 2 by norm_num,
      γ.extend_apply hw]
    refine congrArg Subtype.val ((Homeomorph.symm_apply_eq torusHomeo).2 ?_ : _ = (⟨_, hm⟩ : _))
    rw [torusHomeo_apply, flat_sideLoop]
    exact Prod.ext (congrArg (fun w : ℝ => (w : AddCircle (4 : ℝ))) (by simp))
      (homeomorphCircle_symm_exp _)
  refine ⟨_, γ, ⟨fun θ => c (0, θ), by fun_prop⟩,
    CuspLoop.isSimpleRealization_of_injective (by decide) hγ, fun _ => rfl,
    ⟨{ toFun := c, map_zero_left := fun _ => rfl, map_one_left := fun θ => ?_,
       prop' := fun t θ => ?_ }⟩⟩
  · exact congrArg (fun w => (torusHomeo.symm (w, _)).1)
      (congrArg (fun w : ℝ => (w : AddCircle (4 : ℝ))) (by norm_num))
  · exact ⟨figureEight.cuspAt false 0, (cuspTorus_figureEight _).symm ▸ (torusHomeo.symm _).2⟩

/-- The second coordinate of a curve represented by the short loop winds once. -/
theorem eq_one_of_represents {φ : C(Circle, AddCircle (4 : ℝ) × AddCircle (1 : ℝ))} {n : ℤ}
    {c : ℝ} (hφ : ∀ s : I, (φ (Circle.exp (2 * Real.pi * s))).2 =
      ((n * s + c : ℝ) : AddCircle (1 : ℝ)))
    (h : shortLoop.Represents (curveOn φ)) : n = 1 := by
  obtain ⟨x, γ, l, hr, hl, ⟨H⟩⟩ := SpineCalculus.exists_realization_of_represents h
  have hin : ∀ p : I × Circle, H p ∈ figureEight.truncationSurface := fun p => by
    obtain ⟨d, hd⟩ := H.prop p.1 p.2
    exact cuspTorus_figureEight d ▸ hd
  let G : C(I × I, UnitAddCircle) :=
    ⟨fun p => (torusHomeo ⟨H (p.1, Circle.exp (2 * Real.pi * p.2)), hin _⟩).2, by fun_prop⟩
  refine eq_one_of_homotopy G (fun t => by simp [G]) (fun s => ?_) (n := n) (c := c) fun s => ?_
  · obtain ⟨i, u, rfl⟩ := CuspLoop.exists_time_eq shortLoop s
    have e : H (0, Circle.exp (2 * Real.pi * CuspLoop.time i u)) = toSpace ⟨(shortLoop.step i).1,
        ⟨CuspLoop.segmentPoint (shortLoop.step i).2 u, CuspLoop.segmentPoint_mem _ _ _⟩⟩ := by
      rw [H.apply_zero, hl, ← Path.extend_apply γ (CuspLoop.time i u).2]
      exact hr i u
    calc G (0, CuspLoop.time i u) = (flat ⟨(shortLoop.step i).1,
          ⟨CuspLoop.segmentPoint (shortLoop.step i).2 u, CuspLoop.segmentPoint_mem _ _ _⟩⟩).2 := by
          rw [← torusHomeo_apply _ (e ▸ hin _)]
          exact congrArg (fun y => (torusHomeo y).2) (Subtype.ext e)
      _ = ((CuspLoop.time i u : ℝ) : UnitAddCircle) := by
          rw [flat_shortLoop]
          norm_num [CuspLoop.time]
  · calc G (1, s) = (torusHomeo (torusHomeo.symm (φ (Circle.exp (2 * Real.pi * s))))).2 :=
          congrArg (fun y => (torusHomeo y).2) (Subtype.ext (H.apply_one _))
      _ = _ := by rw [Homeomorph.apply_symm_apply, hφ]

/-- Non-example: the short loop represents no longitude, and not the meridian run backwards. -/
theorem not_represents_longitudeCurve :
    ¬shortLoop.Represents longitudeCurve ∧ ¬shortLoop.Represents meridianBack := by
  constructor <;> intro h
  · exact zero_ne_one (eq_one_of_represents (n := 0) (c := 1 / 2) (fun s => by simp) h)
  · refine absurd (eq_one_of_represents (n := -1) (c := 0) (fun s => ?_) h) (by decide)
    show -(AddCircle.homeomorphCircle one_ne_zero).symm _ = _
    rw [homeomorphCircle_symm_exp, ← AddCircle.coe_neg]
    simp

/-- Non-example: a simple curve run backwards need not be represented. -/
theorem exists_not_represents_symm :
    ∃ (x : GluedSpace figureEightSide figureEightPerm fun _ _ => True) (γ : Path x x),
      shortLoop.IsSimpleRealization γ ∧ ¬shortLoop.Represents γ.symm.circleMap := by
  refine ⟨_, meridianPath, isSimpleRealization_meridianPath, fun h =>
    not_represents_longitudeCurve.2 ?_⟩
  convert h
  ext θ
  obtain ⟨s, rfl⟩ := Path.exists_exp_eq θ
  rw [Path.circleMap_exp]
  refine congrArg (fun w => (torusHomeo.symm w).1) (Prod.ext rfl ?_)
  show -(AddCircle.homeomorphCircle one_ne_zero).symm _ =
    (AddCircle.homeomorphCircle one_ne_zero).symm (Circle.exp (2 * Real.pi * unitInterval.symm s))
  rw [homeomorphCircle_symm_exp, homeomorphCircle_symm_exp, unitInterval.coe_symm_eq,
    AddCircle.coe_sub, AddCircle.coe_period, zero_sub]

/-- Property: a full turn around a vertex of the cusp triangulation, put before the short loop,
leaves its curve freely homotopic to the meridian on the cusp torus, but no flattening along the
short loop is one along the new loop. -/
theorem exists_homotopicWith_curledLoop :
    (∃ (x : GluedSpace figureEightSide figureEightPerm fun _ _ => True) (γ : Path x x),
      curledLoop.IsRealization γ ∧ γ.circleMap.HomotopicWith meridianCurve
        fun l => ∀ θ, ∃ h, l θ ∈ figureEight.cuspTorus h) ∧
      ∀ f, figureEight.IsCombinatorialFlattening shortLoop f →
        ¬figureEight.IsCombinatorialFlattening curledLoop f := by
  refine ⟨?_, fun _ => not_isCombinatorialFlattening_curledLoop⟩
  obtain ⟨x, γ, H, hγ, h0, h1⟩ := exists_homotopy_curledLoop
  refine ⟨x, γ, hγ, ⟨⟨⟨⟨fun p => (torusHomeo.symm (H p)).1, by fun_prop⟩, fun θ => ?_,
    fun θ => ?_⟩, fun t θ => ⟨figureEight.cuspAt false 0, ?_⟩⟩⟩⟩
  · obtain ⟨s, rfl⟩ := Path.exists_exp_eq θ
    exact (h0 s).trans (γ.circleMap_exp s).symm
  · obtain ⟨s, rfl⟩ := Path.exists_exp_eq θ
    exact congrArg (fun w => (torusHomeo.symm w).1)
      ((h1 s).trans (Prod.ext rfl (homeomorphCircle_symm_exp s).symm))
  · rw [cuspTorus_figureEight]
    exact (torusHomeo.symm (H (t, θ))).2

/-- Non-example: the loop with the turn too many has to cross itself and represents no curve. -/
theorem not_represents_curledLoop :
    ∀ μ : C(Circle, GluedSpace figureEightSide figureEightPerm fun _ _ => True),
      ¬curledLoop.Represents μ :=
  fun _ ⟨_, γ, _, h, _⟩ => not_isSimpleRealization_curledLoop γ h

/-- Non-example: on an oriented triangulation a loop run through twice represents no curve. -/
theorem not_represents_twice (hT : T.IsOrientedIdeal) (L : T.CuspLoop) (μ : C(Circle, M)) :
    ¬L.twice.Represents μ := fun ⟨_, γ, _, h, _⟩ =>
  CuspLoop.not_isSimpleRealization_twice
    (fun i => decide (Equiv.Perm.sign (L.step i).2 = 1)) (fun i => by
      rw [CuspLoop.corner_succ_iff hT, decide_eq_decide]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (L.step (i + 1)).2) with h1 | h1 <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign (L.step i).2) with h2 | h2 <;>
        simp [h1, h2]) γ h

/-- The loop that turns once around the corner where a cusp triangle of `SphereCusp.gluing` is
folded, at the end of the edge of valence one. -/
@[reducible] def foldLoop : SphereCusp.gluing.CuspLoop where
  n := 0
  step _ := ((), ofValues ![2, 3, 0, 1] ![2, 3, 0, 1] (by decide) (by decide))
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- Non-example: around the corner of a folded cusp triangle the loop that turns once represents a
curve, and the one with another full turn represents none. -/
theorem not_represents_twice_foldLoop :
    (∃ μ, foldLoop.Represents μ) ∧ ∀ μ, ¬foldLoop.twice.Represents μ :=
  ⟨exists_represents foldLoop fun i j _ => Subsingleton.elim (α := Fin 1) i j,
    not_represents_twice ⟨fun _ _ => trivial, by decide +kernel⟩ foldLoop⟩

/-- Property: a loop that represents a curve is simple in the sense of normal curves too. -/
theorem isSimpleLoop_of_represents (hT : T.IsOrientedIdeal) {L : T.CuspLoop} {μ : C(Circle, M)}
    (hL : L.Represents μ) : SpineCalculus.IsSimpleLoop L :=
  let ⟨_, _, _, h, _⟩ := hL
  ComparisonTheorems.PeripheralEquation.isSimpleLoop_of_isSimpleRealization hT h

/-- Property: an essential curve has one flattening equation, whichever loop represents it. -/
theorem isCombinatorialFlattening_iff_of_represents (hT : T.IsTorusCusped) {L L' : T.CuspLoop}
    {μ : C(Circle, M)} (hL : L.Represents μ) (hL' : L'.Represents μ)
    (hμ : ∀ b, ¬μ.HomotopicWith (.const Circle b) fun l => ∀ θ, ∃ h, l θ ∈ T.cuspTorus h)
    (f : T.Tet → Fin 3 → ℤ) :
    T.IsCombinatorialFlattening L f ↔ T.IsCombinatorialFlattening L' f :=
  ComparisonTheorems.PeripheralEquation.isCombinatorialFlattening_iff_of_represents hT hL hL' hμ f

/-- Example: all loops that represent the meridian have the flattenings of the short loop. -/
theorem isCombinatorialFlattening_iff_shortLoop {L : figureEight.CuspLoop}
    (hL : L.Represents meridianCurve) (f : Bool → Fin 3 → ℤ) :
    figureEight.IsCombinatorialFlattening L f ↔
      figureEight.IsCombinatorialFlattening shortLoop f := by
  refine isCombinatorialFlattening_iff_of_represents
    IndexExamples.MoveWitness.isTorusCusped_figureEight hL represents_meridianCurve.2
    (fun b h => ?_) f
  have hb := represents_of_homotopicWith shortLoop represents_meridianCurve.2 h
  have hm : b ∈ figureEight.truncationSurface :=
    cuspTorus_figureEight _ ▸ mem_cuspTorus_of_represents shortLoop hb 1
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (torusHomeo ⟨b, hm⟩).2
  refine zero_ne_one (eq_one_of_represents (φ := .const _ (torusHomeo ⟨b, hm⟩)) (n := 0) (c := c)
    (fun s => by simpa using hc.symm) ?_)
  convert hb
  ext θ
  simp [curveOn]

end TuraevViro.GluedTetrahedra.ShapeHolonomySanity

end
