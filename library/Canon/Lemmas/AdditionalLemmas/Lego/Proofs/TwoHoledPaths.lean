/-
Three classes of paths decide about a homeomorphism of a torus with two holes.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.PantsHalves
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TwoHoledCharts
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.FundamentalGroup.ClosedPieces
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Proofs.FillStep

/-!
# Classes of paths in a torus with two holes

A torus with two holes is the union of two pairs of pants, glued along the holes by the mirror.  Let
a homeomorphism fix the boundary.  It keeps all classes of paths between boundary points as soon as
it keeps three of them: the two paths from one pair of pants through its right hole to the other
one, and a loop around one hole.

The real axis cuts the torus into four hexagons, each with a part of the boundary.  A point where
two hexagons meet is reached from the boundary along either of them, and these two ways together
are a path between boundary points.  The homeomorphism keeps its class: for one point of each common
side this follows from the three classes, and along the side nothing changes.  So it keeps all
classes, as each path can be cut into pieces inside the hexagons.

## Main definitions

* `AdditionalLemmas.Lego.IsKept`: a class of paths which a map keeps.
* `AdditionalLemmas.Lego.IsDouble`: two pairs of pants, glued along the holes.

## Main results

* `AdditionalLemmas.Lego.IsDouble.isKept`
* `AdditionalLemmas.Lego.IsGluing.keepsPaths`: the torus with two holes.
-/

open Metric Set Surface Surface.Planar StableMappingClass
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → classOf
open Path.Homotopic.Quotient (mk_trans mk_symm mk_refl trans_assoc trans_symm symm_trans_eq
  symm_symm_eq trans_symm_trans symm_trans_trans refl_trans trans_refl)
open BordismPresentation.Markings (mem_region subset_region)
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas.Lego

open PantsPaths hiding mem_closedPants

variable {S : Type*} [TopologicalSpace S] {h : C(S, S)} {F : Bool → C(closedPants, S)}
  {i j k : Bool} {s r t : ℤˣ} {a b x y : S}

/-! ### Classes that are kept -/

/-- The map keeps a class of paths between points that it fixes. -/
def IsKept (h : C(S, S)) (P : Quotient x y) : Prop :=
  ∃ (hx : h x = x) (hy : h y = y), mapClass h hx hy P = P

/-- Composites are kept. -/
theorem IsKept.trans {z : S} {P : Quotient x y} {Q : Quotient y z} (hP : IsKept h P)
    (hQ : IsKept h Q) : IsKept h (P.trans Q) := by
  obtain ⟨hx, hy, hP⟩ := hP
  obtain ⟨_, hz, hQ⟩ := hQ
  exact ⟨hx, hz, by rw [mapClass_trans h hx hy hz, hP, hQ]⟩

/-- Reverses are kept. -/
theorem IsKept.symm {P : Quotient x y} (hP : IsKept h P) : IsKept h P.symm := by
  obtain ⟨hx, hy, hP⟩ := hP
  exact ⟨hy, hx, by rw [mapClass_symm h hx hy, hP]⟩

/-- The class of a path which is fixed pointwise is kept. -/
theorem isKept_mk {p : Path x y} (hp : ∀ t, h (p t) = p t) : IsKept h (classOf p) :=
  have hx : h x = x := by simpa using hp 0
  have hy : h y = y := by simpa using hp 1
  ⟨hx, hy, mapClass_eq_self h p hp hx hy⟩

/-! ### Ways from the boundary -/

/-- The class of a path from the outer circle of a pair of pants to a point, inside one half. -/
def IsWay (F : Bool → C(closedPants, S)) (i : Bool) (s : ℤˣ) (P : Quotient a x) : Prop :=
  ∃ (b z : closedPants) (hb : F i b = a) (hz : F i z = x) (γ : Path b z), ‖(b : ℂ)‖ = 2 ∧
    (∀ t, (γ t : ℂ) ∈ half s) ∧ mapClass (F i) hb hz (classOf γ) = P

/-- The ways to a point inside two halves together are classes that are kept. -/
def Meets (h : C(S, S)) (F : Bool → C(closedPants, S)) (i : Bool) (s : ℤˣ) (j : Bool) (r : ℤˣ)
    (x : S) : Prop :=
  ∀ ⦃a b : S⦄ (P : Quotient a x) (Q : Quotient b x), IsWay F i s P → IsWay F j r Q →
    IsKept h (P.trans Q.symm)

/-- Each point of a half is reached. -/
theorem exists_isWay {z : closedPants} (hz : (z : ℂ) ∈ half s) (e : F i z = x) :
    ∃ (a : S) (P : Quotient a x), IsWay F i s P := by
  have h0 : ((0 : ℝ)) ^ 2 ≤ 4 := by norm_num
  obtain ⟨γ, hγ⟩ :=
    exists_path_half (p := ⟨outerAt s 0, (outerAt_mem_half h0).1⟩) (outerAt_mem_half h0) hz
  exact ⟨_, _, _, _, rfl, e, γ, norm_outerAt h0, hγ, rfl⟩

/-- The reverse of a path to the outer circle is a way. -/
theorem isWay_symm {b z : closedPants} (hb : ‖(b : ℂ)‖ = 2) (hz : F i z = x) {γ : Path z b}
    (hγ : ∀ t, (γ t : ℂ) ∈ half s) : IsWay F i s (mapClass (F i) hz rfl (classOf γ)).symm :=
  ⟨b, z, rfl, hz, γ.symm, hb, fun t => hγ _, by rw [mk_symm, mapClass_symm _ hz rfl]⟩

/-- Symmetry. -/
theorem Meets.symm (hx : Meets h F i s j r x) : Meets h F j r i s x := fun _ _ P Q hP hQ => by
  have := (hx Q P hQ hP).symm
  rwa [symm_trans_eq, symm_symm_eq] at this

/-- A third half through the point. -/
theorem Meets.trans {z : closedPants} (hz : (z : ℂ) ∈ half t) (e : F k z = x)
    (h₁ : Meets h F i s k t x) (h₂ : Meets h F k t j r x) : Meets h F i s j r x :=
  fun _ _ P Q hP hQ => by
    obtain ⟨c, R, hR⟩ := exists_isWay (F := F) hz e
    have := (h₁ P R hP hR).trans (h₂ R Q hR hQ)
    simpa only [trans_assoc, symm_trans_trans] using this

/-! ### Two pairs of pants -/

/-- The mirror of the pair of pants. -/
def mirrorMap : C(closedPants, closedPants) :=
  ⟨fun z => ⟨mirror z, by
    obtain ⟨h0, h1, h2⟩ := PantsPaths.mem_closedPants.1 z.2
    obtain ⟨h3, h4⟩ := norm_mirror z
    exact PantsPaths.mem_closedPants.2 ⟨by simpa [mirror], by rwa [h4], by rwa [h3]⟩⟩, by
    unfold mirror
    fun_prop⟩

/-- The mirror keeps the height. -/
theorem mirrorMap_im (z : closedPants) : (mirrorMap z : ℂ).im = (z : ℂ).im := by
  simp [mirrorMap, mirror]

/-- The mirror keeps the halves. -/
theorem mirrorMap_mem_half {z : closedPants} (hz : (z : ℂ) ∈ half s) :
    (mirrorMap z : ℂ) ∈ half s :=
  ⟨(mirrorMap z).2, by rw [mirrorMap_im]; exact hz.2⟩

/-- Two pairs of pants cover the space, and they are glued along the holes by the mirror. -/
structure IsDouble (F : Bool → C(closedPants, S)) : Prop where
  exists_eq : ∀ x, ∃ i z, F i z = x
  apply_eq_iff : ∀ {i j} {z w : closedPants},
    F i z = F j w ↔ (i = j ∧ z = w) ∨ j = (!i) ∧ IsHole z ∧ w = mirrorMap z

/-- A path in three parts. -/
theorem mk_eq_subpaths {X : Type*} [TopologicalSpace X] {x y : X} (L : Path x y)
    (a b : unitInterval) : classOf L = (classOf ((L.subpath 0 a).cast L.source.symm rfl)).trans
      ((classOf (L.subpath a b)).trans (classOf ((L.subpath b 1).cast rfl L.target.symm))) := by
  have h : ((L.subpath 0 a).trans ((L.subpath a b).trans (L.subpath b 1))).Homotopic
      (L.cast L.source L.target) := by
    rw [← L.subpath_zero_one]
    exact ((Path.Homotopic.refl _).hcomp ⟨Path.Homotopy.subpathTransSubpath L a b 1⟩).trans
      ⟨Path.Homotopy.subpathTransSubpath L 0 a 1⟩
  exact Path.Homotopic.Quotient.eq.2 (h.symm.pathCast L.source.symm L.target.symm)

/-- A part of a path stays where the path does. -/
theorem subpath_mem {X : Type*} [TopologicalSpace X] {x y : X} (L : Path x y) {a b : unitInterval}
    (hab : a ≤ b) {A : Set X} (h : ∀ t ∈ Icc a b, L t ∈ A) (t : unitInterval) :
    L.subpath a b t ∈ A := by
  obtain ⟨u, hu, e⟩ := L.range_subpath_of_le a b hab ▸ mem_range_self t
  exact e ▸ h u hu

namespace IsDouble

variable (hF : IsDouble F)
include hF

/-- Each pair of pants is embedded. -/
theorem injective (i : Bool) : Function.Injective (F i) := fun z w hzw => by
  rcases hF.apply_eq_iff.1 hzw with h | h
  · exact h.2
  · cases i <;> simp at h

/-- The holes are glued. -/
theorem apply_mirrorMap {z : closedPants} (hz : IsHole z) : F (!i) (mirrorMap z) = F i z :=
  (hF.apply_eq_iff.2 (.inr ⟨rfl, hz, rfl⟩)).symm

/-- A way may be continued. -/
theorem isWay_trans {P : Quotient a x} (hP : IsWay F i s P) {z w : closedPants} (hz : F i z = x)
    (hw : F i w = y) {γ : Path z w} (hγ : ∀ t, (γ t : ℂ) ∈ half s) :
    IsWay F i s (P.trans (mapClass (F i) hz hw (classOf γ))) := by
  obtain ⟨b, z', hb, hz', δ, hb2, hδ, rfl⟩ := hP
  obtain rfl := hF.injective i (hz'.trans hz.symm)
  refine ⟨b, w, hb, hw, δ.trans γ, hb2, forall_trans_mem hδ hγ, ?_⟩
  rw [mk_trans]
  exact mapClass_trans _ hb hz' hw _ _

/-- Points which are joined inside both halves. -/
theorem meets_of_path {z z' w w' : closedPants} (γ : Path z z') (δ : Path w w')
    (hγ : ∀ t, (γ t : ℂ) ∈ half s) (hδ : ∀ t, (δ t : ℂ) ∈ half r)
    (e : ∀ t, F i (γ t) = F j (δ t)) (hx : Meets h F i s j r (F i z)) :
    Meets h F i s j r (F i z') := fun _ _ P Q hP hQ => by
  have ez : F j w = F i z := by simpa using (e 0).symm
  have ez' : F j w' = F i z' := by simpa using (e 1).symm
  have he : mapClass (F i) rfl rfl (classOf γ.symm) = mapClass (F j) ez' ez (classOf δ.symm) :=
    congrArg classOf (Path.ext (funext fun t => e _))
  have := hx _ _ (hF.isWay_trans hP rfl rfl (γ := γ.symm) fun t => hγ _)
    (hF.isWay_trans hQ ez' ez (γ := δ.symm) fun t => hδ _)
  rwa [← he, symm_trans_eq, trans_assoc, trans_symm_trans] at this

variable (hb : ∀ i, ∀ z : closedPants, ‖(z : ℂ)‖ = 2 → h (F i z) = F i z)
include hb

/-- Two ways inside one half. -/
theorem meets_self : Meets h F i s i s x := fun _ _ _ _ hP hQ => by
  obtain ⟨b, z, rfl, hz, δ, hb2, hδ, rfl⟩ := hP
  obtain ⟨b', z', rfl, hz', δ', hb2', hδ', rfl⟩ := hQ
  obtain rfl := hF.injective i (hz'.trans hz.symm)
  obtain ⟨ρ, hρ⟩ := exists_path_outer (by simpa using hδ 0) hb2 (by simpa using hδ' 0) hb2'
  have e : classOf δ = (classOf ρ).trans (classOf δ') := Path.Homotopic.Quotient.eq.2
    (homotopic_of_mem_half hδ (forall_trans_mem (fun t => (hρ t).1) hδ'))
  rw [e, mapClass_trans _ rfl rfl hz, trans_assoc, trans_symm, trans_refl]
  exact isKept_mk (p := ρ.map (F i).continuous) fun t => hb _ _ (hρ t).2

/-- One pair of ways decides. -/
theorem meets_of_isKept {P : Quotient a x} {Q : Quotient b x} (hP : IsWay F i s P)
    (hQ : IsWay F j r Q) (hPQ : IsKept h (P.trans Q.symm)) : Meets h F i s j r x :=
  fun _ _ P' Q' hP' hQ' => by
    have := ((hF.meets_self hb _ _ hP' hP).trans hPQ).trans (hF.meets_self hb _ _ hQ hQ')
    simpa only [trans_assoc, symm_trans_trans] using this

/-- The parts of the real axis that end on the outer circle. -/
theorem meets_axis {z : closedPants} (hz : (z : ℂ).im = 0) (h1 : 1 ≤ |(z : ℂ).re|) :
    Meets h F i s i r (F i z) := by
  obtain ⟨h2, h3, h4⟩ := ofReal_mem_closedPants.1
    ((Complex.ext rfl hz : (z : ℂ) = (z : ℂ).re) ▸ z.2)
  obtain ⟨c, hc, hcz⟩ : ∃ c : ℝ, |c| = 2 ∧ ∀ x ∈ uIcc c (z : ℂ).re, (x : ℂ) ∈ closedPants := by
    rcases le_total 0 (z : ℂ).re with h0 | h0
    · rw [abs_of_nonneg h0] at h1 h2
      rw [abs_of_nonneg (sub_nonneg.2 h1)] at h4
      refine ⟨2, abs_two, fun x hx => ?_⟩
      rw [uIcc_of_ge h2] at hx
      rw [ofReal_mem_closedPants, abs_of_nonneg (by linarith [hx.1]),
        abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith [hx.1])]
      exact ⟨hx.2, by linarith [hx.1], by linarith [hx.1]⟩
    · rw [abs_of_nonpos h0] at h1 h2
      rw [abs_of_nonpos (by linarith)] at h3
      refine ⟨-2, by norm_num, fun x hx => ?_⟩
      rw [uIcc_of_le (by linarith)] at hx
      rw [ofReal_mem_closedPants, abs_of_nonpos (by linarith [hx.2]),
        abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith [hx.2])]
      exact ⟨by linarith [hx.1], by linarith [hx.2], by linarith [hx.2]⟩
  have hcK := hcz c left_mem_uIcc
  have h0 {s} : (c : ℂ) ∈ half s := mem_half_of_im_eq_zero hcK (Complex.ofReal_im c)
  have hc2 : ‖(c : ℂ)‖ = 2 := by rwa [Complex.norm_real]
  have hw {s} : IsWay F i s (classOf (Path.refl (F i ⟨c, hcK⟩))) :=
    ⟨⟨c, hcK⟩, _, rfl, rfl, Path.refl _, hc2, fun _ => h0, rfl⟩
  obtain ⟨γ, hγ⟩ := exists_path_axis (z := ⟨c, hcK⟩) (w := z) (Complex.ofReal_im c) hz hcz
  refine hF.meets_of_path γ γ (fun t => hγ t s) (fun t => hγ t r) (fun t => rfl)
    (hF.meets_of_isKept hb hw hw ?_)
  rw [trans_symm]
  exact isKept_mk (p := Path.refl _) fun _ => hb i _ hc2

/-- The part of the real axis between the holes. -/
theorem meets_middle (hv : IsKept h (rightTail (F i))) {z : closedPants} (hz : (z : ℂ).im = 0)
    (h1 : |(z : ℂ).re| ≤ 1) : Meets h F i 1 i (-1) (F i z) := by
  have hπ := Real.pi_pos
  -- the three parts of the circle of the right hole
  let a : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let b : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  have hlow (t : unitInterval) (h : 0 ≤ Real.cos (2 * Real.pi * t)) :
      (rightLoop t : ℂ) ∈ half (-1) := by
    refine ⟨(rightLoop t).2, ?_⟩
    rw [(rightLoop_re_im t).2]
    push_cast
    linarith
  have hup (t : unitInterval) (h : Real.cos (2 * Real.pi * t) ≤ 0) :
      (rightLoop t : ℂ) ∈ half 1 := by
    refine ⟨(rightLoop t).2, ?_⟩
    rw [(rightLoop_re_im t).2]
    push_cast
    linarith
  have hp (t) : (rightLoop.subpath 0 a t : ℂ) ∈ half (-1) :=
    subpath_mem _ (A := {z : closedPants | (z : ℂ) ∈ half (-1)}) a.2.1 (fun t ht => hlow t
      (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [t.2.1]) (by
        have : (t : ℝ) ≤ 1 / 4 := ht.2
        nlinarith))) t
  have hq (t) : (rightLoop.subpath a b t : ℂ) ∈ half 1 :=
    subpath_mem _ (A := {z : closedPants | (z : ℂ) ∈ half 1}) (Subtype.mk_le_mk.2 (by norm_num))
      (fun t ht => hup t (Real.cos_nonpos_of_pi_div_two_le_of_le (by
        have : 1 / 4 ≤ (t : ℝ) := ht.1
        nlinarith) (by
        have : (t : ℝ) ≤ 3 / 4 := ht.2
        nlinarith))) t
  have hr (t) : (rightLoop.subpath b 1 t : ℂ) ∈ half (-1) :=
    subpath_mem _ (A := {z : closedPants | (z : ℂ) ∈ half (-1)}) b.2.2 (fun t ht => hlow t (by
      rw [← Real.cos_sub_two_pi]
      refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by
        have : 3 / 4 ≤ (t : ℝ) := ht.1
        nlinarith) (by nlinarith [t.2.2]))) t
  let p : Path right (rightLoop a) := (rightLoop.subpath 0 a).cast rightLoop.source.symm rfl
  let r : Path (rightLoop b) right := (rightLoop.subpath b 1).cast rfl rightLoop.target.symm
  have e : classOf rightLoop =
      (classOf p).trans ((classOf (rightLoop.subpath a b)).trans (classOf r)) :=
    mk_eq_subpaths rightLoop a b
  -- its points on the axis
  obtain ⟨a1, a2⟩ := rightLoop_re_im a
  obtain ⟨b1, b2⟩ := rightLoop_re_im b
  rw [show 2 * Real.pi * a = Real.pi / 2 by simp only [a]; ring] at a1 a2
  rw [show 2 * Real.pi * b = Real.pi / 2 + Real.pi by simp only [b]; ring] at b1 b2
  rw [Real.sin_pi_div_two] at a1
  rw [Real.cos_pi_div_two, zero_div, neg_zero] at a2
  rw [Real.sin_add_pi, Real.sin_pi_div_two] at b1
  rw [Real.cos_add_pi, Real.cos_pi_div_two, neg_zero, zero_div, neg_zero] at b2
  have hR := isWay_symm (F := F) (i := i) norm_outer rfl fun t => (outerSeams_mem_half t).2
  obtain ⟨c, R, hc⟩ := exists_isWay (F := F) (i := i) (s := 1)
    (mem_half_of_im_eq_zero (rightLoop a).2 a2) rfl
  have hk := (hF.meets_axis hb a2 (by rw [a1]; norm_num) _ _
    (hF.isWay_trans hR rfl rfl (γ := p) hp) hc).symm.trans hv
  obtain ⟨γ, hγ⟩ := exists_path_middle b2 (by rw [b1]; norm_num) hz h1
  refine hF.meets_of_path γ γ (fun t => hγ t _) (fun t => hγ t _) (fun t => rfl)
    (hF.meets_of_isKept hb (hF.isWay_trans hc rfl rfl hq)
      (hF.isWay_trans hR rfl rfl (γ := r.symm) fun t => hr _) ?_)
  convert hk using 1
  rw [rightTail, e, mk_symm, mapClass_trans _ rfl rfl rfl, mapClass_trans _ rfl rfl rfl,
    mapClass_trans _ rfl rfl rfl, mapClass_trans _ rfl rfl rfl, mapClass_symm _ rfl rfl,
    mapClass_symm _ rfl rfl]
  simp only [symm_trans_eq, symm_symm_eq, trans_assoc, trans_symm_trans, symm_trans_trans]

variable (e : ∀ i, F i right = F (!i) left) (hc : ∀ i, IsKept h (crossing (F i) (F !i) (e i)))
include hc

/-- The halves of the right hole. -/
theorem meets_right {z : closedPants} (hz : (z : ℂ) ∈ half s) (hz1 : ‖(z : ℂ) - 1‖ = 1 / 2) :
    Meets h F i s (!i) s (F i z) := by
  have hmove {s} {z w : closedPants} (hz : (z : ℂ) ∈ half s) (hz1 : ‖(z : ℂ) - 1‖ = 1 / 2)
      (hw : (w : ℂ) ∈ half s) (hw1 : ‖(w : ℂ) - 1‖ = 1 / 2) (h0 : Meets h F i s (!i) s (F i z)) :
      Meets h F i s (!i) s (F i w) := by
    obtain ⟨γ, hγ⟩ := exists_path_hole hz hz1 hw hw1
    exact hF.meets_of_path γ (γ.map mirrorMap.continuous) (fun t => (hγ t).1)
      (fun t => mirrorMap_mem_half (hγ t).1) (fun t => (hF.apply_mirrorMap (.inl (hγ t).2)).symm) h0
  have hlow {z : closedPants} (hz : (z : ℂ) ∈ half (-1)) (hz1 : ‖(z : ℂ) - 1‖ = 1 / 2) :
      Meets h F i (-1) (!i) (-1) (F i z) := by
    have h0 := hF.meets_of_isKept (x := F (!i) left) hb
      (isWay_symm norm_outer (e i) fun t => (outerSeams_mem_half t).2)
      (isWay_symm norm_outer rfl fun t => (outerSeams_mem_half t).1) (by
        rw [symm_symm_eq]
        exact hc i)
    rw [← e i] at h0
    exact hmove ⟨right.2, by simp [coe_right]⟩ norm_right hz hz1 h0
  rcases Int.units_eq_one_or s with rfl | rfl
  swap
  · exact hlow hz hz1
  -- the point farthest from the other hole
  have hn : ‖((3 / 2 : ℝ) : ℂ) - 1‖ = 1 / 2 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
    norm_num
  have hm : ((3 / 2 : ℝ) : ℂ) ∈ closedPants := mem_of_near (.inl rfl) hn.ge (by rw [hn]; norm_num)
  let c : closedPants := ⟨_, hm⟩
  have hi : (c : ℂ).im = 0 := Complex.ofReal_im _
  have hs {s} : (c : ℂ) ∈ half s := mem_half_of_im_eq_zero hm hi
  have hmc := hF.apply_mirrorMap (i := i) (z := c) (.inl hn)
  have h3 : Meets h F (!i) (-1) (!i) 1 (F (!i) (mirrorMap c)) :=
    hF.meets_axis hb (by rw [mirrorMap_im, hi]) (by
      rw [show (mirrorMap c : ℂ).re = -(3 / 2) by simp [mirrorMap, mirror, c, map_ofNat]]
      norm_num)
  rw [hmc] at h3
  refine hmove hs hn hz hz1 (Meets.trans (t := -1) hs rfl (hF.meets_axis hb hi (by
    rw [show (c : ℂ).re = 3 / 2 from Complex.ofReal_re _]
    norm_num)) ((hlow hs hn).trans (mirrorMap_mem_half hs) hmc h3))

variable (hv : IsKept h (rightTail (F true)))
include hv

/-- All parts of the real axis. -/
theorem meets_of_im_eq_zero {z : closedPants} (hz : (z : ℂ).im = 0) :
    Meets h F i s i r (F i z) := by
  rcases le_total 1 |(z : ℂ).re| with h1 | h1
  · exact hF.meets_axis hb hz h1
  have hm : Meets h F i 1 i (-1) (F i z) := by
    cases i
    swap
    · exact hF.meets_middle hb hv hz h1
    -- around the point of the right hole nearest to the other one
    have hn : ‖((1 / 2 : ℝ) : ℂ) - 1‖ = 1 / 2 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
      norm_num
    have hm : ((1 / 2 : ℝ) : ℂ) ∈ closedPants :=
      mem_of_near (.inl rfl) hn.ge (by rw [hn]; norm_num)
    let c : closedPants := ⟨_, hm⟩
    have hi : (c : ℂ).im = 0 := Complex.ofReal_im _
    have hs {s} : (c : ℂ) ∈ half s := mem_half_of_im_eq_zero hm hi
    have hmc : F true (mirrorMap c) = F false c := hF.apply_mirrorMap (i := false) (.inl hn)
    have h2 : Meets h F true 1 true (-1) (F true (mirrorMap c)) :=
      hF.meets_middle hb hv (by rw [mirrorMap_im, hi]) (by
        rw [show (mirrorMap c : ℂ).re = -(1 / 2) by simp [mirrorMap, mirror, c, map_ofNat]]
        norm_num)
    rw [hmc] at h2
    obtain ⟨γ, hγ⟩ := exists_path_middle hi (by
      rw [show (c : ℂ).re = 1 / 2 from Complex.ofReal_re _]
      norm_num) hz h1
    exact hF.meets_of_path γ γ (fun t => hγ t _) (fun t => hγ t _) (fun t => rfl)
      ((hF.meets_right hb e hc hs hn).trans (mirrorMap_mem_half hs) hmc
        (h2.trans (mirrorMap_mem_half hs) hmc (hF.meets_right hb e hc hs hn).symm))
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or r with rfl | rfl
  exacts [hF.meets_self hb, hm, hm.symm, hF.meets_self hb]

/-- All points where two halves meet. -/
theorem meets {z w : closedPants} (hz : (z : ℂ) ∈ half s) (hw : (w : ℂ) ∈ half r)
    (hzw : F i z = F j w) : Meets h F i s j r (F i z) := by
  have hsame {i s r} {z : closedPants} (hz : (z : ℂ) ∈ half s) (hz' : (z : ℂ) ∈ half r) :
      Meets h F i s i r (F i z) := by
    rcases eq_or_ne r s with rfl | hrs
    · exact hF.meets_self hb
    · exact hF.meets_of_im_eq_zero hb e hc hv (im_eq_zero hrs hz hz')
  have hright {i s r} {z : closedPants} (hz : (z : ℂ) ∈ half s) (hz' : (z : ℂ) ∈ half r)
      (hz1 : ‖(z : ℂ) - 1‖ = 1 / 2) : Meets h F i s (!i) r (F i z) :=
    (hsame hz hz').trans hz' rfl (hF.meets_right hb e hc hz' hz1)
  rcases hF.apply_eq_iff.1 hzw with ⟨rfl, rfl⟩ | ⟨rfl, hz1 | hz1, rfl⟩
  · exact hsame hz hw
  · refine hright hz ⟨z.2, ?_⟩ hz1
    have := hw.2
    rwa [mirrorMap_im] at this
  · have := (hright (i := !i) hw (mirrorMap_mem_half hz) ((norm_mirror z).1.trans hz1)).symm
    rwa [Bool.not_not, ← hzw] at this

/-- **Three classes decide.**  A map which fixes the outer circles of both pairs of pants keeps all
classes of paths between them if it keeps the three given ones. -/
theorem isKept [T2Space S] (hS : SemilocallySimplyConnected S) {z w : closedPants}
    (hz : ‖(z : ℂ)‖ = 2) (hw : ‖(w : ℂ)‖ = 2) (P : Quotient (F i z) (F j w)) : IsKept h P := by
  have : CompactSpace closedPants := by
    rw [closedPants, ← PantsModel.carrier_eq]
    exact PantsModel.pants.compactSpace rfl
  have hmeet {i j} {s r : ℤˣ} {a b x : S} {Q : Quotient a x} {R : Quotient b x}
      (hQ : IsWay F i s Q) (hR : IsWay F j r R) : IsKept h (Q.trans R.symm) := by
    obtain ⟨_, z, _, hz, γ, _, hγ, _⟩ := id hQ
    obtain ⟨_, w, _, hw, δ, _, hδ, _⟩ := id hR
    subst hz
    exact hF.meets hb e hc hv (by simpa using hγ 1) (by simpa using hδ 1) hw.symm Q R hQ hR
  have hway {i} {s : ℤˣ} {z : closedPants} (hz : (z : ℂ) ∈ half s) (h2 : ‖(z : ℂ)‖ = 2) :
      IsWay F i s (classOf (Path.refl (F i z))) :=
    ⟨z, z, rfl, rfl, Path.refl z, h2, fun _ => hz, rfl⟩
  have key := hS.pathClass_induction (ι := Bool × ℤˣ)
    (A := fun i => F i.1 '' {z | (z : ℂ) ∈ half i.2}) (fun i => ?_) (fun x => ?_)
    (fun i => locallyPathConnectedSpace_image_half _ _)
    (P := fun x y P => ∀ ⦃i s j r⦄ ⦃a b : S⦄ (Q : Quotient a x) (R : Quotient b y),
      IsWay F i s Q → IsWay F j r R → IsKept h (Q.trans (P.trans R.symm)))
    (fun x y z P P' hP hP' i s j r a b Q R hQ hR => ?_)
    (fun i x y γ hγ i' s' j r a b Q R hQ hR => ?_) P
  · obtain ⟨s, hs⟩ := exists_mem_half z.2
    obtain ⟨r, hr⟩ := exists_mem_half w.2
    have := key _ _ (hway hs hz) (hway hr hw)
    rwa [← mk_symm, Path.refl_symm, mk_refl, mk_refl, refl_trans, trans_refl] at this
  · refine (F i.1).continuous.isClosedMap _ ?_
    have : ({z : closedPants | (z : ℂ) ∈ half i.2} : Set closedPants) =
        {z : closedPants | 0 ≤ ((i.2 : ℤ) : ℝ) * (z : ℂ).im} := ext fun z => and_iff_right z.2
    rw [this]
    exact isClosed_le continuous_const (by fun_prop)
  · obtain ⟨i, z, rfl⟩ := hF.exists_eq x
    obtain ⟨s, hs⟩ := exists_mem_half z.2
    exact ⟨(i, s), z, hs, rfl⟩
  · obtain ⟨k, m, rfl⟩ := hF.exists_eq y
    obtain ⟨t, ht⟩ := exists_mem_half m.2
    obtain ⟨c, T, hT⟩ := exists_isWay (F := F) (i := k) ht rfl
    have := (hP Q T hQ hT).trans (hP' T R hT hR)
    simpa only [trans_assoc, symm_trans_trans] using this
  · -- a path inside one half comes from the pair of pants
    choose g hg hgF using hγ
    have hgc : Continuous g := ((F i.1).continuous.isClosedEmbedding
      (hF.injective i.1)).isEmbedding.isInducing.continuous_iff.2 (by
        simpa only [Function.comp_def, hgF] using γ.continuous)
    let δ : Path (g 0) (g 1) := ⟨⟨g, hgc⟩, rfl, rfl⟩
    have h0 : F i.1 (g 0) = x := (hgF 0).trans γ.source
    have h1 : F i.1 (g 1) = y := (hgF 1).trans γ.target
    have e : classOf γ = mapClass (F i.1) h0 h1 (classOf δ) :=
      congrArg classOf (Path.ext (funext fun t => (hgF t).symm))
    obtain ⟨c, T, hT⟩ := exists_isWay (F := F) (hg 0) h0
    have := (hmeet hQ hT).trans (hmeet (hF.isWay_trans hT h0 h1 (γ := δ) hg) hR)
    rw [e]
    simpa only [trans_assoc, symm_trans_trans] using this

end IsDouble

/-! ### The torus with two holes -/

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {X : ESurface (𝓡∂ 2) S} {D : Set (Set S)} {V : Set S} {f : Bool → ℂ → S}

/-- The charts as maps of the closed pair of pants. -/
theorem IsGluing.isDouble (hf : IsGluing X D V (!·) f) : IsDouble hf.map where
  exists_eq x := by
    obtain ⟨i, z, hz, h⟩ := hf.exists_eq x
    exact ⟨i, ⟨z, hz⟩, h⟩
  apply_eq_iff {i j z w} := by
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact hf.apply_eq_iff z.2 w.2

/-- **Paths in a torus with two holes.**  A homeomorphism which fixes the boundary keeps all classes
of paths between boundary points if it keeps the two paths from one pair of pants through its right
hole to the other one and the loop around one of these holes. -/
theorem IsGluing.keepsPaths (hf : IsGluing X D V (!·) f) {h : S ≃ₜ S}
    (hb : ∀ x ∈ (𝓡∂ 2).boundary S, h x = x)
    (hc : ∀ i, IsKept (h : C(S, S)) (crossing (hf.map i) (hf.map !i) (hf.isNext i).right_eq))
    (hv : IsKept (h : C(S, S)) (rightTail (hf.map true))) :
    StatementNotions.OpenModuli.KeepsPaths h := by
  have := X.t2Space
  have hout {x} (hx : x ∈ (𝓡∂ 2).boundary S) :
      ∃ i, ∃ z : closedPants, ‖(z : ℂ)‖ = 2 ∧ hf.map i z = x := by
    obtain ⟨i, z, hz, rfl⟩ := hf.exists_eq x
    refine ⟨i, ⟨z, hz⟩, ?_, rfl⟩
    rcases open_or_outer_or_hole hz with h | h | h
    · exact absurd hx (mem_region.1 (subset_region
        (hf.isPieceChart i).2.2.1 (mem_image_of_mem _ h))).1
    · exact h
    · exact absurd hx (hf.hole_notMem i z h)
  intro x hx y hy hx' hy' P
  obtain ⟨i, z, hz, rfl⟩ := hout hx
  obtain ⟨j, w, hw, rfl⟩ := hout hy
  obtain ⟨_, _, hP⟩ := hf.isDouble.isKept (h := (h : C(S, S)))
    (fun i z hz => hb _ (hf.outer_mem i z hz)) _ hc hv
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 2) S) hz hw P
  exact hP

end AdditionalLemmas.Lego
