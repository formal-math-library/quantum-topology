/-
The code of a diagram in which the two arcs of a defect are pushed across each other.
-/
import Canon.Lemmas.Diagram.BigonSigns
import Canon.Lemmas.Diagram.BigonSite
import Canon.Lemmas.Diagram.MarkedArcs
import Canon.Lemmas.Diagram.PresentsUnique
import Canon.Lemmas.Diagram.PushSite
import Canon.Lemmas.Diagram.Vogel.PushedCode

/-!
# The code of a pushed defect

Let an oriented code be marked on a plane diagram and let a second move push two strands across
each other, one inside the arc of one dart of a defect and the other inside the arc of the other
dart, from the sides of their common face.  Then the new diagram presents the code of the Vogel
move, with the pushed strand over or under.  The old darts keep their places, and the four new
passages lie on the two arcs in the order of the code.

## Main definitions

* `Diagram.PD.IsOnArc`: a parameter point lies strictly inside the arc of a dart of a marked code.

## Main results

* `Diagram.PD.IsMarking.exists_stretch`: an interval without crossings around an inner point of an
  arc lies inside the arc.
* `Diagram.PD.IsMarking.presents_push_of_addsBigon`: the new diagram presents the pushed code.
* `Diagram.PlaneDiagram.IsPushSite.presents_push`: so it does when the move is made along a push
  site, the upper strand being the one that is to pass over.
* `Diagram.PlaneDiagram.IsPushSite.exists_push`: such a move exists at every push site.
-/

open Set

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD}

/-- The point `(i, s)` of the parameter circles lies strictly inside the arc of the dart `d`: it is
reached from the leaving end of this arc before any dart is met. -/
def IsOnArc (o : P.Orientation) (comp : P.Dart → Fin k) (par : P.Dart → ℝ) (d : P.Dart) (i : Fin k)
    (s : ℝ) : Prop :=
  ∃ d', (d' = d ∨ d' = P.edge d) ∧ o.out d' = true ∧ ∃ θ > 0,
    SameParam i (comp d') s (par d' + θ) ∧
      ∀ φ ∈ Ioc 0 θ, ∀ e, ¬ SameParam (comp e) (comp d') (par e) (par d' + φ)

namespace IsMarking

variable {o : P.Orientation} {D D' : PlaneDiagram k} {comp : P.Dart → Fin k} {par : P.Dart → ℝ}
  {x e : P.Dart}

/-- An interval without crossings around an inner point of an arc lies inside the arc. -/
theorem exists_stretch (hm : P.IsMarking o D comp par) {d : P.Dart} {i : Fin k} {a b s : ℝ}
    (hd : IsOnArc o comp par d i s) (hs : s ∈ Ioo a b)
    (hfree : ∀ v ∈ Icc a b, D i v ∉ D.crossings) :
    ∃ d' δ w, (d' = d ∨ d' = P.edge d) ∧ o.out d' = true ∧
      SameParam (comp (P.edge d')) (comp d') (par (P.edge d')) (par d' + δ) ∧
      (∀ φ ∈ Ioo 0 δ, D (comp d') (par d' + φ) ∉ D.crossings) ∧
      ∀ v, SameParam i (comp d') v (par d' + (v + w)) ∧ (v ∈ Icc a b → v + w ∈ Ioo 0 δ) := by
  obtain ⟨d', hd', hout, θ, hθ, hsame, hfr⟩ := hd
  obtain ⟨δ, hδ, hend, hgap⟩ := hm.2.2.2.2.2.1 d' hout
  have hθδ : θ < δ := by
    by_contra hle
    exact hfr δ ⟨hδ, not_lt.1 hle⟩ _ hend
  have hmove : ∀ v, SameParam i (comp d') v (par d' + (v + (θ - s))) := by
    intro v
    have h := hsame.add_right (v - s)
    rwa [add_sub_cancel, show par d' + θ + (v - s) = par d' + (v + (θ - s)) by ring] at h
  refine ⟨d', δ, θ - s, hd', hout, hend, hgap, fun v => ⟨hmove v, fun hv => ?_⟩⟩
  have hlo : 0 < a + (θ - s) := by
    by_contra hle
    refine hfree (s - θ) ⟨by linarith [not_lt.1 hle], by linarith [hs.2]⟩ ?_
    rw [D.apply_eq_of_sameParam (hmove (s - θ)), show par d' + (s - θ + (θ - s)) = par d' by ring]
    exact hm.mem_crossings d'
  have hhi : b + (θ - s) < δ := by
    by_contra hle
    refine hfree (s - θ + δ) ⟨by linarith [hs.1], by linarith [not_lt.1 hle]⟩ ?_
    rw [D.apply_eq_of_sameParam (hmove (s - θ + δ)),
      show par d' + (s - θ + δ + (θ - s)) = par d' + δ by ring, ← D.apply_eq_of_sameParam hend]
    exact hm.mem_crossings _
  exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

/-- A point inside the arc of one dart is inside the arc of no other dart. -/
theorem eq_of_sameParam_free (hm : P.IsMarking o D comp par) {d d' : P.Dart} {δ δ' θ θ' : ℝ}
    (hd : o.out d = true) (hd' : o.out d' = true) (hθ : θ ∈ Ioo 0 δ) (hθ' : θ' ∈ Ioo 0 δ')
    (hfr : ∀ φ ∈ Ioo 0 δ, D (comp d) (par d + φ) ∉ D.crossings)
    (hfr' : ∀ φ ∈ Ioo 0 δ', D (comp d') (par d' + φ) ∉ D.crossings)
    (hs : SameParam (comp d) (comp d') (par d + θ) (par d' + θ')) : d = d' := by
  have hstart : SameParam (comp d) (comp d') (par d) (par d' + (θ' - θ)) := by
    have h := hs.add_right (-θ)
    rwa [add_neg_cancel_right, show par d' + θ' + -θ = par d' + (θ' - θ) by ring] at h
  rcases lt_trichotomy θ θ' with hlt | rfl | hgt
  · refine absurd ?_ (hfr' (θ' - θ) ⟨by linarith, by linarith [hθ'.2, hθ.1]⟩)
    rw [← D.apply_eq_of_sameParam hstart]
    exact hm.mem_crossings d
  · rw [sub_self, add_zero] at hstart
    exact hm.dart_ext hstart (hd.trans hd'.symm)
  · have h := hstart.symm.add_right (θ - θ')
    rw [show par d' + (θ' - θ) + (θ - θ') = par d' by ring] at h
    refine absurd ?_ (hfr (θ - θ') ⟨by linarith, by linarith [hθ'.1, hθ.2]⟩)
    rw [← D.apply_eq_of_sameParam h]
    exact hm.mem_crossings d'

variable (h : P.IsDefectPair o x e) (ov : Bool)

/-- The places of the darts of the pushed code: the old darts keep theirs, the strand of the arc of
`x` passes the new crossings at `A false` and `A true`, that of `e` at `B false` and `B true`. -/
def pushPlace (comp : P.Dart → Fin k) (par : P.Dart → ℝ) (A B : Bool → Fin k × ℝ) :
    (h.push ov).Dart → Fin k × ℝ :=
  h.extend ov (fun d => (comp d, par d))
    (fun i => if i = 1 ∨ i = 3 then B (o.out x) else A (!o.out x))
    fun i => if i = 1 ∨ i = 3 then A (o.out x) else B (!o.out x)

variable (A B : Bool → Fin k × ℝ)

/-- An old dart keeps its place. -/
@[simp] theorem pushPlace_old (d : P.Dart) :
    pushPlace h ov comp par A B (h.old ov d) = (comp d, par d) :=
  h.extend_old ov _ _ _ d

/-- The places at the near crossing. -/
@[simp] theorem pushPlace_near (i : ZMod 4) : pushPlace h ov comp par A B (h.near ov i) =
    if i = 1 ∨ i = 3 then B (o.out x) else A (!o.out x) :=
  h.extend_near ov _ _ _ i

/-- The places at the far crossing. -/
@[simp] theorem pushPlace_far (i : ZMod 4) : pushPlace h ov comp par A B (h.far ov i) =
    if i = 1 ∨ i = 3 then A (o.out x) else B (!o.out x) :=
  h.extend_far ov _ _ _ i

/-- A crossing of the pushed code is one of the two new ones or an old one. -/
theorem push_crossing_cases {C : (h.push ov).Crossing → Prop} (hN : C (h.near ov 0).1)
    (hF : C (h.far ov 0).1) (hO : ∀ c, C (h.old ov (c, 0)).1) (z : (h.push ov).Crossing) :
    C z := by
  rcases h.dart_cases ov (z, 0) with ⟨d, hd⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
  · rw [show z = (h.old ov d).1 from congrArg Prod.fst hd]
    exact hO d.1
  · rw [show z = (h.near ov i).1 from congrArg Prod.fst hi]
    exact hN
  · rw [show z = (h.far ov i).1 from congrArg Prod.fst hi]
    exact hF

variable {A B}

/-- The two darts of a strand have one place. -/
theorem pushPlace_opp (hm : P.IsMarking o D comp par) (z : (h.push ov).Dart) :
    pushPlace h ov comp par A B ((h.push ov).opp z) = pushPlace h ov comp par A B z := by
  have hpar : ∀ i : ZMod 4, (i + 2 = 1 ∨ i + 2 = 3) = (i = 1 ∨ i = 3) := fun i =>
    propext ((by decide : ∀ i : ZMod 4, (i + 2 = 1 ∨ i + 2 = 3) ↔ (i = 1 ∨ i = 3)) i)
  rcases h.dart_cases ov z with ⟨d, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · change pushPlace h ov comp par A B (h.old ov (P.opp d)) = _
    rw [pushPlace_old, pushPlace_old, hm.comp_opp, hm.par_opp]
  · change pushPlace h ov comp par A B (h.near ov (i + 2)) = _
    simp only [pushPlace_near, hpar]
  · change pushPlace h ov comp par A B (h.far ov (i + 2)) = _
    simp only [pushPlace_far, hpar]

/-- At every crossing of the pushed code the two strands meet, are over as the code says and
follow each other counterclockwise as the directions say. -/
theorem pushPlace_crossing (hm : P.IsMarking o D comp par)
    (hag : ∀ d, D' (comp d) (par d) = D (comp d) (par d) ∧
      deriv (D' (comp d)) (par d) = deriv (D (comp d)) (par d) ∧
      (D'.IsOver (comp d) (par d) ↔ D.IsOver (comp d) (par d)))
    (hmeet : ∀ b, D' (A b).1 (A b).2 = D' (B (!b)).1 (B (!b)).2)
    (hns : ∀ b, ¬ SameParam (A b).1 (B (!b)).1 (A b).2 (B (!b)).2)
    (hov : ∀ b, D'.IsOver (A b).1 (A b).2 ↔ ov = true)
    (hdet : ∀ b, 0 < planeDet (deriv (D' (A b).1) (A b).2) (deriv (D' (B (!b)).1) (B (!b)).2) ↔
      b = o.out x) (z : (h.push ov).Crossing) :
    let pos := pushPlace h ov comp par A B
    (D' (pos (z, 0)).1 (pos (z, 0)).2 = D' (pos (z, 1)).1 (pos (z, 1)).2 ∧
      ¬ SameParam (pos (z, 0)).1 (pos (z, 1)).1 (pos (z, 0)).2 (pos (z, 1)).2) ∧
    ((h.push ov).oddOver z = true ↔ D'.IsOver (pos (z, 1)).1 (pos (z, 1)).2) ∧
    ((h.pushOrientation ov).out (z, 0) = (h.pushOrientation ov).out (z, 1) ↔
      0 < planeDet (deriv (D' (pos (z, 0)).1) (pos (z, 0)).2)
        (deriv (D' (pos (z, 1)).1) (pos (z, 1)).2)) := by
  intro pos
  have hovB : ∀ b, D'.IsOver (B b).1 (B b).2 ↔ ov = false := fun b => by
    have h1 := D'.isOver_xor (hmeet (!b)) (hns (!b))
    rw [hov, Bool.not_not] at h1
    cases ov <;> simp_all
  have k0 : ¬ ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) := by decide
  revert z
  refine push_crossing_cases h ov ?_ ?_ fun c => ?_
  · have e1 := hmeet (!o.out x)
    have e2 := hns (!o.out x)
    have e3 := hdet (!o.out x)
    have n0 : pos (h.near ov 0) = A (!o.out x) := (pushPlace_near ..).trans (if_neg k0)
    have n1 : pos (h.near ov 1) = B (o.out x) := (pushPlace_near ..).trans (if_pos (Or.inl rfl))
    rw [Bool.not_not] at e1 e2 e3
    change (D' (pos (h.near ov 0)).1 (pos (h.near ov 0)).2 =
        D' (pos (h.near ov 1)).1 (pos (h.near ov 1)).2 ∧
      ¬ SameParam (pos (h.near ov 0)).1 (pos (h.near ov 1)).1 (pos (h.near ov 0)).2
        (pos (h.near ov 1)).2) ∧
      ((h.push ov).isOver (h.near ov 1) = true ↔
        D'.IsOver (pos (h.near ov 1)).1 (pos (h.near ov 1)).2) ∧
      ((h.pushOrientation ov).out (h.near ov 0) = (h.pushOrientation ov).out (h.near ov 1) ↔
        0 < planeDet (deriv (D' (pos (h.near ov 0)).1) (pos (h.near ov 0)).2)
          (deriv (D' (pos (h.near ov 1)).1) (pos (h.near ov 1)).2))
    rw [n0, n1, h.out_near, h.out_near, e3, hovB,
      show (h.push ov).isOver (h.near ov 1) = _ from insertBigon_isOver_last _ _ _ _ _ _ _]
    exact ⟨⟨e1, e2⟩, by cases ov <;> decide, by cases o.out x <;> decide⟩
  · have f0 : pos (h.far ov 0) = B (!o.out x) := (pushPlace_far ..).trans (if_neg k0)
    have f1 : pos (h.far ov 1) = A (o.out x) := (pushPlace_far ..).trans (if_pos (Or.inl rfl))
    change (D' (pos (h.far ov 0)).1 (pos (h.far ov 0)).2 =
        D' (pos (h.far ov 1)).1 (pos (h.far ov 1)).2 ∧
      ¬ SameParam (pos (h.far ov 0)).1 (pos (h.far ov 1)).1 (pos (h.far ov 0)).2
        (pos (h.far ov 1)).2) ∧
      ((h.push ov).isOver (h.far ov 1) = true ↔
        D'.IsOver (pos (h.far ov 1)).1 (pos (h.far ov 1)).2) ∧
      ((h.pushOrientation ov).out (h.far ov 0) = (h.pushOrientation ov).out (h.far ov 1) ↔
        0 < planeDet (deriv (D' (pos (h.far ov 0)).1) (pos (h.far ov 0)).2)
          (deriv (D' (pos (h.far ov 1)).1) (pos (h.far ov 1)).2))
    rw [f0, f1, h.out_far, h.out_far, hov,
      show (h.push ov).isOver (h.far ov 1) = _ from insertBigon_isOver_inner _ _ _ _ _ _ _,
      planeDet_swap (deriv (D' (A (o.out x)).1) (A (o.out x)).2)]
    have := (hdet (o.out x)).2 rfl
    exact ⟨⟨(hmeet _).symm, fun hs => hns _ hs.symm⟩, by cases ov <;> decide,
      iff_of_false (by cases o.out x <;> decide) (by linarith)⟩
  · change (D' (pos (h.old ov (c, 0))).1 (pos (h.old ov (c, 0))).2 =
        D' (pos (h.old ov (c, 1))).1 (pos (h.old ov (c, 1))).2 ∧
      ¬ SameParam (pos (h.old ov (c, 0))).1 (pos (h.old ov (c, 1))).1
        (pos (h.old ov (c, 0))).2 (pos (h.old ov (c, 1))).2) ∧
      ((h.push ov).isOver (h.old ov (c, 1)) = true ↔
        D'.IsOver (pos (h.old ov (c, 1))).1 (pos (h.old ov (c, 1))).2) ∧
      ((h.pushOrientation ov).out (h.old ov (c, 0)) =
          (h.pushOrientation ov).out (h.old ov (c, 1)) ↔
        0 < planeDet (deriv (D' (pos (h.old ov (c, 0))).1) (pos (h.old ov (c, 0))).2)
          (deriv (D' (pos (h.old ov (c, 1))).1) (pos (h.old ov (c, 1))).2))
    simp only [pos, pushPlace_old, h.out_old, (hag _).1, (hag _).2.1, (hag _).2.2,
      show (h.push ov).isOver (h.old ov (c, 1)) = P.isOver (c, 1) from
        insertBigon_isOver_liftDart _ _ _ _ _ _ _]
    exact ⟨hm.2.1 c, hm.isOver_iff (c, 1), hm.out_eq_iff c⟩

/-- The crossings of the pushed code are those of the new diagram. -/
theorem pushPlace_bijOn (hm : P.IsMarking o D comp par)
    (hag : ∀ d, D' (comp d) (par d) = D (comp d) (par d))
    (hcr : D'.crossings = insert (D' (A false).1 (A false).2)
      (insert (D' (A true).1 (A true).2) D.crossings))
    (hne : D' (A false).1 (A false).2 ≠ D' (A true).1 (A true).2)
    (hnot : ∀ b, D' (A b).1 (A b).2 ∉ D.crossings)
    (hmeet : ∀ b, D' (A b).1 (A b).2 = D' (B (!b)).1 (B (!b)).2) :
    BijOn (fun z => D' (pushPlace h ov comp par A B (z, 0)).1
      (pushPlace h ov comp par A B (z, 0)).2) univ D'.crossings := by
  set f : (h.push ov).Crossing → EuclideanSpace ℝ (Fin 2) := fun z =>
    D' (pushPlace h ov comp par A B (z, 0)).1 (pushPlace h ov comp par A B (z, 0)).2
  have k0 : ¬ ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) := by decide
  have fN : f (h.near ov 0).1 = D' (A (!o.out x)).1 (A (!o.out x)).2 := by
    change D' (pushPlace h ov comp par A B (h.near ov 0)).1
      (pushPlace h ov comp par A B (h.near ov 0)).2 = _
    rw [pushPlace_near, if_neg k0]
  have fF : f (h.far ov 0).1 = D' (A (o.out x)).1 (A (o.out x)).2 := by
    change D' (pushPlace h ov comp par A B (h.far ov 0)).1
      (pushPlace h ov comp par A B (h.far ov 0)).2 = _
    rw [pushPlace_far, if_neg k0]
    exact (hmeet _).symm
  have fO : ∀ c, f (h.old ov (c, 0)).1 = D (comp (c, 0)) (par (c, 0)) := fun c => by
    change D' (pushPlace h ov comp par A B (h.old ov (c, 0))).1
      (pushPlace h ov comp par A B (h.old ov (c, 0))).2 = _
    rw [pushPlace_old, hag]
  have hold : ∀ b c, D' (A b).1 (A b).2 ≠ D (comp (c, 0)) (par (c, 0)) := fun b c he =>
    hnot b (he ▸ hm.bijOn.mapsTo (mem_univ c))
  have hNF : D' (A (!o.out x)).1 (A (!o.out x)).2 ≠ D' (A (o.out x)).1 (A (o.out x)).2 := by
    cases o.out x
    exacts [hne.symm, hne]
  refine ⟨fun z _ => ?_, ?_, fun p hp => ?_⟩
  · rw [hcr]
    refine push_crossing_cases h ov (C := fun z => f z ∈ _) ?_ ?_ (fun c => ?_) z
    · rw [fN]; cases o.out x <;> simp
    · rw [fF]; cases o.out x <;> simp
    · rw [fO]; exact Or.inr (Or.inr (hm.bijOn.mapsTo (mem_univ c)))
  · intro z _ z' _
    refine push_crossing_cases h ov (C := fun z => ∀ z', f z = f z' → z = z')
      ?_ ?_ (fun c => ?_) z z'
    · refine push_crossing_cases h ov (fun _ => rfl) ?_ fun c => ?_
      · rw [fN, fF]; exact fun he => absurd he hNF
      · rw [fN, fO]; exact fun he => absurd he (hold _ c)
    · refine push_crossing_cases h ov ?_ (fun _ => rfl) fun c => ?_
      · rw [fN, fF]; exact fun he => absurd he.symm hNF
      · rw [fF, fO]; exact fun he => absurd he (hold _ c)
    · refine push_crossing_cases h ov ?_ ?_ fun c' => ?_
      · rw [fN, fO]; exact fun he => absurd he.symm (hold _ c)
      · rw [fF, fO]; exact fun he => absurd he.symm (hold _ c)
      · rw [fO, fO]
        intro he
        rw [hm.bijOn.injOn (mem_univ c) (mem_univ c') he]
  · rw [hcr] at hp
    rcases hp with rfl | rfl | hp
    · cases ho : o.out x
      · exact ⟨_, mem_univ _, fF.trans (by rw [ho])⟩
      · exact ⟨_, mem_univ _, fN.trans (by rw [ho]; rfl)⟩
    · cases ho : o.out x
      · exact ⟨_, mem_univ _, fN.trans (by rw [ho]; rfl)⟩
      · exact ⟨_, mem_univ _, fF.trans (by rw [ho])⟩
    · obtain ⟨c, -, hc⟩ := hm.bijOn.surjOn hp
      exact ⟨_, mem_univ _, (fO c).trans hc⟩

/-- An arc that passes two new crossings consists of three pieces without other crossings. -/
theorem exists_three_pieces (hm : P.IsMarking o D comp par) {P' : PD}
    {pos : P'.Dart → Fin k × ℝ} {d d₀ : P.Dart} {δ δ₀ : ℝ} {φ φ₀ : Bool → ℝ}
    (hd : o.out d = true) (hd₀ : o.out d₀ = true) (hdd : d ≠ d₀)
    (hgap : ∀ t ∈ Ioo 0 δ, D (comp d) (par d + t) ∉ D.crossings)
    (hgap₀ : ∀ t ∈ Ioo 0 δ₀, D (comp d₀) (par d₀ + t) ∉ D.crossings)
    (hφ : ∀ b, φ b ∈ Ioo 0 δ) (hφ₀ : ∀ b, φ₀ b ∈ Ioo 0 δ₀) (h2 : φ false < φ true)
    (hmem : ∀ l u, D' l u ∈ D'.crossings → D l u ∈ D.crossings ∨ ∃ b,
      SameParam l (comp d) u (par d + φ b) ∨ SameParam l (comp d₀) u (par d₀ + φ₀ b))
    (z₀ z₁ z₂ : P'.Dart) {q : Fin k × ℝ}
    (hq : SameParam q.1 (comp d) q.2 (par d + δ))
    (p₀ : pos z₀ = (comp d, par d)) (p₁ : pos z₁ = (comp d, par d + φ false))
    (p₂ : pos z₂ = (comp d, par d + φ true)) (e₀ : pos (P'.edge z₀) = (comp d, par d + φ false))
    (e₁ : pos (P'.edge z₁) = (comp d, par d + φ true)) (e₂ : pos (P'.edge z₂) = q) :
    ∀ z, z = z₀ ∨ z = z₁ ∨ z = z₂ → ∃ ε > 0,
      SameParam (pos (P'.edge z)).1 (pos z).1 (pos (P'.edge z)).2 ((pos z).2 + ε) ∧
        ∀ θ ∈ Ioo 0 ε, D' (pos z).1 ((pos z).2 + θ) ∉ D'.crossings := by
  have hfree : ∀ lo hi θ, 0 ≤ lo → hi ≤ δ → (∀ b, φ b ≤ lo ∨ hi ≤ φ b) →
      θ ∈ Ioo lo hi → D' (comp d) (par d + θ) ∉ D'.crossings := by
    intro lo hi θ h0 hhi hout hθ hcross
    have hin : θ ∈ Ioo 0 δ := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rcases hmem _ _ hcross with h1 | ⟨b, h1 | h1⟩
    · exact hgap θ hin h1
    · obtain ⟨-, m, hm'⟩ := h1
      have hb := hφ b
      have hlen : δ ≤ 2 * Real.pi := by
        by_contra hlt
        refine hgap (2 * Real.pi) ⟨Real.two_pi_pos, not_le.1 hlt⟩ ?_
        rw [D.periodic]
        exact hm.mem_crossings d
      rcases lt_trichotomy m 0 with hlt | rfl | hgt
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [hin.1, hin.2, hb.1, hb.2, Real.two_pi_pos]
      · simp only [Int.cast_zero, zero_mul] at hm'
        rcases hout b with h3 | h3 <;> linarith [hθ.1, hθ.2]
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hgt
        nlinarith [hin.1, hin.2, hb.1, hb.2, Real.two_pi_pos]
    · exact hdd (hm.eq_of_sameParam_free hd hd₀ hin (hφ₀ b) hgap hgap₀ h1)
  rintro z (rfl | rfl | rfl)
  · refine ⟨φ false, (hφ _).1, by rw [e₀, p₀]; exact ⟨rfl, 0, by simp⟩, fun θ hθ => ?_⟩
    rw [p₀]
    exact hfree 0 (φ false) θ le_rfl (hφ _).2.le
      (fun b => Or.inr (by cases b <;> linarith)) hθ
  · refine ⟨φ true - φ false, by linarith, by rw [e₁, p₁]; exact ⟨rfl, 0, by simp⟩,
      fun θ hθ => ?_⟩
    rw [p₁, add_assoc]
    exact hfree (φ false) (φ true) _ (hφ _).1.le (hφ _).2.le
      (fun b => by cases b; exacts [Or.inl le_rfl, Or.inr le_rfl])
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  · refine ⟨δ - φ true, by linarith [(hφ true).2],
      by rw [e₂, p₂, show par d + φ true + (δ - φ true) = par d + δ by ring]; exact hq,
      fun θ hθ => ?_⟩
    rw [p₂, add_assoc]
    exact hfree (φ true) δ _ (hφ _).1.le le_rfl (fun b => Or.inl (by cases b <;> linarith))
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

/-- A diagram that agrees with a marked one at its darts and has two more crossings, at which the
two arcs of a defect meet as in the pushed code, presents this code.  The two passages of each arc
are listed along it; `false` is the first. -/
theorem presents_push (hm : P.IsMarking o D comp par)
    {dX dE : P.Dart} (hdX : dX = if o.out x then x else P.edge x)
    (hdE : dE = if o.out x then e else P.edge e) {δX δE : ℝ}
    (hendX : SameParam (comp (P.edge dX)) (comp dX) (par (P.edge dX)) (par dX + δX))
    (hgapX : ∀ φ ∈ Ioo 0 δX, D (comp dX) (par dX + φ) ∉ D.crossings)
    (hendE : SameParam (comp (P.edge dE)) (comp dE) (par (P.edge dE)) (par dE + δE))
    (hgapE : ∀ φ ∈ Ioo 0 δE, D (comp dE) (par dE + φ) ∉ D.crossings) {φX φE : Bool → ℝ}
    (hX : ∀ b, φX b ∈ Ioo 0 δX) (hE : ∀ b, φE b ∈ Ioo 0 δE) (hX2 : φX false < φX true)
    (hE2 : φE false < φE true)
    (hag : ∀ d, D' (comp d) (par d) = D (comp d) (par d) ∧
      deriv (D' (comp d)) (par d) = deriv (D (comp d)) (par d) ∧
      (D'.IsOver (comp d) (par d) ↔ D.IsOver (comp d) (par d)))
    (hcr : D'.crossings = insert (D' (comp dX) (par dX + φX false))
      (insert (D' (comp dX) (par dX + φX true)) D.crossings))
    (hne : D' (comp dX) (par dX + φX false) ≠ D' (comp dX) (par dX + φX true))
    (hnot : ∀ b, D' (comp dX) (par dX + φX b) ∉ D.crossings)
    (hmem : ∀ l u, D' l u ∈ D'.crossings → D l u ∈ D.crossings ∨
      ∃ b, SameParam l (comp dX) u (par dX + φX b) ∨ SameParam l (comp dE) u (par dE + φE b))
    (hmeet : ∀ b, D' (comp dX) (par dX + φX b) = D' (comp dE) (par dE + φE (!b)))
    (hns : ∀ b, ¬ SameParam (comp dX) (comp dE) (par dX + φX b) (par dE + φE (!b)))
    (hov : ∀ b, D'.IsOver (comp dX) (par dX + φX b) ↔ ov = true)
    (hdet : ∀ b, 0 < planeDet (deriv (D' (comp dX)) (par dX + φX b))
      (deriv (D' (comp dE)) (par dE + φE (!b))) ↔ b = o.out x) :
    (h.push ov).Presents (h.pushOrientation ov) D' := by
  set pos := pushPlace h ov comp par (fun b => (comp dX, par dX + φX b))
    fun b => (comp dE, par dE + φE b) with hpos
  have hdXo : o.out dX = true := by
    rw [hdX]
    cases ho : o.out x <;> simp [o.out_edge, ho]
  have hdEo : o.out dE = true := by
    rw [hdE]
    cases ho : o.out x <;> simp [o.out_edge, ← h.2.1, ho]
  have hne' : dX ≠ dE := by
    rw [hdX, hdE]
    split_ifs
    · exact h.left_ne_right
    · exact h.edge_left_ne
  have hc := pushPlace_crossing h ov (A := fun b => (comp dX, par dX + φX b))
    (B := fun b => (comp dE, par dE + φE b)) hm hag hmeet hns hov hdet
  refine ⟨fun z => (pos z).1, fun z => (pos z).2, fun z => ?_, fun z => (hc z).1,
    fun z => (hc z).2.1, fun z => (hc z).2.2,
    pushPlace_bijOn h ov hm (fun d => (hag d).1) hcr hne hnot hmeet, ?_, ?_⟩
  · have := pushPlace_opp h ov (A := fun b => (comp dX, par dX + φX b))
      (B := fun b => (comp dE, par dE + φE b)) hm z
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · obtain ⟨n0, n1, n2, n3⟩ := h.edge_near ov
    obtain ⟨f0, f1, f2, f3⟩ := h.edge_far ov
    have k0 : ¬ ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) := by decide
    have k2 : ¬ ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) := by decide
    have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    have pX := fun a b c => exists_three_pieces hm (P' := h.push ov) (pos := pos) hdXo hdEo hne'
      hgapX hgapE hX
      hE hX2 hmem a b c (q := (comp (P.edge dX), par (P.edge dX))) hendX
    have pE := fun a b c => exists_three_pieces hm (P' := h.push ov) (pos := pos) hdEo hdXo
      hne'.symm hgapE hgapX
      hE hX hE2 (fun l u hu => (hmem l u hu).imp_right fun ⟨b, hb⟩ => ⟨b, hb.symm⟩)
      a b c (q := (comp (P.edge dE), par (P.edge dE))) hendE
    intro z hz
    rcases h.dart_cases ov z with ⟨d, rfl⟩ | hnew
    · rw [h.out_old] at hz
      by_cases hd : d = dX ∨ d = dE
      · cases ho : o.out x <;>
          simp only [ho, Bool.false_eq_true, if_false, if_true] at hdX hdE <;>
          rcases hd with rfl | rfl
        · exact pX (h.old ov d) (h.far ov 1) (h.near ov 0) (by simp [hpos])
            (by simp [hpos, ho]) (by simp [hpos, ho, k0])
            (by rw [hdX, h.edge_old_left']; simp [hpos, ho, hdX]) (by rw [f1]; simp [hpos, ho, k2])
            (by rw [n0]; simp [hpos, hdX, P.edge_edge]) _ (Or.inl rfl)
        · exact pE (h.old ov d) (h.near ov 3) (h.far ov 2) (by simp [hpos])
            (by simp [hpos, ho]) (by simp [hpos, ho, k2])
            (by rw [hdE, h.edge_old_right]; simp [hpos, ho, hdE]) (by rw [n3]; simp [hpos, ho, k0])
            (by rw [f2]; simp [hpos, hdE, P.edge_edge]) _ (Or.inl rfl)
        · exact pX (h.old ov d) (h.near ov 2) (h.far ov 3) (by simp [hpos])
            (by simp [hpos, ho, k2]) (by simp [hpos, ho])
            (by rw [hdX, h.edge_old_left]; simp [hpos, ho, k0, hdX]) (by rw [n2]; simp [hpos, ho])
            (by rw [f3]; simp [hpos, hdX]) _ (Or.inl rfl)
        · exact pE (h.old ov d) (h.far ov 0) (h.near ov 1) (by simp [hpos])
            (by simp [hpos, ho, k0]) (by simp [hpos, ho])
            (by rw [hdE, h.edge_old_right']; simp [hpos, ho, k2, hdE]) (by rw [f0]; simp [hpos, ho])
            (by rw [n1]; simp [hpos, hdE]) _ (Or.inl rfl)
      push Not at hd
      obtain ⟨δ, hδ, hend, hgap⟩ := hm.2.2.2.2.2.1 d hz
      have hnames : d ≠ x ∧ d ≠ P.edge x ∧ d ≠ e ∧ d ≠ P.edge e := by
        cases ho : o.out x <;> rw [ho] at hdX hdE <;>
          simp only [Bool.false_eq_true, if_false, if_true] at hdX hdE <;>
          refine ⟨fun hde => ?_, fun hde => ?_, fun hde => ?_, fun hde => ?_⟩ <;>
          first
          | exact hd.1 (hde.trans hdX.symm)
          | exact hd.2 (hde.trans hdE.symm)
          | (rw [hde] at hz; simp [o.out_edge, ho, ← h.2.1] at hz)
      refine ⟨δ, hδ, ?_, fun θ hθ hcross => ?_⟩
      · rw [h.edge_old ov hnames.1 hnames.2.1 hnames.2.2.1 hnames.2.2.2]
        simpa [hpos] using hend
      · simp only [hpos, pushPlace_old] at hcross
        rcases hmem _ _ hcross with h1 | ⟨b, h1 | h1⟩
        · exact hgap θ hθ h1
        · exact hd.1 (hm.eq_of_sameParam_free hz hdXo hθ (hX b) hgap hgapX h1)
        · exact hd.2 (hm.eq_of_sameParam_free hz hdEo hθ (hE b) hgap hgapE h1)
    cases ho : o.out x <;> simp only [ho, Bool.false_eq_true, if_false, if_true] at hdX hdE
    · have qX := pX (h.old ov dX) (h.far ov 1) (h.near ov 0) (by simp [hpos])
        (by simp [hpos, ho]) (by simp [hpos, ho, k0])
        (by rw [hdX, h.edge_old_left']; simp [hpos, ho, hdX]) (by rw [f1]; simp [hpos, ho, k2])
        (by rw [n0]; simp [hpos, hdX, P.edge_edge])
      have qE := pE (h.old ov dE) (h.near ov 3) (h.far ov 2) (by simp [hpos])
        (by simp [hpos, ho]) (by simp [hpos, ho, k2])
        (by rw [hdE, h.edge_old_right]; simp [hpos, ho, hdE]) (by rw [n3]; simp [hpos, ho, k0])
        (by rw [f2]; simp [hpos, hdE, P.edge_edge])
      rcases hnew with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        rcases h4 i with rfl | rfl | rfl | rfl <;>
        simp only [h.out_near, h.out_far, ho] at hz <;>
        first
        | exact absurd hz (by decide)
        | exact qX _ (Or.inr (Or.inl rfl))
        | exact qX _ (Or.inr (Or.inr rfl))
        | exact qE _ (Or.inr (Or.inl rfl))
        | exact qE _ (Or.inr (Or.inr rfl))
    · have qX := pX (h.old ov dX) (h.near ov 2) (h.far ov 3) (by simp [hpos])
        (by simp [hpos, ho, k2]) (by simp [hpos, ho])
        (by rw [hdX, h.edge_old_left]; simp [hpos, ho, k0, hdX]) (by rw [n2]; simp [hpos, ho])
        (by rw [f3]; simp [hpos, hdX])
      have qE := pE (h.old ov dE) (h.far ov 0) (h.near ov 1) (by simp [hpos])
        (by simp [hpos, ho, k0]) (by simp [hpos, ho])
        (by rw [hdE, h.edge_old_right']; simp [hpos, ho, k2, hdE]) (by rw [f0]; simp [hpos, ho])
        (by rw [n1]; simp [hpos, hdE])
      rcases hnew with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        rcases h4 i with rfl | rfl | rfl | rfl <;>
        simp only [h.out_near, h.out_far, ho] at hz <;>
        first
        | exact absurd hz (by decide)
        | exact qX _ (Or.inr (Or.inl rfl))
        | exact qX _ (Or.inr (Or.inr rfl))
        | exact qE _ (Or.inr (Or.inl rfl))
        | exact qE _ (Or.inr (Or.inr rfl))
  · -- components without crossings
    refine hm.loops_eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun l => ?_))
    constructor
    · intro hl t hcross
      rcases hmem l t hcross with h1 | ⟨b, h1 | h1⟩
      · exact hl t h1
      · exact hl (par dX) (h1.1 ▸ hm.mem_crossings dX)
      · exact hl (par dE) (h1.1 ▸ hm.mem_crossings dE)
    · intro hl t hcross
      obtain ⟨d, ⟨hd, -⟩, -⟩ := hm.existsUnique_dart hcross true
      refine hl (par d) ?_
      rw [hcr, ← hd.1, (hag d).1]
      exact Or.inr (Or.inr (hm.mem_crossings d))

end IsMarking

open IsMarking in
/-- **The pushed code.**  Let a second move push the arc `(a, b)` over the arc `(a', b')`, let one
of `s` and `t` in these arcs lie on the arc of `x` and the other on that of `e`, and let the
vector `u` from the first to the second leave both on the side of their common face.  If the two
new crossings are those of the strand pushed along `u`, then the new diagram presents the code of
the Vogel move in which the arc of `x` passes over exactly when `s` is on it. -/
theorem IsMarking.presents_push_of_addsBigon {o : P.Orientation} {D D' : PlaneDiagram k}
    {comp : P.Dart → Fin k} {par : P.Dart → ℝ} {x e : P.Dart} (hm : P.IsMarking o D comp par)
    (h : P.IsDefectPair o x e)
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j : Fin k} {a b a' b' s t : ℝ} {p q : ℝ × ℝ}
    {u ds dt : EuclideanSpace ℝ (Fin 2)} (hk : D.AddsBigon D' c r i j a b a' b' p q)
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a' b')
    (ov : Bool) (hon : if ov then IsOnArc o comp par x i s ∧ IsOnArc o comp par e j t
      else IsOnArc o comp par e i s ∧ IsOnArc o comp par x j t)
    (hsign : 0 < planeDet (deriv (D' i) p.1) (deriv (D' j) p.2) ↔ 0 < planeDet u dt)
    (hord : p.2 < q.2 ↔ (0 < planeDet u ds ↔ 0 < planeDet u dt))
    (hus : 0 < planeDet u ds ↔ o.out x = true) (hut : 0 < planeDet u dt ↔ o.out x = false) :
    (h.push ov).Presents (h.pushOrientation ov) D' := by
  have hp := hk.fst_mem_arcMeet
  have hq := hk.snd_mem_arcMeet
  have hpI := hk.mem_Ioo hp
  have hqI := hk.mem_Ioo hq
  have hpq := hk.fst_lt
  have hqp : q.2 < p.2 := by
    refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) hk.snd_ne.symm
    have := hord.1 hlt
    rw [hus, hut] at this
    cases o.out x <;> simp at this
  rw [hut] at hsign
  have hnp := hk.not_sameParam hp.1 hp.2.1
  have hnq := hk.not_sameParam hq.1 hq.2.1
  have hopp : 0 < planeDet (deriv (D' i) q.1) (deriv (D' j) q.2) ↔ o.out x = true := by
    have h1 := hk.planeDet_pos_iff_neg
    have hdq := D'.planeDet_deriv_ne_zero hq.2.2 hnq
    constructor
    · intro hpos
      by_contra hx
      linarith [h1.1 (hsign.2 (Bool.not_eq_true _ ▸ hx))]
    · intro hx
      by_contra hpos
      have := hsign.1 (h1.2 (lt_of_le_of_ne (not_lt.1 hpos) hdq))
      simp [hx] at this
  have hag : ∀ d, D' (comp d) (par d) = D (comp d) (par d) ∧
      deriv (D' (comp d)) (par d) = deriv (D (comp d)) (par d) ∧
      (D'.IsOver (comp d) (par d) ↔ D.IsOver (comp d) (par d)) := by
    intro d
    have hC : ¬ (PlaneDiagram.OnArc i a b (comp d) (par d) ∨
        PlaneDiagram.OnArc j a' b' (comp d) (par d)) := fun hC =>
      hk.notMem_crossings_of_mem_closedBall ((hk.1.2.1.1 _ _).2 hC) (hm.mem_crossings d)
    have hO : ¬ (PlaneDiagram.InArc i a b (comp d) (par d) ∨
        PlaneDiagram.InArc j a' b' (comp d) (par d)) := fun hO =>
      hC (hO.imp PlaneDiagram.InArc.onArc PlaneDiagram.InArc.onArc)
    exact ⟨(hk.1.1 _ _ hO).1, hk.1.deriv_eq hC, (hk.1.1 _ _ hO).2⟩
  have hmem : ∀ l v, D' l v ∈ D'.crossings → D l v ∈ D.crossings ∨
      ((SameParam l i v p.1 ∨ SameParam l j v p.2) ∨
        SameParam l i v q.1 ∨ SameParam l j v q.2) := by
    intro l v hv
    rw [hk.crossings_eq] at hv
    rcases hv with hv | hv | hv
    · exact Or.inr (Or.inl (D'.sameParam_or_sameParam hp.2.2 hv hnp))
    · exact Or.inr (Or.inr (D'.sameParam_or_sameParam hq.2.2 hv hnq))
    · refine Or.inl ?_
      have hC : ¬ (PlaneDiagram.OnArc i a b l v ∨ PlaneDiagram.OnArc j a' b' l v) := fun hC =>
        hk.notMem_crossings_of_mem_closedBall ((hk.1.2.2.1 l v).2 hC) hv
      rwa [← (hk.1.1 l v fun hO =>
        hC (hO.imp PlaneDiagram.InArc.onArc PlaneDiagram.InArc.onArc)).1]
  have hfi : ∀ v ∈ Icc a b, D i v ∉ D.crossings := fun v hv =>
    hk.notMem_crossings_of_mem_closedBall
      ((hk.1.2.1.1 i v).2 (Or.inl (PlaneDiagram.onArc_of_mem hv)))
  have hfj : ∀ v ∈ Icc a' b', D j v ∉ D.crossings := fun v hv =>
    hk.notMem_crossings_of_mem_closedBall
      ((hk.1.2.1.1 j v).2 (Or.inr (PlaneDiagram.onArc_of_mem hv)))
  have hover := hk.2.2.2.2.2.2.2.2
  have hunder := hk.not_isOver_snd
  cases ov
  rotate_left
  · -- the arc of `x` passes over
    obtain ⟨hi, hj⟩ := hon
    obtain ⟨dX, δX, wX, hdX, hXo, hXe, hXg, hXv⟩ := hm.exists_stretch hi hs hfi
    obtain ⟨dE, δE, wE, hdE, hEo, hEe, hEg, hEv⟩ := hm.exists_stretch hj ht hfj
    have hdX' : dX = if o.out x then x else P.edge x := by
      rcases hdX with rfl | rfl <;> simp_all [o.out_edge]
    have hdE' : dE = if o.out x then e else P.edge e := by
      rcases hdE with rfl | rfl <;> simp_all [o.out_edge, h.2.1]
    have eX : ∀ v, D' i v = D' (comp dX) (par dX + (v + wX)) := fun v =>
      D'.apply_eq_of_sameParam (hXv v).1
    have eE : ∀ v, D' j v = D' (comp dE) (par dE + (v + wE)) := fun v =>
      D'.apply_eq_of_sameParam (hEv v).1
    refine presents_push h true hm hdX' hdE' hXe hXg hEe hEg
      (φX := fun b => (bif b then q.1 else p.1) + wX)
      (φE := fun b => (bif b then p.2 else q.2) + wE) ?_ ?_ (by simpa using hpq)
      (by simpa using hqp) hag ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro (_ | _)
      exacts [(hXv _).2 hp.1, (hXv _).2 hq.1]
    · rintro (_ | _)
      exacts [(hEv _).2 hq.2.1, (hEv _).2 hp.2.1]
    · simpa [← eX] using hk.crossings_eq
    · simpa [← eX] using hk.apply_ne
    · rintro (_ | _) <;> simp only [← eX, cond_true, cond_false]
      exacts [hk.apply_notMem_crossings hp, hk.apply_notMem_crossings hq]
    · intro l v hv
      rcases hmem l v hv with h1 | (h1 | h1) | h1 | h1
      exacts [Or.inl h1, Or.inr ⟨false, Or.inl (h1.trans (hXv p.1).1)⟩,
        Or.inr ⟨true, Or.inr (h1.trans (hEv p.2).1)⟩, Or.inr ⟨true, Or.inl (h1.trans (hXv q.1).1)⟩,
        Or.inr ⟨false, Or.inr (h1.trans (hEv q.2).1)⟩]
    · rintro (_ | _) <;> simp only [← eX, ← eE, Bool.not_true, Bool.not_false, cond_true,
        cond_false]
      exacts [hp.2.2, hq.2.2]
    · rintro (_ | _) hh
      exacts [hnp ((hXv p.1).1.trans (hh.trans (hEv p.2).1.symm)),
        hnq ((hXv q.1).1.trans (hh.trans (hEv q.2).1.symm))]
    · rintro (_ | _)
      · simp [← D'.over_iff_of_sameParam (hXv p.1).1, hover.1]
      · simp [← D'.over_iff_of_sameParam (hXv q.1).1, hover.2]
    · rintro (_ | _)
      · simp only [cond_false, Bool.not_false, cond_true,
          ← D'.deriv_eq_of_sameParam (hXv p.1).1, ← D'.deriv_eq_of_sameParam (hEv p.2).1, hsign]
        exact eq_comm
      · simp only [cond_false, Bool.not_true, cond_true,
          ← D'.deriv_eq_of_sameParam (hXv q.1).1, ← D'.deriv_eq_of_sameParam (hEv q.2).1, hopp]
        exact eq_comm
  · -- the arc of `e` passes over
    obtain ⟨hi, hj⟩ := hon
    obtain ⟨dE, δE, wE, hdE, hEo, hEe, hEg, hEv⟩ := hm.exists_stretch hi hs hfi
    obtain ⟨dX, δX, wX, hdX, hXo, hXe, hXg, hXv⟩ := hm.exists_stretch hj ht hfj
    have hdX' : dX = if o.out x then x else P.edge x := by
      rcases hdX with rfl | rfl <;> simp_all [o.out_edge]
    have hdE' : dE = if o.out x then e else P.edge e := by
      rcases hdE with rfl | rfl <;> simp_all [o.out_edge, h.2.1]
    have eX : ∀ v, D' j v = D' (comp dX) (par dX + (v + wX)) := fun v =>
      D'.apply_eq_of_sameParam (hXv v).1
    have eE : ∀ v, D' i v = D' (comp dE) (par dE + (v + wE)) := fun v =>
      D'.apply_eq_of_sameParam (hEv v).1
    refine presents_push h false hm hdX' hdE' hXe hXg hEe hEg
      (φX := fun b => (bif b then p.2 else q.2) + wX)
      (φE := fun b => (bif b then q.1 else p.1) + wE) ?_ ?_ (by simpa using hqp)
      (by simpa using hpq) hag ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro (_ | _)
      exacts [(hXv _).2 hq.2.1, (hXv _).2 hp.2.1]
    · rintro (_ | _)
      exacts [(hEv _).2 hp.1, (hEv _).2 hq.1]
    · simp only [cond_true, cond_false, ← eX, ← hp.2.2, ← hq.2.2]
      rw [hk.crossings_eq, insert_comm]
    · simp only [cond_true, cond_false, ← eX, ← hp.2.2, ← hq.2.2]
      exact hk.apply_ne.symm
    · rintro (_ | _) <;> simp only [cond_true, cond_false, ← eX, ← hp.2.2, ← hq.2.2]
      exacts [hk.apply_notMem_crossings hq, hk.apply_notMem_crossings hp]
    · intro l v hv
      rcases hmem l v hv with h1 | (h1 | h1) | h1 | h1
      exacts [Or.inl h1, Or.inr ⟨false, Or.inr (h1.trans (hEv p.1).1)⟩,
        Or.inr ⟨true, Or.inl (h1.trans (hXv p.2).1)⟩, Or.inr ⟨true, Or.inr (h1.trans (hEv q.1).1)⟩,
        Or.inr ⟨false, Or.inl (h1.trans (hXv q.2).1)⟩]
    · rintro (_ | _) <;> simp only [← eX, ← eE, Bool.not_true, Bool.not_false, cond_true,
        cond_false]
      exacts [hq.2.2.symm, hp.2.2.symm]
    · rintro (_ | _) hh
      exacts [hnq ((hEv q.1).1.trans (hh.symm.trans (hXv q.2).1.symm)),
        hnp ((hEv p.1).1.trans (hh.symm.trans (hXv p.2).1.symm))]
    · rintro (_ | _)
      · simp [← D'.over_iff_of_sameParam (hXv q.2).1, hunder.2]
      · simp [← D'.over_iff_of_sameParam (hXv p.2).1, hunder.1]
    · have hdp := D'.planeDet_deriv_ne_zero hp.2.2 hnp
      have hdq := D'.planeDet_deriv_ne_zero hq.2.2 hnq
      rintro (_ | _)
      · simp only [cond_false, Bool.not_false, cond_true,
          ← D'.deriv_eq_of_sameParam (hXv q.2).1, ← D'.deriv_eq_of_sameParam (hEv q.1).1,
          planeDet_swap (deriv (D' i) q.1)]
        constructor
        · intro hn
          by_contra hx
          linarith [hopp.2 (by revert hx; cases o.out x <;> simp)]
        · intro hx
          rcases lt_or_gt_of_ne hdq with hn | hpos
          · linarith
          · simp [← hx] at hopp
            linarith
      · simp only [cond_false, Bool.not_true, cond_true,
          ← D'.deriv_eq_of_sameParam (hXv p.2).1, ← D'.deriv_eq_of_sameParam (hEv p.1).1,
          planeDet_swap (deriv (D' i) p.1)]
        constructor
        · intro hn
          by_contra hx
          linarith [hsign.2 (by revert hx; cases o.out x <;> simp)]
        · intro hx
          rcases lt_or_gt_of_ne hdp with hn | hpos
          · linarith
          · simp [← hx] at hsign
            linarith

end PD

namespace PlaneDiagram

namespace IsPushSite

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ} {x e : P.Dart} {s t : ℝ}

/-- A point reached from a dart along its arc, before the next crossing, is on this arc. -/
theorem isOnArc (hm : P.IsMarking o D comp par) {d : P.Dart} {u : ℝ}
    (hu : ∃ δ > 0, u = par d + (if o.out d then 1 else -1) * δ ∧
      ∀ θ ∈ Ioc 0 δ, D (comp d) (par d + (if o.out d then 1 else -1) * θ) ∉ D.crossings) :
    PD.IsOnArc o comp par d (comp d) u := by
  obtain ⟨δ, hδ, rfl, hfr⟩ := hu
  have hmark : ∀ {i : Fin k} {v : ℝ}, D i v ∉ D.crossings →
      ∀ d', ¬ SameParam (comp d') i (par d') v := fun hv d' hs =>
    hv (D.apply_eq_of_sameParam hs ▸ hm.mem_crossings d')
  cases ho : o.out d
  · obtain ⟨δ', hδ', hend, hgap⟩ := hm.2.2.2.2.2.1 (P.edge d) (by simp [o.out_edge, ho])
    rw [P.edge_edge] at hend
    simp only [ho, Bool.false_eq_true, if_false, neg_one_mul, ← sub_eq_add_neg] at hfr ⊢
    have hlt : δ < δ' := by
      by_contra hle
      refine hfr δ' ⟨hδ', not_lt.1 hle⟩ ?_
      have h := hend.add_right (-δ')
      rw [add_neg_cancel_right, ← sub_eq_add_neg] at h
      rw [D.apply_eq_of_sameParam h]
      exact hm.mem_crossings _
    have h := hend.add_right (-δ)
    rw [← sub_eq_add_neg, add_assoc, ← sub_eq_add_neg] at h
    exact ⟨P.edge d, Or.inr rfl, by simp [o.out_edge, ho], δ' - δ, by linarith, h,
      fun φ hφ => hmark (hgap φ ⟨hφ.1, by linarith [hφ.2]⟩)⟩
  · simp only [ho, if_true, one_mul] at hfr ⊢
    exact ⟨d, Or.inl rfl, ho, δ, hδ, ⟨rfl, 0, by simp⟩, fun φ hφ => hmark (hfr φ hφ)⟩

/-- **Pushing along a site.**  Let the segment of a push site at a defect, run from the strand
that is to pass over, be the one along which a second move is made.  Then the new diagram presents
the code of the Vogel move. -/
theorem presents_push (hsite : D.IsPushSite o comp par x e s t) (h : P.IsDefectPair o x e)
    (ov : Bool) {D₁ D₂ : PlaneDiagram k} (hm : P.IsMarking o D comp par)
    (hm₁ : P.IsMarking o D₁ comp par) {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j : Fin k}
    {a b a' b' si tj : ℝ} {p q : ℝ × ℝ}
    (hsel : (i, si, j, tj) = if ov then (comp x, s, comp e, t) else (comp e, t, comp x, s))
    (hk : D₁.AddsBigon D₂ c r i j a b a' b' p q) (hs : si ∈ Ioo a b) (ht : tj ∈ Ioo a' b')
    (hsign : 0 < planeDet (deriv (D₂ i) p.1) (deriv (D₂ j) p.2) ↔
      0 < planeDet (D j tj - D i si) (deriv (D j) tj))
    (hord : p.2 < q.2 ↔ (0 < planeDet (D j tj - D i si) (deriv (D i) si) ↔
      0 < planeDet (D j tj - D i si) (deriv (D j) tj))) :
    (h.push ov).Presents (h.pushOrientation ov) D₂ := by
  have hneg : ∀ u v : EuclideanSpace ℝ (Fin 2), planeDet (-u) v = -planeDet u v := fun u v => by
    simp [planeDet]
    ring
  have h1 := hsite.right_start
  have h2 := hsite.right_stop
  rw [← h.2.1] at h2
  have a1 := isOnArc hm hsite.mem_start
  have a2 := isOnArc hm hsite.mem_stop
  cases ov <;> simp only [Bool.false_eq_true, if_false, if_true, Prod.mk.injEq] at hsel <;>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hsel
  · refine hm₁.presents_push_of_addsBigon h hk hs ht false ⟨a2, a1⟩ hsign hord ?_ ?_ <;>
      rw [← neg_sub, hneg, Left.neg_pos_iff] <;>
      cases ho : o.out x <;> simp [ho] at h1 h2 <;> simp <;> linarith
  · refine hm₁.presents_push_of_addsBigon h hk hs ht true ⟨a1, a2⟩ hsign hord ?_ ?_ <;>
      cases ho : o.out x <;> simp [ho] at h1 h2 <;> simp <;> linarith

/-- **A Vogel move on a plane diagram.**  Along a push site of a defect, after an isotopy of the
plane, one strand can be pushed over the other by a second move that creates two crossings, so
that the new diagram presents the code of the Vogel move with the given strand on top. -/
theorem exists_push
    (hsite : D.IsPushSite o comp par x e s t) (h : P.IsDefectPair o x e) (ov : Bool)
    (hm : P.IsMarking o D comp par) :
    ∃ D₁ D₂ : PlaneDiagram k, D.PlaneIsotopic D₁ ∧
      (∃ c r i j a b a' b' p q, AddsBigon D₁ D₂ c r i j a b a' b' p q) ∧
      D₂.crossingNumber = D₁.crossingNumber + 2 ∧
      (h.push ov).Presents (h.pushOrientation ov) D₂ := by
  have hfree : ∀ {d : P.Dart} {u : ℝ}, (∃ δ > 0, u = par d + (if o.out d then 1 else -1) * δ ∧
      ∀ θ ∈ Ioc 0 δ, D (comp d) (par d + (if o.out d then 1 else -1) * θ) ∉ D.crossings) →
      D (comp d) u ∉ D.crossings := by
    rintro d u ⟨δ, hδ, rfl, hfr⟩
    exact hfr δ ⟨hδ, le_rfl⟩
  have hneg : ∀ u v : EuclideanSpace ℝ (Fin 2), planeDet (-u) v = -planeDet u v := fun u v => by
    simp [planeDet]
    ring
  have h1 : planeDet (D (comp e) t - D (comp x) s) (deriv (D (comp x)) s) ≠ 0 := fun h0 => by
    simpa [h0] using hsite.right_start
  have h2 : planeDet (D (comp e) t - D (comp x) s) (deriv (D (comp e)) t) ≠ 0 := fun h0 => by
    simpa [h0] using hsite.right_stop
  have hne : D (comp x) s ≠ D (comp e) t := fun h0 => h1 (by simp [h0, planeDet])
  obtain ⟨i, si, j, tj, hsel⟩ : ∃ i si j tj, (i, si, j, tj) =
      if ov then (comp x, s, comp e, t) else (comp e, t, comp x, s) := ⟨_, _, _, _, rfl⟩
  have hoff' : ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ l v,
      D l v ≠ AffineMap.lineMap (D (comp e) t) (D (comp x) s) θ := fun θ hθ => by
    rw [← AffineMap.lineMap_apply_one_sub]
    exact hsite.off _ ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hsel' : (i = comp e ∧ si = t ∧ j = comp x ∧ tj = s) ∨
      (i = comp x ∧ si = s ∧ j = comp e ∧ tj = t) := by
    cases ov <;> simp only [Bool.false_eq_true, if_false, if_true, Prod.mk.injEq] at hsel
    exacts [Or.inl hsel, Or.inr hsel]
  obtain ⟨D₁, D₂, c, r, a, b, a', b', p, q, hiso, hmk, hk, hs, ht, hnum, hsign, hord⟩ :=
    exists_addsBigon_of_segment D i j si tj
      (by rcases hsel' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
          exacts [sub_ne_zero.2 hne, sub_ne_zero.2 hne.symm])
      (by rcases hsel' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
          exacts [hoff', hsite.off])
      (by rcases hsel' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
          exacts [hfree hsite.mem_stop, hfree hsite.mem_start])
      (by rcases hsel' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
          exacts [hfree hsite.mem_start, hfree hsite.mem_stop])
      (by rcases hsel' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
          exacts [by rw [← neg_sub, hneg, neg_ne_zero]; exact h2, h1])
      (by rcases hsel' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
          exacts [by rw [← neg_sub, hneg, neg_ne_zero]; exact h1, h2])
  refine ⟨D₁, D₂, hiso, ⟨c, r, i, j, a, b, a', b', p, q, hk⟩, hk.crossingNumber_eq, ?_⟩
  exact hsite.presents_push h ov hm (hmk P o comp par hm) hsel hk hs ht hsign hord

end IsPushSite

end PlaneDiagram

end Diagram
