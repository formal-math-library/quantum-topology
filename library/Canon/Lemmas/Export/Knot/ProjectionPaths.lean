import Canon.Lemmas.Tangle.MarkingPoints
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The paths of a code in the projection of its tangle

Between two consecutive marked points a tangle runs along one arc of its code.  The projections of
these runs, each reparametrised by the unit interval and leaving the point of a dart, fill the
projection of the tangle outside the closed components without crossings, meet each other only at
crossings and leave each crossing in the four marked directions.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Export

open TangleB TangleB.RawPD

variable {a b k l : ℕ} {P : RawPD a b} {o : P.Orientation} {T : TangleB k l}
  {comp : P.Dart → Fin k ⊕ Fin l} {par : P.Dart → ℝ}

/-- The projected point at the time `s` of the run from a dart along which the tangle runs out,
the run lasting `δ d`. -/
def runPoint (T : TangleB k l) (comp : P.Dart → Fin k ⊕ Fin l) (par δ : P.Dart → ℝ) (d : P.Dart)
    (s : ℝ) : ℝ × ℝ :=
  proj (T.curve (comp d) (par d + s * δ d))

/-- The path along the arc of the code at a dart: the run from the dart, or the reversed run to
it. -/
def codePath (o : P.Orientation) (T : TangleB k l) (comp : P.Dart → Fin k ⊕ Fin l)
    (par δ : P.Dart → ℝ) (d : P.Dart) (s : ℝ) : ℝ × ℝ :=
  if o.out d = true then runPoint T comp par δ d s
  else runPoint T comp par δ (P.edge d) (1 - s)

/-- The durations of the runs: each leads to the point of the other end of the arc, stays in the
parameter interval of an arc and passes over no crossing on the way. -/
structure IsRunTimes (o : P.Orientation) (T : TangleB k l) (comp : P.Dart → Fin k ⊕ Fin l)
    (par δ : P.Dart → ℝ) : Prop where
  pos : ∀ d, o.out d = true → 0 < δ d
  comp_edge : ∀ d, o.out d = true → comp (P.edge d) = comp d
  sameParam_edge : ∀ d, o.out d = true → SameParam (comp d) (par (P.edge d)) (par d + δ d)
  arc_le : ∀ d, o.out d = true → ∀ i, comp d = Sum.inl i → par d + δ d ≤ 1
  free : ∀ d, o.out d = true → ∀ θ ∈ Ioo 0 (δ d), proj (T.curve (comp d) (par d + θ)) ∉ T.crossings

/-- A marking has run times. -/
theorem exists_isRunTimes (hm : P.IsMarking o T comp par) :
    ∃ δ, IsRunTimes o T comp par δ := by
  have h : ∀ d, ∃ t : ℝ, o.out d = true → 0 < t ∧ comp (P.edge d) = comp d ∧
      SameParam (comp d) (par (P.edge d)) (par d + t) ∧
      ∀ θ ∈ Ioo 0 t, proj (T.curve (comp d) (par d + θ)) ∉ T.crossings := fun d => by
    by_cases hd : o.out d = true
    · obtain ⟨t, ht⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.2.1 d hd
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hd⟩
  choose δ hδ using h
  refine ⟨δ, fun d hd => (hδ d hd).1, fun d hd => (hδ d hd).2.1, fun d hd => (hδ d hd).2.2.1,
    fun d hd i hi => ?_, fun d hd => (hδ d hd).2.2.2⟩
  have h := (hδ d hd).2.2.1
  rw [hi] at h
  exact le_of_eq_of_le (show par (P.edge d) = par d + δ d from h).symm (hm.2.1 _).2

variable {δ : P.Dart → ℝ}

/-- A parameter of a run is a parameter of its component. -/
theorem IsRunTimes.mem_familyDomain (hδ : IsRunTimes o T comp par δ)
    (hm : P.IsMarking o T comp par) {d : P.Dart} (hd : o.out d = true) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : par d + s * δ d ∈ familyDomain (comp d) := by
  have h0 := (hm.2.1 d).1
  have h1 := hδ.pos d hd
  have h2 := hδ.arc_le d hd
  generalize comp d = x at h2
  rcases x with i | j
  · exact ⟨by nlinarith [hs.1], by nlinarith [hs.2, h2 i rfl]⟩
  · exact mem_univ _

/-- The inside of a run is off the crossings. -/
theorem IsRunTimes.runPoint_notMem (hδ : IsRunTimes o T comp par δ) {d : P.Dart}
    (hd : o.out d = true) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    runPoint T comp par δ d s ∉ T.crossings :=
  hδ.free d hd (s * δ d) ⟨mul_pos hs.1 (hδ.pos d hd), by nlinarith [hs.2, hδ.pos d hd]⟩

/-- Two points of a tangle over one point of the plane that is no crossing are one point. -/
theorem eq_of_proj_eq_of_notMem {p q : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier) (hq : q ∈ T.carrier)
    (h : proj p = proj q) (hn : proj p ∉ T.crossings) : p = q :=
  by_contra fun hne => hn ⟨p, hp, q, hq, hne, rfl, h.symm⟩

/-- Equal parameters of a component differ by an integer, which vanishes on an arc. -/
theorem exists_int_of_sameParam {x : Fin k ⊕ Fin l} {s t : ℝ} (h : SameParam x s t) :
    ∃ z : ℤ, s = t + z ∧ ∀ i, x = Sum.inl i → z = 0 := by
  rcases x with i | j
  · exact ⟨0, by simpa using (show s = t from h), fun _ _ => rfl⟩
  · obtain ⟨z, hz⟩ : ∃ z : ℤ, s - t = z := h
    exact ⟨z, by linarith, fun i hi => (Sum.inr_ne_inl hi).elim⟩

/-- Parameters that differ by an integer, which vanishes on an arc, are the same. -/
theorem sameParam_of_int {x : Fin k ⊕ Fin l} {s t : ℝ} {z : ℤ} (h : s = t + z)
    (hz : ∀ i, x = Sum.inl i → z = 0) : SameParam x s t := by
  rcases x with i | j
  · show s = t
    simpa [hz i rfl] using h
  · exact ⟨z, by linarith⟩

/-- No dart sits inside a run. -/
theorem IsRunTimes.notMem_Ioo (hδ : IsRunTimes o T comp par δ) (hm : P.IsMarking o T comp par)
    {d w : P.Dart} (hd : o.out d = true) (hc : comp w = comp d) {z : ℤ}
    (hz : ∀ i, comp d = Sum.inl i → z = 0) :
    par w + z ∉ Ioo (par d) (par d + δ d) := by
  intro h
  rcases w with x | p
  · refine hδ.free d hd (par (Sum.inl x) + z - par d) ⟨by linarith [h.1], by linarith [h.2]⟩ ?_
    rw [add_sub_cancel, T.curve_eq_of_sameParam (sameParam_of_int rfl hz), ← hc]
    exact hm.proj_markPoint_mem_crossings x
  · obtain ⟨e, hce, hpe, -, -, -⟩ := hm.exists_endPoint p
    have hz0 : z = 0 := hz e.1 (hc.symm.trans hce)
    have h1 := hδ.arc_le d hd e.1 (hc.symm.trans hce)
    rw [hz0, Int.cast_zero, add_zero, hpe] at h
    cases he : e.2 <;> rw [he] at h <;> simp at h <;> linarith [(hm.2.1 d).1]

/-- Two runs with an inner point in common are one run at one time. -/
theorem IsRunTimes.runPoint_injective (hδ : IsRunTimes o T comp par δ)
    (hm : P.IsMarking o T comp par) {d e : P.Dart} (hd : o.out d = true) (he : o.out e = true)
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : runPoint T comp par δ d s = runPoint T comp par δ e t) (ht' : t ∈ Ioo (0 : ℝ) 1) :
    d = e ∧ s = t := by
  have hdS := hδ.mem_familyDomain hm hd (Ioo_subset_Icc_self hs)
  have heT := hδ.mem_familyDomain hm he ht
  have hp : T.curve (comp d) (par d + s * δ d) = T.curve (comp e) (par e + t * δ e) :=
    eq_of_proj_eq_of_notMem (curve_mem_carrier_of_mem_familyDomain T hdS)
      (curve_mem_carrier_of_mem_familyDomain T heT) h (hδ.runPoint_notMem hd hs)
  obtain ⟨hc, hsp⟩ := T.curve_eq_imp hdS heT hp
  obtain ⟨z, hz, hz0⟩ := exists_int_of_sameParam hsp
  have hδd := hδ.pos d hd
  have hδe := hδ.pos e he
  rcases lt_trichotomy (par d) (par e + z) with hlt | heq | hgt
  · exact absurd ⟨hlt, by nlinarith [hs.2, ht'.1]⟩ (hδ.notMem_Ioo hm hd hc.symm hz0)
  · have hde : d = e := by
      refine hm.eq_of_markPoint_eq ?_ (hd.trans he.symm)
      show T.curve (comp d) (par d) = T.curve (comp e) (par e)
      rw [← hc]
      exact T.curve_eq_of_sameParam (sameParam_of_int heq hz0)
    subst hde
    refine ⟨rfl, ?_⟩
    have : (s - t) * δ d = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith
  · refine absurd ?_ (hδ.notMem_Ioo hm he hc (z := -z)
      fun i hi => by rw [hz0 i (hc.trans hi), neg_zero])
    push_cast
    exact ⟨by linarith, by nlinarith [hs.1, ht'.2]⟩

/-- A run never passes the projection of an end of the tangle. -/
theorem IsRunTimes.runPoint_ne_end (hδ : IsRunTimes o T comp par δ)
    (hm : P.IsMarking o T comp par) {d : P.Dart} (hd : o.out d = true) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (p : Fin a ⊕ Fin b) :
    runPoint T comp par δ d s ≠ proj (markPoint T comp par (Sum.inr p)) := by
  intro h
  have hdS := hδ.mem_familyDomain hm hd (Ioo_subset_Icc_self hs)
  have hp := eq_of_proj_eq_of_notMem (curve_mem_carrier_of_mem_familyDomain T hdS)
    (hm.markPoint_mem_carrier (Sum.inr p)) h (hδ.runPoint_notMem hd hs)
  obtain ⟨hc, hsp⟩ := T.curve_eq_imp hdS (hm.par_mem_familyDomain (Sum.inr p)) hp
  obtain ⟨e, hce, hpe, -, -, -⟩ := hm.exists_endPoint p
  obtain ⟨z, hz, hz0⟩ := exists_int_of_sameParam hsp
  rw [hz0 e.1 (hc.trans hce), Int.cast_zero, add_zero, hpe] at hz
  have h1 := hδ.arc_le d hd e.1 (hc.trans hce)
  have h2 := hδ.pos d hd
  cases he : e.2 <;> rw [he] at hz <;> simp at hz <;>
    nlinarith [(hm.2.1 d).1, mul_pos hs.1 h2, mul_lt_mul_of_pos_right hs.2 h2]

/-- Every path is a run or a reversed run. -/
theorem exists_run (o : P.Orientation) (T : TangleB k l) (comp : P.Dart → Fin k ⊕ Fin l)
    (par δ : P.Dart → ℝ) (d : P.Dart) :
    ∃ e, o.out e = true ∧
      ((e = d ∧ ∀ s, codePath o T comp par δ d s = runPoint T comp par δ e s) ∨
        (e = P.edge d ∧ ∀ s, codePath o T comp par δ d s = runPoint T comp par δ e (1 - s))) := by
  by_cases hd : o.out d = true
  · exact ⟨d, hd, .inl ⟨rfl, fun s => if_pos hd⟩⟩
  · refine ⟨P.edge d, ?_, .inr ⟨rfl, fun s => if_neg hd⟩⟩
    rw [o.out_edge]
    simpa using hd

/-- Paths on partner darts are reverse to each other. -/
theorem codePath_edge (d : P.Dart) (s : ℝ) :
    codePath o T comp par δ (P.edge d) s = codePath o T comp par δ d (1 - s) := by
  unfold codePath
  rw [o.out_edge, P.edge_edge, sub_sub_cancel]
  cases o.out d <;> simp

/-- A path starts at the point under its dart. -/
theorem IsRunTimes.codePath_zero (hδ : IsRunTimes o T comp par δ) (d : P.Dart) :
    codePath o T comp par δ d 0 = proj (markPoint T comp par d) := by
  cases hd : o.out d
  · have he : o.out (P.edge d) = true := by rw [o.out_edge, hd]; rfl
    have hc := hδ.comp_edge _ he
    have hsp := hδ.sameParam_edge _ he
    rw [P.edge_edge] at hc hsp
    simp only [codePath, hd, runPoint, markPoint]
    simp only [Bool.false_eq_true, if_false, sub_zero, one_mul]
    rw [← hc] at hsp ⊢
    rw [T.curve_eq_of_sameParam hsp]
  · simp [codePath, hd, runPoint, markPoint]

/-- A path is continuous. -/
theorem continuous_codePath (d : P.Dart) : Continuous (codePath o T comp par δ d) := by
  have hr : ∀ e, Continuous (runPoint T comp par δ e) := fun e => by
    have h := (T.comp_contDiff (comp e)).continuous
    unfold runPoint TangleB.proj
    exact (h.comp (continuous_const.add (continuous_id.mul continuous_const))).fst.prodMk
      (h.comp (continuous_const.add (continuous_id.mul continuous_const))).snd.snd
  obtain ⟨e, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := exists_run o T comp par δ d
  · exact (hr e).congr fun s => (he s).symm
  · exact ((hr e).comp (continuous_const.sub continuous_id)).congr fun s => (he s).symm

/-- A path lies in the projection of the tangle. -/
theorem IsRunTimes.codePath_mem (hδ : IsRunTimes o T comp par δ) (hm : P.IsMarking o T comp par)
    (d : P.Dart) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    codePath o T comp par δ d s ∈ proj '' T.carrier := by
  obtain ⟨e, he, ⟨-, h⟩ | ⟨-, h⟩⟩ := exists_run o T comp par δ d <;> rw [h] <;>
    exact mem_image_of_mem _ (curve_mem_carrier_of_mem_familyDomain T
      (hδ.mem_familyDomain hm he (by constructor <;> linarith [hs.1, hs.2])))

/-- The inside of a path is off the crossings and off the ends. -/
theorem IsRunTimes.codePath_notMem (hδ : IsRunTimes o T comp par δ)
    (hm : P.IsMarking o T comp par) (d : P.Dart) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    codePath o T comp par δ d s ∉ T.crossings ∧
      ∀ p, codePath o T comp par δ d s ≠ proj (markPoint T comp par (Sum.inr p)) := by
  have hs' : 1 - s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨e, he, ⟨-, h⟩ | ⟨-, h⟩⟩ := exists_run o T comp par δ d <;> simp only [h]
  · exact ⟨hδ.runPoint_notMem he hs, hδ.runPoint_ne_end hm he hs⟩
  · exact ⟨hδ.runPoint_notMem he hs', hδ.runPoint_ne_end hm he hs'⟩

/-- Two paths meet inside only as one path or as reverse paths. -/
theorem IsRunTimes.codePath_injective (hδ : IsRunTimes o T comp par δ)
    (hm : P.IsMarking o T comp par) {d e : P.Dart} {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (h : codePath o T comp par δ d s = codePath o T comp par δ e t) :
    (d = e ∧ s = t) ∨ (d = P.edge e ∧ s = 1 - t) := by
  have hs' : 1 - s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨u, hu, hru⟩ := exists_run o T comp par δ d
  obtain ⟨v, hv, hrv⟩ := exists_run o T comp par δ e
  rcases hru with ⟨hu', hd⟩ | ⟨hu', hd⟩ <;> rcases hrv with ⟨hv', he⟩ | ⟨hv', he⟩ <;>
    rw [hd, he] at h
  · obtain ⟨rfl, rfl⟩ := hδ.runPoint_injective hm hu hv hs (Ioo_subset_Icc_self ht) h ht
    exact .inl ⟨hu'.symm.trans hv', rfl⟩
  · obtain ⟨rfl, rfl⟩ := hδ.runPoint_injective hm hu hv hs (Ioo_subset_Icc_self ht') h ht'
    exact .inr ⟨hu'.symm.trans hv', rfl⟩
  · obtain ⟨rfl, h2⟩ := hδ.runPoint_injective hm hu hv hs' (Ioo_subset_Icc_self ht) h ht
    refine .inr ⟨?_, by linarith⟩
    rw [← hv', hu', P.edge_edge]
  · obtain ⟨rfl, h2⟩ := hδ.runPoint_injective hm hu hv hs' (Ioo_subset_Icc_self ht') h ht'
    refine .inl ⟨?_, by linarith⟩
    rw [← P.edge_edge d, ← hu', hv', P.edge_edge]

/-- A path leaves the point of its dart in the marked direction. -/
theorem IsRunTimes.hasDerivWithinAt_codePath (hδ : IsRunTimes o T comp par δ) (d : P.Dart) :
    ∃ r : ℝ, 0 < r ∧
      HasDerivWithinAt (codePath o T comp par δ d) (r • markDir o T comp par d) (Ici 0) 0 := by
  have hr : ∀ e t, HasDerivAt (runPoint T comp par δ e)
      (δ e • proj (deriv (T.curve (comp e)) (par e + t * δ e))) t := fun e t => by
    have h := ((T.comp_contDiff (comp e)).differentiable (by simp)
      (par e + t * δ e)).hasDerivAt.scomp t (((hasDerivAt_id t).mul_const (δ e)).const_add (par e))
    simp only [one_mul] at h
    exact h.fst.prodMk h.snd.snd
  cases hd : o.out d
  · have he : o.out (P.edge d) = true := by rw [o.out_edge, hd]; rfl
    refine ⟨δ (P.edge d), hδ.pos _ he, ?_⟩
    have h : HasDerivAt (fun s => runPoint T comp par δ (P.edge d) (1 - s))
        (-(δ (P.edge d) • proj (deriv (T.curve (comp (P.edge d)))
          (par (P.edge d) + 1 * δ (P.edge d))))) 0 := by
      have h' := (hr (P.edge d) 1).scomp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_sub 1)
        (by simp)
      simpa [Function.comp_def] using h'
    have hc := hδ.comp_edge _ he
    have hsp := hδ.sameParam_edge _ he
    rw [P.edge_edge] at hc hsp
    refine (h.hasDerivWithinAt.congr (fun s _ => by simp [codePath, hd])
      (by simp [codePath, hd])).congr_deriv ?_
    rw [one_mul]
    simp only [markDir, hd, Bool.false_eq_true, if_false, smul_neg]
    rw [← hc] at hsp ⊢
    rw [T.deriv_curve_eq_of_sameParam hsp]
  · refine ⟨δ d, hδ.pos d hd, ?_⟩
    have h := (hr d 0).hasDerivWithinAt (s := Ici 0)
    refine (h.congr (fun s _ => by simp [codePath, hd]) (by simp [codePath, hd])).congr_deriv ?_
    simp [markDir, hd]

/-- A closed component without crossings in the projection. -/
def freeLoop (T : TangleB k l) (j : {j : Fin l // ∀ t, proj (T.circle j t) ∉ T.crossings}) :
    Set (ℝ × ℝ) :=
  range fun t => proj (T.circle j.1 t)

/-- A free loop is closed and connected. -/
theorem isClosed_and_isConnected_freeLoop
    (j : {j : Fin l // ∀ t, proj (T.circle j t) ∉ T.crossings}) :
    IsClosed (freeLoop T j) ∧ IsConnected (freeLoop T j) := by
  have hc : Continuous fun t => proj (T.circle j.1 t) := by
    have h := (T.circle_contDiff j.1).continuous
    exact h.fst.prodMk h.snd.snd
  refine ⟨(Function.Periodic.compact_of_continuous (c := 1) (fun t => ?_) one_ne_zero hc).isClosed,
    isConnected_range hc⟩
  simp only [T.circle_periodic j.1 t]

/-- Different free loops are disjoint. -/
theorem pairwise_disjoint_freeLoop :
    Pairwise fun i j => Disjoint (freeLoop T i) (freeLoop T j) := by
  intro i j hij
  refine disjoint_left.2 ?_
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  have h := eq_of_proj_eq_of_notMem
    (curve_mem_carrier_of_mem_familyDomain T (x := Sum.inr i.1) (t := s) (mem_univ _))
    (curve_mem_carrier_of_mem_familyDomain T (x := Sum.inr j.1) (t := t) (mem_univ _))
    ht.symm (i.2 s)
  exact hij (Subtype.ext (Sum.inr_injective (T.curve_eq_imp (mem_univ _) (mem_univ _) h).1))

/-- A free loop meets no crossing. -/
theorem disjoint_freeLoop_crossings
    (j : {j : Fin l // ∀ t, proj (T.circle j t) ∉ T.crossings}) :
    Disjoint (freeLoop T j) T.crossings :=
  disjoint_left.2 (by rintro _ ⟨t, rfl⟩; exact j.2 t)

/-- A free loop meets no path. -/
theorem IsRunTimes.codePath_notMem_freeLoop (hδ : IsRunTimes o T comp par δ)
    (hm : P.IsMarking o T comp par)
    (j : {j : Fin l // ∀ t, proj (T.circle j t) ∉ T.crossings}) (d : P.Dart) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : codePath o T comp par δ d s ∉ freeLoop T j := by
  rintro ⟨t, ht⟩
  obtain ⟨e, he, h⟩ := exists_run o T comp par δ d
  obtain ⟨u, hu, hd⟩ : ∃ u ∈ Icc (0 : ℝ) 1,
      codePath o T comp par δ d s = runPoint T comp par δ e u := by
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · exact ⟨s, hs, h s⟩
    · exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, h s⟩
  rw [hd] at ht
  have hdom := hδ.mem_familyDomain hm he hu
  have h := eq_of_proj_eq_of_notMem
    (curve_mem_carrier_of_mem_familyDomain T (x := Sum.inr j.1) (t := t) (mem_univ _))
    (curve_mem_carrier_of_mem_familyDomain T hdom) ht (j.2 t)
  have hc := (T.curve_eq_imp (x := Sum.inr j.1) (mem_univ _) hdom h).1
  rcases e with x | p
  · refine j.2 (par (Sum.inl x)) ?_
    have hx := hm.proj_markPoint_mem_crossings x
    rw [markPoint, ← hc] at hx
    exact hx
  · obtain ⟨e', hce, -⟩ := hm.exists_endPoint p
    exact Sum.inr_ne_inl (hc.trans hce)

/-- Every component of a tangle is a free loop or has a dart along which it runs out, which for an
arc is at its start. -/
theorem exists_out_dart (hm : P.IsMarking o T comp par) (hT : T.HasGenericProjection)
    (y : Fin k ⊕ Fin l) :
    (∃ j, y = Sum.inr j ∧ ∀ t, proj (T.circle j t) ∉ T.crossings) ∨
      ∃ d, o.out d = true ∧ comp d = y ∧ ∀ i, y = Sum.inl i → par d = 0 := by
  rcases y with i | j
  · right
    have hdart : ∃ p, markPoint T comp par (Sum.inr p) = T.endPoint (i, false) := by
      rcases (T.endPoint_mem_endLines (i, false)).2.2.2 with h | h
      · obtain ⟨q, hq⟩ := hm.2.2.2.2.2.2.2.2.1 _ h
        exact ⟨Sum.inl q, hq⟩
      · obtain ⟨q, hq⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.1 _ h
        exact ⟨Sum.inr q, hq⟩
    obtain ⟨p, hp⟩ := hdart
    obtain ⟨e, hc, hpar, ho, he, -⟩ := hm.exists_endPoint p
    have hei : e = (i, false) := T.endPoint_injective (he.symm.trans hp)
    subst hei
    exact ⟨Sum.inr p, ho, hc, fun _ _ => by simpa using hpar⟩
  · by_cases h : ∀ t, proj (T.circle j t) ∉ T.crossings
    · exact .inl ⟨j, rfl, h⟩
    · right
      push Not at h
      obtain ⟨t, ht⟩ := h
      obtain ⟨x, hx, ho⟩ := hm.exists_markPoint_eq hT (p := T.circle j t)
        (curve_mem_carrier_of_mem_familyDomain T (x := Sum.inr j) (t := t) (mem_univ _)) ht true
      refine ⟨Sum.inl x, ho, ?_, fun i hi => (Sum.inr_ne_inl hi).elim⟩
      exact (T.curve_eq_imp (y := Sum.inr j) (t := t) (hm.par_mem_familyDomain _) (mem_univ _)
        hx).1

/-- The paths and the free loops fill the projection of the tangle. -/
theorem IsRunTimes.exists_codePath_eq (hδ : IsRunTimes o T comp par δ)
    (hm : P.IsMarking o T comp par) (hT : T.HasGenericProjection) {q : ℝ × ℝ}
    (hq : q ∈ proj '' T.carrier) :
    (∃ d, ∃ s ∈ Icc (0 : ℝ) 1, codePath o T comp par δ d s = q) ∨ ∃ j, q ∈ freeLoop T j := by
  classical
  obtain ⟨_, hp, rfl⟩ := hq
  obtain ⟨y, t, ht, rfl⟩ := T.mem_carrier_iff_comp.1 hp
  rcases exists_out_dart hm hT y with ⟨j, rfl, hj⟩ | ⟨d₀, hd₀, hc₀, hp₀⟩
  · exact .inr ⟨⟨j, hj⟩, t, rfl⟩
  left
  -- the greatest start of a run, shifted by a period, that is not after `t`
  let lift : P.Dart → ℤ := fun d => y.elim (fun _ => 0) fun _ => ⌊t - par d⌋
  have hlift : ∀ d i, y = Sum.inl i → lift d = 0 := fun d i hi => by subst hi; rfl
  let S : Finset P.Dart := Finset.univ.filter fun d =>
    o.out d = true ∧ comp d = y ∧ par d + lift d ≤ t
  have hne : S.Nonempty := by
    refine ⟨d₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hd₀, hc₀, ?_⟩⟩
    rcases y with i | j
    · simpa [lift, hp₀ i rfl] using ht.1
    · simp only [lift, Sum.elim_inr]
      linarith [Int.floor_le (t - par d₀)]
  obtain ⟨d, hdS, hmax⟩ := S.exists_max_image (fun d => par d + lift d) hne
  obtain ⟨-, hd, hc, hle⟩ := Finset.mem_filter.1 hdS
  have hgt : ∀ e, o.out e = true → comp e = y → ∀ z : ℤ, (∀ i, y = Sum.inl i → z = 0) →
      par e + z ≤ t → par e + z ≤ par d + lift d := by
    intro e he hce z hz hzt
    have hzl : (z : ℝ) ≤ lift e ∧ par e + lift e ≤ t := by
      rcases y with i | j
      · simpa [lift, hz i rfl] using hzt
      · refine ⟨?_, ?_⟩
        · exact_mod_cast Int.le_floor.2 (by linarith)
        · simp only [lift, Sum.elim_inr]
          linarith [Int.floor_le (t - par e)]
    linarith [hzl.1, hmax e (Finset.mem_filter.2 ⟨Finset.mem_univ _, he, hce, hzl.2⟩)]
  have hlt : t ≤ par d + lift d + δ d := by
    by_contra hcon
    push Not at hcon
    have hce := (hδ.comp_edge d hd).trans hc
    obtain ⟨z, hz, hz0⟩ := exists_int_of_sameParam (hδ.sameParam_edge d hd)
    rw [hc] at hz0
    have hedge : o.out (P.edge d) = false := by rw [o.out_edge, hd]; rfl
    rcases he : P.edge d with x | p
    · rw [he] at hce hz hedge
      have ho : o.out (Sum.inl (P.opp x)) = true := by rw [o.out_opp, hedge]; rfl
      have := hgt _ ho ((hm.1 x).1.trans hce) (lift d - z)
        (fun i hi => by rw [hlift d i hi, hz0 i hi, sub_zero])
        (by rw [(hm.1 x).2, hz]; push_cast; linarith)
      rw [(hm.1 x).2, hz] at this
      push_cast at this
      linarith [hδ.pos d hd]
    · rw [he] at hce hz hedge
      obtain ⟨e, hc', hp', ho', -, -⟩ := hm.exists_endPoint p
      have hi : y = Sum.inl e.1 := hce.symm.trans hc'
      rw [hlift d _ hi, Int.cast_zero, add_zero] at hcon
      rw [hz0 _ hi, Int.cast_zero, add_zero, hp'] at hz
      rw [hedge] at ho'
      have he2 : e.2 = true := by cases h : e.2 <;> simp [h] at ho' ⊢
      rw [he2, if_pos rfl] at hz
      linarith [ht.2]
  have hpos := hδ.pos d hd
  refine ⟨d, (t - (par d + lift d)) / δ d, ⟨div_nonneg (by linarith) hpos.le,
    (div_le_one hpos).2 (by linarith)⟩, ?_⟩
  rw [codePath, if_pos hd, runPoint, div_mul_cancel₀ _ hpos.ne', hc]
  refine congrArg proj (T.curve_eq_of_sameParam (sameParam_of_int (z := -lift d) ?_ fun i hi => ?_))
  · push_cast; ring
  · rw [hlift d i hi, neg_zero]

/-- An increasing list of `n` numbers among `1, …, n` is `1, …, n`; so the end points of a code
sit at `1, 2, …` when those of its tangle do. -/
theorem eq_succ_of_strictMono {n : ℕ} {f : Fin n → ℝ} (hf : StrictMono f)
    (h : ∀ i, ∃ j : Fin n, f i = (j : ℝ) + 1) (i : Fin n) : f i = (i : ℝ) + 1 := by
  choose g hg using h
  have hg' : StrictMono g := fun x y hxy => by
    have := hf hxy
    rw [hg x, hg y] at this
    exact Fin.lt_def.2 (by exact_mod_cast (show ((g x : ℕ) : ℝ) < (g y : ℕ) by linarith))
  have : g = id := (StrictMono.range_inj hg' strictMono_id).1 (by
    rw [range_id]
    exact (Finite.injective_iff_surjective.1 hg'.injective).range_eq)
  rw [hg i, this, id]

end Export
