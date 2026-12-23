/-
The plane diagram of a code with a curl.
-/
import Canon.Lemmas.Diagram.CurlUnique
import Canon.Lemmas.Diagram.FramedTrade
import Canon.Lemmas.Diagram.MoveLink
import Canon.Lemmas.Diagram.PlaneCode
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Diagram.PresentsMoves
import Mathlib.Geometry.Manifold.Sheaf.Basic

/-!
# The plane diagram of a code with a curl

## Main results

* `Diagram.PD.IsMarking.congr_out`
* `Diagram.PD.fst_eq_of_componentOf_eq_curl`
* `Diagram.PD.IsMarking.exists_curl_marking`
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PD

/-- A marking depends on the orientation only through the directions of the darts. -/
theorem IsMarking.congr_out {k : ℕ} {P : PD} {o o' : P.Orientation} {D : PlaneDiagram k}
    {comp : P.Dart → Fin k} {par : P.Dart → ℝ} (h : P.IsMarking o D comp par)
    (ho : ∀ d, o'.out d = o.out d) : P.IsMarking o' D comp par := by
  simpa only [IsMarking, ho] using h

/-- A curl whose outer darts are joined to each other is a component of its own. -/
theorem fst_eq_of_componentOf_eq_curl {D : PD} {d : D.Dart} (hd : D.edge d = D.rot d)
    (h : D.edge (D.opp d) = D.opp (D.rot d)) {w : D.Dart}
    (hw : D.componentOf w = D.componentOf d) : w.1 = d.1 := by
  have hclose : ∀ u : D.Dart, u.1 = d.1 → (D.edge u).1 = d.1 := by
    rintro ⟨c, j⟩ (rfl : c = d.1)
    have key : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 1 + 2 := by decide
    rcases key d.2 j with e | e | e | e <;> subst e
    · show (D.edge d).1 = d.1
      rw [hd]
      rfl
    · show (D.edge (D.rot d)).1 = d.1
      rw [← hd, D.edge_edge]
    · show (D.edge (D.opp d)).1 = d.1
      rw [h]
      rfl
    · show (D.edge (D.opp (D.rot d))).1 = d.1
      rw [← h, D.edge_edge]
      rfl
  have key : ∀ u v : D.Dart, D.componentSetoid u v → (u.1 = d.1 ↔ v.1 = d.1) := fun u v huv => by
    refine Relation.EqvGen.rec ?_ (fun _ => Iff.rfl) (fun _ _ _ ih => ih.symm)
      (fun _ _ _ _ _ ih ih' => ih.trans ih') huv
    rintro a b (rfl | rfl)
    · exact ⟨hclose a, fun hb => by simpa only [D.edge_edge] using hclose _ hb⟩
    · exact Iff.rfl
  exact (key w d (Quotient.exact (Sum.inl_injective hw))).2 rfl

/-- **The plane diagram of a code with a curl.**  Let the labelled code `X` be read off the plane
diagram `D`, each dart labelled by its curve, and let the labelled code `Y` be `X` with a curl
added.  Then `Y` is read off, each dart labelled by its curve, a plane diagram with the same
links as `D`. -/
theorem IsMarking.exists_curl_marking {k : ℕ} {X Y : LabelledCode (Fin k)} {D : PlaneDiagram k}
    {comp : X.code.Dart → Fin k} {par : X.code.Dart → ℝ}
    (hm : X.code.IsMarking X.orient D comp par) (hX : ∀ z, X.dartLabel z = comp z)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : D.IsProjectionOf L) {d : Y.code.Dart} (hd : Y.code.edge d = Y.code.rot d)
    {f : X.code.Crossing → Y.code.Crossing} {r : X.code.Crossing → ZMod 4}
    (hE : Y.code.ErasesVia [d.1] X.code f r)
    (ht : ∀ z : X.code.Dart, Y.track (f z.1, z.2 + r z.1) = X.track z) :
    ∃ (D' : PlaneDiagram k) (comp' : Y.code.Dart → Fin k) (par' : Y.code.Dart → ℝ),
      (∀ L, D.IsDiagramOf L ↔ D'.IsDiagramOf L) ∧
        Y.code.IsMarking Y.orient D' comp' par' ∧ ∀ z, Y.dartLabel z = comp' z := by
  obtain ⟨i, hi⟩ : ∃ i, i = Y.dartLabel d := ⟨_, rfl⟩
  have hout : ∀ z : X.code.Dart, Y.orient.out (f z.1, z.2 + r z.1) = X.orient.out z :=
    fun z => congrArg Prod.fst (ht z)
  have hlab : ∀ z : X.code.Dart, Y.dartLabel (f z.1, z.2 + r z.1) = comp z :=
    fun z => (congrArg Prod.snd (ht z)).trans (hX z)
  -- where the kink is put: the parameters `u₀ < u < u₁` of the curve `i`
  obtain ⟨u₀, u₁, hu, hw, hfree, hopen⟩ : ∃ u₀ u₁, u₀ < u₁ ∧ u₁ ≤ u₀ + 2 * Real.pi ∧
      (∀ u ∈ Set.Ioo u₀ u₁, D i u ∉ D.crossings) ∧
      ∀ y, Y.code.edge (Y.code.opp d) = (f y.1, y.2 + r y.1) →
        X.orient.out (if Y.orient.out d then y else X.code.edge y) = true ∧
          comp (if Y.orient.out d then y else X.code.edge y) = i ∧
            par (if Y.orient.out d then y else X.code.edge y) = u₀ := by
    rcases hE.curl_cases hd with ⟨h23, -, -⟩ | ⟨y, hy, hy', -, -⟩
    · refine ⟨0, 1, one_pos, by linarith [Real.two_le_pi], fun u _ hcr => ?_, fun y hy => ?_⟩
      · obtain ⟨z, hz, -⟩ := hm.exists_dart hcr true
        have h := Y.label_injective ((hlab z).trans (hz.1.trans hi))
        exact (hE.2.2.1 d.1).1 (List.mem_singleton_self _) z.1
          (fst_eq_of_componentOf_eq_curl hd h23 h)
      · rw [h23] at hy
        exact absurd (congrArg Prod.fst hy).symm ((hE.2.2.1 d.1).1 (List.mem_singleton_self _) y.1)
    · have hcy : comp y = i := by
        rw [← hlab, ← hy, hi]
        show Y.label _ = Y.label _
        rw [Y.code.componentOf_edge_eq, Y.code.componentOf_opp_eq]
      have hcy' : comp (X.code.edge y) = i := by
        rw [← hX, ← hcy, ← hX]
        exact congrArg X.label (X.code.componentOf_edge_eq y)
      have ho : X.orient.out y = Y.orient.out d := by
        rw [← hout, ← hy, Y.orient.out_edge, Y.orient.out_opp, Bool.not_not]
      have hx : X.orient.out (if Y.orient.out d then y else X.code.edge y) = true ∧
          comp (if Y.orient.out d then y else X.code.edge y) = i := by
        cases hb : Y.orient.out d
        · exact ⟨by simp [X.orient.out_edge, ho, hb], by simpa using hcy'⟩
        · exact ⟨by simp [ho, hb], by simpa using hcy⟩
      obtain ⟨δ, hδ, -, hfree⟩ := hm.2.2.2.2.2.1 _ hx.1
      rw [hx.2] at hfree
      generalize hx0 : (if Y.orient.out d then y else X.code.edge y) = x at hx hfree
      have hδ2 : δ ≤ 2 * Real.pi := by
        by_contra hlt
        refine hfree _ ⟨Real.two_pi_pos, not_le.1 hlt⟩ ?_
        rw [D.periodic i, ← hx.2]
        exact hm.mem_crossings x
      refine ⟨par x, par x + δ, by linarith, by linarith,
        fun u hu => by simpa using hfree (u - par x) ⟨by linarith [hu.1], by linarith [hu.2]⟩,
        fun y' hy2 => ?_⟩
      have hyy : y' = y := by
        have h := hy2.symm.trans hy
        have e1 : y'.1 = y.1 := hE.2.1 (congrArg Prod.fst h)
        have e2 := congrArg Prod.snd h
        simp only [e1] at e2
        exact Prod.ext e1 (add_right_cancel e2)
      rw [hyy, hx0]
      exact ⟨hx.1, hx.2, rfl⟩
  -- the kink
  obtain ⟨l, hl⟩ : ∃ l, l = (u₀ + u₁) / 2 := ⟨_, rfl⟩
  have hlc : D i l ∉ D.crossings := hfree l ⟨by linarith, by linarith⟩
  have hη : (0 : ℝ) < (u₁ - u₀) / 2 := by linarith
  obtain ⟨ε₁, hε₁, hkink⟩ := D.exists_pos_forall_addsKink i l hlc hη
  have hh : (if Y.orient.out d then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
  obtain ⟨fo, hfo⟩ : ∃ fo, fo = Y.code.isOver (if Y.orient.out d then d else Y.code.rot d) :=
    ⟨_, rfl⟩
  have hμ : (if fo then (-1 : ℝ) else 1) ≠ 0 := by split_ifs <;> norm_num
  obtain ⟨ε₀, hε₀, hall⟩ := exists_isKinkedAt hL i (l := l)
    (fun j t hjt => by
      by_contra hne
      exact hlc (D.mem_crossings hjt.symm fun h => hne h.symm))
    hh hμ (half_pos hε₁)
  obtain ⟨-, -, D', x₀, -, -, -, -, -, hkat, hdet, hover⟩ :=
    hall (min ε₀ (ε₁ / 4)) (lt_min hε₀ (by positivity)) (min_le_left _ _)
  obtain ⟨rd, a, b, hk, -, ha, hb⟩ := hkink D' _ _ _ _
    (by linarith [min_le_right ε₀ (ε₁ / 4)]) (half_lt_self hε₁) hkat
  generalize l - x₀ = s at hk hdet hover
  generalize l + x₀ = t at hk hdet
  -- a code of the kinked diagram
  obtain ⟨Z, comp₂, par₂, hm₂, hZ, -⟩ :=
    D'.exists_isCodeOf (ℓ := (id : Fin k → Fin k)) Function.injective_id
  obtain ⟨d₂, hd₂, ho₂, hfo₂, f₂, r₂, hE₂, hdir, hsame⟩ :=
    hk.exists_curl_of_isMarking hm hm₂ (ccw := Y.orient.out d) (firstOver := fo)
      (by rw [hdet]; split_ifs with h <;> simp [h])
      (by rw [hover]; cases fo <;> norm_num)
  have ht₂ : ∀ z : X.code.Dart, Z.track (f₂ z.1, z.2 + r₂ z.1) = X.track z := fun z =>
    Prod.ext (hdir z.1 z.2) ((hZ _).trans ((hsame z.1 z.2).1.symm.trans (hX z).symm))
  -- a dart of the kink that leaves it
  obtain ⟨ds, hds, hdso⟩ := hm₂.exists_dart hk.apply_mem_crossings true
  have hne : ¬ SameParam i i s t := fun h => hk.lt.ne (PlaneDiagram.eq_of_sameParam_of_mem_Icc
    hk.lt_add_two_pi (Set.Ioo_subset_Icc_self hk.mem_Ioo.1)
    (Set.Ioo_subset_Icc_self hk.mem_Ioo.2) h)
  have hold : ∀ z : X.code.Dart,
      D' (comp₂ (f₂ z.1, z.2 + r₂ z.1)) (par₂ (f₂ z.1, z.2 + r₂ z.1)) ∈ D.crossings := fun z => by
    rw [← D'.apply_eq_of_sameParam (hsame z.1 z.2)]
    have hz := hm.mem_crossings z
    rw [(hk.1.1 _ _ fun hO => hk.notMem_crossings_of_mem_closedBall
      ((hk.1.2.1.1 _ _).2 hO.onArc) hz).1]
    exact hz
  have hdsc : ds.1 = d₂.1 := by
    refine List.mem_singleton.1 ((hE₂.2.2.1 _).2 fun x hx => hk.apply_notMem_crossings ?_)
    have h := hold (x, ds.2 - r₂ x)
    rw [show ((f₂ x, ds.2 - r₂ x + r₂ x) : Z.code.Dart) = ds from
      Prod.ext hx (sub_add_cancel _ _)] at h
    rwa [D'.apply_eq_of_sameParam hds] at h
  have hcomp₂ : ∀ w : Z.code.Dart, w.1 = d₂.1 → comp₂ w = i := by
    intro w hw
    have h : D' (comp₂ w) (par₂ w) = D' i s := by
      rw [← D'.apply_eq_of_sameParam hds, hm₂.apply_dart_eq w, hm₂.apply_dart_eq ds, hw, hdsc]
    rcases D'.sameParam_or_sameParam hk.apply_eq h hne with h1 | h1 <;> exact h1.1
  -- the two curls have the same place
  have hplace : ∀ z : X.code.Dart, Z.code.edge (Z.code.opp d₂) = (f₂ z.1, z.2 + r₂ z.1) ↔
      Y.code.edge (Y.code.opp d) = (f z.1, z.2 + r z.1) := by
    rcases hE.curl_cases hd with ⟨h23, -, -⟩ | ⟨y, hy, -, -, -⟩
    · intro z
      refine iff_of_false (fun h => ?_) fun h => ?_
      · have h1 : comp z = i := by
          have h2 := congrArg comp₂ h
          have h3 : comp₂ (Z.code.edge (Z.code.opp d₂)) = comp₂ d₂ := by
            refine (hZ _).symm.trans (Eq.trans ?_ (hZ _))
            show Z.label _ = Z.label _
            rw [Z.code.componentOf_edge_eq, Z.code.componentOf_opp_eq]
          exact (hsame z.1 z.2).1.trans (h2.symm.trans (h3.trans (hcomp₂ d₂ rfl)))
        have h4 := Y.label_injective ((hlab z).trans (h1.trans hi))
        exact (hE.2.2.1 d.1).1 (List.mem_singleton_self _) z.1
          (fst_eq_of_componentOf_eq_curl hd h23 h4)
      · rw [h23] at h
        exact (hE.2.2.1 d.1).1 (List.mem_singleton_self _) z.1 (congrArg Prod.fst h).symm
    obtain ⟨hxo, hxc, hxp⟩ := hopen y hy
    have hedge : Z.code.edge (f₂ (if Y.orient.out d then y else X.code.edge y).1,
        (if Y.orient.out d then y else X.code.edge y).2 +
          r₂ (if Y.orient.out d then y else X.code.edge y).1) = Z.code.opp ds := by
      generalize (if Y.orient.out d then y else X.code.edge y) = x at hxo hxc hxp
      have hs := hk.mem_Ioo.1
      refine hm₂.edge_eq_of_forall_notMem (i := i) (w := u₀) (v := s) ((hdir x.1 x.2).trans hxo)
        (by have h := (hsame x.1 x.2).symm; rw [hxc, hxp] at h; exact h)
        (by rw [hm₂.comp_opp, hm₂.par_opp]; exact hds)
        (by rw [Z.orient.out_opp, hdso]; rfl) (by linarith [hs.1]) fun u hu' hcr => ?_
      have hu₁ : u < u₁ := by linarith [hu'.2, hk.lt, hk.mem_Ioo.2.2]
      rw [hk.crossings_eq] at hcr
      rcases hcr with hcr | hcr
      · have hut : t < u + 2 * Real.pi := by linarith [hu'.1, hk.mem_Ioo.2.2]
        rcases D'.sameParam_or_sameParam hk.apply_eq hcr hne with h1 | h1
        · exact hu'.2.ne (PlaneDiagram.eq_of_sameParam_of_mem_Icc hut
            ⟨le_rfl, (hu'.2.trans hk.lt).le⟩ ⟨hu'.2.le, hk.lt.le⟩ h1)
        · exact (hu'.2.trans hk.lt).ne (PlaneDiagram.eq_of_sameParam_of_mem_Icc hut
            ⟨le_rfl, (hu'.2.trans hk.lt).le⟩ ⟨(hu'.2.trans hk.lt).le, le_rfl⟩ h1)
      · by_cases hO : PlaneDiagram.InArc i a b i u
        · exact hk.notMem_crossings_of_mem_closedBall
            (Metric.ball_subset_closedBall ((hk.1.2.2.2 i u).2 hO)) hcr
        · rw [(hk.1.1 i u hO).1] at hcr
          exact hfree u ⟨hu'.1, hu₁⟩ hcr
    -- the outer dart that runs into the kink
    have houter : Z.code.opp ds =
        if Y.orient.out d then Z.code.opp d₂ else Z.code.opp (Z.code.rot d₂) := by
      have hds' : (Z.code.edge (Z.code.opp ds)).1 ≠ d₂.1 := by
        rw [← hedge, Z.code.edge_edge]
        exact (hE₂.2.2.1 _).1 (List.mem_singleton_self _) _
      have key : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 1 + 2 := by decide
      have hor : Z.orient.out (Z.code.rot d₂) = !Z.orient.out d₂ := by
        rw [← hd₂, Z.orient.out_edge]
      have hof : Z.orient.out (Z.code.opp ds) = false := by rw [Z.orient.out_opp, hdso]; rfl
      rcases key d₂.2 (Z.code.opp ds).2 with e | e | e | e
      · exact absurd (by rw [show Z.code.opp ds = d₂ from Prod.ext hdsc e, hd₂]; rfl) hds'
      · exact absurd (by rw [show Z.code.opp ds = Z.code.rot d₂ from Prod.ext hdsc e, ← hd₂,
          Z.code.edge_edge]) hds'
      · have e' : Z.code.opp ds = Z.code.opp d₂ := Prod.ext hdsc e
        rw [e', Z.orient.out_opp, ho₂] at hof
        rw [e', if_pos (by simpa using hof)]
      · have e' : Z.code.opp ds = Z.code.opp (Z.code.rot d₂) := Prod.ext hdsc e
        rw [e', Z.orient.out_opp, hor, ho₂, Bool.not_not] at hof
        rw [e', if_neg (by simp [hof])]
    rw [houter] at hedge
    have hy₂ : Z.code.edge (Z.code.opp d₂) = (f₂ y.1, y.2 + r₂ y.1) := by
      rcases hE₂.curl_cases hd₂ with ⟨h23, -, -⟩ | ⟨y₂, hz, hz', -, -⟩
      · have h := congrArg Z.code.edge hedge
        rw [Z.code.edge_edge] at h
        refine absurd (congrArg Prod.fst h) ?_
        split_ifs at h ⊢ with hb <;>
          first
          | (rw [h23]; exact (hE₂.2.2.1 _).1 (List.mem_singleton_self _) _)
          | (rw [← h23, Z.code.edge_edge]; exact (hE₂.2.2.1 _).1 (List.mem_singleton_self _) _)
      · split_ifs at hedge with hb
        · rw [← hedge, Z.code.edge_edge]
        · have h := congrArg Z.code.edge hedge
          rw [Z.code.edge_edge, hz'] at h
          have e1 : (X.code.edge y₂).1 = (X.code.edge y).1 :=
            hE₂.2.1 (congrArg Prod.fst h).symm
          have e2 := congrArg Prod.snd h
          simp only [e1] at e2
          have e3 : X.code.edge y₂ = X.code.edge y := Prod.ext e1 (add_right_cancel e2).symm
          rw [hz, (Function.Involutive.injective X.code.edge_edge) e3]
    intro z
    rw [hy₂, hy]
    constructor <;> intro h
    · have e1 : y.1 = z.1 := hE₂.2.1 (congrArg Prod.fst h)
      have e2 := congrArg Prod.snd h
      simp only [e1] at e2
      rw [Prod.ext e1 (add_right_cancel e2)]
    · have e1 : y.1 = z.1 := hE.2.1 (congrArg Prod.fst h)
      have e2 := congrArg Prod.snd h
      simp only [e1] at e2
      rw [Prod.ext e1 (add_right_cancel e2)]
  -- the code with the curl is a relabelling of this code
  have hov : Z.code.isOver d₂ = Y.code.isOver d := by
    have e2 : Z.code.isOver (Z.code.rot d₂) = !Z.code.isOver d₂ := Z.code.isOver_rot _ _
    have e1 : Y.code.isOver (Y.code.rot d) = !Y.code.isOver d := Y.code.isOver_rot _ _
    rw [ho₂] at hfo₂
    cases hb : Y.orient.out d <;> rw [hb] at hfo₂ hfo <;> simp only [if_true, if_false,
      Bool.false_eq_true, e1, e2] at hfo₂ hfo <;> rw [hfo] at hfo₂
    · exact Bool.not_inj hfo₂
    · exact hfo₂
  obtain ⟨hl', E, ρ, h1, h2, h3⟩ := isoTracking_of_curl hd₂ hd hE₂ hE ht₂ ht
    (Prod.ext ho₂ ((hZ d₂).trans ((hcomp₂ d₂ rfl).trans hi))) hov hplace
  have hv : Z.code.IsIsoVia Y.code E ρ := ⟨hl', h1, h2⟩
  refine ⟨D', _, _, fun L => hk.isDiagramOf_iff L,
    (hv.isMarking hm₂).congr_out fun w => ?_, fun w => ?_⟩
  · rw [hv.mapOrientation_out_apply]
    have h := h3 (hv.dartEquiv.symm w).1 (hv.dartEquiv.symm w).2
    rw [hv.dartEquiv_symm_apply w.1 w.2] at h
    simp only [Equiv.apply_symm_apply, sub_add_cancel] at h
    exact congrArg Prod.fst h
  · have h := h3 (hv.dartEquiv.symm w).1 (hv.dartEquiv.symm w).2
    rw [hv.dartEquiv_symm_apply w.1 w.2] at h
    simp only [Equiv.apply_symm_apply, sub_add_cancel] at h
    exact (congrArg Prod.snd h).trans ((hZ _).trans rfl)

end PD

end Diagram
