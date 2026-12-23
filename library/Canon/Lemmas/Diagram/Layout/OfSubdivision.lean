/-
Two arcs of a code pushed across each other, as layouts of one frame.
-/
import Canon.Lemmas.Diagram.Layout.OfMarking
import Canon.Lemmas.Diagram.PresentsErase

/-!
# Two arcs subdivided by a second move

Let the code `Y` have two crossings more than the code `P`, let each of two arcs of `P` pass
through both of them, one arc over the other at both, and let nothing else be new.  A diagram of
`Y` is then a layout of the frame of `P` in which the two arcs are free, the upper one ranked
above the other.  No condition on the faces is needed: it is enough that the ends of each of the
two arcs are joined by other arcs, so that a spanning forest avoids both.

## Main definitions

* `Diagram.PD.IsSubdivision`: the hypotheses on the two codes.

## Main results

* `Diagram.PD.IsSubdivision.exists_layouts`: diagrams of the two codes are layouts of one frame
  whose forest spans, over links isotopic to the given ones with the numbers of the components.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Diagram

namespace PD

variable {k : ℕ}

/-- The crossings of `P` are crossings of `Y` by `f`, with the same directions and over strands,
and the arcs of the leaving darts `d false`, `d true` of `P` pass in `Y` through two further
crossings, at the darts `z b false` and `z b true`, where the arc `d b` is over exactly if
`b != ov` is true; the other arcs are those of `P` and there are no other crossings. -/
structure IsSubdivision {P Y : PD} (o : P.Orientation) (o' : Y.Orientation)
    (f : P.Crossing → Y.Crossing) (d : Bool → P.Dart) (z : Bool → Bool → Y.Dart) (ov : Bool) :
    Prop where
  /-- Different crossings stay different. -/
  inj : Function.Injective f
  /-- The old darts keep their directions. -/
  out_old : ∀ a, o'.out (f a.1, a.2) = o.out a
  /-- The old darts keep their over strands. -/
  isOver_old : ∀ a, Y.isOver (f a.1, a.2) = P.isOver a
  /-- The other arcs are kept. -/
  edge_old : ∀ a, o.out a = true → (∀ b, d b ≠ a) →
    Y.edge (f a.1, a.2) = (f (P.edge a).1, (P.edge a).2)
  /-- The two arcs pass through the two new crossings. -/
  chain : ∀ b, o.out (d b) = true ∧ Y.edge (f (d b).1, (d b).2) = z b false ∧
    Y.edge (Y.opp (z b false)) = z b true ∧
    Y.edge (Y.opp (z b true)) = (f (P.edge (d b)).1, (P.edge (d b)).2)
  /-- The two arcs are different. -/
  ne : d false ≠ d true
  /-- The darts `z b i` lie at crossings that are not old. -/
  new : ∀ b i a, (z b i).1 ≠ f a
  /-- One arc is over the other at both new crossings. -/
  over : ∀ b i, Y.isOver (z b i) = (b != ov)
  /-- Every dart at a new crossing is on one of the two arcs. -/
  cover : ∀ w : Y.Dart, (∀ a, w.1 ≠ f a) → ∃ b i, w = z b i ∨ w = Y.opp (z b i)

/-- Two consecutive arcs of a course through darts outside `S`, and the arc after them: nothing
of `S` lies between. -/
theorem IsCourse.exists_two_steps {P : PD} {o : P.Orientation} {comp : P.Dart → Fin k}
    {par : P.Dart → ℝ} (h : IsCourse o comp par) (S : Set P.Dart) {d z₁ z₂ d' : P.Dart}
    (hd : o.out d = true) (h1 : P.edge d = z₁) (h2 : P.edge (P.opp z₁) = z₂)
    (h3 : P.edge (P.opp z₂) = d') (hS₁ : z₁ ∉ S ∧ P.opp z₁ ∉ S)
    (hS₂ : z₂ ∉ S ∧ P.opp z₂ ∉ S) :
    ∃ u₁ u₂ u₃ : ℝ, par d < u₁ ∧ u₁ < u₂ ∧ u₂ < u₃ ∧
      SameParam (comp z₁) (comp d) (par z₁) u₁ ∧ SameParam (comp z₂) (comp d) (par z₂) u₂ ∧
      SameParam (comp d') (comp d) (par d') u₃ ∧
      ∀ t ∈ Ioo (par d) u₃, ∀ e ∈ S, ¬ SameParam (comp e) (comp d) (par e) t := by
  have hb : o.out (P.opp z₁) = true := by rw [o.out_opp, ← h1, o.out_edge, hd]; rfl
  have hb' : o.out (P.opp z₂) = true := by rw [o.out_opp, ← h2, o.out_edge, hb]; rfl
  obtain ⟨a, ha, hsa, hfa⟩ := h.step d hd
  obtain ⟨b, hb₀, hsb, hfb⟩ := h.step _ hb
  obtain ⟨c, hc₀, hsc, hfc⟩ := h.step _ hb'
  rw [h1] at hsa
  rw [h2, (h.opp _).1, (h.opp _).2] at hsb
  rw [(h.opp _).1, (h.opp _).2] at hfb hfc
  rw [h3, (h.opp _).1, (h.opp _).2] at hsc
  have s1 : SameParam (comp z₁) (comp d) (par z₁) (par d + a) := hsa
  have s2 : SameParam (comp z₂) (comp d) (par z₂) (par d + a + b) := hsb.trans (s1.add_right b)
  refine ⟨par d + a, par d + a + b, par d + a + b + c, by linarith, by linarith, by linarith, s1,
    s2, hsc.trans (s2.add_right c), fun t ht e he hs => ?_⟩
  rcases lt_trichotomy t (par d + a) with hlt | rfl | hgt
  · refine hfa (t - par d) ⟨by linarith [ht.1], by linarith⟩ e ?_
    rwa [add_sub_cancel]
  · rcases h.eq_or_eq_opp (hs.trans s1.symm) with rfl | rfl
    exacts [hS₁.1 he, hS₁.2 he]
  rcases lt_trichotomy t (par d + a + b) with hlt | rfl | hgt'
  · refine hfb (t - (par d + a)) ⟨by linarith, by linarith⟩ e (hs.trans ?_)
    have := (s1.add_right (t - (par d + a))).symm
    rwa [add_sub_cancel] at this
  · rcases h.eq_or_eq_opp (hs.trans s2.symm) with rfl | rfl
    exacts [hS₂.1 he, hS₂.2 he]
  · refine hfc (t - (par d + a + b)) ⟨by linarith, by linarith [ht.2]⟩ e (hs.trans ?_)
    have := (s2.add_right (t - (par d + a + b))).symm
    rwa [add_sub_cancel] at this

/-- A renumbering of the circles that carries one course to another comes with changes of
parameter. -/
theorem IsCourse.exists_reparam_of_eq {P : PD} {o : P.Orientation} {comp comp' : P.Dart → Fin k}
    {par par' : P.Dart → ℝ} (h : IsCourse o comp par) (h' : IsCourse o comp' par')
    {σ : Equiv.Perm (Fin k)} (hσ : ∀ d, σ (comp d) = comp' d) :
    ∃ φ : Fin k → ℝ → ℝ, (∀ i, IsCircleReparam (φ i)) ∧
      ∀ d, SameParam (σ (comp d)) (comp' d) (φ (comp d) (par d)) (par' d) := by
  obtain ⟨τ, φ, hφ, hplace⟩ := h.exists_reparam h'
  exact ⟨φ, hφ, fun d => ⟨hσ d, (hplace d).2⟩⟩

namespace IsSubdivision

variable {P Y : PD} {o : P.Orientation} {o' : Y.Orientation} {f : P.Crossing → Y.Crossing}
  {d : Bool → P.Dart} {z : Bool → Bool → Y.Dart} {ov : Bool}

/-- What is left of a course of the subdivided code is a course of the old one. -/
theorem isCourse_old (h : IsSubdivision o o' f d z ov) {comp : Y.Dart → Fin k}
    {par : Y.Dart → ℝ} (hm : IsCourse o' comp par) :
    IsCourse o (fun a => comp (f a.1, a.2)) fun a => par (f a.1, a.2) where
  opp a := hm.opp (f a.1, a.2)
  inj a a' hs ho := by
    have h2 := hm.inj _ _ hs (by rw [h.out_old, h.out_old, ho])
    exact Prod.ext (h.inj (congrArg (fun w : Y.Dart => w.1) h2))
      (congrArg (fun w : Y.Dart => w.2) h2)
  step a ha := by
    by_cases hda : ∃ b, d b = a
    · obtain ⟨b, rfl⟩ := hda
      obtain ⟨-, h1, h2, h3⟩ := h.chain b
      obtain ⟨u₁, u₂, u₃, l1, l2, l3, -, -, hs, hfree⟩ :=
        hm.exists_two_steps {w | ∃ a, w.1 = f a} (by rw [h.out_old, ha]) h1 h2 h3
          ⟨fun ⟨a, e⟩ => h.new b false a e, fun ⟨a, e⟩ => h.new b false a e⟩
          ⟨fun ⟨a, e⟩ => h.new b true a e, fun ⟨a, e⟩ => h.new b true a e⟩
      refine ⟨u₃ - par (f (d b).1, (d b).2), by linarith, by rwa [add_sub_cancel],
        fun θ hθ e' => hfree _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ _ ⟨e'.1, rfl⟩⟩
    · push Not at hda
      obtain ⟨δ, hδ, hs, hfree⟩ := hm.step (f a.1, a.2) (by rw [h.out_old, ha])
      rw [h.edge_old a ha hda] at hs
      exact ⟨δ, hδ, hs, fun θ hθ e' => hfree θ hθ _⟩

/-- **Two arcs subdivided by a second move give layouts of one frame**, with a spanning forest,
over links isotopic to the given ones with the numbers of the components, the second one
renumbered by any permutation that carries the curves of the old darts to their curves. -/
theorem exists_layouts (h : IsSubdivision o o' f d z ov) {D D' : PlaneDiagram k}
    {comp : P.Dart → Fin k} {par : P.Dart → ℝ} {comp' : Y.Dart → Fin k} {par' : Y.Dart → ℝ}
    (hm : P.IsMarking o D comp par) (hm' : Y.IsMarking o' D' comp' par')
    (hjoin : ∀ b, Relation.EqvGen (fun c c' : P.Crossing => ∃ a : P.Dart,
      a.1 = c ∧ (P.edge a).1 = c' ∧ ∀ b, a ≠ d b ∧ a ≠ P.edge (d b))
        (d b).1 (P.edge (d b)).1)
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hD : D.IsProjectionOf L) (hD' : D'.IsProjectionOf L') {σ : Equiv.Perm (Fin k)}
    (hσ : ∀ a, σ (comp a) = comp' (f a.1, a.2)) :
    ∃ (F : Layout.Frame k) (η : ℝ) (rank : F.Arc → ℕ)
      (p : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (w : Fin k → ℝ → ℝ)
      (q : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (w' : Fin k → ℝ → ℝ),
      F.IsForest ∧ F.IsSpanning ∧ Layout.IsLayout F η rank p w ∧
        Layout.IsLayout F η rank q w' ∧
        (∃ hp : IsSpatial p w, hp.link.IsotopicB L) ∧
          ∃ hq : IsSpatial q w', hq.link.IsotopicB (L'.reindex σ) := by
  classical
  set hc := hm.isCourse
  obtain ⟨φ, hφ, hplace⟩ := hc.exists_reparam_of_eq (h.isCourse_old hm'.isCourse) hσ
  let arc : Bool → hc.frame.Arc := fun b => Sum.inl ⟨d b, (h.chain b).1⟩
  let G : Layout.Frame k := hc.frame
  have hends : ∀ a : P.Dart, ∀ (ha : o.out a = true),
      G.SameNode (comp (a.1, 0), par (a.1, 0)) (G.endPoint (Sum.inl ⟨a, ha⟩) false) ∧
        G.SameNode (comp ((P.edge a).1, 0), par ((P.edge a).1, 0))
          (G.endPoint (Sum.inl ⟨a, ha⟩) true) := by
    intro a ha
    refine ⟨hc.sameNode_frame ∅ rfl, Layout.Frame.SameNode.trans
      (hc.sameNode_frame ∅ (d := ((P.edge a).1, 0)) (e := P.edge a) rfl) (Or.inl ?_)⟩
    exact (hc.step a ha).choose_spec.2.1
  have hjoin' : ∀ (c c' : P.Crossing), Relation.EqvGen (fun c c' : P.Crossing => ∃ a : P.Dart,
      a.1 = c ∧ (P.edge a).1 = c' ∧ ∀ b, a ≠ d b ∧ a ≠ P.edge (d b)) c c' →
      Relation.EqvGen (fun u v => G.SameNode u v ∨ ∃ a, a ∉ Set.range arc ∧
        SamePoint u (G.endPoint a false) ∧ SamePoint v (G.endPoint a true))
        (comp (c, 0), par (c, 0)) (comp (c', 0), par (c', 0)) := by
    intro c c' hcc
    induction hcc with
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
    | rel c c' hr =>
      obtain ⟨a, rfl, rfl, ha'⟩ := hr
      have go : ∀ a : P.Dart, o.out a = true → (∀ b, a ≠ d b) →
          Relation.EqvGen (fun u v => G.SameNode u v ∨ ∃ a, a ∉ Set.range arc ∧
            SamePoint u (G.endPoint a false) ∧ SamePoint v (G.endPoint a true))
            (comp (a.1, 0), par (a.1, 0)) (comp ((P.edge a).1, 0), par ((P.edge a).1, 0)) := by
        intro a ha hne
        refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (hends a ha).1))
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨Sum.inl ⟨a, ha⟩, ?_,
            SamePoint.refl _, SamePoint.refl _⟩))
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (hends a ha).2))))
        rintro ⟨b, hb⟩
        exact hne b (congrArg Subtype.val (Sum.inl.inj hb)).symm
      cases ha : o.out a
      · have hea : o.out (P.edge a) = true := by rw [o.out_edge, ha]; rfl
        have := go (P.edge a) hea fun b e => (ha' b).2 (by rw [← e, P.edge_edge])
        rw [P.edge_edge] at this
        exact Relation.EqvGen.symm _ _ this
      · exact go a ha fun b => (ha' b).1
  obtain ⟨T, hTX, hT, hT'⟩ := hc.frame.exists_forest_avoiding (Set.range arc) <| by
    rintro _ ⟨b, rfl⟩
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _
      (Relation.EqvGen.rel _ _ (Or.inl (hends (d b) (h.chain b).1).1)))
      (Relation.EqvGen.trans _ _ _ (hjoin' _ _ (hjoin b))
        (Relation.EqvGen.rel _ _ (Or.inl (hends (d b) (h.chain b).1).2)))
  set F : Layout.Frame k := { hc.frame with tree := T }
  -- points over the new darts, pulled back
  have hpull : ∀ b i (u : CirclePoint k),
      SameParam (σ u.1) (comp' (z b i)) (φ u.1 u.2) (par' (z b i)) →
        hc.frame.InArc (arc b) u := by
    intro b i u hu
    obtain ⟨-, h1, h2, h3⟩ := h.chain b
    obtain ⟨u₁, u₂, u₃, l1, l2, l3, s1, s2, -, hfree⟩ :=
      hm'.isCourse.exists_two_steps {w | ∃ a, w.1 = f a} (by rw [h.out_old, (h.chain b).1])
        h1 h2 h3
        ⟨fun ⟨a, e⟩ => h.new b false a e, fun ⟨a, e⟩ => h.new b false a e⟩
        ⟨fun ⟨a, e⟩ => h.new b true a e, fun ⟨a, e⟩ => h.new b true a e⟩
    obtain ⟨v, hv1, hv3, hvs⟩ : ∃ v, par' (f (d b).1, (d b).2) < v ∧ v < u₃ ∧
        SameParam (σ u.1) (comp' (f (d b).1, (d b).2)) (φ u.1 u.2) v := by
      cases i
      · exact ⟨u₁, l1, l2.trans l3, hu.trans s1⟩
      · exact ⟨u₂, l1.trans l2, l3, hu.trans s2⟩
    obtain ⟨hvc, q, hq⟩ := hvs
    obtain ⟨hdc, q', hq'⟩ := hplace (d b)
    have hcu : comp (d b) = u.1 := σ.injective (hdc.trans hvc.symm)
    rw [hcu] at hq'
    obtain ⟨i', t⟩ := u
    dsimp only at hcu hq hq' hvc
    set a := par (d b) + ((q - q' : ℤ) : ℝ) * (2 * Real.pi)
    have hφa : φ i' a = par' (f (d b).1, (d b).2) + q * (2 * Real.pi) := by
      simp only [a, (hφ i').add_int_mul]
      push_cast
      linarith
    refine hc.inArc_frame (h.chain b).1 (a := a)
      ⟨hcu, q' - q, by simp only [a]; push_cast; ring⟩
      ((hφ i').strictMono.lt_iff_lt.1 (by rw [hφa]; linarith)) fun s hs w hw => ?_
    have hs1 : φ i' a < φ i' s := (hφ i').strictMono hs.1
    have hs2 : φ i' s ≤ φ i' t := (hφ i').strictMono.monotone hs.2
    refine hfree (φ i' s - q * (2 * Real.pi)) ⟨by linarith, by linarith⟩ (f w.1, w.2)
      ⟨w.1, rfl⟩ ?_
    refine (hplace w).symm.trans ?_
    obtain ⟨hwc, r, hr⟩ := hw
    refine ⟨(congrArg σ hwc).trans hvc, r + q, ?_⟩
    rw [hwc, show par w = s + r * (2 * Real.pi) by linarith, (hφ i').add_int_mul]
    push_cast
    ring
  -- a margin that keeps the new double points off the prohibited parameters
  have hfreearc : ∀ b, arc b ∉ T := fun b hb => hTX _ hb ⟨b, rfl⟩
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ b i, ¬ F.Prohibited η
      (σ.symm (comp' (z b i)),
        Function.invFun (φ (σ.symm (comp' (z b i)))) (par' (z b i))) := by
    refine eventually_all.2 fun b => eventually_all.2 fun i => ?_
    refine Layout.Frame.InArc.eventually_not_prohibited (F := F) (a := arc b) ?_ (hfreearc b)
    exact hpull b i _ ⟨by simp, 0, by simp [(hφ _).apply_invFun]⟩
  obtain ⟨η, hη, hηz⟩ := (F.eventually_isMargin.and hev).exists
  let rank : hc.frame.Arc → ℕ := fun a =>
    if a = arc false then (if ov then 1 else 0) else (if ov then 0 else 1)
  have harc : arc false ≠ arc true := fun hb =>
    h.ne (congrArg Subtype.val (Sum.inl.inj hb))
  obtain ⟨p, zz, hp, hs, hpe⟩ := hc.exists_layout T hD (σ := 1) (φ := fun _ => id)
    (fun _ => isCircleReparam_id) (fun d => ⟨rfl, 0, by simp⟩) hm.2.1 hm.2.2.1 hm.2.2.2.1 hη
    (rank := rank) fun u v huv hne hpair => absurd
      (hc.isPair_of_doublePoint hm (σ := 1) (φ := fun _ => id)
        (fun _ => isCircleReparam_id) (fun d => ⟨rfl, 0, by simp⟩) huv hne) hpair
  obtain ⟨q, w, hq, hs', hqe⟩ := hc.exists_layout T hD' hφ hplace
    (fun c => hm'.2.1 (f c))
    (fun c => by
      have e1 : P.isOver (c, 1) = P.oddOver c := by rw [P.isOver_eq]; simp
      rw [← e1, ← h.isOver_old (c, 1)]
      exact hm'.isOver_iff (f c, 1))
    (fun c => by
      rw [← h.out_old (c, 0), ← h.out_old (c, 1)]
      exact hm'.2.2.2.1 (f c))
    hη (rank := rank) fun u v huv hne hpair => by
      have hne' : ¬ SameParam (σ u.1) (σ v.1) (φ u.1 u.2) (φ v.1 v.2) := fun hs =>
        hne ((sameParam_reparam_iff hφ).1 ⟨σ.injective hs.1, hs.2⟩)
      have hucr : D' (σ u.1) (φ u.1 u.2) ∈ D'.crossings := ⟨_, _, _, _, rfl, huv.symm, hne'⟩
      obtain ⟨du, ⟨hdu, -⟩, -⟩ := hm'.existsUnique_dart hucr true
      obtain ⟨dv, ⟨hdv, -⟩, -⟩ := hm'.existsUnique_dart (huv ▸ hucr) true
      have hfst : du.1 = dv.1 := by
        rw [hm'.fst_eq_iff, D'.apply_eq_of_sameParam hdu, D'.apply_eq_of_sameParam hdv, huv]
      by_cases hu : ∃ a, du.1 = f a
      · obtain ⟨cu, hcu⟩ := hu
        obtain ⟨du1, au⟩ := du
        obtain ⟨dv1, av⟩ := dv
        dsimp only at hcu hfst
        subst hcu hfst
        exact absurd ((hc.sameNode_of_crossing hφ hplace
          (d := (cu, au)) (e := (cu, av)) rfl hdu.symm hdv.symm).resolve_left hne) hpair
      push Not at hu
      have hv : ∀ a, dv.1 ≠ f a := fun a e => hu a (hfst.trans e)
      obtain ⟨b, i, hbi⟩ := h.cover du hu
      obtain ⟨b', i', hbi'⟩ := h.cover dv hv
      have hsame : ∀ {a : Y.Dart} {b i}, (a = z b i ∨ a = Y.opp (z b i)) →
          SameParam (comp' (z b i)) (comp' a) (par' (z b i)) (par' a) := by
        rintro a b i (rfl | rfl)
        · exact ⟨rfl, 0, by simp⟩
        · exact ⟨(hm'.1 _).1.symm, 0, by simp [(hm'.1 _).2]⟩
      have hisov : ∀ {a : Y.Dart} {b i}, (a = z b i ∨ a = Y.opp (z b i)) →
          Y.isOver a = (b != ov) := by
        rintro a b i (rfl | rfl)
        · exact h.over b i
        · rw [← h.over b i]
          generalize z b i = w
          obtain ⟨c, j⟩ := w
          show Y.isOver (c, j + 2) = Y.isOver (c, j)
          rw [show j + 2 = j + 1 + 1 by ring, Y.isOver_rot, Y.isOver_rot, Bool.not_not]
      have hOu := (hm'.isOver_iff du).trans (D'.over_iff_of_sameParam hdu)
      have hOv := (hm'.isOver_iff dv).trans (D'.over_iff_of_sameParam hdv)
      rw [hisov hbi] at hOu
      rw [hisov hbi'] at hOv
      have hxor := D'.isOver_xor huv hne'
      rw [← hOu, ← hOv] at hxor
      obtain rfl : b' = !b := by
        revert hxor
        cases b <;> cases b' <;> cases ov <;> simp
      have hsu := (hdu.symm.trans (hsame hbi).symm)
      have hsv := (hdv.symm.trans (hsame hbi').symm)
      have hpoint : SamePoint u (σ.symm (comp' (z b i)),
          Function.invFun (φ (σ.symm (comp' (z b i)))) (par' (z b i))) := by
        refine (sameParam_reparam_iff hφ).1 ⟨?_, ?_⟩
        · rw [← σ.symm_apply_apply u.1, hsu.1]
        · obtain ⟨r, hr⟩ := hsu.2
          exact ⟨r, by rw [(hφ _).apply_invFun]; exact hr⟩
      have hstretch : ∀ {g : F.Arc} {l r : ℝ}, F.OnStretch g l r u → F.OnStretch g l r
          (σ.symm (comp' (z b i)),
            Function.invFun (φ (σ.symm (comp' (z b i)))) (par' (z b i))) := by
        rintro g l r ⟨hg, n, hn⟩
        obtain ⟨hc', m, hm⟩ := hpoint
        exact ⟨hc'.symm.trans hg, n + m, by
          push_cast
          rw [show _ + ((n : ℝ) + m) * (2 * Real.pi) = u.2 + n * (2 * Real.pi) by linarith]
          exact hn⟩
      refine ⟨fun hpro => hηz b i (hpro.imp
          (fun ⟨g, hg⟩ => ⟨g, hg.imp hstretch hstretch⟩)
          fun ⟨g, hg, hgs⟩ => ⟨g, hg, hstretch hgs⟩),
        arc b, arc (!b), ?_, hpull b i u hsu, hpull _ _ v hsv, ?_, ?_⟩
      · cases b
        exacts [harc, harc.symm]
      · cases b <;> cases ov <;> simp [rank, harc.symm]
      · rw [← hOv]
        cases b <;> cases ov <;> simp [rank, harc.symm]
  exact ⟨F, η, rank, p, zz, q, w, hT, hT', hp, hq, ⟨hs, hpe⟩, hs', hqe⟩

end IsSubdivision

end PD

end Diagram
