/-
Descent on the crossings with one curve in the graph of essential curves.
-/
import Canon.Lemmas.BordismPresentation.Markings.CurveComplex.LiteralGraph
import Canon.Lemmas.BordismPresentation.Markings.CurveComplex.Proofs.Ambient
import Canon.Lemmas.BordismPresentation.Markings.CurveComplex.Proofs.Bypass

/-!
# Descent on crossings

Let finitely many essential curves be transverse to a curve `y`, each missed by some loop
homotopic to `y`.  While one crosses `y` it is not in minimal position with it, and surgery on a
free segment gives a curve `γ` homotopic to one of them, `v`, a parallel `w` of `v`, and a
parallel of `y`, with fewer crossings: `v – w – γ` leads from `v` to `γ`, and every curve of the
family which misses `v` misses `w` and `γ`.  So a closed walk of these curves is null in the flag
complex, `y` being the apex of a cone at the end, and a curve isotopic to `y` is joined to it by
a walk of isotopic curves.

## Main results

* `BordismPresentation.FlagWalks.exists_rerouted`: rerouting a closed walk.
* `BordismPresentation.CurveComplex.nil_of_avoiding`: null closed walks.
* `BordismPresentation.CurveComplex.exists_walk_of_avoiding`: walks of isotopic curves.
-/

noncomputable section

open Set Function Filter Topology Surface SimpleGraph
open scoped Manifold ContDiff

namespace BordismPresentation.FlagWalks

variable {V : Type*} {G : SimpleGraph V}

/-- **Rerouted walks.**  Let every vertex `a` of `S` be moved over `m a` to `f a`, so that the
squares over the edges in `S` split into triangles.  A closed walk in `S` is null if a walk on
the moved vertices is. -/
theorem exists_rerouted (S : Set V) (m f : V → V) (hm : ∀ a ∈ S, Near G a (m a))
    (hf : ∀ a ∈ S, Near G (m a) (f a))
    (hedge : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → Near G a (m b) ∧ Near G (m a) (m b) ∧
      Near G (m a) (f b) ∧ Near G (f a) (f b)) {u : V} (p : G.Walk u u)
    (hp : ∀ x ∈ p.support, x ∈ S) :
    ∃ p' : G.Walk (f u) (f u), (∀ x ∈ p'.support, x ∈ f '' S) ∧
      (WalkHomotopic (triangleCells G) p' .nil → WalkHomotopic (triangleCells G) p .nil) := by
  suffices h : ∀ {a b : V} (q : G.Walk a b) (hq : ∀ x ∈ q.support, x ∈ S),
      ∃ q' : G.Walk (f a) (f b), (∀ x ∈ q'.support, x ∈ f '' S) ∧
        WalkHomotopic (triangleCells G) q
          ((((stepWalk (hm a (hq a q.start_mem_support))).append
              (stepWalk (hf a (hq a q.start_mem_support)))).append q').append
            ((stepWalk (hf b (hq b q.end_mem_support)).symm).append
              (stepWalk (hm b (hq b q.end_mem_support)).symm))) by
    obtain ⟨p', hS, hp'⟩ := h p hp
    refine ⟨p', hS, fun hnil => hp'.trans ?_⟩
    refine ((hnil.append_left _).append_right _).trans ?_
    rw [Walk.append_nil]
    simp only [Walk.append_assoc]
    rw [← Walk.append_assoc (stepWalk (hm u (hp u p.start_mem_support)))]
    refine (((stepWalk_back _ _).append_left _).append_right _).trans ?_
    rw [Walk.append_nil]
    exact stepWalk_back _ _
  intro a b q
  induction q with
  | @nil a =>
    intro hq
    refine ⟨.nil, fun x hx => ?_, ?_⟩
    · rw [Walk.support_nil, List.mem_singleton] at hx
      exact ⟨a, hq a (by simp), hx.symm⟩
    · refine WalkHomotopic.symm ?_
      rw [Walk.append_nil]
      simp only [Walk.append_assoc]
      rw [← Walk.append_assoc (stepWalk (hm a (hq a (by simp))))]
      refine (((stepWalk_back _ _).append_left _).append_right _).trans ?_
      rw [Walk.append_nil]
      exact stepWalk_back _ _
  | @cons a b c h q ih =>
    intro hq
    have ha : a ∈ S := hq a (List.mem_cons_self ..)
    have hq' : ∀ x ∈ q.support, x ∈ S := fun x hx => hq x (List.mem_cons_of_mem _ hx)
    have hb : b ∈ S := hq' b q.start_mem_support
    obtain ⟨q', hS, hh⟩ := ih hq'
    obtain ⟨h1, h2, h3, h4⟩ := hedge a ha b hb h
    refine ⟨(stepWalk h4).append q', fun x hx => ?_, ?_⟩
    · rw [Walk.mem_support_append_iff] at hx
      rcases hx with hx | hx
      · unfold stepWalk at hx
        split at hx
        · simp only [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hx
          exact ⟨a, ha, hx.symm⟩
        · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hx
          rcases hx with rfl | rfl
          exacts [⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩]
      · exact hS x hx
    · refine (WalkHomotopic.cons h hh).trans ?_
      rw [cons_eq_stepWalk h (.inr h)]
      simp only [Walk.append_assoc]
      refine WalkHomotopic.append_right (WalkHomotopic.append_right
        (WalkHomotopic.append_right ?_ _) _) _
      -- the square over the edge
      refine (((stepWalk_comp (.inr h) (hm b hb) h1).append_right _).trans ?_)
      refine ((stepWalk_comp (hm a ha) h2 h1).symm.append_right _).trans ?_
      rw [← Walk.append_assoc, ← Walk.append_assoc]
      exact ((stepWalk_comp h2 (hf b hb) h3).trans
        (stepWalk_comp (hf a ha) h4 h3).symm).append_left _

end BordismPresentation.FlagWalks

namespace BordismPresentation.CurveComplex

open Canon (SimpleClosedCurve ManifoldOrientation)
open FlagWalks

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A loop homotopic to a curve keeps being one to each curve homotopic to it, and misses what
it missed, in one direction or the other. -/
private theorem avoiding_congr {b b' : SimpleClosedCurve (𝓡 2) F} (h : b'.IsHomotopicTo b)
    {ψ : ℝ → F} (hψ : LoopHomotopic b.toFun ψ) {C : Set F} (hoff : ∀ t, ψ t ∉ C) :
    ∃ ψ', LoopHomotopic b'.toFun ψ' ∧ ∀ t, ψ' t ∉ C := by
  obtain ⟨ε, hε, hh⟩ := h
  exact ⟨fun t => ψ (ε * t), hh.trans (hψ.comp_mul hε), fun t => hoff _⟩

/-- A curve which crosses `y` and is missed by a loop homotopic to `y` is not in minimal position
with it. -/
theorem not_isMinimalWith (o : ManifoldOrientation (𝓡 2) F)
    {a y : SimpleClosedCurve (𝓡 2) F} (ht : a.IsTransverse y) (hx : ¬ Disjoint a.range y.range)
    {ψ : ℝ → F} (hψ : LoopHomotopic y.toFun ψ) (hoff : ∀ t, ψ t ∉ a.range) :
    ¬ (a.IsMinimalWith y ∧ y.IsMinimalWith a) := fun h => by
  have h0 : Ico (0 : ℝ) 1 ∩ ψ ⁻¹' a.range = ∅ := eq_empty_of_forall_notMem fun t ht' => hoff t ht'.2
  have := h.1 ψ hψ
  rw [h0, encard_empty, nonpos_iff_eq_zero, Nat.cast_eq_zero,
    ncard_eq_zero (Canon.finite_inter_range o ht)] at this
  exact hx (disjoint_iff_inter_eq_empty.2 this)

variable [ConnectedSpace F]

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A surface has a simply connected covering. -/
theorem exists_covering : ∃ (E : Type) (_ : TopologicalSpace E) (p : E → F),
    IsCoveringMap p ∧ Surjective p ∧ SimplyConnectedSpace E ∧ LocallyPathConnectedSpace E := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  exact Canon.exists_simplyConnected_covering
    (Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡 2) (M := F))

/-- One step of the descent: a curve of the family crossing `y` is replaced by a homotopic one
reached over a parallel, and `y` by a parallel, with fewer crossings. -/
theorem exists_descent (o : ManifoldOrientation (𝓡 2) F) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {c : κ → SimpleClosedCurve (𝓡 2) F} {y : SimpleClosedCurve (𝓡 2) F}
    (hc : ∀ k, IsEssentialCurve (c k).range) (hy : IsEssentialCurve y.range)
    (ht : ∀ k, (c k).IsTransverse y)
    (hav : ∀ k, ∃ ψ, LoopHomotopic y.toFun ψ ∧ ∀ t, ψ t ∉ (c k).range) {i : κ}
    (hi : ¬ Disjoint (c i).range y.range) :
    ∃ (j : κ) (w γ y' : SimpleClosedCurve (𝓡 2) F),
      (IsEssentialCurve w.range ∧ IsotopicB (c j).range w.range) ∧
      (IsEssentialCurve γ.range ∧ IsotopicB (c j).range γ.range) ∧
      (IsEssentialCurve y'.range ∧ IsotopicB y.range y'.range) ∧
      Disjoint (c j).range w.range ∧ Disjoint w.range γ.range ∧ Disjoint y.range y'.range ∧
      (∀ k, Disjoint (c j).range (c k).range →
        Disjoint (c k).range w.range ∧ Disjoint (c k).range γ.range) ∧
      (∀ k, (update c j γ k).IsTransverse y' ∧
        ∃ ψ, LoopHomotopic y'.toFun ψ ∧ ∀ t, ψ t ∉ (update c j γ k).range) ∧
      ∑ k, ((update c j γ k).range ∩ y'.range).ncard < ∑ k, ((c k).range ∩ y.range).ncard := by
  obtain ⟨E, _, p, hp, hps, _, _⟩ := exists_covering (F := F)
  have hnn : ∀ k z, ¬ LoopHomotopic (c k).toFun fun _ => z := fun k =>
    (c k).not_loopHomotopic_const_of_not_boundsDisk o (hc k).2.1
  obtain ⟨ψ₀, hψ₀, hoff₀⟩ := hav i
  obtain ⟨j, β, A, φ₀, φ₁, u, v, hβ, hA, hφ, hφ', hu, hv, hfree, hdis⟩ :=
    SimpleClosedCurve.exists_free_segment o ht hp hps (i := i)
      (not_isMinimalWith o (ht i) hi hψ₀ hoff₀)
  set K₀ : Set F := ⋃ k : {k // Disjoint (c j).range (c k).range}, (c k).range with hK₀
  obtain ⟨w, γ, y', hw, hγ, hy', hwa, hwγ, hKw, hKγ, htγ, hlt, hyy', hcount⟩ :=
    SimpleClosedCurve.exists_bypass o (ht j) (hnn j) hp hps hβ hA hφ hφ' hfree hu hv (K₀ := K₀)
      (isClosed_iUnion_of_finite fun k => (c k.1).isCompact_range.isClosed)
      (disjoint_iUnion_left.2 fun k => k.2.symm)
      (fun t htI h => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 h
        exact hdis k.1 k.2 t htI hk) (c := c) ht
  have hsub : ∀ k, Disjoint (c j).range (c k).range → (c k).range ⊆ K₀ := fun k hk =>
    subset_iUnion (fun k : {k // Disjoint (c j).range (c k).range} => (c k.1).range) ⟨k, hk⟩
  refine ⟨j, w, γ, y', isEssentialCurve_of_isHomotopicTo o (hc j) hw,
    isEssentialCurve_of_isHomotopicTo o (hc j) hγ, isEssentialCurve_of_isHomotopicTo o hy hy',
    hwa.symm, hwγ, hyy', fun k hk => ⟨hKw.mono_left (hsub k hk), hKγ.mono_left (hsub k hk)⟩,
    fun k => ?_, ?_⟩
  · rcases eq_or_ne k j with rfl | hk
    · rw [update_self]
      obtain ⟨ψ, hψ, hoff⟩ := hav k
      obtain ⟨ψ', hψ', hoff'⟩ := avoiding_congr hy' hψ hoff
      exact ⟨htγ, exists_avoiding_of_isHomotopicTo o (hnn k) hγ hψ' hoff'⟩
    · rw [update_of_ne hk]
      obtain ⟨ψ, hψ, hoff⟩ := hav k
      exact ⟨(hcount k).1, avoiding_congr hy' hψ hoff⟩
  · refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · rcases eq_or_ne k j with rfl | hk
      · rw [update_self]; exact hlt.le
      · rw [update_of_ne hk]; exact (hcount k).2.le
    · rw [update_self]; exact hlt

/-- **Null closed walks.**  A closed walk of curves transverse to `y`, each missed by a loop
homotopic to `y`, is null. -/
theorem nil_of_avoiding (o : ManifoldOrientation (𝓡 2) F) {κ : Type*} [Fintype κ]
    {c : κ → SimpleClosedCurve (𝓡 2) F} {y : SimpleClosedCurve (𝓡 2) F}
    (hc : ∀ k, IsEssentialCurve (c k).range) (hy : IsEssentialCurve y.range)
    (ht : ∀ k, (c k).IsTransverse y)
    (hav : ∀ k, ∃ ψ, LoopHomotopic y.toFun ψ ∧ ∀ t, ψ t ∉ (c k).range)
    {u : {C : Set F // IsEssentialCurve C}} (p : (literalGraph F).Walk u u)
    (hp : ∀ x ∈ p.support, ∃ k, x.1 = (c k).range) :
    WalkHomotopic (triangleCells (literalGraph F)) p .nil := by
  classical
  induction hn : ∑ k, ((c k).range ∩ y.range).ncard using Nat.strong_induction_on
    generalizing c y u p with
  | _ n ih =>
    subst hn
    by_cases hall : ∀ k, Disjoint (c k).range y.range
    · refine cone_nil (q := ⟨y.range, hy⟩) p fun x hx => ?_
      obtain ⟨k, hk⟩ := hp x hx
      exact .inr (literalGraph_adj_of_disjoint (show Disjoint x.1 y.range from hk ▸ hall k))
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    obtain ⟨j, w, γ, y', hw, hγ, hy', hjw, hwγ, -, hnb, hnew, hlt⟩ :=
      exists_descent o hc hy ht hav hi
    set V := {C : Set F // IsEssentialCurve C}
    let vj : V := ⟨(c j).range, hc j⟩
    let vw : V := ⟨w.range, hw.1⟩
    let vγ : V := ⟨γ.range, hγ.1⟩
    set S : Set V := {x | ∃ k, x.1 = (c k).range}
    have hnbS : ∀ b ∈ S, (literalGraph F).Adj vj b →
        Near (literalGraph F) vw b ∧ Near (literalGraph F) vγ b := by
      rintro b ⟨k, hk⟩ hb
      obtain ⟨h1, h2⟩ := hnb k (hk ▸ hb.2)
      exact ⟨.inr (literalGraph_adj_of_disjoint (show Disjoint w.range b.1 from hk ▸ h1.symm)),
        .inr (literalGraph_adj_of_disjoint (show Disjoint γ.range b.1 from hk ▸ h2.symm))⟩
    obtain ⟨p', hp', hnil⟩ := exists_rerouted S (update id vj vw) (update id vj vγ)
      (fun a _ => by
        rcases eq_or_ne a vj with rfl | ha
        · rw [update_self]; exact .inr (literalGraph_adj_of_disjoint hjw)
        · rw [update_of_ne ha]; exact .refl _)
      (fun a _ => by
        rcases eq_or_ne a vj with rfl | ha
        · rw [update_self, update_self]; exact .inr (literalGraph_adj_of_disjoint hwγ)
        · rw [update_of_ne ha, update_of_ne ha]; exact .refl _)
      (fun a ha b hb hab => by
        rcases eq_or_ne a vj with rfl | hav'
        · obtain ⟨h1, h2⟩ := hnbS b hb hab
          simp only [update_self, update_of_ne hab.ne.symm, id]
          exact ⟨.inr hab, h1, h1, h2⟩
        rcases eq_or_ne b vj with rfl | hbv
        · obtain ⟨h1, h2⟩ := hnbS a ha hab.symm
          simp only [update_self, update_of_ne hav', id]
          exact ⟨h1.symm, h1.symm, h2.symm, h2.symm⟩
        · simp only [update_of_ne hav', update_of_ne hbv, id]
          exact ⟨.inr hab, .inr hab, .inr hab, .inr hab⟩) p hp
    refine hnil (ih _ hlt (fun k => ?_) hy'.1 (fun k => (hnew k).1) (fun k => (hnew k).2) p'
      (fun x hx => ?_) rfl)
    · rcases eq_or_ne k j with rfl | hk
      · rw [update_self]; exact hγ.1
      · rw [update_of_ne hk]; exact hc k
    · obtain ⟨a, ⟨k, hk⟩, rfl⟩ := hp' x hx
      rcases eq_or_ne a vj with rfl | ha
      · exact ⟨j, by rw [update_self, update_self]⟩
      · refine ⟨k, ?_⟩
        have hkj : k ≠ j := by
          rintro rfl
          exact ha (Subtype.ext hk)
        rw [update_of_ne ha, update_of_ne hkj]
        exact hk

/-- **Walks of isotopic curves.**  A curve transverse to an isotopic curve `y`, and missed by a
loop homotopic to `y`, is joined to it by a walk of curves isotopic to both. -/
theorem exists_walk_of_avoiding (o : ManifoldOrientation (𝓡 2) F)
    {c y : SimpleClosedCurve (𝓡 2) F} (hc : IsEssentialCurve c.range)
    (hy : IsEssentialCurve y.range) (hiso : IsotopicB c.range y.range) (ht : c.IsTransverse y)
    (hav : ∃ ψ, LoopHomotopic y.toFun ψ ∧ ∀ t, ψ t ∉ c.range) :
    ∃ p : (literalGraph F).Walk ⟨c.range, hc⟩ ⟨y.range, hy⟩,
      ∀ x ∈ p.support, IsotopicB c.range x.1 := by
  induction hn : (c.range ∩ y.range).ncard using Nat.strong_induction_on generalizing c y with
  | _ n ih =>
    subst hn
    by_cases hd : Disjoint c.range y.range
    · refine ⟨(literalGraph_adj_of_disjoint (C := ⟨c.range, hc⟩) (D := ⟨y.range, hy⟩) hd).toWalk,
        fun x hx => ?_⟩
      simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl
      exacts [IsotopicB.refl _, hiso]
    obtain ⟨j, w, γ, y', hw, hγ, hy', hjw, hwγ, hyy', -, hnew, hlt⟩ :=
      exists_descent o (c := fun _ : Unit => c) (fun _ => hc) hy (fun _ => ht) (fun _ => hav)
        (i := ()) hd
    simp only [Finset.univ_unique, Finset.sum_singleton, update_self] at hlt hnew
    obtain ⟨p, hp⟩ := ih _ hlt hγ.1 hy'.1 (hγ.2.symm.trans (hiso.trans hy'.2)) (hnew ()).1
      (hnew ()).2 rfl
    refine ⟨.cons (literalGraph_adj_of_disjoint (C := ⟨c.range, hc⟩) (D := ⟨w.range, hw.1⟩) hjw)
      (.cons (literalGraph_adj_of_disjoint (C := ⟨w.range, hw.1⟩) (D := ⟨γ.range, hγ.1⟩) hwγ)
        (p.concat (literalGraph_adj_of_disjoint (C := ⟨y'.range, hy'.1⟩) (D := ⟨y.range, hy⟩)
          hyy'.symm))), fun x hx => ?_⟩
    simp only [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | hx | rfl
    exacts [IsotopicB.refl _, hw.2, hγ.2.trans (hp x hx), hiso]

end BordismPresentation.CurveComplex
