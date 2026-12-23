/-
The factor of the state sums of a numbered diagram.
-/
import Canon.Lemmas.Diagram.SaddleBraid.BraidForm
import Canon.Lemmas.Lescop.StateSumInvariance

/-!
# State sums of numbered diagrams

Vogel moves keep a code with the numbers of the curves through its darts, and carry a common
factor of the state sums backwards.  A code without defects is the closure diagram of a word, so
the state sums of a numbered diagram have the quotient of a closed braid as their factor, the
strands carrying the numbers of the link.

## Main results

* `Export.exists_marking_of_isVogelStep`: a Vogel move with numbers.
* `Export.exists_closedBraid_hasFactor_of_isMarking`: the factor of a numbered diagram.
-/

noncomputable section

universe u

namespace Export

open Diagram Diagram.PD LinkPoly Lescop
open scoped Manifold

variable {k : ℕ}

/-- The components of a code correspond to those of the pushed code along the old darts, and a
common factor of the state sums is carried back. -/
theorem exists_componentEquiv_push {P : PD} {o : P.Orientation} {a e : P.Dart}
    (hd : P.IsDefectPair o a e) (ov : Bool) :
    ∃ ψ : P.Component ≃ (hd.push ov).Component,
      (∀ b, ψ (P.componentOf b) = (hd.push ov).componentOf (hd.old ov b)) ∧
        (∀ l, ψ (P.loopComponent l) = (hd.push ov).loopComponent l) ∧
        ∀ (R : Type u) [CommRing R] (x : P.Component → Rˣ) (r : R),
          HasFactor (hd.push ov) (hd.pushOrientation ov) (x ∘ ψ.symm) r → HasFactor P o x r := by
  have hxy := hd.ne_edge
  have hface := hd.face_eq
  let ψ : P.Component ≃ (hd.push ov).Component :=
    Equiv.ofBijective _ (bigonComponentMap_bijective ov hxy hface)
  refine ⟨ψ, fun b => rfl, fun l => rfl, fun R _ x r hr => hr.of_componentEquiv ψ fun b => ?_⟩
  rcases b with b | l
  · refine ⟨Sum.inl (hd.old ov b), rfl, ?_⟩
    obtain ⟨hq0, hp1, hq1, hp0⟩ := componentOf_bigon ov hxy hface
    have hx : ∀ c, ψ.symm ((hd.push ov).componentOf (hd.old ov c)) = P.componentOf c :=
      fun c => ψ.symm_apply_apply (P.componentOf c)
    refine potentialSum_insertBigon ov ?_ ?_ hxy hface o ?_ _ _
      (fun c => congrArg x (hx c)) ?_ ?_ ?_ ?_ b
    · rw [P.edge_edge]
      exact fun h => hd.2.2 (h ▸ Equiv.Perm.SameCycle.refl _ _)
    · rw [P.edge_edge]
      exact hd.1
    · rw [o.out_edge, hd.2.1]
    all_goals refine congrArg x ?_
    · exact (congrArg ψ.symm hq0).trans (hx _)
    · exact (congrArg ψ.symm hp1).trans (hx _)
    · exact (congrArg ψ.symm hq1).trans (hx _)
    · exact (congrArg ψ.symm hp0).trans (hx _)
  · refine ⟨Sum.inr l, rfl, ?_⟩
    have hP : P.numCrossings ≠ 0 := fun h => (Fin.cast h a.1).elim0
    simp [potentialSum, IsDefectPair.push, hP]

/-- A Vogel move keeps the numbers of the curves at the old darts, the components of the old
code corresponding to those of the new one, and carries a common factor backwards. -/
theorem exists_marking_of_isVogelStep {X Y : Σ D : PD, D.Orientation} (h : IsVogelStep X Y)
    {D : PlaneDiagram k} {comp : X.1.Dart → Fin k} {par : X.1.Dart → ℝ}
    (hm : X.1.IsMarking X.2 D comp par)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : D.IsDiagramOf L) {e₀ : X.1.Component ≃ Fin k}
    (he₀ : ∀ d, e₀ (X.1.componentOf d) = comp d) :
    ∃ (D' : PlaneDiagram k) (comp' : Y.1.Dart → Fin k) (par' : Y.1.Dart → ℝ)
      (e' : Y.1.Component ≃ Fin k),
      D'.IsDiagramOf L ∧ Y.1.IsMarking Y.2 D' comp' par' ∧
        (∀ d, e' (Y.1.componentOf d) = comp' d) ∧
        ∀ (R : Type u) [CommRing R] (φ : Fin k → Rˣ) (r : R),
          HasFactor Y.1 Y.2 (φ ∘ e') r → HasFactor X.1 X.2 (φ ∘ e₀) r := by
  obtain ⟨P, o⟩ := X
  obtain ⟨a, e, ov, hd, rfl⟩ := h
  obtain ⟨d, z, hdx, hde, hsub⟩ := hd.exists_isSubdivision ov
  have hsep := hd.not_sameCycle_of_strands hdx hde fun i => (hsub.chain i).1
  obtain ⟨D', comp', par', hL', hm', hC⟩ := hsub.exists_marking hm hL (fun i => by
    refine (joined_of_not_sameCycle (o := o) ?_ (hsep i)).mono
      fun c c' ⟨b, h1, h2, k1, k2, k3, k4⟩ => ⟨b, h1, h2, fun j => ?_⟩
    · rw [(hsub.chain i).1, (hsub.chain _).1]
    · rcases Bool.eq_or_eq_not j i with rfl | rfl
      exacts [⟨k1, k2⟩, ⟨k3, k4⟩]) rfl
  obtain ⟨ψ, hold, hloop, hfac⟩ := exists_componentEquiv_push.{u} hd ov
  refine ⟨D', comp', par', ψ.symm.trans e₀, hL', hm', fun b => ?_, fun R _ φ r hr => hfac R _ r ?_⟩
  · obtain ⟨E, hE⟩ := hm'.exists_componentEquiv
    obtain ⟨c, hc⟩ := ψ.surjective ((hd.push ov).componentOf b)
    show e₀ (ψ.symm ((hd.push ov).componentOf b)) = comp' b
    obtain ⟨b₀, rfl⟩ | ⟨l, rfl⟩ := P.exists_eq_componentOf_or_loopComponent c
    · rw [← hc, Equiv.symm_apply_apply, he₀]
      refine (hC b₀).symm.trans ((hE (hd.old ov b₀)).symm.trans ?_)
      rw [← hold, hc]
      exact hE b
    · exact ((hd.push ov).componentOf_ne_loopComponent b l
        (hc.symm.trans (hloop l))).elim
  · exact hr

/-- A chain of Vogel moves keeps the numbers and carries a common factor backwards. -/
theorem exists_marking_of_vogel_chain {X Y : Σ D : PD, D.Orientation}
    (h : Relation.ReflTransGen IsVogelStep X Y)
    {D : PlaneDiagram k} {comp : X.1.Dart → Fin k} {par : X.1.Dart → ℝ}
    (hm : X.1.IsMarking X.2 D comp par)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : D.IsDiagramOf L) {e₀ : X.1.Component ≃ Fin k}
    (he₀ : ∀ d, e₀ (X.1.componentOf d) = comp d) :
    ∃ (D' : PlaneDiagram k) (comp' : Y.1.Dart → Fin k) (par' : Y.1.Dart → ℝ)
      (e' : Y.1.Component ≃ Fin k),
      D'.IsDiagramOf L ∧ Y.1.IsMarking Y.2 D' comp' par' ∧
        (∀ d, e' (Y.1.componentOf d) = comp' d) ∧
        ∀ (R : Type u) [CommRing R] (φ : Fin k → Rˣ) (r : R),
          HasFactor Y.1 Y.2 (φ ∘ e') r → HasFactor X.1 X.2 (φ ∘ e₀) r := by
  induction h with
  | refl => exact ⟨D, comp, par, e₀, hL, hm, he₀, fun _ _ _ _ hr => hr⟩
  | tail _ hstep ih =>
    obtain ⟨D₁, comp₁, par₁, e₁, hL₁, hm₁, he₁, hf₁⟩ := ih
    obtain ⟨D₂, comp₂, par₂, e₂, hL₂, hm₂, he₂, hf₂⟩ :=
      exists_marking_of_isVogelStep.{u} hstep hm₁ hL₁ he₁
    exact ⟨D₂, comp₂, par₂, e₂, hL₂, hm₂, he₂, fun R _ φ r hr => hf₁ R φ r (hf₂ R φ r hr)⟩

/-- **The factor of a numbered diagram.**  The state sums of a marked code with at least
one component have, at the variables of the numbers of its components, the quotient of a closed
braid isotopic to the link with these numbers as their common factor. -/
theorem exists_closedBraid_hasFactor_of_isMarking (hk : 0 < k) {P : PD} {o : P.Orientation}
    {D : PlaneDiagram k} {comp : P.Dart → Fin k} {par : P.Dart → ℝ}
    (hm : P.IsMarking o D comp par)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : D.IsDiagramOf L) {e : P.Component ≃ Fin k}
    (he : ∀ d, e (P.componentOf d) = comp d) :
    ∃ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)) (f : Fin k → Fin (n + 1))
      (B : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
      (lab : Fin (n + 1) → Fin k),
      _root_.Braid.IsClosedBraidFrom w f B ∧ L.IsotopicB B ∧
        (∀ q, lab (_root_.Braid.strandPerm w q) = lab q) ∧ (∀ c, lab (f c) = c) ∧
        (∀ q, (_root_.Braid.strandPerm w).SameCycle (f (lab q)) q) ∧
        ∀ (K : Type u) [Field K] (φ : Fin k → Kˣ), (∀ c, (φ c : K) - (φ c : K)⁻¹ ≠ 0) →
          HasFactor P o (φ ∘ e) (topRatio φ ⟨n + 1, w, lab⟩) := by
  obtain ⟨Y, hXY, hY, -⟩ := exists_vogel_chain ⟨P, o⟩
  obtain ⟨D₁, comp₁, par₁, e₁, hL₁, hm₁, he₁, hback⟩ :=
    exists_marking_of_vogel_chain.{u} hXY hm hL he
  obtain ⟨N, hN⟩ : ∃ N, Y.1.numCircles (Y.1.seifertResolution Y.2) = N + 1 := by
    obtain ⟨w, hw⟩ := exists_isoCarrying_closureDiagram_of_not_hasDefect hY
    obtain ⟨B, f, -⟩ := _root_.Braid.ClosedBraid.exists_isClosedBraid_of_card (k := k) w
      ((IsDiagramOf.of_isoCarrying ⟨D₁, ⟨comp₁, par₁, hm₁⟩, hL₁⟩ hw).toSphere.card_component)
    exact Nat.exists_eq_succ_of_ne_zero (f ⟨0, by omega⟩).pos.ne'
  obtain ⟨w, hw⟩ := exists_isoCarrying_closureDiagram_of_not_hasDefect hY
  revert w
  rw [hN]
  intro w hw
  obtain ⟨ec, r, hv, hout'⟩ := hw.exists_isIsoVia
  have hout : ∀ d, (_root_.Braid.closureOrientation w).out (hv.dartEquiv d) = Y.2.out d :=
    fun d => by rw [hout', hv.mapOrientation_out]
  have hm₂ := (hv.isMarking hm₁).congr_out (o' := _root_.Braid.closureOrientation w) fun d => by
    obtain ⟨d, rfl⟩ := hv.dartEquiv.surjective d
    rw [hout, hv.mapOrientation_out_apply, Equiv.symm_apply_apply]
  obtain ⟨f, B, lab, hf, hiso, hlf, hperm, hcyc, hslot, hfree⟩ :=
    _root_.Braid.exists_isClosedBraidFrom_of_isMarking w hm₂ hL₁
  obtain ⟨hB, hLB⟩ := hiso 1 fun _ => rfl
  refine ⟨N, w, f ∘ (1 : Equiv.Perm (Fin k)), B.reindex 1, lab, hB, hLB, hperm, hlf, hcyc,
    fun K _ φ hφ => hback K φ _ (HasFactor.of_componentEquiv
      (o' := _root_.Braid.closureOrientation w) (componentEquiv hv) (fun b =>
      ⟨Sum.map hv.dartEquiv (finCongr hv.loops_eq) b, by rcases b with b | i <;> rfl, ?_⟩) ?_)⟩
  · rw [potentialSum_dartEquiv hv hout _ fun d => by rw [PD.componentOf_opp]]
    congr 1
    funext d
    simp [← componentEquiv_componentOf hv]
  set E : (_root_.Braid.closureDiagram w).Component ≃ Fin k :=
    (componentEquiv hv).symm.trans e₁ with hE
  have hcard : Fintype.card (_root_.Braid.closureDiagram w).Component = k := by
    rw [Fintype.card_congr E, Fintype.card_fin]
  intro b
  by_cases hl : (_root_.Braid.closureDiagram w).loops = 0
  swap
  · rcases Nat.lt_or_ge k 2 with hk1 | hk2
    · obtain rfl : k = 1 := by omega
      have hnil : w = [] := by
        cases w with
        | nil => rfl
        | cons x t =>
          have := congrArg E.symm (Subsingleton.elim
            (E ((_root_.Braid.closureDiagram (x :: t)).componentOf
              ((⟨0, Nat.succ_pos _⟩ : Fin (x :: t).length), 0)))
            (E ((_root_.Braid.closureDiagram (x :: t)).loopComponent ⟨0, Nat.pos_of_ne_zero hl⟩)))
          simp only [Equiv.symm_apply_apply] at this
          exact ((PD.componentOf_ne_loopComponent _ _ _) this).elim
      subst hnil
      have hN0 : N = 0 := by
        have h1 := fun q => ((hcyc q).eq_of_left (_root_.Braid.strandPerm_apply_of_forall_ne
          ([] : List (Fin (N + 1 - 1) × Bool)) fun g hg => absurd hg (List.not_mem_nil)))
        have h2 := (h1 (Fin.last N)).symm.trans ((congrArg f (Subsingleton.elim _ _)).trans (h1 0))
        simpa using congrArg Fin.val h2
      subst hN0
      rcases b with b | i
      · exact (Fin.elim0 (Fin.cast rfl b.1))
      have hloops : (_root_.Braid.closureDiagram ([] : List (Fin (0 + 1 - 1) × Bool))).loops = 1 := by
        rw [_root_.Braid.loops_closureDiagram_eq_natCard, Nat.card_eq_fintype_card]
        refine le_antisymm ((Fintype.card_subtype_le _).trans (by simp)) (Fintype.card_pos_iff.2 ?_)
        exact ⟨⟨0, fun j => j.elim0⟩⟩
      have htop : topSum ([] : List (Fin (0 + 1 - 1) × Bool)) (φ ∘ lab) (Fin.last 0) = 1 := by
        have h₁ : arcGaps (Fin.last 0) = Finset.univ := by decide
        have h₂ : ({(Fin.last 0).castSucc, (Fin.last 0).succ} : Finset (Fin 2)) =
            {0, Fin.last 1} := by decide
        rw [topSum, h₁, Finset.compl_univ, Finset.powerset_empty, Finset.sum_singleton, pathSum,
          if_pos (by rw [h₂])]
      rw [topRatio, htop]
      simp only [potentialSum, hloops, and_true]
      rw [if_pos (show (_root_.Braid.closureDiagram
        ([] : List (Fin (0 + 1 - 1) × Bool))).numCrossings = 0 from rfl)]
      simp only [Function.comp_apply, Units.val_inv_eq_inv_val]
      rw [Subsingleton.elim (lab (Fin.last 0))
        (e₁ ((componentEquiv hv).symm (Sum.elim _ _ (Sum.inr i))))]
      exact (one_div_mul_cancel (hφ _)).symm
    · refine (potentialSum_eq_zero_of_loops (by omega) hl _ b).trans ?_
      have hN0 : 0 < N := by
        have := Fintype.card_le_of_injective f (fun a c h => by rw [← hlf a, ← hlf c, h])
        rw [Fintype.card_fin, Fintype.card_fin] at this
        omega
      rw [topRatio, topSum_eq_zero_of_loops hN0 hl, zero_div, zero_mul]
  rcases b with b | i
  swap
  · exact (Fin.cast hl i).elim0
  have hEd : ∀ d, E ((_root_.Braid.closureDiagram w).componentOf d) =
      comp₁ (hv.dartEquiv.symm d) := fun d => by
    obtain ⟨d, rfl⟩ := hv.dartEquiv.surjective d
    rw [hE, Equiv.trans_apply, Equiv.symm_apply_apply, ← componentEquiv_componentOf hv,
      Equiv.symm_apply_apply, he₁]
  have hcol : IsColouring w (φ ∘ lab)
      fun d => (φ ∘ E) ((_root_.Braid.closureDiagram w).componentOf d) := fun j => by
    simp only [Function.comp_apply, coloursAfter_eq]
    refine ⟨?_, ?_, congrArg _ (congrArg _ ?_), congrArg _ (congrArg _ ?_)⟩
    · exact congrArg φ ((hEd (j, 2)).trans ((hslot (j, 2)).symm.trans rfl))
    · exact congrArg φ ((hEd (j, 1)).trans ((hslot (j, 1)).symm.trans rfl))
    · exact (_root_.Braid.closureDiagram w).componentOf_opp (j, 2)
    · exact (_root_.Braid.closureDiagram w).componentOf_opp (j, 1)
  have hXE : ((φ ∘ e₁) ∘ (componentEquiv hv).symm) = φ ∘ E := rfl
  have hlabE : (φ ∘ E) ∘ (E.symm ∘ lab) = φ ∘ lab := funext fun q => by simp
  have hkey := potentialSum_mul_eq (X := φ ∘ E) (lab := E.symm ∘ lab)
    (by rw [hlabE]; exact coloursAfter_comp_of_forall φ hperm) (by rw [hlabE]; exact hcol) b
  rw [hlabE] at hkey
  rw [hXE, topRatio, div_mul_eq_mul_div, eq_div_iff (hφ _)]
  simpa [Units.val_inv_eq_inv_val] using hkey

end Export

end
