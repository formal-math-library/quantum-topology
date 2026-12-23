import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareAlgorithm
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareArc
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Realisation
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.SlideStep

/-!
# Realised moves keep old darts at their places

A finger and a slide of the map of polygons of a system are realised so that an old dart goes to
a dart at the same crossing, with the same time, direction and side along its alpha circle; the
beta curves change only near inner points of the edge pushed or slid.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.exists_fingerChart_samePlaces`;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.exists_slideSite_samePlaces`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology Real

namespace Canon.Floer.Heegaard.CurveSystem

open Nice Slide

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H H' : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S}

/-- A map of darts which keeps the crossing and the name along the alpha circle. -/
def CurveFrame.SamePlaces (F : H.CurveFrame o) (F' : H'.CurveFrame o) (f : H.Dart → H'.Dart) :
    Prop :=
  ∀ d, ((f d).1 : S) = d.1 ∧
    ∀ i t σ w, F.DartAt true i t σ w d → F'.DartAt true i t σ w (f d)

namespace FingerChart.FingerFrame

variable [T2Space S] {c : H.FingerChart o} {F : H.CurveFrame o} {i j : Fin m} {u₁ u₂ : ℝ}
  {v v' : Bool} (FF : c.FingerFrame F H' i j u₁ u₂ v v') {t a : H.Dart}

/-- The map of the fingered system is the finger of the map, an old dart staying at its place. -/
theorem exists_iso_old (hf : c.IsFingered H') (hw : ∀ l, H.base l ∈ H.complement)
    (h : F.toSquareMap.CanFinger t a) (ht : F.OnEdge false i u₁ v t)
    (ha : F.OnEdge true j u₂ v' a) (hR : ∀ l, H.base l ∉ H.regionSet c.stripRegion) :
    ∃ I : (F.toSquareMap.finger t a h).Iso FF.frame.toSquareMap,
      ∀ d, I.toEquiv (.inl d) = FF.old d := by
  set M := F.toSquareMap with hM
  set N := FF.frame.toSquareMap with hN
  set ε := M.parity t with hε
  set αe : Bool → Bool → H.Dart := fun e f =>
    SquareMap.alphaEnd (M := M) (fun _ : Fin 1 => a) (0, e, f) with hαe
  set βe : Bool → Bool → H.Dart := fun e l => SquareMap.betaEnd (M := M) t (e, l) with hβe
  have hpar : ∀ d : H.Dart, decide (d.2.val % 2 = 0) = !M.parity d := fun d => by
    show _ = !decide (d.2.val % 2 = 1)
    rcases Nat.mod_two_eq_zero_or_one d.2.val with hd | hd <;> simp [hd]
  -- the four darts at either edge
  have hA : ∀ e f, F.OnEdge true j u₂ (f == !v') (αe e f) := by
    intro e f
    have e1 : (false == !v') = v' := by cases v' <;> rfl
    have e2 : (true == !v') = !v' := by cases v' <;> rfl
    cases e <;> cases f
    exacts [e1.symm ▸ ha, e2.symm ▸ ha.flip_side, e1.symm ▸ ha.edgeStep,
      e2.symm ▸ ha.edgeStep.flip_side]
  have hB : ∀ e l, F.OnEdge false i u₁ (l == !v) (βe e l) := by
    intro e l
    have e1 : (false == !v) = v := by cases v <;> rfl
    have e2 : (true == !v) = !v := by cases v <;> rfl
    cases e <;> cases l
    exacts [e1.symm ▸ ht.edgeStep, e2.symm ▸ ht.edgeStep.flip_side, e1.symm ▸ ht,
      e2.symm ▸ ht.flip_side]
  have hA' : ∀ e f, FF.frame.edgeStep true (FF.old (αe e f)) = FF.new (ε == !e, f, false) := by
    intro e f
    rw [FF.edgeStep_true_old (hA e f), hpar, show M.parity (αe e f) = _ from
      parity_alphaEnd (M := M) h e f]
    congr 1
    simp only [hε]
    cases e <;> cases f <;> cases M.parity t <;> rfl
  have hB' : ∀ e l, FF.frame.edgeStep false (FF.old (βe e l)) = FF.new (ε == !e, false, l) := by
    intro e l
    rw [FF.edgeStep_false_old (hB e l), hpar, show M.parity (βe e l) = _ from
      parity_betaEnd (M := M) t e l]
    congr 1
    simp only [hε]
    cases e <;> cases l <;> cases M.parity t <;> rfl
  have hnotA : ∀ d : H.Dart, (∀ e f, αe e f ≠ d) → ∀ w, ¬F.OnEdge true j u₂ w d := by
    intro d hd w hon
    obtain ⟨f, rfl⟩ : ∃ f : Bool, (f == !v') = w :=
      ⟨w == !v', by cases w <;> cases v' <;> rfl⟩
    rcases (hA false f).eq_or_eq_edgeStep hon with hd' | hd'
    · exact hd false f hd'.symm
    · refine hd true f (Eq.trans ?_ hd'.symm)
      cases f
      exacts [rfl, (CurveFrame.edgeStep_flipDart true a).symm]
  have hnotB : ∀ d : H.Dart, (∀ e l, βe e l ≠ d) → ∀ w, ¬F.OnEdge false i u₁ w d := by
    intro d hd w hon
    obtain ⟨l, rfl⟩ : ∃ l : Bool, (l == !v) = w :=
      ⟨w == !v, by cases w <;> cases v <;> rfl⟩
    rcases (hB true l).eq_or_eq_edgeStep hon with hd' | hd'
    · exact hd true l hd'.symm
    · refine hd false l (Eq.trans ?_ hd'.symm)
      cases l
      exacts [rfl, (CurveFrame.edgeStep_flipDart false t).symm]
  have hflip : ∀ e, (ε == !(!e)) = (!(ε == !e)) := fun e => by cases ε <;> cases e <;> rfl
  refine ⟨⟨Equiv.ofBijective _ (FF.bijective_dartMap ε), ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro x
    show FF.dartMap ε (SquareMap.pushSA (M := M) t (fun _ : Fin 1 => a) x) =
      FF.frame.edgeStep true (FF.dartMap ε x)
    rcases x with x | ⟨q, e, f, _ | _⟩
    · by_cases hx : ∃ p, SquareMap.alphaEnd (M := M) (fun _ : Fin 1 => a) p = x
      · obtain ⟨⟨q, e, f⟩, rfl⟩ := hx
        obtain rfl : q = 0 := Fin.ext (by omega)
        simp only [SquareMap.pushSA, h.canPush.alphaEnd_injective.extend_apply]
        exact (hA' e f).symm
      · simp only [SquareMap.pushSA, extend_apply' _ _ _ hx]
        exact (FF.insertion_alpha.edgeStep_of_not_onEdge
          (hnotA x fun e f he => hx ⟨_, he⟩)).symm
    · obtain rfl : q = 0 := Fin.ext (by omega)
      show FF.old (αe e f) = FF.frame.edgeStep true (FF.new (ε == !e, f, false))
      rw [← hA' e f, FF.frame.involutive_edgeStep true]
    · show FF.new (ε == !(!e), f, true) = FF.frame.edgeStep true (FF.new (ε == !e, f, true))
      rw [FF.edgeStep_true_new, hflip e]
  · intro x
    show FF.dartMap ε (SquareMap.pushSB (M := M) t (fun _ : Fin 1 => a) x) =
      FF.frame.edgeStep false (FF.dartMap ε x)
    rcases x with x | ⟨q, e, _ | _, l⟩
    · by_cases hx : ∃ p, SquareMap.betaEnd (M := M) t p = x
      · obtain ⟨⟨e, l⟩, rfl⟩ := hx
        simp only [SquareMap.pushSB, (SquareMap.betaEnd_injective (M := M) t).extend_apply]
        exact (hB' e l).symm
      · simp only [SquareMap.pushSB, extend_apply' _ _ _ hx]
        exact (FF.insertion_beta.edgeStep_of_not_onEdge
          (hnotB x fun e f he => hx ⟨_, he⟩)).symm
    · obtain rfl : q = 0 := Fin.ext (by omega)
      show FF.old (βe e l) = FF.frame.edgeStep false (FF.new (ε == !e, false, l))
      rw [← hB' e l, FF.frame.involutive_edgeStep false]
    · obtain rfl : q = 0 := Fin.ext (by omega)
      show FF.new (ε == !(!e), true, l) = FF.frame.edgeStep false (FF.new (ε == !e, true, l))
      rw [FF.edgeStep_false_new, hflip e]
  · rintro (x | ⟨q, e, f, l⟩)
    exacts [FF.old_flipDart true x, (FF.flipDart_true_new _ f l).symm]
  · rintro (x | ⟨q, e, f, l⟩)
    exacts [FF.old_flipDart false x, (FF.flipDart_false_new _ f l).symm]
  · have hmk : ∀ d, N.marked (FF.old d) ↔ M.marked d := fun d =>
      exists_congr (FF.base_mem_regionSet_iff hf hw hR d)
    intro x
    show N.marked (FF.dartMap ε x) ↔ SquareMap.pushMarked (M := M) t (fun _ : Fin 1 => a) x
    rcases x with x | ⟨q, e, _ | _, _ | _⟩
    · exact hmk x
    all_goals obtain rfl : q = 0 := Fin.ext (by omega)
    · refine (Iff.of_eq (congrArg N.marked (hA' e false).symm)).trans
        ((N.marked_sA _).trans ((hmk _).trans (iff_of_false ?_ id)))
      cases e
      exacts [h.canPush.not_marked_near 0,
        fun hm => h.canPush.not_marked_near 0 ((M.marked_sA a).1 hm)]
    · refine (Iff.of_eq (congrArg N.marked (hB' e true).symm)).trans
        ((N.marked_sB _).trans ((hmk _).trans (Iff.trans ?_ (and_iff_right rfl).symm)))
      cases e
      exacts [(iff_of_eq (congrArg M.marked (M.sB_fB t).symm)).trans (M.marked_sB _), Iff.rfl]
    · refine (Iff.of_eq (congrArg N.marked (hA' e true).symm)).trans
        ((N.marked_sA _).trans ((hmk _).trans ?_))
      cases e
      exacts [Iff.rfl, (iff_of_eq (congrArg M.marked (M.sA_fA a).symm)).trans (M.marked_sA _)]
    · exact iff_of_false (fun ⟨l, hl⟩ => FF.base_notMem_regionSet_tip hf _ l hl) id

end FingerChart.FingerFrame

namespace SlideSite

attribute [local implicit_reducible] CurveFrame.toSquareMap

variable [T2Space S] [CompactSpace S] {site : H.SlideSite o} {F : H.CurveFrame o} {t e : H.Dart}
  (hte : site.AreEnds F t e) (h : F.toSquareMap.CanSlide t e) (hpoly : H.HasPolygonRegions o)
  (hw : ∀ l, H.base l ∈ H.complement)

include hte h hpoly hw in
/-- The slid system has the map after the slide, an old dart staying at its place. -/
theorem exists_iso_slide_old :
    ∃ I : (F.toSquareMap.slide t e h).Iso (site.slidFrame F).toSquareMap,
      ∀ d, I.toEquiv (.inl d) = site.oldDart F d := by
  refine ⟨⟨site.slideEquiv hte, slideEquiv_sA hte h, slideEquiv_sB hte h, slideEquiv_fA hte h,
    slideEquiv_fB hte h, fun X => ?_⟩, fun _ => rfl⟩
  set M := F.toSquareMap
  set N := (site.slidFrame F).toSquareMap
  have hf := hte.hasFootBands
  -- the darts below
  have hband : ∀ x, site.IsBelow F x →
      (N.marked (site.oldDart F x) ↔ (x = e ∨ x = M.sB e) ∧ M.marked (M.fB t)) := by
    intro x hx
    have hmk : ∀ D D', (site.slidFrame F).SameFace D D' → (N.marked D ↔ N.marked D') :=
      fun D D' hDD => by
        show (∃ l, _) ↔ ∃ l, _
        rw [hDD.dartRegion_eq]
    have hfb : N.marked (site.oldDart F (H.flipDart false t)) ↔ M.marked (M.fB t) := by
      have e1 := slideStart_betaEnd hte h true true
      have e2 := marked_slideStart hte h hpoly hw
        (SquareMap.betaEnd (M := F.toSquareMap) t (true, true))
      rw [e1] at e2
      exact e2
    by_cases h12 : x = e ∨ x = M.sB e
    · rw [and_iff_right h12, ← hfb]
      rcases h12 with rfl | rfl
      exacts [hmk _ _ (sameFace_band hte h).2.1, hmk _ _ (sameFace_band hte h).2.2]
    · rw [iff_false_intro (fun hc : (x = e ∨ x = M.sB e) ∧ M.marked (M.fB t) => h12 hc.1),
        iff_false]
      push Not at h12
      rintro ⟨l, hl⟩
      exact base_notMem_stripSet l ((regionSet_strip hte hx h12.1 h12.2).1 hl)
  rcases X with x | ⟨⟨x, hx⟩, _ | _⟩
  · show N.marked (site.oldDart F x) ↔ ((x = e ∨ x = M.sB e) ∧ M.marked (M.fB t)) ∨ M.marked x
    by_cases hb : site.IsBelow F x
    · rw [hband x hb]
      exact (or_iff_left (h.not_marked_side x ((mem_side_iff hte).2 hb))).symm
    · have hne : ¬ (x = e ∨ x = M.sB e) := fun hc => hb ((mem_side_iff hte).1 (by
        rcases hc with rfl | rfl
        exacts [SquareMap.self_mem_side (M := M) _,
          (SquareMap.sB_mem_side (M := M) e).2 (SquareMap.self_mem_side (M := M) e)]))
      have := marked_slideStart hte h hpoly hw x
      rw [slideStart, dif_neg hb] at this
      rw [this]
      exact (or_iff_right fun hc => hne hc.1).symm
  · show N.marked (site.topDart hf x ((mem_side_iff hte).1 hx).fst_eq) ↔ False
    have := marked_slideStart hte h hpoly hw x
    rw [slideStart, dif_pos ((mem_side_iff hte).1 hx)] at this
    exact this.trans (iff_false_intro (h.not_marked_side x hx))
  · have hb := (mem_side_iff hte).1 hx
    show N.marked (site.slideEquiv hte (.inr (⟨x, hx⟩, true))) ↔
      (x = e ∨ x = M.sB e) ∧ M.marked (M.fB t)
    rw [← SquareMap.slide_sA_inl h hx, slideEquiv_sA hte h, ← hband x hb]
    exact N.marked_sA _

end SlideSite

namespace CurveFrame

theorem SamePlaces.flipDart {F : H.CurveFrame o} {F' : H'.CurveFrame o} {f : H.Dart → H'.Dart}
    (hf : F.SamePlaces F' f) (a : Bool) (d : H.Dart) :
    f (H.flipDart a d) = H'.flipDart a (f d) := by
  obtain ⟨i, t, σ, w, hd⟩ := F.exists_dartAt true d
  have hd' := (hf d).2 i t σ w hd
  cases a
  · exact ((hf _).2 i t (!σ) w hd.flip_direction).eq hd'.flip_direction
  · exact ((hf _).2 i t σ (!w) hd.flip_side).eq hd'.flip_side

/-- The darts at an old crossing are old darts in their places. -/
theorem SamePlaces.exists_eq {F : H.CurveFrame o} {F' : H'.CurveFrame o} {f : H.Dart → H'.Dart}
    (hf : F.SamePlaces F' f) (d : H.Dart) (D : H'.Dart) (hD : (D.1 : S) = d.1) :
    ∃ y, D = f y ∧ y.1 = d.1 ∧
      (y = d ∨ y = H.flipDart true d ∨ y = H.flipDart false d ∨
        y = H.flipDart true (H.flipDart false d)) := by
  have hp : D.1 = (f d).1 := Subtype.ext (hD.trans (hf d).1.symm)
  have hq : ∀ q q' : Fin 4, q' = q ∨ q' = flipSide true q ∨ q' = flipSide false q ∨
      q' = flipSide true (flipSide false q) := by decide
  rcases hq (f d).2 D.2 with h | h | h | h
  · exact ⟨d, Prod.ext hp h, rfl, Or.inl rfl⟩
  · refine ⟨H.flipDart true d, ?_, rfl, Or.inr (Or.inl rfl)⟩
    rw [hf.flipDart]
    exact Prod.ext hp h
  · refine ⟨H.flipDart false d, ?_, rfl, Or.inr (Or.inr (Or.inl rfl))⟩
    rw [hf.flipDart]
    exact Prod.ext hp h
  · refine ⟨H.flipDart true (H.flipDart false d), ?_, rfl, Or.inr (Or.inr (Or.inr rfl))⟩
    rw [hf.flipDart, hf.flipDart]
    exact Prod.ext hp h

/-- An edge between two crossings which keeps its old darts is not the changed edge, if the other
beta edge at its start leads elsewhere and it is not the changed edge itself. -/
theorem SamePlaces.not_ends [T2Space S] {F : H.CurveFrame o} {F' : H'.CurveFrame o}
    {f : H.Dart → H'.Dart} (hf : F.SamePlaces F' f)
    (hstep : ∀ y y', F'.edgeStep false (f y) = f y' → F.edgeStep false y = y') {x : H.Dart}
    (hne : x.1 ≠ (F.edgeStep false x).1)
    (hne' : (F.edgeStep false (H.flipDart true x)).1 ≠ (F.edgeStep false x).1) {t : H'.Dart}
    (ht : ∀ e, (e = t ∨ e = F'.edgeStep false t) → f x ≠ e ∧ f x ≠ H'.flipDart false e)
    (h₀ : (x.1 : S) = t.1 ∨ (x.1 : S) = (F'.edgeStep false t).1)
    (h₁ : ((F.edgeStep false x).1 : S) = t.1 ∨
      ((F.edgeStep false x).1 : S) = (F'.edgeStep false t).1) : False := by
  have hne₀ : (x.1 : S) ≠ (F.edgeStep false x).1 := fun h => hne (Subtype.ext h)
  obtain ⟨e, he, he₀, he₁⟩ : ∃ e, (e = t ∨ e = F'.edgeStep false t) ∧ (e.1 : S) = x.1 ∧
      ((F'.edgeStep false e).1 : S) = (F.edgeStep false x).1 := by
    rcases h₀ with h₀ | h₀
    · exact ⟨t, Or.inl rfl, h₀.symm, (h₁.resolve_left fun h => hne₀ (h₀.trans h.symm)).symm⟩
    · refine ⟨_, Or.inr rfl, h₀.symm, ?_⟩
      rw [F'.involutive_edgeStep false t]
      exact (h₁.resolve_right fun h => hne₀ (h₀.trans h.symm)).symm
  have hcover := hf.exists_eq
  obtain ⟨y, rfl, -, hy⟩ := hcover x e he₀
  obtain ⟨y', hy', hy'₁, -⟩ := hcover (F.edgeStep false x) _ he₁
  have hyy := hstep y y' hy'
  rcases hy with rfl | rfl | rfl | rfl
  · exact (ht _ he).1 rfl
  · exact hne' ((congrArg Prod.fst hyy).trans hy'₁)
  · exact (ht _ he).2 (by rw [hf.flipDart]; exact Prod.ext rfl (flipSide_flipSide false _).symm)
  · rw [show H.flipDart true (H.flipDart false x) = H.flipDart false (H.flipDart true x) from
      Prod.ext rfl (flipSide_comm _), CurveFrame.edgeStep_flipDart] at hyy
    exact hne' ((congrArg Prod.fst hyy :).trans hy'₁)

/-- A beta edge on which the curves stayed is in the closed edge at the old dart in its place. -/
theorem SamePlaces.edgeArc_subset [T2Space S] {F : H.CurveFrame o} {F' : H'.CurveFrame o}
    {f : H.Dart → H'.Dart} (hf : F.SamePlaces F' f)
    (hstep : ∀ y y', F'.edgeStep false (f y) = f y' → F.edgeStep false y = y')
    (hα : H'.alphaUnion = H.alphaUnion) (hne : ∀ l, (F'.times false l).Nonempty) {x : H.Dart}
    (h₁ : x.1 ≠ (F.edgeStep false x).1)
    (h₂ : (F.edgeStep false (H.flipDart true x)).1 ≠ (F.edgeStep false x).1)
    (hkeep : F.edgeArc false x ⊆ H'.betaUnion) :
    F.edgeArc false x ⊆ F'.edgeArc false (f x) := by
  intro p hp
  have hcr : ∀ q ∈ F.edgeArc false x \ H.crossings, q ∉ H'.crossings := fun q hq hqc =>
    hq.2 ⟨hα ▸ hqc.1, edgeArc_subset_circleUnion hq.1⟩
  obtain ⟨q, hq⟩ : (F.edgeArc false x \ H.crossings).Nonempty :=
    closure_nonempty_iff.1 ⟨p, edgeArc_subset_closure hp⟩
  obtain ⟨l, s, rfl⟩ := F'.exists_core_eq (a := false) (hkeep hq.1)
  have hs : s ∉ F'.times false l := hcr _ hq
  have hall : ∀ w e, F'.OnEdge false l s w e → F.edgeArc false x ⊆ F'.edgeArc false e :=
    fun w e he => edgeArc_subset_closure.trans (closure_minimal
      (subset_edgeArc_of_isPreconnected isPreconnected_edgeArc_diff (fun z hz => hkeep hz.1) hcr
        ⟨_, hq, he.core_mem_edgeArc⟩) isClosed_edgeArc)
  obtain ⟨e, he⟩ := F'.exists_onEdge hs (hne l) true
  obtain ⟨e₀, e₁⟩ := ends_mem_of_mem_edgeArc (G := F') hα hkeep hq.1 (hcr _ hq) he.core_mem_edgeArc
  by_contra hmem
  refine hf.not_ends hstep h₁ h₂ ?_ e₀ e₁
  rintro e' (rfl | rfl)
  · exact ⟨fun h => hmem (h ▸ hall _ _ he hp), fun h => hmem (h ▸ hall _ _ he.flip_side hp)⟩
  · exact ⟨fun h => hmem (h ▸ hall _ _ he.edgeStep hp),
      fun h => hmem (h ▸ hall _ _ he.edgeStep.flip_side hp)⟩

variable [T2Space S] [CompactSpace S] (F : H.CurveFrame o)

/-- A finger of the map of polygons is realised in a chart, old darts keeping their places. -/
theorem exists_fingerChart_samePlaces (hpoly : H.HasPolygonRegions o) [Finite H.Region]
    (hdense : closure H.complement = univ) (hw : ∀ l, H.base l ∈ H.complement) {t a : H.Dart}
    (h : F.toSquareMap.CanFinger t a) :
    ∃ c : H.FingerChart o, ∀ H' (_ : CurveFrame H' o), c.IsFingered H' →
      H'.HasPolygonRegions o ∧ F.EqOffEdge H'.betaUnion t ∧ ∃ (F' : CurveFrame H' o)
        (I : (F.toSquareMap.finger t a h).Iso F'.toSquareMap),
        F.SamePlaces F' fun d => I.toEquiv (.inl d) := by
  have key : ∀ b d, ∃ i u v, F.OnEdge b i u v d := fun b d => by
    obtain ⟨i, t₀, σ, v, hd⟩ := F.exists_dartAt b d
    obtain ⟨w, hw', hpos⟩ :=
      (((tendsto_sgn_mul σ).eventually hd.eventually_onEdge).and
        (eventually_sgn_mul_pos σ)).exists
    exact ⟨i, _, v, hw' hpos⟩
  obtain ⟨i, u, v, ht⟩ := key false t
  obtain ⟨j, u', v', ha⟩ := key true a
  have hR : dartRegion F.isTransverse a = dartRegion F.isTransverse t :=
    ((sameFace_toSquareMap_iff hpoly).1 h.sameFace).symm
  have hb : ∀ l, H.base l ∉ H.regionSet (dartRegion F.isTransverse t) := fun l hl =>
    h.not_marked ⟨l, hl⟩
  obtain ⟨c, u₁, u₂, hs, hu₁, hu₂, h0, h1, hv, hv'⟩ :=
    F.exists_fingerChart ht.1 ha.1 ht.dartRegion (hR ▸ ha.dartRegion) hw
  refine ⟨c, fun H' F' hf => ?_⟩
  obtain ⟨FF⟩ := hf.nonempty_fingerFrame F F' h0 h1 hv hv'
  obtain ⟨I, hI⟩ := FF.exists_iso_old hf hw h (ht.congr hu₁) (ha.congr hu₂) (hs ▸ hb)
  refine ⟨FF.hasPolygonRegions hf hpoly (times_nonempty hpoly hdense), fun p hp => ?_,
    FF.frame, I, fun d =>
    ⟨(congrArg (fun z : H'.Dart => (z.1 : S)) (hI d)).trans (FF.coe_old d),
      fun i' s σ w hd =>
      (congrArg (FF.frame.DartAt true i' s σ w) (hI d)).mpr (FF.insertion_alpha.dartAt hd)⟩⟩
  exact (hf.eventually_or_mem_edgeArc F (ht.congr hu₁) h0 hp).imp_right fun ⟨h₁, h₂⟩ =>
    ⟨h₁, F, t, Or.inl rfl, h₂⟩

/-- A slide of the map of polygons is the slide at a site, old darts keeping their places. -/
theorem exists_slideSite_samePlaces (hpoly : H.HasPolygonRegions o)
    (hw : ∀ l, H.base l ∈ H.complement) {t e : H.Dart} (h : F.toSquareMap.CanSlide t e) :
    ∃ (site : H.SlideSite o) (G : H.CurveFrame o) (t' e' : H.Dart),
      site.AreEnds G t' e' ∧ G.toSquareMap.CanSlide t' e' ∧
        F.EqOffEdge site.slidSystem.betaUnion t ∧ ∃ (F' : CurveFrame site.slidSystem o)
          (I : (F.toSquareMap.slide t e h).Iso F'.toSquareMap),
          F.SamePlaces F' fun d => I.toEquiv (.inl d) := by
  obtain ⟨site, G₁, t', e', hte, hends⟩ := F.exists_slideSite hpoly hw h
  -- the alpha bands of the given frame
  let G : H.CurveFrame o :=
    { isTransverse := F.isTransverse
      band := fun b => bif b then F.band true else G₁.band false
      isOrientedBand := fun b i => by
        cases b
        exacts [G₁.isOrientedBand false i, F.isOrientedBand true i]
      range_core := fun b i => by
        cases b
        exacts [G₁.range_core false i, F.range_core true i]
      disjoint := F.disjoint }
  have hends' : site.AreEnds G t' e' := ⟨hends.band_src, hends.band_over, hends.onEdge_src,
    hends.onEdge_over, hends.mod_two_src, hends.mod_two_over⟩
  have hlab : ∀ {i s σ w d}, F.DartAt true i s σ w d → G.DartAt true i s σ w d := fun hd => hd
  let I₀ := changeIso F G
  have finish : ∀ (h' : G.toSquareMap.CanSlide t' e')
      (J : (F.toSquareMap.slide t e h).Iso (G.toSquareMap.slide t' e' h')),
      (∀ d, J.toEquiv (.inl d) = .inl d) →
      ∃ (F' : CurveFrame site.slidSystem o) (I : (F.toSquareMap.slide t e h).Iso F'.toSquareMap),
        F.SamePlaces F' fun d => I.toEquiv (.inl d) := by
    intro h' J hJ
    obtain ⟨K, hK⟩ := SlideSite.exists_iso_slide_old hends' h' hpoly hw
    refine ⟨site.slidFrame G, J.trans K, fun d => ?_⟩
    have he : (J.trans K).toEquiv (.inl d) = site.oldDart G d :=
      (congrArg K.toEquiv (hJ d)).trans (hK d)
    refine ⟨?_, fun i' s σ w hd =>
      (congrArg ((site.slidFrame G).DartAt true i' s σ w) he).mpr
        (site.oldDart_dartAt_true (hlab hd))⟩
    obtain ⟨i, s, σ, w, hd⟩ := F.exists_dartAt true d
    exact (congrArg (fun z : site.slidSystem.Dart => (z.1 : S)) he).trans
      ((site.oldDart_dartAt_true (hlab hd)).1.trans hd.1.symm)
  have hoff : t' = t ∨ t' = F.edgeStep false t → F.EqOffEdge site.slidSystem.betaUnion t :=
    fun he p hp => (site.eventually_or_mem_edgeArc hends' hp).imp_right fun ⟨h₁, h₂⟩ =>
      ⟨h₁, G, t', he, h₂⟩
  rcases hte with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨site, G, _, _, hends', I₀.canSlide h, hoff (Or.inl rfl),
      finish (I₀.canSlide h) (I₀.slide h) fun _ => rfl⟩
  · exact ⟨site, G, _, _, hends', I₀.canSlide h.sB, hoff (Or.inr rfl),
      finish (I₀.canSlide h.sB) ((SquareMap.slideSwapIso h).trans (I₀.slide h.sB)) fun _ => rfl⟩

end CurveFrame

end Canon.Floer.Heegaard.CurveSystem

end
