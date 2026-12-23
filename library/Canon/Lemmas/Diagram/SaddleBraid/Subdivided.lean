/-
A subdivided code with one old crossing smoothed along its directions.
-/
import Canon.Diagram.SeifertResolution
import Canon.Lemmas.Diagram.Layout.OfVogelStep
import Canon.Lemmas.Diagram.SaddleBraid.Crossing

/-!
# A smoothing commutes with a subdivision

Let the code `Y` be `P` subdivided at two arcs and let an old crossing `p` be smoothed along the
directions in both codes.  If the two arcs lie on different Seifert circles, the smoothed `Y` is
the smoothed `P` subdivided at the two arcs into which those run, and these are again on different
Seifert circles, so neither separates.

## Main results

* `Diagram.PD.IsSubdivision.exists_resolve`: the smoothed codes.
* `Diagram.PD.IsDefectPair.not_sameCycle_of_strands`: the two arcs at a defect, named by their
  leaving ends, lie on different Seifert circles.
-/

namespace Diagram

namespace PD

variable {P Y : PD} {o : P.Orientation} {o' : Y.Orientation} {f : P.Crossing → Y.Crossing}
  {d : Bool → P.Dart} {z : Bool → Bool → Y.Dart} {ov : Bool}

/-- The smoothing along the directions is the Seifert smoothing. -/
theorem orientedState_eq_seifertResolution_apply (D : PD) (o : D.Orientation) (c : D.Crossing) :
    D.orientedState o c = D.seifertResolution o c := by
  rw [orientedState_apply]
  unfold seifertResolution sign
  cases (o.out (c, 0) == o.out (c, 1)) <;> cases D.oddOver c <;> rfl

/-- An old crossing keeps its smoothing along the directions. -/
theorem IsSubdivision.orientedState_old (h : IsSubdivision o o' f d z ov) (c : P.Crossing) :
    Y.orientedState o' (f c) = P.orientedState o c := by
  rw [orientedState_apply, orientedState_apply, h.out_old (c, 0), h.out_old (c, 1),
    show Y.oddOver (f c) = Y.isOver (f c, 1) from rfl, h.isOver_old (c, 1)]
  rfl

/-- A Seifert step of the smoothed code is one or two Seifert steps of the code. -/
theorem sameCycle_seifertPerm_resolve {p : P.Crossing} (hnd : ∀ j, (P.edge (p, j)).1 ≠ p)
    {b : Bool} (hb : P.seifertResolution o p = b) {o₀ : (P.resolve p b).Orientation}
    (ho₀ : ∀ u, o₀.out u = o.out (P.resolveDart p b u)) {u v : (P.resolve p b).Dart}
    (huv : ((P.resolve p b).seifertPerm o₀).SameCycle u v) :
    (P.seifertPerm o).SameCycle (P.resolveDart p b u) (P.resolveDart p b v) := by
  have hres : (P.resolve p b).seifertResolution o₀ =
      fun i => P.seifertResolution o (skip p i) := by
    funext i
    unfold seifertResolution sign
    rw [ho₀, ho₀]
    rfl
  have step : ∀ w, (P.seifertPerm o).SameCycle (P.resolveDart p b w)
      (P.resolveDart p b ((P.resolve p b).seifertPerm o₀ w)) := by
    intro w
    have hs := resolveDart_smooth (D := P) (c := p) (b := b) (P.seifertResolution o)
      ((P.resolve p b).edge w)
    rw [seifertPerm_apply, hres]
    erw [hs]
    rw [P.resolveDart_edge]
    set a := P.resolveDart p b w with ha
    have hap : a.1 ≠ p := skip_ne p w.1
    by_cases hp : (P.edge a).1 = p
    · have hs' : P.smooth (fun _ => b) (P.edge a) = P.seifertPerm o a := by
        rw [seifertPerm_apply]
        unfold smooth
        rw [hp, hb]
      have hne : (P.edge (P.seifertPerm o a)).1 ≠ p := by
        have h1 : (P.seifertPerm o a).1 = p := by
          rw [seifertPerm_apply, smooth_fst, hp]
        have := hnd (P.seifertPerm o a).2
        rwa [← h1, Prod.mk.eta, h1] at this
      rw [P.resolveEdge_of_edge p _ _ hap hp (by rwa [hs']), hs']
      exact ⟨2, rfl⟩
    · rw [P.resolveEdge_of_ne p _ _ hap hp]
      exact ⟨1, rfl⟩
  obtain ⟨i, -, hi⟩ := huv.exists_pow_eq'
  rw [← hi]
  clear hi
  induction i with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ i ih =>
    rw [pow_succ']
    exact ih.trans (step _)

/-- **A subdivision with an old crossing smoothed.**  If the two arcs lie on different Seifert
circles and the smoothed crossing is the end of no arc at both sides, the smoothed subdivided
code is the smoothed code subdivided at two arcs that do not separate it; these start where the
old arcs do, or where the old arcs are entered from the smoothed crossing. -/
theorem IsSubdivision.exists_resolve (h : IsSubdivision o o' f d z ov) {p : P.Crossing}
    (hnd : ∀ j, (P.edge (p, j)).1 ≠ p) {b : Bool} (hb : P.orientedState o p = b)
    (hsep : ∀ i, ¬ (P.seifertPerm o).SameCycle (d i) (d (!i)))
    {o₀ : (P.resolve p b).Orientation} (ho₀ : ∀ u, o₀.out u = o.out (P.resolveDart p b u))
    {o₀' : (Y.resolve (f p) b).Orientation}
    (ho₀' : ∀ u, o₀'.out u = o'.out (Y.resolveDart (f p) b u)) :
    ∃ (f₀ : (P.resolve p b).Crossing → (Y.resolve (f p) b).Crossing)
      (d₀ : Bool → (P.resolve p b).Dart) (z₀ : Bool → Bool → (Y.resolve (f p) b).Dart),
      IsSubdivision o₀ o₀' f₀ d₀ z₀ ov ∧
      (∀ a, Y.resolveDart (f p) b (f₀ a.1, a.2) =
        (f (P.resolveDart p b a).1, (P.resolveDart p b a).2)) ∧
      (∀ i j, Y.resolveDart (f p) b (z₀ i j) = z i j) ∧
      (∀ i, ((d i).1 ≠ p ∧ P.resolveDart p b (d₀ i) = d i) ∨
        ((d i).1 = p ∧ P.resolveDart p b ((P.resolve p b).edge (d₀ i)) = P.edge (d i))) ∧
      ∀ i, Relation.EqvGen (fun c c' : (P.resolve p b).Crossing => ∃ a : (P.resolve p b).Dart,
        a.1 = c ∧ ((P.resolve p b).edge a).1 = c' ∧
          ∀ i, a ≠ d₀ i ∧ a ≠ (P.resolve p b).edge (d₀ i))
        (d₀ i).1 ((P.resolve p b).edge (d₀ i)).1 := by
  classical
  have hsb : P.seifertResolution o p = b := by
    rw [← orientedState_eq_seifertResolution_apply, hb]
  -- the smoothing at `p` in both codes
  have hsm : ∀ a : P.Dart, a.1 = p → Y.smooth (fun _ => b) (f a.1, a.2) =
      (f (P.smooth (fun _ => b) a).1, (P.smooth (fun _ => b) a).2) := by
    intro a _
    unfold smooth
    rw [h.isOver_old]
    split_ifs <;> rfl
  have hsS : ∀ a : P.Dart, a.1 = p →
      P.smooth (fun _ => b) a = P.smooth (P.seifertResolution o) a := by
    intro a ha
    unfold smooth
    rw [ha, hsb]
  have hsout : ∀ a : P.Dart, a.1 = p → o.out (P.smooth (fun _ => b) a) = !o.out a := fun a ha => by
    rw [hsS a ha, out_smooth_seifert]
  have hnd' : ∀ a : P.Dart, a.1 = p → (P.edge a).1 ≠ p := fun a ha => by
    have := hnd a.2
    rwa [← ha, Prod.mk.eta, ha] at this
  have hsp : ∀ a : P.Dart, a.1 = p → (P.smooth (fun _ => b) a).1 = p := fun a ha =>
    (P.smooth_fst _ a).trans ha
  have hss : ∀ a : P.Dart, P.smooth (fun _ => b) (P.smooth (fun _ => b) a) = a :=
    fun a => P.smooth_involutive _ a
  let F : (P.resolve p b).Crossing → (Y.resolve (f p) b).Crossing := fun u =>
    unskip (f p) (f (skip p u)) fun e => skip_ne p u (h.inj e)
  have hF : ∀ a, Y.resolveDart (f p) b (F a.1, a.2) =
      (f (P.resolveDart p b a).1, (P.resolveDart p b a).2) := fun a =>
    Prod.ext (skip_unskip (f p) _ fun e => skip_ne p a.1 (h.inj e)) rfl
  have hzp : ∀ i j, (z i j).1 ≠ f p := fun i j => h.new i j p
  let z₀ : Bool → Bool → (Y.resolve (f p) b).Dart := fun i j =>
    (unskip (f p) (z i j).1 (hzp i j), (z i j).2)
  have hz₀ : ∀ i j, Y.resolveDart (f p) b (z₀ i j) = z i j := fun i j =>
    Prod.ext (skip_unskip _ _ (hzp i j)) rfl
  -- the start of an arc after the smoothing
  let s : Bool → P.Dart := fun i =>
    if (d i).1 = p then P.edge (P.smooth (fun _ => b) (d i)) else d i
  have hsne : ∀ i, (s i).1 ≠ p := fun i => by
    simp only [s]
    split_ifs with hi
    exacts [hnd' _ (hsp _ hi), hi]
  have hsout' : ∀ i, o.out (s i) = true := fun i => by
    simp only [s]
    split_ifs with hi
    · rw [o.out_edge, hsout _ hi, (h.chain i).1]
      rfl
    · exact (h.chain i).1
  have hscyc : ∀ i, (P.seifertPerm o).SameCycle (s i) (d i) := fun i => by
    simp only [s]
    split_ifs with hi
    · refine ⟨1, ?_⟩
      rw [zpow_one, seifertPerm_apply, P.edge_edge, ← hsS _ (hsp _ hi), hss]
    · exact Equiv.Perm.SameCycle.refl _ _
  let d₀ : Bool → (P.resolve p b).Dart := fun i => (unskip p (s i).1 (hsne i), (s i).2)
  have hd₀ : ∀ i, P.resolveDart p b (d₀ i) = s i := fun i =>
    Prod.ext (skip_unskip _ _ (hsne i)) rfl
  have hinj₀ := P.resolveDart_injective p b
  have hinjY := Y.resolveDart_injective (f p) b
  have hd₀ne : d₀ false ≠ d₀ true := fun e => by
    have e' := congrArg (P.resolveDart p b) e
    rw [hd₀, hd₀] at e'
    exact hsep false ((hscyc false).symm.trans (e' ▸ hscyc true))
  -- an arc that leaves an old dart away from `p` for `p` continues from the smoothing
  have hcont : ∀ a : P.Dart, o.out a = true → (∀ i, d i ≠ a) → (P.edge a).1 = p →
      Y.smooth (fun _ => b) (Y.edge (f a.1, a.2)) =
        (f (P.smooth (fun _ => b) (P.edge a)).1, (P.smooth (fun _ => b) (P.edge a)).2) := by
    intro a ha hne hp
    rw [h.edge_old a ha hne, hsm _ hp]
  have hPedge : ∀ i, P.resolveDart p b ((P.resolve p b).edge (d₀ i)) =
      if (P.edge (d i)).1 = p then P.edge (P.smooth (fun _ => b) (P.edge (d i)))
        else P.edge (d i) := by
    intro i
    rw [P.resolveDart_edge, hd₀]
    by_cases hi : (d i).1 = p
    · simp only [s, if_pos hi, if_neg (hnd' _ hi)]
      rw [P.resolveEdge_of_edge p b _ (hnd' _ (hsp _ hi)) (by rw [P.edge_edge]; exact hsp _ hi)
        (by rw [P.edge_edge, hss]; exact hnd' _ hi), P.edge_edge, hss]
    · simp only [s, if_neg hi]
      split_ifs with he
      · exact P.resolveEdge_of_edge p b _ hi he (hnd' _ (hsp _ he))
      · exact P.resolveEdge_of_ne p b _ hi he
  refine ⟨F, d₀, z₀, ⟨fun u v e => ?_, fun a => ?_, fun a => ?_, fun a ha hne => ?_, fun i => ?_,
    hd₀ne, fun i j a e => ?_, fun i j => ?_, fun w hw => ?_⟩, hF, hz₀, fun i => ?_, fun i => ?_⟩
  · have e' := congrArg (skip (f p)) e
    simp only [F, skip_unskip] at e'
    exact skip_injective p (h.inj e')
  · rw [ho₀', hF, h.out_old, ho₀]
  · show Y.isOver (Y.resolveDart (f p) b (F a.1, a.2)) = P.isOver (P.resolveDart p b a)
    rw [hF]
    exact h.isOver_old _
  · rw [ho₀] at ha
    apply hinjY
    rw [Y.resolveDart_edge, hF, hF, P.resolveDart_edge]
    set e := P.resolveDart p b a with he
    have hep : e.1 ≠ p := skip_ne p a.1
    have hed : ∀ i, d i ≠ e := fun i hi => by
      have : s i = e := by simp only [s, if_neg (hi ▸ hep), hi]
      exact hne i (hinj₀ ((hd₀ i).trans this))
    have hfe : ((f e.1, e.2) : Y.Dart).1 ≠ f p := fun w => hep (h.inj w)
    by_cases hp : (P.edge e).1 = p
    · set g := P.smooth (fun _ => b) (P.edge e) with hg
      have hgp : g.1 = p := hsp _ hp
      have hgout : o.out g = true := by rw [hg, hsout _ hp, o.out_edge, ha]; rfl
      have hgd : ∀ i, d i ≠ g := fun i hi => by
        have : s i = e := by
          simp only [s, if_pos (hi ▸ hgp)]
          rw [hi, hg, hss, P.edge_edge]
        exact hne i (hinj₀ ((hd₀ i).trans this))
      rw [P.resolveEdge_of_edge p b _ hep hp (hnd' _ hgp),
        Y.resolveEdge_of_edge (f p) b _ hfe
          (by rw [h.edge_old e ha hed]; exact congrArg f hp)
          (by rw [hcont e ha hed hp, h.edge_old g hgout hgd]
              exact fun w => hnd' _ hgp (h.inj w)),
        hcont e ha hed hp, h.edge_old g hgout hgd]
    · rw [P.resolveEdge_of_ne p b _ hep hp, Y.resolveEdge_of_ne (f p) b _ hfe
        (by rw [h.edge_old e ha hed]; exact fun w => hp (h.inj w)), h.edge_old e ha hed]
  · obtain ⟨hout, h1, h2, h3⟩ := h.chain i
    refine ⟨by rw [ho₀, hd₀, hsout'], ?_, ?_, ?_⟩
    · apply hinjY
      rw [Y.resolveDart_edge, hF, hd₀, hz₀]
      by_cases hi : (d i).1 = p
      · set g := P.smooth (fun _ => b) (d i) with hg
        have hgp : g.1 = p := hsp _ hi
        have hgd : ∀ j, d j ≠ P.edge g := fun j hj => by
          have hcyc : (P.seifertPerm o).SameCycle (d j) (d i) := by
            refine ⟨1, ?_⟩
            rw [zpow_one, seifertPerm_apply, hj, P.edge_edge, ← hsS _ hgp, hg, hss]
          rcases Bool.eq_or_eq_not j i with rfl | rfl
          · exact hnd' _ hgp ((congrArg (fun w : P.Dart => w.1) hj).symm.trans hi)
          · exact hsep i hcyc.symm
        have hgo : o.out (P.edge g) = true := by rw [o.out_edge, hg, hsout _ hi, hout]; rfl
        have e1 : Y.edge (f (P.edge g).1, (P.edge g).2) = (f g.1, g.2) := by
          rw [h.edge_old _ hgo hgd, P.edge_edge]
        have hne' : ((f (P.edge g).1, (P.edge g).2) : Y.Dart).1 ≠ f p := fun w =>
          hnd' _ hgp (h.inj w)
        simp only [s, if_pos hi]
        rw [← hg, Y.resolveEdge_of_edge (f p) b _ hne' (by rw [e1]; exact congrArg f hgp)
          (by rw [e1, hsm _ hgp, hss, h1]; exact hzp i false), e1, hsm _ hgp, hss, h1]
      · simp only [s, if_neg hi]
        rw [Y.resolveEdge_of_ne (f p) b _ (fun w => hi (h.inj w))
          (by rw [h1]; exact hzp i false), h1]
    · apply hinjY
      rw [Y.resolveDart_edge, hz₀,
        show Y.resolveDart (f p) b ((Y.resolve (f p) b).opp (z₀ i false)) =
          Y.opp (Y.resolveDart (f p) b (z₀ i false)) from rfl, hz₀,
        Y.resolveEdge_of_ne (f p) b (Y.opp (z i false)) (hzp i false)
          (by rw [h2]; exact hzp i true), h2]
    · apply hinjY
      rw [Y.resolveDart_edge,
        show Y.resolveDart (f p) b ((Y.resolve (f p) b).opp (z₀ i true)) =
          Y.opp (Y.resolveDart (f p) b (z₀ i true)) from rfl, hz₀, hF, hPedge]
      split_ifs with he
      · set g := P.smooth (fun _ => b) (P.edge (d i)) with hg
        have hgp : g.1 = p := hsp _ he
        have hgo : o.out g = true := by rw [hg, hsout _ he, o.out_edge, hout]; rfl
        have hgd : ∀ j, d j ≠ g := fun j hj => by
          rcases Bool.eq_or_eq_not j i with rfl | rfl
          · exact hnd' _ hgp (hj ▸ he)
          · refine hsep i ⟨1, ?_⟩
            rw [zpow_one, seifertPerm_apply, ← hsS _ he, hj]
        rw [Y.resolveEdge_of_edge (f p) b (Y.opp (z i true)) (hzp i true)
          (by rw [h3]; exact congrArg f he)
          (by rw [h3, hsm _ he, h.edge_old g hgo hgd]; exact fun w => hnd' _ hgp (h.inj w)),
          h3, hsm _ he, h.edge_old g hgo hgd]
      · rw [Y.resolveEdge_of_ne (f p) b (Y.opp (z i true)) (hzp i true)
          (by rw [h3]; exact fun w => he (h.inj w)), h3]
  · have e' := congrArg (skip (f p)) e
    simp only [F, z₀, skip_unskip] at e'
    exact h.new i j _ e'
  · show Y.isOver (Y.resolveDart (f p) b (z₀ i j)) = _
    rw [hz₀]
    exact h.over i j
  · obtain ⟨i, j, hij⟩ := h.cover (Y.resolveDart (f p) b w) fun a ha => by
      by_cases hap : a = p
      · exact skip_ne (f p) w.1 (hap ▸ ha)
      · refine hw (unskip p a hap) (skip_injective (f p) ?_)
        simp only [F, skip_unskip]
        exact ha
    refine ⟨i, j, hij.imp (fun e => hinjY (e.trans (hz₀ i j).symm)) fun e => hinjY ?_⟩
    rw [e, ← hz₀ i j]
    rfl
  · by_cases hi : (d i).1 = p
    · refine Or.inr ⟨hi, ?_⟩
      rw [hPedge, if_neg (hnd' _ hi)]
    · refine Or.inl ⟨hi, ?_⟩
      rw [hd₀]
      simp only [s, if_neg hi]
  · have hne₀ : ¬ ((P.resolve p b).seifertPerm o₀).SameCycle (d₀ i) (d₀ (!i)) := fun hc => by
      have := sameCycle_seifertPerm_resolve hnd hsb ho₀ hc
      rw [hd₀, hd₀] at this
      exact hsep i ((hscyc i).symm.trans (this.trans (hscyc (!i))))
    refine (joined_of_not_sameCycle ?_ hne₀).mono fun c c' ⟨a, h1, h2, k1, k2, k3, k4⟩ =>
      ⟨a, h1, h2, fun j => ?_⟩
    · rw [ho₀, ho₀, hd₀, hd₀, hsout', hsout']
    · rcases Bool.eq_or_eq_not j i with rfl | rfl
      exacts [⟨k1, k2⟩, ⟨k3, k4⟩]

/-- The two arcs at a defect, named by their leaving ends, lie on different Seifert circles. -/
theorem IsDefectPair.not_sameCycle_of_strands {x e : P.Dart} (h : P.IsDefectPair o x e)
    {d : Bool → P.Dart} (hdx : d false = x ∨ d false = P.edge x)
    (hde : d true = e ∨ d true = P.edge e) (hout : ∀ i, o.out (d i) = true) (i : Bool) :
    ¬ (P.seifertPerm o).SameCycle (d i) (d (!i)) := by
  suffices key : ¬ (P.seifertPerm o).SameCycle (d false) (d true) by
    cases i
    exacts [key, fun hc => key hc.symm]
  have hconj : P.edgePerm * P.seifertPerm o * P.edgePerm⁻¹ = (P.seifertPerm o)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left (Equiv.ext fun w => ?_)
    have hinv : P.edgePerm⁻¹ = P.edgePerm := Equiv.ext fun w => by
      rw [Equiv.Perm.inv_eq_iff_eq]
      exact (P.edge_edge w).symm
    rw [hinv]
    show P.edge (P.smooth (P.seifertResolution o) (P.edge (P.edge
      (P.smooth (P.seifertResolution o) (P.edge w))))) = w
    rw [P.edge_edge, P.smooth_involutive, P.edge_edge]
  intro hc
  rcases hdx with hx | hx <;> rcases hde with he | he <;> rw [hx, he] at hc
  · exact h.2.2 hc
  · have h1 := hout false
    have h2 := hout true
    rw [hx, h.2.1] at h1
    rw [he, o.out_edge, h1] at h2
    simp at h2
  · have h1 := hout false
    have h2 := hout true
    rw [hx, o.out_edge, h.2.1] at h1
    rw [he] at h2
    rw [h2] at h1
    simp at h1
  · have hc' := (Equiv.Perm.sameCycle_conj (g := P.edgePerm) (f := P.seifertPerm o)
      (x := P.edge x) (y := P.edge e)).1 (by rw [hconj, Equiv.Perm.sameCycle_inv]; exact hc)
    have hinv : ∀ w, P.edgePerm⁻¹ (P.edge w) = w := fun w => by
      rw [Equiv.Perm.inv_eq_iff_eq]
      rfl
    rw [hinv, hinv] at hc'
    exact h.2.2 hc'

end PD

end Diagram
