import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Picture
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.CutComponents
import Canon.Lemmas.FiniteTypeFoundations.QTangle.WritheParity
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.DrawnWrithe

/-!
# The crossings of a drawn q-tangle diagram

A crossing level of a drawn diagram carries one double point of the projection of the tangle.
Above it the branch of larger slope runs through the right point of the cut, the other through the
left one, and these points tell the components of the two branches.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.IsPictureAt.mem_walk_iff`: the walk through a point of a
  cut.
* `FiniteTypeFoundations.QTangleDecomposition.IsPictureAt.exists_crossing`: the point of a crossing.
* `FiniteTypeFoundations.QTangleDecomposition.IsPictureAt.exists_doublePoints`: the double points of two
  components add up to the writhe.
-/

noncomputable section

namespace FiniteTypeFoundations.QTangleDecomposition.IsPictureAt

open Set Filter TangleB DrawnTangle
open Autonomous.WordCat (Slab Gen)
open Kontsevich (Level)
open Kontsevich.CutWalk (slabRow)
open Diagram (simpleThrough)
open scoped Topology

variable {X : Type} {a c : ℕ} {D : QTangleDecomposition X} {e : X ≃ Fin a ⊕ Fin c} {T : TangleB a c}
  {z : ℕ → ℝ} (h : D.IsPictureAt e T z)

include h

/-- The heights of a picture cut the tangle into the windows of the levels. -/
theorem isCut : IsCut T D.top D.bottom D.levels z :=
  ⟨D.joins, h.decreasing, h.bottom_pos, h.top_lt, h.above, h.below, h.level,
    fun j hj => (h.cut ⟨j, Nat.lt_succ_of_le hj⟩).1⟩

/-- The walk through a point of a cut is that of the component at the point. -/
theorem mem_walk_iff {κ : Fin a ⊕ Fin c} {σ : ℝ} {j : ℕ}
    (hσ : σ ∈ interior (familyDomain (a := a) (c := c) κ)) (hj : j ≤ D.levels.length)
    (hz : (T.comp κ σ).2.2 = z j) (x : X) : (j, place T κ σ) ∈ D.walk x ↔ e x = κ := by
  have one : ∀ y, (j, place T κ σ) ∈ D.walk y → e y = κ := fun y hy => by
    obtain ⟨t, ht, hty, htp⟩ := (h.cut ⟨j, Nat.lt_succ_of_le hj⟩).2 y _ hy
    have hti : t ∈ interior (familyDomain (a := a) (c := c) (e y)) := by
      refine T.mem_interior_familyDomain ht ?_
      rw [hty]
      exact h.mem_Ioo hj
    refine (h.isCut.eq_of_place hj hti hty hσ hz ?_).1
    rw [place_eq_ncard_carrier, hty]
    exact htp
  refine ⟨one x, fun hx => ?_⟩
  obtain ⟨y, hy, -⟩ := D.covers _ (h.isCut.isUp_cut hj hσ hz).1
  rwa [e.injective (hx.trans (one y hy).symm)]

/-- The next point of a cut along a component is on its walk. -/
theorem eventually_target_mem_walk {x : X} {τ : ℝ}
    (hτ : τ ∈ interior (familyDomain (a := a) (c := c) (e x))) :
    ∀ᶠ r in 𝓝[≠] τ, h.isCut.target (e x) r ∈ D.walk x := by
  have hC := h.isCut
  have cut : ∀ {σ : ℝ} {j : ℕ}, σ ∈ interior (familyDomain (a := a) (c := c) (e x)) →
      j ≤ D.levels.length → (T.comp (e x) σ).2.2 = z j →
      ∀ᶠ r in 𝓝[≠] σ, (hC.target (e x) r ∈ D.walk x) = True := by
    intro σ j hσ hj hz
    obtain ⟨hbef, haft⟩ := hC.eventually_target_cut hj hσ hz
    have hs := (h.mem_walk_iff hσ hj hz x).2 rfl
    rw [← nhdsLT_sup_nhdsGT, eventually_sup]
    refine ⟨hbef.mono fun r hr => eq_true (hr.symm ▸ hs), haft.mono fun r hr => eq_true ?_⟩
    rw [hr]
    cases hn : QTangle.next? D.top D.levels (j, place T (e x) σ) with
    | none => exact hs
    | some u => exact (D.mem_walk_iff_of_next? (hC.isUp_cut hj hσ hz).1 hn).1 hs
  have loc : ∀ σ ∈ interior (familyDomain (a := a) (c := c) (e x)),
      ∃ u, ∀ᶠ r in 𝓝[≠] σ, (hC.target (e x) r ∈ D.walk x) = u := fun σ hσ => by
    by_cases hy : ∀ i ≤ D.levels.length, (T.comp (e x) σ).2.2 ≠ z i
    · obtain ⟨u, hu⟩ := hC.eventually_target hσ hy
      exact ⟨_, hu.mono fun r hr => by rw [hr]⟩
    · push Not at hy
      obtain ⟨i, hi, hi'⟩ := hy
      exact ⟨True, cut hσ hi hi'⟩
  obtain ⟨σ, j, hj, hσ, hz⟩ := hC.exists_hit (e x)
  obtain ⟨u, hu⟩ := loc τ hτ
  obtain rfl : u = True := eq_of_eventually_eq (isPreconnected_params _)
    (fun r => hC.target (e x) r ∈ D.walk x) loc hτ hσ hu (cut hσ hj hz)
  exact hu.mono fun r hr => of_eq_true hr

/-- A branch through the node of a crossing level reaches the cut above at the right point if its
slope is the larger one and at the left point otherwise. -/
theorem mem_walk_branch {j i : ℕ} (hj : j < D.levels.length) {s : Slab RibbonCat.sig}
    {b : Bool × Bool × Bool} (hg : s.gen = .box b) (hi : s.left.length = i) {ζ xn u v : ℝ}
    (hrow : D.levels[j].shape.row = slabRow s) (hnode : h.isCut.node j = ζ)
    (hLu : T.IsLevelWord 0 u ζ s.left) (hmid : T.IsLayerAt u v ζ ⟨[], s.gen, []⟩) (hu : 0 ≤ u)
    (hxu : u < xn) (hxv : xn < v) {κ κ' : Fin a ⊕ Fin c} {t t' : ℝ}
    (ht : t ∈ interior (familyDomain (a := a) (c := c) κ))
    (ht' : t' ∈ interior (familyDomain (a := a) (c := c) κ'))
    (hp : proj (T.comp κ t) = (xn, ζ)) (hp' : proj (T.comp κ' t') = (xn, ζ))
    (hw : (deriv (T.comp κ) t).2.2 ≠ 0) (hw' : (deriv (T.comp κ') t').2.2 ≠ 0)
    (hm : slope T κ t ≠ slope T κ' t') :
    ((j, i + if slope T κ' t' < slope T κ t then 1 else 0) : ℕ × ℕ) ∈
      D.walk (e.symm κ) := by
  obtain ⟨n1, n2, -, -⟩ := h.isCut.node_spec hj
  rw [hnode] at n1 n2
  have hhz : (T.comp κ t).2.2 = ζ := congrArg Prod.snd hp
  have hstrict : HasStrictDerivAt (fun r => (T.comp κ r).2.2) (deriv (T.comp κ) t).2.2 t := by
    have h' := (T.contDiff_comp_height κ).contDiffAt.hasStrictDerivAt (x := t) (by simp)
    rwa [T.deriv_comp_height] at h'
  have habove : ∃ᶠ r in 𝓝 t, ζ < (T.comp κ r).2.2 := by
    have hf : ∃ᶠ y in 𝓝 ζ, ζ < y :=
      (Filter.Eventually.frequently (f := 𝓝[>] ζ) eventually_mem_nhdsWithin).filter_mono
        nhdsWithin_le_nhds
    rw [← hhz, ← hstrict.map_nhds_eq hw, Filter.frequently_map, hhz] at hf
    exact hf
  rw [hg] at hmid
  have hwalk : ∀ᶠ r in 𝓝 t, r ≠ t → h.isCut.target κ r ∈ D.walk (e.symm κ) := by
    have h' := h.eventually_target_mem_walk (x := e.symm κ) (τ := t)
      (by rwa [e.apply_symm_apply])
    simpa only [e.apply_symm_apply, eventually_nhdsWithin_iff, mem_compl_iff,
      mem_singleton_iff] using h'
  have hwin : ∀ᶠ r in 𝓝 t, (T.comp κ r).2.2 < z j :=
    (T.contDiff_comp_height κ).continuous.continuousAt.eventually_lt continuousAt_const
      (hhz.trans_lt n2)
  obtain ⟨r, hr, ⟨hplace, hrwalk⟩, hrz⟩ := (habove.and_eventually
    (((eventually_place_cross hLu hmid hu hxu hxv ht ht' hp hp' hw hw' hm).and hwalk).and
      hwin)).exists
  have hne : r ≠ t := fun e' => hr.ne' (e' ▸ hhz)
  have hP : place T κ r = i + if slope T κ' t' < slope T κ t then 1 else 0 := by
    rw [hplace hr.ne', hi]
    simp only [mul_pos_iff_of_pos_right (sub_pos.2 hr), sub_pos]
  have hm' := hrwalk hne
  rw [h.isCut.target_window hj (n1.trans hr) hrz,
    show sideEnd T κ (h.isCut.node j) r = (true, place T κ r) from
      Prod.ext (decide_eq_true (hnode ▸ hr)) rfl, hP, QTangle.getD_rows hj] at hm'
  set p := i + if slope T κ' t' < slope T κ t then 1 else 0
  have hlt : ((true, p) : Bool × ℕ).2 <
      Diagram.simpleEnds D.levels[j].shape.row ((true, p) : Bool × ℕ).1 := by
    have hle : p ≤ i + 1 := by show i + _ ≤ _; split <;> omega
    rw [hrow]
    show p < Diagram.simpleEnds (slabRow s) true
    obtain ⟨q, b₁, b₂⟩ := b
    cases q <;>
      simp [slabRow, hg, Kontsevich.CutWalk.piece, Diagram.Elementary.ends, Diagram.simpleEnds,
        ← hi] at hle ⊢ <;> omega
  split_ifs at hm' with hdec
  · exact (D.mem_walk_exitPoint_iff hj hlt _).1 hm'
  · exact hm'

/-- **The point of a crossing.** A crossing level has one double point, a crossing of its kind;
its branch of larger slope is on the component through the right point above it, the other on
that through the left point. -/
theorem exists_crossing {j : ℕ} (hj : j < D.levels.length) {pos : Bool}
    {t₀ : FreeMagma Unit} {i : ℕ} {hi₀ : i < t₀.length}
    (hl : D.levels[j].shape = .crossing pos t₀ i (hi := hi₀)) :
    ∃ (q : ℝ × ℝ) (s₁ s₂ : Bool) (κ κ' : Fin a ⊕ Fin c) (t t' : ℝ),
      T.IsCross q pos s₁ s₂ ∧ (D.isUp (j, i) = D.isUp (j, i + 1) ↔ s₁ = s₂) ∧
      z (j + 1) < q.2 ∧ q.2 < z j ∧
      (∀ J ∈ T.jets, ∀ J' ∈ T.jets, proj J.1 = proj J'.1 → J.1 ≠ J'.1 →
        J.1.2.2 ∈ Icc (z (j + 1)) (z j) → proj J.1 = q) ∧
      t ∈ familyDomain κ ∧ t' ∈ familyDomain κ' ∧ proj (T.comp κ t) = q ∧
      proj (T.comp κ' t') = q ∧ T.comp κ t ≠ T.comp κ' t' ∧
      (∀ J ∈ T.jets, proj J.1 = q → J.1 = T.comp κ t ∨ J.1 = T.comp κ' t') ∧
      ∀ x, ((j, i + 1) ∈ D.walk x ↔ e x = κ) ∧ ((j, i) ∈ D.walk x ↔ e x = κ') := by
  have hC := h.isCut
  have hw := hC.window ⟨j, hj⟩
  obtain ⟨hrow, -⟩ := row_eq_of_levelSlab D.levels[j]
  obtain ⟨s, hs, hgen, hleft⟩ : ∃ s, levelSlab D.levels[j] = some s ∧
      s.gen = .box (pos,
        ((Level.signList D.levels[j].bottom).map not).getD i true,
        ((Level.signList D.levels[j].bottom).map not).getD (i + 1) true) ∧
      s.left = ((Level.signList D.levels[j].top).map not).take i := by
    exact ⟨⟨((Level.signList D.levels[j].top).map not).take i, .box (pos,
        ((Level.signList D.levels[j].bottom).map not).getD i true,
        ((Level.signList D.levels[j].bottom).map not).getD (i + 1) true),
        ((Level.signList D.levels[j].top).map not).drop (i + 2)⟩,
      by simp [levelSlab, hl], rfl, rfl⟩
  simp only [Fin.getElem_fin, hs, Option.toList_some] at hw
  obtain ⟨ζ, hlo, hhi, hlay, hreg⟩ := hw.exists_layer_of_singleton
  obtain ⟨⟨hT, hB⟩, hdir⟩ := orientedRow_through D.levels[j].oriented
  have hlen : (Level.signList D.levels[j].top).length = i + 2 + (t₀.length - 1 - i) ∧
      (Level.signList D.levels[j].bottom).length = i + 2 + (t₀.length - 1 - i) := by
    rw [hT, hB, hl]
    cases pos <;> simp [Level.Shape.row, Diagram.simpleEnds, Diagram.Elementary.ends] <;> omega
  have hsl : s.left.length = i := by rw [hleft]; simp; omega
  obtain ⟨xn, u, v, hu₀, hux, hxv, hvW, hn, hL, hR, hLu, hRv, hmid, -⟩ := hlay.exists_windows
  have honly : ∀ J ∈ T.jets, ∀ J' ∈ T.jets, proj J.1 = proj J'.1 → J.1 ≠ J'.1 →
      J.1.2.2 ∈ Icc (z (j + 1)) (z j) → proj J.1 = (xn, ζ) := fun J hJ J' hJ' he hne hz =>
    (eq_node_of_proj_eq hn hL hR hreg hJ hJ' he hne hz).1
  rw [hgen] at hn
  -- the sign
  have hsame : D.isUp (j, i) = D.isUp (j, i + 1) ↔
      ((Level.signList D.levels[j].bottom).map not).getD i true =
        ((Level.signList D.levels[j].bottom).map not).getD (i + 1) true := by
    have key : ∀ k, k < 2 →
        endDir (Level.signList D.levels[j].top) (Level.signList D.levels[j].bottom)
            (true, i + (1 - k)) =
          endDir (Level.signList D.levels[j].top) (Level.signList D.levels[j].bottom)
            (false, i + k) := by
      intro k hk
      have hrow' := hrow s hs
      have hthr : simpleThrough D.levels[j].shape.row (false, i + k) = (true, i + (1 - k)) := by
        rw [hrow', ← hsl, Kontsevich.CutWalk.simpleThrough_slabRow_mid s false (by
          rw [hgen]; cases pos <;> simpa [Kontsevich.CutWalk.piece, Diagram.Elementary.ends]
            using hk), hgen]
        interval_cases k <;> cases pos <;>
          simp [Kontsevich.CutWalk.piece, Diagram.Elementary.through]
      have := hdir (false, i + k) (by
        show i + k < Diagram.simpleEnds D.levels[j].shape.row false
        omega)
      rw [hthr] at this
      simpa using this
    have hgd : ∀ (l : List Bool) (n : ℕ), (l.map not).getD n true = !l.getD n false := fun l n =>
      List.getD_map l false not
    have h0 := key 0 (by omega)
    have h1 := key 1 (by omega)
    simp only [endDir, if_true, Bool.false_eq_true, if_false, add_zero, Nat.sub_zero,
      Nat.sub_self] at h0 h1
    simp only [QTangleDecomposition.isUp, QTangle.isUp, QTangle.getD_dirs_top D.joins hj, hgd, ← h0,
      ← h1, Bool.not_inj_iff]
    exact eq_comm
  -- the two branches
  have hnode : hC.node j = ζ := by
    obtain ⟨n1, n2, nreg, -⟩ := hC.node_spec hj
    by_contra hne
    obtain ⟨l, hlw⟩ := nreg ζ ⟨hlo.le, hhi.le⟩ (Ne.symm hne)
    obtain ⟨J, hJ, J', hJ', hq, hq', hy, -⟩ := id hn
    exact hy (congrArg (fun p => p.1.2.1)
      (hlw.eq_of_proj_eq hJ hJ' (congrArg Prod.snd hq) (hq.trans hq'.symm)))
  obtain ⟨J, hJ, J', hJ', hJq, hJq', hy, hall, hw₁, hw₂, hslope, -⟩ := id hn
  obtain ⟨κ, t, ht, rfl⟩ := T.mem_jets_iff_comp.1 hJ
  obtain ⟨κ', t', ht', rfl⟩ := T.mem_jets_iff_comp.1 hJ'
  have hdom : ∀ {κ : Fin a ⊕ Fin c} {r : ℝ}, r ∈ familyDomain κ → proj (T.comp κ r) = (xn, ζ) →
      r ∈ interior (familyDomain (a := a) (c := c) κ) := fun {κ r} hr hp =>
    T.mem_interior_familyDomain hr (by
      rw [show (T.comp κ r).2.2 = ζ from congrArg Prod.snd hp]
      exact ⟨(hC.mem_Ioo (j := j + 1) hj).1.trans hlo, hhi.trans (hC.mem_Ioo hj.le).2⟩)
  have hfam : ∀ {κ : Fin a ⊕ Fin c} {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → r ∈ familyDomain κ :=
    fun {κ r} hr => by
      rcases κ with l | l
      · exact hr
      · exact mem_univ _
  have hti : t ∈ interior (familyDomain (a := a) (c := c) κ) := hdom (hfam ht) hJq
  have hti' : t' ∈ interior (familyDomain (a := a) (c := c) κ') := hdom (hfam ht') hJq'
  have hsl' : slope T κ' t' < slope T κ t := hslope
  have hA := h.mem_walk_branch hj hgen hsl (hrow s hs) hnode hLu hmid hu₀.le hux hxv hti hti'
    hJq hJq' hw₁ hw₂ hsl'.ne'
  have hB := h.mem_walk_branch hj hgen hsl (hrow s hs) hnode hLu hmid hu₀.le hux hxv hti' hti
    hJq' hJq hw₂ hw₁ hsl'.ne
  rw [if_pos hsl'] at hA
  rw [if_neg hsl'.not_gt, add_zero] at hB
  have huniq : ∀ {m : ℕ} {κ : Fin a ⊕ Fin c}, (j, m) ∈ D.walk (e.symm κ) →
      ∀ x, (j, m) ∈ D.walk x ↔ e x = κ := fun {m κ} hm x => by
    refine ⟨fun hx => ?_, fun hx => by rwa [← hx, e.symm_apply_apply] at hm⟩
    obtain ⟨y, -, hy⟩ := D.covers _ ((D.walk_nodup x).2 _ hx)
    rw [hy x hx, ← hy _ hm, e.apply_symm_apply]
  exact ⟨(xn, ζ), _, _, κ, κ', t, t', hn, hsame, hlo, hhi, honly, hfam ht, hfam ht', hJq, hJq',
    fun e' => hy (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e'), hall,
    fun x => ⟨huniq hA x, huniq hB x⟩⟩

/-- **The double points of two components add up to the writhe.** There is a finite set of the
points of the plane under two inner points, one of each of the components `d` and `d'`; they are
crossings, and the sum of their signs is the writhe of the two components. -/
theorem exists_doublePoints (d d' : Fin a ⊕ Fin c) [DecidableEq X] :
    ∃ (Q : Finset (ℝ × ℝ)) (ε : ℝ × ℝ → ℤ),
      (∀ q, q ∈ Q ↔ ∃ σ ∈ interior (familyDomain d), ∃ σ' ∈ interior (familyDomain d'),
        T.comp d σ ≠ T.comp d' σ' ∧ proj (T.comp d σ) = q ∧ proj (T.comp d' σ') = q) ∧
      (∀ q ∈ Q, ∃ p s t, T.IsCross q p s t) ∧
      (∀ q p s t, T.IsCross q p s t → ε q = if (p = true ↔ s = t) then 1 else -1) ∧
      D.writhe (e.symm d) (e.symm d') = ∑ q ∈ Q, ε q := by
  classical
  set x := e.symm d
  set x' := e.symm d'
  have hC := h.isCut
  let ε : ℝ × ℝ → ℤ := fun q => if hq : ∃ g : Bool × Bool × Bool, T.IsCross q g.1 g.2.1 g.2.2 then
    if (hq.choose.1 = true ↔ hq.choose.2.1 = hq.choose.2.2) then 1 else -1 else 0
  have hε : ∀ q p s t, T.IsCross q p s t → ε q = if (p = true ↔ s = t) then 1 else -1 := by
    intro q p s t hq
    have hex : ∃ g : Bool × Bool × Bool, T.IsCross q g.1 g.2.1 g.2.2 := ⟨(p, s, t), hq⟩
    obtain ⟨h1, h2, h3⟩ := hex.choose_spec.unique hq
    simp only [ε, dif_pos hex, h1, h2, h3]
  let Dbl : ℝ × ℝ → Prop := fun q => ∃ σ ∈ interior (familyDomain d),
    ∃ σ' ∈ interior (familyDomain d'),
      T.comp d σ ≠ T.comp d' σ' ∧ proj (T.comp d σ) = q ∧ proj (T.comp d' σ') = q
  have hjet : ∀ {d : Fin a ⊕ Fin c} {σ}, σ ∈ interior (familyDomain d) →
      (T.comp d σ, deriv (T.comp d) σ) ∈ T.jets := fun {d σ} hσ => by
    rcases d with i | i
    exacts [Or.inl ⟨i, σ, interior_subset hσ, rfl⟩, Or.inr ⟨i, σ, rfl⟩]
  have hflat : ∀ {y : ℝ} {l : List Bool}, T.IsLevelWord 0 T.width y l →
      ∀ {q}, Dbl q → q.2 ≠ y := by
    rintro y l hlw q ⟨σ, hi, σ', hi', hne, hq, hq'⟩ hy
    exact hne (congrArg Prod.fst (hlw.eq_of_proj_eq (hjet hi) (hjet hi')
      ((congrArg Prod.snd hq).trans hy) (hq.trans hq'.symm)))
  -- the double points in a window
  have hwin : ∀ j : Fin D.levels.length, ∃ S : Finset (ℝ × ℝ),
      (∀ q, q ∈ S ↔ Dbl q ∧ q.2 ∈ Icc (z ((j : ℕ) + 1)) (z j)) ∧
      (∀ q ∈ S, z ((j : ℕ) + 1) < q.2 ∧ q.2 < z j ∧ ∃ p s t, T.IsCross q p s t) ∧
      D.crossingSign x x' j D.levels[j].shape = ∑ q ∈ S, ε q := by
    intro j
    have hw := hC.window j
    have none : (∀ σ ∈ interior (familyDomain d), ∀ σ' ∈ interior (familyDomain d'),
        T.comp d σ ≠ T.comp d' σ' → proj (T.comp d σ) = proj (T.comp d' σ') →
        (T.comp d σ).2.2 ∈ Icc (z ((j : ℕ) + 1)) (z j) → False) →
        D.crossingSign x x' j D.levels[j].shape = 0 →
        ∃ S : Finset (ℝ × ℝ),
        (∀ q, q ∈ S ↔ Dbl q ∧ q.2 ∈ Icc (z ((j : ℕ) + 1)) (z j)) ∧
        (∀ q ∈ S, z ((j : ℕ) + 1) < q.2 ∧ q.2 < z j ∧ ∃ p s t, T.IsCross q p s t) ∧
        D.crossingSign x x' j D.levels[j].shape = ∑ q ∈ S, ε q := by
      intro hno h0
      refine ⟨∅, fun q => ?_, by simp, by simpa using h0⟩
      simp only [Finset.notMem_empty, false_iff, not_and]
      rintro ⟨σ, hi, σ', hi', hne, hq, hq'⟩ hy
      exact hno σ hi σ' hi' hne (hq.trans hq'.symm) (hq ▸ hy :)
    induction hsh : D.levels[j].shape using Level.Shape.kind_cases with
    | @crossing pos t₀ i hi =>
      obtain ⟨q₀, s₁, s₂, κ, κ', t, t', hcr, hsame, hlo, hhi, honly, ht, ht', hq, hq', hne,
        hall, hwalk⟩ := h.exists_crossing j.2 hsh
      have hcomp : ∀ {d : Fin a ⊕ Fin c} {σ : ℝ} {κ : Fin a ⊕ Fin c} {t : ℝ},
          σ ∈ interior (familyDomain d) → t ∈ familyDomain κ → T.comp d σ = T.comp κ t → κ = d :=
        fun {d σ κ t} hs ht e' => (T.exists_period_of_comp_eq (interior_subset hs) ht e').1.symm
      have hinner : ∀ {κ : Fin a ⊕ Fin c} {t : ℝ}, t ∈ familyDomain κ → proj (T.comp κ t) = q₀ →
          t ∈ interior (familyDomain (a := a) (c := c) κ) := fun {κ t} hd hp =>
        T.mem_interior_familyDomain hd (by
          rw [show (T.comp κ t).2.2 = (proj (T.comp κ t)).2 from rfl, hp]
          exact ⟨(hC.mem_Ioo (j := (j : ℕ) + 1) j.2).1.trans hlo,
            hhi.trans (hC.mem_Ioo j.2.le).2⟩)
      have hcross : Dbl q₀ ↔ (((j : ℕ), i) ∈ D.walk x ∧ ((j : ℕ), i + 1) ∈ D.walk x') ∨
          (((j : ℕ), i) ∈ D.walk x' ∧ ((j : ℕ), i + 1) ∈ D.walk x) := by
        simp only [(hwalk x).1, (hwalk x).2, (hwalk x').1, (hwalk x').2, x, x',
          e.apply_symm_apply]
        constructor
        · rintro ⟨σ, hi₁, σ', hi₂, hn', hσ, hσ'⟩
          rcases hall _ (hjet hi₁) hσ with e₁ | e₁ <;>
            rcases hall _ (hjet hi₂) hσ' with e₂ | e₂
          · exact absurd (e₁.trans e₂.symm) hn'
          · exact Or.inr ⟨(hcomp hi₂ ht' e₂).symm, (hcomp hi₁ ht e₁).symm⟩
          · exact Or.inl ⟨(hcomp hi₁ ht' e₁).symm, (hcomp hi₂ ht e₂).symm⟩
          · exact absurd (e₁.trans e₂.symm) hn'
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨_, hinner ht' hq', _, hinner ht hq, hne.symm, hq', hq⟩
          · exact ⟨_, hinner ht hq, _, hinner ht' hq', hne, hq, hq'⟩
      refine ⟨if Dbl q₀ then {q₀} else ∅, fun q => ?_, fun q hqS => ?_, ?_⟩
      · constructor
        · intro hqS
          split_ifs at hqS with hd
          · rw [Finset.mem_singleton] at hqS
            exact hqS ▸ ⟨hd, hlo.le, hhi.le⟩
          · simp at hqS
        · rintro ⟨⟨σ, hs, σ', hs', hne', hσ, hσ'⟩, hy⟩
          obtain rfl : q = q₀ := hσ ▸ honly _ (hjet hs) _ (hjet hs') (hσ.trans hσ'.symm) hne'
            (hσ ▸ hy :)
          rw [if_pos ⟨σ, hs, σ', hs', hne', hσ, hσ'⟩]
          exact Finset.mem_singleton_self _
      · split_ifs at hqS
        · rw [Finset.mem_singleton] at hqS
          exact hqS ▸ ⟨hlo, hhi, pos, s₁, s₂, hcr⟩
        · simp at hqS
      · simp only [crossingSign]
        by_cases hd : Dbl q₀
        · rw [if_pos (hcross.1 hd), if_pos hd, Finset.sum_singleton, hε _ _ _ _ hcr]
          simp only [hsame]
          cases pos <;> by_cases e' : s₁ = s₂ <;> simp [e']
        · rw [if_neg (mt hcross.2 hd), if_neg hd, Finset.sum_empty]
    | @move rev t i A B C hi =>
      simp only [Fin.getElem_fin, levelSlab, show D.levels[(j : ℕ)].shape = _ from hsh,
        Option.toList_none] at hw
      refine hsh ▸ none (fun σ hi σ' hi' hne he hy => ?_) (by rw [hsh]; rfl)
      obtain ⟨l, hlw⟩ := hw.forall_isLevelWord_of_nil _ hy
      exact hne (congrArg Prod.fst (hlw.eq_of_proj_eq (hjet hi) (hjet hi') rfl he))
    | @cap t i hi | @cup t i hi =>
      simp only [Fin.getElem_fin, levelSlab, show D.levels[(j : ℕ)].shape = _ from hsh,
        Option.toList_some] at hw
      refine hsh ▸ none (fun σ hi σ' hi' hne he hy => ?_) (by rw [hsh]; rfl)
      obtain ⟨ζ, -, -, hlay, hreg⟩ := hw.exists_layer_of_singleton
      obtain ⟨-, xn, -, -, hn, hL, hR⟩ := hlay
      obtain ⟨-, b, hb⟩ := eq_node_of_proj_eq hn hL hR hreg (hjet hi) (hjet hi') he hne hy
      simp at hb
  choose S hS hSin hSsum using hwin
  have hdisj : ((Finset.univ : Finset (Fin D.levels.length)) : Set _).PairwiseDisjoint S := by
    intro j _ k _ hjk
    refine Finset.disjoint_left.2 fun q hqj hqk => ?_
    rcases lt_or_gt_of_ne hjk with hlt | hlt
    · exact absurd (((hSin k q hqk).2.1).trans_le (hC.anti_le (i := j + 1) hlt k.2.le))
        (lt_asymm (hSin j q hqj).1)
    · exact absurd (((hSin j q hqj).2.1).trans_le (hC.anti_le (i := k + 1) hlt j.2.le))
        (lt_asymm (hSin k q hqk).1)
  refine ⟨Finset.univ.biUnion S, ε, fun q => ?_, fun q hq => ?_, hε, ?_⟩
  · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨j, hj⟩ => ((hS j q).1 hj).1, fun hq => ?_⟩
    have hbox : 0 < q.2 ∧ q.2 < T.height := by
      obtain ⟨σ, hs, -, -, -, hσ, -⟩ := hq
      rw [← hσ]
      exact height_mem_Ioo (T := T) hs
    have hoff : ∀ i ≤ D.levels.length, q.2 ≠ z i := fun i hi => hflat (hC.level i hi) hq
    rcases IsCut.exists_region hoff with hy | hy | ⟨j, hj, h1, h2⟩
    · obtain ⟨l, hlw⟩ := hC.above.forall_isLevelWord_of_nil _ ⟨hy.le, hbox.2.le⟩
      exact absurd rfl (hflat hlw hq)
    · obtain ⟨l, hlw⟩ := hC.below.forall_isLevelWord_of_nil _ ⟨hbox.1.le, hy.le⟩
      exact absurd rfl (hflat hlw hq)
    · exact ⟨⟨j, hj⟩, (hS _ q).2 ⟨hq, h1.le, h2.le⟩⟩
  · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hq
    exact (hSin j q hj).2.2
  · rw [Finset.sum_biUnion hdisj, QTangleDecomposition.writhe]
    exact Finset.sum_congr rfl fun j _ => hSsum j

end FiniteTypeFoundations.QTangleDecomposition.IsPictureAt

end
