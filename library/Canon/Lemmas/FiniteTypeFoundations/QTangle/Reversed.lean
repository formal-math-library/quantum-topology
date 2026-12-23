import Canon.Lemmas.FiniteTypeFoundations.QTangle.LevelPicture
import Canon.Lemmas.Tangle.Ribbon.WordReverse

/-!
# Diagrams with circles run backwards

The picture of a drawn tangle with some circles run backwards is a diagram with the same levels
up to the directions, in which these components pass their points in the reverse order.

## Main definitions and results

* `FiniteTypeFoundations.QTangleDecomposition.IsReversalOf`: a diagram with components run backwards.
* `FiniteTypeFoundations.QTangleDecomposition.exists_isReversalOf_draws`: it exists and draws the
  reversed tangle.
-/

noncomputable section

namespace FiniteTypeFoundations

open Kontsevich
open Set TangleB

namespace QTangleDecomposition

variable {X : Type}

/-- `D'` is the diagram `D` with the components `x` with `r x` true run backwards: the levels have
the same shapes, the directions at these components are flipped, and their lists are reversed,
up to the point at which they begin. -/
structure IsReversalOf (D' D : QTangleDecomposition X) (r : X → Bool) : Prop where
  /-- The levels have the same shapes. -/
  shapes : D'.levels.map Level.shape = D.levels.map Level.shape
  /-- The word on the top line is the same. -/
  top : D'.top = D.top
  /-- The word on the bottom line is the same. -/
  bottom : D'.bottom = D.bottom
  /-- The circles are the same. -/
  closed : D'.closed = D.closed
  /-- Only circles are run backwards. -/
  circles : ∀ x, r x = true → D.closed x = true
  /-- The other components keep their lists. -/
  walk_same : ∀ x, r x = false → D'.walk x = D.walk x
  /-- The lists of the components run backwards are reversed. -/
  walk_back : ∀ x, r x = true → (D'.walk x).IsRotated (D.walk x).reverse
  /-- The directions are flipped along these components. -/
  isUp : ∀ x, ∀ s ∈ D.walk x, D'.isUp s = (D.isUp s ^^ r x)

/-- A component through the top or the bottom line is an arc. -/
theorem closed_eq_false_of_boundary (D : QTangleDecomposition X) {x : X} {s : ℕ × ℕ}
    (hs : s ∈ D.walk x) (h : s.1 = 0 ∨ s.1 = D.levels.length) : D.closed x = false := by
  have hp := (D.walk_nodup x).2 s hs
  have key : ∀ y, s ∈ D.walk y → D.closed y = false → D.closed x = false := fun y hy hc => by
    rwa [(D.covers s hp).unique hs hy]
  by_cases he : QTangle.enters D.top D.levels s = true
  · obtain ⟨y, hy, hh⟩ := D.exists_arc_of_enters hp he
    exact key y (hh ▸ List.head_mem _) hy
  · have hn : QTangle.next? D.top D.levels s = none := by
      simp only [QTangle.enters] at he
      simp only [QTangle.next?]
      rcases h with h | h <;>
        cases hu : QTangle.isUp D.top D.levels s <;>
          simp [hu, h] at he ⊢
    obtain ⟨y, hy, hh⟩ := D.exists_arc_of_next?_eq_none hp hn
    exact key y (hh ▸ List.getLast_mem _) hy

variable {a c : ℕ}

/-- **The picture of a tangle with circles run backwards.** -/
theorem exists_isReversalOf_draws (D : QTangleDecomposition X) (e : X ≃ Fin a ⊕ Fin c) {T : TangleB a c}
    (hT : D.Draws e T) (r : X → Bool) (hr : ∀ x, r x = true → D.closed x = true) :
    ∃ D' : QTangleDecomposition X, D'.IsReversalOf D r ∧
      D'.Draws e (T.reverse (fun _ => false) fun k => r (e.symm (Sum.inr k))) := by
  classical
  obtain ⟨hcl, z, hlt, hpos, hH, hab, hbe, hwin, hlev⟩ := hT
  have hC : DrawnTangle.IsCut T D.top D.bottom D.levels z :=
    ⟨D.joins, hlt, hpos, hH, hab, hbe, hwin, fun j hj => (hlev ⟨j, Nat.lt_succ_of_le hj⟩).1⟩
  set n := D.levels.length
  set r₀ : Fin c → Bool := fun k => r (e.symm (Sum.inr k))
  set U := T.reverse (fun _ => false) r₀
  -- whether a point lies on a component run backwards
  let flip : ℕ × ℕ → Bool := fun s =>
    if h : s ∈ QTangle.points D.top D.levels then r (D.componentOf ⟨s, h⟩) else false
  have hflip : ∀ {x s}, s ∈ D.walk x → flip s = r x := fun {x s} hs => by
    simp only [flip, dif_pos ((D.walk_nodup x).2 s hs)]
    rw [(D.componentOf_eq_iff ⟨s, (D.walk_nodup x).2 s hs⟩ x).2 hs]
  let F : ℕ → List Bool := fun j => (List.range ((QTangle.dirs D.top D.levels).getD j []).length).map
    fun i => QTangle.isUp D.top D.levels (j, i) ^^ flip (j, i)
  have hFlen : ∀ j, (F j).length = ((QTangle.dirs D.top D.levels).getD j []).length := fun j => by
    simp [F]
  -- the points of the cuts on the reversed tangle
  have hpt : ∀ x, ∀ j i, (j, i) ∈ D.walk x → ∃ t t', t ∈ interior (familyDomain (e x)) ∧
      t' ∈ interior (familyDomain (a := a) (c := c) (e x)) ∧
      (T.comp (e x) t).2.2 = z j ∧ U.comp (e x) t' = T.comp (e x) t ∧
      DrawnTangle.place T (e x) t = i ∧ DrawnTangle.place U (e x) t' = i ∧
      deriv (U.comp (e x)) t' = (if r x then (-1 : ℝ) else 1) • deriv (T.comp (e x)) t := by
    intro x j i hm
    have hj : j ≤ n := (QTangle.mem_points.1 ((D.walk_nodup x).2 _ hm)).1
    obtain ⟨t, ht, htz, hti⟩ := (hlev ⟨j, Nat.lt_succ_of_le hj⟩).2 x i hm
    simp only at htz hti
    have htint := T.mem_interior_familyDomain ht (htz ▸ hC.mem_Ioo hj)
    have hplace : DrawnTangle.place T (e x) t = i := by
      rw [DrawnTangle.place_eq_ncard_carrier, htz]; exact hti
    have hplace' : ∀ t', U.comp (e x) t' = T.comp (e x) t →
        DrawnTangle.place U (e x) t' = i := fun t' h => by
      rw [DrawnTangle.place_eq_ncard_carrier, h, TangleB.carrier_reverse, htz]; exact hti
    cases hk : e x with
    | inl k =>
      have hrx : r x = false := by
        by_contra hne
        have := hr x (by simpa using hne)
        rw [hcl x, hk] at this
        simp at this
      rw [hk] at htint hplace hplace' htz
      have hU : U.comp (Sum.inl k) = T.comp (Sum.inl k) :=
        funext fun τ => congrArg (T.arc k) (by simp [revParam])
      refine ⟨t, t, htint, htint, htz, by rw [hU], hplace, hplace' t (by rw [hU]), ?_⟩
      rw [hrx, hU]
      simp
    | inr k =>
      have hrk : r₀ k = r x := by simp [r₀, ← hk]
      rw [hk] at htint hplace hplace' htz
      have hU : ∀ τ, U.comp (Sum.inr k) τ = T.circle k (negParam (r x) τ) := fun τ => by
        rw [← hrk]; rfl
      refine ⟨t, negParam (r x) t, htint, ?_, htz, by rw [hU, negParam_negParam]; rfl, hplace,
        hplace' _ (by rw [hU, negParam_negParam]; rfl), ?_⟩
      · show _ ∈ interior (univ : Set ℝ)
        rw [interior_univ]
        exact mem_univ _
      · rw [funext hU, deriv_comp_negParam, negParam_negParam]
        rfl
  -- the cuts of the reversed tangle
  have hlevel : ∀ j ≤ n, U.IsLevelWord 0 U.width (z j) ((F j).map not) := by
    intro j hj
    obtain ⟨l', hl', hlen⟩ := (hC.level j hj).exists_reverse (fun _ => false) r₀
    rw [List.length_map] at hlen
    suffices he : l' = (F j).map not by rw [← he]; exact hl'
    refine List.ext_getElem (by rw [List.length_map, hFlen, hlen]) fun i hi hi' => ?_
    have hm : (j, i) ∈ QTangle.points D.top D.levels := QTangle.mem_points.2 ⟨hj, hlen ▸ hi⟩
    obtain ⟨x, hx, -⟩ := D.covers _ hm
    obtain ⟨t, t', ht, ht', hz, hc, hp, hp', hd⟩ := hpt x j i hx
    have hzU : (U.comp (e x) t').2.2 = z j := by rw [hc, hz]
    obtain ⟨-, -, hg, -⟩ := DrawnTangle.eventually_place (hzU.symm ▸ hl') ht'
    obtain ⟨-, hup⟩ := hC.isUp_cut hj ht hz
    obtain ⟨-, -, -, hv⟩ := DrawnTangle.eventually_place (hz.symm ▸ hC.level j hj) ht
    rw [hp', List.getD_eq_getElem _ _ hi, hd] at hg
    rw [hp] at hup
    rw [hg, List.getElem_map]
    simp only [F, List.getElem_map, List.getElem_range, hflip hx, hup, Prod.smul_snd, smul_eq_mul]
    cases r x
    · simp
    · rcases lt_or_gt_of_ne hv with h | h <;> simp [h, lt_asymm h]
  -- the words on the cuts
  obtain ⟨f, hf, -⟩ := Level.exists_signing
  let u : ℕ → NonAssocWord Unit := fun j =>
    Level.unsigned ((D.top :: D.levels.map Level.bottom).getD j 1)
  let C : ℕ → NonAssocWord Bool := fun j => f (u j) (F j)
  have hdirs : ∀ j ≤ n, (QTangle.dirs D.top D.levels).getD j [] =
      Level.signList ((D.top :: D.levels.map Level.bottom).getD j 1) := by
    intro j hj
    have h : j < (D.top :: D.levels.map Level.bottom).length := by simp; omega
    rw [QTangle.dirs, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h),
      List.getD_eq_getElem _ _ h, List.getElem_map]
  have hspec : ∀ j ≤ n, Level.unsigned (C j) = u j ∧ Level.signList (C j) = F j := fun j hj =>
    hf _ _ (by rw [hFlen, hdirs j hj, length_signList])
  have hbd : ∀ j, j = 0 ∨ j = n → F j = (QTangle.dirs D.top D.levels).getD j [] := by
    intro j hj
    refine List.ext_getElem (hFlen j) fun i hi hi' => ?_
    have hm : (j, i) ∈ QTangle.points D.top D.levels :=
      QTangle.mem_points.2 ⟨by rcases hj with rfl | rfl <;> simp [n], hi'⟩
    obtain ⟨x, hx, -⟩ := D.covers _ hm
    have hrx : r x = false := by
      by_contra hne
      exact absurd ((hr x (by simpa using hne)).symm.trans (D.closed_eq_false_of_boundary hx hj))
        (by simp)
    simp only [F, List.getElem_map, List.getElem_range, hflip hx, hrx, Bool.xor_false,
      QTangle.isUp]
    exact List.getD_eq_getElem _ _ _
  have htopw : ∀ j (hj : j < n), D.levels[j].top = (D.top :: D.levels.map Level.bottom).getD j 1 := by
    intro j hj
    have h : (D.top :: D.levels.map Level.bottom)[j]? = some D.levels[j].top := by
      rw [← D.joins, List.getElem?_append_left (by simpa using hj)]
      simp [List.getElem?_eq_getElem hj]
    rw [List.getD_eq_getElem?_getD, h, Option.getD_some]
  have hbotw : ∀ j (hj : j < n),
      D.levels[j].bottom = (D.top :: D.levels.map Level.bottom).getD (j + 1) 1 := by
    intro j hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  -- the levels
  have hex : ∀ j : Fin n, ∃ l' : Level, l'.shape = D.levels[j].shape ∧ l'.top = C j ∧
      l'.bottom = C (j + 1) ∧
      U.IsWordIn 0 U.width (z (j + 1)) (z j) [] (levelSlab l').toList := by
    intro j
    obtain ⟨W, hW, hp⟩ := (hC.window j).exists_reverse (fun _ => false) r₀
    have hpath := IsWordIn.isPath (T := U) (hC.lt j j.2).le (hC.mem_Ioo (j := j.1 + 1) j.2).1.le
      (hC.mem_Ioo j.2.le).2.le hW (hlevel _ j.2) (hlevel _ j.2.le)
    obtain ⟨l', h1, h2, h3, h4⟩ := exists_level_of_picture D.levels[j]
      (wt := C j) (wb := C (j + 1))
      (by rw [(hspec j j.2.le).1, Fin.getElem_fin, ← D.levels[j.1].unsigned_top, htopw j j.2])
      (by rw [(hspec _ j.2).1, Fin.getElem_fin, ← D.levels[j.1].unsigned_bottom, hbotw j j.2])
      (W := W) (by simp only [boundarySigns, (hspec j j.2.le).2, (hspec _ j.2).2]; exact hpath)
      hp
    exact ⟨l', h1, h2, h3, h4 ▸ hW⟩
  choose L hLs hLt hLb hLw using hex
  let ls' : List Level := List.ofFn L
  have hlen' : ls'.length = n := by simp [ls']
  have hC0 : C 0 = D.top :=
    word_ext (hspec 0 (Nat.zero_le _)).1 (by
      rw [(hspec 0 (Nat.zero_le _)).2, hbd 0 (Or.inl rfl), hdirs 0 (Nat.zero_le _)]
      rfl)
  have hCn : C n = D.bottom := by
    have e : (D.top :: D.levels.map Level.bottom).getD n 1 = D.bottom := by
      rw [List.getD_eq_getElem?_getD, getElem?_cuts_length, Option.getD_some]
    exact word_ext ((hspec n le_rfl).1.trans (congrArg Level.unsigned e)) (by
      rw [(hspec n le_rfl).2, hbd n (Or.inr rfl), hdirs n le_rfl, e])
  have hjoins : ls'.map Level.top ++ [D.bottom] = D.top :: ls'.map Level.bottom := by
    refine List.ext_getElem (by simp) fun j hj hj' => ?_
    simp only [List.length_append, List.length_map, hlen', List.length_singleton] at hj
    rcases Nat.lt_or_ge j n with h | h
    · rw [List.getElem_append_left (by simpa [hlen'] using h)]
      rcases j with - | i
      · simp [ls', hLt, hC0]
      · simp [ls', hLt, hLb]
    · obtain rfl : j = n := by omega
      rw [List.getElem_append_right (by simp [hlen'])]
      rw [List.getElem_singleton, List.getElem_cons]
      split_ifs with h0
      · rw [← hC0, ← hCn, h0]
      · simp only [ls', List.getElem_map, List.getElem_ofFn, hLb]
        rw [← hCn, show n - 1 + 1 = n by omega]
  have hdirs' : ∀ j ≤ n, (QTangle.dirs D.top ls').getD j [] = F j := by
    intro j hj
    rcases j with - | i
    · rw [show (QTangle.dirs D.top ls').getD 0 [] = Level.signList D.top from rfl, ← hC0,
        (hspec 0 hj).2]
    · rw [QTangle.getD_dirs_bottom (by omega : i < ls'.length)]
      simp [ls', hLb, (hspec _ hj).2]
  have hpoints : ∀ s, s ∈ QTangle.points D.top ls' ↔ s ∈ QTangle.points D.top D.levels := by
    intro s
    simp only [QTangle.mem_points, hlen']
    refine and_congr_right fun hs => ?_
    rw [hdirs' _ hs, hFlen]
  have hisUp : ∀ x, ∀ s ∈ D.walk x,
      QTangle.isUp D.top ls' s = (QTangle.isUp D.top D.levels s ^^ r x) := by
    intro x s hs
    obtain ⟨hj, hi⟩ := QTangle.mem_points.1 ((D.walk_nodup x).2 s hs)
    rw [QTangle.isUp, hdirs' _ hj, List.getD_eq_getElem _ _ (by rw [hFlen]; exact hi)]
    simp [F, hflip hs]
  have hrows : QTangle.rows ls' = QTangle.rows D.levels := by
    refine List.ext_getElem (by simp [QTangle.rows, hlen', n]) fun j hj hj' => ?_
    simp [QTangle.rows, ls', hLs]
  -- the components
  have hnext : ∀ x, ∀ s ∈ D.walk x, QTangle.next? D.top ls' s =
      if r x then QTangle.prev? D.top D.levels s else QTangle.next? D.top D.levels s := by
    intro x s hs
    simp only [QTangle.next?, QTangle.prev?, hisUp x s hs, hrows, hlen']
    cases r x <;> cases QTangle.isUp D.top D.levels s <;> simp [n]
  have hsame : ∀ x, r x = false → (D.walk x).map (QTangle.next? D.top ls') =
      (D.walk x).map (QTangle.next? D.top D.levels) := fun x hx =>
    List.map_congr_left fun s hs => by simp [hnext x s hs, hx]
  have horb : ∀ x, r x = true → IsOrbit (QTangle.next? D.top ls')
      (QTangle.points D.top ls').toFinset true (D.walk x).reverse := by
    intro x hx
    have ho : IsOrbit (QTangle.next? D.top D.levels) (QTangle.points D.top D.levels).toFinset true
        (D.walk x) := hr x hx ▸ D.isOrbit_walk x
    have hprev : ((D.walk x).map (QTangle.prev? D.top D.levels)).rotate 1 =
        (D.walk x).map some := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.length_rotate, List.length_map] at hi
      have h := ho.map_getElem_cycle i hi
      simp only [List.getElem_rotate, List.getElem_map, List.length_map]
      exact (QTangle.next?_some D.joins ((D.walk_nodup x).2 _ (List.getElem_mem hi)) h).2
    refine ⟨by simp [D.walk_ne_nil], List.nodup_reverse.2 (D.walk_nodup x).1,
      fun s hs => List.mem_toFinset.2 ((hpoints s).2 ((D.walk_nodup x).2 s (List.mem_reverse.1 hs))),
      fun h => absurd h (by simp), fun _ => ?_⟩
    rw [List.map_congr_left (g := QTangle.prev? D.top D.levels)
      (fun s hs => by simp [hnext x s (List.mem_reverse.1 hs), hx])]
    have hlenw := List.length_pos_iff.2 (D.walk_ne_nil x)
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_map, List.length_reverse] at hi
    have h := congrArg (·[(2 * (D.walk x).length - 2 - i) % (D.walk x).length]?) hprev
    simp only [List.getElem?_rotate (show (2 * (D.walk x).length - 2 - i) % (D.walk x).length <
        ((D.walk x).map (QTangle.prev? D.top D.levels)).length by
          rw [List.length_map]; exact Nat.mod_lt _ hlenw), List.length_map] at h
    rw [show ((2 * (D.walk x).length - 2 - i) % (D.walk x).length + 1) % (D.walk x).length =
        (D.walk x).length - 1 - i from ?_] at h
    · rw [List.getElem?_eq_getElem (by simp; omega),
        List.getElem?_eq_getElem (by simp [Nat.mod_lt _ hlenw])] at h
      simp only [Option.some.injEq, List.getElem_map] at h
      simp only [List.getElem_map, List.getElem_reverse, List.getElem_rotate,
        List.length_reverse]
      rw [h]
      simp only [Option.some.injEq]
      congr 1
      rcases Nat.lt_or_ge (i + 1) (D.walk x).length with hlt' | hge
      · rw [Nat.mod_eq_of_lt hlt', Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [show i + 1 = (D.walk x).length by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]
        omega
    · rw [Nat.mod_add_mod, show 2 * (D.walk x).length - 2 - i + 1 =
        (D.walk x).length + ((D.walk x).length - 1 - i) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
  have hwalk : ∀ x, ∃ w : List (ℕ × ℕ),
      (r x = false → w = D.walk x) ∧ (r x = true → w.IsRotated (D.walk x).reverse ∧
        IsOrbit (QTangle.next? D.top ls') (QTangle.points D.top ls').toFinset true w ∧
        Level.StartsFirst (QTangle.dirs D.top ls') w) := by
    intro x
    cases hx : r x with
    | false => exact ⟨D.walk x, fun _ => rfl, fun h => absurd h (by simp)⟩
    | true =>
      have hmem : ((D.walk x).head (D.walk_ne_nil x)) ∈ (D.walk x).reverse :=
        List.mem_reverse.2 (List.head_mem _)
      obtain ⟨⟨cl, w⟩, ho, hst, hw⟩ := exists_component hjoins
        (List.mem_toFinset.1 ((horb x hx).subset _ hmem))
      obtain ⟨rfl, -, hrot⟩ := ho.sameLegs (QTangle.isPartialInjection_next? hjoins)
        (horb x hx) hw hmem
      exact ⟨w, fun h => absurd h (by simp), fun _ => ⟨hrot, ho, hst rfl⟩⟩
  choose w hw₀ hw₁ using hwalk
  have hmem : ∀ x s, s ∈ w x ↔ s ∈ D.walk x := fun x s => by
    cases hx : r x
    · rw [hw₀ x hx]
    · rw [(hw₁ x hx).1.mem_iff, List.mem_reverse]
  have hcyc : ∀ x, D.closed x = true →
      (w x).map (QTangle.next? D.top ls') = ((w x).rotate 1).map some := fun x hx => by
    cases hrx : r x
    · rw [hw₀ x hrx, hsame x hrx]; exact D.walk_circle x hx
    · exact (hw₁ x hrx).2.1.cycle rfl
  have hclosed_r : ∀ x, D.closed x = false → r x = false := fun x hx => by
    by_contra hne
    exact absurd ((hr x (by simpa using hne)).symm.trans hx) (by simp)
  refine ⟨
    { levels := ls', top := D.top, bottom := D.bottom, joins := hjoins, closed := D.closed
      walk := w
      walk_nodup := fun x => ⟨?_, fun s hs => (hpoints s).2 ((D.walk_nodup x).2 s ((hmem x s).1 hs))⟩
      covers := fun s hs => by
        obtain ⟨x, hx, hu⟩ := D.covers s ((hpoints s).1 hs)
        exact ⟨x, (hmem x s).2 hx, fun y hy => hu y ((hmem y s).1 hy)⟩
      walk_ne_nil := fun x h => ?_
      walk_arc := fun x hx => ?_
      walk_circle := hcyc
      walk_start := fun x hx => ?_ },
    ⟨?_, rfl, rfl, rfl, hr, hw₀, fun x hx => (hw₁ x hx).1, hisUp⟩,
    hcl, z, fun j hj => hC.lt j (by simpa [hlen', n] using hj), by rw [hlen']; exact hC.pos, hC.lt_height, ?_, ?_,
    fun j => ?_, fun j => ⟨?_, fun x i hi => ?_⟩⟩
  · cases hrx : r x
    · rw [hw₀ x hrx]; exact (D.walk_nodup x).1
    · exact (hw₁ x hrx).2.1.nodup
  · have h' := (hmem x _).2 (List.head_mem (D.walk_ne_nil x))
    rw [h] at h'
    simp at h'
  · have hrx := hclosed_r x hx
    rw [hw₀ x hrx, hsame x hrx]
    refine ⟨?_, (D.walk_arc x hx).2⟩
    have hh : (D.walk x).headD (0, 0) ∈ D.walk x := by
      rw [List.headD_eq_head?_getD, List.head?_eq_some_head (D.walk_ne_nil x)]
      exact List.head_mem _
    have := (D.walk_arc x hx).1
    rw [QTangle.enters] at this ⊢
    rwa [hisUp x _ hh, hrx, Bool.xor_false, hlen']
  · cases hrx : r x
    · rw [hw₀ x hrx]
      intro y hy hyd
      have hh : (D.walk x).headD y ∈ D.walk x := by
        rw [List.headD_eq_head?_getD, List.head?_eq_some_head (D.walk_ne_nil x)]
        exact List.head_mem _
      have e : ∀ s ∈ D.walk x, QTangle.isUp D.top ls' s = QTangle.isUp D.top D.levels s :=
        fun s hs => by rw [hisUp x s hs, hrx, Bool.xor_false]
      obtain ⟨h1, h2⟩ := D.walk_start x hx y hy ((e y hy).symm.trans hyd)
      exact ⟨(e _ hh).trans h1, h2⟩
    · exact (hw₁ x hrx).2.2
  · refine List.ext_getElem (by simp [hlen', n]) fun j hj hj' => ?_
    simp [ls', hLs]
  · obtain ⟨W, hW, hp⟩ := hab.exists_reverse (fun _ => false) r₀
    obtain rfl : W = [] := by simpa [Skein.Biangle.ofSlabs] using hp true
    exact hW
  · obtain ⟨W, hW, hp⟩ := hbe.exists_reverse (fun _ => false) r₀
    obtain rfl : W = [] := by simpa [Skein.Biangle.ofSlabs] using hp true
    rw [hlen']
    exact hW
  · have e : ls'[j] = L ⟨j, j.2.trans_eq hlen'⟩ := by simp [ls']
    rw [e]
    exact hLw ⟨j, j.2.trans_eq hlen'⟩
  · rw [hdirs' j (Nat.le_of_lt_succ (j.2.trans_eq (congrArg (· + 1) hlen')))]
    exact hlevel j (Nat.le_of_lt_succ (j.2.trans_eq (congrArg (· + 1) hlen')))
  · obtain ⟨t, t', -, ht', hz, hc, -, hp', -⟩ := hpt x j i ((hmem x _).1 hi)
    refine ⟨t', interior_subset ht', by rw [hc, hz], ?_⟩
    rw [← hp', DrawnTangle.place_eq_ncard_carrier, hc, hz]

end QTangleDecomposition

end FiniteTypeFoundations
