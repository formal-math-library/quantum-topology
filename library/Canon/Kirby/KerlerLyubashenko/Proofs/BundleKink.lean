/-
A curl of a bundle and a curl of the strand it stands for.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.BundleTransport
import Canon.Kirby.KerlerLyubashenko.Proofs.Readings
import Canon.Lyubashenko.Proofs.Contraction.Merge

/-!
# Curls of bundles

On a bundle of at most two strands the pieces of a curl leave the pairing alone and pull the
family back along the blackboard curl of the bundle, which the coupons of the bundle carry to the
curl of one strand when they turn nested minima and maxima into single ones.

## Main results

* `Kirby.KL.kink_read`: the pieces of a curl of a bundle.
* `Kirby.KL.Trans.kink`: curls keep the transport along a bundle.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe z w v u

section Words

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The blackboard curl of parallel strands, drawn on their right. -/
def kinkW (o : Bool) (s : List (TangleEnd κ)) : List (Slice κ Coupon) :=
  (cupsWord s).map (Slice.whisker · s []) ++
    ((braidWord o s s).map (Slice.whisker · [] (dualEnds s)) ++
      (capsWord s).map (Slice.whisker · s []))

theorem isPath_kinkW (o : Bool) (s : List (TangleEnd κ)) :
    IsPath s (kinkW (Coupon := Coupon) o s) s := by
  have h₁ := (isPath_cupsWord (Coupon := Coupon) s).whisker s []
  have h₂ := (isPath_braidWord (Coupon := Coupon) o s s).whisker [] (dualEnds s)
  have h₃ := (isPath_capsWord (Coupon := Coupon) s).whisker s []
  simp only [List.append_nil, List.nil_append, List.append_assoc] at h₁ h₂ h₃
  exact h₁.append (h₂.append h₃)

/-- The curl of a bundle in a context. -/
theorem map_kinkW (o : Bool) (s l r : List (TangleEnd κ)) :
    (kinkW (Coupon := Coupon) o s).map (Slice.whisker · l r) = (cupsWord s).map (Slice.whisker ·
        (l ++ s) r) ++
      ((braidWord o s s).map (Slice.whisker · l (dualEnds s ++ r)) ++
        (capsWord s).map (Slice.whisker · (l ++ s) r)) := by
  simp only [kinkW, List.map_append, map_whisker_map_whisker, List.append_nil, List.nil_append]

/-- The curl of one strand. -/
theorem kinkW_singleton (o : Bool) (t : TangleEnd κ) :
    kinkW (Coupon := Coupon) o [t] = [⟨[t], .cup t, []⟩, ⟨[], .crossing t t o, [t.flip]⟩, ⟨[t],
        .cap t, []⟩] := by
  simp [kinkW, cupsWord, capsWord, braidWord, passRight, Slice.whisker]

/-- The word of a curl of a bundle of at most two strands. -/
def kinkOps (o : Bool) (i : ℕ) : ℕ → List Op
  | 1 => [.cup (i + 1), .cross i o, .cap (i + 1)]
  | 2 => [.cup (i + 2), .cup (i + 3), .cross (i + 1) o, .cross (i + 2) o, .cross i o,
      .cross (i + 1) o, .cap (i + 3), .cap (i + 2)]
  | _ => []

theorem ops_bundleKink_eq (o : Bool) (i : ℕ) : ∀ k ≤ 2,
    ops (KirbyDiagram.bundleKink o k) i = kinkOps o i k := by
  intro k hk
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  all_goals cases o <;>
    simp [kinkOps, KirbyDiagram.bundleKink, KirbyDiagram.bundleCrossing, KirbyDiagram.nestedCup,
      KirbyDiagram.nestedCap, ops, ops_strands, crossOps, List.range_succ]

/-- The pieces of a curl have the shapes of the slices of the curl. -/
theorem shape_kinkOps (o : Bool) : ∀ s l r : List (TangleEnd κ), s.length ≤ 2 →
    List.Forall₂ (fun x (y : Slice κ Coupon) =>
        x.Shape y.gen.src y.gen.tgt ∧ y.left.length = x.pos)
      (kinkOps o l.length s.length) ((kinkW o s).map (Slice.whisker · l r)) := by
  intro s l r hs
  match s, hs with
  | [], _ => exact .nil
  | [a], _ =>
    simp [kinkOps, kinkW, cupsWord, capsWord, braidWord, SlicedTangle.passRight, Slice.whisker,
      Op.Shape, Op.pos, Generator.src, Generator.tgt, -Prod.exists]
  | [a, b], _ =>
    simp [kinkOps, kinkW, cupsWord, capsWord, braidWord, SlicedTangle.passRight, Slice.whisker,
      Op.Shape, Op.pos, Generator.src, Generator.tgt, TangleEnd.flip, -Prod.exists]

end Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- The coupons of a bundle turn nested minima and maxima into single ones. -/
structure Bundle.Turns (B : Bundle C) : Prop where
  /-- The return bundle is the bundle turned round. -/
  dual : B.ends' = dualEnds B.ends
  /-- Nested minima become one minimum. -/
  cups : Same (cupsWord B.ends ++ B.deco [] [] []) [⟨[], .cup (B.col, true), []⟩]
  /-- One maximum becomes nested maxima. -/
  caps : Same (B.deco [] [] [] ++ [⟨[], .cap (B.col, true), []⟩]) (capsWord B.ends)

variable [HasZeroMorphisms C]

/-- A family pulled back along two words with the same value, in a context. -/
theorem pullW_same {w w' : List (Sl C)} (e : Same w w') {s t : List (TangleEnd C)}
    (hw : IsPath s w t) (hw' : IsPath s w' t) (l r : List (TangleEnd C)) (K : Val C) :
    pullW (w.map (Slice.whisker · l r)) K (l ++ (s ++ r)) =
      pullW (w'.map (Slice.whisker · l r)) K (l ++ (s ++ r)) :=
  pullW_eq_of_evalEq e l r (hw.whisker l r) (hw'.whisker l r) K

/-- The coupon of a bundle carries its curl to the curl of one strand. -/
theorem Bundle.Turns.pullW_kinkW {B : Bundle C} (hB : B.Turns) (o : Bool)
    (l r : List (TangleEnd C)) (K : Val C) :
    pullW ((kinkW o B.ends).map (Slice.whisker · l r) ++ [⟨l, .coupon B.merge, r⟩]) K
        (l ++ (B.ends ++ r)) =
      pullW (⟨l, .coupon B.merge, r⟩ :: (kinkW o [(B.col, true)]).map (Slice.whisker · l r)) K
        (l ++ (B.ends ++ r)) := by
  obtain ⟨hd, hcups, hcaps⟩ := hB
  generalize hs : B.ends' = s' at hd
  set s := B.ends with hs₀
  set t : TangleEnd C := (B.col, true)
  set g : List (Sl C) := [⟨[], .coupon B.merge, []⟩]
  set g' : List (Sl C) := [⟨[], .coupon B.merge', []⟩]
  have pg : IsPath s g [t] := by
    simp [g, t, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, hs₀]
  have pg' : IsPath s' g' [t.flip] := by
    simp [g', t, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, hs, TangleEnd.flip]
  have pcap := isPath_capsWord (Coupon := Box C) s
  have pcup := isPath_cupsWord (Coupon := Box C) s
  have px := isPath_braidWord (Coupon := Box C) o s s
  rw [← hd] at pcap pcup
  -- the maxima pass the coupon and become one
  have e₁ : ∀ K : Val C, pullW ((capsWord s).map (Slice.whisker · (l ++ s) r))
      (pullW (g.map (Slice.whisker · l r)) K) (l ++ (s ++ (s ++ (s' ++ r)))) =
      pullW (g.map (Slice.whisker · l (s ++ (s' ++ r))))
        (pullW (g.map (Slice.whisker · (l ++ [t]) (s' ++ r)))
          (pullW (g'.map (Slice.whisker · (l ++ [t, t]) r))
            (pullW [⟨l ++ [t], .cap t, r⟩] K))) (l ++ (s ++ (s ++ (s' ++ r)))) := by
    intro K
    have a := pullW_exchange (s' := s ++ s') (t' := []) pg pcap l r K
    simp only [List.nil_append] at a
    refine (eq_of_line_eq (L' := l ++ (s ++ ((s ++ s') ++ r))) (by simp) a.symm).trans ?_
    rw [show (s ++ s') ++ r = s ++ (s' ++ r) by simp]
    refine pullW_congr (pg.whisker l (s ++ (s' ++ r))) ?_
    have b := pullW_same (s := s ++ s') (t := []) hcaps
      (by simp [t, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, hs₀, hs,
        TangleEnd.flip]) pcap (l ++ [t]) r K
    refine eq_of_line_eq (L' := (l ++ [t]) ++ ((s ++ s') ++ r)) (by simp) ?_
    refine b.symm.trans ?_
    simp [g, g', t, Slice.whisker, hs]
  -- the crossings pass the coupons
  have e₂ : ∀ K : Val C, pullW ((braidWord o s s).map (Slice.whisker · l (s' ++ r)))
      (pullW (g.map (Slice.whisker · l (s ++ (s' ++ r))))
        (pullW (g.map (Slice.whisker · (l ++ [t]) (s' ++ r))) K)) (l ++ (s ++ (s ++ (s' ++ r)))) =
      pullW (g.map (Slice.whisker · l (s ++ (s' ++ r))))
        (pullW (g.map (Slice.whisker · (l ++ [t]) (s' ++ r)))
          (pullW [⟨l, .crossing t t o, s' ++ r⟩] K)) (l ++ (s ++ (s ++ (s' ++ r)))) := by
    intro K
    have b := pullW_same (s := s ++ s) (t := [t, t])
      (evalEq_coupons_crossing B.merge B.merge o)
      (px.append (by simp [t, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, hs₀]))
      (by simp [t, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, hs₀]) l (s' ++ r) K
    refine eq_of_line_eq (L' := l ++ ((s ++ s) ++ (s' ++ r))) (by simp) ?_
    simpa [pullW_append, g, Slice.whisker, hs₀] using b
  -- the crossing passes the coupon of the return bundle
  have e₃ : ∀ K : Val C, pullW [⟨l, .crossing t t o, s' ++ r⟩]
      (pullW (g'.map (Slice.whisker · (l ++ [t, t]) r)) K) (l ++ (t :: t :: (s' ++ r))) =
      pullW (g'.map (Slice.whisker · (l ++ [t, t]) r)) (pullW [⟨l, .crossing t t o, t.flip :: r⟩] K)
        (l ++ (t :: t :: (s' ++ r))) := by
    intro K
    have b := pullW_exchange (u := [(⟨[], .crossing t t o, []⟩ : Sl C)]) (s := [t, t]) (t := [t, t])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) pg' l r K
    simpa [g', Slice.whisker] using b
  -- the minima pass the coupon and become one
  have e₄ : ∀ K : Val C, pullW ((cupsWord s).map (Slice.whisker · (l ++ s) r))
      (pullW (g.map (Slice.whisker · l (s ++ (s' ++ r))))
        (pullW (g.map (Slice.whisker · (l ++ [t]) (s' ++ r)))
          (pullW (g'.map (Slice.whisker · (l ++ [t, t]) r)) K))) (l ++ (s ++ r)) =
      pullW (g.map (Slice.whisker · l r)) (pullW [⟨l ++ [t], .cup t, r⟩] K) (l ++ (s ++ r)) := by
    intro K
    have a := pullW_exchange pg pcup l r (pullW (g.map (Slice.whisker · (l ++ [t]) (s' ++ r)))
      (pullW (g'.map (Slice.whisker · (l ++ [t, t]) r)) K))
    simp only [List.append_assoc, List.nil_append] at a
    refine a.symm.trans (pullW_congr (pg.whisker l r) ?_)
    have b := pullW_same (s := []) (t := [t, t.flip]) hcups
      (pcup.append (by simp [t, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, hs₀,
        hs, TangleEnd.flip]))
      (by simp [t, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) (l ++ [t]) r K
    refine eq_of_line_eq (L' := (l ++ [t]) ++ ([] ++ r)) (by simp) ?_
    simpa [pullW_append, g, g', t, Slice.whisker, hs, hs₀] using b
  have pc := pcup.whisker (l ++ s) r
  simp only [List.append_assoc, List.nil_append] at pc
  have pX := px.whisker l (s' ++ r)
  simp only [List.append_assoc] at pX
  rw [map_kinkW, ← hd, kinkW_singleton]
  simp only [List.append_assoc, pullW_append]
  have hg : g.map (Slice.whisker · l r) = [⟨l, .coupon B.merge, r⟩] := by
    simp [g, Slice.whisker]
  rw [← hg]
  change pullW ((cupsWord s).map (Slice.whisker · (l ++ s) r))
    (pullW ((braidWord o s s).map (Slice.whisker · l (s' ++ r)))
      (pullW ((capsWord s).map (Slice.whisker · (l ++ s) r))
        (pullW (g.map (Slice.whisker · l r)) K))) (l ++ (s ++ r)) = _
  refine (pullW_congr pc ((pullW_congr pX (e₁ K)).trans ((e₂ _).trans ?_))).trans
    ((e₄ (pullW [⟨l, .crossing t t o, t.flip :: r⟩] (pullW [⟨l ++ [t], .cap t, r⟩] K))).trans ?_)
  · exact (pullW_congr (pg.whisker l (s ++ (s' ++ r))) <| eq_of_line_eq (by simp) <|
      pullW_congr (w := g.map (Slice.whisker · (l ++ [t]) (s' ++ r)))
        (s := l ++ (t :: (s ++ (s' ++ r)))) (t := l ++ (t :: t :: (s' ++ r))) (by
          simp [g, t, IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
            hs₀]) (e₃ _))
  · simp only [g, t, List.map_cons, List.map_nil, pullW_cons, pullW_nil, Slice.whisker,
      TangleEnd.flip, Bool.not_true, List.append_nil, List.nil_append, List.singleton_append]
    rfl

variable {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {h : 𝟭 C ⟶ 𝟭 C}

/-- The pairing below a word that fits. -/
theorem pairing_run {S : St C} (hp : Pairing S.n S.m) : ∀ {w : List Op}, OkW w S.n →
    Pairing (widthW w S.n) (run j α h w S).m
  | [], _ => hp
  | x :: w, hw => by
    rw [run, mate_step]
    exact (pairing_run hp hw.2).opMate hw.1

/-- A line at the bottom of slices shaped like the pieces of a word fits below the word. -/
theorem fit_run {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type z} {S : St C}
    (hp : Pairing S.n S.m) : ∀ {w : List Op} {v : List (Slice κ Coupon)} {L T : List (TangleEnd κ)},
    List.Forall₂ (fun x y => x.Shape y.gen.src y.gen.tgt ∧ y.left.length = x.pos) w v →
    IsPath L v T → OkW w S.n → Fit S.n S.m T →
      Fit (widthW w S.n) (run j α h w S).m L
  | [], [], _, _, _, rfl, _, hT => hT
  | x :: w, y :: v, _, _, .cons hy hv, ⟨rfl, hpath⟩, hw, hT => by
    rw [run, mate_step]
    exact Op.fit_below hw.1 (pairing_run hp hw.2) hy.2 hy.1 (fit_run hp hv hpath hw.2 hT)

/-- A word that closes nothing pulls the family back along slices that read its pieces. -/
theorem read_run {S : St C} (hp : Pairing S.n S.m) :
    ∀ {w : List Op} {v : List (Sl C)} {L T : List (TangleEnd C)},
    List.Forall₂ (fun x y => x.Reads h y.gen ∧ y.left.length = x.pos) w v →
    IsPath L v T → OkW w S.n → Fit S.n S.m T →
    (∀ i, Op.cup i ∈ w → ∀ u u', w = u ++ .cup i :: u' → (run j α h u' S).m i ≠ i + 1) →
      (run j α h w S).val L = pullW v S.val L
  | [], [], _, _, _, rfl, _, _, _ => rfl
  | x :: w, y :: v, _, _, .cons hy hv, ⟨rfl, hpath⟩, hw, hT, hc => by
    have ih := read_run hp hv hpath hw.2 hT fun i hi u u' e =>
      hc i (List.mem_cons_of_mem _ hi) (x :: u) u' (by rw [e]; rfl)
    have h₁ := pairing_run (j := j) (α := α) (h := h) hp hw.2
    have h₂ := fit_run (j := j) (α := α) (h := h) hp
      (hv.imp fun _ _ e => ⟨e.1.shape, e.2⟩) hpath hw.2 hT
    have hn := n_run (j := j) (α := α) (h := h) w S
    refine (Op.val_eq_pullW (hn.symm ▸ h₁) (hn.symm ▸ hw.1) ?_ hy.1 hy.2 (hn.symm ▸ h₂)).trans ?_
    · cases x with
      | cup i => exact hc i List.mem_cons_self [] w rfl
      | _ => exact not_false
    · exact pre_congr y ih

/-- The pieces of a curl keep the pairing. -/
theorem kink_mate (o : Bool) {k i : ℕ} (hk : k ≤ 2) {S : St C} (hp : Pairing S.n S.m)
    (hi : i + k ≤ S.n) : ∀ x < S.n, (run j α h (kinkOps o i k) S).m x = S.m x := by
  obtain ⟨c, hc⟩ : ∃ c, S.n = i + k + c := ⟨S.n - (i + k), by omega⟩
  obtain ⟨hok, hwd⟩ := ops_ok (KirbyDiagram.bundleKink o k) i c
  rw [← hc, ops_bundleKink_eq o i k hk] at hok hwd
  intro x hx
  refine (Pairing.ext_fit hp (hwd ▸ pairing_run hp hok) (fun L hL => ?_) x hx).symm
  obtain ⟨l, s, r, rfl, rfl, rfl⟩ : ∃ l s r, L = l ++ (s ++ r) ∧ l.length = i ∧ s.length = k :=
    ⟨L.take i, (L.drop i).take k, L.drop (i + k), by
      rw [← List.drop_drop, List.take_append_drop, List.take_append_drop],
      by have := hL.1; simp; omega, by have := hL.1; simp; omega⟩
  have := fit_run (j := j) (α := α) (h := h) hp
    (shape_kinkOps (Coupon := NoCoupon ℕ) o s l r hk) ((isPath_kinkW o s).whisker l r) hok hL
  rwa [hwd] at this

/-- The minimum of a curl of one strand closes nothing. -/
private theorem kink_one_ne (o : Bool) {S : St C} (hp : Pairing S.n S.m) {i a : ℕ}
    (hi : i + 1 ≤ S.n) {u u' : List Op} (e : kinkOps o i 1 = u ++ .cup a :: u') :
    (run j α h u' S).m a ≠ a + 1 := by
  simp only [kinkOps, List.cons_eq_append_iff, List.nil_eq_append_iff, List.cons.injEq,
    reduceCtorEq, false_and, and_false, or_false, exists_false, Op.cup.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  have := hp.ne i (by omega)
  simp only [run, step, crossM, capM, Equiv.swap_apply_def, del2, ins2]
  split_ifs <;> omega

/-- The minima of a curl of two strands close nothing. -/
private theorem kink_two_ne (o : Bool) {S : St C} (hp : Pairing S.n S.m) {i a : ℕ}
    (hi : i + 2 ≤ S.n) {u u' : List Op} (e : kinkOps o i 2 = u ++ .cup a :: u') :
    (run j α h u' S).m a ≠ a + 1 := by
  have h₀ := hp.ne i (by omega)
  have h₁ := hp.ne (i + 1) (by omega)
  have h₂ := hp.inv i (by omega)
  have h₃ := hp.inv (i + 1) (by omega)
  -- the pairing above the two minima, at the three places that the minima see
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℕ, M = crossM (i + 1) (crossM (i + 2) (crossM i (crossM (i + 1)
      (capM (i + 3) (capM (i + 2) S.m))))) := ⟨_, rfl⟩
  -- an end outside the curl is moved past it, and the two bundles change places
  have out : ∀ z, Equiv.swap (i + 1) (i + 1 + 1) (Equiv.swap (i + 2) (i + 2 + 1)
      (Equiv.swap i (i + 1) (Equiv.swap (i + 1) (i + 1 + 1) (ins2 (i + 3) (ins2 (i + 2) z))))) =
      if z = i then i + 2 else if z = i + 1 then i + 3 else if z < i then z else z + 4 := fun z =>
          by
    rcases lt_trichotomy z i with hz | rfl | hz
    · rw [if_neg (by omega), if_neg (by omega), if_pos hz,
        show ins2 (i + 2) z = z from if_pos (by omega),
        show ins2 (i + 3) z = z from if_pos (by omega)]
      rw [Equiv.swap_apply_of_ne_of_ne (by omega : z ≠ i + 1) (by omega),
        Equiv.swap_apply_of_ne_of_ne (by omega : z ≠ i) (by omega),
        Equiv.swap_apply_of_ne_of_ne (by omega : z ≠ i + 2) (by omega),
        Equiv.swap_apply_of_ne_of_ne (by omega : z ≠ i + 1) (by omega)]
    · rw [if_pos rfl, show ins2 (z + 2) z = z from if_pos (by omega),
        show ins2 (z + 3) z = z from if_pos (by omega),
        Equiv.swap_apply_of_ne_of_ne (by omega : z ≠ z + 1) (by omega), Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (by omega : z + 1 ≠ z + 2) (by omega), Equiv.swap_apply_left]
    · obtain rfl | hz' := (show i + 1 ≤ z from hz).eq_or_lt
      · rw [if_neg (by omega), if_pos rfl, show ins2 (i + 2) (i + 1) = i + 1 from if_pos (by omega),
          show ins2 (i + 3) (i + 1) = i + 1 from if_pos (by omega), Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (by omega : i + 1 + 1 ≠ i) (by omega),
          Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          show ins2 (i + 2) z = z + 2 from if_neg (by omega),
          show ins2 (i + 3) (z + 2) = z + 2 + 2 from if_neg (by omega)]
        rw [Equiv.swap_apply_of_ne_of_ne (by omega : z + 2 + 2 ≠ i + 1) (by omega),
          Equiv.swap_apply_of_ne_of_ne (by omega : z + 2 + 2 ≠ i) (by omega),
          Equiv.swap_apply_of_ne_of_ne (by omega : z + 2 + 2 ≠ i + 2) (by omega),
          Equiv.swap_apply_of_ne_of_ne (by omega : z + 2 + 2 ≠ i + 1) (by omega)]
  have inn : ∀ x, M x = Equiv.swap (i + 1) (i + 1 + 1) (Equiv.swap (i + 2) (i + 2 + 1)
      (Equiv.swap i (i + 1) (Equiv.swap (i + 1) (i + 1 + 1)
        (capM (i + 3) (capM (i + 2) S.m) (Equiv.swap (i + 1) (i + 1 + 1) (Equiv.swap i (i + 1)
          (Equiv.swap (i + 2) (i + 2 + 1) (Equiv.swap (i + 1) (i + 1 + 1) x)))))))) := fun x => by
    rw [hM]; rfl
  have e₂ : M (i + 2) = if S.m i = i + 1 then i + 3 else
      if S.m i < i then S.m i else S.m i + 4 := by
    rw [inn, show i + 2 = i + 1 + 1 by omega, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by omega : i + 1 ≠ i + 1 + 1) (by omega),
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ i + 1) (by omega),
      show capM (i + 3) (capM (i + 1 + 1) S.m) i = ins2 (i + 3) (ins2 (i + 2) (S.m i)) by
        rw [capM, if_neg (by omega), if_neg (by omega), show del2 (i + 3) i = i from
          if_pos (by omega), capM, if_neg (by omega), if_neg (by omega),
          show del2 (i + 1 + 1) i = i from if_pos (by omega)]]
    rw [out, if_neg h₀]
  have e₃ : M (i + 3) = if S.m (i + 1) = i then i + 2 else
      if S.m (i + 1) < i then S.m (i + 1) else S.m (i + 1) + 4 := by
    rw [inn, Equiv.swap_apply_of_ne_of_ne (by omega : i + 3 ≠ i + 1) (by omega),
      show i + 3 = i + 2 + 1 by omega, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by omega : i + 2 ≠ i) (by omega),
      show i + 2 = i + 1 + 1 by omega, Equiv.swap_apply_right,
      show capM (i + 1 + 1 + 1) (capM (i + 1 + 1) S.m) (i + 1) =
        ins2 (i + 3) (ins2 (i + 2) (S.m (i + 1))) by
        rw [capM, if_neg (by omega), if_neg (by omega), show del2 (i + 1 + 1 + 1) (i + 1) = i + 1
          from if_pos (by omega), capM, if_neg (by omega), if_neg (by omega),
          show del2 (i + 1 + 1) (i + 1) = i + 1 from if_pos (by omega)]]
    rw [out, if_neg h₁]
  have e₄ : M (i + 4) = i + 1 := by
    rw [inn, Equiv.swap_apply_of_ne_of_ne (by omega : i + 4 ≠ i + 1) (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega : i + 4 ≠ i + 2) (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega : i + 4 ≠ i) (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega : i + 4 ≠ i + 1) (by omega),
      show capM (i + 3) (capM (i + 2) S.m) (i + 4) = i + 3 by simp [capM],
      Equiv.swap_apply_of_ne_of_ne (by omega : i + 3 ≠ i + 1) (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega : i + 3 ≠ i) (by omega),
      show i + 3 = i + 2 + 1 by omega, Equiv.swap_apply_right,
      show i + 2 = i + 1 + 1 by omega, Equiv.swap_apply_right]
  simp only [kinkOps, List.cons_eq_append_iff, List.nil_eq_append_iff, List.cons.injEq,
    reduceCtorEq, false_and, and_false, or_false, exists_false, Op.cup.injEq] at e
  rcases e with ⟨rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl, rfl⟩
  · simp only [run, step, ← hM, cupM]
    rw [show ins2 (i + 3) (i + 2) = i + 2 by simp [ins2], e₂, e₃, e₄]
    unfold del2
    split_ifs <;> omega
  · simp only [run, step, ← hM]
    rw [e₃]
    split_ifs <;> omega

/-- **The pieces of a curl of a bundle of at most two strands.** -/
theorem kink_read (o : Bool) {s l r : List (TangleEnd C)} (hs : s.length ≤ 2) {S : St C}
    (hp : Pairing S.n S.m) (hi : l.length + s.length ≤ S.n)
    (hfit : Fit S.n S.m (l ++ (s ++ r))) :
    (run j α h (kinkOps o l.length s.length) S).val (l ++ (s ++ r)) =
      pullW ((kinkW o s).map (Slice.whisker · l r)) S.val (l ++ (s ++ r)) := by
  obtain ⟨c, hc⟩ : ∃ c, S.n = l.length + s.length + c := ⟨S.n - (l.length + s.length), by omega⟩
  obtain ⟨hok, -⟩ := ops_ok (KirbyDiagram.bundleKink o s.length) l.length c
  rw [← hc, ops_bundleKink_eq o _ _ hs] at hok
  refine read_run hp ?_ ((isPath_kinkW o s).whisker l r) hok hfit ?_
  · match s, hs with
    | [], _ => exact .nil
    | [a], _ =>
      simp [kinkOps, kinkW, cupsWord, capsWord, braidWord, SlicedTangle.passRight, Slice.whisker,
        Op.Reads, Op.pos, -Prod.exists]
    | [a, b], _ =>
      simp [kinkOps, kinkW, cupsWord, capsWord, braidWord, SlicedTangle.passRight, Slice.whisker,
        Op.Reads, Op.pos, -Prod.exists]
  · generalize l.length = i at hi ⊢
    intro a ha u u' e
    match s, hs with
    | [], _ => simp [kinkOps] at ha
    | [_], _ => exact kink_one_ne o hp hi e
    | [_, _], _ => exact kink_two_ne o hp hi e

variable {B : Bundle C} {p r : ℕ} {Sk S₁ : St C}

/-- Colours that fit the line with the arc fit the line with the bundle and its return. -/
theorem Trans.fit_spread (hd : B.ends' = dualEnds B.ends) (hT : Trans B p r Sk S₁) (h₁ : Good S₁)
    (hk : Pairing Sk.n Sk.m) {A M Z : List (TangleEnd C)} (hA : A.length = p) (hM : M.length = r)
    (hf : Fit S₁.n S₁.m (B.merged A M Z)) : Fit Sk.n Sk.m (B.spread A M Z) := by
  have hw := hT.width
  have hb := hT.bound
  have hl := B.length_eq
  subst hA hM
  refine ⟨?_, fun x hx => ?_⟩
  · have := hf.1
    simp at this ⊢
    omega
  have outside : ∀ y < S₁.n, Beside A.length M.length y →
      x = spreadPos B.ends.length A.length M.length y →
      (B.spread A M Z)[Sk.m x]? = (B.spread A M Z)[x]?.map TangleEnd.flip := fun y hy hB e => by
    rw [e, hT.mate y hy hB, B.getElem?_spread (hT.beside_mate h₁ hy hB), B.getElem?_spread hB,
      hf.2 y hy]
  have flips : ∀ d < B.ends.length,
      (B.spread A M Z)[A.length + B.ends.length + M.length + (B.ends.length - 1 - d)]? =
        (B.spread A M Z)[A.length + d]?.map TangleEnd.flip := fun d hd' => by
    rw [show A.length + B.ends.length + M.length + (B.ends.length - 1 - d) =
      A.length + (B.ends.length + (M.length + (B.ends.length - 1 - d))) by omega]
    simp only [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left hd',
      List.getElem?_append_left (show B.ends.length - 1 - d < B.ends'.length by omega)]
    rw [hd, dualEnds, List.getElem?_reverse (by simp; omega), List.getElem?_map,
      List.length_map, show B.ends.length - 1 - (B.ends.length - 1 - d) = d by omega]
  by_cases h₀ : A.length ≤ x ∧ x < A.length + B.ends.length
  · obtain ⟨d, rfl⟩ : ∃ d, x = A.length + d := ⟨x - A.length, by omega⟩
    rw [hT.mate_bundle d (by omega), flips d (by omega)]
  by_cases h₂ : A.length + B.ends.length + M.length ≤ x ∧
      x < A.length + 2 * B.ends.length + M.length
  · obtain ⟨d, hd', rfl⟩ : ∃ d < B.ends.length,
        x = A.length + B.ends.length + M.length + (B.ends.length - 1 - d) :=
      ⟨B.ends.length - 1 - (x - (A.length + B.ends.length + M.length)), by omega, by omega⟩
    rw [flips d hd', ← hT.mate_bundle d hd', hk.inv _ (by omega), Option.map_map,
      show TangleEnd.flip ∘ TangleEnd.flip = (id : TangleEnd C → TangleEnd C) from
        funext TangleEnd.flip_flip, Option.map_id, id_eq]
  by_cases h₃ : x < A.length
  · exact outside x (by omega) ⟨by omega, by omega⟩ (by unfold spreadPos; split_ifs <;> omega)
  by_cases h₄ : x < A.length + B.ends.length + M.length
  · exact outside (x + 1 - B.ends.length) (by omega) ⟨by omega, by omega⟩
      (by unfold spreadPos; split_ifs <;> omega)
  · exact outside (x + 2 - 2 * B.ends.length) (by omega) ⟨by omega, by omega⟩
      (by unfold spreadPos; split_ifs <;> omega)

/-- **A curl of a bundle keeps the correspondence with a curl of the strand.** -/
theorem Trans.kink (hB : B.Turns) (hl : B.ends.length ≤ 2) (o : Bool) (hT : Trans B p r Sk S₁)
    (h₁ : Good S₁) (hk : Pairing Sk.n Sk.m) :
    Trans B p r (run j α h (ops (KirbyDiagram.bundleKink o B.ends.length) p) Sk)
      (run j α h (ops (KirbyDiagram.bundleKink o 1) p) S₁) := by
  have hb := hT.bound
  have hw := hT.width
  rw [ops_bundleKink_eq o p _ hl, ops_bundleKink_eq o p 1 (by omega)]
  have hn : ∀ (k : ℕ) (S : St C), k ≤ 2 → p + k ≤ S.n →
      (run j α h (kinkOps o p k) S).n = S.n := fun k S hk₂ hS => by
    obtain ⟨c, hc⟩ : ∃ c, S.n = p + k + c := ⟨S.n - (p + k), by omega⟩
    rw [n_run, ← ops_bundleKink_eq o p k hk₂, hc, (ops_ok _ p c).2]
  have nk := hn _ Sk hl (by omega)
  have n₁ := hn 1 S₁ (by omega) (by omega)
  have mk := kink_mate (j := j) (α := α) (h := h) o hl hk (i := p) (by omega)
  have m₁ := kink_mate (j := j) (α := α) (h := h) o (k := 1) (by omega) h₁.pairing (i := p)
    (by omega)
  refine ⟨by omega, by omega, ?_, fun d hd => ?_, fun x hx hx' => ?_,
    fun A M Z hA hM hf => ?_⟩
  · rw [m₁ p (by omega), hT.mate_one]
  · rw [mk _ (by omega), hT.mate_bundle d hd]
  · rw [n₁] at hx
    rw [m₁ x hx, mk _ ?_, hT.mate x hx hx']
    obtain ⟨h₂, h₃⟩ := hx'
    unfold spreadPos
    split_ifs <;> omega
  have hf' : Fit S₁.n S₁.m (B.merged A M Z) := by
    rw [n₁] at hf
    exact ⟨hf.1, fun x hx => by rw [← m₁ x hx]; exact hf.2 x hx⟩
  have hfs := hT.fit_spread hB.dual h₁ hk hA hM hf'
  subst hA hM
  rw [kink_read o hl hk (by omega) hfs]
  refine (pullW_congr ((isPath_kinkW o B.ends).whisker _ _) (hT.val A M Z rfl rfl hf')).trans ?_
  simp only [Bundle.deco]
  rw [show ([⟨A, .coupon B.merge, M ++ (B.ends' ++ Z)⟩,
      ⟨A ++ (B.col, true) :: M, .coupon B.merge', Z⟩] : List (Sl C)) =
      [⟨A, .coupon B.merge, M ++ (B.ends' ++ Z)⟩] ++
        [⟨A ++ (B.col, true) :: M, .coupon B.merge', Z⟩] from rfl, pullW_append, pullW_append,
    pullW_run]
  refine (hB.pullW_kinkW o A _ _).trans (pre_congr _ ?_)
  have hg : IsPath (M ++ (B.ends' ++ Z)) [(⟨M, .coupon B.merge', Z⟩ : Sl C)]
      (M ++ (B.col, false) :: Z) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have ex := pullW_exchange (isPath_kinkW (Coupon := Box C) o [(B.col, true)]) hg A [] S₁.val
  have e₀ : ∀ q : List (TangleEnd C),
      ([⟨M, .coupon B.merge', Z⟩] : List (Sl C)).map (Slice.whisker · q []) =
        [⟨q ++ M, .coupon B.merge', Z⟩] := fun q => by
    simp [Slice.whisker]
  simp only [e₀] at ex
  simp only [List.append_nil, List.append_assoc, List.singleton_append] at ex
  refine eq_of_line_eq (L' := A ++ (B.col, true) :: ((M ++ (B.ends' ++ Z)) ++ [])) (by
    simp [Slice.tgt, Generator.tgt]) (ex.trans ?_)
  refine pullW_congr (w := [_]) (t := A ++ (B.col, true) :: (M ++ (B.col, false) :: Z))
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) ?_
  exact (kink_read o (s := [(B.col, true)]) (l := A) (r := M ++ (B.col, false) :: Z) (by simp)
    h₁.pairing (by simp; omega) (by simpa using hf')).symm

end Kirby.KL

end
