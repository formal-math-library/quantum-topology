/-
A cap that joins two different cups of a plat removes one of them.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.DeltaClasses.DeltaCaps

/-!
# Merging two cups

Modulo delta moves a cap on the second end of one cup and the first end of another can be
straightened: what remains is a word on one cup fewer, whose form is the form of the old word
with the two names identified.

## Main results

* `FiniteTypeFoundations.DeltaTangle.exists_merge`.
-/

open TangleB Autonomous.WordCat
open Canon (BraidGroup BraidWord IsBand)
open Canon.BraidGroup (toPerm ofWord pureBraidGroup weightSum)

noncomputable section

namespace FiniteTypeFoundations.DeltaTangle

variable {κ : Type*}

theorem lt_of_mem_positions {n : ℕ} (v : BraidWord n) : ∀ c ∈ positions v, c.1 + 1 < n := by
  intro c hc
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hc
  have := d.1.2
  show (d.1 : ℕ) + 1 < n
  omega

/-- A pure braid on named ends does the work of a pure braid on a plat that holds these names. -/
theorem exists_pure_weight {n m : ℕ} {f : Fin n → κ × Bool} {f' : Fin m → κ × Bool}
    (hnames : ∀ p, ∃ r, (f' r).1 = (f p).1) (q : pureBraidGroup n) :
    ∃ (q' : pureBraidGroup m) (δ : κ →₀ ℤ), (∀ a ∈ δ.support, ∃ p, (f p).1 = a) ∧
      ∀ H : κ → κ → ℤ, (∀ a b, H a b = H b a) →
        weightSum (dirWeight H) (q : BraidGroup n) f =
          weightSum (dirWeight H) (q' : BraidGroup m) f' + δ.sum fun a d => d * H a a := by
  classical
  induction (Canon.closure_bands n ▸ Subgroup.mem_top q : q ∈ Subgroup.closure _)
    using Subgroup.closure_induction with
  | one =>
    refine ⟨1, 0, by simp, fun H hH => ?_⟩
    rw [Subgroup.coe_one, Subgroup.coe_one, Canon.BraidGroup.weightSum_one (dirWeight_symm hH),
      Canon.BraidGroup.weightSum_one (dirWeight_symm hH)]
    simp
  | mul x y _ _ hx hy =>
    obtain ⟨a, δ, hδ, ha⟩ := hx
    obtain ⟨b, ε, hε, hb⟩ := hy
    refine ⟨a * b, δ + ε, fun z hz => ?_, fun H hH => ?_⟩
    · rcases Finset.mem_union.1 (Finsupp.support_add hz) with h | h
      exacts [hδ z h, hε z h]
    · rw [Canon.BraidGroup.weightSum_coe_mul (dirWeight_symm hH),
        Canon.BraidGroup.weightSum_coe_mul (dirWeight_symm hH), ha H hH, hb H hH,
        Finsupp.sum_add_index' (by simp) (fun a d e => add_mul d e _)]
      ring
  | inv x _ hx =>
    obtain ⟨a, δ, hδ, ha⟩ := hx
    refine ⟨a⁻¹, -δ, by simpa using hδ, fun H hH => ?_⟩
    rw [Canon.BraidGroup.weightSum_coe_inv (dirWeight_symm hH),
      Canon.BraidGroup.weightSum_coe_inv (dirWeight_symm hH), ha H hH,
      Finsupp.sum_neg_index (by simp)]
    simp only [Finsupp.sum, neg_mul, Finset.sum_neg_distrib]
    ring
  | mem g hg =>
    obtain ⟨p, r, hg⟩ := hg
    by_cases hpr : (f p).1 = (f r).1
    · refine ⟨1, Finsupp.single (f p).1 (if (f p).2 = (f r).2 then 2 else -2), fun z hz => ?_,
        fun H hH => ?_⟩
      · exact ⟨p, (Finset.mem_singleton.1 (Finsupp.support_single_subset hz)).symm⟩
      · rw [Canon.BraidGroup.weightSum_band (dirWeight_symm hH) hg, Subgroup.coe_one,
          Canon.BraidGroup.weightSum_one (dirWeight_symm hH),
          Finsupp.sum_single_index (by simp), dirWeight, ← hpr]
        split_ifs <;> ring
    · obtain ⟨p', hp'⟩ := hnames p
      obtain ⟨r', hr'⟩ := hnames r
      have hne : p' ≠ r' := fun e => hpr (by rw [← hp', ← hr', e])
      obtain ⟨g', hg'⟩ := Canon.exists_isBand hne
      by_cases hs : ((f p).2 = (f r).2 ↔ (f' p').2 = (f' r').2)
      · refine ⟨g', 0, by simp, fun H hH => ?_⟩
        rw [Canon.BraidGroup.weightSum_band (dirWeight_symm hH) hg,
          Canon.BraidGroup.weightSum_band (dirWeight_symm hH) hg']
        simp only [dirWeight, hp', hr', Finsupp.sum_zero_index, add_zero]
        exact congrArg (2 * ·) (if_congr hs rfl rfl)
      · refine ⟨g'⁻¹, 0, by simp, fun H hH => ?_⟩
        rw [Canon.BraidGroup.weightSum_band (dirWeight_symm hH) hg,
          Canon.BraidGroup.weightSum_coe_inv (dirWeight_symm hH),
          Canon.BraidGroup.weightSum_band (dirWeight_symm hH) hg']
        simp only [dirWeight, hp', hr', Finsupp.sum_zero_index, add_zero]
        by_cases h : (f p).2 = (f r).2
        · rw [if_pos h, if_neg fun h' => hs ⟨fun _ => h', fun _ => h⟩]; ring
        · rw [if_neg h, if_pos (by_contra fun h' => hs ⟨fun e => absurd e h, fun e => absurd e h'⟩)]
          ring

theorem plat_zigzag (t t' : ℤ) (ts : List ℤ) :
    cap 1 (plat (t :: t' :: ts)) = plat ((t + t') :: ts) := by
  set y := plat (t' :: ts) with hy
  have htop : y.top = true :: false :: (plat ts).top := by rw [hy, top_plat, top_plat]; rfl
  have hz : (cup 0 true y).top = [true] ++ false :: true :: false :: (plat ts).top := by
    simp [top_cup (x := y) (l := []) (r := y.top) (i := 0) rfl rfl true, htop]
  show cap 1 (curl 0 t (cup 0 true y)) = _
  rw [← curl_cap (i := 0) (j := 1) (by omega) (l := [true]) (s := true)
      (r := false :: (plat ts).top) (by simpa using hz) rfl t,
    cap_cup_right (l := []) (i := 0) (by simpa using htop) rfl, hy, plat, curl_curl, plat,
    add_comm]

/-- **A cap that joins two different cups removes one.** -/
theorem exists_merge [DecidableEq κ] {cs : List (κ × ℤ)} (hn : (cs.map Prod.fst).Nodup)
    {w : List (ℕ × Bool)} {T : List (κ × Bool)} {a b : κ} (hab : a ≠ b)
    (hperm : permuteBy w (platEnds cs) = T ++ [(a, false), (b, true)]) :
    ∃ (cs' : List (κ × ℤ)) (w' : List (ℕ × Bool)), (cs'.map Prod.fst).Nodup ∧
      permuteBy w' (platEnds cs') = T.map (Prod.map (fun x => if x = b then a else x) id) ∧
      act w' (platTangle cs') = cap T.length (act w (platTangle cs)) ∧
      ∀ H : κ → κ → ℤ, (∀ x y, H x y = H y x) → platForm H w' cs' =
        platForm (fun x y => H (if x = b then a else x) (if y = b then a else y)) w cs := by
  classical
  have hmem : ∀ {z : κ} {e : Bool}, (z, e) ∈ T ++ [(a, false), (b, true)] → ∃ d ∈ cs, d.1 = z := by
    intro z e hz
    obtain ⟨d, hd, hde⟩ := List.mem_flatMap.1 ((permuteBy_perm w _).mem_iff.1 (hperm ▸ hz))
    refine ⟨d, hd, ?_⟩
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hde
    rcases hde with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h.symm
  obtain ⟨ca, hca, ea⟩ := hmem (z := a) (e := false) (by simp)
  obtain ⟨cb, hcb, eb⟩ := hmem (z := b) (e := true) (by simp)
  obtain ⟨ia, ta⟩ := ca
  obtain ⟨ib, tb⟩ := cb
  simp only at ea eb
  subst ea eb
  let rest := (cs.erase (ia, ta)).erase (ib, tb)
  have hperm0 : ((ia, ta) :: (ib, tb) :: rest).Perm cs := by
    have h2 : (ib, tb) ∈ cs.erase (ia, ta) :=
      (List.mem_erase_of_ne fun e => hab (congrArg Prod.fst e).symm).2 hcb
    exact ((List.perm_cons_erase h2).symm.cons _).trans (List.perm_cons_erase hca).symm
  obtain ⟨R, hR1, hR2, hR3⟩ := exists_reorder hperm0
  -- work with the two cups first
  let cs0 := (ia, ta) :: (ib, tb) :: rest
  have hn0 : (cs0.map Prod.fst).Nodup := (hperm0.map Prod.fst).nodup_iff.2 hn
  let w0 := R ++ w
  have hp0 : permuteBy w0 (platEnds cs0) = T ++ [(ia, false), (ib, true)] := by
    rw [permuteBy_append, hR2, hperm]
  have ha0 : act w0 (platTangle cs0) = act w (platTangle cs) := by rw [act_append, hR1]
  have hf0 : ∀ H : κ → κ → ℤ, platForm H w0 cs0 = platForm H w cs := fun H => by
    rw [platForm, platForm, signSum_append, hR3, hR2, zero_add]
    exact congrArg (_ + ·) (hperm0.map _).sum_eq
  rw [← ha0]
  let g : κ → κ := fun x => if x = ib then ia else x
  -- the ends without the capped pair
  let E0 : List (κ × Bool) := (ia, true) :: (ib, false) :: platEnds rest
  have hE0 : platEnds cs0 = (ia, true) :: (ia, false) :: (ib, true) :: (ib, false) :: platEnds rest :=
    rfl
  have hP : E0.Perm T := by
    have h1 := (permuteBy_perm w0 (platEnds cs0)).symm.trans (.of_eq hp0)
    rw [hE0] at h1
    have h2 : (E0 ++ [(ia, false), (ib, true)]).Perm (T ++ [(ia, false), (ib, true)]) := by
      refine List.Perm.trans ?_ h1
      rw [List.perm_iff_count]
      intro z
      simp [E0, List.count_append, List.count_cons]
      omega
    exact (List.perm_append_right_iff _).1 h2
  have hlen : T.length = E0.length := hP.length_eq.symm
  obtain ⟨p0, hp0l, hp0e⟩ := exists_permuteBy_eq hP
  let k := E0.length - 1
  have hk : k + 1 = E0.length := by simp [E0, k]
  -- slide the pair to the right end, then rearrange below it
  let slide := shiftBy 1 (slideRight k)
  have hslide : permuteBy slide (platEnds cs0) = E0 ++ [(ia, false), (ib, true)] ∧
      ∀ H : κ → κ → ℤ, signSum (dirWeight H) slide (platEnds cs0) =
        (((ib, false) :: platEnds rest).map fun c =>
          dirWeight H (ib, true) c + dirWeight H (ia, false) c).sum := by
    have hs := fun (G : κ × Bool → κ × Bool → ℤ) =>
      slideRight_spec G (ia, false) (ib, true) ((ib, false) :: platEnds rest) []
    have e : slide = shiftBy [((ia, true) : κ × Bool)].length
        (slideRight ((ib, false) :: platEnds rest).length) := by simp [slide, k, E0]
    rw [e, show platEnds cs0 = [(ia, true)] ++
      (ia, false) :: (ib, true) :: (((ib, false) :: platEnds rest) ++ []) by simp [hE0]]
    refine ⟨?_, fun H => ?_⟩
    · rw [permuteBy_shiftBy, (hs fun _ _ => 0).1]
      simp [E0]
    · rw [signSum_shiftBy, (hs (dirWeight H)).2]
  have hfin : ∀ p, p ∈ platEnds cs0 → ∃ r : Fin E0.length, (E0.get r).1 = p.1 := by
    intro p hp
    rw [hE0] at hp
    suffices ∃ z ∈ E0, z.1 = p.1 by
      obtain ⟨z, hz, e⟩ := this
      obtain ⟨r, rfl⟩ := List.mem_iff_get.1 hz
      exact ⟨r, e⟩
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | rfl | hp
    · exact ⟨(ia, true), by simp [E0], rfl⟩
    · exact ⟨(ia, true), by simp [E0], rfl⟩
    · exact ⟨(ib, false), by simp [E0], rfl⟩
    · exact ⟨(ib, false), by simp [E0], rfl⟩
    · exact ⟨p, by simp [E0, hp], rfl⟩
  -- the pure difference, moved off the capped pair
  obtain ⟨β, q, -, hW⟩ := exists_pure_of_permuteBy_eq (endLabel_injective hn0)
    (w := slide ++ p0) (w' := w0) (by
      rw [← platEnds_eq_ofFn, permuteBy_append, hslide.1,
        (permuteBy_append_of_lt (G := fun _ _ => 0) _ hp0l).1, hp0e, hp0])
  obtain ⟨q', δ, hδ, hq'⟩ := exists_pure_weight (f := endLabel cs0)
    (f' := fun r : Fin E0.length => E0.get r) (fun p => hfin _ (by
      rw [platEnds_eq_ofFn]; exact List.mem_ofFn.2 ⟨p, rfl⟩)) q
  obtain ⟨v, hv⟩ := Canon.BraidGroup.ofWord_surjective (q' : BraidGroup E0.length)
  have hE : List.ofFn (fun r : Fin E0.length => E0.get r) = E0 := List.ofFn_get E0
  have hvp : permuteBy (positions v) E0 = E0 := by
    refine (congrArg (permuteBy (positions v)) hE.symm).trans
      ((permuteBy_positions v fun r => E0.get r).trans (Eq.trans ?_ hE))
    rw [hv, show toPerm (q' : BraidGroup E0.length) = 1 from q'.2]
    rfl
  have hvw : ∀ H : κ → κ → ℤ, (∀ x y, H x y = H y x) → signSum (dirWeight H) (positions v) E0 =
      weightSum (dirWeight H) (q' : BraidGroup E0.length) (fun r => E0.get r) := fun H hH => by
    refine (congrArg (signSum (dirWeight H) (positions v)) hE.symm).trans ?_
    rw [signSum_positions (dirWeight_symm hH), hv,
      show toPerm (q' : BraidGroup E0.length) = 1 from q'.2,
      ← Canon.BraidGroup.weightSum_ofWord (dirWeight_symm hH), hv]
    rfl
  let body := positions v ++ p0
  have hbody : ∀ c ∈ body, c.1 + 1 < E0.length := fun c hc => by
    rcases List.mem_append.1 hc with hc | hc
    exacts [lt_of_mem_positions v c hc, hp0l c hc]
  have hbodyE : permuteBy body E0 = T := by rw [permuteBy_append, hvp, hp0e]
  let cs1 := cs0.map fun c => (c.1, c.2 + δ c.1)
  have hnames1 : cs0.map Prod.fst = cs1.map Prod.fst := by simp [cs1, Function.comp_def]
  have hends1 : platEnds cs1 = platEnds cs0 := by
    simp [cs1, platEnds, List.flatMap_map]
  have hp1 : permuteBy (slide ++ body) (platEnds cs0) = T ++ [(ia, false), (ib, true)] := by
    rw [permuteBy_append, hslide.1, (permuteBy_append_of_lt (G := fun _ _ => 0) _ hbody).1, hbodyE]
  have hform1 : ∀ H : κ → κ → ℤ, (∀ x y, H x y = H y x) →
      platForm H w0 cs0 = platForm H (slide ++ body) cs1 := by
    intro H hH
    have hsum : δ.sum (fun a d => d * H a a) =
        (cs0.map fun c => δ c.1 * H c.1 c.1).sum := by
      rw [← List.sum_toFinset (fun c : κ × ℤ => δ c.1 * H c.1 c.1) hn0.of_map]
      rw [Finsupp.sum_of_support_subset δ (s := (cs0.map Prod.fst).toFinset) (fun z hz => ?_) _
        (by simp), List.sum_toFinset _ hn0, List.sum_toFinset _ hn0.of_map, List.map_map]
      · rfl
      · obtain ⟨p, rfl⟩ := hδ z hz
        simp only [List.mem_toFinset, List.mem_map]
        exact ⟨_, List.get_mem _ _, rfl⟩
    have e1 := hW (dirWeight H) (dirWeight_symm hH)
    rw [← platEnds_eq_ofFn, hq' H hH, ← hvw H hH, signSum_append (w := slide), hslide.1,
      (permuteBy_append_of_lt _ hp0l).2, hsum] at e1
    have etw : twistSum H cs1 =
        twistSum H cs0 + (cs0.map fun c => δ c.1 * H c.1 c.1).sum := by
      rw [twistSum, twistSum, ← List.sum_map_add, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun c _ => add_mul _ _ _)
    rw [platForm, platForm, hends1, signSum_append (w := slide), hslide.1,
      (permuteBy_append_of_lt _ hbody).2, signSum_append (w := positions v), hvp, etw]
    linarith
  have hact1 := act_eq_of_platForm hn0 hnames1
    (by rw [hends1]; exact hp0.trans hp1.symm) hform1
  rw [hact1]
  -- straighten
  let rest1 := rest.map fun c => (c.1, c.2 + δ c.1)
  have hcs1 : cs1 = (ia, ta + δ ia) :: (ib, tb + δ ib) :: rest1 := rfl
  let cs' := (ia, ta + δ ia + (tb + δ ib)) :: rest1
  have hrest1 : platEnds rest1 = platEnds rest := by simp [rest1, platEnds, List.flatMap_map]
  have hg : ∀ c ∈ rest1, g c.1 = c.1 := by
    intro c hc
    refine if_neg fun e => ?_
    rw [hnames1, hcs1] at hn0
    simp only [List.map_cons, List.nodup_cons] at hn0
    exact hn0.2.1 (List.mem_map.2 ⟨c, hc, e⟩)
  have hmap : E0.map (Prod.map g id) = platEnds cs' := by
    have : (platEnds rest).map (Prod.map g id) = platEnds rest1 := by
      rw [← hrest1, map_platEnds]
      congr 1
      conv_rhs => rw [← List.map_id rest1]
      exact List.map_congr_left fun c hc => Prod.ext (hg c hc) rfl
    simp only [E0, List.map_cons, this]
    simp [cs', platEnds, g, Prod.map]
  have hcap : cap T.length (act (slide ++ body) (platTangle cs1)) = act body (platTangle cs') := by
    have htop1 : (act slide (platTangle cs1)).top = E0.map Prod.snd ++ capSigns 1 := by
      rw [top_act_platTangle, hends1, hslide.1]
      simp [capSigns]
    have hfit : ∀ c ∈ body, c.1 + 1 < (E0.map Prod.snd).length := by simpa using hbody
    have hlast : ∀ y : DeltaTangle, y.top.length = E0.length + 2 →
        capTail 1 y = cap T.length y := fun y hy => by
      show cap (y.top.length - 2) y = _
      rw [hy, hlen, Nat.add_sub_cancel]
    have e := act_capTail hfit htop1
    rw [hlast _ (by rw [htop1]; simp [capSigns]),
      hlast _ (by rw [length_act, htop1]; simp [capSigns])] at e
    rw [act_append, ← e]
    refine congrArg (act body) ?_
    have hz : (platTangle cs1).top =
        [true] ++ (!true) :: true :: (((ib, false) :: platEnds rest).map Prod.snd ++ []) := by
      rw [top_platTangle, hends1, hE0]
      simp
    have es := cap_slideRight _ [true] true [] _ hz
    have hT : 1 + (((ib, false) :: platEnds rest).map Prod.snd).length = T.length := by
      simp [hlen, E0]; omega
    rw [List.length_singleton, hT] at es
    have hk' : (((ib, false) :: platEnds rest).map Prod.snd).length = k := by simp [k, E0]
    rw [hk'] at es
    rw [es]
    exact plat_zigzag _ _ _
  refine ⟨cs', body, ?_, ?_, hcap.symm, fun H hH => ?_⟩
  · rw [hnames1, hcs1] at hn0
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn0
    simp only [cs', List.map_cons, List.nodup_cons]
    exact ⟨hn0.1.2, hn0.2.2⟩
  · rw [← hmap, ← map_permuteBy, hbodyE]
  · show _ = platForm (fun x y => H (g x) (g y)) w cs
    rw [← hf0, hform1 _ (fun x y => hH _ _), platForm, platForm, hends1,
      signSum_append (w := slide), hslide.1, (permuteBy_append_of_lt _ hbody).2, hslide.2, ← hmap,
      signSum_map]
    have hz : ((((ib, false) : κ × Bool) :: platEnds rest).map fun c =>
        dirWeight (fun x y => H (g x) (g y)) (ib, true) c +
          dirWeight (fun x y => H (g x) (g y)) (ia, false) c).sum = 0 := by
      rw [← sum_dirWeight_pair (fun x y => H (g x) (g y)) ia false ((ib, false) :: platEnds rest)]
      refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
      simp [dirWeight, g]
    have htw : twistSum H cs' = twistSum (fun x y => H (g x) (g y)) cs1 := by
      rw [hcs1]
      simp only [twistSum, cs', List.map_cons, List.sum_cons]
      rw [show g ia = ia from if_neg hab, show g ib = ia from if_pos rfl,
        List.map_congr_left (l := rest1) (f := fun c => c.2 * H (g c.1) (g c.1))
          (g := fun c => c.2 * H c.1 c.1) (fun c hc => by rw [hg c hc])]
      ring
    rw [hz, htw, zero_add]
    rfl

end FiniteTypeFoundations.DeltaTangle

end
