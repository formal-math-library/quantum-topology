/-
Realisations of a marked strand keep the transport along a bundle.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.BundleKink
import Canon.Kirby.KerlerLyubashenko.Proofs.Crossings
import Canon.Lyubashenko.Proofs.Contraction.Cable

/-!
# Transport along a marked strand

A marked strand drawn as a bundle of at most two strands and the same strand drawn once act alike
through the coupons of the bundle: a passing neighbour, a curl, a dotted unknot and diagrams beside
the strand keep the correspondence.

## Main results

* `Kirby.KL.val_crossOps`: the pieces of a crossing of bundles.
* `Kirby.KL.Trans.realize`: realisations of a marked strand keep the correspondence.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

/-- The word of a diagram is its word at the left edge, moved. -/
theorem ops_eq_map_shift {a b : ℕ} (g : KirbyDiagram a b) (c : ℕ) :
    ops g c = (ops g 0).map (Op.shift c) := by
  conv_lhs => rw [← Nat.zero_add c]
  rw [ops_add]
  exact List.map_congr_left fun x _ => by
    cases x <;> simp [Op.shift, Op.at', Op.pos, Nat.add_comm]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {h : 𝟭 C ⟶ 𝟭 C}

/-- The pieces of a crossing of bundles pull the family back along the slices of the crossing. -/
theorem val_crossOps (o : Bool) : ∀ (u : List (TangleEnd C)) (s : St C)
    (l v r : List (TangleEnd C)),
    (run j α h (crossOps o l.length u.length v.length) s).val (l ++ (u ++ (v ++ r))) =
      pullW ((braidWord o u v).map (Slice.whisker · l r)) s.val (l ++ (u ++ (v ++ r)))
  | [], _, _, _, _ => rfl
  | a :: u, s, l, v, r => by
    rw [List.length_cons, Nat.add_comm, crossOps_add_left, crossOps_one_left, append_run,
      braidWord, List.map_append, map_whisker_map_whisker, map_whisker_map_whisker, pullW_append,
      List.nil_append, List.append_nil]
    refine eq_of_line_eq (L' := (l ++ [a]) ++ (u ++ (v ++ r))) (by simp) ?_
    rw [show l.length + 1 = (l ++ [a]).length by simp]
    refine (val_crossOps o u _ (l ++ [a]) v r).trans
      (pullW_congr (t := (l ++ [a]) ++ (v ++ (u ++ r)))
        (by simpa using (isPath_braidWord (Coupon := Box C) o u v).whisker (l ++ [a]) r) ?_)
    refine eq_of_line_eq (L' := l ++ a :: (v ++ (u ++ r))) (by simp) ?_
    exact val_passOps o s v l (u ++ r) a

/-- The pairing below a bundle that passes one strand. -/
theorem mate_crossOps_one (o : Bool) : ∀ (a i : ℕ) (S : St C) (x : ℕ),
    (run j α h (crossOps o i a 1) S).m x = passUp i a (S.m (passDown i a x))
  | 0, i, S, x => by
    show S.m x = _
    rw [show passDown i 0 x = x by unfold passDown; split_ifs <;> omega]
    unfold passUp; split_ifs <;> omega
  | a + 1, i, S, x => by
    rw [crossOps_succ, show passOps o (i + a) 1 = [Op.cross (i + a) o] from rfl,
        List.singleton_append]
    show crossM (i + a) (run j α h (crossOps o i a 1) S).m x = _
    rw [crossM, mate_crossOps_one o a i S, show passDown i a (Equiv.swap (i + a) (i + a + 1) x) =
      passDown i (a + 1) x by simp only [passDown, Equiv.swap_apply_def]; split_ifs <;> omega]
    simp only [passUp, Equiv.swap_apply_def]
    split_ifs <;> omega

/-- A coupon passes a crossing of its bundle with one strand. -/
theorem pullW_coupon_crossing {s : List (TangleEnd C)} {a : TangleEnd C} (φ : Box C s [a])
    (c : TangleEnd C) (o : Bool) (l r : List (TangleEnd C)) (K : Val C) :
    pullW ((braidWord o s [c]).map (Slice.whisker · l r) ++ [⟨l ++ [c], .coupon φ, r⟩]) K
        (l ++ (s ++ c :: r)) =
      pullW [⟨l, .coupon φ, c :: r⟩, ⟨l, .crossing a c o, r⟩] K (l ++ (s ++ c :: r)) := by
  have px := (isPath_braidWord (Coupon := Box C) o s [c]).whisker l r
  simp only [List.append_assoc, List.singleton_append] at px
  have e := pullW_eq_of_evalEq
    (evalEq_coupons_crossing φ (show Box C [c] [c] from 𝟙 _) o) l r
    (L := l ++ (s ++ c :: r)) (t := l ++ c :: a :: r) (t' := l ++ c :: a :: r)
    (by
      rw [List.map_append]
      refine IsPath.append px ?_
      simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
    (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt]) K
  simp only [List.map_append, List.map_cons, List.map_nil, Slice.whisker, List.append_nil,
    List.nil_append, List.singleton_append] at e
  rw [pullW_append] at e ⊢
  refine (pullW_congr px ?_).trans (e.trans (pre_congr _ ?_))
  · exact (Lyubashenko.Contraction.pullW_coupon_id l (s ++ r) [c]
      (pullW [⟨l ++ [c], .coupon φ, r⟩] K)).symm
  · refine eq_of_line_eq (L' := (l ++ [a]) ++ ([c] ++ r)) (by simp [Slice.tgt, Generator.tgt]) ?_
    exact Lyubashenko.Contraction.pullW_coupon_id (l ++ [a]) r [c]
      (pullW [⟨l, .crossing a c o, r⟩] K)

variable {B : Bundle C} {p r : ℕ} {Sk S₁ : St C}

/-- The strand passes its right neighbour. -/
theorem Trans.passRight (o : Bool) (hT : Trans B (p + 1) r Sk S₁) (h₁ : Good S₁) :
    Trans B p (r + 1) (run j α h (crossOps o p B.ends.length 1) Sk)
      (run j α h (crossOps o p 1 1) S₁) := by
  have hb := hT.bound
  have hw := hT.width
  have n₁ : (run j α h (crossOps o p 1 1) S₁).n = S₁.n := by
    rw [n_run, (crossOps_ok_of_le (by omega)).2]
  have nk : (run j α h (crossOps o p B.ends.length 1) Sk).n = Sk.n := by
    rw [n_run, (crossOps_ok_of_le (by omega)).2]
  have m₁ : ∀ x, (run j α h (crossOps o p 1 1) S₁).m x = crossM p S₁.m x := fun x => rfl
  refine ⟨by omega, by omega, ?_, fun d hd => ?_, fun x hx hx' => ?_,
    fun A M Z hA hM hf => ?_⟩
  · rw [m₁, crossM, Equiv.swap_apply_left, hT.mate_one,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    omega
  · rw [mate_crossOps_one, show passDown p B.ends.length (p + d) = p + 1 + d by
      unfold passDown; split_ifs <;> omega, hT.mate_bundle d hd]
    unfold passUp; split_ifs <;> omega
  · rw [n₁] at hx
    have hlt := swap_lt (i := p) (by omega) hx
    have hb' : Beside (p + 1) r (Equiv.swap p (p + 1) x) := by
      obtain ⟨h₂, h₃⟩ := hx'
      unfold Beside
      simp only [Equiv.swap_apply_def]
      split_ifs <;> omega
    rw [m₁, mate_crossOps_one, show passDown p B.ends.length (spreadPos B.ends.length p (r + 1) x) =
      spreadPos B.ends.length (p + 1) r (Equiv.swap p (p + 1) x) by
        obtain ⟨h₂, h₃⟩ := hx'
        simp only [passDown, spreadPos, Equiv.swap_apply_def]
        split_ifs <;> omega, hT.mate _ hlt hb', crossM]
    obtain ⟨h₂, h₃⟩ := hT.beside_mate h₁ hlt hb'
    generalize S₁.m (Equiv.swap p (p + 1) x) = z at h₂ h₃ ⊢
    simp only [passUp, spreadPos, Equiv.swap_apply_def]
    split_ifs <;> omega
  obtain ⟨c, M, rfl⟩ : ∃ c M', M = c :: M' := by
    cases M with
    | nil => simp at hM
    | cons c M' => exact ⟨c, M', rfl⟩
  have hM' : M.length = r := by simpa using hM
  subst hA hM'
  have hf' : Fit S₁.n S₁.m (B.merged (A ++ [c]) M Z) := by
    have := Fit.swapAt (i := A.length) (n := S₁.n) (m := S₁.m) (by omega)
      (show Fit S₁.n (crossM A.length S₁.m) (B.merged A (c :: M) Z) by rw [← n₁]; exact hf)
    simpa [Bundle.merged, swapAt_append] using this
  have v₁ := val_crossOps (j := j) (α := α) (h := h) o [(B.col, true)] S₁ A [c]
    (M ++ (B.col, false) :: Z)
  have vk := val_crossOps (j := j) (α := α) (h := h) o B.ends Sk A [c] (M ++ (B.ends' ++ Z))
  simp only [List.length_singleton, List.singleton_append] at v₁ vk
  refine vk.trans ?_
  refine (pullW_congr (t := B.spread (A ++ [c]) M Z) ?_
    (hT.val (A ++ [c]) M Z (by simp) rfl hf')).trans ?_
  · simpa using (isPath_braidWord (Coupon := Box C) o B.ends [c]).whisker A (M ++ (B.ends' ++ Z))
  rw [pullW_cons]
  refine (congrFun (pullW_append _ [_] _).symm _).trans ?_
  refine (pullW_coupon_crossing B.merge c o A _ _).trans (pre_congr _ ?_)
  refine eq_of_line_eq (L' := A ++ ([(B.col, true), c] ++ (M ++ (B.ends' ++ Z))))
    (by simp [Slice.tgt, Generator.tgt]) ?_
  have ex := pullW_interchange (.crossing (B.col, true) c o) (.coupon B.merge') A M Z S₁.val
  simp only [Generator.src, Generator.tgt, List.cons_append, List.nil_append, List.append_assoc,
    pullW_cons, pullW_nil] at ex ⊢
  refine ex.trans (pre_congr _ ?_)
  refine eq_of_line_eq (L' := A ++ (B.col, true) :: c :: (M ++ (B.col, false) :: Z))
    (by simp [Slice.tgt, Generator.tgt]) ?_
  refine Eq.trans ?_ v₁.symm
  simp [braidWord, SlicedTangle.passRight, Slice.whisker]

/-- The strand passes its left neighbour. -/
theorem Trans.passLeft (o : Bool) (hT : Trans B p (r + 1) Sk S₁) (h₁ : Good S₁) :
    Trans B (p + 1) r (run j α h (crossOps o p 1 B.ends.length) Sk)
      (run j α h (crossOps o p 1 1) S₁) := by
  have hb := hT.bound
  have hw := hT.width
  have n₁ : (run j α h (crossOps o p 1 1) S₁).n = S₁.n := by
    rw [n_run, (crossOps_ok_of_le (by omega)).2]
  have nk : (run j α h (crossOps o p 1 B.ends.length) Sk).n = Sk.n := by
    rw [n_run, (crossOps_ok_of_le (by omega)).2]
  have m₁ : ∀ x, (run j α h (crossOps o p 1 1) S₁).m x = crossM p S₁.m x := fun x => rfl
  refine ⟨by omega, by omega, ?_, fun d hd => ?_, fun x hx hx' => ?_,
    fun A M Z hA hM hf => ?_⟩
  · rw [m₁, crossM, Equiv.swap_apply_right, hT.mate_one,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    omega
  · rw [crossOps_one_left, mate_passOps, show passUp p B.ends.length (p + 1 + d) = p + d by
      unfold passUp; split_ifs <;> omega, hT.mate_bundle d hd]
    unfold passDown; split_ifs <;> omega
  · rw [n₁] at hx
    have hlt := swap_lt (i := p) (by omega) hx
    have hb' : Beside p (r + 1) (Equiv.swap p (p + 1) x) := by
      obtain ⟨h₂, h₃⟩ := hx'
      unfold Beside
      simp only [Equiv.swap_apply_def]
      split_ifs <;> omega
    rw [m₁, crossOps_one_left, mate_passOps,
      show passUp p B.ends.length (spreadPos B.ends.length (p + 1) r x) =
        spreadPos B.ends.length p (r + 1) (Equiv.swap p (p + 1) x) by
        obtain ⟨h₂, h₃⟩ := hx'
        simp only [passUp, spreadPos, Equiv.swap_apply_def]
        split_ifs <;> omega, hT.mate _ hlt hb', crossM]
    obtain ⟨h₂, h₃⟩ := hT.beside_mate h₁ hlt hb'
    generalize S₁.m (Equiv.swap p (p + 1) x) = z at h₂ h₃ ⊢
    simp only [passDown, spreadPos, Equiv.swap_apply_def]
    split_ifs <;> omega
  obtain ⟨A, c, rfl⟩ : ∃ A' c, A = A' ++ [c] := by
    rcases List.eq_nil_or_concat A with rfl | ⟨A', c, rfl⟩
    · simp at hA
    · exact ⟨A', c, by simp⟩
  have hA' : A.length = p := by simpa using hA
  subst hA' hM
  have hf' : Fit S₁.n S₁.m (B.merged A (c :: M) Z) := by
    have := Fit.swapAt (i := A.length) (n := S₁.n) (m := S₁.m) (by omega)
      (show Fit S₁.n (crossM A.length S₁.m) (B.merged (A ++ [c]) M Z) by rw [← n₁]; exact hf)
    simpa [Bundle.merged, swapAt_append] using this
  have v₁ := val_crossOps (j := j) (α := α) (h := h) o [c] S₁ A [(B.col, true)]
    (M ++ (B.col, false) :: Z)
  have vk := val_crossOps (j := j) (α := α) (h := h) o [c] Sk A B.ends (M ++ (B.ends' ++ Z))
  simp only [List.length_singleton, List.singleton_append] at v₁ vk
  refine eq_of_line_eq (L' := A ++ c :: (B.ends ++ (M ++ (B.ends' ++ Z)))) (by simp)
    (vk.trans ?_)
  refine (pullW_congr (t := B.spread A (c :: M) Z) ?_ (hT.val A (c :: M) Z rfl rfl hf')).trans ?_
  · simpa [Bundle.spread] using (isPath_braidWord (Coupon := Box C) o [c] B.ends).whisker A (M ++
        (B.ends' ++ Z))
  rw [pullW_cons, show (braidWord o [c] B.ends).map (Slice.whisker · A (M ++ (B.ends' ++ Z))) =
      (SlicedTangle.passRight c o B.ends).map (Slice.whisker · A (M ++ (B.ends' ++ Z))) by
    simp [braidWord, Slice.whisker]]
  refine (congrFun (pullW_append _ [_] _).symm _).trans ?_
  refine ((pullW_pass (.coupon B.merge) o A _ c _).symm).trans ?_
  simp only [Generator.tgt, SlicedTangle.passRight, List.map_cons, List.map_nil, Slice.whisker,
    List.append_nil, List.nil_append, List.cons_append, List.append_assoc, pullW_cons, pullW_nil]
  refine pre_congr _ ?_
  refine eq_of_line_eq (L' := A ++ ([c, (B.col, true)] ++ (M ++ (B.ends' ++ Z))))
    (by simp [Slice.tgt, Generator.tgt]) ?_
  have ex := pullW_interchange (.crossing c (B.col, true) o) (.coupon B.merge') A M Z S₁.val
  simp only [Generator.src, Generator.tgt, List.cons_append, List.nil_append,
    pullW_cons, pullW_nil] at ex ⊢
  refine ex.trans (pre_congr _ ?_)
  refine eq_of_line_eq (L' := A ++ c :: (B.col, true) :: (M ++ (B.col, false) :: Z))
    (by simp [Slice.tgt, Generator.tgt]) ?_
  refine Eq.trans ?_ v₁.symm
  simp [braidWord, SlicedTangle.passRight, Slice.whisker]

/-- A dotted unknot around the strand and some of its neighbours. -/
theorem Trans.ring {l i q : ℕ} (hq : q ≤ r) (hT : Trans B (l + i) r Sk S₁) :
    Trans B (l + i) r (run j α h [.ring l (i + B.ends.length + q)] Sk)
      (run j α h [.ring l (i + 1 + q)] S₁) := by
  refine ⟨hT.width, hT.bound, hT.mate_one, hT.mate_bundle, hT.mate, fun A M Z hA hM hf => ?_⟩
  obtain ⟨Al, Ai, rfl, rfl, rfl⟩ : ∃ Al Ai, A = Al ++ Ai ∧ Al.length = l ∧ Ai.length = i :=
    ⟨A.take l, A.drop l, by simp, by simp; omega, by simp; omega⟩
  obtain ⟨Mj, Mr, rfl, rfl⟩ : ∃ Mj Mr, M = Mj ++ Mr ∧ Mj.length = q :=
    ⟨M.take q, M.drop q, by simp, by simp; omega⟩
  have hv := hT.val (Al ++ Ai) (Mj ++ Mr) Z hA hM hf
  show pre (ringS h _ _ _) Sk.val _ =
    pullW _ (fun L => pre (ringS h L _ _) S₁.val L) _
  rw [show B.spread (Al ++ Ai) (Mj ++ Mr) Z = Al ++ ((Ai ++ (B.ends ++ Mj)) ++ (Mr ++ (B.ends' ++
      Z)))
      by simp,
    show Ai.length + B.ends.length + Mj.length = (Ai ++ (B.ends ++ Mj)).length by simp; omega,
    ringS_append]
  have pu : IsPath (Ai ++ (B.ends ++ Mj)) [(⟨Ai, .coupon B.merge, Mj⟩ : Sl C)]
      (Ai ++ ([(B.col, true)] ++ Mj)) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have nat := pullW_natural h pu Al (Mr ++ (B.ends' ++ Z))
    (pullW [⟨(Al ++ Ai) ++ (B.col, true) :: (Mj ++ Mr), .coupon B.merge', Z⟩] S₁.val)
  refine (pre_congr (K' := pullW (B.deco (Al ++ Ai) (Mj ++ Mr) Z) S₁.val) _ ?_).trans ?_
  · refine eq_of_line_eq (L' := B.spread (Al ++ Ai) (Mj ++ Mr) Z)
      (by simp [natS, Slice.tgt, Slice.whisker, Generator.tgt]) hv
  simp only [List.map_cons, List.map_nil, Slice.whisker, List.cons_append, List.nil_append,
    pullW_cons, pullW_nil, List.append_assoc] at nat ⊢
  refine nat.symm.trans (pre_congr _ ?_)
  have ex := pullW_interchange (natS h (Ai ++ ([(B.col, true)] ++ Mj))).gen (.coupon B.merge') Al Mr
    Z S₁.val
  simp only [natS, Generator.src, Generator.tgt, List.cons_append, List.nil_append,
    List.append_assoc, List.append_nil, pullW_cons, pullW_nil] at ex ⊢
  refine eq_of_line_eq (L' := Al ++ ((Ai ++ (B.col, true) :: Mj) ++ (Mr ++ (B.ends' ++ Z))))
    (by simp [Slice.tgt, Generator.tgt]) (ex.trans (pre_congr _ ?_))
  refine eq_of_line_eq (L' := Al ++ ((Ai ++ ([(B.col, true)] ++ Mj)) ++ (Mr ++ (B.col, false) ::
      Z)))
    (by simp [Slice.tgt, Generator.tgt]) ?_
  show _ = pre (ringS h _ _ _) S₁.val _
  rw [show Ai.length + 1 + Mj.length = (Ai ++ ([(B.col, true)] ++ Mj)).length by simp; omega,
    show (⟨Al ++ (Ai ++ (B.col, true) :: (Mj ++ Mr)), .coupon B.merge', Z⟩ : Sl C).tgt =
      Al ++ ((Ai ++ ([(B.col, true)] ++ Mj)) ++ (Mr ++ (B.col, false) :: Z)) by
        simp [Slice.tgt, Generator.tgt], ringS_append]
  simp [natS, Slice.whisker]

/-- **Realisations of a marked strand keep the correspondence.** -/
theorem Trans.realize (hj : IsRightDualCoend F j) (hB : B.Turns) (hl : B.ends.length ≤ 2) :
    ∀ {l r l' r' : ℕ} (T : KirbyDiagram.MarkedStrand l r l' r') (o : ℕ) {Sk S₁ : St C},
      Good Sk → Good S₁ → Trans B (o + l') r' Sk S₁ →
        Trans B (o + l) r (run j α h (ops (T.realize B.ends.length) o) Sk)
          (run j α h (ops (T.realize 1) o) S₁) := by
  intro l r l' r' T
  induction T with
  | @side l r l' r' f g =>
    intro o Sk S₁ hk h₁ hT
    simp only [KirbyDiagram.MarkedStrand.realize, ops, List.append_nil, ← Nat.add_assoc,
      append_run]
    obtain ⟨hg, hg'⟩ := ops_ok g 0 0
    simp only [Nat.zero_add, Nat.add_zero] at hg hg'
    obtain ⟨hf, hf'⟩ := ops_ok f o 0
    simp only [Nat.add_zero] at hf hf'
    have hm := hT.midRun (α := α) (h := h) hj h₁ hg
    rw [hg', ← ops_eq_map_shift, ← ops_eq_map_shift] at hm
    have := hm.leftRun (α := α) (h := h) hj (h₁.run hj ?_) hf
    · rwa [hf'] at this
    · have hb := hT.bound
      exact (ops_ok_of_eq g (r := S₁.n - (o + l' + 1 + r')) (by omega)).1
  | @comp l r l' r' l'' r'' S T ihS ihT =>
    intro o Sk S₁ hk h₁ hT
    simp only [KirbyDiagram.MarkedStrand.realize, ops, append_run]
    have hb := hT.bound
    have hw := hT.width
    refine ihS o (hk.run hj ?_) (h₁.run hj ?_) (ihT o hk h₁ hT)
    · exact (ops_ok_of_eq _ (r := Sk.n - (o + (l'' + B.ends.length + r''))) (by omega)).1
    · exact (ops_ok_of_eq _ (r := S₁.n - (o + (l'' + 1 + r''))) (by omega)).1
  | passRight l r isOver =>
    intro o Sk S₁ hk h₁ hT
    simp only [KirbyDiagram.MarkedStrand.realize, ops, ops_strands, ops_bundleCrossing,
      List.nil_append, List.append_nil]
    exact Trans.passRight isOver (by rwa [Nat.add_assoc]) h₁
  | passLeft l r isOver =>
    intro o Sk S₁ hk h₁ hT
    simp only [KirbyDiagram.MarkedStrand.realize, ops, ops_strands, ops_bundleCrossing,
      List.nil_append, List.append_nil, ← Nat.add_assoc]
    exact Trans.passLeft (!isOver) hT h₁
  | kink l r positive =>
    intro o Sk S₁ hk h₁ hT
    simp only [KirbyDiagram.MarkedStrand.realize, ops, List.nil_append, List.append_nil]
    exact hT.kink hB hl positive h₁ hk.pairing
  | ring l i q r =>
    intro o Sk S₁ hk h₁ hT
    simp only [KirbyDiagram.MarkedStrand.realize, ops, ops_strands, List.nil_append,
      List.append_nil, ← Nat.add_assoc] at hT ⊢
    exact hT.ring (by omega)

end Kirby.KL

end
