/-
The plat read from a drawing of hanging arcs with a band.
-/
import Canon.Bridge.Proofs.Braid.Pure
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineCap.Cups
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineCap.Isotopy
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Delta.Word
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Delta.WordSteps
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Whisker
import Canon.Lemmas.Tangle.Ribbon.WordClassBlackboard

/-!
# Reading the plat of a braid

The band of a drawing is a braid of graphs.  So the drawing with the gathered, braided and spread
left legs reads as the word of the plat of the braid, and a tangle isotopic to it presents the
class of that plat.

## Main results

* `FiniteTypeFoundations.LineCap.IsDrawing.isWordIn_band`.
* `FiniteTypeFoundations.LineCap.isPlatClass_of_freeEndIsotopic`.
-/

open Set TangleB
open Autonomous.WordCat (Slab IsPath)
open Canon (BraidWord BraidGroup.left BraidGroup.right BraidGroup.toPerm BraidGroup.ofWord)
open Canon.BraidWord (Layer)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.LineCap

variable {m n : ℕ} {σ : ℝ} {up : Fin m → ℝ} {Q : Fin m × Bool → ℝ → ℝ × ℝ}

/-- The band of a drawing is a braid of graphs. -/
theorem IsDrawing.isGraphBraid_band (h : IsDrawing σ up Q) (e : Fin n ≃ Fin m × Bool) :
    IsGraphBraid ((m : ℝ) + 1) (1 / 2) fun p z => Q (e p) (z + 1 / 2) where
  width_pos := by positivity
  height_pos := by norm_num
  contDiff p := (h.contDiff _).comp (contDiff_id.add contDiff_const)
  mem p z _ := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := h.mem (e p) (z + 1 / 2)
    exact ⟨h1, h2, (abs_lt.1 h3).1, (abs_lt.1 h3).2⟩
  bot p := by rw [h.outside _ _ (Or.inl (by norm_num))]
  top p := by rw [h.outside _ _ (Or.inr (by norm_num))]
  inj p q _ _ hpq := e.injective (h.inj _ _ _ hpq)

/-- A leg passes every level of the band. -/
theorem IsDrawing.exists_leg (h : IsDrawing σ up Q) (a : Fin m) (b : Bool) {z : ℝ}
    (hz : z ∈ Icc (1 / 2 : ℝ) 1) : ∃ t ∈ Icc (0 : ℝ) 1,
      pulledHeight (up a) t = z ∧ (b = false ∧ t < 1 / 4 ∨ b = true ∧ 3 / 4 < t) := by
  obtain ⟨hl0, hl1⟩ := h.pull a
  have hc : ∀ A B : ℝ, ContinuousOn (pulledHeight (up a)) (Icc A B) := fun _ _ =>
    continuousOn_of_forall_continuousAt fun s _ =>
      (hasDerivAt_pulledHeight (up a) s).continuousAt
  have e0 : pulledHeight (up a) 0 = 1 := by simp [pulledHeight, legHeight_zero]
  have e1 : pulledHeight (up a) 1 = 1 := by simp [pulledHeight, legHeight_one]
  cases b
  · have e2 : pulledHeight (up a) (1 / 4) < 1 / 2 := by
      rw [pulledHeight, legHeight_of_le le_rfl]; linarith
    obtain ⟨t, ht, et⟩ := intermediate_value_Ico' (show (0 : ℝ) ≤ 1 / 4 by norm_num) (hc _ _)
      (show z ∈ Ioc (pulledHeight (up a) (1 / 4)) (pulledHeight (up a) 0) from
        ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    exact ⟨t, ⟨ht.1, by linarith [ht.2]⟩, et, Or.inl ⟨rfl, ht.2⟩⟩
  · have e2 : pulledHeight (up a) (3 / 4) < 1 / 2 := by
      rw [pulledHeight, legHeight_of_ge (by norm_num)]; linarith
    obtain ⟨t, ht, et⟩ := intermediate_value_Ioc (show (3 / 4 : ℝ) ≤ 1 by norm_num) (hc _ _)
      (show z ∈ Ioc (pulledHeight (up a) (3 / 4)) (pulledHeight (up a) 1) from
        ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    exact ⟨t, ⟨by linarith [ht.1], ht.2⟩, et, Or.inr ⟨rfl, ht.1⟩⟩

/-- **The band of a drawing reads as the braid of graphs of the legs**, the left ones running
down and the right ones up. -/
theorem IsDrawing.isWordIn_band (h : IsDrawing σ up Q) (e : Fin n ≃ Fin m × Bool)
    {W : List (Slab RibbonCat.sig)}
    (hW : ((h.isGraphBraid_band e).tangle fun p => !(e p).2).IsMorseWord W) :
    h.tangle.IsWordIn 0 h.tangle.width (3 / 2) 2 [] W := by
  have hd : ∀ p z, deriv (fun z => Q (e p) (z + 1 / 2)) z = deriv (Q (e p)) (z + 1 / 2) :=
    fun p z => deriv_comp_add_const (Q (e p)) (1 / 2) z
  have hsgn : ∀ (a : Fin m) {b : Bool} {t : ℝ}, (b = false ∧ t < 1 / 4 ∨ b = true ∧ 3 / 4 < t) →
      0 < if !b then -((1 - up a) * deriv legHeight t) else (1 - up a) * deriv legHeight t := by
    intro a b t ht
    have hp : 0 < 1 - up a := by linarith [(h.pull a).2]
    rcases ht with ⟨rfl, ht⟩ | ⟨rfl, ht⟩
    · simpa using mul_neg_of_pos_of_neg hp (deriv_legHeight_neg (show t < 1 / 2 by linarith))
    · simpa using mul_pos hp (deriv_legHeight_pos (show 1 / 2 < t by linarith))
  have := IsWordIn.of_orientedCarrier (S := h.tangle.toTangleB) (d := 3 / 2) hW le_rfl le_rfl
    fun p v p0 p1 => ?_
  · rw [zero_add] at this
    have key : h.tangle.IsWordIn 0 h.tangle.width (3 / 2) (1 / 2 + 3 / 2) [] W := this
    norm_num at key ⊢
    exact key
  rw [(h.isGraphBraid_band e).orientedCarrier_tangle, mem_iUnion]
  constructor
  · rintro ⟨q, z, hz, k, hk, hq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
    obtain ⟨t, ht, et, hside⟩ := h.exists_leg (e q).1 (e q).2 (z := z + 1 / 2)
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hs := hsgn (e q).1 hside
    set μ := (1 - up (e q).1) * deriv legHeight t with hμ
    have hne : μ ≠ 0 := fun e0 => by simp [e0] at hs
    refine Or.inl ⟨(e q).1, t, ht, (if !(e q).2 then -k else k) / μ, ?_, ?_⟩
    · cases hb : (e q).2 <;> simp only [hb, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        if_true, if_false] at hs ⊢
      · exact div_pos_of_neg_of_neg (neg_lt_zero.2 hk) (by linarith)
      · exact div_pos hk hs
    · have e1 := drawnArc_leg (σ := σ) (up := up) (Q := Q) (e q).1
        (hside.imp (And.imp_right le_of_lt) (And.imp_right le_of_lt))
      have e2 := h.deriv_drawnArc_leg (e q).1 hside
      rw [et] at e1 e2
      show _ = (drawnArc σ up Q (e q).1 t, _ • deriv (drawnArc σ up Q (e q).1) t)
      rw [e1, e2, smul_smul, ← hμ, div_mul_cancel₀ _ hne, hd, Prod.mk.eta]
      simp only [Prod.mk_add_mk, add_zero]
      norm_num [add_assoc]
  · rintro (⟨a, t, ht, k, hk, hq⟩ | ⟨j, _⟩)
    swap
    · exact j.elim0
    obtain ⟨hq1, rfl⟩ := Prod.mk.inj hq
    have hq1' : p + (0, 0, 3 / 2) = drawnArc σ up Q a t := hq1
    have ez : pulledHeight (up a) t = p.2.2 + 1 / 2 := by
      have : p.2.2 + 3 / 2 = pulledHeight (up a) t + 1 := congrArg (fun q => q.2.2) hq1'
      linarith
    obtain ⟨b, hside⟩ : ∃ b : Bool, b = false ∧ t < 1 / 4 ∨ b = true ∧ 3 / 4 < t := by
      rcases h.half_le_pulledHeight_iff (a := a) (t := t) (by linarith) with ht' | ht'
      · exact ⟨false, Or.inl ⟨rfl, ht'⟩⟩
      · exact ⟨true, Or.inr ⟨rfl, ht'⟩⟩
    refine ⟨e.symm (a, b), p.2.2, ⟨p0, p1⟩,
      k * (if !b then -((1 - up a) * deriv legHeight t) else (1 - up a) * deriv legHeight t),
      mul_pos hk (hsgn a hside), ?_⟩
    have e1 := drawnArc_leg (σ := σ) (up := up) (Q := Q) a
      (hside.imp (And.imp_right le_of_lt) (And.imp_right le_of_lt))
    have e2 := h.deriv_drawnArc_leg a hside
    rw [ez] at e1 e2
    rw [e1] at hq1'
    simp only [Equiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · obtain ⟨x, y, z⟩ := p
      simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq] at hq1'
      show (x, y, z) = _
      rw [hq1'.1, hq1'.2.1]
    · show k • deriv (drawnArc σ up Q a) t = _
      rw [e2, smul_smul, deriv_comp_add_const]
      congr 1
      cases b <;> simp

/-- The legs, numbered from the left. -/
theorem legPlace_bijective : Function.Bijective (legPlace (m := m)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun e e' he => ?_, by simp [mul_comm]⟩
  obtain ⟨a, b⟩ := e
  obtain ⟨a', b'⟩ := e'
  simp only [legPlace, Fin.ext_iff] at he
  cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_false, if_true] at he <;>
    first | (obtain rfl : a = a' := Fin.ext (by omega); rfl) | omega

/-- The signs of pairs, by position. -/
theorem ofFn_even : ∀ m : ℕ,
    List.ofFn (fun p : Fin (2 * m) => decide ((p : ℕ) % 2 = 0)) = pairSigns m
  | 0 => rfl
  | m + 1 => by
    show List.ofFn (fun p : Fin (2 * m + 2) => decide ((p : ℕ) % 2 = 0)) = _
    rw [List.ofFn_succ, List.ofFn_succ]
    have h := ofFn_even m
    simp only [pairSigns] at h
    simp [pairSigns, List.replicate_succ, ← h, add_assoc]

/-- The slabs of a braid word are its crossings at positions over the signs below it. -/
theorem braidSlabs_eq_crossingSlabs {n : ℕ} :
    ∀ (u : BraidWord n) (col : Fin n → Bool) (M : List Bool),
      List.ofFn col = permuteBy (positions u) M →
      braidSlabs [] [] u col = crossingSlabs (positions u) M
  | [], _, _, _ => rfl
  | a :: u, col, M, h => by
    have hi := a.1.isLt
    set τ := Equiv.swap (BraidGroup.left a.1) (BraidGroup.right a.1) with hτ
    have hsplit : ∀ f : Fin n → Bool, List.ofFn f = ((List.finRange n).take a.1).map f ++
        f (BraidGroup.left a.1) :: f (BraidGroup.right a.1) ::
          ((List.finRange n).drop (a.1 + 2)).map f := fun f => by
      rw [List.ofFn_eq_map]
      conv_lhs => rw [← List.take_append_drop (a.1 : ℕ) (List.finRange n)]
      rw [List.map_append, List.drop_eq_getElem_cons (by simp; omega),
        List.drop_eq_getElem_cons (by simp; omega), List.map_cons, List.map_cons]
      simp [BraidGroup.left, BraidGroup.right]
    have hlen : ((List.finRange n).take a.1).length = a.1 := by simp; omega
    have htake : ∀ q ∈ (List.finRange n).take a.1, τ q = q := fun q hq => by
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hq
      simp at hj
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
        simp [Fin.ext_iff, BraidGroup.left, BraidGroup.right] <;> omega
    have hdrop : ∀ q ∈ (List.finRange n).drop (a.1 + 2), τ q = q := fun q hq => by
      obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.1 hq
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
        simp [Fin.ext_iff, BraidGroup.left, BraidGroup.right] <;> omega
    rw [positions_cons, permuteBy_append] at h
    have hcol : List.ofFn (col ∘ τ) = permuteBy (positions u) M := by
      have e : List.ofFn (col ∘ τ) = swapAt a.1 (List.ofFn col) := by
        have k := swapAt_append (((List.finRange n).take a.1).map col) (col (BraidGroup.left a.1))
          (col (BraidGroup.right a.1)) (((List.finRange n).drop (a.1 + 2)).map col)
        rw [List.length_map, hlen] at k
        rw [hsplit col, k, hsplit (col ∘ τ)]
        simp only [Function.comp, hτ, Equiv.swap_apply_left, Equiv.swap_apply_right]
        congr 1
        · exact List.map_congr_left fun q hq => congrArg col (htake q hq)
        · congr 2
          exact List.map_congr_left fun q hq => congrArg col (hdrop q hq)
      rw [e, h]
      have hinv : ∀ L : List Bool, swapAt a.1 (swapAt a.1 L) = L := fun L => by
        rcases Nat.lt_or_ge ((a.1 : ℕ) + 1) L.length with hL | hL
        · obtain ⟨l, s, t, r, rfl, hl⟩ := exists_eq_append_two hL
          rw [← hl, swapAt_append, swapAt_append]
        · rw [swapAt_of_le _ _ hL, swapAt_of_le _ _ hL]
      exact hinv _
    rw [braidSlabs, braidSlabs_eq_crossingSlabs u _ M hcol, positions_cons,
      crossingSlabs_append, ← hcol, hsplit (col ∘ τ)]
    refine congrArg (_ ++ ·) ?_
    show _ = [crossingSlab a.1 a.2 _]
    rw [crossingSlab_eq _ (by rw [List.length_map, hlen])]
    rw [List.map_congr_left (f := col ∘ τ) (g := col) fun q hq => congrArg col (htake q hq),
      List.map_congr_left (f := col ∘ τ) (g := col) fun q hq => congrArg col (hdrop q hq)]
    simp only [Function.comp, hτ, Equiv.swap_apply_left, Equiv.swap_apply_right, List.nil_append,
      List.append_nil]

theorem strictMono_stagger : StrictMono (stagger (m := m)) := fun a a' h => by
  have : (0 : ℝ) < m := by exact_mod_cast a.pos
  have hlt : ((a : ℕ) : ℝ) < (a' : ℕ) := by exact_mod_cast h
  simp only [stagger]
  gcongr

variable {w : BraidWord m}

/-- **The drawing with the band reads as the plat of the braid.** -/
theorem isMorseWord_plat (hw : BraidGroup.toPerm (BraidGroup.ofWord w) = 1)
    (h₀ : IsDrawing 0 (fun a => (1 - 0) * stagger a) (movingLegs w 0 0 0 0)) :
    h₀.tangle.IsMorseWord (cupSlabs m ++ crossingSlabs (capWord w) (pairSigns m)) := by
  set e : Fin (2 * m) ≃ Fin m × Bool := (Equiv.ofBijective legPlace legPlace_bijective).symm
    with he
  have hplace : ∀ p, legPlace (e p) = p := fun p =>
    (Equiv.ofBijective legPlace legPlace_bijective).apply_symm_apply p
  have hcol : (fun p => !(e p).2) = fun p : Fin (2 * m) => decide ((p : ℕ) % 2 = 0) :=
    funext fun p => by rw [← colour_legPlace, hplace]
  have hpure : Braid.BraidGroup.mk m (FreeGroup.mk w) ∈ Braid.PureBraidGroup m :=
    Braid.PureBraidGroup.mem_iff.2 (by
      rw [← Braid.toPerm_groupEquiv, groupEquiv_mk]
      exact hw)
  have hband : ((h₀.isGraphBraid_band e).tangle fun p => !(e p).2).IsMorseWord
      (crossingSlabs (capWord w) (pairSigns m)) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have : crossingSlabs (capWord w) (pairSigns 0) = [] := by
        rcases hc : capWord w with _ | ⟨c, l⟩
        · rfl
        · have := lt_of_mem_capWord (v := w) (c := c) (by simp [hc])
          omega
      rw [this]
      exact isMorseWord_nil_of_alone _ fun j hj => hj.elim (fun ⟨i, _⟩ => i.elim0)
        fun ⟨k, _⟩ => k.elim0
    have hc : capWord w = positions (bandWord w) := by rw [positions_bandWord]; rfl
    have key := isMorseWord_tangle_strands (show 1 ≤ 2 * m by omega) (bandWord w)
      (h₀.isGraphBraid_band e) (fun p => !(e p).2) [] [] id (a := 1 / 4) (ε := 1 / 2) (c := 0)
      (δ := 1 / 4) (by norm_num) (by norm_num) le_rfl (by norm_num) (fun p z => ?_)
      (fun _ _ => ⟨List.Pairwise.nil, fun _ hi => absurd hi List.not_mem_nil⟩)
      (fun _ _ => ⟨List.Pairwise.nil, fun _ hi => absurd hi List.not_mem_nil⟩)
      fun i => Or.inr (Or.inr ⟨i, rfl⟩)
    · rw [List.map_nil, Function.comp_id, hcol, braidSlabs_eq_crossingSlabs _ _ (pairSigns m)
        (by rw [ofFn_even, ← hc, permuteBy_capWord hpure (length_pairSigns m)]), ← hc] at key
      rw [hcol]
      exact key
    · have hQ : ∀ f : Fin m × Bool, movingLegs w 0 0 0 0 f (z + 1 / 2) =
          (1 / 4 + bandX w f (bandDepth w 0 (z + 1 / 2)) / 2,
            bandY w f (bandDepth w 0 (z + 1 / 2)) / 2) := fun f => by
        obtain ⟨a, _ | _⟩ := f <;> simp [movingLegs]
      show movingLegs w 0 0 0 0 (e p) (z + 1 / 2) = _
      rw [hQ, bandX, bandY, hplace]
      simp [bandDepth]
      ring_nf
      simp
  exact IsWordIn.append (by norm_num) (show (3 / 2 : ℝ) ≤ 2 by norm_num)
    (h₀.isWordIn_cups fun a a' h => by simpa using strictMono_stagger h)
    (h₀.isWordIn_band e hband)

/-- **A tangle isotopic to the drawing with the band presents the class of the plat.** -/
theorem isPlatClass_of_freeEndIsotopic (hw : BraidGroup.toPerm (BraidGroup.ofWord w) = 1)
    (h₀ : IsDrawing 0 (fun a => (1 - 0) * stagger a) (movingLegs w 0 0 0 0))
    {S : FramedTangleB (m + 0) 0} (hS : HasStandardEnds S)
    (hiso : h₀.tangle.FreeEndIsotopic S) {x : CobordismClass m 0} (hx : IsPresentedClass S x) :
    IsPlatClass (g := m) (f := 0) Fin.elim0
      (gatherLegs m ++ positions w ++ undoCrossings (gatherLegs m)) x := by
  have hp := isPath_capWord (v := w) (Braid.PureBraidGroup.mem_iff.2 (by
    rw [← Braid.toPerm_groupEquiv, groupEquiv_mk]
    exact hw))
  have hc : (FramedHom.stacking.wordClass _ hp).IsClassOf h₀.tangle :=
    FramedHom.stacking.isClassOf_wordClass_of_botWord_eq _ _ h₀.isBlackboard_tangle
      h₀.hasVerticalEnds (isMorseWord_plat hw h₀) hp h₀.botWord_eq_nil
  have hW : IsWordOfClass 0 [] (pairSigns m) _ x :=
    ⟨hp, S, hS, hc.of_freeEndIsotopic hiso, hx⟩
  obtain ⟨t, ht⟩ := exists_boundarySigns_eq (pairSigns m)
  obtain ⟨b, hb⟩ := exists_boundarySigns_eq []
  rw [IsPlatClass, ← capWord, platSlabs_zero]
  exact hW.presentsWord t b ht hb

end FiniteTypeFoundations.LineCap

end
