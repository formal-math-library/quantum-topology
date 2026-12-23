/-
A band with a coupon in a piece of the diagram.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.CrossingBand
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.PieceStretch

/-!
# Bands in pieces

A band with a coupon strictly inside a slab, with legs followed inside the slab, shows in a piece
of the slab as a band with the same colours, letters and coupon on the stretched heights.

## Main results

* `FurtherProofs.Orbifold.exists_stretchList`: stretched branches of a list.
* `FurtherProofs.Orbifold.exists_pieceBand`: the band of the piece.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram
open FieldTheoryResults.Orbifold
open DefectTQFT.FrobeniusNetwork
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

/-- A smooth function with positive derivative carries intervals to intervals. -/
theorem image_Icc_of_deriv_pos {f : ℝ → ℝ} (hf : Differentiable ℝ f) {x y : ℝ} (hxy : x ≤ y)
    (hd : ∀ s ∈ Icc x y, 0 < deriv f s) : f '' Icc x y = Icc (f x) (f y) := by
  have hm : MonotoneOn f (Icc x y) :=
    (strictMonoOn_of_deriv_pos (convex_Icc _ _) hf.continuous.continuousOn
      fun s hs => hd s (interior_subset hs)).monotoneOn
  exact Subset.antisymm hm.image_Icc_subset (intermediate_value_Icc hxy hf.continuous.continuousOn)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y A B : Boundary V} {T : Diagram X Y} {E : Diagram A B} {a b p q : ℝ}

/-- **Stretched branches of a list**: with the letters and the order of the list. -/
theorem exists_stretchList (hab : a < b) {l : List (Branch E)}
    (hl : ∀ β ∈ l, ∃ β' : Branch T, IsStretch a b β β') :
    ∃ l' : List (Branch T), l'.map Branch.letter = l.map Branch.letter ∧
      (∀ β' ∈ l', ∃ β ∈ l, IsStretch a b β β') ∧ (∀ β ∈ l, ∃ β' ∈ l', IsStretch a b β β') ∧
      (l.Pairwise (Branch.LeftOn (Icc p q)) →
        l'.Pairwise (Branch.LeftOn (Icc (stretchLevel a b p) (stretchLevel a b q)))) := by
  induction l with
  | nil => exact ⟨[], rfl, by simp, by simp, fun _ => List.Pairwise.nil⟩
  | cons x l ih =>
    obtain ⟨x', hx⟩ := hl x List.mem_cons_self
    obtain ⟨l', e, h₁, h₂, h₃⟩ := ih fun β hβ => hl β (List.mem_cons_of_mem _ hβ)
    refine ⟨x' :: l', by simp [e, hx.letter], fun β' hβ' => ?_, fun β hβ => ?_, fun hp' => ?_⟩
    · rcases List.mem_cons.1 hβ' with rfl | h
      · exact ⟨x, List.mem_cons_self, hx⟩
      · obtain ⟨β, hβ, hs⟩ := h₁ β' h
        exact ⟨β, List.mem_cons_of_mem _ hβ, hs⟩
    · rcases List.mem_cons.1 hβ with rfl | h
      · exact ⟨x', List.mem_cons_self, hx⟩
      · obtain ⟨β', hβ', hs⟩ := h₂ β h
        exact ⟨β', List.mem_cons_of_mem _ hβ', hs⟩
    · rw [List.pairwise_cons] at hp' ⊢
      refine ⟨fun β' hβ' => ?_, h₃ hp'.2⟩
      obtain ⟨β, hβ, hs⟩ := h₁ β' hβ'
      exact hx.leftOn hab hs (hp'.1 β hβ) fun z _ => (stretchLevel_mem_Icc hab).1

/-- A bent leg is horizontal at its turn. -/
theorem deriv_height_turn {D : Diagram A B} {lo up : ℝ} {bent : Bool × Bool → Bool}
    (S : CrossingBand D lo up bent) {k : Bool × Bool} (hk : bent k = true) :
    (deriv (D.strand (S.ribbon k)) (S.turn k)).2.2 = 0 := by
  set f := fun s => (deriv (D.strand (S.ribbon k)) s).2.2
  have hc : Continuous f := ((D.strand_contDiff _).continuous_deriv (by simp)).snd.snd
  have hnonneg : ∀ {x y : ℝ}, x < y → (∀ s ∈ Ioo x y, 0 < f s) → ∀ s ∈ Icc x y, 0 ≤ f s :=
    fun hxy h s hs => closure_minimal (fun u hu => (h u hu).le) (isClosed_le continuous_const hc)
      (by rwa [closure_Ioo hxy.ne])
  have hnonpos : ∀ {x y : ℝ}, x < y → (∀ s ∈ Ioo x y, f s < 0) → ∀ s ∈ Icc x y, f s ≤ 0 :=
    fun hxy h s hs => closure_minimal (fun u hu => (h u hu).le) (isClosed_le hc continuous_const)
      (by rwa [closure_Ioo hxy.ne])
  have h0 := S.start_mem k
  have ht := S.turn_level k hk
  have ho := S.reach_out k
  have hm := S.turn_mem k hk
  have hri := S.rises k hk
  have hfa := S.falls k hk
  have hlu := S.lo_lt_below
  have hlu' := S.above_lt_up
  have hlu'' := S.below_lt_above
  obtain ⟨t, d⟩ := k
  cases t <;> simp [hk, level, legSpan] at h0 ht ho hm hri hfa
  · have h₁ : S.turn (false, d) < 1 := hm.2.lt_of_ne fun e => by rw [e] at ht; linarith [ht.2]
    have h₂ : S.reach (false, d) < S.turn (false, d) :=
      hm.1.lt_of_ne fun e => by rw [e] at ho; linarith [ht.2]
    exact le_antisymm
      (hnonpos h₂ (fun s hs => hfa s hs.1.le (hs.2.le.trans h₁.le) fun h => absurd h hs.2.not_ge)
        _ (right_mem_Icc.2 h₂.le))
      (hnonneg h₁ (fun s hs => hri s hs.1.le hs.2.le hs.1.ne') _ (left_mem_Icc.2 h₁.le))
  · have h₁ : 0 < S.turn (true, d) := hm.1.lt_of_ne fun e => by rw [← e] at ht; linarith [ht.1]
    have h₂ : S.turn (true, d) < S.reach (true, d) :=
      hm.2.lt_of_ne fun e => by rw [← e] at ho; linarith [ht.1]
    exact le_antisymm
      (hnonpos h₂ (fun s hs => hfa s (h₁.le.trans hs.1.le) hs.2.le fun _ => hs.1) _
        (left_mem_Icc.2 h₂.le))
      (hnonneg h₁ (fun s hs => hri s hs.1.le hs.2.le hs.2.ne) _ (right_mem_Icc.2 h₁.le))

/-- **A band in a piece.** -/
theorem exists_pieceBand (h : IsPiece T E a b) (hann : ∀ r, T.graph.annular r = false)
    (hdir : ∀ r, T.graph.dir r = true) {bent : Bool × Bool → Bool} (S : CrossingBand E p q bent)
    (hp : a < p) (hq : q < b)
    (hin : ∀ k, ∀ s ∈ legSpan k (S.reach k), (E.strand (S.ribbon k) s).2.2 ∈ Icc a b)
    (hrect : ∃ l r lo hi : ℝ, l < r ∧ lo < hi ∧
      ∀ x ∈ unitSquare, E.plaque S.coupon x = (1 / 2, l + (r - l) * x.1, lo + (hi - lo) * x.2)) :
    ∃ S' : CrossingBand T (stretchLevel a b p) (stretchLevel a b q) bent,
      S'.below = stretchLevel a b S.below ∧ S'.above = stretchLevel a b S.above ∧
      (∀ k, S'.colour k = S.colour k) ∧ S'.leftWord = S.leftWord ∧ S'.rightWord = S.rightWord ∧
      Arrow.mk (T.colouring.coupon S'.coupon) = Arrow.mk (E.colouring.coupon S.coupon) := by
  have hlu := S.lo_lt_up
  have hab : a < b := hp.trans (hlu.trans hq)
  have hst := stretchLevel_strictMono hab
  -- the coupon of the piece
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by constructor <;> simp
  have hcin : ∀ x ∈ unitSquare, (E.plaque S.coupon x).2.2 ∈ Ioo a b := fun x hx =>
    ⟨hp.trans (S.lo_lt_below.trans (S.plaque_mem x hx).1),
      ((S.plaque_mem x hx).2.trans S.above_lt_up).trans hq⟩
  obtain ⟨c, hcp, hcol⟩ := h.exists_of_coupon S.coupon h00 (Ioo_subset_Icc_self (hcin _ h00))
  obtain ⟨l, r, lo, hi, hlr, hlh, hup⟩ := hrect
  have hup' : ∀ x ∈ unitSquare, T.plaque c x = (1 / 2, l + (r - l) * x.1,
      stretchLevel a b lo + (stretchLevel a b hi - stretchLevel a b lo) * x.2) := by
    intro x hx
    rw [hcp x hx, hup x hx, scaleHeight]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show (lo + (hi - lo) * x.2 - a) / (b - a) = _
    simp only [stretchLevel]
    ring
  have hlegs := fun t => h.legs_coupon hab hdir (fun r e t hm => S.legs_out hm) hcin hcp hlh
    (hst hlh) hup hup' t
  -- the legs
  have hspan : ∀ k, (if k.1 then 0 else S.reach k) ≤ (if k.1 then S.reach k else (1 : ℝ)) :=
    fun k => by
    obtain ⟨h₀, h₁⟩ := S.reach_mem k
    cases k.1 <;> simpa
  have hspan01 : ∀ k, legSpan k (S.reach k) ⊆ Icc (0 : ℝ) 1 := fun k => by
    obtain ⟨h₀, h₁⟩ := S.reach_mem k
    obtain ⟨_ | _, d⟩ := k <;> simp [legSpan]
    exacts [Icc_subset_Icc h₀ le_rfl, Icc_subset_Icc le_rfl h₁]
  choose ρ τ hτ hcolour hpt using fun k =>
    h.exists_arc hann (S.ribbon k) (hspan k) (hspan01 k) (hin k)
  have hτm : ∀ k, ∀ s ∈ legSpan k (S.reach k), τ k s ∈ Icc (0 : ℝ) 1 := fun k s hs =>
    (hpt k s hs).1
  have hpos : ∀ k, ∀ s ∈ legSpan k (S.reach k), 0 < deriv (τ k) s := fun k s hs => by
    simpa [hdir, S.dir_eq, outward] using (hpt k s hs).2.2.2
  have hpoint : ∀ k, ∀ s ∈ legSpan k (S.reach k),
      T.strand (ρ k) (τ k s) = scaleHeight a b (E.strand (S.ribbon k) s) := fun k s hs =>
    (hpt k s hs).2.1
  have hheight : ∀ k, ∀ s ∈ legSpan k (S.reach k),
      (T.strand (ρ k) (τ k s)).2.2 = stretchLevel a b (E.strand (S.ribbon k) s).2.2 ∧
        (T.strand (ρ k) (τ k s)).2.1 = (E.strand (S.ribbon k) s).2.1 := fun k s hs => by
    rw [hpoint k s hs]
    exact ⟨rfl, rfl⟩
  have hvel : ∀ k, ∀ s ∈ legSpan k (S.reach k),
      deriv (τ k) s * (deriv (T.strand (ρ k)) (τ k s)).2.2 =
        (b - a)⁻¹ * (deriv (E.strand (S.ribbon k)) s).2.2 := fun k s hs => by
    simpa [slabDeriv_apply] using
      congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) (hpt k s hs).2.2.1
  -- the ends at the coupon
  have hnz : ∀ (k : Bool × Bool), level (!k.1) ∈ legSpan k (S.reach k) := fun k =>
    level_mem_legSpan k (S.reach_mem k)
  have hend : ∀ t d, (T.graph.legs c t)[if d then 1 else 0]? = some (ρ (t, d), !t) ∧
      τ (t, d) (level (!t)) = level (!t) := by
    intro t d
    obtain ⟨hF, he⟩ := hlegs t
    rw [S.legs_eq] at hF
    obtain ⟨x₀, l₀, hx₀, hF₀, e₀⟩ := List.forall₂_cons_right_iff.1 hF
    obtain ⟨x₁, l₁, hx₁, hF₁, e₁⟩ := List.forall₂_cons_right_iff.1 hF₀
    obtain rfl := List.forall₂_nil_right_iff.1 hF₁
    subst e₁
    rw [e₀] at he ⊢
    have key : ∀ x : Fin T.graph.ribbons × Bool, x.2 = !t →
        T.strand x.1 (level x.2) = scaleHeight a b (E.strand (S.ribbon (t, d)) (level (!t))) →
          x = (ρ (t, d), !t) ∧ τ (t, d) (level (!t)) = level (!t) := by
      rintro ⟨x, e⟩ he hx
      obtain rfl : e = !t := he
      obtain ⟨rfl, e' | ⟨e', -⟩⟩ := T.strand_injective x (ρ (t, d)) _ _ (level_mem_Icc _)
        (hτm _ _ (hnz (t, d))) (hx.trans (hpoint (t, d) _ (hnz (t, d))).symm)
      · exact ⟨rfl, e'.symm⟩
      · simp [hann] at e'
    cases d
    · obtain ⟨ex, eτ⟩ := key x₀ (he x₀ (by simp)) hx₀.1
      exact ⟨by simp [ex], eτ⟩
    · obtain ⟨ex, eτ⟩ := key x₁ (he x₁ (by simp)) hx₁.1
      exact ⟨by simp [ex], eτ⟩
  have hlegs_eq : ∀ t, T.graph.legs c t = [(ρ (t, false), !t), (ρ (t, true), !t)] := fun t => by
    have hlen := (hlegs t).1.length_eq
    rw [S.legs_eq] at hlen
    obtain ⟨x, y, e⟩ := List.length_eq_two.1 hlen
    have h₀ := (hend t false).1
    have h₁ := (hend t true).1
    rw [e] at h₀ h₁ ⊢
    simp at h₀ h₁
    rw [h₀, h₁]
  -- stretches of the legs
  have himg : ∀ k, ∀ s ∈ legSpan k (S.reach k), τ k '' legSpan k s = legSpan k (τ k s) := by
    intro k s hs
    have hsub := legSpan_subset hs
    have h₁ := (hend k.1 k.2).2
    obtain ⟨t, d⟩ := k
    cases t <;> simp [legSpan, level] at hs hsub h₁ ⊢
    · rw [image_Icc_of_deriv_pos ((hτ _).differentiable (by simp)) hs.2 fun u hu =>
        hpos (false, d) u (hsub hu), h₁]
    · rw [image_Icc_of_deriv_pos ((hτ _).differentiable (by simp)) hs.1 fun u hu =>
        hpos (true, d) u (hsub hu), h₁]
  have hback : ∀ k, ∀ u ∈ legSpan k (τ k (S.reach k)),
      ∃ s ∈ legSpan k (S.reach k), τ k s = u := fun k u hu => by
    rw [← himg k _ (self_mem_legSpan k (S.reach_mem k))] at hu
    exact hu
  have hsub : ∀ k, ∀ s ∈ legSpan k (S.reach k), ∀ u ∈ legSpan k s,
      τ k u ∈ legSpan k (τ k s) := fun k s hs u hu => himg k s hs ▸ mem_image_of_mem _ hu
  have hinj : ∀ k, InjOn (τ k) (legSpan k (S.reach k)) := fun k =>
    (strictMonoOn_of_deriv_pos (convex_Icc _ _) (hτ k).continuous.continuousOn
      fun s hs => hpos k s (interior_subset hs)).injOn
  -- the spectators
  have hx : ∀ β ∈ S.left ++ S.right, ∃ β' : Branch T, IsStretch a b β β' := fun β hβ =>
    h.exists_stretch hab hann β ((S.through β hβ).1.trans (hlu.trans hq))
      (hp.trans (hlu.trans (S.through β hβ).2))
  obtain ⟨lt, elt, hlt₁, hlt₂, hlt₃⟩ := exists_stretchList hab
    (fun β hβ => hx β (List.mem_append_left S.right hβ))
  obtain ⟨rt, ert, hrt₁, hrt₂, hrt₃⟩ := exists_stretchList hab
    (fun β hβ => hx β (List.mem_append_right S.left hβ))
  have hsrc : ∀ γ ∈ lt ++ rt, ∃ β ∈ S.left ++ S.right, IsStretch a b β γ := fun γ hγ => by
    rcases List.mem_append.1 hγ with hγ | hγ
    · obtain ⟨β, hβ, hs⟩ := hlt₁ γ hγ
      exact ⟨β, List.mem_append_left _ hβ, hs⟩
    · obtain ⟨β, hβ, hs⟩ := hrt₁ γ hγ
      exact ⟨β, List.mem_append_right _ hβ, hs⟩
  have hmem : ∀ {x : ℝ}, stretchLevel a b x ∈ Icc (stretchLevel a b p) (stretchLevel a b q) →
      x ∈ Icc p q := fun hx => (stretchLevel_mem_Icc hab).1 hx
  refine ⟨{
      ribbon := ρ
      reach := fun k => τ k (S.reach k)
      turn := fun k => τ k (S.turn k)
      below := stretchLevel a b S.below
      above := stretchLevel a b S.above
      lo_lt_below := hst S.lo_lt_below
      below_lt_above := hst S.below_lt_above
      above_lt_up := hst S.above_lt_up
      reach_mem := fun k => hτm k _ (self_mem_legSpan k (S.reach_mem k))
      start_mem := fun k => ?_
      reach_out := fun k => ?_
      straight := fun k hk u hu => ?_
      turn_mem := fun k hk =>
        hsub k _ (self_mem_legSpan k (S.reach_mem k)) _ (S.turn_mem k hk)
      turn_level := fun k hk => ?_
      rises := fun k hk u hu hne => ?_
      falls := fun k hk u hu hn => ?_
      turn_second := fun k hk h2 => ?_
      across := fun k k' hk hk' u hu u' hu' hm e => ?_
      farther := fun k hk u hu hn k' hk' u' hu' hm e => ?_
      left := lt
      right := rt
      through := fun γ hγ => ?_
      ordered := ?_
      covered := fun ρ' u hu hm => ?_
      left_lt := fun γ hγ k t ht hm u hu e => ?_
      lt_right := fun γ hγ k t ht hm u hu e => ?_
      coupon := c
      legs_eq := hlegs_eq
      dir_eq := fun k => hdir _
      plaque_mem := fun x hx => ?_
      only := fun c' x hx hm => ?_ }, rfl, rfl, hcolour, ?_, ?_, hcol⟩
  · rw [← (hend k.1 k.2).2, (hheight k _ (hnz k)).1]
    exact ⟨hst (S.start_mem k).1, hst (S.start_mem k).2⟩
  · have ho := S.reach_out k
    rw [(hheight k _ (self_mem_legSpan k (S.reach_mem k))).1]
    split_ifs at ho ⊢ <;> exact hst ho
  · obtain ⟨s, hs, rfl⟩ := hback k u hu
    exact (pos_iff_pos_of_mul_pos (hvel k s hs ▸
      mul_pos (inv_pos.2 (sub_pos.2 hab)) (S.straight k hk s hs))).1 (hpos k s hs)
  · rw [(hheight k _ (S.turn_mem k hk)).1]
    have ht := S.turn_level k hk
    split_ifs at ht ⊢ <;> exact ⟨hst ht.1, hst ht.2⟩
  · have htm := S.turn_mem k hk
    obtain ⟨s, hs, rfl⟩ : u ∈ τ k '' legSpan k (S.turn k) := (himg k _ htm).symm ▸ hu
    have hs' := legSpan_subset htm hs
    exact (pos_iff_pos_of_mul_pos (hvel k s hs' ▸ mul_pos (inv_pos.2 (sub_pos.2 hab))
      (S.rises k hk s hs fun e => hne (e ▸ rfl)))).1 (hpos k s hs')
  · obtain ⟨s, hs, rfl⟩ := hback k u hu
    have hneg := S.falls k hk s hs fun hc => hn (hsub k _ (S.turn_mem k hk) s hc)
    have := hvel k s hs
    have := hpos k s hs
    have := inv_pos.2 (sub_pos.2 hab)
    by_contra hle
    nlinarith [mul_nonneg this.le (not_lt.1 hle)]
  · -- the heights agree along the leg
    have htm := S.turn_mem k hk
    have hlt' : (if k.1 then 0 else S.reach k) < (if k.1 then S.reach k else (1 : ℝ)) := by
      obtain ⟨h₀, h₁⟩ := S.reach_mem k
      have hne := S.reach_ne_level k
      obtain ⟨_ | _, d⟩ := k <;> simp [level] at hne ⊢
      exacts [lt_of_le_of_ne h₁ hne, lt_of_le_of_ne h₀ (Ne.symm hne)]
    set f := fun u => (T.strand (ρ k) u).2.2 with hf₀
    set g := fun s => (E.strand (S.ribbon k) s).2.2 with hg₀
    have hf : ContDiff ℝ ∞ f := (T.strand_contDiff _).snd.snd
    have hg : ContDiff ℝ ∞ g := (E.strand_contDiff _).snd.snd
    have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
    have hτ' : ContDiff ℝ ∞ (deriv (τ k)) := (contDiff_infty_iff_deriv.1 (hτ k)).2
    set F := fun s => a + (b - a) * f (τ k s) with hF₀
    have hF : ContDiff ℝ ∞ F := contDiff_const.add (contDiff_const.mul (hf.comp (hτ k)))
    have heq : EqOn g F (legSpan k (S.reach k)) := fun s hs => by
      show g s = a + (b - a) * (T.strand (ρ k) (τ k s)).2.2
      rw [(hheight k s hs).1, stretchLevel, mul_div_cancel₀ _ (sub_pos.2 hab).ne', add_sub_cancel]
    have hU : UniqueDiffOn ℝ (legSpan k (S.reach k)) := uniqueDiffOn_Icc hlt'
    have hd2 : iteratedDeriv 2 g (S.turn k) = iteratedDeriv 2 F (S.turn k) := by
      rw [← iteratedDerivWithin_eq_iteratedDeriv hU
          (hg.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt htm,
        ← iteratedDerivWithin_eq_iteratedDeriv hU
          (hF.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt htm]
      exact iteratedDerivWithin_congr heq htm
    have hdF : deriv F = fun s => (b - a) * (deriv f (τ k s) * deriv (τ k) s) := funext fun s =>
      (((hf.differentiable (by simp) (τ k s)).hasDerivAt.comp s
        ((hτ k).differentiable (by simp) s).hasDerivAt).const_mul (b - a)).const_add a |>.deriv
    have hg0 : deriv g (S.turn k) = 0 :=
      (TangleB.Curve.deriv_snd_snd ((E.strand_contDiff _).differentiable (by simp) _)).symm.trans
        (deriv_height_turn S hk)
    have hf0 : deriv f (τ k (S.turn k)) = 0 := by
      have hv := hvel k _ htm
      rw [TangleB.Curve.deriv_snd_snd ((E.strand_contDiff _).differentiable (by simp) _),
        show deriv g (S.turn k) = 0 from hg0, mul_zero,
        TangleB.Curve.deriv_snd_snd ((T.strand_contDiff _).differentiable (by simp) _)] at hv
      exact (mul_eq_zero.1 hv).resolve_left (hpos k _ htm).ne'
    refine S.turn_second k hk (show iteratedDeriv 2 g (S.turn k) = 0 from ?_)
    rw [hd2, iteratedDeriv_succ, iteratedDeriv_one, hdF]
    have h2' : deriv (deriv f) (τ k (S.turn k)) = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
      exact h2
    have hd := (((hf'.differentiable (by simp) (τ k (S.turn k))).hasDerivAt.comp (S.turn k)
      ((hτ k).differentiable (by simp) (S.turn k)).hasDerivAt).mul
        (hτ'.differentiable (by simp) (S.turn k)).hasDerivAt).const_mul (b - a)
    refine hd.deriv.trans ?_
    simp [h2', hf0]
  · obtain ⟨s, hs, rfl⟩ := hback k u hu
    obtain ⟨s', hs', rfl⟩ := hback k' u' hu'
    rw [(hheight k s hs).1] at hm e
    rw [(hheight k' s' hs').1] at e
    rw [(hheight k s hs).2, (hheight k' s' hs').2]
    exact S.across k k' hk hk' s hs s' hs' (hmem hm) (hst.injective e)
  · obtain ⟨s, hs, rfl⟩ := hback k u hu
    have hsn : s ∉ legSpan k (S.turn k) := fun hc => hn (hsub k _ (S.turn_mem k hk) s hc)
    obtain ⟨s', hs', hs'', rfl⟩ : ∃ s' ∈ legSpan k' (S.reach k'),
        s' ∈ legSpan k' (if k' = k then S.turn k else S.reach k') ∧ τ k' s' = u' := by
      split_ifs at hu' with he
      · subst he
        obtain ⟨w, hw, rfl⟩ : u' ∈ τ k' '' legSpan k' (S.turn k') :=
          (himg k' _ (S.turn_mem k' hk)).symm ▸ hu'
        exact ⟨w, legSpan_subset (S.turn_mem k' hk) hw, by rwa [if_pos rfl], rfl⟩
      · obtain ⟨w, hw, rfl⟩ := hback k' u' hu'
        exact ⟨w, hw, by rwa [if_neg he], rfl⟩
    rw [(hheight k s hs).1] at hm e
    rw [(hheight k' s' hs').1] at e
    rw [(hheight k s hs).2, (hheight k' s' hs').2]
    exact S.farther k hk s hs hsn k' hk' s' hs'' (hmem hm) (hst.injective e)
  · obtain ⟨β, hβ, hs⟩ := hsrc γ hγ
    rw [hs.bottom, hs.top]
    exact ⟨hst (max_lt hp (S.through β hβ).1), hst (lt_min hq (S.through β hβ).2)⟩
  · have hp' := List.pairwise_append.1 S.ordered
    refine List.pairwise_append.2 ⟨?_, ?_, fun γ hγ γ' hγ' => ?_⟩
    · exact hlt₃ hp'.1
    · exact hrt₃ hp'.2.1
    · obtain ⟨β, hβ, hs⟩ := hlt₁ γ hγ
      obtain ⟨β', hβ', hs'⟩ := hrt₁ γ' hγ'
      exact hs.leftOn hab hs' (hp'.2.2 β hβ β' hβ') fun _ _ => hmem
  · obtain ⟨r', s, hs, hsab, e, -⟩ := h.exists_point ρ' hu
    have hm' : (E.strand r' s).2.2 ∈ Icc p q := by
      rw [e] at hm
      exact hmem hm
    rcases S.covered r' s hs hm' with ⟨β, hβ, rfl, hmems⟩ | ⟨k, rfl, hks⟩
    · obtain ⟨γ, hγ, hst'⟩ : ∃ γ ∈ lt ++ rt, IsStretch a b β γ := by
        rcases List.mem_append.1 hβ with hβ | hβ
        · obtain ⟨γ, hγ, hs⟩ := hlt₂ β hβ
          exact ⟨γ, List.mem_append_left _ hγ, hs⟩
        · obtain ⟨γ, hγ, hs⟩ := hrt₂ β hβ
          exact ⟨γ, List.mem_append_right _ hγ, hs⟩
      obtain ⟨τ', -, hτ'⟩ := hst'.exists_reparam
      obtain ⟨hτm', eτ⟩ := hτ' s hmems hsab
      obtain ⟨hr, hu' | ⟨hann', -⟩⟩ := T.strand_injective γ.ribbon ρ' _ _ (γ.subset hτm') hu
        (eτ.trans e.symm)
      · exact Or.inl ⟨γ, hγ, hr, hu' ▸ hτm'⟩
      · simp [hann] at hann'
    · obtain ⟨hr, hu' | ⟨hann', -⟩⟩ := T.strand_injective (ρ k) ρ' _ _ (hτm k s hks) hu
        ((hpoint k s hks).trans e.symm)
      · exact Or.inr ⟨k, hr, hu' ▸ hsub k _ (self_mem_legSpan k (S.reach_mem k)) s hks⟩
      · simp [hann] at hann'
  · obtain ⟨β, hβ, hs⟩ := hlt₁ γ hγ
    obtain ⟨s, hs', hsab, eh, ey, -⟩ := hs.height_eq ht
    obtain ⟨w, hw, rfl⟩ := hback k u hu
    rw [eh] at hm e
    rw [(hheight k w hw).1] at e
    rw [(hheight k w hw).2, ey]
    exact S.left_lt β hβ k s hs' (hmem hm) w hw (hst.injective e)
  · obtain ⟨β, hβ, hs⟩ := hrt₁ γ hγ
    obtain ⟨s, hs', hsab, eh, ey, -⟩ := hs.height_eq ht
    obtain ⟨w, hw, rfl⟩ := hback k u hu
    rw [eh] at hm e
    rw [(hheight k w hw).1] at e
    rw [(hheight k w hw).2, ey]
    exact S.lt_right β hβ k s hs' (hmem hm) w hw (hst.injective e)
  · rw [hcp x hx]
    exact ⟨hst (S.plaque_mem x hx).1, hst (S.plaque_mem x hx).2⟩
  · obtain ⟨c₁, -, hp₁, -⟩ := h.exists_coupon c'
    rw [hp₁ x hx] at hm
    obtain rfl := S.only c₁ x hx (hmem hm)
    exact (T.plaque_injective c' c _ _ h00 h00 ((hp₁ _ h00).trans (hcp _ h00).symm)).1
  · exact elt
  · exact ert

end FurtherProofs.Orbifold

end
