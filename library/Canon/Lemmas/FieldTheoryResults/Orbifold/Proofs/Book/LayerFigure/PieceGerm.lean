/-
The germs of a diagram in one of its pieces.
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.GermPatterns
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.PieceStretch

/-!
# Germs in a piece

A germ of a diagram in a band within the slab of a piece is a germ of the piece in the stretched
band, branch by branch.  Its rows, turns and crossings are those of the diagram.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.IsStretchGerm`: a germ of a piece over one of the diagram.

## Main results

* `DefectTQFT.FrobeniusNetwork.IsPiece.exists_stretchGerm`: it exists.
* `DefectTQFT.FrobeniusNetwork.IsStretchGerm.isRow`, `joins`, `crossOnce`: its events.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram
open scoped ContDiff Topology

universe z v u

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y A B : Boundary C} {T : Diagram X Y} {E : Diagram A B} {a b p q z₁ z₂ : ℝ} {ι : Type z}

/-- Where a stretched height is between stretched heights. -/
theorem mem_of_stretchLevel_mem (hab : a < b) {z : ℝ}
    (h : stretchLevel a b z ∈ Icc (stretchLevel a b p) (stretchLevel a b q)) : z ∈ Icc p q :=
  (stretchLevel_mem_Icc hab).1 h

/-- The plaques of a piece avoid the stretched heights that the diagram's avoid. -/
theorem IsPiece.plaque_notMem (h : IsPiece T E a b) (hab : a < b)
    (hc : ∀ c, ∀ x ∈ unitSquare, (E.plaque c x).2.2 ∉ Icc z₁ z₂) (c : Fin T.graph.coupons)
    {x : ℝ × ℝ} (hx : x ∈ unitSquare) :
    (T.plaque c x).2.2 ∉ Icc (stretchLevel a b z₁) (stretchLevel a b z₂) := fun hm => by
  obtain ⟨c', -, e, -⟩ := h.exists_coupon c
  rw [e x hx] at hm
  exact hc c' x hx (mem_of_stretchLevel_mem hab hm)

/-- **The germ `G'` of the piece is the germ `G`, stretched.** -/
structure IsStretchGerm (G : Germ E p q ι)
    (G' : Germ T (stretchLevel a b p) (stretchLevel a b q) ι) : Prop where
  branch : ∀ i, IsStretch a b (G.branch i) (G'.branch i)
  left : G'.leftWord = G.leftWord
  right : G'.rightWord = G.rightWord

/-- **A germ between the heights has a stretched germ in the piece.**  Its spectators stay
spectators when the band is strictly inside. -/
theorem IsPiece.exists_stretchGerm (h : IsPiece T E a b) (hab : a < b)
    (hann : ∀ r, T.graph.annular r = false) (G : Germ E p q ι) (hp : a ≤ p) (hpq : p < q)
    (hq : q ≤ b) (hmeet : ∀ i, (G.branch i).bottom < b ∧ a < (G.branch i).top)
    (hspec : G.left ++ G.right = [] ∨ a < p ∧ q < b) :
    ∃ G' : Germ T (stretchLevel a b p) (stretchLevel a b q) ι, IsStretchGerm G G' := by
  choose β' hβ' using fun i => h.exists_stretch hab hann _ (hmeet i).1 (hmeet i).2
  have hS : ∀ z ∈ Icc a b, stretchLevel a b z ∈
      Icc (stretchLevel a b p) (stretchLevel a b q) → z ∈ Icc p q :=
    fun z _ => mem_of_stretchLevel_mem hab
  have hx : ∀ β ∈ G.left ++ G.right, ∃ β' : Branch T, IsStretch a b β β' := fun β hβ =>
    h.exists_stretch hab hann β ((G.through β hβ).1.trans_le (hpq.le.trans hq))
      ((hp.trans hpq.le).trans_lt (G.through β hβ).2)
  have hlist : ∀ l : List (Branch E), (∀ β ∈ l, ∃ β', IsStretch (T := T) a b β β') →
      ∃ l', List.Forall₂ (IsStretch a b) l l' := fun l => by
    induction l with
    | nil => exact fun _ => ⟨[], List.Forall₂.nil⟩
    | cons x l ih =>
      intro hl
      obtain ⟨x', hx'⟩ := hl x List.mem_cons_self
      obtain ⟨l', hl'⟩ := ih fun β hβ => hl β (List.mem_cons_of_mem _ hβ)
      exact ⟨_, List.Forall₂.cons hx' hl'⟩
  obtain ⟨lt, hlt⟩ := hlist G.left fun β hβ => hx β (List.mem_append_left _ hβ)
  obtain ⟨rt, hrt⟩ := hlist G.right fun β hβ => hx β (List.mem_append_right _ hβ)
  have hall : List.Forall₂ (IsStretch a b) (G.left ++ G.right) (lt ++ rt) :=
    List.rel_append hlt hrt
  have hsrc : ∀ {l : List (Branch E)} {l' : List (Branch T)},
      List.Forall₂ (IsStretch a b) l l' → ∀ β' ∈ l', ∃ β ∈ l, IsStretch a b β β' := fun hl => by
    induction hl with
    | nil => simp
    | cons hx _ ih =>
      intro β' hβ'
      rcases List.mem_cons.1 hβ' with rfl | hβ'
      · exact ⟨_, List.mem_cons_self, hx⟩
      · obtain ⟨β, hβ, h⟩ := ih β' hβ'
        exact ⟨β, List.mem_cons_of_mem _ hβ, h⟩
  have hpair : ∀ {l : List (Branch E)} {l' : List (Branch T)},
      List.Forall₂ (IsStretch a b) l l' → l.Pairwise (Branch.LeftOn (Icc p q)) →
      l'.Pairwise (Branch.LeftOn (Icc (stretchLevel a b p) (stretchLevel a b q))) := fun hl => by
    induction hl with
    | nil => simp
    | cons hx hl ih =>
      intro hp'
      rw [List.pairwise_cons] at hp' ⊢
      refine ⟨fun β' hβ' => ?_, ih hp'.2⟩
      obtain ⟨β, hβ, hs⟩ := hsrc hl β' hβ'
      exact hx.leftOn hab hs (hp'.1 β hβ) hS
  have hword : ∀ {l : List (Branch E)} {l' : List (Branch T)},
      List.Forall₂ (IsStretch a b) l l' → l'.map Branch.letter = l.map Branch.letter := fun hl => by
    induction hl with
    | nil => rfl
    | cons hx _ ih => simp [hx.letter, ih]
  refine ⟨{ branch := β', left := lt, right := rt
            covered := fun r s hs hm => ?_
            through := fun β hβ => ?_
            ordered := hpair hall G.ordered
            left_lt := fun β hβ i => ?_
            lt_right := fun β hβ i => ?_ }, hβ', hword hlt, hword hrt⟩
  · obtain ⟨r', s', hs', hab', e, -⟩ := h.exists_point r hs
    have hm' : (E.strand r' s').2.2 ∈ Icc p q := by
      rw [e] at hm
      exact mem_of_stretchLevel_mem hab hm
    obtain ⟨β, hβ, rfl, hmem⟩ := G.covered r' s' hs' hm'
    obtain ⟨γ, hγ, hst⟩ : ∃ γ, (γ ∈ lt ++ rt ∨ γ ∈ range β') ∧ IsStretch a b β γ := by
      rcases hβ with hβ | ⟨i, rfl⟩
      · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hβ
        exact ⟨(lt ++ rt)[n]'(hall.length_eq ▸ hn), Or.inl (List.getElem_mem _),
          hall.get hn (hall.length_eq ▸ hn)⟩
      · exact ⟨β' i, Or.inr ⟨i, rfl⟩, hβ' i⟩
    obtain ⟨τ, -, hτ⟩ := hst.exists_reparam
    obtain ⟨hτm, eτ⟩ := hτ s' hmem hab'
    obtain ⟨hr, hs₂ | ⟨hann', -⟩⟩ := T.strand_injective γ.ribbon r _ _ (γ.subset hτm) hs
      (eτ.trans e.symm)
    · exact ⟨γ, hγ, hr, hs₂ ▸ hτm⟩
    · simp [hann] at hann'
  · obtain ⟨γ, hγ, hs⟩ := hsrc hall β hβ
    obtain ⟨hap, hqb⟩ : a < p ∧ q < b := hspec.resolve_left fun e => by simp [e] at hγ
    rw [hs.bottom, hs.top]
    exact ⟨stretchLevel_strictMono hab (max_lt hap (G.through γ hγ).1),
      stretchLevel_strictMono hab (lt_min hqb (G.through γ hγ).2)⟩
  · obtain ⟨γ, hγ, hs⟩ := hsrc hlt β hβ
    exact hs.leftOn hab (hβ' i) (G.left_lt γ hγ i) hS
  · obtain ⟨γ, hγ, hs⟩ := hsrc hrt β hβ
    exact (hβ' i).leftOn hab hs (G.lt_right γ hγ i) hS

namespace IsStretchGerm

variable {G : Germ E p q ι} {G' : Germ T (stretchLevel a b p) (stretchLevel a b q) ι}
  {es l r : List ι} {i j : ι}

theorem letter (hG : IsStretchGerm G G') (i : ι) : G'.letter i = G.letter i :=
  (hG.branch i).letter

/-- The letters of some branches. -/
theorem map_letter (hG : IsStretchGerm G G') (es : List ι) :
    es.map G'.letter = es.map G.letter :=
  List.map_congr_left fun i _ => hG.letter i

/-- **A row is a row.** -/
theorem isRow (h : IsPiece T E a b) (hab : a < b) (hp : a ≤ p) (hq : q ≤ b)
    (hG : IsStretchGerm G G') {z : ℝ} (hz : G.IsRow z es) :
    G'.IsRow (stretchLevel a b z) es where
  mem := (stretchLevel_mem_Icc hab).2 hz.mem
  crosses i hi :=
    (hG.branch i).crosses h hab ⟨hp.trans hz.mem.1, hz.mem.2.trans hq⟩ (hz.crosses i hi)
  off i hi := (hG.branch i).notMem hab (hz.off i hi)
  ordered := hz.ordered.imp fun hl => (hG.branch _).leftOn hab (hG.branch _) hl
    fun _ _ e => mem_singleton_iff.2 ((stretchLevel_strictMono hab).injective (mem_singleton_iff.1 e))

/-- The ends in a band without horizontal ends. -/
theorem ends (h : IsPiece T E a b) (hab : a < b) (hG : IsStretchGerm G G')
    (hends : ∀ k, ∀ s, s = (G.branch k).start ∨ s = (G.branch k).stop →
      (G.branch k).height s ∈ Icc z₁ z₂ → (deriv (E.strand (G.branch k).ribbon) s).2.2 ≠ 0)
    (k : ι) (s : ℝ) (hs : s = (G'.branch k).start ∨ s = (G'.branch k).stop)
    (hm : (G'.branch k).height s ∈ Icc (stretchLevel a b z₁) (stretchLevel a b z₂)) :
    (deriv (T.strand (G'.branch k).ribbon) s).2.2 ≠ 0 := by
  refine (hG.branch k).deriv_end_ne_zero h hab ?_ (fun z _ => mem_of_stretchLevel_mem hab) hm
    (hends k)
  rcases hs with rfl | rfl
  exacts [left_mem_Icc.2 (G'.branch k).start_lt_stop.le,
    right_mem_Icc.2 (G'.branch k).start_lt_stop.le]

/-- Order in a band carries over to all pairs of a list. -/
theorem pairwise (hab : a < b) (hG : IsStretchGerm G G')
    (hes : es.Pairwise fun i j => (G.branch i).LeftOn (Icc z₁ z₂) (G.branch j)) :
    es.Pairwise fun i j => (G'.branch i).LeftOn
      (Icc (stretchLevel a b z₁) (stretchLevel a b z₂)) (G'.branch j) :=
  hes.imp fun hl => (hG.branch _).leftOn hab (hG.branch _) hl
    fun _ _ => mem_of_stretchLevel_mem hab

/-- **One crossing is one crossing.** -/
theorem crossOnce (h : IsPiece T E a b) (hab : a < b) (hG : IsStretchGerm G G') {f : Bool}
    (hX : G.CrossOnce z₁ z₂ l i j r f) :
    G'.CrossOnce (stretchLevel a b z₁) (stretchLevel a b z₂) l i j r f where
  plaques c _ hx := h.plaque_notMem hab hX.plaques c hx
  ends := hG.ends h hab hX.ends
  ordered_left := hG.pairwise hab hX.ordered_left
  ordered_right := hG.pairwise hab hX.ordered_right
  front t ht t' ht' hm e := by
    obtain ⟨s, hs, -, et⟩ := (hG.branch i).exists_point t ht
    obtain ⟨s', hs', -, et'⟩ := (hG.branch j).exists_point t' ht'
    rw [et, et'] at e
    rw [Branch.height, et] at hm
    rw [et, et']
    exact hX.front s hs s' hs' (mem_of_stretchLevel_mem hab hm)
      (scaleTrace_injective hab (show scaleTrace a b _ = scaleTrace a b _ from e))

/-- **A turn is a turn.** -/
theorem joins (h : IsPiece T E a b) (hab : a < b) (hann : ∀ r, T.graph.annular r = false)
    (hp : a ≤ p) (hq : q ≤ b) (hz₁ : p ≤ z₁) (hz₂ : z₂ ≤ q) (hG : IsStretchGerm G G') {c : ℝ}
    (hJ : G.Joins z₁ z₂ i j c) (hturn : (deriv (E.strand (G.branch i).ribbon) c).2.2 = 0) :
    ∃ c', G'.Joins (stretchLevel a b z₁) (stretchLevel a b z₂) i j c' := by
  have hc : (G.branch i).height c ∈ Ioo a b :=
    Ioo_subset_Ioo (hp.trans hz₁) (hz₂.trans hq) hJ.height
  obtain ⟨τ, hτ, hτp⟩ := (hG.branch i).exists_reparam
  obtain ⟨τ', -, hτp'⟩ := (hG.branch j).exists_reparam
  obtain ⟨hm, ec⟩ := hτp c hJ.mem_left (Ioo_subset_Icc_self hc)
  obtain ⟨hm', ec'⟩ := hτp' c hJ.mem_right
    (by simpa only [Branch.height, hJ.ribbon] using Ioo_subset_Icc_self hc)
  rw [← hJ.ribbon] at ec'
  obtain ⟨hr, e | ⟨hann', -⟩⟩ := T.strand_injective _ _ _ _ ((G'.branch i).subset hm)
    ((G'.branch j).subset hm') (ec.trans ec'.symm)
  swap
  · simp [hann] at hann'
  refine ⟨τ c, hr, hm, e ▸ hm', ?_, fun h2 => ?_, fun k t ht hk h0 => ?_⟩
  · show stretchLevel a b z₁ < _ ∧ _ < stretchLevel a b z₂
    rw [Branch.height, ec]
    exact ⟨stretchLevel_strictMono hab hJ.height.1, stretchLevel_strictMono hab hJ.height.2⟩
  · -- the heights agree on an interval of times about or at the turn
    set f := (G'.branch i).height
    set g := (G.branch i).height
    have hf : ContDiff ℝ ∞ f := (T.strand_contDiff _).snd.snd
    have hg : ContDiff ℝ ∞ g := (E.strand_contDiff _).snd.snd
    obtain ⟨u, w, huw, hcuw, hsub⟩ : ∃ u w, u < w ∧ c ∈ Icc u w ∧
        ∀ s ∈ Icc u w, s ∈ Icc (G.branch i).start (G.branch i).stop ∧ g s ∈ Icc a b := by
      have hev : ∀ᶠ s in 𝓝 c, g s ∈ Icc a b :=
        hg.continuous.continuousAt.preimage_mem_nhds (Icc_mem_nhds hc.1 hc.2)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
      have hlt := (G.branch i).start_lt_stop
      refine ⟨max (G.branch i).start (c - ε / 2), min (G.branch i).stop (c + ε / 2),
        max_lt (lt_min hlt (by linarith [hJ.mem_left.1])) (lt_min (by linarith [hJ.mem_left.2])
          (by linarith)), ⟨max_le hJ.mem_left.1 (by linarith),
            le_min hJ.mem_left.2 (by linarith)⟩, fun s hs => ⟨⟨(le_max_left _ _).trans hs.1,
          hs.2.trans (min_le_left _ _)⟩, hball ?_⟩⟩
      rw [Real.dist_eq, abs_lt]
      have h₁ := (le_max_right _ _).trans hs.1
      have h₂ := hs.2.trans (min_le_right _ _)
      constructor <;> linarith
    have heq : EqOn g (fun s => a + (b - a) * f (τ s)) (Icc u w) := fun s hs => by
      have := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) (hτp s (hsub s hs).1 (hsub s hs).2).2
      show g s = a + (b - a) * (T.strand _ (τ s)).2.2
      rw [this]
      show _ = a + (b - a) * ((_ - a) / (b - a))
      rw [mul_div_cancel₀ _ (sub_pos.2 hab).ne', add_sub_cancel]
      rfl
    have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
    have hτ' : ContDiff ℝ ∞ (deriv τ) := (contDiff_infty_iff_deriv.1 hτ).2
    set F := fun s => a + (b - a) * f (τ s)
    have hF : ContDiff ℝ ∞ F := contDiff_const.add (contDiff_const.mul (hf.comp hτ))
    have hU := uniqueDiffOn_Icc huw
    have hd : ∀ n : ℕ, iteratedDeriv n g c = iteratedDeriv n F c := fun n => by
      rw [← iteratedDerivWithin_eq_iteratedDeriv hU (hg.of_le (by exact_mod_cast le_top)).contDiffAt
          hcuw,
        ← iteratedDerivWithin_eq_iteratedDeriv hU (hF.of_le (by exact_mod_cast le_top)).contDiffAt
          hcuw]
      exact iteratedDerivWithin_congr heq hcuw
    have hdF : deriv F = fun s => (b - a) * (deriv f (τ s) * deriv τ s) := funext fun s =>
      (((hf.differentiable (by simp) (τ s)).hasDerivAt.comp s
        (hτ.differentiable (by simp) s).hasDerivAt).const_mul (b - a)).const_add a |>.deriv
    have hf0 : deriv f (τ c) = 0 := ((G'.branch i).hasDerivAt_height (τ c)).deriv.trans
      ((h.deriv_height_eq_zero_iff hab ((G'.branch i).subset hm)
        ((G.branch i).subset hJ.mem_left) ec).2 hturn)
    refine hJ.nondegenerate (show iteratedDeriv 2 g c = 0 from ?_)
    rw [hd 2, iteratedDeriv_succ, iteratedDeriv_one, hdF]
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
    have hd2 := (((hf'.differentiable (by simp) (τ c)).hasDerivAt.comp c
      (hτ.differentiable (by simp) c).hasDerivAt).mul
        (hτ'.differentiable (by simp) c).hasDerivAt).const_mul (b - a)
    refine hd2.deriv.trans ?_
    simp [h2, hf0]
  · have ht' : t ∈ Icc (G'.branch k).start (G'.branch k).stop := by
      rcases ht with rfl | rfl
      exacts [left_mem_Icc.2 (G'.branch k).start_lt_stop.le,
        right_mem_Icc.2 (G'.branch k).start_lt_stop.le]
    obtain ⟨s, hs, hab', et⟩ := (hG.branch k).exists_point t ht'
    rw [Branch.height, et] at hk
    have hd0 := (h.deriv_height_eq_zero_iff hab ((G'.branch k).subset ht')
      ((G.branch k).subset hs) et).1 h0
    have hend : s = (G.branch k).start ∨ s = (G.branch k).stop := by
      by_contra hn
      push Not at hn
      exact right_ne_zero_of_mul ((G.branch k).height_deriv s
        ⟨hs.1.lt_of_ne hn.1.symm, hs.2.lt_of_ne hn.2⟩).ne' hd0
    obtain ⟨er, es'⟩ := hJ.only k s hend (mem_of_stretchLevel_mem hab hk) hd0
    rw [er, es'] at et
    obtain ⟨e₁, e₂ | ⟨hann', -⟩⟩ := T.strand_injective _ _ _ _ ((G'.branch k).subset ht')
      ((G'.branch i).subset hm) (et.trans ec.symm)
    · exact ⟨e₁, e₂⟩
    · simp [hann] at hann'

end IsStretchGerm

end DefectTQFT.FrobeniusNetwork

end
