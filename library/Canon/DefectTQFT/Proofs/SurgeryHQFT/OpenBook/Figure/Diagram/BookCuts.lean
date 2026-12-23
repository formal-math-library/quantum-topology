/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookDiagram
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookGerm
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookLevels
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.WindowCuts

/-!
# The germs of a book at its levels

In a diagram that shows the curves of a book every window has a germ that follows its plan and
ends at the coupon of the window.  The levels of these germs are cuts: each coupon is in the middle
slab of its window, and the double points in the band of a window are in windows about the
crossings of its plan.

## Main definitions

* `Cell.BookScene.IsGermOf`: a germ of a window.
* `Cell.BookScene.germLevels`: the levels of the germs.

## Main results

* `Cell.BookScene.exists_isGermOf`: the germs exist.
* `Cell.BookScene.isCouponOf`: the legs of a window meet in its coupon.
* `Cell.BookScene.exists_windows`: windows with all double points of the inner slabs, for which
  the levels are cuts.
* `Cell.BookScene.exists_plaque_slab`: every coupon is inside a slab.
-/

open Set RibbonGraphB RibbonGraphB.Diagram CategoryTheory MonoidalCategory
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips bookWord bookSchedule)

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

namespace BookLevels

/-- A slab that meets the band of a window is one of its inner slabs. -/
theorem eq_inner_of_mem_band {F : ℕ} (l : BookLevels F) {k : Fin F} :
    ∀ {s : Slab F} {x : ℝ}, x ∈ Icc (l.level k 1) (l.level k 10) →
      x ∈ Ioo (l.slabLo s) (l.slabHi s) → ∃ i, s = .inr (k, i) ∧ i ≠ 0 ∧ i ≠ 10 := by
  intro s x hx hs
  have h₁ : l.level k 1 ≤ l.slabLo s :=
    not_lt.1 fun h => l.level_notMem_slab k 1 s ⟨h, hx.1.trans_lt hs.2⟩
  have h₂ : l.slabHi s ≤ l.level k 10 :=
    not_lt.1 fun h => l.level_notMem_slab k 10 s ⟨hs.1.trans_le hx.2, h⟩
  rcases s with g | ⟨k', i⟩
  · exfalso
    induction g using Fin.cases with
    | zero => exact ((slabHi_top l) ▸ h₂).not_gt (l.level_mem k 10).2
    | succ i =>
      rw [slabHi_gap] at h₂
      have hki : k ≤ i := not_lt.1 fun h => h₂.not_gt (l.level_lt_level h 0 10)
      generalize hg : i.succ = g at h₁
      induction g using Fin.lastCases with
      | last => exact (slabLo_bottom l ▸ h₁).not_gt (l.level_mem k 1).1
      | cast j =>
        rw [slabLo_gap] at h₁
        have hjk : j ≤ k := not_lt.1 fun h => h₁.not_gt (l.level_lt_level h 1 11)
        have := congrArg Fin.val hg
        simp only [Fin.val_succ, Fin.val_castSucc] at this
        have := Fin.le_def.1 hki
        have := Fin.le_def.1 hjk
        omega
  · rw [slabLo_inner] at h₁
    rw [slabHi_inner] at h₂
    obtain rfl : k' = k := le_antisymm
      (not_lt.1 fun h => h₁.not_gt (l.level_lt_level h _ _))
      (not_lt.1 fun h => h₂.not_gt (l.level_lt_level h _ _))
    have e₁ := Fin.le_def.1 ((l.level_strictMono _).le_iff_le.1 h₁)
    have e₂ := Fin.le_def.1 ((l.level_strictMono _).le_iff_le.1 h₂)
    refine ⟨i, rfl, ?_, ?_⟩ <;> rintro rfl <;> simp at e₁ e₂

end BookLevels

namespace Cell.BookScene

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ}
  {C : BookChoices s slack} (E : BookScene C)
  {C' : Type u} [Category.{v} C'] [MonoidalCategory C'] [RightRigidCategory C']
  {A A' : Boundary C'} {D : Diagram A A'} (Q : D.ShowsPieces E.curve)

/-- **A germ of a window of the book**: it follows the plan of the window along its legs and ends
where these begin, at the coupon, which is seen over nothing else. -/
structure IsGermOf (k : Fin (bookFlips w).length) (P : WindowPlan) (G : D.StagedGerm) : Prop where
  plan : IsBookPlan w k P
  planned : IsPlanned G P
  ribbon : ∀ j, (G.leg j).ribbon = Q.ribbon (.inl (k, j))
  forward : ∀ j, (G.leg j).forward = Q.forward (.inl (k, j))
  couponEnd : ∀ j, G.couponEnd j = Q.time (.inl (k, j)) 0
  centre : G.centre = windowCentre n E.margin (C.move k)
  scale : G.scale = windowScale n E.margin
  edge : G.edge = C.edge k * C.range
  cores : HasApartCores G
  time_mem : ∀ j t, t ∈ Icc (G.core j).start (G.core j).stop ∨
    t ∈ (G.leg j).time '' Icc G.start (G.stop j) →
      ∃ u ∈ Icc (0 : ℝ) 1, Q.time (.inl (k, j)) u = t
  avoids : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
    (E.curve p t).2 = (shownPlaque (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w)
      C.straighten E.map k q).2 → ∃ j, p = .inl (k, j) ∧ t = 0

/-- **The germ of a window exists** where the other curves pass beside it. -/
theorem exists_isGermOf {k : Fin (bookFlips w).length} {P : WindowPlan} (hplan : IsBookPlan w k P)
    (hP : HasPlannedLines (s.forms k) (s.line k) P)
    {place : (Fin (bookFlips w).length × Fin 4) ⊕ Fin n → ℝ}
    (hbeside : IsBesideWindow n E.margin (C.move k) (C.edge k)
      (windowReach (bookFlips w)[k.1].order (C.move k) (C.edge k) C.inner) E.curve
      (fun j => .inl (k, j)) place) : ∃ G, E.IsGermOf Q k P G := by
  obtain ⟨turnTime, hT⟩ := C.isWindowStaged k hP.up_spec hP.right_spec
  have hB := C.isWindowMove k
  have hW := E.isShownWindow k
  refine ⟨windowGerm Q hB hW hT hbeside, hplan, HasPlannedLines.isPlanned ?_ hplan.isProper,
    fun _ => rfl, fun _ => rfl, windowGerm_couponEnd Q hB hW hT hbeside, rfl, rfl, rfl,
    windowGerm_hasApartCores Q hB hW hT hbeside
      ⟨s.rowFactor k 3, (s.rowFactor_pos k 3 (by norm_num)).ne',
        fun v => congrArg Prod.fst (s.state_four k v)⟩,
    fun j _ => windowGerm_time_mem Q hB hW hT hbeside j,
    fun p t ht q hq he => E.window_avoids hP hbeside ht hq he⟩
  show HasPlannedLines (s.forms k) (windowLine (bookFlips w)[k.1].order (C.move k)) P
  rwa [C.windowLine_move k]

variable {E Q} {k : Fin (bookFlips w).length} {P : Fin (bookFlips w).length → WindowPlan}
  {G : Fin (bookFlips w).length → D.StagedGerm}

/-- The middle of a germ of a window has the height of the middle of its time. -/
theorem IsGermOf.centre_snd {P : WindowPlan} {G : D.StagedGerm} (h : E.IsGermOf Q k P G) :
    G.centre.2 = timeHeight E.margin ((k + 1 / 2) / (bookFlips w).length) := by
  rw [h.centre]
  exact windowCentre_height E.margin k.1
    (congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) (C.isWindowMove k).origin_eq)

/-- The germs have the scale of the screen. -/
theorem IsGermOf.scale_snd {P : WindowPlan} {G : D.StagedGerm} (h : E.IsGermOf Q k P G) :
    G.scale.2 = 1 / (1 - 2 * E.margin) := by
  rw [h.scale]
  rfl

/-- The germs are lower than a twentieth of a flip. -/
theorem IsGermOf.edge_lt {P : WindowPlan} {G : D.StagedGerm} (h : E.IsGermOf Q k P G) :
    G.edge < 1 / (20 * (bookFlips w).length) := by
  rw [h.edge]
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 k.pos
  have h₀ : 0 ≤ 2 * |(s.line k 0).2.2| / |(s.line k 0).1| := by positivity
  have he := C.edge_ge k 0
  have hflat := C.flat k
  have hrate : MoveBall.rate / (12 * ((bookFlips w).length : ℝ)) =
      1 / (600 * (bookFlips w).length) := by
    rw [MoveBall.rate]
    field_simp
    ring
  have hc : C.corner * (1 / (600 * ((bookFlips w).length : ℝ))) ≤
      1 / 6 * (1 / (600 * (bookFlips w).length)) :=
    mul_le_mul_of_nonneg_right C.corner_le (by positivity)
  have hlt : 1 / 6 * (1 / (600 * ((bookFlips w).length : ℝ))) <
      1 / (20 * (bookFlips w).length) := by
    field_simp
    norm_num
  rw [hrate] at hflat
  nlinarith [C.range_pos]

variable (h : ∀ k, E.IsGermOf Q k (P k) (G k))

/-- **The levels of the germs of the windows.** -/
abbrev germLevels : BookLevels (bookFlips w).length :=
  BookLevels.ofGerms E.margin_le (fun k => (G k).toStagedPlaces) (fun k => (h k).centre_snd)
    (fun k => (h k).scale_snd) fun k => (h k).edge_lt

include h

/-- The bands of two windows are apart. -/
theorem eq_of_mem_band {m : Fin (bookFlips w).length} {x : ℝ} (hk : x ∈ (G k).band)
    (hm : x ∈ (G m).band) : m = k := by
  have hk' : x ∈ Icc ((germLevels h).level k 1) ((germLevels h).level k 10) := hk
  have hm' : x ∈ Icc ((germLevels h).level m 1) ((germLevels h).level m 10) := hm
  rcases lt_trichotomy k m with hlt | heq | hlt
  · exact absurd (hk'.1.trans hm'.2) ((germLevels h).level_lt_level hlt 1 10).not_ge
  · exact heq.symm
  · exact absurd (hm'.1.trans hk'.2) ((germLevels h).level_lt_level hlt 1 10).not_ge

variable (hforward : ∀ a, Q.forward (.inl a) = leaves (bookFlips w)[a.1.1] a.2)
  {K : Fin (bookFlips w).length ≃ Fin D.graph.coupons}
  (hplaque : ∀ m, D.plaque (K m) =
    shownPlaque (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w) C.straighten E.map m)
  (hlegs : ∀ m top, D.graph.legs (K m) top = (facePorts (bookFlips w)[m.1].positive top).map
    fun j => (Q.ribbon (.inl (m, j)), !top))

include hforward hplaque hlegs

/-- **A leg ends at the coupon at the base of its face.** -/
theorem couponEnd_eq {top : Bool} {j : Fin 4}
    (hj : j ∈ facePorts (bookFlips w)[k.1].positive top) :
    (G k).couponEnd j = RibbonGraphB.level (!top) := by
  have hmem : (Q.ribbon (.inl (k, j)), !top) ∈ D.graph.legs (K k) top := by
    rw [hlegs]
    exact List.mem_map.2 ⟨j, hj, rfl⟩
  obtain ⟨xs, -, hxs, hf⟩ := D.legs_attached (K k) top
  obtain ⟨⟨i, hi⟩, hget⟩ := List.mem_iff_get.1 hmem
  have hi' : i < xs.length := (List.forall₂_iff_get.1 hf).1 ▸ hi
  obtain ⟨hp, -⟩ := (List.forall₂_iff_get.1 hf).2 i hi hi'
  rw [hget] at hp
  obtain ⟨p, u, hu, hr, ht⟩ := Q.covered (Q.ribbon (.inl (k, j))) (RibbonGraphB.level (!top))
    (by cases top <;> simp [RibbonGraphB.level])
  obtain ⟨j', rfl, rfl⟩ := (h k).avoids p u hu (xs.get ⟨i, hi'⟩, RibbonGraphB.level top)
    ⟨Ioo_subset_Icc_self (hxs _ (List.get_mem _ _)),
      by cases top <;> simp [RibbonGraphB.level]⟩
    (by rw [← Q.strand_eq p u hu, hr, ht, hp, hplaque])
  have hfw : Q.forward (.inl (k, j')) = top := by
    obtain ⟨t₀, t₁⟩ := Q.time_mem (.inl (k, j')) 1 ⟨zero_le_one, le_rfl⟩
    have hpos := Q.rate_pos (.inl (k, j'))
    cases top <;> cases hf' : Q.forward (.inl (k, j')) <;>
      simp [hf', outward, RibbonGraphB.level] at hpos ht t₀ t₁ ⊢ <;> linarith
  have hj' : j' ∈ facePorts (bookFlips w)[k.1].positive top :=
    mem_facePorts.2 ((hforward (k, j')).symm.trans hfw)
  obtain rfl : j' = j := List.inj_on_of_nodup_map
    (hlegs k top ▸ D.graph.legs_nodup (K k) top) hj' hj (Prod.ext hr rfl)
  rw [(h k).couponEnd]
  exact ht

/-- **The coupon of a window is between the innermost levels of its germ.** -/
theorem plaque_mem (hD : D.IsFrontPicture) (k : Fin (bookFlips w).length) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    (D.plaque (K k) q).2.2 ∈ Ioo ((G k).rowHeight false 4) ((G k).rowHeight true 4) := by
  refine plaque_mem_middle hD (G k) (fun top => ?_) hq
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil (facePorts (bookFlips w)[k.1].positive top)
    (by unfold facePorts; split_ifs <;> simp)
  refine ⟨j, ?_, couponEnd_eq h hforward hplaque hlegs hj⟩
  rw [(h k).ribbon, hlegs]
  exact List.mem_map.2 ⟨j, hj, rfl⟩

/-- In the band of a window there is only its coupon. -/
theorem eq_of_plaque_mem_band (hD : D.IsFrontPicture) (k : Fin (bookFlips w).length)
    (c : Fin D.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hm : (D.plaque c q).2.2 ∈ (G k).band) : c = K k := by
  obtain ⟨m, rfl⟩ := K.surjective c
  have hmid := plaque_mem h hforward hplaque hlegs hD m hq
  rw [eq_of_mem_band h hm (⟨((G m).rowHeight_mem false 4).1.trans hmid.1.le,
    hmid.2.le.trans ((G m).rowHeight_mem true 4).2⟩ : _ ∈ (G m).band)]

/-- **The legs of a window meet in its coupon**, those of the incoming faces from below. -/
theorem isCouponOf (hD : D.IsFrontPicture) (hdir : ∀ r, D.graph.dir r = true)
    (k : Fin (bookFlips w).length) {col : Fin 4 → C'}
    (hcol : ∀ j, D.colouring.ribbon (Q.ribbon (.inl (k, j))) = col j) {a b c d : Fin 4}
    (hab : facePorts (bookFlips w)[k.1].positive false = [a, b])
    (hcd : facePorts (bookFlips w)[k.1].positive true = [c, d]) :
    IsCouponOf (G k) (K k) col a b c d where
  legs top := by
    rw [hlegs]
    cases top <;> simp [hab, hcd, (h k).ribbon]
  colour j := by rw [(h k).ribbon, hcol]
  dir _ := hdir _
  forward j := by
    rw [(h k).forward, hforward, (h k).planned.up_eq, (h k).plan.up_zero]
  stop j hj := by
    rw [← hab] at hj
    have e := couponEnd_eq h hforward hplaque hlegs hj
    have hfw : ((G k).leg j).forward = false := by
      rw [(h k).forward, hforward]
      exact mem_facePorts.1 hj
    have hm := couponEnd_height_mem (G k) j
    rw [e] at hm
    rw [StagedGerm.couponEnd, hfw, if_neg Bool.false_ne_true] at e
    exact ⟨e, hm⟩
  only c q hq hm := eq_of_plaque_mem_band h hforward hplaque hlegs hD k c hq hm
  mem _ hq := plaque_mem h hforward hplaque hlegs hD k hq

/-- **Every coupon is inside a slab**, the middle one of its window. -/
theorem exists_plaque_slab (hD : D.IsFrontPicture) (c : Fin D.graph.coupons) :
    ∃ t, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∈
      Ioo ((germLevels h).slabLo t) ((germLevels h).slabHi t) := by
  obtain ⟨m, rfl⟩ := K.surjective c
  exact ⟨.inr (m, 5), fun _ hq => plaque_mem h hforward hplaque hlegs hD m hq⟩

omit hforward hplaque hlegs in
/-- An inner slab off the middle is that of a stage. -/
theorem exists_slab_stage (k : Fin (bookFlips w).length) {i : Fin 11} (h₀ : i ≠ 0)
    (h₁₀ : i ≠ 10) (h₅ : i ≠ 5) : ∃ σ m, m < 4 ∧
      (((germLevels h).level k i.castSucc = (G k).rowHeight σ (m + 1) ∧
          (germLevels h).level k i.succ = (G k).rowHeight σ m) ∨
        ((germLevels h).level k i.castSucc = (G k).rowHeight σ m ∧
          (germLevels h).level k i.succ = (G k).rowHeight σ (m + 1))) := by
  fin_cases i
  · exact absurd rfl h₀
  · exact ⟨false, 0, by norm_num, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨false, 1, by norm_num, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨false, 2, by norm_num, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨false, 3, by norm_num, Or.inr ⟨rfl, rfl⟩⟩
  · exact absurd rfl h₅
  · exact ⟨true, 3, by norm_num, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨true, 2, by norm_num, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨true, 1, by norm_num, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨true, 0, by norm_num, Or.inl ⟨rfl, rfl⟩⟩
  · exact absurd rfl h₁₀

/-- **Windows for the levels of the germs**: outside the bands they are the given ones, each
inner slab has its double points in windows, and then the levels of every germ are cuts. -/
theorem exists_windows (hD : D.IsFrontPicture)
    (W₀ : BookLevels.Slab (bookFlips w).length → Finset (ℝ × ℝ))
    (hgap : ∀ g, ∀ x ∈ W₀ (.inl g),
      Icc x.1 x.2 ⊆ Ioo ((germLevels h).slabLo (.inl g)) ((germLevels h).slabHi (.inl g)))
    (hrim : ∀ k i, i = 0 ∨ i = 10 → ∀ x ∈ W₀ (.inr (k, i)),
      Icc x.1 x.2 ⊆ Ioo ((germLevels h).slabLo (.inr (k, i)))
        ((germLevels h).slabHi (.inr (k, i)))) :
    ∃ W : BookLevels.Slab (bookFlips w).length → Finset (ℝ × ℝ),
      (∀ g, W (.inl g) = W₀ (.inl g)) ∧
      (∀ k i, i = 0 ∨ i = 10 → W (.inr (k, i)) = W₀ (.inr (k, i))) ∧
      (∀ t, ∀ x ∈ W t, Icc x.1 x.2 ⊆ Ioo ((germLevels h).slabLo t) ((germLevels h).slabHi t)) ∧
      (∀ k i, i ≠ 0 → i ≠ 10 → ∀ r r', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
        (D.strand r t).2 = (D.strand r' t').2 → (r, t) ≠ (r', t') →
          (D.strand r t).2.2 ∈ Icc ((germLevels h).slabLo (.inr (k, i)))
            ((germLevels h).slabHi (.inr (k, i))) →
          ∃ x ∈ W (.inr (k, i)), (D.strand r t).2.2 ∈ Ioo x.1 x.2) ∧
      ∀ k, IsWindowCut (G k) (P k) (Finset.univ.biUnion W) (germLevels h).levels := by
  have key : ∀ k i, i ≠ 0 → i ≠ 10 → ∃ V : Finset (ℝ × ℝ),
      (∀ x ∈ V, ∀ y ∈ Icc x.1 x.2, InCrossingZone (G k) (P k) y ∧
        y ∈ Ioo ((germLevels h).slabLo (.inr (k, i))) ((germLevels h).slabHi (.inr (k, i)))) ∧
      ∀ r r', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
        (D.strand r t).2 = (D.strand r' t').2 → (r, t) ≠ (r', t') →
          (D.strand r t).2.2 ∈ Icc ((germLevels h).slabLo (.inr (k, i)))
            ((germLevels h).slabHi (.inr (k, i))) →
          ∃ x ∈ V, (D.strand r t).2.2 ∈ Ioo x.1 x.2 := by
    intro k i h₀ h₁₀
    rcases eq_or_ne i 5 with rfl | h₅
    · exact ⟨∅, by simp, fun r r' t ht t' ht' e hne hx =>
        ((h k).planned.not_double_middle (h k).plan.crossing_even (h k).cores ht ht' e hne
          hx).elim⟩
    obtain ⟨σ, m, hm, hcase⟩ := exists_slab_stage h k h₀ h₁₀ h₅
    obtain ⟨V, hV, hd⟩ := (h k).planned.exists_slabWindows (h k).plan.crossing_even (h k).cores
      (h k).plan.hasRows σ hm
    have hle := (germLevels h).slabLo_lt_slabHi (.inr (k, i))
    simp only [BookLevels.slabLo_inner, BookLevels.slabHi_inner] at hle ⊢
    rcases hcase with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂] at hle ⊢
    · rw [uIoo_of_lt hle] at hV
      rw [uIcc_of_le hle.le] at hd
      exact ⟨V, hV, hd⟩
    · rw [uIoo_of_gt hle] at hV
      rw [uIcc_of_ge hle.le] at hd
      exact ⟨V, hV, hd⟩
  choose V hV hd using key
  refine ⟨Sum.elim (fun g => W₀ (.inl g)) (fun p => if hp : p.2 ≠ 0 ∧ p.2 ≠ 10 then
    V p.1 p.2 hp.1 hp.2 else W₀ (.inr p)), fun _ => rfl,
    fun k i hi => dif_neg fun hp => hi.elim hp.1 hp.2, ?_, fun k i h₀ h₁₀ => ?_, fun k => ?_⟩
  · rintro (g | ⟨k, i⟩) x hx
    · exact hgap g x hx
    · simp only [Sum.elim_inr] at hx
      split_ifs at hx with hp
      · exact fun y hy => (hV k i hp.1 hp.2 x hx y hy).2
      · exact hrim k i (by tauto) x hx
  · rw [Sum.elim_inr, dif_pos ⟨h₀, h₁₀⟩]
    exact hd k i h₀ h₁₀
  · refine ⟨(h k).planned, (germLevels h).levels_subset, fun σ n hn => ?_, fun x hx y hy hm => ?_,
      fun c q hq hm => ?_⟩
    · interval_cases n <;> cases σ
      exacts [⟨(k, 1), rfl⟩, ⟨(k, 10), rfl⟩, ⟨(k, 2), rfl⟩, ⟨(k, 9), rfl⟩, ⟨(k, 3), rfl⟩,
        ⟨(k, 8), rfl⟩, ⟨(k, 4), rfl⟩, ⟨(k, 7), rfl⟩, ⟨(k, 5), rfl⟩, ⟨(k, 6), rfl⟩]
    · obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 hx
      have hy' : y ∈ Ioo ((germLevels h).slabLo t) ((germLevels h).slabHi t) := by
        rcases t with g | ⟨k', i⟩
        · exact hgap g x ht hy
        · simp only [Sum.elim_inr] at ht
          split_ifs at ht with hp
          · exact (hV k' i hp.1 hp.2 x ht y hy).2
          · exact hrim k' i (by tauto) x ht hy
      obtain ⟨i, rfl, h₀, h₁₀⟩ := (germLevels h).eq_inner_of_mem_band (k := k) hm hy'
      rw [Sum.elim_inr, dif_pos ⟨h₀, h₁₀⟩] at ht
      exact (hV k i h₀ h₁₀ x ht y hy).1
    · obtain rfl := eq_of_plaque_mem_band h hforward hplaque hlegs hD k c hq hm
      exact plaque_mem h hforward hplaque hlegs hD k hq

end Cell.BookScene

end DefectTQFT.SurgeryHQFT.OpenBook

end
