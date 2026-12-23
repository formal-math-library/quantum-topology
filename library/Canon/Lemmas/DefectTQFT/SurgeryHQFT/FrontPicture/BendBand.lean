/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.BendBlocks
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.BlockBand

/-!
# The slab of a band beside a bend

In a band of heights the legs of one side run near the straight segments from the mean of the ends
to the ends and the spectators stand still.  When the spectators stand in runs beside the ends, or
no leg passes any of them, the band is the braid of the blocks between its two rows.

## Main definitions

* `DefectTQFT.SurgeryHQFT.BendTransfer.HasBandRows`: orders and depths along a band.
* `DefectTQFT.SurgeryHQFT.BendTransfer.bandWord`: the word of a band, upwards.

## Main results

* `IsRuns.exists_pos_hasBandRows`, `exists_pos_hasBandRows_of_between`: the two kinds of bands.
* `RibbonGraphB.Diagram.exists_slab_of_bandRows`: the rows, the value and the window of a band.
-/

open CategoryTheory MonoidalCategory Autonomous Set Filter
open scoped Topology
open TangleB.RibbonCat
open DefectTQFT.SurgeryHQFT.BendTransfer (PageScreen across)

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.BendTransfer

variable {ι J κ : Type*} [Fintype ι] {m H : ℝ} {μ : ι → ℝ} {E : ι → ℂ} {L : ι → ℤ}

/-- For paths within `δ` of the segments from `O'` to the ends `E` the points of a band are in the
order of `Vin` near the mean and of `Vout` near the ends, and depths `d` say who is in front. -/
def HasBandRows (O O' : ℂ) (E : J → ℂ) (p : κ → ℂ) (d : J ⊕ κ → ℕ) (Vin Vout : List (J ⊕ κ))
    (δ : ℝ) : Prop :=
  ∀ (τ : J → ℝ) (q : ℝ), (∀ j, τ j ∈ Ioc (0 : ℝ) 1 ∧ |q - (1 - τ j)| ≤ δ) →
    (∀ j j', τ j = τ j' ∨ 1 - δ ≤ τ j) →
    (∀ x y, across (bendRow O O' E p τ q x) = across (bendRow O O' E p τ q y) →
      (bendRow O O' E p τ q x).im < (bendRow O O' E p τ q y).im → d x < d y) ∧
    ((∀ j, τ j ≤ δ) → Vin.Pairwise fun x y =>
      across (bendRow O O' E p τ q x) < across (bendRow O O' E p τ q y)) ∧
    ((∀ j, 1 - δ ≤ τ j) → Vout.Pairwise fun x y =>
      across (bendRow O O' E p τ q x) < across (bendRow O O' E p τ q y))

omit [Fintype ι] in
/-- Nearer paths have the rows as well. -/
theorem HasBandRows.mono {O O' : ℂ} {E : J → ℂ} {p : κ → ℂ} {d : J ⊕ κ → ℕ}
    {Vin Vout : List (J ⊕ κ)} {δ δ' : ℝ} (h : HasBandRows O O' E p d Vin Vout δ) (hle : δ' ≤ δ) :
    HasBandRows O O' E p d Vin Vout δ' := fun τ q hτ hpair => by
  obtain ⟨h₁, h₂, h₃⟩ := h τ q (fun j => ⟨(hτ j).1, (hτ j).2.trans hle⟩)
    fun j j' => (hpair j j').imp_right fun h' => by linarith
  exact ⟨h₁, fun ht => h₂ fun j => (ht j).trans hle, fun ht => h₃ fun j => by linarith [ht j]⟩

/-- The word of a band from its lower to its upper row: towards the mean or, unless `up`, away
from it. -/
def bandWord (h : Fin 3) (l : Bool → Fin 3) (first up : Bool) : List (ℕ × Bool) :=
  bif up then sortWord (bendDepth h l) (bendList l first) (bendList (fun _ => h) first)
  else bendWord h l first

/-- The blocks at the lower or, for `top`, the upper end of a band. -/
def bandBlocks (h : Fin 3) (l : Bool → Fin 3) (first up top : Bool) : List BendBlock :=
  bendList (bif xor up top then l else fun _ => h) first

/-- **The word of a band** is layered. -/
theorem isLayered_bandWord : ∀ (h : Fin 3) (l : Bool → Fin 3) (first up : Bool),
    (∀ j, (l j : ℕ) ≤ h + 1 ∧ (h : ℕ) ≤ l j + 1) → l first ≤ l (!first) →
      braidList (bandWord h l first up) (bandBlocks h l first up false) =
          bandBlocks h l first up true ∧
        IsLayered (bendDepth h l) (bandWord h l first up) (bandBlocks h l first up false) = true := by
  decide +kernel

variable {p : κ → ℂ} {kc : κ → ℤ} {R : Fin 3 → Bool → List κ} {h : Fin 3} {l : Bool → Fin 3}
  {first : Bool} {leg : Bool → ι}

omit [Fintype ι] in
/-- The word on the points is layered, in either direction. -/
theorem IsRuns.isLayered_bandWord (hR : IsRuns E L p kc R) (up : Bool)
    (hnext : ∀ j, (l j : ℕ) ≤ h + 1 ∧ (h : ℕ) ≤ l j + 1) (hfirst : l first ≤ l (!first)) :
    IsLayered (pointDepth h l kc)
      (expandWord (blockPoints R) (bandWord h l first up) (bandBlocks h l first up false))
      (flatMap' (blockPoints R) (bandBlocks h l first up false)) = true := by
  refine isLayered_expandWord _ (bendDepth h l) _ _
    (BendTransfer.isLayered_bandWord h l first up hnext hfirst).2 fun a _ t ht => ?_
  rcases a with ⟨k, r⟩ | j
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
    simp [pointDepth, bendDepth, hR.level k r c hc, bandLevel]
  · obtain rfl := List.mem_singleton.1 ht
    rfl

/-- A list in strictly increasing order has no two values alike. -/
theorem injective_of_pairwise {X : Type*} {V : List X} {f : X → ℝ} (hall : ∀ x, x ∈ V)
    (hV : V.Pairwise fun x y => f x < f y) : Function.Injective f := by
  intro x y e
  by_contra hne
  have hsym : Std.Symm fun u v : X => f u ≠ f v := ⟨fun _ _ h => h.symm⟩
  exact (hV.imp (S := fun u v => f u ≠ f v) fun h => ne_of_lt h).forall (hall x) (hall y) hne e

/-- **Runs beside the ends give the rows of a band beside a bend.** -/
theorem IsRuns.exists_pos_hasBandRows [Finite κ] (hR : IsRuns E L p kc R)
    (hbend : ∀ c, IsBend m H μ E L (bandLevel h) (p c) (kc c))
    (hleg : ∀ j, L (leg j) = bandLevel (l j))
    (hnext : ∀ j, (l j : ℕ) ≤ h + 1 ∧ (h : ℕ) ≤ l j + 1) (hfirst : l first ≤ l (!first))
    (hlegs : across (E (leg first)) < across (E (leg (!first)))) (O : ℂ) :
    ∃ δ > 0, HasBandRows O (∑ i, μ i • E i) (E ∘ leg) p (pointDepth h l kc)
      (flatMap' (blockPoints R) (bendList (fun _ => h) first))
      (flatMap' (blockPoints R) (bendList l first)) δ := by
  have hin := hR.pairwise_inner (leg := leg) hbend hlegs
  have hout := hR.pairwise_outer (leg := leg) hbend hleg hfirst hlegs
  have hinj := injective_of_pairwise (hR.mem_points l first) hout
  have hstep : ∀ j, L (leg j) = bandLevel h ∨ |L (leg j) - bandLevel h| = 1 := fun j => by
    rw [hleg]
    have := hnext j
    simp only [bandLevel]
    rw [abs_eq zero_le_one]
    omega
  obtain ⟨δ, hδ, hrow⟩ := exists_pos_bendRow O leg hbend hstep
    (hinj.comp Sum.inl_injective) (hinj.comp Sum.inr_injective)
  refine ⟨δ, hδ, fun τ q hτ hpair => ?_⟩
  obtain ⟨hfront, hinner, houter⟩ := hrow τ q hτ hpair
  refine ⟨hfront _ fun j c hj => ?_, fun ht => ?_, fun ht => ?_⟩
  · have hf := pointDepth_front (fun c => (hbend c).spectator_level) (hnext j) (hleg j ▸ hj) c
    rwa [← hleg] at hf
  · exact List.pairwise_iff_getElem.2 fun i j hi hj hij => hinner ht
      (flatMap' (blockPoints R) (bendList (fun _ => h) first)).get
      (fun a b hab => List.pairwise_iff_getElem.1 hin a b a.2 b.2 hab)
      (show (⟨i, hi⟩ : Fin _) < ⟨j, hj⟩ from hij)
  · exact List.pairwise_iff_getElem.2 fun i j hi hj hij => houter ht
      (flatMap' (blockPoints R) (bendList l first)).get
      (fun a b hab => List.pairwise_iff_getElem.1 hout a b a.2 b.2 hab)
      (show (⟨i, hi⟩ : Fin _) < ⟨j, hj⟩ from hij)

/-- **A band in which nobody is passed**: every spectator is left, or every one right, of the
mean and of both ends. -/
theorem exists_pos_hasBandRows_of_between [Finite κ] (O O' : ℂ) (E : Bool → ℂ) (p : κ → ℂ)
    (d : Bool ⊕ κ → ℕ) {Cl Cr : List κ} (hmem : ∀ c, c ∈ Cl ∨ c ∈ Cr)
    (hl : Cl.Pairwise fun c c' => across (p c) < across (p c'))
    (hr : Cr.Pairwise fun c c' => across (p c) < across (p c'))
    (hlegs : across (E first) < across (E (!first)))
    (hleft : ∀ c ∈ Cl, across (p c) < across O' ∧ ∀ j, across (p c) < across (E j))
    (hright : ∀ c ∈ Cr, across O' < across (p c) ∧ ∀ j, across (E j) < across (p c)) :
    ∃ δ > 0, HasBandRows O O' E p d
      (Cl.map .inr ++ .inl first :: .inl (!first) :: Cr.map .inr)
      (Cl.map .inr ++ .inl first :: .inl (!first) :: Cr.map .inr) δ := by
  set Δ := across O' - across O
  have hlin : ∀ (E' : ℂ) (τ e : ℝ), across (bendPath O O' E' τ (1 - τ + e)) =
      (1 - τ) * across O' + τ * across E' + e * Δ := fun E' τ e => by
    rw [bendPath_eq]
    simp [across, Δ]
    ring
  -- a share of the gaps
  have hgap : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ c : κ, ∀ j : Bool,
      (c ∈ Cl → across (p c) + δ * |Δ| < min (across O') (across (E j))) ∧
      (c ∈ Cr → max (across O') (across (E j)) + δ * |Δ| < across (p c))) ∧
      δ * |across (E first) - across O| + δ * |across (E (!first)) - across O| <
        across (E (!first)) - across (E first) := by
    refine (eventually_all.2 fun c => eventually_all.2 fun j => ?_).and ?_
    · have h₀ : Tendsto (fun δ : ℝ => δ * |Δ|) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).mul_const |Δ|
      refine Eventually.and ?_ ?_
      · by_cases hc : c ∈ Cl
        · filter_upwards [h₀.eventually_lt_const
            (sub_pos.2 (lt_min (hleft c hc).1 ((hleft c hc).2 j)))] with δ hδ _
          linarith
        · exact .of_forall fun _ h => absurd h hc
      · by_cases hc : c ∈ Cr
        · filter_upwards [h₀.eventually_lt_const
            (sub_pos.2 (max_lt (hright c hc).1 ((hright c hc).2 j)))] with δ hδ _
          linarith
        · exact .of_forall fun _ h => absurd h hc
    · have h₀ : Tendsto (fun δ : ℝ => δ * |across (E first) - across O| +
          δ * |across (E (!first)) - across O|) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).mul_const
          |across (E first) - across O|).add
          ((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).mul_const
          |across (E (!first)) - across O|)
      exact h₀.eventually_lt_const (sub_pos.2 hlegs)
  obtain ⟨δ, ⟨hside, hord⟩, hδ⟩ := (hgap.and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, fun τ q hτ hpair => ?_⟩
  have hbound : ∀ j, ∀ c,
      (c ∈ Cl → across (p c) < across (bendPath O O' (E j) (τ j) q)) ∧
      (c ∈ Cr → across (bendPath O O' (E j) (τ j) q) < across (p c)) := by
    intro j c
    obtain ⟨⟨hτ₀, hτ₁⟩, hq⟩ := hτ j
    obtain ⟨e, rfl⟩ : ∃ e, q = 1 - τ j + e := ⟨q - (1 - τ j), by ring⟩
    rw [add_sub_cancel_left] at hq
    have he : |e * Δ| ≤ δ * |Δ| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
    have h₁ : min (across O') (across (E j)) ≤ (1 - τ j) * across O' + τ j * across (E j) := by
      nlinarith [min_le_left (across O') (across (E j)), min_le_right (across O') (across (E j))]
    have h₂ : (1 - τ j) * across O' + τ j * across (E j) ≤ max (across O') (across (E j)) := by
      nlinarith [le_max_left (across O') (across (E j)), le_max_right (across O') (across (E j))]
    rw [hlin]
    exact ⟨fun hc => by linarith [(hside c j).1 hc, neg_abs_le (e * Δ)],
      fun hc => by linarith [(hside c j).2 hc, le_abs_self (e * Δ)]⟩
  have hlegs' : across (bendPath O O' (E first) (τ first) q) <
      across (bendPath O O' (E (!first)) (τ (!first)) q) := by
    have hd : ∀ j, across (bendPath O O' (E j) (τ j) q) =
        across O + τ j * (across (E j) - across O) + q * Δ := fun j => by
      simp [bendPath, across, Δ]; ring
    rw [hd, hd]
    rcases hpair first (!first) with e | hf
    · rw [e]; nlinarith [(hτ (!first)).1.1]
    · rcases hpair (!first) first with e | hg
      · rw [e]; nlinarith [(hτ first).1.1]
      · have hb : ∀ (j : Bool), 1 - δ ≤ τ j →
            |(τ j - 1) * (across (E j) - across O)| ≤ δ * |across (E j) - across O| :=
          fun j hj => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right
              (abs_le.2 ⟨by linarith, by linarith [(hτ j).1.2]⟩) (abs_nonneg _)
        linarith [abs_le.1 (hb first hf), abs_le.1 (hb (!first) hg)]
  have hrow : (Cl.map Sum.inr ++ Sum.inl first :: Sum.inl (!first) :: Cr.map Sum.inr).Pairwise
      fun x y => across (bendRow O O' E p τ q x) < across (bendRow O O' E p τ q y) := by
    refine List.pairwise_append.2 ⟨List.pairwise_map.2 hl,
      List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, List.pairwise_map.2 hr⟩⟩, ?_⟩
    · rintro y (_ | ⟨_, hy⟩)
      · exact hlegs'
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
        exact (hbound first c).2 hc
    · intro y hy
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
      exact (hbound _ c).2 hc
    · intro x hx y hy
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      rcases hy with _ | ⟨_, _ | ⟨_, hy⟩⟩
      · exact (hbound first c).1 hc
      · exact (hbound _ c).1 hc
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hy
        exact ((hbound first c).1 hc).trans ((hbound first c').2 hc')
  refine ⟨fun x y e him => ?_, fun _ => hrow, fun _ => hrow⟩
  have hall : ∀ x, x ∈ Cl.map Sum.inr ++ Sum.inl first :: Sum.inl (!first) :: Cr.map Sum.inr := by
    rintro (j | c)
    · cases j <;> cases first <;> simp
    · rcases hmem c with hc | hc <;> simp [hc]
  obtain rfl := injective_of_pairwise hall hrow e
  exact absurd him (lt_irrefl _)

end DefectTQFT.SurgeryHQFT.BendTransfer

namespace RibbonGraphB.Diagram

open DefectTQFT.SurgeryHQFT.BendTransfer (bendRow bendPath HasBandRows)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {A B : Boundary C} {D : Diagram A B} {J κ L₁ : Type*}
  {O O' : ℂ} {E : J → ℂ} {p : κ → ℂ} {δ : ℝ} {P : L₁ → List (J ⊕ κ)} {Vlo Vhi : List L₁}

/-- **The slab of a band near segments.**  The share along the legs is `σ` except within `δ` of
the ends, where each has its own, and `q` is the share of the shift of the middle; `up` says that
the middle is on top. -/
theorem exists_slab_of_bandRows {d : J ⊕ κ → ℕ} (up : Bool) {w : List (ℕ × Bool)}
    (h : HasBandRows O O' E p d (flatMap' P (bif up then Vhi else Vlo))
      (flatMap' P (bif up then Vlo else Vhi)) δ) (hδ : δ < 1 / 2)
    (hall : ∀ x, x ∈ flatMap' P Vlo) (hw : braidList w Vlo = Vhi)
    (hl : IsLayered d (expandWord P w Vlo) (flatMap' P Vlo) = true)
    {lo hi : ℝ} {β : J ⊕ κ → Branch D} {S : PageScreen} (σ q : ℝ → ℝ)
    (hcov : D.IsCoveredBy lo hi β) (hlt : lo < hi)
    (hspan : ∀ x, (β x).bottom < lo ∧ hi < (β x).top)
    (hc : ∀ c, ∀ y ∈ unitSquare, (D.plaque c y).2.2 ∉ Icc lo hi)
    (hleg : ∀ c, ∀ s ∈ Icc (β (.inl c)).start (β (.inl c)).stop,
      (β (.inl c)).height s ∈ Icc lo hi → ∃ τ ∈ Ioc (0 : ℝ) 1,
        (τ = σ ((β (.inl c)).height s) ∨
          1 - δ ≤ τ ∧ 1 - δ ≤ σ ((β (.inl c)).height s)) ∧
        |q ((β (.inl c)).height s) - (1 - τ)| ≤ δ ∧
        D.strand (β (.inl c)).ribbon s =
          S.point (bendPath O O' (E c) τ (q ((β (.inl c)).height s))) ((β (.inl c)).height s))
    (hrest : ∀ c, ∀ s ∈ Icc (β (.inr c)).start (β (.inr c)).stop,
      (β (.inr c)).height s ∈ Icc lo hi →
        D.strand (β (.inr c)).ribbon s = S.point (p c) ((β (.inr c)).height s))
    (hin : σ (bif up then hi else lo) ≤ δ) (hout : 1 - δ ≤ σ (bif up then lo else hi)) :
    ∃ (hP : D.IsRowOf lo (β ∘ (flatMap' P Vlo).get))
      (hQ : D.IsRowOf hi (β ∘ (flatMap' P Vhi).get)),
      (∀ W L, HasBlockValue hθ D W L (branchFactors β P) hP.row hQ.row
        (braidTo (fun y => listObj signedObj (branchFactors β P y)) w hw)) ∧
      ∃ g : ℝ × ℝ, lo < g.1 ∧ g.1 < g.2 ∧ g.2 < hi ∧ ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ s' ∈ Icc (0 : ℝ) 1, (D.strand r s).2 = (D.strand r' s').2 → (r, s) ≠ (r', s') →
          (D.strand r s).2.2 ∈ Icc lo hi → (D.strand r s).2.2 ∈ Ioo g.1 g.2 := by
  classical
  have htime : ∀ x, ∀ z ∈ Icc lo hi, ∃ s ∈ Icc (β x).start (β x).stop, (β x).height s = z :=
    fun x z hz => ((β x).crosses_of_mem
      ⟨(hspan x).1.trans_le hz.1, hz.2.trans_lt (hspan x).2⟩).1
  have hz' : ∀ (c : J) (z : Icc lo hi), ∃ τ ∈ Ioc (0 : ℝ) 1,
      (τ = σ z.1 ∨ 1 - δ ≤ τ ∧ 1 - δ ≤ σ z.1) ∧ |q z.1 - (1 - τ)| ≤ δ ∧
        ∀ s ∈ Icc (β (.inl c)).start (β (.inl c)).stop, (β (.inl c)).height s = z.1 →
          D.strand (β (.inl c)).ribbon s = S.point (bendPath O O' (E c) τ (q z.1)) z.1 := by
    rintro c ⟨z, hz⟩
    obtain ⟨s, hs, rfl⟩ := htime (.inl c) z hz
    obtain ⟨τ, hτ, hor, hq, e⟩ := hleg c s hs hz
    exact ⟨τ, hτ, hor, hq, fun s' hs' e' => (β _).injOn hs' hs e' ▸ e⟩
  choose T hT hor hq hpt using hz'
  set path : J ⊕ κ → ℝ → ℂ := fun x z => if hz : z ∈ Icc lo hi then
    bendRow O O' E p (fun c => T c ⟨z, hz⟩) (q z) x else 0 with hpath
  have hS : ∀ x, ∀ s ∈ Icc (β x).start (β x).stop, (β x).height s ∈ Icc lo hi →
      D.strand (β x).ribbon s = S.point (path x ((β x).height s)) ((β x).height s) := by
    intro x s hs hz
    simp only [hpath, dif_pos hz]
    rcases x with c | c
    · exact hpt c ⟨_, hz⟩ s hs rfl
    · exact hrest c s hs hz
  have hpts : ∀ z : Icc lo hi, _ := fun z => h (fun c => T c z) (q z.1)
    (fun c => ⟨hT c z, hq c z⟩) fun c c' => by
      rcases hor c z with e | ⟨e, -⟩
      · rcases hor c' z with e₁ | ⟨-, e₁⟩
        · exact Or.inl (e.trans e₁.symm)
        · exact Or.inr (e ▸ e₁)
      · exact Or.inr e
  have hnear : ∀ z (hz : z ∈ Icc lo hi), σ z ≤ δ → ∀ c, T c ⟨z, hz⟩ ≤ δ := fun z hz hs c => by
    rcases hor c ⟨z, hz⟩ with e | ⟨-, e⟩
    · rw [e]; exact hs
    · exact absurd e (by linarith)
  have hfar : ∀ z (hz : z ∈ Icc lo hi), 1 - δ ≤ σ z → ∀ c, 1 - δ ≤ T c ⟨z, hz⟩ := fun z hz hs c => by
    rcases hor c ⟨z, hz⟩ with e | ⟨e, -⟩
    · rw [e]; exact hs
    · exact e
  have hlo : lo ∈ Icc lo hi := left_mem_Icc.2 hlt.le
  have hhi : hi ∈ Icc lo hi := right_mem_Icc.2 hlt.le
  have hall' : ∀ x, x ∈ flatMap' P Vhi := fun x => by
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 (hall x)
    exact List.mem_flatMap.2 ⟨a, hw ▸ (perm_braidList w Vlo).mem_iff.2 ha, hx⟩
  have hord : ∀ top : Bool, (flatMap' P (bif top then Vhi else Vlo)).Pairwise fun x y =>
      across (path x (bif top then hi else lo)) < across (path y (bif top then hi else lo)) := by
    intro top
    cases up <;> cases top <;> simp only [cond_true, cond_false, hpath, dif_pos hlo, dif_pos hhi] at *
    · exact (hpts ⟨lo, hlo⟩).2.1 (hnear lo hlo hin)
    · exact (hpts ⟨hi, hhi⟩).2.2 (hfar hi hhi hout)
    · exact (hpts ⟨lo, hlo⟩).2.2 (hfar lo hlo hout)
    · exact (hpts ⟨hi, hhi⟩).2.1 (hnear hi hhi hin)
  have hP := hcov.isRowOf_blocks P hS hspan hlo hall (hord false)
  have hQ := hcov.isRowOf_blocks P hS hspan hhi hall' (hord true)
  exact ⟨hP, hQ, fun W L => hasBlockValue_braid_of_page P hS hcov hspan hlt hc hw hl hP hQ
      fun z hz x y => by
        simp only [hpath, dif_pos hz]
        exact (hpts ⟨z, hz⟩).1 x y,
    exists_window_between_rows hlt hP.row hQ.row rfl rfl
      (hcov.deriv_height_ne_zero_of_span hspan)⟩

end RibbonGraphB.Diagram

end
