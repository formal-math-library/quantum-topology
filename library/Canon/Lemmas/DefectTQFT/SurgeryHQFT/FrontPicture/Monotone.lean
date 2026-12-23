/-
Diagrams without turning ribbons as lanes.
-/
import Canon.Lemmas.DefectTQFT.FRS.Sketch.HeightGraph
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponLanes
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponSlide
import Canon.Lemmas.RibbonGraph.Lanes

/-!
# Diagrams without turning ribbons

A diagram between centred boundaries without coupons and closed ribbons whose ribbons have no
horizontal point, framed towards the viewer up to the velocity, is swept out by lanes: the lane
`k` starts at the place `k` of the bottom and follows over the heights the ribbon from there.

## Main results

* `RibbonGraphB.Diagram.exists_lanes`: the lanes.
-/

open CategoryTheory MonoidalCategory Set Filter
open DefectTQFT.FrobeniusNetwork
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : Boundary C} (T : Diagram X Y)

/-- The time of a ribbon, running from its end `e`. -/
def timeFrom (e : Bool) (s : ℝ) : ℝ :=
  if e then 1 - s else s

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem timeFrom_mem {e : Bool} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    timeFrom e s ∈ Icc (0 : ℝ) 1 := by
  cases e
  · exact hs
  · exact ⟨by simp [timeFrom]; linarith [hs.2], by simp [timeFrom]; linarith [hs.1]⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem timeFrom_timeFrom (e : Bool) (s : ℝ) : timeFrom e (timeFrom e s) = s := by
  cases e <;> simp [timeFrom]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem timeFrom_zero (e : Bool) : timeFrom e 0 = level e := by
  cases e <;> simp [timeFrom, level]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem timeFrom_one (e : Bool) : timeFrom e 1 = level !e := by
  cases e <;> simp [timeFrom, level]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem contDiff_timeFrom (e : Bool) : ContDiff ℝ ∞ (timeFrom e) := by
  cases e
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

/-- **The lanes of a diagram without turning ribbons.** -/
theorem exists_lanes (hX : X.IsCentred) (hY : Y.IsCentred)
    (hann : ∀ r, T.graph.annular r = false) (hc : IsEmpty (Fin T.graph.coupons))
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (T.strand r) s).2.2 ≠ 0)
    (hframe : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∃ y > (0 : ℝ), ∃ w : ℝ,
      T.framing r s = y • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + w • deriv (T.strand r) s)
    {n : ℕ} (hn : n = X.colWord.length) :
    ∃ L : Lanes n,
      T.figure = (L.tracks (fun k => (X.colWord.get (k.cast hn)).1)
        fun k => (X.colWord.get (k.cast hn)).2).figure ∧
      X.pts = ((L.tracks (fun k => (X.colWord.get (k.cast hn)).1)
        fun k => (X.colWord.get (k.cast hn)).2).boundary 0).pts ∧
      Y.pts = ((L.tracks (fun k => (X.colWord.get (k.cast hn)).1)
        fun k => (X.colWord.get (k.cast hn)).2).boundary 1).pts ∧
      (∀ k, L.pos k 0 = (1 / 2, place X (k.cast hn))) ∧
      ∀ k, ∃ r, ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1,
        T.strand r s = ((L.pos k t).1, (L.pos k t).2, t) := by
  subst hn
  simp only [Fin.cast_eq_self]
  have hfree : ∀ b, T.graph.IsFree b := fun b => ⟨hann b.1, fun c => (hc.false c).elim⟩
  have h01 : ∀ e : Bool, level e ∈ Icc (0 : ℝ) 1 := fun e => by cases e <;> simp [level]
  have hne : ∀ r, ribbonHeight T r 0 ≠ ribbonHeight T r 1 := fun r he =>
    zero_ne_one (injOn_ribbonHeight hmono r (by simp) (by simp) he)
  -- the ribbon at a place of the bottom
  have hbot : ∀ k : Fin X.colWord.length, ∃ b : Fin T.graph.ribbons × Bool,
      T.strand b.1 (level b.2) = (1 / 2, place X k, 0) := by
    intro k
    have hm : X.pointList.get (k.cast (by rw [Boundary.colWord, List.length_map])) ∈ X.pts :=
      X.mem_pointList.1 (List.get_mem _ _)
    obtain ⟨b, -, hb⟩ := T.boundary_covered false _ hm
    refine ⟨b, hb.trans (Prod.ext ?_ (Prod.ext rfl rfl))⟩
    exact (hX _ hm).1
  choose β hβ using hbot
  -- the other end is on the top
  have htop : ∀ k, ∃ a ∈ Y.pts,
      T.strand (β k).1 (level !(β k).2) = (1 / 2, a.1.2, 1) := by
    intro k
    obtain ⟨top, a, ha, -, -, h1, -, -⟩ := T.free_end ((β k).1, !(β k).2) (hfree _)
    cases top
    · refine absurd ?_ (hne (β k).1)
      have e₀ : ribbonHeight T (β k).1 (level (β k).2) = 0 := by rw [ribbonHeight, hβ k]
      have e₁ : ribbonHeight T (β k).1 (level !(β k).2) = 0 := by
        rw [ribbonHeight, h1]
        simp [level]
      cases hb : (β k).2 <;> simp_all [level]
    · exact ⟨a, ha, h1.trans (Prod.ext (hY _ ha).1 (Prod.ext rfl (by simp [level])))⟩
  choose α hα hαs using htop
  -- the place of the bottom of a ribbon
  have hsurj : ∀ r, ∃ k, (β k).1 = r := by
    intro r
    obtain ⟨t₀, a₀, ha₀, -, -, g₀, -⟩ := T.free_end (r, false) (hfree _)
    obtain ⟨t₁, a₁, ha₁, -, -, g₁, -⟩ := T.free_end (r, true) (hfree _)
    obtain ⟨e, a, ha, g⟩ : ∃ e, ∃ a ∈ X.pts, T.strand r (level e) = (a.1.1, a.1.2, level false) := by
      cases t₀
      · exact ⟨false, a₀, ha₀, g₀⟩
      cases t₁
      · exact ⟨true, a₁, ha₁, g₁⟩
      refine absurd ?_ (hne r)
      rw [show (0 : ℝ) = level false from rfl, show (1 : ℝ) = level true from rfl, ribbonHeight,
        ribbonHeight, g₀, g₁]
    rw [pts_eq_range hX] at ha
    obtain ⟨k, rfl⟩ := ha
    exact ⟨k, (T.strand_injective _ _ _ _ (h01 _) (h01 _)
      ((hβ k).trans g.symm)).1⟩
  have hinj : ∀ k k', (β k).1 = (β k').1 → k = k' := by
    intro k k' e
    have e₀ : ribbonHeight T (β k).1 (level (β k).2) = ribbonHeight T (β k).1 (level (β k').2) := by
      rw [ribbonHeight, ribbonHeight, hβ k, e, hβ k']
    have := injOn_ribbonHeight hmono _ (h01 _) (h01 _) e₀
    have h := (hβ k).symm.trans ((congrArg₂ T.strand e this).trans (hβ k'))
    exact (strictMono_place hX).injective (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h)
  -- the ribbons over the heights
  set γ : Fin X.colWord.length → ℝ → ℝ × ℝ × ℝ := fun k s =>
    T.strand (β k).1 (timeFrom (β k).2 s) with hγ
  have hγs : ∀ k, ContDiff ℝ ∞ (γ k) := fun k =>
    (T.strand_contDiff _).comp (contDiff_timeFrom _)
  have hγ0 : ∀ k, γ k 0 = (1 / 2, place X k, 0) := fun k => by
    show T.strand _ (timeFrom _ 0) = _
    rw [timeFrom_zero, hβ k]
  have hγ1 : ∀ k, γ k 1 = (1 / 2, (α k).1.2, 1) := fun k => by
    show T.strand _ (timeFrom _ 1) = _
    rw [timeFrom_one, hαs k]
  have hder : ∀ k s, deriv (γ k) s =
      (if (β k).2 then (-1 : ℝ) else 1) • deriv (T.strand (β k).1) (timeFrom (β k).2 s) := by
    intro k s
    have hd := ((T.strand_contDiff (β k).1).differentiable (by simp)
      (timeFrom (β k).2 s)).hasDerivAt
    have ht : HasDerivAt (timeFrom (β k).2) (if (β k).2 then (-1 : ℝ) else 1) s := by
      cases (β k).2
      · exact hasDerivAt_id' s
      · exact (hasDerivAt_id' s).const_sub 1
    exact (hd.scomp s ht).deriv
  have hup : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, 0 < (deriv (γ k) s).2.2 := by
    intro k s hs
    have hb := deriv_ribbonHeight_sign hmono (β k).1 (timeFrom_mem (e := (β k).2) hs)
    have e₀ : (T.strand (β k).1 (level (β k).2)).2.2 = 0 := by rw [hβ k]
    have e₁ : (T.strand (β k).1 (level !(β k).2)).2.2 = 1 := by rw [hαs k]
    rw [hder]
    simp only [ribbonHeight] at hb
    cases he : (β k).2 <;> simp only [he, Bool.false_eq_true, if_false, if_true, level,
      Bool.not_false, Bool.not_true] at e₀ e₁ hb ⊢
    · simpa using hb.1 (by linarith)
    · simpa using hb.2 (by linarith)
  -- vertical near the ends
  have hvert : ∀ k (e : Bool), ∀ᶠ s in 𝓝[Icc 0 1] (level e),
      (γ k s).1 = (γ k (level e)).1 ∧ (γ k s).2.1 = (γ k (level e)).2.1 := by
    intro k e
    obtain ⟨top, a, -, -, -, h1, -, hev⟩ :=
      T.free_end ((β k).1, xor e (β k).2) (hfree _)
    have hl : timeFrom (β k).2 (level e) = level (xor e (β k).2) := by
      cases e <;> cases (β k).2 <;> simp [timeFrom, level]
    have ht : Tendsto (timeFrom (β k).2) (𝓝[Icc 0 1] (level e))
        (𝓝[Icc 0 1] (level (xor e (β k).2))) := by
      rw [← hl]
      refine ContinuousWithinAt.tendsto_nhdsWithin ?_ fun s hs => timeFrom_mem hs
      exact (contDiff_timeFrom _).continuous.continuousWithinAt
    filter_upwards [ht.eventually hev] with s hs
    simp only [hγ, hl, h1]
    exact ⟨hs.1, hs.2.1⟩
  choose _ hbij D P hD hP hgr hlow hhigh using fun k =>
    DefectTQFT.FRS.exists_heightGraph (hγs k) (hup k)
  have hz0 : ∀ k, (γ k 0).2.2 = 0 := fun k => by rw [hγ0]
  have hz1 : ∀ k, (γ k 1).2.2 = 1 := fun k => by rw [hγ1]
  choose ε₀ hε₀ hD₀ using fun k => hlow k (hvert k false)
  choose ε₁ hε₁ hD₁ using fun k => hhigh k (hvert k true)
  simp only [hγ0, hγ1, zero_add] at hD₀ hD₁
  -- the points at a time
  have hon : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, γ k s = (D k t, P k t, t) := by
    intro k t ht
    have hbk := hbij k
    rw [hz0, hz1] at hbk
    obtain ⟨s, hs, rfl⟩ := hbk.surjOn ht
    exact ⟨s, hs, (hgr k s hs).1⟩
  have hlo : ∀ k, ∀ t ≤ 0, (D k t, P k t) = ((1 : ℝ) / 2, place X k) := fun k t ht => by
    obtain ⟨e₁, e₂⟩ := hD₀ k t (by linarith [hε₀ k])
    rw [e₁, e₂]
  have hhi : ∀ k, ∀ t, 1 ≤ t → (D k t, P k t) = ((1 : ℝ) / 2, (α k).1.2) := fun k t ht => by
    obtain ⟨e₁, e₂⟩ := hD₁ k t (by linarith [hε₁ k])
    rw [e₁, e₂]
  let L : Lanes X.colWord.length :=
    { pos := fun k t => (D k t, P k t)
      contDiff_pos := fun k => (hD k).prodMk (hP k)
      pos_mem := fun k t => by
        rcases le_or_gt t 0 with ht | ht
        · rw [hlo k t ht]
          exact ⟨by norm_num, place_mem X k⟩
        rcases le_or_gt 1 t with ht' | ht'
        · rw [hhi k t ht']
          exact ⟨by norm_num, (Y.mem_openSquare _ (hα k)).2⟩
        obtain ⟨s, hs, e⟩ := hon k t ⟨ht.le, ht'.le⟩
        have hin := T.strand_mem_openCube (β k).1 (timeFrom (β k).2 s) (timeFrom_mem hs)
          fun e' _ he => by
            have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
            rcases (show e' = (β k).2 ∨ e' = !(β k).2 by cases e' <;> cases (β k).2 <;> simp)
              with rfl | rfl
            · simp only [hγ, he, hβ k] at this
              linarith
            · simp only [hγ, he, hαs k] at this
              linarith
        rw [show T.strand (β k).1 (timeFrom (β k).2 s) = γ k s from rfl, e] at hin
        exact hin.1
      pos_injective := fun i j t e => by
        obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
        refine hinj i j ?_
        have key : ∀ t ∈ Icc (0 : ℝ) 1, D i t = D j t → P i t = P j t → (β i).1 = (β j).1 := by
          intro t ht e₁ e₂
          obtain ⟨s, hs, g⟩ := hon i t ht
          obtain ⟨s', hs', g'⟩ := hon j t ht
          exact (T.strand_injective _ _ _ _ (timeFrom_mem hs) (timeFrom_mem hs')
            (g.trans ((by rw [e₁, e₂] : ((D i t, P i t, t) : ℝ × ℝ × ℝ) = _).trans g'.symm))).1
        rcases le_or_gt t 0 with ht | ht
        · obtain ⟨d₁, d₂⟩ := Prod.mk.inj (((hlo i 0 le_rfl).trans (hlo i t ht).symm).trans
            (e.trans ((hlo j t ht).trans (hlo j 0 le_rfl).symm)))
          exact key 0 (by simp) d₁ d₂
        rcases le_or_gt 1 t with ht' | ht'
        · obtain ⟨d₁, d₂⟩ := Prod.mk.inj (((hhi i 1 le_rfl).trans (hhi i t ht').symm).trans
            (e.trans ((hhi j t ht').trans (hhi j 1 le_rfl).symm)))
          exact key 1 (by simp) d₁ d₂
        exact key t ⟨ht.le, ht'.le⟩ e₁ e₂
      const_near := by
        have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k, δ < ε₀ k ∧ δ < ε₁ k := eventually_all.2 fun k =>
          ((eventually_lt_nhds (hε₀ k)).and (eventually_lt_nhds (hε₁ k))).filter_mono
            nhdsWithin_le_nhds
        obtain ⟨δ, hδ, hpos⟩ := (hev.and (eventually_mem_nhdsWithin)).exists
        refine ⟨δ, hpos, fun k t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
        · refine Eq.trans ?_ (hlo k 0 le_rfl).symm
          obtain ⟨a, b⟩ := hD₀ k t (by linarith [(hδ k).1])
          rw [a, b]
        · refine Eq.trans ?_ (hhi k 1 le_rfl).symm
          obtain ⟨a, b⟩ := hD₁ k t (by linarith [(hδ k).2])
          rw [a, b]
      fst_zero := fun k => (Prod.mk.inj (hlo k 0 le_rfl)).1
      fst_one := fun k => (Prod.mk.inj (hhi k 1 le_rfl)).1 }
  set W := L.tracks (fun k => (X.colWord.get k).1) fun k => (X.colWord.get k).2 with hW
  have h0 : X.pts = (W.boundary 0).pts := by
    rw [pts_eq_range hX]
    refine congrArg range (funext fun k => ?_)
    show _ = ((D k 0, P k 0), _)
    rw [hlo k 0 le_rfl]
    rfl
  -- a free end knows colour and sign
  have hend : ∀ k, T.colouring.ribbon (β k).1 = (X.colWord.get k).1 ∧
      (if (β k).2 then !T.graph.dir (β k).1 else T.graph.dir (β k).1) =
        (X.colWord.get k).2 := by
    intro k
    obtain ⟨top, a, ha, hcol, hdir, h1, -, -⟩ := T.free_end (β k) (hfree _)
    have e := (hβ k).symm.trans h1
    obtain rfl : top = false := by
      cases top
      · rfl
      · simp [level] at e
    rw [if_neg Bool.false_ne_true, pts_eq_range hX] at ha
    obtain ⟨k', rfl⟩ := ha
    obtain rfl : k = k' := (strictMono_place hX).injective (by simpa using (Prod.mk.inj
      (Prod.mk.inj e).2).1)
    refine ⟨hcol, hdir.trans ?_ |>.symm⟩
    simp only [RibbonGraphB.upward]
    cases (β k).2 <;> cases T.graph.dir (β k).1 <;> rfl
  have hvel : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1,
      W.curve k (γ k s).2.2 = γ k s ∧
        deriv (γ k) s = (deriv (γ k) s).2.2 • W.velocity k (γ k s).2.2 := by
    intro k s hs
    obtain ⟨g₀, g₁, g₂⟩ := hgr k s hs
    refine ⟨g₀.symm, ?_⟩
    show deriv (γ k) s = _ • ((deriv (fun t => (D k t, P k t)) _).1,
      (deriv (fun t => (D k t, P k t)) _).2, (1 : ℝ))
    rw [((hD k).differentiable (by simp) _).hasDerivAt.prodMk
      ((hP k).differentiable (by simp) _).hasDerivAt |>.deriv, g₁, g₂]
    have := (hup k s hs).ne'
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [mul_div_cancel₀ _ this]
  refine ⟨L, Prod.ext (Set.ext fun z => ?_) ?_, h0, ?_, fun k => hlo k 0 le_rfl, fun k => ?_⟩
  · show z ∈ T.strandFigure ↔ _
    constructor
    · rintro ⟨r, u, hu, a, ha, b, hb, c, rfl⟩
      obtain ⟨k, rfl⟩ := hsurj r
      set s := timeFrom (β k).2 u with hs'
      have hs : s ∈ Icc (0 : ℝ) 1 := timeFrom_mem hu
      have hu' : u = timeFrom (β k).2 s := (timeFrom_timeFrom _ _).symm
      obtain ⟨hc₁, hd⟩ := hvel k s hs
      set m := (deriv (γ k) s).2.2
      have hm : 0 < m := hup k s hs
      rw [hder, ← hu'] at hd
      obtain ⟨y, hy, w, hf⟩ := hframe (β k).1 u hu
      obtain ⟨hcol, hdir⟩ := hend k
      set σ : ℝ := if (β k).2 then -1 else 1
      have hσ : σ * σ = 1 := by simp only [σ]; split_ifs <;> norm_num
      have hdd : deriv (T.strand (β k).1) u = (σ * m) • W.velocity k (γ k s).2.2 := by
        rw [← smul_smul, ← hd, smul_smul, hσ, one_smul]
      refine ⟨k, (γ k s).2.2, ?_, a * m, mul_pos ha hm, b * y, mul_pos hb hy,
        (b * w + c) * (σ * m), ?_⟩
      · have := (hbij k).mapsTo hs
        rwa [hz0, hz1] at this
      rw [hc₁, hf, hdd]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ hcol))
      · exact congrArg (T.strand (β k).1) hu'
      · show (a * outward (T.graph.dir (β k).1)) • _ = _
        rw [smul_smul]
        congr 1
        show _ = a * m * outward (X.colWord.get k).2
        rw [← hdir]
        cases hσ' : (β k).2 <;> cases T.graph.dir (β k).1 <;> simp [σ, hσ', outward]
      · show _ = (b * y) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + _
        module
    · rintro ⟨k, t, ht, a, ha, b, hb, c, rfl⟩
      obtain ⟨s, hs, e⟩ := hon k t ht
      obtain ⟨hc₁, hd⟩ := hvel k s hs
      obtain rfl : (γ k s).2.2 = t := by rw [e]
      set m := (deriv (γ k) s).2.2
      have hm : 0 < m := hup k s hs
      obtain ⟨y, hy, w, hf⟩ := hframe (β k).1 _ (timeFrom_mem (e := (β k).2) hs)
      obtain ⟨hcol, hdir⟩ := hend k
      set σ : ℝ := if (β k).2 then -1 else 1
      have hσ : σ * σ = 1 := by simp only [σ]; split_ifs <;> norm_num
      have hv : W.velocity k (γ k s).2.2 =
          (σ / m) • deriv (T.strand (β k).1) (timeFrom (β k).2 s) := by
        have := congrArg (fun v => m⁻¹ • v) (hder k s ▸ hd)
        simp only [smul_smul, inv_mul_cancel₀ hm.ne', one_smul] at this
        rw [← this, div_eq_inv_mul]
      refine ⟨(β k).1, timeFrom (β k).2 s, timeFrom_mem hs, a / m, div_pos ha hm, b / y,
        div_pos hb hy, c * (σ / m) - b / y * w, ?_⟩
      rw [hc₁, hv, hf]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ hcol.symm))
      · show (a * outward (X.colWord.get k).2) • _ = _
        rw [smul_smul]
        congr 1
        rw [← hdir]
        cases hσ' : (β k).2 <;> cases T.graph.dir (β k).1 <;> simp [σ, hσ', outward] <;> ring
      · show b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + _ = (b / y) • (y • _ + _) + _
        have : b / y * y = b := div_mul_cancel₀ _ hy.ne'
        rw [smul_add, smul_smul (b / y) y, this]
        module
  · show T.couponFigure = ∅
    exact range_eq_empty _
  · have he : ∀ k, W.pos k 1 = ((α k).1) ∧ (α k).2.2.1 = (X.colWord.get k).1 ∧
        (α k).2.2.2 = (X.colWord.get k).2 := by
      intro k
      obtain ⟨top, a, ha, hcol, hdir, h1, -, -⟩ :=
        T.free_end ((β k).1, !(β k).2) (hfree _)
      have e := (hαs k).symm.trans h1
      obtain rfl : top = true := by
        cases top
        · simp [level] at e
        · rfl
      rw [if_pos rfl] at ha
      obtain rfl : α k = a := Y.position_injective _ (hα k) _ ha
        (Prod.ext (by rw [(hY _ (hα k)).1, (hY _ ha).1]) (Prod.mk.inj (Prod.mk.inj e).2).1)
      obtain ⟨hcol', hdir'⟩ := hend k
      refine ⟨(hhi k 1 le_rfl).trans (Prod.ext (hY _ (hα k)).1.symm rfl), hcol.symm.trans hcol',
        hdir.trans ?_⟩
      rw [← hdir']
      simp only [RibbonGraphB.upward]
      cases (β k).2 <;> cases T.graph.dir (β k).1 <;> rfl
    ext p
    constructor
    · intro hp
      obtain ⟨b, -, hb⟩ := T.boundary_covered true p hp
      obtain ⟨k, hk⟩ := hsurj b.1
      have hb2 : b.2 = !(β k).2 := by
        rcases (show b.2 = (β k).2 ∨ b.2 = !(β k).2 by cases b.2 <;> cases (β k).2 <;> simp)
          with h | h
        · rw [← hk, h, hβ k] at hb
          simp [level] at hb
        · exact h
      rw [← hk, hb2, hαs k] at hb
      obtain rfl : α k = p := Y.position_injective _ (hα k) _ hp
        (Prod.ext (by rw [(hY _ (hα k)).1, (hY _ hp).1]) (Prod.mk.inj (Prod.mk.inj hb).2).1)
      obtain ⟨e₁, e₂, e₃⟩ := he k
      exact ⟨k, Prod.ext e₁ (Prod.ext (hY _ hp).2.symm (Prod.ext e₂.symm e₃.symm))⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨e₁, e₂, e₃⟩ := he k
      convert hα k using 1
      exact Prod.ext e₁ (Prod.ext (hY _ (hα k)).2.symm (Prod.ext e₂.symm e₃.symm))
  · exact ⟨(β k).1, fun t ht => by
      obtain ⟨s, hs, e⟩ := hon k t ht
      exact ⟨_, timeFrom_mem hs, e⟩⟩

end RibbonGraphB.Diagram

end
