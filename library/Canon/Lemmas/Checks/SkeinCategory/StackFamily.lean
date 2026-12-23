/-
Stacks of smooth families of ribbon diagrams over a surface.
-/
import Canon.Lemmas.Checks.SkeinCategory.Stacks

/-!
# Stacks of families of diagrams over a surface

A smooth family of ribbon diagrams over a surface, whose ribbons stand still near their free bases,
can be given straight ends. Two such families are stacked time by time: the ribbons that are joined
are the same at all times, and the joined curves depend smoothly on the time. So a deformation of
one of two stacked diagrams deforms the stack. Over the square this is `Export.exists_stackFamily`.

## Main definitions

* `Checks.SkeinCategory.StraightFamily`: a smooth family of diagrams with straight ends that stand
  still.

## Main statements

* `Checks.SkeinCategory.exists_straightFamily`: families of diagrams can be given straight ends.
* `Checks.SkeinCategory.exists_isDeformationStep_halves`: two families form a deformation of their
  stacks.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace Filter
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace Checks.SkeinCategory

open RibbonGraphB RibbonGraphB.Chain FurtherNotions FurtherNotions.RibbonGraphB.SurfaceDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

/-- The ribbons of a smooth family are smooth in the time and the parameter together. -/
theorem isSmoothRibbon_of_family {m n : ℕ} {γ : Fin m → ℝ × ℝ → M × ℝ}
    {ν : Fin m → ℝ × ℝ → ℝ × ℝ × ℝ} {κ : Fin n → ℝ × ℝ × ℝ → M × ℝ}
    (hs : IsSmoothFamily univ γ ν κ) (r : Fin m) : IsSmoothRibbon (γ r) (ν r) := by
  have h1 := hs.strand r
  have h2 := hs.framing r
  rw [univ_prod_univ, contMDiffOn_univ, contDiffOn_univ] at h1 h2
  exact ⟨h1, h2⟩

/-- A framed curve that is retracted to a half of the heights is smooth. -/
theorem IsSmoothRibbon.squeeze {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : F → M × ℝ} {ν : F → ℝ × ℝ × ℝ} (h : IsSmoothRibbon γ ν) (b : Bool) :
    IsSmoothRibbon (fun s => surfaceSqueeze b (γ s)) (fun s => squeezeL (ν s)) := by
  refine ⟨⟨h.strand.1, (contDiff_const.add h.strand.2).div_const 2⟩, ?_⟩
  simp only [squeezeL_apply]
  exact ⟨h.framing.1, h.framing.2.div_const 2⟩

variable [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- A smooth family of diagrams over a surface on one coloured graph, with the real line as its
time. All diagrams have straight ends, and the ribbons stand still near their free bases. -/
structure StraightFamily (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) where
  /-- The graph of the diagrams. -/
  graph : RibbonGraphB
  /-- The colours of the diagrams. -/
  colouring : graph.Colouring C
  /-- The core curves of the ribbons. -/
  strand : Fin graph.ribbons → ℝ × ℝ → M × ℝ
  /-- The framings of the ribbons. -/
  framing : Fin graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The squares of the coupons. -/
  plaque : Fin graph.coupons → ℝ × ℝ × ℝ → M × ℝ
  smooth : IsSmoothFamily univ strand framing plaque
  exists_data (t : ℝ) :
    ∃ S : SurfaceDiagram U A B, S.data = dataAt colouring strand framing plaque t
  still (r : Fin graph.ribbons) (e : Bool) (h : graph.IsFree (r, e)) : ∀ᶠ s in 𝓝 (level e), ∀ t,
    strand r (t, s) = strand r (0, s) ∧ framing r (t, s) = framing r (0, s)
  straight (t : ℝ) : IsStraight (ofData _ (exists_data t))

/-- The diagram at a time. -/
def StraightFamily.diagram (Φ : StraightFamily A B) (t : ℝ) : SurfaceDiagram U A B :=
  ofData _ (Φ.exists_data t)

/-- **Straight ends of a family.** A smooth family of diagrams whose ribbons stand still near their
free bases has the figures of a family with straight ends. -/
theorem exists_straightFamily {Γ : RibbonGraphB} {x : Γ.Colouring C}
    {γ : Fin Γ.ribbons → ℝ × ℝ → M × ℝ} {ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}
    {κ : Fin Γ.coupons → ℝ × ℝ × ℝ → M × ℝ} (hs : IsSmoothFamily univ γ ν κ)
    (hS : ∀ t, ∃ S : SurfaceDiagram U A B, S.data = dataAt x γ ν κ t) {w : ℝ} (hw : 0 < w)
    (hstill : ∀ r e, Γ.IsFree (r, e) → ∀ t s, |s - level e| < w →
      γ r (t, s) = γ r (0, s) ∧ ν r (t, s) = ν r (0, s)) :
    ∃ Φ : StraightFamily A B, ∀ t, (Φ.diagram t).figure = (ofData _ (hS t)).figure := by
  classical
  set v : ℝ := min (w / 2) (1 / 2) with hv
  have hv0 : 0 < v := lt_min (half_pos hw) (by norm_num)
  have hv1 : v < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hvw : v < w := (min_le_left _ _).trans_lt (half_lt_self hw)
  choose γ₁ ν₁ φ hre hfar hend using fun r => exists_straightened (ofData _ (hS 0)) r hv0 hv1
  -- the parameters near the free bases, also beyond them
  let near : Fin Γ.ribbons → ℝ → Prop := fun r s => ∃ e, Γ.IsFree (r, e) ∧ -w < toEnd e s
  have habs : ∀ e s, |s - level e| = |toEnd e s| := fun e s => by
    cases e <;> simp [toEnd, level, outward]
  set γ' : Fin Γ.ribbons → ℝ × ℝ → M × ℝ := fun r p => if near r p.2 then γ₁ r p.2 else γ r p
    with hγ'
  set ν' : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ := fun r p =>
    if near r p.2 then ν₁ r p.2 else ν r p with hν'
  have hnear : ∀ r s, near r s → ∀ t, γ' r (t, s) = γ₁ r s ∧ ν' r (t, s) = ν₁ r s :=
    fun r s h t => ⟨if_pos h, if_pos h⟩
  have hout : ∀ r s, (∀ e, Γ.IsFree (r, e) → toEnd e s ≤ -v) → ∀ t,
      γ' r (t, s) = γ r (t, s) ∧ ν' r (t, s) = ν r (t, s) := fun r s h t => by
    by_cases hn : near r s
    · obtain ⟨e, he, hes⟩ := hn
      have h1 := hstill r e he t s (by
        rw [habs, abs_lt]
        exact ⟨hes, by linarith [h e he]⟩)
      obtain ⟨h2, h3, -⟩ := hfar r s h
      exact ⟨((hnear r s ⟨e, he, hes⟩ t).1.trans h2).trans h1.1.symm,
        ((hnear r s ⟨e, he, hes⟩ t).2.trans h3).trans h1.2.symm⟩
    · exact ⟨if_neg hn, if_neg hn⟩
  have hcases : ∀ r s₀, (∀ᶠ s in 𝓝 s₀, near r s) ∨
      ∀ᶠ s in 𝓝 s₀, ∀ e, Γ.IsFree (r, e) → toEnd e s ≤ -v := fun r s₀ => by
    by_cases hn : near r s₀
    · obtain ⟨e, he, hes⟩ := hn
      exact Or.inl (((continuous_toEnd e).continuousAt.eventually (lt_mem_nhds hes)).mono
        fun s hs => ⟨e, he, hs⟩)
    · refine Or.inr (eventually_all.2 fun e => ?_)
      by_cases he : Γ.IsFree (r, e)
      · have h1 : toEnd e s₀ < -v := by
          have h2 : ¬-w < toEnd e s₀ := fun h2 => hn ⟨e, he, h2⟩
          linarith
        filter_upwards [(continuous_toEnd e).continuousAt.eventually (gt_mem_nhds h1)]
          with s hs _ using le_of_lt hs
      · exact Eventually.of_forall fun s h => absurd h he
  have hsm : ∀ r, IsSmoothRibbon (γ' r) (ν' r) := fun r => .of_eventually fun z => by
    rcases hcases r z.2 with h | h
    · exact ⟨_, _, (hre r).smooth.comp contDiff_snd,
        (continuous_snd.continuousAt.eventually h).mono fun y hy => hnear r y.2 hy y.1⟩
    · exact ⟨_, _, isSmoothRibbon_of_family hs r,
        (continuous_snd.continuousAt.eventually h).mono fun y hy => hout r y.2 hy y.1⟩
  -- near a free base the change of parameter stays near it
  have hstay : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, near r s → ∀ t, ∀ᶠ y in 𝓝 (φ r s),
      γ r (0, y) = γ r (t, y) ∧ ν r (0, y) = ν r (t, y) := fun r s hs hn t => by
    have h1 := (hre r).bijOn.mapsTo hs
    have h2 : near r (φ r s) := by
      by_contra h3
      have h4 := (hfar r (φ r s) fun e he => by
        have h5 : ¬-w < toEnd e (φ r s) := fun h5 => h3 ⟨e, he, h5⟩
        linarith).2.2
      rw [(hre r).bijOn.injOn h1 hs h4] at h3
      exact h3 hn
    obtain ⟨e, he, hes⟩ := h2
    have h3 : |φ r s - level e| < w := by
      rw [habs, abs_lt]
      exact ⟨hes, by linarith [(toEnd_mem (e := e) h1).2]⟩
    filter_upwards [((continuous_abs.comp (continuous_sub_right (level e))).tendsto
      (φ r s)).eventually (gt_mem_nhds h3)] with y hy
    exact ⟨(hstill r e he t y hy).1.symm, (hstill r e he t y hy).2.symm⟩
  have hre' : ∀ t r, IsReparam (fun s => γ r (t, s)) (fun s => ν r (t, s))
      (fun s => γ' r (t, s)) (fun s => ν' r (t, s)) (φ r) := fun t r => by
    refine ⟨(hsm r).comp (contDiff_prodMk_right t), (hre r).bijOn, (hre r).map_level,
      fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩ <;> rcases hcases r s with h | h
    · exact ((hnear r s h.self_of_nhds t).1.trans ((hre r).strand_eq s hs)).trans
        (hstay r s hs h.self_of_nhds t).self_of_nhds.1
    · rw [(hfar r s h.self_of_nhds).2.2]
      exact (hout r s h.self_of_nhds t).1
    · exact ((hnear r s h.self_of_nhds t).2.trans ((hre r).framing_eq s hs)).trans
        (hstay r s hs h.self_of_nhds t).self_of_nhds.2
    · rw [(hfar r s h.self_of_nhds).2.2]
      exact (hout r s h.self_of_nhds t).2
    · obtain ⟨c, hc, h1⟩ := (hre r).spaceDeriv_eq s hs
      refine ⟨c, hc, (spaceDeriv_congr (h.mono fun y hy => (hnear r y hy t).1) 1).trans
        (h1.trans (congrArg (c • ·) (spaceDeriv_congr ?_ 1)))⟩
      exact (hstay r s hs h.self_of_nhds t).mono fun y hy => hy.1
    · refine ⟨1, one_pos, ?_⟩
      rw [(hfar r s h.self_of_nhds).2.2, one_smul]
      exact spaceDeriv_congr (h.mono fun y hy => (hout r y hy t).1) 1
  have hbase : ∀ r e, Γ.IsFree (r, e) → ∀ᶠ s in 𝓝 (level e), near r s := fun r e he => by
    have h1 : -w < toEnd e (level e) := by
      rw [toEnd_level]
      linarith
    exact ((continuous_toEnd e).continuousAt.eventually (lt_mem_nhds h1)).mono
      fun s hs => ⟨e, he, hs⟩
  have hend' : ∀ t r e, Γ.IsFree (r, e) → ∃ top a, EndsAt (ofData _ (hS t)) r
      (fun s => γ' r (t, s)) (fun s => ν' r (t, s)) e top a := fun t r e he => by
    obtain ⟨top, a, ha, h1, h2, h3⟩ := hend r e he
    exact ⟨top, a, ha, h1, h2, h3.congr ((hbase r e he).mono fun s hs => hnear r s hs t)⟩
  have hD : ∀ t, ∃ S : SurfaceDiagram U A B, S.data = dataAt x γ' ν' κ t ∧
      S.figure = (ofData _ (hS t)).figure := fun t =>
    exists_data_of_isReparam (ofData _ (hS t)) (hre' t) (fun r hr => by
      have h := fun s => hout r s (fun e he => absurd (he.1.symm.trans hr) (by simp)) t
      exact ⟨funext fun s => (h s).1, funext fun s => (h s).2⟩) (hend' t)
  refine ⟨⟨Γ, x, γ', ν', κ, ⟨fun r => ⟨(hsm r).strand.1.contMDiffOn, (hsm r).strand.2.contDiffOn⟩,
    fun r => ⟨(hsm r).framing.1.contMDiffOn, (hsm r).framing.2.contDiffOn⟩, hs.plaque⟩,
    fun t => (hD t).imp fun S h => h.1, fun r e he => (hbase r e he).mono fun s hs t =>
      ⟨(hnear r s hs t).1.trans (hnear r s hs 0).1.symm,
        (hnear r s hs t).2.trans (hnear r s hs 0).2.symm⟩, hend'⟩, fun t => ?_⟩
  obtain ⟨S, h1, h2⟩ := hD t
  rw [← h2]
  exact congrArg SurfaceDiagram.figure (data_injective h1).symm

/-- In a family with straight ends a free base stays straight over one point of the boundary. -/
theorem StraightFamily.meets (Φ : StraightFamily A B) {t : ℝ} {b : Fin Φ.graph.ribbons × Bool}
    {top : Bool} {a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool} (h : Meets (Φ.diagram t) b top a)
    (t' : ℝ) : Meets (Φ.diagram t') b top a :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.congr ((Φ.still b.1 b.2 h.1).mono fun _ hs =>
    ⟨(hs t').1.trans (hs t).1.symm, (hs t').2.trans (hs t).2.symm⟩)⟩

/-- **Stacks of families.** Two families of diagrams with straight ends, in the two halves of the
heights, form a deformation. -/
theorem exists_isDeformationStep_halves {E : Bool → Bool → SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (hE : E false true = E true false) (Φ : ∀ b, StraightFamily (E b false) (E b true)) :
    ∃ H H' : SurfaceDiagram U (E false false) (E true true), H.IsDeformationStep H' ∧
      H.figure = ((Φ false).diagram 0).figure.mapSpace (surfaceSqueeze false) ⊔
        ((Φ true).diagram 0).figure.mapSpace (surfaceSqueeze true) ∧
      H'.figure = ((Φ false).diagram 1).figure.mapSpace (surfaceSqueeze false) ⊔
        ((Φ true).diagram 1).figure.mapSpace (surfaceSqueeze true) := by
  let S : ℝ → ∀ b, SurfaceDiagram U (E b false) (E b true) := fun t b => (Φ b).diagram t
  have hS : ∀ t b, IsStraight (S t b) := fun t b => (Φ b).straight t
  -- the same bases are joined at all times
  have hmove : ∀ (t t' : ℝ) z w, Joined (S t) z w → Joined (S t') z w := fun t t' z w h => by
    rcases h with h | ⟨h, a, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, a, (Φ _).meets h1 t', (Φ _).meets h2 t'⟩
  obtain ⟨J, hJ, hJ'⟩ := exists_matching (R := Joined (S 0)) (fun _ _ h => h.symm)
    fun _ _ _ h h' => h.unique h'
  let T : ∀ t, SurfacePieces (E false false) (E true true) (Σ b, Fin (Φ b).graph.ribbons)
      (Σ b, Fin (Φ b).graph.coupons) := fun t =>
    halves hE (hS t) J (fun z w h => hJ z w (hmove t 0 z w h)) fun z hz =>
      hmove 0 t z _ (hJ' z hz)
  -- the pieces at all times, and their joints
  let γ : (Σ b, Fin (Φ b).graph.ribbons) → ℝ → ℝ → (M × ℝ) × ℝ × ℝ × ℝ := fun p s t =>
    (surfaceSqueeze p.1 ((Φ p.1).strand p.2 (t, s)), squeezeL ((Φ p.1).framing p.2 (t, s)))
  have hfits : J.Fits γ := fits_of_ends fun z hz => by
    have h0 := (hJ' z hz).fits
    have hto : ∀ e, Tendsto (fromEnd e) (𝓝 0) (𝓝 (level e)) := fun e => by
      have := (continuous_fromEnd e).continuousAt (x := 0)
      rwa [ContinuousAt, fromEnd_zero] at this
    have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg (G := ℝ)).tendsto 0
    rcases hJ' z hz with ⟨h, hw⟩ | ⟨-, a, h1, h2⟩
    · refine Eventually.of_forall fun s => funext fun t => ?_
      obtain ⟨hp1, hp2⟩ := (S t z.1.1).annular_periodic z.1.2 h
      rw [hw]
      exact Prod.ext (congrArg (surfaceSqueeze z.1.1) (periodic_fromEnd hp1 z.2 s))
        (congrArg squeezeL (periodic_fromEnd hp2 z.2 s))
    · filter_upwards [h0, (hto _).eventually ((Φ _).still _ _ h1.1),
        ((hto _).comp hneg).eventually ((Φ _).still _ _ h2.1)] with s hs hs1 hs2
      refine funext fun t => Prod.ext ?_ ?_
      · exact (congrArg (surfaceSqueeze _) (hs1 t).1).trans
          (hs.1.trans (congrArg (surfaceSqueeze _) (hs2 t).1.symm))
      · exact (congrArg squeezeL (hs1 t).2).trans
          (hs.2.trans (congrArg squeezeL (hs2 t).2.symm))
  let σ : Fin (T 0).graph.ribbons → ℝ × ℝ → M × ℝ := fun r p =>
    (J.merged γ ((T 0).chain r) p.2 p.1).1
  let ν : Fin (T 0).graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ := fun r p =>
    (J.merged γ ((T 0).chain r) p.2 p.1).2
  let κ : Fin (T 0).graph.coupons → ℝ × ℝ × ℝ → M × ℝ := fun c p =>
    surfaceSqueeze ((Finite.equivFin (Σ b, Fin (Φ b).graph.coupons)).symm c).1
      ((Φ _).plaque ((Finite.equivFin (Σ b, Fin (Φ b).graph.coupons)).symm c).2 p)
  -- the joined curves are smooth
  have hsm : ∀ r, IsSmoothRibbon (σ r) (ν r) := fun r => .of_eventually fun z => by
    set R := (T 0).chain r with hR
    set m := ⌊(J.len R : ℝ) * z.2⌋ with hm
    set x := J.piece R (J.ind R m) with hx
    have hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, if x.2 then
        1 - ((J.len R : ℝ) * p.2 - J.off R m) else (J.len R : ℝ) * p.2 - J.off R m) := by
      split_ifs <;> fun_prop
    exact ⟨_, _, ((isSmoothRibbon_of_family (Φ x.1.1).smooth x.1.2).squeeze x.1.1).comp hφ,
      (continuous_snd.continuousAt.eventually (hfits.merged_eventually_eq R z.2)).mono
        fun p hp => ⟨congrArg (fun f => (f p.1).1) hp, congrArg (fun f => (f p.1).2) hp⟩⟩
  have hD : ∀ t, ∃ H : SurfaceDiagram U (E false false) (E true true),
      H.data = dataAt (T 0).colouring σ ν κ t ∧
      H.figure = ((Φ false).diagram t).figure.mapSpace (surfaceSqueeze false) ⊔
        ((Φ true).diagram t).figure.mapSpace (surfaceSqueeze true) := fun t =>
    exists_diagram_halves hE (hS t) J (fun z w h => hJ z w (hmove t 0 z w h))
      fun z hz => hmove 0 t z _ (hJ' z hz)
  let X : ℝ → SurfaceDiagram U (E false false) (E true true) := fun t =>
    ofData (dataAt (T 0).colouring σ ν κ t) ((hD t).imp fun _ h => h.1)
  have hX : ∀ t, (X t).figure = ((Φ false).diagram t).figure.mapSpace (surfaceSqueeze false) ⊔
      ((Φ true).diagram t).figure.mapSpace (surfaceSqueeze true) := fun t => by
    obtain ⟨H, h, h'⟩ := hD t
    exact (congrArg SurfaceDiagram.figure (data_injective h).symm).trans h'
  refine ⟨X 0, X 1, ⟨σ, ν, κ,
    ⟨fun r => ⟨(hsm r).strand.1.contMDiffOn, (hsm r).strand.2.contDiffOn⟩,
      fun r => ⟨(hsm r).framing.1.contMDiffOn, (hsm r).framing.2.contDiffOn⟩, fun c => ?_⟩,
    fun t _ => (hD t).imp fun _ h => h.1, rfl, rfl⟩, hX 0, hX 1⟩
  have h := (Φ _).smooth.plaque ((Finite.equivFin (Σ b, Fin (Φ b).graph.coupons)).symm c).2
  exact ⟨h.1.mono (prod_mono_left (subset_univ _)),
    ((contDiffOn_const.add h.2).div_const 2).mono (prod_mono_left (subset_univ _))⟩

end Checks.SkeinCategory

end
