/-
Collar coordinates made equal to the coordinates of a slab at a crossing of a rim.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.Straight.RimCoords
import Canon.Lemmas.SkeinStructure.Guts.AxisGerm

/-!
# Collar coordinates at a crossing

Where a set of bands crosses a rim along the height, the change from the coordinates of the slab
to the collar coordinates keeps the axis in the boundary plane, so it is linear there after a
change of the collar coordinates that keeps the bands.  Then the two coordinates agree on the
boundary, and an isotopy that fixes the boundary makes them agree nearby.

## Main definitions

* `SkeinStructure.Guts.IsCrossingChart`: smooth agreement of collar coordinates with a slab at a
  point of a rim.

## Main results

* `SkeinStructure.Guts.exists_keepsSet_crossing`: one crossing made straight.
-/

open Set Filter Topology Metric
open scoped ContDiff unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P T : Set X} {m : ℕ} {base : Set ℂ}

/-- At the point `u` of the rim of the disc `i` the collar coordinates `c` are a smooth function
of the point of the slab, the height over the bands a multiple of the angle from `u`. -/
def IsCrossingChart (D : DiscSystem P m) (i : Fin m) (u : ℂ) (c : ↥base × ℝ → X) : Prop :=
  ∃ (G : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ)) (κ : ℝ), κ ≠ 0 ∧ (u, (0 : ℝ)) ∈ G.source ∧
    ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target ∧
    (∀ x ∈ G.source, (G x).2 = κ * (x.1 / u).arg) ∧
    ∀ q : SlabModel, ((q.1 : ℂ), q.2) ∈ G.source →
      ∃ h : (G ((q.1 : ℂ), q.2)).1 ∈ base,
        c (⟨_, h⟩, (G ((q.1 : ℂ), q.2)).2) = D.slab i q

/-- Agreement at a point depends on the collar coordinates near it only. -/
theorem IsCrossingChart.congr {D : DiscSystem P m} {i : Fin m} {u : ℂ} {c c' : ↥base × ℝ → X}
    (hc : IsCrossingChart D i u c) {W : Set X} (hW : IsOpen W)
    {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) = u) (huW : D.slab i (z, 0) ∈ W)
    (h : ∀ p, c p ∈ W → c' p = c p) : IsCrossingChart D i u c' := by
  obtain ⟨G, κ, hκ, hu, hGs, hGs', harg, hG⟩ := hc
  have hι : IsInducing fun q : SlabModel => ((q.1 : ℂ), q.2) :=
    IsInducing.subtypeVal.prodMap IsInducing.id
  obtain ⟨O, hO, hOW⟩ := hι.isOpen_iff.1 (hW.preimage (D.isOpenEmbedding_slab i).continuous)
  refine ⟨G.restrOpen O hO, κ, hκ, ⟨hu, ?_⟩, hGs.mono inter_subset_left,
    hGs'.mono inter_subset_left, fun x hx => harg x hx.1, fun q hq => ?_⟩
  · have : (z, (0 : ℝ)) ∈ (fun q : SlabModel => ((q.1 : ℂ), q.2)) ⁻¹' O := by rw [hOW]; exact huW
    simpa [hz] using this
  · obtain ⟨hb, he⟩ := hG q hq.1
    have hqW : D.slab i q ∈ W := by
      have : q ∈ (fun q : SlabModel => ((q.1 : ℂ), q.2)) ⁻¹' O := hq.2
      rwa [hOW] at this
    exact ⟨hb, (h _ (he.symm ▸ hqW)).trans he⟩

/-- A change of coordinates of the half-space that keeps the boundary plane restricts to it. -/
theorem exists_boundary_restriction (τ : OpenPartialHomeomorph UpperSpace UpperSpace)
    (hb : ∀ p ∈ τ.source, ((τ p).2 : ℝ) = 0 ↔ (p.2 : ℝ) = 0) :
    ∃ γ : OpenPartialHomeomorph ℂ ℂ,
      γ.source = {a | (a, (⟨0, self_mem_Ici⟩ : Ici (0 : ℝ))) ∈ τ.source} ∧
      ∀ a ∈ γ.source, τ (a, ⟨0, self_mem_Ici⟩) = (γ a, ⟨0, self_mem_Ici⟩) := by
  set o : Ici (0 : ℝ) := ⟨0, self_mem_Ici⟩
  have hι : Continuous fun a : ℂ => (a, o) := by fun_prop
  have h1 : ∀ a, (a, o) ∈ τ.source → τ (a, o) = ((τ (a, o)).1, o) := fun a ha =>
    Prod.ext rfl (Subtype.ext ((hb _ ha).2 rfl))
  have h2 : ∀ a, (a, o) ∈ τ.target → τ.symm (a, o) = ((τ.symm (a, o)).1, o) := fun a ha =>
    Prod.ext rfl (Subtype.ext ((hb _ (τ.map_target ha)).1 (by rw [τ.right_inv ha])))
  refine ⟨{
    toFun := fun a => (τ (a, o)).1
    invFun := fun a => (τ.symm (a, o)).1
    source := {a | (a, o) ∈ τ.source}
    target := {a | (a, o) ∈ τ.target}
    map_source' := fun a ha => by
      show ((τ (a, o)).1, o) ∈ τ.target
      rw [← h1 a ha]
      exact τ.map_source ha
    map_target' := fun a ha => by
      show ((τ.symm (a, o)).1, o) ∈ τ.source
      rw [← h2 a ha]
      exact τ.map_target ha
    left_inv' := fun a ha => by rw [← h1 a ha, τ.left_inv ha]
    right_inv' := fun a ha => by rw [← h2 a ha, τ.right_inv ha]
    open_source := τ.open_source.preimage hι
    open_target := τ.open_target.preimage hι
    continuousOn_toFun := continuous_fst.comp_continuousOn
      (τ.continuousOn.comp hι.continuousOn fun a ha => ha)
    continuousOn_invFun := continuous_fst.comp_continuousOn
      (τ.continuousOn_symm.comp hι.continuousOn fun a ha => ha) }, rfl, fun a ha => h1 a ha⟩

/-- The height, the place along the boundary and the depth, read as a point of the base and a
height. -/
def shuffle : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) where
  toFun p := ((p.1.re : ℂ) + (p.2 : ℂ) * Complex.I, p.1.im)
  invFun p := ((p.1.re : ℂ) + (p.2 : ℂ) * Complex.I, p.1.im)
  left_inv p := by refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
  right_inv p := by refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem contDiff_shuffle :
    ContDiff ℝ ∞ shuffle ∧ ContDiff ℝ ∞ shuffle.symm := by
  have h : ContDiff ℝ ∞ fun p : ℂ × ℝ => ((p.1.re : ℂ) + (p.2 : ℂ) * Complex.I, p.1.im) :=
    ((Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp contDiff_fst)).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).prodMk
      (Complex.imCLM.contDiff.comp contDiff_fst)
  exact ⟨h, h⟩

/-- A linear automorphism of the plane keeping the real axis scales the imaginary part. -/
private theorem exists_im_eq_mul (A : ℂ ≃L[ℝ] ℂ) (hA : ∀ z, (A z).im = 0 ↔ z.im = 0) :
    ∃ κ : ℝ, κ ≠ 0 ∧ ∀ z, (A z).im = κ * z.im := by
  refine ⟨(A Complex.I).im, fun h => by simpa using (hA _).1 h, fun z => ?_⟩
  conv_lhs => rw [← Complex.re_add_im z]
  have h1 : (A (1 : ℂ)).im = 0 := (hA 1).2 Complex.one_im
  rw [show (z.re : ℂ) + (z.im : ℂ) * Complex.I = z.re • (1 : ℂ) + z.im • Complex.I by simp,
    map_add, map_smul, map_smul, Complex.add_im, Complex.smul_im, Complex.smul_im, h1]
  simp
  ring

/-- **A crossing made straight.** Where a set with collar coordinates crosses a rim along the
height an isotopy with small support that fixes the boundary, and a change of the coordinates
there, make the coordinates agree smoothly with those of the slab. -/
theorem exists_keepsSet_crossing [T2Space X] (hPc : IsClosed P)
    (hsub : P ⊆ TopManifold.boundary 3 X) (D : DiscSystem P m) (i : Fin m) {u : ℂ}
    {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) = u) (hu : ‖u‖ = 1)
    (hedge : (u ^ D.sides i).im ≠ 0) {c : ↥base × ℝ → X} (hc : IsBandChart P T base c)
    (hT : D.slab i (z, 0) ∈ T)
    (hax : ∀ᶠ q in 𝓝 ((z, (0 : ℝ)) : SlabModel), ‖(q.1 : ℂ)‖ = 1 →
      (D.slab i q ∈ T ↔ ((q.1 : ℂ) / u).arg = 0))
    {O : Set X} (hO : O ∈ 𝓝 (D.slab i (z, 0))) :
    ∃ (h : I → X ≃ₜ X) (c' : ↥base × ℝ → X), KeepsSet P h ∧
      (∀ t, ∀ x ∈ TopManifold.boundary 3 X, h t x = x) ∧ (∀ t, ∀ x ∉ O, h t x = x) ∧
      IsBandChart P (h 1 '' T) base c' ∧ (∀ p, c p ∉ O → c' p = c p) ∧
      IsCrossingChart D i u c' := by
  set q₀ : SlabModel := (z, 0) with hq₀
  set x := D.slab i q₀ with hx
  set o : Ici (0 : ℝ) := ⟨0, self_mem_Ici⟩ with ho
  set e₀ : UpperSpace := (0, o) with he₀
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  -- the chart of the slab
  obtain ⟨Φr, hrs, hrt, hrΦ, hrΦ'⟩ := exists_rim_chart hu
  have : Nonempty SlabModel := ⟨q₀⟩
  set ej := (D.isOpenEmbedding_slab i).toOpenPartialHomeomorph with hej
  set Φj : OpenPartialHomeomorph X UpperSpace := ej.symm.trans Φr with hΦj
  have hjs : ∀ q, q ∈ Φr.source → D.slab i q ∈ Φj.source ∧ Φj (D.slab i q) = Φr q := fun q hq => by
    have hl : ej.symm (D.slab i q) = q :=
      (D.isOpenEmbedding_slab i).toOpenPartialHomeomorph_left_inv
    refine ⟨⟨?_, show ej.symm (D.slab i q) ∈ Φr.source from hl.symm ▸ hq⟩,
      show Φr (ej.symm (D.slab i q)) = Φr q by rw [hl]⟩
    simp [hej]
  have hjs' : ∀ x' ∈ Φj.source, ∃ q ∈ Φr.source, D.slab i q = x' := fun x' hx' => by
    obtain ⟨h1, h2⟩ := hx'
    obtain ⟨q, -, rfl⟩ : x' ∈ D.slab i '' univ := by simpa [hej] using h1
    refine ⟨q, ?_, rfl⟩
    have hl : ej.symm (D.slab i q) = q :=
      (D.isOpenEmbedding_slab i).toOpenPartialHomeomorph_left_inv
    simpa [hl] using h2
  have hq₀r : q₀ ∈ Φr.source := by rw [hrs]; simp [hq₀, hz, hu0]
  have hΦr0 : Φr q₀ = e₀ := by
    have h := hrΦ q₀ hq₀r
    simp only [hq₀, rimPolar_apply, hz, div_self hu0, Complex.arg_one, norm_one] at h
    exact Prod.ext (by simpa using congrArg Prod.fst h)
      (Subtype.ext (by simpa using congrArg Prod.snd h))
  have hrdepth : ∀ q ∈ Φr.source, ((Φr q).2 : ℝ) = 1 - ‖(q.1 : ℂ)‖ := fun q hq => by
    have h := congrArg Prod.snd (hrΦ q hq)
    simpa [rimPolar_apply, hu] using h
  have hjb : ∀ x' ∈ Φj.source, x' ∈ TopManifold.boundary 3 X ↔ ((Φj x').2 : ℝ) = 0 :=
      fun x' hx' => by
    obtain ⟨q, hq, rfl⟩ := hjs' x' hx'
    rw [D.slab_mem_boundary_iff, (hjs q hq).2, hrdepth q hq, sub_eq_zero, eq_comm]
  -- the chart of the bands
  obtain ⟨y, hy⟩ := hc.range_zero.ge hT
  change c (y, 0) = x at hy
  have hxb : x ∈ TopManifold.boundary 3 X := (D.slab_mem_boundary_iff i _).2
      (by show ‖(z : ℂ)‖ = 1; rw [hz, hu])
  have hfr := mem_frontier_of_mem_boundary hc.isOpenEmbedding (hy ▸ hxb : c (y, 0) ∈ _)
  obtain ⟨ψ₀, hy₀, hy0, hψs, hψs', hψb⟩ := (hc.chart y fun h => hedge (by
    rw [hy] at h
    have := (DiscSystem.mem_edgeEnds_of_slab_mem h.1 h.2).2
    rwa [hz] at this)).resolve_left fun h => hfr.2 h
  set ψ : OpenPartialHomeomorph ℂ ℂ := ψ₀.transHomeomorph (Homeomorph.subRight (ψ₀ y)) with hψ
  have hψa : ∀ w, ψ w = ψ₀ w - ψ₀ y := fun w => rfl
  have hψb' : ∀ w ∈ ψ.source, w ∈ base ↔ 0 ≤ (ψ w).im := fun w hw => by
    rw [hψb w hw, hψa, Complex.sub_im, hy0, sub_zero]
  have hψsm : ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target := by
    refine ⟨hψs.sub contDiffOn_const, ?_⟩
    exact hψs'.comp (contDiff_id.add contDiff_const).contDiffOn fun w hw => hw
  have hψy : ψ y = 0 := by rw [hψa, sub_self]
  obtain ⟨Φb, hbs, hbΦ, hbt, hbΦ'⟩ := exists_halfSpace_chart y ψ hψb'
  have : Nonempty (↥base × ℝ) := ⟨(y, 0)⟩
  set ec := hc.isOpenEmbedding.toOpenPartialHomeomorph with hec
  set Φc : OpenPartialHomeomorph X UpperSpace := ec.symm.trans Φb with hΦc
  have hcs : ∀ p, p ∈ Φb.source → c p ∈ Φc.source ∧ Φc (c p) = Φb p := fun p hp => by
    have hl : ec.symm (c p) = p := hc.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
    refine ⟨⟨?_, show ec.symm (c p) ∈ Φb.source from hl.symm ▸ hp⟩,
      show Φb (ec.symm (c p)) = Φb p by rw [hl]⟩
    simp [hec]
  have hcs' : ∀ x' ∈ Φc.source, ∃ p ∈ Φb.source, c p = x' := fun x' hx' => by
    obtain ⟨h1, h2⟩ := hx'
    obtain ⟨p, -, rfl⟩ : x' ∈ c '' univ := by simpa [hec] using h1
    refine ⟨p, ?_, rfl⟩
    have hl : ec.symm (c p) = p := hc.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
    simpa [hl] using h2
  have hy0b : ((y, (0 : ℝ)) : ↥base × ℝ) ∈ Φb.source := by rw [hbs]; exact hy₀
  have hΦb0 : Φb (y, 0) = e₀ := by
    obtain ⟨h1, h2⟩ := hbΦ _ hy0b
    exact Prod.ext (by rw [h1]; simp [hψy, he₀]) (Subtype.ext (by rw [h2]; simp [hψy, he₀, ho]))
  have hint : ∀ y' : base, (y' : ℂ) ∈ ψ.source → 0 < (ψ y').im → (y' : ℂ) ∈ interior base :=
    fun y' hy' hpos => interior_maximal (s := base)
      (t := ψ.source ∩ ψ ⁻¹' {w | 0 < w.im}) (fun w hw => (hψb' w hw.1).2 (le_of_lt hw.2))
      (ψ.isOpen_inter_preimage (isOpen_lt continuous_const Complex.continuous_im)) ⟨hy', hpos⟩
  have hcb : ∀ x' ∈ Φc.source, x' ∈ TopManifold.boundary 3 X ↔ ((Φc x').2 : ℝ) = 0 :=
      fun x' hx' => by
    obtain ⟨⟨y', v⟩, hp, rfl⟩ := hcs' x' hx'
    have hy' : (y' : ℂ) ∈ ψ.source := by rwa [hbs] at hp
    rw [(hcs _ hp).2, (hbΦ _ hp).2]
    refine ⟨fun h => ?_, fun h => mem_boundary_of_chart hc.isOpenEmbedding hy' h hψb' v⟩
    refine le_antisymm (not_lt.1 fun hpos => ?_) ((hψb' _ hy').1 y'.2)
    exact (mem_frontier_of_mem_boundary hc.isOpenEmbedding h).2 (hint y' hy' hpos)
  have hcT : ∀ p, c p ∈ T ↔ p.2 = 0 := fun p => by
    rw [← hc.range_zero]
    exact ⟨fun ⟨y', h⟩ => congrArg Prod.snd (hc.isOpenEmbedding.injective h).symm,
      fun h => ⟨p.1, by show c (p.1, 0) = c p; rw [← h]⟩⟩
  -- the change of coordinates and its boundary germ
  set τ : OpenPartialHomeomorph UpperSpace UpperSpace := Φj.symm.trans Φc with hτ
  have hτs : ∀ p, p ∈ τ.source ↔ p ∈ Φj.target ∧ Φj.symm p ∈ Φc.source := fun p => Iff.rfl
  have hj0 : Φj.symm e₀ = x := by
    rw [← hΦr0, ← (hjs q₀ hq₀r).2, Φj.left_inv (hjs q₀ hq₀r).1]
  have he₀s : e₀ ∈ τ.source := (hτs _).2
    ⟨by rw [← hΦr0, ← (hjs q₀ hq₀r).2]; exact Φj.map_source (hjs q₀ hq₀r).1,
      by rw [hj0, ← hy]; exact (hcs _ hy0b).1⟩
  have hτ0 : τ e₀ = e₀ := by
    show Φc (Φj.symm e₀) = e₀
    rw [hj0, ← hy, (hcs _ hy0b).2, hΦb0]
  have hτb : ∀ p ∈ τ.source, ((τ p).2 : ℝ) = 0 ↔ (p.2 : ℝ) = 0 := fun p hp => by
    obtain ⟨h1, h2⟩ := (hτs p).1 hp
    show ((Φc (Φj.symm p)).2 : ℝ) = 0 ↔ _
    rw [← hcb _ h2, hjb _ (Φj.map_target h1), Φj.right_inv h1]
  obtain ⟨γ, hγs, hγ⟩ := exists_boundary_restriction τ hτb
  have hγ0s : (0 : ℂ) ∈ γ.source := by rw [hγs]; exact he₀s
  have hγ0 : γ 0 = 0 := congrArg Prod.fst ((hγ 0 hγ0s).symm.trans hτ0)
  have hγax : ∀ᶠ a in 𝓝 (0 : ℂ), (γ a).im = 0 ↔ a.im = 0 := by
    have hcont : ContinuousAt (fun a : ℂ => Φr.symm (a, o)) 0 :=
      ContinuousAt.comp (g := Φr.symm) (Φr.continuousAt_symm (by
        rw [show ((0 : ℂ), o) = Φr q₀ from hΦr0.symm]; exact Φr.map_source hq₀r)) (by fun_prop)
    have hlim : Tendsto (fun a : ℂ => Φr.symm (a, o)) (𝓝 0) (𝓝 q₀) := by
      have := hcont.tendsto
      rwa [show ((0 : ℂ), o) = Φr q₀ from hΦr0.symm, Φr.left_inv hq₀r] at this
    have htgt : ∀ᶠ a in 𝓝 (0 : ℂ), (a, o) ∈ Φr.target :=
      ((Continuous.prodMk_left o).tendsto (0 : ℂ)).eventually (Φr.open_target.mem_nhds (by
        rw [show ((0 : ℂ), o) = Φr q₀ from hΦr0.symm]; exact Φr.map_source hq₀r))
    filter_upwards [γ.open_source.mem_nhds hγ0s, hlim.eventually hax, htgt] with a ha hq htg
    set q := Φr.symm (a, o) with hqdef
    have hqs : q ∈ Φr.source := Φr.map_target htg
    have hΦq : Φr q = (a, o) := Φr.right_inv htg
    have hqn : ‖(q.1 : ℂ)‖ = 1 := by
      have := hrdepth q hqs
      rw [hΦq] at this
      change (0 : ℝ) = _ at this
      linarith
    have hθ : ((q.1 : ℂ) / u).arg = a.im := by
      have h := congrArg (fun p => p.1.im) (hrΦ q hqs)
      rw [hΦq] at h
      simpa [rimPolar_apply] using h.symm
    have hxq : Φj.symm (a, o) = D.slab i q := by
      rw [← hΦq, ← (hjs q hqs).2, Φj.left_inv (hjs q hqs).1]
    have ha' : (a, o) ∈ τ.source := by rwa [hγs] at ha
    obtain ⟨p, hp, hpq⟩ := hcs' _ ((hτs _).1 ha').2
    have hτa : τ (a, o) = Φb p := by
      show Φc (Φj.symm (a, o)) = _
      rw [← hpq, (hcs p hp).2]
    have hγi : (γ a).im = p.2 := by
      rw [show γ a = (Φb p).1 from congrArg Prod.fst ((hγ a ha).symm.trans hτa), (hbΦ p hp).1]
      simp
    rw [hγi, ← hcT, hpq, hxq, hq hqn, hθ]
  -- the change of the collar coordinates
  have hVo : IsOpen (Φb.target ∩ Φb.symm ⁻¹' (c ⁻¹' interior O)) :=
    Φb.isOpen_inter_preimage_symm (isOpen_interior.preimage hc.isOpenEmbedding.continuous)
  have hV0 : e₀ ∈ Φb.target ∩ Φb.symm ⁻¹' (c ⁻¹' interior O) :=
    ⟨hΦb0 ▸ Φb.map_source hy0b, by
      show c (Φb.symm e₀) ∈ interior O
      rw [← hΦb0, Φb.left_inv hy0b, hy]
      exact mem_interior_iff_mem_nhds.2 hO⟩
  obtain ⟨ρ, hρ, hρV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hVo.mem_nhds hV0)
  obtain ⟨A, k, hA, hkc, hk0, hkax, ⟨C, hC, hCρ, hCout⟩, hkA⟩ :=
    Topology.exists_isotopy_eventually_axis γ hγ0s hγ0 hγax (closedBall_mem_nhds 0 hρ)
  obtain ⟨κ, hκ, hκA⟩ := exists_im_eq_mul A hA
  obtain ⟨g, s, hgc, hg0, hgk, hs0, hgout⟩ := exists_damped_isotopy hkc hk0 hC hCout hρ
  set C' : Set UpperSpace := C ×ˢ ((fun b : Ici (0 : ℝ) => (b : ℝ)) ⁻¹' Icc 0 ρ)
  have hC'c : IsCompact C' := hC.prod ((IsInducing.subtypeVal.isCompact_preimage_iff
    fun b hb => ⟨⟨b, hb.1⟩, rfl⟩).2 isCompact_Icc)
  have hC'V : C' ⊆ Φb.target ∩ Φb.symm ⁻¹' (c ⁻¹' interior O) := fun p hp => hρV <| by
    have h1 := mem_closedBall_zero_iff.1 (hCρ hp.1)
    have h2 : |(p.2 : ℝ)| ≤ ρ := abs_le.2 ⟨by linarith [p.2.2.out], hp.2.2⟩
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Complex.dist_eq, Subtype.dist_eq, Real.dist_eq]
    exact ⟨by simpa [he₀] using h1, by simpa [he₀, ho] using h2⟩
  obtain ⟨K, -, -, hKs, hKout⟩ := exists_chart_isotopy Φb hgc hg0 hC'c
    (fun p hp => (hC'V hp).1) hgout
  have hKzero : ∀ p : ↥base × ℝ, (K 1 p).2 = 0 ↔ p.2 = 0 := fun p => by
    by_cases hp : p ∈ Φb.source
    · obtain ⟨hp', he⟩ := hKs 1 p hp
      have h2 : ∀ r ∈ Φb.source, r.2 = (Φb r).1.im := fun r hr => by
        rw [(hbΦ r hr).1]; simp
      rw [h2 _ hp', h2 _ hp, he, hgk]
      exact hkax _ _
    · rw [hKout 1 p fun ⟨w, hw, hwp⟩ => hp (hwp ▸ Φb.map_target (hC'V hw).1)]
  have hKfix : ∀ p, c p ∉ O → K 1 p = p := fun p hp => hKout 1 p fun ⟨w, hw, hwp⟩ =>
    hp (interior_subset (hwp ▸ (hC'V hw).2))
  set c₁ : ↥base × ℝ → X := c ∘ K 1
  have hc₁ : IsBandChart P T base c₁ := by
    refine ⟨hc.isCompact, hc.isOpenEmbedding.comp (K 1).isOpenEmbedding, ?_, fun y' hy' => ?_,
      hc.exists_circles⟩
    · rw [← hc.range_zero]
      apply Subset.antisymm
      · rintro _ ⟨w, rfl⟩
        exact ⟨(K 1 (w, 0)).1, by
          show c ((K 1 (w, 0)).1, 0) = c (K 1 (w, 0))
          exact congrArg c (Prod.ext rfl ((hKzero (w, 0)).2 rfl).symm)⟩
      · rintro _ ⟨w, rfl⟩
        have h0 : ((K 1).symm (w, 0)).2 = 0 := (hKzero _).1 (by rw [(K 1).apply_symm_apply])
        refine ⟨((K 1).symm (w, 0)).1, ?_⟩
        show c (K 1 (((K 1).symm (w, 0)).1, 0)) = c (w, 0)
        rw [show (((K 1).symm (w, 0)).1, (0 : ℝ)) = (K 1).symm (w, 0) from Prod.ext rfl h0.symm,
          (K 1).apply_symm_apply]
    · by_cases hs : ((y', (0 : ℝ)) : ↥base × ℝ) ∈ Φb.source
      · have hy's : (y' : ℂ) ∈ ψ.source := by rwa [hbs] at hs
        rcases ((hψb' _ hy's).1 y'.2).eq_or_lt with h | h
        · exact .inr ⟨ψ, hy's, h.symm, hψsm.1, hψsm.2, hψb'⟩
        · exact .inl (hint y' hy's h)
      · refine hc.chart y' fun h => hy' ?_
        show c (K 1 (y', 0)) ∈ _
        rw [hKout 1 _ fun ⟨w, hw, hwp⟩ => hs (hwp ▸ Φb.map_target (hC'V hw).1)]
        exact h
  -- the isotopy fixing the boundary
  set Aid : UpperSpace ≃ₜ UpperSpace := A.toHomeomorph.prodCongr (Homeomorph.refl _) with hAid
  obtain ⟨N, hNA, hN, h0N⟩ := _root_.eventually_nhds_iff.1 hkA
  set Gm : OpenPartialHomeomorph UpperSpace UpperSpace :=
    (τ.transHomeomorph ((g 1).symm.trans Aid.symm)).restrOpen (Prod.fst ⁻¹' N)
      (hN.preimage continuous_fst) with hGm
  have hGa : ∀ p, Gm p = Aid.symm ((g 1).symm (τ p)) := fun p => rfl
  have hGs : ∀ p, p ∈ Gm.source → p ∈ τ.source ∧ p.1 ∈ N := fun p hp => hp
  have hgsnd : ∀ t p, ((g t).symm p).2 = p.2 := fun t p => by
    have := congrArg Prod.snd (hgk t ((g t).symm p))
    simpa using this.symm
  have hfix : ∀ p ∈ Gm.source, (p.2 : ℝ) = 0 → Gm p = p := fun p hp hp0 => by
    obtain ⟨hps, hpN⟩ := hGs p hp
    obtain ⟨a, b⟩ := p
    obtain rfl : b = o := Subtype.ext hp0
    rw [hGa, Homeomorph.symm_apply_eq, Homeomorph.symm_apply_eq, hgk,
      hγ a (by rw [hγs]; exact hps), ← hNA a hpN]
    show _ = (k (s 1 ((o : Ici (0 : ℝ)) : ℝ)) (A a), o)
    rw [show ((o : Ici (0 : ℝ)) : ℝ) = 0 from rfl, hs0]
  have he₀G : e₀ ∈ Gm.source := ⟨he₀s, h0N⟩
  obtain ⟨η, hηc, hη0, hηfix, ⟨Kη, hKη, hKηO, hηout⟩, hη1⟩ :=
    Topology.exists_isotopy_eventually_inverse Gm (e := (0 : ℂ)) he₀G hfix
      (fun p hp h => (hτb p (hGs p hp).1).1 (by
        rw [hGa] at h
        simpa [hAid, hgsnd] using h))
      (O := Φj.target ∩ Φj.symm ⁻¹' interior O)
      ((Φj.isOpen_inter_preimage_symm isOpen_interior).mem_nhds
        ⟨((hτs _).1 he₀s).1, by
          show Φj.symm e₀ ∈ interior O
          rw [hj0]; exact mem_interior_iff_mem_nhds.2 hO⟩)
  obtain ⟨R, hR⟩ := hKη.isBounded.subset_ball e₀
  set B : Set UpperSpace := closedBall (0 : ℂ) R ×ˢ ((fun b : Ici (0 : ℝ) => (b : ℝ)) ⁻¹' Icc 0 R)
  have hballc : IsCompact B := (isCompact_closedBall _ _).prod
    ((IsInducing.subtypeVal.isCompact_preimage_iff fun b hb => ⟨⟨b, hb.1⟩, rfl⟩).2 isCompact_Icc)
  have hsubB : ball e₀ R ⊆ B := fun p hp => by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Subtype.dist_eq, Real.dist_eq] at hp
    refine ⟨mem_closedBall.2 hp.1.le, p.2.2, ?_⟩
    have := lt_of_abs_lt hp.2
    simp only [he₀, ho, sub_zero] at this
    exact this.le
  have hηinv : Continuous fun p : I × UpperSpace => (η p.1).symm p.2 :=
    KhovanovRozansky.IsotopyCalculus.continuous_symm_of_fixes η hηc isOpen_ball hballc
      hsubB fun t q hq => hηout t q fun h => hq (hR h)
  obtain ⟨h, hhc, hh0, hhs, hhout⟩ := exists_chart_isotopy Φj (g := fun t => (η t).symm) hηinv
    (by show (η 0).symm = _; rw [hη0]; rfl) hKη (fun p hp => (hKηO hp).1)
    fun t p hp => by rw [Homeomorph.symm_apply_eq, hηout t p hp]
  have hhO : ∀ t, ∀ x' ∉ O, h t x' = x' := fun t x' hx' => hhout t x' fun ⟨w, hw, hwx⟩ =>
    hx' (interior_subset (hwx ▸ (hKηO hw).2))
  have hhb : ∀ t, ∀ x' ∈ TopManifold.boundary 3 X, h t x' = x' := fun t x' hx' => by
    by_cases hs : x' ∈ Φj.source
    · obtain ⟨h1, h2⟩ := hhs t x' hs
      refine Φj.injOn h1 hs ?_
      rw [h2, Homeomorph.symm_apply_eq, hηfix t _ ((hjb x' hs).1 hx')]
    · exact hhout t x' fun ⟨w, hw, hwx⟩ => hs (hwx ▸ Φj.map_target (hKηO hw).1)
  have hhK : KeepsSet P h := keepsSet_of_frontier hPc hsub hhc hh0 fun t x' => by
    refine ⟨fun hm => ?_, fun hm => by rwa [hhb t x' (hsub hm.1)]⟩
    have := hhb t _ (hsub hm.1)
    rwa [(h t).injective this] at hm
  refine ⟨h, h 1 ∘ c₁, hhK, hhb, hhO, hc₁.map (h 1)
    (mem_curves_iff_of_image_eq (h 1) (hhK.2.2 1)), fun p hp => ?_, ?_⟩
  · show h 1 (c (K 1 p)) = c p
    rw [hKfix p hp, hhO 1 _ hp]
  -- the agreement
  have hGm0 : Gm e₀ = e₀ := hfix e₀ he₀G rfl
  have hsymm : Tendsto Gm.symm (𝓝 e₀) (𝓝 e₀) := by
    have h1 := Gm.continuousAt_symm (show e₀ ∈ Gm.target from hGm0 ▸ Gm.map_source he₀G)
    have h2 : Gm.symm e₀ = e₀ := by
      conv_lhs => rw [← hGm0]
      exact Gm.left_inv he₀G
    have := h1.tendsto
    rwa [h2] at this
  have hη10 : η 1 e₀ = e₀ := hηfix 1 e₀ rfl
  have hev : ∀ᶠ p in 𝓝 e₀, η 1 p ∈ Gm.source ∧ Gm (η 1 p) = p ∧ p ∈ Φr.target ∧
      Aid p ∈ Φb.target := by
    filter_upwards [Gm.open_target.mem_nhds (show e₀ ∈ Gm.target from hGm0 ▸ Gm.map_source he₀G),
      hsymm.eventually hη1,
      Φr.open_target.mem_nhds (show e₀ ∈ Φr.target from hΦr0 ▸ Φr.map_source hq₀r),
      (Φb.open_target.preimage Aid.continuous).mem_nhds (show Aid e₀ ∈ Φb.target by
        rw [show Aid e₀ = e₀ from Prod.ext (map_zero A) rfl]
        exact hΦb0 ▸ Φb.map_source hy0b)] with p hp hp' hp'' hp'''
    rw [Gm.right_inv hp] at hp'
    rw [hp']
    exact ⟨Gm.map_target hp, Gm.right_inv hp, hp'', hp'''⟩
  have hΦr' : Tendsto Φr (𝓝 q₀) (𝓝 e₀) := hΦr0 ▸ (Φr.continuousAt hq₀r).tendsto
  obtain ⟨W, hWev, hW, hq₀W⟩ := _root_.eventually_nhds_iff.1
    ((hΦr'.eventually hev).and (Φr.open_source.eventually_mem hq₀r))
  have hι : IsInducing fun q : SlabModel => ((q.1 : ℂ), q.2) :=
    IsInducing.subtypeVal.prodMap IsInducing.id
  obtain ⟨O₀, hO₀, hO₀W⟩ := hι.isOpen_iff.1 hW
  set AR : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ) :=
    ((rimPolar u hu0).transHomeomorph
      ((A.toHomeomorph.prodCongr (Homeomorph.refl ℝ)).trans shuffle)).trans
      (ψ.symm.prod (OpenPartialHomeomorph.refl ℝ)) with hAR
  have hARa : ∀ w, AR w = (ψ.symm (((A (rimPolar u hu0 w).1).re : ℂ) +
      ((rimPolar u hu0 w).2 : ℂ) * Complex.I), (A (rimPolar u hu0 w).1).im) := fun w => rfl
  obtain ⟨hrp, hrp'⟩ := contDiffOn_rimPolar u hu0
  refine ⟨AR.restrOpen O₀ hO₀, κ, hκ, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_, fun w hw => ?_, fun q hq => ?_⟩
  · show (u, (0 : ℝ)) ∈ (rimPolar u hu0).source
    simp [rimPolar, hu0]
  · show (((A (rimPolar u hu0 (u, 0)).1).re : ℂ) + ((rimPolar u hu0 (u, 0)).2 : ℂ) * Complex.I,
      (A (rimPolar u hu0 (u, 0)).1).im) ∈ ψ.target ×ˢ univ
    refine ⟨?_, trivial⟩
    have : ψ y ∈ ψ.target := ψ.map_source hy₀
    rw [hψy] at this
    simpa [rimPolar_apply, hu0, div_self] using this
  · have : q₀ ∈ (fun q : SlabModel => ((q.1 : ℂ), q.2)) ⁻¹' O₀ := by rw [hO₀W]; exact hq₀W
    simpa [hq₀, hz] using this
  · exact (((hψsm.2.comp contDiff_fst.contDiffOn fun w hw => hw.1).prodMk
      contDiff_snd.contDiffOn).comp ((contDiff_shuffle.1.comp
        ((A.contDiff.comp contDiff_fst).prodMk contDiff_snd)).comp_contDiffOn hrp |>.mono
          fun w hw => hw.1.1) fun w hw => hw.1.2).congr fun w _ => rfl
  · exact (hrp'.comp (((A.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd).comp
      contDiff_shuffle.2 |>.comp_contDiffOn ((hψsm.1.comp contDiff_fst.contDiffOn
        fun w hw => hw.1.1.1).prodMk contDiff_snd.contDiffOn)) fun w hw => hw.1.2).congr fun w _ =>
            rfl
  · show (A (rimPolar u hu0 w).1).im = κ * _
    rw [hκA, rimPolar_apply]
    simp
  · have hqW : q ∈ W := by
      have : q ∈ (fun q : SlabModel => ((q.1 : ℂ), q.2)) ⁻¹' O₀ := hq.2
      rwa [hO₀W] at this
    obtain ⟨⟨hp1, hp2, hp3, hp4⟩, hqs⟩ := hWev q hqW
    set p := Φr q with hp
    set r := Φb.symm (Aid p) with hr
    have hrs' : r ∈ Φb.source := Φb.map_target hp4
    have hcoords := hbΦ' (Aid p) hp4
    have hpR : (p.1, ((p.2 : ℝ))) = rimPolar u hu0 ((q.1 : ℂ), q.2) := hrΦ q hqs
    have e1 : p.1 = (rimPolar u hu0 ((q.1 : ℂ), q.2)).1 := congrArg Prod.fst hpR
    have e2 : (p.2 : ℝ) = (rimPolar u hu0 ((q.1 : ℂ), q.2)).2 := congrArg Prod.snd hpR
    have hG1 : (AR ((q.1 : ℂ), q.2)).1 = (r.1 : ℂ) := by
      rw [hcoords.2, hARa, ← e1, ← e2]
      rfl
    have hG2 : (AR ((q.1 : ℂ), q.2)).2 = r.2 := by
      rw [hcoords.1, hARa, ← e1]
      rfl
    refine ⟨show (AR ((q.1 : ℂ), q.2)).1 ∈ base by rw [hG1]; exact r.1.2, ?_⟩
    have hrr : ((⟨(AR ((q.1 : ℂ), q.2)).1, by rw [hG1]; exact r.1.2⟩ : base),
        (AR ((q.1 : ℂ), q.2)).2) = r := Prod.ext (Subtype.ext hG1) hG2
    refine (congrArg (h 1 ∘ c₁) hrr).trans ?_
    show h 1 (c (K 1 r)) = D.slab i q
    obtain ⟨hKr, hKr'⟩ := hKs 1 r hrs'
    have hτp : τ (η 1 p) = g 1 (Aid p) := by
      have h1 := hp2
      rw [hGa, Homeomorph.symm_apply_eq, Homeomorph.symm_apply_eq] at h1
      exact h1
    obtain ⟨hη1t, hη1s⟩ := (hτs _).1 (hGs _ hp1).1
    obtain ⟨r', hr', hcr'⟩ := hcs' _ hη1s
    have hrr' : r' = K 1 r := Φb.injOn hr' hKr (by
      rw [hKr', hr, Φb.right_inv hp4, ← hτp]
      show _ = Φc (Φj.symm (η 1 p))
      rw [← hcr', (hcs r' hr').2])
    rw [← hrr', hcr']
    obtain ⟨hjη, hjη'⟩ := hhs 1 _ (Φj.map_target hη1t)
    refine Φj.injOn hjη (hjs q hqs).1 ?_
    rw [hjη', Φj.right_inv hη1t, (hjs q hqs).2, Homeomorph.symm_apply_apply]

end SkeinStructure.Guts

end
