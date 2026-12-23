/-
Conically smooth open embeddings, read in charts.
-/
import Canon.Lemmas.Topology.Conical.EmbeddingImage
import Canon.Lemmas.Topology.Conical.EmptyLink
import Canon.Lemmas.Topology.Conical.Generation.LocallyBasic
import Canon.Topology.Stratified.Conical.BasicEmbedding

/-!
# Conically smooth open embeddings, read in charts

Conically smooth maps of spaces have their derivatives along the cone-locus by joint limits in time
and tangent, the open embeddings of basics by limits for each tangent by itself.  So a conically
smooth isomorphism of a basic onto an open part of another one is an open embedding of basics, and a
conically smooth open embedding of spaces is one in every pair of charts.

## Main results

* `Checks.ConicalBasicEmbedding.isConicallySmoothBasicEmbedding`
* `Checks.ConicalBasicEmbedding.isConicallySmoothBasicEmbedding_of_charts`
-/

open Set Filter Topology
open scoped NNReal

noncomputable section

namespace Checks.ConicalBasicEmbedding

/-- After a map with a derivative for each tangent by itself, one with joint derivatives gives a map
with a derivative for each tangent by itself. -/
theorem conicallyContDiffAt_comp {Y Z Q : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace Q] {k : ℕ} :
    ∀ {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
      [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {V : Set (F × OpenCone Z)}
      {g : E × OpenCone Y → F × OpenCone Z} {h : F × OpenCone Z → G × OpenCone Q},
      ConicallyContDiffAlong k F G V h → ConicallyContDiffAt k E F g → (∀ x, g x ∈ V) →
        ConicallyContDiffAt k E G (h ∘ g) := by
  induction k with
  | zero => exact fun hh hg hV => ContinuousOn.comp_continuous hh hg hV
  | succ k ih =>
    intro E F G _ _ _ _ _ _ V g h hh hg hV
    obtain ⟨hgl, Dg, hgD, hglim⟩ := hg
    obtain ⟨-, hhl, Dh, hhD, hhlim⟩ := hh
    have hbase : ∀ p, ((g (p, OpenCone.apex)).1, OpenCone.apex) = g (p, OpenCone.apex) :=
      fun p => Prod.ext rfl (hgl p).symm
    have hbV : ∀ p, ((g (p, OpenCone.apex)).1, OpenCone.apex) ∈ V := fun p => by
      rw [hbase]
      exact hV _
    have hmem : ∀ x, ((Dg x).1.1, OpenCone.apex) ∈ V := fun x => by
      rw [(hglim x).1]
      exact hbV _
    refine ⟨fun p => ?_, Dh ∘ Dg, ih hhD hgD hmem, fun x => ⟨?_, ?_⟩⟩
    · rw [Function.comp_apply, ← hbase]
      exact hhl _ (hbV p)
    · rw [Function.comp_apply, (hhlim _ (hmem x)).1, (hglim x).1, hbase, Function.comp_apply]
    · let q : ℝ≥0 → ℝ≥0 × ((F × F) × OpenCone Z) := fun t =>
        (t, (((g (x.1.1, OpenCone.apex)).1, (coneQuotient g (t, x)).1), (coneQuotient g (t, x)).2))
      have hq : Tendsto q (𝓝[>] 0) (𝓝 (0, Dg x)) := by
        have h1 := (continuous_fst.tendsto _).comp (hglim x).2
        have h2 := (continuous_snd.tendsto _).comp (hglim x).2
        refine (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds ?_
        refine Tendsto.prodMk_nhds (Tendsto.prodMk_nhds ?_ h1) h2
        rw [(hglim x).1]
        exact tendsto_const_nhds
      refine ((hhlim (Dg x) (hmem x)).2.comp (tendsto_nhdsWithin_iff.2 ⟨hq, ?_⟩)).congr' ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        refine ⟨ht, hbV x.1.1, ?_⟩
        rw [(ConicallyContDiffAlong.coneQuotient_comp g h (t, x) ht (hgl _)).1]
        exact hV _
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact (ConicallyContDiffAlong.coneQuotient_comp g h (t, x) ht (hgl _)).2.symm

/-- The identity has derivatives for each tangent by itself. -/
theorem conicallyContDiffAt_id {Y : Type} [TopologicalSpace Y] {k : ℕ} :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E],
      ConicallyContDiffAt k E E (id : E × OpenCone Y → E × OpenCone Y) := by
  induction k with
  | zero => exact fun {E} _ _ => continuous_id
  | succ k ih =>
    intro E _ _
    refine ⟨fun _ => rfl, id, ih, fun x => ⟨rfl, tendsto_const_nhds.congr' ?_⟩⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (t : ℝ) ≠ 0 := (NNReal.coe_pos.2 ht).ne'
    simp [coneQuotient, coneRay, OpenCone.scale_scale, ht', (show 0 < t from ht).ne']

/-- A conically smooth isomorphism of a basic onto an open part of another one, over a map of the
posets which keeps the strata apart, is a conically smooth open embedding of basics. -/
theorem isConicallySmoothBasicEmbedding {Y Z : ConicallySmoothStratifiedSpace}
    [CompactSpace Y.carrier] [CompactSpace Z.carrier] {i j : ℕ}
    {g : EuclideanSpace ℝ (Fin i) × OpenCone Y.carrier →
      EuclideanSpace ℝ (Fin j) × OpenCone Z.carrier}
    (hs : IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin i)) Y.toStratifiedSpace)
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin j)) Z.toStratifiedSpace) g)
    (hg : conicallySmoothLevel.IsSmoothOpenEmbedding Y.str Z.str (EuclideanSpace ℝ (Fin i))
      (EuclideanSpace ℝ (Fin j)) g) : IsConicallySmoothBasicEmbedding Y Z g := by
  obtain ⟨-, G, hG, -⟩ := id hs
  have hGg : ∀ z, Z.toStratifiedSpace.openConeStrat (g z).2 =
      G.base (Y.toStratifiedSpace.openConeStrat z.2) := fun z => hG ▸ G.comm z
  have hcone : ∀ z, (g z).2 = OpenCone.apex →
      z.2 = OpenCone.apex ∧ ∀ p, (g (p, OpenCone.apex)).2 = OpenCone.apex := fun z hz => by
    have hbot : ∀ p, Z.toStratifiedSpace.openConeStrat (g (p, OpenCone.apex)).2 =
        Z.toStratifiedSpace.openConeStrat (g z).2 := fun p => by
      rw [hGg, hGg]
      refine le_antisymm (monotone_of_continuous_withUpper G.base.continuous
        (show (⊥ : WithBot Y.toStratifiedSpace.poset) ≤ _ from bot_le)) ?_
      rw [← hGg, hz]
      exact show (⊥ : WithBot Z.toStratifiedSpace.poset) ≤ _ from bot_le
    refine ⟨hs.snd_eq_apex (p := 0) (hbot 0).symm, fun p => ?_⟩
    rcases OpenCone.eq_apex_or_eq_mk (g (p, OpenCone.apex)).2 with h | ⟨t, y, ht, h⟩
    · exact h
    · have hp := hbot p
      rw [h, hz, StratifiedSpace.openConeStrat_mk _ ht.ne'] at hp
      exact absurd (congrArg WithUpper.ofUpper hp) WithBot.coe_ne_bot
  refine ⟨hs, fun ψ hψ => ⟨fun x hx => ψ.snd_coneChart_ne_apex x (hcone _ hx).1, ?_⟩,
    fun ⟨p, hp⟩ k => ?_, fun hne χ hχ ω hω hωk g' hg' hl k => ?_, hg.2.2⟩
  · have hc := isOpenEmbedding_coneChart ψ (Y.str.isOpenEmbedding_map hψ)
      (EuclideanSpace ℝ (Fin i))
    refine ⟨hg.1.comp hc, hg.2.1.comp (smoothOn_coneChart Y.str hψ _ univ) (mapsTo_univ _ _),
      fun h hh => ?_⟩
    have : Nonempty (EuclideanSpace ℝ (Fin i) × OpenCone Y.carrier) := ⟨(0, OpenCone.apex)⟩
    have hinv := Function.leftInverse_invFun hg.1.injective
    have heq : EqOn (ψ.coneChart _ ∘ h ∘ g) id
        (range (ψ.coneChart (EuclideanSpace ℝ (Fin i)))) := by
      rintro _ ⟨z, rfl⟩
      exact congrArg _ (hh z)
    have hr : conicallySmoothLevel.SmoothOn Y.str ψ.str (EuclideanSpace ℝ (Fin i)) _
        (range (ψ.coneChart _)) (h ∘ g) :=
      .of_source (hc.isEmbedding.continuousOn_iff.2 (continuousOn_id.congr heq))
        (fun p hp => ψ.apex_notMem_range_coneChart p hp)
        fun χ hχ => smoothOn_coneCoordinates Y.str hχ hψ _ _ _ fun z hz => heq hz
    refine (hr.comp ((hg.2.2 _ hinv).mono (range_comp_subset_range _ _)) ?_).congr ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨z, (hinv _).symm⟩
    · rintro _ ⟨z, rfl⟩
      exact congrArg (h ∘ g) (hinv _).symm
  · refine conicallyContDiffAt_comp (V := univ) (.of_local isOpen_univ
      hg.1.continuous.continuousOn fun q _ => ?_) conicallyContDiffAt_id fun _ => mem_univ _
    obtain ⟨W, hW, hqW, hk⟩ := hg.2.1.exists_along q (mem_univ _) ((hcone _ hp).2 q)
    exact ⟨W, hW, hqW, hk k⟩
  · have hχi := isOpenEmbedding_coneChart χ (Z.str.isOpenEmbedding_map hχ)
      (EuclideanSpace ℝ (Fin j))
    have hgω : g' = coneCoordinates χ g ∘ ω := funext fun x => hχi.injective
      ((congrFun hg' x).trans (eqOn_coneCoordinates χ g ⟨g' x, congrFun hg' x⟩).symm)
    have hsm := hg.2.1
    rw [ConicalLevel.SmoothOn.eq_1] at hsm
    have hh := hsm.2.2.2 χ hχ (coneCoordinates χ g) fun x hx => eqOn_coneCoordinates χ g hx.2
    rw [hgω] at hl ⊢
    refine conicallyContDiffAt_comp (.of_local (isOpen_univ.inter (hχi.isOpen_range.preimage
      hg.1.continuous)) hh.continuousOn fun q hq => ?_) (hωk k)
        fun x => ⟨mem_univ _, g' x, congrFun hg' x⟩
    have hstr : ∀ y, y ∈ g ⁻¹' range (χ.coneChart _) →
        Z.toStratifiedSpace.openConeStrat (g y).2 =
          WithUpper.toUpper ((WithUpper.ofUpper (Z.toStratifiedSpace.strat (χ.map
            ((coneCoordinates χ g y).1.2.2, (coneCoordinates χ g y).2))) :
              Z.toStratifiedSpace.poset) : WithBot Z.toStratifiedSpace.poset) := fun y hy => by
      rw [← eqOn_coneCoordinates χ g hy]
      exact StratifiedSpace.openConeStrat_mk _ (Real.toNNReal_pos.2 (Real.exp_pos _)).ne' _
    have hω0 : (ω (0, OpenCone.apex)).2 = OpenCone.apex := (hωk 1).1 0
    have hq0 : (coneCoordinates χ g (q, OpenCone.apex)).2 = OpenCone.apex := by
      have h := (hstr _ hq.2).symm.trans (((hGg _).trans (by rw [hω0])).trans
        ((hGg (ω (0, OpenCone.apex))).symm.trans (hstr _ ⟨g' _, congrFun hg' _⟩)))
      have h0 := hl 0
      rw [Function.comp_apply] at h0
      rw [h0] at h
      exact (Z.str.isStratifiedOpenEmbedding_map hχ).snd_eq_apex (WithUpper.ofUpper.injective
        (WithBot.coe_injective (congrArg WithUpper.ofUpper h)))
    obtain ⟨W, hW, hqW, hk⟩ := hh.exists_along q hq hq0
    exact ⟨W, hW, hqW, hk k⟩

/-- A conically smooth open embedding of spaces is in every pair of charts between which it is
defined a conically smooth open embedding of basics, if it lies there over a map of the posets which
keeps the strata apart. -/
theorem isConicallySmoothBasicEmbedding_of_charts {X Y : ConicallySmoothStratifiedSpace}
    {f : X.carrier → Y.carrier} (hf : IsConicallySmoothOpenEmbedding f)
    {φ : BasicChart ConicallySmoothStructure X.toStratifiedSpace} (hφ : φ ∈ X.charts)
    {ψ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace} (hψ : ψ ∈ Y.charts)
    [CompactSpace φ.link.carrier] [CompactSpace ψ.link.carrier]
    {g : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier →
      EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier}
    (hg : ψ.map ∘ g = f ∘ φ.map)
    (hs : IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin φ.dim)) φ.link)
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin ψ.dim)) ψ.link) g) :
    IsConicallySmoothBasicEmbedding ⟨φ.link, φ.str⟩ ⟨ψ.link, ψ.str⟩ g := by
  have hψi := (Y.str.isOpenEmbedding_map hψ).injective
  refine isConicallySmoothBasicEmbedding hs ⟨hs.1, ?_, fun h hh => ?_⟩
  · exact (hf.1.1.smoothOn hφ hψ fun x _ => congrFun hg x).mono
      fun x _ => ⟨g x, congrFun hg x⟩
  · obtain ⟨he, -, -, hk⟩ := hf.isOpenEmbeddingFamily (Fin 0 → ℝ)
    obtain ⟨k, hkf⟩ := exists_inverse he fun _ => φ.map (0, OpenCone.apex)
    have hval : ∀ t u, k (t, ψ.map (g u)) = φ.map u := fun t u => by
      rw [show ψ.map (g u) = f (φ.map u) from congrFun hg u]
      exact hkf (t, φ.map u)
    refine (hk k hkf ψ hψ φ hφ (fun w => h (w.1.2, w.2)) ?_).comp
      (Conical.smoothOn_base ψ.str (U := range g)
        (u := fun p : EuclideanSpace ℝ (Fin ψ.dim) => ((0 : Fin 0 → ℝ), p)) isOpen_univ
        (contDiff_const.prodMk contDiff_id).contDiffOn (mapsTo_univ _ _)) ?_
    · rintro ⟨⟨t, p⟩, c⟩ ⟨⟨⟨t', x⟩, hx⟩, u, hu⟩
      have hxu : φ.map u = x := hu.trans ((congrArg k hx.symm).trans (hkf (t', x)))
      have hgu : g u = (p, c) := hψi ((congrFun hg u).trans
        ((congrArg f hxu).trans (congrArg Prod.snd hx)))
      exact (congrArg φ.map ((congrArg h hgu.symm).trans (hh u))).trans hu
    · rintro _ ⟨u, rfl⟩
      exact ⟨⟨(0, φ.map u), Prod.ext rfl (congrFun hg u).symm⟩, u, (hval 0 u).symm⟩

end Checks.ConicalBasicEmbedding
