/-
Continuous functions on compact sets of curves are continued to all maps.
-/
import Canon.Lemmas.BareCurves.ContinuousAlong
import Canon.Lemmas.BareCurves.FiniteSolutions
import Canon.Lemmas.BareCurves.Sheets.SeparateCurves

/-!
# Continuation of functions of curves

A continuous function on a compact set of curves is the restriction of a function of all maps that
is continuous along nearly holomorphic maps, since such functions separate curves that are not
isomorphic.

## Main results

* `BareCurves.exists_tendsto_eq`: Tietze's theorem for compact sets of curves.
* `BareCurves.exists_tendsto_eq_of_isTamed`: the same if the structures do not move.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}

/-- **Tietze's theorem for compact sets of curves** `R`, at varying times.  The function `f` is
continuous on `R`; it extends to all maps with the same bound. -/
theorem exists_tendsto_eq (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    {R : Set (ℝ × BareMap (range i))}
    (hR : ∀ g : Ultrafilter (ℝ × BareMap (range i)), R ∈ g →
      ∃ x ∈ R, ↑g ≤ nearbyAt σ J x.1 x.2)
    (hR₁ : ∀ x ∈ R, IsNearlyHolomorphic (σ x.1) (J x.1) x.2)
    (hR₂ : ∀ x ∈ R, ∀ p ∈ (𝓡∂ 2).interior x.2.carrier,
      ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) x.2.toFun q))
    {f : ℝ × BareMap (range i) → ℝ}
    (hf : ∀ x ∈ R, Tendsto f (nearbyAt σ J x.1 x.2 ⊓ 𝓟 R) (𝓝 (f x))) {r : ℝ} (hr : 0 ≤ r)
    (hfr : ∀ x ∈ R, |f x| ≤ r) :
    ∃ G : ℝ × BareMap (range i) → ℝ,
      (∀ t u P, Tendsto (fun q => G (q.1, q.2.1)) (𝓝 t ×ˢ nearly (σ t) (J t) u P) (𝓝 (G (t, u)))) ∧
        (∀ x ∈ R, G x = f x) ∧ ∀ x, |G x| ≤ r := by
  let κ := Σ x : ℝ × BareMap (range i), Finset x.2.carrier
  let l (k : κ) : Filter (ℝ × BareMap (range i)) :=
    (𝓝 k.1.1 ×ˢ nearly (σ k.1.1) (J k.1.1) k.1.2 k.2).map fun q => (q.1, q.2.1)
  let A := {G : ℝ × BareMap (range i) → ℝ // IsContinuousAlong l Sigma.fst G}
  have hA (G : A) (x : ℝ × BareMap (range i)) : Tendsto G.1 (nearbyAt σ J x.1 x.2) (𝓝 (G.1 x)) :=
    tendsto_iSup.2 fun P => G.2 ⟨x, P⟩
  let Φ (x : R) (G : A) : ℝ := G.1 x
  let : TopologicalSpace R := .induced Φ inferInstance
  have hΦ : Continuous Φ := continuous_induced_dom
  have hlim (g : Ultrafilter R) :
      ∃ y : R, Tendsto (fun x : R => x.1) g (nearbyAt σ J y.1.1 y.1.2) := by
    obtain ⟨x, hx, h⟩ := hR (g.map Subtype.val) (eventually_map.2 (.of_forall fun x => x.2))
    exact ⟨⟨x, hx⟩, h⟩
  have hΦg {g : Ultrafilter R} {y : R}
      (hy : Tendsto (fun x : R => x.1) g (nearbyAt σ J y.1.1 y.1.2)) : Tendsto Φ g (𝓝 (Φ y)) :=
    tendsto_pi_nhds.2 fun G => (hA G y).comp hy
  have : CompactSpace R := ⟨isCompact_iff_ultrafilter_le_nhds.2 fun g _ => by
    obtain ⟨y, hy⟩ := hlim g
    exact ⟨y, mem_univ _, nhds_induced Φ y ▸ tendsto_iff_comap.1 (hΦg hy)⟩⟩
  -- curves that are not separated are isomorphic
  have hsep (x y : R) (h : ∀ G : ℝ × BareMap (range i) → ℝ,
      IsContinuousAlong l Sigma.fst G → G x = G y) : f x = f y := by
    obtain ⟨⟨t, u⟩, hu⟩ := x
    obtain ⟨⟨s, v⟩, hv⟩ := y
    obtain rfl : t = s := h Prod.fst fun k => tendsto_map'_iff.2 tendsto_fst
    have huv : u.IsIsomorphic v := by
      by_contra huv
      obtain ⟨G, hG, hne⟩ := Sheets.exists_tendsto_ne hw hJ hσ hσ' hi hc (hR₁ (t, u) hu)
        (hR₁ (t, v) hv) (hR₂ (t, u) hu) (hR₂ (t, v) hv) huv
      exact hne (h (fun x => G x.1 x.2) fun k => tendsto_map'_iff.2 (hG _ _ _))
    obtain ⟨e, he, huv⟩ := huv
    have h1 : (pure ⟨v, e⟩ : Filter (Σ v : BareMap (range i), u.carrier → v.carrier)) ≤
        nearly (σ t) (J t) u ∅ := le_inf (BareMap.pure_le_exactApproach he huv ∅)
      (le_principal_iff.2 (mem_pure.2 (hR₁ _ hv)))
    have h2 : pure (t, v) ≤ nearbyAt σ J t u ⊓ 𝓟 R := by
      refine le_inf ?_ (le_principal_iff.2 (mem_pure.2 hv))
      refine le_trans ?_ (le_iSup (fun P => (𝓝 t ×ˢ nearly (σ t) (J t) u P).map
        fun q : ℝ × Σ v : BareMap (range i), u.carrier → v.carrier => (q.1, q.2.1)) ∅)
      exact (map_mono (prod_mono (pure_le_nhds t) h1)).trans' (by simp)
    exact tendsto_nhds_unique ((hf _ hu).mono_left h2) (tendsto_pure_nhds f _)
  have hfc : Continuous fun x : R => f x := by
    refine continuous_iff_ultrafilter.2 fun x g hg => ?_
    obtain ⟨y, hy⟩ := hlim g
    have h4 : Φ x = Φ y := tendsto_nhds_unique ((hΦ.tendsto x).mono_left hg) (hΦg hy)
    show Tendsto _ _ (𝓝 (f x))
    rw [hsep x y fun G hG => congrFun h4 ⟨G, hG⟩]
    exact (hf y y.2).comp (tendsto_inf.2 ⟨hy, tendsto_principal.2 (.of_forall fun x => x.2)⟩)
  obtain ⟨G, hG, hGf, hGr⟩ := exists_isContinuousAlong_eq (l := l) (y₀ := Sigma.fst)
    (c := Subtype.val) (fun G hG => (continuous_apply (⟨G, hG⟩ : A)).comp hΦ) hfc hsep hr
      fun x => hfr x x.2
  exact ⟨G, fun t u P => hG ⟨(t, u), P⟩, fun x hx => hGf ⟨x, hx⟩, hGr⟩

omit [FiniteDimensional ℝ E] in
/-- If the structures do not move, a compact set of curves is compact at the time zero. -/
theorem exists_le_nearbyAt {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {L : Set X}
    {R : Set (BareMap L)}
    (hR : ∀ g : Ultrafilter (BareMap L), R ∈ g → ∃ u ∈ R, ↑g ≤ nearby σ J u)
    (g : Ultrafilter (ℝ × BareMap L)) (hg : ({0} ×ˢ R : Set _) ∈ g) :
    ∃ x ∈ ({0} ×ˢ R : Set (ℝ × BareMap L)),
      ↑g ≤ nearbyAt (fun _ => σ) (fun _ => J) x.1 x.2 := by
  have h0 : Prod.snd ⁻¹' R ∈ g := mem_of_superset hg fun x hx => hx.2
  obtain ⟨u, hu, h⟩ := hR (g.map Prod.snd) h0
  refine ⟨(0, u), ⟨rfl, hu⟩, ?_⟩
  have h1 : Tendsto (fun v => ((0 : ℝ), v)) (nearby σ J u)
      (nearbyAt (fun _ => σ) (fun _ => J) 0 u) := tendsto_iSup.2 fun P => tendsto_map'_iff.2
    ((tendsto_map.comp (tendsto_const_nhds.prodMk tendsto_id)).mono_right
      (le_iSup (fun P => (𝓝 (0 : ℝ) ×ˢ nearly σ J u P).map
        fun q : ℝ × Σ v : BareMap L, u.carrier → v.carrier => (q.1, q.2.1)) P))
  refine tendsto_id'.1 ((h1.comp h).congr' ?_)
  filter_upwards [hg] with x hx using Prod.ext hx.1.symm rfl

/-- **Tietze's theorem for compact sets of curves** `R`, if the structures do not move. -/
theorem exists_tendsto_eq_of_isTamed {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    {R : Set (BareMap (range i))}
    (hR : ∀ g : Ultrafilter (BareMap (range i)), R ∈ g → ∃ u ∈ R, ↑g ≤ nearby σ J u)
    (hR₁ : ∀ u ∈ R, IsNearlyHolomorphic σ J u)
    (hR₂ : ∀ u ∈ R, ∀ p ∈ (𝓡∂ 2).interior u.carrier,
      ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) u.toFun q))
    {f : BareMap (range i) → ℝ} (hf : ∀ u ∈ R, Tendsto f (nearby σ J u ⊓ 𝓟 R) (𝓝 (f u))) {r : ℝ}
    (hr : 0 ≤ r) (hfr : ∀ u ∈ R, |f u| ≤ r) :
    ∃ G : BareMap (range i) → ℝ,
      (∀ u P, Tendsto (fun q => G q.1) (nearly σ J u P) (𝓝 (G u))) ∧
        (∀ u ∈ R, G u = f u) ∧ ∀ u, |G u| ≤ r := by
  obtain ⟨G, hG, hGf, hGr⟩ := exists_tendsto_eq hw
    (fun t => ⟨univ, univ_mem, fun _ _ => hJ, (hJ.contMDiff.comp contMDiff_snd).contMDiffOn⟩)
    (fun _ => hσ) (isContinuousFamily_of_isTamed hσ) (fun _ => hi) hc (exists_le_nearbyAt hR)
    (fun x hx => hR₁ _ hx.2) (fun x hx => hR₂ _ hx.2) (f := fun x => f x.2)
    (fun x hx => (hf _ hx.2).comp (tendsto_inf.2 ⟨(tendsto_snd_nearbyAt _ _).mono_left inf_le_left,
      tendsto_principal.2 (mem_inf_of_right fun y hy => hy.2)⟩)) hr fun x hx => hfr _ hx.2
  exact ⟨fun u => G (0, u), fun u P => (hG 0 u P).comp (tendsto_const_nhds.prodMk tendsto_id),
    fun u hu => hGf (0, u) ⟨rfl, hu⟩, fun u => hGr _⟩

end BareCurves
