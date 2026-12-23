/-
Sides of closed bands in simply connected covers and at the end of a plane.
-/
import Canon.Lemmas.Covering.Separation
import Canon.Lemmas.Jordan.Eilenberg
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingGroup

/-!
# Bands in a simply connected cover

A band in the base whose core is null-homotopic lifts to a band of the cover. In a simply connected
cover every such band has a function that is locally constant off the core and changes sign across
it. On a plane a function that is locally constant off a compact set has one value on all connected
sets off it that leave every compact set.

## Main results

* `AnnulusLemma.exists_band_lift`: the lift of a band.
* `AnnulusLemma.exists_band_side`: the side function of a band.
* `AnnulusLemma.eq_of_escaping`: one value at the end of a plane.
* `AnnulusLemma.eq_on_preconnected_of_locally_constant`: constancy across a nowhere dense set.
* `AnnulusLemma.eq_of_monodromy_eq`: a lift determines a class of paths.
-/

open Set Filter Function Topology
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

universe u

namespace AnnulusLemma

/-- A function that near each point of a preconnected set is constant off a set without interior
is constant on the set off it. -/
theorem eq_on_preconnected_of_locally_constant {W α : Type*} [TopologicalSpace W] {L T : Set W}
    (hL : ∀ O : Set W, IsOpen O → O ⊆ L → O = ∅) (hT : IsPreconnected T) (Φ : W → α)
    (h : ∀ y ∈ T, ∃ O : Set W, IsOpen O ∧ y ∈ O ∧ ∀ z ∈ O \ L, ∀ z' ∈ O \ L, Φ z = Φ z')
    {y y' : W} (hy : y ∈ T) (hy' : y' ∈ T) (hyL : y ∉ L) (hy'L : y' ∉ L) : Φ y = Φ y' := by
  choose! O hOo hyO hO using h
  have hne : ∀ z ∈ T, ∃ a, a ∈ O z \ L := fun z hz => by
    by_contra hno
    push Not at hno
    have := hL _ (hOo z hz) fun a ha => by_contra fun haL => hno a ⟨ha, haL⟩
    exact eq_empty_iff_forall_notMem.1 this z (hyO z hz)
  choose! a ha using hne
  have hP : Φ (a y) = Φ (a y') := by
    refine hT.induction₂ (fun u v => Φ (a u) = Φ (a v)) (fun u hu => ?_)
      (fun u v w _ _ _ h1 h2 => h1.trans h2) (fun u v _ _ h1 => h1.symm) hy hy'
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hOo u hu).mem_nhds (hyO u hu)),
      self_mem_nhdsWithin] with v hv hvT
    obtain ⟨c, hc, hcL⟩ : ∃ c, c ∈ O u ∩ O v ∧ c ∉ L := by
      by_contra hno
      push Not at hno
      exact eq_empty_iff_forall_notMem.1 (hL _ ((hOo u hu).inter (hOo v hvT)) hno) v
        ⟨hv, hyO v hvT⟩
    rw [hO u hu _ (ha u hu) c ⟨hc.1, hcL⟩, hO v hvT c ⟨hc.2, hcL⟩ _ (ha v hvT)]
  rw [hO y hy y ⟨hyO y hy, hyL⟩ _ (ha y hy), hP,
    hO y' hy' _ (ha y' hy') y' ⟨hyO y' hy', hy'L⟩]

/-- A function locally constant off a compact subset of a plane has one value on connected sets
off it that lie in no compact set. -/
theorem eq_of_escaping {W α : Type*} [TopologicalSpace W] (e : ℂ ≃ₜ W) {K : Set W}
    (hK : IsCompact K) {f : W → α} (hf : ∀ z ∉ K, ∀ᶠ z' in 𝓝 z, f z' = f z) {C C' : Set W}
    (hC : IsPreconnected C) (hC' : IsPreconnected C') (hCK : Disjoint C K) (hC'K : Disjoint C' K)
    (hesc : ∀ K' : Set W, IsCompact K' → ¬ C ⊆ K')
    (hesc' : ∀ K' : Set W, IsCompact K' → ¬ C' ⊆ K') {z z' : W} (hz : z ∈ C) (hz' : z' ∈ C') :
    f z = f z' := by
  obtain ⟨r, -, hr⟩ := (hK.image e.symm.continuous).isBounded.subset_ball_lt 0 (0 : ℂ)
  set B : Set W := e '' Metric.closedBall 0 r
  set O : Set W := e '' (Metric.closedBall (0 : ℂ) r)ᶜ
  have hOK : ∀ a ∈ O, a ∉ K := by
    rintro _ ⟨w, hw, rfl⟩ hwK
    exact hw (Metric.ball_subset_closedBall (hr ⟨e w, hwK, e.symm_apply_apply w⟩))
  have hconst : ∀ s : Set W, IsPreconnected s → (∀ a ∈ s, a ∉ K) → ∀ a ∈ s, ∀ b ∈ s,
      f a = f b := fun s hs hsK a ha b hb =>
    hs.induction₂ (fun u v => f u = f v)
      (fun u hu => ((hf u (hsK u hu)).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.symm)
      (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h1 => h1.symm) ha hb
  have hB : IsCompact B := (isCompact_closedBall (0 : ℂ) r).image e.continuous
  have hout : ∀ s : Set W, ¬ s ⊆ B → ∃ a ∈ s, a ∈ O := fun s hs => by
    obtain ⟨a, ha, haB⟩ := not_subset.1 hs
    exact ⟨a, ha, e.symm a, fun h => haB ⟨_, h, e.apply_symm_apply a⟩, e.apply_symm_apply a⟩
  obtain ⟨a, haC, haO⟩ := hout C (hesc B hB)
  obtain ⟨b, hbC, hbO⟩ := hout C' (hesc' B hB)
  rw [hconst C hC (fun _ h => Set.disjoint_left.1 hCK h) z hz a haC,
    hconst O ((Jordan.isPreconnected_compl_closedBall (0 : ℂ) r).image e e.continuous.continuousOn)
      hOK a haO b hbO,
    hconst C' hC' (fun _ h => Set.disjoint_left.1 hC'K h) b hbC z' hz']

/-- In a simply connected covering two classes with lifts that end together are equal. -/
theorem eq_of_monodromy_eq {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [SimplyConnectedSpace E] {p : E → X} (cov : IsCoveringMap p) {x y : X}
    {γ γ' : Path.Homotopic.Quotient x y} (e : p ⁻¹' {x})
    (h : cov.monodromy γ e = cov.monodromy γ' e) : γ = γ' := by
  have h1 := cov.map_liftPathQuotient γ e
  have h2 := cov.map_liftPathQuotient γ' e
  generalize cov.liftPathQuotient γ e = Γ at h1
  generalize cov.liftPathQuotient γ' e = Γ' at h2
  generalize cov.monodromy γ e = m at h Γ h1
  subst h
  rw [Subsingleton.elim Γ Γ', h2] at h1
  exact eq_of_heq ((Path.Homotopic.Quotient.cast_heq ..).symm.trans
    ((heq_of_eq h1.symm).trans (Path.Homotopic.Quotient.cast_heq ..)))

/-- A band with null-homotopic core lifts to a band in a covering. -/
theorem exists_band_lift {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y] {q : E → Y}
    (hq : IsCoveringMap q) (b : C(Circle × ℝ, Y)) (hb : IsOpenEmbedding b)
    (hnull : Canon.curveClass (b.comp ((ContinuousMap.id Circle).prodMk (.const Circle 0))) = 1)
    {w : E} (hw : q w = b (1, 0)) :
    ∃ d : C(Circle × ℝ, E), IsOpenEmbedding d ∧ d (1, 0) = w ∧ ∀ z, q (d z) = b z := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have : LocallyPathConnectedSpace Circle :=
    (Circle.isCoveringMap_exp.isQuotientMap
      Circle.exp_surjective).locallyPathConnectedSpace
  have htriv : ∀ g : FundamentalGroup (Circle × ℝ) (1, 0), FundamentalGroup.map b (1, 0) g = 1 := by
    intro g
    have hg : g = FundamentalGroup.map ((ContinuousMap.id Circle).prodMk (.const Circle (0 : ℝ))) 1
        (FundamentalGroup.map (ContinuousMap.fst : C(Circle × ℝ, Circle)) (1, 0) g) := by
      induction g using Path.Homotopic.Quotient.ind with | mk l => ?_
      let i : C(Circle, Circle × ℝ) := (ContinuousMap.id Circle).prodMk (.const Circle 0)
      let l' : Path ((1 : Circle), (0 : ℝ)) (1, 0) := (l.map continuous_fst).map i.continuous
      show qmk l = qmk l'
      rw [← Path.Homotopic.prod_projLeft_projRight (qmk l),
        ← Path.Homotopic.prod_projLeft_projRight (qmk l')]
      congr 1
      exact Subsingleton.elim _ _
    obtain ⟨n, hn⟩ := Canon.exists_zpow_circlePath
      (FundamentalGroup.map (ContinuousMap.fst : C(Circle × ℝ, Circle)) (1, 0) g)
    have h1 : FundamentalGroup.map (b.comp ((ContinuousMap.id Circle).prodMk (.const Circle (0 : ℝ))))
        1 (FundamentalGroup.fromPath ⟦Canon.circlePath⟧) = 1 := hnull
    have h2 : ∀ k, FundamentalGroup.map b (1, 0)
        (FundamentalGroup.map ((ContinuousMap.id Circle).prodMk (.const Circle (0 : ℝ))) 1 k) =
          FundamentalGroup.map (b.comp ((ContinuousMap.id Circle).prodMk (.const Circle (0 : ℝ))))
            1 k := fun k => by induction k using Path.Homotopic.Quotient.ind with | mk l => rfl
    refine (congrArg _ hg).trans ((h2 _).trans ?_)
    refine (congrArg (FundamentalGroup.map
      (b.comp ((ContinuousMap.id Circle).prodMk (.const Circle (0 : ℝ)))) 1) hn).trans ?_
    rw [map_zpow]
    exact (congrArg (· ^ n) h1).trans (one_zpow n)
  obtain ⟨d, ⟨hd0, hdq⟩, -⟩ := hq.existsUnique_continuousMap_lifts_of_range_le hw
    (le := fun x ⟨g, hg⟩ => hg ▸ (htriv g).symm ▸ one_mem _)
  refine ⟨d, .of_continuous_injective_isOpenMap d.continuous (fun z z' h => hb.injective ?_)
    (IsLocalHomeomorph.of_comp (show IsLocalHomeomorph (q ∘ d) from hdq.symm ▸ hb.isLocalHomeomorph)
      hq.isLocalHomeomorph d.continuous).isOpenMap, hd0, congrFun hdq⟩
  rw [← congrFun hdq z, ← congrFun hdq z']
  exact congrArg q h

/-- A band in a simply connected space has a function that is locally constant off its core, one
above it and minus one below it. -/
theorem exists_band_side {W : Type u} [TopologicalSpace W] [T2Space W] [SimplyConnectedSpace W]
    [LocallyPathConnectedSpace W] (d : C(Circle × ℝ, W)) (hd : IsOpenEmbedding d) :
    ∃ f : W → ℤˣ, (∀ x ∉ d '' {z | z.2 = 0}, ∀ᶠ y in 𝓝 x, f y = f x) ∧
      (∀ z, 0 < z.2 → f (d z) = 1) ∧ ∀ z, z.2 < 0 → f (d z) = -1 := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have hcore : IsClosed (d '' {z : Circle × ℝ | z.2 = 0}) := by
    refine (IsCompact.image ?_ d.continuous).isClosed
    have : {z : Circle × ℝ | z.2 = 0} = univ ×ˢ {(0 : ℝ)} := by ext; simp
    exact this ▸ isCompact_univ.prod isCompact_singleton
  let c : W → ℝ := extend d Prod.snd 0
  have hc : ∀ z, c (d z) = z.2 := fun z => hd.injective.extend_apply _ _ z
  have hcc : ContinuousOn c (range d) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (range d).domRestrict c = fun x => (hd.isEmbedding.toHomeomorph.symm x).2 := by
      funext x
      obtain ⟨z, hz⟩ := hd.isEmbedding.toHomeomorph.surjective x
      rw [← hz, Homeomorph.symm_apply_apply]
      exact hc z
    rw [this]
    fun_prop
  obtain ⟨f, hf, hf1, hf2⟩ := Separation.exists_side_function hcore hd.isOpen_range
    (image_subset_range _ _) (isPathConnected_range d.continuous) hcc
    (forall_mem_range.2 fun z => ⟨fun h => ⟨z, (hc z).symm.trans h, rfl⟩,
      fun ⟨z', h, e⟩ => by rw [hc, ← hd.injective e]; exact h⟩)
  exact ⟨f, hf, fun z hz => hf1 _ (mem_range_self z) ((hc z).symm ▸ hz),
    fun z hz => hf2 _ (mem_range_self z) ((hc z).symm ▸ hz)⟩

end AnnulusLemma
