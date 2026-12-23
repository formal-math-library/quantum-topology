/-
Discs moved by the embedding of a model.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Region
import Canon.Lemmas.DefectTQFT.FRS.Net.Move
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Pushed discs

The embedding of a model carries an interior disc onto a disc with the same coordinates.

## Main results

* `DefectTQFT.FRS.Model.exists_pushPartialHomeomorph`: the embedding on the interior, inverted.
* `DefectTQFT.FRS.Model.exists_pushedDisc`: the pushed disc.
* `DefectTQFT.FRS.Model.cutsCleanly_pushed`: what cuts a disc cleanly cuts the pushed one so.
-/

open CategoryTheory MonoidalCategory Set Filter Metric Function
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Model

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  (P : Model D)

theorem push_mem_interior {x : X.carrier} (hx : x ∈ (𝓡∂ 2).interior X.carrier) :
    P.push x ∈ (𝓡∂ 2).interior X.carrier := by
  rw [← ModelWithCorners.compl_boundary]
  intro h
  linarith [(P.isCollar.1.eq_zero_iff _).2 h, P.one_lt_depth_push hx]

theorem isLocalDiffeomorphAt_push {x : X.carrier} (hx : x ∈ (𝓡∂ 2).interior X.carrier) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ P.push x :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hx
    (Eventually.of_forall fun y => P.contMDiff_push y)
    ⟨P.injective_mfderiv_push x, by
      let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        mfderiv (𝓡∂ 2) (𝓡∂ 2) P.push x
      exact LinearMap.surjective_of_injective (f := L.toLinearMap) (P.injective_mfderiv_push x)⟩

/-- The embedding on the interior has a smooth inverse on its image. -/
theorem exists_pushPartialHomeomorph :
    ∃ Φ : OpenPartialHomeomorph X.carrier X.carrier, Φ.source = (𝓡∂ 2).interior X.carrier ∧
      (Φ : X.carrier → X.carrier) = P.push ∧
      ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ Φ.symm Φ.target := by
  rcases isEmpty_or_nonempty X.carrier with hX | hX
  · exact ⟨{ toPartialEquiv := ⟨P.push, id, ∅, ∅, by simp, by simp, by simp, by simp⟩
             open_source := isOpen_empty
             open_target := isOpen_empty
             continuousOn_toFun := continuousOn_empty _
             continuousOn_invFun := continuousOn_empty _ },
      (eq_empty_of_isEmpty _).symm, rfl, contMDiffOn_empty⟩
  set e : PartialEquiv X.carrier X.carrier :=
    (P.injective_push.injOn (s := (𝓡∂ 2).interior X.carrier)).toPartialEquiv P.push _ with he
  have hsrc : IsOpen e.source := by
    show IsOpen ((𝓡∂ 2).interior X.carrier)
    rw [← ModelWithCorners.compl_boundary]
    exact (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (n := ∞) (by simp)).isOpen_compl
  have hinv : ∀ y ∈ e.target, ∃ U ∈ 𝓝 y, U ⊆ e.target ∧
      ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ e.symm U := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨Φ, hxΦ, hΦ⟩ := P.isLocalDiffeomorphAt_push hx
    have ho : IsOpen (Φ.source ∩ e.source) := Φ.open_source.inter hsrc
    refine ⟨Φ '' (Φ.source ∩ e.source), ?_, ?_, ?_⟩
    · rw [hΦ hxΦ]
      exact (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source ho inter_subset_left).mem_nhds
        ⟨x, ⟨hxΦ, hx⟩, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hz.2, hΦ hz.1⟩
    · refine (Φ.contMDiffOn_invFun.mono ?_).congr ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact Φ.map_source hz.1
      · rintro _ ⟨z, hz, rfl⟩
        show e.symm (Φ z) = Φ.symm (Φ z)
        exact ((congrArg e.symm (hΦ hz.1).symm).trans (e.left_inv hz.2)).trans
          (Φ.toPartialEquiv.left_inv hz.1).symm
  have htgt : IsOpen e.target := isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨U, hU, hUt, -⟩ := hinv y hy
    exact mem_of_superset hU hUt
  have hsm : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ e.symm e.target := fun y hy => by
    obtain ⟨U, hU, -, hUs⟩ := hinv y hy
    exact ((hUs y (mem_of_mem_nhds hU)).contMDiffAt hU).contMDiffWithinAt
  exact ⟨{ toPartialEquiv := e
           open_source := hsrc
           open_target := htgt
           continuousOn_toFun := P.continuous_push.continuousOn
           continuousOn_invFun := hsm.continuousOn }, rfl, rfl, hsm⟩

/-- **An interior disc is carried onto a disc with the same coordinates.** -/
theorem exists_pushedDisc {W : Net.Disc X.carrier}
    (hW : W.carrier ⊆ (𝓡∂ 2).interior X.carrier) :
    ∃ W' : Net.Disc X.carrier, W'.centre = W.centre ∧ W'.radius = W.radius ∧
      W'.carrier = P.push '' W.carrier ∧ W'.openPart = P.push '' W.openPart ∧
      W'.rim = P.push '' W.rim ∧ W'.centrePt = P.push W.centrePt ∧
      (∀ x ∈ W.carrier, W'.coord (P.push x) = W.coord x) ∧
      W'.chart.source ⊆ {x | 1 < P.depth x} ∧
      W'.chart.source ⊆ P.push '' (W.chart.source ∩ (𝓡∂ 2).interior X.carrier) ∧
      ∀ x ∈ W.chart.source ∩ (𝓡∂ 2).interior X.carrier,
        P.push x ∈ W'.chart.source ∧ W'.coord (P.push x) = W.coord x := by
  obtain ⟨Φ, hs, hΦ, hsm⟩ := P.exists_pushPartialHomeomorph
  set χ := Φ.symm.trans W.chart with hχ
  have hmem : χ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X.carrier := by
    refine χ.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas W.chart_mem).comp (hsm.mono (show χ.source ⊆ Φ.target from fun _ h => h.1))
        (show MapsTo Φ.symm χ.source W.chart.source from fun _ h => h.2)
    · refine ContMDiffOn.comp (g := Φ) (f := W.chart.symm) (t := univ) ?_
        ((contMDiffOn_symm_of_mem_maximalAtlas W.chart_mem).mono
          (show χ.target ⊆ W.chart.target from fun _ h => h.1)) fun _ _ => trivial
      rw [hΦ]
      exact P.contMDiff_push.contMDiffOn
  have hsource : ∀ x, P.push x ∈ χ.source ↔
      x ∈ W.chart.source ∩ (𝓡∂ 2).interior X.carrier := by
    intro x
    constructor
    · rintro ⟨ht, hc⟩
      have hm : Φ.symm (P.push x) ∈ Φ.source := Φ.map_target ht
      have he : P.push (Φ.symm (P.push x)) = P.push x :=
        (congrFun hΦ _).symm.trans (Φ.right_inv ht)
      rw [P.injective_push he] at hm
      have hc : Φ.symm (P.push x) ∈ W.chart.source := hc
      rw [P.injective_push he] at hc
      exact ⟨hc, hs ▸ hm⟩
    · rintro ⟨hc, hi⟩
      rw [← hs] at hi
      have he : P.push x = Φ x := (congrFun hΦ x).symm
      refine ⟨he ▸ Φ.map_source hi, ?_⟩
      exact (((congrArg Φ.symm he).trans (Φ.left_inv hi)).symm ▸ hc :
        Φ.symm (P.push x) ∈ W.chart.source)
  have hcoord : ∀ x ∈ W.chart.source ∩ (𝓡∂ 2).interior X.carrier,
      χ.extend (𝓡∂ 2) (P.push x) = W.coord x := by
    intro x hx
    have he : P.push x = Φ x := (congrFun hΦ x).symm
    show (𝓡∂ 2) (W.chart (Φ.symm (P.push x))) = (𝓡∂ 2) (W.chart x)
    rw [he, Φ.left_inv (hs ▸ hx.2)]
  have hrange : ∀ y ∈ χ.source, ∃ x, P.push x = y := fun y hy =>
    ⟨Φ.symm y, (congrFun hΦ _).symm.trans (Φ.right_inv hy.1)⟩
  have htarget : closedBall W.centre W.radius ∩ Net.upper ⊆ (χ.extend (𝓡∂ 2)).target := by
    rw [← W.coord_image_carrier]
    rintro _ ⟨x, hx, rfl⟩
    rw [← hcoord x ⟨hx.1, hW hx⟩]
    exact (χ.extend (𝓡∂ 2)).map_source (by
      rw [χ.extend_source]
      exact (hsource x).2 ⟨hx.1, hW hx⟩)
  have hset : ∀ S : Set Net.Plane, S ⊆ closedBall W.centre W.radius →
      χ.source ∩ χ.extend (𝓡∂ 2) ⁻¹' S = P.push '' (W.chart.source ∩ W.coord ⁻¹' S) := by
    intro S hS
    ext y
    constructor
    · rintro ⟨hy, hyS⟩
      obtain ⟨x, rfl⟩ := hrange y hy
      have hx := (hsource x).1 hy
      rw [mem_preimage, hcoord x hx] at hyS
      exact ⟨x, ⟨hx.1, hyS⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxS⟩, rfl⟩
      have hxc : x ∈ W.carrier := ⟨hx, hS hxS⟩
      refine ⟨(hsource x).2 ⟨hx, hW hxc⟩, ?_⟩
      rw [mem_preimage, hcoord x ⟨hx, hW hxc⟩]
      exact hxS
  refine ⟨⟨χ, hmem, W.centre, W.centre_mem, W.radius, W.radius_pos, htarget, W.centred⟩, rfl, rfl,
    hset _ subset_rfl, hset _ ball_subset_closedBall, hset _ sphere_subset_closedBall, ?_,
    fun x hx => hcoord x ⟨hx.1, hW hx⟩, fun y hy => ?_, fun y hy => ?_,
    fun x hx => ⟨(hsource x).2 hx, hcoord x hx⟩⟩
  · show (χ.extend (𝓡∂ 2)).symm W.centre = P.push W.centrePt
    have hc := W.openPart_subset_carrier W.centrePt_mem_openPart
    conv_lhs => rw [← W.coord_centrePt, ← hcoord _ ⟨hc.1, hW hc⟩]
    exact (χ.extend (𝓡∂ 2)).left_inv (by
      rw [χ.extend_source]
      exact (hsource _).2 ⟨hc.1, hW hc⟩)
  · obtain ⟨x, rfl⟩ := hrange y hy
    exact P.one_lt_depth_push ((hsource x).1 hy).2
  · obtain ⟨x, rfl⟩ := hrange y hy
    exact ⟨x, (hsource x).1 hy, rfl⟩

/-- **What cuts a disc cleanly cuts the pushed disc cleanly**, if its points near the rim are the
pushed ones. -/
theorem cutsCleanly_pushed {W W' : Net.Disc X.carrier} {G T M : Set X.carrier}
    (h : Net.CutsCleanly ∅ G W) (hW : W.carrier ⊆ (𝓡∂ 2).interior X.carrier)
    (hcentre : W'.centre = W.centre) (hrim : W'.rim = P.push '' W.rim)
    (hsrc : W'.chart.source ⊆ P.push '' (W.chart.source ∩ (𝓡∂ 2).interior X.carrier))
    (hcoord : ∀ x ∈ W.chart.source ∩ (𝓡∂ 2).interior X.carrier,
      P.push x ∈ W'.chart.source ∧ W'.coord (P.push x) = W.coord x)
    (hnear : ∀ x ∈ W.rim, ∀ᶠ y in 𝓝 x, P.push y ∈ T ↔ y ∈ G)
    (hM : ∀ x ∈ G ∩ W.rim, P.push x ∉ M) :
    Net.CutsCleanly M T W' := by
  have hmem : T ∩ W'.rim ⊆ P.push '' (G ∩ W.rim) := by
    rw [hrim]
    rintro _ ⟨hT, x, hx, rfl⟩
    exact ⟨x, ⟨(hnear x hx).self_of_nhds.1 hT, hx⟩, rfl⟩
  refine ⟨(h.finite.image P.push).subset hmem, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hmem hp
    exact hM x hx
  obtain ⟨x, hx, rfl⟩ := hmem hp
  obtain ⟨E, θ, hEc, hEp, hstar, hout, hin⟩ := h.crossing x hx
  have hi : (𝓡∂ 2).interior X.carrier ∈ 𝓝 x :=
    (ModelWithCorners.isOpen_interior (I := 𝓡∂ 2) (n := ∞) (by simp)).mem_nhds
      (hW (W.rim_subset_carrier hx.2))
  obtain ⟨r₀, hr₀, hr₀E, hsub⟩ := E.exists_shrink_subset
    (U := (𝓡∂ 2).interior X.carrier ∩ {y | P.push y ∈ T ↔ y ∈ G})
    (hEp.symm ▸ inter_mem hi (hnear x hx.2))
  have hs := hstar.shrink hr₀ hr₀E
  set E₁ := E.shrink r₀ hr₀ hr₀E with hE₁
  have hc₁ : E₁.coord = W.coord := by rw [Net.Disc.coord, Net.Disc.coord, hE₁, ← hEc]; rfl
  have hin₁ : ∀ y ∈ E₁.carrier, y ∈ W.chart.source ∩ (𝓡∂ 2).interior X.carrier ∧
      (P.push y ∈ T ↔ y ∈ G) := fun y hy =>
    ⟨⟨hEc ▸ (show y ∈ E.chart.source from hy.1), (hsub r₀ hr₀ hr₀E le_rfl hy).1⟩,
      (hsub r₀ hr₀ hr₀E le_rfl hy).2⟩
  have htarget : closedBall E₁.centre E₁.radius ∩ Net.upper ⊆ W'.coord.target := by
    rw [← E₁.coord_image_carrier]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hys, hye⟩ := hcoord y (hin₁ y hy).1
    rw [hc₁, ← hye]
    exact W'.coord.map_source (by rw [W'.coord_source]; exact hys)
  let E' : Net.Disc X.carrier := ⟨W'.chart, W'.chart_mem, E₁.centre, E₁.centre_mem, E₁.radius,
    E₁.radius_pos, htarget, E₁.centred⟩
  have hc' : E'.coord = W'.coord := rfl
  have hcar : E'.carrier = P.push '' E₁.carrier := by
    ext y
    constructor
    · rintro ⟨hy, hyb⟩
      obtain ⟨z, hz, rfl⟩ := hsrc hy
      rw [mem_preimage, hc', (hcoord z hz).2] at hyb
      refine ⟨z, ⟨(hEc.symm ▸ hz.1 : z ∈ E.chart.source), ?_⟩, rfl⟩
      rw [mem_preimage, hc₁]
      exact hyb
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hys, hye⟩ := hcoord z (hin₁ z hz).1
      refine ⟨hys, ?_⟩
      rw [mem_preimage, hc', hye, ← hc₁]
      exact hz.2
  have hpt : ∀ z ∈ E₁.carrier, E'.coord (P.push z) = E₁.coord z := fun z hz => by
    rw [hc', (hcoord z (hin₁ z hz).1).2, hc₁]
  refine ⟨E', θ, rfl, ?_, ⟨hs.pos, hs.continuous, hs.smooth, hs.separated, ?_⟩, ?_, ?_⟩
  · have hxE : x ∈ E₁.carrier := by
      rw [← hEp]
      exact E₁.openPart_subset_carrier E₁.centrePt_mem_openPart
    show W'.coord.symm E₁.centre = P.push x
    have he : W'.coord (P.push x) = E₁.centre := by
      rw [← hc', hpt x hxE, ← hEp]
      exact E₁.coord_centrePt
    rw [← he]
    exact W'.coord.left_inv (by rw [W'.coord_source]; exact (hcoord x (hin₁ x hxE).1).1)
  · refine Eq.trans ?_ hs.image_eq
    rw [hcar]
    ext z
    constructor
    · rintro ⟨_, ⟨hT, y, hy, rfl⟩, rfl⟩
      exact ⟨y, ⟨(hin₁ y hy).2.1 hT, hy⟩, (hpt y hy).symm⟩
    · rintro ⟨y, ⟨hG, hy⟩, rfl⟩
      exact ⟨P.push y, ⟨(hin₁ y hy).2.2 hG, y, hy, rfl⟩, hpt y hy⟩
  · rw [(hcoord x ⟨hx.2.1, hW (W.rim_subset_carrier hx.2)⟩).2, hcentre]
    exact hout
  · rw [(hcoord x ⟨hx.2.1, hW (W.rim_subset_carrier hx.2)⟩).2, hcentre]
    exact hin

end DefectTQFT.FRS.Model

end
