/-
Lemmas only: maps that are the identity off small discs.
-/
import Canon.Lemmas.BareCurves.Regluing.Basic
import Canon.Lemmas.Manifold.InteriorInfinite

/-!
# Maps that are the identity off small discs

Injective maps of a surface that are the identity off small discs are close to the identity, since
they cannot exchange the discs.

## Main result

* `BareCurves.eventually_mem_of_eqOn_discs`
-/

open Filter Function Manifold Set Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [IsManifold (𝓡∂ 2) 1 T]

/-- Each point has a small connected neighbourhood with another point. -/
private theorem exists_connected {U : Set T} (hU : IsOpen U) {p : T} (hp : p ∈ U) :
    ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ IsPreconnected V ∧ ∃ x ∈ V, x ≠ p := by
  have : LocallyConnectedSpace T := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) T
  let V : Opens T := ⟨connectedComponentIn U p, hU.connectedComponentIn⟩
  have hV : p ∈ V := mem_connectedComponentIn hp
  have : Nonempty V := ⟨⟨p, hV⟩⟩
  obtain ⟨x, -, hx⟩ := ((𝓡∂ 2).infinite_interior (M := V)).exists_notMem_finite
    (finite_singleton ⟨p, hV⟩)
  exact ⟨V, connectedComponentIn_subset U p, V.isOpen, hV, isPreconnected_connectedComponentIn, x,
    x.2, fun h => hx (Subtype.ext h)⟩

/-- **Maps that are the identity off small discs** are close to the identity, and each part of the
surface has points off the discs. -/
theorem eventually_mem_of_eqOn_discs [T2Space T] (A : Finset T) {N : Set (T × T)}
    (hN : N ∈ 𝓝ˢ (diagonal T)) : ∀ᶠ ρ in 𝓝 (0 : ℝ), (∀ C : Set T, IsClopen C → C.Nonempty →
        ∃ x ∈ C, x ∉ ⋃ p ∈ A, chartDisc p ρ) ∧
      ∀ h : T → T, Continuous h → Injective h → EqOn h id (⋃ p ∈ A, chartDisc p ρ)ᶜ →
        ∀ x, (x, h x) ∈ N ∧ (h x, x) ∈ N := by
  classical
  obtain ⟨U, hU, hd⟩ := A.finite_toSet.t2_separation
  have h1 (p : T) : ∃ V ⊆ U p, IsOpen V ∧ p ∈ V ∧ IsPreconnected V ∧ V ×ˢ V ⊆ N ∧
      ∃ x ∈ V, x ≠ p := by
    obtain ⟨M, hM, M', hM', hMN⟩ := mem_nhds_prod_iff.1 (nhds_le_nhdsSet (mem_diagonal p) hN)
    obtain ⟨V, hV, hVo, hp, hVc, hx⟩ := exists_connected (p := p)
      ((hU p).2.inter (isOpen_interior (s := M ∩ M')))
      ⟨(hU p).1, mem_interior_iff_mem_nhds.2 (inter_mem hM hM')⟩
    exact ⟨V, hV.trans inter_subset_left, hVo, hp, hVc, (prod_mono (fun y hy =>
      (interior_subset (hV hy).2).1) fun y hy => (interior_subset (hV hy).2).2).trans hMN, hx⟩
  choose V hVU hVo hpV hVc hVN x hxV hxp using h1
  filter_upwards [(Finset.eventually_all A).2 fun p _ => eventually_chartDisc_subset
    ((hVo p).inter isClosed_singleton.isOpen_compl |>.mem_nhds
      ⟨hpV p, fun h => hxp p h.symm⟩)] with ρ hρ
  replace hρ (p) (hp : p ∈ A) : chartDisc p ρ ⊆ V p ∩ {x p}ᶜ := hρ p hp
  have hdis {p p' y : T} (hp : p ∈ A) (hp' : p' ∈ A) (hy : y ∈ V p) (hy' : y ∈ V p') : p = p' :=
    hd.elim_set hp hp' y (hVU p hy) (hVU p' hy')
  set G := ⋃ p ∈ A, chartDisc p ρ
  have hG {y : T} (hy : y ∈ G) : ∃ p ∈ A, y ∈ chartDisc p ρ := by simpa [G] using hy
  have hxG {p : T} (hp : p ∈ A) : x p ∉ G := fun h => by
    obtain ⟨p', hp', h'⟩ := hG h
    obtain rfl := hdis hp hp' (hxV p) (hρ p' hp' h').1
    exact (hρ p hp h').2 rfl
  refine ⟨fun C hC ⟨y, hy⟩ => ?_, fun h hc hi hh => ?_⟩
  · by_cases hyG : y ∈ G
    · obtain ⟨p, hp, hyp⟩ := hG hyG
      exact ⟨x p, (hVc p).subset_isClopen hC ⟨y, (hρ p hp hyp).1, hy⟩ (hxV p), hxG hp⟩
    · exact ⟨y, hy, hyG⟩
  · have h2 {y : T} (hy : y ∈ G) : h y ∈ G := by
      by_contra hy'
      exact hy' ((hi (hh hy')).symm ▸ hy)
    have h3 {p : T} (hp : p ∈ A) : MapsTo h (V p) (V p) := by
      rw [mapsTo_iff_image_subset]
      refine ((hVc p).image h hc.continuousOn).subset_left_of_subset_union (hVo p)
        (v := ⋃ p' ∈ {p' ∈ A | p' ≠ p}, V p') (isOpen_biUnion fun p' _ => hVo p') ?_ ?_
        ⟨x p, ⟨x p, hxV p, hh (hxG hp)⟩, hxV p⟩
      · refine disjoint_left.2 fun y hy hy' => ?_
        obtain ⟨p', hp', hy'⟩ := mem_iUnion₂.1 hy'
        obtain ⟨hp', hne⟩ := Finset.mem_filter.1 hp'
        exact hne (hdis hp' hp hy' hy)
      · rintro _ ⟨y, hy, rfl⟩
        by_cases hyG : y ∈ G
        · obtain ⟨p', hp', h4⟩ := hG (h2 hyG)
          by_cases hpp : p' = p
          · exact .inl (hpp ▸ (hρ p' hp' h4).1)
          · exact .inr (mem_iUnion₂.2 ⟨p', Finset.mem_filter.2 ⟨hp', hpp⟩, (hρ p' hp' h4).1⟩)
        · exact .inl ((hh hyG).symm ▸ hy)
    intro y
    by_cases hyG : y ∈ G
    · obtain ⟨p, hp, hyp⟩ := hG hyG
      have h4 := (hρ p hp hyp).1
      exact ⟨hVN p (mk_mem_prod h4 (h3 hp h4)), hVN p (mk_mem_prod (h3 hp h4) h4)⟩
    · have h4 := subset_of_mem_nhdsSet hN (mem_diagonal y)
      rw [hh hyG]
      exact ⟨h4, h4⟩

end BareCurves
