import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Quadratic

/-!
# Selection of straight maps

Let linear maps be given at the points of a compact set, such that over each parameter outside a
closed set the points split into small pieces on which these maps are nearly equal, while over the
parameters in it there are only finitely many points, each with a prescribed second derivative.
Then near the set a map which is locally a polynomial of degree two has derivatives near the given
ones, and over the closed set also second derivatives near the prescribed ones.

## Main results

* `CobordismGeneral.FramedFunctions.exists_straightSelection`: the selection.
-/

open Set Filter Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {E E₀ G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₀]
  [NormedSpace ℝ E₀] [NormedAddCommGroup G] [NormedSpace ℝ G] {P : Type*} [TopologicalSpace P]
  [T2Space P] [CompactSpace P]

set_option maxSynthPendingDepth 3 in
/-- **Selection of straight maps.** Near a compact set there is a map, locally a polynomial of
degree two in the images under `π`, with derivatives within `c` of `A`, and over the parameters in
`B` within `ρ` of `A` and `Γ` up to the second order. -/
theorem exists_straightSelection (π : E →L[ℝ] E₀) {K : Set (E × P)} (hK : IsCompact K) {B : Set P}
    (hB : IsClosed B) (hfin : ∀ p ∈ B, {e | (e, p) ∈ K}.Finite) {A : E × P → E₀ →L[ℝ] G}
    (hA : ContinuousOn A K) {Γ : E × P → E₀ →L[ℝ] E₀ →L[ℝ] G}
    (hΓ : ContinuousOn Γ (K ∩ Prod.snd ⁻¹' B))
    (hsymm : ∀ q ∈ K, q.2 ∈ B → ∀ u v, Γ q u v = Γ q v u) {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
    (hpieces : ∀ p ∉ B, ∃ S : Set (Set E), S.Finite ∧ (∀ V ∈ S, IsOpen V) ∧
      S.PairwiseDisjoint id ∧ (∀ e, (e, p) ∈ K → e ∈ ⋃₀ S) ∧
      ∀ V ∈ S, ∀ e ∈ V, ∀ e' ∈ V, (e, p) ∈ K → (e', p) ∈ K → ‖A (e, p) - A (e', p)‖ < c) :
    ∃ (U : Set (E × P)) (z : E × P → (E₀ →L[ℝ] G) × (E₀ →L[ℝ] E₀ →L[ℝ] G)),
      IsOpen U ∧ K ⊆ U ∧ IsSmoothAlongFibres (fun q ↦ quadraticMap (z q) (π q.1)) U ∧
      (∀ q ∈ U, (∀ᶠ y in 𝓝 q, z y = z (q.1, y.2)) ∧
        Canon.Bordism.fibreDeriv (fun q ↦ quadraticMap (z q) (π q.1)) q =
          (quadraticDeriv (z q) (π q.1)).comp π ∧
        (fun e ↦ quadraticMap (z (e, q.2)) (π e)) =ᶠ[𝓝 q.1]
          fun e ↦ quadraticMap (z q) (π e)) ∧
      (∀ q ∈ K, ‖quadraticDeriv (z q) (π q.1) - A q‖ < c) ∧
      ∀ q ∈ K, q.2 ∈ B →
        ‖quadraticDeriv (z q) (π q.1) - A q‖ < ρ ∧ ‖(z q).2 + (z q).2.flip - Γ q‖ < ρ := by
  let J : E × P → Set ((E₀ →L[ℝ] G) × (E₀ →L[ℝ] E₀ →L[ℝ] G)) := fun q ↦
    {w | q ∈ K → ‖w.1 - A q‖ < c ∧ (q.2 ∈ B → ‖w.1 - A q‖ < ρ ∧ ‖w.2 - Γ q‖ < ρ)}
  have hJ : ∀ q, Convex ℝ (J q) := fun q ↦ by
    intro w hw w' hw' a b ha hb hab hq
    obtain ⟨h₁, h₂⟩ := hw hq
    obtain ⟨h₁', h₂'⟩ := hw' hq
    refine ⟨mem_ball_iff_norm.1 (convex_ball (A q) c (mem_ball_iff_norm.2 h₁)
      (mem_ball_iff_norm.2 h₁') ha hb hab), fun hqB ↦ ⟨?_, ?_⟩⟩
    · exact mem_ball_iff_norm.1 (convex_ball (A q) ρ (mem_ball_iff_norm.2 (h₂ hqB).1)
        (mem_ball_iff_norm.2 (h₂' hqB).1) ha hb hab)
    · exact mem_ball_iff_norm.1 (convex_ball (Γ q) ρ (mem_ball_iff_norm.2 (h₂ hqB).2)
        (mem_ball_iff_norm.2 (h₂' hqB).2) ha hb hab)
  have hd : ∀ g : (E₀ →L[ℝ] G) × (E₀ →L[ℝ] E₀ →L[ℝ] G),
      Continuous fun y : E × P ↦ quadraticDeriv g (π y.1) := fun g ↦ by
    unfold quadraticDeriv
    fun_prop
  suffices hcl : ∀ p, ∃ (l : ℕ) (V : Fin l → Set E)
      (g : Fin l → (E₀ →L[ℝ] G) × (E₀ →L[ℝ] E₀ →L[ℝ] G)),
      (∀ i, IsOpen (V i)) ∧ Pairwise (Function.onFun Disjoint V) ∧
      (∀ e, (e, p) ∈ K → e ∈ ⋃ i, V i) ∧
      ∀ i, ∀ e ∈ V i, (e, p) ∈ K → ∀ᶠ y in 𝓝 (e, p),
        (quadraticDeriv (g i) (π y.1), (g i).2 + (g i).2.flip) ∈ J y by
    obtain ⟨U, z, hU, hKU, hs, hz⟩ := exists_quadraticMap π hK hJ hcl
    exact ⟨U, z, hU, hKU, hs, fun q hq ↦ ⟨(hz q hq).2.1, (hz q hq).2.2.2, (hz q hq).2.2.1⟩,
      fun q hq ↦ ((hz q (hKU hq)).1 hq).1, fun q hq hqB ↦ ((hz q (hKU hq)).1 hq).2 hqB⟩
  intro p
  by_cases hp : p ∈ B
  · obtain ⟨N, hN, hNd⟩ := (hfin p hp).t2_separation
    have := (hfin p hp).fintype
    choose g hg using fun e : {e | (e, p) ∈ K} ↦
      exists_quadraticMap_jet (π e.1) (A (e.1, p)) (hsymm (e.1, p) e.2 hp)
    let i₀ := (Fintype.equivFin {e | (e, p) ∈ K}).symm
    refine ⟨_, fun i ↦ N (i₀ i).1, fun i ↦ g (i₀ i), fun i ↦ (hN _).2,
      fun i j hij ↦ hNd (i₀ i).2 (i₀ j).2 fun h ↦ hij (i₀.injective (Subtype.ext h)),
      fun e he ↦ mem_iUnion.2 ⟨i₀.symm ⟨e, he⟩, by simpa using (hN e).1⟩, fun i e hei he ↦ ?_⟩
    obtain rfl : (i₀ i).1 = e := by
      by_contra hne
      exact (hNd (i₀ i).2 he hne).le_bot ⟨hei, (hN e).1⟩
    obtain ⟨hg₁, hg₂⟩ := hg (i₀ i)
    have h₁ := ((hd (g (i₀ i))).continuousWithinAt.sub (hA _ he)).norm
    have h₂ := (((continuousWithinAt_const (b := (g (i₀ i)).2 + (g (i₀ i)).2.flip)).sub
      (hΓ _ ⟨he, hp⟩)).norm)
    filter_upwards [eventually_nhdsWithin_iff.1
        (h₁.eventually_lt_const (show _ < min c ρ by simp [hg₁, hc, hρ])),
      eventually_nhdsWithin_iff.1 (h₂.eventually_lt_const (show _ < ρ by simp [hg₂, hρ]))]
      with y hy₁ hy₂ hyK
    exact ⟨(hy₁ hyK).trans_le (min_le_left _ _),
      fun hyB ↦ ⟨(hy₁ hyK).trans_le (min_le_right _ _), hy₂ ⟨hyK, hyB⟩⟩⟩
  · obtain ⟨S, hS, hSo, hSd, hcov, hSc⟩ := hpieces p hp
    classical
    have := hS.fintype
    let g : Set E → (E₀ →L[ℝ] G) × (E₀ →L[ℝ] E₀ →L[ℝ] G) := fun V ↦
      if h : ∃ e ∈ V, (e, p) ∈ K then (A (h.choose, p), 0) else 0
    let i₀ := (Fintype.equivFin S).symm
    refine ⟨_, fun i ↦ (i₀ i).1, fun i ↦ g (i₀ i).1, fun i ↦ hSo _ (i₀ i).2,
      fun i j hij ↦ hSd (i₀ i).2 (i₀ j).2 fun h ↦ hij (i₀.injective (Subtype.ext h)),
      fun e he ↦ ?_, fun i e hei he ↦ ?_⟩
    · obtain ⟨V, hV, heV⟩ := hcov e he
      exact mem_iUnion.2 ⟨i₀.symm ⟨V, hV⟩, by simpa using heV⟩
    have h : ∃ e ∈ (i₀ i).1, (e, p) ∈ K := ⟨e, hei, he⟩
    have h₁ := ((hd (g (i₀ i).1)).continuousWithinAt.sub (hA _ he)).norm
    have hlt : ‖quadraticDeriv (g (i₀ i).1) (π e) - A (e, p)‖ < c := by
      simpa [g, dif_pos h, quadraticDeriv] using
        hSc _ (i₀ i).2 _ h.choose_spec.1 e hei h.choose_spec.2 he
    filter_upwards [eventually_nhdsWithin_iff.1 (h₁.eventually_lt_const hlt),
      (hB.isOpen_compl.preimage continuous_snd).mem_nhds (x := (e, p)) hp] with y hy₁ hy₂ hyK
    exact ⟨hy₁ hyK, fun hyB ↦ absurd hyB hy₂⟩

end CobordismGeneral.FramedFunctions
