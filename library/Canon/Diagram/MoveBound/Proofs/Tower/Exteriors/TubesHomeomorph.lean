/-
A homeomorphism of space between the tubes of isotopic polygons.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.RayLinking
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.RayStraightening
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.TubeChart
import Canon.Lemmas.Knot.AmbientIsotopyDet

/-!
# A homeomorphism of space between the tubes of isotopic polygons

An isotopy of space carries one rounding onto the other, and with it the charts about the
components.  Rays from both roundings go onto twisted radii, with equally many twists when the
lines of the first corners link alike, so a homeomorphism of space carries side onto side point by
point.  It is replaced inside by the map that keeps the parameters.

## Main results

* `LowDimensionalTopology.Tower.Tube.eventually_exists_homeomorph_tubes`.

This file contains auxiliary lemmas only.
-/

open Set Filter Reidemeister Topology
open Knot (cross)
open scoped Manifold ContDiff Real RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology.Tower.Tube

variable {k n : ℕ}

/-- A homeomorphism that carries side onto side keeps to the open tubes. -/
theorem image_openTube_subset {v w : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3)}
    {o o' : Fin k × ZMod n → Fin 3 → EuclideanSpace ℝ (Fin 3)} {ε : ℝ} [NeZero n] (hn : 3 ≤ n)
    (htube : IsEmbeddedTube (cyclicNext (Fin k) n) v o ε)
    (htube' : IsEmbeddedTube (cyclicNext (Fin k) n) w o' ε)
    {τ : SolidTori k} (hτ : τ.openSet = openTube (cyclicNext (Fin k) n) v o ε)
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (hside : ∀ a, ∀ p ∈ PrismParam, p.2 0 + p.2 1 + p.2 2 = 1 →
      Φ (tubePoint (cyclicNext (Fin k) n) v o ε a p) = tubePoint (cyclicNext (Fin k) n) w o' ε a p)
    (hcore : ∀ i, ∃ x ∈ τ.openPart i, Φ x ∈ openTube (cyclicNext (Fin k) n) w o' ε) :
    Φ '' openTube (cyclicNext (Fin k) n) v o ε ⊆ openTube (cyclicNext (Fin k) n) w o' ε := by
  have hfix : ∀ a : Fin k × ZMod n, cyclicNext (Fin k) n a ≠ a := fun a h => by
    have : Fact (1 < n) := ⟨by omega⟩
    simp [cyclicNext, Prod.ext_iff] at h
  have hO := isOpen_openTube (cyclicNext_injective (Fin k) n) hfix htube'
  rw [← hτ, SolidTori.openSet, image_iUnion]
  refine iUnion_subset fun i => subset_of_isPreconnected_of_disjoint hO
    ((τ.isPreconnected_openPart i).image _ Φ.continuous.continuousOn) ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩ hcl
    obtain ⟨a, p, hp, he⟩ := mem_iUnion.1
      (closure_minimal openTube_subset_tubeSet isCompact_tubeSet.isClosed hcl)
    by_contra hout
    have hsum : p.2 0 + p.2 1 + p.2 2 = 1 :=
      hp.2.2.1.antisymm (not_lt.1 fun h => hout (he ▸ (mem_openTube_iff htube' hp).2 h))
    have hx' : x ∈ openTube (cyclicNext (Fin k) n) v o ε := hτ ▸ mem_iUnion.2 ⟨i, hx⟩
    rw [← Φ.injective ((hside a p hp hsum).trans he)] at hx'
    exact notMem_openTube_of_sum_eq_one htube hp hsum hx'
  · obtain ⟨x, hx, hΦ⟩ := hcore i
    exact ⟨Φ x, ⟨x, hx, rfl⟩, hΦ⟩

/-- **A homeomorphism that carries side onto side gives one that keeps all parameters.** -/
theorem exists_homeomorph_tubeMap {v w : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3)}
    {o o' : Fin k × ZMod n → Fin 3 → EuclideanSpace ℝ (Fin 3)} {ε : ℝ} [NeZero n]
    (htube : IsEmbeddedTube (cyclicNext (Fin k) n) v o ε)
    (htube' : IsEmbeddedTube (cyclicNext (Fin k) n) w o' ε)
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (hside : ∀ a, ∀ p ∈ PrismParam, p.2 0 + p.2 1 + p.2 2 = 1 →
      Φ (tubePoint (cyclicNext (Fin k) n) v o ε a p) = tubePoint (cyclicNext (Fin k) n) w o' ε a p)
    (hopen : Φ '' openTube (cyclicNext (Fin k) n) v o ε = openTube (cyclicNext (Fin k) n) w o' ε)
    (hO : IsOpen (openTube (cyclicNext (Fin k) n) v o ε))
    (hO' : IsOpen (openTube (cyclicNext (Fin k) n) w o' ε)) :
    ∃ Ψ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3), ∀ a, ∀ p ∈ PrismParam,
      Ψ (tubePoint (cyclicNext (Fin k) n) v o ε a p) =
        tubePoint (cyclicNext (Fin k) n) w o' ε a p := by
  classical
  set next := cyclicNext (Fin k) n
  have hclo : ∀ (u : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3))
      (q : Fin k × ZMod n → Fin 3 → EuclideanSpace ℝ (Fin 3)),
      closure (openTube next u q ε) = tubeSet next u q ε := fun u q =>
    (closure_minimal openTube_subset_tubeSet isCompact_tubeSet.isClosed).antisymm
      tubeSet_subset_closure
  have hset : Φ '' tubeSet next v o ε = tubeSet next w o' ε := by
    rw [← hclo, ← hclo, Φ.image_closure, hopen]
  -- one direction of the glued map
  have hglue : ∀ {u u' : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3)}
      {q q' : Fin k × ZMod n → Fin 3 → EuclideanSpace ℝ (Fin 3)}
      (_ : IsEmbeddedTube next u q ε) (_ : IsOpen (openTube next u q ε))
      (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)), Continuous f →
      (∀ a, ∀ p ∈ PrismParam, p.2 0 + p.2 1 + p.2 2 = 1 →
        f (tubePoint next u q ε a p) = tubePoint next u' q' ε a p) →
      Continuous fun x => if x ∈ tubeSet next u q ε then tubeMap next u u' q q' ε x else f x := by
    intro u u' q q' ht ho f hf hfs
    have h1 : ContinuousOn (fun x => if x ∈ tubeSet next u q ε then tubeMap next u u' q q' ε x
        else f x) (tubeSet next u q ε) :=
      (continuousOn_tubeMap ht).congr fun x hx => if_pos hx
    have h2 : ContinuousOn (fun x => if x ∈ tubeSet next u q ε then tubeMap next u u' q q' ε x
        else f x) (openTube next u q ε)ᶜ := by
      refine hf.continuousOn.congr fun x hx => ?_
      by_cases hxs : x ∈ tubeSet next u q ε
      · obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1 hxs
        rw [if_pos hxs, tubeMap_tubePoint ht a hp]
        exact (hfs a p hp (hp.2.2.1.antisymm (not_lt.1 fun h =>
          hx ((mem_openTube_iff ht hp).2 h)))).symm
      · rw [if_neg hxs]
    have h3 := h1.union_of_isClosed h2 isCompact_tubeSet.isClosed ho.isClosed_compl
    rw [show tubeSet next u q ε ∪ (openTube next u q ε)ᶜ = univ from eq_univ_of_forall fun x =>
      (em (x ∈ openTube next u q ε)).imp (fun h => openTube_subset_tubeSet h) id] at h3
    exact continuousOn_univ.1 h3
  have hinv : ∀ {u u' : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3)}
      {q q' : Fin k × ZMod n → Fin 3 → EuclideanSpace ℝ (Fin 3)}
      (_ : IsEmbeddedTube next u q ε) (_ : IsEmbeddedTube next u' q' ε)
      (f g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)), (∀ x, g (f x) = x) →
      (∀ x, f x ∈ tubeSet next u' q' ε → x ∈ tubeSet next u q ε) → ∀ x,
      (fun y => if y ∈ tubeSet next u' q' ε then tubeMap next u' u q' q ε y else g y)
        (if x ∈ tubeSet next u q ε then tubeMap next u u' q q' ε x else f x) = x := by
    intro u u' q q' ht ht' f g hgf hout x
    by_cases hx : x ∈ tubeSet next u q ε
    · obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1 hx
      simp only [if_pos hx, tubeMap_tubePoint ht a hp,
        if_pos (show tubePoint next u' q' ε a p ∈ tubeSet next u' q' ε from
          mem_iUnion.2 ⟨a, p, hp, rfl⟩), tubeMap_tubePoint ht' a hp]
    · simp only [if_neg hx, if_neg (fun h => hx (hout x h)), hgf]
  have hside' : ∀ a, ∀ p ∈ PrismParam, p.2 0 + p.2 1 + p.2 2 = 1 →
      Φ.symm (tubePoint next w o' ε a p) = tubePoint next v o ε a p := fun a p hp hs => by
    rw [← hside a p hp hs, Φ.symm_apply_apply]
  refine ⟨
    { toFun := fun x => if x ∈ tubeSet next v o ε then tubeMap next v w o o' ε x else Φ x
      invFun := fun x => if x ∈ tubeSet next w o' ε then tubeMap next w v o' o ε x else Φ.symm x
      left_inv := hinv htube htube' Φ Φ.symm Φ.symm_apply_apply fun x hx => by
        rw [← hset] at hx
        obtain ⟨y, hy, he⟩ := hx
        rwa [← Φ.injective he]
      right_inv := hinv htube' htube Φ.symm Φ Φ.apply_symm_apply fun x hx => by
        rw [← hset]
        exact ⟨_, hx, Φ.apply_symm_apply x⟩
      continuous_toFun := hglue htube hO Φ Φ.continuous hside
      continuous_invFun := hglue htube' hO' Φ.symm Φ.symm.continuous hside' }, fun a p hp => ?_⟩
  show (if _ then _ else _) = _
  rw [if_pos (show tubePoint next v o ε a p ∈ tubeSet next v o ε from mem_iUnion.2 ⟨a, p, hp, rfl⟩),
    tubeMap_tubePoint htube a hp]

/-- **The rays of one side.**  A homeomorphism takes short rays from the polygon onto twisted radii
of oriented charts about a rounding, and the line of the first corners links the rounding as a
twisted longitude does. -/
theorem exists_straightened_side [NeZero n] {v : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3)}
    {ν : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ}
    {o : Fin k × ZMod n → Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hfr : IsTubeFrame (cyclicNext (Fin k) n) v ν o)
    (hpos : ∀ a, 0 < ⟪v (cyclicNext (Fin k) n a) - v a, cross (o a 0) (o a 1)⟫) {ε₁ : ℝ}
    (hε₁ : 0 < ε₁) {τ : SolidTori k} (hτ : τ.map = torusMap v o ε₁) {e : ℝ} (he : 0 < e)
    (he4 : e ≤ 1 / 4) {H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)}
    (hH : ∀ i z u, ∀ s ∈ Icc 0 (ε₁ / 2), H (coreLoop v i z + s • rayVel o i (z, u)) =
      roundLoop v e i z + s • rayVel o i (z, u))
    (hcorner : ∀ (i : Fin k) (K : ℝ → EuclideanSpace ℝ (Fin 3)) (hK : ContDiff ℝ 1 K)
      (hp : Function.Periodic K (2 * π)),
      (∀ u, K u = roundedCurve e v i (u * (n / (2 * π)))) →
      ∃ l l' : C(Circle, ↥(range K)ᶜ),
        (∀ u, (l (Circle.exp u) : EuclideanSpace ℝ (Fin 3)) = cornerLoop v o ε₁ i u) ∧
        (∀ z, (l' z : EuclideanSpace ℝ (Fin 3)) =
          roundLoop v e i z + (ε₁ / 2) • rayVel o i (z, 1)) ∧
        Knot.loopLinking hK hp l = Knot.loopLinking hK hp l')
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : ∀ i u, L i u = roundedCurve e v i (u * (n / (2 * π))))
    {j : Fin k → Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ : Fin k → EuclideanSpace ℝ (Fin 3) → ℂ} (hj : ∀ i, IsOpenEmbedding (j i))
    (hdisj : Pairwise (Function.onFun Disjoint fun i => range (j i)))
    (hψ : ∀ i, ContDiffOn ℝ 1 (ψ i) (range (j i))) (hψj : ∀ i p, ψ i (j i p) = p.2)
    (hcore : ∀ i θ, j i (Circle.exp θ, 0) = L i θ)
    (hsign : ∀ i θ a b, 0 < ⟪deriv (L i) θ, cross a b⟫ →
      0 < planeCross (fderiv ℝ (ψ i) (L i θ) a) (fderiv ℝ (ψ i) (L i θ) b)) :
    ∃ (t : Fin k → ℤ) (r : ℝ), 0 < r ∧ r ≤ ε₁ / 2 ∧ ∀ s₁ ∈ Ioc 0 r,
      (∃ Ψ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3), ∀ i x, ∀ s ∈ Icc 0 s₁,
        Ψ (coreLoop v i x.1 + s • rayVel o i x) =
          j i (x.1, s • ((x.1 ^ t i * x.2 : Circle) : ℂ))) ∧
      ∀ i (hK : ContDiff ℝ 1 (L i)) (hp : Function.Periodic (L i) (2 * π)),
        ∃ l l' : C(Circle, ↥(range (L i))ᶜ),
          (∀ u, (l (Circle.exp u) : EuclideanSpace ℝ (Fin 3)) = cornerLoop v o ε₁ i u) ∧
          (∀ z, (l' z : EuclideanSpace ℝ (Fin 3)) = j i (z, s₁ • ((z ^ t i : Circle) : ℂ))) ∧
          Knot.loopLinking hK hp l = Knot.loopLinking hK hp l' := by
  have hLr : ∀ i θ, L i θ = roundLoop v e i (Circle.exp θ) := fun i θ => by
    rw [hL, roundLoop_exp]
  have hcore' : ∀ i z, j i (z, 0) = roundLoop v e i z := fun i z => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    rw [hcore, hLr]
  have hoff : ∀ i z (x : Circle × Circle), ∀ s ∈ Ioc 0 (ε₁ / 2),
      roundLoop v e i x.1 + s • rayVel o i x ≠ roundLoop v e i z := fun i z x s hs h => by
    have hz := hH i z 1 0 ⟨le_rfl, by linarith⟩
    simp only [zero_smul, add_zero] at hz
    rw [← hH i x.1 x.2 s ⟨hs.1.le, hs.2⟩, ← hz] at h
    have := injOn_polygon_rays hε₁ hτ (x := (x.1, x.2)) (y := (z, 1)) hs
      (t := 0) ⟨le_rfl, by linarith⟩ (i := i) (l := i)
      (by simpa using H.injective h)
    exact hs.1.ne' this.2.2
  obtain ⟨t, r, hr, hrs, hall⟩ := exists_straightened_rays hfr hpos he he4 (half_pos hε₁)
    (fun i p hp q hq h => by
      simp only [tubeRayPoint] at h
      rw [← hH i p.1.1 p.1.2 p.2 ⟨hp.2.1.le, hp.2.2⟩,
        ← hH i q.1.1 q.1.2 q.2 ⟨hq.2.1.le, hq.2.2⟩] at h
      obtain ⟨-, h1, h2⟩ := injOn_polygon_rays hε₁ hτ hp.2 ⟨hq.2.1.le, hq.2.2⟩ (H.injective h)
      exact Prod.ext h1 h2)
    hj hdisj hψ hψj hcore' fun i θ a b h => by
      rw [← hLr]
      refine hsign i θ a b ?_
      rwa [show (L i : ℝ → _) = fun s => roundedCurve e v i (s * (n / (2 * π))) from
        funext (hL i)]
  refine ⟨t, r, hr, hrs, fun s₁ hs₁ => ?_⟩
  obtain ⟨⟨Ψ, hΨ⟩, hhom⟩ := hall s₁ hs₁
  refine ⟨⟨H.trans Ψ, fun i x s hs => ?_⟩, fun i hK hp => ?_⟩
  · rw [Homeomorph.trans_apply, hH i x.1 x.2 s ⟨hs.1, hs.2.trans (hs₁.2.trans hrs)⟩]
    exact hΨ i x s hs
  obtain ⟨l, l₁, hl, hl₁, he₁⟩ := hcorner i _ hK hp (hL i)
  obtain ⟨M, hM, hMoff, hM0, hM1⟩ := hhom i
  have hmem : ∀ p ∈ range (L i), ∃ z, p = roundLoop v e i z := by
    rintro _ ⟨θ, rfl⟩; exact ⟨_, hLr i θ⟩
  have hρ : ∀ u, max s₁ (min (ε₁ / 2) (ε₁ / 2 - 2 * u * (ε₁ / 2 - s₁))) ∈ Ioc 0 (ε₁ / 2) :=
    fun u => ⟨hs₁.1.trans_le (le_max_left _ _), max_le (hs₁.2.trans hrs) (min_le_left _ _)⟩
  -- first shorten the rays, then follow the homotopy of the chart
  let N : C(ℝ × Circle, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun p => if p.1 ≤ 1 / 2 then roundLoop v e i p.2 +
        max s₁ (min (ε₁ / 2) (ε₁ / 2 - 2 * p.1 * (ε₁ / 2 - s₁))) • rayVel o i (p.2, 1)
      else M (2 * p.1 - 1, p.2), by
      have h1 := continuous_roundLoop he he4 v i
      have h2 := continuous_rayVel o i
      refine continuous_if_le continuous_fst continuous_const (by fun_prop) (by fun_prop)
        fun p hp => ?_
      rw [hp, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, hM0,
        show ε₁ / 2 - 2 * (1 / 2) * (ε₁ / 2 - s₁) = s₁ by ring,
        min_eq_right (hs₁.2.trans hrs), max_self]⟩
  have hN : ∀ p, N p ∉ range (L i) := fun p hmem' => by
    obtain ⟨z, hz⟩ := hmem _ hmem'
    by_cases h : p.1 ≤ 1 / 2
    · simp only [N, ContinuousMap.coe_mk, if_pos h] at hz
      exact hoff i z (p.2, 1) _ (hρ p.1) hz
    · simp only [N, ContinuousMap.coe_mk, if_neg h] at hz
      exact hMoff _ z hz
  obtain ⟨l', hl'⟩ := exists_rayLoop (K := L i) (f := fun z => N (1, z)) (by fun_prop) fun z => hN _
  refine ⟨l, l', hl, fun z => (hl' z).trans ?_, he₁.trans ?_⟩
  · show (if (1 : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, hM1]
  refine (loopLinking_eq_of_homotopy hK hp hK hp
    ⟨fun p => L i p.2, hK.continuous.comp continuous_snd⟩ N (fun _ s => hp s)
    (fun u _ s z h => hN (u, z) ⟨s, h⟩) (fun _ => rfl) (fun _ => rfl) l₁ (fun z => ?_) l'
    fun z => (hl' z).symm).symm
  show (if (0 : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [if_pos (by norm_num), hl₁, mul_zero, zero_mul, sub_zero, min_self,
    max_eq_right (hs₁.2.trans hrs)]

/-- **The tubes of isotopic polygons are carried into each other by a homeomorphism of space.** -/
theorem eventually_exists_homeomorph_tubes [NeZero n] (hn : 3 ≤ n)
    {v w : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3)}
    (hv : IsEmbedded (cyclicNext (Fin k) n) v) (hw : IsEmbedded (cyclicNext (Fin k) n) w)
    {νv νw : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ}
    {o o' : Fin k × ZMod n → Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hfr : IsTubeFrame (cyclicNext (Fin k) n) v νv o)
    (hfr' : IsTubeFrame (cyclicNext (Fin k) n) w νw o')
    (hpos : ∀ a, 0 < ⟪v (cyclicNext (Fin k) n a) - v a, cross (o a 0) (o a 1)⟫)
    (hpos' : ∀ a, 0 < ⟪w (cyclicNext (Fin k) n a) - w a, cross (o' a 0) (o' a 1)⟫)
    (hiso : ∃ᶠ e in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      ∃ L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
        (∀ i u, L i u = roundedCurve e.1 v i (u * (n / (2 * Real.pi)))) ∧
        (∀ i u, L' i u = roundedCurve e.2 w i (u * (n / (2 * Real.pi)))) ∧ L.IsotopicB L')
    (hlink : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ e in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      ∀ (i : Fin k) (K K' : ℝ → EuclideanSpace ℝ (Fin 3)) (hK : ContDiff ℝ 1 K)
        (hp : Function.Periodic K (2 * Real.pi)) (hK' : ContDiff ℝ 1 K')
        (hp' : Function.Periodic K' (2 * Real.pi)) (l : C(Circle, ↥(range K)ᶜ))
        (l' : C(Circle, ↥(range K')ᶜ)),
        (∀ u, K u = roundedCurve e.1 v i (u * (n / (2 * Real.pi)))) →
        (∀ u, K' u = roundedCurve e.2 w i (u * (n / (2 * Real.pi)))) →
        (∀ u, (l (Circle.exp u) : EuclideanSpace ℝ (Fin 3)) = cornerLoop v o ε i u) →
        (∀ u, (l' (Circle.exp u) : EuclideanSpace ℝ (Fin 3)) = cornerLoop w o' ε i u) →
        Knot.loopLinking hK hp l = Knot.loopLinking hK' hp' l') :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ (Φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (τ τ' : SolidTori k),
        (∀ a, ∀ p ∈ PrismParam, Φ (tubePoint (cyclicNext (Fin k) n) v o ε a p) =
          tubePoint (cyclicNext (Fin k) n) w o' ε a p) ∧
        τ.openSet = openTube (cyclicNext (Fin k) n) v o ε ∧
        τ'.openSet = openTube (cyclicNext (Fin k) n) w o' ε ∧
        (∀ i, polyCurve v i 0 ∈ τ.openPart i) ∧ ∀ i, polyCurve w i 0 ∈ τ'.openPart i := by
  have hfix : ∀ a : Fin k × ZMod n, cyclicNext (Fin k) n a ≠ a := fun a h => by
    have : Fact (1 < n) := ⟨by omega⟩
    simp [cyclicNext, Prod.ext_iff] at h
  obtain ⟨sv, hsv, hHv⟩ := exists_homeomorph_roundLoop_rays hv hfr
  obtain ⟨sw, hsw, hHw⟩ := exists_homeomorph_roundLoop_rays hw hfr'
  -- the scale of the tori, of the corner lines and of the rays
  obtain ⟨ε₁, ⟨⟨⟨⟨-, τ₁, hτ₁, -⟩, -, τ₁', hτ₁', -⟩, hlk⟩, hsv₁, hsw₁⟩, hε₁⟩ :=
    (((eventually_exists_solidTori hn hv hfr).and (eventually_exists_solidTori hn hw hfr')).and
      hlink |>.and ((Filter.eventually_of_mem (Ioo_mem_nhdsGT hsv) fun x hx => hx.2).and
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hsw) fun x hx => hx.2)) |>.and
          self_mem_nhdsWithin).exists
  have hε₁' : 0 < ε₁ := hε₁
  have hsmall : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Ioc (0 : ℝ) (1 / 4) :=
    Ioc_mem_nhdsGT (by norm_num)
  -- the roundings
  obtain ⟨⟨e, e'⟩, ⟨L, L', hL, hL', hLL⟩, ⟨⟨⟨he, Hv, hHve⟩, hcorner⟩, ⟨he', Hw, hHwe⟩, hcorner'⟩,
      hlke⟩ :=
    (hiso.and_eventually ((((hsmall.and hHv).and (eventually_loopLinking_cornerLoop hτ₁)).prod_mk
      ((hsmall.and hHw).and (eventually_loopLinking_cornerLoop hτ₁'))).and hlk)).exists
  simp only at hL hL' he Hv hHve hcorner he' Hw hHwe hcorner' hlke
  obtain ⟨D, D', hD, hD', hDl, hDr, hD0, -, hDL⟩ := exists_diffeotopy_apply_of_isotopicB hLL
  let G : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := D 1, invFun := D' 1, left_inv := hDl 1, right_inv := hDr 1
      continuous_toFun := hD.continuous.comp (Continuous.prodMk_right 1)
      continuous_invFun := hD'.continuous.comp (Continuous.prodMk_right 1) }
  have hG : ∀ x, G x = D 1 x := fun _ => rfl
  obtain ⟨j, ψ, hj, hdisj, hψ, hψj, hcore, hsign, htwist⟩ := exists_orientedCharts L'
  have hdiff : ∀ x, DifferentiableAt ℝ (D 1) x := fun x =>
    ((Knot.contDiff_slice hD 1).differentiable (by simp)) x
  let jv : Fin k → Circle × ℂ → EuclideanSpace ℝ (Fin 3) := fun i p => G.symm (j i p)
  have hjv : ∀ i x, x ∈ range (jv i) → G x ∈ range (j i) := by
    rintro i _ ⟨p, rfl⟩; exact ⟨p, (G.apply_symm_apply _).symm⟩
  have hcorev : ∀ i θ, jv i (Circle.exp θ, 0) = L i θ := fun i θ => by
    show G.symm _ = _
    rw [hcore, Homeomorph.symm_apply_eq, hG, hDL]
  obtain ⟨t, rv, hrv, hrv', hallv⟩ := exists_straightened_side hfr hpos hε₁' hτ₁ he.1 he.2
    (fun i z u s hs => hHve i z u s ⟨hs.1, hs.2.trans (by linarith)⟩) hcorner hL (j := jv)
    (ψ := fun i x => ψ i (D 1 x)) (fun i => G.symm.isOpenEmbedding.comp (hj i))
    (fun i l hil => disjoint_left.2 fun x hx hx' =>
      disjoint_left.1 (hdisj hil) (hjv i x hx) (hjv l x hx'))
    (fun i => (hψ i).comp ((Knot.contDiff_slice hD 1).of_le (by norm_cast)).contDiffOn
      fun x hx => hjv i x hx)
    (fun i p => by show ψ i (G (G.symm (j i p))) = p.2; rw [G.apply_symm_apply, hψj])
    hcorev fun i θ a b h => by
      have hx : D 1 (L i θ) ∈ range (j i) := ⟨_, (hcore i θ).trans (hDL i θ).symm⟩
      have hψd : DifferentiableAt ℝ (ψ i) (D 1 (L i θ)) :=
        ((hψ i).contDiffAt ((hj i).isOpen_range.mem_nhds hx)).differentiableAt one_ne_zero
      have hd : deriv (L' i) θ = fderiv ℝ (D 1) (L i θ) (deriv (L i) θ) := by
        rw [show (L' i : ℝ → _) = fun s => D 1 (L i s) from funext fun s => (hDL i s).symm]
        exact (((hdiff _).hasFDerivAt).comp_hasDerivAt θ
          ((L.contDiff i).differentiable (by simp) θ).hasDerivAt).deriv
      have h1 := hsign i θ (fderiv ℝ (D 1) (L i θ) a) (fderiv ℝ (D 1) (L i θ) b) (by
        rw [hd]
        have := inner_cross_map (fderiv ℝ (D 1) (L i θ)).toLinearMap (deriv (L i) θ) a b
        simp only [ContinuousLinearMap.coe_coe] at this
        rw [this]
        exact mul_pos (Knot.det_fderiv_pos_of_isotopy hD hD' hDl hD0 1 _) h)
      rw [show (fun x => ψ i (D 1 x)) = ψ i ∘ D 1 from rfl, fderiv_comp _ hψd (hdiff _)]
      rw [← hDL i θ] at h1
      simpa using h1
  obtain ⟨t', rw', hrw, hrw', hallw⟩ := exists_straightened_side hfr' hpos' hε₁' hτ₁' he'.1 he'.2
    (fun i z u s hs => hHwe i z u s ⟨hs.1, hs.2.trans (by linarith)⟩) hcorner' hL'
    hj hdisj hψ hψj hcore hsign
  set r := min rv rw'
  have hr : 0 < r := lt_min hrv hrw
  -- equally many twists
  have htt : t = t' := by
    funext i
    have hK : ContDiff ℝ 1 (L i) := (L.contDiff i).of_le (by norm_cast)
    have hK' : ContDiff ℝ 1 (L' i) := (L'.contDiff i).of_le (by norm_cast)
    obtain ⟨-, hv'⟩ := hallv r ⟨hr, min_le_left _ _⟩
    obtain ⟨-, hw'⟩ := hallw r ⟨hr, min_le_right _ _⟩
    obtain ⟨l, m, hl, hm, e₁⟩ := hv' i hK (L.periodic i)
    obtain ⟨l', m', hl', hm', e₂⟩ := hw' i hK' (L'.periodic i)
    obtain ⟨mG, hmG⟩ := exists_rayLoop (K := L' i) (f := fun z => G (m z)) (by fun_prop)
      fun z ⟨s, hs⟩ => (m z).2 ⟨s, G.injective ((congrArg G rfl).trans
        ((hG _).trans ((hDL i s).trans hs)))⟩
    have e₃ : Knot.loopLinking hK' (L'.periodic i) mG = Knot.loopLinking hK (L.periodic i) m :=
      loopLinking_eq_of_isotopy hK (L.periodic i) hK' (L'.periodic i)
        ⟨fun p => D p.1 p.2, hD.continuous⟩
        (fun u _ => Function.LeftInverse.injective (g := D' u) (hDl u)) hD0
        (fun s => (hDL i s).symm) m mG fun z => hmG z
    refine htwist i hK' (L'.periodic i) r hr (t i) (t' i) mG m' (fun z => ?_) hm' ?_
    · rw [hmG, hm]
      exact G.apply_symm_apply _
    · rw [e₃, ← e₁, hlke i _ _ hK (L.periodic i) hK' (L'.periodic i) l l' (hL i) (hL' i) hl hl', e₂]
  subst htt
  filter_upwards [eventually_exists_solidTori hn hv hfr, eventually_exists_solidTori hn hw hfr',
    Ioo_mem_nhdsGT (show 0 < 2 * r by linarith)] with ε hτv hτw hε
  obtain ⟨htube, τ, hτ, hτO⟩ := hτv
  obtain ⟨htube', τ', hτ', hτO'⟩ := hτw
  have hhalf : ε / 2 ∈ Ioc 0 r := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  obtain ⟨⟨Ψ, hΨ⟩, -⟩ := hallv (ε / 2) ⟨hhalf.1, hhalf.2.trans (min_le_left _ _)⟩
  obtain ⟨⟨Ψ', hΨ'⟩, -⟩ := hallw (ε / 2) ⟨hhalf.1, hhalf.2.trans (min_le_right _ _)⟩
  obtain ⟨R, b, hRout, hR⟩ := exists_homeomorph_rescale (a := 1) (κ := 1 / 3) one_pos (by norm_num)
  -- from the side onto the rays
  have hshrink : ∀ (u : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3))
      (q : Fin k × ZMod n → Fin 3 → EuclideanSpace ℝ (Fin 3)) (σ : SolidTori k),
      σ.map = torusMap u q ε → ∃ S : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
        ∀ i (x : Circle × Circle), ∀ δ ∈ Icc (0 : ℝ) 1,
          S (torusMap u q ε i (x.1, δ • (x.2 : ℂ))) =
            coreLoop u i x.1 + (2 * ε * ((δ / 3) / (1 + δ / 3))) • rayVel q i x := by
    intro u q σ hσ
    choose S hS hSout using fun i => Knot.exists_homeomorph_of_isOpenEmbedding
      (σ.isOpenEmbedding i) R (C := univ ×ˢ Metric.closedBall 0 b)
      (isCompact_univ.prod (isCompact_closedBall _ _))
      fun y hy => hRout y (le_of_lt (by simpa using hy))
    obtain ⟨T, hT, -⟩ := exists_homeomorph_forall_apply S (B := fun i => range (σ.map i))
      (fun i x hx => hSout i x hx) fun i l hil => σ.disjoint i l hil
    refine ⟨T, fun i x δ hδ => ?_⟩
    have h := hS i (polarPoint (x, δ))
    rw [hR x δ hδ, hσ] at h
    rw [hT i _ ⟨(x.1, δ • (x.2 : ℂ)), by rw [hσ]⟩]
    refine h.trans ?_
    show torusMap u q ε i (x.1, (δ * (1 / 3)) • (x.2 : ℂ)) = _
    rw [torusMap_polar u q ε i x.1 x.2 ⟨by linarith [hδ.1], by linarith [hδ.2]⟩,
      show δ * (1 / 3) = δ / 3 by ring]
  obtain ⟨S, hS⟩ := hshrink v o τ hτ
  obtain ⟨S', hS'⟩ := hshrink w o' τ' hτ'
  let Φ := S.trans ((Ψ.trans G).trans (Ψ'.symm.trans S'.symm))
  have hΦ : ∀ i (x : Circle × Circle), ∀ δ ∈ Icc (0 : ℝ) 1,
      Φ (torusMap v o ε i (x.1, δ • (x.2 : ℂ))) = torusMap w o' ε i (x.1, δ • (x.2 : ℂ)) := by
    intro i x δ hδ
    have hs : 2 * ε * ((δ / 3) / (1 + δ / 3)) ∈ Icc 0 (ε / 2) := by
      have := hε.1
      have := hδ.1
      refine ⟨by positivity, ?_⟩
      have : δ / 3 / (1 + δ / 3) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by linarith)]; linarith [hδ.2]
      nlinarith
    simp only [Φ, Homeomorph.trans_apply, hS i x δ hδ, hΨ i x _ hs]
    rw [G.apply_symm_apply, ← hΨ' i x _ hs, Homeomorph.symm_apply_apply, ← hS' i x δ hδ,
      Homeomorph.symm_apply_apply]
  have hside : ∀ a, ∀ p ∈ PrismParam, p.2 0 + p.2 1 + p.2 2 = 1 →
      Φ (tubePoint (cyclicNext (Fin k) n) v o ε a p) =
        tubePoint (cyclicNext (Fin k) n) w o' ε a p := fun a p hp hsum => by
    obtain ⟨z, u, hzu⟩ := exists_torusMap_eq_tubePoint ε a hp hsum
    rw [← hzu v o, ← hzu w o']
    simpa using hΦ a.1 (z, u) 1 (right_mem_Icc.2 zero_le_one)
  have hzero : ∀ i, Φ (torusMap v o ε i (1, 0)) = torusMap w o' ε i (1, 0) := fun i => by
    simpa using hΦ i (1, 1) 0 (left_mem_Icc.2 zero_le_one)
  have hmem : ∀ (σ : SolidTori k) (i : Fin k), σ.map i (1, 0) ∈ σ.openPart i := fun σ i =>
    ⟨(1, 0), ⟨mem_univ _, by simp⟩, rfl⟩
  have hsub := image_openTube_subset hn htube htube' hτO Φ hside fun i =>
    ⟨_, hmem τ i, by
      rw [hτ, hzero, ← hτO', ← hτ']
      exact mem_iUnion.2 ⟨i, hmem τ' i⟩⟩
  have hsub' := image_openTube_subset hn htube' htube hτO' Φ.symm
    (fun a p hp hs => by rw [← hside a p hp hs, Φ.symm_apply_apply]) fun i =>
    ⟨_, hmem τ' i, by
      rw [hτ', ← hzero, Φ.symm_apply_apply, ← hτO, ← hτ]
      exact mem_iUnion.2 ⟨i, hmem τ i⟩⟩
  obtain ⟨Ω, hΩ⟩ := exists_homeomorph_tubeMap htube htube' Φ hside
    (hsub.antisymm fun x hx => ⟨Φ.symm x, hsub' ⟨x, hx, rfl⟩, Φ.apply_symm_apply x⟩)
    (isOpen_openTube (cyclicNext_injective (Fin k) n) hfix htube)
    (isOpen_openTube (cyclicNext_injective (Fin k) n) hfix htube')
  have hpoly : ∀ (u : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3))
      (q : Fin k × ZMod n → Fin 3 → EuclideanSpace ℝ (Fin 3)) (σ : SolidTori k),
      σ.map = torusMap u q ε → ∀ i, polyCurve u i 0 ∈ σ.openPart i := fun u q σ hσ i => by
    have h := hmem σ i
    rw [hσ, torusMap_zero, ← Circle.exp_zero, coreLoop_exp, zero_mul] at h
    exact h
  exact ⟨Ω, τ, τ', hΩ, hτO, hτO', hpoly v o τ hτ, hpoly w o' τ' hτ'⟩

end LowDimensionalTopology.Tower.Tube
