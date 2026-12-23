/-
The rest of the 3-sphere folds into a handlebody cut along a complete system of discs.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Waldhausen.OpenSides
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.Proofs.CutSphere
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.Proofs.FoldedSide
import Canon.Lemmas.HandleCalculus.Proofs.Extension.SphereSystem
import Canon.Lemmas.Links2.Proofs.DiscSlabs.DiscSystem
import Canon.Lemmas.FurtherNotions.ShadowDrawing.Reflection

/-!
# The fold of the 3-sphere into a cut handlebody

A handlebody in the 3-sphere, cut along a complete system of discs, is a ball.  The reflection in
the sphere about this ball puts the rest of the 3-sphere into it and does not move the sphere.

## Main definition

* `ComparisonTheorems.SkeinHermitianForm.cutSide`: what the slabs of a disc system leave of the side.

## Main results

* `ComparisonTheorems.SkeinHermitianForm.exists_fold`: the reflection.
* `ComparisonTheorems.SkeinHermitianForm.exists_isSlabFold`: the reflection together with coordinates
  about the discs.
-/

open Set Metric Function Topology Canon Canon.Chartwise WaldhausenSphere
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm

/-- What the open flat slabs of a disc system leave of the side. -/
def cutSide {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {h : N → ℝ} (D : DiscSystem h) : Set N :=
  {x | 0 ≤ h x ∧ ∀ i, ∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 → |p.2| < D.height i → D.chart i p ≠ x}

/-- The cut side is the manifold `0 ≤ h` cut along the discs of the system. -/
theorem image_cut_slabMap {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ} (D : DiscSystem h) :
    Subtype.val '' Published2.DiscSlabs.cut (Published2.Links.DiscSlabs.slabMap D) = cutSide D := by
  ext y
  have hcut : ∀ hy : 0 ≤ h y, (⟨y, hy⟩ : {x // 0 ≤ h x}) ∈
      Published2.DiscSlabs.cut (Published2.Links.DiscSlabs.slabMap D) ↔
      ∀ i, ∀ q : ℂ × ℝ, ‖q.1‖ ≤ 1 → |q.2| < D.height i → D.chart i q ≠ y := by
    intro hy
    simp only [Published2.DiscSlabs.cut, mem_compl_iff, mem_iUnion, not_exists]
    refine forall_congr' fun i => ⟨fun h1 q hq hq' h2 => h1 ?_, ?_⟩
    · have h3 : |(D.height i)⁻¹ * q.2| < 1 := by
        rwa [abs_mul, abs_of_pos (inv_pos.2 (D.height_pos i)), inv_mul_lt_one₀ (D.height_pos i)]
      refine ⟨(⟨q.1, mem_closedBall_zero_iff.2 hq⟩, ⟨_, abs_le.1 h3.le⟩), h3, Subtype.ext ?_⟩
      show D.chart i (q.1, D.height i * ((D.height i)⁻¹ * q.2)) = y
      rw [mul_inv_cancel_left₀ (D.height_pos i).ne']
      exact h2
    · rintro h1 ⟨p, hp, hpy⟩
      refine h1 (p.1, D.height i * p.2) (mem_closedBall_zero_iff.1 p.1.2) ?_
        (congrArg Subtype.val hpy)
      rw [abs_mul, abs_of_pos (D.height_pos i)]
      exact mul_lt_of_lt_one_right (D.height_pos i) hp
  constructor
  · rintro ⟨⟨y, hy⟩, h1, rfl⟩
    exact ⟨hy, (hcut hy).1 h1⟩
  · exact fun ⟨hy, h1⟩ => ⟨⟨y, hy⟩, (hcut hy).2 h1, rfl⟩

variable {h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ}

/-- The part cut off by a complete disc system of the 3-sphere is a ball, and the rest of the
3-sphere folds into it. -/
theorem exists_fold (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hh : IsRegularSide h) (D : DiscSystem h) (hconn : IsConnected ({x | h x = 0} \ D.rims))
    (hcard : homTwoCard {x // h x = 0} ≤ 2 ^ (2 * D.card)) :
    ∃ K θ, Continuous θ ∧ Injective θ ∧ IsClosed K ∧ K ∪ cutSide D = univ ∧
      MapsTo θ K (cutSide D) ∧ ∀ x ∈ K, x ∈ cutSide D → θ x = x := by
  obtain ⟨g, hg, hgs, ⟨q⟩⟩ := exists_isCut_sphere hh D hconn hcard
  have hgc := hgs.contMDiff.continuous
  have hz : IsCompact {x | g x = 0} := (isClosed_eq hgc continuous_const).isCompact
  have hcomp : ∀ x, g x = 0 → connectedComponentIn {y | g y = 0} x = {y | g y = 0} := fun x hx =>
    hgs.isConnected_zeros.isPreconnected.connectedComponentIn hx
  obtain ⟨x₀, hx₀⟩ := hgs.isConnected_zeros.nonempty
  obtain ⟨c, hc, hcore, hsign⟩ := HandleCalculus.exists_sphereChart_of_isSphereSystem o.toOther
    (h := g) ⟨hgs.contMDiff, hgs.regular, hz,
      fun x hx => ⟨(Homeomorph.setCongr (hcomp x hx)).trans q⟩⟩ hx₀
  rw [hcomp x₀ hx₀] at hcore
  have hpos : {x | 0 ≤ g x} \ {x | g x = 0} = {x | 0 < g x} := by
    ext x
    rw [mem_ofPred_eq, lt_iff_le_and_ne, ne_comm]
    rfl
  obtain ⟨ρ, hρ, hρK, hρB⟩ := FurtherNotions.ShadowDrawing.exists_reflection hc.isOpenEmbedding
    (K := {x | 0 ≤ g x}) hcore (fun x hx => hx.ge) (isClosed_le continuous_const hgc)
    (hpos ▸ isOpen_lt continuous_const hgc)
    (hpos ▸ isPreconnected_pos hgs.contMDiff hgs.regular hgs.isConnected.isPreconnected)
    (hpos ▸ ⟨c (Classical.arbitrary _, 1), (hsign _ _).1.2 one_pos⟩)
  obtain ⟨Φ, -, -, hΦ⟩ := Published2.Links.DiscSlabs.exists_homeomorph_side D
  rw [image_cut_slabMap, ← hg.side_eq] at hΦ
  have hfix : ∀ x, g x = 0 → ρ x = x := fun x hx => (hρB x hx.ge x hx.ge).2 ⟨rfl, hx⟩
  have hmem : ∀ x, x ∈ cutSide D ↔ 0 ≤ g (Φ.symm x) := fun x => by
    rw [← hΦ]
    exact ⟨fun ⟨y, hy, hyx⟩ => by rwa [← hyx, Φ.symm_apply_apply], fun hx =>
      ⟨_, hx, Φ.apply_symm_apply x⟩⟩
  refine ⟨{x | g (Φ.symm x) ≤ 0}, fun x => Φ (ρ (Φ.symm x)), by fun_prop, fun x y hxy => ?_,
    isClosed_le (by fun_prop) continuous_const, ?_, fun x hx => ?_, fun x hx hxB => ?_⟩
  · have h1 := congrArg ρ (Φ.injective hxy)
    rw [hρ, hρ] at h1
    exact Φ.symm.injective h1
  · exact eq_univ_of_forall fun x => (le_total (g (Φ.symm x)) 0).imp id (hmem x).2
  · rw [hmem, Φ.symm_apply_apply]
    rcases (show g (Φ.symm x) ≤ 0 from hx).lt_or_eq with h1 | h1
    · exact (hρK _).resolve_left h1.not_ge
    · rw [hfix _ h1]
      exact h1.ge
  · show Φ (ρ (Φ.symm x)) = x
    rw [hfix _ (le_antisymm hx ((hmem x).1 hxB)), Φ.apply_symm_apply]

/-- **The fold.** A complete disc system of the 3-sphere with slabs of one thickness gives a fold of
the rest of the 3-sphere into the cut side. -/
theorem exists_isSlabFold
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hh : IsRegularSide h) (D : DiscSystem h) (hconn : IsConnected ({x | h x = 0} \ D.rims))
    (hcard : homTwoCard {x // h x = 0} ≤ 2 ^ (2 * D.card)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hD : ∀ i, D.height i = ε) {δ : Fin D.card → ℝ} (hδ : ∀ i, |δ i| = 1) :
    ∃ K θ, IsSlabFold {x | 0 ≤ h x} {x | h x ≤ 0} K (cutSide D)
      (fun i p => D.chart i (p.1, δ i * p.2)) ε θ := by
  obtain ⟨K, θ, hθ, hi, hK, hcov, hm, hfix⟩ := exists_fold o hh D hconn hcard
  have habs : ∀ i (x : ℝ), |δ i * x| = |x| := fun i x => by rw [abs_mul, hδ, one_mul]
  have hbox : ∀ i, ∀ p ∈ discBox ε, (p.1, δ i * p.2) ∈ slab (D.height i) := fun i p hp => by
    rw [hD i]
    exact ⟨hp.1, abs_le.1 ((habs i _).trans_le (abs_le.2 hp.2))⟩
  have hsrc : ∀ i, ∀ p ∈ discBox ε, (p.1, δ i * p.2) ∈ (D.chart i).source := fun i p hp =>
    D.slab_subset i (hbox i p hp)
  have hcont : ∀ i, ContinuousOn (fun p : ℂ × ℝ => D.chart i (p.1, δ i * p.2)) (discBox ε) :=
    fun i => (D.chart i).continuousOn.comp (by fun_prop) (hsrc i)
  have hH : ∀ i, ∀ p ∈ discBox ε, 0 ≤ h (D.chart i (p.1, δ i * p.2)) ↔ ‖p.1‖ ≤ 1 := fun i p hp =>
    (D.isMeridianChart i).nonneg_iff (hsrc i p hp)
  have hinj : ∀ i j, ∀ p ∈ discBox ε, ∀ q ∈ discBox ε,
      D.chart i (p.1, δ i * p.2) = D.chart j (q.1, δ j * q.2) → i = j ∧ p = q := by
    intro i j p hp q hq he
    obtain ⟨rfl, h1⟩ := D.chart_eq (hbox i p hp) (hbox j q hq) he
    have h0 : δ i ≠ 0 := fun h0 => by simpa [h0] using hδ i
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    exact ⟨rfl, Prod.ext h2 (mul_left_cancel₀ h0 h3)⟩
  have hrest : ∀ i, ∀ p ∈ discBox ε, ‖p.1‖ ≤ 1 →
      (D.chart i (p.1, δ i * p.2) ∈ cutSide D ↔ |p.2| = ε) := by
    intro i p hp hp1
    constructor
    · refine fun h1 => le_antisymm (abs_le.2 hp.2) (not_lt.1 fun h2 => ?_)
      exact h1.2 i (p.1, δ i * p.2) hp1 (by rw [habs, hD i]; exact h2) rfl
    · refine fun h1 => ⟨(hH i p hp).2 hp1, fun j q hq hq' he => ?_⟩
      obtain ⟨rfl, rfl⟩ := D.chart_eq ⟨mem_closedBall_zero_iff.2
        (by linarith [D.height_pos j]), abs_le.1 hq'.le⟩ (hbox i p hp) he
      rw [habs, hD, h1] at hq'
      exact lt_irrefl _ hq'
  refine ⟨K, θ, hε, hε1, hcont, hinj, hH, fun i p hp => ?_, hrest, fun x hx => hx.1, fun x hx => ?_,
    fun i p hp => ?_, hθ, hi, hm, hfix⟩
  · rw [mem_ofPred_eq, ← not_lt, (D.isMeridianChart i).pos_iff _ (hsrc i p hp), not_lt]
  · by_contra hxK
    have h1 : x ∈ interior {x | 0 ≤ h x} := mem_interior.2 ⟨Kᶜ, fun y hy =>
      ((hcov.ge (mem_univ y)).resolve_left hy).1, hK.isOpen_compl, hxK⟩
    rw [(⟨hh.contMDiff, hh.regular, hh.isCompact⟩ : IsCompactSide h).interior_eq] at h1
    exact (show 0 < h x from h1).not_ge hx
  · have hp2 := abs_le.2 hp.2
    have hmem : ∀ s ∈ Ico (0 : ℝ) 1, (p.1, s * p.2) ∈ discBox ε ∧ |s * p.2| < ε := fun s hs => by
      have h1 : |s * p.2| < ε := by
        rw [abs_mul, abs_of_nonneg hs.1]
        nlinarith [hs.2, abs_nonneg p.2, hs.1]
      exact ⟨⟨hp.1, abs_le.1 h1.le⟩, h1⟩
    have hlim : Filter.Tendsto (fun s : ℝ => D.chart i (p.1, δ i * (s * p.2))) (𝓝[<] 1)
        (𝓝 (D.chart i (p.1, δ i * p.2))) := by
      refine ((D.chart i).continuousAt (hsrc i p hp)).tendsto.comp
        (Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds)
      exact (by fun_prop : Continuous fun s : ℝ => (p.1, δ i * (s * p.2))).tendsto' _ _ (by simp)
    refine hK.mem_of_tendsto hlim ?_
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
    obtain ⟨h1, h2⟩ := hmem s hs
    refine (hcov.ge (mem_univ _)).resolve_right fun h3 => ?_
    exact h2.ne ((hrest i _ h1 ((hH i _ h1).1 h3.1)).1 h3)

end ComparisonTheorems.SkeinHermitianForm
