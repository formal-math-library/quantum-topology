/-
The deficit of windows of maps that meet the divisors of the points of an open set all or none.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.DeficitDiscs

/-!
# The deficit over an open set

Suppose that maps of the strip meet, in every compact part on whose boundary they avoid the
divisors of a connected set of points inside an open set `P`, all of these divisors or none.  A
limit that meets the divisor of `p ∈ P` takes, at a nearby time, a tuple with a point in any
neighbourhood of `p`, so the maps meet the divisor of `p` near the crossing.  The crossings of the
limits therefore persist, and the count of the deficit needs no complex structure on the target.

## Main results

* `FloerAnalysis.Bubble.eventually_exists_mem_of_isOpen`: crossings persist.
* `FloerAnalysis.Bubble.sum_ncard_add_le_of_isOpen`: the count.
-/

open Set Filter Metric
open HeegaardFloer
open scoped Topology

noncomputable section

namespace FloerAnalysis.Bubble

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The tuples with a point in an open set form an open set. -/
theorem isOpen_setOf_exists_mem {P : Set S} (hP : IsOpen P) :
    IsOpen {x : SymmetricProductSpace S d | ∃ q ∈ SymmetricProductSpace.points x, q ∈ P} := by
  have he : {x : SymmetricProductSpace S d | ∃ q ∈ SymmetricProductSpace.points x, q ∈ P} =
      SymmetricProductSpace.mk '' ⋃ k : Fin d, (fun t : Fin d → S => t k) ⁻¹' P := by
    ext x
    obtain ⟨t, rfl⟩ := SymmetricProductSpace.mk_surjective x
    constructor
    · rintro ⟨q, hq, hqP⟩
      obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hq
      exact ⟨t, mem_iUnion.2 ⟨k, hqP⟩, rfl⟩
    · rintro ⟨t', ht', he⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 ht'
      exact ⟨t' k, he ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩, hk⟩
  rw [he]
  exact SymmetricProductSpace.isOpenQuotientMap_mk.isOpenMap _
    (isOpen_iUnion fun k => hP.preimage (continuous_apply k))

variable [T2Space S] [CompactSpace S] [LocallyConnectedSpace S] {W : Type*} [UniformSpace W]
  {e : SymmetricProductSpace S d → W} (he : Topology.IsInducing e)

include he

/-- **Crossings persist.**  If maps of the strip converge near an isolated crossing of their
limit with the divisor of a point `p` of an open set `P`, avoid the divisors of `P` on the edges
and meet those of a connected part of `P` all or none in compact parts, they eventually meet the
divisor of `p` near the crossing. -/
theorem eventually_exists_mem_of_isOpen {h : ℕ → ℝ × ℝ → SymmetricProductSpace S d}
    {g : ℝ × ℝ → SymmetricProductSpace S d} {z : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : closedBall z ρ ⊆ Ioo (0 : ℝ) 1 ×ˢ univ) (hg : ContinuousOn g (closedBall z ρ))
    (hlim : TendstoLocallyUniformlyOn (fun n y => e (h n y)) (fun y => e (g y)) atTop
      (closedBall z ρ))
    {P : Set S} (hP : IsOpen P)
    (hedge : ∀ n, ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), y ∉ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      ∀ q ∈ P, q ∉ SymmetricProductSpace.points (h n y))
    (hall : ∀ n, ∀ P' ⊆ P, IsPreconnected P' → ∀ Q : Set (ℝ × ℝ), IsCompact Q →
      Q ⊆ Icc (0 : ℝ) 1 ×ˢ univ →
      (∀ q ∈ P', ∀ y ∈ Q, q ∈ SymmetricProductSpace.points (h n y) → y ∈ interior Q) →
        ∀ q ∈ P', ∀ y ∈ Q, q ∈ SymmetricProductSpace.points (h n y) →
          ∀ p ∈ P', ∃ y' ∈ interior Q, p ∈ SymmetricProductSpace.points (h n y'))
    {p : S} (hp : p ∈ P) (hpz : p ∈ SymmetricProductSpace.points (g z))
    (hiso : ∀ y ∈ sphere z ρ, p ∉ SymmetricProductSpace.points (g y)) :
    ∀ᶠ n in atTop, ∃ y ∈ closedBall z ρ ∩ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      p ∈ SymmetricProductSpace.points (h n y) := by
  set F : Set S := {q | ∃ y ∈ sphere z ρ, q ∈ SymmetricProductSpace.points (g y)}
  have hF : IsClosed F := by
    have hK : IsCompact (SymmetricProductSpace.mk ⁻¹' (g '' sphere z ρ) : Set (Fin d → S)) :=
      (((isCompact_sphere z ρ).image_of_continuousOn
        (hg.mono sphere_subset_closedBall)).isClosed.preimage
          SymmetricProductSpace.isQuotientMap_mk.continuous).isCompact
    have he' : F = ⋃ k : Fin d, (fun t : Fin d → S => t k) ''
        (SymmetricProductSpace.mk ⁻¹' (g '' sphere z ρ)) := by
      ext q
      simp only [F, mem_ofPred_eq, mem_iUnion, mem_image, mem_preimage]
      constructor
      · rintro ⟨y, hy, hqy⟩
        obtain ⟨t, ht⟩ := SymmetricProductSpace.mk_surjective (g y)
        obtain ⟨k, hk⟩ := SymmetricProductSpace.mem_points_mk.1 (ht.symm ▸ hqy)
        exact ⟨k, t, ⟨y, hy, ht.symm⟩, hk⟩
      · rintro ⟨k, t, ⟨y, hy, ht⟩, rfl⟩
        exact ⟨y, hy, ht ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩⟩
    rw [he']
    exact isClosed_iUnion_of_finite fun k => (hK.image (continuous_apply k)).isClosed
  obtain ⟨N, hN, hNc, hNsub⟩ := exists_mem_nhds_isClosed_subset
    ((hP.sdiff hF).mem_nhds ⟨hp, fun ⟨y, hy, hpy⟩ => hiso y hy hpy⟩)
  set P' := connectedComponentIn (interior N) p
  have hpP' : p ∈ P' := mem_connectedComponentIn (mem_interior_iff_mem_nhds.2 hN)
  have hP'N : closure P' ⊆ P \ F :=
    (closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) hNc).trans hNsub
  have hP'P : P' ⊆ P := fun q hq => (hP'N (subset_closure hq)).1
  have hT : closedBall z ρ ⊆ Icc (0 : ℝ) 1 ×ˢ univ :=
    hsub.trans (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hz : z ∈ closedBall z ρ := mem_closedBall_self hρ.le
  refine eventually_exists_mem_of_sphere he hg hlim
    (inter_subset_left.trans sphere_subset_closedBall)
    (fun y hy q hq hqy => (hP'N hq).2 ⟨y, hy.1, hqy⟩)
    (fun n y hy hyΩ q hq => hedge n y hy hyΩ q (hP'P hq))
    (fun n => hall n P' hP'P isPreconnected_connectedComponentIn) ?_ hpP'
  have hmem : {x : SymmetricProductSpace S d | ∃ q ∈ SymmetricProductSpace.points x, q ∈ P'} ∈
      𝓝 (g z) :=
    (isOpen_setOf_exists_mem isOpen_interior.connectedComponentIn).mem_nhds ⟨p, hpz, hpP'⟩
  have ht : Tendsto (fun n => h n z) atTop (𝓝 (g z)) :=
    (he.tendsto_nhds_iff).2 (hlim.tendsto_at hz)
  filter_upwards [ht.eventually hmem] with n ⟨q, hq, hqP⟩
  exact ⟨z, ⟨hz, hT hz⟩, q, hqP, hq⟩

/-- **The deficit over an open set.**  Maps of the strip with at most `m` points on each divisor
of a connected open set `P`, none on the edges, meeting in compact parts the divisors of connected
parts of `P` all or none, converge in drifting windows off points of concentration, and near
some of them, `B'`, they meet divisors of `P`: the crossings of the limits with the divisor of
`p ∈ P` and the points of `B'` are at most `m`. -/
theorem sum_ncard_add_le_of_isOpen {κ : Type*} [Fintype κ]
    {f : ℕ → ℝ × ℝ → SymmetricProductSpace S d} {P : Set S} (hPo : IsOpen P)
    (hPc : IsPreconnected P)
    (hedge : ∀ n, ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), y ∉ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      ∀ q ∈ P, q ∉ SymmetricProductSpace.points (f n y))
    (hall : ∀ n, ∀ P' ⊆ P, IsPreconnected P' → ∀ Q : Set (ℝ × ℝ), IsCompact Q →
      Q ⊆ Icc (0 : ℝ) 1 ×ˢ univ →
      (∀ q ∈ P', ∀ y ∈ Q, q ∈ SymmetricProductSpace.points (f n y) → y ∈ interior Q) →
        ∀ q ∈ P', ∀ y ∈ Q, q ∈ SymmetricProductSpace.points (f n y) →
          ∀ p ∈ P', ∃ y' ∈ interior Q, p ∈ SymmetricProductSpace.points (f n y'))
    {m : ℕ}
    (hm : ∀ n, ∀ p ∈ P,
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ SymmetricProductSpace.points (f n z)}.Finite ∧
        {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
          p ∈ SymmetricProductSpace.points (f n z)}.ncard ≤ m)
    {c : ℕ → κ → ℝ} (hc : Pairwise fun i j => Tendsto (fun n => |c n i - c n j|) atTop atTop)
    {B : κ → Set (ℝ × ℝ)} (hB : ∀ j, (B j).Finite)
    (hBS : ∀ j, B j ⊆ Icc (0 : ℝ) 1 ×ˢ univ)
    {g : κ → ℝ × ℝ → SymmetricProductSpace S d}
    (hg : ∀ j, ContinuousOn (g j) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hlim : ∀ j, TendstoLocallyUniformlyOn (fun n z => e (shiftTime (f n) (c n j) z))
      (fun z => e (g j z)) atTop (Icc (0 : ℝ) 1 ×ˢ univ \ B j))
    (hBP : ∀ j, ∀ z ∈ B j, ∀ p ∈ closure P, p ∉ SymmetricProductSpace.points (g j z))
    {B' : κ → Set (ℝ × ℝ)} (hB' : ∀ j, B' j ⊆ B j)
    (hmeet : ∀ j, ∀ z ∈ B' j, ∀ δ > 0, ∀ᶠ n in atTop,
      ∃ y ∈ closedBall z δ ∩ Icc (0 : ℝ) 1 ×ˢ univ,
        ∃ p' ∈ P, p' ∈ SymmetricProductSpace.points (shiftTime (f n) (c n j) y))
    {p : S} (hp : p ∈ P)
    (hA : ∀ j, {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
      p ∈ SymmetricProductSpace.points (g j z)}.Finite) :
    ∑ j, ({z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
      p ∈ SymmetricProductSpace.points (g j z)}.ncard + (B' j).ncard) ≤ m := by
  have hsplit : ∀ (τ : ℝ) (y : ℝ × ℝ), y.1 ∈ Icc (0 : ℝ) 1 →
      y ∉ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) → (y.1, y.2 + τ) ∉ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    fun τ y _ hy hmem => hy ⟨hmem.1, mem_univ _⟩
  have hedge' : ∀ j n, ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      y ∉ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      ∀ q ∈ P, q ∉ SymmetricProductSpace.points (shiftTime (f n) (c n j) y) :=
    fun j n y hy hyΩ => hedge n _ ⟨hy.1, mem_univ _⟩ (hsplit _ y hy.1 hyΩ)
  have hall' : ∀ j n, ∀ P' ⊆ P, IsPreconnected P' → ∀ Q : Set (ℝ × ℝ), IsCompact Q →
      Q ⊆ Icc (0 : ℝ) 1 ×ˢ univ →
      (∀ q ∈ P', ∀ y ∈ Q, q ∈ SymmetricProductSpace.points (shiftTime (f n) (c n j) y) →
        y ∈ interior Q) →
        ∀ q ∈ P', ∀ y ∈ Q, q ∈ SymmetricProductSpace.points (shiftTime (f n) (c n j) y) →
          ∀ p ∈ P', ∃ y' ∈ interior Q,
            p ∈ SymmetricProductSpace.points (shiftTime (f n) (c n j) y') := by
    intro j n P' hP' hPc' Q hQ hQT hin q hq y hy hqy p hp
    set σ : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.refl ℝ).prodCongr (Homeomorph.addRight (c n j))
    obtain ⟨_, hy', hpy'⟩ := hall n P' hP' hPc' (σ '' Q) (hQ.image σ.continuous)
      (fun _ ⟨w, hw, hσw⟩ => hσw ▸ ⟨(hQT hw).1, mem_univ _⟩)
      (fun q hq _ ⟨w, hw, hσw⟩ hqw => by
        subst hσw
        rw [← σ.image_interior]
        exact mem_image_of_mem σ (hin q hq w hw hqw))
      q hq (σ y) (mem_image_of_mem σ hy) hqy p hp
    rw [← σ.image_interior] at hy'
    obtain ⟨w, hw, rfl⟩ := hy'
    exact ⟨w, hw, hpy'⟩
  refine sum_ncard_add_le_of_all_or_none he (h := fun j n => shiftTime (f n) (c n j)) hedge'
    (fun j n => hall' j n P Subset.rfl hPc) (X := fun _ => ∅)
    (fun _ => finite_empty) (fun _ => empty_disjoint _) hB
    (fun j => by rw [sdiff_empty]; exact hBS j) (fun j => by rw [sdiff_empty]; exact hg j)
    (fun j => by rw [union_empty]; exact hlim j) hBP hB' hmeet hp (fun K hK _ => ?_) hA
    fun j z hz hpz r hr => ?_
  · exact (eventually_card_le_of_drift hc (fun n => hm n p hp) hK).mono fun n hn s hs =>
      hn s fun i hi => ⟨(hs i hi).1.1, ⟨(hs i hi).1.2.1, mem_univ _⟩, (hs i hi).2⟩
  · have hzB : z ∉ B j := fun hzB => hBP j z hzB p (subset_closure hp) hpz
    set O := (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∩ (B j ∪ ({y ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
      p ∈ SymmetricProductSpace.points (g j y)} \ {z}))ᶜ
    have hO : O ∈ 𝓝 z := ((isOpen_Ioo.prod isOpen_univ).inter
      ((hB j).union ((hA j).subset sdiff_subset)).isClosed.isOpen_compl).mem_nhds
        ⟨hz, fun h => h.elim hzB fun h' => h'.2 rfl⟩
    obtain ⟨ρ, hρ, hρO⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hO (closedBall_mem_nhds z hr))
    have hsub : closedBall z ρ ⊆ Icc (0 : ℝ) 1 ×ˢ univ \ B j := fun y hy =>
      ⟨prod_mono Ioo_subset_Icc_self Subset.rfl (hρO hy).1.1, fun h => (hρO hy).1.2 (Or.inl h)⟩
    refine (eventually_exists_mem_of_isOpen he hρ (fun y hy => (hρO hy).1.1)
      ((hg j).mono (hsub.trans sdiff_subset)) ((hlim j).mono hsub) hPo (hedge' j) (hall' j) hp hpz
      fun y hy hpy => ?_).mono fun n ⟨y, hy, hpy⟩ => ⟨y, ⟨(hρO hy.1).2, hy.2⟩, hpy⟩
    refine (hρO (sphere_subset_closedBall hy)).1.2 (Or.inr ⟨⟨(hρO
      (sphere_subset_closedBall hy)).1.1, hpy⟩, fun h : y = z => ?_⟩)
    rw [h, mem_sphere, dist_self] at hy
    exact hρ.ne hy

end FloerAnalysis.Bubble

end
