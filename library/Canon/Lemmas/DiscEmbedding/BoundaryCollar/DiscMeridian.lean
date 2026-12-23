/-
Null meridians of flat discs with collared boundary.
-/
import Canon.Lemmas.DiscEmbedding.BoundaryCollar
import Canon.Lemmas.Surface.TypeCircle

/-!
# Null meridians of flat discs

Flat discs with disjoint images are, over the circles, squeezed thickenings of collared discs,
and inside the half collars they stay within radius `η` of them.  Then the meridian at the
centre of such a disc is freely homotopic off all cores to the fibre circle of any radius in
`(η, δ / 2]` over the inner edge of the collar and, along any segment free of the discs, further
in.  So it dies off the cores as soon as such a fibre circle does.

## Main results

* `DiscEmbedding.exists_nullhomotopic_meridian_centre`: the meridian at the centre from any other.
* `DiscEmbedding.IsCollared.exists_nullhomotopic_meridian_centre`: from a fibre circle near the
  rim.
-/

open Set Metric Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- The plane. -/
private abbrev P₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- The closed disc. -/
private abbrev D₂ : Set P₂ := closedBall 0 1

/-- The circle. -/
private abbrev S₁ : Set P₂ := sphere 0 1

/-- A homotopy of circles in a set carries null-homotopy to its start. -/
theorem exists_nullhomotopic_of_homotopy {M : Type*} [TopologicalSpace M] {Y : Set M}
    {G : ℝ → Circle → M}
    (hG : ContinuousOn (fun p : ℝ × Circle => G p.1 p.2) (Icc 0 1 ×ˢ univ))
    (hY : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, G t z ∈ Y) {m : C(Circle, ↥Y)}
    (hm : ∀ z, (m z : M) = G 1 z) (hnull : m.Nullhomotopic) :
    ∃ m' : C(Circle, ↥Y), (∀ z, (m' z : M) = G 0 z) ∧ m'.Nullhomotopic := by
  obtain ⟨y, hy⟩ := hnull
  have hc : Continuous fun p : unitInterval × Circle => G p.1 p.2 :=
    hG.comp_continuous (f := fun p : unitInterval × Circle => ((p.1 : ℝ), p.2)) (by fun_prop)
      fun p => ⟨p.1.2, mem_univ _⟩
  let K : C(unitInterval × Circle, ↥Y) :=
    ⟨fun p => ⟨G p.1 p.2, hY _ p.1.2 _⟩, hc.subtype_mk _⟩
  refine ⟨⟨fun z => K (0, z), by fun_prop⟩, fun _ => rfl, y, ContinuousMap.Homotopic.trans ?_ hy⟩
  exact ⟨{ toContinuousMap := K
           map_zero_left := fun _ => rfl
           map_one_left := fun z => Subtype.ext (hm z).symm }⟩

variable {ι M : Type*} [TopologicalSpace M] {e : ι → D₂ × P₂ → M}

/-- **Meridians of one disc die together**: a null-homotopic meridian over any point of a disc
gives one over the centre, off the cores of disjoint embedded discs. -/
theorem exists_nullhomotopic_meridian_centre (hc : ∀ i, Continuous (e i))
    (hinj : ∀ i, Injective (e i))
    (hdisj : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) (i : ι) (x : D₂) {r : ℝ}
    (hr : 0 < r) {m : C(Circle, ↥(⋃ j, range fun y : D₂ => e j (y, 0))ᶜ)}
    (hm : ∀ z, (m z : M) = e i (x, r • Surface.circlePlane z)) (hnull : m.Nullhomotopic) :
    ∃ m' : C(Circle, ↥(⋃ j, range fun y : D₂ => e j (y, 0))ᶜ),
      (∀ z, (m' z : M) = e i (⟨0, mem_closedBall_self zero_le_one⟩, Surface.circlePlane z)) ∧
        m'.Nullhomotopic := by
  let q : ℝ → Circle → D₂ × P₂ := fun t z =>
    (⟨(projIcc 0 1 zero_le_one t : ℝ) • (x : P₂), by
      rw [mem_closedBall_zero_iff, norm_smul,
        Real.norm_of_nonneg (projIcc 0 1 zero_le_one t).2.1]
      exact mul_le_one₀ (projIcc 0 1 zero_le_one t).2.2 (norm_nonneg _)
        (mem_closedBall_zero_iff.1 x.2)⟩,
      (1 + t * (r - 1)) • Surface.circlePlane z)
  have hcp := Surface.continuous_circlePlane
  have hq : Continuous fun p : ℝ × Circle => q p.1 p.2 := by fun_prop
  have hY : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z,
      e i (q t z) ∈ (⋃ j, range fun y : D₂ => e j (y, 0))ᶜ := by
    intro t ht z
    rintro ⟨_, ⟨j, rfl⟩, y, hy⟩
    obtain rfl : j = i := by_contra fun hne =>
      disjoint_left.1 (hdisj hne) ⟨_, hy⟩ (mem_range_self _)
    have h2 := congrArg Prod.snd (hinj j hy)
    have hpos : 0 < 1 + t * (r - 1) := by
      rcases le_total r 1 with h | h
      · nlinarith [ht.1, ht.2]
      · nlinarith [ht.1, ht.2]
    refine smul_ne_zero hpos.ne' (fun h0 => ?_) h2.symm
    simpa [h0] using Surface.norm_circlePlane z
  obtain ⟨m', hm', hn⟩ := exists_nullhomotopic_of_homotopy
    (G := fun t z => e i (q t z)) ((hc i).comp hq).continuousOn hY
    (fun z => (hm z).trans (congrArg (e i) (Prod.ext (Subtype.ext (by simp [q])) (by simp [q]))))
    hnull
  refine ⟨m', fun z => (hm' z).trans (congrArg (e i) (Prod.ext (Subtype.ext ?_) ?_)), hn⟩ <;>
    simp [q]

variable [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] {f : ι → P₂ → M}
  {F : ι → P₂ × P₂ → M} {δ : ℝ}

/-- **Null meridians of flat discs from fibre circles near the rim.** -/
theorem IsCollared.exists_nullhomotopic_meridian_centre (h : IsCollared F δ)
    (hF : ∀ i, Manifold.IsNormalThickening (f i) (F i))
    (he : ∀ i, TopManifold.IsFlatDiscEmbedding (e i))
    (hdisj : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) {c η ρ : ℝ} (hc : 0 < c)
    (hcη : c ≤ η) (hηρ : η < ρ) (hρ : ρ ≤ δ / 2)
    (hb : ∀ i (s : S₁) (v : P₂), e i (⟨s, sphere_subset_closedBall s.2⟩, v) =
      F i (s, c • OpenPartialHomeomorph.univUnitBall v))
    (hthin : ∀ j, range (e j) ∩ collarUnion F δ ⊆
      ⋃ k, F k '' {p | p ∈ rimBlock (δ / 2) ∧ ‖p.2‖ ≤ η})
    (i : ι) (s : S₁) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hr₀' : r₀ ≤ 1 - δ / 2)
    (hfree : ∀ r ∈ Ico r₀ (1 - δ / 2), ∀ v : P₂, ‖v‖ = ρ → ∀ j, F i (r • (s : P₂), v) ∉ range (e j))
    {m : C(Circle, ↥(⋃ j, range fun y : D₂ => e j (y, 0))ᶜ)}
    (hm : ∀ z, (m z : M) = F i (r₀ • (s : P₂), ρ • Surface.circlePlane z))
    (hnull : m.Nullhomotopic) :
    ∃ m' : C(Circle, ↥(⋃ j, range fun y : D₂ => e j (y, 0))ᶜ),
      (∀ z, (m' z : M) = e i (⟨0, mem_closedBall_self zero_le_one⟩, Surface.circlePlane z)) ∧
        m'.Nullhomotopic := by
  have hs : ‖(s : P₂)‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
  have hρ0 : 0 < ρ := by linarith
  have hFc := (hF i).contMDiffOn.continuousOn
  have hfib : ∀ (a : ℝ), 0 < a → ∀ z, ‖a • Surface.circlePlane z‖ = a := fun a ha z => by
    rw [norm_smul, Surface.norm_circlePlane, mul_one, Real.norm_of_nonneg ha.le]
  -- radially out to the boundary
  have hradial : ∀ r ∈ Icc r₀ 1, ∀ v : P₂, ‖v‖ = ρ → ∀ j, F i (r • (s : P₂), v) ∉ range (e j) := by
    intro r hr v hv j hmem
    rcases lt_or_ge r (1 - δ / 2) with hlt | hge
    · exact hfree r ⟨hr.1, hlt⟩ v hv j hmem
    have hp : ((r • (s : P₂), v) : P₂ × P₂) ∈ rimBlock (δ / 2) := by
      have : ‖r • (s : P₂)‖ = r := by
        rw [norm_smul, hs, mul_one, Real.norm_of_nonneg (hr₀.trans hr.1)]
      exact ⟨hge.trans_eq this.symm, this.trans_le hr.2, hv.trans_le hρ⟩
    obtain ⟨k, p, ⟨hp', hp2⟩, hpe⟩ := mem_iUnion.1
      (hthin j ⟨hmem, mem_iUnion.2 ⟨i, mem_image_of_mem _ hp⟩⟩)
    have hq := rimBlock_half_subset h.pos.le hp
    obtain ⟨-, rfl⟩ := h.eq_of_apply_eq k i p (rimBlock_half_subset h.pos.le hp') _ hq.2.1 hq.2.2
      hpe
    linarith [show ‖v‖ ≤ η from hp2]
  let G₁ : ℝ → Circle → M := fun t z =>
    F i ((1 + t * (r₀ - 1)) • (s : P₂), ρ • Surface.circlePlane z)
  have hrad : ∀ t ∈ Icc (0 : ℝ) 1, 1 + t * (r₀ - 1) ∈ Icc r₀ 1 := fun t ht =>
    ⟨by nlinarith [ht.1, ht.2, h.pos], by nlinarith [ht.1, ht.2, h.pos]⟩
  have hcp := Surface.continuous_circlePlane
  obtain ⟨m₁, hm₁, hn₁⟩ := exists_nullhomotopic_of_homotopy (G := G₁)
    (Y := (⋃ j, range fun y : D₂ => e j (y, 0))ᶜ)
    (hFc.comp (f := fun p : ℝ × Circle =>
      ((1 + p.1 * (r₀ - 1)) • (s : P₂), ρ • Surface.circlePlane p.2)) (by fun_prop)
      fun p hp => ⟨mem_closedBall_zero_iff.2 (by
          rw [norm_smul, hs, mul_one, Real.norm_of_nonneg (hr₀.trans (hrad p.1 hp.1).1)]
          exact (hrad p.1 hp.1).2), mem_univ _⟩)
    (fun t ht z hmem => by
      obtain ⟨j, y, hy⟩ := mem_iUnion.1 hmem
      exact hradial _ (hrad t ht) _ (hfib ρ hρ0 z) j ⟨_, hy⟩)
    (fun z => by rw [hm z]; simp [G₁]) hnull
  -- on the boundary, down to the radius of the disc
  set u : ℝ := c * (√2)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have huρ : u ≤ ρ := by
    have : (√2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two)
    nlinarith
  let G₂ : ℝ → Circle → M := fun t z =>
    F i ((s : P₂), (u + t * (ρ - u)) • Surface.circlePlane z)
  obtain ⟨m₂, hm₂, hn₂⟩ := exists_nullhomotopic_of_homotopy (G := G₂)
    (Y := (⋃ j, range fun y : D₂ => e j (y, 0))ᶜ)
    (hFc.comp (f := fun p : ℝ × Circle =>
      ((s : P₂), (u + p.1 * (ρ - u)) • Surface.circlePlane p.2)) (by fun_prop)
      fun p _ => ⟨sphere_subset_closedBall s.2, mem_univ _⟩)
    (fun t ht z hmem => by
      obtain ⟨j, y, hy⟩ := mem_iUnion.1 hmem
      have hty : ‖(y : P₂)‖ = 1 := by
        rw [← (he j).mem_boundary_iff (y, 0), show e j (y, 0) = G₂ t z from hy]
        exact ((hF i).mem_boundary_iff _ (sphere_subset_closedBall s.2) _).2 s.2
      have hy' : F j ((y : P₂), (0 : P₂)) = G₂ t z := by
        rw [← show e j (y, 0) = G₂ t z from hy,
          show e j (y, 0) = _ from hb j ⟨y, mem_sphere_zero_iff_norm.2 hty⟩ 0]
        simp
      have hw : 0 < u + t * (ρ - u) ∧ u + t * (ρ - u) ≤ ρ :=
        ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      obtain ⟨-, hp⟩ := h.eq_of_apply_eq j i ((y : P₂), 0)
        ⟨by rw [hty]; linarith [h.pos], hty.le, by simpa using h.pos.le⟩
        ((s : P₂), (u + t * (ρ - u)) • Surface.circlePlane z) hs.le
        (by rw [hfib _ hw.1]; linarith [h.pos]) hy'
      have := congrArg (fun p : P₂ × P₂ => ‖p.2‖) hp
      rw [show ‖(u + t * (ρ - u)) • Surface.circlePlane z‖ = _ from hfib _ hw.1 z] at this
      simp only [norm_zero] at this
      linarith [hw.1])
    (fun z => by rw [hm₁ z]; simp [G₁, G₂]) hn₁
  -- inside the disc, to the centre
  refine DiscEmbedding.exists_nullhomotopic_meridian_centre
    (fun j => (he j).isOpenEmbedding.continuous)
    (fun j => (he j).isOpenEmbedding.injective) hdisj i ⟨s, sphere_subset_closedBall s.2⟩ one_pos
    (fun z => ?_) hn₂
  rw [hm₂ z, hb i s, OpenPartialHomeomorph.univUnitBall_apply, one_smul,
    Surface.norm_circlePlane, smul_smul]
  simp [G₂, hu]
  norm_num

end DiscEmbedding
