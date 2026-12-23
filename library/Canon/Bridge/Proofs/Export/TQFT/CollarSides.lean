/-
The sides of topological collars of a diagram of curves.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.Sides

/-!
# Sides of topological collars

Disjoint open annuli about the curves of a diagram have, up to exchanging the two sides of each,
the same components at their sides as smooth bands about the curves.

## Main results

* `Export.exists_subset_collarSide`: near its core a side of a band lies on one side of a collar.
* `Export.exists_sideRegion_eq_collarSide`: the components at the sides of a collar.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Export

open Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- A point of an open annulus off its core is on one of its two sides. -/
theorem mem_collarSide_of_notMem_core {β : Circle × ℝ → F} {x : F} (hx : x ∈ range β)
    (hx0 : x ∉ range fun z => β (z, 0)) :
    x ∈ β '' (univ ×ˢ Ioi 0) ∪ β '' (univ ×ˢ Iio 0) := by
  obtain ⟨⟨z, u⟩, rfl⟩ := hx
  rcases lt_trichotomy u 0 with hu | rfl | hu
  exacts [.inr ⟨(z, u), ⟨trivial, hu⟩, rfl⟩, (hx0 ⟨z, rfl⟩).elim,
    .inl ⟨(z, u), ⟨trivial, hu⟩, rfl⟩]

/-- Near its core a side of a band lies on one side of an open annulus with the same core. -/
theorem exists_subset_collarSide {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    {γ : SimpleClosedCurve (𝓡 2) F} (hcore : ∀ t, e (t, 0) = γ t) {β : Circle × ℝ → F}
    (hβ : IsOpenEmbedding β) (hβγ : (range fun z => β (z, 0)) = γ.range) (s : Bool) :
    ∃ δ > 0, ∃ s' : Bool, e '' (univ ×ˢ bif s then Ioo 0 δ else Ioo (-δ) 0) ⊆
      β '' (univ ×ˢ bif s' then Ioi 0 else Iio 0) := by
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_singleton (x := (0 : ℝ)))
    (hβ.isOpen_range.preimage he.contMDiff.continuous) (by
      rintro ⟨t, r⟩ ⟨-, rfl : r = 0⟩
      obtain ⟨z, hz⟩ := hβγ.superset ⟨t, (hcore t).symm⟩
      exact ⟨(z, 0), hz⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  refine ⟨ε, hε, ?_⟩
  have habs : ∀ {r : ℝ}, r ∈ (bif s then Ioo 0 ε else Ioo (-ε) 0) → r ≠ 0 ∧ |r| < ε :=
    fun {r} hr => by
      cases s
      · exact ⟨hr.2.ne, abs_lt.2 ⟨hr.1, hr.2.trans hε⟩⟩
      · exact ⟨hr.1.ne', abs_lt.2 ⟨(neg_lt_zero.2 hε).trans hr.1, hr.2⟩⟩
  have hsub : e '' (univ ×ˢ bif s then Ioo 0 ε else Ioo (-ε) 0) ⊆
      β '' (univ ×ˢ Ioi 0) ∪ β '' (univ ×ˢ Iio 0) := by
    intro y hy
    have hyγ : y ∉ γ.range := he.image_prod_subset_compl hcore (fun h => (habs h).1 rfl) hy
    obtain ⟨⟨t, r⟩, ⟨-, hr⟩, rfl⟩ := hy
    refine mem_collarSide_of_notMem_core ?_ (by rwa [hβγ])
    rw [← Int.fract_add_floor t, he.apply_add_int]
    refine huv ⟨hu ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hball ?_⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact (habs hr).2
  have hopen : ∀ {S : Set ℝ}, IsOpen S → IsOpen (β '' (univ ×ˢ S)) := fun hS =>
    hβ.isOpenMap _ (isOpen_univ.prod hS)
  rcases (he.isConnected_image_prod (S := bif s then Ioo 0 ε else Ioo (-ε) 0) (by
      cases s
      exacts [isConnected_Ioo (neg_lt_zero.2 hε), isConnected_Ioo hε])).isPreconnected
    |>.subset_or_subset (hopen isOpen_Ioi) (hopen isOpen_Iio)
    ((disjoint_image_iff hβ.injective).2
      (Disjoint.set_prod_right (disjoint_left.2 fun r h h' => lt_asymm (mem_Ioi.1 h) (mem_Iio.1 h'))
        _ _)) hsub with h | h
  exacts [⟨true, h⟩, ⟨false, h⟩]

/-- **The sides of a collar.**  For disjoint open annuli about the curves of a diagram and smooth
bands about them, the components at the two sides of an annulus are, in one order or the other,
those at the sides of the band. -/
theorem exists_sideRegion_eq_collarSide {P : SimpleDiagram (𝓡 2) F}
    {b : Fin P.numComponents → ℝ × ℝ → F}
    (hb : ∀ i, IsAnnularBand (𝓡 2) (b i) ∧ ∀ t, b i (t, 0) = P.component i t)
    (hbd : Pairwise (Disjoint on fun i => Set.range (b i)))
    {β : Fin P.numComponents → Circle × ℝ → F} (hβ : ∀ i, IsOpenEmbedding (β i))
    (hβd : Pairwise (Disjoint on fun i => Set.range (β i)))
    (hβP : ∀ i, (range fun z => β i (z, 0)) = (P.component i).range) (i : Fin P.numComponents) :
    ∃ τ : Bool ≃ Bool, ∀ s : Bool, P.sideRegion b (i, τ s) =
      connectedComponentIn P.supportᶜ (β i (1, bif s then 1 else -1)) := by
  choose δ hδ σ hσ using
    fun s => exists_subset_collarSide (hb i).1 (hb i).2 (hβ i) (hβP i) s
  have hside : ∀ {s : Bool} {x : F}, x ∈ β i '' (univ ×ˢ bif s then Ioi 0 else Iio 0) →
      x ∈ connectedComponentIn P.supportᶜ (β i (1, bif s then 1 else -1)) := by
    intro s x hx
    refine (IsConnected.image (IsConnected.prod isConnected_univ ?_) (β i)
      (hβ i).continuous.continuousOn).isPreconnected.subset_connectedComponentIn ?_ ?_ hx
    · cases s
      exacts [isConnected_Iio, isConnected_Ioi]
    · exact ⟨_, ⟨trivial, by cases s <;> simp⟩, rfl⟩
    · rintro _ ⟨⟨z, u⟩, ⟨-, hu⟩, rfl⟩ h
      obtain ⟨j, t, ht⟩ := mem_iUnion.1 h
      obtain ⟨z', hz'⟩ := (hβP j).superset ⟨t, ht⟩
      obtain rfl : j = i := by_contra fun hne =>
        disjoint_left.1 (hβd hne) ⟨_, hz'⟩ ⟨_, rfl⟩
      obtain rfl : (0 : ℝ) = u := (Prod.ext_iff.1 ((hβ _).injective hz')).2
      cases s <;> simp at hu
  have hreg : ∀ s, P.sideRegion b (i, s) =
      connectedComponentIn P.supportᶜ (β i (1, bif σ s then 1 else -1)) := fun s => by
    let r : ℝ := bif s then δ s / 2 else -(δ s / 2)
    have hr : b i (0, r) ∈ b i '' (univ ×ˢ bif s then Ioo 0 (δ s) else Ioo (-δ s) 0) :=
      ⟨(0, r), ⟨trivial, by
        have := hδ s
        cases s <;> simp only [r, cond_true, cond_false] <;> constructor <;> linarith⟩, rfl⟩
    refine (connectedComponentIn_eq (?_ : b i (0, r) ∈ P.sideRegion b (i, s))).trans
      (connectedComponentIn_eq (hside (hσ s hr))).symm
    exact SimpleDiagram.band_mem_sideRegion hb hbd i s (by
      have := hδ s
      cases s <;> simp [r] <;> linarith)
  -- the two sides of the band are on different sides of the annulus
  have hne : σ true ≠ σ false := by
    intro h
    obtain ⟨z, hz⟩ := (hβP i).superset ⟨0, rfl⟩
    have hO : IsOpen (b i '' (univ ×ˢ Ioo (-δ false) (δ true))) :=
      (hb i).1.isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
    have hc : Continuous fun u => β i (z, u) :=
      (hβ i).continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (hc.continuousAt.preimage_mem_nhds (x := 0) (hO.mem_nhds
        ⟨(0, 0), ⟨trivial, neg_lt_zero.2 (hδ false), hδ true⟩, ((hb i).2 0).trans hz.symm⟩))
    let u : ℝ := bif σ true then -(ε / 2) else ε / 2
    have hu : u ∈ ball (0 : ℝ) ε := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
      cases hσt : σ true <;> simp only [u, hσt, cond_true, cond_false] <;> constructor <;> linarith
    obtain ⟨⟨t, r⟩, ⟨-, hr1, hr2⟩, hq⟩ :
        β i (z, u) ∈ b i '' (univ ×ˢ Ioo (-δ false) (δ true)) := hball hu
    have key : ∀ {S : Set F}, S ⊆ β i '' (univ ×ˢ bif σ true then Ioi 0 else Iio 0) →
        β i (z, u) ∉ S := fun hS hm => by
      obtain ⟨⟨z', u'⟩, ⟨-, hu'⟩, e⟩ := hS hm
      obtain rfl := (Prod.ext_iff.1 ((hβ i).injective e)).2
      revert hu'
      cases hσt : σ true <;> simp [u, hσt] <;> linarith
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · exact key (S := b i '' (univ ×ˢ Ioo (-δ false) 0)) (by rw [h]; exact hσ false)
        ⟨(t, r), ⟨trivial, hr1, hr⟩, hq⟩
    · obtain ⟨z', hz'⟩ := (hβP i).superset ⟨t, ((hb i).2 t).symm⟩
      have := (Prod.ext_iff.1 ((hβ i).injective (hz'.trans hq))).2
      revert this
      cases hσt : σ true <;> simp [u, hσt] <;> linarith
    · exact key (hσ true) ⟨(t, r), ⟨trivial, hr, hr2⟩, hq⟩
  have hbij : Bijective σ := Finite.injective_iff_bijective.1 fun x y hxy => by
    cases x <;> cases y
    exacts [rfl, (hne hxy.symm).elim, (hne hxy).elim, rfl]
  refine ⟨(Equiv.ofBijective σ hbij).symm, fun s => ?_⟩
  rw [hreg]
  congr
  exact (Equiv.ofBijective σ hbij).apply_symm_apply s

end Export
