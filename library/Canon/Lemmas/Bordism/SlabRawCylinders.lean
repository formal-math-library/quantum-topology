/-
The raw cylinders of a product.
-/
import Canon.Lemmas.Bordism.SlabChartPieces
import Canon.Lemmas.Bordism.Circles
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.HalfLineProd
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# The raw cylinders of a product

A product `[0, 1] × M₁` of the interval with a closed one-manifold which sits in a
two-dimensional bordism `W` is a union of finitely many raw cylinders: `M₁` is a disjoint union
of circles, and on each circle the band `0 ≤ u ≤ 1` of the plane covers `[0, 1] × S¹` by
`(t, u) ↦ (u, exp (i t))` or, if this reverses the orientation, by `(t, u) ↦ (u, exp (-i t))`.

## Main results

* `BordismB.isLocalDiffeomorphAt_bandParam`: the covering `z ↦ (re z, exp (i im z))` of
  `[0, 1] × S¹` by the band is a local diffeomorphism inside the band.
* `BordismB.exists_rawCylinder_circle`: a product `[0, 1] × S¹` in `W` is a raw cylinder.
* `BordismB.exists_rawCylinders`: a product `[0, 1] × M₁` in `W` is a union of finitely many raw
  cylinders with pairwise disjoint images.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-- The map `z ↦ (re z, exp (i im z))` of the complex plane to the product of the unit interval
with the circle is a local diffeomorphism at every point with `0 < re z < 1`. -/
theorem isLocalDiffeomorphAt_bandParam {z : ℂ} (hz : z.re ∈ Ioo (0 : ℝ) 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (fun z : ℂ => ((projIcc (0 : ℝ) 1 zero_le_one z.re, Circle.exp z.im) :
        Icc (0 : ℝ) 1 × Circle)) z := by
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℂ => (z.re, z.im)) z := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact Complex.equivRealProdCLM.toDiffeomorph.isLocalDiffeomorph z
  have h2 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => (projIcc (0 : ℝ) 1 zero_le_one (id p.1), p.2)) (z.re, z.im) :=
    Manifold.isRealCoord_real.isLocalDiffeomorphAt_prod Manifold.isRealCoord_Icc isOpen_Ioo
      isOpen_Ioo (φ := id) (ψ := id) contDiffOn_id contDiffOn_id
      (fun t ht _ => ⟨ht, Ioo_subset_Icc_self ht⟩) (fun s hs _ => ⟨hs, mem_univ _⟩)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) hz
  have h3 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (Prod.map (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) Circle.exp)
      (projIcc (0 : ℝ) 1 zero_le_one z.re, z.im) :=
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph _)
      (Manifold.isLocalDiffeomorph_circleExp z.im)
  exact IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _ h1 h2) h3

/-- A continuous injective map `K` of the product of the unit interval with the circle into `W`,
read on the band through `(t, u) ↦ (u, exp (i c t))` with `c = ± 1`, is a raw cylinder with
image the range of `K` as soon as it is an oriented local diffeomorphism on the open band. -/
theorem isRawCylinder_circle_aux {W : BordismB M N} {f : W.carrier → ℝ} {lo hi : ℝ}
    {K : Icc (0 : ℝ) 1 × Circle → W.carrier} (hK : Continuous K) (hKinj : Function.Injective K)
    (h0 : ∀ y, f (K (0, y)) ≤ lo) (h1 : ∀ y, hi ≤ f (K (1, y))) {c : ℝ} (hc : c = 1 ∨ c = -1)
    (hstrip : ∀ p : ℝ × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 → IsStripDiffeoAt W.orientation
      (fun p : ℝ × ℝ => K (projIcc (0 : ℝ) 1 zero_le_one p.2, Circle.exp (c * p.1))) p) :
    IsRawCylinder W f lo hi
        (fun p : ℝ × ℝ => K (projIcc (0 : ℝ) 1 zero_le_one p.2, Circle.exp (c * p.1))) ∧
      (fun p : ℝ × ℝ => K (projIcc (0 : ℝ) 1 zero_le_one p.2, Circle.exp (c * p.1))) ''
        {p | p.2 ∈ Icc (0 : ℝ) 1} = range K := by
  have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  obtain ⟨ci, hci⟩ : ∃ ci : ℤ, (ci : ℝ) = c := by
    rcases hc with rfl | rfl
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
  refine ⟨⟨?_, ?_, hstrip, ?_, ?_, ?_⟩, ?_⟩
  · intro p k
    have e1 : (p + Knot.deck k).2 = p.2 := by rw [Prod.snd_add, Knot.deck_snd, add_zero]
    have e2 : Circle.exp (c * (p + Knot.deck k).1) = Circle.exp (c * p.1) := by
      rw [Circle.exp_eq_exp]
      refine ⟨ci * k, ?_⟩
      rw [Prod.fst_add, Knot.deck_fst]
      push_cast
      rw [hci]
      ring
    show K (projIcc (0 : ℝ) 1 zero_le_one (p + Knot.deck k).2,
      Circle.exp (c * (p + Knot.deck k).1)) = K (projIcc (0 : ℝ) 1 zero_le_one p.2,
      Circle.exp (c * p.1))
    rw [e1, e2]
  · exact (hK.comp ((continuous_projIcc.comp continuous_snd).prodMk
      (Circle.exp.continuous.comp (continuous_const.mul continuous_fst)))).continuousOn
  · intro p p' hp hp' h
    have h' := hKinj h
    have e1 : p.2 = p'.2 := by
      have h2 := congrArg (fun q : Icc (0 : ℝ) 1 × Circle => (q.1 : ℝ)) h'
      simpa [projIcc_of_mem _ hp, projIcc_of_mem _ hp'] using h2
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h')
    refine ⟨ci * m, Prod.ext ?_ ?_⟩
    · rw [Prod.fst_add, Knot.deck_fst]
      push_cast
      rw [hci]
      linear_combination c * hm + (p'.1 - p.1) * hcc
    · rw [Prod.snd_add, Knot.deck_snd, add_zero]
      exact e1
  · intro t
    show f (K (projIcc (0 : ℝ) 1 zero_le_one 0, Circle.exp (c * t))) ≤ lo
    rw [projIcc_left]
    exact h0 _
  · intro t
    show hi ≤ f (K (projIcc (0 : ℝ) 1 zero_le_one 1, Circle.exp (c * t)))
    rw [projIcc_right]
    exact h1 _
  · apply Subset.antisymm
    · rintro _ ⟨p, -, rfl⟩
      exact mem_range_self _
    · rintro _ ⟨⟨s, y⟩, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective y
      refine ⟨(c * θ, s), s.2, ?_⟩
      show K (projIcc (0 : ℝ) 1 zero_le_one s, Circle.exp (c * (c * θ))) = _
      rw [projIcc_val, ← mul_assoc, hcc, one_mul]

/-- **One raw cylinder.**  A continuous injective map of the product of the unit interval with
the circle into `W` which is a local diffeomorphism off the two ends, and sends the ends below
the level `lo` and above the level `hi`, has the same image as a raw cylinder. -/
theorem exists_rawCylinder_circle {W : BordismB M N} {f : W.carrier → ℝ} {lo hi : ℝ}
    {K : Icc (0 : ℝ) 1 × Circle → W.carrier} (hK : Continuous K) (hKinj : Function.Injective K)
    (hloc : ∀ q : Icc (0 : ℝ) 1 × Circle, (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1 →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ K q)
    (h0 : ∀ y, f (K (0, y)) ≤ lo) (h1 : ∀ y, hi ≤ f (K (1, y))) :
    ∃ C : ℝ × ℝ → W.carrier, IsRawCylinder W f lo hi C ∧
      C '' {p | p.2 ∈ Icc (0 : ℝ) 1} = range K := by
  obtain ⟨d, hd⟩ : ∃ d : ℂ → W.carrier,
      d = fun z : ℂ => K (projIcc (0 : ℝ) 1 zero_le_one z.re, Circle.exp z.im) := ⟨_, rfl⟩
  have hdloc : ∀ z ∈ {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1},
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ d z := by
    intro z hz
    rw [hd]
    refine IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_bandParam hz) (hloc _ ?_)
    show ((projIcc (0 : ℝ) 1 zero_le_one z.re : Icc (0 : ℝ) 1) : ℝ) ∈ Ioo (0 : ℝ) 1
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self hz)]
    exact hz
  have hB : IsPreconnected {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1} :=
    ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.reLm).isPreconnected
  have hz₀ : (1 / 2 : ℂ) ∈ {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1} := by
    show (1 / 2 : ℂ).re ∈ Ioo (0 : ℝ) 1
    norm_num
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  rcases Manifold.Orientation.preservesAt_or_neg PlanarDomain.planeOrientation W.orientation
      ((hdloc _ hz₀).mfderivToContinuousLinearEquiv hn).bijective with h | h
  · have hall : ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → IsPlaneDiffeoAt W.orientation d z := fun z hz =>
      ⟨hdloc z hz, h.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) hB hdloc hz₀ hz⟩
    obtain ⟨hC, himg⟩ := isRawCylinder_circle_aux hK hKinj h0 h1 (c := 1) (Or.inl rfl) (by
      intro p hp
      have e : (fun z : ℂ => K (projIcc (0 : ℝ) 1 zero_le_one z.re, Circle.exp (1 * z.im))) =
          d := by
        rw [hd]
        funext z
        rw [one_mul]
      show IsPlaneDiffeoAt W.orientation
        (fun z : ℂ => K (projIcc (0 : ℝ) 1 zero_le_one z.re, Circle.exp (1 * z.im)))
        (p.2 + p.1 * Complex.I)
      rw [e]
      exact hall _ (by simpa using hp))
    exact ⟨_, hC, himg⟩
  · have hall : ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → IsPlaneDiffeoAt (-W.orientation) d z :=
      fun z hz =>
        ⟨hdloc z hz, h.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) hB hdloc hz₀ hz⟩
    obtain ⟨hC, himg⟩ := isRawCylinder_circle_aux hK hKinj h0 h1 (c := -1) (Or.inr rfl) (by
      intro p hp
      have e : (fun z : ℂ => K (projIcc (0 : ℝ) 1 zero_le_one z.re, Circle.exp (-1 * z.im))) =
          d ∘ Complex.conjCLE := by
        rw [hd]
        funext z
        simp
      show IsPlaneDiffeoAt W.orientation
        (fun z : ℂ => K (projIcc (0 : ℝ) 1 zero_le_one z.re, Circle.exp (-1 * z.im)))
        (p.2 + p.1 * Complex.I)
      rw [e]
      have hz : (Complex.conjCLE ((p.2 : ℂ) + p.1 * Complex.I)).re ∈ Ioo (0 : ℝ) 1 := by
        simpa using hp
      refine IsPlaneDiffeoAt.comp_of_det_neg (hall _ hz)
        (Eventually.of_forall fun y => Complex.conjCLE.contDiff.contDiffAt) ?_
      rw [ContinuousLinearEquiv.fderiv]
      show LinearMap.det (Complex.conjAe.toLinearMap) < 0
      rw [Complex.det_conjAe]
      norm_num)
    exact ⟨_, hC, himg⟩

/-- **The raw cylinders of a product.**  A continuous injective map `K` of
`[0, 1] × M₁` into `W`, for a closed one-manifold `M₁`, which is a local diffeomorphism off the
two ends and maps the end `0` below the level `lo` and the end `1` above the level `hi`, is the
union of finitely many raw cylinders with pairwise disjoint images. -/
theorem exists_rawCylinders {W : BordismB M N} {f : W.carrier → ℝ} {lo hi : ℝ}
    {M₁ : ClosedOrientedManifold 1} {K : Icc (0 : ℝ) 1 × M₁.carrier → W.carrier}
    (hK : Continuous K) (hKinj : Function.Injective K)
    (hloc : ∀ q : Icc (0 : ℝ) 1 × M₁.carrier, (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1 →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ K q)
    (h0 : ∀ y, f (K (0, y)) ≤ lo) (h1 : ∀ y, hi ≤ f (K (1, y))) :
    ∃ (n : ℕ) (C : Fin n → ℝ × ℝ → W.carrier), (∀ i, IsRawCylinder W f lo hi (C i)) ∧
      (∀ i j, i ≠ j → Disjoint (C i '' {p | p.2 ∈ Icc (0 : ℝ) 1})
        (C j '' {p | p.2 ∈ Icc (0 : ℝ) 1})) ∧
      ⋃ i, C i '' {p | p.2 ∈ Icc (0 : ℝ) 1} = range K := by
  have : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  refine ClosedOrientedManifold.induction_on_circles (P := fun M₁ : ClosedOrientedManifold 1 =>
    ∀ K : Icc (0 : ℝ) 1 × M₁.carrier → W.carrier, Continuous K → Function.Injective K →
      (∀ q : Icc (0 : ℝ) 1 × M₁.carrier, (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1 →
        IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ K q) →
      (∀ y, f (K (0, y)) ≤ lo) → (∀ y, hi ≤ f (K (1, y))) →
      ∃ (n : ℕ) (C : Fin n → ℝ × ℝ → W.carrier), (∀ i, IsRawCylinder W f lo hi (C i)) ∧
        (∀ i j, i ≠ j → Disjoint (C i '' {p | p.2 ∈ Icc (0 : ℝ) 1})
          (C j '' {p | p.2 ∈ Icc (0 : ℝ) 1})) ∧
        ⋃ i, C i '' {p | p.2 ∈ Icc (0 : ℝ) 1} = range K) circle ?_ ?_ ?_ M₁ K hK hKinj hloc h0 h1
  · intro M₁ N₁ φ _ hM K hK hKinj hloc h0 h1
    obtain ⟨n, C, hC, hdisj, hU⟩ := hM (fun q => K (q.1, φ q.2))
      (hK.comp (continuous_fst.prodMk (φ.continuous.comp continuous_snd)))
      (fun q q' h => Prod.ext (Prod.mk.inj (hKinj h)).1
        (φ.injective (Prod.mk.inj (hKinj h)).2))
      (fun q hq => IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.prodMap
        ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph q.1)
        (φ.isLocalDiffeomorph q.2)) (hloc (q.1, φ q.2) hq))
      (fun y => h0 (φ y)) (fun y => h1 (φ y))
    refine ⟨n, C, hC, hdisj, hU.trans (Subset.antisymm ?_ ?_)⟩
    · rintro _ ⟨q, rfl⟩
      exact ⟨(q.1, φ q.2), rfl⟩
    · rintro _ ⟨q, rfl⟩
      exact ⟨(q.1, φ.symm q.2), by simp⟩
  · intro K _ _ _ _ _
    have hE : IsEmpty (ClosedOrientedManifold.empty 1).carrier := inferInstanceAs (IsEmpty Empty)
    refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    rw [Set.range_eq_empty, Set.iUnion_of_empty]
  · intro N₁ hN K hK hKinj hloc h0 h1
    obtain ⟨C₀, hC₀, himg₀⟩ := exists_rawCylinder_circle (W := W) (f := f) (lo := lo) (hi := hi)
      (K := fun q : Icc (0 : ℝ) 1 × Circle => K (q.1, Sum.inl q.2))
      (hK.comp (continuous_fst.prodMk (continuous_inl.comp continuous_snd)))
      (fun q q' h => Prod.ext (Prod.mk.inj (hKinj h)).1
        (Sum.inl_injective (Prod.mk.inj (hKinj h)).2))
      (fun q hq => IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.prodMap
        ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph q.1)
        (isLocalDiffeomorphAt_inl q.2)) (hloc (q.1, Sum.inl q.2) hq))
      (fun y => h0 (Sum.inl y)) (fun y => h1 (Sum.inl y))
    obtain ⟨n, C, hC, hdisj, hU⟩ := hN (fun q => K (q.1, Sum.inr q.2))
      (hK.comp (continuous_fst.prodMk (continuous_inr.comp continuous_snd)))
      (fun q q' h => Prod.ext (Prod.mk.inj (hKinj h)).1
        (Sum.inr_injective (Prod.mk.inj (hKinj h)).2))
      (fun q hq => IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.prodMap
        ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph q.1)
        (isLocalDiffeomorphAt_inr q.2)) (hloc (q.1, Sum.inr q.2) hq))
      (fun y => h0 (Sum.inr y)) (fun y => h1 (Sum.inr y))
    have hsub : ∀ i, C i '' {p | p.2 ∈ Icc (0 : ℝ) 1} ⊆
        range fun q : Icc (0 : ℝ) 1 × N₁.carrier => K (q.1, Sum.inr q.2) := fun i =>
      hU ▸ subset_iUnion (fun i => C i '' {p | p.2 ∈ Icc (0 : ℝ) 1}) i
    have hdis₀ : ∀ i, Disjoint (C₀ '' {p | p.2 ∈ Icc (0 : ℝ) 1})
        (C i '' {p | p.2 ∈ Icc (0 : ℝ) 1}) := by
      intro i
      rw [himg₀, Set.disjoint_left]
      rintro _ ⟨q, rfl⟩ hx
      obtain ⟨q', hq'⟩ := hsub i hx
      have h := congrArg Prod.snd (hKinj hq')
      exact Sum.inr_ne_inl h
    refine ⟨n + 1, Fin.cons C₀ C, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hC₀
      · exact hC j
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · intro h
        exact absurd rfl h
      · intro _
        exact hdis₀ j'
      · intro _
        exact (hdis₀ i').symm
      · intro h
        exact hdisj i' j' fun h' => h (congrArg Fin.succ h')
    · ext x
      simp only [mem_iUnion, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
      rw [himg₀, ← mem_iUnion, hU]
      constructor
      · rintro (⟨q, rfl⟩ | ⟨q, rfl⟩)
        · exact ⟨(q.1, Sum.inl q.2), rfl⟩
        · exact ⟨(q.1, Sum.inr q.2), rfl⟩
      · rintro ⟨⟨s, y | y⟩, rfl⟩
        · exact Or.inl ⟨(s, y), rfl⟩
        · exact Or.inr ⟨(s, y), rfl⟩

end BordismB
