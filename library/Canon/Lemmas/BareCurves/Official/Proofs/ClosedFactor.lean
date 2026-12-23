/-
The skein-valued count of all curves is the count of the closed curves times that of the others.
-/
import Canon.Lemmas.BareCurves.Official.ClosedSum
import Canon.Lemmas.BareCurves.Official.Proofs.Finite
import Canon.Lemmas.BareCurves.Official.Proofs.Separated
import Canon.Lemmas.FurtherProofs.SkeinCount.Degree

/-!
# The factor of the closed curves

The count of all curves with boundary on the Lagrangian of a knot is the product of the count of the
closed curves and that of the curves without closed components.

## Main result

* `BareCurves.IsFlatConormal.eq_finsum`: the product.
-/

open AlgebraicTopology ConifoldTransition Function KnotContact Manifold Set SkeinCount
open ConifoldTransition.ResolvedConifoldTest (coneForm)
open Homfly (Annulus.region)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- For some arbitrarily small `a` the areas `k * β + a * (t₁ * k + t₂ * m)` are all different. -/
private theorem exists_injective {β t₁ t₂ a₀ : ℝ} (hβ : 0 < β) (ht₂ : 0 < t₂) (ha₀ : 0 < a₀) :
    ∃ a ∈ Ioo 0 a₀, ∃ α : ℤ × ℤ →+ ℝ, Injective α ∧
      ∀ p, α p = p.1 * β + a * (t₁ * p.1 + t₂ * p.2) := by
  let S (p : ℤ × ℤ) : Set ℝ := {a | p.1 ≠ 0 ∧ p.1 * β + a * (t₁ * p.1 + t₂ * p.2) = 0}
  have hS : (⋃ p, S p).Countable := countable_iUnion fun p => Set.Subsingleton.countable <| by
    rintro a ⟨hp, ha⟩ b ⟨-, hb⟩
    have h1 : (a - b) * (t₁ * p.1 + t₂ * p.2) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h | h
    · exact sub_eq_zero.1 h
    · rw [h, mul_zero, add_zero, mul_eq_zero, Int.cast_eq_zero] at ha
      exact (ha.elim hp hβ.ne').elim
  obtain ⟨a, ha, ha'⟩ := (hS.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 ha₀)
  refine ⟨a, ha', ⟨⟨fun p => p.1 * β + a * (t₁ * p.1 + t₂ * p.2), by simp⟩, fun p q => ?_⟩,
    (injective_iff_map_eq_zero _).2 fun p hp => ?_, fun _ => rfl⟩
  · simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring
  · have hp' : p.1 * β + a * (t₁ * p.1 + t₂ * p.2) = 0 := hp
    have h1 : p.1 = 0 := by_contra fun h => ha (mem_iUnion.2 ⟨p, h, hp'⟩)
    rw [h1, Int.cast_zero, zero_mul, zero_add, mul_zero, zero_add, mul_eq_zero,
      or_iff_right ha'.1.ne', mul_eq_zero, or_iff_right ht₂.ne', Int.cast_eq_zero] at hp'
    exact Prod.ext h1 hp'

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  {i : thickening Annulus.region → X}
  {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
  {K K₁ : SpaceKnot} {b g φ : ℝ → ℝ} {N N' : ℝ → Space} {R h β : ℝ}
  {τ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}
  {d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ}
  {p₀ : OrientedFrameBundle (thickeningOrientation Annulus.region)} {𝔰 : SpinStructureB _ p₀}
  {J : EndoField E X} {B : Brane J i 𝔰} {hJ : IsAlmostComplexStructure J}

/-- **The factor of the closed curves.**  Let `S k m` be the count of all curves with the winding
number `k` and the degree `m`, and `Z k m` that of the curves without closed components, for a brane
that can be made flat with any slope.  If `C j` is the count of the closed curves of the degree
`2 * j`, then `S` is the product of `C` and `Z`. -/
theorem IsFlatConormal.eq_finsum (hK : IsFlatConormal E K b g N N' R h e i)
    (hφ : IsParameter K b φ K₁ β) (hd : IsDegree e i d) (hτ : IsCutArea τ F)
    (hi : ∀ x, e (i (torusPoint x)) = conifoldMap (F x)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hB : ∀ r ∈ Ioo 0 r₀, ∀ κ > 0, ∀ R' ≥ R, ∃ (J' : EndoField E X)
      (hJ' : IsAlmostComplexStructure J') (B' : Brane J' i 𝔰),
      IsFlatBrane K b g N N' R' h r κ e B' ∧ (∃ Ω, IsRealVolumeForm J' i Ω) ∧
      ∃ a₀ > (0 : ℝ), ∀ a ∈ Ioc 0 a₀, ∀ σ : SymplecticForm 𝓘(ℝ, E) X,
        IsRestriction e σ (fun x => coneForm + a • τ x) →
          IsLagrangianPath i (fun _ => e) (fun _ => σ) (fun _ => J') ∧
          (∀ hJ A x, IsBraneSeries B σ hJ A x ↔ IsBraneSeries B' σ hJ' A x) ∧
          (∀ hJ A x, IsTotalSeries B σ hJ A x ↔ IsTotalSeries B' σ hJ' A x) ∧
          ∀ (A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2) y,
            IsClosedSeries 𝔰 σ J A y ↔ IsClosedSeries 𝔰 σ J' A y)
    {Z S : ℤ → ℤ → CompletedSkein Annulus.region} {C : ℕ → Scalars} (hZ : ∃ a₀ > (0 : ℝ),
      ∀ a ∈ Ioc 0 a₀, ∀ σ : SymplecticForm 𝓘(ℝ, E) X,
        IsRestriction e σ (fun x => coneForm + a • τ x) → ∀ A,
          IsBraneSeries B σ hJ A (Z (d A).1 (d A).2) ∧
          IsTotalSeries B σ hJ A (S (d A).1 (d A).2) ∧
          ∀ j : ℕ, d A = (0, 2 * (j : ℤ)) → IsClosedSeries 𝔰 σ J A (C j))
    (hZ0 : ∀ k m, (k, m) ∉ range d → Z k m = 0 ∧ S k m = 0) (k m : ℤ) :
    S k m = ∑ᶠ j : ℕ, C j • Z k (m - 2 * j) := by
  obtain ⟨x, hx, hx'⟩ := hd.exists_zeroSection
  have hxj (j : ℕ) : d (j • x) = (0, 2 * (j : ℤ)) := by
    rw [map_nsmul, hx, Prod.smul_mk, smul_zero, nsmul_eq_mul, mul_comm]
  by_cases hkm : (k, m) ∈ range d
  swap
  · refine (hZ0 k m hkm).2.trans (finsum_eq_zero_of_forall_eq_zero fun j => ?_).symm
    have h1 : (k, m - 2 * (j : ℤ)) ∉ range d := fun ⟨A, hA⟩ => hkm ⟨A + j • x, by
      rw [map_add, hA, hxj, Prod.mk_add_mk, add_zero, sub_add_cancel]⟩
    rw [(hZ0 k _ h1).1, smul_zero]
  obtain ⟨A₀, hA₀⟩ := hkm
  have hA₀j (j : ℕ) : d (A₀ - j • x) = (k, m - 2 * j) := by
    rw [map_sub, hA₀, hxj, Prod.mk_sub_mk, sub_zero]
  have he := hK.isSmoothEmbedding
  have hr := hK.range_eq
  have := he.isEmbedding.t2Space
  have := he.isEmbedding.secondCountableTopology
  have h2β : 0 < 2 * Real.pi * β := mul_pos Real.two_pi_pos hφ.pos
  obtain ⟨c, hc, H⟩ := exists_forall_isSeparated E X
  -- a small slope
  obtain ⟨κ, hκ, hκc⟩ : ∃ κ > 0, (|(k : ℝ)| + 1) * (2 * Real.pi * β) * κ ≤ c * h := by
    have h1 : 0 < (|(k : ℝ)| + 1) * (2 * Real.pi * β) := by positivity
    have := hK.height_pos
    exact ⟨c * h / ((|(k : ℝ)| + 1) * (2 * Real.pi * β)), by positivity,
      (mul_div_cancel₀ _ h1.ne').le⟩
  have hR : R ≤ R + 2 / κ := by
    have := div_pos two_pos hκ
    linarith
  obtain ⟨M, a₁, ha₁, hM⟩ := hK.exists_finset hφ hd hτ hi hκ (R + 2 / κ) k
  obtain ⟨J', hJ', B', hfl, ⟨Ω, hΩ⟩, a₂, ha₂, h2⟩ := hB (r₀ / 2) ⟨half_pos hr₀, half_lt_self hr₀⟩ κ
    hκ (R + 2 / κ) hR
  have hfin : {m | Z k m ≠ 0}.Finite := (hK.finite_setOf_ne_zero hφ hd hτ hi hr₀
    (fun r hr κ hκ R' hR' => by
      obtain ⟨J', hJ', B', h1, h2, a₀, ha₀, h3⟩ := hB r hr κ hκ R' hR'
      exact ⟨J', hJ', B', h1, h2, a₀, ha₀, fun a ha σ hσ => (h3 a ha σ hσ).imp_right And.left⟩)
    (hZ.imp fun a₀ => And.imp_right fun h a ha σ hσ A => (h a ha σ hσ A).1)
    (fun k m h => (hZ0 k m h).1) k).1
  obtain ⟨a₃, ha₃, h3⟩ := hZ
  -- the classes
  let s : Finset ℕ := (insert m (M ∪ hfin.toFinset)).preimage (fun j : ℕ => m - 2 * j)
    fun j _ j' _ h => by simpa using h
  have hs (j : ℕ) : j ∈ s ↔ m - 2 * j ∈ insert m (M ∪ hfin.toFinset) := Finset.mem_preimage
  have hs0 : 0 ∈ s := (hs 0).2 (by simp)
  let 𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2) :=
    (fun j : ℕ => j • x) '' s ∪ (fun j : ℕ => A₀ - j • x) '' s
  have h𝒜 : 𝒜.Finite := (s.finite_toSet.image _).union (s.finite_toSet.image _)
  obtain ⟨a₄, ha₄, h4⟩ := H hK hφ hd hτ hi hκ 𝒜 h𝒜 fun A hA => by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ h2β.le) hκ.le).trans hκc
    rcases hA with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩
    · rw [hxj, Int.cast_zero]
      gcongr
      exact abs_nonneg _
    · rw [hA₀j]
      gcongr
      exact le_abs_self _
  -- a generic form
  obtain ⟨t₁, t₂, ht₂, harea⟩ := hK.exists_area hφ hd hτ hi
  obtain ⟨Js, hJs, hJs'⟩ := exists_isSmoothFamily (X := X) (e := fun _ => e)
    (he.contMDiff.comp contMDiff_snd) fun _ => ⟨he, hr⟩
  obtain ⟨U, hU, hJU, -⟩ := hJs 0
  obtain ⟨a₅, ha₅, h5⟩ := exists_forall_exists_isRestriction he hr (hJs' 0)
    (hJU 0 (mem_of_mem_nhds hU)) hτ
  obtain ⟨a₀, ha₀, h01, h02, h03, h04, h05⟩ :
      ∃ a > 0, a ≤ a₁ ∧ a ≤ a₂ ∧ a ≤ a₃ ∧ a ≤ a₄ ∧ a ≤ a₅ :=
    ⟨min a₁ (min a₂ (min a₃ (min a₄ a₅))), by positivity, by simp, by simp, by simp, by simp,
      by simp⟩
  obtain ⟨a, ha, α, hα, hα'⟩ := exists_injective (t₁ := t₁) h2β ht₂ ha₀
  have ha' {b} (hb : a₀ ≤ b) : a ∈ Ioc 0 b := ⟨ha.1, ha.2.le.trans hb⟩
  obtain ⟨σ, hσ⟩ := h5 a (ha' h05)
  obtain ⟨h6, h7, h8, h9⟩ := h2 a (ha' h02) σ hσ
  have h10 (A) := h3 a (ha' h03) σ hσ A
  -- the sum
  obtain ⟨U₁, U₂, hU, hU₁, hU₂⟩ := h4 a (ha' h04) σ B' hσ h6 hfl
  have h11 := hU.eq_sum h𝒜 h6 he hr hK.isClosedEmbedding.isClosed_range hΩ hU₁ hJ'
    (α := α.comp d) (hα.comp hd.injective) (fun u A hu hA =>
      (harea a ha.1 σ hσ u A hu hA).trans (hα' _).symm) (ℓ := x) ?_ (fun u A hu hA =>
        hx' A (hd.fst_eq_zero hu hA)) (A₀ := A₀) (.inr ⟨0, hs0, by simp⟩) ⟨0, hs0⟩ (fun j hj =>
          ⟨.inl ⟨j, hj, rfl⟩, .inr ⟨j, hj, rfl⟩⟩) ⟨1 / 10, by norm_num, fun v Jv h1 h2 h3 j hA =>
            (hs j).2 ?_⟩ (x := S k m) ?_ (y := C) (fun j hj => ?_) (z := fun j => Z k (m - 2 * j))
              fun j hj => ?_
  · rw [h11, finsum_eq_sum_of_support_subset _ fun j hj => ?_]
    exact (hs j).2 (by
      have h12 : Z k (m - 2 * j) ≠ 0 := fun h0 => hj (by simp only [h0, smul_zero])
      simp [h12])
  · have := ha.1
    change 0 < α (d x)
    rw [hx, hα']
    simp only [Int.cast_zero, zero_mul, mul_zero, zero_add]
    positivity
  · refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
    have h12 := hM a (ha' h01) σ J' hσ (h6.isTamed 0) hfl.isFlatOn v Jv h1 h2 (fun p => by
      obtain ⟨q, hq1, hq2, hq⟩ := hU₂ _ (h3 p)
      exact ⟨q, hq1.le, hq2.le, hq⟩) _ hA (congrArg Prod.fst (hA₀j j))
    rwa [hA₀j] at h12
  · have h12 := (h8 hJ A₀ _).1 (h10 A₀).2.1
    rwa [hA₀] at h12
  · exact (h9 _ _).1 ((h10 _).2.2 j (hxj j))
  · have h12 := (h7 hJ (A₀ - j • x) _).1 (h10 _).1
    rwa [hA₀j] at h12

end BareCurves
