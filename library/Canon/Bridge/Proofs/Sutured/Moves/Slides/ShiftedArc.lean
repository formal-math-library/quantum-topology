/-
A returning arc cut off by a parallel of the circle it returns to.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Slides.PlaneTransfer
import Canon.Lemmas.Sutured.Slides.CapReturn

/-!
# Shifted returning arcs

A curve killed by the circles of a capping and transverse to them returns to one circle on one
side.  Near the circle on that side the parallels meet every given transverse curve as often as
the circle, cut the arc exactly twice, and a potential of the capped surface along the shorter
arc continues over the disc up to twice their height.

## Main definitions

* `Sutured.Slides.Capping.ShiftedArc`: the data.

## Main results

* `Sutured.Slides.Capping.exists_shiftedArc`: their existence.
-/

open Set Filter Topology Function Canon FloerAnalysis IsLocalCocycle
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.Slides.Capping

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space X]
  {n : ℕ} {γ : Fin n → Circle → X} (C : Capping γ)
  {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] (d : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F)

/-- The circle of the capping `C` with the index `i`, as a curve of the model. -/
def core (i : Fin n) : SimpleClosedCurve (𝓡 2) F :=
  (C.isAnnularBand_band d i).parallel 0

/-- The parallel at height `ε` of the circle `i` on the side `s`. -/
def shifted (i : Fin n) (s : Bool) (ε : ℝ) : SimpleClosedCurve (𝓡 2) F :=
  (C.isAnnularBand_band d i).parallel (bif s then ε else -ε)

/-- An arc of the curve `b` between two points of the parallel at height `height` of the circle
`index` on the side `side`, off that parallel and off the circles, with a potential of `ψ` on its
image and the disc of that side up to twice the height; the parallel is as transverse to the
curves `g` as the circle and meets them as often. -/
structure ShiftedArc {ι : Type*} (g : ι → SimpleClosedCurve (𝓡 2) F)
    (b : SimpleClosedCurve (𝓡 2) F) {G : Type} [Group G] (ψ : C.Surface → C.Surface → G) where
  /-- The circle returned to. -/
  index : Fin n
  /-- Its side. -/
  side : Bool
  /-- The height of the parallel. -/
  height : ℝ
  height_pos : 0 < height
  /-- The first end. -/
  left : ℝ
  /-- The second end. -/
  right : ℝ
  lt : left < right
  lt_add_one : right < left + 1
  left_mem : b left ∈ (C.shifted d index side height).range
  right_mem : b right ∈ (C.shifted d index side height).range
  free : ∀ t ∈ Ioo left right, b t ∉ (C.shifted d index side height).range
  notMem : ∀ t ∈ Icc left right, ∀ l, b t ∉ (C.core d l).range
  meets : ((C.core d index).range ∩ b.range).Nonempty
  transverse : (C.shifted d index side height).IsTransverse b
  ncard_eq : ((C.shifted d index side height).range ∩ b.range).ncard =
    ((C.core d index).range ∩ b.range).ncard
  transverse_all : ∀ j, (C.shifted d index side height).IsTransverse (g j)
  ncard_eq_all : ∀ j, ((C.shifted d index side height).range ∩ (g j).range).ncard =
    ((C.core d index).range ∩ (g j).range).ncard
  killed : Killed ψ ((fun t => C.incl (d.symm (b t))) '' Icc left right ∪
    C.cap (index, side) '' Metric.closedBall 0 (2 * height))

variable (o : ManifoldOrientation (𝓡 2) F) {G : Type} [Group G]
  {ψ : C.Surface → C.Surface → G}

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] in
include o in
/-- **Shifted returns.** -/
theorem exists_shiftedArc (hψ : IsLocalCocycle ψ) {ι : Type*} [Finite ι]
    (g : ι → SimpleClosedCurve (𝓡 2) F) (b : SimpleClosedCurve (𝓡 2) F)
    (hk : IsKilledBy (fun l => range (γ l)) (range fun t => d.symm (b t)))
    (ht : ∀ l, (C.core d l).IsTransverse b) (hg : ∀ l j, (C.core d l).IsTransverse (g j))
    (hmeet : ∃ t l, b t ∈ (C.core d l).range) :
    Nonempty (C.ShiftedArc d g b ψ) := by
  classical
  have hcore : ∀ l, (C.core d l).range = d '' range (γ l) := C.range_parallel_zero d
  set bX : ℝ → X := fun t => d.symm (b t) with hbX
  have hbc : Continuous bX := d.symm.contMDiff.continuous.comp b.contMDiff_toFun.continuous
  have hmem : ∀ t l, bX t ∈ range (γ l) ↔ b t ∈ (C.core d l).range := fun t l => by
    rw [hcore l]
    exact ⟨fun h => ⟨_, h, d.apply_symm_apply _⟩, fun ⟨x, hx, he⟩ => by
      simpa [hbX, ← he] using hx⟩
  have hside : ∀ (l : Fin n) (s : Bool) (t : ℝ), b t ∈ (d ∘ C.band l) '' (univ ×ˢ signSide s) →
      bX t ∈ C.side (l, s) := by
    rintro l s t ⟨q, ⟨-, hq⟩, he⟩
    rw [show bX t = C.band l q by simp only [hbX, ← he]; exact d.symm_apply_apply _]
    exact C.band_mem_side l s (by cases s <;> simpa [signSide] using hq)
  obtain ⟨i, s, a, a', haa, ha1, hai, hai', hsa, hsa', hfree, v, k, hk', hv, hva, hva'⟩ :=
    C.exists_returnArc hψ hbc (fun t => by simp [hbX, b.periodic t]) hk
      (fun t l htl => by
        obtain ⟨s, h₁, h₂⟩ := (C.isAnnularBand_band d l).exists_sides_of_isTransverse (ht l)
          ((hmem t l).1 htl)
        exact ⟨s, h₂.mono fun w hw => hside l (!s) w hw, h₁.mono fun w hw => hside l s w hw⟩)
      (by
        obtain ⟨t, l, h⟩ := hmeet
        exact ⟨t, mem_iUnion.2 ⟨l, (hmem t l).2 h⟩⟩)
  -- the zone about the ends where the potentials agree
  obtain ⟨η', hη', hη'1, hgap⟩ := exists_crossing_gap_Icc o (ht i) a a'
  obtain ⟨η, hη, hη1, hηgap, hva₀, hva₁⟩ : ∃ η > 0, a + η < a' - η ∧ η ≤ η' ∧
      (∀ t ∈ Ioo a (a + η), bX t ∈ C.side (i, s) ∧ v t = k (C.incl (bX t))) ∧
      ∀ t ∈ Ioo (a' - η) a', bX t ∈ C.side (i, s) ∧ v t = k (C.incl (bX t)) := by
    obtain ⟨u₀, hu₀, h₀⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hsa.and hva)
    obtain ⟨u₁, hu₁, h₁⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hsa'.and hva')
    refine ⟨min (min (min (u₀ - a) (a' - u₁)) ((a' - a) / 3)) η', lt_min (lt_min (lt_min
      (sub_pos.2 hu₀) (sub_pos.2 hu₁)) (div_pos (sub_pos.2 haa) zero_lt_three)) hη', ?_,
          min_le_right _ _,
      fun t ht => h₀ ⟨ht.1, ?_⟩, fun t ht => h₁ ⟨?_, ht.2⟩⟩
    · linarith [min_le_left (min (min (u₀ - a) (a' - u₁)) ((a' - a) / 3)) η',
        min_le_right (min (u₀ - a) (a' - u₁)) ((a' - a) / 3)]
    · linarith [ht.2, min_le_left (min (min (u₀ - a) (a' - u₁)) ((a' - a) / 3)) η',
        min_le_left (min (u₀ - a) (a' - u₁)) ((a' - a) / 3), min_le_left (u₀ - a) (a' - u₁)]
    · linarith [ht.1, min_le_left (min (min (u₀ - a) (a' - u₁)) ((a' - a) / 3)) η',
        min_le_left (min (u₀ - a) (a' - u₁)) ((a' - a) / 3), min_le_right (u₀ - a) (a' - u₁)]
  -- the middle keeps away from the circle
  have hmid : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ τ ∈ Icc (0 : ℝ) 1,
      C.band i (τ, r) ∉ bX '' Icc (a + η) (a' - η) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ _ => ?_
    have h0 : C.band i (τ, 0) ∉ bX '' Icc (a + η) (a' - η) := by
      rintro ⟨t, htI, he⟩
      exact hfree t ⟨(lt_add_of_pos_right _ hη).trans_le htI.1, htI.2.trans_lt (sub_lt_self _ hη)⟩
        (mem_iUnion.2 ⟨i, he ▸ (C.band_mem_circle_iff i).2 rfl⟩)
    have hc : Continuous fun q : ℝ × ℝ => C.band i (q.2, q.1) :=
      (C.contMDiff_band i).continuous.comp (by fun_prop)
    exact (hc.continuousAt (x := ((0 : ℝ), τ))).eventually
      ((isCompact_Icc.image hbc).isClosed.isOpen_compl.mem_nhds h0)
  obtain ⟨r₀, hr₀, hmid⟩ := Metric.eventually_nhds_iff.1 hmid
  have hmid' : ∀ (τ r : ℝ), |r| < r₀ → C.band i (τ, r) ∉ bX '' Icc (a + η) (a' - η) :=
    fun τ r hr h => hmid (by simpa [Real.dist_eq] using hr) (Int.fract τ)
      ⟨Int.fract_nonneg τ, (Int.fract_lt_one τ).le⟩
      (by rwa [← C.band_add_int i (Int.fract τ) r ⌊τ⌋, Int.fract_add_floor])
  -- the parallel
  have he := C.isAnnularBand_band d i
  obtain ⟨δ₁, hδ₁, hcont⟩ := he.exists_continuation (ht i) hη
  obtain ⟨δ₂, hδ₂, hcount⟩ := Metric.eventually_nhds_iff.1 ((he.eventually_ncard_eq o (ht i)).and
    (eventually_all.2 fun j => he.eventually_ncard_eq o (hg i j)))
  obtain ⟨ε, hε, hεr, hεδ₁, hεδ₂⟩ : ∃ ε > 0, 2 * ε < r₀ ∧ ε < δ₁ ∧ ε < δ₂ := by
    refine ⟨min (r₀ / 3) (min (δ₁ / 2) (δ₂ / 2)), by positivity, ?_, ?_, ?_⟩
    · linarith [min_le_left (r₀ / 3) (min (δ₁ / 2) (δ₂ / 2))]
    · linarith [min_le_right (r₀ / 3) (min (δ₁ / 2) (δ₂ / 2)), min_le_left (δ₁ / 2) (δ₂ / 2)]
    · linarith [min_le_right (r₀ / 3) (min (δ₁ / 2) (δ₂ / 2)), min_le_right (δ₁ / 2) (δ₂ / 2)]
  set σ := bif s then ε else -ε with hσ
  have hσabs : |σ| = ε := by cases s <;> simp [hσ, abs_of_pos hε]
  have hσne : σ ≠ 0 := fun h => by simp [h] at hσabs; exact hε.not_ge hσabs.ge
  obtain ⟨htr, τ, hτ, hsurj⟩ := hcont σ (by rwa [hσabs])
  obtain ⟨⟨-, hnb⟩, hng⟩ := hcount (show dist σ 0 < δ₂ by rwa [Real.dist_eq, sub_zero, hσabs])
  -- the height increases into the side at the first end and out of it at the second
  have hends : ∀ z, bX z ∈ range (γ i) → ∀ l : Filter ℝ, l.NeBot → l ≤ 𝓝[≠] z →
      (∀ᶠ t in l, bX t ∈ C.side (i, s)) →
      ∀ᶠ t in l, 0 < σ * deriv (fun u => bandHeight (d ∘ C.band i) (b u)) z * (t - z) := by
    intro z hz l _ hl hs
    obtain ⟨hze, hz0⟩ := he.mem_range_parallel_iff.1 ((hmem z i).1 hz)
    have hd := (he.isTransverse_parallel_iff b 0).1 (ht i) z hze hz0
    have hD := ((he.contDiffAt_height_comp b hze).differentiableAt (by simp)).hasDerivAt
    filter_upwards [hl (((hasDerivAt_iff_tendsto_slope.1 hD).const_mul
      (deriv (fun u => bandHeight (d ∘ C.band i) (b u)) z)).eventually
        (lt_mem_nhds (mul_self_pos.2 hd))), hl self_mem_nhdsWithin, hs] with t hsl hne hts
    obtain ⟨θ, r, hr, hbd⟩ := C.exists_of_mem_side hts
    have hy : bandHeight (d ∘ C.band i) (b t) = bif s then r else -r := by
      rw [show b t = (d ∘ C.band i) (θ, bif s then r else -r) by
        simp only [comp_apply, hbd]; exact (d.apply_symm_apply _).symm, he.bandHeight_apply]
    rw [slope_def_field] at hsl
    simp only [hz0, sub_zero, hy] at hsl
    set D := deriv (fun u => bandHeight (d ∘ C.band i) (b u)) z
    have hsq : 0 < D * (bif s then r else -r) * (t - z) := by
      have h2 : (0 : ℝ) < (t - z) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hne)
      calc (0 : ℝ) < D * ((bif s then r else -r) / (t - z)) * (t - z) ^ 2 := mul_pos hsl h2
        _ = D * (bif s then r else -r) * (t - z) := by field_simp [sub_ne_zero.2 hne]
    cases s <;> simp only [cond_true, cond_false, hσ] at hsq ⊢
    · nlinarith
    · nlinarith
  obtain ⟨t, htpos, hta⟩ := ((hends a hai (𝓝[>] a) inferInstance
    (nhdsWithin_mono a fun _ h => ne_of_gt h) hsa).and self_mem_nhdsWithin).exists
  obtain ⟨t', htpos', hta'⟩ := ((hends a' hai' (𝓝[<] a') inferInstance
    (nhdsWithin_mono a' fun _ h => ne_of_lt h) hsa').and self_mem_nhdsWithin).exists
  obtain ⟨hma, hτa, hsa₀, hinja⟩ := hτ a ((hmem a i).1 hai)
  obtain ⟨hma', hτa', hsa₁, -⟩ := hτ a' ((hmem a' i).1 hai')
  have hd0 : 0 < τ a := by
    have h := hsa₀ hσne
    have hta : a < t := hta
    by_contra hcon
    nlinarith
  have hd1 : τ a' < 0 := by
    have h := hsa₁ hσne
    have hta' : t' < a' := hta'
    by_contra hcon
    nlinarith
  obtain ⟨hτ₁, hτ₂⟩ := abs_lt.1 hτa
  obtain ⟨hτ₁', hτ₂'⟩ := abs_lt.1 hτa'
  -- potentials
  have hzone : ∀ t ∈ Icc (a + τ a) (a' + τ a'),
      bX t ∈ (⋃ l, range (γ l))ᶜ := fun t ht' => hfree t
          ⟨(lt_add_of_pos_right _ hd0).trans_le ht'.1, ht'.2.trans_lt
          (add_lt_of_le_of_neg le_rfl hd1)⟩
  have harc : InjOn (fun t => C.incl (bX t)) (Icc (a + τ a) (a' + τ a')) := fun x hx y hy h => by
    have h' := C.injOn_incl (hzone x hx) (hzone y hy) h
    exact b.injOn_Ico (a + τ a) ⟨hx.1, by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩
      (d.symm.injective h')
  have hcont' : ContinuousOn (fun t => C.incl (bX t)) (Icc (a + τ a) (a' + τ a')) :=
    C.contMDiffOn_incl.continuousOn.comp hbc.continuousOn hzone
  have hemb : IsEmbedding fun t : Icc (a + τ a) (a' + τ a') => C.incl (bX t) :=
    ((continuousOn_iff_continuous_domRestrict.1 hcont').isClosedEmbedding fun x y h =>
      Subtype.ext (harc x.2 y.2 h)).isEmbedding
  refine ⟨⟨i, s, ε, hε, a + τ a, a' + τ a', by linarith, by linarith, hma, hma', ?_, ?_,
    ⟨b a, (hmem a i).1 hai, mem_range_self a⟩, htr, hnb, fun j => (hng j).1, fun j => (hng j).2,
    ?_⟩⟩
  · intro t htI hm
    obtain ⟨z, hz, rfl⟩ := hsurj t hm
    obtain ⟨-, hτz, -, hinj⟩ := hτ z hz
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hτz
    have hzI : z ∈ Icc a a' := by
      have hg' := hgap z ⟨⟨by linarith [htI.1], by linarith [htI.2]⟩, hz⟩
      exact ⟨not_lt.1 fun h => by linarith [htI.1, hg'.1 h],
        not_lt.1 fun h => by linarith [htI.2, hg'.2 h]⟩
    rcases hzI.1.eq_or_lt with rfl | h₀
    · exact lt_irrefl _ htI.1
    rcases hzI.2.eq_or_lt with rfl | h₁'
    · exact lt_irrefl _ htI.2
    exact hfree z ⟨h₀, h₁'⟩ (mem_iUnion.2 ⟨i, (hmem z i).2 hz⟩)
  · intro t ht' l hl
    exact hzone t ht' (mem_iUnion.2 ⟨l, (hmem t l).2 hl⟩)
  · have hTsub : C.cap (i, s) '' Metric.closedBall 0 (2 * ε) ⊆ range (C.cap (i, s)) :=
      image_subset_range _ _
    set f : ℝ → C.Surface := fun t => C.incl (bX t) with hf
    set J := Icc (a + τ a) (a' + τ a') with hJ
    have hinv : ∀ x ∈ J, invFunOn f J (f x) = x := fun x hx =>
      harc.leftInvOn_invFunOn hx
    refine Killed.union (u := fun w => v (invFunOn f J w)) (v := k)
      (isCompact_Icc.image_of_continuousOn hcont').isClosed
      ((isCompact_closedBall 0 (2 * ε)).image (C.contMDiff_cap (i, s)).continuous).isClosed
      (fun w hw => ?_) (fun z hz => (hk' z (hTsub hz)).filter_mono (nhdsWithin_mono z hTsub))
      (fun w hw => ?_)
    · obtain ⟨x, hx, rfl⟩ : w ∈ f '' J := hw
      have hmap : map (fun t : J => f t) (𝓝 ⟨x, hx⟩) = 𝓝[range fun t : J => f t] (f x) :=
        hemb.toIsInducing.map_nhds_eq ⟨x, hx⟩
      rw [← image_eq_range] at hmap
      show ∀ᶠ y in 𝓝[f '' J] (f x), v (invFunOn f J (f x)) = ψ (f x) y * v (invFunOn f J y)
      rw [← hmap, eventually_map]
      filter_upwards [(continuous_subtype_val.tendsto (⟨x, hx⟩ : J)).eventually
        (hv x ⟨(lt_add_of_pos_right _ hd0).trans_le hx.1, hx.2.trans_lt
            (add_lt_of_le_of_neg le_rfl hd1)⟩)] with y hy
      rw [hinv x hx, hinv y y.2]
      exact hy
    · obtain ⟨x, hx, rfl⟩ : w ∈ f '' J := hw.1
      obtain ⟨z, hz, hze⟩ := hw.2
      show v (invFunOn f J (f x)) = k (f x)
      rw [hinv x hx]
      obtain ⟨θ, r, hr, hbd⟩ := C.exists_of_mem_side (p := (i, s)) ⟨hzone x hx, z, hze⟩
      have hzr : ‖z‖ = r := by
        have h := congrArg C.incl hbd
        dsimp only at h
        rw [C.incl_band i s θ r hr, ← (show C.cap (i, s) z = C.incl (bX x) from hze)] at h
        rw [← C.injective_cap _ h, norm_capPolar, abs_of_pos hr]
      by_cases hxa : x < a + η
      · exact (hva₀ x ⟨(lt_add_of_pos_right _ hd0).trans_le hx.1, hxa⟩).2
      by_cases hxa' : a' - η < x
      · exact (hva₁ x ⟨hxa', hx.2.trans_lt (add_lt_of_le_of_neg le_rfl hd1)⟩).2
      push Not at hxa hxa'
      refine absurd ⟨x, ⟨hxa, hxa'⟩, hbd.symm⟩ (hmid' θ _ ?_)
      rw [mem_closedBall_zero_iff, hzr] at hz
      cases s <;> simp [abs_of_pos hr] <;> exact hz.trans_lt hεr

end Sutured.Slides.Capping

end
