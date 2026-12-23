/-
Pieces of a level set that carry the first cohomology of the fibre of a fibration over the circle.
-/
import Canon.Lemmas.ContinuousLog.CircleLift

/-!
# Pieces of a dual fibre that carry the first cohomology of the fibre

Let `f : N → S¹` be covered by `q : ℝ × F → N` over the exponential, `F` a fibre of `f`, and let
`g = f · exp L` be a second map to the circle in the class of `f`.  On `ℝ × F` the map `g ∘ q` has
the real logarithm `s + L (q (s, y))`, which tends to `±∞` at the two ends, so that its level set
over a point `p` of the circle separates the ends of every sheet `ℝ × X`, `X` a connected piece of
`F`.  If the fibre `g⁻¹(p)` has a product neighbourhood and is cut into finitely many open
connected pieces, then one piece alone separates the ends of the sheet
(`Topology.CircleBundle.exists_separating_piece`), it lies in the image of the sheet, and the
projection to `X` along the lines `q (·, y)` is onto `X` and injective on first cohomology
(`Topology.CircleBundle.exists_pieces_of_fibre`).

## Main results

* `Topology.CircleBundle.exists_separating_piece`: for a function on `ℝ × Y` at bounded distance
  from the first coordinate, one piece of a level set separates the two ends.
* `Topology.CircleBundle.exists_pieces_of_fibre`: the pieces of the fibre of `f` get pairwise
  distinct pieces of the fibre of `g`, with surjections along the lines that are injective on
  maps to the circle modulo those with a real logarithm.
-/

open Real

open scoped BigOperators

namespace Topology.CircleBundle

/-- **One piece of a level set separates the ends.**  Let `F` be a continuous function on
`ℝ × Y`, `Y` connected, at bounded distance from the first coordinate, and let the band
`|F - r₀| < 2ε` be mapped continuously to a space `P` that is cut into finitely many open pieces
`C j`.  Then there are a piece `C j` and a continuous function `G` on `ℝ × Y`, negative on one
slice and positive on another, whose zeros lie on the level `F = r₀` and are mapped into
`C j`. -/
theorem exists_separating_piece {Y : Type*} [TopologicalSpace Y] [ConnectedSpace Y]
    (F : C(ℝ × Y, ℝ)) {M : ℝ} (hFbd : ∀ a, |F a - a.1| ≤ M) (r₀ : ℝ) {ε : ℝ} (hε : 0 < ε)
    {P : Type*} [TopologicalSpace P] (σ : C(↥{a : ℝ × Y | |F a - r₀| < 2 * ε}, P))
    {ι : Type*} [Fintype ι] (C : ι → Set P) (hopen : ∀ j, IsOpen (C j))
    (hdisj : Pairwise fun i j => Disjoint (C i) (C j)) (hcover : ⋃ j, C j = Set.univ) :
    ∃ (j : ι) (G : C(ℝ × Y, ℝ)) (t₁ t₂ : ℝ), (∀ y, G (t₁, y) < 0) ∧ (∀ y, 0 < G (t₂, y)) ∧
      ∀ a, G a = 0 → ∃ h : |F a - r₀| < 2 * ε, F a = r₀ ∧ σ ⟨a, h⟩ ∈ C j := by
  classical
  have hpi := Real.pi_pos
  -- a function that climbs from `0` to `2π` across the level `F = r₀`
  let B : C(ℝ × Y, ℝ) :=
    ⟨fun a => max 0 (min (2 * π) ((F a - r₀) * (π / ε) + π)), by fun_prop⟩
  have hB0 : ∀ a, F a - r₀ < -ε → B a = 0 := by
    intro a ha
    have h1 : (F a - r₀) * (π / ε) + π < 0 := by
      have h2 : (F a - r₀) * (π / ε) < -ε * (π / ε) :=
        mul_lt_mul_of_pos_right ha (by positivity)
      have h3 : -ε * (π / ε) = -π := by field_simp
      linarith
    show max 0 (min (2 * π) ((F a - r₀) * (π / ε) + π)) = 0
    rw [min_eq_right (by linarith), max_eq_left h1.le]
  have hB2 : ∀ a, ε < F a - r₀ → B a = 2 * π := by
    intro a ha
    have h1 : 2 * π < (F a - r₀) * (π / ε) + π := by
      have h2 : ε * (π / ε) < (F a - r₀) * (π / ε) :=
        mul_lt_mul_of_pos_right ha (by positivity)
      have h3 : ε * (π / ε) = π := by field_simp
      linarith
    show max 0 (min (2 * π) ((F a - r₀) * (π / ε) + π)) = 2 * π
    rw [min_eq_left h1.le, max_eq_right (by positivity)]
  have hBexp : ∀ a, ε < |F a - r₀| → Circle.exp (B a) = 1 := by
    intro a ha
    rcases lt_abs.1 ha with h | h
    · rw [hB2 a h, Circle.exp_two_pi]
    · rw [hB0 a (by linarith), Circle.exp_zero]
  have hBpi : ∀ a, Circle.exp (B a) = Circle.exp π → F a = r₀ := by
    intro a ha
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ha
    have hB_nonneg : 0 ≤ B a := le_max_left _ _
    have hB_le : B a ≤ 2 * π := max_le (by positivity) (min_le_left _ _)
    have hm0 : m = 0 := by
      have h1 : 0 ≤ π * (1 + 2 * (m : ℝ)) := by linarith
      have h2 : 0 ≤ π * (1 - 2 * (m : ℝ)) := by linarith
      have h3 : (0 : ℝ) ≤ 1 + 2 * (m : ℝ) := nonneg_of_mul_nonneg_right h1 hpi
      have h4 : (0 : ℝ) ≤ 1 - 2 * (m : ℝ) := nonneg_of_mul_nonneg_right h2 hpi
      have h5 : (0 : ℤ) ≤ 1 + 2 * m := by exact_mod_cast h3
      have h6 : (0 : ℤ) ≤ 1 - 2 * m := by exact_mod_cast h4
      omega
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
    have h5 : (F a - r₀) * (π / ε) + π = π := by
      have h6 : max 0 (min (2 * π) ((F a - r₀) * (π / ε) + π)) = π := hm
      rcases le_total (2 * π) ((F a - r₀) * (π / ε) + π) with h7 | h7
      · rw [min_eq_left h7, max_eq_right (by positivity)] at h6
        linarith
      · rw [min_eq_right h7] at h6
        rcases le_total ((F a - r₀) * (π / ε) + π) 0 with h8 | h8
        · rw [max_eq_left h8] at h6
          linarith
        · rwa [max_eq_right h8] at h6
    have h9 : (F a - r₀) * (π / ε) = 0 := by linarith
    rcases mul_eq_zero.1 h9 with h10 | h10
    · linarith
    · exact absurd h10 (by positivity)
  -- the regions of the band over the pieces
  let R : ι → Set (ℝ × Y) := fun j => {a | ∃ h : |F a - r₀| < 2 * ε, σ ⟨a, h⟩ ∈ C j}
  have hWopen : IsOpen {a : ℝ × Y | |F a - r₀| < 2 * ε} :=
    isOpen_lt (continuous_abs.comp (F.continuous.sub continuous_const)) continuous_const
  have hRopen : ∀ j, IsOpen (R j) := by
    intro j
    have hRj : R j = Subtype.val '' (σ ⁻¹' C j) := by
      ext a
      constructor
      · rintro ⟨h, hc⟩
        exact ⟨⟨a, h⟩, hc, rfl⟩
      · rintro ⟨⟨a', h'⟩, hc, rfl⟩
        exact ⟨h', hc⟩
    rw [hRj]
    exact hWopen.isOpenMap_subtype_val _ ((hopen j).preimage σ.continuous)
  have hRdisj : ∀ i j a, a ∈ R i → a ∈ R j → i = j := by
    rintro i j a ⟨h, hi⟩ ⟨h', hj⟩
    by_contra hij
    exact Set.disjoint_left.1 (hdisj hij) hi hj
  have hRcover : ∀ a, |F a - r₀| < 2 * ε → ∃ j, a ∈ R j := by
    intro a h
    have hmem : σ ⟨a, h⟩ ∈ ⋃ j, C j := hcover ▸ Set.mem_univ _
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hmem
    exact ⟨j, h, hj⟩
  -- the maps that wind once across the region over one piece
  have hγcont : ∀ j, Continuous fun a => if a ∈ R j then Circle.exp (B a) else 1 := by
    intro j
    refine continuous_iff_continuousAt.2 fun a => ?_
    by_cases ha : a ∈ R j
    · exact (Circle.exp.continuous.comp B.continuous).continuousAt.congr
        (Filter.eventuallyEq_of_mem ((hRopen j).mem_nhds ha) fun b hb => (if_pos hb).symm)
    · by_cases hW : |F a - r₀| < 2 * ε
      · obtain ⟨i, hi⟩ := hRcover a hW
        refine (continuousAt_const (y := (1 : Circle))).congr
          (Filter.eventuallyEq_of_mem ((hRopen i).mem_nhds hi) fun b hb => ?_)
        exact (if_neg fun hbj => ha ((hRdisj i j b hb hbj) ▸ hi)).symm
      · have hopenW' : IsOpen {b : ℝ × Y | ε < |F b - r₀|} :=
          isOpen_lt continuous_const (continuous_abs.comp (F.continuous.sub continuous_const))
        refine (continuousAt_const (y := (1 : Circle))).congr
          (Filter.eventuallyEq_of_mem (hopenW'.mem_nhds (by
            show ε < |F a - r₀|
            linarith [not_lt.1 hW])) fun b hb => ?_)
        by_cases hbR : b ∈ R j
        · rw [if_pos hbR, hBexp b hb]
        · rw [if_neg hbR]
  let γ : ι → C(ℝ × Y, Circle) := fun j =>
    ⟨fun a => if a ∈ R j then Circle.exp (B a) else 1, hγcont j⟩
  have hprod : ∀ a, ∏ j, γ j a = Circle.exp (B a) := by
    intro a
    show ∏ j, (if a ∈ R j then Circle.exp (B a) else 1) = Circle.exp (B a)
    by_cases hW : |F a - r₀| < 2 * ε
    · obtain ⟨i, hi⟩ := hRcover a hW
      rw [Finset.prod_eq_single i (fun j _ hji => if_neg fun hj => hji (hRdisj j i a hj hi))
        (fun h => absurd (Finset.mem_univ i) h)]
      exact if_pos hi
    · rw [Finset.prod_eq_one fun j _ => if_neg fun hj : a ∈ R j => hW hj.fst]
      exact (hBexp a (by linarith [not_lt.1 hW])).symm
  -- two slices far away on the two sides of the level
  have hs1 : ∀ y : Y, F (r₀ - ε - M - 1, y) - r₀ < -ε := fun y => by
    have := abs_le.1 (hFbd (r₀ - ε - M - 1, y))
    linarith [this.2]
  have hs2 : ∀ y : Y, ε < F (r₀ + ε + M + 1, y) - r₀ := fun y => by
    have := abs_le.1 (hFbd (r₀ + ε + M + 1, y))
    linarith [this.1]
  obtain ⟨j, G, t₁, t₂, hneg, hpos, hval⟩ := Circle.exists_separating_lift γ B hprod
    (s₁ := r₀ - ε - M - 1) (s₂ := r₀ + ε + M + 1)
    (fun j y => by
      show (if _ ∈ R j then Circle.exp (B _) else 1) = 1
      rw [hB0 _ (hs1 y), Circle.exp_zero, ite_self])
    (fun j y => by
      show (if _ ∈ R j then Circle.exp (B _) else 1) = 1
      rw [hB2 _ (hs2 y), Circle.exp_two_pi, ite_self])
    (fun y => hB0 _ (hs1 y)) (fun y => hB2 _ (hs2 y))
  -- on the zero set of `G` we are on the level and over the piece `C j`
  have hne : Circle.exp π ≠ 1 := by
    intro h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h.trans Circle.exp_zero.symm)
    have h1 : (2 : ℝ) * m = 1 := by nlinarith
    have h2 : (2 : ℤ) * m = 1 := by exact_mod_cast h1
    omega
  refine ⟨j, G, t₁, t₂, hneg, hpos, fun a ha => ?_⟩
  have hR : a ∈ R j := by
    by_contra hR
    have h1 : γ j a = 1 := if_neg hR
    exact hne ((hval a ha).symm.trans h1)
  obtain ⟨h, hc⟩ := hR
  have h1 : γ j a = Circle.exp (B a) := if_pos ⟨h, hc⟩
  exact ⟨h, hBpi a (h1.symm.trans (hval a ha)), hc⟩

/-- The level sets of a continuous function on `ℝ × Y` at bounded distance from the first
coordinate are compact, if `Y` is. -/
theorem isCompact_preimage_singleton {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (F : C(ℝ × Y, ℝ)) {M : ℝ} (hFbd : ∀ a, |F a - a.1| ≤ M) (r : ℝ) :
    IsCompact (F ⁻¹' {r}) := by
  refine IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := r - M) (b := r + M)).prod isCompact_univ)
    (isClosed_singleton.preimage F.continuous) fun a ha => ?_
  have h := abs_le.1 (hFbd a)
  rw [Set.mem_preimage, Set.mem_singleton_iff] at ha
  exact ⟨⟨by linarith [h.2], by linarith [h.1]⟩, Set.mem_univ _⟩

/-- **A piece of the fibre over a sheet.**  Let `κ : ℝ × Y → N` be a continuous map, `Y` compact
and connected, and let `g : N → S¹` have the real logarithm `F` along `κ`, up to the constant
`p`, with `F` at bounded distance from the first coordinate.  Suppose that `κ` is injective on
the level set `F = 0`, that the image of this level set is open in the fibre `g⁻¹(p)`, that the
fibre has a product neighbourhood and that it is cut into finitely many open connected pieces.
Then one piece `C j` lies in the image of the level set, and the projection `ρ : C j → Y` is
onto and injective on first cohomology: a map `u : Y → S¹` has a real logarithm as soon as
`u ∘ ρ` has one. -/
theorem exists_piece_of_sheet {N : Type*} [TopologicalSpace N] [T2Space N]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    (κ : C(ℝ × Y, N)) (F : C(ℝ × Y, ℝ)) {M : ℝ} (hFbd : ∀ a, |F a - a.1| ≤ M)
    (hκ : ∀ a a', F a = 0 → F a' = 0 → κ a = κ a' → a = a')
    (g : C(N, Circle)) {p : Circle} (hg : ∀ a, g (κ a) = p * Circle.exp (F a))
    {U : Set Circle} (hU : IsOpen U) (hp : p ∈ U)
    (e : ↥(g ⁻¹' U) ≃ₜ ↥U × ↥(g ⁻¹' {p})) (he : ∀ x, ((e x).1 : Circle) = g x)
    (hS : IsOpen {c : ↥(g ⁻¹' {p}) | ∃ a, F a = 0 ∧ κ a = c})
    {ι : Type*} [Fintype ι] (C : ι → Set ↥(g ⁻¹' {p})) (hopen : ∀ j, IsOpen (C j))
    (hCc : ∀ j, IsConnected (C j)) (hdisj : Pairwise fun i j => Disjoint (C i) (C j))
    (hcover : ⋃ j, C j = Set.univ) :
    ∃ (j : ι) (ρ : C(↥(C j), Y)), Function.Surjective ρ ∧
      (∀ c : ↥(C j), ∃ s : ℝ, F (s, ρ c) = 0 ∧ κ (s, ρ c) = ((c : ↥(g ⁻¹' {p})) : N)) ∧
      ∀ u : C(Y, Circle), (∃ v : C(↥(C j), ℝ), ∀ c, Circle.exp (v c) = u (ρ c)) →
        ∃ w : C(Y, ℝ), ∀ y, Circle.exp (w y) = u y := by
  classical
  -- an arc around `p` inside `U`
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ∀ t : ℝ, |t - 0| < 2 * ε → p * Circle.exp t ∈ U := by
    have hV : IsOpen ((fun t : ℝ => p * Circle.exp t) ⁻¹' U) :=
      hU.preimage (continuous_const.mul Circle.exp.continuous)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV 0 (by
      show p * Circle.exp 0 ∈ U
      rwa [Circle.exp_zero, mul_one])
    refine ⟨δ / 2, by positivity, fun t ht => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    linarith
  have hκU : ∀ a, |F a - 0| < 2 * ε → κ a ∈ g ⁻¹' U := fun a h => by
    show g (κ a) ∈ U
    rw [hg]
    exact hεU _ h
  -- the projection of the band to the fibre along the product structure
  have hθ : ∀ c : ↥(g ⁻¹' {p}),
      ((e.symm (⟨p, hp⟩, c) : ↥(g ⁻¹' U)) : N) ∈ g ⁻¹' {p} := fun c => by
    have h1 := he (e.symm (⟨p, hp⟩, c))
    rw [Homeomorph.apply_symm_apply] at h1
    exact h1.symm
  let σ : C(↥{a : ℝ × Y | |F a - 0| < 2 * ε}, ↥(g ⁻¹' {p})) :=
    ⟨fun a => ⟨(e.symm (⟨p, hp⟩, (e ⟨κ a.1, hκU a.1 a.2⟩).2) : ↥(g ⁻¹' U)), hθ _⟩,
      Continuous.subtype_mk (continuous_subtype_val.comp (e.symm.continuous.comp
        (continuous_const.prodMk (continuous_snd.comp (e.continuous.comp
          (Continuous.subtype_mk (κ.continuous.comp continuous_subtype_val) _)))))) _⟩
  have hσ : ∀ a (h : |F a - 0| < 2 * ε), F a = 0 →
      ((σ ⟨a, h⟩ : ↥(g ⁻¹' {p})) : N) = κ a := by
    intro a h ha
    have hgp : g (κ a) = p := by rw [hg, ha, Circle.exp_zero, mul_one]
    have h1 : e ⟨κ a, hκU a h⟩ = (⟨p, hp⟩, (e ⟨κ a, hκU a h⟩).2) := by
      refine Prod.ext (Subtype.ext ?_) rfl
      rw [he]
      exact hgp
    show ((e.symm (⟨p, hp⟩, (e ⟨κ a, hκU a h⟩).2) : ↥(g ⁻¹' U)) : N) = κ a
    rw [← h1, Homeomorph.symm_apply_apply]
  obtain ⟨j, G, t₁, t₂, hneg, hpos, hzero⟩ :=
    exists_separating_piece F hFbd 0 hε σ C hopen hdisj hcover
  -- the zeros of `G` lie on the level set and are mapped into `C j`
  have hG : ∀ a, G a = 0 →
      F a = 0 ∧ ∃ hc : κ a ∈ g ⁻¹' {p}, (⟨κ a, hc⟩ : ↥(g ⁻¹' {p})) ∈ C j := by
    intro a ha
    obtain ⟨h, hF, hc⟩ := hzero a ha
    have h1 := hσ a h hF
    have hmem : κ a ∈ g ⁻¹' {p} := h1 ▸ (σ ⟨a, h⟩).2
    refine ⟨hF, hmem, ?_⟩
    have h2 : (⟨κ a, hmem⟩ : ↥(g ⁻¹' {p})) = σ ⟨a, h⟩ := Subtype.ext h1.symm
    rw [h2]
    exact hc
  -- every line meets the zero set of `G`
  have hline : ∀ y : Y, ∃ s : ℝ, G (s, y) = 0 := fun y =>
    mem_range_of_exists_le_of_exists_ge
      (G.continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, y)))
      ⟨t₁, (hneg y).le⟩ ⟨t₂, (hpos y).le⟩
  -- the level set is compact, so that `κ` embeds it
  have hZ : IsCompact (F ⁻¹' {0}) := isCompact_preimage_singleton F hFbd 0
  have : CompactSpace ↥(F ⁻¹' {0}) := isCompact_iff_compactSpace.1 hZ
  let κZ : ↥(F ⁻¹' {0}) → N := fun a => κ a.1
  have hκZc : Continuous κZ := κ.continuous.comp continuous_subtype_val
  have hκZi : Function.Injective κZ := fun a a' h => Subtype.ext (hκ a.1 a'.1 a.2 a'.2 h)
  let Φ : ↥(F ⁻¹' {0}) ≃ₜ ↥(Set.range κZ) :=
    (hκZc.isClosedEmbedding hκZi).isEmbedding.toHomeomorph
  -- the piece lies in the image of the level set
  have hSclosed : IsClosed {c : ↥(g ⁻¹' {p}) | ∃ a, F a = 0 ∧ κ a = c} :=
    (hZ.image κ.continuous).isClosed.preimage continuous_subtype_val
  have hCS : C j ⊆ {c : ↥(g ⁻¹' {p}) | ∃ a, F a = 0 ∧ κ a = c} := by
    obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
    obtain ⟨s, hs⟩ := hline y₀
    obtain ⟨hF, hmem, hc⟩ := hG _ hs
    exact (hCc j).isPreconnected.subset_isClopen ⟨hSclosed, hS⟩ ⟨_, hc, (s, y₀), hF, rfl⟩
  have hrange : ∀ c : ↥(C j), ((c : ↥(g ⁻¹' {p})) : N) ∈ Set.range κZ := fun c => by
    obtain ⟨a, ha, hc⟩ := hCS c.2
    exact ⟨⟨a, ha⟩, hc⟩
  let ρ : C(↥(C j), Y) := ⟨fun c => (Φ.symm ⟨_, hrange c⟩ : ↥(F ⁻¹' {0})).1.2,
    continuous_snd.comp (continuous_subtype_val.comp (Φ.symm.continuous.comp
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)))⟩
  have hρ : ∀ (a : ℝ × Y) (ha : F a = 0) (hc : κ a ∈ g ⁻¹' {p})
      (hC : (⟨κ a, hc⟩ : ↥(g ⁻¹' {p})) ∈ C j), ρ ⟨⟨κ a, hc⟩, hC⟩ = a.2 := by
    intro a ha hc hC
    have h1 : Φ.symm ⟨κ a, hrange ⟨⟨κ a, hc⟩, hC⟩⟩ = ⟨a, ha⟩ := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext rfl
    show (Φ.symm ⟨κ a, hrange ⟨⟨κ a, hc⟩, hC⟩⟩ : ↥(F ⁻¹' {0})).1.2 = a.2
    rw [h1]
  refine ⟨j, ρ, fun y => ?_, fun c => ?_, fun u => ?_⟩
  · obtain ⟨s, hs⟩ := hline y
    obtain ⟨hF, hmem, hc⟩ := hG _ hs
    exact ⟨⟨⟨_, hmem⟩, hc⟩, hρ (s, y) hF hmem hc⟩
  · refine ⟨(Φ.symm ⟨_, hrange c⟩ : ↥(F ⁻¹' {0})).1.1, (Φ.symm ⟨_, hrange c⟩).2, ?_⟩
    exact congrArg Subtype.val (Φ.apply_symm_apply ⟨_, hrange c⟩)
  · rintro ⟨v, hv⟩
    let τ : C(↥(G ⁻¹' {0}), ↥(C j)) :=
      ⟨fun a => ⟨⟨κ a.1, (hG a.1 a.2).2.1⟩, (hG a.1 a.2).2.2⟩,
        Continuous.subtype_mk (Continuous.subtype_mk
          (κ.continuous.comp continuous_subtype_val) _) _⟩
    refine Circle.exists_lift_of_separating G hneg hpos u (v.comp τ) fun a => ?_
    show Circle.exp (v (τ a)) = u a.1.2
    rw [hv (τ a)]
    exact congrArg u (hρ a.1 (hG a.1 a.2).1 _ _)

/-- A member of a pairwise disjoint cover is the complement of the union of the other
members. -/
theorem eq_compl_iUnion_of_pairwise_disjoint {α ι : Type*} (X : ι → Set α)
    (hXd : Pairwise fun i j => Disjoint (X i) (X j)) (hXu : ⋃ i, X i = Set.univ) (i : ι) :
    X i = (⋃ i' : {i' // i' ≠ i}, X i')ᶜ := by
  ext c
  simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
  constructor
  · exact fun hc i' hc' => Set.disjoint_left.1 (hXd i'.2) hc' hc
  · intro hc
    have hmem : c ∈ ⋃ i, X i := hXu ▸ Set.mem_univ c
    obtain ⟨i', hi'⟩ := Set.mem_iUnion.1 hmem
    by_cases h : i' = i
    · exact h ▸ hi'
    · exact absurd hi' (hc ⟨i', h⟩)

/-- **Pieces of a dual fibre that carry the first cohomology of the fibre.**  Let `f : N → S¹`
be a map on a compact Hausdorff space that is covered by `q : ℝ × F → N` over the exponential,
`F` the fibre over `b₀`, each slice `{s} × F` being mapped bijectively onto the fibre over
`b₀ · exp s`, and let `F` be cut into open connected pieces `X i`.  Let `g = f · exp L` be a
second map to the circle, whose fibre over `p` has a product neighbourhood and is cut into
finitely many open connected pieces `C j`.  Then distinct pieces `X i` have distinct pieces
`C (J i)`, with continuous surjections `ρ i : C (J i) → X i` along the lines `q (·, y)` that are
injective on first cohomology: a map `u : X i → S¹` has a real logarithm as soon as `u ∘ ρ i`
has one. -/
theorem exists_pieces_of_fibre {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    (f : C(N, Circle)) (b₀ : Circle) (q : C(ℝ × ↥(f ⁻¹' {b₀}), N))
    (hqf : ∀ a, f (q a) = b₀ * Circle.exp a.1)
    (hqi : ∀ s y y', q (s, y) = q (s, y') → y = y')
    (hqs : ∀ x s, f x = b₀ * Circle.exp s → ∃ y, q (s, y) = x)
    {d : ℕ} (X : Fin d → Set ↥(f ⁻¹' {b₀})) (hXo : ∀ i, IsOpen (X i))
    (hXc : ∀ i, IsConnected (X i)) (hXd : Pairwise fun i j => Disjoint (X i) (X j))
    (hXu : ⋃ i, X i = Set.univ)
    (g : C(N, Circle)) (L : C(N, ℝ)) (hL : ∀ x, g x = f x * Circle.exp (L x))
    {U : Set Circle} (hU : IsOpen U) {p : Circle} (hp : p ∈ U)
    (e : ↥(g ⁻¹' U) ≃ₜ ↥U × ↥(g ⁻¹' {p})) (he : ∀ x, ((e x).1 : Circle) = g x)
    {ι : Type*} [Fintype ι] (C : ι → Set ↥(g ⁻¹' {p})) (hopen : ∀ j, IsOpen (C j))
    (hCc : ∀ j, IsConnected (C j)) (hdisj : Pairwise fun i j => Disjoint (C i) (C j))
    (hcover : ⋃ j, C j = Set.univ) :
    ∃ J : Fin d → ι, Function.Injective J ∧ ∀ i, ∃ ρ : C(↥(C (J i)), ↥(X i)),
      Function.Surjective ρ ∧
      (∀ c : ↥(C (J i)), ∃ s : ℝ,
        q (s, ((ρ c : ↥(X i)) : ↥(f ⁻¹' {b₀}))) = ((c : ↥(g ⁻¹' {p})) : N)) ∧
      ∀ u : C(↥(X i), Circle),
        (∃ v : C(↥(C (J i)), ℝ), ∀ c, Circle.exp (v c) = u (ρ c)) →
        ∃ w : C(↥(X i), ℝ), ∀ y, Circle.exp (w y) = u y := by
  classical
  -- a bound for `L` and a logarithm of `p` relative to `b₀`
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x, |L x| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_range (continuous_abs.comp L.continuous)).bddAbove
    exact ⟨M, fun x => hM ⟨x, rfl⟩⟩
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, b₀ * Circle.exp r₀ = p :=
    ⟨Complex.arg (b₀⁻¹ * p : Circle), by rw [Circle.exp_arg, mul_inv_cancel_left]⟩
  -- the sheets over the pieces of the fibre, and the logarithm of `g` on them
  let κ : ∀ i, C(ℝ × ↥(X i), N) := fun i =>
    ⟨fun a => q (a.1, a.2.1),
      q.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  let F : ∀ i, C(ℝ × ↥(X i), ℝ) := fun i =>
    ⟨fun a => a.1 + L (κ i a) - r₀,
      (continuous_fst.add (L.continuous.comp (κ i).continuous)).sub continuous_const⟩
  have hFbd : ∀ i a, |F i a - a.1| ≤ M + |r₀| := by
    intro i a
    have h1 : F i a - a.1 = L (κ i a) - r₀ := by
      show a.1 + L (κ i a) - r₀ - a.1 = _
      ring
    rw [h1]
    exact (abs_sub _ _).trans (add_le_add (hM _) le_rfl)
  have hg : ∀ i a, g (κ i a) = p * Circle.exp (F i a) := by
    intro i a
    rw [hL, show f (κ i a) = b₀ * Circle.exp a.1 from hqf (a.1, a.2.1), ← hr₀, mul_assoc,
      mul_assoc, ← Circle.exp_add, ← Circle.exp_add]
    congr 2
    show a.1 + L (κ i a) = r₀ + (a.1 + L (κ i a) - r₀)
    ring
  -- the images of the level sets form a partition of the fibre of `g` into closed sets
  let S : Fin d → Set ↥(g ⁻¹' {p}) := fun i => {c | ∃ a, F i a = 0 ∧ κ i a = c}
  have hSeq : ∀ i i' (a : ℝ × ↥(X i)) (a' : ℝ × ↥(X i')), F i a = 0 → F i' a' = 0 →
      κ i a = κ i' a' → a.1 = a'.1 ∧ a.2.1 = a'.2.1 := by
    intro i i' a a' ha ha' h
    have h1 : a.1 + L (κ i a) - r₀ = 0 := ha
    have h2 : a'.1 + L (κ i' a') - r₀ = 0 := ha'
    rw [← h] at h2
    have h3 : a.1 = a'.1 := by linarith
    have h4 : q (a.1, a.2.1) = q (a.1, a'.2.1) := by
      have h5 : q (a.1, a.2.1) = q (a'.1, a'.2.1) := h
      rw [h5, h3]
    exact ⟨h3, hqi _ _ _ h4⟩
  have hXcompact : ∀ i, CompactSpace ↥(X i) := fun i => by
    have h1 : IsClosed (X i) := by
      rw [eq_compl_iUnion_of_pairwise_disjoint X hXd hXu i]
      exact (isOpen_iUnion fun i' : {i' // i' ≠ i} => hXo i').isClosed_compl
    have : CompactSpace ↥(f ⁻¹' {b₀}) :=
      isCompact_iff_compactSpace.1 (isClosed_singleton.preimage f.continuous).isCompact
    exact isCompact_iff_compactSpace.1 h1.isCompact
  have hXconn : ∀ i, ConnectedSpace ↥(X i) := fun i => isConnected_iff_connectedSpace.1 (hXc i)
  have hSclosed : ∀ i, IsClosed (S i) := fun i => by
    have := hXcompact i
    exact ((isCompact_preimage_singleton (F i) (hFbd i) 0).image
      (κ i).continuous).isClosed.preimage continuous_subtype_val
  have hSd : Pairwise fun i i' => Disjoint (S i) (S i') := by
    intro i i' hii
    refine Set.disjoint_left.2 ?_
    rintro c ⟨a, ha, hac⟩ ⟨a', ha', hac'⟩
    have h1 := (hSeq i i' a a' ha ha' (hac.trans hac'.symm)).2
    exact Set.disjoint_left.1 (hXd hii) a.2.2 (h1 ▸ a'.2.2)
  have hSu : ⋃ i, S i = Set.univ := by
    refine Set.eq_univ_of_forall fun c => ?_
    have hgc : f c.1 * Circle.exp (L c.1) = p := (hL c.1).symm.trans c.2
    have hfc : f c.1 = b₀ * Circle.exp (r₀ - L c.1) := by
      rw [Circle.exp_sub, ← mul_div_assoc, hr₀]
      exact eq_div_iff_mul_eq'.2 hgc
    obtain ⟨y, hy⟩ := hqs c.1 _ hfc
    have hmem : y ∈ ⋃ i, X i := hXu ▸ Set.mem_univ y
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hmem
    refine Set.mem_iUnion.2 ⟨i, (r₀ - L c.1, ⟨y, hi⟩), ?_, hy⟩
    show r₀ - L c.1 + L (q (r₀ - L c.1, y)) - r₀ = 0
    rw [hy]
    ring
  have hSopen : ∀ i, IsOpen (S i) := fun i => by
    rw [eq_compl_iUnion_of_pairwise_disjoint S hSd hSu i]
    exact (isClosed_iUnion_of_finite fun i' : {i' // i' ≠ i} => hSclosed i').isOpen_compl
  -- one piece of the fibre of `g` for every sheet
  have hpiece : ∀ i, ∃ (j : ι) (ρ : C(↥(C j), ↥(X i))), Function.Surjective ρ ∧
      (∀ c : ↥(C j), ∃ s : ℝ, F i (s, ρ c) = 0 ∧ κ i (s, ρ c) = ((c : ↥(g ⁻¹' {p})) : N)) ∧
      ∀ u : C(↥(X i), Circle), (∃ v : C(↥(C j), ℝ), ∀ c, Circle.exp (v c) = u (ρ c)) →
        ∃ w : C(↥(X i), ℝ), ∀ y, Circle.exp (w y) = u y := fun i => by
    have := hXcompact i
    have := hXconn i
    exact exists_piece_of_sheet (κ i) (F i) (hFbd i)
      (fun a a' ha ha' h => Prod.ext (hSeq i i a a' ha ha' h).1
        (Subtype.ext (hSeq i i a a' ha ha' h).2))
      g (hg i) hU hp e he (hSopen i) C hopen hCc hdisj hcover
  choose J ρ hρs hρq hρu using hpiece
  refine ⟨J, fun i i' h => ?_, fun i => ⟨ρ i, hρs i, fun c => ?_, hρu i⟩⟩
  · obtain ⟨c, hc⟩ := (hCc (J i)).nonempty
    obtain ⟨s, hs, hsc⟩ := hρq i ⟨c, hc⟩
    obtain ⟨s', hs', hsc'⟩ := hρq i' ⟨c, h ▸ hc⟩
    by_contra hii
    exact Set.disjoint_left.1 (hSd hii) ⟨_, hs, hsc⟩ ⟨_, hs', hsc'⟩
  · obtain ⟨s, -, hsc⟩ := hρq i c
    exact ⟨s, hsc⟩

end Topology.CircleBundle
