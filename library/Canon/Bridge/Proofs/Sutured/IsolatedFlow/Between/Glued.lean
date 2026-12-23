/-
A side flow glued from that of a cut and a field outside the cut.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.CutOrbits
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.GradientField

/-!
# Glued side flows

The field of the flow of a cut, continued by a field with a height outside it, has every property
of a side flow of the whole side except those of the orbits between zeros.  An orbit leaves the
cut only at non-negative height and enters it only at non-positive height, so it does not come
back, the discs at the zeros of the cut are those of its flow inside it, and no orbit out of a
zero of index one of the cut ends at another zero of index one, and dually.

## Main definitions

* `Canon.Sutured.IsGluedFlow`, `Canon.Sutured.IsGluedFlow.toSideFlow`

## Main results

* `Canon.Sutured.SideFlow.exists_isGluedFlow`
* `Canon.Sutured.IsGluedFlow.mem_unstableIn_child`, `Canon.Sutured.IsGluedFlow.mem_stableIn_child`
* `Canon.Sutured.IsGluedFlow.disjoint_low_child`, `Canon.Sutured.IsGluedFlow.disjoint_high_child`
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N}

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A field `Z` with a height `H` on the side `0 ≤ h` that is that of the flow `F₀` on the cut
`0 ≤ h₀`, has the zeros `pl` of index one and `ph` of index two outside it, and crosses the edge of
the side as a side flow for `s` does. -/
structure IsGluedFlow {h₀ s₀ : N → ℝ} (F₀ : SideFlow o h₀ s₀) (h s : N → ℝ) {ι : Type}
    (pl ph : ι → N) (Z : N → E3) (H : N → ℝ) : Prop where
  side : ∀ x, 0 ≤ h₀ x → 0 < h x
  contMDiff_field : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) N)
  contMDiff_height : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H
  field_eq : ∀ x, 0 ≤ h₀ x → Z x = F₀.field x
  height_cut : ∀ x, h₀ x = 0 → (0 < H x ↔ 0 < s₀ x) ∧ (H x = 0 ↔ s₀ x = 0)
  low_child : ∀ i, IsLinearZero Z (F₀.low i) 1 ∧ H (F₀.low i) < 0
  high_child : ∀ j, IsLinearZero Z (F₀.high j) 2 ∧ 0 < H (F₀.high j)
  low_outside : ∀ k, h₀ (pl k) < 0 ∧ 0 < h (pl k) ∧ IsLinearZero Z (pl k) 1 ∧ H (pl k) < 0
  high_outside : ∀ k, h₀ (ph k) < 0 ∧ 0 < h (ph k) ∧ IsLinearZero Z (ph k) 2 ∧ 0 < H (ph k)
  injective_outside : Injective (Sum.elim pl ph)
  zeros : ∀ x, 0 ≤ h x → h₀ x < 0 → Z x = 0 → x ∈ range pl ∪ range ph
  increases : ∀ x, 0 ≤ h x → Z x ≠ 0 → 0 < rateAlong Z H x
  rate_edge : ∃ c : N → ℝ, Continuous c ∧
    ∀ x, h x = 0 → 0 < c x ∧ rateAlong Z h x = -(c x * s x)
  rate_sign : ∀ x, h x = 0 → s x = 0 → 0 < rateAlong Z s x
  height_edge : ∀ x, h x = 0 → (0 < H x ↔ 0 < s x) ∧ (H x = 0 ↔ s x = 0)

variable {h₀ s₀ h s : N → ℝ}

/-- **The glued flow exists.** A field and a height outside a cut, which cross its edge as its
flow does, cross the edge of the side as a side flow does and have the given zeros between, glue
to the flow of the cut; outside a thin collar of the edge of the cut in a given open set they are
unchanged, up to one positive factor of the height. -/
theorem SideFlow.exists_isGluedFlow [CompactSpace N] [T2Space N]
    (hh₀ : Chartwise.IsCompactSide h₀)
    (hs₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s₀) (hh : Continuous h) (F₀ : SideFlow o h₀ s₀)
    (hside : ∀ x, 0 ≤ h₀ x → 0 < h x) {ι : Type} [Finite ι] {pl ph : ι → N} {W : N → E3}
    {f : N → ℝ} (hW : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle (𝓡 3) N))
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hWr₀ : ∃ c : N → ℝ, Continuous c ∧
      ∀ x, h₀ x = 0 → 0 < c x ∧ rateAlong W h₀ x = -(c x * s₀ x))
    (hWs₀ : ∀ x, h₀ x = 0 → s₀ x = 0 → 0 < rateAlong W s₀ x)
    (hfs₀ : ∀ x, h₀ x = 0 → (0 < f x ↔ 0 < s₀ x) ∧ (f x = 0 ↔ s₀ x = 0))
    (hWr : ∃ c : N → ℝ, Continuous c ∧ ∀ x, h x = 0 → 0 < c x ∧ rateAlong W h x = -(c x * s x))
    (hWs : ∀ x, h x = 0 → s x = 0 → 0 < rateAlong W s x)
    (hfs : ∀ x, h x = 0 → (0 < f x ↔ 0 < s x) ∧ (f x = 0 ↔ s x = 0))
    (hlow : ∀ k, h₀ (pl k) < 0 ∧ 0 < h (pl k) ∧ IsLinearZero W (pl k) 1 ∧ f (pl k) < 0)
    (hhigh : ∀ k, h₀ (ph k) < 0 ∧ 0 < h (ph k) ∧ IsLinearZero W (ph k) 2 ∧ 0 < f (ph k))
    (hinj : Injective (Sum.elim pl ph))
    (hzeros : ∀ x, 0 ≤ h x → h₀ x ≤ 0 → W x = 0 → x ∈ range pl ∪ range ph)
    (hinc : ∀ x, 0 ≤ h x → h₀ x ≤ 0 → W x ≠ 0 → 0 < rateAlong W f x)
    {U : Set N} (hU : IsOpen U) (hhU : ∀ x, h₀ x = 0 → x ∈ U) :
    ∃ (M δ : ℝ) (Z : N → E3) (H : N → ℝ), IsGluedFlow F₀ h s pl ph Z H ∧ 0 < M ∧ 0 < δ ∧
      (∀ x, |h₀ x| ≤ δ → x ∈ U) ∧ (∀ x, h₀ x ≤ -δ → Z x = W x ∧ H x = M * f x) ∧
      (∀ x, ∃ w ∈ Icc (0 : ℝ) 1, Z x = w • F₀.field x + (1 - w) • W x) := by
  set A := range pl ∪ range ph ∪ (range F₀.low ∪ range F₀.high) with hA
  have hAne : ∀ x ∈ A, h₀ x ≠ 0 := by
    rintro x ((⟨k, rfl⟩ | ⟨k, rfl⟩) | (⟨k, rfl⟩ | ⟨k, rfl⟩))
    · exact (hlow k).1.ne
    · exact (hhigh k).1.ne
    · exact (F₀.low_zero k).1.ne'
    · exact (F₀.high_zero k).1.ne'
  have hAc : IsClosed A := (((finite_range pl).union (finite_range ph)).union
    ((finite_range F₀.low).union (finite_range F₀.high))).isClosed
  have hWne : ∀ x, h₀ x = 0 → W x ≠ 0 := fun x hx h0 => by
    refine hAne x ?_ hx
    exact Or.inl (hzeros x (hside x hx.ge).le hx.le h0)
  obtain ⟨M, δ, Z, H, hM, hδ, hZ, hH, hδU, hZin, hZout, hconv, hHin, hHout, hrate, hHe⟩ :=
    F₀.exists_gluing hh₀ hs₀ hW hf hWr₀ hWs₀
      (fun x hx => hinc x (hside x hx.ge).le hx.le (hWne x hx)) hfs₀
      ((hU.inter hAc.isOpen_compl).inter (isOpen_lt continuous_const hh))
      (fun x hx => ⟨⟨hhU x hx, fun hm => hAne x hm hx⟩, hside x hx.ge⟩)
  have hZne : ∀ x, |h₀ x| ≤ δ → Z x ≠ 0 := fun x hx h0 => by
    have hp := hrate x hx
    rw [rateAlong, h0] at hp
    exact hp.ne' (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x).map_zero
  have hout : ∀ x ∈ A, h₀ x < 0 → h₀ x < -δ := fun x hx h0 => by
    by_contra hle
    exact (hδU x (abs_le.2 ⟨not_lt.1 hle, by linarith⟩)).1.2 hx
  have hin : ∀ x ∈ A, 0 < h₀ x → δ < h₀ x := fun x hx h0 => by
    by_contra hle
    exact (hδU x (abs_le.2 ⟨by linarith, not_lt.1 hle⟩)).1.2 hx
  have hedge : ∀ x, h x = 0 → h₀ x < -δ := fun x hx => by
    by_contra hle
    rcases le_total (h₀ x) δ with hle' | hle'
    · exact (hδU x (abs_le.2 ⟨not_lt.1 hle, hle'⟩)).2.ne' hx
    · exact (hside x (hδ.le.trans hle')).ne' hx
  have hhc := hh₀.contMDiff.continuous
  have hWnear : ∀ x, h₀ x < -δ → ∀ᶠ y in 𝓝 x, Z y = W y ∧ H y = M * f y := fun x hx => by
    filter_upwards [hhc.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact ⟨hZout y hy.le, hHout y hy.le⟩
  have hFnear : ∀ x, δ < h₀ x → ∀ᶠ y in 𝓝 x, Z y = F₀.field y ∧ H y = F₀.height y :=
    fun x hx => by
    filter_upwards [hhc.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact ⟨hZin y (hδ.le.trans hy.le), hHin y hy.le⟩
  have hrW : ∀ u : N → ℝ, ∀ x, h₀ x < -δ → rateAlong Z u x = rateAlong W u x := fun u x hx => by
    rw [rateAlong, rateAlong, hZout x hx.le]
  obtain ⟨c, hc, hcW⟩ := hWr
  refine ⟨M, δ, Z, H,
    { side := hside
      contMDiff_field := hZ
      contMDiff_height := hH
      field_eq := hZin
      height_cut := hHe
      low_child := fun i => ?_
      high_child := fun j => ?_
      low_outside := fun k => ?_
      high_outside := fun k => ?_
      injective_outside := hinj
      zeros := fun x hx hx₀ h0 => ?_
      increases := fun x hx h0 => ?_
      rate_edge := ⟨c, hc, fun x hx => by rw [hrW h x (hedge x hx)]; exact hcW x hx⟩
      rate_sign := fun x hx hsx => by rw [hrW s x (hedge x hx)]; exact hWs x hx hsx
      height_edge := fun x hx => by
        rw [hHout x (hedge x hx).le, mul_pos_iff_of_pos_left hM, mul_eq_zero, or_iff_right hM.ne']
        exact hfs x hx },
    hM, hδ, fun x hx => (hδU x hx).1.1, fun x hx => ⟨hZout x hx, hHout x hx⟩, hconv⟩
  · obtain ⟨hpos, hlin, hneg⟩ := F₀.low_zero i
    have := hin _ (Or.inr (Or.inl (mem_range_self i))) hpos
    exact ⟨hlin.congr ((hFnear _ this).mono fun y hy => hy.1), hHin _ this.le ▸ hneg⟩
  · obtain ⟨hpos, hlin, hp⟩ := F₀.high_zero j
    have := hin _ (Or.inr (Or.inr (mem_range_self j))) hpos
    exact ⟨hlin.congr ((hFnear _ this).mono fun y hy => hy.1), hHin _ this.le ▸ hp⟩
  · obtain ⟨h0, hp, hlin, hneg⟩ := hlow k
    have := hout _ (Or.inl (Or.inl (mem_range_self k))) h0
    refine ⟨h0, hp, hlin.congr ((hWnear _ this).mono fun y hy => hy.1), ?_⟩
    rw [hHout _ this.le]
    exact mul_neg_of_pos_of_neg hM hneg
  · obtain ⟨h0, hp, hlin, hpos⟩ := hhigh k
    have := hout _ (Or.inl (Or.inr (mem_range_self k))) h0
    refine ⟨h0, hp, hlin.congr ((hWnear _ this).mono fun y hy => hy.1), ?_⟩
    rw [hHout _ this.le]
    exact mul_pos hM hpos
  · rcases lt_or_ge (h₀ x) (-δ) with hd | hd
    · exact hzeros x hx hx₀.le (by rw [← hZout x hd.le]; exact h0)
    · exact absurd h0 (hZne x (abs_le.2 ⟨hd, by linarith⟩))
  · rcases lt_or_ge (h₀ x) (-δ) with hd | hd
    · have hHM : H =ᶠ[𝓝 x] fun y => M * f y := (hWnear x hd).mono fun y hy => hy.2
      rw [hrW H x hd, rateAlong, hHM.mfderiv_eq,
        show (fun y => M * f y) = M • f from rfl,
        const_smul_mfderiv ((hf x).mdifferentiableAt (by simp)) M]
      show 0 < M * rateAlong W f x
      exact mul_pos hM (hinc x hx (by linarith) (by rwa [← hZout x hd.le]))
    · rcases le_or_gt (h₀ x) δ with hle | hgt
      · exact hrate x (abs_le.2 ⟨hd, hle⟩)
      · have hHF : H =ᶠ[𝓝 x] F₀.height := (hFnear x hgt).mono fun y hy => hy.2
        rw [rateAlong, hZin x (hδ.le.trans hgt.le), hHF.mfderiv_eq]
        exact F₀.increases x (hδ.le.trans hgt.le) (by rwa [← hZin x (hδ.le.trans hgt.le)])

namespace IsGluedFlow

variable {F₀ : SideFlow o h₀ s₀} {ι : Type} {pl ph : ι → N} {Z : N → E3} {H : N → ℝ}
  (hG : IsGluedFlow F₀ h s pl ph Z H)

/-- **The glued side flow**, once no orbit joins two zeros of one index and those from index one
to index two are transverse. -/
def toSideFlow [Fintype ι]
    (hll : ∀ a b, a ≠ b →
      Disjoint (unstableIn h Z (Sum.elim F₀.low pl a)) (stableIn h Z (Sum.elim F₀.low pl b)))
    (hhh : ∀ a b, a ≠ b →
      Disjoint (unstableIn h Z (Sum.elim F₀.high ph a)) (stableIn h Z (Sum.elim F₀.high ph b)))
    (htr : ∀ a b,
      ∀ p ∈ unstableIn h Z (Sum.elim F₀.low pl a) ∩ stableIn h Z (Sum.elim F₀.high ph b),
      ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, p ∈ e.source ∧ e p = 0 ∧
        (∃ v : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) p),
          (∀ k, mfderiv (𝓡 3) (𝓡 3) e p (v k) =
            EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
          v.orientation = o.toFun p) ∧
        (∀ x ∈ e.source, 0 < h x ∧
          mfderiv (𝓡 3) (𝓡 3) e x (Z x) = EuclideanSpace.single 2 (1 : ℝ)) ∧
        ∀ x ∈ e.source, (x ∈ unstableIn h Z (Sum.elim F₀.low pl a) ↔ e x 1 = 0) ∧
          (x ∈ stableIn h Z (Sum.elim F₀.high ph b) ↔ e x 0 = 0) ∧
          (∀ k, k ≠ a → x ∉ unstableIn h Z (Sum.elim F₀.low pl k)) ∧
          (∀ k, k ≠ b → x ∉ stableIn h Z (Sum.elim F₀.high ph k))) :
    SideFlow o h s where
  field := Z
  height := H
  size := Fintype.card (Fin F₀.size ⊕ ι)
  low := Sum.elim F₀.low pl ∘ (Fintype.equivFin _).symm
  high := Sum.elim F₀.high ph ∘ (Fintype.equivFin _).symm
  contMDiff_field := hG.contMDiff_field
  contMDiff_height := hG.contMDiff_height
  injective := by
    have key : Injective (Sum.elim (Sum.elim F₀.low pl) (Sum.elim F₀.high ph)) := by
      have hl : ∀ i, 0 < h₀ (F₀.low i) := fun i => (F₀.low_zero i).1
      have hh : ∀ i, 0 < h₀ (F₀.high i) := fun i => (F₀.high_zero i).1
      have hl' : ∀ k, h₀ (pl k) < 0 := fun k => (hG.low_outside k).1
      have hh' : ∀ k, h₀ (ph k) < 0 := fun k => (hG.high_outside k).1
      intro a b hab
      rcases a with (a | a) | (a | a) <;> rcases b with (b | b) | (b | b) <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at hab
      case inl.inl.inl.inl => simpa using F₀.injective (a₁ := .inl a) (a₂ := .inl b) hab
      case inl.inl.inr.inl => simpa using F₀.injective (a₁ := .inl a) (a₂ := .inr b) hab
      case inr.inl.inl.inl => simpa using F₀.injective (a₁ := .inr a) (a₂ := .inl b) hab
      case inr.inl.inr.inl => simpa using F₀.injective (a₁ := .inr a) (a₂ := .inr b) hab
      case inl.inr.inl.inr =>
        simpa using hG.injective_outside (a₁ := .inl a) (a₂ := .inl b) hab
      case inl.inr.inr.inr =>
        simpa using hG.injective_outside (a₁ := .inl a) (a₂ := .inr b) hab
      case inr.inr.inl.inr =>
        simpa using hG.injective_outside (a₁ := .inr a) (a₂ := .inl b) hab
      case inr.inr.inr.inr =>
        simpa using hG.injective_outside (a₁ := .inr a) (a₂ := .inr b) hab
      all_goals
        have hp := congrArg h₀ hab
        first
        | linarith [hl a, hl' b] | linarith [hl a, hh' b] | linarith [hh a, hl' b]
        | linarith [hh a, hh' b] | linarith [hl' a, hl b] | linarith [hl' a, hh b]
        | linarith [hh' a, hl b] | linarith [hh' a, hh b]
    have := key.comp (Sum.map_injective.2
      ⟨(Fintype.equivFin (Fin F₀.size ⊕ ι)).symm.injective,
        (Fintype.equivFin (Fin F₀.size ⊕ ι)).symm.injective⟩)
    rwa [Sum.elim_comp_map] at this
  low_zero i := by
    rcases hi : (Fintype.equivFin (Fin F₀.size ⊕ ι)).symm i with j | k <;>
      simp only [comp_apply, hi, Sum.elim_inl, Sum.elim_inr]
    · exact ⟨hG.side _ (F₀.low_zero j).1.le, hG.low_child j⟩
    · exact (hG.low_outside k).2
  high_zero i := by
    rcases hi : (Fintype.equivFin (Fin F₀.size ⊕ ι)).symm i with j | k <;>
      simp only [comp_apply, hi, Sum.elim_inl, Sum.elim_inr]
    · exact ⟨hG.side _ (F₀.high_zero j).1.le, hG.high_child j⟩
    · exact (hG.high_outside k).2
  zeros x hx h0 := by
    rw [(Fintype.equivFin _).symm.surjective.range_comp,
      (Fintype.equivFin _).symm.surjective.range_comp, Sum.elim_range, Sum.elim_range]
    rcases lt_or_ge (h₀ x) 0 with hneg | hnn
    · rcases hG.zeros x hx hneg h0 with hm | hm
      · exact Or.inl (Or.inr hm)
      · exact Or.inr (Or.inr hm)
    · rcases F₀.zeros x hnn (hG.field_eq x hnn ▸ h0) with hm | hm
      · exact Or.inl (Or.inl hm)
      · exact Or.inr (Or.inl hm)
  increases := hG.increases
  rate_edge := hG.rate_edge
  rate_sign := hG.rate_sign
  height_edge := hG.height_edge
  no_low_low i k hik := hll _ _ ((Fintype.equivFin _).symm.injective.ne hik)
  no_high_high j k hjk := hhh _ _ ((Fintype.equivFin _).symm.injective.ne hjk)
  transverse i j p hp := by
    obtain ⟨e, he, hpe, hp0, hor, hv, hsets⟩ := htr _ _ p hp
    exact ⟨e, he, hpe, hp0, hor, hv, fun x hx => ⟨(hsets x hx).1, (hsets x hx).2.1,
      fun k hk => (hsets x hx).2.2.1 _ ((Fintype.equivFin _).symm.injective.ne hk),
      fun k hk => (hsets x hx).2.2.2 _ ((Fintype.equivFin _).symm.injective.ne hk)⟩⟩

section Orbits

variable [T2Space N] (hh₀ : Chartwise.IsCompactSide h₀) (hs₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s₀)
  {φ : ℝ → N → N} (hφ : IsFlowOf φ Z)
include hG hh₀ hφ

omit [T2Space N] in
/-- Where an orbit is out of the cut after being in it, it left at non-negative height. -/
theorem exists_exit {x : N} {a t : ℝ} (hat : a < t) (ha : 0 ≤ h₀ (φ a x)) (ht : h₀ (φ t x) < 0) :
    ∃ u ∈ Ico a t, h₀ (φ u x) = 0 ∧ 0 ≤ H (φ u x) := by
  obtain ⟨c, -, hr⟩ := F₀.rate_edge
  obtain ⟨u, hu, hu0, hd⟩ := exists_zero_deriv_nonpos
    (fun w => hφ.hasDerivAt_comp (hh₀.contMDiff.mdifferentiable (by simp)) x w) hat ha ht
  refine ⟨u, hu, hu0, not_lt.1 fun hneg => ?_⟩
  have hsn : s₀ (φ u x) < 0 := lt_of_le_of_ne
    (not_lt.1 fun hp => (not_lt.2 hneg.le) ((hG.height_cut _ hu0).1.2 hp))
    fun hz => hneg.ne ((hG.height_cut _ hu0).2.2 hz)
  have hd' : rateAlong Z h₀ (φ u x) ≤ 0 := hd
  rw [rateAlong, hG.field_eq _ hu0.ge] at hd'
  have := (hr _ hu0).2.symm.trans_le hd'
  nlinarith [mul_neg_of_pos_of_neg (hr _ hu0).1 hsn]

omit [T2Space N] in
/-- Where an orbit is out of the cut before being in it, it entered at non-positive height. -/
theorem exists_entry {x : N} {t b : ℝ} (htb : t < b) (ht : h₀ (φ t x) < 0) (hb : 0 ≤ h₀ (φ b x)) :
    ∃ u ∈ Ioc t b, h₀ (φ u x) = 0 ∧ H (φ u x) ≤ 0 := by
  obtain ⟨c, -, hr⟩ := F₀.rate_edge
  obtain ⟨v, hv, hv0, hd⟩ := exists_zero_deriv_nonpos (f := fun w => h₀ (φ (-w) x))
    (f' := fun w => -rateAlong Z h₀ (φ (-w) x))
    (fun w => ((hφ.hasDerivAt_comp (hh₀.contMDiff.mdifferentiable (by simp)) x (-w)).comp w
      (hasDerivAt_neg' w)).congr_deriv (mul_neg_one _))
    (neg_lt_neg htb) (by simpa using hb) (by simpa using ht)
  refine ⟨-v, ⟨by linarith [hv.2], by linarith [hv.1]⟩, hv0, not_lt.1 fun hpos => ?_⟩
  have hsp : 0 < s₀ (φ (-v) x) := (hG.height_cut _ hv0).1.1 hpos
  have hd' : 0 ≤ rateAlong Z h₀ (φ (-v) x) := neg_nonpos.1 hd
  rw [rateAlong, hG.field_eq _ hv0.ge] at hd'
  have := hd'.trans_eq (hr _ hv0).2
  nlinarith [mul_pos (hr _ hv0).1 hsp]

omit [T2Space N] hh₀ in
/-- Along an orbit segment in the side the height does not decrease. -/
theorem monotoneOn_height {x : N} {S : Set ℝ} (hS : Convex ℝ S)
    (hin : ∀ t ∈ S, 0 ≤ h (φ t x)) : MonotoneOn (fun t => H (φ t x)) S :=
  monotoneOn_of_hasDerivWithinAt_nonneg hS
    (fun t _ => (hφ.hasDerivAt_comp (hG.contMDiff_height.mdifferentiable (by simp)) x
      t).continuousAt.continuousWithinAt)
    (fun t _ => (hφ.hasDerivAt_comp (hG.contMDiff_height.mdifferentiable (by simp)) x
      t).hasDerivWithinAt)
    fun t ht => by
      by_cases h0 : Z (φ t x) = 0
      · show 0 ≤ rateAlong Z H (φ t x)
        simp only [rateAlong, h0]
        exact le_of_eq ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H (φ t x)).map_zero).symm
      · exact (hG.increases _ (hin t (interior_subset ht)) h0).le

/-- An orbit segment in the side does not leave the cut and come back. -/
theorem cut_nonneg_of_mem {x : N} {a b : ℝ} (hin : ∀ t ∈ Icc a b, 0 ≤ h (φ t x))
    (ha : 0 ≤ h₀ (φ a x)) (hb : 0 ≤ h₀ (φ b x)) {t : ℝ} (ht : t ∈ Icc a b) :
    0 ≤ h₀ (φ t x) := by
  by_contra! hneg
  have hat : a < t := lt_of_le_of_ne ht.1 fun e => hneg.not_ge (e ▸ ha)
  have htb : t < b := lt_of_le_of_ne ht.2 fun e => hneg.not_ge (e ▸ hb)
  obtain ⟨u, hu, hu0, hHu⟩ := hG.exists_exit hh₀ hφ hat ha hneg
  obtain ⟨v, hv, -, hHv⟩ := hG.exists_entry hh₀ hφ htb hneg hb
  have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
  have huv : u < v := hu.2.trans hv.1
  have hne : ∀ w, Z (φ w x) ≠ 0 := by
    intro w h0
    have hfix := fun r => hφ.eq_self_of_field_eq_zero hG.contMDiff_field h0 r
    have : φ t x = φ u x := by
      rw [← sub_add_cancel t w, hφ.map_add, hfix, ← sub_add_cancel u w, hφ.map_add, hfix]
    rw [this, hu0] at hneg
    exact lt_irrefl _ hneg
  have hmono : StrictMonoOn (fun w => H (φ w x)) (Icc u v) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun w _ => (hφ.hasDerivAt_comp (hG.contMDiff_height.mdifferentiable (by simp)) x
        w).continuousAt.continuousWithinAt) fun w hw => by
        rw [interior_Icc] at hw
        rw [(hφ.hasDerivAt_comp (hG.contMDiff_height.mdifferentiable (by simp)) x w).deriv]
        exact hG.increases _ (hin w (hsub (Ioo_subset_Icc_self hw))) (hne w)
  have := hmono (left_mem_Icc.2 huv.le) (right_mem_Icc.2 huv.le) huv
  linarith

include hs₀

/-- An orbit segment in the side between points of the open cut is in the open cut. -/
theorem cut_pos_of_mem {x : N} {a b : ℝ} (hin : ∀ t ∈ Icc a b, 0 ≤ h (φ t x))
    (ha : 0 < h₀ (φ a x)) (hb : 0 < h₀ (φ b x)) {t : ℝ} (ht : t ∈ Icc a b) :
    0 < h₀ (φ t x) := by
  refine lt_of_le_of_ne (hG.cut_nonneg_of_mem hh₀ hφ hin ha.le hb.le ht) fun h0 => ?_
  have hat : a < t := lt_of_le_of_ne ht.1 fun e => ha.ne (e ▸ h0)
  have htb : t < b := lt_of_le_of_ne ht.2 fun e => hb.ne (e ▸ h0)
  have hnn : ∀ᶠ u in 𝓝 t, 0 ≤ h₀ (φ u x) := by
    filter_upwards [Ioo_mem_nhds hat htb] with u hu
    exact hG.cut_nonneg_of_mem hh₀ hφ hin ha.le hb.le (Ioo_subset_Icc_self hu)
  have hmin : IsLocalMin (fun u => h₀ (φ u x)) t := hnn.mono fun u hu => h0.symm.trans_le hu
  have hz : rateAlong Z h₀ (φ t x) = 0 :=
    hmin.hasDerivAt_eq_zero (hφ.hasDerivAt_comp (hh₀.contMDiff.mdifferentiable (by simp)) x t)
  obtain ⟨c, hc, hr⟩ := F₀.rate_edge
  have hr' : ∀ y, h₀ y = 0 → 0 < c y ∧ rateAlong Z h₀ y = -(c y * s₀ y) := fun y hy =>
    ⟨(hr y hy).1, by rw [rateAlong, hG.field_eq y hy.ge]; exact (hr y hy).2⟩
  have hsq : s₀ (φ t x) = 0 := (mul_eq_zero.1 (neg_eq_zero.1
    ((hr' _ h0.symm).2.symm.trans hz))).resolve_left (hr' _ h0.symm).1.ne'
  have htouch := eventually_neg_of_touch hG.contMDiff_field hφ hh₀.contMDiff hs₀ h0.symm hsq
    (hh₀.regular _ h0.symm) hc.continuousAt hr'
    (by rw [rateAlong, hG.field_eq _ h0.le]; exact F₀.rate_sign _ h0.symm hsq)
  have hshift : ∀ᶠ u in 𝓝 (0 : ℝ), 0 ≤ h₀ (φ u (φ t x)) := by
    have ht' : Tendsto (fun u : ℝ => u + t) (𝓝 0) (𝓝 t) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).add_const t
    simpa only [hφ.map_add] using ht'.eventually hnn
  obtain ⟨u, hlt, hle⟩ := (htouch.and (hshift.filter_mono nhdsWithin_le_nhds)).exists
  linarith

/-- **The discs out of the zeros of the cut** are, in the open cut, those of its flow. -/
theorem mem_unstableIn_child {x p : N} (hp : 0 < h₀ p) :
    x ∈ unstableIn h Z p ∧ 0 < h₀ x ↔ x ∈ unstableIn h₀ F₀.field p := by
  constructor
  · rintro ⟨hx, hx0⟩
    obtain ⟨hpos, hl⟩ := (mem_unstableIn_iff hG.contMDiff_field hφ).1 hx
    obtain ⟨T, hT⟩ := eventually_atBot.1 (hl.eventually
      ((hh₀.contMDiff.continuous.tendsto p).eventually (lt_mem_nhds hp)))
    have hin : ∀ t ≤ (0 : ℝ), 0 < h₀ (φ t x) := fun t ht =>
      hG.cut_pos_of_mem hh₀ hs₀ hφ (fun w hw => (hpos w hw.2).le) (a := min t T) (b := 0)
        (hT _ (min_le_right _ _)) (by rwa [hφ.map_zero]) ⟨min_le_left _ _, ht⟩
    refine ⟨fun t => φ t x, fun t ht => ?_, hin, hφ.map_zero x, hl⟩
    refine ((hφ.isIntegralCurve x).isMIntegralCurveOn (Iic 0) t ht).congr_mfderiv ?_
    exact congrArg (fun v : E3 => (1 : ℝ →L[ℝ] ℝ).smulRight v) (hG.field_eq _ (hin t ht).le)
  · rintro ⟨γ, hγ, hpos, rfl, hl⟩
    refine ⟨⟨γ, fun t ht => (hγ t ht).congr_mfderiv ?_, fun t ht => hG.side _ (hpos t ht).le,
      rfl, hl⟩, hpos 0 self_mem_Iic⟩
    exact congrArg (fun v : E3 => (1 : ℝ →L[ℝ] ℝ).smulRight v)
      (hG.field_eq _ (hpos t ht).le).symm

/-- **The discs into the zeros of the cut** are, in the open cut, those of its flow. -/
theorem mem_stableIn_child {x p : N} (hp : 0 < h₀ p) :
    x ∈ stableIn h Z p ∧ 0 < h₀ x ↔ x ∈ stableIn h₀ F₀.field p := by
  constructor
  · rintro ⟨hx, hx0⟩
    obtain ⟨hpos, hl⟩ := (mem_stableIn_iff hG.contMDiff_field hφ).1 hx
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hl.eventually
      ((hh₀.contMDiff.continuous.tendsto p).eventually (lt_mem_nhds hp)))
    have hin : ∀ t ≥ (0 : ℝ), 0 < h₀ (φ t x) := fun t ht =>
      hG.cut_pos_of_mem hh₀ hs₀ hφ (fun w hw => (hpos w hw.1).le) (a := 0) (b := max t T)
        (by rwa [hφ.map_zero]) (hT _ (le_max_right _ _)) ⟨ht, le_max_left _ _⟩
    refine ⟨fun t => φ t x, fun t ht => ?_, hin, hφ.map_zero x, hl⟩
    refine ((hφ.isIntegralCurve x).isMIntegralCurveOn (Ici 0) t ht).congr_mfderiv ?_
    exact congrArg (fun v : E3 => (1 : ℝ →L[ℝ] ℝ).smulRight v) (hG.field_eq _ (hin t ht).le)
  · rintro ⟨γ, hγ, hpos, rfl, hl⟩
    refine ⟨⟨γ, fun t ht => (hγ t ht).congr_mfderiv ?_, fun t ht => hG.side _ (hpos t ht).le,
      rfl, hl⟩, hpos 0 self_mem_Ici⟩
    exact congrArg (fun v : E3 => (1 : ℝ →L[ℝ] ℝ).smulRight v)
      (hG.field_eq _ (hpos t ht).le).symm

/-- No orbit out of a zero of index one of the cut ends at another zero of index one. -/
theorem disjoint_low_child (i : Fin F₀.size) {b : Fin F₀.size ⊕ ι} (hb : Sum.inl i ≠ b) :
    Disjoint (unstableIn h Z (F₀.low i)) (stableIn h Z (Sum.elim F₀.low pl b)) := by
  refine disjoint_left.2 fun x hu hst => ?_
  obtain ⟨hp, hl⟩ := (mem_unstableIn_iff hG.contMDiff_field hφ).1 hu
  obtain ⟨hp', hl'⟩ := (mem_stableIn_iff hG.contMDiff_field hφ).1 hst
  have hin : ∀ t, 0 ≤ h (φ t x) := fun t =>
    (le_total t 0).elim (fun ht => (hp t ht).le) fun ht => (hp' t ht).le
  have hcont := hh₀.contMDiff.continuous
  obtain ⟨a, ha0, ha⟩ := ((eventually_lt_atBot (0 : ℝ)).and (hl.eventually
    ((hcont.tendsto _).eventually (lt_mem_nhds (F₀.low_zero i).1)))).exists
  rcases b with k | k
  · obtain ⟨b, hb0, hbp⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hl'.eventually
      ((hcont.tendsto _).eventually (lt_mem_nhds (F₀.low_zero k).1)))).exists
    have hx : 0 < h₀ x := by
      simpa [hφ.map_zero] using hG.cut_pos_of_mem hh₀ hs₀ hφ (fun t _ => hin t) ha hbp
        (t := 0) ⟨ha0.le, hb0.le⟩
    exact disjoint_left.1 (F₀.no_low_low i k fun e => hb (by rw [e]))
      ((hG.mem_unstableIn_child hh₀ hs₀ hφ (F₀.low_zero i).1).1 ⟨hu, hx⟩)
      ((hG.mem_stableIn_child hh₀ hs₀ hφ (F₀.low_zero k).1).1 ⟨hst, hx⟩)
  · obtain ⟨t, hat, ht⟩ := ((eventually_gt_atTop a).and (hl'.eventually
      ((hcont.tendsto _).eventually (gt_mem_nhds (hG.low_outside k).1)))).exists
    obtain ⟨u, -, -, hHu⟩ := hG.exists_exit hh₀ hφ hat ha.le ht
    have : H (φ u x) ≤ H (pl k) := ge_of_tendsto
      ((hG.contMDiff_height.continuous.tendsto _).comp hl') ((eventually_ge_atTop u).mono
        fun w hw => hG.monotoneOn_height hφ convex_univ (fun r _ => hin r) trivial trivial hw)
    linarith [(hG.low_outside k).2.2.2]

/-- No orbit into a zero of index two of the cut comes from another zero of index two. -/
theorem disjoint_high_child (j : Fin F₀.size) {a : Fin F₀.size ⊕ ι} (ha : a ≠ Sum.inl j) :
    Disjoint (unstableIn h Z (Sum.elim F₀.high ph a)) (stableIn h Z (F₀.high j)) := by
  refine disjoint_left.2 fun x hu hst => ?_
  obtain ⟨hp, hl⟩ := (mem_unstableIn_iff hG.contMDiff_field hφ).1 hu
  obtain ⟨hp', hl'⟩ := (mem_stableIn_iff hG.contMDiff_field hφ).1 hst
  have hin : ∀ t, 0 ≤ h (φ t x) := fun t =>
    (le_total t 0).elim (fun ht => (hp t ht).le) fun ht => (hp' t ht).le
  have hcont := hh₀.contMDiff.continuous
  obtain ⟨b, hb0, hb⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hl'.eventually
    ((hcont.tendsto _).eventually (lt_mem_nhds (F₀.high_zero j).1)))).exists
  rcases a with k | k
  · obtain ⟨a, ha0, hap⟩ := ((eventually_lt_atBot (0 : ℝ)).and (hl.eventually
      ((hcont.tendsto _).eventually (lt_mem_nhds (F₀.high_zero k).1)))).exists
    have hx : 0 < h₀ x := by
      simpa [hφ.map_zero] using hG.cut_pos_of_mem hh₀ hs₀ hφ (fun t _ => hin t) hap hb
        (t := 0) ⟨ha0.le, hb0.le⟩
    exact disjoint_left.1 (F₀.no_high_high k j fun e => ha (by rw [e]))
      ((hG.mem_unstableIn_child hh₀ hs₀ hφ (F₀.high_zero k).1).1 ⟨hu, hx⟩)
      ((hG.mem_stableIn_child hh₀ hs₀ hφ (F₀.high_zero j).1).1 ⟨hst, hx⟩)
  · obtain ⟨t, htb, ht⟩ := ((eventually_lt_atBot b).and (hl.eventually
      ((hcont.tendsto _).eventually (gt_mem_nhds (hG.high_outside k).1)))).exists
    obtain ⟨u, -, -, hHu⟩ := hG.exists_entry hh₀ hφ htb ht hb.le
    have : H (ph k) ≤ H (φ u x) := le_of_tendsto
      ((hG.contMDiff_height.continuous.tendsto _).comp hl) ((eventually_le_atBot u).mono
        fun w hw => hG.monotoneOn_height hφ convex_univ (fun r _ => hin r) trivial trivial hw)
    linarith [(hG.high_outside k).2.2.2]

end Orbits

end IsGluedFlow

end Canon.Sutured

end
