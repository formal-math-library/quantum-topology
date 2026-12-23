import Canon.Lemmas.BordismPresentation.StringNet.Normal.DualMargin
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Reading
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Square

/-!
# A dual graph in the bands

In a band of small height along a positive dart a dual graph is one strand with one bend, from
the top down to the bottom.

## Main results

* `BordismPresentation.StringNets.sideCone_notMem_shrunk`: low points of a cone are near the rim.
* `BordismPresentation.StringNets.eventually_isBandValue`: the reading of a band.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- A low point of a cone is near the rim. -/
theorem sideCone_notMem_shrunk {d : D} {z : ℂ} (hz : z ∈ coneTriangle) {η : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hle : z.im ≤ η) :
    sideCone base d z ∉ AffineMap.homothety squareCentre (1 - 2 * η) '' openUnitSquare := by
  rw [mem_shrunk_iff hη]
  obtain ⟨⟨⟨p1, p2⟩, p3, p4⟩, hpo⟩ := rim_mem (Ico_subset_Icc_self
    (cone_time_mem (sideStart_mem (base := base) d).1 (sideStart_mem (base := base) d).2.1
      (sideStart_mem (base := base) d).2.2 hz).2)
  rw [sideCone, rimCone]
  rintro ⟨⟨a, b⟩, c, e⟩
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.sub_re,
    Complex.sub_im, smul_eq_mul, squareCentre] at a b c e
  refine hpo ⟨⟨p1.lt_of_ne fun h => ?_, p2.lt_of_ne fun h => ?_⟩,
    p3.lt_of_ne fun h => ?_, p4.lt_of_ne fun h => ?_⟩
  · rw [← h] at a; nlinarith
  · rw [h] at b; nlinarith
  · rw [← h] at c; nlinarith
  · rw [h] at e; nlinarith

/-- Below the interval the kite of an edge is the cone in the polygon on the right. -/
theorem edgeKite_eq_sideCone_flip (Δ : CellDecomposition σ M base) (d : D) {z : ℂ}
    (hz : z ∈ edgeRhombus) (h : z.im ≤ 0) :
    edgeKite Δ d z = Δ.cell (M.face (M.flip d)) (sideCone base (M.flip d) (1 - z)) := by
  rw [edgeKite, edgeMap_of_im_nonpos Δ (get_sideIndex d) (get_sideIndex (M.flip d)) hz h, sideCone,
    sideStart, sideDuration, ← add_div, show similarity (-1) 1 z = 1 - z by simp; ring]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [T2Space S] {U : Set S} {Δ : CellDecomposition σ M base}
  {o : _root_.StringNet.Orientation M} {G : ColouredGraph C σ U} {vf : F ≃ Fin G.numVertices}
  {ve : E ≃ Fin G.numEdges} {place time len : D → ℝ} {dir : D → ℂ}

/-- **In a low band along a positive dart a dual graph is one strand.** -/
theorem eventually_isBandValue
    (H : IsExitFamily Δ o G.toGraphData vf ve place time len dir) {d : D} (hd : o.1 d = true) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), IsBandValue G.toGraphData (bandDisc Δ η d)
      [(G.colour (ve (M.edge d)), false)] [(G.colour (ve (M.edge d)), true)]
      (turnOn (G.colour (ve (M.edge d)), true)) := by
  obtain ⟨η₀, hη₀, l, H, hmargin⟩ := exists_margin H
  have h1 := H.exit d
  have h2 := H.exit (M.flip d)
  obtain ⟨hτ', hp', hgerm⟩ := H.flip d
  set i := ve (M.edge d) with hi
  set p := place d with hp
  set τ := time d with hτ
  set v := dir d with hv
  set v' := dir (M.flip d) with hv'
  have hv0 := h1.im_pos
  have hv0' := h2.im_pos
  have hright : ∀ x ∈ Icc (0 : ℝ) (l (M.flip d)), (p : ℂ) - x • v' ∈ edgeRhombus ∧
      G.edge i (τ + x) = edgeKite Δ d ((p : ℂ) - x • v') := by
    intro x hx
    have ht := h2.mem_triangle x hx
    rw [hp'] at ht
    have him : ((p : ℂ) - x • v').im ≤ 0 := by simpa using mul_nonneg hx.1 hv0'.le
    have hrh : (p : ℂ) - x • v' ∈ edgeRhombus := by
      obtain ⟨a, b, c⟩ := ht
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zero_add,
        Complex.smul_re, Complex.smul_im, smul_eq_mul] at a b c
      refine ⟨?_, ?_⟩ <;>
        simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.smul_re, Complex.smul_im, smul_eq_mul, zero_sub, abs_neg, abs_of_nonneg a] <;>
        linarith
    refine ⟨hrh, ?_⟩
    have hg := h2.germ_eq x hx
    rw [hgerm, hτ', hd, hp',
      show (((1 - p : ℝ) : ℂ)) + x • v' = 1 - ((p : ℂ) - x • v') by push_cast; ring] at hg
    rw [edgeKite_eq_sideCone_flip Δ d hrh him, ← hg]
    simp [GraphData.germ]
    congr 1
    ring
  have hleft : ∀ x ∈ Icc (0 : ℝ) (l d), (p : ℂ) + x • v ∈ edgeRhombus ∧
      G.edge i (τ - x) = edgeKite Δ d ((p : ℂ) + x • v) := by
    intro x hx
    obtain ⟨a, b, c⟩ := h1.mem_triangle x hx
    refine ⟨⟨by rwa [abs_of_nonneg a], by rwa [abs_of_nonneg a]⟩, ?_⟩
    rw [edgeKite_eq_sideCone Δ d a, ← h1.germ_eq x hx, hd]
    rfl
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < η₀ ∧ η / v.im < l d ∧ η / v'.im < l (M.flip d) ∧
      p ∈ Ioo (2 * η) (1 - 2 * η) ∧ p + η / v.im * v.re ∈ Ioo (2 * η) (1 - 2 * η) ∧
      p - η / v'.im * v'.re ∈ Ioo (2 * η) (1 - 2 * η) := by
    have key : ∀ f : ℝ → ℝ, Continuous f → f 0 < 0 → ∀ᶠ η in 𝓝[>] (0 : ℝ), f η < 0 :=
      fun f hf h0 => nhdsWithin_le_nhds (hf.continuousAt.eventually_lt continuousAt_const h0)
    filter_upwards [key (fun η => η - η₀) (by fun_prop) (by simpa using hη₀.1),
      key (fun η => η / v.im - l d) (by fun_prop) (by simpa using h1.pos),
      key (fun η => η / v'.im - l (M.flip d)) (by fun_prop) (by simpa using h2.pos),
      key (fun η => 2 * η - p) (by fun_prop) (by simpa using h1.place_mem.1),
      key (fun η => p - (1 - 2 * η)) (by fun_prop) (by simpa using h1.place_mem.2),
      key (fun η => 2 * η - (p + η / v.im * v.re)) (by fun_prop) (by simpa using h1.place_mem.1),
      key (fun η => p + η / v.im * v.re - (1 - 2 * η)) (by fun_prop)
        (by simpa using h1.place_mem.2),
      key (fun η => 2 * η - (p - η / v'.im * v'.re)) (by fun_prop) (by simpa using h1.place_mem.1),
      key (fun η => p - η / v'.im * v'.re - (1 - 2 * η)) (by fun_prop)
        (by simpa using h1.place_mem.2)] with η a b c e f g g' k k'
    exact ⟨by linarith, by linarith, by linarith, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  filter_upwards [hsmall, self_mem_nhdsWithin] with η ⟨hηη, hsl, hsr, hpm, hpt, hpb⟩ (hη : 0 < η)
  have hη4 : η ∈ Ioo (0 : ℝ) (1 / 4) := ⟨hη, hηη.trans hη₀.2⟩
  have h4 : 0 < 1 - 4 * η := by linarith [hη4.2]
  set sl := η / v.im with hsl'
  set sr := η / v'.im with hsr'
  have hsl0 : 0 < sl := div_pos hη hv0
  have hsr0 : 0 < sr := div_pos hη hv0'
  -- the three points
  set m : ℂ := ⟨(p - 2 * η) / (1 - 4 * η), 1 / 2⟩ with hm
  have h4' : (1 - 4 * η) ≠ 0 := h4.ne'
  set a : ℂ := ⟨(p + sl * v.re - 2 * η) / (1 - 4 * η), 1⟩ with ha
  set b : ℂ := ⟨(p - sr * v'.re - 2 * η) / (1 - 4 * η), 0⟩ with hb
  have hin : ∀ x : ℝ, x ∈ Ioo (2 * η) (1 - 2 * η) →
      (x - 2 * η) / (1 - 4 * η) ∈ Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨div_pos (by linarith [hx.1]) h4, (div_lt_one h4).2 (by linarith [hx.2])⟩
  have hmi : m ∈ interior unitSquare := by
    rw [interior_unitSquare]
    exact ⟨hin p hpm, by norm_num [hm]⟩
  have hfr : ∀ {x y : ℝ}, x ∈ Ioo (0 : ℝ) 1 → y = 0 ∨ y = 1 →
      (⟨x, y⟩ : ℂ) ∈ frontier unitSquare := by
    intro x y hx hy
    refine ⟨subset_closure ⟨Ioo_subset_Icc_self hx, ?_⟩, ?_⟩
    · rcases hy with rfl | rfl <;> constructor <;> norm_num
    · rw [interior_unitSquare]
      rintro ⟨-, c, e⟩
      rcases hy with rfl | rfl <;> simp at c e
  have haf : a ∈ frontier unitSquare := hfr (hin _ hpt) (.inr rfl)
  have hbf : b ∈ frontier unitSquare := hfr (hin _ hpb) (.inl rfl)
  have hconv : ∀ r x y : ℝ, 2 * η + (1 - 4 * η) *
      ((1 - r) * ((x - 2 * η) / (1 - 4 * η)) + r * ((y - 2 * η) / (1 - 4 * η))) =
        (1 - r) * x + r * y := fun r x y => by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    linear_combination ((1 - r) * (x - 2 * η) + r * (y - 2 * η)) * mul_inv_cancel₀ h4'
  have htop : ∀ r : ℝ, bandAffine η (((1 - r : ℝ) : ℂ) * a + (r : ℂ) * m) =
      (p : ℂ) + ((1 - r) * sl) • v := fun r => by
    rw [bandAffine_apply]
    apply Complex.ext <;> simp only [hm, ha, hsl', Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero, zero_add, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    · rw [hconv]; ring
    · field_simp; ring
  have hbot : ∀ r : ℝ, bandAffine η (((1 - r : ℝ) : ℂ) * m + (r : ℂ) * b) =
      (p : ℂ) - (r * sr) • v' := fun r => by
    rw [bandAffine_apply]
    apply Complex.ext <;> simp only [hm, hb, hsr', Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, zero_sub, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    · rw [hconv]; ring
    · field_simp; ring
  have hAinj : Injective (bandAffine η) := (AffineMap.linear_injective_iff _).1
    (LinearMap.equivOfDetNeZero _ (det_bandAffine_pos hη4).ne').injective
  -- the graph in the band
  have hcover : ∀ z ∈ unitSquare, bandDisc Δ η d z ∈ G.support →
      z ∈ segment ℝ a m ∪ segment ℝ m b ∧
        ∃ x ∈ Ioo (0 : ℝ) 1, G.edge i x = bandDisc Δ η d z := by
    intro z hz hzs
    have hw := bandAffine_mem hη4 hz
    set w := bandAffine η z with hwdef
    have hwim : |w.im| ≤ η := by
      rw [hwdef, bandAffine_apply]
      simp only [abs_mul, abs_of_pos hη]
      exact mul_le_of_le_one_right hη.le (abs_le.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩)
    have hη0' : η ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hη, by linarith [hη4.2]⟩
    have hτI : τ ∈ Ioo (0 : ℝ) 1 := ⟨h1.pos.trans_le h1.le_time, h1.time_lt⟩
    rcases le_total 0 w.im with h0 | h0
    · have htri := mem_coneTriangle hw h0
      have hs : Δ.cell (M.face d) (sideCone base d w) ∈ G.support := by
        rw [← edgeKite_eq_sideCone Δ d h0]; exact hzs
      rcases hmargin _ _ (rimCone_mem squareCentre_mem (sideStart_mem d).1 (sideStart_mem d).2.1
        (sideStart_mem d).2.2 htri).1 hs with hin' | ⟨d', hf, x, hx, he⟩
      · exact absurd hin' (sideCone_notMem_shrunk htri ⟨hη₀.1, by linarith [hη₀.2]⟩
          (by rw [abs_of_nonneg h0] at hwim; linarith))
      obtain ⟨rfl, hwe⟩ := eq_of_sideCone_eq hf.symm htri ((H.exit d').mem_triangle x hx) he
      have hxsl : x ≤ sl := by
        rw [hsl', le_div_iff₀ hv0]
        have : w.im = x * v.im := by rw [hwe]; simp [hv]
        linarith [abs_of_nonneg h0]
      refine ⟨.inl (mem_segment_iff_exists.2 ⟨1 - x / sl,
        ⟨by linarith [(div_le_one hsl0).2 hxsl], by linarith [div_nonneg hx.1 hsl0.le]⟩, ?_⟩),
        τ - x, ⟨?_, by linarith [hτI.2, hx.1]⟩, ?_⟩
      · refine hAinj ((htop _).trans ?_)
        rw [← hwdef, hwe, sub_sub_cancel, div_mul_cancel₀ _ hsl0.ne']
      · linarith [h1.le_time, hsl, hxsl]
      · rw [(hleft x hx).2, ← hwe]
        rfl
    · have htri : 1 - w ∈ coneTriangle := by
        obtain ⟨a', b'⟩ := hw
        rw [abs_of_nonpos h0] at a' b'
        exact ⟨by simpa using h0, by simp; linarith, by simp; linarith⟩
      have hs : Δ.cell (M.face (M.flip d)) (sideCone base (M.flip d) (1 - w)) ∈ G.support := by
        rw [← edgeKite_eq_sideCone_flip Δ d hw h0]; exact hzs
      rcases hmargin _ _ (rimCone_mem squareCentre_mem (sideStart_mem _).1 (sideStart_mem _).2.1
        (sideStart_mem _).2.2 htri).1 hs with hin' | ⟨d', hf, x, hx, he⟩
      · exact absurd hin' (sideCone_notMem_shrunk htri ⟨hη₀.1, by linarith [hη₀.2]⟩
          (by rw [abs_of_nonpos h0] at hwim; simp; linarith))
      obtain ⟨rfl, hwe⟩ := eq_of_sideCone_eq hf.symm htri ((H.exit d').mem_triangle x hx) he
      rw [hp'] at hwe
      have hwe' : w = (p : ℂ) - x • v' := by
        push_cast at hwe
        linear_combination -hwe
      have hxsr : x ≤ sr := by
        rw [hsr', le_div_iff₀ hv0']
        have : w.im = -(x * v'.im) := by rw [hwe']; simp
        linarith [abs_of_nonpos h0]
      refine ⟨.inr (mem_segment_iff_exists.2 ⟨x / sr, ⟨div_nonneg hx.1 hsr0.le,
        (div_le_one hsr0).2 hxsr⟩, ?_⟩), τ + x, ⟨by linarith [hτI.1, hx.1], ?_⟩, ?_⟩
      · refine hAinj ((hbot _).trans ?_)
        rw [← hwdef, hwe', div_mul_cancel₀ _ hsr0.ne']
      · have h3 := h2.le_time
        rw [hτ'] at h3
        linarith
      · rw [(hright x hx).2, ← hwe']
        rfl
  have hφI : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) * sl ∈ Icc (0 : ℝ) (l d) := fun r hr =>
    ⟨mul_nonneg (sub_nonneg.2 hr.2) hsl0.le, (mul_le_of_le_one_left hsl0.le
      (by linarith [hr.1])).trans hsl.le⟩
  have hχI : ∀ r ∈ Icc (0 : ℝ) 1, r * sr ∈ Icc (0 : ℝ) (l (M.flip d)) := fun r hr =>
    ⟨mul_nonneg hr.1 hsr0.le, (mul_le_of_le_one_left hsr0.le hr.2).trans hsr.le⟩
  have hl1 : τ + l (M.flip d) ≤ 1 := by have := h2.le_time; rw [hτ'] at this; linarith
  refine ⟨[⟨b, (G.colour i, true)⟩], [⟨a, (G.colour i, false)⟩], ?_, by simp [hb], by simp [ha],
    rfl, rfl, ?_⟩
  · refine List.pairwise_cons.2 ⟨fun x hx => ?_, List.pairwise_singleton _ _⟩
    replace hx := List.mem_singleton.1 hx
    subst hx
    exact (atTime_bottom rfl (Ioo_subset_Ico_self (hin _ hpb))).rimBefore
      (atTime_top rfl (Ioo_subset_Ico_self (hin _ hpt)))
      (by linarith [(hin _ hpb).2, (hin _ hpt).2] :
        ((p - sr * v'.re - 2 * η) / (1 - 4 * η)) / 4 <
          (3 - (p + sl * v.re - 2 * η) / (1 - 4 * η)) / 4)
  have hval := HasValue.strand (G := G.toGraphData) (h := bandDisc Δ η d) (Q := unitSquare) i a m b
    (fun r => τ - (1 - r) * sl) (fun r => τ + r * sr) hmi haf hbf (by simp)
    (fun x _ y _ hxy => by nlinarith) (by fun_prop)
    (fun r hr => ⟨by linarith [h1.le_time, (hφI r hr).2],
      by linarith [h1.time_lt, (hφI r hr).1]⟩)
    (fun x _ y _ hxy => by nlinarith) (by fun_prop)
    (fun r hr => ⟨by linarith [h1.pos, h1.le_time, (hχI r hr).1], by linarith [(hχI r hr).2]⟩)
    (fun r hr => ⟨(hleft _ (hφI r hr)).2.trans (congrArg (edgeKite Δ d) (htop r)).symm,
      (hright _ (hχI r hr)).2.trans (congrArg (edgeKite Δ d) (hbot r)).symm⟩)
    (by rintro _ ⟨hy, z, hz, rfl⟩; exact mem_image_of_mem _ (hcover z hz hy).1)
    (disjoint_left.2 fun y ⟨w, hw⟩ ⟨z, hz, hzy⟩ => by
      obtain ⟨-, x, hx, hxe⟩ := hcover z hz (by rw [hzy]; exact .inl ⟨w, hw⟩)
      exact (G.edge_mem i x hx).2 ⟨w, by rw [hw, hxe, hzy]⟩)
  convert hval using 2
  · rfl
  · exact CategoryTheory.Category.comp_id (turnOn (C := C) (G.colour i, true))

end BordismPresentation.StringNets
