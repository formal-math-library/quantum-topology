/-
Half planes and an octagon of the squeezed torus for the auxiliary quadruple.
-/
import Canon.Lemmas.FloerAnalysis.HS.IndicatorValues
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxQuadruple

/-!
# The auxiliary quadruple in coordinates

In a band the four families are four waves, in the squeezed coordinates of the torus four lines
and their translates.  An octagon in the square about the origin maps injectively and meets each
of the lines in one segment.  A function that is constant on connected sets off the families and
zero off the inner part is zero at the points of the hexagon next to the outside.

## Main definitions

* `FloerAnalysis.Surgery.auxGraphs`: the four waves.
* `FloerAnalysis.Surgery.auxAlong`, `auxAcross`, `auxOffset`: the coefficients of the four lines.
* `FloerAnalysis.Surgery.octagon`: the octagon.

## Main results

* `FloerAnalysis.Surgery.isSideIndicator_halfPlane`: half planes in injective coordinates.
* `FloerAnalysis.Surgery.TriangleFrame.squeezedTorus_mem_auxFamilies_iff`: the four lines.
* `FloerAnalysis.Surgery.TriangleFrame.auxHexagon_eq_zero`: next to the outside.
-/

open Set Filter Topology Function Manifold Manifold3 FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery

/-- **A half plane is a side of its line** in open injective coordinates. -/
theorem isSideIndicator_halfPlane {S : Type*} [TopologicalSpace S] {P : ℝ × ℝ → S}
    {A : Set (ℝ × ℝ)} (hA : IsOpen A) (hinj : InjOn P A)
    (hopen : ∀ U, IsOpen U → U ⊆ A → IsOpen (P '' U)) (hcont : ∀ x ∈ A, ContinuousAt P x)
    {C : Set S} {α β a : ℝ} {e : ℝ × ℝ} (he : α * e.1 + β * e.2 = 1)
    (hC : ∀ x ∈ A, P x ∈ C ↔ α * x.1 + β * x.2 = a) :
    IsSideIndicator (P '' A) C ((P '' {x ∈ A | α * x.1 + β * x.2 < a}).indicator 1) := by
  set ℓ : ℝ × ℝ → ℝ := fun x => α * x.1 + β * x.2 with hℓ
  have hℓc : Continuous ℓ := by fun_prop
  set g := (P '' {x ∈ A | ℓ x < a}).indicator (1 : S → ℤ) with hg
  have happ : ∀ x ∈ A, g (P x) = if ℓ x < a then 1 else 0 := fun x hx => by
    by_cases h : ℓ x < a
    · rw [hg, indicator_of_mem (mem_image_of_mem P (show x ∈ {x ∈ A | ℓ x < a} from ⟨hx, h⟩)),
        if_pos h, Pi.one_apply]
    · rw [hg, indicator_of_notMem, if_neg h]
      rintro ⟨y, ⟨hy, hy'⟩, e'⟩
      exact h (hinj hy hx e' ▸ hy')
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, hxC⟩
    have hne : ℓ x ≠ a := fun h => hxC ((hC x hx).2 h)
    have hev : ∀ᶠ y in 𝓝 x, y ∈ A ∧ (ℓ y < a ↔ ℓ x < a) := by
      refine (hA.eventually_mem hx).and ?_
      rcases hne.lt_or_gt with h | h
      · exact ((isOpen_lt hℓc continuous_const).eventually_mem h).mono fun y hy => iff_of_true hy h
      · exact ((isOpen_lt continuous_const hℓc).eventually_mem h).mono fun y hy =>
          iff_of_false (lt_asymm hy) (lt_asymm h)
    obtain ⟨W, hW, hWo, hxW⟩ := _root_.eventually_nhds_iff.1 hev
    refine (continuousWithinAt_const (b := g (P x))).congr_of_eventuallyEq ?_ rfl
    filter_upwards [nhdsWithin_le_nhds
      ((hopen W hWo fun y hy => (hW y hy).1).mem_nhds (mem_image_of_mem P hxW))]
    rintro _ ⟨y, hy, rfl⟩
    rw [happ y (hW y hy).1, happ x hx, if_congr (hW y hy).2 rfl rfl]
  · rintro _ ⟨⟨x, hx, rfl⟩, -⟩
    rw [happ x hx]
    split_ifs <;> simp
  all_goals
    rintro _ ⟨hxC, ⟨x, hx, rfl⟩⟩
    have hℓx : ℓ x = a := (hC x hx).1 hxC
    have hmove : ∀ s : ℝ, ℓ (x.1 + s * e.1, x.2 + s * e.2) = a + s := fun s => by
      simp only [hℓ] at hℓx ⊢
      linear_combination hℓx + s * he
    have hc : ContinuousAt (fun s : ℝ => (x.1 + s * e.1, x.2 + s * e.2)) 0 := by fun_prop
    have hlim : Tendsto (fun s : ℝ => (x.1 + s * e.1, x.2 + s * e.2)) (𝓝 0) (𝓝 x) := by
      simpa [ContinuousAt] using hc
    have ht : Tendsto (fun s : ℝ => P (x.1 + s * e.1, x.2 + s * e.2)) (𝓝 0) (𝓝 (P x)) :=
      (hcont x hx).tendsto.comp hlim
    have hev : ∀ᶠ s : ℝ in 𝓝 0, (x.1 + s * e.1, x.2 + s * e.2) ∈ A :=
      hlim.eventually (hA.mem_nhds hx)
    have hmem : ∀ s : ℝ, s ≠ 0 → (x.1 + s * e.1, x.2 + s * e.2) ∈ A →
        P (x.1 + s * e.1, x.2 + s * e.2) ∈ P '' A \ C := fun s hs h =>
      ⟨mem_image_of_mem P h, fun h' => hs (by have := (hC _ h).1 h'; linarith [hmove s])⟩
  · refine mem_closure_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Iio 0))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with s hs h
    exact ⟨hmem s (ne_of_lt hs) h, by
      rw [happ _ h, if_pos (by rw [hmove]; exact add_lt_of_le_of_neg le_rfl (show s < 0 from hs))]⟩
  · refine mem_closure_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with s hs h
    exact ⟨hmem s (ne_of_gt hs) h, by
      rw [happ _ h, if_neg (by rw [hmove]; exact
          (le_add_of_nonneg_right (show (0 : ℝ) < s from hs).le).not_gt)]⟩

/-- The graphs of the four families in a band. -/
def auxGraphs (ε : ℝ) : Fin 4 → ℝ → ℝ :=
  ![fun s => -(ε * Real.cos s), fun _ => 0, fun s => ε * Real.sin s,
    fun s => 2 * ε * Real.sin (s - π / 3)]

/-- Half a turn on the graphs change sign. -/
theorem auxGraphs_add_pi (ε θ : ℝ) (c : Fin 4) : auxGraphs ε c (θ + π) = -auxGraphs ε c θ := by
  fin_cases c <;> simp only [auxGraphs, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · rw [Real.cos_add_pi]; ring
  · simp
  · rw [Real.sin_add_pi]; ring
  · rw [show θ + π - π / 3 = θ - π / 3 + π by ring, Real.sin_add_pi]; ring

/-- On the fibre at `2 π / 3` the four graphs are apart. -/
theorem auxGraphs_injective {ε : ℝ} (hε : 0 < ε) :
    Injective fun c => auxGraphs ε c (2 * π / 3) := by
  have h1 : Real.cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have h2 : Real.sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have h3 : Real.sin (2 * π / 3 - π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 - π / 3 = π / 3 by ring, Real.sin_pi_div_three]
  have hq : (1 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlt : ε * 1 < ε * √3 := mul_lt_mul_of_pos_left hq hε
  intro c c' e
  fin_cases c <;> fin_cases c' <;> first
    | rfl
    | (exfalso
       simp only [auxGraphs, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val, h1, h2, h3] at e
       nlinarith)

/-- The first coefficient of the four lines of the torus. -/
def auxAlong : Fin 4 → ℝ :=
  ![1, 1, 1, 0]

/-- The second coefficient of the four lines of the torus. -/
def auxAcross : Fin 4 → ℝ :=
  ![-1, 0, 1, 1]

/-- The constants of the four lines of the torus. -/
def auxOffset : Fin 4 → ℝ :=
  ![7 / 20, 0, 3 / 10, 0]

/-- The octagon about the origin. -/
def octagon : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ x.2 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧
    x.1 + x.2 ∈ Ioo (-(16 / 25) : ℝ) (16 / 25) ∧ x.1 - x.2 ∈ Ioo (-(16 / 25) : ℝ) (16 / 25)}

/-- The octagon is open. -/
theorem isOpen_octagon : IsOpen octagon :=
  (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_Ioo.preimage continuous_snd).inter
      ((isOpen_Ioo.preimage (continuous_fst.add continuous_snd)).inter
        (isOpen_Ioo.preimage (continuous_fst.sub continuous_snd))))

/-- The octagon is convex. -/
theorem convex_octagon : Convex ℝ octagon :=
  ((convex_Ioo _ _).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter
    (((convex_Ioo _ _).linear_preimage (LinearMap.snd ℝ ℝ ℝ)).inter
      (((convex_Ioo _ _).linear_preimage (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)).inter
        ((convex_Ioo _ _).linear_preimage (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ))))

/-- The octagon is in the bands of the model. -/
theorem octagon_subset_bands : octagon ⊆ TorusModel.bands (1 / 8) := by
  rintro x ⟨-, -, ⟨c0, c1⟩, d0, d1⟩
  by_contra hn
  simp only [TorusModel.bands, mem_union, mem_ofPred_eq, not_or, not_exists, not_lt] at hn
  have h1 := hn.1 0
  have h2 := hn.2 0
  push_cast at h1 h2
  rw [sub_zero] at h1 h2
  cases abs_cases x.1 <;> cases abs_cases x.2 <;> linarith

/-- A number less than one from `d` is `d` plus an integer only if it is `d`. -/
theorem exists_eq_add_intCast_iff {a d : ℝ} (h : |a - d| < 1) :
    (∃ m : ℤ, a = d + m) ↔ a = d := by
  refine ⟨?_, fun e => ⟨0, by simpa using e⟩⟩
  rintro ⟨m, rfl⟩
  rw [add_sub_cancel_left, ← Int.cast_abs] at h
  have hm : |m| < 1 := by exact_mod_cast h
  simp [Int.abs_lt_one_iff.1 hm]

/-- The graphs of the four families are thin. -/
theorem abs_auxGraphs_lt {ε : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) (c : Fin 4) (θ : ℝ) :
    |auxGraphs ε c θ| < 1 / 2 := by
  fin_cases c <;> simp only [auxGraphs, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_neg, abs_mul, abs_zero,
    abs_of_pos hε, abs_two]
  · nlinarith [Real.abs_cos_le_one θ]
  · norm_num
  · nlinarith [Real.abs_sin_le_one θ]
  · nlinarith [Real.abs_sin_le_one (θ - π / 3)]

/-- The graphs of the four families repeat. -/
theorem periodic_auxGraphs (ε : ℝ) (c : Fin 4) : Periodic (auxGraphs ε c) (2 * π) := fun θ => by
  rw [show θ + 2 * π = θ + π + π by ring, auxGraphs_add_pi, auxGraphs_add_pi, neg_neg]

namespace TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)
  {ε : ℝ}

/-- The bands' circles of the auxiliary quadruple are the graphs. -/
theorem range_auxFamilies_castSucc (hε : 0 < ε) (hε' : ε ≤ 1) (a : Fin 4) (i : Fin t) :
    range (F.auxFamilies hε hε' a i.castSucc) =
      range fun θ => F.band i (θ, auxGraphs ε a θ) := by
  rw [← F.range_band_graph i (periodic_auxGraphs ε a)]
  fin_cases a <;> simp [auxFamilies, auxGraphs, auxSystem, meridianSystem, middleSystem,
    longitudeSystem, Pi.zero_def]

/-- The last circle of each of the four families is in the cross. -/
theorem range_auxFamilies_last_subset (hε : 0 < ε) (hε' : ε ≤ 1) (hr : ε ≤ F.radius) (a : Fin 4) :
    range (F.auxFamilies hε hε' a (Fin.last t)) ⊆ F.torus '' cross F.radius := by
  obtain ⟨hβ, hδ, hγ⟩ := F.range_torus_subset hε hε' hr
  fin_cases a
  · simp only [auxFamilies, Fin.zero_eta, Matrix.cons_val_zero, auxSystem, Fin.snoc_last]
    rw [F.range_longitude_graph (exists_auxHeight_add_one hε hε' _)]
    exact F.range_auxTorus_subset hε hε' ((mul_le_of_le_one_left hε.le (by norm_num)).trans hr)
  · simp only [auxFamilies, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, meridianSystem,
      Fin.snoc_last]
    rwa [F.range_meridian]
  · simp only [auxFamilies, Fin.reduceFinMk, Matrix.cons_val, middleSystem, Fin.snoc_last]
    rw [F.range_longitude_graph fun u => ⟨-1, by
      have := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε hε'
        (3 / 10) u 1
      push_cast at this ⊢
      linarith⟩]
    exact hγ
  · simp only [auxFamilies, Fin.reduceFinMk, Matrix.cons_val, longitudeSystem, Fin.snoc_last]
    rwa [F.range_longitude]

/-- **The four lines.**  In the squeezed coordinates a point of the cross is on one of the four
families when it is on its line or a translate of it. -/
theorem squeezedTorus_mem_auxFamilies_iff (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2)
    (hr : ε ≤ F.radius) {x : ℝ × ℝ} (hx : squeezePair ε x ∈ cross F.radius) (c : Fin 4) :
    F.squeezedTorus ε x ∈ circleSet (F.auxFamilies hε hε' c) ↔
      ∃ m : ℤ, auxAlong c * x.1 + auxAcross c * x.2 = auxOffset c + m := by
  fin_cases c <;> simp only [auxFamilies, auxAlong, auxAcross, auxOffset, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · rw [F.squeezedTorus_mem_auxSystem_iff hε (hε2.trans_le (by norm_num)) hr hx]
    simp [← sub_eq_add_neg]
  · rw [F.squeezedTorus_mem_meridianSystem_iff hε hε' hx]
    simp
  · rw [F.squeezedTorus_mem_middleSystem_iff hε hε' hr hx]
    simp
  · rw [F.squeezedTorus_mem_longitudeSystem_iff hε hε2 hx]
    simp

/-- Points off the four lines and their translates are off the families. -/
theorem squeezedTorus_notMem_auxFamilies (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2)
    (hr : ε ≤ F.radius) {u v : ℝ} (hx : squeezePair ε (u, v) ∈ cross F.radius)
    (h₀ : u - v ∈ Ioo (-(13 / 20) : ℝ) (27 / 20) ∧ u - v ≠ 7 / 20) (hu : u ∈ Ioo (0 : ℝ) 1)
    (h₂ : u + v ∈ Ioo (-(7 / 10) : ℝ) (13 / 10) ∧ u + v ≠ 3 / 10) (hv : v ∈ Ioo (0 : ℝ) 1) :
    F.squeezedTorus ε (u, v) ∉ ⋃ a, circleSet (F.auxFamilies hε hε' a) := by
  intro hm
  obtain ⟨a, ha⟩ := mem_iUnion.1 hm
  have h := (F.squeezedTorus_mem_auxFamilies_iff hε hε' hε2 hr hx a).1 ha
  obtain ⟨⟨a0, a1⟩, a2⟩ := h₀
  obtain ⟨⟨c0, c1⟩, c2⟩ := h₂
  fin_cases a <;> simp [auxAlong, auxAcross, auxOffset, ← sub_eq_add_neg] at h
  · exact a2 ((exists_eq_add_intCast_iff (abs_lt.2 ⟨by linarith, sub_lt_iff_lt_add.2
      (a1.trans_le (by norm_num))⟩)).1 h)
  · obtain ⟨b0, b1⟩ := hu
    exact b0.ne' ((exists_eq_add_intCast_iff (a := u) (d := 0)
      (abs_lt.2 ⟨by linarith, by linarith⟩)).1 (by simpa using h))
  · exact c2 ((exists_eq_add_intCast_iff (abs_lt.2
      ⟨lt_sub_iff_add_lt.2 (lt_of_le_of_lt (by norm_num) c0), by linarith⟩)).1 h)
  · obtain ⟨b0, b1⟩ := hv
    exact b0.ne' ((exists_eq_add_intCast_iff (a := v) (d := 0)
      (abs_lt.2 ⟨lt_sub_iff_add_lt.2 (lt_of_le_of_lt (by norm_num) b0), by linarith⟩)).1
          (by simpa using h))

/-- The octagon lands in the cross. -/
theorem squeezePair_mem_cross_of_octagon (hε : 0 < ε) (hr : ε ≤ F.radius) {x : ℝ × ℝ}
    (hx : x ∈ octagon) : squeezePair ε x ∈ cross F.radius :=
  squeezePair_mem_cross hε ((mul_le_of_le_one_left hε.le (by norm_num)).trans hr)
      (octagon_subset_bands hx)

/-- The octagon maps injectively. -/
theorem injOn_octagon (hε : 0 < ε) (hε' : ε ≤ 1) (hr : ε ≤ F.radius) :
    InjOn (F.squeezedTorus ε) octagon := fun x hx y hy e => by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := F.squeezedTorus_injective hε hε'
    (F.squeezePair_mem_cross_of_octagon hε hr hx) (F.squeezePair_mem_cross_of_octagon hε hr hy) e
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, -⟩ := hx
  obtain ⟨⟨a0', a1'⟩, ⟨b0', b1'⟩, -⟩ := hy
  refine Prod.ext (sub_eq_zero.1 ((exists_eq_add_intCast_iff (d := 0) ?_).1 ⟨m, by simpa using hm⟩))
    (sub_eq_zero.1 ((exists_eq_add_intCast_iff (d := 0) ?_).1 ⟨n, by simpa using hn⟩)) <;>
    rw [sub_zero, abs_lt] <;> constructor <;> linarith

/-- In the octagon each family is on its last circle one segment. -/
theorem squeezedTorus_mem_last_iff (hε : 0 < ε) (hε' : ε ≤ 1) (hε4 : ε < 1 / 4)
    (hr : ε ≤ F.radius) {x : ℝ × ℝ} (hx : x ∈ octagon) (c : Fin 4) :
    (F.squeezedTorus ε x ∈ range (F.auxFamilies hε hε' c (Fin.last t)) ↔
      auxAlong c * x.1 + auxAcross c * x.2 = auxOffset c) ∧
    (F.squeezedTorus ε x ∈ circleSet (F.auxFamilies hε hε' c) ↔
      auxAlong c * x.1 + auxAcross c * x.2 = auxOffset c) := by
  have hxc := F.squeezePair_mem_cross_of_octagon hε hr hx
  have key : F.squeezedTorus ε x ∈ circleSet (F.auxFamilies hε hε' c) ↔
      auxAlong c * x.1 + auxAcross c * x.2 = auxOffset c := by
    rw [F.squeezedTorus_mem_auxFamilies_iff hε hε' (hε4.trans_le (by norm_num)) hr hxc]
    refine exists_eq_add_intCast_iff (abs_lt.2 ?_)
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, d0, d1⟩ := hx
    fin_cases c <;> simp [auxAlong, auxAcross, auxOffset] <;> constructor <;> linarith
  refine ⟨⟨fun h => key.1 (mem_iUnion.2 ⟨_, h⟩), fun h => ?_⟩, key⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 (key.2 h)
  induction k using Fin.lastCases with
  | last => exact hk
  | cast j =>
    rw [F.range_auxFamilies_castSucc] at hk
    obtain ⟨θ, hθ⟩ := hk
    exact absurd hθ (F.band_ne_squeezedTorus j (x := (θ, auxGraphs ε c θ))
      ((abs_auxGraphs_lt hε hε4 c θ).trans_le (by norm_num)) hxc)

/-- **Next to the outside.**  A function that is constant on connected sets off the four families
and zero off the inner part is zero in the hexagon near the vertical axis, and it takes one value
on both sides of `u = 1/2` next to the horizontal axis. -/
theorem auxHexagon_eq_zero (hε : 0 < ε) (hε' : ε ≤ 1) (hε8 : ε < 1 / 8) (hr : ε ≤ F.radius)
    {φ : S → ℤ}
    (hconst : ∀ T : Set S, IsPreconnected T → T ⊆ (⋃ a, circleSet (F.auxFamilies hε hε' a))ᶜ →
      ∀ x ∈ T, ∀ y ∈ T, φ x = φ y) (hout : ∀ x ∉ F.inner, φ x = 0) :
    (∀ u v : ℝ, u ∈ Ioo (0 : ℝ) (3 / 8) → v ∈ Ioo (0 : ℝ) (13 / 20) → 3 / 10 < u + v →
      u - v < 7 / 20 → φ (F.squeezedTorus ε (u, v)) = 0) ∧
    φ (F.squeezedTorus ε (49 / 100, 1 / 100)) =
      φ (F.squeezedTorus ε (-(49 / 100), 1 / 100)) := by
  have hrpos := F.radius_pos
  have hrl := F.radius_lt
  have hε2 : ε < 1 / 2 := by linarith
  have hseg : ∀ T : Set (ℝ × ℝ), IsPreconnected T →
      (∀ x ∈ T, squeezePair ε x ∈ cross F.radius ∧
        F.squeezedTorus ε x ∉ ⋃ a, circleSet (F.auxFamilies hε hε' a)) →
      ∀ x ∈ T, ∀ y ∈ T, φ (F.squeezedTorus ε x) = φ (F.squeezedTorus ε y) := fun T hT h x hx y hy =>
    hconst _ (hT.image _ fun z hz =>
        (F.squeezedTorus_pos hε hε' (h z hz).1).1.contMDiffAt.continuousAt.continuousWithinAt)
      (by rintro _ ⟨z, hz, rfl⟩; exact (h z hz).2) _ (mem_image_of_mem _ hx) _
      (mem_image_of_mem _ hy)
  -- a point of the hexagon that reaches the outside
  obtain ⟨w, hw⟩ := surjective_squeeze (η := 1 / 8) (ε := ε) (by norm_num) (by norm_num) (1 / 2)
  have hmono := strictMono_squeeze (η := 1 / 8) (by norm_num) (by norm_num) hε hε'
  have hs0 : squeeze (1 / 8) ε 0 = 0 := by simpa using squeeze_intCast (ε := ε) 0
  have hs5 : 13 / 16 < squeeze (1 / 8) ε (5 / 8) := by
    rw [squeeze_eq (by norm_num) (by norm_num) (m := 0) ⟨by norm_num, by norm_num⟩,
      middleStep_eq_one (by norm_num) (by norm_num)]
    push_cast
    linarith
  have hw1 : w ∈ Ioo (3 / 8 : ℝ) (5 / 8) := by
    refine ⟨hmono.lt_iff_lt.1 ?_, hmono.lt_iff_lt.1 ?_⟩
    · rw [hw, squeeze_eq (by norm_num) (by norm_num) (m := 0) ⟨by norm_num, by norm_num⟩,
        middleStep_eq_zero (by norm_num) (by norm_num)]
      push_cast
      linarith
    · rw [hw]; linarith
  obtain ⟨hw2, hw3⟩ := hw1
  have hs1 : squeeze (1 / 8) ε (1 / 8) = ε / 8 := by
    rw [squeeze_eighth_of_abs_lt (m := 0) (by norm_num [abs_of_pos])]
    push_cast
    ring
  have hhex : φ (F.squeezedTorus ε (1 / 8, w)) = 0 := by
    set z := (squeezeHomeo (η := 1 / 8) (by norm_num) (by norm_num) hε hε').symm (3 * F.radius / 4)
    have hz : squeeze (1 / 8) ε z = 3 * F.radius / 4 :=
      (squeezeHomeo (η := 1 / 8) (by norm_num) (by norm_num) hε hε').apply_symm_apply _
    rw [hseg (Icc (1 / 8) z ×ˢ {w}) (isPreconnected_Icc.prod isPreconnected_singleton) ?_
      (1 / 8, w) ⟨left_mem_Icc.2 (hmono.le_iff_le.1 (by rw [hz, hs1]; linarith)), rfl⟩
      (z, w) ⟨right_mem_Icc.2 (hmono.le_iff_le.1 (by rw [hz, hs1]; linarith)), rfl⟩]
    · refine hout _ (F.torus_notMem_inner ?_ (fun m => ?_) fun m => ?_)
      · refine mem_cross.2 (Or.inl ⟨0, ?_⟩)
        simp only [squeezePair, hz]
        push_cast
        rw [sub_zero, abs_of_pos (by linarith)]
        linarith
      · simp only [squeezePair, hz]
        rcases le_or_gt m 0 with hm | hm
        · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
          exact le_trans (by linarith) (le_abs_self _)
        · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
          exact le_trans (by linarith) (neg_le_abs _)
      · simp only [squeezePair, hw]
        rcases le_or_gt m 0 with hm | hm
        · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
          exact le_trans (by linarith) (le_abs_self _)
        · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
          exact le_trans (by linarith) (neg_le_abs _)
    · rintro ⟨u, v⟩ ⟨⟨hu0, hu1⟩, rfl⟩
      have h1 : squeeze (1 / 8) ε u ≤ 3 * F.radius / 4 := hz ▸ hmono.monotone hu1
      have h0 : 0 < squeeze (1 / 8) ε u := hs0 ▸ hmono (show (0 : ℝ) < u by linarith)
      have hu5 : u < 5 / 8 := hmono.lt_iff_lt.1 (by linarith)
      have hx : squeezePair ε (u, v) ∈ cross F.radius := by
        refine mem_cross.2 (Or.inl ⟨0, ?_⟩)
        simp only [squeezePair]
        push_cast
        rw [sub_zero, abs_of_pos h0]
        linarith
      exact ⟨hx, F.squeezedTorus_notMem_auxFamilies hε hε' hε2 hr hx
        ⟨⟨by linarith, by linarith⟩, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨⟨by linarith, by linarith⟩, by linarith⟩ ⟨by linarith, by linarith⟩⟩
  refine ⟨fun u v hu hv hsum hdif => ?_, ?_⟩
  · rw [← hhex]
    have hconv : Convex ℝ {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) (3 / 8) ∧ p.2 ∈ Ioo (0 : ℝ) (13 / 20) ∧
        3 / 10 < p.1 + p.2 ∧ p.1 - p.2 < 7 / 20} :=
      ((convex_Ioo _ _).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter
        (((convex_Ioo _ _).linear_preimage (LinearMap.snd ℝ ℝ ℝ)).inter
          ((convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).isLinear _).inter
            (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear _)))
    refine hseg (segment ℝ (u, v) (1 / 8, w)) (convex_segment _ _).isPreconnected ?_ _
      (left_mem_segment ℝ _ _) _ (right_mem_segment ℝ _ _)
    rintro ⟨x, y⟩ hxy
    obtain ⟨⟨x0, x1⟩, ⟨y0, y1⟩, h5, h6⟩ := hconv.segment_subset
      (show (u, v) ∈ _ from ⟨hu, hv, hsum, hdif⟩)
      (show ((1 / 8 : ℝ), w) ∈ _ from ⟨⟨by norm_num, by norm_num⟩,
        ⟨by linarith, by linarith⟩, by dsimp only; linarith, by dsimp only; linarith⟩) hxy
    simp only at x0 x1 y0 y1 h5 h6
    have hx : squeezePair ε (x, y) ∈ cross F.radius := squeezePair_mem_cross hε (by linarith)
      (Or.inl ⟨0, by push_cast; rw [sub_zero, abs_of_pos x0]; linarith⟩)
    exact ⟨hx, F.squeezedTorus_notMem_auxFamilies hε hε' hε2 hr hx
      ⟨⟨by linarith, by linarith⟩, h6.ne⟩ ⟨x0, by linarith⟩
      ⟨⟨by linarith, by linarith⟩, h5.ne'⟩ ⟨y0, by linarith⟩⟩
  · rw [← F.squeezedTorus_periodic (ε := ε) ((-(49 / 100) : ℝ), (1 / 100 : ℝ)) 1 0,
      show ((-(49 / 100) : ℝ) + ((1 : ℤ) : ℝ), (1 / 100 : ℝ) + ((0 : ℤ) : ℝ)) =
        ((51 / 100 : ℝ), (1 / 100 : ℝ)) by norm_num]
    refine hseg (Icc (49 / 100) (51 / 100) ×ˢ {1 / 100})
      (isPreconnected_Icc.prod isPreconnected_singleton) ?_ _
      ⟨left_mem_Icc.2 (by norm_num), rfl⟩ _ ⟨right_mem_Icc.2 (by norm_num), rfl⟩
    rintro ⟨u, v⟩ ⟨⟨hu0, hu1⟩, rfl⟩
    have hx : squeezePair ε (u, (1 / 100 : ℝ)) ∈ cross F.radius :=
      squeezePair_mem_cross hε (by linarith) (Or.inr ⟨0, by norm_num [abs_of_pos]⟩)
    exact ⟨hx, F.squeezedTorus_notMem_auxFamilies hε hε' hε2 hr hx
      ⟨⟨by linarith, by linarith⟩, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨⟨by linarith, by linarith⟩, by linarith⟩ ⟨by norm_num, by norm_num⟩⟩

end TriangleFrame

end FloerAnalysis.Surgery

end
