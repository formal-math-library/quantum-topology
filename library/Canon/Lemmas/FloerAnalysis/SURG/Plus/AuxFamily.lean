/-
The auxiliary fifth family on the frame of the surgery triangle.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleProfiles
import Canon.Lemmas.FloerAnalysis.SURG.TriangleQuadruple
import Canon.Lemmas.FloerAnalysis.SURG.TriangleUpperRegions

/-!
# The auxiliary family of the surgery triangle

Next to the three upper families lies a fourth one: the graphs of `-ε cos` in the bands with the
squeezed line `u - v = 7/20` of the torus, which runs once across the meridian and the longitude
and twice across the middle curve.  It crosses each of the three families, meets no two of them
at one point, is inner, and does not disconnect the surface.

## Main definitions

* `FloerAnalysis.Surgery.auxHeight`: the squeezed line of slope one as a graph.
* `FloerAnalysis.Surgery.TriangleFrame.auxSystem`: the family.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.crosses_auxSystem`: it crosses the three upper families.
* `FloerAnalysis.Surgery.TriangleFrame.auxSystem_no_triple`: there are no triple points.
* `FloerAnalysis.Surgery.TriangleFrame.isPreconnected_compl_auxSystem`: it does not disconnect.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FloerAnalysis.Surgery

section Height

variable {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)

/-- The squeezed line `u - v = c` as a graph over the first coordinate. -/
def auxHeight (hε : 0 < ε) (hε' : ε ≤ 1) (c u : ℝ) : ℝ :=
  squeeze (1 / 8) ε
    ((squeezeHomeo (η := 1 / 8) (by norm_num) (by norm_num) hε hε').symm u - c)

/-- The squeezed line is the graph. -/
theorem auxHeight_squeeze (c s : ℝ) :
    auxHeight hε hε' c (squeeze (1 / 8) ε s) = squeeze (1 / 8) ε (s - c) := by
  rw [auxHeight, ← squeezeHomeo_apply (η := 1 / 8) (by norm_num) (by norm_num) hε hε' s,
    Homeomorph.symm_apply_apply]

/-- The graph is smooth. -/
theorem contDiff_auxHeight (c : ℝ) : ContDiff ℝ ∞ (auxHeight hε hε' c) :=
  (contDiff_squeeze (by norm_num) (by norm_num)).comp
    ((contDiff_squeezeHomeo_symm (by norm_num) (by norm_num) hε hε').sub contDiff_const)

/-- Once round the first coordinate the graph goes once round the second. -/
theorem auxHeight_add_intCast (c u : ℝ) (m : ℤ) :
    auxHeight hε hε' c (u + m) = auxHeight hε hε' c u + m := by
  rw [auxHeight, squeezeHomeo_symm_add_intCast, add_sub_right_comm, squeeze_add_intCast]
  rfl

/-- Once round, for one period. -/
theorem exists_auxHeight_add_one (c u : ℝ) :
    ∃ m : ℤ, auxHeight hε hε' c (u + 1) = auxHeight hε hε' c u + m :=
  ⟨1, by simpa using auxHeight_add_intCast hε hε' c u 1⟩

/-- The inverse of the graph is the graph with the opposite constant. -/
theorem auxHeight_auxHeight_neg (c u : ℝ) :
    auxHeight hε hε' (-c) (auxHeight hε hε' c u) = u := by
  rw [auxHeight.eq_1 hε hε' c, auxHeight_squeeze, sub_sub, add_neg_cancel, sub_zero]
  exact (squeezeHomeo (η := 1 / 8) (by norm_num) (by norm_num) hε hε').apply_symm_apply u

/-- The graph rises. -/
theorem strictMono_auxHeight (c : ℝ) : StrictMono (auxHeight hε hε' c) := fun u v huv => by
  refine strictMono_squeeze (by norm_num) (by norm_num) hε hε' (sub_lt_sub_right ?_ _)
  have hm : StrictMono (squeezeHomeo (η := 1 / 8) (by norm_num) (by norm_num) hε hε') :=
    strictMono_squeeze (by norm_num) (by norm_num) hε hε'
  rw [← hm.lt_iff_lt, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  exact huv

/-- The slope of the graph is positive. -/
theorem deriv_auxHeight_pos (c u : ℝ) : 0 < deriv (auxHeight hε hε' c) u := by
  refine (strictMono_auxHeight hε hε' c).monotone.deriv_nonneg.lt_of_ne' fun h0 => ?_
  have hd : ∀ c v, DifferentiableAt ℝ (auxHeight hε hε' c) v := fun c v =>
    (contDiff_auxHeight hε hε' c).differentiable (by simp) v
  have h := ((hd (-c) (auxHeight hε hε' c u)).hasDerivAt.comp u (hd c u).hasDerivAt).deriv
  rw [h0, mul_zero, show auxHeight hε hε' (-c) ∘ auxHeight hε hε' c = id from
    funext fun v => auxHeight_auxHeight_neg hε hε' c v, deriv_id] at h
  exact one_ne_zero h

/-- The lines `u - v = 7/20 + m` lie in the bands of the model. -/
theorem mem_bands_of_sub_eq {p : ℝ × ℝ} {m : ℤ} (hp : p.1 - p.2 = 7 / 20 + m) :
    p ∈ TorusModel.bands (1 / 8) := by
  by_contra hn
  simp only [TorusModel.bands, mem_union, mem_ofPred_eq, not_or, not_exists, not_lt] at hn
  obtain ⟨a0, a1⟩ := fract_mem_of_forall_le_abs hn.1
  obtain ⟨b0, b1⟩ := fract_mem_of_forall_le_abs hn.2
  have he : ((m + ⌊p.2⌋ - ⌊p.1⌋ : ℤ) : ℝ) = Int.fract p.1 - Int.fract p.2 - 7 / 20 := by
    push_cast
    linarith [Int.floor_add_fract p.1, Int.floor_add_fract p.2]
  generalize m + ⌊p.2⌋ - ⌊p.1⌋ = k at he
  have h1 : (-1 : ℝ) < k := by linarith
  have h2 : (k : ℝ) < 0 := by linarith
  have h1' : -1 < k := by exact_mod_cast h1
  have h2' : k < 0 := by exact_mod_cast h2
  omega

/-- The graph of the auxiliary line lies in the thin cross. -/
theorem auxHeight_mem_cross {r : ℝ} (hr : 3 / 8 * ε ≤ r) (u : ℝ) :
    (u, auxHeight hε hε' (7 / 20) u) ∈ cross r := by
  set s := (squeezeHomeo (η := 1 / 8) (by norm_num) (by norm_num) hε hε').symm u
  have he : squeezePair ε (s, s - 7 / 20) = (u, auxHeight hε hε' (7 / 20) u) :=
    Prod.ext ((squeezeHomeo _ _ hε hε').apply_symm_apply u) rfl
  rw [← he]
  exact squeezePair_mem_cross hε hr (mem_bands_of_sub_eq (m := 0) (by simp))

end Height

/-- **A way out of the cross.**  Off a rising graph that moves by one in each period, a point near
the vertical axis is joined inside the cross to a point outside the thinner cross. -/
theorem exists_way_out {h : ℝ → ℝ} (hmono : StrictMono h)
    (hper : ∀ (u : ℝ) (m : ℤ), h (u + m) = h u + m) {R : ℝ} (hR : 0 < R) (hR' : R < 1 / 2)
    {x : ℝ × ℝ} {m : ℤ} (hx : |x.1 - m| < R) (hoff : ∀ n : ℤ, x.2 ≠ h x.1 + n) :
    ∃ T, IsPreconnected T ∧ T ⊆ cross R ∧ x ∈ T ∧
      (∀ p ∈ T, ∀ n : ℤ, p.2 ≠ h p.1 + n) ∧
      ∃ q ∈ T, ∀ j : ℤ, R / 2 ≤ |q.1 - j| ∧ R / 2 ≤ |q.2 - j| := by
  set k := ⌊x.2 - h x.1⌋ with hk
  have hk0 : h x.1 + k < x.2 := lt_of_le_of_ne
    (by linarith [Int.floor_le (x.2 - h x.1)]) fun e => hoff k e.symm
  have hk1 : x.2 < h x.1 + k + 1 := by linarith [Int.lt_floor_add_one (x.2 - h x.1)]
  obtain ⟨y, hy, hyfar⟩ : ∃ y, y ∈ Ioo (h x.1 + k) (h x.1 + k + 1) ∧
      ∀ j : ℤ, R / 2 ≤ |y - j| := by
    have h0 := Int.fract_nonneg (h x.1 + k)
    have h1 := Int.fract_lt_one (h x.1 + k)
    have hf := Int.floor_add_fract (h x.1 + k)
    have far : ∀ (f : ℤ) (a : ℝ), 1 / 4 ≤ a → a ≤ 3 / 4 → ∀ j : ℤ, R / 2 ≤ |(f : ℝ) + a - j| := by
      intro f a ha ha' j
      rcases le_or_gt j f with hj | hj
      · have : (j : ℝ) ≤ f := by exact_mod_cast hj
        exact le_trans (by linarith) (le_abs_self _)
      · have : (f : ℝ) + 1 ≤ j := by exact_mod_cast hj
        exact le_trans (by linarith) (neg_le_abs _)
    rcases lt_or_ge (Int.fract (h x.1 + k)) (1 / 2) with hlt | hge
    · exact ⟨(⌊h x.1 + k⌋ : ℝ) + 1 / 2, ⟨by linarith, by linarith⟩,
        far _ _ (by norm_num) (by norm_num)⟩
    · refine ⟨((⌊h x.1 + k⌋ + 1 : ℤ) : ℝ) + 1 / 4, ⟨?_, ?_⟩, far _ _ le_rfl (by norm_num)⟩ <;>
        push_cast <;> linarith
  set V := ({x.1} : Set ℝ) ×ˢ uIcc x.2 y
  have hVoff : ∀ p ∈ V, ∀ n : ℤ, p.2 ≠ h p.1 + n := by
    rintro ⟨a, b⟩ ⟨rfl, hb⟩ n he
    obtain ⟨b0, b1⟩ := ordConnected_Ioo.uIcc_subset ⟨hk0, hk1⟩ hy hb
    simp only at he b0 b1
    have e0 : (k : ℝ) < n := by linarith
    have e1 : (n : ℝ) < k + 1 := by linarith
    have e0' : k < n := by exact_mod_cast e0
    have e1' : n < k + 1 := by exact_mod_cast e1
    omega
  have hVsub : V ⊆ cross R := by
    rintro ⟨a, b⟩ ⟨rfl, -⟩
    exact mem_cross.2 (Or.inl ⟨m, hx⟩)
  have hVc : IsPreconnected V := isPreconnected_singleton.prod isPreconnected_uIcc
  have hVx : x ∈ V := ⟨rfl, left_mem_uIcc⟩
  have hVy : (x.1, y) ∈ V := ⟨rfl, right_mem_uIcc⟩
  obtain ⟨hx0, hx1⟩ := abs_lt.1 hx
  have hothers : ∀ a : ℝ, |a - m| < R → R / 2 ≤ |a - m| → ∀ j : ℤ, R / 2 ≤ |a - j| := by
    intro a ha ha' j
    obtain ⟨a0, a1⟩ := abs_lt.1 ha
    rcases lt_trichotomy j m with hj | rfl | hj
    · have : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
      exact le_trans (by linarith) (le_abs_self _)
    · exact ha'
    · have : (m : ℝ) + 1 ≤ j := by exact_mod_cast hj
      exact le_trans (by linarith) (neg_le_abs _)
  rcases le_or_gt (R / 2) |x.1 - m| with hfar | hnear
  · exact ⟨V, hVc, hVsub, hVx, hVoff, _, hVy, fun j => ⟨hothers _ hx hfar j, hyfar j⟩⟩
  obtain ⟨n0, n1⟩ := abs_lt.1 hnear
  obtain ⟨e, he, heoff⟩ : ∃ e, (e = (m : ℝ) - 3 * R / 4 ∨ e = m + 3 * R / 4) ∧
      ∀ a ∈ uIcc x.1 e, ∀ n : ℤ, y ≠ h a + n := by
    by_contra! hc
    obtain ⟨a, ha, p, hp⟩ := hc _ (Or.inl rfl)
    obtain ⟨b, hb, q, hq⟩ := hc _ (Or.inr rfl)
    rw [uIcc_of_ge (by linarith)] at ha
    rw [uIcc_of_le (by linarith)] at hb
    have hab : a < b := lt_of_le_of_ne (ha.2.trans hb.1) fun h' => by
      have : a = x.1 := le_antisymm ha.2 (h' ▸ hb.1)
      exact hVoff _ hVy p (by simpa [this] using hp)
    have h1 := hmono hab
    have h2 := hmono (show b < a + ((1 : ℤ) : ℝ) by push_cast; linarith [ha.1, hb.2])
    rw [hper] at h2
    push_cast at h2
    have e0 : (q : ℝ) < p := by linarith
    have e1 : (p : ℝ) < q + 1 := by linarith
    have e0' : q < p := by exact_mod_cast e0
    have e1' : p < q + 1 := by exact_mod_cast e1
    omega
  have he' : |e - m| = 3 * R / 4 := by
    rcases he with rfl | rfl
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  refine ⟨V ∪ uIcc x.1 e ×ˢ {y}, hVc.union (x.1, y) hVy ⟨left_mem_uIcc, rfl⟩
    (isPreconnected_uIcc.prod isPreconnected_singleton), union_subset hVsub ?_, Or.inl hVx,
    fun p hp => ?_, (e, y), Or.inr ⟨right_mem_uIcc, rfl⟩,
    fun j => ⟨hothers e (by linarith) (by linarith) j, hyfar j⟩⟩
  · rintro ⟨a, b⟩ ⟨ha, -⟩
    refine mem_cross.2 (Or.inl ⟨m, abs_lt.2 ?_⟩)
    obtain ⟨a0, a1⟩ := (ordConnected_Ioo.uIcc_subset
      (show x.1 ∈ Ioo (m - R) (m + R) from ⟨by linarith, by linarith⟩)
      (show e ∈ Ioo (m - R) (m + R) by rcases he with rfl | rfl <;> constructor <;> linarith)) ha
    constructor <;> simp only at * <;> linarith
  · rcases hp with hp | ⟨ha, hb⟩
    · exact hVoff p hp
    · rw [show p.2 = y from hb]
      exact heoff p.1 ha

namespace TriangleFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)
  {ε : ℝ}

/-- The graphs of `-ε cos s` in the bands with the squeezed line `u - v = 7/20`. -/
def auxSystem (hε : 0 < ε) (hε' : ε ≤ 1) : Fin (t + 1) → Circle → S :=
  Fin.snoc (α := fun _ => Circle → S)
    (fun i => graphCircle (F.band i) fun s => -(ε * Real.cos s))
    (graphCircle F.longitudeChart fun s => auxHeight hε hε' (7 / 20) (s / (2 * π)))

/-- The graphs of the auxiliary family are thin. -/
theorem abs_auxGraph_le (hε : 0 < ε) (s : ℝ) : |-(ε * Real.cos s)| ≤ ε := by
  rw [abs_neg, abs_mul, abs_of_pos hε]
  nlinarith [Real.abs_cos_le_one s]

/-- The graphs of the auxiliary family repeat. -/
theorem periodic_auxGraph (ε : ℝ) : Periodic (fun s => -(ε * Real.cos s)) (2 * π) := fun s => by
  simp

/-- The points of the auxiliary family. -/
theorem circleSet_auxSystem (hε : 0 < ε) (hε' : ε ≤ 1) :
    circleSet (F.auxSystem hε hε') = (⋃ i, range fun s => F.band i (s, -(ε * Real.cos s))) ∪
      range fun u => F.torus (u, auxHeight hε hε' (7 / 20) u) := by
  rw [auxSystem, circleSet_snoc, F.range_longitude_graph (exists_auxHeight_add_one hε hε' _)]
  exact congrArg (· ∪ _) (iUnion_congr fun i => F.range_band_graph i (periodic_auxGraph ε))

/-- The auxiliary curve of the torus is in the cross. -/
theorem range_auxTorus_subset (hε : 0 < ε) (hε' : ε ≤ 1) {r : ℝ} (hr : 3 / 8 * ε ≤ r) :
    (range fun u => F.torus (u, auxHeight hε hε' (7 / 20) u)) ⊆ F.torus '' cross r :=
  range_subset_iff.2 fun u => ⟨_, auxHeight_mem_cross hε hε' hr u, rfl⟩

/-- The auxiliary family is inner. -/
theorem auxSystem_subset_inner (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2)
    (hr : ε ≤ F.radius) : circleSet (F.auxSystem hε hε') ⊆ F.inner := by
  rw [circleSet_auxSystem]
  refine union_subset (iUnion_subset fun i => range_subset_iff.2 fun s => Or.inl ?_)
    ((F.range_auxTorus_subset hε hε' (r := F.radius / 2) (by linarith)).trans subset_union_right)
  exact mem_iUnion.2 ⟨i, _, (abs_auxGraph_le hε s).trans_lt hε2, rfl⟩

/-- The auxiliary curve in the coordinates of the torus. -/
theorem torus_mem_auxSystem_iff (hε : 0 < ε) (hε' : ε < 1) (hr : ε ≤ F.radius) {x : ℝ × ℝ}
    (hx : x ∈ cross F.radius) :
    F.torus x ∈ circleSet (F.auxSystem hε hε'.le) ↔
      ∃ n : ℤ, x.2 = auxHeight hε hε'.le (7 / 20) x.1 + n := by
  rw [circleSet_auxSystem]
  constructor
  · rintro (h | ⟨u, hu⟩)
    · obtain ⟨j, s, hs⟩ := mem_iUnion.1 h
      exact absurd hs (F.band_ne_torus j _ ((abs_auxGraph_le hε s).trans_lt hε') x hx)
    · obtain ⟨⟨m, hm⟩, n, hn⟩ := F.torus_injective _
        (auxHeight_mem_cross hε hε'.le (by linarith : 3 / 8 * ε ≤ F.radius) u) x hx hu
      simp only at hm hn
      refine ⟨m - n, ?_⟩
      have := auxHeight_add_intCast hε hε'.le (7 / 20) x.1 m
      rw [show x.1 + m = u by linarith] at this
      push_cast
      linarith
  · rintro ⟨n, hn⟩
    refine Or.inr ⟨x.1, ?_⟩
    show F.torus (x.1, auxHeight hε hε'.le (7 / 20) x.1) = F.torus x
    rw [← F.torus_periodic (x.1, auxHeight hε hε'.le (7 / 20) x.1) 0 n]
    simp [← hn]

/-- **The auxiliary curve** is the lines `u - v = 7 / 20 + m` of the squeezed coordinates. -/
theorem squeezedTorus_mem_auxSystem_iff (hε : 0 < ε) (hε' : ε < 1) (hr : ε ≤ F.radius)
    {p : ℝ × ℝ} (hp : squeezePair ε p ∈ cross F.radius) :
    F.squeezedTorus ε p ∈ circleSet (F.auxSystem hε hε'.le) ↔
      ∃ m : ℤ, p.1 - p.2 = 7 / 20 + m := by
  rw [squeezedTorus, F.torus_mem_auxSystem_iff hε hε' hr hp]
  have key : ∀ n : ℤ, (squeezePair ε p).2 = auxHeight hε hε'.le (7 / 20) (squeezePair ε p).1 + n ↔
      p.1 - p.2 = 7 / 20 + ((-n : ℤ) : ℝ) := fun n => by
    simp only [squeezePair, auxHeight_squeeze, ← squeeze_add_intCast]
    rw [(strictMono_squeeze (by norm_num) (by norm_num) hε hε'.le).injective.eq_iff]
    push_cast
    constructor <;> intro h <;> linarith
  exact ⟨fun ⟨n, hn⟩ => ⟨-n, (key n).1 hn⟩,
    fun ⟨m, hm⟩ => ⟨-m, (key (-m)).2 (by simpa using hm)⟩⟩

/-- The auxiliary family meets no two of the upper families at one point. -/
theorem auxSystem_no_triple (hε : 0 < ε) (hε2 : ε < 1 / 2) (hr : ε ≤ F.radius) :
    circleSet (F.auxSystem hε (by linarith)) ∩
        (circleSet F.meridianSystem ∩ circleSet (F.middleSystem hε (by linarith))) = ∅ ∧
      circleSet (F.auxSystem hε (by linarith)) ∩
        (circleSet F.meridianSystem ∩ circleSet (F.longitudeSystem ε)) = ∅ ∧
      circleSet (F.auxSystem hε (by linarith)) ∩
        (circleSet (F.middleSystem hε (by linarith)) ∩ circleSet (F.longitudeSystem ε)) = ∅ := by
  have hε1 : ε < 1 := by linarith
  have hm := F.range_auxTorus_subset hε hε1.le (r := F.radius) (by linarith)
  obtain ⟨hβT, hδT, hγT⟩ := F.range_torus_subset hε hε1.le hr
  have hband : ∀ i (x : ℝ × ℝ), |x.2| < 1 →
      (F.band i x ∈ circleSet F.meridianSystem → x.2 = 0) ∧
      (F.band i x ∈ circleSet (F.middleSystem hε hε1.le) → x.2 = ε * Real.sin x.1) ∧
      (F.band i x ∈ circleSet (F.longitudeSystem ε) → x.2 = 2 * ε * Real.sin (x.1 - π / 3)) := by
    intro i x hx
    rw [circleSet_meridianSystem, circleSet_middleSystem, circleSet_longitudeSystem]
    refine ⟨(F.band_mem_iff i (fun _ => rfl) (fun _ => by simp) hβT hx).1,
      (F.band_mem_iff i (h := fun s => ε * Real.sin s) (fun s => by simp)
        (abs_middleGraph_lt hε hε1) hγT hx).1,
      (F.band_mem_iff i (h := fun s => 2 * ε * Real.sin (s - π / 3)) (fun s => by
        simp only
        rw [show s + 2 * π - π / 3 = s - π / 3 + 2 * π by ring, Real.sin_add_two_pi])
        (abs_longitudeGraph_lt hε hε2) hδT hx).1⟩
  have htorus : ∀ x ∈ cross F.radius, ∃ p : ℝ × ℝ, F.torus x = F.squeezedTorus ε p ∧
      squeezePair ε p ∈ cross F.radius := fun x hx => by
    obtain ⟨v, hv⟩ := surjective_squeeze (η := 1 / 8) (ε := ε) (by norm_num) (by norm_num) x.1
    obtain ⟨v', hv'⟩ := surjective_squeeze (η := 1 / 8) (ε := ε) (by norm_num) (by norm_num) x.2
    have e : squeezePair ε (v, v') = x := Prod.ext hv hv'
    exact ⟨(v, v'), congrArg F.torus e.symm, e.symm ▸ hx⟩
  have hint : ∀ {k : ℤ} {a : ℝ}, (k : ℝ) = a → 0 < a → a < 1 → False := fun {k a} e h0 h1 => by
    have e0 : (0 : ℤ) < k := by exact_mod_cast e ▸ h0
    have e1 : k < 1 := by exact_mod_cast e ▸ h1
    omega
  have htrig : ∀ s, Real.cos s = 0 → Real.sin s = 0 → False := fun s hc hs => by
    nlinarith [Real.sin_sq_add_cos_sq s]
  refine ⟨eq_empty_of_forall_notMem ?_, eq_empty_of_forall_notMem ?_,
    eq_empty_of_forall_notMem ?_⟩ <;> rintro q ⟨hd, h1, h2⟩ <;>
    rcases (F.circleSet_auxSystem hε hε1.le).subset hd with h | h
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
    have hb := hband i (s, -(ε * Real.cos s)) ((abs_auxGraph_le hε s).trans_lt hε1)
    have e1 : -(ε * Real.cos s) = 0 := hb.1 h1
    have e2 : -(ε * Real.cos s) = ε * Real.sin s := hb.2.1 h2
    exact htrig s ((mul_eq_zero.1 (neg_eq_zero.1 e1)).resolve_left hε.ne')
      ((mul_eq_zero.1 (e2.symm.trans e1)).resolve_left hε.ne')
  · obtain ⟨x, hx, rfl⟩ := hm h
    obtain ⟨p, e, hp⟩ := htorus x hx
    rw [e] at hd h1 h2
    obtain ⟨a, ha⟩ := (F.squeezedTorus_mem_auxSystem_iff hε hε1 hr hp).1 hd
    obtain ⟨b, hb⟩ := (F.squeezedTorus_mem_meridianSystem_iff hε hε1.le hp).1 h1
    obtain ⟨c, hc⟩ := (F.squeezedTorus_mem_middleSystem_iff hε hε1.le hr hp).1 h2
    exact hint (k := 2 * b - a - c) (a := 13 / 20) (by push_cast; linarith) (by norm_num)
      (by norm_num)
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
    have hb := hband i (s, -(ε * Real.cos s)) ((abs_auxGraph_le hε s).trans_lt hε1)
    have e1 : -(ε * Real.cos s) = 0 := hb.1 h1
    have e2 : -(ε * Real.cos s) = 2 * ε * Real.sin (s - π / 3) := hb.2.2 h2
    have hc : Real.cos s = 0 := (mul_eq_zero.1 (neg_eq_zero.1 e1)).resolve_left hε.ne'
    rw [e1, Real.sin_sub, Real.cos_pi_div_three, hc, zero_mul, sub_zero] at e2
    exact htrig s hc ((mul_eq_zero.1 (show ε * Real.sin s = 0 by linarith)).resolve_left hε.ne')
  · obtain ⟨x, hx, rfl⟩ := hm h
    obtain ⟨p, e, hp⟩ := htorus x hx
    rw [e] at hd h1 h2
    obtain ⟨a, ha⟩ := (F.squeezedTorus_mem_auxSystem_iff hε hε1 hr hp).1 hd
    obtain ⟨b, hb⟩ := (F.squeezedTorus_mem_meridianSystem_iff hε hε1.le hp).1 h1
    obtain ⟨c, hc⟩ := (F.squeezedTorus_mem_longitudeSystem_iff hε hε2 hp).1 h2
    exact hint (k := b - c - a) (a := 7 / 20) (by push_cast; linarith) (by norm_num) (by norm_num)
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
    have hb := hband i (s, -(ε * Real.cos s)) ((abs_auxGraph_le hε s).trans_lt hε1)
    have e1 : -(ε * Real.cos s) = ε * Real.sin s := hb.2.1 h1
    have e2 : -(ε * Real.cos s) = 2 * ε * Real.sin (s - π / 3) := hb.2.2 h2
    rw [e1, Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three] at e2
    have hc : Real.cos s = 0 := (mul_eq_zero.1
      (show √3 * ε * Real.cos s = 0 by linarith)).resolve_left
      (mul_ne_zero (by norm_num) hε.ne')
    rw [hc, mul_zero, neg_zero] at e1
    exact htrig s hc ((mul_eq_zero.1 e1.symm).resolve_left hε.ne')
  · obtain ⟨x, hx, rfl⟩ := hm h
    obtain ⟨p, e, hp⟩ := htorus x hx
    rw [e] at hd h1 h2
    obtain ⟨a, ha⟩ := (F.squeezedTorus_mem_auxSystem_iff hε hε1 hr hp).1 hd
    obtain ⟨b, hb⟩ := (F.squeezedTorus_mem_middleSystem_iff hε hε1.le hr hp).1 h1
    obtain ⟨c, hc⟩ := (F.squeezedTorus_mem_longitudeSystem_iff hε hε2 hp).1 h2
    exact hint (k := b - a - 2 * c) (a := 1 / 20) (by push_cast; linarith) (by norm_num)
      (by norm_num)

/-- **The auxiliary family does not disconnect the surface.** -/
theorem isPreconnected_compl_auxSystem (hε : 0 < ε) (hε2 : ε < 1 / 2) (hr : ε ≤ F.radius) :
    IsPreconnected (circleSet (F.auxSystem hε (by linarith)))ᶜ := by
  have hε1 : ε < 1 := by linarith
  set C := circleSet (F.auxSystem hε hε1.le)
  have hout : ∀ x ∉ F.inner, x ∈ connectedComponentIn Cᶜ F.base := fun x hx =>
    F.outside_isPreconnected.subset_connectedComponentIn F.base_outside
      (compl_subset_compl.2 (F.auxSystem_subset_inner hε hε1.le hε2 hr)) hx
  have hbase : F.base ∈ Cᶜ := fun h =>
    F.base_outside (F.auxSystem_subset_inner hε hε1.le hε2 hr h)
  suffices hall : ∀ x ∉ C, x ∈ connectedComponentIn Cᶜ F.base by
    rw [show Cᶜ = connectedComponentIn Cᶜ F.base from
      Subset.antisymm hall (connectedComponentIn_subset _ _)]
    exact isPreconnected_connectedComponentIn
  have hjoin : ∀ T : Set S, IsPreconnected T → T ⊆ Cᶜ → ∀ y ∈ T, y ∉ F.inner → ∀ x ∈ T,
      x ∈ connectedComponentIn Cᶜ F.base := fun T hT hTC y hy hyo x hx => by
    rw [connectedComponentIn_eq (hout y hyo)]
    exact hT.subset_connectedComponentIn hy hTC hx
  intro x hx
  by_cases hxi : x ∈ F.inner
  swap
  · exact hout x hxi
  rcases hxi with hxb | ⟨p, hp, rfl⟩
  · obtain ⟨i, ⟨u, y⟩, hy, rfl⟩ := mem_iUnion.1 hxb
    have hy2 : |y| < 1 / 2 := hy
    obtain ⟨hy0, hy1⟩ := abs_lt.1 hy2
    have hC : ∀ z, |z| < 1 → (F.band i (u, z) ∈ C ↔ z = -(ε * Real.cos u)) := fun z hz => by
      simp only [C, circleSet_auxSystem]
      exact F.band_mem_iff i (periodic_auxGraph ε) (fun s => (abs_auxGraph_le hε s).trans_lt hε1)
        (F.range_auxTorus_subset hε hε1.le (by linarith)) hz
    have hne : y ≠ -(ε * Real.cos u) := fun e => hx ((hC y (by linarith)).2 e)
    obtain ⟨g0, g1⟩ := abs_le.1 (abs_auxGraph_le hε u)
    obtain ⟨e, he, hseg⟩ : ∃ e : ℝ, |e| = 1 / 2 ∧
        ∀ z ∈ uIcc y e, |z| < 1 ∧ z ≠ -(ε * Real.cos u) := by
      rcases hne.lt_or_gt with h | h
      · refine ⟨-(1 / 2), by norm_num, fun z hz => ?_⟩
        rw [uIcc_of_ge (by linarith)] at hz
        exact ⟨abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩, (hz.2.trans_lt h).ne⟩
      · refine ⟨1 / 2, by norm_num, fun z hz => ?_⟩
        rw [uIcc_of_le (by linarith)] at hz
        exact ⟨abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩, (h.trans_le hz.1).ne'⟩
    refine hjoin _ ((isPreconnected_singleton.prod isPreconnected_uIcc).image (F.band i)
      (F.isBand i).contMDiff.continuous.continuousOn) ?_ _
      (mem_image_of_mem _ (mk_mem_prod rfl right_mem_uIcc))
      (F.band_notMem_inner i (p := (u, e)) he) _
      (mem_image_of_mem _ (mk_mem_prod rfl left_mem_uIcc))
    rintro _ ⟨⟨u', z⟩, ⟨rfl, hz⟩, rfl⟩
    exact fun h => (hseg z hz).2 ((hC z (hseg z hz).1).1 h)
  · have hp' : p ∈ cross F.radius := mem_cross.2 ((mem_cross.1 hp).imp
      (fun ⟨m, hm⟩ => ⟨m, by linarith [F.radius_pos]⟩)
      fun ⟨m, hm⟩ => ⟨m, by linarith [F.radius_pos]⟩)
    have hiff : ∀ y ∈ cross F.radius, (F.torus y ∈ C ↔
        ∃ n : ℤ, y.2 = auxHeight hε hε1.le (7 / 20) y.1 + n) := fun y hy =>
      F.torus_mem_auxSystem_iff hε hε1 hr hy
    obtain ⟨T, hTc, hTsub, hpT, hToff, q, hq, hqfar⟩ : ∃ T, IsPreconnected T ∧
        T ⊆ cross F.radius ∧ p ∈ T ∧
        (∀ y ∈ T, ∀ n : ℤ, y.2 ≠ auxHeight hε hε1.le (7 / 20) y.1 + n) ∧
        ∃ q ∈ T, ∀ j : ℤ, F.radius / 2 ≤ |q.1 - j| ∧ F.radius / 2 ≤ |q.2 - j| := by
      have hoff : ∀ n : ℤ, p.2 ≠ auxHeight hε hε1.le (7 / 20) p.1 + n := fun n hn =>
        hx ((hiff p hp').2 ⟨n, hn⟩)
      rcases mem_cross.1 hp' with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact exists_way_out (strictMono_auxHeight _ _ _) (auxHeight_add_intCast _ _ _)
          F.radius_pos F.radius_lt hm hoff
      -- the same with the coordinates exchanged
      have hswap : ∀ (y : ℝ × ℝ) (n : ℤ), y.2 = auxHeight hε hε1.le (7 / 20) y.1 + n ↔
          y.1 = auxHeight hε hε1.le (-(7 / 20)) y.2 + ((-n : ℤ) : ℝ) := fun y n => by
        constructor <;> intro h
        · rw [h, auxHeight_add_intCast, auxHeight_auxHeight_neg]
          push_cast
          ring
        · have hinv := auxHeight_auxHeight_neg hε hε1.le (-(7 / 20)) y.2
          rw [neg_neg] at hinv
          rw [h, auxHeight_add_intCast, hinv]
          push_cast
          ring
      obtain ⟨T, hTc, hTsub, hpT, hToff, q, hq, hqfar⟩ := exists_way_out (x := Prod.swap p)
        (strictMono_auxHeight hε hε1.le (-(7 / 20))) (auxHeight_add_intCast _ _ _)
        F.radius_pos F.radius_lt hm fun n hn =>
          hoff (-n) ((hswap p (-n)).2 (by simpa using hn))
      refine ⟨Prod.swap '' T, hTc.image _ continuous_swap.continuousOn, ?_,
        ⟨_, hpT, Prod.swap_swap p⟩, ?_, Prod.swap q, mem_image_of_mem _ hq,
        fun j => (hqfar j).symm⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact mem_cross.2 (mem_cross.1 (hTsub hy)).symm
      · rintro _ ⟨y, hy, rfl⟩ n hn
        exact hToff y hy (-n) (by simpa using (hswap (Prod.swap y) n).1 hn)
    refine hjoin (F.torus '' T) (hTc.image _ fun y hy =>
        (F.torus_isLocalDiffeomorphAt y (hTsub hy)).contMDiffAt.continuousAt.continuousWithinAt)
      ?_ _ (mem_image_of_mem _ hq)
      (F.torus_notMem_inner (hTsub hq) (fun j => (hqfar j).1) fun j => (hqfar j).2) _
      (mem_image_of_mem _ hpT)
    rintro _ ⟨y, hy, rfl⟩ h
    obtain ⟨n, hn⟩ := (hiff y (hTsub hy)).1 h
    exact hToff y hy n hn

variable [RiemannSurface S]

/-- The auxiliary circles are embedded. -/
theorem isSmoothEmbedding_auxSystem (hε : 0 < ε) (hε' : ε < 1) (hr : ε ≤ F.radius)
    (k : Fin (t + 1)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (F.auxSystem hε hε'.le k) := by
  induction k using Fin.lastCases with
  | last =>
    simp only [auxSystem, Fin.snoc_last]
    exact F.isSmoothEmbedding_longitudeChart (contDiff_auxHeight hε hε'.le _)
      (exists_auxHeight_add_one hε hε'.le _)
      (fun u => auxHeight_mem_cross hε hε'.le (by linarith) u)
  | cast i =>
    simp only [auxSystem, Fin.snoc_castSucc]
    exact (F.isBand i).isSmoothEmbedding_graph (contDiff_const.mul Real.contDiff_cos).neg
      (periodic_auxGraph ε) fun s => (abs_auxGraph_le hε s).trans_lt hε'

omit [RiemannSurface S] in
/-- The auxiliary circles are disjoint. -/
theorem disjoint_auxSystem (hε : 0 < ε) (hε' : ε < 1) (hr : ε ≤ F.radius) :
    Pairwise fun k k' => Disjoint (range (F.auxSystem hε hε'.le k))
      (range (F.auxSystem hε hε'.le k')) :=
  F.disjoint_snoc (fun _ _ => ⟨(_, _), (abs_auxGraph_le hε _).trans_lt hε', rfl⟩)
    fun u => ⟨(Complex.arg (u : ℂ) / (2 * π), _),
      auxHeight_mem_cross hε hε'.le (by linarith) _, rfl⟩

/-- **The auxiliary family crosses the upper families.** -/
theorem crosses_auxSystem (hε : 0 < ε) (hε2 : ε < 1 / 2) (hr : ε ≤ F.radius) :
    Crosses (F.auxSystem hε (by linarith)) F.meridianSystem ∧
      Crosses (F.auxSystem hε (by linarith)) (F.middleSystem hε (by linarith)) ∧
      Crosses (F.auxSystem hε (by linarith)) (F.longitudeSystem ε) := by
  have hε1 : ε < 1 := by linarith
  have hd := Diag.isCurveFamily_of_isSmoothEmbedding (F.isSmoothEmbedding_auxSystem hε hε1 hr)
    (F.disjoint_auxSystem hε hε1 hr)
  have hβ := F.isCurveFamily_meridianSystem
  have hγ := Diag.isCurveFamily_of_isSmoothEmbedding
    (F.isSmoothEmbedding_middleSystem hε hε1 hr) (F.disjoint_middleSystem hε hε1 hr)
  have hδ := Diag.isCurveFamily_of_isSmoothEmbedding (F.isSmoothEmbedding_longitudeSystem hε hε2)
    (F.disjoint_longitudeSystem hε hε2)
  have hpγ : Periodic (fun s => ε * Real.sin s) (2 * π) := fun s => by simp
  have hpδ : Periodic (fun s => 2 * ε * Real.sin (s - π / 3)) (2 * π) := fun s => by
    simp only
    rw [show s + 2 * π - π / 3 = s - π / 3 + 2 * π by ring, Real.sin_add_two_pi]
  have hd₁ : ∀ i φ, F.auxSystem hε hε1.le (Fin.castSucc i) (Circle.exp φ) =
      F.band i (φ, -(ε * Real.cos φ)) := fun i φ => by
    simp only [auxSystem, Fin.snoc_castSucc, graphCircle]
    exact circleDescent_exp ((F.isBand i).periodic_graph (periodic_auxGraph ε)) φ
  have hd₂ : ∀ φ, F.auxSystem hε hε1.le (Fin.last t) (Circle.exp φ) =
      F.torus (φ / (2 * π), auxHeight hε hε1.le (7 / 20) (φ / (2 * π))) := fun φ => by
    simp only [auxSystem, Fin.snoc_last, graphCircle]
    exact circleDescent_exp (F.periodic_longitudeChart (exists_auxHeight_add_one hε hε1.le _)) φ
  have hβ₁ : ∀ i φ, F.meridianSystem (Fin.castSucc i) (Circle.exp φ) = F.band i (φ, 0) :=
    fun i φ => by
      simp only [meridianSystem, Fin.snoc_castSucc, graphCircle]
      exact circleDescent_exp ((F.isBand i).periodic_graph (h := 0) fun _ => rfl) φ
  have hβ₂ : ∀ φ, F.meridianSystem (Fin.last t) (Circle.exp φ) =
      F.torus (0, φ / (2 * π)) := fun φ => by
    simp only [meridianSystem, Fin.snoc_last, graphCircle]
    exact circleDescent_exp F.periodic_meridianChart φ
  have hγ₁ : ∀ i φ, F.middleSystem hε hε1.le (Fin.castSucc i) (Circle.exp φ) =
      F.band i (φ, ε * Real.sin φ) := fun i φ => by
    simp only [middleSystem, Fin.snoc_castSucc, graphCircle]
    exact circleDescent_exp ((F.isBand i).periodic_graph hpγ) φ
  have hγ₂ : ∀ φ, F.middleSystem hε hε1.le (Fin.last t) (Circle.exp φ) =
      F.torus (φ / (2 * π), middleHeight hε hε1.le (φ / (2 * π))) := fun φ => by
    simp only [middleSystem, Fin.snoc_last, graphCircle]
    exact circleDescent_exp (F.periodic_longitudeChart fun u => ⟨-1, by
      have := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε hε1.le
        (3 / 10) u 1
      push_cast at this ⊢
      linarith⟩) φ
  have hδ₁ : ∀ i φ, F.longitudeSystem ε (Fin.castSucc i) (Circle.exp φ) =
      F.band i (φ, 2 * ε * Real.sin (φ - π / 3)) := fun i φ => by
    simp only [longitudeSystem, Fin.snoc_castSucc, graphCircle]
    exact circleDescent_exp ((F.isBand i).periodic_graph hpδ) φ
  have hδ₂ : ∀ φ, F.longitudeSystem ε (Fin.last t) (Circle.exp φ) =
      F.torus (φ / (2 * π), 0) := fun φ => by
    simp only [longitudeSystem, Fin.snoc_last, graphCircle]
    exact circleDescent_exp F.periodic_longitude φ
  set c : ℝ := (2 * π)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero Real.two_pi_pos.ne'
  have hlin : ∀ φ : ℝ, HasDerivAt (fun φ => φ / (2 * π)) c φ := fun φ => by
    simpa [hc, one_div] using (hasDerivAt_id' φ).div_const (2 * π)
  have qd : ∀ φ : ℝ, HasDerivAt
      (fun φ : ℝ => (φ / (2 * π), auxHeight hε hε1.le (7 / 20) (φ / (2 * π))))
        (c, deriv (auxHeight hε hε1.le (7 / 20)) (φ / (2 * π)) * c) φ ∧
      (φ / (2 * π), auxHeight hε hε1.le (7 / 20) (φ / (2 * π))) ∈ cross F.radius := fun φ =>
    ⟨(hlin φ).prodMk ((((contDiff_auxHeight hε hε1.le _).differentiable (by simp)
      _).hasDerivAt).comp φ (hlin φ)), auxHeight_mem_cross hε hε1.le (by linarith) _⟩
  have qβ : ∀ φ : ℝ, HasDerivAt (fun φ : ℝ => ((0 : ℝ), φ / (2 * π))) ((0 : ℝ), c) φ ∧
      ((0 : ℝ), φ / (2 * π)) ∈ cross F.radius := fun φ =>
    ⟨(hasDerivAt_const _ _).prodMk (hlin φ), F.meridian_mem_cross _⟩
  have qγ : ∀ φ : ℝ, HasDerivAt
      (fun φ : ℝ => (φ / (2 * π), middleHeight hε hε1.le (φ / (2 * π))))
        (c, deriv (middleHeight hε hε1.le) (φ / (2 * π)) * c) φ ∧
      (φ / (2 * π), middleHeight hε hε1.le (φ / (2 * π))) ∈ cross F.radius := fun φ =>
    ⟨(hlin φ).prodMk ((((contDiff_diagonalHeight _ _ hε hε1.le _).differentiable (by simp)
      _).hasDerivAt).comp φ (hlin φ)),
      diagonalHeight_mem_cross _ _ hε hε1.le (by norm_num) (by norm_num) hr _⟩
  have qδ : ∀ φ : ℝ, HasDerivAt (fun φ : ℝ => (φ / (2 * π), (0 : ℝ))) (c, (0 : ℝ)) φ ∧
      (φ / (2 * π), (0 : ℝ)) ∈ cross F.radius := fun φ =>
    ⟨(hlin φ).prodMk (hasDerivAt_const _ _), F.longitude_mem_cross _⟩
  have dd : ∀ s, deriv (fun s => -(ε * Real.cos s)) s = ε * Real.sin s := fun s => by
    rw [deriv.fun_neg, deriv_const_mul_field, Real.deriv_cos]
    ring
  have dγ : ∀ s, deriv (fun s => ε * Real.sin s) s = ε * Real.cos s := fun s => by
    rw [deriv_const_mul_field, Real.deriv_sin]
  have dδ : ∀ s, deriv (fun s => 2 * ε * Real.sin (s - π / 3)) s =
      2 * ε * Real.cos (s - π / 3) := fun s => by
    rw [deriv_const_mul_field, deriv_comp_sub_const (f := Real.sin), Real.deriv_sin]
  have hsd : ∀ s, |-(ε * Real.cos s)| < 1 := fun s => (abs_auxGraph_le hε s).trans_lt hε1
  have htrig : ∀ s, ε * Real.cos s = 0 → ε * Real.sin s = 0 → False := fun s hc hs => by
    have hs' := (mul_eq_zero.1 hs).resolve_left hε.ne'
    have hc' := (mul_eq_zero.1 hc).resolve_left hε.ne'
    nlinarith [Real.sin_sq_add_cos_sq s]
  refine ⟨F.crosses_snoc hd hβ hd₁ hβ₁ hd₂ hβ₂ (fun _ => by fun_prop)
      (fun _ => differentiableAt_const _) (fun _ => rfl) hsd (fun _ => by simp) qd qβ
      (fun s h0 h1 => ?_) (fun _ _ _ _ => by simp [hc0]),
    F.crosses_snoc hd hγ hd₁ hγ₁ hd₂ hγ₂ (fun _ => by fun_prop) (fun _ => by fun_prop) hpγ
      hsd (abs_middleGraph_lt hε hε1) qd qγ
      (fun s h0 h1 => ?_) (fun θ φ _ _ h0 => ?_),
    F.crosses_snoc hd hδ hd₁ hδ₁ hd₂ hδ₂ (fun _ => by fun_prop) (fun _ => by fun_prop) hpδ
      hsd (abs_longitudeGraph_lt hε hε2) qd qδ
      (fun s h0 h1 => ?_) (fun θ φ _ _ => ?_)⟩
  · rw [dd, deriv_const] at h1
    exact htrig s (neg_eq_zero.1 h0) h1
  · rw [dd, dγ] at h1
    exact htrig s (by linarith) (by linarith)
  · have hγn : deriv (middleHeight hε hε1.le) (φ / (2 * π)) ≤ 0 :=
      (deriv_middleHeight_neg hε hε1.le _).le
    have hdp := deriv_auxHeight_pos hε hε1.le (7 / 20) (θ / (2 * π))
    have : c * c * (deriv (middleHeight hε hε1.le) (φ / (2 * π)) -
        deriv (auxHeight hε hε1.le (7 / 20)) (θ / (2 * π))) = 0 := by
      simp only at h0
      linarith
    rcases mul_eq_zero.1 this with h | h
    · exact mul_ne_zero hc0 hc0 h
    · linarith
  · rw [dd, dδ, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three] at h1
    simp only [Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three] at h0
    have hc' : ε * Real.cos s * (1 - √3) + ε * Real.sin s = 0 := by linarith
    have hs' : ε * Real.cos s + ε * Real.sin s * (√3 - 1) = 0 := by linarith
    have h3 : ε * Real.cos s * (1 + (√3 - 1) ^ 2) = 0 := by
      linear_combination hs' - (√3 - 1) * hc'
    have hc0' := (mul_eq_zero.1 h3).resolve_right (by positivity)
    exact htrig s hc0' (by rw [hc0'] at hc'; linarith)
  · have := (deriv_auxHeight_pos hε hε1.le (7 / 20) (θ / (2 * π))).ne'
    simp [hc0, this]

end TriangleFrame

end FloerAnalysis.Surgery
