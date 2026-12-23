/-
Cones over decorated circles near a point of a stratified surface.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.CircleLift
import Canon.Lemmas.DefectTQFT.SmoothSphere.FanAtlas
import Canon.Lemmas.DefectTQFT.SmoothSphere.SurfaceOrientation
import Canon.Lemmas.DefectTQFT.SmoothSphere.TopCoordinates
import Canon.Lemmas.OrientedStratified.CoordinateSign
import Canon.Lemmas.OrientedStratified.TopStratum
import Canon.Lemmas.TopManifold.DomainImage
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Fan

/-!
# Germs of cones over decorated circles

Near a point a stratified surface may be seen as a cone over a decorated circle, in coordinates that
belong to the vertices of the circle.  The circle is determined by this up to isomorphism: the
coordinates give plane charts, the change between two of these has a lift of degree one, and this
keeps the labels and the signs.

## Main definitions and results

* `DefectTQFT.StratifiedComplex.IsConeOn`: such coordinates.
* `DefectTQFT.StratifiedComplex.IsConeOn.equivalent`
-/

open Set Filter Topology Manifold3 SignedModel OrientedStratified
open OrientedStratified.PlanePiece
open scoped Real

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 2} (C : CyclicOrder S)

namespace CyclicOrder

/-- The directions of the vertices are a fan. -/
theorem isFanLog_angle : IsFanLog C.size fun i => C.angle i * Complex.I where
  add_period i := by
    have := C.angle_add_mul i 1
    rw [one_mul] at this
    rw [this]
    push_cast
    ring
  gap_mem i := by
    have h3 : (3 : ℝ) ≤ C.size := by exact_mod_cast C.three_le
    have : ((C.angle (i + 1) * Complex.I - C.angle i * Complex.I).im) = 2 * π / C.size := by
      simp [angle]
      ring
    rw [this]
    exact ⟨C.gap_pos, by rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]⟩

/-- The point of the plane with given coordinates along the directions of the vertices. -/
def plane (w : ℕ → ℝ) : ℂ :=
  ∑ i ∈ Finset.range C.size, w (C.vertex i) * Complex.exp (C.angle i * Complex.I)

theorem plane_add (w w' : ℕ → ℝ) : C.plane (w + w') = C.plane w + C.plane w' := by
  simp only [plane, Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]

theorem plane_single (i : ℤ) (c : ℝ) : C.plane (c • Pi.single (C.place i) 1) =
    c * Complex.exp (C.angle i * Complex.I) := by
  have hN : (0 : ℤ) < C.size := Int.ofNat_lt.2 C.size_pos
  have h₁ := Int.emod_nonneg i hN.ne'
  have h₂ := Int.emod_lt_of_pos i hN
  have hk : ((i % C.size).toNat : ℤ) = i % C.size := Int.toNat_of_nonneg h₁
  rw [plane, Finset.sum_eq_single (i % C.size).toNat]
  · have h₃ := C.angle_add_mul ((i % C.size).toNat) (i / C.size)
    rw [hk, mul_comm, Int.emod_add_mul_ediv] at h₃
    have h₄ : Complex.exp (C.angle i * Complex.I) =
        Complex.exp (C.angle (i % C.size).toNat * Complex.I) :=
      Complex.exp_eq_exp_iff_exists_int.2 ⟨i / C.size, by rw [h₃, hk]; push_cast; ring⟩
    rw [h₄]
    simp [place]
  · intro j hj hne
    have : C.vertex j ≠ C.place i := fun h => hne (C.injOn (Finset.mem_range.1 hj)
      (show (i % C.size).toNat < C.size by omega) h)
    simp [this]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

end CyclicOrder

variable (S) in
/-- The points of the open cone over the realisation: non-negative coordinates which vanish off a
simplex. -/
def conePoints : Set (ℕ → ℝ) :=
  {w | (∀ v, 0 ≤ w v) ∧ (∀ v ∉ S.vertexFinset, w v = 0) ∧ (w = 0 ∨ S.support w ∈ S.faces)}

theorem mem_support_of_conePoints {w : ℕ → ℝ} (hw : w ∈ S.conePoints) {v : ℕ} :
    v ∈ S.support w ↔ w v ≠ 0 := by
  rw [support, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h => by_contra fun hv => h (hw.2.1 v hv)

namespace CyclicOrder

/-- A point of the cone lies over an edge of the circle. -/
theorem exists_eq_add {w : ℕ → ℝ} (hw : w ∈ S.conePoints) :
    ∃ i : ℤ, w = w (C.place i) • (Pi.single (C.place i) 1 : ℕ → ℝ) +
      w (C.place (i + 1)) • (Pi.single (C.place (i + 1)) 1 : ℕ → ℝ) := by
  obtain ⟨i, hi⟩ : ∃ i : ℕ, ∀ v, w v ≠ 0 → v = C.vertex i ∨ v = C.vertex (i + 1) := by
    rcases hw.2.2 with rfl | hf
    · exact ⟨0, fun v hv => absurd rfl hv⟩
    obtain ⟨i, -, h⟩ := (C.isSome_label _).1 hf
    refine ⟨i, fun v hv => ?_⟩
    have hv' := (mem_support_of_conePoints hw).2 hv
    rcases h with h | h <;> rw [h] at hv'
    · exact .inl (Finset.mem_singleton.1 hv')
    · simpa using hv'
  have h₁ := C.place_natCast (i + 1)
  push_cast at h₁
  have hne := C.vertex_ne_succ i
  refine ⟨i, ?_⟩
  rw [h₁, C.place_natCast]
  funext v
  by_cases hv₁ : v = C.vertex i
  · subst hv₁
    simp [hne]
  by_cases hv₂ : v = C.vertex (i + 1)
  · subst hv₂
    simp [hne.symm]
  · have : w v = 0 := by_contra fun h => (hi v h).elim hv₁ hv₂
    simp [this, hv₁, hv₂]

theorem eq_of_plane_eq {w : ℕ → ℝ} (hw : w ∈ S.conePoints) {i : ℤ} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : C.plane w = a * Complex.exp (C.angle i * Complex.I) +
      b * Complex.exp (C.angle (i + 1) * Complex.I)) :
    w = a • (Pi.single (C.place i) 1 : ℕ → ℝ) + b • (Pi.single (C.place (i + 1)) 1 : ℕ → ℝ) := by
  obtain ⟨j, hj⟩ := C.exists_eq_add hw
  rw [hj]
  refine C.isFanLog_angle.eq_of_combination (hw.1 _) (hw.1 _) ha hb ?_
    (F := fun i => (Pi.single (C.place i) 1 : ℕ → ℝ)) fun i m => by simp [place]
  rw [← C.plane_single, ← C.plane_single, ← C.plane_add, ← hj, h]

/-- The plane is the cone over the circle. -/
theorem injOn_plane : InjOn C.plane S.conePoints := fun w hw w' hw' h => by
  obtain ⟨i, hi⟩ := C.exists_eq_add hw'
  rw [hi]
  refine C.eq_of_plane_eq hw (hw'.1 _) (hw'.1 _) ?_
  rw [h, ← C.plane_single, ← C.plane_single, ← C.plane_add, ← hi]

/-- The simplex over which a point of the plane lies is the one at its angle. -/
theorem support_eq_simplexAt {w : ℕ → ℝ} (hw : w ∈ S.conePoints) {r t : ℝ} (hr : 0 < r)
    (h : C.plane w = r * Complex.exp (t * Complex.I)) : S.support w = C.simplexAt t := by
  obtain ⟨i, rfl | hi⟩ := C.exists_angle t
  · have h₁ := C.eq_of_plane_eq hw (i := i) hr.le le_rfl (by rw [h]; simp)
    rw [C.simplexAt_angle]
    ext v
    rw [mem_support_of_conePoints hw, h₁]
    simp [Pi.single_apply, hr.ne']
  · have hg : C.angle (i + 1) - C.angle i ∈ Ioo 0 π := by simpa using C.isFanLog_angle.gap_mem i
    rw [C.simplexAt_of_mem hi]
    set A := C.angle i
    set B := C.angle (i + 1)
    have h₀ : 0 < Real.sin (B - A) := Real.sin_pos_of_pos_of_lt_pi hg.1 hg.2
    have h₁ : 0 < r * Real.sin (B - t) / Real.sin (B - A) := div_pos (mul_pos hr
      (Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hi.2) (by linarith [hi.1, hg.2]))) h₀
    have h₂ : 0 < r * Real.sin (t - A) / Real.sin (B - A) := div_pos (mul_pos hr
      (Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hi.1) (by linarith [hi.2, hg.2]))) h₀
    have key : (Real.sin (B - A) : ℂ) * Complex.exp (t * Complex.I) =
        Real.sin (B - t) * Complex.exp (A * Complex.I) +
          Real.sin (t - A) * Complex.exp (B * Complex.I) := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
          Real.sin_sub]
        ring
      · simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
          Real.sin_sub]
        ring
    have h₃ := C.eq_of_plane_eq hw (i := i) h₁.le h₂.le (by
      have h₀' : (Real.sin (B - A) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h₀.ne'
      change C.plane w = _ * Complex.exp (A * Complex.I) + _ * Complex.exp (B * Complex.I)
      rw [h]
      generalize Complex.exp (A * Complex.I) = x at key ⊢
      generalize Complex.exp (B * Complex.I) = y at key ⊢
      generalize Complex.exp (t * Complex.I) = z at key ⊢
      push_cast at key h₀' ⊢
      field_simp
      linear_combination r * key)
    ext v
    rw [mem_support_of_conePoints hw, h₃]
    have h₄ : (0 : ℝ) ≤ (Pi.single (C.place i) 1 : ℕ → ℝ) v := by
      rw [Pi.single_apply]
      split_ifs <;> norm_num
    have h₅ : (0 : ℝ) ≤ (Pi.single (C.place (i + 1)) 1 : ℕ → ℝ) v := by
      rw [Pi.single_apply]
      split_ifs <;> norm_num
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mem_insert, Finset.mem_singleton]
    rw [ne_eq, add_eq_zero_iff_of_nonneg (mul_nonneg h₁.le h₄) (mul_nonneg h₂.le h₅),
      mul_eq_zero_iff_left h₁.ne', mul_eq_zero_iff_left h₂.ne', not_and_or]
    simp [Pi.single_apply]

end CyclicOrder

variable {X : Type*} [TopologicalSpace X] {M : Stratification fullSpace 2 X} {k : X → Σ i, L i}
  {b : X → ℕ → ℝ} {x : X} {U : Set X}

/-- On the open set `U` the functions `b` are coordinates of the stratified surface `M` with labels
`k` as a cone over the decorated circle `S` with the cone point `x`, which keep the labels and the
orientations. -/
structure IsConeOn (M : Stratification fullSpace 2 X) (k : X → Σ i, L i) (S : StratifiedComplex L 2)
    (b : X → ℕ → ℝ) (x : X) (U : Set X) : Prop where
  isOpen : IsOpen U
  mem : x ∈ U
  continuousOn : ContinuousOn b U
  injOn : InjOn b U
  apply_self : b x = 0
  mem_conePoints : ∀ y ∈ U, b y ∈ S.conePoints
  label_eq : ∀ y ∈ U, y ≠ x → S.label (S.support (b y)) = some (k y)
  wall : ∀ y ∈ U, ∀ a, S.support (b y) = {a} → S.IsTop {a} →
    M.HasTopCoordinates 1 (-S.orient {a}) (fun z => ![b z a]) y
  edge : ∀ y ∈ U, ∀ a c, a < c → S.support (b y) = {a, c} →
    M.orientation.HasSign (S.orient {a, c}) (fun z => ![b z a, b z c]) y

namespace IsConeOn

theorem mono (h : IsConeOn M k S b x U) {V : Set X} (hV : IsOpen V) (hx : x ∈ V) (hVU : V ⊆ U) :
    IsConeOn M k S b x V where
  isOpen := hV
  mem := hx
  continuousOn := h.continuousOn.mono hVU
  injOn := h.injOn.mono hVU
  apply_self := h.apply_self
  mem_conePoints y hy := h.mem_conePoints y (hVU hy)
  label_eq y hy := h.label_eq y (hVU hy)
  wall y hy := h.wall y (hVU hy)
  edge y hy := h.edge y (hVU hy)

theorem exists_chart (h : IsConeOn M k S b x U) :
    ∃ e : OpenPartialHomeomorph X ℂ, e.source = U ∧ ⇑e = fun y => C.plane (b y) := by
  have hplane : Continuous C.plane := continuous_finsetSum _ fun i _ =>
    (Complex.continuous_ofReal.comp (continuous_apply _)).mul continuous_const
  have hc : ContinuousOn (fun y => C.plane (b y)) U := hplane.comp_continuousOn h.continuousOn
  have hi : InjOn (fun y => C.plane (b y)) U := C.injOn_plane.comp h.injOn h.mem_conePoints
  have : Nonempty X := ⟨x⟩
  refine exists_openPartialHomeomorph_of_isOpenEmbedding h.isOpen
    (.of_continuous_injective_isOpenMap (continuousOn_iff_continuous_domRestrict.1 hc)
      (injOn_iff_injective.1 hi) (TopManifold.isOpenMap_of_injective_of_euclidean_charts (n := 2)
        (fun y => ?_) (fun y =>
        ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, trivial⟩)
        (continuousOn_iff_continuous_domRestrict.1 hc) (injOn_iff_injective.1 hi)))
  obtain ⟨φ, hφ⟩ := exists_euclideanChart M.orientation y.1
  have : Nonempty U := ⟨y⟩
  exact ⟨(h.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans φ,
    trivial, hφ⟩

theorem card_le_two {w : ℕ → ℝ} (hw : w ∈ S.conePoints) : (S.support w).card ≤ 2 := by
  rcases hw.2.2 with rfl | hf
  · simp [support]
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hf
    have h1 := S.card_le hy
    have h2 := y.1.is_le
    omega

/-- Near a point over the interior of an edge there are only such points. -/
theorem eventually_support_eq (h : IsConeOn M k S b x U) {y : X} (hy : y ∈ U) {s : Finset ℕ}
    (hs : S.support (b y) = s) (hc : s.card = 2) : ∀ᶠ z in 𝓝 y, S.support (b z) = s := by
  have h1 : ∀ᶠ z in 𝓝 y, ∀ v ∈ s, b z v ≠ 0 := by
    refine (Filter.eventually_all_finset s).2 fun v hv => ?_
    have hc : ContinuousAt (fun z => b z v) y :=
      ((continuous_apply v).comp_continuousOn h.continuousOn).continuousAt (h.isOpen.mem_nhds hy)
    exact hc.eventually_ne ((mem_support_of_conePoints (h.mem_conePoints y hy)).1 (hs ▸ hv))
  filter_upwards [h1, h.isOpen.mem_nhds hy] with z hz hzU
  have hzc := h.mem_conePoints z hzU
  exact (Finset.eq_of_subset_of_card_le (fun v hv => (mem_support_of_conePoints hzc).2 (hz v hv))
    ((card_le_two hzc).trans hc.ge)).symm

theorem plane_eq {w : ℕ → ℝ} (hw : w ∈ S.conePoints) {i : ℕ}
    (hs : S.support w = {C.vertex i, C.vertex (i + 1)}) : C.plane w =
      w (C.vertex i) * Complex.exp (C.angle i * Complex.I) +
        w (C.vertex (i + 1)) * Complex.exp (C.angle (i + 1) * Complex.I) := by
  have hne := C.vertex_ne_succ i
  have h₁ := C.place_natCast (i + 1)
  push_cast at h₁
  have h₂ := C.plane_single (i + 1) (w (C.vertex (i + 1)))
  rw [h₁] at h₂
  have h₃ := C.plane_single i (w (C.vertex i))
  rw [C.place_natCast] at h₃
  rw [← h₂, ← h₃, ← C.plane_add]
  congr 1
  funext v
  by_cases hv₁ : v = C.vertex i
  · subst hv₁
    simp [hne]
  by_cases hv₂ : v = C.vertex (i + 1)
  · subst hv₂
    simp [hne.symm]
  · have : w v = 0 := by_contra fun h => by
      have := (mem_support_of_conePoints hw).2 h
      rw [hs] at this
      simp [hv₁, hv₂] at this
    simp [this, hv₁, hv₂]

/-- The chart preserves the orientation over the edges. -/
theorem hasSign_of_support_eq (h : IsConeOn M k S b x U) {y : X} (hy : y ∈ U) {i : ℕ}
    (hs : S.support (b y) = {C.vertex i, C.vertex (i + 1)}) :
    M.orientation.HasSign 1 (fun z => toFin (C.plane (b z))) y := by
  have hne := C.vertex_ne_succ i
  have hnear := h.eventually_support_eq hy hs (Finset.card_pair hne)
  set E := Complex.exp (C.angle i * Complex.I)
  set E' := Complex.exp (C.angle (i + 1) * Complex.I)
  have hdet : 0 < (starRingEnd ℂ E * E').im := by
    have hg : C.angle (i + 1) - C.angle i ∈ Ioo 0 π := by simpa using C.isFanLog_angle.gap_mem i
    have : starRingEnd ℂ E * E' = Complex.exp ((C.angle (i + 1) - C.angle i : ℝ) * Complex.I) := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp
      ring
    rw [this, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi hg.1 hg.2
  have ho := C.orient_edge i
  have hval {a c : ℕ} {A B : ℂ} (hz : ∀ z, S.support (b z) = {C.vertex i, C.vertex (i + 1)} →
      z ∈ U → C.plane (b z) = b z a * A + b z c * B) :
      (fun z => toFin (C.plane (b z))) =ᶠ[𝓝 y]
        (fun w => 0 + planeMap A B w) ∘ fun z => ![b z a, b z c] := by
    filter_upwards [hnear, h.isOpen.mem_nhds hy] with z hz' hzU
    rw [hz z hz' hzU, Function.comp_apply, zero_add, planeMap_apply, toFin_apply]
    simp
  rcases hne.lt_or_gt with hlt | hlt
  · rw [if_pos hlt] at ho
    have h₁ := h.edge y hy _ _ hlt hs
    rw [ho] at h₁
    have h₂ := h₁.comp (τ := 1) (hasLocalDegree_add (σ := 1) (A := planeMap E E') (by
      rw [det_planeMap, sign_one, one_mul]; exact hdet) 0 _)
    exact h₂.congr (hval fun z hz hzU => plane_eq C (h.mem_conePoints z hzU) hz)
  · rw [if_neg hlt.not_gt] at ho
    have h₁ := h.edge y hy _ _ hlt (hs.trans (Finset.pair_comm _ _))
    rw [Finset.pair_comm, ho] at h₁
    have h₂ := h₁.comp (τ := -1) (hasLocalDegree_add (σ := -1) (A := planeMap E' E) (by
      rw [det_planeMap]
      simp [sign] at hdet ⊢
      linarith) 0 _)
    exact h₂.congr (hval fun z hz hzU => (plane_eq C (h.mem_conePoints z hzU) hz).trans
      (add_comm _ _))

/-- The chart preserves the orientation at the cone point. -/
theorem hasSign (h : IsConeOn M k S b x U) :
    M.orientation.HasSign 1 (fun y => toFin (C.plane (b y))) x := by
  obtain ⟨e, heU, he⟩ := h.exists_chart C
  have hc : ContinuousOn (fun y => toFin (C.plane (b y))) U :=
    toFin.continuous.comp_continuousOn (by rw [← heU, ← he]; exact e.continuousOn)
  have hi : InjOn (fun y => toFin (C.plane (b y))) U :=
    toFin.injective.comp_injOn (by rw [← heU, ← he]; exact e.injOn)
  obtain ⟨σ, hσ⟩ := MaximalAtlas.exists_hasSign (a := M.orientation) h.isOpen hc hi h.mem
  have hx : x ∈ e.source := heU ▸ h.mem
  have hex : e x = 0 := by
    rw [he]
    simp [h.apply_self, CyclicOrder.plane]
  obtain ⟨t, ht⟩ := C.exists_simplexAt_eq 0
  have h₁ : Tendsto (fun r : ℝ => r * Complex.exp (t * Complex.I)) (𝓝[>] 0) (𝓝 (e x)) := by
    have : Continuous fun r : ℝ => r * Complex.exp (t * Complex.I) := by fun_prop
    simpa [hex] using this.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))
  have h₂ : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [ContinuousAt, e.left_inv hx] using e.symm.continuousAt (e.map_source hx)
  obtain ⟨r, hr, hrt, hrσ⟩ := (eventually_mem_nhdsWithin.and
    ((h₁.eventually (e.open_target.mem_nhds (e.map_source hx))).and (h₁.eventually (h₂.eventually
      (hσ.eventually h.isOpen hc hi le_rfl h.mem))))).exists
  have hy : e.symm (r * Complex.exp (t * Complex.I)) ∈ U := heU ▸ e.map_target hrt
  have h₃ : C.plane (b (e.symm (r * Complex.exp (t * Complex.I)))) =
      r * Complex.exp (t * Complex.I) := (congrFun he _).symm.trans (e.right_inv hrt)
  rwa [hrσ.unique le_rfl (h.hasSign_of_support_eq C hy
    ((C.support_eq_simplexAt (h.mem_conePoints _ hy) hr h₃).trans ht))] at hσ

variable {S' : StratifiedComplex L 2} (C' : CyclicOrder S') {b' : X → ℕ → ℝ}

/-- The change between two such charts preserves the orientation. -/
theorem isOrientationPreservingAt (h : IsConeOn M k S b x U) (h' : IsConeOn M k S' b' x U)
    {e : OpenPartialHomeomorph X ℂ} (heU : e.source = U) (he : ⇑e = fun y => C.plane (b y)) :
    IsOrientationPreservingAt (fun z => C'.plane (b' (e.symm z))) 0 := by
  obtain ⟨e', heU', he'⟩ := h'.exists_chart C'
  have hx : x ∈ e.source := heU ▸ h.mem
  have hex : e x = 0 := by
    rw [he]
    simp [h.apply_self, CyclicOrder.plane]
  set φ : ℂ → ℂ := fun z => C'.plane (b' (e.symm z))
  have hφ : φ = e' ∘ e.symm := by rw [he']; rfl
  have hmaps : MapsTo e.symm e.target e'.source := fun z hz => by
    rw [heU', ← heU]
    exact e.map_target hz
  have hc : ContinuousOn φ e.target := by
    rw [hφ]
    exact e'.continuousOn.comp e.continuousOn_symm hmaps
  have hi : InjOn φ e.target := by
    rw [hφ]
    exact e'.injOn.comp e.symm.injOn hmaps
  have h0 : (0 : ℂ) ∈ e.target := hex ▸ e.map_source hx
  by_contra hn
  have h₁ := hasLocalDegree_of_localSign e.open_target hc hi h0 (σ := -1) (by
    rw [Complex.localSign, if_neg hn]
    simp [sign])
  have h₂ := h.hasSign C
  have h₃ : C.plane (b x) = 0 := by simpa [he] using hex
  have h₄ := h₂.comp (τ := -1) (r := toFin ∘ φ ∘ toFin.symm) (by rwa [h₃])
  have h₅ := (h₄.congr (q' := fun y => toFin (C'.plane (b' y))) (by
    filter_upwards [h.isOpen.mem_nhds h.mem] with y hy
    have : e.symm (C.plane (b y)) = y := by
      have := e.left_inv (heU ▸ hy : y ∈ e.source)
      rwa [he] at this
    simp [φ, this])).unique le_rfl (h'.hasSign C')
  exact absurd h₅ (by decide)

variable {C C'}

/-- The change between two such charts gives a map of degree one between the circles that keeps the
labels. -/
theorem exists_isLift (h : IsConeOn M k S b x U) (h' : IsConeOn M k S' b' x U) {V : Set X}
    (hV : V ∈ 𝓝 x) : ∃ F, C.IsLift C' F ∧ ∀ t, ∃ y ∈ V, y ∈ U ∧ S.support (b y) = C.simplexAt t ∧
      S'.support (b' y) = C'.simplexAt (F t) := by
  obtain ⟨e, heU, he⟩ := h.exists_chart C
  have hx : x ∈ e.source := heU ▸ h.mem
  have hex : e x = 0 := by
    rw [he]
    simp [h.apply_self, CyclicOrder.plane]
  have hV' : e.target ∩ e.symm ⁻¹' V ∈ 𝓝 (0 : ℂ) := by
    rw [← hex]
    refine inter_mem (e.open_target.mem_nhds (e.map_source hx))
      ((e.symm.continuousAt (e.map_source hx)).preimage_mem_nhds ?_)
    rwa [e.left_inv hx]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV'
  obtain ⟨r, ⟨F, hF, hF1, hFφ⟩, hr⟩ := ((h.isOrientationPreservingAt C C' h' heU
    he).eventually_lift.and (Ioo_mem_nhdsGT hε)).exists
  have key (t : ℝ) : ∃ y ∈ V, y ∈ U ∧ y ≠ x ∧ S.support (b y) = C.simplexAt t ∧
      S'.support (b' y) = C'.simplexAt (F t) := by
    obtain ⟨hz, hzV⟩ := hball (show (r : ℂ) * Complex.exp (t * Complex.I) ∈ Metric.ball 0 ε by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le]
      exact hr.2)
    have hy : e.symm (r * Complex.exp (t * Complex.I)) ∈ U := heU ▸ e.map_target hz
    have h₃ : C.plane (b (e.symm (r * Complex.exp (t * Complex.I)))) =
        r * Complex.exp (t * Complex.I) := (congrFun he _).symm.trans (e.right_inv hz)
    obtain ⟨ρ, hρ, h₄⟩ := hFφ t
    have h₅ : e.symm 0 = x := by rw [← hex, e.left_inv hx]
    rw [zero_add, h₅, h'.apply_self, show C'.plane 0 = 0 by simp [CyclicOrder.plane],
      zero_add] at h₄
    refine ⟨_, hzV, hy, fun hyx => ?_, C.support_eq_simplexAt (h.mem_conePoints _ hy) hr.1 h₃,
      C'.support_eq_simplexAt (h'.mem_conePoints _ hy) hρ h₄⟩
    rw [hyx, h.apply_self, show C.plane 0 = 0 by simp [CyclicOrder.plane]] at h₃
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') (Complex.exp_ne_zero _) h₃.symm
  refine ⟨F, ⟨hF, hF1, fun t => ?_⟩, fun t => ?_⟩
  · obtain ⟨y, -, hy, hyx, h₁, h₂⟩ := key t
    rw [← h₁, ← h₂, h.label_eq y hy hyx, h'.label_eq y hy hyx]
  · obtain ⟨y, hyV, hy, -, h₁, h₂⟩ := key t
    exact ⟨y, hyV, hy, h₁, h₂⟩

/-- An increasing function has the local degree one. -/
theorem hasLocalDegree_of_strictMonoOn {f : ℝ → ℝ} {s : Set ℝ} {v : Fin 1 → ℝ}
    (hf : StrictMonoOn f s) (hc : ContinuousOn f s) (hs : s ∈ 𝓝 (v 0)) :
    HasLocalDegree 1 (fun w _ => f (w 0)) v := by
  let Λ : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  refine ⟨ContinuousLinearEquiv.refl ℝ _, by simp [sign_one, ContinuousLinearMap.det],
    (isOrientationPreservingAt_conj_iff Λ).1 ?_⟩
  exact (hf.isOrientationPreservingAt hc hs :)

theorem eq_smul_single {w : ℕ → ℝ} (hw : w ∈ S.conePoints) {a : ℕ} (hs : S.support w = {a}) :
    w = w a • (Pi.single a 1 : ℕ → ℝ) := by
  funext v
  by_cases hv : v = a
  · subst hv
    simp
  · have : w v = 0 := by_contra fun h => hv (Finset.mem_singleton.1
      (hs ▸ (mem_support_of_conePoints hw).2 h))
    simp [this, hv]

theorem exists_support_eq_singleton {w : ℕ → ℝ} {z : Σ i, L i}
    (hz : S.label (S.support w) = some z) (h2 : z.1 = 2) : ∃ a, S.support w = {a} := by
  have h₁ := S.card_le hz
  rw [h2] at h₁
  have h₂ := (nonempty_of_mem_faces
    (show S.support w ∈ S.faces by rw [mem_faces, hz]; rfl)).card_pos
  exact Finset.card_eq_one.1 (by change _ + 2 ≤ 2 + 1 at h₁; omega)

theorem exists_vertex_eq (C : CyclicOrder S) {a : ℕ} (ha : {a} ∈ S.faces) :
    ∃ i < C.size, C.vertex i = a := by
  obtain ⟨i, hi, h | h⟩ := (C.isSome_label {a}).1 ha
  · exact ⟨i, hi, (Finset.singleton_injective h).symm⟩
  · exact ⟨i, hi, Finset.mem_singleton.1 (h ▸ by simp)⟩

theorem plane_eq_of_singleton (C : CyclicOrder S) {w : ℕ → ℝ} (hw : w ∈ S.conePoints) {i : ℕ}
    (hs : S.support w = {C.vertex i}) :
    C.plane w = w (C.vertex i) * Complex.exp (C.angle i * Complex.I) := by
  conv_lhs => rw [eq_smul_single hw hs]
  have := C.plane_single i (w (C.vertex i))
  rwa [C.place_natCast] at this

/-- Two families of such coordinates have the same signs on the walls. -/
theorem orient_eq (C : CyclicOrder S) (C' : CyclicOrder S') (h : IsConeOn M k S b x U)
    (h' : IsConeOn M k S' b' x U) (hk : ∀ y ∈ M.stratum 1, (k y).1 = 2) :
    ∀ᶠ y in 𝓝 x, ∀ a a', S.support (b y) = {a} → S'.support (b' y) = {a'} → S.IsTop {a} →
      S'.orient {a'} = S.orient {a} := by
  obtain ⟨e, heU, he⟩ := h.exists_chart C
  obtain ⟨e', heU', he'⟩ := h'.exists_chart C'
  have hx : x ∈ e.source := heU ▸ h.mem
  have hex : e x = 0 := by
    rw [he]
    simp [h.apply_self, CyclicOrder.plane]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (hex ▸ e.map_source hx))
  have hball' : Metric.ball (0 : ℂ) ε ∈ 𝓝 (e x) := by
    rw [hex]
    exact Metric.ball_mem_nhds _ hε
  filter_upwards [h.isOpen.mem_nhds h.mem, (e.continuousAt hx).preimage_mem_nhds hball']
    with y hyU hyε a a' ha ha' htop
  obtain ⟨i, -, rfl⟩ := exists_vertex_eq C htop.mem_faces
  have hby := h.mem_conePoints y hyU
  have hey := plane_eq_of_singleton C hby ha
  set s₀ := b y (C.vertex i)
  set E := Complex.exp (C.angle i * Complex.I)
  have hE : ‖E‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hs₀ : 0 < s₀ := lt_of_le_of_ne (hby.1 _) fun h0 =>
    (mem_support_of_conePoints hby).1 (ha ▸ Finset.mem_singleton_self _) h0.symm
  have hs₀ε : s₀ < ε := by
    have := mem_ball_zero_iff.1 hyε
    rwa [show e y = s₀ * E from (congrFun he y).trans hey, norm_mul, hE, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hs₀.le] at this
  -- the ray through `y`
  let γ : ℝ → X := fun s => e.symm (s * E)
  have htarget : ∀ s ∈ Ico 0 ε, (s : ℂ) * E ∈ e.target := fun s hs => hball (by
    rw [mem_ball_zero_iff, norm_mul, hE, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact hs.2)
  have hγU : ∀ s ∈ Ico 0 ε, γ s ∈ U := fun s hs => heU ▸ e.map_target (htarget s hs)
  have hγb : ∀ s ∈ Ico 0 ε, b (γ s) = s • (Pi.single (C.vertex i) 1 : ℕ → ℝ) := fun s hs => by
    have := C.eq_of_plane_eq (h.mem_conePoints _ (hγU s hs)) (i := i) hs.1 le_rfl (by
      rw [← show e (γ s) = C.plane (b (γ s)) from congrFun he _, e.right_inv (htarget s hs)]
      simp [E])
    simpa [C.place_natCast] using this
  have hJ : ∀ s ∈ Ioo 0 ε, ∃ j < C'.size, S'.support (b' (γ s)) = {C'.vertex j} := fun s hs => by
    have hs' := Ioo_subset_Ico_self hs
    have hsup : S.support (b (γ s)) = {C.vertex i} := by
      ext v
      rw [mem_support_of_conePoints (h.mem_conePoints _ (hγU s hs')), hγb s hs']
      simp [Pi.single_apply, hs.1.ne']
    have hne : γ s ≠ x := fun hγx => by
      rw [hγx, h.apply_self] at hsup
      simp [support] at hsup
    have h₁ := h'.label_eq _ (hγU s hs') hne
    have h₂ := h.label_eq _ (hγU s hs') hne
    obtain ⟨z, hz, hz2⟩ := htop
    rw [hsup, hz] at h₂
    obtain ⟨a, ha⟩ := exists_support_eq_singleton h₁ (by
      rw [← Option.some_inj.1 h₂]
      exact Fin.ext (by rw [Finset.card_singleton] at hz2; change (z.1 : ℕ) = 2; omega))
    obtain ⟨j, hj, rfl⟩ := exists_vertex_eq C' (a := a) (by rw [← ha, mem_faces, h₁]; rfl)
    exact ⟨j, hj, ha⟩
  let p : ℝ → ℂ := fun s => C'.plane (b' (γ s))
  have hpe : p = e' ∘ γ := by rw [he']; rfl
  have hpc : ContinuousOn p (Ico 0 ε) := by
    rw [hpe]
    exact e'.continuousOn.comp (e.continuousOn_symm.comp (by fun_prop) htarget)
      fun s hs => heU' ▸ hγU s hs
  have hp0 : p 0 = 0 := by
    have : γ 0 = x := by
      show e.symm ((0 : ℝ) * E) = x
      rw [Complex.ofReal_zero, zero_mul, ← hex, e.left_inv hx]
    simp [p, this, h'.apply_self, CyclicOrder.plane]
  have hpi : InjOn p (Ico 0 ε) := fun s hs t ht hst => by
    have h₁ := h'.injOn (hγU s hs) (hγU t ht) (C'.injOn_plane (h'.mem_conePoints _ (hγU s hs))
      (h'.mem_conePoints _ (hγU t ht)) hst)
    have h₂ := congrArg b h₁
    rw [hγb s hs, hγb t ht] at h₂
    simpa using congrFun h₂ (C.vertex i)
  -- it keeps its direction in the other coordinates
  have hpne : ∀ s ∈ Ioo 0 ε, p s ≠ 0 := fun s hs h0 =>
    hs.1.ne' (hpi (Ioo_subset_Ico_self hs) ⟨le_rfl, hε⟩ (h0.trans hp0.symm))
  have hD : MapsTo (fun s => p s / ‖p s‖) (Ioo 0 ε)
      ((fun j : ℕ => Complex.exp (C'.angle j * Complex.I)) '' Iio C'.size) := fun s hs => by
    obtain ⟨j, hj, hs'⟩ := hJ s hs
    have h₁ := plane_eq_of_singleton C' (h'.mem_conePoints _ (hγU s (Ioo_subset_Ico_self hs))) hs'
    refine ⟨j, hj, ?_⟩
    have h₂ := hpne s hs
    simp only [p] at h₂ ⊢
    rw [h₁] at h₂ ⊢
    have h₃ := (mul_ne_zero_iff.1 h₂).1
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg
      ((h'.mem_conePoints _ (hγU s (Ioo_subset_Ico_self hs))).1 _), mul_div_cancel_left₀ _ h₃]
  have hconst : ∀ s ∈ Ioo 0 ε, ∀ t ∈ Ioo 0 ε, p s / ‖p s‖ = p t / ‖p t‖ := fun s hs t ht =>
    isPreconnected_Ioo.constant_of_mapsTo (((finite_Iio C'.size).image _).isDiscrete)
      ((hpc.mono Ioo_subset_Ico_self).div (Complex.continuous_ofReal.comp_continuousOn
        (hpc.mono Ioo_subset_Ico_self).norm) fun s hs => by simpa using hpne s hs) hD hs ht
  have hfi : InjOn (fun s => ‖p s‖) (Ico 0 ε) := fun s hs t ht hst => by
    replace hst : ‖p s‖ = ‖p t‖ := hst
    rcases hs.1.eq_or_lt with rfl | hs0
    · refine hpi hs ht (hp0.trans (norm_eq_zero.1 ?_).symm)
      rw [← hst, hp0, norm_zero]
    rcases ht.1.eq_or_lt with rfl | ht0
    · refine hpi hs ht ((norm_eq_zero.1 ?_).trans hp0.symm)
      rw [hst, hp0, norm_zero]
    refine hpi hs ht ?_
    have h₁ := hconst s ⟨hs0, hs.2⟩ t ⟨ht0, ht.2⟩
    have h₃ : (‖p t‖ : ℂ) ≠ 0 := by simpa using hpne t ⟨ht0, ht.2⟩
    rw [hst] at h₁
    exact (div_left_inj' h₃).1 h₁
  have hs₁ : (s₀ + ε) / 2 < ε := by linarith
  have hsub : Icc 0 ((s₀ + ε) / 2) ⊆ Ico 0 ε := fun s hs => ⟨hs.1, hs.2.trans_lt hs₁⟩
  have hmono : StrictMonoOn (fun s => ‖p s‖) (Icc 0 ((s₀ + ε) / 2)) :=
    ContinuousOn.strictMonoOn_of_injOn_Icc (by linarith) (by simp [hp0]) (hpc.norm.mono hsub)
      (hfi.mono hsub)
  have hcont {b : X → ℕ → ℝ} (hb : ContinuousOn b U) {a : ℕ} (ha : 0 < b y a) :
      ∀ᶠ z in 𝓝 y, 0 < b z a :=
    (((continuous_apply a).comp_continuousOn hb).continuousAt (h.isOpen.mem_nhds hyU)).eventually
      (lt_mem_nhds ha)
  have hby' := h'.mem_conePoints y hyU
  have hpos' : 0 < b' y a' := lt_of_le_of_ne (hby'.1 _) fun h0 =>
    (mem_support_of_conePoints hby').1 (ha' ▸ Finset.mem_singleton_self _) h0.symm
  have hyx {z : X} (hz : 0 < b z (C.vertex i)) : z ≠ x := fun h0 => by
    rw [h0, h.apply_self] at hz
    exact lt_irrefl _ hz
  have h₁ := (h.wall y hyU _ ha htop).change (τ := 1) (k := fun w _ => ‖p (w 0)‖)
    (q' := fun z => ![b' z a']) (hasLocalDegree_of_strictMonoOn hmono (hpc.norm.mono hsub)
      (Icc_mem_nhds hs₀ (by change s₀ < _; linarith))) (by
    filter_upwards [h.isOpen.mem_nhds hyU, hcont h.continuousOn hs₀, hcont h'.continuousOn hpos']
      with z hzU hz hz' hzM
    have h₂ := h.label_eq z hzU (hyx hz)
    have h₃ := h'.label_eq z hzU (hyx hz)
    have hzc := h.mem_conePoints z hzU
    have hzc' := h'.mem_conePoints z hzU
    obtain ⟨c, hc⟩ := exists_support_eq_singleton h₂ (hk z hzM)
    obtain ⟨c', hc'⟩ := exists_support_eq_singleton h₃ (hk z hzM)
    obtain rfl := Finset.mem_singleton.1 (hc ▸ (mem_support_of_conePoints hzc).2 hz.ne')
    obtain rfl := Finset.mem_singleton.1 (hc' ▸ (mem_support_of_conePoints hzc').2 hz'.ne')
    have h₄ : γ (b z (C.vertex i)) = z := by
      have := e.left_inv (heU ▸ hzU : z ∈ e.source)
      rwa [show e z = b z (C.vertex i) * E from (congrFun he z).trans
        (plane_eq_of_singleton C hzc hc)] at this
    obtain ⟨j, -, rfl⟩ := exists_vertex_eq C' (a := a') (by rw [← hc', mem_faces, h₃]; rfl)
    funext l
    have h₅ : p (b z (C.vertex i)) = b' z (C'.vertex j) * Complex.exp (C'.angle j * Complex.I) := by
      simp only [p, h₄]
      exact plane_eq_of_singleton C' hzc' hc'
    simp only [Matrix.cons_val_zero, h₅, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hz'.le]
    fin_cases l
    rfl)
  obtain ⟨z, hz, hz2⟩ := htop
  have hkz : k y = z := by
    have h₂ := h.label_eq y hyU (hyx hs₀)
    rw [ha, hz] at h₂
    exact (Option.some_inj.1 h₂).symm
  obtain ⟨_, h₃⟩ := h'.wall y hyU a' ha' ⟨z, by rw [← ha', h'.label_eq y hyU (hyx hs₀), hkz], by
    rwa [Finset.card_singleton] at hz2 ⊢⟩
  obtain ⟨hy1, h₁⟩ := h₁
  have h₄ := MaximalAtlas.HasSign.unique (a := M.strataAtlas 1) (x := ⟨y, hy1⟩)
    (q := fun z => ![b' z a']) smoothGroupoid_le_degreeGroupoid h₃ h₁
  rwa [mul_one, neg_inj] at h₄

/-- **Germs of cones.**  Decorated circles are equivalent if a stratified surface is a cone over
both at one point. -/
theorem equivalent {src tgt : L 2 → L 3} (h : IsConeOn M k S b x U) (h' : IsConeOn M k S' b' x U)
    (hk : ∀ y ∈ M.stratum 1, (k y).1 = 2) (C : CyclicOrder S) (hC' : C'.IsColoured src tgt) :
    Equivalent S S' := by
  obtain ⟨F, hF, hFy⟩ := h.exists_isLift (C := C) (C' := C') h' (h.orient_eq C C' h' hk)
  obtain ⟨G, hG, -⟩ := h'.exists_isLift (C := C') (C' := C) h univ_mem
  refine C.equivalent_of_isLift hC' hF hG fun t u ht => ?_
  obtain ⟨y, hy, -, h₁, h₂⟩ := hFy t
  have ht' := (hF.label_eq t).trans ht
  rw [← h₁] at ht ⊢
  rw [← h₂] at ht' ⊢
  obtain ⟨a, ha⟩ := exists_support_eq_singleton ht rfl
  obtain ⟨a', ha'⟩ := exists_support_eq_singleton ht' rfl
  rw [ha, ha']
  exact hy a a' ha ha' ⟨_, ha ▸ ht, rfl⟩

end IsConeOn

end DefectTQFT.StratifiedComplex
