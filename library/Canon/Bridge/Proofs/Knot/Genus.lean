/-
Seifert surfaces and the genus of knots in the two parts of the library.
-/
import Canon.Bridge.Proofs.Knot.SeifertGenus
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Lemmas.Knot.OrientedSpanSurface
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.SeifertEdgeAnnulus
import Canon.Other.Proofs.Knot.Genus

/-!
# Seifert surfaces and the genus in periods `2π` and one

Every Seifert surface of a knot of `ℝ³` carries, with a suitable normal field, the structure of a
`Canon.SeifertSurface` of the period-one form of the knot; with `Knot.genus_le_of_hasGenus` this
makes the genus of a knot, also of the 3-sphere, the Seifert genus of the period-one form.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace Matrix

namespace Knot

namespace Link

variable {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The function whose zero set is a surface in a chart, scaled so that its differential at a
point is the pairing with the unit normal there. -/
theorem exists_normal_equation
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {x n : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ φ.source) (hn : ‖n‖ = 1) {c : ℝ}
    (h : ∀ v, ⟪n, v⟫ = fderiv ℝ φ x v 0 * c) :
    ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffOn ℝ ∞ f φ.source ∧ (∀ y, f y = 0 ↔ φ y 0 = 0) ∧
      (∀ v, fderiv ℝ f x v = ⟪n, v⟫) ∧ 0 < fderiv ℝ f x n := by
  have hnn : ⟪n, n⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hc : c ≠ 0 := by
    rintro rfl
    rw [h, mul_zero] at hnn
    exact zero_ne_one hnn
  have hd : ∀ v, fderiv ℝ (fun y => c * φ y 0) x v = ⟪n, v⟫ := fun v => by
    rw [((hasFDerivAt_chart_zero hφ hx).const_mul c).fderiv, h, mul_comm]
    rfl
  refine ⟨fun y => c * φ y 0, contDiffOn_const.mul ?_, fun y => by simp [hc], hd, ?_⟩
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn
      (contMDiffOn_of_mem_maximalAtlas hφ).contDiffOn
  · rw [hd, hnn]
    exact one_pos

/-- A surface with edge the knot, oriented so that the knot runs as its boundary, has near a point
of the knot an equation and an inequality with the signs that a Seifert surface of period one
asks for. -/
theorem exists_edge_equations {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface k F ν) (t : ℝ) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ k 0 t ∈ U ∧ ∃ f g : EuclideanSpace ℝ (Fin 3) →
        ℝ, ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ g U ∧
      F ∩ U = {y ∈ U | f y = 0 ∧ 0 ≤ g y} ∧ g (k 0 t) = 0 ∧
      0 < fderiv ℝ f (k 0 t) (ν (k 0 t)) ∧
      (∀ v, ⟪ν (k 0 t), v⟫ = 0 → fderiv ℝ f (k 0 t) v = 0) ∧
      0 < fderiv ℝ g (k 0 t) (cross (ν (k 0 t)) (deriv (k 0) t)) := by
  have hmem : k 0 t ∈ k.carrier := mem_iUnion.2 ⟨0, t, rfl⟩
  obtain ⟨φ, hφ, hp, hF, hC⟩ := h.2.2.1 _ hmem
  set p := k 0 t with hpdef
  set n := ν p
  set ℓ := deriv (k 0) t
  set u := cross n ℓ
  have hn : ‖n‖ = 1 := h.2.2.2.2.1 p (h.apply_mem 0 t)
  have hy := chart_mem_of_mem hC hp hmem
  have hray : ∀ j : Fin 3, j ≠ 0 → ∀ s : ℝ, 0 ≤ s →
      φ p + s • EuclideanSpace.single j (1 : ℝ) ∈
          {y : (EuclideanSpace ℝ (Fin 3)) | y 0 = 0 ∧ 0 ≤ y 1} := by
    intro j hj s hs
    refine ⟨by simp [hy.1, Ne.symm hj], ?_⟩
    fin_cases j <;> simp_all
  have hnc := inner_eq_mul_of_surface_chart (a := n) hφ hF hp (hray 1 (by decide))
    (hray 2 (by decide)) fun γ w hγ h0 hw => by
      have := (h.2.2.2.2.2 γ w hγ hw).1
      rwa [h0] at this
  obtain ⟨f, hf, hf0, hfd, hfn⟩ := exists_normal_equation hφ hp hn hnc
  have hu0 : fderiv ℝ φ p u 0 = 0 := by
    have h0 := hnc u
    rw [real_inner_comm, inner_cross_left] at h0
    refine (mul_eq_zero.1 h0.symm).resolve_right fun hc => ?_
    have := hnc n
    rw [hc, mul_zero, real_inner_self_eq_norm_sq, hn, one_pow] at this
    exact one_ne_zero this
  have hℓd : HasDerivAt (fun s => φ (k 0 s)) (fderiv ℝ φ p ℓ) t :=
    (differentiableAt_chart hφ hp).hasFDerivAt.comp_hasDerivAt t
      ((k.contDiff 0).differentiable (by simp) t).hasDerivAt
  have hℓ : ∀ j : Fin 3, j ≠ 2 → fderiv ℝ φ p ℓ j = 0 := by
    intro j hj
    refine ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hℓd).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [(k.contDiff 0).continuous.continuousAt.preimage_mem_nhds
      (φ.open_source.mem_nhds hp)] with s hs
    have := chart_mem_of_mem hC hs (mem_iUnion.2 ⟨0, s, rfl⟩)
    fin_cases j
    · exact this.1
    · exact this.2
    · exact absurd rfl hj
  have hℓe : fderiv ℝ φ p ℓ = fderiv ℝ φ p ℓ 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    conv_lhs => rw [eq_sum_single_three (fderiv ℝ φ p ℓ), hℓ 0 (by decide), hℓ 1 (by decide)]
    simp
  set a := fderiv ℝ φ p ℓ 2
  have ha : a ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hℓe
    refine k.deriv_ne_zero 0 t ?_
    change ℓ = 0
    rw [← fderiv_chart_symm_comp hφ hp ℓ, hℓe, map_zero]
  set e1 := fderiv ℝ φ.symm (φ p) (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  set e2 := fderiv ℝ φ.symm (φ p) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have he2 : ⟪u, e2⟫ = 0 := by
    have hz : a • e2 = ℓ := by rw [← map_smul, ← hℓe, fderiv_chart_symm_comp hφ hp ℓ]
    have := inner_cross_right n ℓ
    have h2 : ⟪u, ℓ⟫ = 0 := this
    rw [← hz, inner_smul_right] at h2
    exact (mul_eq_zero.1 h2).resolve_left ha
  obtain ⟨γ, δ, hδ, hγF, hγ0, hγ⟩ := exists_curve_of_chart hφ hF hp (hray 1 (by decide))
  have he1 : 0 ≤ ⟪u, e1⟫ := by
    have h1 := (h.2.2.2.2.2 γ _ hγF hγ).2 0 t hγ0
    rw [hγ0, ← neg_nonpos, ← inner_cross_eq_neg_det, inner_smul_right] at h1
    have hs : u = -cross ℓ n := by ext i; fin_cases i <;> simp [u, cross] <;> ring
    rw [hs, inner_neg_left]
    exact neg_nonneg.2 (nonpos_of_mul_nonpos_right h1 hδ)
  have hu : u = fderiv ℝ φ p u 1 • e1 + fderiv ℝ φ p u 2 • e2 := by
    conv_lhs => rw [← fderiv_chart_symm_comp hφ hp u, eq_sum_single_three (fderiv ℝ φ p u), hu0]
    simp [e1, e2]
  have huu : 0 < ⟪u, u⟫ := by
    have h0 : ⟪n, ℓ⟫ = 0 := by rw [hnc, hℓ 0 (by decide), zero_mul]
    rw [inner_cross_cross, h0, real_inner_self_eq_norm_sq n, hn]
    simpa using real_inner_self_pos.2 (k.deriv_ne_zero 0 t)
  have hpos : 0 < fderiv ℝ φ p u 1 := by
    have hexp : ⟪u, u⟫ = fderiv ℝ φ p u 1 * ⟪u, e1⟫ := by
      calc ⟪u, u⟫ = ⟪u, fderiv ℝ φ p u 1 • e1 + fderiv ℝ φ p u 2 • e2⟫ := by rw [← hu]
        _ = _ := by simp [inner_add_right, inner_smul_right, he2]
    rw [hexp] at huu
    exact pos_of_mul_pos_left huu he1
  refine ⟨φ.source, φ.open_source, hp, f, fun y => φ y 1, hf, ?_, ?_, hy.2, hfn,
    fun v hv => by rw [hfd, hv], ?_⟩
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp_contDiffOn
      (contMDiffOn_of_mem_maximalAtlas hφ).contDiffOn
  · ext y
    refine ⟨fun hy => ?_, fun ⟨hy, hy0, hy1⟩ => ⟨?_, hy⟩⟩
    · have := chart_mem_of_mem hF hy.2 hy.1
      exact ⟨hy.2, (hf0 y).2 this.1, this.2⟩
    · obtain ⟨z, ⟨hz, hzF⟩, hzy⟩ := hF.superset ⟨φ.map_source hy, (hf0 y).1 hy0, hy1⟩
      rwa [← φ.injOn hz hy hzy]
  · have hd : HasFDerivAt (fun y => φ y 1)
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp (fderiv ℝ φ p)) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp p
        (differentiableAt_chart hφ hp).hasFDerivAt
    rwa [hd.fderiv]

/-- Every Seifert surface of a knot is the carrier of a Seifert surface of its period-one form,
of the same genus. -/
theorem exists_other_of_isSeifertSurface {F : Set (EuclideanSpace ℝ (Fin 3))} {g : ℕ}
    (hF : IsSeifertSurface k F)
    (hg : Surface.IsOfType F g 1 0) :
    ∃ S : Canon.SeifertSurface k.toPeriodOne, S.carrier = F ∧ S.HasGenus g := by
  obtain ⟨ν, hν⟩ := hF.exists_isOrientedSurface hg
  have hsm := hν.2.2.2.1
  refine ⟨{
    carrier := F
    normal := ν
    numComponents_pos := one_pos
    isCompact := hF.isCompact
    isConnected := hF.isConnected
    image_subset := by
      rw [image_toPeriodOne]
      exact fun p hp => (hF.2.2 p hp).mem hp
    continuousOn_normal := hsm.continuous.continuousOn
    norm_normal := hν.2.2.2.2.1
    exists_chart := fun x hx hxK => by
      rw [image_toPeriodOne] at hxK
      obtain ⟨φ, hφ, hp, hs⟩ := hF.2.1 x ⟨hx, hxK⟩
      have hy := chart_mem_of_mem hs hp hx
      have hnc := inner_eq_mul_of_surface_chart (a := ν x) hφ hs hp
        (fun s _ => by simpa using hy) (fun s _ => by simpa using hy) fun γ w hγ h0 hw => by
          have := (hν.2.2.2.2.2 γ w hγ hw).1
          rwa [h0] at this
      obtain ⟨f, hf, hf0, hfd, hfn⟩ :=
        exists_normal_equation hφ hp (hν.2.2.2.2.1 x hx) hnc
      refine ⟨φ.source, φ.open_source, hp, f, hf, ?_, hfn, fun v hv => by rw [hfd, hv]⟩
      ext y
      refine ⟨fun hy => ⟨hy.2, (hf0 y).2 (chart_mem_of_mem hs hy.2 hy.1)⟩,
        fun ⟨hy, hy0⟩ => ⟨?_, hy⟩⟩
      obtain ⟨z, ⟨hz, hzF⟩, hzy⟩ := hs.superset ⟨φ.map_source hy, (hf0 y).1 hy0⟩
      rwa [← φ.injOn hz hy hzy]
    exists_boundary_chart := fun i s => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      obtain ⟨U, hU, hp, f, g, hf, hg, hFU, hg0, hn, hker, hd⟩ :=
        exists_edge_equations hν (2 * Real.pi * s)
      refine ⟨U, hU, hp, f, g, hf, hg, hFU, hg0, hn, hker, ?_⟩
      have hdd : deriv (k.toPeriodOne.curve (0 : Fin 1)) s =
          (2 * Real.pi) • deriv (k 0) (2 * Real.pi * s) := deriv_curve_comp_const_mul _ _ _
      have hcr : WithLp.toLp 2 (WithLp.ofLp (ν (k 0 (2 * Real.pi * s))) ⨯₃
          WithLp.ofLp (deriv (k.toPeriodOne.curve (0 : Fin 1)) s)) =
          (2 * Real.pi) • cross (ν (k 0 (2 * Real.pi * s))) (deriv (k 0) (2 * Real.pi * s)) := by
        rw [hdd, WithLp.ofLp_smul, map_smul, WithLp.toLp_smul, cross_eq_crossProduct]
      change 0 < fderiv ℝ g (k 0 (2 * Real.pi * s)) _
      exact (smul_pos Real.two_pi_pos hd).trans_eq
        ((map_smul (fderiv ℝ g (k 0 (2 * Real.pi * s))) _ _).symm.trans
          (congrArg (fderiv ℝ g (k 0 (2 * Real.pi * s))) hcr.symm)) }, rfl, fun x => ?_⟩
  exact hg.nonempty_addEquiv_abelianization (m := 0) x

/-- The Seifert genus of the period-one form of a knot of space is the genus of the knot. -/
theorem hasSeifertGenus_toPeriodOne_iff (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) {g : ℕ} :
    k.toPeriodOne.HasSeifertGenus g ↔ g = genus k := by
  obtain ⟨F, hF⟩ := exists_isSeifertSurface k
  obtain ⟨F₁, hF₁, hg₁⟩ := exists_isSeifertSurface_genus hF
  obtain ⟨S₁, -, hS₁⟩ := exists_other_of_isSeifertSurface hF₁ hg₁
  have h : k.toPeriodOne.HasSeifertGenus (genus k) := by
    refine ⟨⟨S₁, hS₁⟩, ?_⟩
    rintro j ⟨S, hS⟩
    exact genus_le_of_hasGenus S hS
  exact ⟨fun hg => hg.unique h, fun hg => hg ▸ h⟩

/-- The Seifert genus of the period-one form of a knot of space whose image in the sphere is
ambient isotopic to a knot of the sphere is the genus of the latter. -/
theorem hasSeifertGenus_iff_genus_of_isotopicB
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB k.toSphere) {g : ℕ} :
    k.toPeriodOne.HasSeifertGenus g ↔ g = genus K := by
  rw [hasSeifertGenus_toPeriodOne_iff, genus_eq_of_isotopic_sphere h, genus_toSphere]

/-- A link of period one that is a knot has as its Seifert genus the genus of every knot of the
sphere with the same image. -/
theorem hasSeifertGenus_iff_genus_of_carrier_eq
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {L : Canon.Link}
    (hL : L.IsKnot) (h : K.carrier = L.sphereImage) {g : ℕ} :
    L.HasSeifertGenus g ↔ g = genus K := by
  obtain ⟨k, rfl⟩ : ∃ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, k.toPeriodOne = L := by
    obtain ⟨m, c, h₁, h₂, h₃, h₄⟩ := L
    obtain rfl : m = 1 := hL
    exact ⟨_, toPeriodOne_ofPeriodOne ⟨1, c, h₁, h₂, h₃, h₄⟩⟩
  rcases unorientedEquivalent_iff.1
    (unorientedEquivalent_of_carrier_eq_sphere K k.toSphere (h.trans (sphereImage_toPeriodOne k)))
    with h | h
  · exact hasSeifertGenus_iff_genus_of_isotopicB h
  · rw [hasSeifertGenus_iff_genus_of_isotopicB h, genus_reverse]

end Link

end Knot
