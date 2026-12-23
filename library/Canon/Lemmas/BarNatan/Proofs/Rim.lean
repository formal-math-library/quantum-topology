/-
The boundary curves of a cobordism in the cylinder.
-/
import Canon.Lemmas.BarNatan.Proofs.DiscLemma
import Canon.Lemmas.Jordan.HalfEdges
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Topology.OneManifold.ShortArcs

/-!
# The rim of the cobordisms between two smoothings

The edges of a cobordism from `S` to `S'` and its lines on the wall of the cylinder are a closed
curve on the boundary of the cylinder, which depends only on `S` and `S'`.  It consists of finitely
many disjoint Jordan curves.

## Main definitions

* `BarNatan.DiskCob3.rim S S'`: the curve.

## Main results

* `BarNatan.DiskCob3.IsCobordism.mem_iff_mem_rim`: it is the boundary of each cobordism.
* `BarNatan.DiskCob3.finite_components_rim`, `BarNatan.DiskCob3.isJordanCurve_rim`: its components.
-/

open Set Metric Topology

namespace TopManifold

/-- Near a point at which a surface meets the boundary at right angles, its boundary is an arc. -/
theorem HasBoundaryChartAt.exists_arc {M : Type*} [TopologicalSpace M] {F O : Set M} {x : M}
    (h : HasBoundaryChartAt 3 2 F x) (hx : x ∈ F) (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ (g : ℝ → M) (W : Set M), ContinuousOn g (Icc (-1) 1) ∧ InjOn g (Icc (-1) 1) ∧ g 0 = x ∧
      g '' Icc (-1) 1 ⊆ O ∩ (F ∩ boundary 3 M) ∧ IsOpen W ∧
      g '' Ioo (-1) 1 = W ∩ (F ∩ boundary 3 M) := by
  obtain ⟨-, Φ, hxs, hx0, hF⟩ := h
  have hmem : ∀ y ∈ Φ.source, y ∈ F ∩ boundary 3 M ↔ (Φ y).1 0 = 0 ∧ (Φ y).1 2 = 0 := fun y hy => by
    rw [mem_inter_iff, mem_boundary_iff_of_mem_source Φ hy,
      mem_iff_of_image_source_inter_eq Φ hF hy, and_comm]
    refine and_congr_right fun _ => ⟨fun h => h 2 le_rfl, fun h i hi => ?_⟩
    obtain rfl : i = 2 := by omega
    exact h
  let l : ℝ → EuclideanHalfSpace 3 := fun s => ⟨!₂[0, (Φ x).1 1 + s, 0], le_rfl⟩
  have hl : Continuous l := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hl' : ∀ y ∈ Φ.source, y ∈ F ∩ boundary 3 M → Φ y = l ((Φ y).1 1 - (Φ x).1 1) :=
    fun y hy hyF => by
      obtain ⟨h0, h2⟩ := (hmem y hy).1 hyF
      refine Subtype.ext (PiLp.ext fun i => ?_)
      fin_cases i
      · exact h0
      · exact (add_sub_cancel _ _).symm
      · exact h2
  have hx' : x ∈ F ∩ boundary 3 M := ⟨hx, (mem_boundary_iff_of_mem_source Φ hxs).2 hx0⟩
  have hlx : l 0 = Φ x := by
    rw [hl' x hxs hx', sub_self]
  obtain ⟨ε, hε, hεt⟩ := Metric.isOpen_iff.1 ((Φ.isOpen_inter_preimage_symm hO).preimage hl) 0
    (show l 0 ∈ Φ.target ∩ Φ.symm ⁻¹' O from hlx ▸ ⟨Φ.map_source hxs, by
      rwa [mem_preimage, Φ.left_inv hxs]⟩)
  have hin : ∀ s ∈ Icc (-1 : ℝ) 1, l (ε / 2 * s) ∈ Φ.target ∩ Φ.symm ⁻¹' O := fun s hs => hεt (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hε)]
    nlinarith [abs_le.2 hs])
  have hΦ : ∀ s ∈ Icc (-1 : ℝ) 1, Φ (Φ.symm (l (ε / 2 * s))) = l (ε / 2 * s) := fun s hs =>
    Φ.right_inv (hin s hs).1
  let U : Set (EuclideanHalfSpace 3) := {y | |y.1 1 - (Φ x).1 1| < ε / 2}
  refine ⟨fun s => Φ.symm (l (ε / 2 * s)), Φ.source ∩ Φ ⁻¹' U,
    Φ.continuousOn_symm.comp (by fun_prop) fun s hs => (hin s hs).1, fun s hs t ht hst => ?_,
    ?_, ?_, Φ.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const), ?_⟩
  · have h1 := congrArg (fun y => (Φ y).1 1) hst
    simp only [hΦ s hs, hΦ t ht] at h1
    have h2 : (Φ x).1 1 + ε / 2 * s = (Φ x).1 1 + ε / 2 * t := h1
    exact mul_left_cancel₀ (half_pos hε).ne' (add_left_cancel h2)
  · simp only [mul_zero]
    rw [hlx, Φ.left_inv hxs]
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨(hin s hs).2, ?_⟩
    rw [hmem _ (Φ.map_target (hin s hs).1), hΦ s hs]
    exact ⟨rfl, rfl⟩
  · ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs' := Ioo_subset_Icc_self hs
      refine ⟨⟨Φ.map_target (hin s hs').1, ?_⟩, ?_⟩
      · rw [mem_preimage, hΦ s hs']
        change |(Φ x).1 1 + ε / 2 * s - (Φ x).1 1| < ε / 2
        rw [add_sub_cancel_left, abs_mul, abs_of_pos (half_pos hε)]
        nlinarith [abs_lt.2 hs]
      · rw [hmem _ (Φ.map_target (hin s hs').1), hΦ s hs']
        exact ⟨rfl, rfl⟩
    · rintro ⟨⟨hy, hyU⟩, hyF⟩
      have hyU : |(Φ y).1 1 - (Φ x).1 1| < ε / 2 := hyU
      refine ⟨((Φ y).1 1 - (Φ x).1 1) / (ε / 2), ?_, ?_⟩
      · rw [mem_Ioo, ← abs_lt, abs_div, abs_of_pos (half_pos hε), div_lt_one (half_pos hε)]
        exact hyU
      · simp only [mul_div_cancel₀ _ (half_pos hε).ne']
        rw [← hl' y hy hyF, Φ.left_inv hy]

end TopManifold

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)
open EmbeddedCob3 (curtain)
open DiscSystem TopManifold

variable {B : Set ℂ}

/-- A point of the circle lies on a smoothing if it is one of the marked points. -/
theorem Smoothing.mem_curve_iff_of_norm_eq_one (S : Smoothing B) {z : ℂ} (hz : ‖z‖ = 1) :
    z ∈ S.curve ↔ z ∈ B := by
  obtain ⟨r, hr, h⟩ := DiskCob3.exists_radial S
  rw [h z (by rwa [hz]) hz.le]
  constructor
  · rintro ⟨b, hb, h⟩
    rw [hz, Complex.ofReal_one, one_mul] at h
    exact h ▸ hb
  · exact fun h => ⟨z, h, by rw [hz, Complex.ofReal_one, one_mul]⟩

/-- The boundary of the cobordisms from `S` to `S'`: the top edge `S`, the bottom edge `S'` and the
lines on the wall of the cylinder over the marked points. -/
def rim (S S' : DiskCob3 B) : Set (ℂ × ℝ) :=
  {p | p.2 = 1 ∧ p.1 ∈ S.curve ∨ p.2 = 0 ∧ p.1 ∈ S'.curve ∨
    ‖p.1‖ = 1 ∧ p.1 ∈ B ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}

variable {S S' : DiskCob3 B} {C : Set (ℂ × ℝ)} {p : ℂ × ℝ}

theorem notMem_openCylinder_of_mem_rim (hp : p ∈ rim S S') : p ∉ openCylinder := fun h => by
  obtain ⟨h1, h2, h3⟩ := mem_openCylinder.1 (show (p.1, p.2) ∈ openCylinder from h)
  rcases hp with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> linarith

theorem rim_subset : rim S S' ⊆ solidCylinder := by
  rintro ⟨z, t⟩ (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h, -, h'⟩)
  · exact ⟨S.subset_closedBall h, zero_le_one, le_rfl⟩
  · exact ⟨S'.subset_closedBall h, le_rfl, zero_le_one⟩
  · exact ⟨mem_closedBall_zero_iff.2 h.le, h'⟩

theorem mem_rim_one {z : ℂ} : (z, (1 : ℝ)) ∈ rim S S' ↔ z ∈ S.curve := by
  refine ⟨?_, fun h => Or.inl ⟨rfl, h⟩⟩
  rintro (h | h | h)
  exacts [h.2, absurd h.1 one_ne_zero, (S.mem_curve_iff_of_norm_eq_one h.1).2 h.2.1]

theorem mem_rim_zero {z : ℂ} : (z, (0 : ℝ)) ∈ rim S S' ↔ z ∈ S'.curve := by
  refine ⟨?_, fun h => Or.inr (Or.inl ⟨rfl, h⟩)⟩
  rintro (h | h | h)
  exacts [absurd h.1 zero_ne_one, h.2, (S'.mem_curve_iff_of_norm_eq_one h.1).2 h.2.1]

theorem mem_rim_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (z, t) ∈ rim S S' ↔ z ∈ B := by
  refine ⟨?_, fun h => Or.inr (Or.inr ⟨hz, h, h0, h1⟩)⟩
  rintro (h | h | h)
  exacts [(S.mem_curve_iff_of_norm_eq_one hz).1 h.2, (S'.mem_curve_iff_of_norm_eq_one hz).1 h.2,
    h.2.1]

/-- Each cobordism from `S` to `S'` meets the boundary of the cylinder in the rim. -/
theorem IsCobordism.mem_iff_mem_rim (hC : IsCobordism S S' C) (hp : p ∉ openCylinder) :
    p ∈ C ↔ p ∈ rim S S' := by
  obtain ⟨z, t⟩ := p
  by_cases hs : (z, t) ∈ solidCylinder
  · obtain ⟨hz, h0, h1⟩ := EmbeddedCob3.mem_solidCylinder.1 hs
    rcases h1.eq_or_lt with rfl | h1
    · obtain ⟨ε, hε, h⟩ := hC.exists_top
      rw [h z 1 (by linarith) le_rfl, mem_rim_one]
    rcases h0.eq_or_lt with rfl | h0
    · obtain ⟨ε, hε, h⟩ := hC.exists_bottom
      rw [h z 0 le_rfl hε, mem_rim_zero]
    have hz1 : ‖z‖ = 1 := hz.eq_of_not_lt fun h => hp (mem_openCylinder.2 ⟨h, h0, h1⟩)
    obtain ⟨r, hr, h⟩ := hC.exists_radial
    obtain ⟨r', hr', h'⟩ := DiskCob3.exists_radial S
    rw [h z t (by linarith) hz h0.le h1.le, mem_rim_of_norm_eq_one hz1 h0.le h1.le,
      ← h' z (by linarith) hz, S.mem_curve_iff_of_norm_eq_one hz1]
  · exact iff_of_false (fun h => hs (hC.subset_solidCylinder h)) fun h => hs (rim_subset h)

theorem isClosed_rim (S S' : DiskCob3 B) : IsClosed (rim S S') := by
  have : rim S S' =
      S.curve ×ˢ {1} ∪ (S'.curve ×ˢ {0} ∪ (S.curve ∩ sphere 0 1) ×ˢ Icc (0 : ℝ) 1) := by
    ext p
    refine or_congr and_comm (or_congr and_comm ?_)
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨(S.mem_curve_iff_of_norm_eq_one h1).2 h2, mem_sphere_zero_iff_norm.2 h1⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h2 := mem_sphere_zero_iff_norm.1 h2
      exact ⟨h2, (S.mem_curve_iff_of_norm_eq_one h2).1 h1, h3⟩
  rw [this]
  exact (S.isCompact.isClosed.prod isClosed_singleton).union ((S'.isCompact.isClosed.prod
    isClosed_singleton).union ((S.isCompact.isClosed.inter isClosed_sphere).prod isClosed_Icc))

/-- Each point of the rim lies on an arc of it. -/
theorem exists_arc_rim (hB : B.Finite) (hp : p ∈ rim S S') :
    ∃ (g : ℝ → ℂ × ℝ) (W : Set (ℂ × ℝ)), ContinuousOn g (Icc (-1) 1) ∧ InjOn g (Icc (-1) 1) ∧
      g 0 = p ∧ g '' Icc (-1) 1 ⊆ rim S S' ∧ IsOpen W ∧ g '' Ioo (-1) 1 = W ∩ rim S S' := by
  -- near the point the rim is that of a curtain
  obtain ⟨T, O, hO, hpO, h⟩ : ∃ (T : DiskCob3 B) (O : Set Cylinder), IsOpen O ∧ toCylinder p ∈ O ∧
      ∀ q ∈ O, incl q ∈ rim T T ↔ incl q ∈ rim S S' := by
    have h2 : ((toCylinder p).2 : ℝ) = p.2 :=
      congrArg Prod.snd (incl_toCylinder (rim_subset hp))
    by_cases h0 : p.2 = 0
    · refine ⟨S', {q | (q.2 : ℝ) ≠ 1}, isOpen_ne_fun (by fun_prop) continuous_const, ?_,
        fun q hq => ?_⟩
      · rw [mem_ofPred_eq, h2, h0]
        exact zero_ne_one
      · simp only [rim, incl, mem_ofPred_eq, mem_ofPred.1 hq, false_and, false_or]
    · refine ⟨S, {q | (q.2 : ℝ) ≠ 0}, isOpen_ne_fun (by fun_prop) continuous_const, ?_,
        fun q hq => ?_⟩
      · rwa [mem_ofPred_eq, h2]
      · simp only [rim, incl, mem_ofPred_eq, mem_ofPred.1 hq, false_and, false_or]
  have hT : ∀ q : Cylinder, q ∈ incl ⁻¹' curtain T.curve ∩ boundary 3 Cylinder ↔
      incl q ∈ rim T T := fun q => by
    rw [mem_inter_iff, mem_boundary_cylinder]
    exact ⟨fun hq => ((isCobordism_curtain T).mem_iff_mem_rim hq.2).1 hq.1, fun hq =>
      ⟨((isCobordism_curtain T).mem_iff_mem_rim (notMem_openCylinder_of_mem_rim hq)).2 hq,
        notMem_openCylinder_of_mem_rim hq⟩⟩
  have hq : toCylinder p ∈ incl ⁻¹' curtain T.curve ∩ boundary 3 Cylinder := by
    rwa [hT, h _ hpO, incl_toCylinder (rim_subset hp)]
  obtain ⟨g, W, hg, hgi, hg0, hgO, hW, hgW⟩ :=
    (((isProperSubmanifold_incl hB (isCobordism_curtain T)).2.2 _ hq.1).resolve_left fun h => by
      obtain ⟨Φ, hΦ, -⟩ := h
      exact notMem_boundary_of_mem_source Φ hΦ hq.2).exists_arc hq.1 hO hpO
  obtain ⟨V, hV, hVW⟩ := isEmbedding_incl.isInducing.isOpen_iff.1 (hW.inter hO)
  refine ⟨fun s => incl (g s), V, continuous_incl.comp_continuousOn hg,
    fun s hs t ht hst => hgi hs ht (injective_incl hst), ?_, ?_, hV, ?_⟩
  · simp only [hg0]
    exact incl_toCylinder (rim_subset hp)
  · rintro _ ⟨s, hs, rfl⟩
    have h1 := hgO (mem_image_of_mem g hs)
    exact (h _ h1.1).1 ((hT _).1 h1.2)
  · ext q
    constructor
    · rintro ⟨s, hs, rfl⟩
      have h1 := hgO (mem_image_of_mem g (Ioo_subset_Icc_self hs))
      have h2 := (Set.ext_iff.1 hgW _).1 (mem_image_of_mem g hs)
      exact ⟨(Set.ext_iff.1 hVW _).2 ⟨h2.1, h1.1⟩, (h _ h1.1).1 ((hT _).1 h1.2)⟩
    · rintro ⟨h1, h2⟩
      have h3 := incl_toCylinder (rim_subset h2)
      rw [← h3] at h1 h2 ⊢
      obtain ⟨h4, h5⟩ := (Set.ext_iff.1 hVW _).1 h1
      obtain ⟨s, hs, h6⟩ := (Set.ext_iff.1 hgW _).2 ⟨h4, (hT _).2 ((h _ h5).2 h2)⟩
      exact ⟨s, hs, congrArg incl h6⟩

/-- The rim is a closed one-manifold. -/
theorem isOneManifold_rim (hB : B.Finite) (S S' : DiskCob3 B) :
    IsOneManifold (∅ : Set (rim S S')) := by
  refine .of_arcs (fun ⟨p, hp⟩ _ => ?_) fun x hx => hx.elim
  obtain ⟨g, W, hg, hgi, hg0, hgr, hW, hgW⟩ := exists_arc_rim hB hp
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  refine ⟨fun s => ⟨g (projIcc (-1) 1 hle s), hgr (mem_image_of_mem g (Subtype.prop _))⟩,
    Continuous.continuousOn ((hg.domRestrict.comp continuous_projIcc).subtype_mk _),
    fun s hs t ht hst => ?_, ?_, fun _ _ => notMem_empty _, ?_⟩
  · have h1 := congrArg Subtype.val hst
    have h2 := hgi (Subtype.prop _) (Subtype.prop _) h1
    rwa [projIcc_of_mem _ hs, projIcc_of_mem _ ht] at h2
  · refine Subtype.ext ?_
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    simp only [projIcc_of_mem _ h0, hg0]
  · convert hW.preimage continuous_subtype_val using 1
    ext ⟨q, hq⟩
    constructor
    · rintro ⟨s, hs, h⟩
      have h1 : g s = q := by
        have := congrArg Subtype.val h
        simpa only [projIcc_of_mem _ (Ioo_subset_Icc_self hs)] using this
      exact ((Set.ext_iff.1 hgW q).1 ⟨s, hs, h1⟩).1
    · intro h
      obtain ⟨s, hs, h1⟩ := (Set.ext_iff.1 hgW q).2 ⟨h, hq⟩
      refine ⟨s, hs, Subtype.ext ?_⟩
      simpa only [projIcc_of_mem _ (Ioo_subset_Icc_self hs)] using h1

theorem isCompact_rim (S S' : DiskCob3 B) : IsCompact (rim S S') :=
  ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).of_isClosed_subset (isClosed_rim S S')
    rim_subset

/-- The components of the rim are Jordan curves. -/
theorem isJordanCurve_rim (hB : B.Finite) (hp : p ∈ rim S S') :
    Jordan.IsJordanCurve (connectedComponentIn (rim S S') p) := by
  have := isCompact_iff_compactSpace.1 (isCompact_rim S S')
  obtain ⟨γ, hγ, hi, hr⟩ := (isOneManifold_rim hB S S').isJordanCurve (x := ⟨p, hp⟩)
    fun _ _ => notMem_empty _
  refine ⟨_, continuous_subtype_val.comp hγ, Subtype.val_injective.comp hi, ?_⟩
  rw [range_comp, hr, connectedComponentIn_eq_image hp]

/-- The rim has finitely many components. -/
theorem finite_components_rim (hB : B.Finite) (S S' : DiskCob3 B) :
    (connectedComponentIn (rim S S') '' rim S S').Finite := by
  have := isCompact_iff_compactSpace.1 (isCompact_rim S S')
  refine ((isOneManifold_rim hB S S').finite_components.image
    (image Subtype.val)).subset ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨_, mem_range_self ⟨p, hp⟩, (connectedComponentIn_eq_image hp).symm⟩

end BarNatan.DiskCob3
