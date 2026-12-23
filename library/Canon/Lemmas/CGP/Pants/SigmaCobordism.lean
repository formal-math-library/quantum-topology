/-
The pants as a decorated cobordism.
-/
import Canon.Lemmas.CGP.Pants.SigmaGraph

/-!
# The pants from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_{k+l}` as a decorated cobordism

Over a model of the pants, the graph with the three ribbons coloured by `V_0`, the ribbons
coloured by those of `σ^k`, `σ^l`, `σ^{k+l}` with non-zero exponent and the coupon, with the
class of the longitude around the first axis, is a decorated cobordism.

## Main definitions and results

* `CGP.Pants.Model.keptClass`: the class, and `CGP.Pants.Model.keptCobordism`: the decorated
  cobordism with weight `n`; `CGP.Pants.Model.sigmaCobordism`: the one for non-zero exponents.
* `CGP.Pants.Model.evalPath_keptClass`: the class vanishes on the paths between base points in
  the part of negative third coordinate.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory
  MonoidalCategory Set Filter

noncomputable section

namespace CGP.Pants

variable {r : ℕ} [NeZero r] {k l j : ℤ}

namespace Model

variable (B : Model) {h : j = k + l} {K : Keeping r k l j h}

/-! ### The points of the graph -/

/-- A point of the pants on the first axis is a point of the graph. -/
theorem mem_support_kept_of_axis {w : B.W.carrier} (h1 : (B.ι w).2.1 = 0)
    (h2 : (B.ι w).2.2 = 0) : w ∈ (B.keptGraph K).support := by
  have hw : w ∈ (⋃ _ : nhd.Nonempty, B.chart '' ((diagram r).support ∩ openCube)) ∪
      B.W.inEnd '' (MarkedPoint.pt '' ((sphere r 0).sum (sphere r 0)).marks) ∪
      B.W.outEnd '' (MarkedPoint.pt '' (sphere r 0).marks) :=
    (B.mem_support_graph_iff (r := r) w).2 (Or.inl ⟨h1, h2⟩)
  rcases hw with (hw | hw) | hw
  · obtain ⟨-, ⟨-, rfl⟩, p, hp, rfl⟩ := hw
    have hne : sigmaNhd.Nonempty :=
      ⟨_, Or.inl (Or.inl (Or.inl (strand_zero_mem_leftNhd (s := 1 / 2) (by norm_num))))⟩
    have hι := B.ι_chart_of_mem_support hp
    have hc := hp.2
    rw [support_diagram_inter_openCube] at hp
    have hmem : ∀ (ρ : Fin 3) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → strand ρ s ∈ openCube →
        B.chart (strand ρ s) ∈ (B.keptGraph K).support := by
      intro ρ s hs hc
      refine Or.inl (Or.inl (mem_iUnion.2 ⟨hne, strand ρ s,
        ⟨K.strand_mem_support ρ hs, hc⟩, ?_⟩))
      show B.σ (sigmaChart _) = B.σ (spaceChart _)
      rw [sigmaChart, if_neg]
      rw [(sigmaStrand_snd hs).1 ρ]
      norm_num
    rcases hp with ((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨q, hq, rfl⟩
    · exact hmem 0 s ⟨hs.1.le, hs.2.le⟩ hc
    · exact hmem 1 s ⟨hs.1.le, hs.2.le⟩ hc
    · exact hmem 2 s ⟨hs.1.le, hs.2.le⟩ hc
    · rw [hι, spaceChart_plaque hq] at h2
      simp only at h2
      linarith [hq.2.1]
  · obtain ⟨-, ⟨m, hm, rfl⟩, rfl⟩ := hw
    refine Or.inl (Or.inr ⟨_, ?_, rfl⟩)
    rcases hm with ⟨m, (rfl | rfl) | ⟨h0, -⟩, rfl⟩ | ⟨m, (rfl | rfl) | ⟨h0, -⟩, rfl⟩
    · exact ⟨_, Or.inl ⟨_, Or.inl (Or.inl rfl), rfl⟩, rfl⟩
    · exact ⟨_, Or.inl ⟨_, Or.inl (Or.inr rfl), rfl⟩, rfl⟩
    · exact absurd rfl h0
    · exact ⟨_, Or.inr ⟨_, Or.inl (Or.inl rfl), rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨_, Or.inl (Or.inr rfl), rfl⟩, rfl⟩
    · exact absurd rfl h0
  · obtain ⟨-, ⟨m, hm, rfl⟩, rfl⟩ := hw
    refine Or.inr ⟨_, ?_, rfl⟩
    rcases hm with (rfl | rfl) | ⟨h0, -⟩
    · exact ⟨_, Or.inl (Or.inl rfl), rfl⟩
    · exact ⟨_, Or.inl (Or.inr rfl), rfl⟩
    · exact absurd rfl h0

/-- The incoming ends lie on the unit spheres around `(-2, 0, 0)` and `(2, 0, 0)`, the outgoing
end on the sphere of radius `4` around the origin, and the two incoming inclusions and the
outgoing one are injective. -/
theorem ends_spec :
    (∀ z, ((B.ι (B.W.inEnd z)).1 + 2) ^ 2 + (B.ι (B.W.inEnd z)).2.1 ^ 2 +
          (B.ι (B.W.inEnd z)).2.2 ^ 2 = 1 ∨
        ((B.ι (B.W.inEnd z)).1 - 2) ^ 2 + (B.ι (B.W.inEnd z)).2.1 ^ 2 +
          (B.ι (B.W.inEnd z)).2.2 ^ 2 = 1) ∧
      (∀ x, (B.ι (B.W.outEnd x)).1 ^ 2 + (B.ι (B.W.outEnd x)).2.1 ^ 2 +
        (B.ι (B.W.outEnd x)).2.2 ^ 2 = 4 ^ 2) ∧
      (∀ z x, B.W.inEnd z ≠ B.W.outEnd x) ∧
      Function.Injective B.W.inEnd ∧ Function.Injective B.W.outEnd := by
  have hin : ∀ z, ((B.ι (B.W.inEnd z)).1 + 2) ^ 2 + (B.ι (B.W.inEnd z)).2.1 ^ 2 +
        (B.ι (B.W.inEnd z)).2.2 ^ 2 = 1 ∨
      ((B.ι (B.W.inEnd z)).1 - 2) ^ 2 + (B.ι (B.W.inEnd z)).2.1 ^ 2 +
        (B.ι (B.W.inEnd z)).2.2 ^ 2 = 1 := by
    rintro (x | x)
    · left
      rw [B.ι_inEnd_inl]
      linear_combination sphere_sq x
    · right
      rw [B.ι_inEnd_inr]
      linear_combination sphere_sq x
  have hout : ∀ x, (B.ι (B.W.outEnd x)).1 ^ 2 + (B.ι (B.W.outEnd x)).2.1 ^ 2 +
      (B.ι (B.W.outEnd x)).2.2 ^ 2 = 4 ^ 2 := fun x => by
    rw [B.ι_outEnd]
    linear_combination 16 * sphere_sq x
  refine ⟨hin, hout, fun z x he => ?_, ?_, ?_⟩
  · have h2 := hout x
    rw [← he] at h2
    rcases hin z with h1 | h1 <;> nlinarith [sq_nonneg (B.ι (B.W.inEnd z)).2.1,
      sq_nonneg (B.ι (B.W.inEnd z)).2.2]
  · have hinj : ∀ {x y : (ClosedOrientedManifold.sphere 2).carrier},
        x.1 0 = y.1 0 → x.1 1 = y.1 1 → x.1 2 = y.1 2 → x = y := fun h0 h1 h2 =>
      Subtype.ext (PiLp.ext fun i => by fin_cases i <;> assumption)
    have hb : ∀ x : (ClosedOrientedManifold.sphere 2).carrier, -1 ≤ x.1 0 ∧ x.1 0 ≤ 1 := fun x =>
      abs_le.1 (abs_le_one_iff_mul_self_le_one.2
        (by nlinarith [sphere_sq x, sq_nonneg (x.1 1), sq_nonneg (x.1 2)]))
    rintro (x | x) (y | y) he <;> have he' := congrArg B.ι he <;>
      simp only [B.ι_inEnd_inl, B.ι_inEnd_inr, Prod.mk.injEq] at he'
    · exact congrArg Sum.inl (hinj (by linarith [he'.1]) he'.2.1 he'.2.2)
    · linarith [he'.1, (hb x).2, (hb y).1]
    · linarith [he'.1, (hb x).1, (hb y).2]
    · exact congrArg Sum.inr (hinj (by linarith [he'.1]) he'.2.1 he'.2.2)
  · intro x y he
    have he' := congrArg B.ι he
    simp only [B.ι_outEnd, Prod.mk.injEq] at he'
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    · exact mul_left_cancel₀ four_ne_zero he'.1
    · exact mul_left_cancel₀ four_ne_zero he'.2.1
    · exact mul_left_cancel₀ four_ne_zero he'.2.2

/-- The embedding sends a point off the drawing to a point off the graph. -/
theorem sigmaEmb_notMem_support {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaNhd)
    (hD : p ∉ (sigmaDiagram r k l j h).support) :
    B.sigmaEmb p ∉ (B.keptGraph K).support := by
  obtain ⟨hin, hout, -, -, -⟩ := B.ends_spec
  obtain ⟨h4, hl', hr'⟩ := sigmaChart_mem hp
  rintro ((hw | ⟨z, -, hz⟩) | ⟨z, -, hz⟩)
  · obtain ⟨_, q, hq, he⟩ := mem_iUnion.1 hw
    exact hD ((B.injOn_sigmaEmb (support_sigmaDiagram_subset ⟨K.support_subset hq.1, hq.2⟩) hp he) ▸
      K.support_subset hq.1)
  · have h1 := hin z
    erw [(congrArg B.ι hz).trans (B.ι_sigmaEmb hp)] at h1
    rcases h1 with h1 | h1 <;> linarith
  · have h1 := hout z
    erw [(congrArg B.ι hz).trans (B.ι_sigmaEmb hp)] at h1
    linarith

/-- The incoming and outgoing ends send points other than marked points to points off the
graph. -/
theorem ends_notMem_support :
    (∀ z, z ∉ MarkedPoint.pt '' (sphere r k).sumMarks (sphere r l) →
      B.W.inEnd z ∉ (B.keptGraph K).support) ∧
    (∀ x, x ∉ MarkedPoint.pt '' sphereMarks r j →
      B.W.outEnd x ∉ (B.keptGraph K).support) := by
  obtain ⟨hin, hout, hne, hii, hoi⟩ := B.ends_spec
  constructor
  · intro z hz
    rintro ((hw | ⟨z', hz', he⟩) | ⟨x, -, he⟩)
    · obtain ⟨_, q, hq, he⟩ := mem_iUnion.1 hw
      obtain ⟨h4, hl', hr'⟩ := sigmaChart_mem
        (support_sigmaDiagram_subset ⟨K.support_subset hq.1, hq.2⟩)
      have h1 := hin z
      erw [(congrArg B.ι he).symm.trans
        (B.ι_sigmaEmb (support_sigmaDiagram_subset ⟨K.support_subset hq.1, hq.2⟩))] at h1
      rcases h1 with h1 | h1 <;> linarith
    · exact hz (hii he ▸ hz')
    · exact hne z x he.symm
  · intro x hx
    rintro ((hw | ⟨z, -, he⟩) | ⟨x', hx', he⟩)
    · obtain ⟨_, q, hq, he⟩ := mem_iUnion.1 hw
      obtain ⟨h4, hl', hr'⟩ := sigmaChart_mem
        (support_sigmaDiagram_subset ⟨K.support_subset hq.1, hq.2⟩)
      have h1 := hout x
      erw [(congrArg B.ι he).symm.trans
        (B.ι_sigmaEmb (support_sigmaDiagram_subset ⟨K.support_subset hq.1, hq.2⟩))] at h1
      linarith
    · exact hne z x he
    · exact hx (hoi he ▸ hx')

omit [NeZero r] in
/-- A point of the sphere other than the two poles of the first axis has a nonzero part across
this axis. -/
theorem transverse_ne_zero_of_notMem_marks [NeZero r] {i : ℤ}
    {x : (ClosedOrientedManifold.sphere 2).carrier}
    (hx : x ∉ MarkedPoint.pt '' sphereMarks r i) : transverse x.1 ≠ 0 := fun h0 => by
  rcases (transverse_eq_zero_iff x).1 h0 with h1 | h1
  · exact hx (h1 ▸ rightPole_mem_sphereMarks r i)
  · exact hx (h1 ▸ leftPole_mem_sphereMarks r i)

/-! ### The class -/

/-- The base points of the graph have second coordinate `0` and negative third coordinate. -/
theorem ι_basePoint_kept {y : ↥((B.keptGraph K).support)ᶜ}
    (hy : y ∈ (B.keptGraph K).basePoints) :
    (B.ι y.1).2.1 = 0 ∧ (B.ι y.1).2.2 < 0 := by
  rcases hy with ⟨x, hx, hxy⟩ | ⟨x, ⟨i, rfl⟩, hxy⟩
  · rcases x with x | x
    · obtain ⟨i, rfl⟩ := ((sphere r k).inl_mem_range_sumBase (sphere r l) x).1 hx
      rw [← hxy]
      change (B.ι (B.W.inEnd (Sum.inl bottomPole))).2.1 = 0 ∧
        (B.ι (B.W.inEnd (Sum.inl bottomPole))).2.2 < 0
      rw [B.ι_inEnd_inl]
      simp [bottomPole]
    · obtain ⟨i, rfl⟩ := ((sphere r k).inr_mem_range_sumBase (sphere r l) x).1 hx
      rw [← hxy]
      change (B.ι (B.W.inEnd (Sum.inr bottomPole))).2.1 = 0 ∧
        (B.ι (B.W.inEnd (Sum.inr bottomPole))).2.2 < 0
      rw [B.ι_inEnd_inr]
      simp [bottomPole]
  · rw [← hxy]
    change (B.ι (B.W.outEnd bottomPole)).2.1 = 0 ∧ (B.ι (B.W.outEnd bottomPole)).2.2 < 0
    rw [B.ι_outEnd]
    simp [bottomPole]

/-- The base points of the graph form a totally disconnected set. -/
theorem isTotallyDisconnected_basePoints_kept :
    IsTotallyDisconnected ((B.keptGraph K).basePoints) := by
  have hfin : ((B.keptGraph K).basePoints).Finite :=
    Set.Finite.preimage Subtype.val_injective.injOn
      (((Set.finite_range _).image _).union ((Set.finite_range _).image _))
  intro t ht hpre
  by_contra hne
  exact hpre.infinite_of_nontrivial (Set.not_subsingleton_iff.1 hne) (hfin.subset ht)

/-- Off the graph the part of a point across the first axis does not vanish. -/
theorem transverse_ne_zero_kept
    (y : ↥((B.keptGraph K).support)ᶜ) :
    (⟨(B.ι y.1).2.1, (B.ι y.1).2.2⟩ : ℂ) ≠ 0 := fun h0 =>
  y.2 (B.mem_support_kept_of_axis (congrArg Complex.re h0) (congrArg Complex.im h0))

variable (K) in
/-- The longitude around the first axis on the complement of the graph. -/
def keptLongitude : C(↥((B.keptGraph K).support)ᶜ, Circle) :=
  Circle.unitVectorMap
    (fun y : ↥((B.keptGraph K).support)ᶜ =>
      (⟨(B.ι y.1).2.1, (B.ι y.1).2.2⟩ : ℂ))
    (B.continuous_transverse.comp continuous_subtype_val) B.transverse_ne_zero_kept

variable (K) in
/-- The class: the pull-back along the longitude of the class of the circle with the value of
the degree of `V_0`. -/
def keptClass : relativeCohomology ℤ ↥((B.keptGraph K).support)ᶜ
    (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (B.keptGraph K).basePoints 1 :=
  windingClassOn ℤ (B.keptLongitude K)
    (B.keptGraph K).basePoints B.isTotallyDisconnected_basePoints_kept
    (sphereRightMark r).degree

/-- The longitude of a point of height of a given sign has imaginary part of that sign. -/
theorem keptLongitude_im {y : ↥((B.keptGraph K).support)ᶜ} :
    ((B.ι y.1).2.2 < 0 → ((B.keptLongitude K y : Circle) : ℂ).im < 0) ∧
      (0 < (B.ι y.1).2.2 → 0 < ((B.keptLongitude K y : Circle) : ℂ).im) := by
  have e : ((B.keptLongitude K y : Circle) : ℂ).im =
      (B.ι y.1).2.2 / ‖(⟨(B.ι y.1).2.1, (B.ι y.1).2.2⟩ : ℂ)‖ := by
    change ((⟨(B.ι y.1).2.1, (B.ι y.1).2.2⟩ : ℂ) /
      ((‖(⟨(B.ι y.1).2.1, (B.ι y.1).2.2⟩ : ℂ)‖ : ℝ) : ℂ)).im = _
    rw [Complex.div_ofReal_im]
  have hpos := norm_pos_iff.2 (B.transverse_ne_zero_kept y)
  rw [e]
  exact ⟨fun h2 => div_neg_of_neg_of_pos h2 hpos, fun h2 => div_pos h2 hpos⟩

/-- The class vanishes on every path between base points which stays in the part of negative
third coordinate. -/
theorem evalPath_keptClass (y₀ y₁ : ↥((B.keptGraph K).support)ᶜ)
    (h₀ : y₀ ∈ (B.keptGraph K).basePoints)
    (h₁ : y₁ ∈ (B.keptGraph K).basePoints) (γ : Path y₀ y₁)
    (hγ : ∀ t, (B.ι (γ t : B.W.carrier)).2.2 < 0) :
    relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ h₀ h₁ γ
      (B.keptClass K) = 0 := by
  have hbase : ∀ {y : ↥((B.keptGraph K).support)ᶜ},
      y ∈ (B.keptGraph K).basePoints →
      B.keptLongitude K y =
        Circle.unitVector (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero) := by
    intro y hy
    obtain ⟨h1, h2⟩ := B.ι_basePoint_kept hy
    have hu : ((Circle.unitVector (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero) : Circle) : ℂ) =
        -Complex.I := by
      rw [Circle.coe_unitVector]
      simp
    obtain ⟨hv, h⟩ := Circle.eq_unitVector
      (u := Circle.unitVector (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero))
      (v := (⟨(B.ι y.1).2.1, (B.ι y.1).2.2⟩ : ℂ)) (c := -(B.ι y.1).2.2) (by linarith)
      (by rw [hu]; apply Complex.ext <;> simp [h1])
    exact h.symm
  refine evalPath_windingClassOn_eq_zero ℤ (B.keptLongitude K) _ _ _ h₀ h₁ γ
    ((hbase h₀).trans (hbase h₁).symm)
    (z₀ := Circle.unitVector Complex.I Complex.I_ne_zero) fun t h' => ?_
  have h3 := (B.keptLongitude_im (y := γ t)).1 (hγ t)
  rw [h', Circle.coe_unitVector] at h3
  norm_num at h3

/-- The restriction of the class to the outgoing sphere is the class of `Ŝ_j`. -/
theorem restrict_out_kept :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 B.W.outEnd
      (sphere r j).cohomologyClass (B.keptClass K) := by
  let f : C(↥(MarkedPoint.pt '' sphereMarks r j)ᶜ,
      ↥((B.keptGraph K).support)ᶜ) :=
    ⟨fun x => ⟨B.W.outEnd x.1, B.ends_notMem_support.2 _ x.2⟩,
      (B.W.outEnd.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hf : MapsTo f (Subtype.val ⁻¹' range (fun _ : Fin 1 => bottomPole))
      (B.keptGraph K).basePoints := fun x hx => Or.inr ⟨x.1, hx, rfl⟩
  refine ⟨f, hf, fun x => rfl, ?_⟩
  have hS : (Subtype.val ⁻¹' range (fun _ : Fin 1 => bottomPole) :
      Set ↥(MarkedPoint.pt '' sphereMarks r j)ᶜ).Subsingleton :=
    subsingleton_preimage_range_const bottomPole
  have h' := relativeCohomology.map_windingClassOn ℤ f hf
    (B.keptLongitude K) B.isTotallyDisconnected_basePoints_kept
    (fun t ht _ => hS.anti ht) (sphereRightMark r).degree
  have hlong : (B.keptLongitude K).comp f =
      CGP.longitude (MarkedPoint.pt '' sphereMarks r j) (rightPole_mem_sphereMarks r j)
        (leftPole_mem_sphereMarks r j) := by
    ext1 x
    have ht : transverse x.1.1 ≠ 0 := transverse_ne_zero_of_notMem_marks x.2
    have h : (⟨(B.ι (B.W.outEnd x.1)).2.1, (B.ι (B.W.outEnd x.1)).2.2⟩ : ℂ) =
        ((4 * ‖transverse x.1.1‖ : ℝ) : ℂ) * (Circle.unitVector (transverse x.1.1) ht : ℂ) := by
      rw [B.ι_outEnd, Complex.ofReal_mul, mul_assoc, ← Circle.norm_mul_unitVector,
        transverse_apply]
      apply Complex.ext <;> simp
    obtain ⟨hv, hu⟩ := Circle.eq_unitVector (mul_pos four_pos (norm_pos_iff.2 ht)) h
    exact hu.symm
  rw [hlong] at h'
  exact h'.trans (windingClassOn_eq_windingClass ℤ _ _ hS _ _)

/-- The restriction of the class to the two incoming spheres is the class of `Ŝ_k ⊔ Ŝ_l`. -/
theorem restrict_in_kept :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 B.W.inEnd
      ((sphere r k).sum (sphere r l)).cohomologyClass (B.keptClass K) := by
  let f : C(↥(MarkedPoint.pt '' (sphere r k).sumMarks (sphere r l))ᶜ,
      ↥((B.keptGraph K).support)ᶜ) :=
    ⟨fun z => ⟨B.W.inEnd z.1, B.ends_notMem_support.1 _ z.2⟩,
      (B.W.inEnd.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hf : MapsTo f (Subtype.val ⁻¹' range ((sphere r k).sumBase (sphere r l)))
      (B.keptGraph K).basePoints := fun z hz => Or.inl ⟨z.1, hz, rfl⟩
  refine ⟨f, hf, fun x => rfl, ?_⟩
  have hS : ∀ i : ℤ, (Subtype.val ⁻¹' range (fun _ : Fin 1 => bottomPole) :
      Set ↥(MarkedPoint.pt '' sphereMarks r i)ᶜ).Subsingleton := fun i =>
    subsingleton_preimage_range_const bottomPole
  have hT : IsTotallyDisconnected (Subtype.val ⁻¹' range ((sphere r k).sumBase (sphere r l)) :
      Set ↥(MarkedPoint.pt '' (sphere r k).sumMarks (sphere r l))ᶜ) := by
    intro t ht hp
    by_contra hns
    exact hp.infinite_of_nontrivial (Set.not_subsingleton_iff.1 hns)
      (((Set.finite_range _).preimage Subtype.val_injective.injOn).subset ht)
  have hcov : ∀ y, y ∈ range ((sphere r k).sumInl (sphere r l)) ∨
      y ∈ range ((sphere r k).sumInr (sphere r l)) := by
    intro y
    rw [DecoratedSurface.range_sumInl, DecoratedSurface.range_sumInr]
    rcases hy : y.1 with a | b
    · exact Or.inl ⟨a, hy.symm⟩
    · exact Or.inr ⟨b, hy.symm⟩
  have hdisj : Disjoint (range ((sphere r k).sumInl (sphere r l)))
      (range ((sphere r k).sumInr (sphere r l))) := by
    rw [DecoratedSurface.range_sumInl, DecoratedSurface.range_sumInr]
    exact Set.disjoint_left.2 fun y ⟨a, ha⟩ ⟨b, hb⟩ => Sum.inl_ne_inr (ha.trans hb.symm)
  have h' := relativeCohomology.map_windingClassOn ℤ f hf
    (B.keptLongitude K) B.isTotallyDisconnected_basePoints_kept hT
    (sphereRightMark r).degree
  have key := windingClassOn_eq_extend_add_extend ((sphere r k).sumInl (sphere r l))
    ((sphere r k).sumInr (sphere r l)) ((sphere r k).isEmbedding_sumInl (sphere r l))
    ((sphere r k).isEmbedding_sumInr (sphere r l)) ((sphere r k).isClopen_range_sumInl (sphere r l))
    ((sphere r k).isClopen_range_sumInr (sphere r l)) hcov hdisj
    ((B.keptLongitude K).comp f) hT (hS k) (hS l)
    ((sphere r k).sumInl_preimage_subset (sphere r l))
    ((sphere r k).sumInr_preimage_subset (sphere r l)) (sphereRightMark r).degree
  have el : ((B.keptLongitude K).comp f).comp
      ((sphere r k).sumInl (sphere r l)) =
      CGP.longitude (MarkedPoint.pt '' sphereMarks r k) (rightPole_mem_sphereMarks r k)
        (leftPole_mem_sphereMarks r k) := by
    ext1 x
    have h := B.transverse_ι_inEnd_inl x.1
    exact Circle.unitVector_congr h (h ▸ transverse_ne_zero_of_notMem_marks x.2)
      (transverse_ne_zero_of_notMem_marks x.2)
  have er : ((B.keptLongitude K).comp f).comp
      ((sphere r k).sumInr (sphere r l)) =
      CGP.longitude (MarkedPoint.pt '' sphereMarks r l) (rightPole_mem_sphereMarks r l)
        (leftPole_mem_sphereMarks r l) := by
    ext1 x
    have h := B.transverse_ι_inEnd_inr x.1
    exact Circle.unitVector_congr h (h ▸ transverse_ne_zero_of_notMem_marks x.2)
      (transverse_ne_zero_of_notMem_marks x.2)
  rw [el, er] at key
  exact h'.trans key

/-! ### The meridians and the cobordism -/

/-- A loop of one subset that stays in another one is a loop of the latter. -/
private theorem exists_loop_of_forall_mem {X : Type*} [TopologicalSpace X] {s t : Set X} {y : s}
    (γ : Path y y) (h : ∀ i, (γ i : X) ∈ t) :
    ∃ (y' : t) (γ' : Path y' y'), ∀ i, (γ' i : X) = γ i :=
  ⟨⟨γ 0, h 0⟩, ⟨⟨fun i => ⟨γ i, h i⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩,
    rfl, Subtype.ext (congrArg (Subtype.val : s → X) (γ.target.trans γ.source.symm))⟩,
    fun _ => rfl⟩

/-- Loops of the circle with the same values have the same winding number. -/
private theorem fundamentalGroupEquiv_congr {x y : Circle} {γ : Path x x} {δ : Path y y}
    (h : ∀ t, γ t = δ t) :
    Circle.fundamentalGroupEquiv x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Circle.fundamentalGroupEquiv y
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) := by
  obtain rfl : x = y := γ.source.symm.trans ((h 0).trans δ.source)
  rw [Path.ext (funext h)]

/-- A flat disc around a ribbon coloured by `V_0` whose loop has the value of the class for
`k = l = 0` gives a meridian with the same value. -/
theorem exists_compatible_strand {ρ : Fin 6} {p u v : ℝ × ℝ × ℝ} {c : ℝ} (hc : 0 < c)
    (hc2 : c < 2) (hm : (sigmaDiagram r k l j h).IsMeridianDisc ρ p u v)
    (H : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ nhd ∧
      (spaceChart (p + a • u + b • v)).2 = (-c * b, -c * a))
    (hy : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 →
      1 / 4 < (p + a • u + b • v).2.1 ∧ p + a • u + b • v ∉ couponNhd) :
    ∃ (y : ↥((B.keptGraph K).support)ᶜ) (γ : Path y y),
      (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ sigmaNhd) ∧
      (∀ t : unitInterval, (γ t : B.W.carrier) =
        B.sigmaEmb (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)) ∧
      WeightModuleB.hasDegree r
        (-relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
          (B.keptClass K))
        (typicalModule r 0) := by
  have hnew : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ sigmaNhd ∧
      sigmaChart (p + a • u + b • v) = spaceChart (p + a • u + b • v) := fun a b hab =>
    mem_sigmaNhd_of_mem_nhd (H a b hab).1 (hy a b hab).1 (hy a b hab).2
  obtain ⟨s, hs, -, hmeet, -⟩ := hm
  obtain ⟨y, γ, hγ, hdeg⟩ := B.exists_circleLoop_hasDegree (r := r) hc hc2 H
  have heq : ∀ t : unitInterval, (γ t : B.W.carrier) =
      B.sigmaEmb (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v) :=
    fun t => by
    rw [hγ t, sigmaEmb, (hnew _ _ (Real.cos_sq_add_sin_sq _).le).2]
    rfl
  have hnot : ∀ t : unitInterval,
      (γ t : B.W.carrier) ∉ (B.keptGraph K).support := fun t => by
    rw [heq t]
    refine B.sigmaEmb_notMem_support (hnew _ _ (Real.cos_sq_add_sin_sq _).le).1 fun hD => ?_
    obtain ⟨h1, h2⟩ := hmeet _ _ (Real.cos_sq_add_sin_sq _).le hD
    have h3 := Real.cos_sq_add_sin_sq (2 * Real.pi * (t : ℝ))
    rw [h1, h2] at h3
    norm_num at h3
  obtain ⟨y', γ', hγ'⟩ := exists_loop_of_forall_mem (t := ((B.keptGraph K).support)ᶜ) γ hnot
  refine ⟨y', γ', fun a b hab => (hnew a b hab).1, fun t => (hγ' t).trans (heq t), ?_⟩
  have e : ∀ t, γ'.map (B.keptLongitude K).continuous t = γ.map (B.longitude r).continuous t :=
    fun t => Circle.unitVector_congr
      (congrArg (fun q => (⟨(B.ι q).2.1, (B.ι q).2.2⟩ : ℂ)) (hγ' t))
      (B.transverse_ne_zero_kept (γ' t)) (B.transverse_ne_zero (γ t))
  rw [keptClass, evalLoop_windingClassOn, fundamentalGroupEquiv_congr e]
  rwa [cohomologyClass, evalLoop_windingClassOn] at hdeg

/-- Small meridians of the three ribbons at the coupon, on which the class vanishes. -/
theorem exists_compatible_tree {ρ : Fin 6} {p : ℝ × ℝ × ℝ} (i : ℤ)
    (hm : ∀ e : ℝ, 0 < e → e ≤ 1 / 32 →
      (sigmaDiagram r k l j h).IsMeridianDisc ρ p (-e, 0, 0) (0, -e, 0))
    (hp : p ∈ treeNhd) :
    ∃ (u v : ℝ × ℝ × ℝ) (y : ↥((B.keptGraph K).support)ᶜ)
      (γ : Path y y), (sigmaDiagram r k l j h).IsMeridianDisc ρ p u v ∧
      (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ sigmaNhd) ∧
      (∀ t : unitInterval, (γ t : B.W.carrier) =
        B.sigmaEmb (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)) ∧
      WeightModuleB.hasDegree r
        (-relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
          (B.keptClass K))
        (sigmaModule r i) := by
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 treeNhd_spec.1 p hp
  obtain ⟨e, he, hed, he'⟩ : ∃ e > (0 : ℝ), e < d ∧ e ≤ 1 / 32 :=
    ⟨min (d / 2) (1 / 32), by positivity,
      (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
  have hN : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 →
      p + a • ((-e, 0, 0) : ℝ × ℝ × ℝ) + b • ((0, -e, 0) : ℝ × ℝ × ℝ) ∈ treeNhd := by
    intro a b hab
    refine hball ?_
    have ha : |a| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have hb : |b| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have e1 : p + a • ((-e, 0, 0) : ℝ × ℝ × ℝ) + b • ((0, -e, 0) : ℝ × ℝ × ℝ) - p =
        (-(a * e), -(b * e), 0) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    rw [e1, Prod.norm_mk, Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, norm_zero, abs_neg,
      abs_neg, abs_mul, abs_mul, abs_of_pos he]
    refine max_lt ?_ (max_lt ?_ hd) <;> nlinarith [abs_nonneg a, abs_nonneg b]
  have hD := hm e he he'
  obtain ⟨s, -, -, hmeet, -⟩ := id hD
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ × ℝ × ℝ, P = fun t => p + Real.cos (2 * Real.pi * t) •
      ((-e, 0, 0) : ℝ × ℝ × ℝ) + Real.sin (2 * Real.pi * t) • ((0, -e, 0) : ℝ × ℝ × ℝ) :=
    ⟨_, rfl⟩
  have hPN : ∀ t, P t ∈ treeNhd := fun t => by
    rw [hP]
    exact hN _ _ (Real.cos_sq_add_sin_sq _).le
  have hnot : ∀ t, B.sigmaEmb (P t) ∉ (B.keptGraph K).support := by
    intro t
    refine B.sigmaEmb_notMem_support (mem_sigmaNhd_of_mem_treeNhd (hPN t)).1 fun hD' => ?_
    rw [hP] at hD'
    obtain ⟨h1, h2⟩ := hmeet _ _ (Real.cos_sq_add_sin_sq _).le hD'
    have h3 := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
    rw [h1, h2] at h3
    norm_num at h3
  have hcont : Continuous fun t : unitInterval => B.sigmaEmb (P t) := by
    refine B.contMDiffOn_sigmaEmb.continuousOn.comp_continuous ?_
      fun t => (mem_sigmaNhd_of_mem_treeNhd (hPN t)).1
    rw [hP]
    fun_prop
  let γ : Path (⟨_, hnot 0⟩ : ↥((B.keptGraph K).support)ᶜ) ⟨_, hnot 0⟩ :=
    { toFun := fun t => ⟨_, hnot t⟩
      continuous_toFun := hcont.subtype_mk _
      source' := rfl
      target' := Subtype.ext (by simp [hP]) }
  refine ⟨_, _, _, γ, hD, fun a b hab => (mem_sigmaNhd_of_mem_treeNhd (hN a b hab)).1,
    fun t => by show B.sigmaEmb (P t) = _; rw [hP], ?_⟩
  have h0 : relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
      (B.keptClass K) = 0 := by
    rw [keptClass, evalLoop_windingClassOn, ← circleCochain_ofPath]
    refine circleCochain_ofPath_eq_zero_of_forall_ne _ _ rfl
      (z₀ := Circle.unitVector (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero)) fun t h' => ?_
    have h2 : 0 < (B.ι (γ t).1).2.2 := by
      show 0 < (B.ι (B.sigmaEmb (P t))).2.2
      obtain ⟨hm1, hm2⟩ := mem_sigmaNhd_of_mem_treeNhd (hPN t)
      rw [B.ι_sigmaEmb hm1, hm2]
      linarith [(treeNhd_spec.2.2.2.2.1 _ (hPN t)).2.2.2.2.2]
    have h3 := (B.keptLongitude_im (y := γ t)).2 h2
    change B.keptLongitude K (γ t) = _ at h'
    rw [h', Circle.coe_unitVector] at h3
    norm_num at h3
  have hσ := (sphereTopMark r i).hasDegree
  rw [sphereTopMark_degree] at hσ
  rw [h0, neg_zero]
  exact hσ

/-- The colour of each ribbon is compatible with the class. -/
theorem compatible_kept (ρ : Fin 6) :
    ∃ (p u v : ℝ × ℝ × ℝ) (y : ↥((B.keptGraph K).support)ᶜ)
      (γ : Path y y), (sigmaDiagram r k l j h).IsMeridianDisc ρ p u v ∧
      (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ sigmaNhd) ∧
      (∀ t : unitInterval, (γ t : B.W.carrier) =
        B.sigmaEmb (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)) ∧
      WeightModuleB.hasDegree r
        (-relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
          (B.keptClass K))
        (sigmaColour r k l j ρ) := by
  have hc : 0 < (3 / 2 + 2 * lineStep (1 / 2)) / 32 := by
    have := lineStep_nonneg (1 / 2)
    linarith
  have hc2 : (3 / 2 + 2 * lineStep (1 / 2)) / 32 < 2 := by
    have := lineStep_le_one (1 / 2)
    linarith
  have disc : ∀ (x₀ z₀ e : ℝ), z₀ ≤ 1 / 2 → ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 →
      1 / 4 < (((x₀, 1 / 2, z₀) : ℝ × ℝ × ℝ) + a • ((e, 0, 0) : ℝ × ℝ × ℝ) +
          b • ((0, -1 / 32, 0) : ℝ × ℝ × ℝ)).2.1 ∧
        ((x₀, 1 / 2, z₀) : ℝ × ℝ × ℝ) + a • ((e, 0, 0) : ℝ × ℝ × ℝ) +
          b • ((0, -1 / 32, 0) : ℝ × ℝ × ℝ) ∉ couponNhd := by
    intro x₀ z₀ e hz a b hab
    have hb : |b| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    obtain ⟨hb1, hb2⟩ := abs_le.1 hb
    refine ⟨?_, fun h' => ?_⟩
    · simp
      linarith
    · have h5 := h'.2.2.2.2.1
      simp at h5
      linarith
  fin_cases ρ
  · have hm := isMeridianDisc_sigmaDiagram_of_strand (r := r) (h := h) (ρ := 0) (ρ' := 0) rfl rfl
      isMeridianDisc_zero fun a b hab => (disc _ _ _ (by norm_num) a b hab).1
    obtain ⟨y, γ, h1, h2, h3⟩ := B.exists_compatible_strand (K := K) hc
      hc2 hm (fun a b hab => spaceChart_meridianDisc_zero hab) (disc _ _ _ (by norm_num))
    exact ⟨_, _, _, y, γ, hm, h1, h2, h3⟩
  · have hm := isMeridianDisc_sigmaDiagram_of_strand (r := r) (h := h) (ρ := 1) (ρ' := 1) rfl rfl
      isMeridianDisc_one fun a b hab => (disc _ _ _ (by norm_num) a b hab).1
    obtain ⟨y, γ, h1, h2, h3⟩ := B.exists_compatible_strand (K := K)
      (c := 5 / 128) (by norm_num) (by norm_num) hm
      (fun a b hab => spaceChart_meridianDisc_one hab) (disc _ _ _ (by norm_num))
    exact ⟨_, _, _, y, γ, hm, h1, h2, h3⟩
  · have hm := isMeridianDisc_sigmaDiagram_of_strand (r := r) (h := h) (ρ := 2) (ρ' := 2) rfl rfl
      isMeridianDisc_two fun a b hab => (disc _ _ _ (by norm_num) a b hab).1
    obtain ⟨y, γ, h1, h2, h3⟩ := B.exists_compatible_strand (K := K) hc
      hc2 hm (fun a b hab => spaceChart_meridianDisc_two hab) (disc _ _ _ (by norm_num))
    exact ⟨_, _, _, y, γ, hm, h1, h2, h3⟩
  · have hd := fun e (he : (0 : ℝ) < e) he' => (isMeridianDisc_sigma (r := r) (h := h) he he').1
    obtain ⟨s, hs, hp, -⟩ := hd (1 / 32) (by norm_num) le_rfl
    have hT : (1 / 4, 1 / 8, 1 / 18) ∈ sigmaTree :=
      hp ▸ Or.inl (Or.inl (Or.inl ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩))
    exact ⟨_, B.exists_compatible_tree k hd
      (treeNhd_spec.2.2.2.1 _ hT (by norm_num) (by norm_num))⟩
  · have hd := fun e (he : (0 : ℝ) < e) he' =>
      (isMeridianDisc_sigma (r := r) (h := h) he he').2.1
    obtain ⟨s, hs, hp, -⟩ := hd (1 / 32) (by norm_num) le_rfl
    have hT : (3 / 4, 1 / 8, 1 / 18) ∈ sigmaTree :=
      hp ▸ Or.inl (Or.inl (Or.inr ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩))
    exact ⟨_, B.exists_compatible_tree l hd
      (treeNhd_spec.2.2.2.1 _ hT (by norm_num) (by norm_num))⟩
  · have hd := fun e (he : (0 : ℝ) < e) he' =>
      (isMeridianDisc_sigma (r := r) (h := h) he he').2.2
    obtain ⟨s, hs, hp, -⟩ := hd (1 / 32) (by norm_num) le_rfl
    have hT : (1 / 2, 1 / 8, 5 / 6) ∈ sigmaTree :=
      hp ▸ Or.inl (Or.inr ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩)
    exact ⟨_, B.exists_compatible_tree j hd
      (treeNhd_spec.2.2.2.1 _ hT (by norm_num) (by norm_num))⟩

variable (K) in
/-- The **pants with weight `n`** from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_j`, for `j = k + l`, on the ribbons of
non-zero exponent. -/
def keptCobordism (n : ℤ) :
    DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j) where
  toBordismB := B.W
  graph := B.keptGraph K
  cohomologyClass := B.keptClass K
  restrict_in := B.restrict_in_kept
  restrict_out := B.restrict_out_kept
  compatible i := by
    obtain ⟨p, u, v, y, γ, h1, h2, h3, h4⟩ := B.compatible_kept (K := K) (K.kept.ι i)
    have hp : p ∈ sigmaNhd := by simpa using h2 0 0 (by norm_num)
    exact ⟨⟨p, hp⟩, p, u, v, y, γ, K.kept.isMeridianDisc K.coupon h1, h2, h3, h4⟩
  weight := n
  admissible x hx := by
    have := B.connectedSpace
    rw [PreconnectedSpace.connectedComponent_eq_univ] at hx
    exact absurd (mem_range_self (f := B.W.inEnd) (Sum.inl bottomPole))
      (disjoint_left.1 hx (mem_univ _))

variable (r k l j) in
/-- The **pants with weight `n`** from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_j`, for non-zero `k`, `l` and
`j = k + l`. -/
abbrev sigmaCobordism (h : j = k + l) (hk : k ≠ 0) (hl : l ≠ 0) (hj : j ≠ 0) (n : ℤ) :
    DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j) :=
  B.keptCobordism (Keeping.full r k l j h hk hl hj) n

end Model

end CGP.Pants
