/-
The class of a pants is determined by the conditions in its definition.
-/
import Canon.Lemmas.CGP.Pants.Points
import Canon.Lemmas.QuantumGroup.TypicalDegree

/-!
# The class of a pants

A meridian of a ribbon on one of the three open segments of the first axis is freely homotopic,
outside the graph, to the circle of radius `1/4` around that segment, run once clockwise.  So
two classes for which the colours of the ribbons are compatible agree on the three circles, and
if both vanish on the paths of negative height between base points they are equal.

## Main results

* `CGP.DecoratedCobordism.exists_circle_of_pants`: the circle around a segment of the axis,
  meridians of a ribbon on it, and their values.
* `CGP.DecoratedCobordism.cohomologyClass_eq_of_pants_of_circles`: the three circles and the low
  paths determine the class.
* `CGP.DecoratedCobordism.cohomologyClass_eq_of_pants`: uniqueness of the class of a pants.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set Filter

noncomputable section

namespace CGP

namespace Pants

/-- The open neighbourhood of the segment `(a, b)` of the first axis: the points of the open
ball of radius `4` with first coordinate between `a` and `b` and height less than `1`. -/
def segNhd (a b : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | sqDist 0 q < 16 ∧ a < q.1 ∧ q.1 < b ∧ q.2.2 < 1}

/-- The neighbourhood of a segment is open. -/
theorem isOpen_segNhd (a b : ℝ) : IsOpen (segNhd a b) :=
  (isOpen_lt (continuous_sqDist 0) continuous_const).inter
    ((isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_snd.snd continuous_const)))

/-- The neighbourhood of a segment is convex. -/
theorem segNhd_segment {a b t : ℝ} {p q : ℝ × ℝ × ℝ} (hp : p ∈ segNhd a b) (hq : q ∈ segNhd a b)
    (ht : t ∈ Icc (0 : ℝ) 1) : (1 - t) • p + t • q ∈ segNhd a b := by
  obtain ⟨p1, p2, p3, p4⟩ := hp
  obtain ⟨q1, q2, q3, q4⟩ := hq
  have hc : ∀ x y : ℝ, ((1 - t) * x + t * y) ^ 2 ≤ (1 - t) * x ^ 2 + t * y ^ 2 := fun x y => by
    nlinarith [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg (x - y))]
  have hmix : ∀ {x y B : ℝ}, x < B → y < B → (1 - t) * x + t * y < B := fun {x y B} hx hy => by
    rcases ht.1.lt_or_eq with h | h
    · nlinarith [ht.2]
    · subst h
      simpa using hx
  simp only [sqDist, sub_zero] at p1 q1
  simp only [segNhd, sqDist, mem_ofPred_eq, sub_zero, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  refine ⟨?_, ?_, hmix p3 q3, hmix p4 q4⟩
  · linarith [hc p.1 q.1, hc p.2.1 q.2.1, hc p.2.2 q.2.2, hmix p1 q1]
  · have h := hmix (neg_lt_neg p2) (neg_lt_neg q2)
    linarith

/-- The open intervals which cut out the three segments of the first axis: the bounds, the
centre of the circle around the segment, and the properties which are used. -/
theorem segment_data {x₀ : ℝ} (hx₀ : x₀ ∈ ({-7 / 2, 0, 7 / 2} : Set ℝ)) :
    ∃ a b : ℝ, a < x₀ ∧ x₀ < b ∧ x₀ ∈ axisParts ∧
      (∀ x, a < x → x < b → 1 < (x + 2) ^ 2 ∧ 1 < (x - 2) ^ 2) ∧
      ∀ x ∈ axisParts, x < a ∨ (a < x ∧ x < b) ∨ b < x := by
  have hx₀' : x₀ = -7 / 2 ∨ x₀ = 0 ∨ x₀ = 7 / 2 := by simpa using hx₀
  rcases hx₀' with rfl | rfl | rfl
  · refine ⟨-5, -3, by norm_num, by norm_num, Or.inl (Or.inl (by norm_num)),
      fun x h1 h2 => ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rintro x ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · refine ⟨-1, 1, by norm_num, by norm_num, Or.inl (Or.inr (by norm_num)),
      fun x h1 h2 => ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rintro x ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (by linarith))
  · refine ⟨3, 5, by norm_num, by norm_num, Or.inr (by norm_num),
      fun x h1 h2 => ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rintro x ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl ⟨h1, by linarith⟩)

/-- A point near a segment of the axis is a point of the region; it is a point of the graph
exactly on the axis. -/
theorem segNhd_spec {k l j : ℤ} {a b : ℝ}
    (hab : ∀ x, a < x → x < b → 1 < (x + 2) ^ 2 ∧ 1 < (x - 2) ^ 2) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ segNhd a b) :
    q ∈ pantsRegion ∧ 1 < sqDist (-2) q ∧ 1 < sqDist 2 q ∧ (q ∈ graphSet k l j ↔ q.2 = 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  obtain ⟨e1, e2⟩ := hab _ h2 h3
  have d1 : 1 < sqDist (-2) q := by
    simp only [sqDist, sub_neg_eq_add]
    linarith [sq_nonneg q.2.1, sq_nonneg q.2.2]
  have d2 : 1 < sqDist 2 q := by
    simp only [sqDist]
    linarith [sq_nonneg q.2.1, sq_nonneg q.2.2]
  have hreg : q ∈ pantsRegion := (mem_pantsRegion_iff_sqDist q).2 ⟨h1.le, d1.le, d2.le⟩
  refine ⟨hreg, d1, d2, ?_, fun h => ⟨congrArg Prod.fst h, Or.inl ⟨congrArg Prod.snd h, hreg⟩⟩⟩
  rintro ⟨hY, ⟨hz, -⟩ | ⟨-, hz, -⟩ | ⟨-, hz, -⟩ | ⟨-, -, hz⟩ | ⟨-, hz⟩⟩
  · exact Prod.ext hY hz
  all_goals exfalso
  all_goals linarith [hz.1]

end Pants

namespace DecoratedCobordism

open Pants

variable {r : ℕ} [NeZero r] {k l j : ℤ} {h : j = k + l}
  {M : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j)}
  {ι : M.toBordismB.carrier → ℝ × ℝ × ℝ}

/-- On each segment of the first axis runs a ribbon: it is coloured by `V_0`, stays on the
segment and is directed towards negative first coordinate. -/
theorem exists_ribbon_on_segment (hι : IsSpaceModel M.toBordismB ι pantsRegion)
    (hfig : M.graph.figure.image ι = pantsFigure k l j h) (hn : M.graph.nhd.Nonempty) {x₀ a b : ℝ}
    (hx₀ : x₀ ∈ axisParts) (ha : a < x₀) (hb : x₀ < b)
    (hsep : ∀ x ∈ axisParts, x < a ∨ (a < x ∧ x < b) ∨ b < x) :
    ∃ ρ : Fin M.graph.diagram.graph.ribbons, ∀ s ∈ Ioo (0 : ℝ) 1,
      M.graph.diagram.colouring.ribbon ρ = typicalModule r 0 ∧
        (M.spaceMap ι hn (M.graph.diagram.strand ρ s)).2 = 0 ∧
        M.spaceMap ι hn (M.graph.diagram.strand ρ s) ∈ segNhd a b ∧
        ∃ α > (0 : ℝ), fderiv ℝ (M.spaceMap ι hn) (M.graph.diagram.strand ρ s)
          (outward (M.graph.diagram.graph.dir ρ) • deriv (M.graph.diagram.strand ρ) s) =
            (-α, 0, 0) := by
  obtain ⟨z, hz, hz1⟩ := exists_figure_point_axis (r := r) (k := k) (l := l) (j := j) (h := h) hx₀
  obtain ⟨ρ, s₀, hs₀, hq, hs1⟩ := exists_strand_of_figure_point hfig hn hz
  rw [hz1] at hs1
  refine ⟨ρ, fun s hs => ?_⟩
  have hcase : ∀ s ∈ Ioo (0 : ℝ) 1, _ := fun s hs =>
    figure_point_cases (h := h) (hfig ▸ strand_mem_image_figure hn hι.1 ρ hs)
  let g : ℝ → ℝ × ℝ × ℝ := fun s => M.spaceMap ι hn (M.graph.diagram.strand ρ s)
  have hgc : ∀ s, M.graph.diagram.strand ρ s ∈ M.graph.nhd → ContinuousAt g s := fun s hs' =>
    ((hasFDerivAt_spaceMap hn hι.1 hs').1.continuousAt).comp
      (f := M.graph.diagram.strand ρ) (M.graph.diagram.strand_contDiff ρ).continuous.continuousAt
  have hgo : ContinuousOn g (Ioo 0 1) := fun s hs' =>
    (hgc s (strand_mem_nhd ρ hs').2).continuousWithinAt
  let u : Set (ℝ × ℝ × ℝ) := {q | q.2.2 < 1 / 2 ∧ a < q.1 ∧ q.1 < b}
  let v : Set (ℝ × ℝ × ℝ) := {q | 1 / 2 < q.2.2 ∨ q.1 < a ∨ b < q.1}
  have hu : IsOpen u := (isOpen_lt continuous_snd.snd continuous_const).inter
    ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const))
  have hv : IsOpen v := (isOpen_lt continuous_const continuous_snd.snd).union
    ((isOpen_lt continuous_fst continuous_const).union (isOpen_lt continuous_const continuous_fst))
  have huv : Disjoint u v := Set.disjoint_left.2 fun q ⟨h1, h2, h3⟩ hq' => by
    rcases hq' with h | h | h <;> linarith
  have hsub : g '' Ioo 0 1 ⊆ u ∪ v := by
    rintro _ ⟨s, hs, rfl⟩
    rcases hcase s hs with ⟨h0, hX, -⟩ | ⟨hZ, -⟩
    · have h0' : (g s).2.2 = 0 := congrArg Prod.snd h0
      rcases hsep _ hX with h | ⟨h1, h2⟩ | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl ⟨by rw [h0']; norm_num, h1, h2⟩
      · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl (lt_of_lt_of_le (by norm_num) hZ))
  have hmeet : (g '' Ioo 0 1 ∩ u).Nonempty := by
    have hc := hgc s₀ (M.graph.support_subset_nhd
      ⟨Or.inl (mem_iUnion.2 ⟨ρ, s₀, hs₀, rfl⟩), hq⟩)
    have hnear : g ⁻¹' u ∈ 𝓝 s₀ := hc.preimage_mem_nhds (hu.mem_nhds (by
      show g s₀ ∈ u
      rw [show g s₀ = (x₀, 0, 0) from hs1]
      exact ⟨by norm_num, ha, hb⟩))
    have hcl : s₀ ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hs₀
    obtain ⟨s, hs', hsI⟩ := mem_closure_iff_nhds.1 hcl _ hnear
    exact ⟨g s, ⟨s, hsI, rfl⟩, hs'⟩
  have hall := (isPreconnected_Ioo.image g hgo).subset_left_of_subset_union hu hv huv hsub hmeet
  obtain ⟨hZ, hXa, hXb⟩ : g s ∈ u := hall ⟨s, hs, rfl⟩
  rcases hcase s hs with ⟨h0, hX, hcol, hτ⟩ | ⟨h1, -⟩
  · refine ⟨hcol, h0, ⟨?_, hXa, hXb, hZ.trans (by norm_num)⟩, hτ⟩
    have h0' : (g s).2.1 = 0 ∧ (g s).2.2 = 0 := ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
    show sqDist 0 (g s) < 16
    simp only [sqDist, sub_zero, h0'.1, h0'.2]
    have hb4 : -4 < (g s).1 ∧ (g s).1 < 4 := by
      rcases hX with (⟨h2, h3⟩ | ⟨h2, h3⟩) | ⟨h2, h3⟩ <;> constructor <;>
        first | exact h2 | exact h3 | linarith
    nlinarith [hb4.1, hb4.2]
  · linarith [show (g s).2.2 < 1 / 2 from hZ, show 1 ≤ (g s).2.2 from h1]

/-- The first coordinate and the radius of the circle around a segment of the axis. -/
def segCircle (x₀ : ℝ) (z : Circle) : ℝ × ℝ × ℝ :=
  (x₀, (z : ℂ).re / 4, (z : ℂ).im / 4)

/-- The circle of radius `1/4` around a segment lies in the neighbourhood of the segment, off
the axis. -/
theorem segCircle_mem {x₀ a b : ℝ} (hx : x₀ ∈ ({-7 / 2, 0, 7 / 2} : Set ℝ)) (ha : a < x₀)
    (hb : x₀ < b) (z : Circle) : segCircle x₀ z ∈ segNhd a b ∧ (segCircle x₀ z).2 ≠ 0 := by
  have h1 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply] at this
    linarith
  refine ⟨⟨?_, ha, hb, ?_⟩, fun h0 => ?_⟩
  · have hx' : x₀ = -7 / 2 ∨ x₀ = 0 ∨ x₀ = 7 / 2 := by simpa using hx
    simp only [sqDist, segCircle, div_pow]
    rcases hx' with rfl | rfl | rfl <;> norm_num <;> linarith
  · show (z : ℂ).im / 4 < 1
    nlinarith
  · have e1 : (z : ℂ).re / 4 = 0 := congrArg Prod.fst h0
    have e2 : (z : ℂ).im / 4 = 0 := congrArg Prod.snd h0
    nlinarith

/-- **The circle around a segment**: a map of the circle to the complement of the graph which is
the circle of radius `1/4` around the segment in space, a ribbon on the segment, coloured by
`V_0`, and for every meridian disc of it a loop of the circle of winding number `-1` whose image
has on every class the value of the boundary of the disc. -/
theorem exists_circle_of_pants (hι : IsSpaceModel M.toBordismB ι pantsRegion) {ε : ℝ}
    (hε : 0 < ε)
    (hcol : ∀ u : EuclideanHalfSpace 1, u.1 0 < ε →
      ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
        ι (M.toBordismB.inCollar (u, Sum.inl x)) = spherePoint (-2) (1 + u.1 0) x ∧
        ι (M.toBordismB.inCollar (u, Sum.inr x)) = spherePoint 2 (1 + u.1 0) x ∧
        ι (M.toBordismB.outCollar (u, x)) = spherePoint 0 (4 - u.1 0) x)
    (hfig : M.graph.figure.image ι = pantsFigure k l j h) {x₀ : ℝ}
    (hx : x₀ ∈ ({-7 / 2, 0, 7 / 2} : Set ℝ)) :
    ∃ f : C(Circle, ↥(M.graph.support)ᶜ), (∀ z, ι (f z).1 = segCircle x₀ z) ∧
      ∃ ρ : Fin M.graph.diagram.graph.ribbons,
        M.graph.diagram.colouring.ribbon ρ = typicalModule r 0 ∧
        ∀ (hn : M.graph.nhd.Nonempty) (p u v : ℝ × ℝ × ℝ) (y : ↥(M.graph.support)ᶜ)
          (γ : Path y y), M.graph.diagram.IsMeridianDisc ρ p u v →
          (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ M.graph.nhd) →
          (∀ t : unitInterval, (γ t : M.toBordismB.carrier) = M.graph.chart hn
            (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)) →
          ∃ (z : Circle) (δ : Path z z),
            Circle.fundamentalGroupEquiv z
              (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) =
                Multiplicative.ofAdd (-1) ∧
            ∀ e : relativeCohomology ℤ ↥(M.graph.support)ᶜ
                (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) M.graph.basePoints 1,
              relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ e =
                relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
                  (δ.map f.continuous) e := by
  have hne := nhd_nonempty_of_pantsFigure hfig
  have hsupp := mem_support_iff_of_pants hι hε hcol hfig
  have hends := ι_ends_of_pants hε hcol
  obtain ⟨a, b, ha, hb, hpart, hab, hsep⟩ := segment_data hx
  obtain ⟨ρ, hρ⟩ := exists_ribbon_on_segment hι hfig hne hpart ha hb hsep
  have hinj := hι.2.1
  have hsmooth := hι.1
  have hrange := hι.2.2.1
  -- points near the segment and off the axis lift to the complement
  let e : M.toBordismB.carrier ≃ₜ ↥(range ι) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective ι hinj)
      (hsmooth.continuous.subtype_mk _)
  have he : ∀ p, ι (e.symm p) = p := fun p => congrArg Subtype.val (e.apply_symm_apply p)
  let L : Set (ℝ × ℝ × ℝ) := segNhd a b ∩ {q | q.2 ≠ 0}
  have hLr : ∀ q : L, (q : ℝ × ℝ × ℝ) ∈ range ι := fun q => by
    rw [hrange]
    exact (segNhd_spec (k := k) (l := l) (j := j) hab q.2.1).1
  have hLs : ∀ q : L, e.symm ⟨q, hLr q⟩ ∈ (M.graph.support)ᶜ := fun q hm => by
    have h1 := (hsupp _).1 hm
    rw [he] at h1
    exact q.2.2 ((segNhd_spec hab q.2.1).2.2.2.1 h1)
  let lift : C(L, ↥(M.graph.support)ᶜ) :=
    ⟨fun q => ⟨e.symm ⟨q, hLr q⟩, hLs q⟩,
      (e.symm.continuous.comp (continuous_subtype_val.subtype_mk hLr)).subtype_mk _⟩
  have hlift : ∀ q : L, ι (lift q).1 = q := fun q => he _
  have hcc : Continuous fun z : Circle => (⟨segCircle x₀ z, segCircle_mem hx ha hb z⟩ : L) :=
    (by unfold segCircle; fun_prop : Continuous (segCircle x₀)).subtype_mk _
  let f : C(Circle, ↥(M.graph.support)ᶜ) := lift.comp ⟨_, hcc⟩
  refine ⟨f, fun z => he _, ρ, (hρ (1 / 2) (by norm_num)).1,
    fun hn p u v y γ hdisc hnhd hγ => ?_⟩
  obtain ⟨s, hs', rfl, hmeet, hdet⟩ := hdisc
  obtain ⟨-, h0, hseg, α, hα, hτ⟩ := hρ s hs'
  obtain ⟨p, hp⟩ : ∃ p, p = M.graph.diagram.strand ρ s := ⟨_, rfl⟩
  rw [← hp] at hnhd hγ hmeet h0 hseg hτ
  -- the disc meets the graph only at its centre
  have hoff : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 →
      ι (M.graph.chart hne (p + x • u + y • v)) ∈ graphSet k l j → x = 0 ∧ y = 0 := by
    intro x y hxy hmem
    obtain ⟨hd0, hd1, hd2⟩ := sqDist_spaceMap_of_pants hι hne (hnhd x y hxy)
    have hsphere : ∀ (c R : ℝ) (z : (ClosedOrientedManifold.sphere 2).carrier),
        sqDist c (spherePoint c R z) = R ^ 2 := fun c R z => by
      have hz : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
      have h1 := EuclideanSpace.real_norm_sq_eq z.1
      rw [hz, Fin.sum_univ_three] at h1
      simp only [sqDist, spherePoint]
      linear_combination -(R ^ 2) * h1
    rcases (hsupp _).2 hmem with (hm | ⟨w, -, hm⟩) | ⟨w, -, hm⟩
    · obtain ⟨hn', q, hq, heq⟩ := mem_iUnion.1 hm
      exact hmeet x y hxy (M.graph.injOn_chart hne (M.graph.support_subset_nhd hq)
        (hnhd x y hxy) heq ▸ hq.1)
    · exfalso
      rcases w with w | w
      · have e : sqDist (-2) (M.spaceMap ι hne (p + x • u + y • v)) = 1 ^ 2 :=
          (congrArg (sqDist (-2)) ((congrArg ι hm).symm.trans (hends w).1)).trans (hsphere _ _ w)
        linarith
      · have e : sqDist 2 (M.spaceMap ι hne (p + x • u + y • v)) = 1 ^ 2 :=
          (congrArg (sqDist 2) ((congrArg ι hm).symm.trans (hends w).2.1)).trans (hsphere _ _ w)
        linarith
    · exfalso
      have e : sqDist 0 (M.spaceMap ι hne (p + x • u + y • v)) = 4 ^ 2 :=
        (congrArg (sqDist 0) ((congrArg ι hm).symm.trans (hends w).2.2)).trans (hsphere _ _ w)
      linarith
  have hp0 : p ∈ M.graph.nhd := by simpa using hnhd 0 0 (by norm_num)
  -- a small disc stays near the segment
  let P : ℝ × ℝ → ℝ × ℝ × ℝ := fun q => p + q.1 • u + q.2 • v
  have hP : Continuous P := by fun_prop
  have hcts : ContinuousAt (fun q => M.spaceMap ι hne (P q)) 0 := by
    refine ContinuousAt.comp (g := M.spaceMap ι hne) ?_ hP.continuousAt
    have hP0 : P 0 = p := by simp [P]
    rw [hP0]
    exact (hasFDerivAt_spaceMap hne hsmooth hp0).1.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hcts.preimage_mem_nhds
    ((isOpen_segNhd a b).mem_nhds
      (show M.spaceMap ι hne (P 0) ∈ segNhd a b by simpa [P] using hseg)))
  obtain ⟨η, hη0, hη1, hηδ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η < δ :=
    ⟨min 1 (δ / 2), lt_min one_pos (by linarith), min_le_left _ _,
      lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
  have hsmall : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 →
      M.spaceMap ι hne (p + x • η • u + y • η • v) ∈ segNhd a b := by
    intro x y hxy
    have hxη : |x * η| < δ := by
      rw [abs_mul, abs_of_pos hη0]
      nlinarith [abs_le_one_iff_mul_self_le_one.2 (show x * x ≤ 1 by nlinarith), abs_nonneg x]
    have hyη : |y * η| < δ := by
      rw [abs_mul, abs_of_pos hη0]
      nlinarith [abs_le_one_iff_mul_self_le_one.2 (show y * y ≤ 1 by nlinarith), abs_nonneg y]
    have hm := hball (show ((x * η, y * η) : ℝ × ℝ) ∈ Metric.ball 0 δ by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
      exact max_lt (by simpa using hxη) (by simpa using hyη))
    simpa [P, smul_smul] using hm
  have hscale : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → (x * η) ^ 2 + (y * η) ^ 2 ≤ 1 := fun x y hxy => by
    nlinarith [mul_le_mul hxy (pow_le_one₀ hη0.le hη1 (n := 2)) (sq_nonneg η) zero_le_one]
  have hcs : ∀ t : ℝ, Real.cos t ^ 2 + Real.sin t ^ 2 ≤ 1 := fun t =>
    (Real.cos_sq_add_sin_sq t).le
  -- the part across the axis on the boundary of the small disc
  let G : unitInterval → ℝ × ℝ × ℝ := fun t => M.spaceMap ι hne
    (p + Real.cos (2 * Real.pi * t) • η • u + Real.sin (2 * Real.pi * t) • η • v)
  have hG : ∀ t, G t ∈ segNhd a b ∧ (G t).2 ≠ 0 := by
    intro t
    refine ⟨hsmall _ _ (hcs _), fun h2 => ?_⟩
    have hgr := ((segNhd_spec (k := k) (l := l) (j := j) hab (hsmall _ _ (hcs _))).2.2.2).2 h2
    simp only [smul_smul] at hgr
    obtain ⟨e1, e2⟩ := hoff _ _ (hscale _ _ (hcs _)) hgr
    have h3 := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
    rw [(mul_eq_zero.1 e1).resolve_right hη0.ne', (mul_eq_zero.1 e2).resolve_right hη0.ne'] at h3
    norm_num at h3
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun t =>
    (hasFDerivAt_spaceMap hne hsmooth (by
      simpa [smul_smul] using hnhd _ _ (hscale _ _ (hcs (2 * Real.pi * t))))).1.continuousAt.comp
      (f := fun t : unitInterval =>
        p + Real.cos (2 * Real.pi * t) • η • u + Real.sin (2 * Real.pi * t) • η • v)
      (by fun_prop : Continuous fun t : unitInterval =>
        p + Real.cos (2 * Real.pi * t) • η • u + Real.sin (2 * Real.pi * t) • η • v).continuousAt
  let T : unitInterval → ℂ := fun t => ⟨(G t).2.1, (G t).2.2⟩
  have hTc : Continuous T :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_snd.comp hGc)
  have hT0 : ∀ t, T t ≠ 0 := fun t h0 => (hG t).2 (Prod.ext
    (congrArg Complex.re h0) (congrArg Complex.im h0))
  let U : C(unitInterval, Circle) := Circle.unitVectorMap T hTc hT0
  have hper : G 1 = G 0 := by simp [G]
  have hU : U 1 = U 0 := Circle.unitVector_congr (by simp only [T, hper]) (hT0 1) (hT0 0)
  let dl : Path (U 0) (U 0) :=
    { toFun := U, continuous_toFun := U.continuous, source' := rfl, target' := hU }
  refine ⟨U 0, dl, ?_, fun c => ?_⟩
  · refine winding_transverse_of_disc hne hsmooth hι.2.2.2 (u := η • u) (v := η • v)
      (fun x y hxy => by simpa [smul_smul] using hnhd _ _ (hscale x y hxy)) ?_ h0 hα hτ ?_ dl
      fun t => ⟨‖T t‖, norm_pos_iff.2 (hT0 t), Circle.norm_mul_unitVector (T t) (hT0 t)⟩
    · simp only [det3] at hdet ⊢
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hdet ⊢
      nlinarith [mul_pos (mul_pos hη0 hη0) hdet]
    · intro x y hxy h2
      have hgr := ((segNhd_spec (k := k) (l := l) (j := j) hab (hsmall x y hxy)).2.2.2).2 h2
      simp only [smul_smul] at hgr
      obtain ⟨e1, e2⟩ := hoff _ _ (hscale _ _ hxy) hgr
      exact ⟨(mul_eq_zero.1 e1).resolve_right hη0.ne', (mul_eq_zero.1 e2).resolve_right hη0.ne'⟩
  -- shrink the disc
  let D : unitInterval × unitInterval → ℝ × ℝ × ℝ := fun q =>
    p + (((1 - (q.1 : ℝ)) + (q.1 : ℝ) * η) * Real.cos (2 * Real.pi * q.2)) • u +
      (((1 - (q.1 : ℝ)) + (q.1 : ℝ) * η) * Real.sin (2 * Real.pi * q.2)) • v
  have hfac : ∀ t : unitInterval,
      0 < (1 - (t : ℝ)) + (t : ℝ) * η ∧ (1 - (t : ℝ)) + (t : ℝ) * η ≤ 1 := fun t => by
    refine ⟨?_, by nlinarith [t.2.1]⟩
    rcases t.2.2.lt_or_eq with h | h
    · nlinarith [t.2.1]
    · rw [h]; linarith
  have hD1 : ∀ q : unitInterval × unitInterval,
      (((1 - (q.1 : ℝ)) + (q.1 : ℝ) * η) * Real.cos (2 * Real.pi * q.2)) ^ 2 +
        (((1 - (q.1 : ℝ)) + (q.1 : ℝ) * η) * Real.sin (2 * Real.pi * q.2)) ^ 2 ≤ 1 := fun q => by
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    exact pow_le_one₀ (hfac q.1).1.le (hfac q.1).2
  have hDs : ∀ q, M.graph.chart hn (D q) ∈ (M.graph.support)ᶜ := by
    intro q hm
    obtain ⟨e1, e2⟩ := hoff _ _ (hD1 q) ((hsupp _).1 hm)
    have h3 := Real.cos_sq_add_sin_sq (2 * Real.pi * q.2)
    rw [(mul_eq_zero.1 e1).resolve_left (hfac q.1).1.ne',
      (mul_eq_zero.1 e2).resolve_left (hfac q.1).1.ne'] at h3
    norm_num at h3
  have hDc : Continuous fun q => M.graph.chart hn (D q) :=
    (M.graph.contMDiffOn_chart hn).continuousOn.comp_continuous
      (by fun_prop) fun q => hnhd _ _ (hD1 q)
  have hmap1 : ∀ t : unitInterval, ι (M.graph.chart hn (D (1, t))) = G t := fun t => by
    simp only [G, D, spaceMap, Function.comp_apply, smul_smul, Set.Icc.coe_one, sub_self,
      zero_add, one_mul, mul_comm η]
  have hloop₁ : (⟨M.graph.chart hn (D (1, 0)), hDs _⟩ : ↥(M.graph.support)ᶜ) =
      ⟨M.graph.chart hn (D (1, 1)), hDs _⟩ := by
    simp [D]
  let γ₁ : Path (⟨M.graph.chart hn (D (1, 0)), hDs _⟩ : ↥(M.graph.support)ᶜ)
      ⟨M.graph.chart hn (D (1, 0)), hDs _⟩ :=
    { toFun := fun t => ⟨M.graph.chart hn (D (1, t)), hDs _⟩
      continuous_toFun :=
        (hDc.comp (continuous_const.prodMk continuous_id)).subtype_mk _
      source' := rfl
      target' := hloop₁.symm }
  rw [relativeCohomology.evalLoop_eq_of_freeHomotopy _
    (⟨fun q => ⟨M.graph.chart hn (D q), hDs q⟩, hDc.subtype_mk _⟩ :
      C(unitInterval × unitInterval, ↥(M.graph.support)ᶜ))
    (fun t => Subtype.ext (by simp [D])) γ γ₁
    (fun t => Subtype.ext (by rw [hγ t]; simp [D])) (fun t => rfl) c]
  -- move it straight to the circle
  have hUcoe : ∀ t : unitInterval, ((U t : Circle) : ℂ) = T t / (‖T t‖ : ℂ) := fun t => rfl
  let S : unitInterval × unitInterval → ℝ × ℝ × ℝ := fun q =>
    (1 - (q.1 : ℝ)) • G q.2 + (q.1 : ℝ) • segCircle x₀ (U q.2)
  have hS : ∀ q, S q ∈ L := by
    intro q
    refine ⟨segNhd_segment (hG q.2).1 (segCircle_mem hx ha hb _).1 q.1.2, fun h0 => ?_⟩
    have hn' : 0 < ‖T q.2‖ := norm_pos_iff.2 (hT0 q.2)
    have hfac' : 0 < (1 - (q.1 : ℝ)) + (q.1 : ℝ) / (4 * ‖T q.2‖) := by
      rcases eq_or_lt_of_le q.1.2.1 with h | h
      · rw [← h]; norm_num
      · have := q.1.2.2
        have : 0 < (q.1 : ℝ) / (4 * ‖T q.2‖) := by positivity
        linarith
    have e1 : (S q).2.1 = 0 := congrArg Prod.fst h0
    have e2 : (S q).2.2 = 0 := congrArg Prod.snd h0
    simp only [S, segCircle, hUcoe, Complex.div_ofReal_re, Complex.div_ofReal_im, Prod.smul_snd,
      Prod.smul_fst, Prod.snd_add, Prod.fst_add, smul_eq_mul] at e1 e2
    refine (hG q.2).2 (Prod.ext ?_ ?_)
    · refine ((mul_eq_zero.1 (?_ : ((1 - (q.1 : ℝ)) + (q.1 : ℝ) / (4 * ‖T q.2‖)) *
        (G q.2).2.1 = 0)).resolve_left hfac'.ne')
      rw [← e1]
      simp only [T]
      ring
    · refine ((mul_eq_zero.1 (?_ : ((1 - (q.1 : ℝ)) + (q.1 : ℝ) / (4 * ‖T q.2‖)) *
        (G q.2).2.2 = 0)).resolve_left hfac'.ne')
      rw [← e2]
      simp only [T]
      ring
  have hSc : Continuous fun q => (⟨S q, hS q⟩ : L) :=
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hGc.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul
        ((by unfold segCircle; fun_prop : Continuous (segCircle x₀)).comp
          (U.continuous.comp continuous_snd)))).subtype_mk _
  refine relativeCohomology.evalLoop_eq_of_freeHomotopy _ (lift.comp ⟨_, hSc⟩)
    (fun t => congrArg lift (Subtype.ext (show S (t, 0) = S (t, 1) by simp only [S, hper, hU]))) γ₁
    (dl.map f.continuous) (fun t => Subtype.ext (hinj ?_)) (fun t => Subtype.ext (hinj ?_)) c
  · show ι (M.graph.chart hn (D (1, t))) = ι (lift ⟨S (0, t), hS _⟩).1
    rw [hlift, hmap1]
    simp [S]
  · show ι (f (U t)).1 = ι (lift ⟨S (1, t), hS _⟩).1
    rw [hlift, show ι (f (U t)).1 = segCircle x₀ (U t) from he _]
    simp [S]

/-- Over a map to space as in the definition of the pants, a class which vanishes on the paths of
negative height between base points and agrees with the class of the pants on the circles around
the three segments of the axis is the class of the pants. -/
theorem cohomologyClass_eq_of_pants_of_circles (hι : IsSpaceModel M.toBordismB ι pantsRegion) {ε : ℝ}
    (hε : 0 < ε)
    (hcol : ∀ u : EuclideanHalfSpace 1, u.1 0 < ε →
      ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
        ι (M.toBordismB.inCollar (u, Sum.inl x)) = spherePoint (-2) (1 + u.1 0) x ∧
        ι (M.toBordismB.inCollar (u, Sum.inr x)) = spherePoint 2 (1 + u.1 0) x ∧
        ι (M.toBordismB.outCollar (u, x)) = spherePoint 0 (4 - u.1 0) x)
    (hfig : M.graph.figure.image ι = pantsFigure k l j h)
    (hM : ∀ (y₀ y₁ : ↥(M.graph.support)ᶜ) (h₀ : y₀ ∈ M.graph.basePoints)
      (h₁ : y₁ ∈ M.graph.basePoints) (γ : Path y₀ y₁),
      (∀ t, (ι (γ t : M.toBordismB.carrier)).2.2 < 0) →
        relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ h₀ h₁ γ
          M.cohomologyClass = 0)
    (c : relativeCohomology ℤ ↥(M.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      M.graph.basePoints 1)
    (hc : ∀ (y₀ y₁ : ↥(M.graph.support)ᶜ) (h₀ : y₀ ∈ M.graph.basePoints)
      (h₁ : y₁ ∈ M.graph.basePoints) (γ : Path y₀ y₁),
      (∀ t, (ι (γ t : M.toBordismB.carrier)).2.2 < 0) →
        relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ h₀ h₁ γ c = 0)
    (hcirc : ∀ x₀ ∈ ({-7 / 2, 0, 7 / 2} : Set ℝ), ∀ f : C(Circle, ↥(M.graph.support)ᶜ),
      (∀ z, ι (f z).1 = segCircle x₀ z) → ∀ (z : Circle) (δ : Path z z),
        Circle.fundamentalGroupEquiv z
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) =
          Multiplicative.ofAdd (-1) →
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
            (δ.map f.continuous) c =
          relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
            (δ.map f.continuous) M.cohomologyClass) :
    c = M.cohomologyClass := by
  have hsupp := mem_support_iff_of_pants hι hε hcol hfig
  have hinj := hι.2.1
  have hrange := hι.2.2.1
  have hfwd : ∀ y : ↥(M.graph.support)ᶜ, ι y.1 ∈ graphCompl k l j := fun y =>
    ⟨hrange ▸ mem_range_self _, fun hg => y.2 ((hsupp _).2 hg)⟩
  let Ψ : C(↥(M.graph.support)ᶜ, ↥(graphCompl k l j)) :=
    ⟨fun y => ⟨ι y.1, hfwd y⟩, (hι.1.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let e : M.toBordismB.carrier ≃ₜ ↥(range ι) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective ι hinj)
      (hι.1.continuous.subtype_mk _)
  have he : ∀ p, ι (e.symm p) = p := fun p => congrArg Subtype.val (e.apply_symm_apply p)
  have hr : ∀ q : ↥(graphCompl k l j), q.1 ∈ range ι := fun q => hrange ▸ q.2.1
  have hb : ∀ q : ↥(graphCompl k l j), e.symm ⟨q.1, hr q⟩ ∈ (M.graph.support)ᶜ := fun q hm => by
    have h1 := (hsupp _).1 hm
    rw [he] at h1
    exact q.2.2 h1
  let Φ : C(↥(graphCompl k l j), ↥(M.graph.support)ᶜ) :=
    ⟨fun q => ⟨e.symm ⟨q.1, hr q⟩, hb q⟩,
      (e.symm.continuous.comp (continuous_subtype_val.subtype_mk hr)).subtype_mk _⟩
  have hΦ : ∀ q, ι (Φ q).1 = q.1 := fun q => he _
  have hΦΨ : ∀ y, Φ (Ψ y) = y := fun y => Subtype.ext (hinj (hΦ _))
  let T : Set ↥(graphCompl k l j) := Φ ⁻¹' M.graph.basePoints
  have hmaps : MapsTo Φ T M.graph.basePoints := fun _ hx => hx
  obtain ⟨d, hd⟩ : ∃ d, d = c - M.cohomologyClass := ⟨_, rfl⟩
  have hsouth : ∀ (y₀ y₁ : ↥(M.graph.support)ᶜ) (h₀ : y₀ ∈ M.graph.basePoints)
      (h₁ : y₁ ∈ M.graph.basePoints) (γ : Path y₀ y₁),
      (∀ t, (ι (γ t : M.toBordismB.carrier)).2.2 < 0) →
        relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ h₀ h₁ γ d = 0 :=
    fun y₀ y₁ h₀ h₁ γ hγ => by
      rw [hd, map_sub, hc y₀ y₁ h₀ h₁ γ hγ, hM y₀ y₁ h₀ h₁ γ hγ, sub_self]
  have hzero : relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 Φ hmaps d = 0 := by
    refine eq_zero_of_circles_of_south (fun x hx => ?_) _ (fun x₀ hx₀ x γ hγ => ?_)
      fun x y hx hy γ hγ => ?_
    · have h := (ι_basePoint_of_pants hε hcol (hmaps hx)).2
      rwa [hΦ] at h
    · rw [relativeCohomology.evalLoop_map]
      obtain ⟨f, hf, ρ, -, hdisc⟩ := exists_circle_of_pants hι hε hcol hfig hx₀
      obtain ⟨hn, p, u, v, z, ζ, h1, h2, h3, -⟩ := M.compatible ρ
      obtain ⟨w, δ, hδ, -⟩ := hdisc hn p u v z ζ h1 h2 h3
      have hd0 : relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
          (δ.map f.continuous) d = 0 := by
        rw [hd, map_sub, hcirc x₀ hx₀ f hf w δ hδ, sub_self]
      -- the loop runs on the circle
      let T' : unitInterval → ℂ := fun t => ⟨(γ t).1.2.1, (γ t).1.2.2⟩
      have hT'c : Continuous T' := Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_snd.comp (continuous_subtype_val.comp γ.continuous))
      have hnorm : ∀ t, ‖T' t‖ = 1 / 4 := fun t => by
        rw [Complex.norm_def, Complex.normSq_apply]
        show Real.sqrt ((γ t).1.2.1 * (γ t).1.2.1 + (γ t).1.2.2 * (γ t).1.2.2) = 1 / 4
        rw [← sq, ← sq, (hγ t).2, Real.sqrt_sq (by norm_num)]
      have hT'0 : ∀ t, T' t ≠ 0 := fun t => by
        rw [← norm_ne_zero_iff, hnorm]
        norm_num
      let U : C(unitInterval, Circle) := Circle.unitVectorMap T' hT'c hT'0
      let δ₁ : Path (U 0) (U 0) :=
        { toFun := U, continuous_toFun := U.continuous, source' := rfl
          target' := Circle.unitVector_congr (show T' 1 = T' 0 by simp [T']) (hT'0 1) (hT'0 0) }
      rw [relativeCohomology.evalLoop_congr (T := M.graph.basePoints) (γ.map Φ.continuous)
        (δ₁.map f.continuous) (fun t => Subtype.ext (hinj ?_)) d]
      · exact relativeCohomology.evalLoop_map_eq_zero_of_winding_neg_one _ f δ hδ d hd0 δ₁
      show ι (Φ (γ t)).1 = ι (f (U t)).1
      rw [hΦ, hf]
      have hUt : ((U t : Circle) : ℂ) = T' t / (‖T' t‖ : ℂ) := rfl
      simp only [segCircle, hUt, hnorm, Complex.div_ofReal_re, Complex.div_ofReal_im]
      refine Prod.ext (hγ t).1 (Prod.ext ?_ ?_) <;> simp only [T'] <;> ring
    · rw [relativeCohomology.evalPath_map]
      refine hsouth _ _ _ _ _ fun t => ?_
      show (ι (Φ (γ t)).1).2.2 < 0
      rw [hΦ]
      exact hγ t
  refine sub_eq_zero.1 (hd ▸ ?_)
  refine relativeCohomology.eq_zero_of_evalLoop_of_evalPath _ _ (fun y γ => ?_)
    fun y₀ y₁ h₀ h₁ γ => ?_
  · rw [relativeCohomology.evalLoop_congr (T := M.graph.basePoints) γ
      ((γ.map Ψ.continuous).map Φ.continuous) (fun t => (hΦΨ (γ t)).symm) d,
      ← relativeCohomology.evalLoop_map Φ hmaps, hzero, map_zero]
  · have hm₀ : Ψ y₀ ∈ T := show Φ (Ψ y₀) ∈ _ by rwa [hΦΨ]
    have hm₁ : Ψ y₁ ∈ T := show Φ (Ψ y₁) ∈ _ by rwa [hΦΨ]
    have key := relativeCohomology.evalPath_map Φ hmaps hm₀ hm₁ (γ.map Ψ.continuous) d
    rw [hzero, map_zero] at key
    induction d using Submodule.Quotient.induction_on with
    | H φ =>
      rw [relativeCohomology.evalPath_mk] at key ⊢
      rw [key]
      exact congrArg _ (SingularSimplex.ext_toMap fun z => by
        rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
        exact (hΦΨ _).symm)

/-- **The class of a pants is unique**: over a map to space as in the definition of the pants, a
class for which the colours of the ribbons are compatible and which vanishes on the paths of
negative height between base points is the class of the pants. -/
theorem cohomologyClass_eq_of_pants (hι : IsSpaceModel M.toBordismB ι pantsRegion) {ε : ℝ}
    (hε : 0 < ε)
    (hcol : ∀ u : EuclideanHalfSpace 1, u.1 0 < ε →
      ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
        ι (M.toBordismB.inCollar (u, Sum.inl x)) = spherePoint (-2) (1 + u.1 0) x ∧
        ι (M.toBordismB.inCollar (u, Sum.inr x)) = spherePoint 2 (1 + u.1 0) x ∧
        ι (M.toBordismB.outCollar (u, x)) = spherePoint 0 (4 - u.1 0) x)
    (hfig : M.graph.figure.image ι = pantsFigure k l j h)
    (hM : ∀ (y₀ y₁ : ↥(M.graph.support)ᶜ) (h₀ : y₀ ∈ M.graph.basePoints)
      (h₁ : y₁ ∈ M.graph.basePoints) (γ : Path y₀ y₁),
      (∀ t, (ι (γ t : M.toBordismB.carrier)).2.2 < 0) →
        relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ h₀ h₁ γ
          M.cohomologyClass = 0)
    (c : relativeCohomology ℤ ↥(M.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      M.graph.basePoints 1)
    (hc : ∀ (y₀ y₁ : ↥(M.graph.support)ᶜ) (h₀ : y₀ ∈ M.graph.basePoints)
      (h₁ : y₁ ∈ M.graph.basePoints) (γ : Path y₀ y₁),
      (∀ t, (ι (γ t : M.toBordismB.carrier)).2.2 < 0) →
        relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ h₀ h₁ γ c = 0)
    (hcomp : ∀ ρ : Fin M.graph.diagram.graph.ribbons,
      ∃ (hn : M.graph.nhd.Nonempty) (p u v : ℝ × ℝ × ℝ) (y : ↥(M.graph.support)ᶜ) (γ : Path y y),
        M.graph.diagram.IsMeridianDisc ρ p u v ∧
        (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ M.graph.nhd) ∧
        (∀ t : unitInterval, (γ t : M.toBordismB.carrier) = M.graph.chart hn
          (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)) ∧
        WeightModuleB.hasDegree r
          (-relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ c)
          (M.graph.diagram.colouring.ribbon ρ)) :
    c = M.cohomologyClass :=
  cohomologyClass_eq_of_pants_of_circles hι hε hcol hfig hM c hc fun x₀ hx₀ g hg z δ hδ => by
    obtain ⟨f, hf, ρ, hcolρ, hdisc⟩ := exists_circle_of_pants hι hε hcol hfig hx₀
    obtain rfl : g = f :=
      ContinuousMap.ext fun w => Subtype.ext (hι.2.1 ((hg w).trans (hf w).symm))
    obtain ⟨hn, p, u, v, y, ζ, h1, h2, h3, hdeg⟩ := hcomp ρ
    obtain ⟨hn', p', u', v', y', ζ', h1', h2', h3', hdeg'⟩ := M.compatible ρ
    obtain ⟨w, δ₁, hδ₁, heval⟩ := hdisc hn p u v y ζ h1 h2 h3
    obtain ⟨w', δ₂, hδ₂, heval'⟩ := hdisc hn' p' u' v' y' ζ' h1' h2' h3'
    rw [hcolρ, hasDegree_typicalModule_iff] at hdeg hdeg'
    rw [puncturedDisc.evalLoop_map_circle_eq_of_winding_eq _ g δ δ₁ (hδ.trans hδ₁.symm) c,
      ← heval c,
      puncturedDisc.evalLoop_map_circle_eq_of_winding_eq _ g δ δ₂ (hδ.trans hδ₂.symm)
        M.cohomologyClass,
      ← heval' M.cohomologyClass]
    exact neg_injective (hdeg.trans hdeg'.symm)

end DecoratedCobordism

end CGP
