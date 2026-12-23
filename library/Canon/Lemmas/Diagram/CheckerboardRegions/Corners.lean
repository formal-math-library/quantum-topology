/-
The colours at the corners of a checkerboard colouring of a drawn diagram.
-/
import Canon.Lemmas.Diagram.CheckerboardRegions.Basic
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Diagram.Raw.Drawing.FaceRegion

/-!
# The corners of a checkerboard colouring

Let the regions of a drawn link diagram have a checkerboard colouring.  Along the right side of
every arc the colour does not change, so the corners get one colour each, and these colours are a
checkerboard colouring of the code.

## Main definitions and results

* `Diagram.PD.rightPoint`: a point on the right of the arc of a dart.
* `Diagram.PD.exists_arcColour`: the colours beside the arcs.
* `Diagram.PD.existsUnique_isCornerColouring`: **the corners of a checkerboard colouring**.
-/

open Set Filter ComplexCurve Diagram.RawPD.ComplexDrawing
open scoped Topology

noncomputable section

namespace Diagram

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k}

/-- A point beside a curve, in the complex plane. -/
theorem planeToComplex_sidePoint (i : Fin k) (t h : ℝ) : planeToComplex (D.sidePoint i t h) =
    planeToComplex (D i t) + h * (Complex.I * planeToComplex (deriv (D i) t)) := by
  apply Complex.ext <;>
    simp [PlaneDiagram.sidePoint, planeToComplex_re, planeToComplex_im]

/-- The points beside a curve depend on the parameter point only. -/
theorem PlaneDiagram.sidePoint_eq_of_sameParam {i j : Fin k} {s t : ℝ} (h : SameParam i j s t)
    (r : ℝ) : D.sidePoint i s r = D.sidePoint j t r := by
  rw [sidePoint, sidePoint, D.apply_eq_of_sameParam h, D.deriv_eq_of_sameParam h]

namespace PD

/-- The point beside the arc of a dart, `a` along the arc and `h` to its right. -/
def rightPoint (o : P.Orientation) (D : PlaneDiagram k) (comp : P.Dart → Fin k) (par : P.Dart → ℝ)
    (d : P.Dart) (a h : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if o.out d then D.sidePoint (comp d) (par d + a) (-h) else D.sidePoint (comp d) (par d - a) h

/-- The points on the right of an arc, in the complex plane. -/
theorem planeToComplex_rightPoint (comp : P.Dart → Fin k) (par : P.Dart → ℝ) (d : P.Dart)
    (a h : ℝ) : planeToComplex (rightPoint o D comp par d a h) =
      planeToComplex (D (comp d) (par d + o.toRaw.sgn d * a)) + h * -(Complex.I *
        (o.toRaw.sgn d * planeToComplex (deriv (D (comp d)) (par d + o.toRaw.sgn d * a)))) := by
  unfold rightPoint
  split_ifs with hd
  · rw [planeToComplex_sidePoint, o.toRaw.sgn_of_out hd]
    push_cast
    ring_nf
  · rw [planeToComplex_sidePoint, o.toRaw.sgn_of_not_out hd]
    push_cast
    ring_nf

section

variable {A : P.toRaw.ComplexDrawing o.toRaw k}
  (hc : ∀ i t, A.curve i t = planeToComplex (D i t))
include hc

/-- The inner points of an arc are no crossings. -/
theorem notMem_crossings_arc {d : P.Dart} {a : ℝ} (ha : a ∈ Ioo 0 (A.len d)) :
    D (A.comp d) (A.par d + o.toRaw.sgn d * a) ∉ D.crossings := by
  rintro ⟨i, j, s, t, hs, ht, hne⟩
  have h1 := A.isSimple_arc d ha
  exact hne ((h1 i s (by rw [hc, hc, hs])).trans (h1 j t (by rw [hc, hc, ht])).symm)

/-- A map that is constant on the regions of the diagram is constant on those of the drawing. -/
theorem eq_of_mem_component {f : EuclideanSpace ℝ (Fin 2) → Bool}
    (hf : ∀ x, ∀ y ∈ connectedComponentIn (⋃ i, range (D i))ᶜ x, f y = f x)
    {q : ℂ} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : planeToComplex x ∈ connectedComponentIn A.supportᶜ q)
    (hy : planeToComplex y ∈ connectedComponentIn A.supportᶜ q) : f x = f y := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  have he : ∀ v, e v = planeToComplex v := fun v => by
    apply Complex.ext <;> simp [e, planeToComplex_re, planeToComplex_im]
  have hS : e.symm '' A.supportᶜ = (⋃ i, range (D i))ᶜ := by
    refine (e.image_symm ▸ rfl : _ = e ⁻¹' A.supportᶜ).trans (congrArg compl (ext fun x => ?_))
    rw [mem_iUnion]
    refine exists_congr fun i => exists_congr fun t => ?_
    rw [hc, he, planeToComplex_injective.eq_iff]
  refine (hf x y ?_).symm
  rw [← hS, ← e.symm_apply_apply x, ← e.symm_apply_apply y, he, he]
  refine (e.symm.image_connectedComponentIn (s := A.supportᶜ)
    (connectedComponentIn_subset _ _ hx)).subset ⟨_, ?_, rfl⟩
  rwa [← connectedComponentIn_eq hx]

variable (hv : ∀ i t, A.velocity i t = planeToComplex (deriv (D i) t))
include hv

/-- The points on the right of an arc lie in the region on its right. -/
theorem eventually_rightPoint_mem {d : P.Dart} {q : ℂ}
    (hq : A.IsRightOf (connectedComponentIn A.supportᶜ q) d) {a : ℝ} (ha : a ∈ Ioo 0 (A.len d)) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), planeToComplex (rightPoint o D A.comp A.par d a h) ∈
      connectedComponentIn A.supportᶜ q := by
  set v : ℂ := o.toRaw.sgn d * A.velocity (A.comp d) (A.par d + o.toRaw.sgn d * a)
  have hv0 : v ≠ 0 := mul_ne_zero
    (by rcases o.toRaw.sgn_eq_or d with h | h <;> simp [h]) (A.velocity_ne_zero _ _)
  have hw : cross v (-(Complex.I * v)) < 0 := by
    rw [show -(Complex.I * v) = v * -Complex.I by ring, cross_mul_self_left]
    simpa using hv0
  filter_upwards [hq a ha _ hw] with h hh
  have h1 := planeToComplex_rightPoint (o := o) (D := D) A.comp A.par d a h
  rw [← hc, ← hv] at h1
  exact h1 ▸ hh

/-- The colour of a region is the colour on the right of the arcs that have it on their right. -/
theorem eventually_eq_of_isRightOf {f : EuclideanSpace ℝ (Fin 2) → Bool}
    (hf : ∀ x, ∀ y ∈ connectedComponentIn (⋃ i, range (D i))ᶜ x, f y = f x) {d : P.Dart}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : A.IsRightOf (connectedComponentIn A.supportᶜ (planeToComplex x)) d) {a : ℝ}
    (ha : a ∈ Ioo 0 (A.len d)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), f (rightPoint o D A.comp A.par d a r) = f x := by
  filter_upwards [eventually_rightPoint_mem hc hv hx ha] with r hr
  exact eq_of_mem_component hc hf hr
    (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hr⟩))

end

variable {comp : P.Dart → Fin k} {par : P.Dart → ℝ} {f : EuclideanSpace ℝ (Fin 2) → Bool}

/-- **The colours beside the arcs**: a checkerboard colouring of the regions has one colour along
the right side of every arc, and these colours are a checkerboard colouring of the code. -/
theorem exists_arcColour (h : P.IsMarking o D comp par) (hf : D.IsCheckerboardColouring f) :
    ∃ χ : P.Dart → Bool, P.IsCheckerboardColouring χ ∧ P.IsCornerColouring o D comp par f χ ∧
      ∀ d, ∀ a > 0, (∀ t ∈ Ioc 0 a, D (comp d) (par d + o.toRaw.sgn d * t) ∉ D.crossings) →
        ∀ᶠ r in 𝓝[>] (0 : ℝ), f (rightPoint o D comp par d a r) = χ d := by
  obtain ⟨A, hc, hv, rfl, rfl⟩ := h.toRaw.exists_complexDrawing
  have hex : ∀ d, ∃ x, A.IsRightOf (connectedComponentIn A.supportᶜ (planeToComplex x)) d :=
    fun d => by
      obtain ⟨q, hq⟩ := A.exists_isRightOf d
      refine ⟨!₂[q.re, q.im], ?_⟩
      rwa [show planeToComplex !₂[q.re, q.im] = q from
        Complex.ext (by simp [planeToComplex_re]) (by simp [planeToComplex_im])]
  choose q hq using hex
  have key := fun d x hx a ha =>
    eventually_eq_of_isRightOf hc hv hf.1 (d := d) (x := x) hx (a := a) ha
  have hmid : ∀ d, A.len d / 2 ∈ Ioo 0 (A.len d) := fun d =>
    ⟨half_pos (A.len_pos _), half_lt_self (A.len_pos _)⟩
  refine ⟨fun d => f (q d), ⟨fun d => ?_, fun d => ?_⟩, fun d => ?_,
    fun d a ha hfree => key d _ (hq d) a ⟨ha, ?_⟩⟩
  · obtain ⟨r, h1, h2⟩ := ((key _ _ (hq (P.nextCorner d)) _ (hmid _)).and
      (key _ _ (hq d).next _ (hmid _))).exists
    exact h1.symm.trans h2
  · -- the two sides of the middle of the arc
    set a := A.len d / 2
    have hflip : ∀ᶠ r in 𝓝[>] (0 : ℝ), f (rightPoint o D A.comp A.par d a r) =
        !f (rightPoint o D A.comp A.par d a (-r)) := by
      filter_upwards [hf.2 _ _ (notMem_crossings_arc hc (hmid d))] with r hr
      unfold rightPoint
      split_ifs with hd
      · rw [o.toRaw.sgn_of_out hd, one_mul] at hr
        rw [neg_neg, hr, Bool.not_not]
      · rw [o.toRaw.sgn_of_not_out hd, neg_one_mul, ← sub_eq_add_neg] at hr
        exact hr
    have hedge : ∀ r, rightPoint o D A.comp A.par (P.edge d) a r =
        rightPoint o D A.comp A.par d a (-r) := fun r => by
      have h1 : SameParam (A.comp d) (A.comp (P.edge d)) (A.par d + o.toRaw.sgn d * a)
          (A.par (P.edge d) + -o.toRaw.sgn d * a) := by
        have h2 := A.sameParam_arc d a
        have h3 : o.toRaw.sgn (P.toRaw.edge d) = -o.toRaw.sgn d := o.toRaw.sgn_edge d
        rwa [h3, show A.len d - a = a by simp only [a]; ring] at h2
      have h2 := o.out_edge d
      unfold rightPoint
      rw [h2]
      by_cases hd : o.out d = true
      · rw [o.toRaw.sgn_of_out hd, neg_one_mul, one_mul, ← sub_eq_add_neg] at h1
        simpa [hd] using (D.sidePoint_eq_of_sameParam h1 r).symm
      · rw [o.toRaw.sgn_of_not_out hd, neg_neg, neg_one_mul, one_mul, ← sub_eq_add_neg] at h1
        simpa [hd] using (D.sidePoint_eq_of_sameParam h1 (-r)).symm
    have hlen : A.len (P.edge d) = A.len d := A.len_edge d
    obtain ⟨r, h1, h2, h3⟩ := ((key d _ (hq d) a (hmid d)).and
      ((key (P.edge d) _ (hq (P.edge d)) a (hlen ▸ hmid d)).and hflip)).exists
    have h4 : f (rightPoint o D A.comp A.par d a (-r)) =
        !f (rightPoint o D A.comp A.par d a r) := by rw [h3, Bool.not_not]
    exact h2.symm.trans ((congrArg f (hedge r)).trans (h4.trans (congrArg not h1)))
  · filter_upwards [Ioo_mem_nhdsGT (A.len_pos d)] with a ha
    exact key d _ (hq d) a ha
  · by_contra! hle
    refine hfree (A.len d) ⟨A.len_pos d, hle⟩ ?_
    have h1 := D.apply_eq_of_sameParam (A.sameParam_arc d (A.len d))
    rw [sub_self, mul_zero, add_zero] at h1
    exact h1 ▸ h.toRaw.mem_crossings (P.edge d)

/-- A plane colouring gives the corners at most one colouring. -/
theorem IsCornerColouring.unique {χ χ' : P.Dart → Bool}
    (h : P.IsCornerColouring o D comp par f χ) (h' : P.IsCornerColouring o D comp par f χ') :
    χ = χ' := by
  funext d
  obtain ⟨a, h1, h2⟩ := ((h d).and (h' d)).exists
  obtain ⟨r, h3, h4⟩ := (h1.and h2).exists
  exact h3.symm.trans h4

/-- **The corners of a checkerboard colouring**: a checkerboard colouring of the regions of a drawn
diagram gives exactly one colouring of the corners, and this is a checkerboard colouring of the
code. -/
theorem existsUnique_isCornerColouring (h : P.IsMarking o D comp par)
    (hf : D.IsCheckerboardColouring f) :
    (∃! χ, P.IsCornerColouring o D comp par f χ) ∧
      ∀ χ, P.IsCornerColouring o D comp par f χ → P.IsCheckerboardColouring χ := by
  obtain ⟨χ, h1, h2, -⟩ := exists_arcColour h hf
  exact ⟨⟨χ, h2, fun _ h' => h'.unique h2⟩, fun _ h' => h'.unique h2 ▸ h1⟩

end PD

end Diagram

end
