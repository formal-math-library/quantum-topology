/-
Trivial arcs of a surface can be isotoped into the boundary.
-/
import Canon.Lemmas.Skein.EndWeightBoundary
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Skein.MullerBasis

/-!
# Trivial arcs and the boundary

An arc is a trivial component of a diagram when it can be isotoped, with its end points fixed,
into the boundary of the surface.

* `Checks.TrivialArcIsotopy.exists_isotopy`: an arc that cuts off a half-disc can be isotoped so.
* `Checks.TrivialArcIsotopy.joinedIn_boundary`: its end points lie on one edge of the boundary.
-/

open Set Topology unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace Checks.TrivialArcIsotopy

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A point of the standard curve has first coordinate at most `1 / 4` and second coordinate
between `-1` and `1`. -/
theorem bounds_of_mem_cornerCurve {x : EuclideanHalfSpace 2} (hx : x ∈ cornerCurve) :
    x.1 0 ≤ 1 / 4 ∧ |x.1 1| ≤ 1 := by
  have h : 4 * x.1 0 = 1 - x.1 1 ^ 2 := hx
  have h0 : 0 ≤ x.1 0 := x.2
  exact ⟨by nlinarith [sq_nonneg (x.1 1)], abs_le_one_iff_mul_self_le_one.2 (by nlinarith)⟩

/-- The standard curve is compact. -/
theorem isCompact_cornerCurve : IsCompact cornerCurve := by
  refine TwoPunctures.isCompact_standardHalfDisc.of_isClosed_subset
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x hx k => ?_
  have := bounds_of_mem_cornerCurve hx
  fin_cases k
  · exact abs_le.2 ⟨by have : 0 ≤ x.1 0 := x.2; simp; linarith, by simp; linarith⟩
  · exact this.2.trans (by norm_num)

/-- Let the image of the embedded arc `γ` cut off a half-disc from the surface, and let `γ` meet
the boundary exactly in its end points.  Then `γ` can be isotoped, its end points staying fixed,
into the boundary: there is a family `F (s, ·)` of injective paths that begins with `γ`, keeps the
end points and ends with a path in the boundary. -/
theorem exists_isotopy {γ : I → S} (hγ : IsEmbedding γ)
    (hb : ∀ t, γ t ∈ J.boundary S ↔ t = 0 ∨ t = 1) (h : IsTrivialArc J (range γ)) :
    ∃ F : C(I × I, S), (∀ t, F (0, t) = γ t) ∧ (∀ s, F (s, 0) = γ 0 ∧ F (s, 1) = γ 1) ∧
      (∀ s, Function.Injective fun t => F (s, t)) ∧ ∀ t, F (1, t) ∈ J.boundary S := by
  obtain ⟨ψ, hψ, hinj, hbd, himg⟩ := h
  have hmem (x : cornerCurve) : x.1 ∈ standardHalfDisc := fun k => by
    have := bounds_of_mem_cornerCurve x.2
    fin_cases k
    · exact abs_le.2 ⟨by have : 0 ≤ x.1.1 0 := x.1.2; simp; linarith, by simp; linarith⟩
    · exact this.2.trans (by norm_num)
  have := isCompact_iff_compactSpace.1 isCompact_cornerCurve
  have : T2Space (range γ) := hγ.toHomeomorph.t2Space
  let e : cornerCurve ≃ range γ := Equiv.ofBijective
    (fun x => ⟨ψ x, himg ▸ mem_image_of_mem ψ x.2⟩)
    ⟨fun x y hxy => Subtype.ext (hinj (hmem x) (hmem y) (congrArg Subtype.val hxy)),
      fun ⟨y, hy⟩ => by
        obtain ⟨x, hx, rfl⟩ := himg.symm ▸ hy
        exact ⟨⟨x, hx⟩, rfl⟩⟩
  have he : Continuous e := (hψ.comp continuous_subtype_val).subtype_mk _
  let f : cornerCurve ≃ₜ range γ := he.homeoOfEquivCompactToT2
  let x (t : I) : cornerCurve := f.symm ⟨γ t, mem_range_self t⟩
  have hx (t : I) : ψ (x t) = γ t :=
    congrArg Subtype.val (f.apply_symm_apply ⟨γ t, mem_range_self t⟩)
  have hxc : Continuous x := f.symm.continuous.comp (hγ.continuous.subtype_mk _)
  have hx1 : Function.Injective fun t => (x t).1.1 1 := fun t t' h => by
    refine hγ.injective ?_
    rw [← hx t, ← hx t']
    refine congrArg ψ (halfPlane_ext ?_ h)
    have h1 : 4 * (x t).1.1 0 = 1 - (x t).1.1 1 ^ 2 := (x t).2
    have h2 : 4 * (x t').1.1 0 = 1 - (x t').1.1 1 ^ 2 := (x t').2
    have h3 : (x t).1.1 1 = (x t').1.1 1 := h
    rw [h3] at h1
    linarith
  let p (q : I × I) : EuclideanHalfSpace 2 :=
    halfPlanePt ((1 - (q.1 : ℝ)) * (x q.2).1.1 0) ((x q.2).1.1 1)
  have hp0 (q : I × I) : (p q).1 0 = (1 - (q.1 : ℝ)) * (x q.2).1.1 0 :=
    max_eq_left (mul_nonneg (sub_nonneg.2 q.1.2.2) (x q.2).1.2)
  have hp1 (q : I × I) : (p q).1 1 = (x q.2).1.1 1 := rfl
  have hpm (q : I × I) : p q ∈ standardHalfDisc := by
    have := bounds_of_mem_cornerCurve (x q.2).2
    refine halfPlanePt_mem_standardHalfDisc ?_ (this.2.trans (by norm_num))
    have h0 : 0 ≤ (x q.2).1.1 0 := (x q.2).1.2
    nlinarith [q.1.2.1, q.1.2.2]
  have hpc : Continuous p :=
    continuous_halfPlanePt.comp
      (f := fun q : I × I => ((1 - (q.1 : ℝ)) * (x q.2).1.1 0, (x q.2).1.1 1)) (by fun_prop)
  have hend {t : I} (ht : t = 0 ∨ t = 1) (s : I) : p (s, t) = x t := by
    have h0 : (x t).1.1 0 = 0 := (hbd _).1 (hx t ▸ (hb t).2 ht)
    exact halfPlane_ext (by rw [hp0, h0, mul_zero]) (hp1 _)
  refine ⟨⟨fun q => ψ (p q), hψ.comp hpc⟩, fun t => ?_, fun s => ⟨?_, ?_⟩, fun s t t' h => ?_,
    fun t => (hbd _).2 ?_⟩
  · change ψ (p (0, t)) = γ t
    rw [← hx t]
    exact congrArg ψ (halfPlane_ext (by rw [hp0]; simp) (hp1 _))
  · exact (congrArg ψ (hend (.inl rfl) s)).trans (hx 0)
  · exact (congrArg ψ (hend (.inr rfl) s)).trans (hx 1)
  · have hp : p (s, t) = p (s, t') := hinj (hpm (s, t)) (hpm (s, t')) h
    exact hx1 (show (p (s, t)).1 1 = (p (s, t')).1 1 by rw [hp])
  · rw [hp0]
    simp

/-- The end points of an arc that cuts off a half-disc are joined by a path in the boundary. -/
theorem joinedIn_boundary {γ : I → S} (hγ : IsEmbedding γ)
    (hb : ∀ t, γ t ∈ J.boundary S ↔ t = 0 ∨ t = 1) (h : IsTrivialArc J (range γ)) :
    JoinedIn (J.boundary S) (γ 0) (γ 1) := by
  obtain ⟨F, -, hend, -, hF⟩ := exists_isotopy hγ hb h
  exact ⟨⟨F.comp ⟨fun t => (1, t), by fun_prop⟩, (hend 1).1, (hend 1).2⟩, hF⟩

end Checks.TrivialArcIsotopy

end
