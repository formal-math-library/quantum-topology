/-
Tests for unfoldings, the Vassiliev–Goussarov filtration and `V_k`-equivalence.
-/
import Canon.Clasper.Vassiliev
import Canon.Lemmas.Clasper.CurveSystem
import Canon.Lemmas.Clasper.FigureEight
import Canon.Lemmas.Clasper.SignSum
import Canon.Lemmas.Clasper.StrandCrossing
import Canon.Lemmas.Clasper.VassilievBridge
import Canon.Lemmas.Vassiliev.SignedResolution
import Canon.Lemmas.Vassiliev.WavyLink
import Canon.Vassiliev.Symbol
import Mathlib.Algebra.FreeAbelianGroup.Finsupp

namespace Clasper

open scoped Manifold ContDiff
open Set Module

universe uM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c k : ℕ} {P : Fin a × Bool → M}

namespace Link

/-! ### Unfoldings -/

section Unfolding

variable {o : Manifold.Orientation I M} {F : (Fin k → ℝ) → CurveParam a c → M}
  {A B : Fin k → CurveParam a c}

/-- An unfolding is continuous in the parameter of the family and the point of the curves
together. -/
theorem vassilievFiltration.IsUnfolding.continuous (h : vassilievFiltration.IsUnfolding o F A B) :
    Continuous fun p : (Fin k → ℝ) × CurveParam a c => F p.1 p.2 :=
  continuous_prod_curveParam (fun i => (h.1 i).continuous) (fun j => (h.2.1 j).continuous)

/-- Every member of an unfolding takes the same value on parameters standing for the same
point; in particular its closed curves have period `2π`. -/
theorem vassilievFiltration.IsUnfolding.apply_eq_of_sameParam
    (h : vassilievFiltration.IsUnfolding o F A B) (u : Fin k → ℝ) {x y : CurveParam a c}
    (hxy : SameParam x y) : F u x = F u y :=
  ((h.2.2 u).2.2.2.1 x y).2 (Or.inl hxy)

/-- Every member of an unfolding is homotopic, relative to the end points, to the singular link
in its centre. -/
theorem vassilievFiltration.IsUnfolding.curveHomotopic
    (h : vassilievFiltration.IsUnfolding o F A B) (u : Fin k → ℝ) : CurveHomotopic (F 0) (F u) :=
  curveHomotopic_of_family h.continuous (fun u => (h.2.2 u).2.2.1)
    (fun u _ _ => h.apply_eq_of_sameParam u) u

/-- The members of an unfolding away from the hyperplanes `u l = 0` are links, of the pattern
given by the end points of the singular link in its centre; in particular its members at the
points with coordinates `±1`, the resolutions, are links. -/
theorem vassilievFiltration.IsUnfolding.exists_link [IsManifold I ∞ M] [T2Space M]
    (h : vassilievFiltration.IsUnfolding o F A B)
    (hP : ∀ i : Fin a, F 0 (Sum.inl (i, 0)) = P (i, false) ∧ F 0 (Sum.inl (i, 1)) = P (i, true))
    {u : Fin k → ℝ} (hu : ∀ l, u l ≠ 0) : ∃ γ : Link I M P c, γ.curves = F u := by
  obtain ⟨hvel, hproper, hends, hinj, -⟩ := h.2.2 u
  refine Link.exists_curves_eq (fun i => ?_) (fun j => ?_) hvel hproper (fun x y => ?_)
    fun i => ⟨(hends i).1.trans (hP i).1, (hends i).2.trans (hP i).2⟩
  · exact (h.1 i).comp (contMDiff_const.prodMk contMDiff_id)
  · exact (h.2.1 j).comp (contMDiff_const.prodMk contMDiff_id)
  · rw [hinj x y]
    refine or_iff_left ?_
    rintro ⟨l, hl, -⟩
    exact hu l hl

/-- Unfoldings with at least one double point exist in dimension three only. -/
theorem vassilievFiltration.IsUnfolding.finrank_eq_three
    (h : vassilievFiltration.IsUnfolding o F A B) (l : Fin k) : finrank ℝ E = 3 := by
  obtain ⟨h3, -⟩ := (h.2.2 (Function.update 0 l 0)).2.2.2.2 l (by simp)
  exact h3

/-- A link is an unfolding without double points: the constant family over the one point
space `ℝ^0`. -/
theorem vassilievFiltration.isUnfolding_const (o : Manifold.Orientation I M) (γ : Link I M P c) :
    vassilievFiltration.IsUnfolding o (fun _ : Fin 0 → ℝ => γ.curves) Fin.elim0 Fin.elim0 := by
  refine ⟨fun i => (γ.arc_contMDiff i).comp contMDiff_snd,
    fun j => (γ.toLink.contMDiff j).comp contMDiff_snd, fun u => ⟨γ.velocity_curves_ne_zero,
      γ.isProper_curves, fun i => ⟨rfl, rfl⟩, fun x y => ?_, fun l => l.elim0⟩⟩
  rw [γ.curves_eq_iff]
  refine (or_iff_left ?_).symm
  rintro ⟨l, -⟩
  exact l.elim0

/-- The figure-eight family `t ↦ (cos t, sin 2t, u sin t)` of closed curves in Euclidean
`3`-space is an unfolding with one double point: the plane figure-eight curve at `u = 0`, with
its double point at the parameters `π/2` and `3π/2`, and its two resolutions. -/
theorem vassilievFiltration.isUnfolding_figureEight :
    vassilievFiltration.IsUnfolding (a := 0) (c := 1) (Manifold.Orientation.euclidean 3)
      (fun u : Fin 1 → ℝ => Sum.elim (fun p => p.1.elim0)
        fun p => !₂[Real.cos p.2, Real.sin (2 * p.2), u 0 * Real.sin p.2])
      (fun _ => Sum.inr (0, Real.pi / 2)) (fun _ => Sum.inr (0, 3 * Real.pi / 2)) :=
  ⟨fun i => i.elim0, contMDiff_figureEightFamily, fun u => ⟨velocity_figureEightFamily_ne_zero u,
    isProper_of_boundaryless _, fun i => i.elim0, figureEightFamily_eq_iff u,
    fun l _ => isPositiveFrame_figureEightFamily u l⟩⟩

/-- The mirror image `t ↦ (cos t, sin 2t, -u sin t)` of the figure-eight family is not an
unfolding: its negative crossing lies on the side `u > 0`. -/
theorem vassilievFiltration.not_isUnfolding_figureEight_mirror :
    ¬ vassilievFiltration.IsUnfolding (a := 0) (c := 1) (Manifold.Orientation.euclidean 3)
      (fun u : Fin 1 → ℝ => Sum.elim (fun p => p.1.elim0)
        fun p => !₂[Real.cos p.2, Real.sin (2 * p.2), -u 0 * Real.sin p.2])
      (fun _ => Sum.inr (0, Real.pi / 2)) (fun _ => Sum.inr (0, 3 * Real.pi / 2)) := by
  intro h
  have h1 := (h.2.2 0).2.2.2.2 0 rfl
  have h2 := figureEight_frame_neg_eq 0
  rw [show (fun u : Fin 1 → ℝ => figureEightFamily (-u)) = fun u : Fin 1 → ℝ =>
    Sum.elim (fun p => p.1.elim0)
      fun p => !₂[Real.cos p.2, Real.sin (2 * p.2), -u 0 * Real.sin p.2] from rfl] at h2
  rw [show figureEightFamily (-0) = (fun u : Fin 1 → ℝ => (Sum.elim (fun p => p.1.elim0)
      fun p => !₂[Real.cos p.2, Real.sin (2 * p.2), -u 0 * Real.sin p.2] :
        CurveParam 0 1 → EuclideanSpace ℝ (Fin 3))) 0 from rfl] at h2
  rw [show figureEightA 0 = Sum.inr (0, Real.pi / 2) from rfl,
    show figureEightB 0 = Sum.inr (0, 3 * Real.pi / 2) from rfl] at h2
  rw [h2] at h1
  exact not_isPositiveFrame_figureEight_neg _ h1

/-- The plane figure-eight curve `t ↦ (cos t, sin 2t, 0)` alone is not an unfolding without
double points: its double point is a coincidence of two different points of the circle. -/
theorem vassilievFiltration.not_isUnfolding_figureEight_plane :
    ¬ vassilievFiltration.IsUnfolding (a := 0) (c := 1) (Manifold.Orientation.euclidean 3)
      (fun _ : Fin 0 → ℝ => Sum.elim (fun p => p.1.elim0)
        fun p => !₂[Real.cos p.2, Real.sin (2 * p.2), 0])
      Fin.elim0 Fin.elim0 := by
  intro h
  have h0 : (!₂[Real.cos (Real.pi / 2), Real.sin (2 * (Real.pi / 2)), 0] :
      EuclideanSpace ℝ (Fin 3)) =
      !₂[Real.cos (3 * Real.pi / 2), Real.sin (2 * (3 * Real.pi / 2)), 0] := by
    have h3 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    have h4 : 2 * (Real.pi / 2 + Real.pi) = Real.pi + 2 * Real.pi := by ring
    have h5 : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [h3, h4, h5, Real.cos_add_pi, Real.cos_pi_div_two, Real.sin_add_two_pi, neg_zero]
  rcases ((h.2.2 0).2.2.2.1 (Sum.inr (0, Real.pi / 2)) (Sum.inr (0, 3 * Real.pi / 2))).1 h0
    with h1 | ⟨l, -⟩
  · exact not_sameParam_figureEightA_B 0 h1
  · exact l.elim0

/-- The astroid `t ↦ (cos³ t, sin³ t, 0)`, an injective closed curve with four cusps, is not an
unfolding without double points: its velocity vanishes at the cusps. -/
theorem vassilievFiltration.not_isUnfolding_astroid :
    ¬ vassilievFiltration.IsUnfolding (a := 0) (c := 1) (Manifold.Orientation.euclidean 3)
      (fun _ : Fin 0 → ℝ => Sum.elim (fun p => p.1.elim0)
        fun p => !₂[Real.cos p.2 ^ 3, Real.sin p.2 ^ 3, 0])
      Fin.elim0 Fin.elim0 := by
  intro h
  apply (h.2.2 0).1 (Sum.inr (0, 0))
  exact (velocity_closedCurve Knot.astroidCurve 0 0).trans Knot.deriv_astroidCurve_zero

end Unfolding

/-- A face of an unfolding: fixing the last coordinate at a non-zero value `s` leaves an
unfolding of the remaining double points, the last double point having been resolved. -/
theorem vassilievFiltration.IsUnfolding.snoc {o : Manifold.Orientation I M}
    {F : (Fin (k + 1) → ℝ) → CurveParam a c → M} {A B : Fin (k + 1) → CurveParam a c}
    (h : vassilievFiltration.IsUnfolding o F A B) {s : ℝ} (hs : s ≠ 0) :
    vassilievFiltration.IsUnfolding o (fun u : Fin k → ℝ => F (Fin.snoc (α := fun _ => ℝ) u s))
      (fun l => A l.castSucc) (fun l => B l.castSucc) := by
  have hsnoc : ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞
      fun u : Fin k → ℝ => (Fin.snoc (α := fun _ => ℝ) u s : Fin (k + 1) → ℝ) :=
    (contDiff_snoc s).contMDiff
  have hends : ∀ (u : Fin (k + 1) → ℝ) (i : Fin a), F u (Sum.inl (i, 0)) = F 0 (Sum.inl (i, 0)) ∧
      F u (Sum.inl (i, 1)) = F 0 (Sum.inl (i, 1)) := fun u => (h.2.2 u).2.2.1
  refine ⟨fun i => (h.1 i).comp ((hsnoc.comp contMDiff_fst).prodMk contMDiff_snd),
    fun j => (h.2.1 j).comp ((hsnoc.comp contMDiff_fst).prodMk contMDiff_snd), fun u => ?_⟩
  obtain ⟨hvel, hproper, -, hinj, hframe⟩ := h.2.2 (Fin.snoc (α := fun _ => ℝ) u s)
  refine ⟨hvel, hproper, fun i => ⟨?_, ?_⟩, fun x y => ?_, fun l hl => ?_⟩
  · exact ((hends _ i).1).trans ((hends _ i).1).symm
  · exact ((hends _ i).2).trans ((hends _ i).2).symm
  · rw [hinj x y]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨l, hl, hAB⟩
      induction l using Fin.lastCases with
      | last => rw [Fin.snoc_last] at hl; exact absurd hl hs
      | cast l => rw [Fin.snoc_castSucc] at hl; exact ⟨l, hl, hAB⟩
    · rintro ⟨l, hl, hAB⟩
      exact ⟨l.castSucc, by rw [Fin.snoc_castSucc]; exact hl, hAB⟩
  · have h1 := hframe l.castSucc (by rw [Fin.snoc_castSucc]; exact hl)
    rw [drift_snoc, drift_snoc]
    exact h1

/-- The double points of the members of an unfolding are transverse and are crossed at
non-zero speed: where `u l = 0`, the velocities of the two branches at the `l`-th double point
and the velocity of their separation are linearly independent. -/
theorem vassilievFiltration.IsUnfolding.linearIndependent {o : Manifold.Orientation I M}
    {F : (Fin k → ℝ) → CurveParam a c → M} {A B : Fin k → CurveParam a c}
    (h : vassilievFiltration.IsUnfolding o F A B) {u : Fin k → ℝ} {l : Fin k} (hl : u l = 0) :
    LinearIndependent ℝ ![velocity I (F u) (A l), velocity I (F u) (B l),
      drift I F u l (A l) - drift I F u l (B l)] :=
  ((h.2.2 u).2.2.2.2 l hl).linearIndependent

/-- The singular link in the centre of an unfolding has exactly `k` double points and no triple
point: the `2k` marked points `A l`, `B l` are pairwise different points of the curves. -/
theorem vassilievFiltration.IsUnfolding.marked_injective {o : Manifold.Orientation I M}
    {F : (Fin k → ℝ) → CurveParam a c → M} {A B : Fin k → CurveParam a c}
    (h : vassilievFiltration.IsUnfolding o F A B) {l l' : Fin k} {b b' : Bool}
    (hs : SameParam (bif b then A l else B l) (bif b' then A l' else B l')) : l = l' ∧ b = b' :=
  branchParam_injective (fun u => (h.2.2 u).2.2.2.1) (fun u l hl => (h.2.2 u).2.2.2.2 l hl) hs

/-- For systems of closed curves, an unfolding unfolds a singular link in the sense of
`Knot.MarkedSingularLink.IsUnfolding`: the singular link in its centre, whose double points are the
marked points. -/
theorem vassilievFiltration.IsUnfolding.exists_singularLink [IsManifold I ∞ M] [T2Space M]
    {o : Manifold.Orientation I M}
    {F : (Fin k → ℝ) → CurveParam 0 c → M} {A B : Fin k → CurveParam 0 c}
    (h : vassilievFiltration.IsUnfolding o F A B) :
    ∃ K : Knot.MarkedSingularLink I M c k, K.IsUnfolding (fun u i t => F u (Sum.inr (i, t))) ∧
      ∀ l, A l = Sum.inr (K.branch l true) ∧ B l = Sum.inr (K.branch l false) :=
  ⟨singularLinkOfFamily h.2.1 (fun u => (h.2.2 u).1) (fun u => (h.2.2 u).2.2.2.1)
      (fun u l hl => (h.2.2 u).2.2.2.2 l hl) (h.2.2 0).2.1.2.2,
    isUnfolding_singularLinkOfFamily _ _ _ _ _,
    fun l => ⟨(inr_closedParam (A l)).symm, (inr_closedParam (B l)).symm⟩⟩

/-- Conversely, in a manifold without boundary an unfolding of a singular link, in the sense of
`Knot.MarkedSingularLink.IsUnfolding`, in which the velocities of the two branches and the velocity
of
their separation form positively oriented frames is an unfolding of systems of closed curves. -/
theorem vassilievFiltration.isUnfolding_of_singularLink [BoundarylessManifold I M]
    (o : Manifold.Orientation I M) {K : Knot.MarkedSingularLink I M c k}
    {F : (Fin k → ℝ) → Fin c → ℝ → M} (hF : K.IsUnfolding F)
    (hpos : ∀ (u : Fin k → ℝ) (l : Fin k), u l = 0 →
      IsPositiveFrame o (F u (K.branch l true).1 (K.branch l true).2)
        ![Knot.velocity I (F u (K.branch l true).1) (K.branch l true).2,
          Knot.velocity I (F u (K.branch l false).1) (K.branch l false).2,
          Knot.velocity I (fun s => F (Function.update u l s) (K.branch l true).1
              (K.branch l true).2) 0 -
            Knot.velocity I (fun s => F (Function.update u l s) (K.branch l false).1
              (K.branch l false).2) 0]) :
    vassilievFiltration.IsUnfolding o (fun u => Sum.elim (fun p => p.1.elim0) fun p => F u p.1 p.2)
      (fun l => Sum.inr (K.branch l true)) (fun l => Sum.inr (K.branch l false)) :=
  ⟨fun i => i.elim0, hF.1, fun u => ⟨velocity_closedFamily_ne_zero hF u,
    isProper_of_boundaryless _, fun i => i.elim0, closedFamily_eq_iff hF u,
    fun l hl => isPositiveFrame_closedFamily hpos u l hl⟩⟩

/-- Reversing all the parameters of an unfolding gives an unfolding for the opposite
orientation of the manifold: every double point is then crossed in the other direction, so that
the positive and the negative resolutions change places. -/
theorem vassilievFiltration.IsUnfolding.neg {o : Manifold.Orientation I M}
    {F : (Fin k → ℝ) → CurveParam a c → M} {A B : Fin k → CurveParam a c}
    (h : vassilievFiltration.IsUnfolding o F A B) :
    vassilievFiltration.IsUnfolding (-o) (fun u => F (-u)) A B := by
  have hneg : ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞ fun u : Fin k → ℝ => -u :=
    contDiff_neg.contMDiff
  refine ⟨fun i => (h.1 i).comp ((hneg.comp contMDiff_fst).prodMk contMDiff_snd),
    fun j => (h.2.1 j).comp ((hneg.comp contMDiff_fst).prodMk contMDiff_snd), fun u => ?_⟩
  obtain ⟨hvel, hproper, hends, hinj, hframe⟩ := h.2.2 (-u)
  refine ⟨hvel, hproper, fun i => ?_, fun x y => ?_, fun l hl => ?_⟩
  · show F (-u) _ = F (-0) _ ∧ F (-u) _ = F (-0) _
    rw [neg_zero]
    exact hends i
  · rw [hinj x y]
    simp only [Pi.neg_apply, neg_eq_zero]
  · have h1 := (hframe l (by rw [Pi.neg_apply, hl, neg_zero])).neg (o' := -o) rfl
    rw [drift_comp_neg, drift_comp_neg, ← neg_sub']
    exact h1

/-- The two branches at the double points of an unfolding may be listed in either order. -/
theorem vassilievFiltration.IsUnfolding.swap {o : Manifold.Orientation I M}
    {F : (Fin k → ℝ) → CurveParam a c → M} {A B : Fin k → CurveParam a c}
    (h : vassilievFiltration.IsUnfolding o F A B) : vassilievFiltration.IsUnfolding o F B A := by
  refine ⟨h.1, h.2.1, fun u => ?_⟩
  obtain ⟨hvel, hproper, hends, hinj, hframe⟩ := h.2.2 u
  refine ⟨hvel, hproper, hends, fun x y => ?_, fun l hl => ?_⟩
  · rw [hinj x y]
    exact or_congr_right (exists_congr fun l => and_congr_right fun _ => or_comm)
  · have h1 := (hframe l hl).swap
    rw [neg_sub] at h1
    have h2 : F u (B l) = F u (A l) :=
      (hinj _ _).2 (Or.inr ⟨l, hl, Or.inr ⟨SameParam.refl _, SameParam.refl _⟩⟩)
    rw [h2]
    exact h1

/-- Two strands in the thickened plane `ℂ × [0, 1]`: the vertical segment over the origin and
the strand over the path `t ↦ t - 1/2 + u t (1 - t) i`, which passes the segment on the side
given by the sign of `u` and meets it at the height `1/2` for `u = 0`.  For each orientation of
the thickened plane this family of pairs of arcs is an unfolding with one double point for the
orientation or for the opposite one. -/
theorem vassilievFiltration.exists_isUnfolding_strands
    (o : Manifold.Orientation (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (ℂ × unitInterval)) (h : unitInterval)
    (hh : (h : ℝ) = 1 / 2) :
    ∃ o', (o' = o ∨ o' = -o) ∧ vassilievFiltration.IsUnfolding (a := 2) (c := 0) o'
      (fun u : Fin 1 → ℝ => Sum.elim
        (fun p => ((if p.1 = 0 then (0 : ℂ) else (((p.2 : ℝ) - 1 / 2 : ℝ) : ℂ) +
          ((u 0 * ((p.2 : ℝ) * (1 - (p.2 : ℝ))) : ℝ) : ℂ) * Complex.I), p.2))
        fun p => p.1.elim0)
      (fun _ => Sum.inl (1, h)) (fun _ => Sum.inl (0, h)) := by
  obtain rfl : h = halfTime := Subtype.ext hh
  have key : ∀ o' : Manifold.Orientation (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (ℂ × unitInterval),
      (∀ (u : Fin 1 → ℝ) (l : Fin 1), u l = 0 →
        IsPositiveFrame o' (strandFamily u (strandA l))
          ![velocity (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (strandFamily u) (strandA l),
            velocity (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (strandFamily u) (strandB l),
            drift (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) strandFamily u l (strandA l) -
              drift (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) strandFamily u l (strandB l)]) →
      vassilievFiltration.IsUnfolding o' strandFamily strandA strandB := fun o' hframe =>
    ⟨contMDiff_strandFamily, fun j => j.elim0, fun u => ⟨velocity_strandFamily_ne_zero u,
      isProper_graphSystem _, strandFamily_ends u, strandFamily_eq_iff u, hframe u⟩⟩
  rcases isPositiveFrame_strandFamily_or_neg o with h | h
  · exact ⟨o, Or.inl rfl, key o h⟩
  · exact ⟨-o, Or.inr rfl, key (-o) h⟩

/-! ### The filtration -/

/-- The sum of the coefficients vanishes on every term `J_k(γ₀)` with `k ≥ 1`: the resolutions
of a double point enter with opposite signs. -/
theorem lift_one_eq_zero_of_mem_vassilievFiltration (o : Manifold.Orientation I M)
    (γ₀ : Link I M P c) (k : ℕ)
    {x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))}
    (hx : x ∈ vassilievFiltration o γ₀ (k + 1)) :
    FreeAbelianGroup.lift (fun _ => (1 : ℤ)) x = 0 := by
  have hle : vassilievFiltration o γ₀ (k + 1) ≤
      (FreeAbelianGroup.lift (fun _ : Quot (Equivalent (I := I) (M := M) (P := P) (c := c)) =>
        (1 : ℤ))).ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro x ⟨F, A, B, R, -, -, -, rfl⟩
    exact lift_one_sum_sign k fun ε => Quot.mk _ (R ε)
  exact hle hx

/-- The class of a link lies in no term `J_k(γ₀)` with `k ≥ 1`. -/
theorem of_notMem_vassilievFiltration_succ (o : Manifold.Orientation I M) (γ₀ γ : Link I M P c)
    (k : ℕ) : FreeAbelianGroup.of (Quot.mk _ γ) ∉ vassilievFiltration o γ₀ (k + 1) := by
  intro h
  have h0 := lift_one_eq_zero_of_mem_vassilievFiltration o γ₀ k h
  rw [FreeAbelianGroup.lift_apply_of] at h0
  exact one_ne_zero h0

/-- The class of a link homotopic to `γ₀` lies in `J_0(γ₀)`. -/
theorem of_mem_vassilievFiltration_zero (o : Manifold.Orientation I M) {γ₀ γ : Link I M P c}
    (h : CurveHomotopic γ.curves γ₀.curves) :
    FreeAbelianGroup.of (Quot.mk _ γ) ∈ vassilievFiltration o γ₀ 0 := by
  refine AddSubgroup.subset_closure ⟨fun _ => γ.curves, Fin.elim0, Fin.elim0, fun _ => γ,
    vassilievFiltration.isUnfolding_const o γ, h, fun _ => rfl, ?_⟩
  simp

/-- A crossing change: the two resolutions of a singular link with one double point differ by
an element of `J_1`. -/
theorem sub_mem_vassilievFiltration_one {o : Manifold.Orientation I M}
    {F : (Fin 1 → ℝ) → CurveParam a c → M} {A B : Fin 1 → CurveParam a c}
    (h : vassilievFiltration.IsUnfolding o F A B) {γ γ' : Link I M P c}
    (hγ : γ.curves = F fun _ => 1) (hγ' : γ'.curves = F fun _ => -1) :
    FreeAbelianGroup.of (Quot.mk _ γ) - FreeAbelianGroup.of (Quot.mk _ γ') ∈
      vassilievFiltration o γ 1 := by
  refine AddSubgroup.subset_closure ⟨F, A, B, fun ε => if ε 0 then γ else γ', h, ?_, fun ε => ?_,
    ?_⟩
  · rw [hγ]
    exact h.curveHomotopic _
  · have hε : (fun l : Fin 1 => if ε l then (1 : ℝ) else -1) = fun _ => if ε 0 then 1 else -1 := by
      funext l
      rw [Subsingleton.elim l 0]
    rw [hε]
    cases hb : ε 0
    · simpa [hb] using hγ'
    · simpa [hb] using hγ
  · rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
    simp [sub_eq_add_neg]

/-- The knots `t ↦ (cos t, sin 2t, ± sin t)` in Euclidean `3`-space are the two resolutions of
the plane figure-eight curve.  The difference of their classes lies in `J_1`, and their sum, the
same two classes without the sign, does not. -/
theorem exists_sub_mem_and_add_notMem_vassilievFiltration_one :
    ∃ γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 1,
      (∀ t, γ.toFun 0 t = !₂[Real.cos t, Real.sin (2 * t), Real.sin t]) ∧
      (∀ t, γ'.toFun 0 t = !₂[Real.cos t, Real.sin (2 * t), -Real.sin t]) ∧
      FreeAbelianGroup.of (Quot.mk _ γ) - FreeAbelianGroup.of (Quot.mk _ γ') ∈
        vassilievFiltration (Manifold.Orientation.euclidean 3) γ 1 ∧
      FreeAbelianGroup.of (Quot.mk _ γ) + FreeAbelianGroup.of (Quot.mk _ γ') ∉
        vassilievFiltration (Manifold.Orientation.euclidean 3) γ 1 := by
  refine ⟨figureEightKnot 1 one_ne_zero, figureEightKnot (-1) (neg_ne_zero.2 one_ne_zero),
    figureEightKnot_one_toFun, figureEightKnot_neg_one_toFun, ?_, fun h => ?_⟩
  · exact sub_mem_vassilievFiltration_one vassilievFiltration.isUnfolding_figureEight
      (curves_figureEightKnot _ _) (curves_figureEightKnot _ _)
  · have h0 := lift_one_eq_zero_of_mem_vassilievFiltration _ _ 0 h
    rw [map_add, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of] at h0
    norm_num at h0

/-- The terms of the filtration are the same for homotopic links `γ₀`. -/
theorem vassilievFiltration_congr (o : Manifold.Orientation I M) {γ₀ γ₀' : Link I M P c}
    (h : CurveHomotopic γ₀.curves γ₀'.curves) (k : ℕ) :
    vassilievFiltration o γ₀ k = vassilievFiltration o γ₀' k := by
  have key : ∀ {γ₁ γ₂ : Link I M P c}, CurveHomotopic γ₁.curves γ₂.curves →
      vassilievFiltration o γ₁ k ≤ vassilievFiltration o γ₂ k := by
    intro γ₁ γ₂ h12
    refine (AddSubgroup.closure_le _).2 ?_
    rintro x ⟨F, A, B, R, hF, h0, hR, rfl⟩
    exact AddSubgroup.subset_closure ⟨F, A, B, R, hF, h0.trans h12, hR, rfl⟩
  exact le_antisymm (key h) (key h.symm)

/-- The filtration is descending: `J_{k+1}(γ₀)` is contained in `J_k(γ₀)`. -/
theorem vassilievFiltration_succ_le (o : Manifold.Orientation I M) (γ₀ : Link I M P c) (k : ℕ) :
    vassilievFiltration o γ₀ (k + 1) ≤ vassilievFiltration o γ₀ k := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro x ⟨F, A, B, R, hF, h0, hR, rfl⟩
  have hface : ∀ (b : Bool) (s : ℝ), s ≠ 0 → s = (if b then 1 else -1) →
      ∑ ε : Fin k → Bool, (∏ l, if ε l then (1 : ℤ) else -1) •
        FreeAbelianGroup.of (Quot.mk _ (R (Fin.snoc (α := fun _ => Bool) ε b))) ∈
          vassilievFiltration o γ₀ k := by
    intro b s hs hsb
    refine AddSubgroup.subset_closure ⟨fun u => F (Fin.snoc (α := fun _ => ℝ) u s),
      fun l => A l.castSucc, fun l => B l.castSucc,
      fun ε => R (Fin.snoc (α := fun _ => Bool) ε b), hF.snoc hs,
      (hF.curveHomotopic _).symm.trans h0, fun ε => ?_, rfl⟩
    rw [hR]
    congr 1
    funext l
    induction l using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact hsb.symm
    | cast l => simp only [Fin.snoc_castSucc]
  rw [SetLike.mem_coe, sum_sign_snoc]
  exact sub_mem (hface true 1 one_ne_zero (by simp)) (hface false (-1) (by simp) (by simp))

/-- Every term `J_k(γ₀)` lies in the subgroup generated by the classes of the links homotopic to
`γ₀`, which is the free abelian group on these classes: the group in which the source defines
the filtration. -/
theorem vassilievFiltration_le_closure_curveHomotopic (o : Manifold.Orientation I M)
    (γ₀ : Link I M P c) (k : ℕ) :
    vassilievFiltration o γ₀ k ≤ AddSubgroup.closure
      {x | ∃ γ : Link I M P c, CurveHomotopic γ.curves γ₀.curves ∧
        x = FreeAbelianGroup.of (Quot.mk _ γ)} := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro x ⟨F, A, B, R, hF, h0, hR, rfl⟩
  refine sum_mem fun ε _ => zsmul_mem (AddSubgroup.subset_closure ?_) _
  refine ⟨R ε, ?_, rfl⟩
  rw [hR]
  exact (hF.curveHomotopic _).symm.trans h0

/-- The term `J_0(γ₀)` is the whole group of the source: it is generated by the classes of the
links homotopic to `γ₀`. -/
theorem vassilievFiltration_zero (o : Manifold.Orientation I M) (γ₀ : Link I M P c) :
    vassilievFiltration o γ₀ 0 = AddSubgroup.closure
      {x | ∃ γ : Link I M P c, CurveHomotopic γ.curves γ₀.curves ∧
        x = FreeAbelianGroup.of (Quot.mk _ γ)} := by
  refine le_antisymm (vassilievFiltration_le_closure_curveHomotopic o γ₀ 0) ?_
  refine (AddSubgroup.closure_le _).2 ?_
  rintro x ⟨γ, hγ, rfl⟩
  exact of_mem_vassilievFiltration_zero o hγ

/-- Every link whose class occurs, with a non-zero coefficient, in an element of `J_k(γ₀)` is
homotopic to `γ₀`. -/
theorem curveHomotopic_of_mem_support (o : Manifold.Orientation I M) (γ₀ : Link I M P c) (k : ℕ)
    {x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))}
    (hx : x ∈ vassilievFiltration o γ₀ k) {γ : Link I M P c} (hγ : Quot.mk _ γ ∈ x.support) :
    CurveHomotopic γ.curves γ₀.curves := by
  have hx' := vassilievFiltration_le_closure_curveHomotopic o γ₀ k hx
  clear hx
  classical
  induction hx' using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨γ₁, h1, rfl⟩ := hy
    rw [FreeAbelianGroup.support_of, Finset.mem_singleton] at hγ
    have heq : γ.Equivalent γ₁ := equivalent_equivalence.eqvGen_iff.1 (Quot.eq.1 hγ)
    exact heq.curveHomotopic.trans h1
  | zero => simp at hγ
  | add y z _ _ hy hz =>
    rcases Finset.mem_union.1 (FreeAbelianGroup.support_add y z hγ) with h | h
    · exact hy h
    · exact hz h
  | neg y _ hy =>
    rw [FreeAbelianGroup.support_neg] at hγ
    exact hy hγ

/-- The class of a link lies in `J_0(γ₀)` exactly when the link is homotopic to `γ₀`. -/
theorem of_mem_vassilievFiltration_zero_iff (o : Manifold.Orientation I M) {γ₀ γ : Link I M P c} :
    FreeAbelianGroup.of (Quot.mk _ γ) ∈ vassilievFiltration o γ₀ 0 ↔
      CurveHomotopic γ.curves γ₀.curves := by
  refine ⟨fun h => curveHomotopic_of_mem_support o γ₀ 0 h ?_, of_mem_vassilievFiltration_zero o⟩
  rw [FreeAbelianGroup.support_of]
  exact Finset.mem_singleton_self _

/-- If the manifold is not of dimension three, the terms `J_k(γ₀)` with `k ≥ 1` are zero. -/
theorem vassilievFiltration_succ_eq_bot (o : Manifold.Orientation I M) (γ₀ : Link I M P c) (k : ℕ)
    (hdim : finrank ℝ E ≠ 3) : vassilievFiltration o γ₀ (k + 1) = ⊥ := by
  refine AddSubgroup.closure_eq_bot_iff.2 ?_
  rintro x ⟨F, A, B, R, hF, -⟩
  exact absurd (hF.finrank_eq_three 0) hdim

/-- The filtrations of links that are not homotopic have nothing in common: an element of a
term of the filtration of `γ₀` and of a term of the filtration of `γ₀'` is zero when `γ₀` and
`γ₀'` are not homotopic.  So the filtration on the free abelian group on all classes of links of
the pattern is the direct sum of the filtrations over the homotopy classes. -/
theorem eq_zero_of_mem_vassilievFiltration_of_not_curveHomotopic (o : Manifold.Orientation I M)
    {γ₀ γ₀' : Link I M P c} (hne : ¬ CurveHomotopic γ₀.curves γ₀'.curves) {k k' : ℕ}
    {x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))}
    (hx : x ∈ vassilievFiltration o γ₀ k) (hx' : x ∈ vassilievFiltration o γ₀' k') : x = 0 := by
  by_contra hx0
  obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.2
    (fun he => hx0 (FreeAbelianGroup.support_eq_empty.1 he))
  obtain ⟨γ, rfl⟩ := Quot.exists_rep q
  exact hne ((curveHomotopic_of_mem_support o γ₀ k hx hq).symm.trans
    (curveHomotopic_of_mem_support o γ₀' k' hx' hq))

/-- In Euclidean `3`-space, for links without arcs, `J_k(γ₀)` is generated by the signed sums
over the positive complete resolutions, in the sense of
`Knot.MarkedSingularLink.IsPositiveResolution`, of the singular links with `k` double points: the
resolution with `m` negative crossings enters with the sign `(-1) ^ m`. -/
theorem vassilievFiltration_euclidean_eq_closure
    {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}
    (γ₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c) (k : ℕ) :
    vassilievFiltration (Manifold.Orientation.euclidean 3) γ₀ k = AddSubgroup.closure
      {x | ∃ (K : Knot.MarkedSingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c k)
        (R : (Fin k → Bool) → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c),
        K.IsPositiveResolution (fun ε => (R ε).toLink) ∧ x = ∑ ε : Fin k → Bool,
          (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
            FreeAbelianGroup.of (Quot.mk _ (R ε))} := by
  refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) ((AddSubgroup.closure_le _).2 ?_)
  · rintro x ⟨F, A, B, R, hF, -, hR, rfl⟩
    refine AddSubgroup.subset_closure ⟨singularLinkOfFamily hF.2.1 (fun u => (hF.2.2 u).1)
      (fun u => (hF.2.2 u).2.2.2.1) (fun u l hl => (hF.2.2 u).2.2.2.2 l hl) (hF.2.2 0).2.1.2.2, R,
      ⟨fun u i t => F u (Sum.inr (i, t)), isUnfolding_singularLinkOfFamily _ _ _ _ _,
        tripleProduct_pos_of_family fun u l hl => (hF.2.2 u).2.2.2.2 l hl,
        fun ε i t => congrFun (hR ε) (Sum.inr (i, t))⟩, ?_⟩
    simp only [prod_sign_eq_neg_one_pow]
  · rintro x ⟨K, R, ⟨F, hF, hpos, hT⟩, rfl⟩
    have hU := vassilievFiltration.isUnfolding_of_singularLink
      (Manifold.Orientation.euclidean 3) hF fun u l hl =>
        (isPositiveFrame_euclidean_iff_tripleProduct _ _ _ _).2 (hpos u l hl)
    have hR : ∀ ε, (R ε).curves = (fun u : Fin k → ℝ => (Sum.elim (fun p => p.1.elim0)
        fun p => F u p.1 p.2 : CurveParam 0 c → EuclideanSpace ℝ (Fin 3)))
          fun l => if ε l then 1 else -1 := by
      intro ε
      funext x
      rcases x with p | p
      · exact p.1.elim0
      · exact hT ε p.1 p.2
    refine AddSubgroup.subset_closure ⟨_, _, _, R, hU, ?_, hR, ?_⟩
    · have h2 := Link.curveHomotopic_of_normedSpace (R fun _ => true) γ₀
      rw [hR] at h2
      exact (hU.curveHomotopic _).trans h2
    · simp only [prod_sign_eq_neg_one_pow]

/-- The filtration does not depend on the orientation of the manifold, which only decides which
resolution of a double point is the positive one: for the opposite orientation every generator
changes by the sign `(-1) ^ k`. -/
theorem vassilievFiltration_neg (o : Manifold.Orientation I M) (γ₀ : Link I M P c) (k : ℕ) :
    vassilievFiltration (-o) γ₀ k = vassilievFiltration o γ₀ k := by
  have key : ∀ o : Manifold.Orientation I M,
      vassilievFiltration o γ₀ k ≤ vassilievFiltration (-o) γ₀ k := by
    intro o
    refine (AddSubgroup.closure_le _).2 ?_
    rintro x ⟨F, A, B, R, hF, h0, hR, rfl⟩
    have hmem : ∑ ε : Fin k → Bool, (∏ l, if ε l then (1 : ℤ) else -1) •
        FreeAbelianGroup.of (Quot.mk _ (R fun l => !ε l)) ∈ vassilievFiltration (-o) γ₀ k := by
      refine AddSubgroup.subset_closure ⟨fun u => F (-u), A, B, fun ε => R fun l => !ε l,
        hF.neg, ?_, fun ε => ?_, rfl⟩
      · show CurveHomotopic (F (-0)) _
        rw [neg_zero]
        exact h0
      · rw [hR]
        congr 1
        funext l
        cases hε : ε l <;> simp [hε]
    rw [sum_sign_comp_not k fun ε => FreeAbelianGroup.of (Quot.mk _ (R ε))] at hmem
    have h2 := zsmul_mem hmem ((-1 : ℤ) ^ k)
    rw [smul_smul, ← pow_add, Even.neg_one_pow ⟨k, rfl⟩, one_smul] at h2
    exact h2
  have hnn : - -o = o := by
    cases o with
    | mk f h =>
      show Manifold.Orientation.neg (Manifold.Orientation.neg ⟨f, h⟩) = ⟨f, h⟩
      simp only [Manifold.Orientation.neg]
      congr 1
      funext x
      exact neg_neg (f x)
  refine le_antisymm ?_ (key o)
  have h1 := key (-o)
  rwa [hnn] at h1

/-! ### `V_k`-equivalence -/

/-- Every link is `V_k`-equivalent to itself. -/
theorem vEquivalent_refl (o : Manifold.Orientation I M) (k : ℕ) (γ : Link I M P c) :
    VEquivalent o k γ γ := by
  unfold VEquivalent
  rw [sub_self]
  exact zero_mem _

/-- Equivalent links are `V_k`-equivalent for every `k`. -/
theorem Equivalent.vEquivalent {γ γ' : Link I M P c} (h : γ.Equivalent γ')
    (o : Manifold.Orientation I M) (k : ℕ) : VEquivalent o k γ γ' := by
  unfold VEquivalent
  rw [Quot.sound h, sub_self]
  exact zero_mem _

/-- Two links are `V_k`-equivalent exactly when no invariant of type `k`, that is no additive
map on the free abelian group on the classes of links which vanishes on `J_{k+1}(γ)`, with
values in any abelian group, takes different values on them. -/
theorem vEquivalent_iff_forall_hom (o : Manifold.Orientation I M) (k : ℕ) (γ γ' : Link I M P c) :
    VEquivalent o k γ γ' ↔ ∀ (G : Type uM) [AddCommGroup G]
      (f : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c))) →+ G),
      (∀ x ∈ vassilievFiltration o γ (k + 1), f x = 0) →
        f (FreeAbelianGroup.of (Quot.mk _ γ)) = f (FreeAbelianGroup.of (Quot.mk _ γ')) := by
  constructor
  · intro h G _ f hf
    have h1 := hf _ h
    rw [map_sub, sub_eq_zero] at h1
    exact h1
  · intro h
    have h1 := h _ (QuotientAddGroup.mk' (vassilievFiltration o γ (k + 1)))
      (fun x hx => (QuotientAddGroup.eq_zero_iff x).2 hx)
    have h2 := QuotientAddGroup.eq.1 h1
    have h3 := neg_mem h2
    rw [neg_add', neg_neg] at h3
    exact h3

/-- The two resolutions of a singular link with one double point are `V_0`-equivalent. -/
theorem vEquivalent_zero_of_isUnfolding {o : Manifold.Orientation I M}
    {F : (Fin 1 → ℝ) → CurveParam a c → M} {A B : Fin 1 → CurveParam a c}
    (h : vassilievFiltration.IsUnfolding o F A B) {γ γ' : Link I M P c}
    (hγ : γ.curves = F fun _ => 1) (hγ' : γ'.curves = F fun _ => -1) : VEquivalent o 0 γ γ' :=
  sub_mem_vassilievFiltration_one h hγ hγ'

/-- The knots `t ↦ (cos t, sin 2t, ± sin t)` in Euclidean `3`-space, the two resolutions of the
plane figure-eight curve, are `V_0`-equivalent. -/
theorem exists_vEquivalent_zero_figureEight :
    ∃ γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 1,
      (∀ t, γ.toFun 0 t = !₂[Real.cos t, Real.sin (2 * t), Real.sin t]) ∧
      (∀ t, γ'.toFun 0 t = !₂[Real.cos t, Real.sin (2 * t), -Real.sin t]) ∧
      VEquivalent (Manifold.Orientation.euclidean 3) 0 γ γ' :=
  ⟨figureEightKnot 1 one_ne_zero, figureEightKnot (-1) (neg_ne_zero.2 one_ne_zero),
    figureEightKnot_one_toFun, figureEightKnot_neg_one_toFun,
    vEquivalent_zero_of_isUnfolding vassilievFiltration.isUnfolding_figureEight
      (curves_figureEightKnot _ _) (curves_figureEightKnot _ _)⟩

/-- `V_k`-equivalent links are homotopic relative to the end points. -/
theorem VEquivalent.curveHomotopic {o : Manifold.Orientation I M} {k : ℕ} {γ γ' : Link I M P c}
    (h : VEquivalent o k γ γ') : CurveHomotopic γ.curves γ'.curves := by
  by_cases heq : γ.Equivalent γ'
  · exact heq.curveHomotopic
  · refine (curveHomotopic_of_mem_support o γ k.succ h ?_).symm
    rw [FreeAbelianGroup.mem_support_iff, map_sub]
    have h1 : FreeAbelianGroup.coeff (Quot.mk _ γ') (FreeAbelianGroup.of (Quot.mk Equivalent γ)) =
        0 := by
      rw [← FreeAbelianGroup.notMem_support_iff, FreeAbelianGroup.support_of,
        Finset.mem_singleton]
      intro h2
      exact heq (equivalent_equivalence.eqvGen_iff.1 (Quot.eq.1 h2.symm))
    have h2 : FreeAbelianGroup.coeff (Quot.mk _ γ') (FreeAbelianGroup.of (Quot.mk Equivalent γ')) ≠
        0 := by
      rw [← FreeAbelianGroup.mem_support_iff, FreeAbelianGroup.support_of]
      exact Finset.mem_singleton_self _
    rw [h1, zero_sub]
    exact neg_ne_zero.2 h2

/-- The definition of `V_k`-equivalence in the source, with a base link `γ₀`: for links `γ`
and `γ'` of which the first is homotopic to `γ₀`, being `V_k`-equivalent means that the
difference of their classes lies in `J_{k+1}(γ₀)`. -/
theorem vEquivalent_iff_of_curveHomotopic (o : Manifold.Orientation I M) (k : ℕ)
    {γ₀ γ : Link I M P c} (γ' : Link I M P c) (h : CurveHomotopic γ.curves γ₀.curves) :
    VEquivalent o k γ γ' ↔ FreeAbelianGroup.of (Quot.mk _ γ) - FreeAbelianGroup.of (Quot.mk _ γ') ∈
      vassilievFiltration o γ₀ (k + 1) := by
  unfold VEquivalent
  rw [vassilievFiltration_congr o h]

/-- `V_k`-equivalence is symmetric. -/
theorem VEquivalent.symm {o : Manifold.Orientation I M} {k : ℕ} {γ γ' : Link I M P c}
    (h : VEquivalent o k γ γ') : VEquivalent o k γ' γ := by
  have h1 := h.curveHomotopic
  unfold VEquivalent at h ⊢
  rw [← vassilievFiltration_congr o h1, ← neg_sub]
  exact neg_mem h

/-- `V_k`-equivalence is transitive. -/
theorem VEquivalent.trans {o : Manifold.Orientation I M} {k : ℕ} {γ γ' γ'' : Link I M P c}
    (h : VEquivalent o k γ γ') (h' : VEquivalent o k γ' γ'') : VEquivalent o k γ γ'' := by
  have h1 := h.curveHomotopic
  unfold VEquivalent at h h' ⊢
  rw [← vassilievFiltration_congr o h1] at h'
  have h2 := add_mem h h'
  rw [sub_add_sub_cancel] at h2
  exact h2

/-- `V_{k+1}`-equivalent links are `V_k`-equivalent. -/
theorem VEquivalent.of_succ {o : Manifold.Orientation I M} {k : ℕ} {γ γ' : Link I M P c}
    (h : VEquivalent o (k + 1) γ γ') : VEquivalent o k γ γ' :=
  vassilievFiltration_succ_le o γ (k + 1) h

/-- If the manifold is not of dimension three, `V_k`-equivalence is equivalence of links. -/
theorem vEquivalent_iff_equivalent_of_finrank_ne (o : Manifold.Orientation I M) (k : ℕ)
    (γ γ' : Link I M P c) (hdim : finrank ℝ E ≠ 3) : VEquivalent o k γ γ' ↔ γ.Equivalent γ' := by
  unfold VEquivalent
  rw [vassilievFiltration_succ_eq_bot o γ k hdim, AddSubgroup.mem_bot, sub_eq_zero,
    FreeAbelianGroup.of_injective.eq_iff, Quot.eq, equivalent_equivalence.eqvGen_iff]

/-- In the plane, which is not of dimension three, two concentric circles of radii `r₀ ≠ r₁`
are homotopic to the same circles with their labels exchanged, but not `V_0`-equivalent to them:
no isotopy of the plane exchanges the two circles. -/
theorem exists_curveHomotopic_and_not_vEquivalent_zero (r₀ r₁ : ℝ) (h₀ : 0 < r₀) (h₁ : 0 < r₁)
    (h : r₀ ≠ r₁) :
    ∃ γ γ' : Link 𝓘(ℝ, ℂ) ℂ (fun e : Fin 0 × Bool => e.1.elim0) 2,
      (∀ t : ℝ, γ.toFun 0 t = r₀ * Complex.exp (t * Complex.I)) ∧
      (∀ t : ℝ, γ.toFun 1 t = r₁ * Complex.exp (t * Complex.I)) ∧
      (∀ t : ℝ, γ'.toFun 0 t = r₁ * Complex.exp (t * Complex.I)) ∧
      (∀ t : ℝ, γ'.toFun 1 t = r₀ * Complex.exp (t * Complex.I)) ∧
      CurveHomotopic γ.curves γ'.curves ∧
      ∀ o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ, ¬ VEquivalent o 0 γ γ' := by
  refine ⟨concentricCircles r₀ r₁ h₀ h₁ h, concentricCircles r₁ r₀ h₁ h₀ h.symm,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    Link.curveHomotopic_of_normedSpace _ _, fun o => ?_⟩
  rw [vEquivalent_iff_equivalent_of_finrank_ne o 0 _ _
    (by rw [Complex.finrank_real_complex]; norm_num)]
  exact not_equivalent_concentricCircles_swap r₀ r₁ h₀ h₁ h

/-- A Vassiliev invariant of order at most `d` of closed links, in the sense of
`Knot.Link.IsVassilievOfOrderLE`, extended additively to formal sums of classes of links without
arcs, vanishes on every term `J_k(γ₀)` with `k > d`. -/
theorem lift_eq_zero_of_mem_vassilievFiltration_of_isVassilievOfOrderLE
    {o : Manifold.Orientation I M} {P : Fin 0 × Bool → M} {γ₀ : Link I M P c} {d k : ℕ}
    (hdk : d < k) {G : Type*} [AddCommGroup G] {v : Knot.Link I M c → G}
    (hv : Knot.Link.IsVassilievOfOrderLE d v)
    {φ : Quot (Equivalent (I := I) (M := M) (P := P) (c := c)) → G}
    (hφ : ∀ γ : Link I M P c, φ (Quot.mk _ γ) = v γ.toLink)
    {x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))}
    (hx : x ∈ vassilievFiltration o γ₀ k) : FreeAbelianGroup.lift φ x = 0 := by
  have hle : vassilievFiltration o γ₀ k ≤ (FreeAbelianGroup.lift φ).ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro x ⟨F, A, B, R, hF, -, hR, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sum]
    simp only [map_zsmul, FreeAbelianGroup.lift_apply_of, hφ]
    exact sum_sign_smul_eq_zero_of_isVassilievOfOrderLE hdk hF.2.1
      (fun u => (hF.2.2 u).1) (fun u => (hF.2.2 u).2.2.2.1)
      (fun u l hl => (hF.2.2 u).2.2.2.2 l hl) (hF.2.2 0).2.1.2.2 hR hv
  exact hle hx

/-- `V_k`-equivalent links without arcs take the same value under every Vassiliev invariant of
order at most `k`, in the sense of `Knot.Link.IsVassilievOfOrderLE`. -/
theorem VEquivalent.eq_of_isVassilievOfOrderLE {o : Manifold.Orientation I M} {k : ℕ}
    {P : Fin 0 × Bool → M} {γ γ' : Link I M P c} (h : VEquivalent o k γ γ') {G : Type*}
    [AddCommGroup G] {v : Knot.Link I M c → G} (hv : Knot.Link.IsVassilievOfOrderLE k v) :
    v γ.toLink = v γ'.toLink := by
  have := γ.isManifold
  have := γ.t2Space
  have h1 := lift_eq_zero_of_mem_vassilievFiltration_of_isVassilievOfOrderLE (Nat.lt_succ_self k)
    hv (φ := Quot.lift (fun γ => v γ.toLink) fun γ₁ γ₂ h12 => hv.1 _ _ h12.isotopic_toLink)
    (fun _ => rfl) h
  rwa [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
    sub_eq_zero] at h1

/-- **`V_k`-equivalence and Vassiliev invariants.**  Two links without arcs in Euclidean
`3`-space are `V_k`-equivalent exactly when no Vassiliev invariant of order at most `k`, in the
sense of `Knot.Link.IsVassilievOfOrderLE`, with values in any abelian group, tells them apart. -/
theorem vEquivalent_euclidean_iff_forall_isVassilievOfOrderLE
    {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)} (k : ℕ)
    (γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c) :
    VEquivalent (Manifold.Orientation.euclidean 3) k γ γ' ↔
      ∀ (G : Type) [AddCommGroup G] (v : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c → G),
        Knot.Link.IsVassilievOfOrderLE k v → v γ.toLink = v γ'.toLink := by
  refine ⟨fun h G _ v hv => h.eq_of_isVassilievOfOrderLE hv, fun h => ?_⟩
  have hof : ∀ γ₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c, Link.ofLink γ₁.toLink = γ₁ :=
    fun γ₁ => curves_injective (funext fun x => by
      rcases x with p | p
      · exact p.1.elim0
      · rfl)
  have hv : Knot.Link.IsVassilievOfOrderLE k fun L =>
      (QuotientAddGroup.mk (FreeAbelianGroup.of (Quot.mk Equivalent (Link.ofLink (P := P) L))) :
        _ ⧸ vassilievFiltration (Manifold.Orientation.euclidean 3) γ (k + 1)) := by
    refine (Knot.Link.isVassilievOfOrderLE_iff_forall_pos k _).2
      ⟨fun L L' hL => ?_, fun m K F T hm hF hpos hT => ?_⟩
    · rw [Quot.sound (equivalent_of_isotopic_toLink (γ := Link.ofLink L) (γ' := Link.ofLink L') hL)]
    · simp only [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_sum]
      refine (QuotientAddGroup.eq_zero_iff _).2 (antitone_nat_of_succ_le
        (fun n => vassilievFiltration_succ_le _ γ n) (Nat.succ_le_of_lt hm) ?_)
      rw [vassilievFiltration_euclidean_eq_closure]
      exact AddSubgroup.subset_closure ⟨K, fun ε => Link.ofLink (T ε), ⟨F, hF, hpos, hT⟩, rfl⟩
  have h1 := h _ _ hv
  rw [hof, hof] at h1
  exact (QuotientAddGroup.eq_iff_sub_mem.1 h1)

/-- The two circles `t ↦ (cos t, sin t, 0)` and `t ↦ (3 + cos t, 0, sin t)` of Euclidean
`3`-space lie apart; with the second circle centred at `(1, 0, 0)` they form the Hopf link.
The two links differ by a crossing change and are `V_0`-equivalent, but they are not
`V_1`-equivalent: the linking number, an invariant of order one, tells them apart. -/
theorem exists_vEquivalent_zero_and_not_vEquivalent_one :
    ∃ γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 2,
      (∀ t, γ.toFun 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
      (∀ t, γ.toFun 1 t = !₂[3 + Real.cos t, 0, Real.sin t]) ∧
      (∀ t, γ'.toFun 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
      (∀ t, γ'.toFun 1 t = !₂[1 + Real.cos t, 0, Real.sin t]) ∧
      VEquivalent (Manifold.Orientation.euclidean 3) 0 γ γ' ∧
      ¬ VEquivalent (Manifold.Orientation.euclidean 3) 1 γ γ' := by
  have hU := vassilievFiltration.isUnfolding_of_singularLink
    (Manifold.Orientation.euclidean 3) Vassiliev.isUnfolding_crossingFamily fun u l hl =>
      (isPositiveFrame_euclidean_iff_tripleProduct _ _ _ _).2
        (tripleProduct_crossingFamilyPi_pos u l hl)
  refine ⟨Link.ofLink (Vassiliev.crossingResolution fun _ => true),
    Link.ofLink (Vassiliev.crossingResolution fun _ => false), crossingResolution_true_zero,
    crossingResolution_true_one, crossingResolution_false_zero, crossingResolution_false_one,
    vEquivalent_zero_of_isUnfolding hU ?_ ?_, fun h => ?_⟩
  · funext x
    rcases x with p | p
    · exact p.1.elim0
    · rfl
  · funext x
    rcases x with p | p
    · exact p.1.elim0
    · rfl
  · have h1 := h.eq_of_isVassilievOfOrderLE (Knot.Link.isVassilievOfOrderLE_one_linkingNumber 0 1)
    have h2 := linkingNumber_crossingResolution_sub
    have h3 : (Vassiliev.crossingResolution fun _ => true).linkingNumber 0 1 =
        (Vassiliev.crossingResolution fun _ => false).linkingNumber 0 1 := h1
    rw [h3, sub_self] at h2
    exact zero_ne_one h2

/-- For the two circles lying apart and the Hopf link of
`exists_vEquivalent_zero_and_not_vEquivalent_one`, the difference of the two classes is an
element of `J_1` that does not lie in `J_2`: the two links are the resolutions of two circles
meeting in a point, and the linking number tells them apart. -/
theorem exists_sub_mem_vassilievFiltration_one_and_notMem_two :
    ∃ γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 2,
      (∀ t, γ.toFun 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
      (∀ t, γ.toFun 1 t = !₂[3 + Real.cos t, 0, Real.sin t]) ∧
      (∀ t, γ'.toFun 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
      (∀ t, γ'.toFun 1 t = !₂[1 + Real.cos t, 0, Real.sin t]) ∧
      FreeAbelianGroup.of (Quot.mk _ γ) - FreeAbelianGroup.of (Quot.mk _ γ') ∈
        vassilievFiltration (Manifold.Orientation.euclidean 3) γ 1 ∧
      FreeAbelianGroup.of (Quot.mk _ γ) - FreeAbelianGroup.of (Quot.mk _ γ') ∉
        vassilievFiltration (Manifold.Orientation.euclidean 3) γ 2 :=
  exists_vEquivalent_zero_and_not_vEquivalent_one

/-- `V_k`-equivalence does not depend on the orientation of the manifold. -/
theorem vEquivalent_neg_iff (o : Manifold.Orientation I M) (k : ℕ) (γ γ' : Link I M P c) :
    VEquivalent (-o) k γ γ' ↔ VEquivalent o k γ γ' := by
  unfold VEquivalent
  rw [vassilievFiltration_neg]

/-- A crossing change between two strands: the string links in the thickened plane formed by
the vertical segment over the origin and the strand over `t ↦ t - 1/2 ± t (1 - t) i`, which
passes the segment on one side or on the other, are `V_0`-equivalent, for every orientation of
the thickened plane.  Their common pattern places the end points of the strands over the origin
and over `-1/2` and `1/2`. -/
theorem exists_vEquivalent_zero_strands :
    ∃ (P : Fin 2 × Bool → ℂ × unitInterval)
      (γ : Bool → Link (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (ℂ × unitInterval) P 0),
      (∀ b t, (γ b).arc 0 t = (0, t)) ∧
      (∀ b t, (γ b).arc 1 t = ((((t : ℝ) - 1 / 2 : ℝ) : ℂ) +
        (((if b then 1 else -1) * ((t : ℝ) * (1 - (t : ℝ))) : ℝ) : ℂ) * Complex.I, t)) ∧
      ∀ o, VEquivalent o 0 (γ true) (γ false) := by
  choose γ hγ using exists_link_strandFamily
  refine ⟨_, γ, fun b t => congrFun (hγ b) (Sum.inl (0, t)),
    fun b t => congrFun (hγ b) (Sum.inl (1, t)), fun o => ?_⟩
  obtain ⟨o', ho', hU⟩ := vassilievFiltration.exists_isUnfolding_strands o halfTime rfl
  have h1 : VEquivalent o' 0 (γ true) (γ false) :=
    vEquivalent_zero_of_isUnfolding hU (hγ true) (hγ false)
  rcases ho' with rfl | rfl
  · exact h1
  · exact (vEquivalent_neg_iff o 0 _ _).1 h1

/-- In the disjoint union of two copies of Euclidean `3`-space, the knot
`t ↦ (cos t, sin 2t, sin t)` in the first copy and the same knot in the second copy are links of
one pattern that are not homotopic.  So the class of the second does not lie in `J_0` of the
first, and the two are not `V_k`-equivalent for any `k`, whatever the orientation. -/
theorem exists_not_curveHomotopic_and_not_vEquivalent :
    ∃ γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3))
        (fun e : Fin 0 × Bool => e.1.elim0) 1,
      (∀ t, γ.toFun 0 t = Sum.inl !₂[Real.cos t, Real.sin (2 * t), Real.sin t]) ∧
      (∀ t, γ'.toFun 0 t = Sum.inr !₂[Real.cos t, Real.sin (2 * t), Real.sin t]) ∧
      ¬ CurveHomotopic γ.curves γ'.curves ∧
      ∀ o, FreeAbelianGroup.of (Quot.mk _ γ') ∉ vassilievFiltration o γ 0 ∧
        ∀ k, ¬ VEquivalent o k γ γ' := by
  have hnot : ¬ CurveHomotopic
      (Link.ofLink (P := fun e : Fin 0 × Bool => e.1.elim0)
        (linkInl (M' := EuclideanSpace ℝ (Fin 3)) (figureEightKnot 1 one_ne_zero).toLink)).curves
      (Link.ofLink (P := fun e : Fin 0 × Bool => e.1.elim0)
        (linkInr (M := EuclideanSpace ℝ (Fin 3)) (figureEightKnot 1 one_ne_zero).toLink)).curves :=
    not_curveHomotopic_of_isLeft_of_isRight (Sum.inr (0, 0)) rfl rfl
  exact ⟨_, _, fun t => congrArg Sum.inl (figureEightKnot_one_toFun t),
    fun t => congrArg Sum.inr (figureEightKnot_one_toFun t), hnot, fun o =>
      ⟨fun hmem => hnot ((of_mem_vassilievFiltration_zero_iff o).1 hmem).symm,
        fun k h => hnot h.curveHomotopic⟩⟩

/-! ### Unfoldings of every order, and the filtration is strictly decreasing -/

/-- For every `k` there is an unfolding with `k + 1` double points in Euclidean `3`-space.  Its
first curve is the unit circle `t ↦ (cos t, sin t, 0)`; the `l`-th double point lies on it at the
angle `2πl/(k + 1)`, where the second curve, at the same angle, passes through the vertical line
of that point at the height `u l` times a positive number: it meets the circle there exactly
when `u l = 0`, and passes above it when `u l > 0`. -/
theorem vassilievFiltration.exists_isUnfolding_succ (k : ℕ) :
    ∃ (F : (Fin (k + 1) → ℝ) → CurveParam 0 2 → EuclideanSpace ℝ (Fin 3)) (h : Fin (k + 1) → ℝ),
      vassilievFiltration.IsUnfolding (Manifold.Orientation.euclidean 3) F
        (fun l => Sum.inr (0, 2 * Real.pi * (l : ℕ) / (k + 1 : ℕ)))
        (fun l => Sum.inr (1, 2 * Real.pi * (l : ℕ) / (k + 1 : ℕ))) ∧
      (∀ u t, F u (Sum.inr (0, t)) = !₂[Real.cos t, Real.sin t, 0]) ∧ (∀ l, 0 < h l) ∧
      ∀ (u : Fin (k + 1) → ℝ) (l : Fin (k + 1)),
        F u (Sum.inr (1, 2 * Real.pi * (l : ℕ) / (k + 1 : ℕ))) =
          !₂[Real.cos (2 * Real.pi * (l : ℕ) / (k + 1 : ℕ)),
            Real.sin (2 * Real.pi * (l : ℕ) / (k + 1 : ℕ)), u l * h l] := by
  have hnode : ∀ l : Fin (k + 1), ∃ m : ℤ,
      2 * Real.pi * (l : ℕ) / (k + 1 : ℕ) - Knot.wavyNode (k + 1) l = m * (2 * Real.pi) :=
    fun l => ⟨0, by simp [Knot.wavyNode]⟩
  refine ⟨_, fun l => Knot.wavyWeight (k + 1) l (2 * Real.pi * (l : ℕ) / (k + 1 : ℕ)),
    vassilievFiltration.isUnfolding_of_singularLink (Manifold.Orientation.euclidean 3)
      (Vassiliev.isUnfolding_wavyFamily k) fun u l _ =>
        (isPositiveFrame_euclidean_iff_tripleProduct _ _ _ _).2
          (Vassiliev.tripleProduct_velocity_wavyFamily_pos k u l),
    fun u t => rfl, fun l => Knot.wavyWeight_pos (hnode l), fun u l => ?_⟩
  show Knot.wavyCurve (k + 1) u _ = _
  unfold Knot.wavyCurve
  rw [Knot.wavyRadius_eq_one_of_wavyNode (hnode l), Knot.wavyHeight_eq_of_wavyNode _ (hnode l)]
  simp

/-- **The Vassiliev–Goussarov filtration is strictly decreasing** for links with two closed
components in Euclidean `3`-space: every term `J_{k+1}(γ₀)` is a proper subgroup of `J_k(γ₀)`.
The signed sum of the resolutions of a circle and a wavy circle with `k` double points lies in
`J_k`, and a polynomial of degree `k` in the linking number, a Vassiliev invariant of order at
most `k`, does not vanish on it. -/
theorem vassilievFiltration_succ_lt {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}
    (γ₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 2) (k : ℕ) :
    vassilievFiltration (Manifold.Orientation.euclidean 3) γ₀ (k + 1) <
      vassilievFiltration (Manifold.Orientation.euclidean 3) γ₀ k := by
  refine lt_of_le_of_ne (vassilievFiltration_succ_le _ γ₀ k) fun heq => ?_
  cases k with
  | zero =>
    have h0 : FreeAbelianGroup.of (Quot.mk _ γ₀) ∈
        vassilievFiltration (Manifold.Orientation.euclidean 3) γ₀ 0 :=
      of_mem_vassilievFiltration_zero _ (Link.curveHomotopic_of_normedSpace γ₀ γ₀)
    rw [← heq] at h0
    exact of_notMem_vassilievFiltration_succ _ γ₀ γ₀ 0 h0
  | succ k =>
    have hU := vassilievFiltration.isUnfolding_of_singularLink (Manifold.Orientation.euclidean 3)
      (Vassiliev.isUnfolding_wavyFamily k) fun u l _ =>
        (isPositiveFrame_euclidean_iff_tripleProduct _ _ _ _).2
          (Vassiliev.tripleProduct_velocity_wavyFamily_pos k u l)
    have hR : ∀ ε : Fin (k + 1) → Bool,
        (Link.ofLink (P := P) (Vassiliev.wavyResolution k ε)).curves =
        (fun u : Fin (k + 1) → ℝ => Sum.elim (fun p : Fin 0 × Icc (0 : ℝ) 1 => p.1.elim0)
          fun p : Fin 2 × ℝ => Knot.wavyFamily (k + 1) u p.1 p.2)
            fun l => if ε l then 1 else -1 := by
      intro ε
      funext x
      rcases x with p | p
      · exact p.1.elim0
      · rfl
    have hh : CurveHomotopic
        ((fun u : Fin (k + 1) → ℝ => Sum.elim (fun p : Fin 0 × Icc (0 : ℝ) 1 => p.1.elim0)
          fun p : Fin 2 × ℝ => Knot.wavyFamily (k + 1) u p.1 p.2) 0) γ₀.curves := by
      have h1 : CurveHomotopic
          ((fun u : Fin (k + 1) → ℝ => Sum.elim (fun p : Fin 0 × Icc (0 : ℝ) 1 => p.1.elim0)
            fun p : Fin 2 × ℝ => Knot.wavyFamily (k + 1) u p.1 p.2) 0)
          (Link.ofLink (P := P) (Vassiliev.wavyResolution k fun _ => true)).curves := by
        rw [hR]
        exact hU.curveHomotopic _
      exact h1.trans (Link.curveHomotopic_of_normedSpace _ γ₀)
    have hx : ∑ ε : Fin (k + 1) → Bool, (∏ l, if ε l then (1 : ℤ) else (-1)) •
        FreeAbelianGroup.of (Quot.mk (Equivalent (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3))
          (P := P) (c := 2)) (Link.ofLink (Vassiliev.wavyResolution k ε))) ∈
        vassilievFiltration (Manifold.Orientation.euclidean 3) γ₀ (k + 1) :=
      AddSubgroup.subset_closure ⟨_, _, _, fun ε => Link.ofLink (Vassiliev.wavyResolution k ε), hU,
        hh, hR, rfl⟩
    rw [← heq] at hx
    let v : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 → ℝ := fun L =>
      ∏ m ∈ Finset.range (k + 1), (Knot.linkingIntegral (L 0) (L 1) + 4 * Real.pi * m)
    have hv : Knot.Link.IsVassilievOfOrderLE (k + 1) v :=
      Vassiliev.isVassilievOfOrderLE_prod_linkingIntegral (by decide) (k + 1)
    let φ : Quot (Equivalent (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3)) (P := P) (c := 2)) → ℝ :=
      Quot.lift (fun γ => v γ.toLink) fun γ₁ γ₂ h12 => hv.1 _ _ h12.isotopic_toLink
    have h1 := lift_eq_zero_of_mem_vassilievFiltration_of_isVassilievOfOrderLE
      (Nat.lt_succ_self (k + 1)) hv (φ := φ) (fun _ => rfl) hx
    rw [map_sum] at h1
    simp only [map_zsmul, FreeAbelianGroup.lift_apply_of, prod_sign_eq_neg_one_pow] at h1
    have h2 := Knot.sum_neg_one_pow_card_smul_prod_linkingIntegral_wavyFamily (k := k + 1)
      k.succ_ne_zero
    have h3 : (4 * Real.pi) ^ (k + 1) * ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    exact h3 (h2.symm.trans h1)

/-! ### Singular links of closed curves in a normed space and their resolutions -/

section Resolutions

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {o : Manifold.Orientation 𝓘(ℝ, V) V} {F F' : (Fin k → ℝ) → CurveParam 0 c → V}
  {A B : Fin k → CurveParam 0 c} {P : Fin 0 × Bool → V}

/-- Every singular link of closed curves in a real normed space of dimension three, in the
sense of `Knot.MarkedSingularLink`, is the singular link in the centre of an unfolding, whose marked
points are its double points. -/
theorem vassilievFiltration.exists_isUnfolding_of_singularLink (hV : finrank ℝ V = 3)
    (o : Manifold.Orientation 𝓘(ℝ, V) V) (K : Knot.MarkedSingularLink 𝓘(ℝ, V) V c k) :
    ∃ F : (Fin k → ℝ) → CurveParam 0 c → V,
      vassilievFiltration.IsUnfolding o F (fun l => Sum.inr (K.branch l true))
        (fun l => Sum.inr (K.branch l false)) ∧ ∀ j t, F 0 (Sum.inr (j, t)) = K j t := by
  obtain ⟨Γ, hΓ, hpos⟩ := exists_isUnfolding_isPositiveFrame hV o K
  exact ⟨_, vassilievFiltration.isUnfolding_of_singularLink o hΓ hpos, fun j t => hΓ.2.1 j t⟩

/-- **The resolutions depend only on the singular link.**  Two unfoldings of systems of closed
curves in a real normed space of finite dimension, with the same singular link in the centre
and the same marked points, have equivalent members at any two points on the same side of
every hyperplane `u l = 0`.  In particular the members of one unfolding in an open orthant are
all equivalent, so that nothing depends on the points `±1` taken for the resolutions. -/
theorem vassilievFiltration.IsUnfolding.equivalent_of_zero_eq [FiniteDimensional ℝ V]
    (h : vassilievFiltration.IsUnfolding o F A B) (h' : vassilievFiltration.IsUnfolding o F' A B)
    (h0 : F 0 = F' 0) {u u' : Fin k → ℝ} (huu' : ∀ l, 0 < u l * u' l)
    {γ γ' : Link 𝓘(ℝ, V) V P c} (hγ : γ.curves = F u) (hγ' : γ'.curves = F' u') :
    γ.Equivalent γ' :=
  Link.equivalent_of_unfoldings h.2.1 (fun u => (h.2.2 u).1) (fun u => (h.2.2 u).2.2.2.1)
    (fun u => (h.2.2 u).2.2.2.2) h'.2.1 (fun u => (h'.2.2 u).1) (fun u => (h'.2.2 u).2.2.2.1)
    (fun u => (h'.2.2 u).2.2.2.2) h0 huu' hγ hγ'

/-- The generator of the filtration given by an unfolding of closed curves in a real normed
space of finite dimension is determined by the singular link in its centre and the marked
points: two such unfoldings have the same signed sum of resolutions. -/
theorem vassilievFiltration.IsUnfolding.sum_eq_of_zero_eq [FiniteDimensional ℝ V]
    (h : vassilievFiltration.IsUnfolding o F A B) (h' : vassilievFiltration.IsUnfolding o F' A B)
    (h0 : F 0 = F' 0) {R R' : (Fin k → Bool) → Link 𝓘(ℝ, V) V P c}
    (hR : ∀ ε, (R ε).curves = F fun l => if ε l then 1 else -1)
    (hR' : ∀ ε, (R' ε).curves = F' fun l => if ε l then 1 else -1) :
    ∑ ε : Fin k → Bool, (∏ l, if ε l then (1 : ℤ) else (-1)) •
        FreeAbelianGroup.of (Quot.mk Equivalent (R ε)) =
      ∑ ε : Fin k → Bool, (∏ l, if ε l then (1 : ℤ) else (-1)) •
        FreeAbelianGroup.of (Quot.mk Equivalent (R' ε)) :=
  Finset.sum_congr rfl fun ε _ => by
    rw [Quot.sound (h.equivalent_of_zero_eq h' h0 (fun l => by split_ifs <;> norm_num)
      (hR ε) (hR' ε))]

end Resolutions

end Link

end Clasper
