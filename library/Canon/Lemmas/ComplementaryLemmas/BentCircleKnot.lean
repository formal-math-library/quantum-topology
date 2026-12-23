/-
Knots given by a tube: the great circle of the three-sphere and small circles in charts.
-/
import Canon.Lemmas.ComplementaryLemmas.BentCircle
import Canon.Topology.Knot.FiniteType.WeightSystem

/-!
# The great circle, the bent circle and small circles as knots

A continuous injective tube `S¹ × [0,1]² → M` in a manifold without boundary has a knot as its core
(`exists_knot_of_tube`).  So the great circle of the three-sphere is a knot (`exists_greatCircle`),
and every nonempty manifold of dimension three has a knot in it, a small circle in a chart
(`nonempty_knot`).  A homeomorphism of the ambient manifold, differentiable or not, takes links to
links (`exists_link_comp`), so the bent circle is a knot too; it is isotopic to the great circle
(`ambientIsotopic_of_eq_bend`).
-/

noncomputable section

open Set Topology unitInterval
open scoped Manifold

namespace ComplementaryLemmas.BentCircle

open ThreeSphere

section Knot

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [BoundarylessManifold 𝓜 M]

/-- A homeomorphism of a manifold without boundary takes a link of `n` circles to a link. -/
theorem exists_link_comp {n : ℕ} (γ : (LinkPattern.ofCircles n : LinkPattern 𝓜 M).Link)
    (h : M ≃ₜ M) :
    ∃ γ' : (LinkPattern.ofCircles n : LinkPattern 𝓜 M).Link, ∀ x, γ'.toFun x = h (γ.toFun x) := by
  obtain ⟨T, hT, hc, -⟩ := γ.tame
  exact ⟨⟨(h : C(M, M)).comp γ.toFun, fun e => (e.1 : Empty).elim,
    fun x _ => BoundarylessManifold.isInteriorPoint,
    (h : C(M, M)).comp T, h.injective.comp hT, fun x => congrArg h (hc x),
    fun e => (e.1 : Empty).elim⟩, fun _ => rfl⟩

/-- The core of a continuous injective tube is a knot. -/
theorem exists_knot_of_tube (t : C(Circle × I × I, M)) (ht : Function.Injective t) {m : I}
    (hm : (m : ℝ) = 1 / 2) :
    ∃ γ : (LinkPattern.ofCircles 1 : LinkPattern 𝓜 M).Link,
      ∀ c z, γ.toFun (.inl ⟨c, z⟩) = t (z, m, m) := by
  obtain rfl : m = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext hm
  let P : LinkPattern 𝓜 M := LinkPattern.ofCircles 1
  let a : C(P.Source, Circle) := ⟨Sum.elim (fun x => x.2) (fun x => (x.1 : Empty).elim),
    Continuous.sumElim (continuous_sigma fun _ => continuous_id)
      (continuous_sigma fun e => (e : Empty).elim)⟩
  have ha : Function.Injective a := by
    rintro (⟨i, θ⟩ | ⟨e, _⟩) (⟨j, θ'⟩ | ⟨e', _⟩) h
    · obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
      obtain rfl : θ = θ' := h
      rfl
    · exact (e' : Empty).elim
    · exact (e : Empty).elim
    · exact (e : Empty).elim
  have hT : Function.Injective (t.comp (a.prodMap (ContinuousMap.id (I × I)))) := fun x y h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (ht h)
    exact Prod.ext (ha h1) h2
  exact ⟨⟨(t.comp (a.prodMap (ContinuousMap.id (I × I)))).comp ⟨fun x => (x, _, _), by fun_prop⟩,
    fun e => (e.1 : Empty).elim, fun x _ => BoundarylessManifold.isInteriorPoint, _, hT,
    fun x => rfl, fun e => (e.1 : Empty).elim⟩, fun c z => rfl⟩

end Knot

/-- Every nonempty manifold of dimension three has a knot in it: a small circle in a chart. -/
theorem nonempty_knot (M : Type*) [TopologicalSpace M] [ChartedSpace E3 M] [Nonempty M] :
    Nonempty (LinkPattern.ofCircles 1 : LinkPattern (𝓡 3) M).Link := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hx := mem_chart_source E3 x
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (chartAt E3 x).open_target _
    ((chartAt E3 x).map_source hx)
  let e := (OpenPartialHomeomorph.univBall (chartAt E3 x x) r).trans (chartAt E3 x).symm
  have hes : e.source = univ := eq_univ_of_forall fun v => ⟨by simp, hsub (by
    rw [← OpenPartialHomeomorph.univBall_target (chartAt E3 x x) hr]
    exact OpenPartialHomeomorph.map_source _ (by simp))⟩
  have he : IsOpenEmbedding e := e.isOpenEmbedding hes
  let v : Circle × I × I → E3 := fun p =>
    !₂[(1 + (p.2.1 : ℝ)) * (p.1 : ℂ).re, (1 + (p.2.1 : ℝ)) * (p.1 : ℂ).im, (p.2.2 : ℝ)]
  have hv : Continuous v := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have hs : Continuous fun p : Circle × I × I => 1 + (p.2.1 : ℝ) :=
      continuous_const.add (continuous_subtype_val.comp continuous_snd.fst)
    fin_cases i
    · exact hs.mul (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst))
    · exact hs.mul (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst))
    · exact continuous_subtype_val.comp continuous_snd.snd
  have hvi : Function.Injective v := fun p q h => by
    have h0 : (1 + (p.2.1 : ℝ)) * (p.1 : ℂ).re = (1 + (q.2.1 : ℝ)) * (q.1 : ℂ).re :=
      congrArg (fun w : E3 => w 0) h
    have h1 : (1 + (p.2.1 : ℝ)) * (p.1 : ℂ).im = (1 + (q.2.1 : ℝ)) * (q.1 : ℂ).im :=
      congrArg (fun w : E3 => w 1) h
    have h2 : (p.2.2 : ℝ) = (q.2.2 : ℝ) := congrArg (fun w : E3 => w 2) h
    have hp := Circle.normSq_coe p.1
    have hq := Circle.normSq_coe q.1
    rw [Complex.normSq_apply] at hp hq
    have hp0 : 0 ≤ (p.2.1 : ℝ) := p.2.1.2.1
    have hq0 : 0 ≤ (q.2.1 : ℝ) := q.2.1.2.1
    have hsq : (1 + (p.2.1 : ℝ)) ^ 2 = (1 + (q.2.1 : ℝ)) ^ 2 := by
      calc (1 + (p.2.1 : ℝ)) ^ 2
          = ((1 + (p.2.1 : ℝ)) * (p.1 : ℂ).re) ^ 2 + ((1 + (p.2.1 : ℝ)) * (p.1 : ℂ).im) ^ 2 := by
            linear_combination -(1 + (p.2.1 : ℝ)) ^ 2 * hp
        _ = (1 + (q.2.1 : ℝ)) ^ 2 := by
            rw [h0, h1]
            linear_combination (1 + (q.2.1 : ℝ)) ^ 2 * hq
    have hs : (p.2.1 : ℝ) = q.2.1 := by
      have := (sq_eq_sq₀ (by linarith) (by linarith)).1 hsq
      linarith
    rw [hs] at h0 h1
    have hne : 1 + (q.2.1 : ℝ) ≠ 0 := by linarith
    exact Prod.ext (Subtype.ext (Complex.ext (mul_left_cancel₀ hne h0) (mul_left_cancel₀ hne h1)))
      (Prod.ext (Subtype.ext hs) (Subtype.ext h2))
  exact ⟨(exists_knot_of_tube ⟨fun p => e (v p), he.continuous.comp hv⟩ (he.injective.comp hvi)
    (m := ⟨1 / 2, by norm_num, by norm_num⟩) rfl).choose⟩

/-- The great circle `(cos θ, sin θ, 0, 0)` of the three-sphere is a knot. -/
theorem exists_greatCircle :
    ∃ γ : (LinkPattern.ofCircles 1 : LinkPattern (𝓡 3) S3).Link,
      ∀ c (z : Circle), (γ.toFun (.inl ⟨c, z⟩) : E4) = !₂[(z : ℂ).re, (z : ℂ).im, 0, 0] := by
  let v : Circle × I × I → E4 := fun p =>
    !₂[(p.1 : ℂ).re, (p.1 : ℂ).im, ((p.2.1 : ℝ) - 1 / 2) / 4, ((p.2.2 : ℝ) - 1 / 2) / 4]
  have hsq : ∀ p, v p 0 ^ 2 + v p 1 ^ 2 = 1 := fun p => by
    have h := Circle.normSq_coe p.1
    rw [Complex.normSq_apply] at h
    show (p.1 : ℂ).re ^ 2 + (p.1 : ℂ).im ^ 2 = 1
    nlinarith [h]
  have hne : ∀ p, v p ≠ 0 := fun p h => by
    have h2 := hsq p
    rw [h] at h2
    norm_num at h2
  have hv : Continuous v := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)
    · exact Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)
    · exact ((continuous_subtype_val.comp continuous_snd.fst).sub continuous_const).div_const _
    · exact ((continuous_subtype_val.comp continuous_snd.snd).sub continuous_const).div_const _
  let t : C(Circle × I × I, S3) := ⟨fun p => ⟨‖v p‖⁻¹ • v p, normalize_mem _ (hne p)⟩,
    ((hv.norm.inv₀ fun p => norm_ne_zero_iff.2 (hne p)).smul hv).subtype_mk _⟩
  have ht : Function.Injective t := fun p q h => by
    have hN := normalize_inj _ _ (hne p) (hne q) (hsq p) (hsq q) (congrArg Subtype.val h)
    have h0 : (p.1 : ℂ).re = (q.1 : ℂ).re := congrArg (fun w : E4 => w 0) hN
    have h1 : (p.1 : ℂ).im = (q.1 : ℂ).im := congrArg (fun w : E4 => w 1) hN
    have h2 : ((p.2.1 : ℝ) - 1 / 2) / 4 = ((q.2.1 : ℝ) - 1 / 2) / 4 :=
      congrArg (fun w : E4 => w 2) hN
    have h3 : ((p.2.2 : ℝ) - 1 / 2) / 4 = ((q.2.2 : ℝ) - 1 / 2) / 4 :=
      congrArg (fun w : E4 => w 3) hN
    exact Prod.ext (Subtype.ext (Complex.ext h0 h1))
      (Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (by linarith)))
  let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨γ, hγ⟩ := exists_knot_of_tube (𝓜 := 𝓡 3) t ht (m := m) rfl
  refine ⟨γ, fun c z => ?_⟩
  have hvz : v (z, m, m) = !₂[(z : ℂ).re, (z : ℂ).im, 0, 0] := by
    ext i
    fin_cases i <;> simp [v, m]
  have hn : ‖v (z, m, m)‖ = 1 := by
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    rw [hvz, EuclideanSpace.norm_eq, Fin.sum_univ_four, Real.sqrt_eq_one]
    show ‖(z : ℂ).re‖ ^ 2 + ‖(z : ℂ).im‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = 1
    simp only [Real.norm_eq_abs, sq_abs, abs_zero]
    nlinarith [h]
  rw [hγ]
  show ‖v (z, m, m)‖⁻¹ • v (z, m, m) = _
  rw [hn, inv_one, one_smul, hvz]

/-- The bending of the three-sphere takes a link to an isotopic one. -/
theorem ambientIsotopic_of_eq_bend {n : ℕ}
    {K K' : (LinkPattern.ofCircles n : LinkPattern (𝓡 3) S3).Link}
    (h : ∀ x, K'.toFun x = bend 1 (K.toFun x)) : K.AmbientIsotopic K' :=
  ⟨(bend 1 : C(S3, S3)), ⟨{
    toFun := fun p => bend (p.1 : ℝ) p.2
    continuous_toFun := continuous_bend
    map_zero_left := bend_zero
    map_one_left := fun _ => rfl
    prop' := fun t => ⟨⟨bend t, rfl⟩, fun x hx => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim⟩ }⟩, ContinuousMap.ext fun x => (h x).symm⟩

end ComplementaryLemmas.BentCircle
