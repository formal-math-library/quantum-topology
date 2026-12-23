/-
Every link in Euclidean 3-space is isotopic to a link with a regular vertical projection.
-/
import Canon.Diagram.Projection
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.RegularProjection

/-!
# Links in general position with respect to the vertical projection

Every parametrized link in `ℝ³` is isotopic to a link whose vertical projection is regular: the
projected curves are immersed, they meet only in transversal double points, and there are no
triple points.  A regular direction `v` with nonzero third coordinate is provided by
`Knot.RegularProjection.dense_regular_directions`; the shear of `ℝ³` that fixes the horizontal
plane and carries `v` to a vertical vector is joined to the identity by the shears of ratio
`u ∈ [0, 1]`, and this family of linear automorphisms moves the link to the required position.

## Main results

* `Knot.RegularProjection.exists_isotopic_shear_regular`: the shear along a regular direction
  carries a link to an isotopic link with regular vertical projection.
* `Knot.RegularProjection.exists_isotopic_vertProj_regular`: every link in `ℝ³` is isotopic to a
  link with regular vertical projection.
-/

open scoped Manifold ContDiff

namespace Knot.RegularProjection

/-- The shear of 3-space of ratio `u` along the vector `w`: a point `p` is moved by `-u` times
its height times `w`. -/
noncomputable def shear (w : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) - u • (coord 2).smulRight w

theorem shear_apply (w : EuclideanSpace ℝ (Fin 3)) (u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    shear w u p = p - u • (p 2 • w) := by
  simp [shear]

/-- A shear along a horizontal vector is injective: the shear of the opposite ratio undoes it. -/
theorem shear_injective {w : EuclideanSpace ℝ (Fin 3)} (hw : w 2 = 0) (u : ℝ) :
    Function.Injective (shear w u) := by
  have h : ∀ p, shear w (-u) (shear w u p) = p := by
    intro p
    simp only [shear_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hw, mul_zero, sub_zero]
    simp
  exact Function.LeftInverse.injective h

/-- The velocity of a sheared curve is the sheared velocity. -/
theorem deriv_shear_comp (w : EuclideanSpace ℝ (Fin 3)) (u : ℝ)
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hc : DifferentiableAt ℝ c t) :
    deriv (fun x => shear w u (c x)) t = shear w u (deriv c t) :=
  ((shear w u).hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt).deriv

/-- For the shear of ratio one along `(v 0 / v 2, v 1 / v 2, 0)`, two points have the same
vertical projection after the shear exactly when they differ by a multiple of `v`. -/
theorem sub_eq_smul_of_vertProj_shear_eq {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 ≠ 0)
    {p q : EuclideanSpace ℝ (Fin 3)}
    (h : Diagram.vertProj (shear !₂[v 0 / v 2, v 1 / v 2, 0] 1 p) =
      Diagram.vertProj (shear !₂[v 0 / v 2, v 1 / v 2, 0] 1 q)) :
    p - q = ((p 2 - q 2) / v 2) • v := by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
  simp only [Diagram.vertProj, shear_apply, one_smul] at h0 h1
  simp at h0 h1
  ext k
  fin_cases k
  · simp
    field_simp
    field_simp at h0
    linarith
  · simp
    field_simp
    field_simp at h1
    linarith
  · simp
    field_simp

/-- **Shearing a link along a regular direction.**  Let `v` be a direction with nonzero third
coordinate that is regular for the link `L`: parallel to no velocity, with every pair of points of
`L` on a line of direction `v` passed transversally, and with no three points of `L` on such a
line.  Then the shear of ratio one along `(v 0 / v 2, v 1 / v 2, 0)`, which fixes the horizontal
plane and makes `v` vertical, carries `L` to an isotopic link whose vertical projection is an
immersion of each component, with only transversal double points and without triple points. -/
theorem exists_isotopic_shear_regular {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 ≠ 0)
    (hv1 : ∀ i t, deriv (L i) t ≠ 0 → deriv (L i) t ∉ Submodule.span ℝ {v})
    (hv2 : ∀ i j s t, ∀ r : ℝ, r ≠ 0 → L i s - L j t = r • v →
      LinearIndependent ℝ ![deriv (L i) s, deriv (L j) t, v])
    (hv3 : ∀ i j k s t u, ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → L i s - L j t = a • v →
      L j t - L k u ≠ b • v) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L' ∧
      (∀ i t, L' i t = shear !₂[v 0 / v 2, v 1 / v 2, 0] 1 (L i t)) ∧
      (∀ i t, Diagram.vertProj (deriv (L' i) t) ≠ 0) ∧
      (∀ i j s t, Diagram.vertProj (L' i s) = Diagram.vertProj (L' j t) →
        ¬ Diagram.SameParam i j s t →
        LinearIndependent ℝ
          ![Diagram.vertProj (deriv (L' i) s), Diagram.vertProj (deriv (L' j) t)]) ∧
      ∀ i j k s t u, Diagram.vertProj (L' i s) = Diagram.vertProj (L' j t) →
        Diagram.vertProj (L' j t) = Diagram.vertProj (L' k u) →
        Diagram.SameParam i j s t ∨ Diagram.SameParam j k t u ∨ Diagram.SameParam i k s u := by
  set w : EuclideanSpace ℝ (Fin 3) := !₂[v 0 / v 2, v 1 / v 2, 0] with hw
  have hw2 : w 2 = 0 := by simp [hw]
  have hdiff : ∀ i t, DifferentiableAt ℝ (L i) t := fun i t =>
    (L.contDiff i).differentiable (by simp) t
  have hzero : ∀ p : EuclideanSpace ℝ (Fin 3), Diagram.vertProj (shear w 1 p) = 0 →
      p = (p 2 / v 2) • v := by
    intro p hp
    have h := sub_eq_smul_of_vertProj_shear_eq hv (p := p) (q := 0) (by
      rw [← hw, hp, map_zero]
      ext k
      fin_cases k <;> simp [Diagram.vertProj])
    simpa using h
  have hsmooth : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => shear w p.1 (L i p.2) := by
    intro i
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => L i p.2 := (L.contDiff i).comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => coord 2 (L i p.2) := (coord 2).contDiff.comp h1
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => L i p.2 - p.1 • (coord 2 (L i p.2) • w) :=
      h1.sub (contDiff_fst.smul (h2.smul contDiff_const))
    have h4 : (fun p : ℝ × ℝ => shear w p.1 (L i p.2)) =
        fun p : ℝ × ℝ => L i p.2 - p.1 • (coord 2 (L i p.2) • w) := by
      funext p
      rw [shear_apply]
      rfl
    rw [h4]
    exact h3
  have hcurve : ∀ i, ContDiff ℝ ∞ fun t => shear w 1 (L i t) := fun i =>
    (shear w 1).contDiff.comp (L.contDiff i)
  have hper : ∀ (u : ℝ) i, Function.Periodic (fun t => shear w u (L i t)) (2 * Real.pi) :=
    fun u i t => congrArg (shear w u) (L.periodic i t)
  have hderiv : ∀ (u : ℝ) i t, deriv (fun x => shear w u (L i x)) t ≠ 0 := by
    intro u i t
    rw [deriv_shear_comp w u (hdiff i t)]
    intro h0
    exact L.deriv_ne_zero i t (shear_injective hw2 u (h0.trans (map_zero _).symm))
  have hinj : ∀ (u : ℝ) i j s t, shear w u (L i s) = shear w u (L j t) →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
    fun u i j s t h => L.injective (shear_injective hw2 u h)
  set L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
    Knot.Link.ofContDiff (fun i t => shear w 1 (L i t)) hcurve (hper 1) (hderiv 1) (hinj 1)
    with hL'
  have hL'app : ∀ i t, L' i t = shear w 1 (L i t) := fun i t => rfl
  have hL'deriv : ∀ i t, deriv (L' i) t = shear w 1 (deriv (L i) t) := fun i t =>
    deriv_shear_comp w 1 (hdiff i t)
  have hdist : ∀ i j s t, ¬ Diagram.SameParam i j s t → L i s ≠ L j t := by
    intro i j s t hsp h
    exact hsp (L.injective h)
  have hpair : ∀ i j s t, Diagram.vertProj (L' i s) = Diagram.vertProj (L' j t) →
      ¬ Diagram.SameParam i j s t →
      ∃ r : ℝ, r ≠ 0 ∧ L i s - L j t = r • v := by
    intro i j s t h hsp
    have h1 := sub_eq_smul_of_vertProj_shear_eq hv h
    refine ⟨_, ?_, h1⟩
    intro h0
    rw [h0, zero_smul, sub_eq_zero] at h1
    exact hdist i j s t hsp h1
  refine ⟨L', ?_, hL'app, ?_, ?_, ?_⟩
  · refine Knot.Link.isotopic_of_curveFamily L L' (fun u i t => shear w u (L i t)) hsmooth
      (fun u _ => hper u) (fun u _ => hderiv u) (fun u _ => hinj u) ?_ (fun i t => rfl)
    intro i t
    simp [shear_apply]
  · intro i t h0
    rw [hL'deriv] at h0
    have h1 := hzero _ h0
    exact hv1 i t (L.deriv_ne_zero i t) (Submodule.mem_span_singleton.2 ⟨_, h1.symm⟩)
  · intro i j s t h hsp
    obtain ⟨r, hr, hrv⟩ := hpair i j s t h hsp
    have hli := hv2 i j s t r hr hrv
    rw [hL'deriv, hL'deriv, LinearIndependent.pair_iff]
    intro a b hab
    have h1 : Diagram.vertProj (shear w 1 (a • deriv (L i) s + b • deriv (L j) t)) = 0 := by
      rw [map_add, map_smul, map_smul]
      rw [← hab]
      ext k
      fin_cases k <;> simp [Diagram.vertProj]
    have h2 := hzero _ h1
    rw [Fintype.linearIndependent_iff] at hli
    have h3 := hli ![a, b, -((a • deriv (L i) s + b • deriv (L j) t) 2 / v 2)] (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, neg_smul]
      rw [← h2]
      abel)
    exact ⟨by simpa using h3 0, by simpa using h3 1⟩
  · intro i j k s t u h h'
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    obtain ⟨a, ha, hav⟩ := hpair i j s t h h1
    obtain ⟨b, hb, hbv⟩ := hpair j k t u h' h2
    have hab : a + b ≠ 0 := by
      intro h0
      have h4 : L i s - L k u = (a + b) • v := by
        rw [add_smul, ← hav, ← hbv]
        abel
      rw [h0, zero_smul, sub_eq_zero] at h4
      exact hdist i k s u h3 h4
    exact hv3 i j k s t u a b ha hb hab hav hbv

/-- **Every link has a regular projection.**  A parametrized link in `ℝ³` is isotopic to a link
whose vertical projection is an immersion of each component, with only transversal double points
and without triple points. -/
theorem exists_isotopic_vertProj_regular {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L' ∧
      (∀ i t, Diagram.vertProj (deriv (L' i) t) ≠ 0) ∧
      (∀ i j s t, Diagram.vertProj (L' i s) = Diagram.vertProj (L' j t) →
        ¬ Diagram.SameParam i j s t →
        LinearIndependent ℝ
          ![Diagram.vertProj (deriv (L' i) s), Diagram.vertProj (deriv (L' j) t)]) ∧
      ∀ i j k s t u, Diagram.vertProj (L' i s) = Diagram.vertProj (L' j t) →
        Diagram.vertProj (L' j t) = Diagram.vertProj (L' k u) →
        Diagram.SameParam i j s t ∨ Diagram.SameParam j k t u ∨ Diagram.SameParam i k s u := by
  have hγ : ∀ i, ContDiff ℝ 2 (L i) := fun i => (L.contDiff i).of_le (WithTop.coe_le_coe.2 le_top)
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) | v 2 ≠ 0} :=
    isOpen_ne_fun (coord 2).continuous continuous_const
  have hne : {v : EuclideanSpace ℝ (Fin 3) | v 2 ≠ 0}.Nonempty :=
    ⟨EuclideanSpace.single 2 1, by simp⟩
  obtain ⟨v, hv, hv1, hv2, hv3⟩ :=
    (dense_regular_directions hγ).inter_open_nonempty _ hopen hne
  obtain ⟨L', hiso, -, h1, h2, h3⟩ := exists_isotopic_shear_regular L hv hv1 hv2 hv3
  exact ⟨L', hiso, h1, h2, h3⟩
