/-
The turns of one field of the contact planes with respect to another along a closed orbit.
-/
import Canon.Lemmas.ContinuousLog.Filling
import Canon.Lemmas.EmbeddedContact.ZeroCount.Continuity
import Canon.Lemmas.Manifold3.ReebClosed
import Canon.Lemmas.Topology.CircleHasTurns

/-!
# Turns of a frame along a closed Reeb orbit

Two fields of vectors of the contact planes without zeros over a closed Reeb orbit give two
trivialisations of the planes.  They are compared by an integer, the number of turns of the second
field with respect to the first one while the orbit is run once.

## Main definitions

* `EmbeddedContact.IsFrameDirection α x v w u`: `u` is the direction of `w` from `v`.
* `EmbeddedContact.HasFrameTurns α ψ ψ' C w`: `ψ'` makes `w` turns with respect to `ψ`.

## Main results

* `EmbeddedContact.HasFrameTurns.unique`, `EmbeddedContact.exists_hasFrameTurns`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Module

noncomputable section

namespace Circle

/-- A curve with shifted time turns equally often. -/
theorem HasTurns.comp_const_add {f : ℝ → Circle} {q : ℤ} (h : HasTurns f q) (a : ℝ) :
    HasTurns (fun t => f (a + t)) q := by
  obtain ⟨D, hD, hDq⟩ := h
  refine ⟨⟨fun t => D (a + t), by fun_prop⟩, fun t => hD _, fun t => ?_⟩
  change D (a + (t + 1)) = _
  rw [← add_assoc, hDq]
  rfl

/-- Two closed curves that are never opposite turn equally often. -/
theorem HasTurns.congr_of_ne_neg {f g : ℝ → Circle} {q : ℤ} (h : HasTurns f q) (hg : Continuous g)
    (hper : ∀ t, g (t + 1) = g t) (hne : ∀ t, (g t : ℂ) ≠ -f t) : HasTurns g q := by
  obtain ⟨D, hD, hDq⟩ := h
  have hf : Continuous f := by
    rw [show f = fun t => Circle.exp (D t) from funext fun t => (hD t).symm]
    fun_prop
  have hslit : ∀ t, ((g t / f t : Circle) : ℂ) ∈ Complex.slitPlane := fun t => by
    rw [Complex.mem_slitPlane_iff_not_le_zero]
    intro h0
    obtain ⟨h1, h2⟩ := Complex.nonpos_iff.1 h0
    have h3 := Circle.normSq_coe (g t / f t)
    rw [Complex.normSq_apply, h2, mul_zero, add_zero, mul_self_eq_one_iff] at h3
    have h4 : ((g t / f t : Circle) : ℂ) = -1 :=
      Complex.ext (h3.resolve_left fun h => by linarith) (by simpa using h2)
    rw [Circle.coe_div, div_eq_iff (Circle.coe_ne_zero _), neg_one_mul] at h4
    exact hne t h4
  refine ⟨⟨fun t => D t + Complex.arg (g t / f t : Circle), ?_⟩, fun t => ?_, fun t => ?_⟩
  · refine D.continuous.add (continuous_iff_continuousAt.2 fun t => ?_)
    exact ContinuousAt.comp (f := fun t => ((g t / f t : Circle) : ℂ))
      (Complex.continuousAt_arg (hslit t))
      (continuous_subtype_val.comp (hg.div' hf)).continuousAt
  · change Circle.exp (D t + Complex.arg (g t / f t : Circle)) = g t
    rw [Circle.exp_add, hD, Circle.exp_arg, mul_div_cancel]
  · have hfp : f (t + 1) = f t := by
      rw [← hD, ← hD, hDq, Circle.exp_add, Circle.exp_eq_one.2 ⟨q, rfl⟩, mul_one]
    change D (t + 1) + Complex.arg (g (t + 1) / f (t + 1) : Circle) = D t + _ + _
    rw [hDq, hper, hfp]
    ring

end Circle

namespace EmbeddedContact

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  {n : ℕ} {e : M → EuclideanSpace ℝ (Fin n)}

/-- The unit complex number `u` is the *direction of `w` from `v`* in the contact plane: for some
positive frame `(v, χ)` of the plane, `w` is a positive multiple of `Re u v + Im u χ`. -/
def IsFrameDirection (x : M) (v w : EuclideanSpace ℝ (Fin 3)) (u : Circle) : Prop :=
  ∃ (r : ℝ) (χ : EuclideanSpace ℝ (Fin 3)), 0 < r ∧ GaugeAnalysis.formAt α x χ = 0 ∧
    0 < GaugeAnalysis.curvatureAt α x v χ ∧ w = r • ((u : ℂ).re • v + (u : ℂ).im • χ)

variable {α}

/-- The pairing of two vectors of a contact plane has the direction of the second one from the
first one. -/
theorem isFrameDirection_of_planeMap (hα : Manifold3.IsContactForm o α) {x : M}
    {v w : EuclideanSpace ℝ (Fin 3)} (hv : GaugeAnalysis.formAt α x v = 0)
    (hw : GaugeAnalysis.formAt α x w = 0) (hv0 : v ≠ 0) (he : Function.Injective (diffAt e x))
    {r : ℝ} (hr : 0 < r) {u : Circle} (h : pairingMap α e x v w = r * u) :
    IsFrameDirection α x v w u := by
  obtain ⟨v', hv', hvv, hdec⟩ := (GaugeAnalysis.isContactPair hα x).exists_dual
    finrank_euclideanSpace_fin hv hv0
  have ha : 0 < ⟪diffAt e x v, diffAt e x v⟫ :=
    real_inner_self_pos.2 fun h => hv0 (he (h.trans (map_zero _).symm))
  set a := ⟪diffAt e x v, diffAt e x v⟫
  set b := ⟪diffAt e x v, diffAt e x v'⟫
  have hre : ⟪diffAt e x v, diffAt e x w⟫ = r * (u : ℂ).re := by
    rw [← planeMap_re (α := α), h, Complex.re_ofReal_mul]
  have him : GaugeAnalysis.curvatureAt α x v w = r * (u : ℂ).im := by
    rw [← planeMap_im (e := e), h, Complex.im_ofReal_mul]
  have hp : GaugeAnalysis.curvatureAt α x w v' * a + r * (u : ℂ).im * b = r * (u : ℂ).re := by
    have h1 := congrArg (fun z => ⟪diffAt e x v, diffAt e x z⟫) (hdec w hw)
    simp only [map_add, map_smul, inner_add_right, inner_smul_right, him] at h1
    exact h1.symm.trans hre
  refine ⟨r / a, a • v' - b • v, div_pos hr ha, by rw [map_sub, map_smul, map_smul, hv, hv']; simp,
    ?_, ?_⟩
  · rw [map_sub, map_smul, map_smul, hvv, (GaugeAnalysis.isContactPair hα x).self]
    simpa using ha
  · refine (hdec w hw).trans ?_
    rw [him]
    generalize (u : ℂ).re = c at *
    generalize (u : ℂ).im = s at *
    have hp' : GaugeAnalysis.curvatureAt α x w v' = r / a * c - r / a * s * b := by
      field_simp
      linarith
    have h1 : r / a * (s * a) = r * s := by field_simp
    rw [hp', ← h1]
    module

/-- The pairing of two vectors of a contact plane is never opposite to the direction of the second
one from the first one. -/
theorem IsFrameDirection.planeMap_ne {x : M} {v w : EuclideanSpace ℝ (Fin 3)} {u : Circle}
    (h : IsFrameDirection α x v w u) (hα : Manifold3.IsContactForm o α)
    (he : Function.Injective (diffAt e x)) {r : ℝ} (hr : 0 ≤ r) :
    pairingMap α e x v w ≠ -(r * u) := by
  obtain ⟨s, χ, hs, -, hχ, rfl⟩ := h
  intro h
  have hv0 : v ≠ 0 := fun h => by simp [h] at hχ
  have ha : 0 < ⟪diffAt e x v, diffAt e x v⟫ :=
    real_inner_self_pos.2 fun h => hv0 (he (h.trans (map_zero _).symm))
  have hre := (planeMap_re x v _).symm.trans (congrArg Complex.re h)
  have him := (planeMap_im x v _).symm.trans (congrArg Complex.im h)
  simp only [map_smul, map_add, inner_smul_right, inner_add_right, Complex.neg_re, Complex.neg_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, smul_eq_mul,
    (GaugeAnalysis.isContactPair hα x).self] at hre him
  have h1 : (u : ℂ).im = 0 := by
    have h2 : (u : ℂ).im * (s * GaugeAnalysis.curvatureAt α x v χ + r) = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_right (by positivity)
  have h3 : (u : ℂ).re = 0 := by
    have h2 : (u : ℂ).re * (s * ⟪diffAt e x v, diffAt e x v⟫ + r) = 0 := by
      rw [h1] at hre
      linarith
    exact (mul_eq_zero.1 h2).resolve_right (by positivity)
  exact Circle.coe_ne_zero u (Complex.ext h3 h1)

/-- Two directions of one vector are not opposite. -/
theorem IsFrameDirection.ne_neg {x : M} {v w : EuclideanSpace ℝ (Fin 3)} {u u' : Circle}
    (h : IsFrameDirection α x v w u) (h' : IsFrameDirection α x v w u')
    (hα : Manifold3.IsContactForm o α) : (u' : ℂ) ≠ -u := by
  obtain ⟨r, χ, hr, -, hχ, h1⟩ := h
  obtain ⟨r', χ', hr', -, hχ', h2⟩ := h'
  intro h
  have hv0 : v ≠ 0 := fun h => by simp [h] at hχ
  have h3 := congrArg (GaugeAnalysis.curvatureAt α x v) (h1.symm.trans h2)
  simp only [map_smul, map_add, smul_eq_mul, (GaugeAnalysis.isContactPair hα x).self, h,
    Complex.neg_re, Complex.neg_im] at h3
  have h4 : (u : ℂ).im = 0 := by
    have h5 : (u : ℂ).im * (r * GaugeAnalysis.curvatureAt α x v χ +
      r' * GaugeAnalysis.curvatureAt α x v χ') = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_right (by positivity)
  have h6 : ((u : ℂ).re * (r + r')) • v = 0 := by
    have h7 := h1.symm.trans h2
    simp only [h, Complex.neg_re, Complex.neg_im, h4, neg_zero, zero_smul, add_zero,
      smul_smul] at h7
    rw [← sub_eq_zero, ← sub_smul] at h7
    rw [← h7]
    congr 1
    ring
  have h7 : (u : ℂ).re = 0 :=
    (mul_eq_zero.1 ((smul_eq_zero.1 h6).resolve_right hv0)).resolve_right (by positivity)
  exact Circle.coe_ne_zero u (Complex.ext h7 h4)

/-- On a closed manifold two parametrisations of a closed orbit differ by a shift. -/
theorem exists_eq_shift [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    {γ γ' : ℝ → M} {T T' : ℝ} (h : Manifold3.IsReebOrbit α γ T) (h' : Manifold3.IsReebOrbit α γ' T')
    (he : range γ = range γ') : T' = T ∧ ∃ a, ∀ t, γ' t = γ (a + t) := by
  obtain ⟨a, ha⟩ : γ' 0 ∈ range γ := he ▸ mem_range_self 0
  have hs : ∀ t, γ' t = γ (a + t) := fun t => by
    simpa using (Manifold3.Reeb.trajectory_add_eq hα h.2.1 h'.2.1 ha t).symm
  refine ⟨?_, a, hs⟩
  have key : ∀ {γ γ' : ℝ → M} {T T' a : ℝ}, Manifold3.IsReebOrbit α γ T →
      Manifold3.IsReebOrbit α γ' T' → (∀ t, γ' t = γ (a + t)) → T ≤ T' := by
    intro γ γ' T T' a h h' hs
    by_contra! hlt
    have h1 : γ T' = γ 0 := by
      have h2 := h'.2.2.1 (-a)
      rw [hs, hs] at h2
      simpa [add_comm] using h2
    exact h'.1.ne' (h.2.2.2 ⟨h'.1.le, hlt⟩ ⟨le_rfl, h.1⟩ h1)
  refine le_antisymm (key h' h (a := -a) fun t => ?_) (key h h' hs)
  rw [hs]
  congr 1
  ring

variable (α) in
/-- Over the closed orbit `C` the field `ψ'` of vectors of the contact planes makes `w` *turns with
respect to `ψ`*: its direction from `ψ` turns `w` times while the orbit is run once along the Reeb
field. -/
def HasFrameTurns (ψ ψ' : (x : M) → TangentSpace (𝓡 3) x) (C : Set M) (w : ℤ) : Prop :=
  ∃ (γ : ℝ → M) (T : ℝ) (u : ℝ → Circle), Manifold3.IsReebOrbit α γ T ∧ range γ = C ∧
    Circle.HasTurns u w ∧
    ∀ t, IsFrameDirection α (γ (T * t)) (ψ (γ (T * t))) (ψ' (γ (T * t))) (u t)

variable {ψ ψ' : (x : M) → TangentSpace (𝓡 3) x} {C : Set M} {w w' : ℤ}

/-- The turns can be read along every parametrisation of the orbit. -/
theorem HasFrameTurns.exists_direction [T2Space M] [CompactSpace M]
    (h : HasFrameTurns α ψ ψ' C w) (hα : Manifold3.IsContactForm o α) {γ : ℝ → M} {T : ℝ}
    (hγ : Manifold3.IsReebOrbit α γ T) (hC : range γ = C) : ∃ u : ℝ → Circle, Circle.HasTurns u w ∧
      ∀ t, IsFrameDirection α (γ (T * t)) (ψ (γ (T * t))) (ψ' (γ (T * t))) (u t) := by
  obtain ⟨γ', T', u, hγ', rfl, hw, hu⟩ := h
  obtain ⟨rfl, a, ha⟩ := exists_eq_shift hα hγ' hγ hC.symm
  refine ⟨_, hw.comp_const_add (a / T), fun t => ?_⟩
  have h1 : γ (T * t) = γ' (T * (a / T + t)) := by
    rw [ha, mul_add, mul_div_cancel₀ _ hγ.1.ne']
  rw [h1]
  exact hu _

/-- The number of turns is unique. -/
theorem HasFrameTurns.unique [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    (h : HasFrameTurns α ψ ψ' C w) (h' : HasFrameTurns α ψ ψ' C w') : w = w' := by
  obtain ⟨γ, T, u, hγ, hC, hu, hd⟩ := h
  obtain ⟨u', hu', hd'⟩ := h'.exists_direction hα hγ hC
  refine (hu.congr_of_ne_neg ?_ ?_ fun t => (hd t).ne_neg (hd' t) hα).unique hu'
  · obtain ⟨D, hD, -⟩ := hu'
    rw [show u' = fun t => Circle.exp (D t) from funext fun t => (hD t).symm]
    fun_prop
  · obtain ⟨D, hD, hDw⟩ := hu'
    intro t
    rw [← hD, ← hD, hDw, Circle.exp_add, Circle.exp_eq_one.2 ⟨w', rfl⟩, mul_one]

/-- On a closed manifold two continuous fields without zeros over a closed orbit have a number of
turns. -/
theorem exists_hasFrameTurns [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    (hC : C ∈ Manifold3.reebOrbits α) (hψ : IsFrameOn α ψ C) (hψ' : IsFrameOn α ψ' C)
    (hc : ContinuousOn (fun y => (⟨y, ψ y⟩ : TangentBundle (𝓡 3) M)) C)
    (hc' : ContinuousOn (fun y => (⟨y, ψ' y⟩ : TangentBundle (𝓡 3) M)) C) :
    ∃ w, HasFrameTurns α ψ ψ' C w := by
  obtain ⟨γ, T, hγ, rfl⟩ := hC
  obtain ⟨n, e, he, hinj⟩ := Manifold.exists_contMDiff_injective_mfderiv (I := 𝓡 3)
    (isCompact_univ (X := M))
  have hinj : ∀ x, Function.Injective (diffAt e x) := fun x => hinj x (mem_univ x)
  have hγc : Continuous fun t => γ (T * t) := hγ.2.1.1.continuous.comp (by fun_prop)
  let P : ℝ → ℂ := fun t => pairingMap α e (γ (T * t)) (ψ (γ (T * t))) (ψ' (γ (T * t)))
  have hker : ∀ {φ : (x : M) → TangentSpace (𝓡 3) x}, IsFrameOn α φ (range γ) → ∀ t,
      GaugeAnalysis.formAt α (γ (T * t)) (φ (γ (T * t))) = 0 := fun {φ} h t =>
    (GaugeAnalysis.covector_apply _ _).trans (h _ (mem_range_self _)).1
  have hP : Continuous P := continuous_iff_continuousAt.2 fun t =>
    continuousAt_planeMap hα.1 he (f := fun t => γ (T * t))
      (hc.comp_continuous hγc fun t => mem_range_self _).continuousAt
      (hc'.comp_continuous hγc fun t => mem_range_self _).continuousAt
  have hP0 : ∀ t, P t ≠ 0 := fun t h =>
    (planeMap_eq_zero hα (hker hψ t) (hker hψ' t) (hinj _) h).elim
      (hψ _ (mem_range_self _)).2 (hψ' _ (mem_range_self _)).2
  obtain ⟨w, hw⟩ := Circle.exists_hasTurns (f := fun t => Circle.exp (P t).arg)
    (ContinuousLog.continuousOn_exp_arg.comp_continuous hP hP0) fun t => by
      have : γ (T * (t + 1)) = γ (T * t) := by rw [mul_add, mul_one, hγ.2.2.1]
      exact congrArg (fun y => Circle.exp (pairingMap α e y (ψ y) (ψ' y)).arg) this
  refine ⟨w, γ, T, _, hγ, rfl, hw, fun t => isFrameDirection_of_planeMap hα (hker hψ t) (hker hψ' t)
    (hψ _ (mem_range_self _)).2 (hinj _) (norm_pos_iff.2 (hP0 t)) ?_⟩
  rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

end EmbeddedContact
