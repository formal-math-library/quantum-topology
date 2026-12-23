/-
Isotopy of marked diagrams as ambient isotopy of graphs with marked corners.
-/
import Canon.Diagram.MarkedMoves
import Canon.Lemmas.Checks.Diagram.MarkedCharts
import Canon.Lemmas.Diagram.MarkedChart
import Canon.Lemmas.Kirby.BandSumDirection
import Canon.Lemmas.Manifold.CompactImmersion
import Canon.Lemmas.Skein.Diagram.BlackboardUnique

/-!
# Marked diagrams as graphs with marked corners

The curves of a marked diagram form a graph on the surface with one marked corner at each vertex.
Two diagrams are regarded as the same if an isotopy of the surface carries the graph of one with
its marked corners onto that of the other. `Diagram.MarkedDiagram.IsotopicVia` speaks of
parametrised curves instead; this file shows that the two relations agree.

A marked corner is given by the two half-branches that bound it, and a half-branch by the tangent
vectors at the vertex that point along it.

## Main results

* `Checks.MarkedCorners.exists_reparam`: diagrams with the same graph differ by the numbering, the
  directions and the parameters of their curves.
* `Checks.MarkedCorners.exists_isotopicVia_iff`: isotopy of parametrised diagrams is isotopy of
  graphs with marked corners.
-/

open Set Filter Asymptotics Diagram
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.MarkedCorners

/-! ### Curves on a family of closed curves -/

section Tangent

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}

/-- The projection to the line of a vector, which is the zero map for the zero vector. -/
def line (w : V) : V →L[ℝ] V :=
  (‖w‖ ^ 2)⁻¹ • (innerSL ℝ w).smulRight w

/-- The line of a nonzero vector depends smoothly on the vector. -/
theorem contDiffAt_line {w : V} (hw : w ≠ 0) : ContDiffAt ℝ ∞ (line (V := V)) w := by
  have h : ContDiff ℝ ∞ fun w : V => innerSL ℝ w :=
    (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := V)).toContinuousLinearMap.contDiff
  exact ((contDiff_norm_sq ℝ).contDiffAt.inv (by simpa using hw)).smul
    (h.smulRight contDiff_id).contDiffAt

/-- Two nonzero vectors with one line are parallel. -/
theorem exists_eq_smul_of_line_eq {w w' : V} (hw : w ≠ 0) (h : line w = line w') :
    ∃ r : ℝ, w = r • w' := by
  have h1 := DFunLike.congr_fun h w
  simp only [line, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, real_inner_self_eq_norm_sq] at h1
  rw [smul_smul, inv_mul_cancel₀ (by simpa using hw), one_smul, smul_smul] at h1
  exact ⟨_, h1⟩

/-- Parallel nonzero vectors have one line. -/
theorem line_smul {w : V} {r : ℝ} (hr : r ≠ 0) : line (r • w) = line w := by
  ext x
  simp only [line, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, norm_smul, real_inner_smul_left, smul_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  congr 1
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have : ‖w‖ ^ 2 ≠ 0 := by simpa using hw
    field_simp

/-- A differentiable curve on the union of finitely many closed regular curves is tangent to one of
the branches through each of its points. -/
theorem exists_tangent {X : Type*} [TopologicalSpace X] [T2Space X] {ι : X → V}
    {c : Fin n → ℝ → X} (hc : ∀ i, Continuous (c i))
    (hper : ∀ i, Function.Periodic (c i) (2 * Real.pi))
    (hd : ∀ i t, DifferentiableAt ℝ (ι ∘ c i) t) (h0 : ∀ i t, deriv (ι ∘ c i) t ≠ 0)
    {γ : ℝ → X} (hγ : Continuous γ) {t₀ : ℝ} {v : V} (hv : HasDerivAt (ι ∘ γ) v t₀)
    (h : ∀ t, ∃ i s, c i s = γ t) :
    ∃ i s, c i s = γ t₀ ∧ ∃ r : ℝ, v = r • deriv (ι ∘ c i) s := by
  have h' : ∀ t, ∃ x : Fin n × ℝ, x.2 ∈ Icc 0 (2 * Real.pi) ∧ c x.1 x.2 = γ t := fun t => by
    obtain ⟨j, s, hs⟩ := h t
    obtain ⟨y, hy, hs'⟩ := (hper j).exists_mem_Ico₀ Real.two_pi_pos s
    exact ⟨(j, y), Ico_subset_Icc_self hy, hs'.symm.trans hs⟩
  choose x hx hxγ using h'
  -- a limit of the parameters of the points near `γ t₀`
  set U : Ultrafilter ℝ := Ultrafilter.of (𝓝[≠] t₀)
  have hU : (U : Filter ℝ) ≤ 𝓝[≠] t₀ := Ultrafilter.of_le _
  have hU0 : (U : Filter ℝ) ≤ 𝓝 t₀ := hU.trans nhdsWithin_le_nhds
  obtain ⟨⟨j, s⟩, -, hjs⟩ := (isCompact_univ.prod isCompact_Icc).ultrafilter_le_nhds (U.map x)
    (s := (univ : Set (Fin n)) ×ˢ Icc 0 (2 * Real.pi))
    (le_principal_iff.2 (show x ⁻¹' _ ∈ (U : Filter ℝ) from univ_mem' fun t => ⟨mem_univ _, hx t⟩))
  have hlim : Tendsto x U (𝓝 (j, s)) := hjs
  have hj : ∀ᶠ t in (U : Filter ℝ), (x t).1 = j :=
    (continuous_fst.continuousAt.tendsto.comp hlim).eventually
      ((isOpen_discrete {j}).mem_nhds rfl)
  have hs : Tendsto (fun t => (x t).2) U (𝓝 s) := continuous_snd.continuousAt.tendsto.comp hlim
  have heq : (fun t => c j (x t).2) =ᶠ[U] γ := hj.mono fun t ht => by
    show c j (x t).2 = γ t
    rw [← ht, hxγ]
  have hp : c j s = γ t₀ := tendsto_nhds_unique (((hc j).tendsto s).comp hs)
    (((hγ.tendsto t₀).mono_left hU0).congr' heq.symm)
  set w := deriv (ι ∘ c j) s with hw
  have hd' : HasDerivAt (ι ∘ c j) w s := (hd j s).hasDerivAt
  refine ⟨j, s, hp, (‖w‖ ^ 2)⁻¹ * inner ℝ w v, ?_⟩
  have e1 : (fun t => (ι ∘ c j) (x t).2 - (ι ∘ c j) s - ((x t).2 - s) • w) =o[U]
      fun t => (x t).2 - s := (hasDerivAt_iff_isLittleO.1 hd').comp_tendsto hs
  have e2 : (fun t => (ι ∘ γ) t - (ι ∘ γ) t₀ - (t - t₀) • v) =o[U] fun t => t - t₀ :=
    (hasDerivAt_iff_isLittleO.1 hv).mono hU0
  have e3 : (fun t => (x t).2 - s) =O[U] fun t => t - t₀ := by
    have h1 : (fun t => (x t).2 - s) =O[U] fun t => (ι ∘ c j) (x t).2 - (ι ∘ c j) s :=
      (HasDerivAtFilter.isTheta_sub hd' (h0 j s)).isBigO_symm.comp_tendsto
        (hs.prodMk (tendsto_pure.2 (Eventually.of_forall fun _ => rfl)))
    refine h1.trans (((hv.isBigO_sub).mono hU0).congr' ?_ EventuallyEq.rfl)
    filter_upwards [heq] with t ht
    simp only [Function.comp_apply]
    rw [hp, ← ht]
  have e4 : (fun t => (t - t₀) • v - ((x t).2 - s) • w) =o[U] fun t => t - t₀ := by
    refine ((e1.trans_isBigO e3).sub e2).congr' ?_ EventuallyEq.rfl
    filter_upwards [heq] with t ht
    simp only [Function.comp_apply]
    rw [hp, ← ht]
    abel
  -- the part of `v` orthogonal to `w` vanishes
  set u := v - ((‖w‖ ^ 2)⁻¹ * inner ℝ w v) • w with hu
  have hwn : ‖w‖ ^ 2 ≠ 0 := by simpa using h0 j s
  have huw : inner ℝ u w = (0 : ℝ) := by
    rw [hu, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_right_comm,
      inv_mul_cancel₀ hwn, one_mul, real_inner_comm, sub_self]
  have huv : inner ℝ u v = ‖u‖ ^ 2 := by
    have : v = u + ((‖w‖ ^ 2)⁻¹ * inner ℝ w v) • w := by rw [hu]; abel
    conv_lhs => rw [this]
    rw [inner_add_right, real_inner_smul_right, huw, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  have e5 : (fun t => (t - t₀) * ‖u‖ ^ 2) =o[U] fun t => t - t₀ := by
    refine (IsBigO.trans_isLittleO (IsBigO.of_bound ‖u‖ (Eventually.of_forall fun t => ?_)) e4)
    have : (t - t₀) * ‖u‖ ^ 2 = inner ℝ u ((t - t₀) • v - ((x t).2 - s) • w) := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, huw, huv]
      ring
    rw [this]
    exact norm_inner_le_norm _ _
  by_contra hne
  have hu0 : ‖u‖ ^ 2 ≠ 0 := by simpa [hu, sub_eq_zero] using hne
  have e6 : (fun t => t - t₀) =o[U] fun t => t - t₀ := by
    refine (e5.const_mul_left (‖u‖ ^ 2)⁻¹).congr_left fun t => ?_
    rw [mul_comm, mul_assoc, mul_inv_cancel₀ hu0, mul_one]
  refine isLittleO_irrefl ?_ e6
  have hne' : ∀ᶠ t in (U : Filter ℝ), t ≠ t₀ := hU self_mem_nhdsWithin
  exact (hne'.mono fun t ht => sub_ne_zero.2 ht).frequently

end Tangent

/-! ### Diagrams with the same graph -/

section Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n n' m : ℕ}

/-- The velocity of a curve of a marked diagram. -/
def velocity (D : MarkedDiagram J F n) (i : Fin n) (t : ℝ) : E :=
  (mfderiv 𝓘(ℝ, ℝ) J (D i) t : ℝ →L[ℝ] E) 1

/-- The velocity vanishes nowhere. -/
theorem velocity_ne_zero (D : MarkedDiagram J F n) (i : Fin n) (t : ℝ) : velocity D i t ≠ 0 :=
  fun h => D.mfderiv_ne_zero' i t (ContinuousLinearMap.ext_ring h)

/-- Two parameters of one point with parallel velocities are equal on the circles. -/
theorem sameParam_of_smul (D : MarkedDiagram J F n) {i j : Fin n} {s t r : ℝ} (h : D i s = D j t)
    (hr : velocity D i s = r • velocity D j t) : SameParam i j s t := by
  by_contra hne
  have h1 : LinearIndependent ℝ ![velocity D i s, velocity D j t] := D.transversal h hne
  have h2 := (LinearIndependent.pair_iff.1 h1 1 (-r) (by
    rw [one_smul, neg_smul, add_neg_eq_zero, hr])).1
  exact one_ne_zero h2

variable {e : F → EuclideanSpace ℝ (Fin m)}

/-- The velocity of a curve of a marked diagram, seen in a Euclidean space. -/
theorem exists_deriv_comp (he : ContMDiff J (𝓡 m) ∞ e) (x : F) :
    ∃ A : E →L[ℝ] EuclideanSpace ℝ (Fin m), (Function.Injective (mfderiv J (𝓡 m) e x) →
      Function.Injective A) ∧ ∀ {n} (D : MarkedDiagram J F n) (i : Fin n) (t : ℝ), D i t = x →
        deriv (e ∘ D i) t = A (velocity D i t) := by
  refine ⟨mfderiv J (𝓡 m) e x, id, ?_⟩
  rintro n D i t rfl
  have h := mfderiv_comp t (he.mdifferentiable (by simp) (D i t))
    ((D.contMDiff i).mdifferentiable (by simp) t)
  rw [mfderiv_eq_fderiv] at h
  rw [← fderiv_apply_one_eq_deriv]
  exact DFunLike.congr_fun h (1 : ℝ)

/-- The curves of a marked diagram with their tangent lines, seen in a Euclidean space. At a vertex
the two branches have different tangent lines. -/
def lift (e : F → EuclideanSpace ℝ (Fin m)) (D : MarkedDiagram J F n) (i : Fin n) (t : ℝ) :
    F × (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
  (D i (2 * Real.pi * t), line (deriv (e ∘ D i) (2 * Real.pi * t)))

/-- The curves of a marked diagram with their tangent lines have no double points. -/
theorem isCoreSystem_lift [IsManifold J ∞ F] (he : ContMDiff J (𝓡 m) ∞ e) (D : MarkedDiagram J F n)
    (hi : ∀ i t, Function.Injective (mfderiv J (𝓡 m) e (D i t))) :
    Skein.Fibred.IsCoreSystem
      (J.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))) (lift e D) := by
  have hd0 : ∀ i t, deriv (e ∘ D i) t ≠ 0 := fun i t => by
    obtain ⟨A, hA, h⟩ := exists_deriv_comp he (D i t)
    rw [h D i t rfl]
    exact fun h0 => velocity_ne_zero D i t (hA (hi i t) (h0.trans (map_zero A).symm))
  have hc : ∀ i, ContDiff ℝ ∞ (e ∘ D i) := fun i => (he.comp (D.contMDiff i)).contDiff
  have hlin : ContDiff ℝ ∞ fun t : ℝ => 2 * Real.pi * t := contDiff_const.mul contDiff_id
  have hdc : ∀ i, ContDiff ℝ ∞ fun t => deriv (e ∘ D i) (2 * Real.pi * t) := fun i =>
    (contDiff_infty_iff_deriv.1 (hc i)).2.comp hlin
  have hl : ∀ i, ContDiff ℝ ∞ fun t => line (deriv (e ∘ D i) (2 * Real.pi * t)) := fun i =>
    contDiff_iff_contDiffAt.2 fun t => ContDiffAt.comp (f := fun t => deriv (e ∘ D i) (_ * t)) t
      (contDiffAt_line (hd0 i _)) (hdc i).contDiffAt
  have hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ)
      (J.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))) ∞ (lift e D i) :=
    fun i => ((D.contMDiff i).comp hlin.contMDiff).prodMk (hl i).contMDiff
  refine ⟨hs, fun i s => ?_, fun i s => ?_, fun i j s s' h => ?_, fun i s => ?_⟩
  · have h1 : Function.Periodic (e ∘ D i) (2 * Real.pi) := fun t => congrArg e (D.periodic i t)
    have h2 := Knot.Link.deriv_periodic_of_periodic h1
    refine Prod.ext ?_ (congrArg line ?_)
    · show D i (2 * Real.pi * (s + 1)) = D i (2 * Real.pi * s)
      rw [mul_add, mul_one, D.periodic i]
    · rw [mul_add, mul_one, h2]
  · refine Manifold.clm_real_injective_of_ne_zero (E := E ×
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))) fun h0 => ?_
    have h1 := mfderiv_comp s (mdifferentiableAt_fst (I := J)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))) (x := lift e D i s))
      ((hs i).mdifferentiable (by simp) s)
    have h2 := mfderiv_comp s ((D.contMDiff i).mdifferentiable (by simp) (2 * Real.pi * s))
      (hlin.differentiable (by simp) s).mdifferentiableAt
    have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 2 * Real.pi * t) s ((2 * Real.pi)⁻¹ : ℝ) =
        (1 : ℝ) := by
      have hd : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
      rw [mfderiv_eq_fderiv]
      show fderiv ℝ (fun t : ℝ => 2 * Real.pi * t) s ((2 * Real.pi)⁻¹ : ℝ) = 1
      rw [fderiv_eq_smul_deriv, hd.deriv, smul_eq_mul, inv_mul_cancel₀ (by positivity)]
    refine velocity_ne_zero D i (2 * Real.pi * s) ?_
    have h4 := (h2.symm.trans h1).trans ((congrArg (fun L => ContinuousLinearMap.comp _ L) h0).trans
      (ContinuousLinearMap.comp_zero _))
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ) J (D i) (2 * Real.pi * s)) h3).symm.trans
      (DFunLike.congr_fun h4 ((2 * Real.pi)⁻¹ : ℝ))
  · have h1 : D i (2 * Real.pi * s) = D j (2 * Real.pi * s') := congrArg Prod.fst h
    obtain ⟨r, hr⟩ := exists_eq_smul_of_line_eq (hd0 i _) (congrArg Prod.snd h)
    obtain ⟨A, hA, hv⟩ := exists_deriv_comp he (D j (2 * Real.pi * s'))
    rw [hv D i _ h1, hv D j _ rfl, ← map_smul] at hr
    obtain ⟨hij, k, hk⟩ := sameParam_of_smul D h1 (hA (hi j _) hr)
    refine ⟨hij, -k, ?_⟩
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h2 : 2 * Real.pi * s' = 2 * Real.pi * (s + ((-k : ℤ) : ℝ)) := by
      push_cast
      linarith
    exact mul_left_cancel₀ hpi h2
  · have h1 := ModelWithCorners.interior_prod (I := J) (M := F)
      (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))
      (N := EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    exact h1.ge ⟨D.interior' i _, ModelWithCorners.interior_eq_univ.ge trivial⟩

/-- The underlying set of the lifts depends only on the graph. -/
theorem iUnion_range_lift_subset [IsManifold J ∞ F] [T2Space F] (he : ContMDiff J (𝓡 m) ∞ e)
    {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'}
    (hi : ∀ i t, Function.Injective (mfderiv J (𝓡 m) e (D i t)))
    (hi' : ∀ i t, Function.Injective (mfderiv J (𝓡 m) e (D' i t)))
    (h : ⋃ i, range (D' i) ⊆ ⋃ i, range (D i)) :
    ⋃ i, range (lift e D' i) ⊆ ⋃ i, range (lift e D i) := by
  have hc : ∀ {k} (X : MarkedDiagram J F k) i t, DifferentiableAt ℝ (e ∘ X i) t := fun X i t =>
    (he.comp (X.contMDiff i)).contDiff.differentiable (by simp) t
  have h0 : ∀ {k} (X : MarkedDiagram J F k)
      (_ : ∀ i t, Function.Injective (mfderiv J (𝓡 m) e (X i t))) i t, deriv (e ∘ X i) t ≠ 0 :=
    fun X hX i t => by
      obtain ⟨A, hA, h⟩ := exists_deriv_comp he (X i t)
      rw [h X i t rfl]
      exact fun h0 => velocity_ne_zero X i t (hA (hX i t) (h0.trans (map_zero A).symm))
  refine iUnion_subset fun j => ?_
  rintro _ ⟨t, rfl⟩
  obtain ⟨i, s, hs, r, hr⟩ := exists_tangent (ι := e) (fun i => (D.contMDiff i).continuous)
    D.periodic (hc D) (h0 D hi) (D'.contMDiff j).continuous (hc D' j (2 * Real.pi * t)).hasDerivAt
    fun u => mem_iUnion.1 (h (mem_iUnion.2 ⟨j, u, rfl⟩))
  have hr0 : r ≠ 0 := fun h' => h0 D' hi' j (2 * Real.pi * t) (by rw [hr, h', zero_smul])
  refine mem_iUnion.2 ⟨i, s / (2 * Real.pi), ?_⟩
  rw [lift, lift, mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0), hr, line_smul hr0, hs]

/-- **Diagrams with the same graph** differ by the numbering, the directions and the parameters of
their curves. -/
theorem exists_reparam {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'}
    (h : ⋃ i, range (D i) = ⋃ i, range (D' i)) :
    ∃ (τ : Fin n ≃ Fin n') (ε : Fin n → Bool) (φ : Fin n → ℝ → ℝ), (∀ i, IsCircleReparam (φ i)) ∧
      ∀ i t, D i (φ i t) = D' (τ i) (PlaneDiagram.flipParam (ε i) t) := by
  have := D.isManifold
  have := D.t2Space
  have : FiniteDimensional ℝ E := .of_finrank_pos (D.finrank_eq_two' ▸ two_pos)
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  obtain ⟨m, e, he, hi⟩ := Manifold.exists_contMDiff_injective_mfderiv (I := J)
    (isCompact_iUnion fun i => (D.periodic i).compact_of_continuous hpi (D.contMDiff i).continuous)
  have hi1 : ∀ i t, Function.Injective (mfderiv J (𝓡 m) e (D i t)) := fun i t =>
    hi _ (mem_iUnion.2 ⟨i, t, rfl⟩)
  have hi2 : ∀ i t, Function.Injective (mfderiv J (𝓡 m) e (D' i t)) := fun i t =>
    hi _ (h ▸ mem_iUnion.2 ⟨i, t, rfl⟩)
  have c1 := isCoreSystem_lift he D hi1
  have c2 := isCoreSystem_lift he D' hi2
  obtain ⟨τ, θ, hθ, hθd, hθeq, -⟩ := c1.exists_reparam c2
    ((iUnion_range_lift_subset he hi2 hi1 h.le).antisymm (iUnion_range_lift_subset he hi1 hi2 h.ge))
  have hθper : ∀ j s, ∃ k : ℤ, θ j (s + 1) = θ j s + k := fun j s =>
    (c1.2.2.2.1 (τ j) (τ j) (θ j s) (θ j (s + 1))
      ((hθeq j s).symm.trans ((c2.2.1 j s).symm.trans (hθeq j (s + 1))))).2
  have hθinj : ∀ j s s', (∃ k : ℤ, θ j s' = θ j s + k) → ∃ k : ℤ, s' = s + k := by
    rintro j s s' ⟨k, hk⟩
    refine (c2.2.2.2.1 j j s s' ?_).2
    have hp : Function.Periodic (lift e D (τ j)) 1 := c1.2.1 (τ j)
    refine (hθeq j s).trans (Eq.trans ?_ (hθeq j s').symm)
    rw [hk]
    simpa using ((hp.int_mul k) (θ j s)).symm
  choose ε φ hφ hφeq using fun i => MarkedDiagram.exists_isCircleReparam_flip (hθ (τ.symm i))
    (hθd (τ.symm i)) (hθper _) (hθinj _)
  refine ⟨τ.symm, ε, φ, hφ, fun i t => ?_⟩
  have h1 := congrArg Prod.fst (hθeq (τ.symm i) (PlaneDiagram.flipParam (ε i) t / (2 * Real.pi)))
  rw [τ.apply_symm_apply] at h1
  rw [hφeq]
  refine (show D i (2 * Real.pi * _) = _ from h1.symm).trans ?_
  show D' (τ.symm i) (2 * Real.pi * (PlaneDiagram.flipParam (ε i) t / (2 * Real.pi))) = _
  rw [mul_div_cancel₀ _ hpi]

/-! ### Marked corners -/

/-- The marked corners of a diagram: the tangent vectors at the vertices that point along the two
half-branches which bound the marked corner. -/
def corners (D : MarkedDiagram J F n) : Set (TangentBundle J F) :=
  {x | ∃ i s, (∃ j t, D i s = D j t ∧ ¬ SameParam i j s t) ∧
    ∃ c : ℝ, 0 < c * D.aheadSign i s ∧ x = ⟨D i s, (c • velocity D i s : E)⟩}

/-- The velocity and the sign of the mark are the same at two parameters of one point of a
circle. -/
theorem eq_of_sameParam (D : MarkedDiagram J F n) {i j : Fin n} {s t : ℝ} (h : SameParam i j s t) :
    velocity D i s = velocity D j t ∧ D.aheadSign i s = D.aheadSign j t := by
  classical
  refine ⟨?_, if_congr (D.isAhead_iff_of_sameParam h) rfl rfl⟩
  obtain ⟨rfl, k, hk⟩ := h
  obtain rfl : s = t + k * (2 * Real.pi) := by linarith
  exact Kirby.mfderiv_periodic (D.periodic i) ((D.contMDiff i).mdifferentiable (by simp)) k t

/-- The sign of a mark. -/
theorem aheadSign_pos_iff (D : MarkedDiagram J F n) (i : Fin n) (s : ℝ) :
    0 < D.aheadSign i s ↔ D.IsAhead i s := by
  unfold MarkedDiagram.aheadSign
  split_ifs with h <;> simp [h]

/-- The marked corners know the marks. -/
theorem mem_corners (D : MarkedDiagram J F n) {i : Fin n} {s c : ℝ} (hc : 0 < c) :
    (⟨D i s, (c • velocity D i s : E)⟩ : TangentBundle J F) ∈ corners D ↔ D.IsAhead i s := by
  constructor
  · rintro ⟨j, t, -, d, hd, h⟩
    have h1 : D i s = D j t := congrArg (fun x : TangentBundle J F => x.1) h
    have h2 : c • velocity D i s = d • velocity D j t :=
      congrArg (fun x : TangentBundle J F => (x.2 : E)) h
    have h3 : velocity D i s = (c⁻¹ * d) • velocity D j t := by
      rw [mul_smul, ← h2, inv_smul_smul₀ hc.ne']
    obtain ⟨h4, h5⟩ := eq_of_sameParam D (sameParam_of_smul D h1 h3)
    rw [← h4] at h2
    obtain rfl := smul_left_injective ℝ (velocity_ne_zero D i s) h2
    rw [← h5] at hd
    exact (aheadSign_pos_iff D i s).1 (pos_of_mul_pos_right hd hc.le)
  · exact fun h => ⟨i, s, D.isAhead_crossing h, c, mul_pos hc ((aheadSign_pos_iff D i s).2 h), rfl⟩

/-- Renumbering does not change the marked corners. -/
theorem corners_reindex (D : MarkedDiagram J F n) (τ : Fin n' ≃ Fin n) :
    corners (D.reindex τ) = corners D := by
  ext x
  constructor
  · rintro ⟨i, s, h, c, hc, rfl⟩
    exact ⟨τ i, s, (D.reindex_vertex_iff τ i s).1 h, c, hc, rfl⟩
  · rintro ⟨i, s, h, c, hc, rfl⟩
    obtain ⟨i, rfl⟩ := τ.surjective i
    exact ⟨i, s, (D.reindex_vertex_iff τ i s).2 h, c, hc, rfl⟩

/-- A change of the directions does not change the marked corners. -/
theorem corners_reorient (D : MarkedDiagram J F n) (ε : Fin n → Bool) :
    corners (D.reorient ε) = corners D := by
  have key : ∀ (D : MarkedDiagram J F n), corners (D.reorient ε) ⊆ corners D := by
    rintro D _ ⟨i, s, h, c, hc, rfl⟩
    have hv := (D.reorient_vertex_iff ε i s).1 h
    have h1 : velocity (D.reorient ε) i s = (bif ε i then (-1 : ℝ) else 1) •
        velocity D i (PlaneDiagram.flipParam (ε i) s) :=
      MarkedDiagram.mfderiv_comp_flipParam ((D.contMDiff i).mdifferentiable (by simp)) (ε i) s 1
    have h2 : (D.reorient ε).aheadSign i s = (bif ε i then (-1 : ℝ) else 1) *
        D.aheadSign i (PlaneDiagram.flipParam (ε i) s) := by
      have h3 := D.reorient_isAhead_iff ε i s
      rw [and_iff_right hv] at h3
      unfold MarkedDiagram.aheadSign
      by_cases ha : D.IsAhead i (PlaneDiagram.flipParam (ε i) s) <;> simp only [h3, ha] <;>
        cases ε i <;> simp
    refine ⟨i, _, hv, c * bif ε i then (-1 : ℝ) else 1, by rwa [mul_assoc, ← h2], ?_⟩
    rw [h1, smul_smul]
    rfl
  refine (key D).antisymm ?_
  conv_lhs => rw [← D.reorient_reorient' ε]
  exact key _

/-- Diagrams that differ by the parameters of their curves have the same marked corners exactly if
their marks correspond. -/
theorem corners_eq_iff {D D' : MarkedDiagram J F n} {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, IsCircleReparam (φ i)) (h : ∀ i t, D i (φ i t) = D' i t) :
    corners D = corners D' ↔ ∀ i t, D'.IsAhead i t ↔ D.IsAhead i (φ i t) := by
  have hv : ∀ i t, velocity D' i t = deriv (φ i) t • velocity D i (φ i t) := fun i t => by
    have h1 := Kirby.mfderiv_comp_reparam_apply ((D.contMDiff i).mdifferentiable (by simp) (φ i t))
      ((hφ i).1.differentiable (by simp) t).hasDerivAt
    rwa [show D i ∘ φ i = D' i from funext (h i)] at h1
  constructor
  · intro hc i t
    rw [← mem_corners D ((hφ i).2.2 t), hc, ← hv, h, ← mem_corners D' one_pos, one_smul]
  · intro ha
    have hvert : ∀ i t, (∃ j u, D' i t = D' j u ∧ ¬ SameParam i j t u) ↔
        ∃ j u, D i (φ i t) = D j u ∧ ¬ SameParam i j (φ i t) u :=
      have := D.isManifold
      have := D.t2Space
      MarkedDiagram.vertex_iff_of_smoothAmbientIsotopic hφ (by
        rw [show (fun x : Fin n × ℝ => D x.1 (φ x.1 x.2)) = fun x => D' x.1 x.2 from
          funext fun x => h x.1 x.2]
        exact Knot.SmoothAmbientIsotopic.refl _)
    have hs : ∀ i t, D'.aheadSign i t = D.aheadSign i (φ i t) := fun i t => by
      classical exact if_congr (ha i t) rfl rfl
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨i, s, hi, c, hc, rfl⟩
      obtain ⟨t, rfl⟩ := (hφ i).surjective s
      refine ⟨i, t, (hvert i t).2 hi, c / deriv (φ i) t, ?_, ?_⟩
      · rw [hs, div_mul_eq_mul_div]
        exact div_pos hc ((hφ i).2.2 t)
      · rw [hv, smul_smul, div_mul_cancel₀ _ ((hφ i).2.2 t).ne', h]
    · rintro _ ⟨i, t, hi, c, hc, rfl⟩
      refine ⟨i, φ i t, (hvert i t).1 hi, c * deriv (φ i) t, ?_, ?_⟩
      · rw [← hs, mul_right_comm]
        exact mul_pos hc ((hφ i).2.2 t)
      · rw [hv, smul_smul, h]

/-- A diffeomorphism carries marked corners to marked corners. -/
theorem tangentMap_image_corners (g : F ≃ₘ^∞⟮J, J⟯ F) {D D' : MarkedDiagram J F n}
    (h : ∀ i t, D' i t = g (D i t)) (ha : ∀ i t, D'.IsAhead i t ↔ D.IsAhead i t) :
    tangentMap J J g '' corners D = corners D' := by
  let A : F → E →L[ℝ] E := fun x => mfderiv J J g x
  have hv : ∀ i t, velocity D' i t = A (D i t) (velocity D i t) := fun i t => by
    have h1 := mfderiv_comp t (g.contMDiff.mdifferentiable (by simp) (D i t))
      ((D.contMDiff i).mdifferentiable (by simp) t)
    rw [show g ∘ D i = D' i from funext fun t => (h i t).symm] at h1
    exact DFunLike.congr_fun h1 (1 : ℝ)
  have hs : ∀ i t, D'.aheadSign i t = D.aheadSign i t := fun i t => by
    classical exact if_congr (ha i t) rfl rfl
  have hx : ∀ i t (c : ℝ), tangentMap J J g ⟨D i t, (c • velocity D i t : E)⟩ =
      ⟨D' i t, (c • velocity D' i t : E)⟩ := fun i t c => by
    rw [hv, ← map_smul, h]
    rfl
  have hvert : ∀ i t, (∃ j u, D' i t = D' j u ∧ ¬ SameParam i j t u) ↔
      ∃ j u, D i t = D j u ∧ ¬ SameParam i j t u := fun i t =>
    exists₂_congr fun j u => and_congr_left' (by rw [h, h]; exact g.injective.eq_iff)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨i, s, hi, c, hc, rfl⟩, rfl⟩
    exact ⟨i, s, (hvert i s).2 hi, c, by rwa [hs], hx i s c⟩
  · rintro _ ⟨i, s, hi, c, hc, rfl⟩
    exact ⟨_, ⟨i, s, (hvert i s).1 hi, c, by rwa [← hs], rfl⟩, hx i s c⟩

/-- **Marked diagrams as graphs with marked corners.** Two marked diagrams are isotopic, for some
correspondence of their components, exactly if an ambient isotopy of the surface carries the graph
of the first, with its marked corners, onto that of the second. -/
theorem exists_isotopicVia_iff {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'} :
    (∃ τ, D.IsotopicVia τ D') ↔ ∃ ψ : ℝ → F ≃ₘ⟮J, J⟯ F,
      ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun p : ℝ × F => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl J F ∞ ∧ ψ 1 '' (⋃ i, range (D i)) = ⋃ i, range (D' i) ∧
      tangentMap J J (ψ 1) '' corners D = corners D' := by
  have := D.isManifold
  have := D.t2Space
  have himg : ∀ (g : F ≃ₘ^∞⟮J, J⟯ F) {X : MarkedDiagram J F n} (_ : ∀ i t, X i t = g (D i t)),
      g '' (⋃ i, range (D i)) = ⋃ i, range (X i) := fun g X hX => by
    rw [image_iUnion]
    exact iUnion_congr fun i => (range_comp g (D i)).symm.trans
      (congrArg range (funext fun t => (hX i t).symm))
  constructor
  · rintro ⟨τ, ε, φ, hφ, ⟨-, -, ψ, hψ, hψ0, hψ1⟩, ha⟩
    obtain ⟨X, hX, hXa⟩ := MarkedCharts.exists_comp D (ψ 1)
    have h : ∀ i t, X i (φ i t) = (D'.reindex τ).reorient ε i t := fun i t =>
      (hX i _).trans (congrFun hψ1 (i, t))
    refine ⟨ψ, hψ, hψ0, ?_, ?_⟩
    · rw [himg (ψ 1) hX]
      refine Subset.antisymm (iUnion_subset fun i => ?_) (iUnion_subset fun j => ?_)
      · rintro _ ⟨s, rfl⟩
        obtain ⟨t, rfl⟩ := (hφ i).surjective s
        exact mem_iUnion.2 ⟨τ i, _, (h i t).symm⟩
      · rintro _ ⟨s, rfl⟩
        obtain ⟨i, rfl⟩ := τ.surjective j
        refine mem_iUnion.2 ⟨i, φ i (PlaneDiagram.flipParam (ε i) s), (h i _).trans ?_⟩
        exact congrArg (D' (τ i)) (PlaneDiagram.flipParam_involutive (ε i) s)
    · rw [tangentMap_image_corners (ψ 1) hX hXa, (corners_eq_iff hφ h).2 fun i t =>
        (ha i t).trans (hXa i _).symm, corners_reorient, corners_reindex]
  · rintro ⟨ψ, hψ, hψ0, hg, hc⟩
    obtain ⟨X, hX, hXa⟩ := MarkedCharts.exists_comp D (ψ 1)
    rw [himg (ψ 1) hX] at hg
    obtain ⟨τ, ε, φ, hφ, h⟩ := exists_reparam hg
    rw [tangentMap_image_corners (ψ 1) hX hXa, ← corners_reindex D' τ,
      ← corners_reorient (D'.reindex τ) ε] at hc
    refine ⟨τ, ε, φ, hφ, ⟨inferInstance, inferInstance, ψ, hψ, hψ0, funext fun x =>
      (hX _ _).symm.trans (h x.1 x.2)⟩, fun i t => ?_⟩
    exact ((corners_eq_iff hφ h).1 hc i t).trans (hXa i _)

end Graph

end Checks.MarkedCorners
