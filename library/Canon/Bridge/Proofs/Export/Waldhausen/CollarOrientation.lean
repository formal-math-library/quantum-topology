/-
Orientations of a manifold with an open collar attached.
-/
import Canon.Bridge.Proofs.Manifold.LocalDegree
import Canon.Lemmas.Topology.LocalDegreeDichotomy
import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace.Double
import Canon.Other.Proofs.Lemmas.Manifold.Open.CollarExtension
import Canon.Other.Proofs.Lemmas.Manifold.ParametrisationSign

/-!
# A manifold with an open collar attached is orientable with the manifold

A half-space chart whose coordinates above the hyperplane are positive in an oriented atlas of
the interior extends over the attached collar. Two such extended charts change with local degree
one everywhere, since a vertical segment joins each point of their overlap to a point above the
hyperplane and the local degree is constant along it. No compactness is needed.

## Main results

* `Export.isOrientableManifold_openCollarExtension`: the extended manifold is orientable.
-/

open Set Filter Topology Metric

noncomputable section

namespace Export

open Canon Canon.OpenCollarExtension

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]

/-- The coordinates of a half-space chart, read backwards from the whole of `ℝⁿ`. -/
private def unchart (e : OpenPartialHomeomorph M (EuclideanHalfSpace n))
    (v : EuclideanSpace ℝ (Fin n)) : M :=
  e.symm (clamp n v)

/-- A half-space chart is positive in an atlas when, above the hyperplane, its inverse followed
by a chart of the atlas preserves orientation. -/
private def IsPositive (A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))))
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin n), 0 < v 0 → clamp n v ∈ e.target →
    ∀ a ∈ A, unchart e v ∈ a.source →
      Canon.IsOrientationPreservingAt (a ∘ unchart e) v

/-- Above the hyperplane nothing is moved to reach the half-space. -/
private theorem clamp_of_nonneg {v : EuclideanSpace ℝ (Fin n)} (h : 0 ≤ v 0) :
    (clamp n v).val = v := by
  simp [clamp, depth, max_eq_right (neg_nonpos.2 h)]

/-- The half-space chart gives interior points above the hyperplane. -/
private theorem unchart_mem_interior (e : OpenPartialHomeomorph M (EuclideanHalfSpace n))
    {v : EuclideanSpace ℝ (Fin n)} (h0 : 0 < v 0) (hv : clamp n v ∈ e.target) :
    unchart e v ∈ manifoldInterior n M := by
  unfold unchart
  rw [OpenPartialHomeomorph.mem_manifoldInterior_iff e (e.map_target hv), e.right_inv hv]
  exact mem_manifoldInterior_of_pos (by rw [clamp_of_nonneg h0.le]; exact h0)

/-- The inverse of a chart read above the hyperplane is continuous and injective. -/
private theorem continuousOn_injOn_unchart (e : OpenPartialHomeomorph M (EuclideanHalfSpace n))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : ∀ v ∈ U, clamp n v ∈ e.target)
    (h0 : ∀ v ∈ U, 0 ≤ v 0) : ContinuousOn (unchart e) U ∧ InjOn (unchart e) U := by
  refine ⟨e.continuousOn_symm.comp (clamp n).continuous.continuousOn hU, fun a ha b hb h => ?_⟩
  have hab := congrArg Subtype.val (e.symm.injOn (hU a ha) (hU b hb) h)
  rwa [clamp_of_nonneg (h0 a ha), clamp_of_nonneg (h0 b hb)] at hab

omit [NeZero n] in
/-- A reflection changes the class of a map whose reflection preserves orientation to that of
the inverse reflection. -/
private theorem hasLocalClass_of_preserving_comp
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n)}
    (R : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (hf : ContinuousAt f p)
    (h : Canon.IsOrientationPreservingAt (R ∘ f) p) :
    HasLocalClass f p (linearSphereClass R.symm) := by
  have := HasLocalClass.comp (hasLocalClass_linear R.symm _) (isOrientationPreservingAt_iff.1 h)
    (R.continuous.continuousAt.comp hf) (Eventually.of_forall fun _ => R.symm.continuous.continuousAt)
    (eventually_nhdsWithin_of_forall fun _ hy h' => hy (R.symm.injective h'))
  rw [sphereClassComp_sphereToPunctured] at this
  exact this.congr (Eventually.of_forall fun z => R.symm_apply_apply (f z))

/-- Local degree one, or the class of a reflection. -/
private theorem preserving_or_hasLocalClass (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n)} (hU : IsOpen U)
    (hc : ContinuousOn f U) (hi : InjOn f U) (hp : p ∈ U) :
    Canon.IsOrientationPreservingAt f p ∨
      HasLocalClass f p (linearSphereClass (coordReflection n).symm) := by
  let R := Submodule.reflection
    (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n)))ᗮ
  have hR : LinearMap.det (R.toLinearEquiv :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = -1 := by
    change LinearMap.det (Submodule.reflection _).toLinearMap = -1
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
      finrank_span_singleton (by simp)]
    norm_num
  rcases LocalDegree.isOrientationPreservingAt_or_comp (by simpa using hn) hU hc hi hp R hR
    with h | h
  · exact Or.inl (Bridge.otherPreservingAt_of_preservingAt h)
  · refine Or.inr (hasLocalClass_of_preserving_comp (coordReflection n)
      (hc.continuousAt (hU.mem_nhds hp)) ?_)
    exact Bridge.otherPreservingAt_of_preservingAt h

/-- A reflection in a coordinate other than the height. -/
private theorem exists_horizontalReflection (hn : 2 ≤ n) :
    ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ v, L v 0 = v 0) ∧ (∀ v, L (L v) = v) ∧
        (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det < 0 := by
  let i : Fin n := ⟨1, hn⟩
  have hi : (0 : Fin n) ≠ i := fun h => by simpa [i] using congrArg Fin.val h
  let R := Submodule.reflection (ℝ ∙ (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n)))ᗮ
  refine ⟨R.toContinuousLinearEquiv, fun v => ?_, fun v => Submodule.reflection_reflection _ v, ?_⟩
  · simp [R, Submodule.reflection_orthogonal, Submodule.reflection_singleton_apply, hi]
  · change LinearMap.det (Submodule.reflection _).toLinearMap < 0
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
      finrank_span_singleton (by simp)]
    norm_num

variable {A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))}

/-- The class of the inverse of a half-space chart in the atlas is the same on a connected open
set above the hyperplane, for every chart of the atlas. -/
private theorem preserving_iff_of_isPreconnected
    (hcov : ∀ x ∈ manifoldInterior n M, ∃ a ∈ A, x ∈ a.source)
    (hA : ∀ a ∈ A, ∀ a' ∈ A, ∀ x ∈ a.source ∩ a'.source,
      Canon.IsOrientationPreservingAt (a' ∘ a.symm) (a x))
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hU' : IsPreconnected U) (hUe : ∀ v ∈ U, clamp n v ∈ e.target)
    (h0 : ∀ v ∈ U, 0 < v 0) {v w : EuclideanSpace ℝ (Fin n)} (hv : v ∈ U) (hw : w ∈ U)
    {F : SphereToPuncturedMap n}
    (hF : ∀ a ∈ A, unchart e v ∈ a.source → HasLocalClass (a ∘ unchart e) v F) :
    ∀ a ∈ A, unchart e w ∈ a.source → HasLocalClass (a ∘ unchart e) w F := by
  obtain ⟨hc, hi⟩ := continuousOn_injOn_unchart e hUe fun v hv => (h0 v hv).le
  refine (hU'.induction₂ (fun p q : EuclideanSpace ℝ (Fin n) =>
      (∀ a ∈ A, unchart e p ∈ a.source → HasLocalClass (a ∘ unchart e) p F) ↔
        ∀ a ∈ A, unchart e q ∈ a.source → HasLocalClass (a ∘ unchart e) q F)
    (fun p hp => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hv hw).1 hF
  obtain ⟨a, ha, hpa⟩ := hcov _ (unchart_mem_interior e (h0 p hp) (hUe p hp))
  have hV := hc.isOpen_inter_preimage hU a.open_source
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_ball.mem_iff.1 (hV.mem_nhds ⟨hp, hpa⟩)
  have hac : ContinuousOn (a ∘ unchart e) (ball p r) :=
    a.continuousOn.comp (hc.mono fun z hz => (hsub hz).1) fun z hz => (hsub hz).2
  have hai : InjOn (a ∘ unchart e) (ball p r) := fun x hx y hy h =>
    hi (hsub hx).1 (hsub hy).1 (a.injOn (hsub hx).2 (hsub hy).2 h)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hr)] with q hq
  have hpq := hasLocalClass_iff_of_isPreconnected (F := F) isOpen_ball
    (convex_ball p r).isPreconnected hac hai (mem_ball_self hr) hq
  exact ⟨fun h b hb hqb => hasLocalClass_chart_change hA
      (hc.continuousAt (hU.mem_nhds (hsub hq).1)) ha hb (hsub hq).2 hqb (hpq.1 (h a ha hpa)),
    fun h b hb hpb => hasLocalClass_chart_change hA
      (hc.continuousAt (hU.mem_nhds hp)) ha hb hpa hpb (hpq.2 (h a ha (hsub hq).2))⟩

/-- Every point lies in a positive half-space chart. -/
private theorem exists_isPositive (hn : 2 ≤ n) (hM : IsTopologicalManifoldWithBoundary n M)
    (hcov : ∀ x ∈ manifoldInterior n M, ∃ a ∈ A, x ∈ a.source)
    (hA : ∀ a ∈ A, ∀ a' ∈ A, ∀ x ∈ a.source ∩ a'.source,
      Canon.IsOrientationPreservingAt (a' ∘ a.symm) (a x))
    (x : M) : ∃ e, x ∈ e.source ∧ IsPositive A e := by
  obtain ⟨e₀, he₀⟩ := hM.exists_chart x
  obtain ⟨S, hS, hST⟩ := isOpen_induced_iff.1 e₀.open_target
  have hcS : (e₀ x).val ∈ S := by
    have h := e₀.map_source he₀
    rw [← hST] at h
    exact h
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.1 (hS.mem_nhds hcS)
  set c := (e₀ x).val
  let e := e₀.trans (OpenPartialHomeomorph.ofSet (Subtype.val ⁻¹' ball c r)
    (isOpen_ball.preimage continuous_subtype_val))
  have het : ∀ p : EuclideanHalfSpace n, p ∈ e.target ↔ p.val ∈ ball c r := fun p => by
    constructor
    · intro h
      exact h.1
    · intro h
      refine ⟨h, ?_⟩
      rw [mem_preimage, ← hST]
      exact hball h
  have hxe : x ∈ e.source := ⟨he₀, mem_ball_self hr⟩
  set U := ball c r ∩ {v : EuclideanSpace ℝ (Fin n) | 0 < v 0}
  have hUo : IsOpen U := isOpen_ball.inter
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))
  have hUconv : Convex ℝ U := (convex_ball c r).inter
    (convex_halfSpace_gt (f := fun v : EuclideanSpace ℝ (Fin n) => v 0)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)
  have hUe : ∀ v ∈ U, clamp n v ∈ e.target := fun v hv => by
    rw [het, clamp_of_nonneg (le_of_lt hv.2)]
    exact hv.1
  obtain ⟨v₀, hv₀⟩ : U.Nonempty := by
    refine ⟨c + (r / 2) • EuclideanSpace.single (0 : Fin n) (1 : ℝ), ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      simp [abs_of_pos hr]
      linarith
    · have := (e₀ x).2
      simp [c]
      linarith
  obtain ⟨a, ha, hva⟩ := hcov _ (unchart_mem_interior e hv₀.2 (hUe v₀ hv₀))
  obtain ⟨hc, hi⟩ := continuousOn_injOn_unchart e hUe fun v hv => le_of_lt hv.2
  have hV := hc.isOpen_inter_preimage hUo a.open_source
  have hac : ContinuousOn (a ∘ unchart e) (U ∩ unchart e ⁻¹' a.source) :=
    a.continuousOn.comp (hc.mono inter_subset_left) fun z hz => hz.2
  have hai : InjOn (a ∘ unchart e) (U ∩ unchart e ⁻¹' a.source) := fun p hp q hq h =>
    hi hp.1 hq.1 (a.injOn hp.2 hq.2 h)
  have spread : ∀ {F : SphereToPuncturedMap n}, HasLocalClass (a ∘ unchart e) v₀ F →
      ∀ v : EuclideanSpace ℝ (Fin n), v ∈ U → ∀ b ∈ A, unchart e v ∈ b.source →
        HasLocalClass (b ∘ unchart e) v F := fun {F} hF v hv =>
    preserving_iff_of_isPreconnected hcov hA e hUo hUconv.isPreconnected hUe
      (fun _ h => h.2) hv₀ hv fun b hb hb' =>
      hasLocalClass_chart_change hA (hc.continuousAt (hUo.mem_nhds hv₀)) ha hb hva hb' hF
  have hmemU : ∀ v : EuclideanSpace ℝ (Fin n), 0 < v 0 → clamp n v ∈ e.target → v ∈ U :=
    fun v hv0 hv => ⟨by simpa [clamp_of_nonneg hv0.le] using (het _).1 hv, hv0⟩
  rcases preserving_or_hasLocalClass hn hV hac hai ⟨hv₀, hva⟩ with h | h
  · exact ⟨e, hxe, fun v hv0 hv => spread h v (hmemU v hv0 hv)⟩
  obtain ⟨L, hL0, hLL, hLdet⟩ := exists_horizontalReflection (n := n) hn
  let Λ : EuclideanHalfSpace n ≃ₜ EuclideanHalfSpace n :=
    { toFun := fun p => ⟨L p.val, by rw [hL0]; exact p.2⟩
      invFun := fun p => ⟨L p.val, by rw [hL0]; exact p.2⟩
      left_inv := fun p => Subtype.ext (hLL _)
      right_inv := fun p => Subtype.ext (hLL _)
      continuous_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk
        fun p => (hL0 p.val).symm ▸ p.2
      continuous_invFun := (L.continuous.comp continuous_subtype_val).subtype_mk
        fun p => (hL0 p.val).symm ▸ p.2 }
  refine ⟨e.transHomeomorph Λ, hxe, fun v hv0 hv b hb hvb => ?_⟩
  have hclamp : ∀ u : EuclideanSpace ℝ (Fin n), 0 < u 0 →
      Λ.symm (clamp n u) = clamp n (L u) := fun u hu => Subtype.ext <| by
    change L (clamp n u).val = _
    rw [clamp_of_nonneg hu.le, clamp_of_nonneg (by rw [hL0]; exact hu.le)]
  have hv' : clamp n (L v) ∈ e.target := hclamp v hv0 ▸ hv
  have hU' : L v ∈ U := hmemU _ (by rw [hL0]; exact hv0) hv'
  have heq : ∀ u : EuclideanSpace ℝ (Fin n), 0 < u 0 →
      unchart (e.transHomeomorph Λ) u = unchart e (L u) := fun u hu =>
    congrArg e.symm (hclamp u hu)
  have hvb' : unchart e (L v) ∈ b.source := heq v hv0 ▸ hvb
  have hcomp : HasLocalClass ((b ∘ unchart e) ∘ L) v
      (sphereClassComp (linearSphereClass (coordReflection n).symm) (linearSphereClass L)) := by
    have hW := hc.isOpen_inter_preimage hUo b.open_source
    refine HasLocalClass.comp (spread h _ hU' b hb hvb') (hasLocalClass_linear L v)
      L.continuous.continuousAt ?_ ?_
    · filter_upwards [hW.mem_nhds ⟨hU', hvb'⟩] with z hz
      exact ((b.continuousAt hz.2).comp (hc.continuousAt (hUo.mem_nhds hz.1)) :)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hW.mem_nhds ⟨hU', hvb'⟩),
        self_mem_nhdsWithin] with z hz hne h'
      exact hne (hi hz.1 hU' (b.injOn hz.2 hvb' h'))
  refine (hcomp.of_homotopic ((sphereClassComp_linearSphereClass _ _).trans
    ((linearSphereClass_homotopic_iff _).2 ?_))).congr ?_
  · change 0 < LinearMap.det ((coordReflection n).symm.toLinearEquiv.toLinearMap.comp
      L.toLinearEquiv.toLinearMap)
    rw [LinearMap.det_comp]
    refine mul_pos_of_neg_of_neg ?_ hLdet
    have hRR : (coordReflection n).symm.toLinearEquiv.toLinearMap.comp
        (coordReflection n).toLinearEquiv.toLinearMap = LinearMap.id :=
      LinearMap.ext fun z => (coordReflection n).symm_apply_apply z
    have hd := congrArg LinearMap.det hRR
    rw [LinearMap.det_comp, LinearMap.det_id] at hd
    exact neg_of_mul_pos_left (hd ▸ one_pos) det_coordReflection.le
  · filter_upwards [(isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds hv0]
      with u hu
    simp [heq u hu]

/-- Two positive half-space charts, extended over the collar, change with local degree one. -/
private theorem preserving_chartChange (hM : IsTopologicalManifoldWithBoundary n M)
    (hcov : ∀ x ∈ manifoldInterior n M, ∃ a ∈ A, x ∈ a.source)
    {e e' : OpenPartialHomeomorph M (EuclideanHalfSpace n)} (he : IsPositive A e)
    (he' : IsPositive A e') (q q' : OpenCollarExtension n M) {p : OpenCollarExtension n M}
    (hp : p ∈ (chart hM e q).source) (hp' : p ∈ (chart hM e' q').source) :
    Canon.IsOrientationPreservingAt (chart hM e' q' ∘ (chart hM e q).symm) (chart hM e q p) := by
  set d := chart hM e q
  set d' := chart hM e' q'
  set g := d.symm.trans d'
  set u := d p
  set E₀ := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  have hsrc : ∀ v, clamp n v = e p.1.1 → v ∈ g.source := fun v hv => by
    refine ⟨show clamp n v ∈ e.target from hv ▸ e.map_source hp, ?_⟩
    show (chartInv hM e q v).1.1 ∈ e'.source
    rw [val_chartInv hM e q (hv ▸ e.map_source hp), hv, e.left_inv hp]
    exact hp'
  have hu : clamp n u = e p.1.1 := clamp_sub_smul e p hp
  have htop : (clamp n u).val ∈ g.source := by
    refine hsrc _ ((Subtype.ext ?_).trans hu)
    rw [clamp_of_nonneg (clamp n u).2]
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.mem_iff.1 (g.open_source.mem_nhds htop)
  have hE₀ : E₀ 0 = 1 := by simp [E₀]
  have hdep : 0 ≤ depth u := le_max_right _ _
  have hclu : (clamp n u).val = u + depth u • E₀ := rfl
  set S := (fun s : ℝ => u + s • E₀) '' Icc 0 (depth u + δ / 2)
  have hSg : S ⊆ g.source := by
    rintro _ ⟨s, hs, rfl⟩
    rcases le_or_gt s (depth u) with hsd | hsd
    · refine hsrc _ ((Subtype.ext ?_).trans hu)
      have hu0 : depth u = max (-(u 0)) 0 := rfl
      have hval : depth (u + s • E₀) = depth u - s := by
        simp only [depth, PiLp.add_apply, PiLp.smul_apply, hE₀, smul_eq_mul, mul_one]
        rcases le_total (u 0) 0 with h | h
        · rw [max_eq_left (neg_nonneg.2 h)] at hu0
          rw [max_eq_left (neg_nonneg.2 h), max_eq_left (by linarith)]
          ring
        · rw [max_eq_right (neg_nonpos.2 h)] at hu0
          rw [max_eq_right (neg_nonpos.2 h), max_eq_right (by linarith [hs.1])]
          linarith [hs.1]
      change u + s • E₀ + depth (u + s • E₀) • E₀ = u + depth u • E₀
      rw [hval]
      module
    · refine hball ?_
      rw [mem_ball, dist_eq_norm, hclu,
        show u + s • E₀ - (u + depth u • E₀) = (s - depth u) • E₀ by module, norm_smul]
      simp only [E₀, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
      rw [abs_of_pos (sub_pos.2 hsd)]
      linarith [hs.2]
  set C := connectedComponentIn g.source u
  have huS : u ∈ S := ⟨0, ⟨le_rfl, by linarith⟩, by simp⟩
  set w := u + (depth u + δ / 2) • E₀
  have hwC : w ∈ C :=
    (isPreconnected_Icc.image _ (by fun_prop : Continuous fun s : ℝ =>
      u + s • E₀).continuousOn).subset_connectedComponentIn huS hSg ⟨_, ⟨by linarith, le_rfl⟩, rfl⟩
  have hCg : C ⊆ g.source := connectedComponentIn_subset _ _
  refine (hasLocalClass_iff_of_isPreconnected (f := g)
    (g.open_source.connectedComponentIn) isPreconnected_connectedComponentIn
    (g.continuousOn.mono hCg) (g.injOn.mono hCg) (mem_connectedComponentIn (hsrc u hu)) hwC).2 ?_
  -- above the hyperplane both charts are read in the atlas
  have hw := hCg hwC
  have hw0 : 0 < w 0 := by
    have h1 : w 0 = u 0 + (depth u + δ / 2) := by simp [w, hE₀]
    rw [h1]
    linarith [le_max_left (-(u 0)) 0, show depth u = max (-(u 0)) 0 from rfl]
  have hwe : clamp n w ∈ e.target := hw.1
  set x := unchart e w
  have hval : (chartInv hM e q w).1 = (x, 0) := by
    rw [val_chartInv hM e q hwe]
    simp [x, unchart, depth, max_eq_right (neg_nonpos.2 hw0.le)]
  have hxe' : x ∈ e'.source := by
    have h : (chartInv hM e q w).1.1 ∈ e'.source := hw.2
    rwa [hval] at h
  have hgw : g w = (e' x).val := by
    show (e' (chartInv hM e q w).1.1).val - (chartInv hM e q w).1.2 • E₀ = _
    simp [hval]
  have hx : x ∈ manifoldInterior n M := unchart_mem_interior e hw0 hwe
  have hgw0 : 0 < g w 0 := by
    rw [hgw]
    refine lt_of_le_of_ne (e' x).2 fun h => ?_
    exact (OpenPartialHomeomorph.mem_manifoldBoundary_iff e' hxe').2
      (mem_manifoldBoundary_halfSpace_iff.2 h.symm) hx
  have hgt : g w ∈ g.target := g.map_source hw
  have hge' : clamp n (g w) ∈ e'.target := hgt.1
  have hxx : unchart e' (g w) = x := by
    have : clamp n (g w) = e' x := Subtype.ext (by rw [clamp_of_nonneg hgw0.le, hgw])
    rw [unchart, this, e'.left_inv hxe']
  obtain ⟨a, ha, hxa⟩ := hcov x hx
  obtain ⟨G, hG⟩ := exists_hasLocalClass g.continuousOn g.injOn (g.open_source.mem_nhds hw)
  set W := clamp n ⁻¹' e'.target ∩ {v : EuclideanSpace ℝ (Fin n) | 0 < v 0}
  have hWo : IsOpen W := (e'.open_target.preimage (clamp n).continuous).inter
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))
  obtain ⟨hc, hi⟩ := continuousOn_injOn_unchart e' (U := W) (fun _ h => h.1)
    fun _ h => le_of_lt h.2
  have hWa := hc.isOpen_inter_preimage hWo a.open_source
  have hin : g w ∈ W ∩ unchart e' ⁻¹' a.source :=
    ⟨⟨hge', hgw0⟩, show unchart e' (g w) ∈ a.source by rw [hxx]; exact hxa⟩
  have hcomp : HasLocalClass ((a ∘ unchart e') ∘ g) w (sphereClassComp (sphereToPunctured n) G) := by
    refine HasLocalClass.comp (he' _ hgw0 hge' a ha hin.2) hG (g.continuousAt hw) ?_ ?_
    · filter_upwards [hWa.mem_nhds hin] with z hz
      exact ((a.continuousAt hz.2).comp (hc.continuousAt (hWo.mem_nhds hz.1)) :)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hWa.mem_nhds hin), self_mem_nhdsWithin]
        with z hz hne h'
      exact hne (hi hz.1 hin.1 (a.injOn hz.2 hin.2 h'))
  have hsame : (a ∘ unchart e') ∘ g =ᶠ[𝓝 w] a ∘ unchart e := by
    filter_upwards [g.open_source.mem_nhds hw,
      (g.continuousAt hw).preimage_mem_nhds (hWo.mem_nhds hin.1),
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds hw0] with z hz hzW hz0
    have hzv : (chartInv hM e q z).1 = (unchart e z, 0) := by
      rw [val_chartInv hM e q hz.1]
      simp [unchart, depth, max_eq_right (neg_nonpos.2 (le_of_lt hz0))]
    have hze' : unchart e z ∈ e'.source := by
      have h : (chartInv hM e q z).1.1 ∈ e'.source := hz.2
      rwa [hzv] at h
    have hgz : g z = (e' (unchart e z)).val := by
      show (e' (chartInv hM e q z).1.1).val - (chartInv hM e q z).1.2 • E₀ = _
      simp [hzv]
    have : clamp n (g z) = e' (unchart e z) :=
      Subtype.ext (by rw [clamp_of_nonneg (le_of_lt hzW.2), hgz])
    show a (e'.symm (clamp n (g z))) = a (unchart e z)
    rw [this, e'.left_inv hze']
  exact hG.of_homotopic ((sphereClassComp_left_homotopic G).symm.trans
    ((hcomp.congr hsame).homotopic (he _ hw0 hwe a ha hxa)))

/-- An orientable manifold, with an open collar attached along its boundary, is orientable; no
compactness is asked. -/
theorem isOrientableManifold_openCollarExtension (hn : 2 ≤ n)
    (h : Canon.IsOrientableManifold n M) :
    Canon.IsOrientableManifold n (OpenCollarExtension n M) := by
  obtain ⟨hM, A, hcov, hA⟩ := h
  have := hM.t2Space
  have := hM.secondCountable
  have : SecondCountableTopology (OpenCollarExtension n M) :=
    IsEmbedding.subtypeVal.isInducing.secondCountableTopology
  let := chartedSpace hM
  refine ⟨isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      manifoldInterior_eq_univ_of_chartedSpace,
    {d | ∃ e q, IsPositive A e ∧ d = chart hM e q}, fun p _ => ?_, ?_⟩
  · obtain ⟨e, hpe, he⟩ := exists_isPositive hn hM hcov hA p.1.1
    exact ⟨_, ⟨e, p, he, rfl⟩, hpe⟩
  · rintro _ ⟨e, q, he, rfl⟩ _ ⟨e', q', he', rfl⟩ p ⟨hp, hp'⟩
    exact preserving_chartChange hM hcov he he' q q' hp hp'

end Export

end
