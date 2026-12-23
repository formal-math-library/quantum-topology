/-
Families of curves whose boundaries are not tangent to a vector field of the threefold.
-/
import Canon.Lemmas.BareCurves.Position.Equations
import Canon.Lemmas.BareCurves.Position.Near
import Canon.Lemmas.BareCurves.Position.Slice
import Canon.Lemmas.BareCurves.Position.Velocities
import Canon.Lemmas.BareCurves.RegularMaps
import Canon.Lemmas.Manifold.FieldExtension

/-!
# Boundaries that are not tangent to a vector field

The boundary of a curve is tangent to a given vector field of the threefold at a point if two
equations hold.  The point moves in one direction only.  So this does not happen in a family of
curves with as many equations as parameters, for almost all right-hand sides.

## Main result

* `BareCurves.IsMapFamily.ae_linearIndependent`: the boundaries are not tangent to the field.
-/

open Filter Function Manifold Manifold.BoundaryChartChange MeasureTheory Module Set SkeinCount
  Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- A map `G` to the vectors normal to `g x₀` that vanishes where `f x` is a multiple of `g x`.  In
the directions in which `g` stands still it moves like `f`, up to a factor. -/
private theorem exists_parallel_equation {W R : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup R] [InnerProductSpace ℝ R] {f g : W → R} {x₀ : W}
    (hf : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ f x) (hg : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ g x) :
    ∃ G : W → (Submodule.span ℝ {g x₀})ᗮ, (∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ G x) ∧
      (∀ x, f x ∈ Submodule.span ℝ {g x} → G x = 0) ∧
      ∀ v, fderiv ℝ g x₀ v = 0 → fderiv ℝ G x₀ v =
        ‖g x₀‖ ^ 2 • (Submodule.span ℝ {g x₀})ᗮ.orthogonalProjectionOnto (fderiv ℝ f x₀ v) := by
  let π := (Submodule.span ℝ {g x₀})ᗮ.orthogonalProjectionOnto
  let φ : R →L[ℝ] ℝ := innerSL ℝ (g x₀)
  refine ⟨fun x => π (φ (g x) • f x - φ (f x) • g x), ?_, fun x hx => ?_, fun v hv => ?_⟩
  · filter_upwards [hf, hg] with x hf hg
    exact π.contDiff.contDiffAt.comp x (((φ.contDiff.contDiffAt.comp x hg).smul hf).sub
      ((φ.contDiff.contDiffAt.comp x hf).smul hg))
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hx
    simp only [← ha, map_smul, smul_eq_mul, smul_smul, mul_comm, sub_self, map_zero]
  · have h1 := (hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h2 := (hg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h3 := π.hasFDerivAt.comp x₀ ((((φ.hasFDerivAt.comp x₀ h2).smul h1)).sub
      ((φ.hasFDerivAt.comp x₀ h1).smul h2))
    have h4 : π (g x₀) = 0 :=
      Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero _
    refine (congrArg (fun L : W →L[ℝ] _ => L v) h3.fderiv).trans ?_
    simp [hv, h4, φ, π]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : V → EndoField E X}
  {U : Set V} {w : V → S → X}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Near a curve whose boundary is tangent to the field `A` at a point, those whose boundary is
tangent to `A` satisfy two equations. -/
private theorem exists_equations_edge (h : IsMapFamily J i U w) {A : X → E}
    (hA : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun x => (⟨x, A x⟩ : TangentBundle 𝓘(ℝ, E) X))
    (hAi : ∀ m, A (i m) ≠ 0 ∧ ∃ a, A (i m) = threefoldDeriv i m a) {T : Set (V × S)}
    (hT : ∀ x ∈ T, x.1 ∈ U ∧ x.2 ∈ (𝓡∂ 2).boundary S ∧
      ¬ LinearIndependent ℝ ![edgeDeriv E (w x.1) x.2, A (w x.1 x.2)]) {x₀ : V × S} (hx₀ : x₀ ∈ T)
    (hv : HasVelocities (E := E) i w x₀.1 {x₀.2}) :
    ∃ e : Equations V S, e.pairs ∈ 𝓝[T] x₀ ∧ e.a = 1 ∧ e.b = 2 := by
  obtain ⟨z, p⟩ := x₀
  obtain ⟨hz, hp, -⟩ := hT _ hx₀
  dsimp only at hz hp hv
  obtain ⟨m₀, hm₀⟩ := h.mapsTo z hz hp
  obtain ⟨c, L, hmc, hc⟩ := exists_isSliceChart h.finrank_eq h.isSmoothEmbedding m₀
  rw [hm₀] at hmc
  have hcs {x} (hx : x ∈ c.source) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c x :=
    contMDiffAt_of_mem_maximalAtlas hc.mem_maximalAtlas hx
  have hcn := (c.open_source.eventually_mem hmc).mono fun x => hcs
  let P : E →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).comp
      L.toContinuousLinearMap
  let g (x : X) : EuclideanSpace ℝ (Fin 3) := P (coordinatesDeriv (E := E) c x (A x))
  have hg : ∀ᶠ x in 𝓝 (w z p), ContMDiffAt 𝓘(ℝ, E) (𝓡 3) ∞ g x := by
    filter_upwards [hcn] with x hx
    exact P.contDiff.contMDiff.contMDiffAt.comp x
      ((contMDiffAt_mfderiv (v := ⟨x, A x⟩) hx).comp x (hA x))
  let k (q : S) : directions q := ⟨EuclideanSpace.single 1 1, fun _ => by simp⟩
  let F := familyInChart c w p
  let x₀ := (z, pointCoord p p)
  have hF := eventually_familyInChart h.isOpen hz h.contMDiffOn hcn
  have hG := eventually_familyInChart h.isOpen hz h.contMDiffOn hg
  let f (x : V × directions p) : EuclideanSpace ℝ (Fin 3) := P (fderiv ℝ F x (0, k p))
  have hf : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ f x := by
    filter_upwards [hF] with x hx
    exact P.contDiff.contDiffAt.comp x
      ((hx.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
  obtain ⟨G, hG1, hG2, hG3⟩ := exists_parallel_equation hf (hG.mono fun x hx => hx.1)
  have hdep {x : V × S} (hx : x ∈ T) : ∃ a : ℝ, a • A (w x.1 x.2) = edgeDeriv E (w x.1) x.2 := by
    obtain ⟨hxU, hxb, hxT⟩ := hT x hx
    obtain ⟨m, hm⟩ := h.mapsTo x.1 hxU hxb
    by_contra! hne
    exact hxT (LinearIndependent.pair_symm_iff.1
      ((LinearIndependent.pair_iff' (hm ▸ (hAi m).1)).2 hne))
  have hfg : ∀ᶠ x in 𝓝[T] (z, p), f (x.1, pointCoord p x.2) ∈
      Submodule.span ℝ {familyInChart g w p (x.1, pointCoord p x.2)} := by
    have h1 := eventually_familyInChart_pointCoord h.isOpen hz h.contMDiffOn hcn
    have h2 := eventually_familyInChart_pointCoord h.isOpen hz h.contMDiffOn hg
    have h3 := (continuousAt_snd (p := (z, p))).eventually
      ((chartAt (EuclideanHalfSpace 2) p).open_source.mem_nhds (mem_chart_source _ p))
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, mem_nhdsWithin_of_mem_nhds h2,
      mem_nhdsWithin_of_mem_nhds h3, self_mem_nhdsWithin] with x h1 h2 h3 hx
    obtain ⟨-, hxb, -⟩ := hT x hx
    obtain ⟨a, ha⟩ := hdep hx
    have h4 := tangentCoordChange_apply_zero_eq_zero h3 (mem_chart_source _ x.2) hxb
      (v := EuclideanSpace.single 1 1) (by simp)
    set r := tangentCoordChange (𝓡∂ 2) p x.2 x.2 (EuclideanSpace.single 1 1)
    have h5 : r = r 1 • EuclideanSpace.single 1 1 := by
      ext j
      fin_cases j
      · simpa using h4
      · simp
    refine Submodule.mem_span_singleton.2 ⟨r 1 * a, ?_⟩
    have h6 : curveDeriv (E := E) (w x.1) x.2 r = (r 1 * a) • A (w x.1 x.2) := by
      refine (congrArg _ h5).trans ((map_smul _ _ _).trans ?_)
      rw [mul_smul, ha]
      rfl
    rw [(h2 fun _ => hxb).1]
    refine ((congrArg P ((h1 fun _ => hxb).2 (k p))).trans ?_).symm
    exact (congrArg (fun e => P (coordinatesDeriv (E := E) c (w x.1 x.2) e)) h6).trans
      (by rw [map_smul, map_smul])
  have h0 : pointOf p (pointCoord p p) = p := pointOf_pointCoord (mem_extChartAt_source p) id
  have hci : Injective (coordinatesDeriv (E := E) c (w z p)) :=
    (FloerAnalysis.mdifferentiable_of_mem_maximalAtlas hc.mem_maximalAtlas).mfderiv_injective hmc
  have hg₀ : familyInChart g w p x₀ ≠ 0 := fun h1 => by
    have h2 : P (coordinatesDeriv (E := E) c (w z p) (A (w z p))) = 0 :=
      (congrArg (fun q => g (w z q)) h0).symm.trans h1
    obtain ⟨h3, a, ha⟩ := hAi m₀
    have h4 := hc.snd_threefoldDeriv m₀ (hm₀ ▸ hmc) a
    rw [← ha, hm₀] at h4
    rw [hm₀] at h3
    exact h3 (hci ((L.map_eq_zero_iff.1 (Prod.ext h2 h4)).trans (map_zero _).symm))
  have hs : Surjective (fderiv ℝ G x₀) := fun b => by
    let T' : Submodule ℝ E :=
      LinearMap.ker (LinearMap.snd ℝ _ (EuclideanSpace ℝ (Fin 3)) ∘ₗ L.toLinearEquiv.toLinearMap)
    have hT' : ∀ᶠ q in 𝓝 p, q ∈ (𝓡∂ 2).boundary S → ∀ e ∈ T', ∃ m, i m = w z q ∧
        ∃ a, chartField c e (w z q) = threefoldDeriv i m a := by
      filter_upwards [(h.contMDiff hz).continuous.continuousAt.eventually
        (c.open_source.eventually_mem hmc)] with q hq hqb e he
      obtain ⟨m, hm⟩ := h.mapsTo z hz hqb
      obtain ⟨a, ha⟩ := hc.exists_eq m (hm ▸ hq) e he
      exact ⟨m, hm, a, hm ▸ ha⟩
    have hk : k p ≠ 0 := fun h => by
      simpa [k] using congrArg (fun a : directions p => (a : EuclideanSpace ℝ (Fin 2)) 1) h
    obtain ⟨v, ⟨α, β, h1, h2⟩, -⟩ := h.exists_hasJetVelocity hz (finite_singleton p) hv
      hc.mem_maximalAtlas (by rintro q rfl; exact hmc) k (mem_singleton p) hk (T := T') hT'
      (zero_mem _)
      (e₁ := L.symm ((‖familyInChart g w p x₀‖ ^ 2)⁻¹ • b, 0)) (by simp [T'])
    refine ⟨(v, α), ?_⟩
    have h3 : fderiv ℝ f x₀ (v, α) = P (fderiv ℝ (fun x => fderiv ℝ F x (0, k p)) x₀ (v, α)) := by
      have h3 := (hF.self_of_nhds.1.fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiffAt_const (c := ((0 : V), k p)))
      exact congrArg (fun L : V × directions p →L[ℝ] _ => L (v, α))
        (P.hasFDerivAt.comp x₀ (h3.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hG3 (v, α) ?_, h3, eq_sub_of_add_eq h2]
    · have h4 : β = (β : EuclideanSpace ℝ (Fin 2)) 1 • k p := Subtype.ext <| by
        ext j
        fin_cases j
        · simpa [k] using β.2 hp
        · simp [k]
      have h5 : P (fderiv ℝ F x₀ (0, β)) = (β : EuclideanSpace ℝ (Fin 2)) 1 • f x₀ := by
        rw [← map_smul, ← map_smul, Prod.smul_mk, smul_zero, ← h4]
      have h6 : P (L.symm ((‖familyInChart g w p x₀‖ ^ 2)⁻¹ • b, 0)) =
          (‖familyInChart g w p x₀‖ ^ 2)⁻¹ • b := congrArg Prod.fst (L.apply_symm_apply _)
      rw [map_sub, h5, h6, map_sub, Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
        (Submodule.smul_mem _ _ (hfg.self_of_nhdsWithin hx₀)), sub_zero, map_smul,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
        smul_inv_smul₀ (by simpa using hg₀)]
    · have h4 := (hF.self_of_nhds.2 v α).symm.trans h1
      have h5 := (h0.symm ▸ hci : Injective (coordinatesDeriv (E := E) c
        (w z (pointOf p (pointCoord p p))))) (h4.trans (map_zero _).symm)
      exact (hG.self_of_nhds.2 v α).trans ((congrArg _ h5).trans (map_zero _))
  obtain ⟨e, K, K', he, -⟩ := exists_equations (x₀ := (z, p)) (continuousAt_pointCoord p) hG1 hs
    (hfg.mono fun x hx => hG2 _ hx)
  refine ⟨e, he, ?_, ?_⟩
  · have h1 := K.toLinearEquiv.finrank_eq
    rw [finrank_directions_of_mem hp, finrank_fin_fun] at h1
    exact h1.symm
  · have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    have h1 := K'.toLinearEquiv.finrank_eq
    have h2 := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 2) hg₀
    rw [h2, finrank_fin_fun] at h1
    exact h1.symm

variable {P : Type} [FiniteDimensional ℝ V] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure]
  {y : V → P} [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [CompactSpace S]

/-- **Boundaries that are not tangent to a vector field.** If a family of curves has at most as many
parameters as there are equations `y z = c`, then for almost all `c` the boundaries of the solutions
are not tangent to the vector field `a` of the threefold. -/
theorem IsMapFamily.ae_linearIndependent (h : IsMapFamily J i U w) (hy : LocallyLipschitzOn U y)
    (hd : finrank ℝ V ≤ finrank ℝ P) {a : ∀ m : M, TangentSpace (𝓡 3) m}
    (ha : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun m => (⟨m, a m⟩ : TangentBundle (𝓡 3) M))
    (ha0 : ∀ m, a m ≠ 0)
    (hj : ∀ z ∈ U, ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = w z p →
      ¬ LinearIndependent ℝ ![edgeDeriv E (w z) p, threefoldDeriv i m (a m)] →
        HasVelocities (E := E) i w z {p}) :
    ∀ᵐ c ∂μ, ∀ z ∈ U, y z = c → ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = w z p →
      LinearIndependent ℝ ![edgeDeriv E (w z) p, threefoldDeriv i m (a m)] := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S
  have := ChartedSpace.locallyCompactSpace E X
  have hi := h.isSmoothEmbedding
  obtain ⟨A, hA, hAi⟩ := Manifold.exists_contMDiff_extension h.isClosed_range
    (Manifold.IsEmbeddedSubmanifold.exists_localRetraction (i := i)
      ⟨hi.isEmbedding, hi.contMDiff, hi.isImmersion.injective_mfderiv (by simp)⟩)
    (v := fun m => threefoldDeriv i m (a m))
    ((hi.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp ha)
  have hA0 (m : M) : A (i m) ≠ 0 := fun h0 => ha0 m <|
    hi.isImmersion.injective_mfderiv (by simp) m ((hAi m).symm.trans (h0.trans (map_zero _).symm))
  have h1 := ae_forall_apply_ne μ hy (T := {x : V × S | x.1 ∈ U ∧
    x.2 ∈ (𝓡∂ 2).boundary S ∧ ¬ LinearIndependent ℝ ![edgeDeriv E (w x.1) x.2,
      (show E from A (w x.1 x.2))]}) (fun x hx => hx.1) fun x hx => by
    obtain ⟨m, hm⟩ := h.mapsTo x.1 hx.1 hx.2.1
    have h2 := hj x.1 hx.1 x.2 hx.2.1 m hm fun h2 => hx.2.2 (by rwa [← hm, hAi m])
    obtain ⟨e, he, hea, heb⟩ := exists_equations_edge h hA (fun m => ⟨hA0 m, a m, hAi m⟩)
      (fun x hx => hx) hx h2
    exact ⟨e, he, by lia⟩
  filter_upwards [h1] with c hc z hz hzc p hp m hm
  by_contra hne
  refine hc (z, p) ⟨hz, hp, fun h2 => hne ?_⟩ hzc
  dsimp only at h2
  rwa [← hm, hAi m] at h2

end BareCurves
