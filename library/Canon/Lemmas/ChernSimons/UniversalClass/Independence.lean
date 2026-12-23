/-
Independence of the Chern–Simons invariant from the choices in its formula.
-/
import Canon.Geometry.Manifold.ChernSimons.Form.UniversalClass
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.ChernSimons.Universal.LevelCochain
import Canon.Lemmas.FurtherTheory.ChernSimons.CharacteristicCocycle
import Canon.Lemmas.Manifold.Integral.SmoothFundamentalCycle

/-!
# Independence of the choices

Over a closed oriented manifold a smooth form of top degree has the same integral over every smooth
fundamental cycle, namely the integral over the manifold.  For two connections on `ℝ × P` the
Chern–Simons forms of their slices at the times `0` and `1` differ, on cycles of `M`, by the
difference of the Chern–Weil forms on the cylinder.

## Main results

* `ChernSimons.chainIntegral_eq_integral`: integrals over fundamental cycles.
* `ChernSimons.chainIntegral_slice_sub`: the two ends of a cylinder.
-/

open Bundle MulOpposite Manifold AlgebraicTopology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons

section Cycle

variable {m : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) ∞ M] [T2Space M]
  [CompactSpace M] {o : Manifold.Orientation (𝓡 (m + 1)) M}
  {z z' : SmoothSimplex (𝓡 (m + 1)) M (m + 1) →₀ ℤ}

omit [T2Space M] [CompactSpace M] in
/-- A smooth fundamental cycle of a closed manifold is a cycle. -/
theorem chainBoundary_eq_zero (hz : IsFundamentalCycle o (toSingularChain (m + 1) z)) :
    chainBoundary m z = 0 :=
  SmoothFundamentalCycle.chainBoundary_eq_zero ⟨z, hz⟩

/-- Two smooth fundamental cycles differ by a smooth boundary. -/
theorem exists_chainBoundary_eq_sub (hz : IsFundamentalCycle o (toSingularChain (m + 1) z))
    (hz' : IsFundamentalCycle o (toSingularChain (m + 1) z')) :
    ∃ w, chainBoundary (m + 1) w = z' - z := by
  cases isEmpty_or_nonempty M with
  | inl => exact ⟨0, by rw [map_zero, smoothChain_eq_zero (_ - _)]⟩
  | inr =>
    have : IsManifold (𝓡 (m + 1)) 1 M := IsManifold.of_le (n := ∞) (by decide)
    obtain ⟨N, ι, U, r, hι, hU, hr, hmem, hrι⟩ := exists_smooth_retraction (n := m + 1) (M := M)
    obtain ⟨w, hw⟩ := hz.exists_boundary_eq_sub hz'
    exact exists_chainBoundary_eq_of_singularChainBoundary_eq hι hU hr hmem hrι
      (hw.trans (map_sub (toSingularChain (m + 1)) _ _).symm)

omit [T2Space M] [CompactSpace M] in
/-- A form of top degree integrates to zero over the boundary of a chain. -/
theorem chainIntegral_chainBoundary_eq_zero
    {η : (x : M) → TangentSpace (𝓡 (m + 1)) x [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡 (m + 1)) η) (w : SmoothSimplex (𝓡 (m + 1)) M (m + 1 + 1) →₀ ℤ) :
    chainIntegral (𝓡 (m + 1)) η (chainBoundary (m + 1) w) = 0 :=
  chainIntegral_chainBoundary_eq_zero_of_closed hη
    (form_eq_zero_of_finrank_lt (by simp) _) w

/-- Integrals over the empty manifold vanish. -/
theorem integral_of_isEmpty [IsEmpty M]
    (o : Manifold.Orientation (𝓡 (m + 1)) M)
    (η : (x : M) → TangentSpace (𝓡 (m + 1)) x [⋀^Fin (m + 1)]→L[ℝ] ℝ) :
    Manifold.integral (𝓡 (m + 1)) o η = 0 := by
  rw [Manifold.integral, dif_pos (finrank_euclideanSpace_fin (n := m + 1)).symm]
  exact finsum_eq_zero_of_forall_eq_zero fun c => isEmptyElim c

/-- The integral of a smooth form of top degree over a fundamental cycle is its integral over the
manifold. -/
theorem chainIntegral_eq_integral (hz : IsFundamentalCycle o (toSingularChain (m + 1) z))
    {η : (x : M) → TangentSpace (𝓡 (m + 1)) x [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡 (m + 1)) η) :
    chainIntegral (𝓡 (m + 1)) η z = Manifold.integral (𝓡 (m + 1)) o η := by
  rcases isEmpty_or_nonempty M with hM | hM
  · rw [smoothChain_eq_zero z, map_zero, integral_of_isEmpty]
  have : IsManifold (𝓡 (m + 1)) 1 M := IsManifold.of_le (n := ∞) (by decide)
  obtain ⟨z', -, hz', h⟩ := exists_isFundamentalCycle_integral_eq o
  obtain ⟨w, hw⟩ := exists_chainBoundary_eq_sub hz hz'
  have h0 := chainIntegral_chainBoundary_eq_zero hη w
  rw [hw, map_sub, sub_eq_zero] at h0
  rw [h η hη, h0]

end Cycle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {k : ℕ} {pol : LieGroup.invariantForms I G (k + 1)}
  {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X] {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X}
  [ChartedSpace HP P.E] [IsManifold IP ∞ P.E] {hP : P.IsSmooth IX I IP}

/-- The one-form on `P` that a one-form on `ℝ × P` gives at the time `t`. -/
abbrev slice (A : ∀ q : ℝ × P.E, TangentSpace (𝓘(ℝ, ℝ).prod IP) q →L[ℝ] GroupLieAlgebra I G)
    (t : ℝ) (p : P.E) : TangentSpace IP p →L[ℝ] GroupLieAlgebra I G :=
  A (t, p) ∘L mfderiv IP (𝓘(ℝ, ℝ).prod IP) (fun r : P.E => (t, r)) p

/-- **The ends of a cylinder.** For two connections on `ℝ × P` let `α₀`, `α₁` be the Chern–Simons
forms on the base of their slices at the times `0` and `1`.  On cycles their integrals differ by the
difference of the integrals of the Chern–Weil forms over the cylinder. -/
theorem chainIntegral_slice_sub
    {A₀ A₁ : ∀ q : ℝ × P.E, TangentSpace (𝓘(ℝ, ℝ).prod IP) q →L[ℝ] GroupLieAlgebra I G}
    (h₀ : letI := P.prodTotalChartedSpace (H' := HP) (HX := ℝ) ℝ
      haveI := P.isManifold_prodTotal IP 𝓘(ℝ, ℝ) ℝ
      (P.prod ℝ (Homeomorph.refl (ℝ × X))).IsConnection I (𝓘(ℝ, ℝ).prod IP) (hP.prod 𝓘(ℝ, ℝ) ℝ) A₀)
    (h₁ : letI := P.prodTotalChartedSpace (H' := HP) (HX := ℝ) ℝ
      haveI := P.isManifold_prodTotal IP 𝓘(ℝ, ℝ) ℝ
      (P.prod ℝ (Homeomorph.refl (ℝ × X))).IsConnection I (𝓘(ℝ, ℝ).prod IP) (hP.prod 𝓘(ℝ, ℝ) ℝ) A₁)
    {W₀ W₁ : (q : ℝ × X) → TangentSpace (𝓘(ℝ, ℝ).prod IX) q [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ}
    (hW₀ : pullback (𝓘(ℝ, ℝ).prod IP) (𝓘(ℝ, ℝ).prod IX) (Prod.map id P.proj) W₀ =
      LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod IP) pol A₀)
    (hW₁ : pullback (𝓘(ℝ, ℝ).prod IP) (𝓘(ℝ, ℝ).prod IX) (Prod.map id P.proj) W₁ =
      LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod IP) pol A₁)
    {α₀ α₁ : (x : X) → TangentSpace IX x [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ}
    (hα₀ : pullback IP IX P.proj α₀ = LieGroup.chernSimonsForm (𝒜 := ⊤) pol
      ⟨slice A₀ 0, AffineSubspace.mem_top _ _ _⟩ ⟨slice A₁ 0, AffineSubspace.mem_top _ _ _⟩)
    (hα₁ : pullback IP IX P.proj α₁ = LieGroup.chernSimonsForm (𝒜 := ⊤) pol
      ⟨slice A₀ 1, AffineSubspace.mem_top _ _ _⟩ ⟨slice A₁ 1, AffineSubspace.mem_top _ _ _⟩)
    {z : SmoothSimplex IX X (2 * k + 1) →₀ ℤ} (hz : chainBoundary (2 * k) z = 0) :
    chainIntegral IX α₁ z - chainIntegral IX α₀ z =
      chainIntegral (𝓘(ℝ, ℝ).prod IX) W₁
          (crossOne (2 * k + 1) (Finsupp.single SmoothSimplex.unitPath 1) z) -
        chainIntegral (𝓘(ℝ, ℝ).prod IX) W₀
          (crossOne (2 * k + 1) (Finsupp.single SmoothSimplex.unitPath 1) z) := by
  let _ := P.prodTotalChartedSpace (H' := HP) (HX := ℝ) ℝ
  have := P.isManifold_prodTotal IP 𝓘(ℝ, ℝ) ℝ
  obtain ⟨η, hη⟩ := FurtherTheory.Transgression.exists_form h₀ h₁ pol
  have hs (t : ℝ) : ContMDiff IX (𝓘(ℝ, ℝ).prod IX) ∞ fun m : X => (t, m) :=
    contMDiff_const.prodMk contMDiff_id
  have hφ (t : ℝ) : ContMDiff IP (𝓘(ℝ, ℝ).prod IP) ∞ fun r : P.E => (t, r) :=
    contMDiff_const.prodMk contMDiff_id
  have hseg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IP)).tangent 𝓘(ℝ, E) ∞
      fun v : TangentBundle (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IP)) (ℝ × (ℝ × P.E)) =>
        @id E (FurtherTheory.Transgression.segment A₀ A₁ v.1 v.2) := by
    let Q := P.prod ℝ (Homeomorph.refl (ℝ × X))
    let _ := Q.prodTotalChartedSpace (H' := ModelProd ℝ HP) (HX := ℝ) ℝ
    have := Q.isManifold_prodTotal (𝓘(ℝ, ℝ).prod IP) 𝓘(ℝ, ℝ) ℝ
    exact (PrincipalBundle.isConnection_universalConnectionSegment h₀ h₁).contMDiff
  have hslice (t : ℝ) {α : (x : X) → TangentSpace IX x [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ}
      (hα : pullback IP IX P.proj α = LieGroup.chernSimonsForm (𝒜 := ⊤) pol
        ⟨slice A₀ t, AffineSubspace.mem_top _ _ _⟩ ⟨slice A₁ t, AffineSubspace.mem_top _ _ _⟩) :
      pullback IX (𝓘(ℝ, ℝ).prod IX) (fun m : X => (t, m)) η = α := by
    refine ChernSimons.Universal.eq_of_pullback_proj_eq (I := I) hP ?_
    refine Eq.trans ?_ ((FurtherTheory.Transgression.chernSimonsForm_comp_mfderiv pol hseg
      (hφ t)).symm.trans hα.symm)
    refine Eq.trans ?_ (congrArg (pullback IP (𝓘(ℝ, ℝ).prod IP) fun r : P.E => (t, r)) hη)
    exact (pullback_comp ((hs t).mdifferentiable (by simp))
      (hP.contMDiff_proj.mdifferentiable (by simp)) η).symm.trans
        (pullback_comp ((hP.prod 𝓘(ℝ, ℝ) ℝ).contMDiff_proj.mdifferentiable (by simp))
          ((hφ t).mdifferentiable (by simp)) η)
  have hb := chainBoundary_crossOne (2 * k) SmoothSimplex.unitPath z
  rw [hz, map_zero, add_zero,
    pushChain_congr (f := fun m : X => (SmoothSimplex.unitPath.1 (stdSimplex.vertex 1), m)) _
      (hs 1) fun m => by rw [SmoothSimplex.unitPath_vertex_one],
    pushChain_congr (f := fun m : X => (SmoothSimplex.unitPath.1 (stdSimplex.vertex 0), m)) _
      (hs 0) fun m => by rw [SmoothSimplex.unitPath_vertex_zero]] at hb
  rw [← FurtherTheory.Transgression.chainIntegral_chainBoundary h₀ h₁ pol hη hW₀ hW₁
    (crossOne (2 * k + 1) (Finsupp.single SmoothSimplex.unitPath 1) z), hb, map_sub,
    chainIntegral_pushChain, chainIntegral_pushChain, hslice 1 hα₁, hslice 0 hα₀]

/-- The cochain of a universal class: a real cochain whose coboundary is the Chern–Weil form less a
cocycle of the class. -/
theorem UniversalClass.exists_cochain (U : UniversalClass pol) :
    ∃ (h : (SmoothSimplex U.IB U.B (2 * k + 1) →₀ ℤ) →+ ℝ)
      (c : smoothCocycles U.IB U.B (2 * k + 1)), smoothCohomology.mk c = U.cls ∧
      ∀ C, h (chainBoundary (2 * k + 1) C) = chainIntegral U.IB U.form C - (c.1 C : ℝ) := by
  obtain ⟨c, hc, hper⟩ := U.hasRealImage
  obtain ⟨h, hh⟩ := exists_cochain_chainBoundary (k := 2 * k + 1)
    ((chainIntegral U.IB U.form).toAddMonoidHom -
      (Int.castAddHom ℝ).comp c.1.toAddMonoidHom) fun z hz => sub_eq_zero.2 (hper z hz)
  exact ⟨h, c, hc, hh⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * k + 1))) M] [IsManifold (𝓡 (2 * k + 1)) ∞ M]
  {Q : PrincipalBundle.{0} G M} [ChartedSpace HP Q.E]
  [IsManifold IP ∞ Q.E] {hQ : Q.IsSmooth (𝓡 (2 * k + 1)) I IP}

omit [T2Space M] [CompactSpace M] in
/-- Over a manifold of dimension `2k + 1` the Chern–Weil form of the pullback of a connection to
`ℝ × Q` vanishes. -/
theorem chernWeilForm_snd_eq_zero {A : ∀ p : Q.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
    (hA : Q.IsConnection I IP hQ A) :
    pullback (𝓘(ℝ, ℝ).prod IP) (𝓘(ℝ, ℝ).prod (𝓡 (2 * k + 1))) (Prod.map id Q.proj)
      (0 : (q : ℝ × M) →
        TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 (2 * k + 1))) q [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ) =
      LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod IP) pol fun q : ℝ × Q.E =>
        A q.2 ∘L mfderiv (𝓘(ℝ, ℝ).prod IP) IP (fun q : ℝ × Q.E => q.2) q := by
  obtain ⟨Ω, -, hΩ⟩ := FurtherTheory.ChernWeil.exists_baseForm hA pol
  rw [LieGroup.chernWeilForm_comp_mfderiv (f := fun q : ℝ × Q.E => q.2) contMDiff_snd pol
    fun p => PrincipalBundle.differentiableWithinAt_formInChart_of_mem_connections (hP := hQ)
      hA p, ← hΩ, form_eq_zero_of_finrank_lt (by simp; omega) Ω]
  exact (pullback_zero _).trans ((congrArg _ (pullback_zero _)).trans (pullback_zero _)).symm

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * k + 1))) M]
  [IsManifold (𝓡 (2 * k + 1)) ∞ M] [LieGroup I ∞ G] [FiniteDimensional ℝ E]
  [IsManifold IP ∞ Q.E] in
/-- The slices of the pullback of a one-form to `ℝ × Q`. -/
theorem slice_snd (A : ∀ p : Q.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G) (t : ℝ) :
    slice (fun q : ℝ × Q.E => A q.2 ∘L
      mfderiv (𝓘(ℝ, ℝ).prod IP) IP (fun q : ℝ × Q.E => q.2) q) t = A := by
  refine funext fun p => ContinuousLinearMap.ext fun v => congrArg (A p) ?_
  exact congrArg (fun L : EP →L[ℝ] EP => L v) ((mfderiv_comp p
    (g := fun q : ℝ × Q.E => q.2) (f := fun p : Q.E => (t, p))
    (contMDiff_snd (n := ∞).mdifferentiableAt (by simp))
    ((contMDiff_const.prodMk contMDiff_id).mdifferentiableAt (n := ∞) (by simp))).symm.trans
      mfderiv_id)

/-- **Independence of the classifying map.** The value of the cochain on the image of a cycle, with
the integral of the Chern–Simons form added, does not depend on the classifying map modulo the
integers. -/
theorem UniversalClass.coe_cochain_add_eq (U : UniversalClass pol)
    {h : (SmoothSimplex U.IB U.B (2 * k + 1) →₀ ℤ) →+ ℝ}
    {c : smoothCocycles U.IB U.B (2 * k + 1)}
    (hh : ∀ C, h (chainBoundary (2 * k + 1) C) = chainIntegral U.IB U.form C - (c.1 C : ℝ))
    (Θ : Q.connections I IP hQ) {γ₀ γ₁ : Q.E → U.bundle.E}
    (hγ₀ : γ₀ ∈ Q.smoothMaps IP U.IP U.bundle) (hγ₁ : γ₁ ∈ Q.smoothMaps IP U.IP U.bundle)
    {f₀ f₁ : M → U.B} (hf₀ : ContMDiff (𝓡 (2 * k + 1)) U.IB ∞ f₀)
    (hf₁ : ContMDiff (𝓡 (2 * k + 1)) U.IB ∞ f₁)
    (hfγ₀ : ∀ p, f₀ (Q.proj p) = U.bundle.proj (γ₀ p))
    (hfγ₁ : ∀ p, f₁ (Q.proj p) = U.bundle.proj (γ₁ p))
    {α₀ α₁ : (x : M) → TangentSpace (𝓡 (2 * k + 1)) x [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ}
    (hα₀ : pullback IP (𝓡 (2 * k + 1)) Q.proj α₀ = LieGroup.chernSimonsForm (𝒜 := ⊤) pol
      ⟨fun p ↦ U.connection.1 (γ₀ p) ∘L mfderiv IP U.IP γ₀ p, AffineSubspace.mem_top _ _ _⟩
      ⟨Θ.1, AffineSubspace.mem_top _ _ _⟩)
    (hα₁ : pullback IP (𝓡 (2 * k + 1)) Q.proj α₁ = LieGroup.chernSimonsForm (𝒜 := ⊤) pol
      ⟨fun p ↦ U.connection.1 (γ₁ p) ∘L mfderiv IP U.IP γ₁ p, AffineSubspace.mem_top _ _ _⟩
      ⟨Θ.1, AffineSubspace.mem_top _ _ _⟩)
    {z : SmoothSimplex (𝓡 (2 * k + 1)) M (2 * k + 1) →₀ ℤ} (hz : chainBoundary (2 * k) z = 0) :
    ((h (pushChain hf₀ (2 * k + 1) z) + chainIntegral (𝓡 (2 * k + 1)) α₀ z : ℝ) :
        AddCircle (1 : ℝ)) =
      (h (pushChain hf₁ (2 * k + 1) z) + chainIntegral (𝓡 (2 * k + 1)) α₁ z : ℝ) := by
  obtain ⟨K, hK, hKg, hK₀, hK₁⟩ := (U.isUniversal IP Q hQ).2 γ₀ hγ₀ γ₁ hγ₁
  obtain ⟨f, hf, hfK⟩ := hQ.exists_baseMap_prod U.isSmooth hK hKg
  obtain rfl : (fun p => K (0, p)) = γ₀ := funext hK₀
  obtain rfl : (fun p => K (1, p)) = γ₁ := funext hK₁
  let J := 𝓡 (2 * k + 1)
  let _ := Q.prodTotalChartedSpace (H' := HP) (HX := ℝ) ℝ
  have := Q.isManifold_prodTotal IP 𝓘(ℝ, ℝ) ℝ
  have hΘ : Q.IsConnection I IP hQ Θ.1 := Θ.2
  have hφ (t : ℝ) : ContMDiff IP (𝓘(ℝ, ℝ).prod IP) ∞ fun r : Q.E => (t, r) :=
    contMDiff_const.prodMk contMDiff_id
  have cK := PrincipalBundle.isConnection_comp_mfderiv
    (Q' := Q.prod ℝ (Homeomorph.refl (ℝ × M))) (hQ.prod 𝓘(ℝ, ℝ) ℝ) (φ := K) hK
    (fun g p => hKg g p.1 p.2) U.connection.2
  have hW₀ := FurtherTheory.Transgression.pullback_proj_pullback_base
    (P := Q.prod ℝ (Homeomorph.refl (ℝ × M))) pol U.connection.2 U.pullback_form
    (hQ.prod 𝓘(ℝ, ℝ) ℝ) (F := K) hK hf fun q => hfK q.1 q.2
  have hslice (t : ℝ) : LieGroup.chernSimonsForm (𝒜 := ⊤) pol
      ⟨fun p ↦ U.connection.1 (K (t, p)) ∘L mfderiv IP U.IP (fun p => K (t, p)) p,
        AffineSubspace.mem_top _ _ _⟩ ⟨Θ.1, AffineSubspace.mem_top _ _ _⟩ =
      LieGroup.chernSimonsForm (𝒜 := ⊤) pol
        ⟨slice (fun q => U.connection.1 (K q) ∘L mfderiv (𝓘(ℝ, ℝ).prod IP) U.IP K q) t,
          AffineSubspace.mem_top _ _ _⟩
        ⟨slice (fun q : ℝ × Q.E => Θ.1 q.2 ∘L
          mfderiv (𝓘(ℝ, ℝ).prod IP) IP (fun q : ℝ × Q.E => q.2) q) t,
          AffineSubspace.mem_top _ _ _⟩ := by
    congr 2
    · exact funext fun p => comp_mfderiv_comp (hK.mdifferentiable (by simp))
        ((hφ t).mdifferentiable (by simp)) U.connection.1 p
    · exact (slice_snd Θ.1 t).symm
  have hs := chainIntegral_slice_sub (hP := hQ) cK (hΘ.prod 𝓘(ℝ, ℝ) ℝ) hW₀
    (chernWeilForm_snd_eq_zero hΘ) (α₀ := α₀) (α₁ := α₁)
    (hα₀.trans (hslice 0)) (hα₁.trans (hslice 1)) hz
  have he (t : ℝ) {g : M → U.B} (hgK : ∀ p, g (Q.proj p) = U.bundle.proj (K (t, p))) (m : M) :
      f (t, m) = g m := by
    obtain ⟨p, rfl⟩ := Q.surjective_proj m
    rw [hfK, hgK]
  set T := crossOne (2 * k + 1) (Finsupp.single SmoothSimplex.unitPath 1) z
  have hb := chainBoundary_crossOne (2 * k) SmoothSimplex.unitPath z
  rw [hz, map_zero, add_zero] at hb
  have hT := hh (pushChain hf (2 * k + 1 + 1) T)
  rw [chainBoundary_pushChain, hb, map_sub, pushChain_pushChain, pushChain_pushChain,
    pushChain_congr _ hf₁ fun m => (congrArg (fun t => f (t, m))
      SmoothSimplex.unitPath_vertex_one).trans (he 1 hfγ₁ m),
    pushChain_congr _ hf₀ fun m => (congrArg (fun t => f (t, m))
      SmoothSimplex.unitPath_vertex_zero).trans (he 0 hfγ₀ m), map_sub,
    chainIntegral_pushChain] at hT
  rw [chainIntegral_zero, zero_sub] at hs
  rw [← sub_eq_zero, ← AddCircle.coe_sub]
  refine (congrArg (fun r : ℝ => (r : AddCircle (1 : ℝ))) (show _ =
    ((c.1 (pushChain hf (2 * k + 1 + 1) T) : ℤ) : ℝ) by linarith)).trans ?_
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨_, zsmul_one _⟩

/-- The value of the cochain on the image of a fundamental cycle does not depend on the cycle,
modulo the integers. -/
theorem UniversalClass.coe_cochain_eq (U : UniversalClass pol)
    {h : (SmoothSimplex U.IB U.B (2 * k + 1) →₀ ℤ) →+ ℝ}
    {c : smoothCocycles U.IB U.B (2 * k + 1)}
    (hh : ∀ C, h (chainBoundary (2 * k + 1) C) = chainIntegral U.IB U.form C - (c.1 C : ℝ))
    {o : Manifold.Orientation (𝓡 (2 * k + 1)) M} {f : M → U.B}
    (hf : ContMDiff (𝓡 (2 * k + 1)) U.IB ∞ f)
    {z z' : SmoothSimplex (𝓡 (2 * k + 1)) M (2 * k + 1) →₀ ℤ}
    (hz : IsFundamentalCycle o (toSingularChain (2 * k + 1) z))
    (hz' : IsFundamentalCycle o (toSingularChain (2 * k + 1) z')) :
    (h (pushChain hf (2 * k + 1) z) : AddCircle (1 : ℝ)) = h (pushChain hf (2 * k + 1) z') := by
  obtain ⟨w, hw⟩ := exists_chainBoundary_eq_sub hz hz'
  have h1 := hh (pushChain hf (2 * k + 1 + 1) w)
  rw [chainBoundary_pushChain, hw, map_sub, map_sub, chainIntegral_pushChain_eq_zero hf (by simp),
    zero_sub] at h1
  rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, h1]
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨-c.1 (pushChain hf _ w), by simp⟩

/-- The value of the formula with a chain `W`, `∂W = N f_*[M]`, in terms of the cochain. -/
theorem UniversalClass.coe_formula_eq (U : UniversalClass pol)
    {h : (SmoothSimplex U.IB U.B (2 * k + 1) →₀ ℤ) →+ ℝ}
    {c c' : smoothCocycles U.IB U.B (2 * k + 1)}
    (hh : ∀ C, h (chainBoundary (2 * k + 1) C) = chainIntegral U.IB U.form C - (c.1 C : ℝ))
    (hc : smoothCohomology.mk c = smoothCohomology.mk c')
    {x : SmoothSimplex U.IB U.B (2 * k + 1) →₀ ℤ} {N : ℕ} (hN : 0 < N)
    {W : SmoothSimplex U.IB U.B (2 * k + 1 + 1) →₀ ℤ} (hW : chainBoundary (2 * k + 1) W = N • x)
    (r : ℝ) :
    ((chainIntegral U.IB U.form W / N + r - (c'.1 W : ℝ) / N : ℝ) : AddCircle (1 : ℝ)) =
      (h x + r : ℝ) := by
  obtain ⟨b, hb⟩ : c.1 - c'.1 ∈ smoothCoboundaries U.IB U.B (2 * k + 1) :=
    (Submodule.Quotient.eq ((smoothCoboundaries U.IB U.B (2 * k + 1)).submoduleOf
      (smoothCocycles U.IB U.B (2 * k + 1)))).1 hc
  have h1 := hh W
  have h2 : b (chainBoundary (2 * k + 1) W) = c.1 W - c'.1 W := LinearMap.congr_fun hb W
  rw [hW, map_nsmul, nsmul_eq_mul] at h1 h2
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have h3 : (N : ℝ) * b x = c.1 W - c'.1 W := by exact_mod_cast h2
  rw [← sub_eq_zero, ← AddCircle.coe_sub]
  refine (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨b x, ?_⟩
  rw [zsmul_one]
  field_simp
  linarith

omit [T2Space M] [CompactSpace M] in
/-- A constant simplex of even positive dimension has the constant simplex as its boundary. -/
theorem chainBoundary_const {E₀ H₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [TopologicalSpace H₀] (J : ModelWithCorners ℝ E₀ H₀) {B : Type} [TopologicalSpace B]
    [ChartedSpace H₀ B] [IsManifold J ∞ B] (n : ℕ) (b : B) :
    chainBoundary (2 * n + 1) (Finsupp.single (SmoothSimplex.const J B (2 * n + 1 + 1) b) 1) =
      Finsupp.single (SmoothSimplex.const J B (2 * n + 1) b) (1 : ℤ) := by
  have h := neg_one_geom_sum (R := ℤ) (n := 2 * n + 1 + 2)
  rw [if_neg (by simp [Nat.even_add, parity_simps])] at h
  rw [chainBoundary_single]
  show ∑ i : Fin (2 * n + 1 + 2), (-1 : ℤ) ^ (i : ℕ) •
    Finsupp.single (SmoothSimplex.const J B (2 * n + 1) b) (1 : ℤ) = _
  rw [← Finset.sum_smul, Fin.sum_univ_eq_sum_range fun i => (-1 : ℤ) ^ i, h, one_smul]

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 (2 * k + 1)) ∞ M] in
/-- The image of a chain of odd dimension under a constant map is the boundary of a chain of constant
simplices. -/
theorem exists_constantChain {E₀ H₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [TopologicalSpace H₀] {J : ModelWithCorners ℝ E₀ H₀} {B : Type} [TopologicalSpace B]
    [ChartedSpace H₀ B] [IsManifold J ∞ B]
    (Ω : (b : B) → TangentSpace J b [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ) (b : B)
    (z : SmoothSimplex (𝓡 (2 * k + 1)) M (2 * k + 1) →₀ ℤ) :
    ∃ W, chainBoundary (2 * k + 1) W =
        pushChain (f := fun _ : M => b) contMDiff_const (2 * k + 1) z ∧
      chainIntegral J Ω W = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add c d hc hd =>
    obtain ⟨V, hV, hV'⟩ := hc
    obtain ⟨W, hW, hW'⟩ := hd
    exact ⟨V + W, by rw [map_add, hV, hW, map_add], by rw [map_add, hV', hW', add_zero]⟩
  | single σ n =>
    refine ⟨n • Finsupp.single (SmoothSimplex.const J B _ b) 1, ?_, ?_⟩
    · rw [map_smul, chainBoundary_const, ← Finsupp.smul_single_one σ n, map_smul, pushChain_single]
      rfl
    · rw [map_smul, chainIntegral_single, SmoothSimplex.integral_const, mul_zero, smul_zero]

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 (2 * k + 1)) ∞ M] in
/-- The value of the cochain on the image of a chain of odd dimension under a constant map is an
integer. -/
theorem UniversalClass.coe_cochain_const (U : UniversalClass pol)
    {h : (SmoothSimplex U.IB U.B (2 * k + 1) →₀ ℤ) →+ ℝ}
    {c : smoothCocycles U.IB U.B (2 * k + 1)}
    (hh : ∀ C, h (chainBoundary (2 * k + 1) C) = chainIntegral U.IB U.form C - (c.1 C : ℝ))
    (b : U.B) (z : SmoothSimplex (𝓡 (2 * k + 1)) M (2 * k + 1) →₀ ℤ) :
    (h (pushChain (f := fun _ : M => b) contMDiff_const (2 * k + 1) z) : AddCircle (1 : ℝ)) = 0 := by
  obtain ⟨W, hW, hW'⟩ := exists_constantChain U.form b z
  rw [← hW, hh, hW']
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨-c.1 W, by simp⟩

/-- The pullback of the Chern–Simons form of a connection by a smooth map `s` into the total space is
the Chern–Simons form of the pair of one-forms `0` and `s^*Θ`. -/
theorem pullback_chernSimonsForm {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y]
    [ChartedSpace HY Y] [IsManifold IY ∞ Y] (Θ : P.connections I IP hP) {s : Y → P.E}
    (hs : ContMDiff IY IP ∞ s) :
    pullback IY IP s (P.chernSimonsForm I IP pol Θ) = LieGroup.chernSimonsForm (𝒜 := ⊤) pol
      ⟨0, AffineSubspace.mem_top _ _ _⟩
      ⟨fun y ↦ Θ.1 (s y) ∘L mfderiv IY IP s y, AffineSubspace.mem_top _ _ _⟩ := by
  have hj : ContMDiff IY (IP.prod I) ∞ fun y => (s y, (1 : G)) := hs.prodMk contMDiff_const
  have hjd (y : Y) (v : EY) : mfderiv IY (IP.prod I) (fun y => (s y, (1 : G))) y v =
      ((mfderiv IY IP s y v, 0) : EP × E) := by
    rw [mfderiv_prodMk (hs.mdifferentiableAt (by simp))
      (contMDiff_const.mdifferentiableAt (n := ∞) (by simp)), mfderiv_const]
    rfl
  have h := FurtherTheory.Transgression.chernSimonsForm_comp_mfderiv pol
    (PrincipalBundle.contMDiff_diagonalSegment Θ) hj
  refine Eq.trans ?_ (h.symm.trans ?_)
  · funext y
    exact ContinuousAlternatingMap.ext fun v => congrArg (LieGroup.chernSimonsForm (𝒜 := ⊤) pol
      ⟨P.diagonalConnection I IP, AffineSubspace.mem_top _ _ _⟩
      ⟨PrincipalBundle.pullbackConnection Θ.1, AffineSubspace.mem_top _ _ _⟩ (s y, 1))
        (funext fun i => (hjd y (v i)).symm)
  · congr 2
    · refine funext fun y => ContinuousLinearMap.ext fun v => ?_
      refine (congrArg (P.diagonalConnection I IP (s y, 1)) (hjd y v)).trans ?_
      exact map_zero (mfderiv I I (fun g : G => (1 : G)⁻¹ * g) 1 : E →L[ℝ] E)
    · have hact : ContMDiff (IP.prod I) IP ∞ fun r : P.E × G => op r.2 • r.1 := hP.contMDiff_smul
      have e : ((fun r : P.E × G => op r.2 • r.1) ∘ fun y => (s y, (1 : G))) = s :=
        funext fun y => one_smul _ _
      exact (funext fun y => (comp_mfderiv_comp (hact.mdifferentiable (by simp))
        (hj.mdifferentiable (by simp)) Θ.1 y).symm).trans
          (congrArg (fun φ : Y → P.E => fun y => Θ.1 (φ y) ∘L mfderiv IY IP φ y) e)

/-- A section of a bundle gives a map to the universal bundle over a constant map, and the pullback
of the Chern–Simons form of a connection by the section is the Chern–Simons form on the base of the
pulled back universal connection and the given one. -/
theorem UniversalClass.exists_constantMap (U : UniversalClass pol) (hP : P.IsSmooth IX I IP)
    {s : X → P.E} (hs : ContMDiff IX IP ∞ s) (hsec : ∀ x, P.proj (s x) = x) (e₀ : U.bundle.E) :
    ∃ γ ∈ P.smoothMaps IP U.IP U.bundle, (∀ p, U.bundle.proj (γ p) = U.bundle.proj e₀) ∧
      ∀ Θ : P.connections I IP hP,
        pullback IP IX P.proj (pullback IX IP s (P.chernSimonsForm I IP pol Θ)) =
        LieGroup.chernSimonsForm (𝒜 := ⊤) pol
          ⟨fun p ↦ U.connection.1 (γ p) ∘L mfderiv IP U.IP γ p, AffineSubspace.mem_top _ _ _⟩
          ⟨Θ.1, AffineSubspace.mem_top _ _ _⟩ := by
  obtain ⟨τ, hτ, hτg, hτs⟩ := hP.exists_sectionCoordinate hs hsec
  let γ : P.E → U.bundle.E := fun p => op (τ p) • e₀
  have hγ : ContMDiff IP U.IP ∞ γ := U.isSmooth.contMDiff_smul.comp (contMDiff_const.prodMk hτ)
  have hγg (g : G) (p : P.E) : γ (op g • p) = op g • γ p := by
    show op (τ (op g • p)) • e₀ = op g • op (τ p) • e₀
    rw [hτg, op_mul, mul_smul]
  have hγΘ := PrincipalBundle.isConnection_comp_mfderiv hP hγ hγg U.connection.2
  refine ⟨γ, ⟨hγ, hγg⟩, fun p => U.bundle.proj_smul _ _, fun Θ => ?_⟩
  have hΘ : P.IsConnection I IP hP Θ.1 := Θ.2
  obtain ⟨α, hα⟩ := FurtherTheory.Transgression.exists_form hγΘ hΘ pol
  have hseg : ContMDiff (𝓘(ℝ, ℝ).prod IP).tangent 𝓘(ℝ, E) ∞
      fun v : TangentBundle (𝓘(ℝ, ℝ).prod IP) (ℝ × P.E) => @id E
        (FurtherTheory.Transgression.segment
          (fun p => U.connection.1 (γ p) ∘L mfderiv IP U.IP γ p) Θ.1 v.1 v.2) := by
    let _ := P.prodTotalChartedSpace (H' := HP) (HX := ℝ) ℝ
    have := P.isManifold_prodTotal IP 𝓘(ℝ, ℝ) ℝ
    exact (PrincipalBundle.isConnection_universalConnectionSegment hγΘ hΘ).contMDiff
  have h := FurtherTheory.Transgression.chernSimonsForm_comp_mfderiv pol hseg hs
  rw [← hα] at h ⊢
  congr 1
  rw [pullback_chernSimonsForm Θ hs]
  refine Eq.trans ?_ (h.trans ?_)
  · congr 2
    have e : γ ∘ s = fun _ => e₀ := funext fun x => by
      show op (τ (s x)) • e₀ = e₀
      rw [hτs, op_one, one_smul]
    refine Eq.trans ?_ ((congrArg (fun φ : X → U.bundle.E => fun x =>
      U.connection.1 (φ x) ∘L mfderiv IX U.IP φ x) e).symm.trans (funext fun x =>
        comp_mfderiv_comp (hγ.mdifferentiable (by simp)) (hs.mdifferentiable (by simp))
          U.connection.1 x))
    funext x
    show _ = U.connection.1 e₀ ∘L mfderiv IX U.IP (fun _ : X => e₀) x
    rw [mfderiv_const]
    exact (ContinuousLinearMap.comp_zero _).symm
  · rw [← pullback_comp (hP.contMDiff_proj.mdifferentiable (by simp))
      (hs.mdifferentiable (by simp)), show P.proj ∘ s = id from funext hsec]
    refine funext fun x => ContinuousAlternatingMap.ext fun v => congrArg (α x) (funext fun i => ?_)
    rw [mfderiv_id]
    rfl

/-- Every smooth bundle has a smooth map to the universal bundle, with its map of bases and the
Chern–Simons form on the base, and a closed oriented manifold has a smooth fundamental cycle. -/
theorem UniversalClass.exists_data (U : UniversalClass pol)
    (o : Manifold.Orientation (𝓡 (2 * k + 1)) M) (Θ : Q.connections I IP hQ) :
    ∃ γ ∈ Q.smoothMaps IP U.IP U.bundle, ∃ (f : M → U.B) (_ : ContMDiff (𝓡 (2 * k + 1)) U.IB ∞ f)
      (α : (x : M) → TangentSpace (𝓡 (2 * k + 1)) x [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ)
      (z : SmoothSimplex (𝓡 (2 * k + 1)) M (2 * k + 1) →₀ ℤ),
      (∀ p, f (Q.proj p) = U.bundle.proj (γ p)) ∧
      pullback IP (𝓡 (2 * k + 1)) Q.proj α = LieGroup.chernSimonsForm (𝒜 := ⊤) pol
        ⟨fun p ↦ U.connection.1 (γ p) ∘L mfderiv IP U.IP γ p, AffineSubspace.mem_top _ _ _⟩
        ⟨Θ.1, AffineSubspace.mem_top _ _ _⟩ ∧
      IsFundamentalCycle o (toSingularChain (2 * k + 1) z) := by
  obtain ⟨γ, hγ⟩ := (U.isUniversal IP Q hQ).1
  obtain ⟨f, hf, hfγ⟩ := hQ.exists_baseMap U.isSmooth hγ.1 hγ.2
  obtain ⟨α, hα⟩ := FurtherTheory.Transgression.exists_form
    (PrincipalBundle.isConnection_comp_mfderiv hQ hγ.1 hγ.2 U.connection.2)
    (show Q.IsConnection I IP hQ Θ.1 from Θ.2) pol
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨γ, hγ, f, hf, α, 0, hfγ, hα, by simp, ?_, fun x => isEmptyElim x⟩
    rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  · have : IsManifold (𝓡 (2 * k + 1)) 1 M := IsManifold.of_le (n := ∞) (by decide)
    obtain ⟨z, -, hz, -⟩ := exists_isFundamentalCycle_integral_eq o
    exact ⟨γ, hγ, f, hf, α, z, hfγ, hα, hz⟩

/-- **Three connections.** Over a closed manifold of dimension `2k + 1` the integrals of the
Chern–Simons forms of pairs of connections add up. -/
theorem integral_add_integral (o : Manifold.Orientation (𝓡 (2 * k + 1)) M)
    (A B C : Q.connections I IP hQ)
    {α β δ : (x : M) → TangentSpace (𝓡 (2 * k + 1)) x [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ}
    (hα : pullback IP (𝓡 (2 * k + 1)) Q.proj α = LieGroup.chernSimonsForm (𝒜 := ⊤) pol
      ⟨A.1, AffineSubspace.mem_top _ _ _⟩ ⟨B.1, AffineSubspace.mem_top _ _ _⟩)
    (hβ : pullback IP (𝓡 (2 * k + 1)) Q.proj β = LieGroup.chernSimonsForm (𝒜 := ⊤) pol
      ⟨B.1, AffineSubspace.mem_top _ _ _⟩ ⟨C.1, AffineSubspace.mem_top _ _ _⟩)
    (hδ : pullback IP (𝓡 (2 * k + 1)) Q.proj δ = LieGroup.chernSimonsForm (𝒜 := ⊤) pol
      ⟨A.1, AffineSubspace.mem_top _ _ _⟩ ⟨C.1, AffineSubspace.mem_top _ _ _⟩) :
    Manifold.integral (𝓡 (2 * k + 1)) o α + Manifold.integral (𝓡 (2 * k + 1)) o β =
      Manifold.integral (𝓡 (2 * k + 1)) o δ := by
  rcases isEmpty_or_nonempty M with hM | hM
  · simp only [integral_of_isEmpty, add_zero]
  have : IsManifold (𝓡 (2 * k + 1)) 1 M := IsManifold.of_le (n := ∞) (by decide)
  obtain ⟨z, hz, -, hint⟩ := exists_isFundamentalCycle_integral_eq o
  have hA : Q.IsConnection I IP hQ A.1 := A.2
  have hB : Q.IsConnection I IP hQ B.1 := B.2
  have hC : Q.IsConnection I IP hQ C.1 := C.2
  obtain ⟨W, -, -, hW⟩ := FurtherTheory.Transgression.exists_segmentBase hB hC pol
  have hsB : slice (FurtherTheory.Transgression.segment B.1 C.1) 0 = B.1 := funext fun p =>
    (FurtherTheory.Transgression.segment_comp_slice 0 p).trans (by simp)
  have hsC : slice (FurtherTheory.Transgression.segment B.1 C.1) 1 = C.1 := funext fun p =>
    (FurtherTheory.Transgression.segment_comp_slice 1 p).trans (by simp)
  have key {X : ∀ p : Q.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
      (hX : Q.IsConnection I IP hQ X)
      {η₀ η₁ : (x : M) → TangentSpace (𝓡 (2 * k + 1)) x [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ}
      (h₀ : pullback IP (𝓡 (2 * k + 1)) Q.proj η₀ = LieGroup.chernSimonsForm (𝒜 := ⊤) pol
        ⟨X, AffineSubspace.mem_top _ _ _⟩ ⟨B.1, AffineSubspace.mem_top _ _ _⟩)
      (h₁ : pullback IP (𝓡 (2 * k + 1)) Q.proj η₁ = LieGroup.chernSimonsForm (𝒜 := ⊤) pol
        ⟨X, AffineSubspace.mem_top _ _ _⟩ ⟨C.1, AffineSubspace.mem_top _ _ _⟩) :=
    chainIntegral_slice_sub (hP := hQ) (hX.prod 𝓘(ℝ, ℝ) ℝ)
      (PrincipalBundle.isConnection_universalConnectionSegment hB hC)
      (chernWeilForm_snd_eq_zero hX) hW (α₀ := η₀) (α₁ := η₁)
      (h₀.trans (by congr 2; exacts [(slice_snd X 0).symm, hsB.symm]))
      (h₁.trans (by congr 2; exacts [(slice_snd X 1).symm, hsC.symm])) hz
  have h1 := key hA hα hδ
  have h2 := key hB (η₀ := 0) ((pullback_zero _).trans
    (FurtherTheory.Transgression.chernSimonsForm_self hB pol).symm) hβ
  rw [chainIntegral_zero, sub_zero] at h2
  rw [hint α (FurtherTheory.Transgression.isSmoothForm_form hA hB pol hα),
    hint β (FurtherTheory.Transgression.isSmoothForm_form hB hC pol hβ),
    hint δ (FurtherTheory.Transgression.isSmoothForm_form hA hC pol hδ)]
  linarith

end ChernSimons
