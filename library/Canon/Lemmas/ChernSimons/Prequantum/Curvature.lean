/-
The curvature of the connection on the Chern–Simons lines.
-/
import Canon.Lemmas.ChernSimons.LineOperations
import Canon.Lemmas.ChernSimons.Prequantum.Families
import Canon.Lemmas.ChernSimons.Prequantum.TwoForm
import Canon.Lemmas.Gauge.FamilyCurvature
import Canon.Lemmas.Geometry.Manifold.ChainFibreIntegral

/-!
# The curvature of the Chern–Simons connection

For a smooth square of connections a classifying map turns the square times a fundamental cycle
into a four-chain of the base of the universal bundle.  The cochain on its boundary is the
integral of the Chern–Weil form, whose contraction with the two directions of the square is twice
the two-form `⟨a ∧ b⟩` of the variations.  So the transports around the square differ by the
exponential of the integral of `-2πi w`.

## Main results

* `ChernSimons.sliceContraction_chernWeilForm`: the contraction.
* `ChernSimons.square_transport`: the curvature, read on the boundaries of squares.
-/

open Bundle MulOpposite Set Manifold Manifold.SmoothSimplex
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G}

/-- The coordinates of a square exchanged and joined: `(t, (s, x)) ↦ ((s, t), x)`. -/
def squareMap (Y : Type) (p : ℝ × (ℝ × Y)) : (ℝ × ℝ) × Y :=
  ((p.2.1, p.1), p.2.2)

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [IsTopologicalGroup G] in
theorem contMDiff_squareMap :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) ∞
      (squareMap P.surface.carrier) :=
  ((contMDiff_fst.comp contMDiff_snd).prodMk_space contMDiff_fst).prodMk
    (contMDiff_snd.comp contMDiff_snd)

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [IsTopologicalGroup G] in
/-- The differential of the exchange on the vectors of the two factors. -/
theorem mfderiv_squareMap (p : ℝ × (ℝ × P.surface.carrier))
    (v : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2))
      (squareMap P.surface.carrier) p v = ((v.2.1, v.1), v.2.2) := by
  have hfs : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) 𝓘(ℝ, ℝ)
      (fun p : ℝ × (ℝ × P.surface.carrier) => p.2.1) p
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 2)))) :=
    (hasMFDerivAt_fst p.2).comp p (hasMFDerivAt_snd p)
  have hss : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (𝓡 2)
      (fun p : ℝ × (ℝ × P.surface.carrier) => p.2.2) p
      ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 2)))) :=
    (hasMFDerivAt_snd p.2).comp p (hasMFDerivAt_snd p)
  have hpair : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) 𝓘(ℝ, ℝ × ℝ)
      (fun p : ℝ × (ℝ × P.surface.carrier) => (p.2.1, p.1)) p
      (((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 2)))).prod
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 2)))) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hfs.prodMk (hasMFDerivAt_fst p)
  exact DFunLike.congr_fun (hpair.prodMk hss).mfderiv v

/-- **The contraction of the pulled back Chern–Weil form with a square.** -/
theorem sliceContraction_chernWeilForm {Γ : ℝ × ℝ → P.Connection} (hΓ : P.IsSmoothFamily Γ)
    {K : (ℝ × ℝ) × P.bundle.E → D.bundle.E}
    (hK : P.IsFamilyMap D 𝓘(ℝ, ℝ × ℝ) Γ K) {k : (ℝ × ℝ) × P.surface.carrier → D.B}
    (hk : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) D.IB ∞ k)
    (hkK : ∀ v q, k (v, P.bundle.proj q) = D.bundle.proj (K (v, q))) {a b : P.Variation}
    {s t : ℝ} (ha : P.HasVariation Γ (s, t) (1, 0) a) (hb : P.HasVariation Γ (s, t) (0, 1) b)
    {β : (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : ∀ (q : P.bundle.E) (u v : TangentSpace P.IQ q),
      β (P.bundle.proj q) ![mfderiv P.IQ (𝓡 2) P.bundle.proj q u,
          mfderiv P.IQ (𝓡 2) P.bundle.proj q v] =
        D.form.1 ![a.1 q u, b.1 q v] - D.form.1 ![a.1 q v, b.1 q u]) :
    sliceContraction (sliceContraction (pullback (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) D.IB
      (k ∘ squareMap P.surface.carrier) D.chernWeilForm) t) s = (2 : ℝ) • β := by
  funext x
  obtain ⟨q₀, hq₀⟩ := P.bundle.surjective_proj x
  obtain ⟨U, f, hU, hx, hf, -, hfU⟩ := P.isSmooth.exists_section q₀
  rw [hq₀] at hx
  have hπf : ∀ u, mfderiv P.IQ (𝓡 2) P.bundle.proj (f x) (mfderiv (𝓡 2) P.IQ f x u) = u := by
    intro u
    have h := mfderiv_comp x (P.isSmooth.contMDiff_proj.mdifferentiableAt (by simp))
      ((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    have he : P.bundle.proj ∘ f =ᶠ[nhds x] id :=
      Filter.eventually_of_mem (hU.mem_nhds hx) hfU
    rw [he.mfderiv_eq, mfderiv_id] at h
    exact (DFunLike.congr_fun h u).symm
  have hπ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod P.IQ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) ∞
      (Prod.map (id : ℝ × ℝ → ℝ × ℝ) P.bundle.proj) :=
    contMDiff_id.prodMap P.isSmooth.contMDiff_proj
  have hpull : pullback (𝓘(ℝ, ℝ × ℝ).prod P.IQ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2))
      (Prod.map (id : ℝ × ℝ → ℝ × ℝ) P.bundle.proj)
      (pullback (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) D.IB k D.chernWeilForm) =
      LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ × ℝ).prod P.IQ) D.form
        (LieGroup.familyForm (J := P.IQ) fun v => (Γ v).1) := by
    rw [← Manifold.pullback_comp (hk.mdifferentiable (by simp)) (hπ.mdifferentiable (by simp)),
      show k ∘ Prod.map (id : ℝ × ℝ → ℝ × ℝ) P.bundle.proj = D.bundle.proj ∘ K from
        funext fun z => hkK z.1 z.2,
      Manifold.pullback_comp (D.isSmooth.contMDiff_proj.mdifferentiable (by simp))
        (hK.1.mdifferentiable (by simp)), D.pullback_chernWeilForm,
      ← LieGroup.chernWeilForm_comp_mfderiv hK.1 D.form
        (fun p => PrincipalBundle.differentiableWithinAt_formInChart_of_mem_connections
          D.isConnection p)]
    exact congrArg _ (funext hK.2.2)
  refine ContinuousAlternatingMap.ext fun w => ?_
  obtain ⟨u, v, rfl⟩ : ∃ u v, w = ![u, v] := ⟨w 0, w 1, by funext i; fin_cases i <;> rfl⟩
  set u' := mfderiv (𝓡 2) P.IQ f x u
  set v' := mfderiv (𝓡 2) P.IQ f x v
  have hcw := LieGroup.chernWeilForm_family (fun v => (Γ v).1) D.form
    (LieGroup.differentiableWithinAt_formInChart_family (fun v => (Γ v).1) hΓ ((s, t), f x))
    ((0, 1) : ℝ × ℝ) (1, 0) u' v' (hb (f x) u') (hb (f x) v') (ha (f x) u') (ha (f x) v')
  have key : ∀ (y : P.surface.carrier) (w : Fin 2 → EuclideanSpace ℝ (Fin 2)), y = x →
      w = ![u, v] → β y w = β x ![u, v] := fun y w hy hw => by subst hy hw; rfl
  have hval : β x ![u, v] = _ := (key _ _ (hfU x hx)
    (by rw [show mfderiv P.IQ (𝓡 2) P.bundle.proj (f x) u' = u from hπf u,
      show mfderiv P.IQ (𝓡 2) P.bundle.proj (f x) v' = v from hπf v]; rfl)).symm.trans
    (hβ (f x) u' v')
  have h := congrArg (fun η => η ![((((0 : ℝ), (1 : ℝ)), 0) : (ℝ × ℝ) × P.EQ),
    (((1, 0), 0) : (ℝ × ℝ) × P.EQ), (((0 : ℝ × ℝ), u') : (ℝ × ℝ) × P.EQ),
    (((0 : ℝ × ℝ), v') : (ℝ × ℝ) × P.EQ)]) (congrFun hpull ((s, t), f x))
  rw [hcw] at h
  show (pullback (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) D.IB (k ∘ squareMap P.surface.carrier)
    D.chernWeilForm (t, (s, x))) _ = (2 : ℝ) * β x ![u, v]
  rw [Manifold.pullback_comp (hk.mdifferentiable (by simp))
    (contMDiff_squareMap.mdifferentiable (by simp)), hval]
  have hprod : ∀ (c : ℝ × ℝ) (w : P.EQ),
      mfderiv (𝓘(ℝ, ℝ × ℝ).prod P.IQ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2))
        (Prod.map (id : ℝ × ℝ → ℝ × ℝ) P.bundle.proj) ((s, t), f x) (c, w) =
        (c, mfderiv P.IQ (𝓡 2) P.bundle.proj (f x) w) := fun c w => by
    rw [mfderiv_prodMap mdifferentiableAt_id
      (P.isSmooth.contMDiff_proj.mdifferentiableAt (by simp)), mfderiv_id]
    rfl
  have key₄ : ∀ (z z' : (ℝ × ℝ) × P.surface.carrier)
      (w w' : Fin 4 → (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)), z = z' → w = w' →
      pullback (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) D.IB k D.chernWeilForm z w =
        pullback (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) D.IB k D.chernWeilForm z' w' :=
    fun z z' w w' hz hw => by subst hz hw; rfl
  refine Eq.trans ?_ ((h.trans ?_))
  · rw [pullback_apply, pullback_apply]
    refine key₄ _ _ _ _ (Prod.ext rfl (hfU x hx).symm) ?_
    funext i
    fin_cases i
    · refine (mfderiv_squareMap (P := P) _ _).trans (Eq.trans ?_ (hprod (0, 1) 0).symm)
      exact Prod.ext rfl (map_zero (mfderiv P.IQ (𝓡 2) P.bundle.proj (f x))).symm
    · refine (mfderiv_squareMap (P := P) _ _).trans (Eq.trans ?_ (hprod (1, 0) 0).symm)
      exact Prod.ext rfl (map_zero (mfderiv P.IQ (𝓡 2) P.bundle.proj (f x))).symm
    · refine (mfderiv_squareMap (P := P) _ _).trans (Eq.trans ?_ (hprod 0 u').symm)
      exact Prod.ext rfl (hπf u).symm
    · refine (mfderiv_squareMap (P := P) _ _).trans (Eq.trans ?_ (hprod 0 v').symm)
      exact Prod.ext rfl (hπf v).symm
  · rw [invariantForm_comm D.form (b.1 (f x) u'), invariantForm_comm D.form (b.1 (f x) v')]
    ring

/-- The phases of the four edges of a square differ by the exponential of the integral of the
Chern–Weil form over the square times the cycle. -/
theorem square_phase {k : (ℝ × ℝ) × P.surface.carrier → D.B}
    (hk : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) D.IB ∞ k)
    (y : SmoothFundamentalCycle P.surface.orientation 2) :
    D.productPhase (k := fun p : ℝ × P.surface.carrier => k ((p.1, 0), p.2))
        (hk.comp ((contMDiff_fst.prodMk_space contMDiff_const).prodMk contMDiff_snd))
        (Finsupp.single (segmentPath 0 1) 1) y.chain *
      D.productPhase (k := fun p : ℝ × P.surface.carrier => k ((1, p.1), p.2))
        (hk.comp ((contMDiff_const.prodMk_space contMDiff_fst).prodMk contMDiff_snd))
        (Finsupp.single (segmentPath 0 1) 1) y.chain =
    Complex.exp (-2 * Real.pi * Complex.I *
        (chainIntegral (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2)))
          (pullback (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) D.IB
            (k ∘ squareMap P.surface.carrier) D.chernWeilForm)
          (crossOne 3 (Finsupp.single unitPath 1)
            (crossOne 2 (Finsupp.single unitPath 1) y.chain)) : ℝ)) *
      (D.productPhase (k := fun p : ℝ × P.surface.carrier => k ((0, p.1), p.2))
          (hk.comp ((contMDiff_const.prodMk_space contMDiff_fst).prodMk contMDiff_snd))
          (Finsupp.single (segmentPath 0 1) 1) y.chain *
        D.productPhase (k := fun p : ℝ × P.surface.carrier => k ((p.1, 1), p.2))
          (hk.comp ((contMDiff_fst.prodMk_space contMDiff_const).prodMk contMDiff_snd))
          (Finsupp.single (segmentPath 0 1) 1) y.chain) := by
  have hseg : segmentPath 0 1 = unitPath := Subtype.ext (funext fun x => by
    show (0 : ℝ) + _ * (1 - 0) = _
    simp)
  have hid : pushChain (f := id) (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) contMDiff_id 1
      (Finsupp.single unitPath (1 : ℤ)) = Finsupp.single unitPath 1 := by
    rw [pushChain_single]
    rfl
  have h0 : (unitPath).1 (stdSimplex.vertex 0) = (0 : ℝ) := by
    simp [unitPath]
  have h1 : (unitPath).1 (stdSimplex.vertex 1) = (1 : ℝ) := by
    simp [unitPath]
  have hg := hk.comp (contMDiff_squareMap (P := P))
  set h := (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp D.cochain
  have hb := chainBoundary_crossOne_three (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ).prod (𝓡 2)) unitPath
    (crossOne 2 (Finsupp.single unitPath 1) y.chain)
  have hc := chainBoundary_crossOne_two (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) unitPath y.chain
  rw [y.chainBoundary_eq_zero, map_zero, add_zero] at hc
  rw [← eq_sub_iff_add_eq, hc, map_sub] at hb
  have hcross : ∀ (f : P.surface.carrier → ℝ × P.surface.carrier)
      (hf : ContMDiff (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ f),
      crossOne 2 (Finsupp.single unitPath (1 : ℤ)) (pushChain hf 2 y.chain) =
        pushChain (contMDiff_id.prodMap hf) 3
          (crossOne 2 (Finsupp.single unitPath 1) y.chain) := fun f hf => by
    rw [← crossOne_pushChain contMDiff_id hf, hid]
  rw [hcross, hcross] at hb
  have e := D.cochain_mod_boundary (pushChain hg 4 (crossOne 3 (Finsupp.single unitPath 1)
    (crossOne 2 (Finsupp.single unitPath 1) y.chain)))
  rw [chainBoundary_pushChain, hb, chainIntegral_pushChain] at e
  simp only [map_sub, pushChain_pushChain] at e
  simp only [UniversalData.productPhase, UniversalData.cochainPhase_eq, hseg]
  rw [← Circle.coe_mul, ← AddCircle.toCircle_add, ← Circle.coe_mul, ← AddCircle.toCircle_add]
  set c := crossOne 2 (Finsupp.single unitPath (1 : ℤ)) y.chain
  set J := chainIntegral (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2)))
    (pullback (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) D.IB
      (k ∘ squareMap P.surface.carrier) D.chernWeilForm)
    (crossOne 3 (Finsupp.single unitPath 1) c)
  have edge : ∀ (f g : ℝ × P.surface.carrier → D.B)
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ f)
      (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ g),
      (∀ p, f p = g p) → h (pushChain hf 3 c) = h (pushChain hg 3 c) :=
    fun f g hf hg hfg => congrArg h (pushChain_congr hf hg hfg 3 c)
  have e' : h (pushChain (f := fun p : ℝ × P.surface.carrier => k ((p.1, 1), p.2))
        (hk.comp ((contMDiff_fst.prodMk_space contMDiff_const).prodMk contMDiff_snd)) 3 c) -
      h (pushChain (f := fun p : ℝ × P.surface.carrier => k ((p.1, 0), p.2))
        (hk.comp ((contMDiff_fst.prodMk_space contMDiff_const).prodMk contMDiff_snd)) 3 c) -
      (h (pushChain (f := fun p : ℝ × P.surface.carrier => k ((1, p.1), p.2))
          (hk.comp ((contMDiff_const.prodMk_space contMDiff_fst).prodMk contMDiff_snd)) 3 c) -
        h (pushChain (f := fun p : ℝ × P.surface.carrier => k ((0, p.1), p.2))
          (hk.comp ((contMDiff_const.prodMk_space contMDiff_fst).prodMk contMDiff_snd)) 3 c)) =
      (J : AddCircle (1 : ℝ)) := by
    refine (congrArg₂ (fun a b => a - b) (congrArg₂ (fun a b => a - b) ?_ ?_)
      (congrArg₂ (fun a b => a - b) ?_ ?_)).trans e <;>
    exact edge _ _ _ _ fun p => by simp [squareMap, h0, h1]
  have hJ : Complex.exp (-2 * Real.pi * Complex.I * J) =
      ((AddCircle.toCircle ((-J : ℝ) : AddCircle (1 : ℝ))) : ℂ) := by
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
    push_cast
    ring_nf
  rw [hJ, ← Circle.coe_mul, ← AddCircle.toCircle_add]
  refine congrArg (fun a => ((AddCircle.toCircle a : Circle) : ℂ)) ?_
  show h _ + h _ = _ + (h _ + h _)
  rw [AddCircle.coe_neg, ← e']
  abel

/-- **The curvature of the connection is `2πi w`, read on the boundaries of squares.** -/
theorem square_transport {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}
    (hw : IsAtiyahBottForm P D.form (-w)) {Γ : ℝ × ℝ → P.Connection} (hΓ : P.IsSmoothFamily Γ)
    {a b : ℝ × ℝ → P.Variation} (ha : ∀ z, P.HasVariation Γ z (1, 0) (a z))
    (hb : ∀ z, P.HasVariation Γ z (0, 1) (b z)) :
    ∀ Tb Tr Tl Tt, IsTransport D P (fun s => Γ (s, 0)) 0 1 Tb →
      IsTransport D P (fun t => Γ (1, t)) 0 1 Tr →
      IsTransport D P (fun t => Γ (0, t)) 0 1 Tl →
      IsTransport D P (fun s => Γ (s, 1)) 0 1 Tt → ∀ σ,
        Tr (Tb σ) = Complex.exp (-2 * Real.pi * Complex.I *
          ((∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, w (a (s, t)) (b (s, t)) : ℝ) : ℂ)) •
            Tt (Tl σ) := by
  intro Tb Tr Tl Tt hTb hTr hTl hTt σ
  obtain ⟨K, k, hK, hk, hkK⟩ := SurfaceBundle.exists_familyMap (D := D) (P := P)
    (show Module.finrank ℝ (ℝ × ℝ) ≤ 2 by simp) hΓ
  obtain ⟨y⟩ := SmoothFundamentalCycle.nonempty_surface P.surface.orientation
  let F : ∀ z, PrincipalBundle.connectionMaps D.connection (Γ z).1 := fun z => ⟨_, hK.slice z⟩
  have hline₁ : ∀ u : ℝ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s : ℝ => (s, u) := fun u =>
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hline₂ : ∀ u : ℝ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => (u, t) := fun u =>
    (contDiff_const.prodMk contDiff_id).contMDiff
  have eb := hTb.2 σ _ (fun p => k ((p.1, 0), p.2))
    (hk.comp ((contMDiff_fst.prodMk_space contMDiff_const).prodMk contMDiff_snd))
    (hK.isClassifyingFamily (hline₁ 0)) (fun _ q => hkK _ q) (F (0, 0)) (F (1, 0))
    (fun _ => rfl) (fun _ => rfl) y
  have er := hTr.2 (Tb σ) _ (fun p => k ((1, p.1), p.2))
    (hk.comp ((contMDiff_const.prodMk_space contMDiff_fst).prodMk contMDiff_snd))
    (hK.isClassifyingFamily (hline₂ 1)) (fun _ q => hkK _ q) (F (1, 0)) (F (1, 1))
    (fun _ => rfl) (fun _ => rfl) y
  have el := hTl.2 σ _ (fun p => k ((0, p.1), p.2))
    (hk.comp ((contMDiff_const.prodMk_space contMDiff_fst).prodMk contMDiff_snd))
    (hK.isClassifyingFamily (hline₂ 0)) (fun _ q => hkK _ q) (F (0, 0)) (F (0, 1))
    (fun _ => rfl) (fun _ => rfl) y
  have et := hTt.2 (Tl σ) _ (fun p => k ((p.1, 1), p.2))
    (hk.comp ((contMDiff_fst.prodMk_space contMDiff_const).prodMk contMDiff_snd))
    (hK.isClassifyingFamily (hline₁ 1)) (fun _ q => hkK _ q) (F (0, 1)) (F (1, 1))
    (fun _ => rfl) (fun _ => rfl) y
  refine lineOf_ext_apply (F := F (1, 1)) (y := y) ?_
  show _ = _ * (Tt (Tl σ)).1 (F (1, 1)) y
  rw [er, eb, et, el, ← mul_assoc, mul_comm (D.productPhase _ _ _) (D.productPhase _ _ _),
    square_phase hk y]
  have hint : chainIntegral (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2)))
      (pullback (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) D.IB (k ∘ squareMap P.surface.carrier)
        D.chernWeilForm)
      (crossOne 3 (Finsupp.single unitPath 1) (crossOne 2 (Finsupp.single unitPath 1) y.chain)) =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, w (a (s, t)) (b (s, t)) := by
    rw [chainIntegral_crossOne_square (by simp)
      (D.isSmoothForm.pullback (hk.comp contMDiff_squareMap)) y.chainBoundary_eq_zero]
    refine intervalIntegral.integral_congr fun s _ => intervalIntegral.integral_congr fun t _ => ?_
    obtain ⟨β, -, hβ, hβw⟩ := hw (a (s, t)) (b (s, t))
    rw [sliceContraction_chernWeilForm hΓ hK hk hkK (ha _) (hb _) hβ,
      show w (a (s, t)) (b (s, t)) = _ from neg_injective (hβw y),
      chainIntegral_const_smul]
  rw [hint]
  ring

end ChernSimons

end
