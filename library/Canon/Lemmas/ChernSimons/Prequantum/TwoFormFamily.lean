/-
The two-form on smooth families of variations, and its closedness.
-/
import Canon.Lemmas.Analysis.ParametricSetIntegral
import Canon.Lemmas.ChernSimons.Prequantum.TwoForm
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The two-form on families

On smooth families of variations the two-form is smooth and is differentiated by the rule of
Leibniz, by differentiation under the integral sign on each simplex of a fundamental cycle. As
the second derivatives of a family of connections are symmetric, the two-form is closed.

## Main results

* `ChernSimons.IsAtiyahBottForm.contDiff`, `ChernSimons.IsAtiyahBottForm.fderiv_apply`.
* `ChernSimons.IsAtiyahBottForm.cyclic_fderiv_eq_zero`: closedness.
-/

open Bundle MulOpposite Set MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {pol : LieGroup.invariantForms I G 2} {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}

omit [IsTopologicalGroup G] in
/-- The two-form is alternating. -/
theorem IsAtiyahBottForm.apply_self (hw : IsAtiyahBottForm P pol (-w)) (a : P.Variation) :
    w a a = 0 := by
  obtain ⟨w', hw', h⟩ := exists_atiyahBottForm P pol
  rw [hw.unique hw']
  exact h a

omit [IsTopologicalGroup G] in
/-- The two-form is antisymmetric. -/
theorem IsAtiyahBottForm.apply_swap (hw : IsAtiyahBottForm P pol (-w)) (a b : P.Variation) :
    w b a = -w a b := by
  have h := hw.apply_self (a + b)
  simp only [map_add, LinearMap.add_apply, hw.apply_self a, hw.apply_self b] at h
  linarith

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The derivative along a direction of a smooth family of variations is a variation. -/
theorem SurfaceBundle.exists_variation_hasDerivAt (A : P.Connection) {a : V → P.Variation}
    (ha : P.IsSmoothVariationFamily a) :
    ∃ d : V → V → P.Variation, ∀ v u (q : P.bundle.E) (x : TangentSpace P.IQ q),
      HasDerivAt (fun t : ℝ => @id E ((a (v + t • u)).1 q x)) (@id E ((d v u).1 q x)) 0 := by
  let γ : V → P.Connection := fun v =>
    ⟨(a v).1 +ᵥ A.1, AffineSubspace.vadd_mem_of_mem_direction (a v).2 A.2⟩
  have hγ : P.IsSmoothFamily γ := ContMDiff.add (G := E) ha (A.2.contMDiff.comp contMDiff_snd)
  obtain ⟨d, hd, -⟩ := SurfaceBundle.exists_hasVariation hγ
  refine ⟨fun v u => d v u, fun v u q x => ?_⟩
  have h := (hd v u q x).sub_const (@id E (A.1 q x))
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  show @id E ((a (v + t • u)).1 q x) =
    (@id E ((a (v + t • u)).1 q x) + @id E (A.1 q x)) - @id E (A.1 q x)
  rw [add_sub_cancel_right]

omit [IsTopologicalGroup G] in
/-- The two-form of the surface is differentiated along a line by the rule of Leibniz. -/
theorem hasDerivAt_surfaceForm (pol : LieGroup.invariantForms I G 2) {a b : ℝ → P.Variation}
    {a' b' : P.Variation}
    (ha : ∀ q (x : TangentSpace P.IQ q),
      HasDerivAt (fun t => @id E ((a t).1 q x)) (@id E (a'.1 q x)) 0)
    (hb : ∀ q (x : TangentSpace P.IQ q),
      HasDerivAt (fun t => @id E ((b t).1 q x)) (@id E (b'.1 q x)) 0)
    (x : P.surface.carrier) (e : Fin 2 → TangentSpace (𝓡 2) x) :
    HasDerivAt (fun t => surfaceForm pol (a t) (b t) x e)
      (surfaceForm pol a' (b 0) x e + surfaceForm pol (a 0) b' x e) 0 := by
  obtain ⟨q, rfl⟩ := P.bundle.surjective_proj x
  obtain ⟨u, hu⟩ := P.isSmooth.surjective_mfderiv_proj q (e 0)
  obtain ⟨v, hv⟩ := P.isSmooth.surjective_mfderiv_proj q (e 1)
  have he : e = ![mfderiv P.IQ (𝓡 2) P.bundle.proj q u, mfderiv P.IQ (𝓡 2) P.bundle.proj q v] := by
    funext i
    fin_cases i
    · exact hu.symm
    · exact hv.symm
  rw [he]
  simp only [surfaceForm_proj, bracketForm_apply]
  set B := invariantPairing pol
  have h1 := ((B.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (ha q u)).clm_apply (hb q v)).sub
    ((B.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (ha q v)).clm_apply (hb q u))
  refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · rfl
  · show B (a'.1 q u) ((b 0).1 q v) + B ((a 0).1 q u) (b'.1 q v) -
      (B (a'.1 q v) ((b 0).1 q u) + B ((a 0).1 q v) (b'.1 q u)) = _
    ring

omit [IsTopologicalGroup G] in
/-- The pullback of the two-form of a smooth family of pairs of variations along a smooth map of
an open subset of the plane is smooth in the parameter and the point. -/
theorem contDiffOn_pullback_surfaceForm (pol : LieGroup.invariantForms I G 2)
    {a b : V → P.Variation} (ha : P.IsSmoothVariationFamily a) (hb : P.IsSmoothVariationFamily b)
    {W : Set (Fin 2 → ℝ)} {f : (Fin 2 → ℝ) → P.surface.carrier} (hW : IsOpen W)
    (hf : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) (𝓡 2) ∞ f W) :
    ContDiffOn ℝ ∞ (fun z : V × (Fin 2 → ℝ) => Manifold.pullback 𝓘(ℝ, Fin 2 → ℝ) (𝓡 2) f
      (surfaceForm pol (a z.1) (b z.1)) z.2 fun j => Pi.single j (1 : ℝ)) (univ ×ˢ W) := by
  rintro ⟨v₀, x₀⟩ ⟨-, hx₀⟩
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨U, s, hU, hfx, hs, hsU⟩ := exists_sectionNear P (f x₀)
  set O := W ∩ f ⁻¹' U with hO
  have hOo : IsOpen O := hf.continuousOn.isOpen_inter_preimage hW hU
  have hsf : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) P.IQ ∞ (s ∘ f) O :=
    hs.comp (hf.mono inter_subset_left) fun x hx => hx.2
  have hT := hsf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hOo.uniqueMDiffOn
  have hc : ∀ {c : V → P.Variation}, P.IsSmoothVariationFamily c → ∀ j : Fin 2,
      ContDiffOn ℝ ∞ (fun z : V × (Fin 2 → ℝ) => @id E ((c z.1).1 (s (f z.2))
        (mfderivWithin 𝓘(ℝ, Fin 2 → ℝ) P.IQ (s ∘ f) O z.2 (Pi.single j (1 : ℝ)))))
        (univ ×ˢ O) := fun {c} hc j => by
    have hmk : ContMDiff 𝓘(ℝ, V × (Fin 2 → ℝ)) 𝓘(ℝ, Fin 2 → ℝ).tangent ∞
        (fun z : V × (Fin 2 → ℝ) =>
          (⟨z.2, Pi.single j (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ))) :=
      Manifold.contMDiff_tangentBundle_mk (I := 𝓘(ℝ, Fin 2 → ℝ)) (M := Fin 2 → ℝ)
        (fun _ _ ↦ rfl) contDiff_snd.contMDiff contMDiff_const
    exact contMDiffOn_iff_contDiffOn.1 (ContMDiff.comp_contMDiffOn hc
      (contDiff_fst.contMDiff.contMDiffOn.prodMk (hT.comp hmk.contMDiffOn fun z hz => hz.2)))
  set B := invariantPairing pol
  have hmain : ContDiffOn ℝ ∞ (fun z : V × (Fin 2 → ℝ) =>
      B (@id E ((a z.1).1 (s (f z.2))
          (mfderivWithin 𝓘(ℝ, Fin 2 → ℝ) P.IQ (s ∘ f) O z.2 (Pi.single 0 (1 : ℝ)))))
        (@id E ((b z.1).1 (s (f z.2))
          (mfderivWithin 𝓘(ℝ, Fin 2 → ℝ) P.IQ (s ∘ f) O z.2 (Pi.single 1 (1 : ℝ))))) -
      B (@id E ((a z.1).1 (s (f z.2))
          (mfderivWithin 𝓘(ℝ, Fin 2 → ℝ) P.IQ (s ∘ f) O z.2 (Pi.single 1 (1 : ℝ)))))
        (@id E ((b z.1).1 (s (f z.2))
          (mfderivWithin 𝓘(ℝ, Fin 2 → ℝ) P.IQ (s ∘ f) O z.2 (Pi.single 0 (1 : ℝ))))))
      (univ ×ˢ O) :=
    ((B.contDiff.comp_contDiffOn (hc ha 0)).clm_apply (hc hb 1)).sub
      ((B.contDiff.comp_contDiffOn (hc ha 1)).clm_apply (hc hb 0))
  have hmem : univ ×ˢ O ∈ 𝓝 (v₀, x₀) := (isOpen_univ.prod hOo).mem_nhds ⟨mem_univ _, hx₀, hfx⟩
  refine (hmain.contDiffAt hmem).congr_of_eventuallyEq ?_
  filter_upwards [hmem] with z hz
  obtain ⟨hz1, hz2⟩ := hz.2
  have hd : ∀ j, mfderivWithin 𝓘(ℝ, Fin 2 → ℝ) P.IQ (s ∘ f) O z.2 (Pi.single j (1 : ℝ)) =
      mfderiv (𝓡 2) P.IQ s (f z.2)
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 2) f z.2 (Pi.single j (1 : ℝ))) := fun j => by
    rw [mfderivWithin_of_mem_nhds (hOo.mem_nhds hz.2)]
    exact mfderiv_comp_apply_of_eq (g := s) (f := f) z.2
      ((hs.contMDiffAt (hU.mem_nhds hz2)).mdifferentiableAt (by simp))
      ((hf.contMDiffAt (hW.mem_nhds hz1)).mdifferentiableAt (by simp)) rfl _
  show surfaceForm pol (a z.1) (b z.1) (f z.2)
    (fun j => mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 2) f z.2 (Pi.single j (1 : ℝ))) = _
  rw [surfaceForm_eq_pullback pol (a z.1) (b z.1) hU hs hsU hz2, hd 0, hd 1]
  show bracketForm pol (a z.1) (b z.1) (s (f z.2)) (fun j => mfderiv (𝓡 2) P.IQ s (f z.2)
    (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 2) f z.2 (Pi.single j (1 : ℝ)))) = _
  exact (congrArg (bracketForm pol (a z.1) (b z.1) (s (f z.2)))
    (funext fun i => by fin_cases i <;> rfl)).trans
      (bracketForm_apply pol (a z.1) (b z.1) (s (f z.2)) _ _)

variable [FiniteDimensional ℝ V]

omit [IsTopologicalGroup G] in
/-- The integral over a chain of the two-form of a smooth family is smooth, and differentiated
by the rule of Leibniz. -/
theorem contDiff_chainIntegral_surfaceForm (pol : LieGroup.invariantForms I G 2)
    {a b : V → P.Variation} (ha : P.IsSmoothVariationFamily a) (hb : P.IsSmoothVariationFamily b)
    (c : Manifold.SmoothSimplex (𝓡 2) P.surface.carrier 2 →₀ ℤ) :
    ContDiff ℝ ∞ (fun v => Manifold.chainIntegral (𝓡 2) (surfaceForm pol (a v) (b v)) c) ∧
      ∀ v u (a' b' : P.Variation),
        (∀ q (x : TangentSpace P.IQ q),
          HasDerivAt (fun t : ℝ => @id E ((a (v + t • u)).1 q x)) (@id E (a'.1 q x)) 0) →
        (∀ q (x : TangentSpace P.IQ q),
          HasDerivAt (fun t : ℝ => @id E ((b (v + t • u)).1 q x)) (@id E (b'.1 q x)) 0) →
        HasDerivAt (fun t : ℝ =>
            Manifold.chainIntegral (𝓡 2) (surfaceForm pol (a (v + t • u)) (b (v + t • u))) c)
          (Manifold.chainIntegral (𝓡 2) (surfaceForm pol a' (b v) + surfaceForm pol (a v) b') c)
          0 := by
  induction c using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero]
    exact ⟨contDiff_const, fun _ _ _ _ _ _ => hasDerivAt_const _ _⟩
  | add c d hc hd =>
    simp only [map_add]
    exact ⟨hc.1.add hd.1, fun v u a' b' h h' => (hc.2 v u a' b' h h').add (hd.2 v u a' b' h h')⟩
  | single σ n =>
    simp only [Manifold.chainIntegral_single]
    obtain ⟨W, f, hW, hsub, hf, hσ⟩ := σ.exists_contMDiffOn_affine
    set K := Manifold.affineSimplex 2
    set g : V × (Fin 2 → ℝ) → ℝ := fun z => Manifold.pullback 𝓘(ℝ, Fin 2 → ℝ) (𝓡 2) f
      (surfaceForm pol (a z.1) (b z.1)) z.2 fun j => Pi.single j (1 : ℝ) with hg
    have hgs : ContDiffOn ℝ ∞ g (univ ×ˢ W) := contDiffOn_pullback_surfaceForm pol ha hb hW hf
    have hK := AffineSimplex.isCompact 2
    have hint : (fun v => σ.integral (𝓡 2) (surfaceForm pol (a v) (b v))) =
        fun v => ∫ x in K, (1 : ℝ) • g (v, x) := funext fun v => by
      refine setIntegral_congr_fun (AffineSimplex.isClosed 2).measurableSet
        fun x hx => ?_
      rw [one_smul]
      exact σ.integrand_eq _ hW hsub hf hσ hx
    have hsm : ContDiff ℝ ∞ fun v => σ.integral (𝓡 2) (surfaceForm pol (a v) (b v)) := by
      rw [hint]
      exact contDiffOn_univ.1 (ParametricSetIntegral.contDiffOn_setIntegral isOpen_univ
        hW.uniqueDiffOn hK hsub continuousOn_const hgs)
    refine ⟨contDiff_const.mul hsm, fun v u a' b' h h' => ?_⟩
    refine HasDerivAt.const_mul (n : ℝ) ?_
    have hF := ParametricSetIntegral.hasFDerivAt_setIntegral (μ := volume) (w := fun _ => (1 : ℝ))
      (isOpen_univ (X := V)) hW.uniqueDiffOn hK hsub continuousOn_const (hgs.of_le (by simp))
      (mem_univ v)
    have hv := ParametricSetIntegral.fderiv_setIntegral_apply (μ := volume)
      (w := fun _ => (1 : ℝ)) (isOpen_univ (X := V)) hW.uniqueDiffOn hK hsub continuousOn_const
      (hgs.of_le (by simp)) (mem_univ v) u
    rw [hF.fderiv] at hv
    have hline := hF.hasLineDerivAt u
    unfold HasLineDerivAt at hline
    rw [hv] at hline
    rw [show (fun t : ℝ => σ.integral (𝓡 2) (surfaceForm pol (a (v + t • u)) (b (v + t • u)))) =
      fun t : ℝ => ∫ x in K, (1 : ℝ) • g (v + t • u, x) from
        funext fun t => congrFun hint (v + t • u)]
    refine hline.congr_deriv ?_
    refine setIntegral_congr_fun (AffineSimplex.isClosed 2).measurableSet fun x hx => ?_
    rw [one_smul, σ.integrand_eq _ hW hsub hf hσ hx]
    have h1 : HasDerivAt (fun t : ℝ => g (v + t • u, x))
        (fderivWithin ℝ g (univ ×ˢ W) (v, x) (u, 0)) 0 := by
      have hl : HasDerivAt (fun t : ℝ => (v + t • u, x)) ((u, 0) : V × (Fin 2 → ℝ)) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v).prodMk
          (hasDerivAt_const (0 : ℝ) x)
      have hd : HasFDerivWithinAt g (fderivWithin ℝ g (univ ×ˢ W) (v, x)) (univ ×ˢ W) (v, x) :=
        ((hgs (v, x) ⟨mem_univ _, hsub hx⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
      exact hasDerivWithinAt_univ.1 (hd.comp_hasDerivWithinAt_of_eq (0 : ℝ)
        (hl.hasDerivWithinAt (s := univ)) (fun t _ => ⟨mem_univ _, hsub hx⟩) (by simp))
    have h2 := hasDerivAt_surfaceForm pol (a := fun t : ℝ => a (v + t • u))
      (b := fun t : ℝ => b (v + t • u)) h h' (f x)
      (fun j => mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 2) f x (Pi.single j (1 : ℝ)))
    simp only [zero_smul, add_zero] at h2
    exact h1.unique h2

omit [IsTopologicalGroup G] in
/-- The two-form is smooth on smooth families of variations. -/
theorem IsAtiyahBottForm.contDiff (hw : IsAtiyahBottForm P pol (-w)) {a b : V → P.Variation}
    (ha : P.IsSmoothVariationFamily a) (hb : P.IsSmoothVariationFamily b) :
    ContDiff ℝ ∞ fun v => w (a v) (b v) := by
  obtain ⟨y⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface P.surface.orientation
  simp only [fun v => hw.apply_eq (a v) (b v) y]
  exact contDiff_const.mul (contDiff_chainIntegral_surfaceForm pol ha hb y.chain).1

omit [IsTopologicalGroup G] in
/-- The derivative of the two-form on smooth families of variations. -/
theorem IsAtiyahBottForm.fderiv_apply (hw : IsAtiyahBottForm P pol (-w)) {a b : V → P.Variation}
    (ha : P.IsSmoothVariationFamily a) (hb : P.IsSmoothVariationFamily b) {v u : V}
    {a' b' : P.Variation}
    (ha' : ∀ q (x : TangentSpace P.IQ q),
      HasDerivAt (fun t : ℝ => @id E ((a (v + t • u)).1 q x)) (@id E (a'.1 q x)) 0)
    (hb' : ∀ q (x : TangentSpace P.IQ q),
      HasDerivAt (fun t : ℝ => @id E ((b (v + t • u)).1 q x)) (@id E (b'.1 q x)) 0) :
    fderiv ℝ (fun v => w (a v) (b v)) v u = w a' (b v) + w (a v) b' := by
  obtain ⟨y⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface P.surface.orientation
  have h1 : HasLineDerivAt ℝ (fun v => w (a v) (b v)) (w a' (b v) + w (a v) b') v u := by
    have h := ((contDiff_chainIntegral_surfaceForm pol ha hb y.chain).2 v u a' b' ha' hb').const_mul
      (2 : ℝ)
    rw [Manifold.chainIntegral_add (isSmoothForm_surfaceForm pol a' (b v))
      (isSmoothForm_surfaceForm pol (a v) b'), mul_add, ← hw.apply_eq, ← hw.apply_eq] at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    exact hw.apply_eq _ _ y
  exact ((((hw.contDiff ha hb).differentiable (by simp)) v).hasFDerivAt.hasLineDerivAt u).unique h1

omit [IsTopologicalGroup G] in
/-- **Closedness of the two-form.** -/
theorem IsAtiyahBottForm.cyclic_fderiv_eq_zero (hw : IsAtiyahBottForm P pol (-w))
    {γ : V → P.Connection} {d : V → V → P.Variation} (hγ : P.IsSmoothFamily γ)
    (hd : ∀ v u, P.HasVariation γ v u (d v u)) (v x y z : V) :
    fderiv ℝ (fun v' => w (d v' y) (d v' z)) v x + fderiv ℝ (fun v' => w (d v' z) (d v' x)) v y +
      fderiv ℝ (fun v' => w (d v' x) (d v' y)) v z = 0 := by
  obtain ⟨D, hD, hDs⟩ := SurfaceBundle.exists_hasVariation hγ
  have hdD : d = fun v u => D v u :=
    funext fun v => funext fun u => (hd v u).unique (hD v u)
  subst hdD
  choose e he using fun u : V => SurfaceBundle.exists_variation_hasDerivAt (γ v) (hDs u)
  have hsymm : ∀ s t : V, e t v s = e s v t := fun s t => by
    refine Subtype.ext (funext fun q => ContinuousLinearMap.ext fun p => ?_)
    set F : V → E := fun v' => @id E ((γ v').1 q p)
    have hF : ContDiff ℝ ∞ F := hγ.contDiff_apply ⟨q, p⟩
    have hval : ∀ v' r : V, @id E ((D v' r).1 q p) = fderiv ℝ F v' r := fun v' r =>
      (hD v' r q p).unique (((hF.differentiable (by simp)) v').hasFDerivAt.hasLineDerivAt r)
    have hsec : ∀ s t : V, @id E ((e t v s).1 q p) = fderiv ℝ (fderiv ℝ F) v s t := fun s t => by
      refine (he t v s q p).unique ?_
      simp only [hval]
      have h := ((((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) v).hasFDerivAt
        |>.clm_apply (hasFDerivAt_const t v)).hasLineDerivAt s
      simpa [HasLineDerivAt] using h
    have hsy : IsSymmSndFDerivAt ℝ F v :=
      hF.contDiffAt.isSymmSndFDerivAt (n := ∞) (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact ENat.LEInfty.out)
    exact (hsec s t).trans ((hsy s t).trans (hsec t s).symm)
  rw [hw.fderiv_apply (hDs y) (hDs z) (a' := e y v x) (b' := e z v x) (he y v x) (he z v x),
    hw.fderiv_apply (hDs z) (hDs x) (a' := e z v y) (b' := e x v y) (he z v y) (he x v y),
    hw.fderiv_apply (hDs x) (hDs y) (a' := e x v z) (b' := e y v z) (he x v z) (he y v z),
    hsymm x y, hsymm x z, hsymm y z, hw.apply_swap (e x v y) (D v z),
    hw.apply_swap (D v y) (e x v z),
    hw.apply_swap (e y v z) (D v x)]
  ring

end ChernSimons
