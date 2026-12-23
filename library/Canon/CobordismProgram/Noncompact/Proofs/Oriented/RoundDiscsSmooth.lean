import Canon.CobordismProgram.Noncompact.Proofs.Oriented.RoundDiscsConstruct

/-!
# The plane and the tilt of a smooth family of round discs are smooth

Although the frames of a family of round discs are only continuous, the projection to its planes
and the vector of its tilts are smooth.  The planes are the kernels of the derivatives along the
fibre of smooth equations of the discs at their centres, so near a parameter they have smooth
bases, with smooth times.

## Main results

* `CobordismProgram.Oriented.exists_isSmooth_discData`
-/

open CategoryTheory Simplicial Opposite Set Filter Bundle Canon Canon.Bordism HigherCat HigherBord
open CobordismLow
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Oriented

variable {N : ℕ}

/-- The Gram determinant of a pair. -/
def gramDet (b : Fin 2 → Fin N → ℝ) : ℝ :=
  (∑ i, b 0 i * b 0 i) * (∑ i, b 1 i * b 1 i) - (∑ i, b 0 i * b 1 i) ^ 2

/-- The projection to a plane in a basis of it. -/
def planeProj (b : Fin 2 → Fin N → ℝ) (r r' : Fin N) : ℝ :=
  ((∑ i, b 1 i * b 1 i) * (b 0 r * b 0 r') -
      (∑ i, b 0 i * b 1 i) * (b 0 r * b 1 r' + b 1 r * b 0 r') +
    (∑ i, b 0 i * b 0 i) * (b 1 r * b 1 r')) /
    gramDet b

/-- The vector of a plane whose products with a basis of it are given. -/
def planeVector (b : Fin 2 → Fin N → ℝ) (t : Fin 2 → ℝ) (r : Fin N) : ℝ :=
  (((∑ i, b 1 i * b 1 i) * t 0 - (∑ i, b 0 i * b 1 i) * t 1) * b 0 r +
    ((∑ i, b 0 i * b 0 i) * t 1 - (∑ i, b 0 i * b 1 i) * t 0) * b 1 r) /
    gramDet b

/-- An orthonormal pair has Gram determinant one. -/
theorem IsPair.gramDet_eq {u : Fin 2 → Fin N → ℝ} (hu : IsPair u) : gramDet u = 1 := by
  rw [gramDet, hu, hu, hu]
  simp

/-- Products of combinations of an orthonormal pair. -/
theorem IsPair.sum_combination {u : Fin 2 → Fin N → ℝ} (hu : IsPair u) (m m' : Fin 2 → ℝ) :
    ∑ r, (m 0 • u 0 + m 1 • u 1) r * (m' 0 • u 0 + m' 1 • u 1) r =
      m 0 * m' 0 + m 1 * m' 1 := by
  have h : ∀ r, (m 0 • u 0 + m 1 • u 1) r * (m' 0 • u 0 + m' 1 • u 1) r =
      m 0 * m' 0 * (u 0 r * u 0 r) + (m 0 * m' 1 + m 1 * m' 0) * (u 0 r * u 1 r) +
        m 1 * m' 1 * (u 1 r * u 1 r) := fun r ↦ by
    simp
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, hu _ _]
  simp

/-- The projection read in any basis of the plane. -/
theorem IsPair.planeProj_eq {u b : Fin 2 → Fin N → ℝ} (hu : IsPair u) {m : Fin 2 → Fin 2 → ℝ}
    (hb : ∀ j, b j = m j 0 • u 0 + m j 1 • u 1) (hm : gramDet b ≠ 0) :
    planeProj b = fun r r' ↦ ∑ j, u j r * u j r' := by
  have hd : ∀ i j, ∑ r, b i r * b j r = m i 0 * m j 0 + m i 1 * m j 1 := fun i j ↦ by
    rw [hb, hb]
    exact hu.sum_combination _ _
  simp only [gramDet, hd] at hm
  funext r r'
  simp only [planeProj, gramDet, hd]
  rw [div_eq_iff hm, hb, hb]
  simp [Fin.sum_univ_two]
  ring

/-- The vector read in any basis of the plane. -/
theorem IsPair.planeVector_eq {u b : Fin 2 → Fin N → ℝ} (hu : IsPair u) {m : Fin 2 → Fin 2 → ℝ}
    (hb : ∀ j, b j = m j 0 • u 0 + m j 1 • u 1) (hm : gramDet b ≠ 0) (c : Fin 2 → ℝ) :
    planeVector b (fun j ↦ c 0 * m j 0 + c 1 * m j 1) = fun r ↦ ∑ j, c j * u j r := by
  have hd : ∀ i j, ∑ r, b i r * b j r = m i 0 * m j 0 + m i 1 * m j 1 := fun i j ↦ by
    rw [hb, hb]
    exact hu.sum_combination _ _
  simp only [gramDet, hd] at hm
  funext r
  simp only [planeVector, gramDet, hd]
  rw [div_eq_iff hm, hb, hb]
  simp [Fin.sum_univ_two]
  ring

/-- Near a point where a map is injective on the kernel of the derivative along the fibre, the
kernels have smooth frames which it carries to the standard basis. -/
theorem exists_contDiffAt_kernel_frame {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {c l : ℕ} {f : F × (Fin l → ℝ) → Fin c → ℝ}
    {W : Set (F × (Fin l → ℝ))} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) {v₀ : Fin l → ℝ}
    (h₀ : (0, v₀) ∈ W) (pr : F →L[ℝ] Fin 2 → ℝ)
    (hinj : ∀ e, fibreDeriv f (0, v₀) e = 0 → pr e = 0 → e = 0)
    (hc : c + 2 = Module.finrank ℝ F) :
    ∃ sol : (Fin l → ℝ) → Fin 2 → F, ContDiffAt ℝ ∞ sol v₀ ∧
      ∀ᶠ v in 𝓝 v₀, ∀ j, fibreDeriv f (0, v) (sol v j) = 0 ∧ pr (sol v j) = Pi.single j 1 := by
  have hfd : ∀ v, (0, v) ∈ W → fibreDeriv f (0, v) =
      (fderiv ℝ f (0, v)).comp (ContinuousLinearMap.inl ℝ F (Fin l → ℝ)) := fun v hv ↦
    (HasFDerivAt.comp (g := f) (0 : F)
      ((hf.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hv)).hasFDerivAt
      (hasFDerivAt_prodMk_left (0 : F) v)).fderiv
  let L : (Fin l → ℝ) → F →L[ℝ] (Fin c → ℝ) × (Fin 2 → ℝ) := fun v ↦
    (ContinuousLinearMap.inl ℝ (Fin c → ℝ) (Fin 2 → ℝ)).comp
        ((fderiv ℝ f (0, v)).comp (ContinuousLinearMap.inl ℝ F (Fin l → ℝ))) +
      (ContinuousLinearMap.inr ℝ (Fin c → ℝ) (Fin 2 → ℝ)).comp pr
  have hLv : ∀ v, (0, v) ∈ W → ∀ e, L v e = (fibreDeriv f (0, v) e, pr e) := fun v hv e ↦ by
    rw [hfd v hv]
    simp [L]
  have hA : ContDiffAt ℝ ∞ (fun v ↦ fderiv ℝ f ((0 : F), v)) v₀ :=
    ((hf.fderiv_of_isOpen hW (m := ∞) (by simp)).contDiffAt (hW.mem_nhds h₀)).comp v₀
      (contDiffAt_const.prodMk contDiffAt_id)
  have hL : ContDiffAt ℝ ∞ L v₀ :=
    (contDiffAt_const.clm_comp (hA.clm_comp contDiffAt_const)).add contDiffAt_const
  have hker : LinearMap.ker (L v₀).toLinearMap = ⊥ :=
    eq_bot_iff.2 fun e (he : L v₀ e = 0) ↦ by
      rw [hLv v₀ h₀, Prod.mk_eq_zero] at he
      exact hinj e he.1 he.2
  let e₀ : F ≃L[ℝ] (Fin c → ℝ) × (Fin 2 → ℝ) :=
    (LinearEquiv.ofInjectiveOfFinrankEq (L v₀).toLinearMap (LinearMap.ker_eq_bot.1 hker) (by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, hc])
      ).toContinuousLinearEquiv
  have he₀ : (e₀ : F →L[ℝ] _) = L v₀ := rfl
  have hi : ∀ᶠ v in 𝓝 v₀, (L v).IsInvertible :=
    hL.continuousAt.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e₀, he₀⟩)
  refine ⟨fun v j ↦ (L v).inverse (0, Pi.single j 1), contDiffAt_pi.2 fun j ↦
    (((he₀ ▸ contDiffAt_map_inverse e₀ :
      ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (L v₀))).comp v₀ hL).clm_apply contDiffAt_const,
    ?_⟩
  filter_upwards [hi, (hW.preimage (Continuous.prodMk_right (0 : F))).mem_nhds h₀] with v hv hvW j
  have h := hv.self_apply_inverse ((0 : Fin c → ℝ), (Pi.single j 1 : Fin 2 → ℝ))
  rw [hLv v hvW, Prod.mk.injEq] at h
  exact h

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {l : ℕ} {k : Fin 2 → ℕ} {p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k l}

/-- **The planes and tilts of round discs are smooth**: in enough coordinates the projections and
the vectors of the tilts are smooth, whatever frames present them. -/
theorem exists_isSmooth_discData (p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k l) :
    ∃ r, ∀ N, r ≤ N → ∀ (β : ExtSimplex l → OrthonormalFrameB 2 E)
      (V : ExtSimplex l → Fin 2 → Fin N → ℝ) (C : ExtSimplex l → Fin 2 → ℝ),
      (∀ s, IsPair (V s)) → (∀ s, IsDiscData p s (β s) (extendPair (V s)) (C s)) →
      ExtSimplex.IsSmooth (fun s ↦ fun r r' : Fin N ↦ ∑ j, V s j r * V s j r') ∧
        ExtSimplex.IsSmooth (fun s ↦ fun r : Fin N ↦ ∑ j, C s j * V s j r) := by
  obtain ⟨r₀, hr₀⟩ := p.forget.exists_isSmoothFamilyOn_comp (l := l)
  refine ⟨r₀, fun N hN β V C hV hp ↦ ?_⟩
  set γ : (Fin l → ℝ) → ExtSimplex l := fun v ↦ (ExtSimplex.chart l).symm v
  set S : Set (((Fin N → ℝ) × (Fin 2 → ℝ)) × (Fin l → ℝ)) :=
    {x | paramIncl N (x.1, γ x.2) ∈ p.forget.toFamily.total}
  have hS : IsSmoothFamilyOn 2 S univ := hr₀ N hN γ ExtSimplex.contDiff_chart_symm
  suffices h : ContDiff ℝ ∞ (fun v ↦ ((fun r r' : Fin N ↦ ∑ j, V (γ v) j r * V (γ v) j r',
      fun r : Fin N ↦ ∑ j, C (γ v) j * V (γ v) j r) :
        (Fin N → Fin N → ℝ) × (Fin N → ℝ))) by
    have hchart : ∀ s : ExtSimplex l, γ (fun i ↦ s.1 i.succ) = s :=
      (ExtSimplex.chart l).symm_apply_apply
    have hsucc : ContDiff ℝ ∞ fun x : Fin (l + 1) → ℝ ↦ fun i : Fin l ↦ x i.succ :=
      contDiff_pi.2 fun i ↦ contDiff_apply ℝ ℝ i.succ
    exact ⟨⟨_, h.fst.comp hsucc, fun s ↦ by simp only [Function.comp_apply, hchart]⟩,
      ⟨_, h.snd.comp hsucc, fun s ↦ by simp only [Function.comp_apply, hchart]⟩⟩
  refine contDiff_iff_contDiffAt.2 fun v₀ ↦ ?_
  have hmemS : ∀ v (w : Fin 2 → ℝ), w 0 ^ 2 + w 1 ^ 2 < 4 →
      (discParam (V (γ v)) (C (γ v)) w, v) ∈ S := fun v w hw ↦ by
    show paramIncl N (discParam (V (γ v)) (C (γ v)) w, γ v) ∈ p.forget.toFamily.total
    rw [paramIncl_eq, inclLinear_discParam]
    exact (hp (γ v)).mem_total hw
  have hzero : ∀ v, discParam (V (γ v)) (C (γ v)) 0 = 0 := fun v ↦ by
    refine Prod.ext (by simp [discParam]) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;>
      simp [discParam]
  have h0S : ((0 : (Fin N → ℝ) × (Fin 2 → ℝ)), v₀) ∈ S :=
    hzero v₀ ▸ hmemS v₀ 0 (by norm_num)
  obtain ⟨c, f, W, hW, hxW, hc, hf, hsurj, hfW⟩ := hS _ h0S trivial
  -- the tangent plane at the centre
  have hker : ∀ v, ((0 : (Fin N → ℝ) × (Fin 2 → ℝ)), v) ∈ W →
      LinearMap.ker (fibreDeriv f (0, v)).toLinearMap =
        LinearMap.range (discDeriv (V (γ v)) (C (γ v)) 0).toLinearMap := fun v hv ↦ by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rintro _ ⟨a, rfl⟩
      have hd : HasFDerivAt (fun w ↦ f (discParam (V (γ v)) (C (γ v)) w, v))
          ((fibreDeriv f (0, v)).comp (discDeriv (V (γ v)) (C (γ v)) 0)) 0 := by
        refine HasFDerivAt.comp (g := fun e ↦ f (e, v)) _ ?_ (hasFDerivAt_discParam _ _ 0)
        rw [hzero]
        exact (isSmoothAlongFibres_of_contDiffOn hW hf).hasFDerivAt hv
      have hev : (fun w ↦ f (discParam (V (γ v)) (C (γ v)) w, v)) =ᶠ[𝓝 0] fun _ ↦ 0 := by
        have hc : Continuous fun w : Fin 2 → ℝ ↦ (discParam (V (γ v)) (C (γ v)) w, v) :=
          (continuous_iff_continuousAt.2 fun w ↦
            (hasFDerivAt_discParam _ _ w).continuousAt).prodMk continuous_const
        filter_upwards [(hW.preimage hc).mem_nhds (x := 0) (by simpa [hzero] using hv),
          (isOpen_lt (f := fun w : Fin 2 → ℝ ↦ w 0 ^ 2 + w 1 ^ 2) (g := fun _ ↦ (4 : ℝ))
            (by fun_prop) continuous_const).mem_nhds (x := 0) (by norm_num)] with w hwW hw
        exact (hfW _ hwW).1 (hmemS v w hw)
      exact DFunLike.congr_fun (hd.unique ((hasFDerivAt_const 0 0).congr_of_eventuallyEq hev)) a
    · have h := LinearMap.finrank_range_add_finrank_ker (fibreDeriv f (0, v)).toLinearMap
      rw [LinearMap.range_eq_top.2 (hsurj _ hv), finrank_top, Module.finrank_fin_fun] at h
      rw [LinearMap.finrank_range_of_inj (injective_discDeriv (hV _) _ _),
        Module.finrank_fin_fun]
      omega
  -- the frames of the kernels which project to the one at the parameter
  let F := (Fin N → ℝ) × (Fin 2 → ℝ)
  let a₀ : Fin 2 → Fin N → ℝ := V (γ v₀)
  let pr : F →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi fun j ↦
    (∑ r, a₀ j r • (ContinuousLinearMap.proj r : (Fin N → ℝ) →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.fst ℝ _ _)
  have hpr : ∀ (e : F) j, pr e j = ∑ r, a₀ j r * e.1 r := fun e j ↦ by
    simp [pr, sum_apply]
    rfl
  obtain ⟨sol, hsol, hsolv⟩ := exists_contDiffAt_kernel_frame hW hf hxW pr (fun e h1 h2 ↦ by
      obtain ⟨a, rfl⟩ := (hker v₀ hxW).le h1
      have h3 : a = 0 := funext fun j ↦ by
        have h := congrFun h2 j
        rw [hpr, ContinuousLinearMap.coe_coe, discDeriv_apply] at h
        have hs := (hV (γ v₀)).sum_combination (Pi.single j 1) a
        rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;> simp [a₀] at h hs ⊢ <;> linarith
      simp [h3]) (by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at hc ⊢
      omega)
  let b : (Fin l → ℝ) → Fin 2 → Fin N → ℝ := fun v j ↦ (sol v j).1
  have hb : ContDiffAt ℝ ∞ b v₀ := contDiffAt_pi.2 fun j ↦ (contDiffAt_pi.1 hsol j).fst
  have ht : ContDiffAt ℝ ∞ (fun v ↦ fun j ↦ (sol v j).2 0) v₀ := contDiffAt_pi.2 fun j ↦
    contDiffAt_pi.1 (contDiffAt_pi.1 hsol j).snd 0
  have hbv : ∀ᶠ v in 𝓝 v₀, ∃ m : Fin 2 → Fin 2 → ℝ,
      (∀ j, b v j = m j 0 • V (γ v) 0 + m j 1 • V (γ v) 1) ∧
      (fun j ↦ (sol v j).2 0) = fun j ↦ C (γ v) 0 * m j 0 + C (γ v) 1 * m j 1 := by
    filter_upwards [hsolv, (hW.preimage (Continuous.prodMk_right (0 : F))).mem_nhds hxW]
      with v hv hvW
    choose m hm using fun j ↦ (hker v hvW).le (hv j).1
    exact ⟨m, fun j ↦ (congrArg Prod.fst (hm j)).symm,
      funext fun j ↦ (congrArg (fun e ↦ e.2 0) (hm j)).symm⟩
  have hdet : gramDet (b v₀) ≠ 0 := by
    obtain ⟨m, hm, -⟩ := hbv.self_of_nhds
    have hmj : ∀ j, b v₀ j = a₀ j := fun j ↦ by
      have h : pr (sol v₀ j) = Pi.single j 1 := (hsolv.self_of_nhds j).2
      have hi : ∀ i, m j i = (Pi.single j 1 : Fin 2 → ℝ) i := fun i ↦ by
        rw [← congrFun h i]
        show _ = pr (sol v₀ j) i
        rw [hpr, show (sol v₀ j).1 = b v₀ j from rfl, hm j]
        have hs := (hV (γ v₀)).sum_combination (Pi.single i 1) (m j)
        rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> simp [a₀] at hs ⊢ <;> linarith
      rw [hm j, hi, hi]
      rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;> simp [a₀]
    rw [funext hmj, (hV (γ v₀)).gramDet_eq]
    exact one_ne_zero
  have hbc : ∀ i r, ContDiffAt ℝ ∞ (fun v ↦ b v i r) v₀ := fun i r ↦
    contDiffAt_pi.1 (contDiffAt_pi.1 hb i) r
  have hdot : ∀ i j, ContDiffAt ℝ ∞ (fun v ↦ ∑ r, b v i r * b v j r) v₀ := fun i j ↦
    ContDiffAt.sum fun r _ ↦ (hbc i r).mul (hbc j r)
  have hg : ContDiffAt ℝ ∞ (fun v ↦ gramDet (b v)) v₀ :=
    ((hdot 0 0).mul (hdot 1 1)).sub ((hdot 0 1).pow 2)
  refine ContDiffAt.congr_of_eventuallyEq
    (f := fun v ↦ (planeProj (b v), planeVector (b v) fun j ↦ (sol v j).2 0)) ?_ ?_
  · refine ContDiffAt.prodMk (contDiffAt_pi.2 fun r ↦ contDiffAt_pi.2 fun r' ↦ ?_)
      (contDiffAt_pi.2 fun r ↦ ?_)
    · exact ((((hdot 1 1).mul ((hbc 0 r).mul (hbc 0 r'))).sub ((hdot 0 1).mul
        (((hbc 0 r).mul (hbc 1 r')).add ((hbc 1 r).mul (hbc 0 r'))))).add
          ((hdot 0 0).mul ((hbc 1 r).mul (hbc 1 r')))).div hg hdet
    · have htc := contDiffAt_pi.1 ht
      exact (((((hdot 1 1).mul (htc 0)).sub ((hdot 0 1).mul (htc 1))).mul (hbc 0 r)).add
        ((((hdot 0 0).mul (htc 1)).sub ((hdot 0 1).mul (htc 0))).mul (hbc 1 r))).div hg hdet
  · filter_upwards [hbv, hg.continuousAt.eventually_ne hdet] with v ⟨m, hm, htime⟩ hne
    rw [htime, (hV (γ v)).planeProj_eq hm hne, (hV (γ v)).planeVector_eq hm hne]

end CobordismProgram.Oriented

end
