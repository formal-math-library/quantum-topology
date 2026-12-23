import Canon.Bridge.Proofs.Hyperbolic.GeneralizedSurgery
import Canon.Hyperbolic.HolonomyGroup
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Parametrization

/-!
# The analytic parametrisation by complex lengths in terms of developing pairs

For a horoball truncation of the orbit space of a complete structure with orientation-preserving
group, the deformed structures are parametrised analytically by the complex lengths of the
meridians, their coefficients form a chart at `(∞, …, ∞)`, every structure near the complete one
has the holonomy of one of them up to conjugation, and at primitive coefficients the holonomy
group is the group of the filling.

## Main results

* `Hyperbolic.exists_parametrisation_of_truncation`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups OnePoint

namespace Hyperbolic

open DevelopingPair Canon.DeformedEnd Canon.CoefficientMap

variable {X : Type*} [TopologicalSpace X]

/-- The isometry of the first model corresponding to a Poincaré extension is the Möbius
transformation of its matrix. -/
theorem isometryGroupEquiv_symm_eq_moebius
    {f : Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3} {A : SL(2, ℂ)}
    (hf : ∀ q, f q = A • q) : isometryGroupEquiv.symm f = moebius A := by
  rw [MulEquiv.symm_apply_eq, isometryGroupEquiv_moebius]
  exact IsometryEquiv.ext fun q => by
    rw [hf, Canon.UpperHalfSpace3.toIsometryEquiv_apply]

/-- The holonomy of a changed pair, carried back. -/
theorem isometryGroupEquiv_ofOther_hol (S : CompleteStructure X)
    (D : Canon.HyperbolicDevelopingPair (otherGroup S.Γ)) (γ : S.Γ) :
    isometryGroupEquiv ((ofOther S D).hol γ) = D.holonomy (otherGroupEquiv S.Γ γ) :=
  isometryGroupEquiv.apply_symm_apply _

/-- Holonomies of changed pairs are conjugate exactly when those of the pairs are. -/
theorem isHolonomyConj_ofOther_iff (S : CompleteStructure X)
    (D D' : Canon.HyperbolicDevelopingPair (otherGroup S.Γ)) :
    IsHolonomyConj (ofOther S D).hol (ofOther S D').hol ↔
      ∃ C : SL(2, ℂ), ∀ δ q, D'.holonomy δ (C • q) = C • D.holonomy δ q := by
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨A, fun δ q => ?_⟩
    obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
    have h := congrArg isometryGroupEquiv (hA γ)
    rw [map_mul, map_mul, map_inv, isometryGroupEquiv_moebius,
      isometryGroupEquiv_ofOther_hol, isometryGroupEquiv_ofOther_hol] at h
    rw [h, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, ← map_inv,
      Canon.UpperHalfSpace3.toIsometryEquiv_apply, Canon.UpperHalfSpace3.toIsometryEquiv_apply,
      inv_smul_smul]
  · rintro ⟨C, hC⟩
    refine ⟨C, fun γ => isometryGroupEquiv.injective (IsometryEquiv.ext fun q => ?_)⟩
    rw [map_mul, map_mul, map_inv, isometryGroupEquiv_moebius,
      isometryGroupEquiv_ofOther_hol, isometryGroupEquiv_ofOther_hol, IsometryEquiv.mul_apply,
      IsometryEquiv.mul_apply]
    rw [← map_inv, Canon.UpperHalfSpace3.toIsometryEquiv_apply,
      Canon.UpperHalfSpace3.toIsometryEquiv_apply, ← hC, smul_inv_smul]

/-- If finitely many developed points are close to the points themselves, the transported
holonomy is close to the inclusion at finitely many given points; so the structures with this
property form a neighbourhood of the complete one. -/
theorem exists_nhds_dist_hol_lt (S : CompleteStructure X)
    (s : Finset (otherGroup S.Γ × Canon.UpperHalfSpace3)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W ∈ 𝓝 S.developingPair, ∀ P ∈ W, ∀ x ∈ s,
      dist (isometryGroupEquiv (P.hol ((otherGroupEquiv S.Γ).symm x.1)) x.2) (x.1.1 x.2) < δ := by
  classical
  set K : Finset UpperHalfSpace := s.image (fun x => UpperHalfSpace.toOther.symm x.2) ∪
    s.image (fun x => UpperHalfSpace.toOther.symm (x.1.1 x.2)) with hK
  refine ⟨{P | ∀ p ∈ K, dist (P.dev p) p < δ / 2}, ?_, fun P hP x hx => ?_⟩
  · have he : {P : DevelopingPair S.universalCovering.homeomorph |
        ∀ p ∈ K, dist (P.dev p) p < δ / 2} =
        ⋂ p ∈ K, (fun P : DevelopingPair S.universalCovering.homeomorph =>
          P.devMap p) ⁻¹' ball p (δ / 2) := by
      ext P
      simp [Metric.mem_ball, devMap]
    rw [he]
    refine (Filter.biInter_finset_mem K).2 fun p _ => ?_
    exact ((continuous_eval_const p).comp continuous_induced_dom).continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (mem_ball_self (half_pos hδ)))
  · obtain ⟨γ, hγ⟩ := (otherGroupEquiv S.Γ).surjective x.1
    obtain ⟨p, hp⟩ := UpperHalfSpace.toOther.surjective x.2
    rw [← hγ, ← hp, MulEquiv.symm_apply_apply, isometryGroupEquiv_apply,
      show (otherGroupEquiv S.Γ γ).1 (UpperHalfSpace.toOther p) = UpperHalfSpace.toOther (γ.1 p)
        from otherGroupEquiv_smul γ p, IsometryEquiv.dist_eq]
    have h₁ : dist (P.dev p) p < δ / 2 := hP p (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨x, hx, by rw [← hp, IsometryEquiv.symm_apply_apply]⟩))
    have h₂ : dist (P.dev (γ • p)) (γ • p) < δ / 2 := hP _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨x, hx, by
        rw [← hp, ← hγ]
        exact (congrArg _ (otherGroupEquiv_smul γ p)).trans
          (UpperHalfSpace.toOther.symm_apply_apply _)⟩))
    rw [P.dev_apply] at h₂
    calc dist (P.hol γ p) (γ.1 p)
        ≤ dist (P.hol γ p) (P.hol γ (P.dev p)) + dist (P.hol γ (P.dev p)) (γ.1 p) :=
          dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := by
          refine add_lt_add ?_ h₂
          rwa [IsometryEquiv.dist_eq, dist_comm]
      _ = δ := add_halves δ

/-- A filling with the coefficients of a developed structure has a complete structure with the
holonomy group of that structure. -/
theorem exists_hasHolonomyGroup_of_isUniformizingGroup (S : CompleteStructure X)
    (D : Canon.HyperbolicDevelopingPair (otherGroup S.Γ)) {Y : Type*} [TopologicalSpace Y]
    (hY : Canon.IsUniformizingGroup D.holonomy.range Y) {Z : Type*} [TopologicalSpace Z]
    (e : Z ≃ₜ Y) : ∃ S' : CompleteStructure Z, (ofOther S D).HasHolonomyGroup S'.Γ := by
  obtain ⟨S', hS'⟩ := CompleteStructure.exists_otherGroup_eq (hY.congr e.symm)
  refine ⟨S', show (ofOther S D).hol.range = S'.Γ from Subgroup.ext fun f => ?_⟩
  constructor
  · rintro ⟨γ, rfl⟩
    have hmem : D.holonomy (otherGroupEquiv S.Γ γ) ∈ otherGroup S'.Γ := hS' ▸ ⟨_, rfl⟩
    obtain ⟨f, hf, hfe⟩ := hmem
    rwa [ofOther_hol, ← hfe, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  · intro hf
    have hmem : isometryGroupEquiv f ∈ D.holonomy.range := hS' ▸ ⟨f, hf, rfl⟩
    obtain ⟨δ, hδ⟩ := hmem
    refine ⟨(otherGroupEquiv S.Γ).symm δ, ?_⟩
    rw [ofOther_hol, MulEquiv.apply_symm_apply, hδ, MulEquiv.symm_apply_apply]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Type} [TopologicalSpace M]

/-- The analytic parametrisation of the deformed structures of a truncation by the complex lengths
of the meridians and by the surgery coefficients. -/
theorem exists_parametrisation_of_truncation (S : CompleteStructure X) {g : ι → SL(2, ℂ)}
    {h : ι → ℝ} {a b : ι → ℂ}
    {j : M → MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3}
    {e : ι → Canon.Torus → M} (H : Canon.IsHoroballTruncationBy (otherGroup S.Γ) g h a b j e)
    (m l : ι → S.Γ) (hm : ∀ i, otherGroupEquiv S.Γ (m i) = H.translation i 0 1)
    (hl : ∀ i, otherGroupEquiv S.Γ (l i) = H.translation i 1 0)
    (hΓ : ∀ δ : otherGroup S.Γ, ∃ B : SL(2, ℂ), Canon.UpperHalfSpace3.toIsometryEquiv B = δ.1) :
    ∃ (U : Set (ι → ℂ))
      (ρ : (ι → ℂ) → DevelopingPair S.universalCovering.homeomorph)
      (v : (ι → ℂ) → ι → ℂ) (d : (ι → ℂ) → ι → ℝ × ℝ)
      (D : (ι → ℂ) → ι → OnePoint (ℝ × ℝ))
      (σ : (ι → OnePoint (ℝ × ℝ)) → DevelopingPair S.universalCovering.homeomorph),
      (IsOpen U ∧ 0 ∈ U ∧ (∀ u ∈ U, ∀ i, Function.update u i (-u i) ∈ U) ∧
        ρ 0 = S.developingPair ∧ ContinuousOn ρ U ∧
        (∀ u ∈ U, HolonomyAnalyticAt ℂ (fun u' => (ρ u').hol) u) ∧
        (∀ u ∈ U, ∀ i, ∃ (g : SL(2, ℂ)) (L : ℝ × ℝ →ₗ[ℝ] ℂ),
          (ρ u).IsComplexLength (m i) (l i) g L ∧ L (1, 0) = u i ∧ L (0, 1) = v u i) ∧
        AnalyticOnNhd ℂ v U ∧ v 0 = 0 ∧
        (∀ u ∈ U, ∀ i, v (Function.update u i (-u i)) i = -v u i) ∧
        (∃ W ∈ 𝓝 S.developingPair, ∀ P ∈ W, ∃ u ∈ U, IsHolonomyConj P.hol (ρ u).hol) ∧
        ∀ u ∈ U, ∀ u' ∈ U, IsHolonomyConj (ρ u).hol (ρ u').hol ↔ ∀ i, u' i = u i ∨ u' i = -u i) ∧
      ((∀ u ∈ U, ∀ i, (ρ u).HasDehnSurgeryCoefficient (m i) (l i) (D u i)) ∧
        (∀ u ∈ U, ∀ i, u i = 0 → D u i = ∞) ∧
        ∀ u ∈ U, ∀ i, u i ≠ 0 → D u i = ((d u i : ℝ × ℝ) : OnePoint (ℝ × ℝ)) ∧
          (d u i).1 * u i + (d u i).2 * v u i = 2 * Real.pi * Complex.I ∧
          (∀ p q : ℝ, p * u i + q * v u i = 2 * Real.pi * Complex.I → (p, q) = d u i) ∧
          AnalyticAt ℝ (fun u' => d u' i) u) ∧
      IsEmbedding (fun u : U => D u) ∧
        D '' U ∈ 𝓝 (fun _ : ι => (∞ : OnePoint (ℝ × ℝ))) ∧
        (∀ u ∈ U, σ (D u) = ρ u) ∧ ContinuousOn σ (D '' U) ∧
        (∀ x : ι → ℝ × ℝ, (fun i => ((x i : ℝ × ℝ) : OnePoint (ℝ × ℝ))) ∈ D '' U →
          HolonomyAnalyticAt ℝ
            (fun y : ι → ℝ × ℝ => (σ fun i => ((y i : ℝ × ℝ) : OnePoint (ℝ × ℝ))).hol) x) ∧
        ∀ u ∈ U, ∀ d' : ι → Canon.PrimitiveSurgeryCoefficient, (∀ i, D u i = (d' i).toReal) →
          ∀ (N : Type) [TopologicalSpace N],
            Canon.IsDehnFillingWithPrimitiveCoefficients e d' N →
            ∀ (Z : Type*) [TopologicalSpace Z] (_ : Z ≃ₜ Canon.manifoldInterior 3 N),
              ∃ S' : CompleteStructure Z, (ρ u).HasHolonomyGroup S'.Γ := by
  obtain ⟨φ₀, hφ₀⟩ := H.exists_interior_homeomorph
  have hD := H.isCuspData (h' := fun i => h i / ‖b i‖)
    fun i => (mul_div_cancel₀ _ (norm_ne_zero_iff.2 (H.meridian_ne_zero i))).ge
  choose B hB using hΓ
  obtain ⟨K, ρ₀, U₀, ε₁, F, k, T, -, -, hε₁, -, -, hρ, htr, hF, hhol, hT, hKan, -, hsym, hrig⟩ :=
    hD.exists_deformedStructures H.isUniformizingGroup
      (Canon.CoreCover.actsLinearly_complex (Γ := otherGroup S.Γ) fun δ => ⟨B δ, (hB δ).symm⟩)
  obtain ⟨ε₀, hε₀, hchart⟩ := exists_coefficientChart (τ := fun i u => T u i)
    (fun i => hT i 0 (mem_ball_self hε₁))
    (fun i => hF.modulus_im_ne_zero 0 (mem_ball_self hε₁) i)
  set ε := min (min ε₁ ε₀) 1
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₀) one_pos
  have hεε₁ : ball (0 : ι → ℂ) ε ⊆ ball 0 ε₁ :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨hTim, hemb, gi, hgi, hgc, hga⟩ :=
    hchart ε hε ((min_le_left _ _).trans (min_le_right _ _))
  have hF' := hF.mono isOpen_ball (mem_ball_self hε) hεε₁
  have hdev : ∀ (u : ι → ℂ) p, UpperHalfSpace.toOther ((ofOther S (F u)).dev p) =
      (F u).developingMap (UpperHalfSpace.toOther p) := fun u p => by
    rw [ofOther_dev, IsometryEquiv.apply_symm_apply]
  have hol : ∀ u ∈ ball (0 : ι → ℂ) ε, ∀ (δ : otherGroup S.Γ) q,
      (F u).holonomy δ q = (K (traceParameter u) δ * B δ) • q := fun u hu δ q => by
    rw [(hhol u (hεε₁ hu)).2, hρ _ (hhol u (hεε₁ hu)).1, mul_smul,
      show δ • q = B δ • q from by
        rw [← Canon.UpperHalfSpace3.toIsometryEquiv_apply, hB]
        rfl]
  have hAan : ∀ δ p q, AnalyticOnNhd ℂ
      (fun u => (K (traceParameter u) δ * B δ) p q) (ball 0 ε) := fun δ p q u hu => by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hKan δ p 0 u (hεε₁ hu)).fun_mul analyticAt_const).fun_add
      ((hKan δ p 1 u (hεε₁ hu)).fun_mul analyticAt_const)
  have hmoe : ∀ u ∈ ball (0 : ι → ℂ) ε, ∀ γ : S.Γ, (ofOther S (F u)).hol γ =
      moebius (K (traceParameter u) (otherGroupEquiv S.Γ γ) * B (otherGroupEquiv S.Γ γ)) :=
    fun u hu γ => by
      rw [ofOther_hol]
      exact isometryGroupEquiv_symm_eq_moebius (hol u hu _)
  have hflip : ∀ u ∈ ball (0 : ι → ℂ) ε, ∀ u', (∀ i, u' i = u i ∨ u' i = -u i) →
      u' ∈ ball (0 : ι → ℂ) ε := fun u hu u' huu' => by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hε] at hu ⊢
    intro i
    rcases huu' i with e | e <;> simpa [e] using hu i
  have hupd : ∀ (u : ι → ℂ) i j, Function.update u i (-u i) j = u j ∨
      Function.update u i (-u i) j = -u j := fun u i j => by
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  have hgmem : MapsTo gi ((fun u i => coefficient (T u i) (u i)) '' ball 0 ε) (ball 0 ε) := by
    rintro _ ⟨u, hu, rfl⟩
    rwa [hgi u hu]
  have himage : (fun u i => coefficient (T u i) (u i)) '' ball 0 ε =
      range fun u : ball (0 : ι → ℂ) ε => fun i => coefficient (T u i) (u.1 i) :=
    image_eq_range _ _
  refine ⟨ball 0 ε, fun u => ofOther S (F u), fun u i => u i * T u i,
    fun u i => realCoords (T u i) (2 * Real.pi * Complex.I / u i),
    fun u i => coefficient (T u i) (u i), fun x => ofOther S (F (gi x)),
    ⟨isOpen_ball, mem_ball_self hε, fun u hu i => hflip u hu _ (hupd u i),
      ofOther_eq_developingPair S hF.developingMap_zero, continuousOn_ofOther S hF'.continuousOn,
      fun u hu γ => ⟨_, fun p q => hAan (otherGroupEquiv S.Γ γ) p q u hu,
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hu) fun u' hu' => hmoe u' hu' γ⟩,
      fun u hu i => ⟨_, _, isComplexLength_of_isDeformationFamily (P := ofOther S (F u))
        hD hF' hu (hdev _) (hm i) (hl i), by simp [endLength_apply], by simp [endLength_apply]⟩,
      AnalyticOnNhd.pi fun i u hu =>
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt u).fun_mul
          (hT i u (hεε₁ hu)), funext fun i => by simp, ?_, ?_, fun u hu u' hu' => ⟨?_, ?_⟩⟩,
    ⟨fun u hu i => hasDehnSurgeryCoefficient_of_isDeformationFamily (P := ofOther S (F u))
        hD hF' hu (hdev _) (hm i) (hl i) (coefficient_eq_iff_exists (hTim u hu i).2),
      fun u _ i hui => show coefficient _ _ = _ by rw [hui, coefficient_zero],
      fun u hu i hui => ⟨coefficient_of_ne_zero _ hui,
        (realCoords_eq_iff (hTim u hu i).2 hui _ _).2 rfl,
        fun p q hpq => (realCoords_eq_iff (hTim u hu i).2 hui p q).1 hpq,
        analyticAt_realCoords (τ := fun i u => T u i) i
          (hTim u hu i).1.restrictScalars (hTim u hu i).2 hui⟩⟩,
    hemb.isEmbedding, ?_, fun u hu => ?_, ?_, fun x hx γ => ?_, ?_⟩
  · intro u hu i
    have hTe := (hsym u (hεε₁ hu) _ (hupd u i)).2.2
    show Function.update u i (-u i) i * T (Function.update u i (-u i)) i = -(u i * T u i)
    rw [hTe]
    simp
  · obtain ⟨s, hs⟩ := hrig
    obtain ⟨η, hη, hηs⟩ := hs _ (image_traceParameter_mem_nhds (ball_mem_nhds 0 hε))
    obtain ⟨W, hW, hWs⟩ := exists_nhds_dist_hol_lt S s hη
    refine ⟨W, hW, fun P hP => ?_⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, -, C, hC⟩ := hηs
      ((isometryGroupEquiv.toMonoidHom.comp P.hol).comp (otherGroupEquiv S.Γ).symm.toMonoidHom)
      (hWs P hP)
    refine ⟨u, hu, C⁻¹, fun γ => isometryGroupEquiv.injective (IsometryEquiv.ext fun q => ?_)⟩
    have hCq := hC (otherGroupEquiv S.Γ γ) q
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] at hCq
    rw [isometryGroupEquiv_ofOther_hol]
    simp only [map_mul, map_inv, isometryGroupEquiv_moebius, IsometryEquiv.mul_apply, inv_inv]
    rw [← map_inv, Canon.UpperHalfSpace3.toIsometryEquiv_apply,
      Canon.UpperHalfSpace3.toIsometryEquiv_apply, hCq, inv_smul_smul,
      (hhol u (hεε₁ hu)).2]
  · intro hconj i
    obtain ⟨C, hC⟩ := (isHolonomyConj_ofOther_iff S (F u) (F u')).1 hconj
    have hone := fun {w : ι → ℂ} (hw : w ∈ ball 0 ε) => (norm_le_pi_norm w i).trans_lt
      ((mem_ball_zero_iff.1 hw).trans_le (min_le_right _ _))
    have hact : ∀ w ∈ ball (0 : ι → ℂ) ε, ∀ p, (F w).holonomy (H.translation i 0 1) p =
        (K (traceParameter w) (H.translation i 0 1) *
          (H.meridianFrame i * Canon.UpperHalfSpace3.translationMatrix 1 *
            (H.meridianFrame i)⁻¹)) • p := fun w hw p => by
      rw [(hhol w (hεε₁ hw)).2, hρ _ (hhol w (hεε₁ hw)).1, mul_smul, mul_smul, mul_smul,
        ← hD.meridian_smul, smul_inv_smul]
    have hconj' : ∀ p, (F u').holonomy (H.translation i 0 1) (C • p) =
        C • (F u).holonomy (H.translation i 0 1) p := fun p => hC (H.translation i 0 1) p
    exact eq_or_eq_neg_of_conj_of_trace (C := C)
      (fun p => by rw [← hact u' hu', ← hact u hu]; exact hconj' p)
      (htr _ (hhol u (hεε₁ hu)).1 i) (htr _ (hhol u' (hεε₁ hu')).1 i) (hone hu) (hone hu')
  · intro huu'
    refine (isHolonomyConj_ofOther_iff S _ _).2 ⟨1, fun δ q => ?_⟩
    rw [(hsym u (hεε₁ hu) u' huu').2.1, one_smul, one_smul]
  · rw [himage]
    exact hemb.isOpen_range.mem_nhds ⟨⟨0, mem_ball_self hε⟩, funext fun i => coefficient_zero _⟩
  · show ofOther S (F (gi _)) = _
    rw [hgi u hu]
  · exact (continuousOn_ofOther S hF'.continuousOn).comp hgc hgmem
  · refine ⟨fun y : ι → ℝ × ℝ => K (traceParameter (gi fun i => (y i : OnePoint (ℝ × ℝ))))
        (otherGroupEquiv S.Γ γ) * B (otherGroupEquiv S.Γ γ), fun p q => ?_, ?_⟩
    · exact ((hAan (otherGroupEquiv S.Γ γ) p q _ (hgmem hx)).restrictScalars (𝕜 := ℝ)).comp
        (f := fun y : ι → ℝ × ℝ => gi fun i => (y i : OnePoint (ℝ × ℝ))) (hga x hx)
    · have hopen : IsOpen ((fun u i => coefficient (T u i) (u i)) '' ball 0 ε) :=
        himage ▸ hemb.isOpen_range
      have hcoe : Continuous fun (y : ι → ℝ × ℝ) i => ((y i : ℝ × ℝ) : OnePoint (ℝ × ℝ)) :=
        continuous_pi fun i => OnePoint.continuous_coe.comp (continuous_apply i)
      exact Filter.eventually_of_mem ((hopen.preimage hcoe).mem_nhds hx)
        fun y hy => hmoe _ (hgmem hy) γ
  · intro u hu d' hd' N _ hN Z _ eZ
    obtain ⟨hdev', hnone, hsome⟩ := hF'.isDevelopedEnds_of_toReal hu hd'
    exact exists_hasHolonomyGroup_of_isUniformizingGroup S (F u)
      (hdev'.isUniformizingGroup_filling H φ₀ hφ₀ hnone hsome hN) eZ

end Hyperbolic

end
