/-
Paths of framings of immersed surfaces at all heights, and transfers along their tangent planes.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SurfaceFrames
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.Surfaces
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.TangentTransfer

/-!
# Paths of framings

Two families of framings of one immersed surface, indexed by the height, are the ends of a
continuous family of linear maps injective on the tangent planes and the line: the first family
moves to its height zero, a homotopy of framings leads to the second one at height zero, and this
one moves to all heights. A family of linear maps of the ambient space that is injective on the
tangent planes is undone on them by a continuous family.

## Main results

* `FusionFieldTheory.exists_surfaceTransfer`: the family undoing linear maps.
* `FusionFieldTheory.exists_framingPath`: the path.
-/

open Bundle Module Set
open HigherBord (euclid)
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {r : ℕ} {e : S → (Fin r → ℝ) × (Fin 2 → ℝ)}

/-- The differential in the Euclidean space depends continuously on the tangent vector. -/
theorem continuous_euclidDeriv (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e) :
    Continuous fun ξ : TangentBundle (𝓡 2) S => euclidDeriv e ξ.1 ξ.2 :=
  (euclid r 2).continuous.comp ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph
    𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ))).continuous).comp (he.continuous_tangentMap (by simp)))

/-- **A family of linear maps injective on the tangent planes is undone on them** by a continuous
family. -/
theorem exists_surfaceTransfer (o : Manifold.Orientation (𝓡 2) S)
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x))
    {T : Type} [TopologicalSpace T] {R : ℕ}
    {L : T → (Fin r → ℝ) × (Fin 2 → ℝ) →L[ℝ] (Fin R → ℝ) × (Fin 2 → ℝ)} (hL : Continuous L)
    (hinj : ∀ s x (u : EuclideanSpace ℝ (Fin 2)),
      L s (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x u) = 0 → u = 0) :
    ∃ P : T × S → (Fin R → ℝ) × (Fin 2 → ℝ) →L[ℝ] (Fin r → ℝ) × (Fin 2 → ℝ), Continuous P ∧
      ∀ s x (u : EuclideanSpace ℝ (Fin 2)),
        P (s, x) (L s (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x u)) =
          mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x u := by
  let a := (euclid r 2).toContinuousLinearMap
  let a' := (euclid r 2).symm.toContinuousLinearMap
  let b := (euclid R 2).toContinuousLinearMap
  obtain ⟨P, hP, hPL⟩ := exists_transfer o (D := euclidDeriv e)
    (fun x => (euclid r 2).injective.comp (hd x)) (continuous_euclidDeriv he)
    (Λ := fun s => b.comp ((L s).comp a'))
    (continuous_const.clm_comp (hL.clm_comp continuous_const)) fun s x u h => by
      have h' : L s (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x u) = 0 :=
        (congrArg (L s) ((euclid r 2).symm_apply_apply _)).symm.trans
          ((euclid R 2).map_eq_zero_iff.1 h)
      rw [hinj s x u h']
      exact map_zero _
  refine ⟨fun z => a'.comp ((P z).comp b),
    continuous_const.clm_comp (hP.clm_comp continuous_const), fun s x u => ?_⟩
  change (euclid r 2).symm (P (s, x) (b (L s
    (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x u)))) = _
  refine (congrArg (euclid r 2).symm ?_).trans ((euclid r 2).symm_apply_apply _)
  refine Eq.trans (congrArg (P (s, x)) (congrArg b (congrArg (L s) ?_))) (hPL s x u)
  exact ((euclid r 2).symm_apply_apply _).symm

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 3 E} [T2Space S] [CompactSpace S]
  {o : Manifold.Orientation (𝓡 2) S}

/-- **Two families of framings, indexed by the height, are the ends of a path** of families of
framings indexed by the height. -/
theorem exists_framingPath
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x))
    {g₀ g₁ : S × ℝ → X} {A₀ : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g₀ q)}
    {A₁ : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g₁ q)}
    (hA₀ : Continuous fun z : (S × ℝ) × (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g₀ z.1) (A₀ z.1 z.2))
    (hA₁ : Continuous fun z : (S × ℝ) × (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g₁ z.1) (A₁ z.1 z.2))
    (h₀ : ∀ c, IsFraming φ o e (fun x => g₀ (x, c)) fun x => A₀ (x, c))
    (h₁ : ∀ c, IsFraming φ o e (fun x => g₁ (x, c)) fun x => A₁ (x, c)) :
    ∃ (g : ℝ × S × ℝ → X) (A : ∀ z, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g z)),
      Continuous g ∧
      Continuous (fun w : (ℝ × S × ℝ) × (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g w.1) (A w.1 w.2)) ∧
      (∀ t c, IsFraming φ o e (fun x => g (t, x, c)) fun x => A (t, x, c)) ∧
      ∀ x τ (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
        (⟨g (0, x, τ), A (0, x, τ) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x u, c)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
          ⟨g₀ (x, τ), A₀ (x, τ) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x u, c)⟩ ∧
        (⟨g (1, x, τ), A (1, x, τ) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x u, c)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
          ⟨g₁ (x, τ), A₁ (x, τ) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x u, c)⟩ := by
  obtain ⟨gm, Am, -, hAm, hfm, hend⟩ := (h₀ 0).exists_homotopy hφ o he hd (h₁ 0)
  let P : S → (Fin r → ℝ) × (Fin 2 → ℝ) →L[ℝ] (Fin r → ℝ) × (Fin 2 → ℝ) := fun x =>
    (euclid r 2).symm.toContinuousLinearMap.comp
      ((LinearMap.range (euclidDeriv e x)).starProjection.comp (euclid r 2).toContinuousLinearMap)
  have hPc : Continuous P := continuous_const.clm_comp
    ((continuous_starProjection_range o (fun x => (euclid r 2).injective.comp (hd x))
      (continuous_euclidDeriv he)).clm_comp continuous_const)
  have hP : ∀ x v, ∃ u : EuclideanSpace ℝ (Fin 2),
      P x v = mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x u := fun x v => by
    obtain ⟨u, hu⟩ := Submodule.starProjection_apply_mem (LinearMap.range (euclidDeriv e x))
      (euclid r 2 v)
    exact ⟨u, (congrArg (euclid r 2).symm hu).symm.trans ((euclid r 2).symm_apply_apply _)⟩
  have hPd : ∀ x (u : EuclideanSpace ℝ (Fin 2)),
      P x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x u) =
        mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x u := fun x u =>
    (congrArg (euclid r 2).symm (Submodule.starProjection_eq_self_iff.2
      (LinearMap.mem_range_self (euclidDeriv e x) u))).trans ((euclid r 2).symm_apply_apply _)
  let F₀ : ℝ × S × ℝ → Σ y : X, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E y := fun z =>
    ⟨_, A₀ (z.2.1, (1 - 3 * z.1) * z.2.2)⟩
  let Fm : ℝ × S × ℝ → Σ y : X, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E y := fun z =>
    ⟨_, Am (3 * z.1 - 1) z.2.1⟩
  let F₁ : ℝ × S × ℝ → Σ y : X, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E y := fun z =>
    ⟨_, A₁ (z.2.1, (3 * z.1 - 2) * z.2.2)⟩
  let fam : ℝ × S × ℝ → Σ y : X, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E y := fun z =>
    if z.1 ≤ 1 / 3 then F₀ z else if z.1 ≤ 2 / 3 then Fm z else F₁ z
  let T : (Σ y : X, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E y) → S →
      ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E :=
    fun F x v => ⟨F.1, F.2 (P x v.1, v.2)⟩
  have hT : ∀ F x (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      T F x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x u, c) =
        ⟨F.1, F.2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x u, c)⟩ :=
    fun F x u c => congrArg (fun v => TotalSpace.mk' _ F.1 (F.2 (v, c))) (hPd x u)
  have hPv : Continuous fun w : (ℝ × S × ℝ) × (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
      ((P w.1.2.1 w.2.1, w.2.2) : ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) :=
    ((hPc.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))).clm_apply
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)
  have hcont : Continuous fun w : (ℝ × S × ℝ) × (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
      T (fam w.1) w.1.2.1 w.2 := by
    have hc₀ : Continuous fun w : (ℝ × S × ℝ) × (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
        T (F₀ w.1) w.1.2.1 w.2 := 
      hA₀.comp (Continuous.prodMk (f := fun w : (ℝ × S × ℝ) ×
        (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) => (w.1.2.1, (1 - 3 * w.1.1) * w.1.2.2)) (by fun_prop)
        hPv)
    have hcm : Continuous fun w : (ℝ × S × ℝ) × (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
        T (Fm w.1) w.1.2.1 w.2 :=
      hAm.comp (Continuous.prodMk (f := fun w : (ℝ × S × ℝ) ×
        (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) => (3 * w.1.1 - 1, w.1.2.1)) (by fun_prop) hPv)
    have hc₁ : Continuous fun w : (ℝ × S × ℝ) × (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
        T (F₁ w.1) w.1.2.1 w.2 := 
      hA₁.comp (Continuous.prodMk (f := fun w : (ℝ × S × ℝ) ×
        (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) => (w.1.2.1, (3 * w.1.1 - 2) * w.1.2.2)) (by fun_prop)
        hPv)
    have hΦ : (fun w : (ℝ × S × ℝ) × (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
        T (fam w.1) w.1.2.1 w.2) = fun w => if w.1.1 ≤ 1 / 3 then T (F₀ w.1) w.1.2.1 w.2 else
          if w.1.1 ≤ 2 / 3 then T (Fm w.1) w.1.2.1 w.2 else T (F₁ w.1) w.1.2.1 w.2 := by
      funext w
      simp only [fam]
      split_ifs <;> rfl
    have ht : Continuous fun w : (ℝ × S × ℝ) × (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) => w.1.1 :=
      continuous_fst.comp continuous_fst
    rw [hΦ]
    refine Continuous.if_le hc₀ (Continuous.if_le hcm hc₁ ht continuous_const ?_) ht
      continuous_const ?_
    · intro w hw
      obtain ⟨u, hu⟩ := hP w.1.2.1 w.2.1
      have h1 : 3 * w.1.1 - 1 = 1 := by linarith
      have h2 : (3 * w.1.1 - 2) * w.1.2.2 = 0 := by
        rw [hw]
        ring
      simp only [T, Fm, F₁, hu]
      exact (congrArg (fun t => TotalSpace.mk' _ (gm t w.1.2.1) (Am t w.1.2.1 (_, w.2.2)))
        h1).trans ((hend _ u _).2.trans (congrArg
          (fun t => TotalSpace.mk' _ (g₁ (w.1.2.1, t)) (A₁ (w.1.2.1, t) (_, w.2.2))) h2.symm))
    · intro w hw
      obtain ⟨u, hu⟩ := hP w.1.2.1 w.2.1
      have h1 : 3 * w.1.1 - 1 = 0 := by linarith
      have h2 : (1 - 3 * w.1.1) * w.1.2.2 = 0 := by
        rw [hw]
        ring
      rw [if_pos (by linarith)]
      simp only [T, Fm, F₀, hu]
      exact (congrArg (fun t => TotalSpace.mk' _ (g₀ (w.1.2.1, t)) (A₀ (w.1.2.1, t) (_, w.2.2)))
        h2).trans ((hend _ u _).1.symm.trans (congrArg
          (fun t => TotalSpace.mk' _ (gm t w.1.2.1) (Am t w.1.2.1 (_, w.2.2))) h1.symm))
  refine ⟨fun z => (fam z).1,
    fun z => (fam z).2.comp ((P z.2.1).toLinearMap.prodMap LinearMap.id),
    (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 3)) E).comp
      (hcont.comp (continuous_id.prodMk (continuous_const (y := 0)))), hcont, ?_, ?_⟩
  · intro t c
    have hc : Continuous fun w : S × (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
        T (fam (t, w.1, c)) w.1 w.2 :=
      hcont.comp ((continuous_const.prodMk (continuous_fst.prodMk continuous_const)).prodMk
        continuous_snd)
    refine ⟨(FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 3)) E).comp
      (hc.comp (continuous_id.prodMk (continuous_const (y := 0)))), hc, fun x b hb => ?_⟩
    obtain ⟨y, hy⟩ : ∃ y : PositiveFrame φ, ∀ i, T (fam (t, x, c)) x (![
        (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x
          (b (Fin.cast finrank_euclideanSpace_fin.symm 0)), 0),
        (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x
          (b (Fin.cast finrank_euclideanSpace_fin.symm 1)), 0),
        (0, 1)] i) = ⟨y.proj, y.vec i⟩ := by
      have hv : ∀ F i, T F x (![
          (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x
            (b (Fin.cast finrank_euclideanSpace_fin.symm 0)), 0),
          (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x
            (b (Fin.cast finrank_euclideanSpace_fin.symm 1)), 0),
          (0, 1)] i) = ⟨F.1, F.2 (![
          (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x
            (b (Fin.cast finrank_euclideanSpace_fin.symm 0)), 0),
          (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x
            (b (Fin.cast finrank_euclideanSpace_fin.symm 1)), 0),
          (0, 1)] i)⟩ := fun F i => by
        fin_cases i
        · exact hT F x _ 0
        · exact hT F x _ 0
        · exact congrArg (fun v => TotalSpace.mk' _ F.1 (F.2 (v, (1 : ℝ)))) (map_zero (P x))
      have hfam : ∀ F, F = F₀ (t, x, c) ∨ F = Fm (t, x, c) ∨ F = F₁ (t, x, c) →
          ∃ y : PositiveFrame φ, ∀ i, T F x (![
            (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x
              (b (Fin.cast finrank_euclideanSpace_fin.symm 0)), 0),
            (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x
              (b (Fin.cast finrank_euclideanSpace_fin.symm 1)), 0),
            (0, 1)] i) = ⟨y.proj, y.vec i⟩ := by
        rintro F (rfl | rfl | rfl) <;> simp only [hv]
        exacts [(h₀ _).2.2 x b hb, (hfm _).2.2 x b hb, (h₁ _).2.2 x b hb]
      refine hfam _ ?_
      simp only [fam]
      split_ifs <;> simp
    exact ⟨y, hy⟩
  · intro x τ u c
    have e₀ : fam (0, x, τ) = ⟨_, A₀ (x, τ)⟩ :=
      (if_pos (by norm_num)).trans (congrArg (fun q : S × ℝ => (⟨_, A₀ q⟩ :
        Σ y : X, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E y)) (Prod.ext rfl (by norm_num)))
    have e₁ : fam (1, x, τ) = ⟨_, A₁ (x, τ)⟩ :=
      ((if_neg (by norm_num)).trans (if_neg (by norm_num))).trans
        (congrArg (fun q : S × ℝ => (⟨_, A₁ q⟩ :
          Σ y : X, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E y)) (Prod.ext rfl (by norm_num)))
    exact ⟨(congrArg (fun F => T F x (_, c)) e₀).trans (hT _ x u c),
      (congrArg (fun F => T F x (_, c)) e₁).trans (hT _ x u c)⟩

end FusionFieldTheory
