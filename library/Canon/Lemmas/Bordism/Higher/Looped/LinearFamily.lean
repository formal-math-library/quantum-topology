import Canon.Lemmas.Bordism.Higher.Calculus
import Canon.Lemmas.Bordism.Higher.LocalEquation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Images of submanifolds under families of injective linear maps

A smooth family of injective linear maps of finite-dimensional spaces has a smooth family of
linear left inverses. So the image of a submanifold of `Z × S` under the map
`(z, s) ↦ (L s z, s)` is a submanifold of the same dimension, and submersivity of a linear map on
it can be read off on the source.

## Main results

* `HigherBord.exists_contDiff_leftInverse`: the left inverses.
* `HigherBord.IsSubmersiveOnAt.image_family`: the image.
-/

open scoped ContDiff

namespace HigherBord

variable {Z Z' S : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] [FiniteDimensional ℝ Z']
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- A smooth family of injective linear maps has a smooth family of left inverses. -/
theorem exists_contDiff_leftInverse (L : S → Z →L[ℝ] Z') (hL : ContDiff ℝ ∞ L)
    (hinj : ∀ s, Function.Injective (L s)) :
    ∃ R : S → Z' →L[ℝ] Z, ContDiff ℝ ∞ R ∧ ∀ s z, R s (L s z) = z := by
  classical
  let b := Module.finBasis ℝ Z
  let b' := Module.finBasis ℝ Z'
  let M : S → Matrix (Fin (Module.finrank ℝ Z')) (Fin (Module.finrank ℝ Z)) ℝ :=
    fun s => LinearMap.toMatrix b b' (L s : Z →ₗ[ℝ] Z')
  have hM : ∀ i j, ContDiff ℝ ∞ fun s => M s i j := fun i j => by
    have h : (fun s => M s i j) =
        fun s => LinearMap.toContinuousLinearMap (b'.coord i) (L s (b j)) := by
      funext s
      simp [M, LinearMap.toMatrix_apply]
    rw [h]
    exact (LinearMap.toContinuousLinearMap (b'.coord i)).contDiff.comp
      (hL.clm_apply contDiff_const)
  let G : S → Matrix (Fin (Module.finrank ℝ Z)) (Fin (Module.finrank ℝ Z)) ℝ :=
    fun s => (M s).transpose * M s
  have hG : ∀ i j, ContDiff ℝ ∞ fun s => G s i j := fun i j => by
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiff.sum fun a _ => (hM a i).mul (hM a j)
  have hdet : ∀ s, (G s).det ≠ 0 := by
    intro s h
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have h1 : Matrix.mulVec (M s) v = 0 := by
      have := congrArg (fun w => dotProduct v w) hv
      simp only [G, ← Matrix.mulVec_mulVec, dotProduct_zero] at this
      rw [Matrix.dotProduct_mulVec v (M s).transpose, Matrix.vecMul_transpose] at this
      exact dotProduct_self_eq_zero.1 this
    refine hv0 ?_
    have h2 : L s (b.equivFun.symm v) = 0 := by
      refine b'.equivFun.injective ?_
      rw [map_zero, ← h1]
      funext i
      have := LinearMap.toMatrix_mulVec_repr b b' (L s : Z →ₗ[ℝ] Z') (b.equivFun.symm v)
      simp only [Module.Basis.equivFun_symm_apply, Module.Basis.repr_sum_self] at this
      simp only [Module.Basis.equivFun_apply, Module.Basis.equivFun_symm_apply]
      exact (congrFun this i).symm
    have h3 : b.equivFun.symm v = 0 := hinj s (h2.trans (map_zero _).symm)
    exact b.equivFun.symm.injective (h3.trans (map_zero _).symm)
  have hGdet : ∀ (f : S → Matrix (Fin (Module.finrank ℝ Z)) (Fin (Module.finrank ℝ Z)) ℝ),
      (∀ i j, ContDiff ℝ ∞ fun s => f s i j) → ContDiff ℝ ∞ fun s => (f s).det := fun f hf => by
    simp only [Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hf _ _)
  have hadj : ∀ i j, ContDiff ℝ ∞ fun s => (G s).adjugate i j := fun i j => by
    simp only [Matrix.adjugate_apply]
    refine hGdet _ fun a c => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact contDiff_const
    · exact hG a c
  let N : S → Matrix (Fin (Module.finrank ℝ Z)) (Fin (Module.finrank ℝ Z')) ℝ :=
    fun s => ((G s).det)⁻¹ • ((G s).adjugate * (M s).transpose)
  have hN : ∀ i j, ContDiff ℝ ∞ fun s => N s i j := fun i j => by
    simp only [N, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
    exact ((hGdet G hG).inv hdet).mul (ContDiff.sum fun a _ => (hadj i a).mul (hM j a))
  have hNM : ∀ s, N s * M s = 1 := fun s => by
    simp only [N, Matrix.smul_mul, Matrix.mul_assoc]
    rw [show (M s).transpose * M s = G s from rfl, Matrix.adjugate_mul, smul_smul,
      inv_mul_cancel₀ (hdet s), one_smul]
  let E : Fin (Module.finrank ℝ Z) → Fin (Module.finrank ℝ Z') → (Z' →L[ℝ] Z) := fun i j =>
    (LinearMap.toContinuousLinearMap (b'.coord j)).smulRight (b i)
  refine ⟨fun s => ∑ i, ∑ j, N s i j • E i j,
    ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hN i j).smul contDiff_const, fun s z => ?_⟩
  have hz : ∀ i, (∑ j, N s i j * b'.repr (L s z) j) = b.repr z i := fun i => by
    have h1 := LinearMap.toMatrix_mulVec_repr b b' (L s : Z →ₗ[ℝ] Z') z
    have h2 := congrFun (congrArg (Matrix.mulVec (N s)) h1) i
    rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec] at h2
    exact h2.symm
  refine Eq.trans ?_ (b.sum_repr z)
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hz i, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => by
    simp [E, smul_smul]

variable [FiniteDimensional ℝ S]

/-- The image of a set on which a linear map is submersive, under the map `(z, s) ↦ (L s z, s)`
of a smooth family of injective linear maps: a linear map `p'` is submersive on it onto `T'` as
soon as it maps the images of the vectors over `T` into `T'` and every vector of `T'` is its value
on the images of the vectors over some vector of `T`. -/
theorem IsSubmersiveOnAt.image_family {d : ℕ} {M : Set (Z × S)} {x : Z × S}
    {V : Type*} [AddCommGroup V] [Module ℝ V] {p : Z × S →ₗ[ℝ] V} {T : Submodule ℝ V}
    (L : S → Z →L[ℝ] Z') (hL : ContDiff ℝ ∞ L) (hinj : ∀ s, Function.Injective (L s))
    (h : IsSubmersiveOnAt d M p T x)
    {V' : Type*} [AddCommGroup V'] [Module ℝ V'] {p' : Z' × S →ₗ[ℝ] V'} {T' : Submodule ℝ V'}
    (hT' : ∀ w' ∈ T', ∃ w ∈ T, ∀ e, p e = w →
      p' (fderiv ℝ (fun y : Z × S => (L y.2 y.1, y.2)) x e) = w')
    (hmaps' : ∀ e, p e ∈ T → p' (fderiv ℝ (fun y : Z × S => (L y.2 y.1, y.2)) x e) ∈ T') :
    IsSubmersiveOnAt d ((fun y : Z × S => (L y.2 y.1, y.2)) '' M) p' T' (L x.2 x.1, x.2) := by
  obtain ⟨hxM, c, F, hc, hFx, hmaps, hT⟩ := h
  obtain ⟨hF, hs, U, hU, hxU, hMU⟩ := id hFx
  obtain ⟨R, hR, hRL⟩ := exists_contDiff_leftInverse L hL hinj
  obtain ⟨z₀, s₀⟩ := x
  set c₂ := Module.finrank ℝ (Z' ⧸ (L s₀ : Z →ₗ[ℝ] Z').range) with hc₂
  let Q₀ : Z' →ₗ[ℝ] Fin c₂ → ℝ :=
    (Module.finBasis ℝ _).equivFun.toLinearMap ∘ₗ (L s₀ : Z →ₗ[ℝ] Z').range.mkQ
  let Q := LinearMap.toContinuousLinearMap Q₀
  have hQ0 : ∀ w, Q w = 0 → ∃ z, L s₀ z = w := fun w hw => by
    have h1 : (L s₀ : Z →ₗ[ℝ] Z').range.mkQ w = 0 :=
      (Module.finBasis ℝ _).equivFun.injective (hw.trans (map_zero _).symm)
    exact LinearMap.mem_range.1 ((Submodule.Quotient.mk_eq_zero _).1 h1)
  have hQL : ∀ z, Q (L s₀ z) = 0 := fun z => by
    have h1 : (L s₀ : Z →ₗ[ℝ] Z').range.mkQ (L s₀ z) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨z, rfl⟩
    exact (congrArg (Module.finBasis ℝ _).equivFun h1).trans (map_zero _)
  have hrank : Module.finrank ℝ (Z' ⧸ (L s₀ : Z →ₗ[ℝ] Z').range) + Module.finrank ℝ Z =
      Module.finrank ℝ Z' := by
    have h1 := LinearMap.finrank_range_of_inj (f := (L s₀ : Z →ₗ[ℝ] Z')) (hinj s₀)
    have h2 := (L s₀ : Z →ₗ[ℝ] Z').range.finrank_quotient_add_finrank
    omega
  let A : (Fin c → ℝ) × (Fin c₂ → ℝ) →L[ℝ] (Fin (c + c₂) → ℝ) :=
    ContinuousLinearMap.pi (Fin.addCases
      (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _))
      (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)))
  have hAl : ∀ q i, A q (Fin.castAdd c₂ i) = q.1 i := fun q i => by simp [A]
  have hAr : ∀ q i, A q (Fin.natAdd c i) = q.2 i := fun q i => by simp [A]
  have hA : ∀ q, A q = 0 ↔ q.1 = 0 ∧ q.2 = 0 := fun q =>
    ⟨fun h => ⟨funext fun i => (hAl q i).symm.trans (congrFun h _),
      funext fun i => (hAr q i).symm.trans (congrFun h _)⟩,
    fun h => by rw [show q = 0 from Prod.ext h.1 h.2, map_zero]⟩
  let Λ : Z × S → Z' × S := fun y => (L y.2 y.1, y.2)
  have hΛ : ContDiff ℝ ∞ Λ := ((hL.comp contDiff_snd).clm_apply contDiff_fst).prodMk contDiff_snd
  let G : Z' × S → Fin (c + c₂) → ℝ := fun y =>
    A (F (R y.2 y.1, y.2), Q (y.1 - L y.2 (R y.2 y.1)))
  have hRy : ContDiff ℝ ∞ fun y : Z' × S => R y.2 y.1 :=
    (hR.comp contDiff_snd).clm_apply contDiff_fst
  have hG : ContDiff ℝ ∞ G :=
    A.contDiff.comp ((hF.comp (hRy.prodMk contDiff_snd)).prodMk
      (Q.contDiff.comp (contDiff_fst.sub ((hL.comp contDiff_snd).clm_apply hRy))))
  have hGΛ : G ∘ Λ = fun y => A (F y, 0) := by
    funext y
    simp [G, Λ, hRL]
  have hd : ∀ e, fderiv ℝ G (Λ (z₀, s₀)) (fderiv ℝ Λ (z₀, s₀) e) =
      A (fderiv ℝ F (z₀, s₀) e, 0) := fun e => by
    have h1 := fderiv_comp (𝕜 := ℝ) (z₀, s₀) (hG.differentiable (by simp) _)
      (hΛ.differentiable (by simp) _)
    have h2 : HasFDerivAt (fun y => A (F y, (0 : Fin c₂ → ℝ)))
        (A.comp ((fderiv ℝ F (z₀, s₀)).prod 0)) (z₀, s₀) :=
      A.hasFDerivAt.comp (z₀, s₀)
        (((hF.differentiable (by simp) _).hasFDerivAt).prodMk (hasFDerivAt_const _ _))
    rw [hGΛ, h2.fderiv] at h1
    exact (congrArg (fun t => t e) h1).symm
  have hfib : ∀ w, R s₀ w = 0 → fderiv ℝ G (Λ (z₀, s₀)) (w, 0) = A (0, Q w) := fun w hw => by
    refine fderiv_apply_eq_of_hasDerivAt_line (hG.differentiable (by simp) _) ?_
    have h1 : (fun t : ℝ => G (Λ (z₀, s₀) + t • (w, (0 : S)))) =
        fun t => A (F (z₀, s₀), 0) + t • A (0, Q w) := by
      funext t
      simp only [G, Λ, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, map_add, map_smul, hw,
        hRL, add_sub_cancel_left]
      rw [← map_smul A, ← map_add A]
      simp [Prod.smul_mk, Prod.mk_add_mk]
    rw [h1]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (A (0, Q w))).const_add (A (F (z₀, s₀), 0))
  let W : Set S := {s | Function.Injective ((R s).prod Q)}
  have hW : IsOpen W :=
    (ContinuousLinearMap.isOpen_injective (𝕜 := ℝ)).preimage
      (show Continuous fun s => (R s).prod Q by
        have h : (fun s => (R s).prod Q) = fun s =>
            (ContinuousLinearMap.inl ℝ Z (Fin c₂ → ℝ)).comp (R s) +
              (ContinuousLinearMap.inr ℝ Z (Fin c₂ → ℝ)).comp Q := by
          funext s
          refine ContinuousLinearMap.ext fun w => ?_
          simp
        rw [h]
        exact (continuous_const.clm_comp hR.continuous).add continuous_const)
  have hs₀ : s₀ ∈ W := fun w w' hww' => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj hww'
    obtain ⟨z, hz⟩ := hQ0 (w - w') ((map_sub Q w w').trans (sub_eq_zero.2 h2))
    have h3 : R s₀ (L s₀ z) = 0 := by
      rw [hz]
      exact (map_sub (R s₀) w w').trans (sub_eq_zero.2 h1)
    rw [hRL] at h3
    rwa [h3, map_zero, eq_comm, sub_eq_zero] at hz
  suffices hGeq : IsLocalEquation (Λ '' M) (Λ (z₀, s₀)) G by
    refine ⟨⟨_, hxM, rfl⟩, c + c₂, G, ?_, hGeq, fun v hv => ?_, fun w' hw' => ?_⟩
    · rw [Module.finrank_prod] at hc ⊢
      omega
    · have hρ : ContDiff ℝ ∞ fun y : Z' × S => (R y.2 y.1, y.2) := hRy.prodMk contDiff_snd
      obtain ⟨γ, hγ, hγ0, hγM⟩ := hGeq.exists_curve ⟨_, hxM, rfl⟩ hv
      have hρ0 : (R (γ 0).2 (γ 0).1, (γ 0).2) = (z₀, s₀) := by
        rw [hγ0]
        simp [Λ, hRL]
      have hδ := ((hρ.differentiable (by simp) (γ 0)).hasFDerivAt).comp_hasDerivAt 0 hγ
      have he := hFx.fderiv_velocity_eq_zero hδ hρ0 (by
        filter_upwards [hγM] with t ht
        obtain ⟨y, hy, hyt⟩ := ht
        show (R (γ t).2 (γ t).1, (γ t).2) ∈ M
        rw [← hyt]
        simpa [Λ, hRL] using hy)
      have hΛd : HasFDerivAt Λ (fderiv ℝ Λ (z₀, s₀)) (R (γ 0).2 (γ 0).1, (γ 0).2) := by
        rw [hρ0]
        exact (hΛ.differentiable (by simp) _).hasFDerivAt
      have h5 := hΛd.comp_hasDerivAt 0 hδ
      have h6 : HasDerivAt γ _ 0 := h5.congr_of_eventuallyEq (by
        filter_upwards [hγM] with t ht
        obtain ⟨y, hy, hyt⟩ := ht
        show γ t = Λ (R (γ t).2 (γ t).1, (γ t).2)
        rw [← hyt]
        simp [Λ, hRL])
      rw [hγ.unique h6]
      exact hmaps' _ (hmaps _ he)
    · obtain ⟨w, hw, hwp⟩ := hT' w' hw'
      obtain ⟨e, he, hpe⟩ := hT w hw
      refine ⟨fderiv ℝ Λ (z₀, s₀) e, ?_, hwp e hpe⟩
      exact (hd e).trans (by rw [he]; exact map_zero A)
  refine ⟨hG, fun v => ?_,
    (fun y : Z' × S => (R y.2 y.1, y.2)) ⁻¹' U ∩ Prod.snd ⁻¹' W,
    (hU.preimage (hRy.prodMk contDiff_snd).continuous).inter (hW.preimage continuous_snd),
    ⟨by simpa [Λ, hRL] using hxU, hs₀⟩, ?_⟩
  · obtain ⟨e, he⟩ := hs fun i => v (Fin.castAdd c₂ i)
    obtain ⟨u, hu⟩ := (Module.finBasis ℝ (Z' ⧸ (L s₀ : Z →ₗ[ℝ] Z').range)).equivFun.surjective
      (fun i => v (Fin.natAdd c i))
    obtain ⟨w₀, hw₀⟩ := Submodule.mkQ_surjective _ u
    have hw₀' : Q w₀ = fun i => v (Fin.natAdd c i) := (congrArg _ hw₀).trans hu
    have hw : R s₀ (w₀ - L s₀ (R s₀ w₀)) = 0 := by rw [map_sub, hRL, sub_self]
    refine ⟨fderiv ℝ Λ (z₀, s₀) e + (w₀ - L s₀ (R s₀ w₀), 0), ?_⟩
    rw [map_add, hd, hfib _ hw, map_sub Q, hQL, sub_zero, hw₀', he, ← map_add]
    funext i
    induction i using Fin.addCases with
    | left i => rw [hAl]; simp
    | right i => rw [hAr]; simp
  · ext ⟨z', s⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · rintro ⟨⟨⟨z, t⟩, hy, hyz⟩, hUy, hWy⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hyz
      rw [hRL] at hUy ⊢
      refine ⟨(hA _).2 ⟨?_, by simp [hRL]⟩, hUy, hWy⟩
      simpa [hRL] using ((Set.ext_iff.1 hMU (z, t)).1 ⟨hy, hUy⟩).1
    · rintro ⟨hG0, hUy, hWy⟩
      obtain ⟨h1, h2⟩ := (hA _).1 hG0
      refine ⟨⟨(R s z', s), ((Set.ext_iff.1 hMU _).2 ⟨h1, hUy⟩).1, ?_⟩, hUy, hWy⟩
      have h3 : R s (z' - L s (R s z')) = 0 := by rw [map_sub, hRL, sub_self]
      have h4 : z' - L s (R s z') = 0 :=
        hWy ((Prod.ext h3 h2 : ((R s).prod Q) (z' - L s (R s z')) = 0).trans (map_zero _).symm)
      exact Prod.ext (sub_eq_zero.1 h4).symm rfl

end HigherBord
