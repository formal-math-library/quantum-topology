/-
Transfer of metric notions along isometries of Riemannian manifolds.
-/
import Canon.Riemannian.Complete
import Canon.Riemannian.Isometry

/-!
# Isometries of Riemannian manifolds preserve distance and completeness

* `RefAgreement.Mostow.riemannianIsIsometry_symm`, `RefAgreement.Mostow.riemannianIsIsometry_trans`:
  inverses and composites of isometries are isometries.
* `RefAgreement.Mostow.riemannianEDist_map_of_isIsometry`: an isometry preserves the Riemannian
  distance.
* `RefAgreement.Mostow.riemannianIsComplete_of_isIsometry`: completeness passes to an isometric
  metric.
* `RefAgreement.Mostow.exists_isometry_conj`, `RefAgreement.Mostow.exists_isometry_conj'`:
  composites of three isometries, one of them reversed.
-/

open scoped Manifold ContDiff
open Bundle MeasureTheory Set

noncomputable section

namespace RefAgreement.Mostow

variable {n : ℕ} {M N P : Type*}
  {tM : TopologicalSpace M} {cM : ChartedSpace (EuclideanSpace ℝ (Fin n)) M}
  {iM : IsManifold (𝓡 n) ∞ M}
  {tN : TopologicalSpace N} {cN : ChartedSpace (EuclideanSpace ℝ (Fin n)) N}
  {iN : IsManifold (𝓡 n) ∞ N}
  {tP : TopologicalSpace P} {cP : ChartedSpace (EuclideanSpace ℝ (Fin n)) P}
  {iP : IsManifold (𝓡 n) ∞ P}
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace (𝓡 n) x)}
  {k : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : P => TangentSpace (𝓡 n) x)}

/-- A composite of isometries is an isometry. -/
theorem riemannianIsIsometry_trans {f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N} {f' : N ≃ₘ⟮𝓡 n, 𝓡 n⟯ P}
    (hf : Riemannian.IsIsometry g h f) (hf' : Riemannian.IsIsometry h k f') :
    Riemannian.IsIsometry g k (f.trans f') := by
  intro x v w
  have hc := mfderiv_comp x ((f'.contMDiff (f x)).mdifferentiableAt (by simp))
    ((f.contMDiff x).mdifferentiableAt (by simp))
  change k.inner (f' (f x)) (mfderiv (𝓡 n) (𝓡 n) (⇑f' ∘ ⇑f) x v)
    (mfderiv (𝓡 n) (𝓡 n) (⇑f' ∘ ⇑f) x w) = g.inner x v w
  rw [hc]
  exact (hf' (f x) _ _).trans (hf x v w)

/-- The inverse of an isometry is an isometry. -/
theorem riemannianIsIsometry_symm {f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N}
    (hf : Riemannian.IsIsometry g h f) : Riemannian.IsIsometry h g f.symm := by
  intro y v w
  have hc := mfderiv_comp y ((f.contMDiff (f.symm y)).mdifferentiableAt (by simp))
    ((f.symm.contMDiff y).mdifferentiableAt (by simp))
  rw [show (⇑f ∘ ⇑f.symm) = id from funext f.apply_symm_apply, mfderiv_id] at hc
  have hu : ∀ u : EuclideanSpace ℝ (Fin n),
      (mfderiv (𝓡 n) (𝓡 n) f (f.symm y)) (mfderiv (𝓡 n) (𝓡 n) f.symm y u) = u :=
    fun u => (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L u)
      hc).symm
  have h1 := hf (f.symm y) (mfderiv (𝓡 n) (𝓡 n) f.symm y v) (mfderiv (𝓡 n) (𝓡 n) f.symm y w)
  erw [hu v, hu w] at h1
  have hpt : ∀ z : N, z = y → ∀ a b : EuclideanSpace ℝ (Fin n),
      h.inner z a b = h.inner y a b := by
    rintro _ rfl a b
    rfl
  exact h1.symm.trans (hpt _ (f.apply_symm_apply y) v w)

/-- An isometry does not increase the Riemannian distance. -/
theorem riemannianEDist_map_le_of_isIsometry {f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N}
    (hf : Riemannian.IsIsometry g h f) (a b : M) :
    (letI : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
     Manifold.riemannianEDist (𝓡 n) (f a) (f b)) ≤
    (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
     Manifold.riemannianEDist (𝓡 n) a b) := by
  let : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  refine le_of_forall_gt fun r hr => ?_
  obtain ⟨γ, h0, h1, hγ, hlt⟩ := Manifold.exists_lt_of_riemannianEDist_lt hr
  refine (Manifold.riemannianEDist_le_pathELength
    ((f.contMDiff.of_le (by simp)).comp_contMDiffOn hγ)
    (congrArg f h0) (congrArg f h1) zero_le_one).trans_lt (lt_of_eq_of_lt ?_ hlt)
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo, Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ t :=
    (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
  rw [mfderiv_comp t ((f.contMDiff (γ t)).mdifferentiableAt (by simp)) hd]
  rw [← ofReal_norm, ← ofReal_norm, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  exact congrArg (fun s => ENNReal.ofReal (Real.sqrt s)) (hf (γ t) _ _)

/-- An isometry preserves the Riemannian distance. -/
theorem riemannianEDist_map_of_isIsometry {f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N}
    (hf : Riemannian.IsIsometry g h f) (a b : M) :
    (letI : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
     Manifold.riemannianEDist (𝓡 n) (f a) (f b)) =
    (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
     Manifold.riemannianEDist (𝓡 n) a b) := by
  refine le_antisymm (riemannianEDist_map_le_of_isIsometry hf a b) ?_
  have := riemannianEDist_map_le_of_isIsometry (riemannianIsIsometry_symm hf) (f a) (f b)
  rwa [f.symm_apply_apply, f.symm_apply_apply] at this

/-- Completeness passes from a metric to an isometric one. -/
theorem riemannianIsComplete_of_isIsometry {f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N}
    (hf : Riemannian.IsIsometry g h f) (hg : Riemannian.IsComplete g) :
    Riemannian.IsComplete h := by
  intro u hu
  have hd : ∀ a b : N, _ := fun a b =>
    riemannianEDist_map_of_isIsometry (riemannianIsIsometry_symm hf) a b
  obtain ⟨x, hx⟩ := hg (fun m => f.symm (u m)) fun ε hε => by
    obtain ⟨K, hK⟩ := hu ε hε
    exact ⟨K, fun m hm j hj => lt_of_eq_of_lt (hd (u m) (u j)) (hK m hm j hj)⟩
  refine ⟨f x, fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := hx ε hε
  refine ⟨K, fun m hm => lt_of_eq_of_lt ?_ (hK m hm)⟩
  rw [← hd (u m) (f x), f.symm_apply_apply]

/-- Isometries `F` out of `g`, `K` and `G` out of `h` give an isometry from `g` to `h`. -/
theorem exists_isometry_conj {Q : Type*} {tQ : TopologicalSpace Q}
    {cQ : ChartedSpace (EuclideanSpace ℝ (Fin n)) Q} {iQ : IsManifold (𝓡 n) ∞ Q}
    {l : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : Q => TangentSpace (𝓡 n) x)}
    {F : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ P} {K : P ≃ₘ⟮𝓡 n, 𝓡 n⟯ Q} {G : N ≃ₘ⟮𝓡 n, 𝓡 n⟯ Q}
    (hF : Riemannian.IsIsometry g k F) (hK : Riemannian.IsIsometry k l K)
    (hG : Riemannian.IsIsometry h l G) :
    ∃ f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N, Riemannian.IsIsometry g h f ∧ ∀ a, G (f a) = K (F a) :=
  ⟨(F.trans K).trans G.symm,
    riemannianIsIsometry_trans (riemannianIsIsometry_trans hF hK) (riemannianIsIsometry_symm hG),
    fun a => G.apply_symm_apply (K (F a))⟩

/-- An isometry `f` from `g` to `h` gives one between the metrics isometric to `g` and `h`. -/
theorem exists_isometry_conj' {Q : Type*} {tQ : TopologicalSpace Q}
    {cQ : ChartedSpace (EuclideanSpace ℝ (Fin n)) Q} {iQ : IsManifold (𝓡 n) ∞ Q}
    {l : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : Q => TangentSpace (𝓡 n) x)}
    {F : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ P} {f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N} {G : N ≃ₘ⟮𝓡 n, 𝓡 n⟯ Q}
    (hF : Riemannian.IsIsometry g k F) (hf : Riemannian.IsIsometry g h f)
    (hG : Riemannian.IsIsometry h l G) :
    ∃ K : P ≃ₘ⟮𝓡 n, 𝓡 n⟯ Q, Riemannian.IsIsometry k l K ∧ ∀ a, K (F a) = G (f a) :=
  ⟨(F.symm.trans f).trans G,
    riemannianIsIsometry_trans (riemannianIsIsometry_trans (riemannianIsIsometry_symm hF) hf) hG,
    fun a => congrArg (fun b => G (f b)) (F.symm_apply_apply a)⟩

end RefAgreement.Mostow
