/-
The tensor product of two continuous bilinear maps.
-/
import Canon.Lemmas.Analysis.ProjectiveTensor.Completion

/-!
# The tensor product of bilinear maps

* `ProjectiveTensorProduct.map₂ f g`: the tensor product of two bilinear maps, a bilinear map of
  projective tensor products.
* `ProjectiveTensorProduct.continuous_map₂`: it is continuous if `f` and `g` are continuous bilinear
  maps of locally convex spaces.
-/

open scoped TensorProduct

namespace CompletedProjectiveTensorProduct

variable {𝕜 E F : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F]
  [Module 𝕜 F]

/-- If a seminorm on `E` is multiplied by a number, then its tensor product with a seminorm on `F`
is multiplied by at most this number. -/
theorem tensorSeminorm_smul_le (c : NNReal) (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (u : E ⊗[𝕜] F) :
    tensorSeminorm (c • p) q u ≤ c * tensorSeminorm p q u := by
  have : Nonempty {l : List (E × F) // tensorSum (𝕜 := 𝕜) l = u} :=
    let ⟨l, hl⟩ := exists_tensorSum_eq u; ⟨⟨l, hl⟩⟩
  refine le_of_le_of_eq (le_ciInf fun l => ?_) (Real.mul_iInf_of_nonneg c.2 _).symm
  obtain ⟨l, rfl⟩ := l
  refine (tensorSeminorm_le_crossSum _ _ l).trans_eq ?_
  refine Eq.trans (congrArg List.sum (List.map_congr_left fun z _ => ?_)) (List.sum_map_mul_left ..)
  exact mul_assoc (c : ℝ) (p z.1) (q z.2)

end CompletedProjectiveTensorProduct

namespace ProjectiveTensorProduct

open CompletedProjectiveTensorProduct

variable {𝕜 E F E' F' E'' F'' : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [AddCommGroup E']
  [Module 𝕜 E'] [TopologicalSpace E'] [AddCommGroup F'] [Module 𝕜 F'] [TopologicalSpace F']
  [AddCommGroup E''] [Module 𝕜 E''] [TopologicalSpace E''] [AddCommGroup F''] [Module 𝕜 F'']
  [TopologicalSpace F'']

/-- The tensor product of two bilinear maps, which sends `x ⊗ y` and `x' ⊗ y'` to
`f x x' ⊗ g y y'`. -/
noncomputable def map₂ (f : E →ₗ[𝕜] E' →ₗ[𝕜] E'') (g : F →ₗ[𝕜] F' →ₗ[𝕜] F'') :
    ProjectiveTensorProduct 𝕜 E F →ₗ[𝕜] ProjectiveTensorProduct 𝕜 E' F' →ₗ[𝕜]
      ProjectiveTensorProduct 𝕜 E'' F'' :=
  TensorProduct.map₂ f g

theorem map₂_tmul (f : E →ₗ[𝕜] E' →ₗ[𝕜] E'') (g : F →ₗ[𝕜] F' →ₗ[𝕜] F'') (x : E) (y : F) (x' : E')
    (y' : F') : map₂ f g (tmul x y) (tmul x' y') = tmul (f x x') (g y y') :=
  rfl

/-- The tensor product of two continuous bilinear maps is continuous for the projective tensor
topologies. -/
theorem continuous_map₂ [PolynormableSpace 𝕜 E] [PolynormableSpace 𝕜 F] [PolynormableSpace 𝕜 E']
    [PolynormableSpace 𝕜 F'] {f : E →ₗ[𝕜] E' →ₗ[𝕜] E''} {g : F →ₗ[𝕜] F' →ₗ[𝕜] F''}
    (hf : Continuous fun z : E × E' => f z.1 z.2) (hg : Continuous fun z : F × F' => g z.1 z.2) :
    Continuous fun z : ProjectiveTensorProduct 𝕜 E F × ProjectiveTensorProduct 𝕜 E' F' =>
      map₂ f g z.1 z.2 := by
  have := (withSeminorms 𝕜 E F).toPolynormableSpace
  have := (withSeminorms 𝕜 E' F').toPolynormableSpace
  have := (withSeminorms 𝕜 E'' F'').toPolynormableSpace
  let L : ProjectiveTensorProduct 𝕜 (ProjectiveTensorProduct 𝕜 E F)
      (ProjectiveTensorProduct 𝕜 E' F') →ₗ[𝕜] ProjectiveTensorProduct 𝕜 E'' F'' :=
    TensorProduct.lift (map₂ f g)
  refine (continuous_lift_iff (map₂ f g)).1
    ((withSeminorms 𝕜 E'' F'').continuous_of_continuous_comp L fun i => ?_)
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := i
  obtain ⟨p₁, p₂, hp₁, hp₂, hpf⟩ := exists_seminorm_bound f hf.continuousAt hp
  obtain ⟨q₁, q₂, hq₁, hq₂, hqg⟩ := exists_seminorm_bound g hg.continuousAt hq
  have h₁ (x y t') : tensorSeminorm p q (TensorProduct.map (f x) (g y) t') ≤
      p₁ x * q₁ y * tensorSeminorm p₂ q₂ t' := by
    let c : NNReal := ⟨p₁ x * q₁ y, mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)⟩
    refine le_trans ?_ (tensorSeminorm_smul_le c p₂ q₂ t')
    refine le_tensorSeminorm (s := (tensorSeminorm p q).comp (TensorProduct.map (f x) (g y)))
      (fun x' y' => ?_) t'
    refine (tensorSeminorm_tmul_le p q _ _).trans ((mul_le_mul (hpf x x') (hqg y y')
      (apply_nonneg _ _) (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))).trans_eq ?_)
    change _ = p₁ x * q₁ y * p₂ x' * q₂ y'
    ring
  have h₂ (t t') : tensorSeminorm p q (TensorProduct.map₂ f g t t') ≤
      tensorSeminorm p₁ q₁ t * tensorSeminorm p₂ q₂ t' := by
    let c : NNReal := ⟨tensorSeminorm p₂ q₂ t', apply_nonneg _ _⟩
    refine le_trans ?_ ((tensorSeminorm_smul_le c p₁ q₁ t).trans_eq (mul_comm _ _))
    refine le_tensorSeminorm (s := (tensorSeminorm p q).comp ((TensorProduct.map₂ f g).flip t'))
      (fun x y => (h₁ x y t').trans_eq ?_) t
    change _ = tensorSeminorm p₂ q₂ t' * p₁ x * q₁ y
    ring
  exact Seminorm.continuous_of_le ((withSeminorms 𝕜 (ProjectiveTensorProduct 𝕜 E F)
    (ProjectiveTensorProduct 𝕜 E' F')).continuous_seminorm
      (⟨tensorSeminorm p₁ q₁, continuous_tensorSeminorm hp₁ hq₁⟩,
        ⟨tensorSeminorm p₂ q₂, continuous_tensorSeminorm hp₂ hq₂⟩))
    (comp_lift_le_tensorSeminorm (map₂ f g) h₂)

end ProjectiveTensorProduct
