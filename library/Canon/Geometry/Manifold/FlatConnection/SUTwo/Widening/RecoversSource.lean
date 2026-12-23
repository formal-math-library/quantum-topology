import Canon.Geometry.Manifold.FlatConnection.SUTwo.Sanity

open MeasureTheory Set Quaternion FlatConnection
open scoped Manifold ContDiff Real Quaternion
noncomputable section
namespace FlatConnection.Sanity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- For `Σ` any smooth manifold over any model with corners, wider than the source's connected,
compact, oriented surface without boundary (`g` a smooth map `Σ → SU(2)`, `a` a
smooth `G`-valued 1-form), `suTwoGaugeAct` maps `Ω¹(Σ, G)` into itself, as the source's action
does: `a^g = g⁻¹ a g + g⁻¹ dg` lies again in `suTwoForms` (it is smooth on `TΣ` and pure
imaginary, since `g⁻¹ a g` is conjugate to `a` and `Re (g⁻¹ dg) = 0` by `d(g⁻¹ g) = 0`).
The binder `[IsManifold I ∞ S]` is the one that `suTwoForms` itself bears; the source's surface
satisfies it. Outside it `suTwoForms` is not defined, and this statement says nothing.
See more: marche-sqrt-minus-one, §4.1, unnumbered.
Catalogue: qt-def-gauge-group-of-a-trivial-su-2-principal-bundle. -/
theorem suTwoGaugeAct_mem_suTwoForms [IsManifold I ∞ S] (g : suTwoGaugeGroup I S)
    (a : suTwoForms I S) : suTwoGaugeAct I S g a ∈ suTwoForms I S := by
  set G : S → ℍ[ℝ] := ((g : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ])
  let σ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap (LinearMap.mk (R := ℝ)
    ⟨(star : ℍ[ℝ] → ℍ[ℝ]), star_add⟩ fun c x ↦ by
      simp only [Quaternion.star_smul, RingHom.id_apply])
  have hG : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ G := g.2
  have hconj : ∀ u b : ℍ[ℝ], b.re = 0 → (star u * b * u).re = 0 := fun u b hb ↦ by
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, hb]
    ring
  have hmc : ∀ (x : S) (v : TangentSpace I x),
      (star (G x) * @id ℍ[ℝ] (mfderiv I 𝓘(ℝ, ℍ[ℝ]) G x v)).re = 0 := fun x v ↦ by
    have h1 : HasMFDerivAt I 𝓘(ℝ, ℍ[ℝ]) G x (mfderiv I 𝓘(ℝ, ℍ[ℝ]) G x) :=
      ((hG x).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := (σ.hasMFDerivAt.comp x h1).mul' h1
    have h4 : σ ∘ G * G = fun _ ↦ 1 := by
      funext y
      exact congrFun (Unitary.star_mul_self_of_mem (g : unitary (S → ℍ[ℝ])).2) y
    rw [h4] at h3
    have h5 := congrArg (fun f : TangentSpace I x →L[ℝ] ℍ[ℝ] ↦ f v)
      (h3.mfderiv.symm.trans (mfderiv_const (I := I) (I' := 𝓘(ℝ, ℍ[ℝ])) (c := (1 : ℍ[ℝ]))))
    change star (G x) * @id ℍ[ℝ] (mfderiv I 𝓘(ℝ, ℍ[ℝ]) G x v) +
      star (@id ℍ[ℝ] (mfderiv I 𝓘(ℝ, ℍ[ℝ]) G x v)) * G x = 0 at h5
    have h6 := congrArg (fun q : ℍ[ℝ] ↦ q.re) h5
    simp only [Quaternion.re_add, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_zero] at h6 ⊢
    linarith
  have hp : ContMDiff I.tangent I ∞ (fun v : TangentBundle I S ↦ v.1) :=
    Bundle.contMDiff_proj (TangentSpace I)
  have hGp : ContMDiff I.tangent 𝓘(ℝ, ℍ[ℝ]) ∞ (fun v : TangentBundle I S ↦ G v.1) :=
    hG.comp hp
  have hsGp : ContMDiff I.tangent 𝓘(ℝ, ℍ[ℝ]) ∞ (fun v : TangentBundle I S ↦ star (G v.1)) :=
    σ.contMDiff.comp hGp
  have hT : ContMDiff I.tangent 𝓘(ℝ, ℍ[ℝ]).tangent ∞ (tangentMap I 𝓘(ℝ, ℍ[ℝ]) G) :=
    hG.contMDiff_tangentMap (by simp)
  have hd : ContMDiff I.tangent 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun v : TangentBundle I S ↦ @id ℍ[ℝ] (mfderiv I 𝓘(ℝ, ℍ[ℝ]) G v.1 v.2)) := by
    have h := ((𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])).contMDiff (n := ∞)).comp
      ((contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, ℍ[ℝ])) (n := ∞)).comp hT)
    exact (ContDiff.contMDiff contDiff_snd).comp h
  have hm : ∀ {f₁ f₂ : TangentBundle I S → ℍ[ℝ]}, ContMDiff I.tangent 𝓘(ℝ, ℍ[ℝ]) ∞ f₁ →
      ContMDiff I.tangent 𝓘(ℝ, ℍ[ℝ]) ∞ f₂ →
      ContMDiff I.tangent 𝓘(ℝ, ℍ[ℝ]) ∞ (fun v ↦ f₁ v * f₂ v) :=
    fun h₁ h₂ ↦ contDiff_mul.comp_contMDiff (h₁.prodMk_space h₂)
  refine ⟨hm hsGp ((hm a.2.1 hGp).add hd), fun x v ↦ ?_⟩
  change (star (G x) * (a.1 x v * G x + @id ℍ[ℝ] (mfderiv I 𝓘(ℝ, ℍ[ℝ]) G x v))).re = 0
  rw [mul_add, Quaternion.re_add, ← mul_assoc, hconj _ _ (a.2.2 x v), hmc x v, add_zero]

end FlatConnection.Sanity
end
