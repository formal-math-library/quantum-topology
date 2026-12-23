import Canon.Lemmas.Checks.ArfLink.NormalOrientation
import Canon.Lemmas.Links.Proofs.Manifold3.EmbeddedSeifertSurface
import Canon.Lemmas.Links3.Proofs.Knot.ConnectedSeifertSurface
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.SkeinCount.Path.Types

/-!
# Embedded surfaces as sets with a normal field

An embedded oriented surface of `ℝ³` has a field of unit normals for which a positive tangent frame,
followed by the normal, is a positive frame of `ℝ³`.  If its oriented boundary is a link, the image
of the surface with this field is an oriented surface of the link.

## Main results

* `Checks.ArfLink.isSeifertSurface_range`: the image is a Seifert surface of the link.
* `Checks.ArfLink.exists_isOrientedSurface_range`: the image with its normal field.
-/

open Set Module Knot SeifertArf
open scoped Manifold ContDiff

noncomputable section

namespace Checks.ArfLink

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {f : S → EuclideanSpace ℝ (Fin 3)}

section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e : S → M}

/-- The differential of an embedding is injective. -/
theorem injective_mfderiv (he : Manifold.IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ e) (x : S) :
    Function.Injective (mfderiv (𝓡∂ 2) (𝓡 3) e x) :=
  (he.isImmersion.isImmersionAt x).mfderiv_injective (by simp)

/-- The image of an embedded surface with boundary a link is a Seifert surface of the link. -/
theorem isSeifertSurface_range [T2Space M] {L : Link (𝓡 3) M n} (hn : 0 < n)
    (h : IsOrientedSeifertSurface L o e) : L.IsSeifertSurface (range e) := by
  obtain ⟨_, _, he, hb, -⟩ := h
  have := he.isEmbedding.t2Space
  obtain ⟨x, hx, -⟩ := hb.ge (L.apply_mem_carrier ⟨0, hn⟩ 0)
  refine ⟨isCompact_range he.isEmbedding.continuous, ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rintro _ ⟨⟨x, rfl⟩, hx⟩
    exact Published.Links.SeifertSurface.isSurfaceAt_range he.isEmbedding he.contMDiff
      (injective_mfderiv he x) (hb ▸ hx)
  · obtain ⟨x, -, rfl⟩ := hb.ge hp
    exact hb ▸ Published.Links.SeifertSurface.isSurfaceWithEdgeAt_range he.isEmbedding
      he.contMDiff (injective_mfderiv he x)
  · obtain ⟨g, hg⟩ := FarFloer.Contact.exists_isOfType_of_orientation o
    have := SkeinsOnBranes.finite_connectedComponents_boundary S
    have : Nonempty (ConnectedComponents ((𝓡∂ 2).boundary S)) := ⟨.mk ⟨x, hx⟩⟩
    rw [(isPreconnected_range he.isEmbedding.continuous).connectedComponentIn hp]
    exact ⟨g, _, Nat.card_pos, hg.of_homeomorph he.isEmbedding.toHomeomorph⟩

end

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The normal field of an embedded surface is orthogonal to its tangent vectors. -/
theorem inner_mfderiv_eq_zero {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : Manifold.IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ f) (hν : IsOrientedSpan L (range f) ν) (x : S)
    (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (ν (f x)) (mfderiv (𝓡∂ 2) (𝓡 3) f x v : EuclideanSpace ℝ (Fin 3)) = 0 := by
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡∂ 2) (𝓡 3) f x
  have key : ∀ v : EuclideanSpace ℝ (Fin 2), 0 ≤ v 0 → inner ℝ (ν (f x)) (D v) = 0 := fun v hv => by
    obtain ⟨γ, hγ0, hγ⟩ := exists_hasDerivWithinAt (hf.contMDiff.mdifferentiable (by simp) x) v hv
    exact hγ0 ▸ hν.inner_eq_zero (fun s => f (γ s)) _ (fun s _ => mem_range_self _) hγ
  show inner ℝ (ν (f x)) (D v) = 0
  rcases le_total 0 (v 0) with hv | hv
  · exact key v hv
  · simpa using key (-v) (by simpa using hv)

/-- The orientation of an embedded surface is given by one of its two normal fields. -/
theorem exists_isOrientedSpan_range (hn : 0 < n) (h : IsOrientedSeifertSurface L o f) :
    ∃ ν, IsOrientedSpan L (range f) ν ∧
      ∀ x (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) x)),
        0 < (Matrix.of ![(mfderiv (𝓡∂ 2) (𝓡 3) f x (b 0) : EuclideanSpace ℝ (Fin 3)).ofLp,
            (mfderiv (𝓡∂ 2) (𝓡 3) f x (b 1) : EuclideanSpace ℝ (Fin 3)).ofLp,
              (ν (f x)).ofLp]).det ↔
          (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation =
            o.toFun x := by
  obtain ⟨_, _, hf, -, -⟩ := id h
  obtain ⟨ν, hν⟩ := Published3.Links.SeifertSurface.exists_isOrientedSpan
    (isSeifertSurface_range hn h) (isConnected_range hf.isEmbedding.continuous)
  have key : ∀ ν, IsOrientedSpan L (range f) ν → ∃ o' : Manifold.Orientation (𝓡∂ 2) S,
      ∀ x (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) x)),
        0 < (Matrix.of ![(mfderiv (𝓡∂ 2) (𝓡 3) f x (b 0) : EuclideanSpace ℝ (Fin 3)).ofLp,
            (mfderiv (𝓡∂ 2) (𝓡 3) f x (b 1) : EuclideanSpace ℝ (Fin 3)).ofLp,
              (ν (f x)).ofLp]).det ↔
          (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation =
            o'.toFun x := fun ν hν => by
    refine exists_orientation_normal (hf.contMDiff.of_le (by simp)) (injective_mfderiv hf)
      (N := fun x => ν (f x)) (hν.continuousOn.comp_continuous hf.isEmbedding.continuous
        mem_range_self) (fun x h0 => ?_) fun x v => ?_
    · simpa [h0] using hν.norm_eq_one _ (mem_range_self x)
    · exact inner_mfderiv_eq_zero hf hν x v
  obtain ⟨o₁, h₁⟩ := key ν hν
  obtain ⟨o₂, h₂⟩ := key _ hν.neg
  rcases o.eq_or_eq_neg o₁ with rfl | ho₁
  · exact ⟨ν, hν, h₁⟩
  rcases o.eq_or_eq_neg o₂ with rfl | ho₂
  · exact ⟨_, hν.neg, h₂⟩
  obtain ⟨x⟩ : Nonempty S := inferInstance
  have ho : o₁.toFun x = o₂.toFun x := neg_injective
    (congrArg (fun o : Manifold.Orientation (𝓡∂ 2) S => o.toFun x) (ho₁.symm.trans ho₂))
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := ⟨finCongr h2.symm 0⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 2) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  let b := ((o₁.toFun x).someBasis (Fintype.card_fin _)).reindex (finCongr h2)
  have hb : (b.reindex (finCongr h2.symm)).orientation = o₁.toFun x := by
    refine Eq.trans ?_ ((o₁.toFun x).someBasis_orientation (Fintype.card_fin _))
    exact congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => by simp [b])
  have h3 := (h₁ x b).2 hb
  have h4 := (h₂ x b).2 (hb.trans ho)
  simp [Matrix.det_fin_three] at h3 h4
  linarith

/-- An outward vector completes a vector to a basis of the plane. -/
private theorem exists_basis_outward {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ∃ b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)), b 0 0 < 0 ∧ b 1 = v := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c * v 0 + v 1 ≠ 0 := by
    by_cases h0 : v 0 = 0
    · exact ⟨0, fun h1 => hv (by ext i; fin_cases i; exacts [h0, by simpa using h1])⟩
    · exact ⟨(1 - v 1) / v 0, by rw [div_mul_cancel₀ _ h0]; simp⟩
  have h : LinearIndependent ℝ ![!₂[-1, c], v] := LinearIndependent.pair_iff.2 fun s t h => by
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
    simp at h0 h1
    have h2 : t * (c * v 0 + v 1) = 0 := by linear_combination c * h0 + h1
    obtain rfl := (mul_eq_zero.1 h2).resolve_right hc
    exact ⟨by simpa using h0, rfl⟩
  exact ⟨basisOfLinearIndependentOfCardEqFinrank h (by simp), by simp, by simp⟩

/-- **Embedded surfaces as sets with a normal field.**  The image of an embedded oriented surface
with oriented boundary a link of `ℝ³` is an oriented surface of the link. -/
theorem exists_isOrientedSurface_range (hn : 0 < n) (h : IsOrientedSeifertSurface L o f) :
    ∃ ν, IsSeifertMatrix.IsOrientedSurface L (range f) ν := by
  obtain ⟨ν, hν, ho⟩ := exists_isOrientedSpan_range hn h
  obtain ⟨-, -, hf, hb, hbo⟩ := h
  obtain ⟨ε, μ, hμ, hμν⟩ := Published3.Links.SeifertSurface.exists_isOrientedSurface_reorient hν
  obtain rfl : ε = fun _ => false := funext fun i => by
    by_contra hε
    rw [Bool.not_eq_false] at hε
    obtain ⟨x, hx, hxL⟩ := hb.ge (L.apply_mem_carrier i 0)
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡∂ 2) (𝓡 3) f x
    have hL : HasDerivAt (L i) (deriv (L i) 0) 0 :=
      ((contMDiff_iff_contDiff.1 (L.contMDiff i)).differentiable (by simp) 0).hasDerivAt
    obtain ⟨v, hv⟩ : ∃ v, D v = deriv (L i) 0 := by
      have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
      have h1 : LinearMap.range (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
          (Submodule.span ℝ {ν (f x)})ᗮ := by
        refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
        · rintro _ ⟨v, rfl⟩
          exact Submodule.mem_orthogonal_singleton_iff_inner_right.2
            (inner_mfderiv_eq_zero hf hν x v)
        · have h2 : Function.Injective D := injective_mfderiv hf x
          refine (LinearMap.finrank_range_of_inj h2).trans (finrank_euclideanSpace_fin.trans
            (Submodule.finrank_orthogonal_span_singleton fun h0 => ?_).symm)
          simpa [h0] using hν.norm_eq_one _ (mem_range_self x)
      refine h1.ge (Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_)
      rw [hxL]
      exact hν.inner_eq_zero (L i) _ (fun s _ => hν.carrier_subset (L.apply_mem_carrier i s))
        hL.hasDerivWithinAt
    obtain ⟨b, hb0, rfl⟩ : ∃ b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)), b 0 0 < 0 ∧ b 1 = v :=
      exists_basis_outward fun h0 => L.deriv_ne_zero i 0 (by rw [← hv, h0, map_zero])
    have h1 := (ho x b).2 (hbo x i 0 b hxL
      ((Manifold.isOutwardPointing_iff_apply_zero_neg x (b 0)).2 ⟨hx, hb0⟩) (hv.trans
        (fderiv_apply_one_eq_deriv.symm.trans (congrArg
          (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A 1) mfderiv_eq_fderiv.symm))))
    obtain ⟨γ, hγ0, hγ⟩ := exists_hasDerivWithinAt
      (hf.contMDiff.mdifferentiable (by simp) x) (-b 0) (by simpa using hb0.le)
    have h2 := (hμ.2.2.2.2.2 (fun s => f (γ s)) _ (fun s _ => mem_range_self _) hγ).2 i 0 (by
      simp [hγ0, hxL, hε, Link.flip_true])
    have h3 : deriv ((L.reorient ε) i) 0 = -D (b 1) := by
      rw [hv]
      show deriv (fun t => L i (Link.flip (ε i) t)) 0 = _
      simp [hε, Link.flip_true, deriv_comp_neg]
    have h4 : (mfderiv (𝓡∂ 2) (𝓡 3) f x (-b 0) : EuclideanSpace ℝ (Fin 3)) = -D (b 0) :=
      map_neg D _
    rw [h3, hγ0, hμν (mem_range_self x), h4] at h2
    change 0 < (Matrix.of ![(D (b 0)).ofLp, (D (b 1)).ofLp, (ν (f x)).ofLp]).det at h1
    simp [Matrix.det_fin_three] at h1 h2
    linarith
  exact ⟨μ, hμ⟩

end Checks.ArfLink
