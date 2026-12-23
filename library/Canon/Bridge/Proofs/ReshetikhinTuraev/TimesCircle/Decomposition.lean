/-
A surface times the circle is presented by the model link of its handles.
-/
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.FibredTube
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.PresentationExists
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleReparam

/-!
# A surface times the circle is presented by the model link of its handles

An oriented product of the standard surface of genus `g` with the circle is the mapping torus of
the identity, and so a Seifert decomposition without cores.  Its model link, without chains,
presents it.

## Main results

* `Canon.StandardCollar.isOrientedTube_disc`: the product over a disc of the surface.
* `Canon.StandardCollar.exists_seifertModel_isPresentedBy`: the presentation.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Real

namespace Canon.StandardCollar

variable {g : ℕ} {M : ClosedOrientedManifold 3}
  (d : ((surface g).carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ M.carrier)
  (hd : IsOrientationPreserving ((surface g).orientation.prod TQFT.circleOrientation)
    M.orientation d)

include hd

/-- The product with the circle is the mapping torus of the identity. -/
theorem isMappingTorusProjection_refl :
    IsMappingTorusProjection (Diffeomorph.refl (𝓡 2) (surface g).carrier ∞)
      fun q => d (q.1, Circle.exp (2 * π * q.2)) := by
  let σ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ)
      (Units.mk0 (2 * π) (by positivity))).toDiffeomorph
  have hσ : ∀ t, σ t = 2 * π * t := fun t => rfl
  have hl : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (Circle.exp ∘ σ) := fun t =>
    (σ.isLocalDiffeomorph t).comp _ _ (TQFT.isLocalDiffeomorph_circleExp _)
  have ho : IsOrientationPreserving ManifoldOrientation.real TQFT.circleOrientation
      (Circle.exp ∘ σ) := fun t =>
    PreservesOrientationAt.comp (TQFT.isOrientationPreserving_circleExp _)
      (preservesOrientationAt_line_of_deriv_pos (by
        rw [show (σ : ℝ → ℝ) = fun t => 2 * π * t from funext hσ]
        simp
        positivity))
      (contMDiff_circleExp.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
      (σ.contMDiff.mdifferentiableAt (by simp))
  refine ⟨fun m => ?_, fun q => ?_, ?_, fun x y t s => ?_⟩
  · obtain ⟨t, ht⟩ := Circle.exp_surjective (d.symm m).2
    refine ⟨((d.symm m).1, t / (2 * π)), ?_⟩
    show d _ = m
    rw [mul_div_cancel₀ _ (by positivity), ht]
    exact d.apply_symm_apply m
  · exact (((Diffeomorph.refl (𝓡 2) (surface g).carrier ∞).isLocalDiffeomorph q.1).prodMap
      (hl q.2)).comp _ _ (d.isLocalDiffeomorph _)
  · have hdd : MDifferentiable ((𝓡 2).prod (𝓡 1)) (𝓡 3) d :=
      d.contMDiff.mdifferentiable (by simp)
    have hem : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 1) (Circle.exp ∘ σ) :=
      hl.contMDiff.mdifferentiable (by simp)
    have hid : MDifferentiable (𝓡 2) (𝓡 2) (id : (surface g).carrier → (surface g).carrier) :=
      mdifferentiable_id
    have hp : IsOrientationPreserving ((surface g).orientation.prod ManifoldOrientation.real)
        ((surface g).orientation.prod TQFT.circleOrientation)
        (Prod.map (id : (surface g).carrier → (surface g).carrier) (Circle.exp ∘ σ)) :=
      (isOrientationPreserving_id _).prodMap ho hid hem
    exact hd.comp hp hdd (hid.prodMap hem)
  · have h1 : ∀ n : ℤ, (((Diffeomorph.refl (𝓡 2) (surface g).carrier ∞).toEquiv :
        Equiv.Perm (surface g).carrier) ^ n) x = x := fun n => by
      rw [show ((Diffeomorph.refl (𝓡 2) (surface g).carrier ∞).toEquiv :
        Equiv.Perm (surface g).carrier) = 1 from rfl, one_zpow]
      rfl
    simp only [h1]
    show d (x, Circle.exp (2 * π * t)) = d (y, Circle.exp (2 * π * s)) ↔ _
    refine d.injective.eq_iff.trans ?_
    rw [Prod.mk.injEq, Circle.exp_eq_exp]
    refine ⟨fun ⟨e, n, hn⟩ => ⟨-n, e, ?_⟩, fun ⟨n, e, hn⟩ => ⟨e, -n, ?_⟩⟩
    · push_cast
      refine mul_left_cancel₀ (show (2 : ℝ) * π ≠ 0 by positivity) ?_
      linarith
    · push_cast
      rw [← hn]
      ring

/-- Over a positive disc of the surface the product with the circle is an oriented tube. -/
theorem isOrientedTube_disc {c : ℂ → (surface g).carrier}
    (hc : IsPositiveDiscChart (surface g) c) :
    IsOrientedTube M.orientation (range fun z => d (c 0, z)) fun x => d (c x.2, x.1) := by
  refine (isMappingTorusProjection_refl d hd).isOrientedTube (τ := fun x => d (c x.2, x.1))
    (fun a b h => Prod.ext (congrArg Prod.snd (d.injective h))
      (hc.injective (congrArg Prod.fst (d.injective h)))) fun p => ?_
  let A : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    ((2 * π)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)
  refine ⟨c, A, hc, .of_forall fun q => A.contDiff.contDiffAt, ?_, .of_forall fun q => ?_⟩
  · rw [A.fderiv]
    refine det_pos_of_apply_zero_prod (A := ContinuousLinearMap.id ℝ ℂ) (fun u => by simp [A])
      ?_ ?_ (.inr ?_)
    · simp [ContinuousLinearMap.det]
    · simp [A]
      positivity
    · simp [A]
  · show d (c q.2, Circle.exp q.1) = d (c q.2, Circle.exp (2 * π * ((2 * π)⁻¹ * q.1)))
    rw [mul_inv_cancel_left₀ (by positivity)]

/-- **A surface times the circle is presented by the model link of its handles.** -/
theorem exists_seifertModel_isPresentedBy :
    ∃ (L : SpatialFramedLink) (e : Fin (seifertStrands [] g) ≃ Fin L.numComponents),
      L.IsSeifertModel [] g e ∧ M.IsPresentedBy L := by
  let D : SeifertDecomposition M :=
    { genus := g
      count := 0
      p := Fin.elim0
      q := Fin.elim0
      a := Fin.elim0
      b := Fin.elim0
      chart := Fin.elim0
      trivialisation := d
      tube := Fin.elim0
      p_pos := fun i => i.elim0
      det_eq_one := fun i => i.elim0
      eulerNumber_eq_zero := by simp
      isPositiveDiscChart := fun i => i.elim0
      disjoint_chart := fun i => i.elim0
      injOn := d.injective.injOn
      isOrientedTube_trivialisation := fun c hc _ => isOrientedTube_disc d hd hc
      isOrientedTube := fun i => i.elim0
      tube_eq := fun i => i.elim0
      core_notMem := fun i => i.elim0
      disjoint_core := fun i => i.elim0
      cover := eq_univ_of_forall fun m =>
        .inl ⟨d.symm m, ⟨fun ⟨i, _⟩ => i.elim0, mem_univ _⟩, d.apply_symm_apply m⟩ }
  obtain ⟨cs, hlen, L, e, hL, hP, -⟩ := D.exists_seifertModel_isPresentedBy
  obtain rfl : cs = [] := List.length_eq_zero_iff.1 hlen
  exact ⟨L, e, hL, hP⟩

end Canon.StandardCollar

end
