import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.HomotopyLifting
import Canon.Lemmas.CobordismProgram.StrictLifts.FrameSpace

/-!
# Strict lifts through a Serre fibration and bundle maps

Let `θ` be a Serre fibration.  A family over a simplex of submanifolds with bundle maps to `θ*γ_d`,
which has strict lifts through `θ` over the boundary, is deformed to a family with strict lifts,
relative to the boundary.

## Main results

* `CobordismProgram.Topological.exists_deformation`
-/

open CobordismProgram.Theta FurtherTheorems.TangentialFibration TopCat unitInterval WeakEquivalence

noncomputable section

namespace CobordismProgram.Topological

variable {d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, infiniteGrassmannian d)}

/-- The isomorphisms along lifted paths deform a family of points of the space of frames, over
`BO(d)`, to points of `X`. -/
theorem exists_toFrames_homotopy {Z : Type*} [TopologicalSpace Z] {e : C(Z, FrameSpace θ)}
    {Q : C(Z × I, X)} {l : ∀ p : Z × I, (θ (e p.1).1.1).1 ≃ₗ[ℝ] (θ (Q p)).1}
    (hl : ∀ z w, (l (z, 1) w : ℕ →₀ ℝ) = frameEquiv θ (e z) w)
    (hc : ∀ m n, Continuous fun p ↦ (frameEquiv θ (e p.1) ((l p).symm ⟨projColumn (θ (Q p)) m,
        (projColumn_spec _ m).1⟩) : ℕ →₀ ℝ) n) :
    (∀ z, θ (Q (z, 1)) = frames θ (e z)) ∧ ∃ H : C(Z × I, FrameSpace θ),
      (∀ z t, frames θ (H (z, t)) = frames θ (e z)) ∧ (∀ z, H (z, 1) = toFrames θ (Q (z, 1))) ∧
        ∀ p, Q p = (e p.1).1.1 → (∀ w, (l p w : ℕ →₀ ℝ) = w) → H p = e p.1 := by
  have h₁ : ∀ z, θ (Q (z, 1)) = frames θ (e z) := fun z ↦
    StrictLifts.eq_of_coe_eq (l (z, 1)) _ (hl z)
  refine ⟨h₁, ⟨fun p ↦ frameOf θ (Q p) (θ (Q p)) (frames θ (e p.1)) rfl
    ((l p).symm.trans (frameEquiv θ (e p.1))), Continuous.subtype_mk (Q.continuous.prodMk
      (((frames θ).continuous.comp (e.continuous.comp continuous_fst)).prodMk
        (continuous_pi fun m ↦ continuous_pi fun n ↦ hc m n))) _⟩, fun _ _ ↦ rfl, fun z ↦ ?_,
          fun p hQ hp ↦ ?_⟩
  · refine Subtype.ext (Prod.ext rfl (Prod.ext (h₁ z).symm (funext fun m ↦ ?_)))
    refine congrArg DFunLike.coe ((hl z _).symm.trans ?_)
    exact congrArg Subtype.val ((l (z, 1)).apply_symm_apply _)
  · refine Subtype.ext (Prod.ext hQ (Prod.ext rfl (funext fun m ↦ ?_)))
    refine Eq.trans ?_ (frameEquiv_projColumn θ (e p.1) m)
    refine congrArg (fun w ↦ ⇑(frameEquiv θ (e p.1) w : ℕ →₀ ℝ))
      ((LinearEquiv.symm_apply_eq _).2 ?_)
    exact Subtype.ext ((congrArg (fun x ↦ projColumn (θ x) m) hQ).trans
      (hp ⟨projColumn (θ (e p.1).1.1) m, (projColumn_spec _ m).1⟩).symm)

/-- **Bundle maps deform to strict lifts.**  A continuous family of points of the space of frames
on the total space of a family of submanifolds is deformed over `BO(d)` to points of `X`, fixing
what comes from `X` over the boundary of the simplex. -/
theorem exists_deformation {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {k l : ℕ} {S : Set (V × stdSimplex ℝ (Fin (l + 1)))}
    (hS : Canon.Bordism.IsFibrewiseSubmanifold k S) (hcl : IsClosed S) (hθ : θ.IsSerreFibration)
    (e : C(S, FrameSpace θ))
    (he : ∀ q : S, q.1.2 ∈ simplexBoundary l → e q ∈ Set.range (toFrames θ)) :
    ∃ (f : C(S, X)) (H : C(S × I, FrameSpace θ)), (∀ q, θ (f q) = frames θ (e q)) ∧
      (∀ q t, frames θ (H (q, t)) = frames θ (e q)) ∧ (∀ q, H (q, 0) = e q) ∧
        (∀ q, H (q, 1) = toFrames θ (f q)) ∧
          ∀ q : S, q.1.2 ∈ simplexBoundary l → ∀ t, H (q, t) = e q := by
  have hid : ∀ q : S, q.1.2 ∈ simplexBoundary l → ∀ w, (frameEquiv θ (e q) w : ℕ →₀ ℝ) = w :=
    fun q hq ↦ by
      obtain ⟨x, hx⟩ := he q hq
      rw [← hx, frameEquiv_toFrames]
      exact fun _ ↦ rfl
  let ρ (q : S) : ℝ := ∏ i, q.1.2.1 i
  have hρ : Continuous ρ := continuous_finsetProd _ fun i _ ↦ (continuous_apply i).comp
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  have hρ₀ : ∀ q, ρ q = 0 ↔ q.1.2 ∈ simplexBoundary l := fun q ↦
    Finset.prod_eq_zero_iff.trans (exists_congr fun i ↦ and_iff_right (Finset.mem_univ i))
  obtain ⟨P, l, hl, hc⟩ := exists_blend (Y := S × I) (W := fun p ↦ θ (e p.1).1.1)
    (V := fun p ↦ frames θ (e p.1)) (by fun_prop) (by fun_prop) (fun p ↦ frameEquiv θ (e p.1))
    (fun m n ↦ by
      simp only [frameEquiv_projColumn]
      fun_prop) (t := fun p ↦ p.2) (s := fun p ↦ ρ p.1 * (p.2 * (1 - p.2))) (by fun_prop)
    (by fun_prop) fun p ↦ (ne_or_eq _ _).imp_right fun h ↦ ⟨h, by
      rcases mul_eq_zero.1 h with h | h
      · exact .inr (.inr (hid _ ((hρ₀ _).1 h)))
      · exact (mul_eq_zero.1 h).imp_right fun h ↦ .inl (sub_eq_zero.1 h).symm⟩
  have hl₀ : ∀ q w, (l (q, 0) w : ℕ →₀ ℝ) = w := fun q w ↦ (hl (q, 0) w).trans (by simp [blend])
  have hlb : ∀ q : S, q.1.2 ∈ simplexBoundary _ → ∀ t w, (l (q, t) w : ℕ →₀ ℝ) = w :=
    fun q hq t w ↦ (hl (q, t) w).trans (by
      simp [blend, (hρ₀ q).2 hq, hid q hq, ← add_smul])
  have hP : ∀ p, (∀ w, (l p w : ℕ →₀ ℝ) = w) → P p = θ (e p.1).1.1 := fun p hp ↦
    StrictLifts.eq_of_coe_eq (l p) (.refl ℝ _) hp
  obtain ⟨Q, hQ₀, hQ, hQb⟩ := exists_homotopy_lift hS hcl hθ ⟨fun q ↦ (e q).1.1, by fun_prop⟩ P
    (fun q ↦ hP _ (hl₀ q)) fun q hq t ↦ (hP _ (hlb q hq t)).trans (hP _ (hl₀ q)).symm
  obtain rfl : θ.comp Q = P := ContinuousMap.ext hQ
  obtain ⟨h₁, H, hH, hH₁, hH₀⟩ := exists_toFrames_homotopy (e := e) (l := l)
    (fun q w ↦ (hl (q, 1) w).trans (by simp [blend])) hc
  exact ⟨⟨fun q ↦ Q (q, 1), by fun_prop⟩, H, h₁, hH, fun q ↦ hH₀ (q, 0) (hQ₀ q) (hl₀ q), hH₁,
    fun q hq t ↦ hH₀ (q, t) (hQb q hq t) (hlb q hq t)⟩

end CobordismProgram.Topological
