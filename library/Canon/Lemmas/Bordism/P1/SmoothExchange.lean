/-
Smooth p₁-structures on the gluings of several pieces along one surface.
-/
import Canon.Lemmas.Bordism.P1.BicollarVector
import Canon.Lemmas.Bordism.P1.NormalPair
import Canon.Lemmas.Bordism.P1.SmoothGluing

/-!
# Smooth p₁-structures on the gluings of several pieces

Bordisms from surfaces without points to a surface `S` are glued to bordisms from `S` to surfaces
without points.  The p₁-structures of all the gluings are homotopic to smooth ones that agree on the
common pieces and that near `S` are the product of one p₁-structure of `S`.

## Main results

* `BordismB.P1Cobordism.exists_smooth_gluings`: the smooth p₁-structures.
-/

open scoped Manifold ContDiff
open Function Manifold

noncomputable section

namespace BordismB.P1Cobordism

variable {ι κ : Type*} {S : P1Surface} {M : ι → P1Surface} {N : κ → P1Surface}
  [∀ i, IsEmpty (M i).manifold.carrier] [∀ j, IsEmpty (N j).manifold.carrier]
  {X : ∀ i, P1Cobordism (M i) S} {Y : ∀ j, P1Cobordism S (N j)}
  {C : ∀ i j, P1Cobordism (M i) (N j)}
  {u : ∀ i j, (X i).bordism.carrier → (C i j).bordism.carrier}
  {f : ∀ i j, (Y j).bordism.carrier → (C i j).bordism.carrier}

/-- **Smooth p₁-structures on the gluings** of several pieces. -/
theorem exists_smooth_gluings (h : ∀ i j, (X i).IsGluing (Y j) (C i j) (u i j) (f i j)) :
    ∃ (γ : P1Lift S.manifold.orientation 1)
      (α : ∀ i, P1Lift (X i).bordism.orientation 0)
      (β : ∀ j, P1Lift (Y j).bordism.orientation 0)
      (δ : ∀ i j, P1Lift (C i j).bordism.orientation 0),
      (∀ j, ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.manifold.carrier, p.1.1 0 < ε →
        ∀ w : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p, (β j).toFun ((Y j).bordism.inCollar p)
          (0, mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) (Y j).bordism.inCollar p w) =
            γ.toFun p.2 (fun _ => w.1 0, w.2)) ∧
      ∀ i j, (C i j).p1Structure.Homotopic (δ i j) ∧
        (P1Lift.IsSmoothFamily fun _ : ℝ => δ i j) ∧
        (∀ (w : (X i).bordism.carrier) (v : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) w),
          (δ i j).toFun (u i j w) (v.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) (u i j) w v.2) =
            (α i).toFun w v) ∧
        ∀ (w : (Y j).bordism.carrier) (v : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) w),
          (δ i j).toFun (f i j w) (v.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) (f i j) w v.2) =
            (β j).toFun w v := by
  obtain ⟨H, hH, hH0, hH1⟩ := P1Lift.Smoothing.exists_path_smooth S.p1Structure
  choose K₁ hK₁ hK₁0 hK₁1 _ hK₁S ε₁ hε₁ _ hK₁ε using fun i => (X i).exists_smooth_ends
    (HM := fun _ => (M i).p1Structure) ((M i).p1Structure.continuous_toFun.comp continuous_snd) rfl
    (fun q => isEmptyElim q.2.proj) hH hH0 hH1
  choose K₂ hK₂ hK₂0 hK₂1 hK₂S _ ε₂ hε₂ hK₂ε _ using fun j => (Y j).exists_smooth_ends hH hH0 hH1
    (HN := fun _ => (N j).p1Structure) ((N j).p1Structure.continuous_toFun.comp continuous_snd) rfl
    fun q => isEmptyElim q.2.proj
  choose hg φ hφ hφ₁ hφ₂ using h
  choose K hK hK0 hK1 hKu hKf using fun i j => (hg i j).exists_smooth_path (φ := φ i j) (H := H)
    (K₁ := K₁ i) (K₂ := K₂ j) (fun w v => by rw [hφ₁, hK₁0]) (fun w v => by rw [hφ₂, hK₂0])
    (hK₁ i) (hK₂ j) (hK₁1 i) (hK₂1 j) hH1 (hK₁S i) (hK₂S j) ⟨ε₁ i, hε₁ i, hK₁ε i⟩
    ⟨ε₂ j, hε₂ j, hK₂ε j⟩
  refine ⟨H 1, fun i => K₁ i 1, fun j => K₂ j 1, fun i j => K i j 1,
    fun j => ⟨ε₂ j, hε₂ j, hK₂ε j⟩, fun i j => ⟨P1Lift.homotopic_equivalence.trans (hφ i j)
      ⟨K i j, hK0 i j, rfl, hK i j, fun t x hx => ?_⟩, P1Lift.isSmoothFamily_const_iff.2
        (hK1 i j), hKu i j 1, hKf i j 1⟩⟩
  rcases (C i j).bordism.boundary_eq.le hx with ⟨q, -, -⟩ | ⟨q, -, -⟩ <;> exact isEmptyElim q.2

end BordismB.P1Cobordism

end
