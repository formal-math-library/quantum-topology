/-
A theory on extended surfaces with the invariants of a category as closed values.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.ClassValue
import Canon.Bridge.Proofs.TQFT.Reconstruction.SurfaceTheory

/-!
# A theory with the invariants as closed values

A value of closed classes of weighted bordisms which is the invariant at weight zero and changes
with the weight by a phase gives, when it is positive and there are self-dual surfaces for it, a
theory with the invariants as numbers of closed bordisms of weight zero and numbers of the same
absolute value for all weights.

## Main results

* `ReshetikhinTuraev.exists_extendedTQFT_of_positive`: the theory.
-/

noncomputable section

open CategoryTheory MonoidalCategory BordismB
open scoped Manifold ContDiff ComplexConjugate

universe v u

namespace ReshetikhinTuraev

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The theory of a positive value.**  A multiplicative value of closed classes, conjugated by
the dagger, positive at every extended surface, a phase times itself at weight zero and there the
invariant, with self-dual surfaces that exhaust all extended surfaces and natural numbers as values
of their loops, gives a theory on extended surfaces with the invariants as numbers at weight zero
and absolute values independent of the weight. -/
theorem exists_extendedTQFT_of_positive {D : ℂ} {c : ℂ} (hc : c * conj c = 1)
    (τ : (𝟙_ Canon.ExtendedSurface ⟶ 𝟙_ Canon.ExtendedSurface) → ℂ)
    (hweight : ∀ (W : Canon.Bordism Canon.ExtendedSurface.empty.surface
        Canon.ExtendedSurface.empty.surface) (n : ℤ),
      τ ((⟨W, n⟩ : Canon.WeightedBordism Canon.ExtendedSurface.empty
          Canon.ExtendedSurface.empty).homMk) =
        c ^ n * τ ((⟨W, 0⟩ : Canon.WeightedBordism Canon.ExtendedSurface.empty
          Canon.ExtendedSurface.empty).homMk))
    (hid : τ (𝟙 _) = 1) (hcomp : ∀ f g, τ (f ≫ g) = τ f * τ g)
    (hdag : ∀ f, τ (Canon.ExtendedSurface.dag f) = conj (τ f))
    (hinv : ∀ W : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty, W.weight = 0 →
      IsInvariant ℂ θ D W.toBordismB.carrier W.toBordismB.orientation (τ W.closedClass))
    (hpos : ∀ A, Canon.ExtendedSurface.reversal.IsPositive τ A)
    (X : ℕ → Canon.ExtendedSurface) (cup : ∀ g, 𝟙_ Canon.ExtendedSurface ⟶ X g ⊗ X g)
    (hcup : ∀ g, Canon.ExtendedSurface.reversal.IsCup (cup g))
    (hobj : ∀ A, ∃ L : List ℕ, Nonempty (A ≅ Canon.MonoidalElbows.nest X L))
    (n : ℕ → ℕ) (hloop : ∀ g, τ (cup g ≫ Canon.ExtendedSurface.dag (cup g)) = n g) :
    ∃ (V : ExtendedSurface → ModuleCat.{0} ℂ) (Z : ExtendedTQFTB fun S => V S),
      (∀ W : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty, W.weight = 0 →
        IsInvariant ℂ θ D W.toBordismB.carrier W.toBordismB.orientation
          (Z.unit (Z.map W (Z.unit.symm 1)))) ∧
      ∀ W : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty,
        ‖Z.unit (Z.map W (Z.unit.symm 1))‖ =
          ‖Z.unit (Z.map (⟨W.toBordismB, 0⟩ : ExtendedBordismB ExtendedSurface.empty
            ExtendedSurface.empty) (Z.unit.symm 1))‖ := by
  obtain ⟨V, Z, -, hZ⟩ :=
    Canon.ExtendedSurface.exists_extendedTQFT X cup hcup hobj τ hid hcomp hdag n hloop hpos
  refine ⟨V, Z, fun W h0 => by rw [hZ]; exact hinv W h0, fun W => ?_⟩
  have hnorm : ‖c‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg c) zero_le_one, one_pow, ← Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_injective (by rw [← Complex.mul_conj, hc, Complex.ofReal_one])
  rw [hZ, hZ, ExtendedBordismB.closedClass_eq, ExtendedBordismB.closedClass_eq]
  refine (congrArg (‖·‖) (hweight W.toBordismB.toOther W.weight)).trans ?_
  rw [norm_mul, norm_zpow, hnorm, one_zpow, one_mul]
  rfl

end ReshetikhinTuraev

end
