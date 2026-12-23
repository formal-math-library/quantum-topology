/-
A pairing of coordinate-free suspension spectra that is not continuous on ordinary products.
-/
import Canon.Lemmas.ComplementaryLemmas.BoxProduct.Suspension
import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.Discontinuous

/-!
# A discontinuous pairing of coordinate-free suspension spectra

For the discrete spaces `ℕ` and `ℕ → ℕ`, the pairing `(v ∧ a, w ∧ b) ↦ (v, w) ∧ (a, b)` of the
levels of the suspension spectra at `ℝ` is not continuous on the ordinary product.

## Main statements

* `not_continuous_levelPairing`: the statement.
-/

open CategoryTheory OnePoint Topology
open ComplementaryLemmas.OrthogonalSmash (bijective_smash_plus isQuotientMap_smash_plus
  not_continuous_pairing)

noncomputable section

namespace ComplementaryLemmas.BoxProduct

/-- The coordinates of a vector of `ℝ ⊕ ℝ`. -/
def sumCoordinates : (Fin (1 + 1) → ℝ) ≃ₜ (realSum 1 1).carrier where
  toFun u := WithLp.toLp 2 (WithLp.toLp 2 fun i => u (Fin.castAdd 1 i),
    WithLp.toLp 2 fun i => u (Fin.natAdd 1 i))
  invFun z := Fin.append (WithLp.ofLp z.fst) (WithLp.ofLp z.snd)
  left_inv u := Fin.append_castAdd_natAdd
  right_inv z := WithLp.ofLp_injective 2 (Prod.ext
    (WithLp.ofLp_injective 2 (funext fun i => Fin.append_left _ _ i))
    (WithLp.ofLp_injective 2 (funext fun i => Fin.append_right _ _ i)))
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_pi fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      fun_prop
    · simp only [Fin.append_right]
      fun_prop

/-- For the discrete spaces `ℕ` and `ℕ → ℕ`, the pairing of the levels of the suspension spectra at
`ℝ` is not continuous for the ordinary product topology. -/
theorem not_continuous_levelPairing {μ : (suspension (TopCat.discrete.obj ℕ)).X (real 1) →
      (suspension (TopCat.discrete.obj (ℕ → ℕ))).X (real 1) →
        (suspension (TopCat.discrete.obj ℕ × TopCat.discrete.obj (ℕ → ℕ))).X (realSum 1 1)}
    (hμ₀ : μ ((suspension _).base _) ((suspension _).base _) = (suspension _).base _)
    (hμ : ∀ (v w : EuclideanSpace ℝ (Fin 1)) a b,
      μ (point (v : OnePoint _) a) (point (w : OnePoint _) b) =
        point ((WithLp.toLp 2 (v, w) : (realSum 1 1).carrier) : OnePoint _) (a, b)) :
    ¬ Continuous fun p : (suspension (TopCat.discrete.obj ℕ)).X (real 1) ×
      (suspension (TopCat.discrete.obj (ℕ → ℕ))).X (real 1) => μ p.1 p.2 := by
  have : DiscreteTopology (TopCat.discrete.obj ℕ) := ⟨rfl⟩
  have : DiscreteTopology (TopCat.discrete.obj (ℕ → ℕ)) := ⟨rfl⟩
  let e : OnePoint (Fin 1 → ℝ) ≃ₜ OnePoint (real 1).carrier :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toHomeomorph.onePointCongr
  have hp : ∀ {A : Type} [TopologicalSpace A] (a : A),
      Continuous fun v : OnePoint (Fin 1 → ℝ) => (point (e v) a : (suspension A).X (real 1)) :=
    fun a => continuous_quot_mk.comp (e.continuous.prodMk continuous_const)
  refine not_continuous_pairing (C := TopCat.discrete.obj ℕ × TopCat.discrete.obj (ℕ → ℕ))
    hp (point_infty (real 1)) hp (point_infty (real 1))
    (r := fun u c => point (sumCoordinates.onePointCongr u) c) (point_infty (realSum 1 1)) ?_ ?_ hμ₀
    (f := Prod.mk) (fun v w a b => (hμ _ _ a b).trans ?_) id id (N := fun c => c.2 c.1)
    fun _ _ => le_rfl
  · exact (isQuotientMap_smash_plus (∞ : OnePoint (realSum 1 1).carrier) _).comp
      (sumCoordinates.onePointCongr.prodCongr (Homeomorph.refl _)).isQuotientMap
  · have h := (bijective_smash_plus (realSum 1 1).carrier
      (TopCat.discrete.obj ℕ × TopCat.discrete.obj (ℕ → ℕ))).1.comp
        (Option.map_injective (sumCoordinates.injective.prodMap Function.injective_id))
    refine (congrArg Function.Injective (funext fun q => ?_)).mp h
    cases q <;> rfl
  · exact congrArg (fun z : (realSum 1 1).carrier =>
      point (z : OnePoint (realSum 1 1).carrier) (a, b))
      (sumCoordinates.apply_symm_apply (WithLp.toLp 2 (_, _))).symm

end ComplementaryLemmas.BoxProduct
