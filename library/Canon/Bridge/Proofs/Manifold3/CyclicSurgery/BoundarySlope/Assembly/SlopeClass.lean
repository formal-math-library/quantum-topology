/-
A Dehn filling along a curve is a Dehn filling along the straight circle of its class.
-/
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.TorusExtension
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Straight.InFilling
import Canon.Lemmas.Manifold3.DehnFillingUnique

/-!
# Fillings and slope classes

The gluing map of a filling along a curve of the class `(a, b)` of an embedded torus differs from
a linear one of that class by a homeomorphism of the torus keeping the class of the meridian.  That
extends over the solid torus, so the same space is a filling along the straight circle.

## Main results

* `Manifold3.IsDehnFilling.monomial_of_homotopic`
-/

open Set Metric Topology

noncomputable section

namespace Manifold3

/-- A coprime pair is the first column of an invertible integer matrix. -/
theorem exists_unit_matrix_fst_column {a b : ℤ} (hab : IsCoprime a b) :
    ∃ U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ, (U : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = a ∧
      (U : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = b := by
  obtain ⟨u, v, huv⟩ := hab
  refine ⟨⟨!![a, -v; b, u], !![u, v; -b, a], ?_, ?_⟩, rfl, rfl⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;>
      first | linear_combination huv | linear_combination -huv | ring

/-- **A filling depends on the class of its slope.** A filling along a curve of an embedded torus
homotopic in the torus to the straight circle `±(a, b)` is a filling along that circle. -/
theorem IsDehnFilling.monomial_of_homotopic {M : Type*} [TopologicalSpace M] {W : Type*}
    [TopologicalSpace W] {τ : C(Circle × Circle, M)} (hτ : IsEmbedding τ)
    {δ : C(Circle, Circle × Circle)} {a b : ℤ} (hab : IsCoprime a b)
    (hδ : δ.Homotopic ⟨fun u => (u ^ a, u ^ b), by fun_prop⟩ ∨
      δ.Homotopic ⟨fun u => (u ^ (-a), u ^ (-b)), by fun_prop⟩)
    (hW : IsDehnFilling M (fun _ : Unit => range τ) (fun _ u => τ (δ u)) W) :
    IsDehnFilling M (fun _ : Unit => range τ) (fun _ u => τ (u ^ a, u ^ b)) W := by
  obtain ⟨hM, hcomp, j, g, hj, hg, hdis, hcov, hint, hbd, hmer⟩ := hW
  have hrange : range (g () ∘ torusToSolidTorus) = j '' range τ := by
    rw [range_comp, range_torusToSolidTorus]
    exact hbd ()
  obtain ⟨e, he⟩ := exists_homeomorph_of_range_eq_image
    ((hg ()).isEmbedding.comp isEmbedding_torusToSolidTorus) hj.isEmbedding hrange
  let φ : Circle × Circle ≃ₜ Circle × Circle := e.trans hτ.toHomeomorph.symm
  have hφ : ∀ p, g () (torusToSolidTorus p) = j (τ (φ p)) := fun p => by
    have h : τ (φ p) = (e p : M) :=
      congrArg Subtype.val (hτ.toHomeomorph.apply_symm_apply (e p))
    rw [h, he]
    rfl
  have hδφ : (φ : C(Circle × Circle, Circle × Circle)).comp Torus.loopFst = δ :=
    ContinuousMap.ext fun u => hτ.injective (hj.injective ((hφ (u, 1)).symm.trans (hmer () u)))
  obtain ⟨U, hU0, hU1⟩ := exists_unit_matrix_fst_column hab
  let B : Matrix (Fin 2) (Fin 2) ℤ := ((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :)
  have hB : B * U = 1 := U.inv_mul
  have hB' : B 1 0 * a + B 1 1 * b = 0 := by
    have := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℤ => C 1 0) hB
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hU0, hU1] using this
  obtain ⟨c, d, hδ, hB'⟩ : ∃ c d : ℤ, δ.Homotopic ⟨fun u => (u ^ c, u ^ d), by fun_prop⟩ ∧
      B 1 0 * c + B 1 1 * d = 0 :=
    hδ.elim (fun h => ⟨a, b, h, hB'⟩) fun h => ⟨-a, -b, h, by linear_combination -hB'⟩
  obtain ⟨σ, hσ⟩ := CompressibleTorus.exists_homeomorph_extension_of_degree_eq_zero
    (φ.trans (Torus.monomialHomeo U).symm) (by
      have h : (ContinuousMap.snd.comp ((((φ.trans (Torus.monomialHomeo U).symm :
            Circle × Circle ≃ₜ Circle × Circle)) :
            C(Circle × Circle, Circle × Circle)).comp Torus.loopFst)).Homotopic
          ⟨fun u : Circle => u ^ (B 1 0 * c + B 1 1 * d), by fun_prop⟩ := by
        have h1 : ((Torus.monomialMap B).comp δ).Homotopic _ :=
          (ContinuousMap.Homotopic.refl _).comp hδ
        rw [CyclicSurgery.monomialMap_comp_loop B (c, d)] at h1
        rw [← hδφ] at h1
        exact (ContinuousMap.Homotopic.refl ContinuousMap.snd).comp h1
      rw [Circle.degree_eq_of_homotopic h, Circle.degree_zpow, hB'])
  have hσ' : ∀ p, σ (torusToSolidTorus p) =
      torusToSolidTorus ((Torus.monomialHomeo U).symm (φ p)) := fun p => hσ p.1 p.2
  refine ⟨hM, hcomp, j, fun _ => g () ∘ σ.symm, hj,
    fun _ => (hg ()).comp σ.symm.isClosedEmbedding,
    fun i k hik => absurd (Subsingleton.elim i k) hik, ?_, ?_, ?_, fun _ u => ?_⟩
  · rw [← hcov]
    exact congrArg (range j ∪ ·) (iUnion_congr fun _ => σ.symm.surjective.range_comp _)
  · intro i
    rw [σ.symm.surjective.range_comp]
    exact hint ()
  · intro i
    rw [← hbd (), image_comp]
    congr 1
    rw [← range_torusToSolidTorus, ← range_comp]
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨φ.symm (Torus.monomialHomeo U p), (σ.symm_apply_eq.2 (by
        rw [hσ', Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply])).symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(Torus.monomialHomeo U).symm (φ p), σ.symm_apply_eq.2 (hσ' p).symm⟩
  · have hm : σ.symm (solidTorusMeridian u) =
        torusToSolidTorus (φ.symm (Torus.monomialHomeo U (u, 1))) := σ.symm_apply_eq.2 (by
      rw [hσ', Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
      rfl)
    show g () (σ.symm (solidTorusMeridian u)) = _
    rw [hm, hφ, Homeomorph.apply_symm_apply, Torus.monomialHomeo_apply, Torus.monomialMap_apply,
      hU0, hU1]
    simp

end Manifold3

end
