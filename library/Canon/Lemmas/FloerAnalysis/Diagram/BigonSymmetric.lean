/-
The bigon in the first symmetric product of the plane: generators, classes and level counts.
-/
import Canon.HeegaardFloer.Holomorphic.Flavour
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.Lemmas.HeegaardFloer.BigonDifferential
import Canon.Lemmas.HeegaardFloer.CoefficientDiffeomorph
import Canon.Lemmas.HeegaardFloer.ComplexTransport

/-!
# The bigon in the first symmetric product of the plane

The real axis and the unit circle without `-i`, as curves of the Riemann surface `ℂ`, have two
generators in `Sym¹(ℂ)`, the classes of `-1` and `1`.  For each class of Whitney disks between
generators the Maslov index is the difference of the heights `-1 ↦ 1`, `1 ↦ 0`, and the
multiplicity at a point beside the bigon is zero.
With the complex structure, `-1` has one counted disk to `1`, at the multiplicity of the bigon,
and there is no other.

## Main results

* `FloerAnalysis.BigonSymmetric.maslov_eq`, `multiplicity_eq_off`: index and multiplicity.
* `FloerAnalysis.BigonSymmetric.levelCount_eq`: the counts.
-/

open scoped Manifold ContDiff

open Complex HeegaardFloer HeegaardFloer.PlaneModel

noncomputable section

namespace FloerAnalysis.BigonSymmetric

/-- The real axis, as a family of one curve. -/
abbrev axisCurve : Fin 1 → Set ℂ := fun _ => {w : ℂ | w.im = 0}

/-- The unit circle without `-i`, as a family of one curve. -/
abbrev circleCurve : Fin 1 → Set ℂ := fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}

/-- The generators in `Sym¹(ℂ)`. -/
abbrev Gen : Type := ↥(torus axisCurve ∩ torus circleCurve)

/-- The plane and its first symmetric product. -/
abbrev Φ : (Fin 1 → ℂ) ≃ₘ^ω⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯ SymmetricProductSpace ℂ 1 :=
  CoefficientDiffeomorph.plane ω

/-- The generators of the plane as those of the symmetric product. -/
def genEquiv : ↥(realAxisTorus ∩ puncturedCircleTorus) ≃ Gen :=
  ComplexTransport.generatorEquiv Φ.toEquiv (CoefficientDiffeomorph.plane_apply ω) axisCurve
    circleCurve

/-- The generator `-1`. -/
def minusGen : Gen := genEquiv genMinus

/-- The generator `1`. -/
def plusGen : Gen := genEquiv genPlus

/-- The two generators differ. -/
theorem minusGen_ne_plusGen : minusGen ≠ plusGen := fun h =>
  genMinus_ne_genPlus (genEquiv.injective h)

/-- There are no other generators. -/
theorem eq_minusGen_or_eq_plusGen (x : Gen) : x = minusGen ∨ x = plusGen := by
  obtain ⟨x, rfl⟩ := genEquiv.surjective x
  exact (eq_genMinus_or_eq_genPlus x).imp (congrArg genEquiv) (congrArg genEquiv)

open Classical in
/-- The heights of the generators: `-1` lies one above `1`. -/
def height (x : Gen) : ℤ := if x = minusGen then 1 else 0

/-- The height of `-1`. -/
@[simp]
theorem height_minusGen : height minusGen = 1 := if_pos rfl

/-- The height of `1`. -/
@[simp]
theorem height_plusGen : height plusGen = 0 := if_neg minusGen_ne_plusGen.symm

/-- The classes of the plane as those of the symmetric product. -/
def classes (x y : ↥(realAxisTorus ∩ puncturedCircleTorus)) :
    WhitneyClass realAxisTorus puncturedCircleTorus (x : Fin 1 → ℂ) y ≃
      WhitneyClass (torus axisCurve) (torus circleCurve)
        (genEquiv x : SymmetricProductSpace ℂ 1) (genEquiv y) :=
  MaslovTransport.classEquiv Φ.toHomeomorph (CoefficientDiffeomorph.plane_apply ω) axisCurve
    circleCurve (x : Fin 1 → ℂ) y

/-- The Maslov index of a class is the difference of the heights. -/
theorem maslov_eq (x y : Gen)
    (φ : WhitneyClass (torus axisCurve) (torus circleCurve) (x : SymmetricProductSpace ℂ 1) y)
    (μ : ℤ) (h : HasClassMaslovIndex SymmetricProductSpace.mk axisCurve circleCurve φ μ) :
    μ = height x - height y := by
  obtain ⟨u, rfl⟩ := genEquiv.surjective x
  obtain ⟨v, rfl⟩ := genEquiv.surjective y
  obtain ⟨ψ, rfl⟩ := (classes u v).surjective φ
  replace h := (ComplexTransport.hasClassMaslovIndex_classEquiv_iff Φ
    (CoefficientDiffeomorph.plane_apply ω) axisCurve circleCurve ψ μ).1 h
  rcases eq_genMinus_or_eq_genPlus u with rfl | rfl <;>
    rcases eq_genMinus_or_eq_genPlus v with rfl | rfl
  · rw [(hasClassMaslovIndex_same_iff (-1) ψ μ).1 h, sub_self]
  · rw [(hasClassMaslovIndex_bigon_iff ψ μ).1 h]
    exact (congrArg₂ (· - ·) height_minusGen height_plusGen).symm
  · obtain ⟨U, hU, -, hμ⟩ := h
    rw [(hasMaslovIndex_iff_neg_one_of_isWhitneyDisk hU).1 hμ]
    exact (congrArg₂ (· - ·) height_plusGen height_minusGen).symm
  · rw [(hasClassMaslovIndex_same_iff 1 ψ μ).1 h, sub_self]

/-- Beside the bigon every multiplicity is zero. -/
theorem multiplicity_eq_off {z : ℂ} (hz : ‖z‖ < 1 ∧ z.im < 0 ∨ 1 < ‖z‖ ∧ z.im ≠ 0) (x y : Gen)
    (φ : WhitneyClass (torus axisCurve) (torus circleCurve) (x : SymmetricProductSpace ℂ 1) y)
    (k : ℤ) (h : HasClassMultiplicity SymmetricProductSpace.mk axisCurve circleCurve z φ k) :
    k = 0 := by
  obtain ⟨u, rfl⟩ := genEquiv.surjective x
  obtain ⟨v, rfl⟩ := genEquiv.surjective y
  obtain ⟨ψ, rfl⟩ := (classes u v).surjective φ
  replace h := (ComplexTransport.hasClassMultiplicity_classEquiv_iff Φ.toHomeomorph
    (CoefficientDiffeomorph.plane_apply ω) axisCurve circleCurve z ψ k).1 h
  rcases eq_genMinus_or_eq_genPlus u with rfl | rfl <;>
    rcases eq_genMinus_or_eq_genPlus v with rfl | rfl <;>
    exact eq_zero_of_hasClassMultiplicity_of_off hz h

open Classical in
/-- With the complex structure the one counted disk runs from `-1` to `1`, at the multiplicity
`m ≥ 0` of the bigon. -/
theorem levelCount_eq {z : ℂ} {m : ℤ} (hm : 0 ≤ m)
    (hz : ∀ k : ℤ, HasClassMultiplicity (fun p : Fin 1 → ℂ => p) axisCurve circleCurve z
      bigonClass k ↔ k = m) (x y : Gen) (n : ℤ) :
    levelCount SymmetricProductSpace.mk axisCurve circleCurve z
        (complexStructurePath (SymmetricProductSpace ℂ 1)) (x : SymmetricProductSpace ℂ 1) y n =
      if x = minusGen ∧ y = plusGen ∧ n = m then 1 else 0 := by
  obtain ⟨u, rfl⟩ := genEquiv.surjective x
  obtain ⟨v, rfl⟩ := genEquiv.surjective y
  unfold levelCount
  by_cases hn : n < 0
  · rw [if_pos hn]
    exact (if_neg fun h : _ ∧ _ ∧ n = m => not_lt.2 hm (h.2.2 ▸ hn)).symm
  have e : ∀ P : WhitneyClass (torus axisCurve) (torus circleCurve)
      (genEquiv u : SymmetricProductSpace ℂ 1) (genEquiv v) → Prop,
      diskCount SymmetricProductSpace.mk axisCurve circleCurve
          (complexStructurePath (SymmetricProductSpace ℂ 1))
          (genEquiv u : SymmetricProductSpace ℂ 1) (genEquiv v) P =
        diskCount (fun p : Fin 1 → ℂ => p) axisCurve circleCurve standardStructure
          (u : Fin 1 → ℂ) v fun ψ => P (classes u v ψ) := fun P =>
    ComplexTransport.diskCount_classEquiv Φ (CoefficientDiffeomorph.plane_apply ω) axisCurve
      circleCurve (ModuliTransport.intertwines_smul_I _) (u : Fin 1 → ℂ) v fun _ => Iff.rfl
  rw [if_neg hn]
  refine (e _).trans ?_
  have hM : ∀ ψ μ, HasClassMaslovIndex SymmetricProductSpace.mk axisCurve circleCurve
      (classes u v ψ) μ ↔ HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) axisCurve circleCurve ψ μ :=
    fun ψ μ => ComplexTransport.hasClassMaslovIndex_classEquiv_iff Φ
      (CoefficientDiffeomorph.plane_apply ω) axisCurve circleCurve ψ μ
  have hK : ∀ ψ k, HasClassMultiplicity SymmetricProductSpace.mk axisCurve circleCurve z
      (classes u v ψ) k ↔
        HasClassMultiplicity (fun p : Fin 1 → ℂ => p) axisCurve circleCurve z ψ k :=
    fun ψ k => ComplexTransport.hasClassMultiplicity_classEquiv_iff Φ.toHomeomorph
      (CoefficientDiffeomorph.plane_apply ω) axisCurve circleCurve z ψ k
  simp only [minusGen, plusGen, genEquiv.injective.eq_iff]
  rcases eq_genMinus_or_eq_genPlus u with rfl | rfl <;>
    rcases eq_genMinus_or_eq_genPlus v with rfl | rfl
  · rw [if_neg fun h => genMinus_ne_genPlus h.2.1]
    exact diskCount_same _ _
  · by_cases hnm : n = m
    · subst hnm
      rw [if_pos ⟨rfl, rfl, rfl⟩]
      exact diskCount_bigon_of_pos
        ⟨fun μ hμ => (hasClassMaslovIndex_bigon_iff bigonClass μ).1 ((hM _ μ).1 hμ),
          fun k => (hK _ k).trans (hz k)⟩
    · rw [if_neg fun h => hnm h.2.2]
      exact diskCount_bigon_of_neg fun hP => hnm ((hz n).1 ((hK _ n).1 ((hP.2 n).2 rfl)))
  · rw [if_neg fun h => genMinus_ne_genPlus h.1.symm]
    exact diskCount_reversed _
  · rw [if_neg fun h => genMinus_ne_genPlus h.1.symm]
    exact diskCount_same _ _

end FloerAnalysis.BigonSymmetric

end
