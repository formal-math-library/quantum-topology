/-
Representatives of discs changed to frames for a moving complex structure.
-/
import Canon.Lemmas.FloerApplications.Signs.Moving.AdaptedFields

/-!
# Adapted representatives

An adapted field changes a framed representative of a class of discs to one over the same class
which, carried by the diffeomorphism, is a framed representative for the frames of the image tori.
Its operator is the normal form of its potential, which has moving ends, and its sign is that of the
potential.

## Main results

* `FarFloer.Signs.exists_movingPotential`: potentials whose ends move.
* `FarFloer.Signs.IsAdaptedField.isFramedRep`: the carried representative is framed.
* `FarFloer.Signs.IsAdaptedField.isOver`: the changed one lies over the class.
* `FarFloer.Signs.IsAdaptedField.orientationSign_eq`: the sign.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.ModuliTransport HeegaardFloer.Conjugation
open HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Orientation FarFloer.Sutured

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- The constant potentials add. -/
theorem diagI_add (a b : Fin d → ℝ) : diagI (a + b) = diagI a + diagI b := by
  ext v k
  simp [diagI, add_mul]

/-- **Potentials with moving ends** that differ by constant ones. -/
theorem exists_movingPotential (k : ℤ) : ∃ S₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
    ∀ θ : Fin d → ℝ, IsPotential θ (shiftEnd k θ) (fun p => S₀ p + diagI θ) ∧
      IsStatic θ (shiftEnd k θ) 1 fun p => S₀ p + diagI θ := by
  obtain ⟨S, hS, hSs⟩ := exists_static_potential (d := d) 0 (shiftEnd k 0)
  refine ⟨S, fun θ => ?_⟩
  have e0 : diagI 0 + diagI θ = diagI θ := by rw [← diagI_add, zero_add]
  have e1 : diagI (shiftEnd k 0) + diagI θ = diagI (shiftEnd k θ) := by
    rw [← diagI_add, add_comm, ← shiftEnd_eq_add]
  have hadd : ∀ {L L' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℤˣ}, L + diagI θ = L' →
      ConvergesAtEnd S (fun _ => L) σ →
        ConvergesAtEnd (fun p => S p + diagI θ) (fun _ => L') σ := by
    rintro L _ σ rfl h
    simpa only [ConvergesAtEnd, add_sub_add_right_eq_sub] using h
  exact ⟨⟨hS.contDiffOn.add contDiffOn_const, hadd e0 hS.left, hadd e1 hS.right⟩, fun s t =>
    ⟨fun ht => (congrArg (· + diagI θ) ((hSs s t).1 ht)).trans e0,
      fun ht => (congrArg (· + diagI θ) ((hSs s t).2 ht)).trans e1⟩⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {F : FramedTori (d := d) Tα Tβ} {x y : X}
  {r : StripRep d X} {k : ℤ} {R : ℝ} {φ : WhitneyClass Tα Tβ x y}
  {N S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

section Field

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] {Sα Sβ : Set Z}
  {Ψ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ Z} {F' : FramedTori (d := d) Sα Sβ}
  (hN : IsAdaptedField Ψ F F' r x y k R N) (hα : Ψ '' Tα = Sα) (hβ : Ψ '' Tβ = Sβ)
  (hr : r.IsOver φ) (hrF : IsFramedRep F r x y k R)
include hN hα hβ hr hrF

/-- **The changed representative, carried, is framed.** -/
theorem IsAdaptedField.isFramedRep :
    IsFramedRep F' (pushRep Ψ (withFrame r N S)) (Ψ x) (Ψ y) k R := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hρ := isOver_pushRep hα hβ rfl rfl hr
  obtain ⟨hx', hy'⟩ := mem_inter_of_isOver hρ
  have hinv := hρ.2.1
  have hlate := hrF.frame_pushRep Ψ
  have hρ' := fun t s (hs : s ∈ Icc (0 : ℝ) 1) => hρ.2.1 (s, t) ⟨hs, mem_univ _⟩
  have hL := endField_spec (hρ' (-R)) (θ' := F'.angle (Ψ x))
    (fun s hs => ((hlate s hs (-R)).1 le_rfl).1) (fun s hs => ((hlate s hs (-R)).1 le_rfl).2)
    (F'.rotation (Ψ x) hx')
  have hRt := endField_spec (hρ' R) (θ' := shiftEnd k (F'.angle (Ψ y)))
    (fun s hs => ((hlate s hs R).2 le_rfl).1) (fun s hs => ((hlate s hs R).2 le_rfl).2)
    (fun v => by rw [endRotation_shiftEnd_one]; exact F'.rotation (Ψ y) hy' v)
  refine ⟨hrF.one_le, fun p hp v => ?_, fun t v => ?_, fun t v => ?_,
    fun s hs t ht => ⟨((hlate s hs t).1 ht).1, ?_⟩, fun s hs t ht => ⟨((hlate s hs t).2 ht).1, ?_⟩⟩
  · show (pushRep Ψ r).frame p (N p (Complex.I • v)) = Complex.I • (pushRep Ψ r).frame p (N p v)
    rw [← frame_frameStructure hρ hp]
    exact congrArg _ (DFunLike.congr_fun (hN.map_mulI p hp) v).symm
  · show (pushRep Ψ r).frame (0, t) (N (0, t) v) = _
    rw [(hN.edge t).1]
    exact DFunLike.congr_fun (hinv (0, t) ⟨h0, mem_univ _⟩).1 _
  · show (pushRep Ψ r).frame (1, t) (N (1, t) v) = _
    rw [(hN.edge t).2]
    exact DFunLike.congr_fun (hinv (1, t) ⟨h1, mem_univ _⟩).1 _
  · show (pushRep Ψ r).frame (s, t) * N (s, t) = _
    rw [(hN.late s hs t).1 ht, ← (hL.2.2 s hs).1, ((hlate s hs t).1 ht).2,
      ((hlate s hs (-R)).1 le_rfl).2]
  · show (pushRep Ψ r).frame (s, t) * N (s, t) = _
    rw [(hN.late s hs t).2 ht, ← (hRt.2.2 s hs).1, ((hlate s hs t).2 ht).2,
      ((hlate s hs R).2 le_rfl).2]

/-- **The changed representative** lies over the class. -/
theorem IsAdaptedField.isOver (hu : ∀ p ∈ strip, IsUnit (N p)) (hS : ContDiffOn ℝ ∞ S strip)
    (hSs : IsStatic (F'.angle (Ψ x)) (shiftEnd k (F'.angle (Ψ y))) 1 S) :
    (withFrame r N S).IsOver φ := by
  have h : (pushRep Ψ (withFrame r N S)).IsOver (classImage hα hβ rfl rfl φ) :=
    IsFramedRep.isOver (r := pushRep Ψ r) (hN.isFramedRep hα hβ hr hrF)
      (isOver_pushRep hα hβ rfl rfl hr) hN.contDiffOn hu hS hSs
  have h' := isOver_pushRep (image_symm_eq hα) (image_symm_eq hβ) (Ψ.symm_apply_apply x)
    (Ψ.symm_apply_apply y) h
  have e : classImage (image_symm_eq hα) (image_symm_eq hβ) (Ψ.symm_apply_apply x)
      (Ψ.symm_apply_apply y) (classImage hα hβ rfl rfl φ) = φ := by
    induction φ using Quot.ind with
    | mk u => exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun w =>
        Ψ.symm_apply_apply _))
  rwa [e, show pushRep Ψ.symm (pushRep Ψ (withFrame r N S)) = withFrame r N S from
    pushRep_pushRep_symm (Φ := Ψ.symm) _] at h'

/-- The sign of the changed representative, carried, is that of its potential. -/
theorem IsAdaptedField.orientationSign_eq [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Z]
    (hF' : F'.ExtendsLocally) (hI : IsTamedPath Sα Sβ (complexPath d Z))
    {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hK : Intertwines Ψ K (complexPath d Z))
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} (hsgn : IsModelSigns sgn)
    (hq : (withFrame r N S).IsOver φ) {b : StripBorder d}
    (hb : b.IsFraming ((withFrame r N S).operator K) (stripSections d) (stripTargets d)
      (stripForms d)) :
    orientationSign sgn F' (Ψ x) (Ψ y) (complexPath d Z) (pushRep Ψ (withFrame r N S)) b =
      sgn (F'.angle (Ψ x)) (shiftEnd k (F'.angle (Ψ y))) S b := by
  rw [orientationSign_complexPath hI hF' (isOver_pushRep hα hβ rfl rfl hq) hsgn
    (hN.isFramedRep hα hβ hr hrF).isGauge (by rwa [operator_pushRep hK]), gaugeSign_one]
  rfl

end Field

end FarFloer.Signs
