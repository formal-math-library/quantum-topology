/-
Data for nearly symmetric structures around one marked point of the torus of two angles.
-/
import Canon.Lemmas.HeegaardFloer.CliffordData
import Canon.Lemmas.HeegaardFloer.TorusModel
import Canon.Lemmas.HeegaardFloer.TorusSphereMaps
import Mathlib.Tactic

/-!
# Data around one marked point of the torus

On the torus with the meridian and the longitude through the angles `π`, a marked point and an
open set of tuples that holds it and lies in a closed set off the two curves give data for nearly
symmetric structures whose open set has closure off the two tori.
-/

open scoped Manifold ContDiff Real

namespace FloerAnalysis.TorusData

open HeegaardFloer AngleTorus TorusSphereMaps

/-- The complex structure is nearly symmetric for any data. -/
theorem isNearlySymmetric_of_data {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S} {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (h : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g) :
    IsNearlySymmetric a b B V g (fun _ =>
      ((Complex.I • ContinuousLinearMap.id ℂ (Fin d → ℂ)).restrictScalars ℝ :
        (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) :=
  ⟨h, ComplexStructurePath.isNearlySymmetricPathFor_smul_I h.2.2.2.1 g⟩

/-- The point of angle `π` of the circle is `-1`. -/
theorem coe_exp_pi : ((Circle.exp π : Circle) : ℂ) = -1 := by
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]

/-- A point and the image of an open set of tuples that holds it, contained in a closed set off
the meridian and the longitude, are data for nearly symmetric structures with the closure of the
open set off the two tori, and the point meets every region. -/
theorem data_of_subset {Q P : Set (Fin 1 → AngleTorus)} (hQ : IsOpen Q) (hP : IsClosed P)
    (hQP : Q ⊆ P) {z : AngleTorus} (hz : (fun _ => z) ∈ Q)
    (h₁ : ∀ p ∈ P, (p 0).1 ≠ Circle.exp π) (h₂ : ∀ p ∈ P, (p 0).2 ≠ Circle.exp π) :
    (∃ J, IsNearlySymmetric (Set.range ∘ lowerCircle) (Set.range ∘ upperCircle) {z}
      ((SymmetricProductSpace.mk : (Fin 1 → AngleTorus) → SymmetricProductSpace AngleTorus 1) '' Q)
        AngleTorus.flatMetric J) ∧
    MeetsEveryRegion (Set.range ∘ lowerCircle) (Set.range ∘ upperCircle) {z} ∧
    Disjoint
      (closure ((SymmetricProductSpace.mk :
        (Fin 1 → AngleTorus) → SymmetricProductSpace AngleTorus 1) '' Q))
      (torus (Set.range ∘ lowerCircle) ∪ torus (Set.range ∘ upperCircle)) := by
  rw [range_lowerCircle, range_upperCircle]
  have : Subsingleton (Fin (1 + 1 - 1)) := inferInstanceAs (Subsingleton (Fin 1))
  have hoff : z ∉ ⋃ k, TorusModel.meridian (Circle.exp π) k ∪
      TorusModel.longitude (Circle.exp π) k := by
    intro h
    obtain ⟨k, h | h⟩ := Set.mem_iUnion.1 h
    · exact h₂ _ (hQP hz) h
    · exact h₁ _ (hQP hz) h
  have hcl : Disjoint
      (closure ((SymmetricProductSpace.mk :
        (Fin 1 → AngleTorus) → SymmetricProductSpace AngleTorus 1) '' Q))
      (torus (TorusModel.meridian (Circle.exp π)) ∪
        torus (TorusModel.longitude (Circle.exp π))) := by
    have hsub := closure_minimal (Set.image_mono hQP)
      (TorusModel.symmDiffeomorph.toHomeomorph.isClosed_image.2 hP)
    rw [Set.disjoint_left]
    rintro x hx (⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩) <;> obtain ⟨p, hp, he⟩ := hsub hx <;>
      obtain rfl := TorusModel.mk_injective he
    · exact h₂ p hp (hp' 0)
    · exact h₁ p hp (hp' 0)
  refine ⟨⟨_, isNearlySymmetric_of_data
    ⟨Set.finite_singleton _, Set.disjoint_singleton_left.2 hoff,
      SymmetricProductSpace.isOpenMap_mk _ hQ, ?_, ?_, hcl.mono_left subset_closure,
      AngleTorus.flatMetric_mul_I⟩⟩, fun x hx => ?_, hcl⟩
  · rintro x ⟨p, hp, rfl⟩
    exact absurd (Function.injective_of_subsingleton p) hp
  · rintro x ⟨p, ⟨k, hk⟩, rfl⟩
    refine ⟨p, ?_, rfl⟩
    have : p = fun _ => z := funext fun i => Subsingleton.elim k i ▸ Set.mem_singleton_iff.1 hk
    exact this ▸ hz
  · obtain ⟨V, -, hM, -⟩ := CliffordData.exists_triple
    rw [range_lowerCircle, range_upperCircle] at hM
    obtain ⟨m, hm, hmx⟩ := hM x hx
    obtain ⟨n, hn, hnz⟩ := hM z hoff
    obtain rfl : m = n := (Set.mem_singleton_iff.1 hm).trans (Set.mem_singleton_iff.1 hn).symm
    exact ⟨_, rfl, (Set.ext_iff.1 ((connectedComponentIn_eq hnz).trans
      (connectedComponentIn_eq hmx).symm) _).1 (mem_connectedComponentIn hoff)⟩

end FloerAnalysis.TorusData
