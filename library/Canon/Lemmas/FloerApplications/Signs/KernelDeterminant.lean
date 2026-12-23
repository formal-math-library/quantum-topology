/-
Signs of framings by equations alone, read on a basis of the kernel.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra
import Canon.Lemmas.FloerAnalysis.Orientation.StripFraming

/-!
# Framings by equations alone on the kernel

A border with no unknown frames a map exactly when its equations are coordinates on the kernel
(and the map is onto).  Two such borders have as relative sign the quotient of the signs of the
determinants of their values on any vectors of the kernel.  So a coherent system gives the
sign of a border times the sign of its determinant on given vectors of the kernel the same value
for every such border: it orients the kernel.

## Main results

* `FarFloer.Signs.relSign_mul_sign_det`: the relative sign on the kernel.
* `FarFloer.Signs.sign_mul_sign_det`: the orientation of the kernel by a coherent system.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton

noncomputable section

namespace FarFloer.Signs

/-- The values of the equations `Q` on the vectors `k`, as the columns of a matrix. -/
def valueMatrix {U : Type*} {n : ℕ} (Q : U → Fin n → ℝ) (k : Fin n → U) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => Q (k j) i

section Algebra

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T}

/-- The relative sign of two framings by `n` equations alone takes the sign of the determinant of
the second on vectors of the kernel to that of the first. -/
theorem relSign_mul_sign_det (hD : IsLinearMap ℝ fun u : U0 => D u) {n : ℕ}
    {ψ ψ' : Fin 0 → T} {Q Q' : U → Fin n → ℝ} {M M' : Matrix (Fin n) (Fin 0) ℝ}
    (hf : Border.IsFraming (⟨0, n, ψ, Q, M⟩ : Border U T) D U0 T0 Q0)
    (hg : Border.IsFraming (⟨0, n, ψ', Q', M'⟩ : Border U T) D U0 T0 Q0)
    {k : Fin n → U} (hk : ∀ j, k j ∈ U0) (hDk : ∀ j, D (k j) = 0) :
    relSign D (U0 : Set U) T0 Q0 (⟨0, n, ψ, Q, M⟩ : Border U T) ⟨0, n, ψ', Q', M'⟩ *
        (SignType.sign (valueMatrix Q' k).det : ℤ) =
      (SignType.sign (valueMatrix Q k).det : ℤ) := by
  classical
  obtain ⟨-, -, fadd, fsmul, -⟩ := (Border.isFraming_mk_iff ψ Q M).1 hf
  obtain ⟨-, -, gadd, gsmul, gsol⟩ := (Border.isFraming_mk_iff ψ' Q' M').1 hg
  have hx : ∀ i, (Border.solve D (U0 : Set U) ψ' Q' M' (0, Pi.single i 1)).1 ∈ U0 ∧
      D (Border.solve D (U0 : Set U) ψ' Q' M' (0, Pi.single i 1)).1 = 0 ∧
      Q' (Border.solve D (U0 : Set U) ψ' Q' M' (0, Pi.single i 1)).1 = Pi.single i 1 := fun i => by
    obtain ⟨h₁, h₂⟩ := Border.solve_spec (gsol 0 T0.zero_mem (Pi.single i 1)).exists
    exact ⟨h₁, by simpa [Border.extend] using congrArg Prod.fst h₂,
      by simpa [Border.extend] using congrArg Prod.snd h₂⟩
  set x := fun i => (Border.solve D (U0 : Set U) ψ' Q' M' (0, Pi.single i 1)).1 with hxd
  -- the equations are linear on the admitted unknowns
  let q : U0 →ₗ[ℝ] Fin n → ℝ :=
    { toFun := fun u => Q u
      map_add' := fun u v => fadd u u.2 v v.2
      map_smul' := fun c u => fsmul c u u.2 }
  let q' : U0 →ₗ[ℝ] Fin n → ℝ :=
    { toFun := fun u => Q' u
      map_add' := fun u v => gadd u u.2 v v.2
      map_smul' := fun c u => gsmul c u u.2 }
  have hq : ∀ u : U0, q u = Q u := fun _ => rfl
  have hq' : ∀ u : U0, q' u = Q' u := fun _ => rfl
  have hsum : ∀ j, (⟨k j, hk j⟩ : U0) = ∑ i, Q' (k j) i • (⟨x i, (hx i).1⟩ : U0) := fun j => by
    have hker : ∀ u : U0, D u = 0 → q' u = 0 → u = 0 := fun u h₁ h₂ => by
      have h0 : ((0 : U), (0 : Fin 0 → ℝ)).1 ∈ U0 ∧
          Border.extend D ψ' Q' M' (0, 0) = ((0 : T), (0 : Fin n → ℝ)) := by
        refine ⟨U0.zero_mem, Prod.ext ?_ ?_⟩
        · simpa [Border.extend] using hD.map_zero
        · simpa [Border.extend] using (hq' 0).symm.trans q'.map_zero
      have hu : ((u : U), (0 : Fin 0 → ℝ)).1 ∈ U0 ∧
          Border.extend D ψ' Q' M' ((u : U), 0) = ((0 : T), (0 : Fin n → ℝ)) :=
        ⟨u.2, Prod.ext (by simpa [Border.extend] using h₁)
          (by simpa [Border.extend] using (hq' u).symm.trans h₂)⟩
      exact Subtype.ext (congrArg Prod.fst ((gsol 0 T0.zero_mem 0).unique hu h0))
    refine sub_eq_zero.1 (hker _ ?_ ?_)
    · rw [← show hD.mk' _ _ = D _ from rfl, map_sub, map_sum]
      simp only [map_smul]
      simp [hxd, hDk j, (hx _).2.1]
    · rw [map_sub, map_sum]
      funext i
      simp only [map_smul]
      simp [hq', hxd, (hx _).2.2, Pi.single_apply]
  have hmul : valueMatrix Q k = valueMatrix Q x * valueMatrix Q' k := by
    refine Matrix.ext fun i j => ?_
    have h := congrFun (congrArg q (hsum j)) i
    rw [map_sum] at h
    simp only [map_smul] at h
    simpa [hq, valueMatrix, Matrix.mul_apply, mul_comm] using h
  have hcomp : (Border.compMatrix D (U0 : Set U) ψ ψ' Q Q' M M').det = (valueMatrix Q x).det := by
    rw [← Matrix.det_submatrix_equiv_self (Equiv.emptySum (Fin 0) (Fin n)).symm]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    simp [Border.compMatrix, valueMatrix, (hx j).2.2, hxd, Matrix.one_apply, Pi.single_apply]
  rw [FloerAnalysis.Orientation.relSign_eq_sign_compMatrix hD hf hg, hcomp, hmul,
    Matrix.det_mul, sign_mul]
  push_cast
  rfl

end Algebra

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {x y : ↥(Tα ∩ Tβ)}

/-- The sign of a framing by equations alone times the sign of its determinant on vectors of the
kernel does not depend on the framing. -/
theorem sign_mul_sign_det (o : CoherentOrientation 𝒥 Tα Tβ) {φ : WhitneyClass Tα Tβ (x : X) y}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r : StripRep d X} (hJ : J ∈ 𝒥) (hr : r.IsOver φ)
    {n : ℕ} {ψ ψ' : Fin 0 → ℝ × ℝ → Fin d → ℂ} {Q Q' : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ}
    {M M' : Matrix (Fin n) (Fin 0) ℝ}
    (hf : Border.IsFraming (⟨0, n, ψ, Q, M⟩ : StripBorder d) (r.operator J) (stripSections d)
      (stripTargets d) (stripForms d))
    (hg : Border.IsFraming (⟨0, n, ψ', Q', M'⟩ : StripBorder d) (r.operator J) (stripSections d)
      (stripTargets d) (stripForms d))
    {k : Fin n → ℝ × ℝ → Fin d → ℂ} (hk : ∀ j, k j ∈ stripSections d)
    (hDk : ∀ j, r.operator J (k j) = 0) :
    o.sign φ J r ⟨0, n, ψ', Q', M'⟩ * (SignType.sign (valueMatrix Q' k).det : ℤ) =
      o.sign φ J r ⟨0, n, ψ, Q, M⟩ * (SignType.sign (valueMatrix Q k).det : ℤ) := by
  rw [o.sign_mul_relSign φ J r _ _ hJ hr hf hg, mul_assoc]
  exact congrArg (_ * ·) (relSign_mul_sign_det (U0 := FloerAnalysis.Orientation.sectionSubmodule d)
    (T0 := FloerAnalysis.Orientation.targetSubmodule d)
    (FloerAnalysis.Orientation.isLinearMap_operator r J) hf hg hk hDk)

end FarFloer.Signs
