import Canon.CobordismGeneral.Generation.Proofs.Exports.PlaneSaddle
import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# Families of planar models with one saddle

A function on the plane is read through its two partial derivatives.  When the only critical point
over the rectangle is the origin, a saddle, the families of a planar model over orthonormal
vectors have only Morse points of index one more than the number of negative vectors, for the
label which completes these vectors by a covector vanishing on a positive vector of the saddle.

## Main definitions

* `CobordismGeneral.Generation.saddleLabel B w`: the negative vectors, then a planar covector.

## Main results

* `CobordismGeneral.Generation.fibreDeriv_eq_partials`, `planeForm_eq`: the derivatives.
* `CobordismGeneral.Generation.IsPlanarModel.hasCriticalPointsIn_saddle`: the critical points.
-/

open CategoryTheory Set Function Matrix Canon Canon.Bordism CobordismLow

noncomputable section

namespace CobordismGeneral.Generation

variable {j c : ℕ} {P : Type} [TopologicalSpace P] {q : Coord 2 × P → ℝ}

/-- The derivative of a function on the plane by its partial derivatives. -/
theorem fibreDeriv_eq_partials (hq : IsSmoothAlongFibres q univ) {z : Coord 2} {p : P} {v₀ v₁ : ℝ}
    (h₀ : HasDerivAt (fun t ↦ q (update z 0 t, p)) v₀ (z 0))
    (h₁ : HasDerivAt (fun t ↦ q (update z 1 t, p)) v₁ (z 1)) :
    fibreDeriv q (z, p) = v₀ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
      v₁ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 := by
  have h : ∀ (s : Fin 2) (v : ℝ), HasDerivAt (fun t ↦ q (update z s t, p)) v (z s) →
      fibreDeriv q (z, p) (Pi.single s 1) = v := fun s v hs ↦
    ((hq.hasFDerivAt (mem_univ (z, p))).comp_hasDerivAt_of_eq (z s) (hasDerivAt_update z s (z s))
      (update_eq_self s z).symm).unique hs
  refine ContinuousLinearMap.coe_injective (LinearMap.pi_ext' (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · exact LinearMap.ext_ring (by simpa using h 0 v₀ h₀)
  · exact LinearMap.ext_ring (by simpa using h 1 v₁ h₁)

omit [TopologicalSpace P] in
/-- The second derivative of a function on the plane with known partial derivatives. -/
theorem planeForm_eq {p : P} {g₀ g₁ : Coord 2 → ℝ}
    (hg : ∀ z, fibreDeriv q (z, p) =
      g₀ z • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        g₁ z • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
    {z : Coord 2} {d₀ d₁ : Coord 2 →L[ℝ] ℝ} (h₀ : HasFDerivAt g₀ d₀ z)
    (h₁ : HasFDerivAt g₁ d₁ z) (x y : Coord 2) :
    fderiv ℝ (fderiv ℝ fun z ↦ q (z, p)) z x y = d₀ x * y 0 + d₁ x * y 1 := by
  have h := (h₀.smul_const (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)).add
    (h₁.smul_const (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1))
  rw [show fderiv ℝ (fun z ↦ q (z, p)) = _ from funext hg]
  rw [← Pi.add_def, h.fderiv]
  simp

/-- The label of a saddle: the negative vectors, then a covector of the plane of the last two. -/
def saddleLabel (B : C(P, FramingSpace (c + 2) (j + 3))) (w : C(P, Coord 2)) :
    C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3)) :=
  ⟨fun x i ↦ if h : (i : ℕ) < c then (B x.2).1 ⟨i, by omega⟩
      else if (i : ℕ) = c then planeVector (B x.2).1 (w x.2) else 0, continuous_pi fun i ↦ by
    have hB : ∀ l, Continuous fun x : Coord (j + 3) × P ↦ (B x.2).1 l := fun l ↦
      (continuous_framingVector B l).comp continuous_snd
    by_cases h : (i : ℕ) < c
    · simpa [h] using hB _
    · by_cases h' : (i : ℕ) = c
      · simp only [h', lt_irrefl, ↓reduceDIte, ↓reduceIte, planeVector]
        exact continuous_finsetSum _ fun s _ ↦ (((continuous_apply s).comp
          (w.continuous.comp continuous_snd)).smul (hB _))
      · simpa [h, h'] using continuous_const⟩

/-- The first values of the label of a saddle. -/
theorem saddleLabel_apply (B : C(P, FramingSpace (c + 2) (j + 3))) (w : C(P, Coord 2))
    (x : Coord (j + 3) × P) (l : Fin (c + 1)) (hl : (l : ℕ) < j + 3) :
    saddleLabel B w x ⟨l, hl⟩ = Fin.append (fun i : Fin c ↦ (B x.2).1 (Fin.castAdd 2 i))
      (fun _ : Fin 1 ↦ planeVector (B x.2).1 (w x.2)) l := by
  induction l using Fin.addCases with
  | left i =>
    simp only [saddleLabel, ContinuousMap.coe_mk, Fin.val_castAdd, i.2, ↓reduceDIte,
      Fin.append_left]
    rfl
  | right s => simp [saddleLabel]

/-- The vector of the plane killed by a covector. -/
def crossVector (w : Coord 2) : Coord 2 :=
  ![-w 1, w 0]

variable {B : C(P, FramingSpace (c + 2) (j + 3))} {k : Fin (j + 3) → ℕ} {D : MovingGrid P k}

/-- **Saddles are the only critical points.** Over orthonormal vectors, when critical points of
the function over the rectangle are saddles at the origin with positive vectors killed by the
covector of the label, the families of a planar model have Morse points of one index only. -/
theorem IsPlanarModel.hasCriticalPointsIn_saddle [T2Space P] (h : IsPlanarModel D q B)
    (hB : ∀ p i l, (B p).1 i ⬝ᵥ (B p).1 l = if i = l then 1 else 0)
    (hzero : ∀ p, ∀ z ∈ planeSpan D p, fibreDeriv q (z, p) = 0 → z = 0) (w : C(P, Coord 2))
    (hsaddle : ∀ p, (0 : Coord 2) ∈ planeSpan D p →
      fderiv ℝ (fderiv ℝ fun z ↦ q (z, p)) 0 (Pi.single 0 1) (Pi.single 0 1) *
          fderiv ℝ (fderiv ℝ fun z ↦ q (z, p)) 0 (Pi.single 1 1) (Pi.single 1 1) <
        fderiv ℝ (fderiv ℝ fun z ↦ q (z, p)) 0 (Pi.single 0 1) (Pi.single 1 1) ^ 2 ∧
      0 < fderiv ℝ (fderiv ℝ fun z ↦ q (z, p)) 0 (crossVector (w p)) (crossVector (w p)))
    {m : ℕ} {o : Option (Fin m)} {a : SimplexCategory}
    (g : C(Canon.TopologicalSimplex a.len, P)) {Q : CriticalData (j + 3) → Prop}
    (hQ : ∀ J, J.IsMorse (c + 1) → Q J) :
    HasCriticalPointsIn Q ((h.isProfileModel (o := o) (standardFrame (j + 2) P).continuous
      linearIndependent_standardFrame).family (saddleLabel B w).continuous.continuousOn g) := by
  refine h.hasCriticalPointsIn (saddleLabel B w).continuous.continuousOn g
    fun u p _ _ _ hz _ hd J hl hJ _ ↦ hQ J ?_
  have hz0 := hzero p _ hz hd
  rw [hz0] at hJ hz
  obtain ⟨hdet, hpos⟩ := hsaddle p hz
  have hsymm : ∀ x y, fderiv ℝ (fderiv ℝ fun z ↦ q (z, p)) 0 x y =
      fderiv ℝ (fderiv ℝ fun z ↦ q (z, p)) 0 y x := fun x y ↦
    ((h.smooth.1 ((0 : Coord 2), p) trivial).isSymmSndFDerivAt
      (by simp only [minSmoothness_of_isRCLikeNormedField]
          exact WithTop.coe_le_coe.2 le_top)) x y
  refine isMorse_of_saddle (hB p) hsymm hJ hdet (v := crossVector (w p)) (w := w p) hpos
    (fun hw ↦ ?_) ?_ fun l hl' ↦ by rw [hl]; exact saddleLabel_apply B w (u, p) l hl'
  · have h0 : crossVector (w p) = 0 := by
      funext s
      fin_cases s <;> simp [crossVector, hw]
    simp [h0] at hpos
  · simp only [crossVector, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]
    ring

end CobordismGeneral.Generation
