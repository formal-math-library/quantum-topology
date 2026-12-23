/-
Drinfeld associators as series of horizontal chord diagrams on three strands.
-/
import Canon.Kontsevich.Combinatorial.Associator
import Canon.Lemmas.Associator.Infinitesimal
import Canon.Published3.ChordDiagram.HorizontalComul

/-!
# Drinfeld associators on three strands

A Drinfeld associator is a group-like element `Φ = φ(t₁₂, t₂₃)` of the completed algebra of
horizontal chord diagrams on three strands which is inverted by turning over the order of the
strands and satisfies the pentagon relation on four strands and the hexagon relation
`exp((t₁₃ + t₂₃) / 2) = Φ³¹² exp(t₁₃ / 2) (Φ¹³²)⁻¹ exp(t₂₃ / 2) Φ¹²³`.  The definition in the
library is a condition on the series `φ` in two free variables.  As `t₁₂` and `t₂₃` generate a free
algebra, onto which the algebra of the diagrams projects, the two conditions are the same.

## Main results

* `Associator.isDrinfeldAssociator_one_iff_threeStrands`: the two notions agree.
* `Associator.isEven_iff_threeStrands`: `φ` is even exactly when `Φ(-t₁₂, -t₂₃) = Φ(t₁₂, t₂₃)`.
-/

open scoped TensorProduct

noncomputable section

namespace Associator

open PowerSeries ChordDiagram

variable (k : Type*) [CommRing k]

/-- The projection of the horizontal chord diagrams on three strands onto the free algebra in the
chords `t₁₂` and `t₂₃`, with `t₁₂ + t₁₃ + t₂₃` going to zero. -/
def ofThreeStrands : HorizontalAlgebra k 3 →ₐ[k] FreeAlgebra k (Fin 2) :=
  HorizontalAlgebra.liftFamily
    (fun i j => ![![0, FreeAlgebra.ι k 0, -FreeAlgebra.ι k 0 - FreeAlgebra.ι k 1],
      ![FreeAlgebra.ι k 0, 0, FreeAlgebra.ι k 1],
      ![-FreeAlgebra.ι k 0 - FreeAlgebra.ι k 1, FreeAlgebra.ι k 1, 0]] i j)
    (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
    (by
      intro i j l hij hil hjl
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp at hij hil hjl ⊢ <;> noncomm_ring)
    (by
      intro i j l m hij hlm hil him hjl hjm
      omega)

variable {k}

/-- The values of the projection at the chords. -/
theorem ofThreeStrands_chord (i j : Fin 3) (h : i ≠ j) :
    ofThreeStrands k (HorizontalAlgebra.chord k i j h) =
      ![![0, FreeAlgebra.ι k 0, -FreeAlgebra.ι k 0 - FreeAlgebra.ι k 1],
        ![FreeAlgebra.ι k 0, 0, FreeAlgebra.ι k 1],
        ![-FreeAlgebra.ι k 0 - FreeAlgebra.ι k 1, FreeAlgebra.ι k 1, 0]] i j :=
  HorizontalAlgebra.liftFamily_chord ..

variable (φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2)))

/-- The projection takes the value of a series on three strands to the series. -/
theorem ofThreeStrands_coeff (d : ℕ) :
    ofThreeStrands k (coeff d (eval φ (HorizontalAlgebra.chord k (0 : Fin 3) 1 (by decide))
      (HorizontalAlgebra.chord k (1 : Fin 3) 2 (by decide)))) =
        GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) d φ := by
  rw [coeff_eval, ← AlgHom.comp_apply]
  refine (DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun i => ?_)) _).trans (AlgHom.id_apply _)
  fin_cases i <;> simp [ofThreeStrands_chord]

/-- The comultiplication takes a chord `u` to `u ⊗ 1 + 1 ⊗ u`. -/
private theorem comul_chord {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    Published3.horizontalComul k n (HorizontalAlgebra.chord k i j h) =
      HorizontalAlgebra.chord k i j h ⊗ₜ[k] 1 + 1 ⊗ₜ[k] HorizontalAlgebra.chord k i j h :=
  HorizontalAlgebra.liftAdd_ι _ _ _ _

/-- A series in two variables is group-like exactly when its value on three strands is group-like
for the comultiplication of horizontal chord diagrams. -/
theorem isGroupLike_iff_threeStrands :
    let Φ := eval φ (HorizontalAlgebra.chord k (0 : Fin 3) 1 (by decide))
      (HorizontalAlgebra.chord k (1 : Fin 3) 2 (by decide))
    IsGroupLike φ ↔ coeff 0 Φ = 1 ∧ ∀ d, Published3.horizontalComul k 3 (coeff d Φ) =
      ∑ p ∈ Finset.antidiagonal d, coeff p.1 Φ ⊗ₜ[k] coeff p.2 Φ := by
  intro Φ
  obtain ⟨L, hL⟩ : ∃ L, L = FreeAlgebra.lift k
      ![HorizontalAlgebra.chord k (0 : Fin 3) 1 (by decide),
        HorizontalAlgebra.chord k (1 : Fin 3) 2 (by decide)] := ⟨_, rfl⟩
  have hΦ (d : ℕ) : coeff d Φ =
      L (GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) d φ) := by
    rw [hL]
    exact coeff_eval ..
  refine ⟨fun h => ⟨by rw [hΦ, h.component_zero, map_one], fun d => ?_⟩, fun h => ⟨?_, fun d => ?_⟩⟩
  · have hc : (Published3.horizontalComul k 3).comp L =
        (Algebra.TensorProduct.map L L).comp (freeComul k (Fin 2)) := by
      refine FreeAlgebra.hom_ext (funext fun i => ?_)
      subst hL
      fin_cases i <;> simp [freeComul, comul_chord]
    rw [hΦ, ← AlgHom.comp_apply, hc, AlgHom.comp_apply, h.comul_component, map_sum]
    simp only [Algebra.TensorProduct.map_tmul, hΦ]
  · rw [← ofThreeStrands_coeff, h.1, map_one]
  · have hc : (Algebra.TensorProduct.map (ofThreeStrands k) (ofThreeStrands k)).comp
        (Published3.horizontalComul k 3) = (freeComul k (Fin 2)).comp (ofThreeStrands k) := by
      refine HorizontalAlgebra.algHom_ext fun c => ?_
      obtain ⟨i, j, hij, rfl⟩ := Chord.exists_eq_mk c
      change Algebra.TensorProduct.map _ _ (Published3.horizontalComul k 3
        (HorizontalAlgebra.chord k i j hij)) =
          freeComul k _ (ofThreeStrands k (HorizontalAlgebra.chord k i j hij))
      rw [comul_chord, map_add, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul, map_one, ofThreeStrands_chord]
      fin_cases i <;> fin_cases j <;> simp [freeComul, TensorProduct.sub_tmul,
        TensorProduct.tmul_sub, TensorProduct.neg_tmul, TensorProduct.tmul_neg] at hij ⊢ <;> abel
    have h2 := congrArg (Algebra.TensorProduct.map (ofThreeStrands k) (ofThreeStrands k)) (h.2 d)
    rw [← AlgHom.comp_apply, hc, AlgHom.comp_apply, map_sum] at h2
    simpa only [Algebra.TensorProduct.map_tmul, Φ, ofThreeStrands_coeff] using h2

/-- A series in two variables is even exactly when its value on three strands does not change with
the signs of the chords. -/
theorem isEven_iff_threeStrands :
    IsEven φ ↔ eval φ (-HorizontalAlgebra.chord k (0 : Fin 3) 1 (by decide))
        (-HorizontalAlgebra.chord k (1 : Fin 3) 2 (by decide)) =
      eval φ (HorizontalAlgebra.chord k (0 : Fin 3) 1 (by decide))
        (HorizontalAlgebra.chord k (1 : Fin 3) 2 (by decide)) := by
  have key (d : ℕ) : coeff d (eval φ (-HorizontalAlgebra.chord k (0 : Fin 3) 1 (by decide))
      (-HorizontalAlgebra.chord k (1 : Fin 3) 2 (by decide))) =
        (-1 : k) ^ d • coeff d (eval φ (HorizontalAlgebra.chord k (0 : Fin 3) 1 (by decide))
          (HorizontalAlgebra.chord k (1 : Fin 3) 2 (by decide))) := by
    rw [coeff_eval, coeff_eval, ← lift_smul_of_mem_gradedPart _ _ _
      (GradedCompletion.component_mem d φ), neg_one_smul, neg_one_smul]
  refine ⟨fun h => PowerSeries.ext fun d => ?_, fun h d => ?_⟩
  · rw [key, coeff_eval, ← map_smul, h d]
  · rw [← ofThreeStrands_coeff, ← map_smul, ← key, h]

/-- **Drinfeld associators on three strands.**  A series `φ` in two variables is a Drinfeld
associator with parameter `1` exactly when its value `Φ = φ(t₁₂, t₂₃)` in the horizontal chord
diagrams on three strands is group-like, satisfies `Φ³²¹ = Φ⁻¹` and the hexagon relation
`exp((t₁₃ + t₂₃) / 2) = Φ³¹² exp(t₁₃ / 2) (Φ¹³²)⁻¹ exp(t₂₃ / 2) Φ`, and satisfies the pentagon
relation `Φ^{1,2,34} Φ^{12,3,4} = Φ^{2,3,4} Φ^{1,23,4} Φ^{1,2,3}` on four strands.  Here `t i j` are
the chords on three strands, `u i j` those on four, and the strands are numbered from `0`. -/
theorem isDrinfeldAssociator_one_iff_threeStrands [Algebra ℚ k]
    {t : Fin 3 → Fin 3 → HorizontalAlgebra k 3} {u : Fin 4 → Fin 4 → HorizontalAlgebra k 4}
    {Φ : PowerSeries (HorizontalAlgebra k 3)}
    (ht : ∀ i j h, t i j = HorizontalAlgebra.chord k i j h)
    (hu : ∀ i j h, u i j = HorizontalAlgebra.chord k i j h) (hΦ : Φ = eval φ (t 0 1) (t 1 2)) :
    IsDrinfeldAssociator (1 : k) φ ↔
      (coeff 0 Φ = 1 ∧ ∀ d, Published3.horizontalComul k 3 (coeff d Φ) =
        ∑ p ∈ Finset.antidiagonal d, coeff p.1 Φ ⊗ₜ[k] coeff p.2 Φ) ∧
      (eval φ (t 1 2) (t 0 1) * Φ = 1 ∧ Φ * eval φ (t 1 2) (t 0 1) = 1) ∧
      eval φ (u 0 1) (u 1 2 + u 1 3) * eval φ (u 0 2 + u 1 2) (u 2 3) =
        eval φ (u 1 2) (u 2 3) * eval φ (u 0 1 + u 0 2) (u 1 3 + u 2 3) *
          eval φ (u 0 1) (u 1 2) ∧
      halfExp k (t 0 2 + t 1 2) = eval φ (t 0 2) (t 0 1) * halfExp k (t 0 2) *
        Ring.inverse (eval φ (t 0 2) (t 1 2)) * halfExp k (t 1 2) * Φ := by
  subst hΦ
  rw [ht 0 1 (by decide), ht 0 2 (by decide), ht 1 2 (by decide), hu 0 1 (by decide),
    hu 0 2 (by decide), hu 1 2 (by decide), hu 1 3 (by decide), hu 2 3 (by decide)]
  set t₁₂ := HorizontalAlgebra.chord k (0 : Fin 3) 1 (by decide)
  set t₁₃ := HorizontalAlgebra.chord k (0 : Fin 3) 2 (by decide)
  set t₂₃ := HorizontalAlgebra.chord k (1 : Fin 3) 2 (by decide)
  set Φ := eval φ t₁₂ t₂₃
  have e12 : ofThreeStrands k t₁₂ = FreeAlgebra.ι k 0 := ofThreeStrands_chord ..
  have e13 : ofThreeStrands k t₁₃ = -FreeAlgebra.ι k 0 - FreeAlgebra.ι k 1 :=
    ofThreeStrands_chord ..
  have e23 : ofThreeStrands k t₂₃ = FreeAlgebra.ι k 1 := ofThreeStrands_chord ..
  -- if `Φ³²¹` inverts `Φ`, exchanging any two elements of an algebra inverts the value of `φ`
  have swap (h : eval φ t₂₃ t₁₂ * Φ = 1) {S : Type _} [Ring S] [Algebra k S] (a b : S) :
      eval φ b a * eval φ a b = 1 := by
    have h1 := congrArg
      (PowerSeries.map ((FreeAlgebra.lift k ![a, b]).comp (ofThreeStrands k)).toRingHom) h
    simpa only [map_mul, map_one, Φ, map_eval, AlgHom.comp_apply, e12, e23,
      FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using h1
  have inv (h : eval φ t₂₃ t₁₂ * Φ = 1) : Ring.inverse (eval φ t₁₃ t₂₃) = eval φ t₂₃ t₁₃ :=
    Ring.inverse_unit ⟨_, _, swap h _ _, swap h _ _⟩
  refine ⟨fun h => ⟨(isGroupLike_iff_threeStrands φ).1 h.groupLike,
    ⟨h.eval_swap_mul _ _, h.eval_swap_mul _ _⟩, h.pentagon, ?_⟩, fun h => ⟨?_, h.2.2.1,
      (isGroupLike_iff_threeStrands φ).2 h.1, swap h.2.1.1 _ _⟩⟩
  · have c12 : Commute t₁₂ (t₁₃ + t₂₃) := HorizontalAlgebra.chord_mul_add 0 1 2 _ _ _
    have c13 : Commute t₁₃ (t₁₂ + t₂₃) := by
      have h1 := HorizontalAlgebra.chord_mul_add (k := k) (0 : Fin 3) 2 1 (by decide) (by decide)
        (by decide)
      rwa [HorizontalAlgebra.chord_comm k 2 1] at h1
    have c23 : Commute t₂₃ (t₁₂ + t₁₃) := by
      have h1 := HorizontalAlgebra.chord_mul_add (k := k) (1 : Fin 3) 2 0 (by decide) (by decide)
        (by decide)
      rwa [HorizontalAlgebra.chord_comm k 1 0, HorizontalAlgebra.chord_comm k 2 0] at h1
    have H := h.eval_hexagon t₂₃ t₁₂ t₁₃
      (by rw [add_assoc]; exact ((Commute.refl _).add_right c23).symm)
      (by rw [add_comm t₂₃, add_assoc, add_comm t₂₃]; exact ((Commute.refl _).add_right c12).symm)
      (by rw [add_comm t₂₃, add_comm _ t₁₃]; exact ((Commute.refl _).add_right c13).symm)
    have s1 := h.eval_swap_mul t₁₂ t₁₃
    have s2 : eval φ t₂₃ t₁₂ * Φ = 1 := h.eval_swap_mul _ _
    rw [inv s2]
    calc halfExp k (t₁₃ + t₂₃) =
        eval φ t₁₃ t₁₂ * (eval φ t₁₂ t₁₃ * halfExp k (t₂₃ + t₁₃) * eval φ t₂₃ t₁₂) * Φ := by
          rw [mul_assoc, mul_assoc _ _ Φ, s2, mul_one, ← mul_assoc, s1, one_mul, add_comm]
      _ = _ := by rw [H]; simp only [mul_assoc]
  · have h1 := congrArg (PowerSeries.map (ofThreeStrands k).toRingHom) h.2.2.2
    rw [inv h.2.1.1] at h1
    simp only [map_mul, map_eval, map_halfExp, map_add, Φ, e12, e13, e23, sub_add_cancel] at h1
    simp only [expSeries_half, mul_assoc]
    simp only [mul_assoc] at h1
    rw [← h1, halfExp_mul_neg]

end Associator
