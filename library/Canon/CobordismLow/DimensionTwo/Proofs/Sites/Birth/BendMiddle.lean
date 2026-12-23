import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairCylinder
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Configuration
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.FoldCritical

/-!
# The long boxes meet the class before the births only at their ends

Off the boundary a family of long boxes contains the whole fold of the standard profiles, whose
critical values lie between minus one and one.  At the start it has a point of negative curvature
which is not allowed before the step, and a family moving strictly between the ends passes the
birth, which is allowed only at the step.

## Main results

* `CobordismLow.Sites.exists_edgeParam_eq_half`: a simplex off both ends passes the middle.
* `CobordismLow.Sites.PairData.bendCylinder_notMem`: critical points outside a class.
* `CobordismLow.Sites.IsFoldData.not_minimum_saddle`, `not_maximumData`: births are new.
* `CobordismLow.Sites.IsFoldData.not_minimum`, `not_birthData`: so are the starting points.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.Framed
open CobordismLow.Local (unitIndex vertexMap boundary part corep)
open CobordismLow.Local.DiagonalCylinder (start)

noncomputable section

namespace CobordismLow.Sites

/-- A simplex of the interval over neither end passes the middle. -/
theorem exists_edgeParam_eq_half {L : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{0}).obj L)
    (h₀ : t ∉ (SSet.stdSimplex.face ({0} : Finset (Fin 2))).obj L)
    (h₁ : t ∉ (SSet.stdSimplex.face ({1} : Finset (Fin 2))).obj L) :
    ∃ s, (edgeParam t s : ℝ) = 1 / 2 := by
  have hv : ∀ k, (edgeParam t (stdSimplex.vertex k) : ℝ) =
      if SSet.stdSimplex.objEquiv t k = 1 then 1 else 0 := fun k ↦ by
    change (stdSimplex.map _ (stdSimplex.vertex k)).1 1 = _
    rw [stdSimplex.map_vertex]
    simp [Pi.single_apply, eq_comm]
  have key : ∀ e : Fin 2, t ∉ (SSet.stdSimplex.face ({e} : Finset (Fin 2))).obj L →
      ∃ k, SSet.stdSimplex.objEquiv t k ≠ e := fun e he ↦ by
    by_contra! hne
    exact he ((SSet.stdSimplex.mem_face_iff _ _).2 fun j ↦ Finset.mem_singleton.2 (hne j))
  obtain ⟨k₁, hk₁⟩ := key 0 h₀
  obtain ⟨k₀, hk₀⟩ := key 1 h₁
  have e₁ : SSet.stdSimplex.objEquiv t k₁ = (1 : Fin 2) := Fin.eq_one_of_ne_zero _ hk₁
  have : PreconnectedSpace (Canon.TopologicalSimplex L.unop.len) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  obtain ⟨s, hs⟩ := intermediate_value_univ (stdSimplex.vertex k₀) (stdSimplex.vertex k₁)
    (f := fun s ↦ (edgeParam t s : ℝ)) (continuous_subtype_val.comp (edgeParam t).continuous)
    (show (1 / 2 : ℝ) ∈ Icc _ _ by rw [hv, hv, if_neg hk₀, if_pos e₁]; norm_num)
  exact ⟨s, hs⟩

/-! ### The data of the fold at the start and at the birth -/

namespace IsFoldData

variable {c κ : ℝ} {M : Fin 2 → Fin 2 → ℝ} {a : ℝ × ℝ} {J : CriticalData}

/-- A birth is neither a minimum nor a saddle. -/
theorem not_minimum_saddle {ε : ℝ} (hJ : IsFoldData ε 0 κ M a J) :
    ¬ (J.IsMinimum ∨ J.IsSaddle) := by
  have h₀ : J.det = 0 := by rw [hJ.hessian.det_eq, mul_zero, zero_mul]
  rintro (⟨-, h⟩ | ⟨h, -⟩) <;> exact absurd (h₀ ▸ h) (lt_irrefl 0)

/-- A birth of sign minus one is none of the data before the last step. -/
theorem not_maximumData (hJ : IsFoldData (-1) 0 κ M a J) :
    ¬ (J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne ∨ J.IsMaximum) := by
  have h₀ : J.det = 0 := by rw [hJ.hessian.det_eq, mul_zero, zero_mul]
  rintro (h | h | ⟨-, ⟨h, -⟩ | ⟨-, h, -⟩⟩ | ⟨-, h, -⟩)
  · exact hJ.not_minimum_saddle (Or.inl h)
  · exact hJ.not_minimum_saddle (Or.inr h)
  · rw [hJ.hessian.hessVV] at h
    nlinarith [sq_nonneg (M 1 1)]
  · rw [CriticalData.hessXX, hJ.hessian] at h
    nlinarith [sq_nonneg (M 0 1)]
  · exact absurd (h₀ ▸ h) (lt_irrefl 0)

/-- A fold of sign one and negative curvature is no minimum. -/
theorem not_minimum (hJ : IsFoldData 1 c κ M a J) (hc : c < 0) : ¬ J.IsMinimum := fun h ↦ by
  have := h.2
  rw [hJ.hessian.det_eq] at this
  nlinarith [sq_nonneg (frameDet M)]

/-- A fold of sign minus one and negative curvature is none of the data before the maxima. -/
theorem not_birthData (hJ : IsFoldData (-1) c κ M a J) (hc : c < 0) :
    ¬ (J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne) := by
  have hV : J.hessVV ≤ 0 := by
    rw [hJ.hessian.hessVV]
    nlinarith [sq_nonneg (M 1 0), sq_nonneg (M 1 1)]
  rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨hd, ⟨h, -⟩ | ⟨-, h, -⟩⟩)
  · exact h.not_ge hV
  · rw [hJ.hessian.det_eq] at h
    nlinarith [sq_nonneg (frameDet M)]
  · exact h.not_ge hV
  · rw [CriticalData.hessXX, hJ.hessian] at h
    nlinarith [sq_nonneg (M 0 0), sq_nonneg (M 0 1)]

end IsFoldData

/-- A map off the boundary of the cell keeps the label and the outer ends. -/
theorem isSome_colour_of_notMem {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
    (z : Local.Index.mk 1 unitIndex ⟶ d)
    (h : ¬ (part (boundary 1 unitIndex)).Mem (d := d) (l := l) z) :
    (colour z).isSome ∧ ∀ i, vertexMap z i 0 = (0 : Fin 2) ∧
      vertexMap z i (Fin.last _) = (1 : Fin 2) := by
  obtain ⟨hl, hv⟩ := (notMem_boundary_iff z).1 h
  exact ⟨(isSome_colour_iff z).2 (Local.mem_labels.2 (hl 0)), hv⟩

namespace PairData

variable {P : Type} [TopologicalSpace P] [T2Space P] {ε : ℝ} (A : PairData P ε) {S : SSet.{0}}
  (Rd : DimensionOne.SimplexReading S P)

variable {A Rd}

/-- **Critical points of the long boxes.** Off the boundary a critical point of the profile at the
parameter of some point of the simplex puts the family outside a class which the data of the fold
there do not allow. -/
theorem bendCylinder_notMem {Q : CriticalData → Prop} (hQ : IsKernelDetermined Q)
    {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
    (z : (((corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S) ⋙ tensorRight Δ[1]).obj d).obj l)
    (hz : ¬ (part (boundary 1 unitIndex)).Mem z.1.1) (s : Canon.TopologicalSimplex l.unop.len)
    {X : ℝ} (hd : deriv (pairProfile (edgeParam z.2 s)) X = 0)
    (hJ : ∀ M a J, IsAligned ε (3 * X) M a → IsFoldData ε (3 * X) 3 M a J → ¬ Q J) :
    ¬ (criticalSub Q).Mem (((A.bendCylinder Rd).app d).app l z) := by
  obtain ⟨hs, hv⟩ := isSome_colour_of_notMem (l := l) z.1.1 hz
  set t := edgeParam z.2 s with ht
  obtain ⟨hμ, hX⟩ := pairProfile_critical t.2.1 hd
  obtain ⟨hμ₀, hμ₁⟩ := abs_le.1 hμ
  obtain ⟨hX₀, hX₁⟩ := abs_le.1 hX
  refine (A.isFoldModel_bend z.1.1).not_hasCriticalPointsIn A.bendLabelAt.continuous.continuousOn
    (Rd.cylinder.read ((z.1.2, z.2) : (S ⊗ Δ[1] : SSet.{0}).obj l)) hQ hs s (X := X) ?_ hd
    (A.aligned _ 0).1 fun J hJ' ↦ ?_
  · intro i
    refine (show (longGrid (P × unitInterval)).lo i (vertexMap z.1.1 i 0) _ < _ ∧
      _ < (longGrid (P × unitInterval)).hi i (vertexMap z.1.1 i (Fin.last _)) _ from ?_)
    rw [(hv i).1, (hv i).2]
    fin_cases i
    · exact ⟨show (-4 : ℝ) < X by linarith, show X < (4 : ℝ) by linarith⟩
    · exact ⟨show (-3 : ℝ) < pairProfile t X by linarith,
        show pairProfile t X < (3 : ℝ) by linarith⟩
  · obtain ⟨-, h₂, h₃⟩ := iteratedDeriv_pairProfile t X
    refine hJ _ _ J (A.aligned (Rd.read z.1.2 s) (3 * X)) ?_
    exact h₂ ▸ h₃ ▸ hJ'

/-- **The long boxes meet a class without the births only at their ends.** -/
theorem mem_cylinderEnds_of_mem {Q : CriticalData → Prop} (hQ : IsKernelDetermined Q)
    (hbirth : ∀ M a J, IsFoldData ε 0 3 M a J → ¬ Q J)
    {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
    (z : (((corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S) ⋙ tensorRight Δ[1]).obj d).obj l)
    (h : (criticalSub Q).Mem (((A.bendCylinder Rd).app d).app l z)) :
    (Local.Sub.cylinderEnds ((part (boundary 1 unitIndex)).boxSub (⊥ : S.Subcomplex))).Mem z := by
  by_contra hno
  have hz : ¬ (part (boundary 1 unitIndex)).Mem z.1.1 := fun hb ↦ hno (Or.inl (Or.inl hb))
  obtain ⟨s, hs⟩ := exists_edgeParam_eq_half z.2 (fun h₀ ↦ hno (Or.inr (Or.inl h₀)))
    fun h₁ ↦ hno (Or.inr (Or.inr h₁))
  refine bendCylinder_notMem hQ z hz s (X := 0) ?_ (fun M a J _ hJ ↦ hbirth M a J ?_) h
  · rw [(iteratedDeriv_pairProfile _ _).1, hs]
    norm_num
  · simpa using hJ

/-- **The starts of the long boxes are new off the boundary.** -/
theorem mem_boundary_of_start_mem {Q : CriticalData → Prop} (hQ : IsKernelDetermined Q)
    (hcurved : ∀ M a J, IsFoldData ε (-3) 3 M a J → ¬ Q J)
    {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
    (z : ((corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S).obj d).obj l)
    (h : (criticalSub Q).Mem (((start _ ≫ A.bendCylinder Rd).app d).app l z)) :
    ((part (boundary 1 unitIndex)).boxSub (⊥ : S.Subcomplex)).Mem z := by
  by_contra hno
  refine bendCylinder_notMem hQ (((start (corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S)).app
    d).app l z) (fun hb ↦ hno (Or.inl hb)) (stdSimplex.vertex 0) (X := -1) ?_
    (fun M a J _ hJ ↦ hcurved M a J ?_) h
  · rw [(iteratedDeriv_pairProfile _ _).1]
    have : (edgeParam (((start (corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S)).app d).app l
        z).2 (stdSimplex.vertex 0) : ℝ) = 0 := edgeParam_ι₀ z _
    rw [this]
    norm_num
  · simpa using hJ

end PairData

end CobordismLow.Sites
