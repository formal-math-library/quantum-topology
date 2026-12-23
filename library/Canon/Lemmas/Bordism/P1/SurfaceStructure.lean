/-
Every closed oriented surface has a p₁-structure.
-/
import Canon.Lemmas.Bordism.P1Cylinder
import Canon.Lemmas.FurtherNotions.P1Number.Extension

/-!
# Existence of `p₁`-structures on surfaces

A `p₁`-structure of a bordism restricts to its incoming end.  The cylinder over a closed oriented
surface has a `p₁`-structure, so the surface has one on the sum of a line and the tangent bundle.

## Main results

* `BordismB.inEndStructure`: the `p₁`-structure of the incoming end.
* `BordismB.nonempty_p1Structure`: the `p₁`-structure of a surface.
-/

open Module Set Manifold BordismB.P1Cylinder
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 2}

/-- A vector of `ℝ ⊕ T_y M` as a tangent vector of `[0, ∞) × M` at `(0, y)`. -/
def lineVector (y : M.carrier) : (Fin 1 → ℝ) × TangentSpace (𝓡 2) y →ₗ[ℝ]
    TangentSpace ((𝓡∂ 1).prod (𝓡 2)) ((halfLineMk 0, y) : EuclideanHalfSpace 1 × M.carrier) :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).symm.toLinearMap ∘ₗ LinearMap.fst ℝ _ _).prod
    (LinearMap.snd ℝ (Fin 1 → ℝ) (TangentSpace (𝓡 2) y))

theorem mfderiv_val_zero (v : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) 0 v = v 0 := by
  rw [(hasMFDerivAt_subtypeVal_Icc_of_lt 0 1 (z := 0) (by simp)).mfderiv]
  rfl

theorem orientation_upBasis_zero (t : EuclideanHalfSpace 1) :
    (upBasis 0).orientation = halfLine.toFun t := by
  rw [upBasis, if_pos (by simp)]
  rfl

/-- **The `p₁`-structure of the incoming end** of a bordism. -/
def inEndStructure (W : BordismB M N) (θ : P1Lift W.orientation 0) :
    P1Lift M.orientation 1 where
  toFun y := θ.toFun (W.inCollar (halfLineMk 0, y)) ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ
    (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) W.inCollar (halfLineMk 0, y)).toLinearMap ∘ₗ lineVector y
  continuous_toFun := by
    have h₁ : Continuous fun q : (Fin 1 → ℝ) × TangentBundle (𝓡 2) M.carrier =>
        (equivTangentBundleProd (𝓡∂ 1) (EuclideanHalfSpace 1) (𝓡 2) M.carrier).symm
          (⟨halfLineMk 0, (EuclideanSpace.equiv (Fin 1) ℝ).symm q.1⟩, q.2) :=
      (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
        (((FiberBundle.continuous_totalSpaceMk (EuclideanSpace ℝ (Fin 1))
          (TangentSpace (𝓡∂ 1)) (halfLineMk 0)).comp
            ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp continuous_fst)).prodMk
          continuous_snd)
    exact θ.continuous_toFun.comp (continuous_const.prodMk
      ((W.isLocalDiffeomorph_inCollar.contMDiff.continuous_tangentMap (by simp)).comp h₁))
  add_finrank := by simp
  det_sign y := by
    obtain ⟨A, hA, hAo⟩ := W.preserves_inCollar (halfLineMk 0, y)
    let c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      Module.finBasis ℝ _
    have hn : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) =
        finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) := by simp
    let b₁ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)))) ℝ
        (TangentSpace ((𝓡∂ 1).prod (𝓡 2)) ((halfLineMk 0, y) : EuclideanHalfSpace 1 × M.carrier)) :=
      prodFrame 0 c
    let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))))) ℝ
        (TangentSpace (𝓡∂ (2 + 1)) (W.inCollar (halfLineMk 0, y))) :=
      (b₁.map A).reindex (finCongr hn)
    obtain ⟨r, hr, hiff, hdet⟩ := θ.det_sign (W.inCollar (halfLineMk 0, y)) b₀
    refine P1Lift.det_sign_of_basis (by simp) _ c hr (hiff.trans ?_) ?_
    · refine Iff.trans ?_ (orientation_prodFrame_iff 0 c (M.orientation.toFun y))
      rw [← hAo]
      simp only [b₀, Basis.orientation_reindex, Basis.orientation_map]
      refine (Equiv.injective _).eq_iff.trans ((Equiv.injective _).eq_iff.trans ?_)
      rw [orientation_upBasis_zero (halfLineMk 0)]
      rfl
    · have h : 1 + finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 3 := by simp
      have h' : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) := by simp
      rw [← hdet]
      congr 1
      ext i j
      refine congrArg (fun u => θ.toFun (W.inCollar (halfLineMk 0, y)) u i) ?_
      have hj : stabilizedFrame (k := 0) (x := W.inCollar (halfLineMk 0, y)) θ.add_finrank (⇑b₀) j =
          ((0 : Fin 0 → ℝ), A (b₁ (finCongr h' j))) :=
        Prod.ext (funext fun i => i.elim0) (by
          simp [stabilizedFrame, Fin.append, Fin.addCases, b₀])
      have e : stabilizedFrame (I := 𝓡 2) (x := y) h (⇑c) j =
          ((fun _ => (prodFrame 0 c (finCongr h' j)).1 0), (prodFrame 0 c (finCongr h' j)).2) :=
        (prodFrame_apply 0 c h h' j).symm.trans (Prod.ext (funext fun _ => mfderiv_val_zero _) rfl)
      have hv : lineVector y (stabilizedFrame h (⇑c) j) = b₁ (finCongr h' j) := by
        refine (congrArg (lineVector y) e).trans (Prod.ext ?_ rfl)
        refine PiLp.ext fun i => ?_
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rfl
      refine Eq.trans (b := ((0 : Fin 0 → ℝ), A (b₁ (finCongr h' j)))) (Prod.ext rfl ?_) hj.symm
      exact (congrArg (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) W.inCollar (halfLineMk 0, y)) hv).trans
        (hA _).symm

/-- **Every closed oriented surface has a `p₁`-structure** on the sum of a line and its tangent
bundle. -/
theorem nonempty_p1Structure (M : ClosedOrientedManifold 2) :
    Nonempty (P1Lift M.orientation 1) := by
  obtain ⟨θ, -⟩ := FurtherNotions.P1.exists_p1Structure_eq (φ := fun _ => 0) (cylinder M).orientation
    (by simp) isOpen_empty isClosed_empty le_rfl (by simp [ContinuousOn]) (by simp)
  exact ⟨inEndStructure _ θ⟩

end BordismB
