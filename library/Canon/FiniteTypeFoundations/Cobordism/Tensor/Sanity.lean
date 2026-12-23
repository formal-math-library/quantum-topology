/-
Tests for the sum along the side of cobordisms.
-/
import Canon.FiniteTypeFoundations.Cobordism.Tensor
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.IdentityTensor
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.SumHandlebody
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.SumHomology
import Canon.Lemmas.FiniteTypeFoundations.IdentityCobordism
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.SumModel
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.TensorExists
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.TensorLagrangian
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Canon.Lemmas.FiniteTypeFoundations.Examples.SumOrder
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.TensorUnique
import Canon.Lemmas.FiniteTypeFoundations.CobordismClasses

/-!
# Tests for sums along the side

The two summands of `F_(g + h)` cover it, meet in one segment and translate the handles, so they
carry meridian and parallel classes to those of the translated handles and the Lagrangians into
the Lagrangian.  Sums exist, are unique, put the first factor on the left and keep the Lagrangian
cobordisms.
-/

noncomputable section

namespace FiniteTypeFoundations.TensorSanity

open CategoryTheory AlgebraicTopology Set Topology


variable {g f h k : ℕ}

/-! ### The summands -/

/-- `F_(g + h)` is `F_g ♮ F_h`: the summands cover it and meet exactly in the inner edges. -/
theorem boundarySum_surface (g h : ℕ) :
    range (sumLeft g h) ∪ range (sumRight g h) = univ ∧
      ∀ p q, sumLeft g h p = sumRight g h q ↔ (p : Space) 0 = 1 ∧ (q : Space) 0 = -1 ∧
        (p : Space) 1 = (q : Space) 1 ∧ (p : Space) 2 = (q : Space) 2 :=
  ⟨range_sumLeft_union_range_sumRight g h, sumLeft_eq_sumRight_iff⟩

/-- The summands are embedded and the outer edges stay. -/
theorem summands_injective (g h : ℕ) :
    Function.Injective (sumLeft g h) ∧ Function.Injective (sumRight g h) ∧
      leftCoord g h (-1) = -1 ∧ rightCoord g h 1 = 1 :=
  ⟨sumLeft_injective g h, sumRight_injective g h, leftCoord_neg_one g h, rightCoord_one g h⟩

/-- The left summand translates a handle point to the same handle. -/
theorem leftPoint_handlePoint (i : Fin g) {X : ℝ} (hX : X ≤ 11 / 24) (y z : ℝ) :
    leftPoint g h (handlePoint i X y z) = handlePoint (i.castAdd h) X y z := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
  have hg : ((g : ℝ) + 1) ≠ 0 := by positivity
  have e : ((g : ℝ) + 1) / 2 * (handlePoint i X y z 0 + 1) = (i : ℕ) + 1 + X := by
    simp [handlePoint]; field_simp
  refine space_ext ?_ rfl rfl
  show leftCoord g h (handlePoint i X y z 0) = _
  rw [leftCoord, e, leftStretch_of_le (by linarith)]
  simp [handlePoint]

/-- The right summand translates a handle point to the handle `g` places later. -/
theorem rightPoint_handlePoint (i : Fin h) {X : ℝ} (hX : -(11 / 24) ≤ X) (y z : ℝ) :
    rightPoint g h (handlePoint i X y z) = handlePoint (i.natAdd g) X y z := by
  have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hh : ((h : ℝ) + 1) ≠ 0 := by positivity
  have e : ((h : ℝ) + 1) / 2 * (handlePoint i X y z 0 + 1) = (i : ℕ) + 1 + X := by
    simp [handlePoint]; field_simp
  refine space_ext ?_ rfl rfl
  show rightCoord g h (handlePoint i X y z 0) = _
  rw [rightCoord, e, rightStretch_of_ge g (by linarith)]
  simp [handlePoint]
  ring

/-- The left summand carries `α_i` and `β_i` to `α_i` and `β_i`. -/
theorem sumLeft_classes (i : Fin g) :
    firstHomologyMap (sumLeft g h) (meridianClass i) = meridianClass (i.castAdd h) ∧
      firstHomologyMap (sumLeft g h) (parallelClass i) = parallelClass (i.castAdd h) := by
  constructor
  · refine map_loopHomology (sumLeft g h) _ _ _ _ _ _ fun t => ?_
    exact Subtype.ext (leftPoint_handlePoint i (by norm_num) _ _)
  · refine map_loopHomology (sumLeft g h) _ _ _ _ _ _ fun t => ?_
    refine Subtype.ext (leftPoint_handlePoint i ?_ _ _)
    linarith [Real.cos_le_one t]

/-- The right summand carries `α_i` and `β_i` to `α_(g + i)` and `β_(g + i)`. -/
theorem sumRight_classes (i : Fin h) :
    firstHomologyMap (sumRight g h) (meridianClass i) = meridianClass (i.natAdd g) ∧
      firstHomologyMap (sumRight g h) (parallelClass i) = parallelClass (i.natAdd g) := by
  constructor
  · refine map_loopHomology (sumRight g h) _ _ _ _ _ _ fun t => ?_
    exact Subtype.ext (rightPoint_handlePoint i (by norm_num) _ _)
  · refine map_loopHomology (sumRight g h) _ _ _ _ _ _ fun t => ?_
    refine Subtype.ext (rightPoint_handlePoint i ?_ _ _)
    linarith [Real.neg_one_le_cos t]

/-- The summands carry the Lagrangians into the Lagrangian. -/
theorem sum_lagrangian (g h : ℕ) :
    (surfaceLagrangian g).map (firstHomologyMap (sumLeft g h)) ≤ surfaceLagrangian (g + h) ∧
      (surfaceLagrangian h).map (firstHomologyMap (sumRight g h)) ≤ surfaceLagrangian (g + h) :=
  ⟨map_surfaceLagrangian_sumLeft g h, map_surfaceLagrangian_sumRight g h⟩

/-! ### Sums -/

/-- Sums of homeomorphic factors are homeomorphic, compatibly with the parametrisations. -/
theorem isTensor_unique {M : Cobordism g f} {N : Cobordism h k}
    {P P' : Cobordism (g + h) (f + k)} (hP : Cobordism.IsTensor M N P)
    (hP' : Cobordism.IsTensor M N P') :
    ∃ F : P.carrier ≃ₜ P'.carrier, ∀ p, F (P.param p) = P'.param p :=
  hP.exists_homeomorph hP' (Homeomorph.refl _) (fun _ => rfl) (Homeomorph.refl _) fun _ => rfl

/-- The sum is unique as an oriented cobordism: the orientation is not a further choice. -/
theorem isTensor_equivalent {M : Cobordism g f} {N : Cobordism h k}
    {P P' : Cobordism (g + h) (f + k)} (hP : Cobordism.IsTensor M N P)
    (hP' : Cobordism.IsTensor M N P') : P.Equivalent P' :=
  hP.equivalent hP' (Cobordism.Equivalent.refl M) (Cobordism.Equivalent.refl N)

/-- Every two cobordisms have a sum. -/
theorem isTensor_exists (M : Cobordism g f) (N : Cobordism h k) :
    ∃ P, Cobordism.IsTensor M N P :=
  Cobordism.exists_isTensor M N

/-- The left half of the cube, as a copy of the cube. -/
def cubeLeft : C(standardCube, standardCube) :=
  ⟨fun q => ⟨!₂[leftCoord 0 0 (q.1 0), q.1 1, q.1 2],
    abs_leftCoord_le q.2.1, q.2.2.1, q.2.2.2⟩, by fun_prop⟩

/-- The right half of the cube, as a copy of the cube. -/
def cubeRight : C(standardCube, standardCube) :=
  ⟨fun q => ⟨!₂[rightCoord 0 0 (q.1 0), q.1 1, q.1 2],
    abs_rightCoord_le q.2.1, q.2.2.1, q.2.2.2⟩, by fun_prop⟩

/-- **Two cubes side by side are a cube.** -/
theorem isTensor_cube :
    Cobordism.IsTensor cubeCobordism cubeCobordism (cubeCobordism : Cobordism (0 + 0) (0 + 0)) := by
  have hl : Function.Injective cubeLeft := fun a b e => by
    have e' : (cubeLeft a : Space) = cubeLeft b := congrArg Subtype.val e
    exact Subtype.ext (space_ext ((strictMono_leftCoord 0 0).injective (congrArg (· 0) e'))
      (congrArg (· 1) e' : _) (congrArg (· 2) e' : _))
  have hr : Function.Injective cubeRight := fun a b e => by
    have e' : (cubeRight a : Space) = cubeRight b := congrArg Subtype.val e
    exact Subtype.ext (space_ext ((strictMono_rightCoord 0 0).injective (congrArg (· 0) e'))
      (congrArg (· 1) e' : _) (congrArg (· 2) e' : _))
  refine ⟨cubeLeft, cubeRight, (cubeLeft.continuous.isClosedEmbedding hl).isEmbedding,
    (cubeRight.continuous.isClosedEmbedding hr).isEmbedding, eq_univ_of_forall fun p => ?_,
    fun a b => ⟨fun e => ?_, ?_⟩, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_,
    fun p q h0 h1 h2 => ?_, fun p q h0 h1 h2 => ?_⟩
  · rcases le_total (p.1 0) (leftCoord 0 0 1) with hs | hs
    · obtain ⟨x, hx, ex⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
        (continuous_leftCoord 0 0).continuousOn (show p.1 0 ∈ Icc _ _ from
          ⟨by rw [leftCoord_neg_one]; exact (abs_le.1 p.2.1).1, hs⟩)
      exact Or.inl ⟨⟨!₂[x, p.1 1, p.1 2], abs_le.2 hx, p.2.2.1, p.2.2.2⟩,
        Subtype.ext (space_ext ex rfl rfl)⟩
    · obtain ⟨x, hx, ex⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
        (continuous_rightCoord 0 0).continuousOn (show p.1 0 ∈ Icc _ _ from
          ⟨by rw [← leftCoord_one_eq]; exact hs, by rw [rightCoord_one]; exact (abs_le.1 p.2.1).2⟩)
      exact Or.inr ⟨⟨!₂[x, p.1 1, p.1 2], abs_le.2 hx, p.2.2.1, p.2.2.2⟩,
        Subtype.ext (space_ext ex rfl rfl)⟩
  · have e' : (cubeLeft a : Space) = cubeRight b := congrArg Subtype.val e
    obtain ⟨ha, hb⟩ := eq_one_of_leftCoord_eq_rightCoord (abs_le.1 a.2.1).2 (abs_le.1 b.2.1).1
      (congrArg (· 0) e' : _)
    exact ⟨⟨a.1 1, abs_le.1 a.2.2.1⟩, ⟨a.1 2, abs_le.1 a.2.2.2⟩,
      Subtype.ext (space_ext ha rfl rfl),
      Subtype.ext (space_ext hb (congrArg (· 1) e' : _).symm (congrArg (· 2) e' : _).symm)⟩
  · rintro ⟨y, z, rfl, rfl⟩
    exact Subtype.ext (space_ext (leftCoord_one_eq 0 0) rfl rfl)
  · refine Subtype.ext ?_
    show leftPoint 0 0 x.1 + vertical = !₂[leftCoord 0 0 ((x.1 + vertical) 0), (x.1 + vertical) 1,
      (x.1 + vertical) 2]
    exact space_ext (by simp [leftPoint, vertical]) (by simp [leftPoint, vertical])
      (by simp [leftPoint, vertical])
  · refine Subtype.ext ?_
    show rightPoint 0 0 x.1 + vertical = !₂[rightCoord 0 0 ((x.1 + vertical) 0),
      (x.1 + vertical) 1, (x.1 + vertical) 2]
    exact space_ext (by simp [rightPoint, vertical]) (by simp [rightPoint, vertical])
      (by simp [rightPoint, vertical])
  · refine Subtype.ext ?_
    show leftPoint 0 0 x.1 - vertical = !₂[leftCoord 0 0 ((x.1 - vertical) 0), (x.1 - vertical) 1,
      (x.1 - vertical) 2]
    exact space_ext (by simp [leftPoint, vertical]) (by simp [leftPoint, vertical])
      (by simp [leftPoint, vertical])
  · refine Subtype.ext ?_
    show rightPoint 0 0 x.1 - vertical = !₂[rightCoord 0 0 ((x.1 - vertical) 0),
      (x.1 - vertical) 1, (x.1 - vertical) 2]
    exact space_ext (by simp [rightPoint, vertical]) (by simp [rightPoint, vertical])
      (by simp [rightPoint, vertical])
  · exact Subtype.ext (space_ext (h0.trans (by simp only [sideLeftCoord]; ring!)) h1 h2)
  · exact Subtype.ext (space_ext (h0.trans (by simp only [sideRightCoord]; ring!)) h1 h2)

/-- The products side by side are the product over the sum: `Id_g ⊗ Id_h = Id_(g+h)`. -/
theorem isTensor_identity (g h : ℕ) :
    Cobordism.IsTensor (Cobordism.identity g) (Cobordism.identity h)
      (Cobordism.identity (g + h)) :=
  Cobordism.isTensor_identity g h

/-- A sum of Lagrangian cobordisms is Lagrangian, as `A_(g + h) = A_g ⊕ A_h`. -/
theorem isTensor_lagrangian {M : Cobordism g f} {N : Cobordism h k}
    {P : Cobordism (g + h) (f + k)} (hP : Cobordism.IsTensor M N P) (hM : M.IsLagrangian)
    (hN : N.IsLagrangian) : P.IsLagrangian :=
  hP.isLagrangian hM hN

/-- The order matters: the product over `F₁` on the left of the handlebody, seen as a cobordism
from `F₁` to the disc, makes their sum, and no sum with the handlebody on the left. -/
theorem isTensor_order :
    ∃ (M : Cobordism 1 0) (N : Cobordism 1 1) (P : Cobordism (1 + 1) (1 + 0)),
      Cobordism.IsTensor N M P ∧
        ¬ Cobordism.IsTensor M N (P : Cobordism (1 + 1) (0 + 1)) := by
  obtain ⟨M, e, he, hM⟩ := exists_capCobordism_top_meridianClass_eq_zero 1
  obtain ⟨P, hP⟩ := Cobordism.exists_isTensor (Cobordism.identity 1) M
  exact ⟨M, Cobordism.identity 1, P, hP, fun hP' =>
    top_meridianClass_ne_zero_of_isTensor e he hP
      (hP'.top_meridianClass_eq_zero (hM (0 : Fin 1)))⟩

/-- The sides of the two factors join the summands of the top to those of the bottom. -/
theorem sideCoord_ends (x : ℝ) :
    sideLeftCoord g f h k x 1 = leftCoord g h x ∧
      sideLeftCoord g f h k x (-1) = leftCoord f k x ∧
      sideRightCoord g f h k x 1 = rightCoord g h x ∧
      sideRightCoord g f h k x (-1) = rightCoord f k x := by
  simp [sideLeftCoord, sideRightCoord]

end FiniteTypeFoundations.TensorSanity

end
