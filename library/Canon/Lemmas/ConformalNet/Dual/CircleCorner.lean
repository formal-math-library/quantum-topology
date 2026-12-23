/-
The summands of a representation on the circle.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleIndex
import Canon.Lemmas.ConformalNet.Summand

/-!
# The summands of a representation on the circle

The projection of a central family of a net acts by the same operator on every arc of a
representation on the circle. On its range the summand of the net is represented, a vacuum
representation restricting to a vacuum representation, and the algebras of arcs to their central
corners.

## Main results

* `ConformalNet.Net.CircleRep.act_proj_eq`: the operator of a central family.
* `ConformalNet.Net.CircleRep.corner`: the representation of the summand.
* `ConformalNet.Net.CircleRep.IsVacuum.corner`: it is a vacuum representation.
* `ConformalNet.Net.CircleRep.centralCorner_twoArcs`: the algebra of two arcs of the summand.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Net

variable {A : Net}

namespace CircleRep

variable (C : CircleRep A) (P : CentralFamily A)

/-- On a subarc the projection acts as on the arc. -/
theorem act_proj_of_le {J K : Interval} (hJ : J.hi - J.lo < 4) (hK : K.hi - K.lo < 4)
    (h₁ : K.lo ≤ J.lo) (h₂ : J.hi ≤ K.hi) :
    C.act K hK (P.proj K) = C.act J hJ (P.proj J) := by
  rw [← P.map_proj (Interval.Emb.incl (I := J) (J := K) h₁ h₂)]
  exact C.act_incl hJ hK _ (fun _ => rfl) _

/-- **The projection of a central family acts alike on all arcs.** -/
theorem act_proj_eq {J K : Interval} (hJ : J.hi - J.lo < 4) (hK : K.hi - K.lo < 4) :
    C.act J hJ (P.proj J) = C.act K hK (P.proj K) := by
  let I : ℝ → Interval := fun x => ⟨x, x + 1, by linarith⟩
  have hI : ∀ x, (I x).hi - (I x).lo < 4 := fun x => by
    show x + 1 - x < 4
    linarith
  have hnear : ∀ x y, x ≤ y → y ≤ x + 1 →
      C.act (I x) (hI x) (P.proj (I x)) = C.act (I y) (hI y) (P.proj (I y)) := by
    intro x y h₁ h₂
    have hL : x + 2 - x < 4 := by linarith
    rw [← C.act_proj_of_le P (hI x) (K := ⟨x, x + 2, by linarith⟩) hL le_rfl
        (show x + 1 ≤ x + 2 by linarith),
      ← C.act_proj_of_le P (hI y) (K := ⟨x, x + 2, by linarith⟩) hL h₁
        (show y + 1 ≤ x + 2 by linarith)]
  have hfar : ∀ (n : ℕ) (x y : ℝ), x ≤ y → y ≤ x + n →
      C.act (I x) (hI x) (P.proj (I x)) = C.act (I y) (hI y) (P.proj (I y)) := by
    intro n
    induction n with
    | zero =>
      intro x y h₁ h₂
      exact hnear x y h₁ (by simp at h₂; linarith)
    | succ n ih =>
      intro x y h₁ h₂
      push_cast at h₂
      rcases le_total y (x + n) with h | h
      · exact ih x y h₁ h
      · exact (ih x (x + n) (by linarith [n.cast_nonneg (α := ℝ)]) le_rfl).trans
          (hnear _ y h (by linarith))
  have hall : ∀ x y : ℝ,
      C.act (I x) (hI x) (P.proj (I x)) = C.act (I y) (hI y) (P.proj (I y)) := by
    intro x y
    obtain ⟨n, hn⟩ := exists_nat_ge |y - x|
    rcases le_total x y with h | h
    · exact hfar n x y h (by linarith [le_abs_self (y - x)])
    · exact (hfar n y x h (by linarith [neg_abs_le (y - x)])).symm
  have hone : ∀ {L : Interval} (hL : L.hi - L.lo < 4),
      C.act L hL (P.proj L) = C.act (I L.lo) (hI L.lo) (P.proj (I L.lo)) := by
    intro L hL
    let M : Interval := ⟨L.lo, min L.hi (L.lo + 1), lt_min L.lt (by linarith)⟩
    have hM : M.hi - M.lo < 4 := by
      show min L.hi (L.lo + 1) - L.lo < 4
      linarith [min_le_right L.hi (L.lo + 1)]
    rw [C.act_proj_of_le P hM hL le_rfl (min_le_left _ _),
      ← C.act_proj_of_le P hM (hI L.lo) le_rfl (min_le_right _ _)]
  rw [hone hJ, hone hK]
  exact hall _ _

/-- The operator of a central family. -/
def projAct : C.space →L[ℂ] C.space :=
  C.act upperHalf upperHalf_length (P.proj upperHalf)

/-- Every arc gives the operator of a central family. -/
theorem act_proj {J : Interval} (hJ : J.hi - J.lo < 4) :
    C.act J hJ (P.proj J) = C.projAct P :=
  C.act_proj_eq P hJ upperHalf_length

/-- The operator of a central family is a projection. -/
theorem isStarProjection_projAct : IsStarProjection (C.projAct P) :=
  (P.isStarProjection upperHalf).map (C.act upperHalf upperHalf_length)

/-- The operator of a central family commutes with every arc. -/
theorem commute_projAct {J : Interval} (hJ : J.hi - J.lo < 4) (x : (A.alg J).Elements) :
    Commute (C.projAct P) (C.act J hJ x) := by
  rw [← C.act_proj P hJ]
  exact (P.commute J x).map (C.act J hJ)

/-- On the range of the projection an element and its part in the summand act alike. -/
theorem act_extend_projection {J : Interval} (hJ : J.hi - J.lo < 4) (x : (A.alg J).Elements)
    (v : fixedSpace (C.projAct P)) :
    C.act J hJ (P.extend J (P.projection J x)) v = C.act J hJ x v := by
  rw [P.extend_projection, _root_.map_mul, mul_apply_eq_comp, C.act_proj P hJ,
    (mem_fixedSpace _).1 v.2]

/-- The representation of a summand on the range of its projection. -/
def corner : CircleRep P.summand where
  space := fixedSpace (C.projAct P)
  act J hJ := cornerRep (P.proj_mem_centreAlgebra J) (P.isStarProjection_coe J) (C.act J hJ)
    (C.act_proj P hJ)
  act_normal J hJ := isNormalMap_cornerRep _ _ _ _ (C.act_normal J hJ)
  act_incl {J K} hJ hK f hf x := by
    obtain ⟨x, rfl⟩ := P.projection_surjective J x
    refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
    rw [P.summand_map_projection]
    show C.act K hK (P.extend K (P.projection K (A.map f x))) v.1 =
      C.act J hJ (P.extend J (P.projection J x)) v.1
    rw [C.act_extend_projection P hK, C.act_extend_projection P hJ, C.act_incl hJ hK f hf]
  act_translate {J K} hJ hK f hf x := by
    obtain ⟨x, rfl⟩ := P.projection_surjective J x
    refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
    rw [P.summand_map_projection]
    show C.act K hK (P.extend K (P.projection K (A.map f x))) v.1 =
      C.act J hJ (P.extend J (P.projection J x)) v.1
    rw [C.act_extend_projection P hK, C.act_extend_projection P hJ, C.act_translate hJ hK f hf]
  act_comm {J K} hJ hK h₁ h₂ x y := ContinuousLinearMap.ext fun v => Subtype.ext
    (congrArg (fun T : C.space →L[ℂ] C.space => T v.1)
      (C.act_comm hJ hK h₁ h₂ (P.extend J x) (P.extend K y)).eq)

variable {C}

/-- **The summand of a vacuum representation is a vacuum representation.** -/
theorem IsVacuum.corner (hC : C.IsVacuum) : (C.corner P).IsVacuum := by
  obtain ⟨S, U, hU, hR⟩ := hC
  have hz := P.proj_mem_centreAlgebra upperHalf
  have hp := P.isStarProjection_coe upperHalf
  have hQ : ∀ v, U (S.rep (centralElement hz) v) = C.projAct P (U v) := fun v =>
    hU (P.proj upperHalf) v
  let U' : fixedSpace (S.rep (centralElement hz)) ≃ₗᵢ[ℂ] fixedSpace (C.projAct P) :=
    { toFun := fun v => ⟨U v.1, (mem_fixedSpace _).2 (by
        rw [← hQ, (mem_fixedSpace _).1 v.2])⟩
      map_add' := fun v w => Subtype.ext (map_add U v.1 w.1)
      map_smul' := fun c v => Subtype.ext (map_smul U c v.1)
      invFun := fun w => ⟨U.symm w.1, (mem_fixedSpace _).2 (U.injective (by
        rw [hQ, U.apply_symm_apply]
        exact (mem_fixedSpace _).1 w.2))⟩
      left_inv := fun v => Subtype.ext (U.symm_apply_apply v.1)
      right_inv := fun w => Subtype.ext (U.apply_symm_apply w.1)
      norm_map' := fun v => U.norm_map v.1 }
  refine ⟨S.centralCorner hz hp, U', fun x v => Subtype.ext ?_, fun x v => Subtype.ext ?_⟩
  · exact hU (P.extend upperHalf x) v.1
  · obtain ⟨x, rfl⟩ := P.projection_surjective upperHalf x
    show U ((S.right (P.extend upperHalf (P.projection upperHalf x))).unop v.1) =
      C.act lowerHalf lowerHalf_length (P.extend lowerHalf
        (P.summand.map toLowerHalf (P.projection upperHalf x))) (U v.1)
    rw [P.summand_map_projection, hR, P.extend_projection, P.extend_projection, P.map_mul_proj]

variable (C)

/-- The algebra generated by two arcs of a summand is the corner of that of the net. -/
theorem centralCorner_twoArcs {J K : Interval} (hJ : J.hi - J.lo < 4) (hK : K.hi - K.lo < 4)
    (hz : C.projAct P ∈ centreAlgebra (C.twoArcs J K hJ hK)) :
    centralCorner hz = (C.corner P).twoArcs J K hJ hK := by
  have hgen : ∀ {L : Interval} (hL : L.hi - L.lo < 4),
      C.algebra L hL ≤ C.twoArcs J K hJ hK →
        ∀ (y : (P.summand.alg L).Elements), (C.corner P).act L hL y ∈ centralCorner hz :=
    fun {L} hL hle y => by
      rw [show (C.corner P).act L hL y =
        cornerHom hz ⟨C.act L hL (P.extend L y), hle (C.act_mem_algebra L hL _)⟩ from rfl]
      exact cornerHom_mem hz _
  refine le_antisymm ?_ (generated_le ?_)
  · refine (isGeneratedBy_centralCorner hz (C.isStarProjection_projAct P)
      (isGeneratedBy_generated _)).2 ?_
    rintro _ ⟨⟨w, hw⟩, hwS, rfl⟩
    refine subset_generated _ ?_
    rcases hwS with h | h <;> obtain ⟨x, hx⟩ := IsNormalMap.mem_range.1 h
    · refine Or.inl (IsNormalMap.mem_range.2 ⟨P.projection J x, ?_⟩)
      exact ContinuousLinearMap.ext fun v => Subtype.ext ((C.act_extend_projection P hJ x v).trans
        (congrArg (fun T : C.space →L[ℂ] C.space => T v.1) hx))
    · refine Or.inr (IsNormalMap.mem_range.2 ⟨P.projection K x, ?_⟩)
      exact ContinuousLinearMap.ext fun v => Subtype.ext ((C.act_extend_projection P hK x v).trans
        (congrArg (fun T : C.space →L[ℂ] C.space => T v.1) hx))
  · rintro z (h | h) <;> obtain ⟨y, rfl⟩ := IsNormalMap.mem_range.1 h
    · exact hgen hJ (fun w hw => subset_generated _ (Or.inl hw)) y
    · exact hgen hK (fun w hw => subset_generated _ (Or.inr hw)) y

end CircleRep

end Net

end ConformalNet
