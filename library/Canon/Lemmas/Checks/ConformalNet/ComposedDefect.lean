/-
The fusion of two defects is what they generate on a fusion of their vacuum sectors.
-/
import Canon.Lemmas.ConformalNet.Dual.FusionUnique
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionExists
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalUpper

/-!
# The composition of two defects

The composition of two defects `D` and `E` is defined on the horizontal fusion of their vacuum
sectors: on an interval `I` around the upper defect point it is the algebra that `D` on the white
part and `E` on the black part generate there, both continued into the gap between the two defect
points, which collapses to one point.

These algebras are a functor on bicoloured intervals, and it is a fusion of `D` and `E`.  Every
other fusion of the two is given by them as well.

## Main results

* `Checks.ComposedDefect.exists_fusion_composedDefect`: the algebras on the fusion of two vacuum
  sectors are a fusion.
* `Checks.ComposedDefect.exists_rep`: every fusion is given by them.
-/

open VonNeumannAlgebra ConformalNet ConformalNet.BicolouredNet FieldTheoryResults.ConformalNets

namespace Checks.ComposedDefect

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval

variable {A B C : Net} {D : BicolouredNet A B} {E : BicolouredNet B C} {F : BicolouredNet A C}
  {H : Sector D D} {K : Sector E E} (hA : A.IsConformal) (hB : B.IsConformal) (hC : C.IsConformal)
  (hD : D.IsDefect) (hE : E.IsDefect) (hH : H.IsVacuum) (hK : K.IsVacuum) (G : Sector.Gluing H K)

include hB hH hK in
/-- The upper half acts faithfully on the fusion of two vacuum sectors. -/
theorem exists_rep_standard (φ : Fusion D E F) :
    ∃ π : (F.alg standard).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space), Function.Injective π ∧
      IsNormalMap (fun z => π z) ∧
      (∀ x, G.ActsOnFirst (H.upper _ isUpper_leftPart x) (π (φ.left standard x))) ∧
        ∀ y, G.ActsOnSecond (K.upper _ isUpper_rightPart y) (π (φ.right standard y)) := by
  obtain ⟨H', K', hH', hK', G', π, hinj, hn, hl, hr⟩ := φ.realised
  obtain ⟨U, hu, hul⟩ := hH'.exists_unitary_halves hH
  obtain ⟨V, hv, hvl⟩ := hK'.exists_unitary_halves hK
  obtain ⟨e, he₁, he₂⟩ := G'.exists_transport_both G U (Sector.map_black_gluing U hu hul hB) V
    (Sector.map_white_gluing V hv hvl hB)
  refine ⟨e.conjStarAlgEquiv.toStarAlgHom.comp π, e.conjStarAlgEquiv.injective.comp hinj, ?_,
    fun x => he₁ _ _ _ (fun v => ?_) (hl x), fun y => he₂ _ _ _ (fun v => ?_) (hr y)⟩
  · have h := hn.compress (e.symm.toContinuousLinearEquiv : G.space →L[ℂ] G'.space)
      e.symm.toLinearIsometry.norm_toContinuousLinearMap_le
    rwa [e.symm.adjoint_eq_symm] at h
  · rw [← H'.upper_incl isUpper_leftPart isUpper_standard le_rfl (by norm_num [standard, leftPart]),
      ← H.upper_incl isUpper_leftPart isUpper_standard le_rfl (by norm_num [standard, leftPart])]
    exact hu _ v
  · rw [← K'.upper_incl isUpper_rightPart isUpper_standard (by norm_num [standard, rightPart])
        le_rfl,
      ← K.upper_incl isUpper_rightPart isUpper_standard (by norm_num [standard, rightPart]) le_rfl]
    exact hv _ v

include hA hB hC hD hE hH hK in
/-- **Every fusion acts on the fusion of two vacuum sectors**, on each interval around the upper
defect point as the algebra that the two defects generate there. -/
theorem exists_rep (φ : Fusion D E F) {I : BiInterval} (hI : I.IsUpper) :
    ∃ π : (F.alg I).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space), Function.Injective π ∧
      IsNormalMap (fun z => π z) ∧
      (∀ x, G.ActsOnFirst (H.upper _ hI.leftPart x) (π (φ.left I x))) ∧
        ∀ y, G.ActsOnSecond (K.upper _ hI.rightPart y) (π (φ.right I y)) := by
  obtain ⟨π, hn, hl, hr⟩ := exists_fused_upper φ G hB hD hE hI
  obtain ⟨ρ, hρ, hρn, hρl, hρr⟩ := exists_rep_standard hB hH hK G φ
  refine ⟨π, ?_, hn, hl, hr⟩
  obtain ⟨e⟩ := I.nonempty_emb (J := standard) (le_refl (-1 : ℝ)) (le_refl (1 : ℝ))
  obtain ⟨e₁, he₁⟩ := e.exists_isLeftContinuation
  obtain ⟨e₂, he₂⟩ := e.exists_isRightContinuation
  -- an interval that holds `I` and the upper half
  let W : BiInterval := ⟨⟨min I.lo (-1), max I.hi 1, by
      linarith [min_le_left I.lo (-1), le_max_left I.hi 1, I.lt]⟩,
    (min_le_left _ _).trans_lt I.lo_neg, I.hi_pos.trans_le (le_max_left _ _), true⟩
  have hW : W.IsUpper := ⟨rfl, lt_min hI.2.1 (by norm_num), max_lt hI.2.2 (by norm_num)⟩
  obtain ⟨J, hJ, u, hu, hux⟩ := exists_move_white' hA hD H hW.leftPart
    (Emb.incl (I := I.leftPart) (J := W.leftPart) (min_le_left _ _) le_rfl)
    ((Emb.incl (I := standard.leftPart) (J := W.leftPart) (min_le_right _ _) le_rfl).comp e₁)
    fun x hx => ((he₁ x).1 hx).symm
  obtain ⟨J', hJ', w, hw, hwy⟩ := exists_move_black' hC hE K hW.rightPart
    (Emb.incl (I := I.rightPart) (J := W.rightPart) le_rfl (le_max_left _ _))
    ((Emb.incl (I := standard.rightPart) (J := W.rightPart) le_rfl (le_max_right _ _)).comp e₂)
    fun x hx => ((he₂ x).1 hx).symm
  have hux' : ∀ x, H.white J hJ u ∘L H.upper _ hI.leftPart x =
      H.upper _ isUpper_leftPart (D.map e₁ x) ∘L H.white J hJ u := fun x =>
    (congrArg (H.white J hJ u ∘L ·) (H.upper_incl hI.leftPart hW.leftPart _ _ x)).symm.trans
      ((hux x).trans (congrArg (· ∘L H.white J hJ u) ((congrArg (H.upper _ hW.leftPart)
        (D.map_comp _ _ x)).trans (H.upper_incl isUpper_leftPart hW.leftPart _ _ _))))
  have hwy' : ∀ y, K.black J' hJ' w ∘L K.upper _ hI.rightPart y =
      K.upper _ isUpper_rightPart (E.map e₂ y) ∘L K.black J' hJ' w := fun y =>
    (congrArg (K.black J' hJ' w ∘L ·) (K.upper_incl hI.rightPart hW.rightPart _ _ y)).symm.trans
      ((hwy y).trans (congrArg (· ∘L K.black J' hJ' w) ((congrArg (K.upper _ hW.rightPart)
        (E.map_comp _ _ y)).trans (K.upper_incl isUpper_rightPart hW.rightPart _ _ _))))
  obtain ⟨Φ, -, hΦ⟩ := G.product.exists_rep_first (Q := (A.alg J).alg) (H.white J hJ)
    (H.white_normal J hJ) fun a y => H.white_black_comm hJ isBlack_gluingBlack a _
  obtain ⟨Ψ, -, hΨ⟩ := G.product.exists_rep_second (Q := (C.alg J').alg) (K.black J' hJ')
    (K.black_normal J' hJ') fun a n => (K.white_black_comm isWhite_gluingWhite hJ' _ a).symm
  let bv (T : H.space →L[ℂ] H.space) (hT : ∀ y, T ∘L (H.firstBimodule.right y).unop =
      (H.firstBimodule.right y).unop ∘L T) (ξ : G.std.boundedVectors H.firstBimodule) :
      G.std.boundedVectors H.firstBimodule :=
    G.std.boundedVectorsComp (X := H.firstBimodule) (X' := H.firstBimodule) T hT ξ
  let bvU := bv (H.white J hJ u) fun y => H.white_black_comm hJ isBlack_gluingBlack u _
  have hUΨ : ∀ ξ η, Ψ w (Φ u (G.product.tmul ξ η)) =
      G.product.tmul (bvU ξ) (K.black J' hJ' w η) := fun ξ η =>
    (congrArg (Ψ w) (hΦ u ξ (bvU ξ) η rfl)).trans (hΨ w _ η)
  have hT : ∀ z, (Ψ w * Φ u) ∘L π z = ρ (F.map e z) ∘L (Ψ w * Φ u) := by
    refine Sector.comp_eq_of_generated (π' := compHom ρ (F.map e) (F.map_oriented e) hI.1) hn
      (isNormalMap_comp (φ := fun z => F.map e z) (π := fun z => ρ z) (F.map_oriented e).normal hρn)
      (map_star (φ.left I).toStarAlgHom) (map_star (φ.right I).toStarAlgHom) (φ.generate I) _
      (fun x => G.product.ext_tmul fun ξ η => ?_) fun y => G.product.ext_tmul fun ξ η => ?_
    · have h₁ : π (φ.left I x) (G.product.tmul ξ η) =
          G.product.tmul (bv _ (upper_leftPart_comp_right H hI x) ξ) η := hl x ξ _ η rfl
      have h₂ : ρ (F.map e (φ.left I x)) (G.product.tmul (bvU ξ) (K.black J' hJ' w η)) =
          G.product.tmul (bv _ (upper_leftPart_comp_right H isUpper_standard (D.map e₁ x)) (bvU ξ))
            (K.black J' hJ' w η) :=
        (congrArg (fun z => ρ z _) (φ.left_natural e e₁ he₁ x)).symm.trans (hρl _ _ _ _ rfl)
      refine ((congrArg (fun v => Ψ w (Φ u v)) h₁).trans (hUΨ _ η)).trans ((congrArg
        (G.product.tmul · _) (Subtype.ext ?_)).trans (h₂.symm.trans
          (congrArg (ρ (F.map e (φ.left I x))) (hUΨ ξ η).symm)))
      exact congrArg (· ∘L (ξ.1 : G.std.space →L[ℂ] H.space)) (hux' x)
    · have h₂ : ρ (F.map e (φ.right I y)) (G.product.tmul (bvU ξ) (K.black J' hJ' w η)) =
          G.product.tmul (bvU ξ) (K.upper _ isUpper_rightPart (E.map e₂ y) (K.black J' hJ' w η)) :=
        (congrArg (fun z => ρ z _) (φ.right_natural e e₂ he₂ y)).symm.trans (hρr _ _ _)
      exact ((congrArg (fun v => Ψ w (Φ u v)) (hr y ξ η)).trans (hUΨ _ _)).trans ((congrArg
        (G.product.tmul _) (DFunLike.congr_fun (hwy' y) η)).trans (h₂.symm.trans
          (congrArg (ρ (F.map e (φ.right I y))) (hUΨ ξ η).symm)))
  have hTu : IsUnit (Ψ w * Φ u) :=
    Unitary.isUnit_coe (U := ⟨_, mul_mem (apply_mem_unitary Ψ hw) (apply_mem_unitary Φ hu)⟩)
  exact fun z z' h => F.map_injective e (hρ (hTu.mul_right_cancel
    ((hT z).symm.trans ((congrArg ((Ψ w * Φ u) ∘L ·) h).trans (hT z')))))

/-- A normal representation of a fusion has the algebra generated by the two defects as image. -/
theorem range_eq_centralizer (φ : Fusion D E F) {I : BiInterval} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (π : (F.alg I).Elements →⋆ₐ[ℂ] (V →L[ℂ] V)) (hπ : IsNormalMap (fun z => π z)) :
    Set.range π = Set.centralizer (Set.centralizer
      (Set.range (fun x => π (φ.left I x)) ∪ Set.range fun y => π (φ.right I y))) := by
  have h : Set.centralizer (Set.range π) = Set.centralizer
      (Set.range (fun x => π (φ.left I x)) ∪ Set.range fun y => π (φ.right I y)) := by
    refine Set.Subset.antisymm (Set.centralizer_subset ?_) fun T hT => ?_
    · rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
      exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
    · rintro _ ⟨z, rfl⟩
      exact (Sector.comp_eq_of_generated hπ hπ (map_star (φ.left I).toStarAlgHom)
        (map_star (φ.right I).toStarAlgHom) (φ.generate I) T
        (fun x => (hT _ (Or.inl ⟨x, rfl⟩)).symm) (fun y => (hT _ (Or.inr ⟨y, rfl⟩)).symm) z).symm
  rw [← h]
  exact (IsNormalMap.centralizer_centralizer_range π hπ).symm

include hA hB hC hD hE hH hK in
/-- **The algebras that two defects generate on the fusion of their vacuum sectors are a fusion of
the two**, when the nets are conformal. -/
theorem exists_fusion_composedDefect : ∃ (F : BicolouredNet A C) (φ : Fusion D E F),
    ∀ I (hI : I.IsUpper),
    ∃ π : (F.alg I).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space), Function.Injective π ∧
      (∀ x, G.ActsOnFirst (H.upper _ hI.leftPart x) (π (φ.left I x))) ∧
      (∀ y, G.ActsOnSecond (K.upper _ hI.rightPart y) (π (φ.right I y))) ∧
      Set.range π = Set.centralizer (Set.centralizer
        (Set.range (fun x => π (φ.left I x)) ∪ Set.range fun y => π (φ.right I y))) := by
  obtain ⟨F, ⟨φ⟩⟩ := FieldTheoryResults.ConformalNets.exists_fusion hA hB hC hD hE hH hK
  refine ⟨F, φ, fun I hI => ?_⟩
  obtain ⟨π, hπ, hn, hl, hr⟩ := exists_rep hA hB hC hD hE hH hK G φ hI
  exact ⟨π, hπ, hl, hr, range_eq_centralizer φ π hn⟩

end Checks.ComposedDefect
