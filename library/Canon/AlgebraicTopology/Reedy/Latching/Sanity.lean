import Canon.AlgebraicTopology.Reedy.Latching
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.CategoryTheory.Limits.Types.Limits

universe w v u v' u'

open CategoryTheory Limits
open Opposite Simplicial HomotopicalAlgebra

namespace CategoryTheory.SimplicialObject

variable {A : Type u'} [Category.{v'} A]

/-- The zeroth matching object `M_0 S` is terminal, being a limit weighted by the empty simplicial
set `∂Δ⁰`. -/
theorem nonempty_isTerminal_matchingObject_zero
    (S : SimplicialObject A) [HasWeightedLimit (∂Δ[0] : SSet.{0}) S] :
    Nonempty (IsTerminal (matchingObject 0 S)) := by
  have boundaryEmpty : ∀ (d : SimplexCategoryᵒᵖ) (x : (∂Δ[0] : SSet.{0}).obj d), False :=
    fun _ ⟨_, hx⟩ ↦ by
      rw [SSet.boundary_zero] at hx
      simp at hx
  refine ⟨IsTerminal.ofUniqueHom
    (fun B ↦ ((∂Δ[0] : SSet.{0}).isLimitWeightedLimCone S).lift (Z := B)
      (fun d x ↦ (boundaryEmpty d x).elim) (fun _ _ x _ ↦ (boundaryEmpty _ x).elim)) ?_⟩
  intro _ _
  exact Functor.weightedLimObjObj.hom_ext fun x ↦ (boundaryEmpty _ x).elim

/-- Projecting the matching map `S_1 ⟶ M_1 S` to the vertex `δ e : [0] ⟶ [1]` of `∂Δ¹` gives
the face operator `d_e = S(δ e)`. -/
theorem matchingMap_one_π_δ (S : SimplicialObject A)
    [HasWeightedLimit (∂Δ[1] : SSet.{0}) S] (e : Fin 2) :
    matchingMap 1 S ≫
        (∂Δ[1] : SSet.{0}).weightedLimObjObjπ S (j := op ⦋0⦌)
          ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ e),
            by rw [SSet.boundary_obj_eq_univ 0 1]; trivial⟩ =
      S.map (SimplexCategory.δ e).op := by
  refine (Functor.isLimitWeightedLimCone_fac (∂Δ[1] : SSet.{0}) S _ _ _).trans ?_
  simp

/-- Test (Riehl, Example 14.1.2): when `K` is a simplicial set, a point of `M_m K` is the same
thing as an `(m-1)`-sphere in `K`, that is, a map `∂Δᵐ ⟶ K`. -/
theorem nonempty_equiv_matchingObject_sSet (m : ℕ) (K : SSet.{0}) :
    Nonempty
      (((∂Δ[m] : SSet.{0}) ⟶ K) ≃ matchingObject m K) :=
  ⟨{ toFun ψ := ((∂Δ[m] : SSet.{0}).isLimitWeightedLimCone K).lift (Z := PUnit)
        (fun d x ↦ TypeCat.ofHom fun _ ↦ ψ.app d x)
        (fun _ _ x θ ↦ by
          ext
          exact (ConcreteCategory.congr_hom (ψ.naturality θ) x).symm) PUnit.unit
     invFun q :=
      { app d := TypeCat.ofHom fun x ↦ (∂Δ[m] : SSet.{0}).weightedLimObjObjπ K x q
        naturality _ _ θ := by
          ext x
          exact (ConcreteCategory.congr_hom (Functor.weightedLimObjObj_w _ K x θ) q).symm }
     left_inv ψ := by
      ext d x
      exact ConcreteCategory.congr_hom
        (Functor.isLimitWeightedLimCone_fac (∂Δ[m] : SSet.{0}) K _ _ x) PUnit.unit
     right_inv q := by
      -- Both sides are points, so compare the corresponding maps out of `PUnit` leg by leg.
      have sameMap := Functor.weightedLimObjObj.hom_ext (W := (∂Δ[m] : SSet.{0})) (F := K)
        (f := ((∂Δ[m] : SSet.{0}).isLimitWeightedLimCone K).lift
          (Z := PUnit)
          (fun d x ↦ TypeCat.ofHom fun _ ↦ (∂Δ[m] : SSet.{0}).weightedLimObjObjπ K x q)
          (fun _ _ x θ ↦ by
            ext
            exact ConcreteCategory.congr_hom (Functor.weightedLimObjObj_w _ K x θ) q))
        (g := TypeCat.ofHom fun _ ↦ q)
        (fun x ↦ by
          ext z
          exact ConcreteCategory.congr_hom
            (Functor.isLimitWeightedLimCone_fac (∂Δ[m] : SSet.{0}) K _ _ x) z)
      exact ConcreteCategory.congr_hom sameMap PUnit.unit }⟩

/-- The zeroth latching object `L_0 S` is initial: its weight consists of the non-injective maps
out of `[0]`, and there are none. -/
theorem nonempty_isInitial_latchingObject_zero
    (S : SimplicialObject A) [HasWeightedColimit (latchingWeight 0) S] :
    Nonempty (IsInitial (latchingObject 0 S)) := by
  have weightEmpty : ∀ (d : SimplexCategoryᵒᵖᵒᵖ) (x : (latchingWeight 0).obj d), False := by
    intro d x
    refine x.2 (SimplexCategory.mono_iff_injective.2 ?_)
    exact Function.injective_of_subsingleton (α := Fin 1) _
  exact ⟨IsInitial.ofUniqueHom
    (fun B ↦ (((latchingWeight 0).isLimitWeightedLimCone S.op).lift (Z := op B)
      (fun d x ↦ (weightEmpty d x).elim) (fun _ _ x _ ↦ (weightEmpty _ x).elim)).unop)
    (fun _ _ ↦ Quiver.Hom.op_inj
      (Functor.weightedLimObjObj.hom_ext fun x ↦ (weightEmpty _ x).elim))⟩

/-- Restricting the latching map `L_1 S ⟶ S_1` along the leg indexed by the non-injective map
`σ 0 : [1] ⟶ [0]` recovers the degeneracy `s_0 = S(σ 0) : S_0 ⟶ S_1`. -/
theorem ι_latchingMap_one_σ (S : SimplicialObject A)
    [HasWeightedColimit (latchingWeight 1) S] :
    (latchingWeight 1).weightedColimObjObjι S (j := op ⦋0⦌)
        ⟨SimplexCategory.σ 0, fun hm ↦
          absurd (SimplexCategory.mono_iff_injective.mp hm (a₁ := 0) (a₂ := 1)
            (Subsingleton.elim (α := Fin 1) _ _)) (by decide)⟩ ≫
      latchingMap 1 S = S.map (SimplexCategory.σ 0).op :=
  congrArg Quiver.Hom.unop <|
    Functor.isLimitWeightedLimCone_fac (latchingWeight 1) S.op _ _ _

end CategoryTheory.SimplicialObject

namespace HomotopicalAlgebra.ReedyStructure

variable {J : Type u} [Category.{v} J]
  {P Q : MorphismProperty J} [P.IsMultiplicative] [Q.IsMultiplicative]
  {κ : Type w} [LinearOrder κ] [OrderBot κ] [SuccOrder κ] [WellFoundedLT κ]
  (R : ReedyStructure P Q κ)
  {M : Type u'} [Category.{v'} M] (j : J)

private lemma isEmpty_latchingCategory (hj : R.deg j = ⊥) :
    IsEmpty (R.LatchingCategory j) := by
  refine ⟨fun ⟨⟨⟨x⟩, _, ⟨g, hg⟩⟩, hne⟩ ↦ ?_⟩
  have notId : ¬ MorphismProperty.identities J g := by
    intro isId
    obtain ⟨_⟩ := isId
    exact hne ⟨_⟩
  have drop : R.deg x < R.deg j := R.lt₂ g hg notId
  exact not_lt_bot (drop.trans_eq hj)

private lemma isEmpty_matchingCategory (hj : R.deg j = ⊥) :
    IsEmpty (R.MatchingCategory j) := by
  refine ⟨fun ⟨⟨_, ⟨x⟩, ⟨g, hg⟩⟩, hne⟩ ↦ ?_⟩
  have notId : ¬ MorphismProperty.identities J g := by
    intro isId
    obtain ⟨_⟩ := isId
    exact hne ⟨_⟩
  have drop : R.deg x < R.deg j := R.lt₁ g hg notId
  exact not_lt_bot (drop.trans_eq hj)

/-- The latching object at an object of lowest degree is initial. -/
theorem nonempty_isInitial_latchingObject
    (F : J ⥤ M) (hj : R.deg j = ⊥) [HasColimit (R.latchingForget j ⋙ F)] :
    Nonempty (IsInitial (colimit (R.latchingForget j ⋙ F))) := by
  have noObj : IsEmpty (R.LatchingCategory j) := R.isEmpty_latchingCategory j hj
  refine ⟨IsInitial.ofUniqueHom
    (fun B ↦ colimit.desc _
      ⟨B, { app x := isEmptyElim x, naturality x := isEmptyElim x }⟩) ?_⟩
  intro _ _
  exact colimit.hom_ext fun x ↦ isEmptyElim x

/-- The matching object at an object of lowest degree is terminal. -/
theorem nonempty_isTerminal_matchingObject
    (F : J ⥤ M) (hj : R.deg j = ⊥) [HasLimit (R.matchingForget j ⋙ F)] :
    Nonempty (IsTerminal (limit (R.matchingForget j ⋙ F))) := by
  have noObj : IsEmpty (R.MatchingCategory j) := R.isEmpty_matchingCategory j hj
  refine ⟨IsTerminal.ofUniqueHom
    (fun B ↦ limit.lift _
      ⟨B, { app x := isEmptyElim x, naturality x := isEmptyElim x }⟩) ?_⟩
  intro _ _
  exact limit.hom_ext fun x ↦ isEmptyElim x

/-- If `j` has lowest degree, then the relative latching map of `τ` at `j` is invertible if and
only if the component `τ_j` is. -/
theorem isIso_relativeLatchingMap_iff
    (hj : R.deg j = ⊥) {F G : J ⥤ M} (τ : F ⟶ G)
    [HasColimit (R.latchingForget j ⋙ F)]
    [HasColimit (R.latchingForget j ⋙ G)]
    [HasPushout (R.latchingMap F j)
      (colimMap ((R.latchingForget j).whiskerLeft τ))] :
    IsIso (R.relativeLatchingMap j τ) ↔ IsIso (τ.app j) := by
  obtain ⟨initF⟩ := R.nonempty_isInitial_latchingObject j F hj
  obtain ⟨initG⟩ := R.nonempty_isInitial_latchingObject j G hj
  -- A map between initial objects is invertible, hence so is its pushout.
  have isoL : IsIso (colimMap ((R.latchingForget j).whiskerLeft τ)) :=
    ⟨⟨initG.to _, initF.hom_ext _ _, initG.hom_ext _ _⟩⟩
  have split : pushout.inl _ _ ≫ R.relativeLatchingMap j τ = τ.app j := pushout.inl_desc _ _ _
  rw [← split]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ IsIso.of_isIso_comp_left (pushout.inl _ _) _⟩

/-- Identity transformations have invertible relative matching maps. -/
theorem isIso_relativeMatchingMap_id
    (F : J ⥤ M) [HasLimit (R.matchingForget j ⋙ F)]
    [HasPullback (limMap ((R.matchingForget j).whiskerLeft (𝟙 F)))
      (R.matchingMap F j)] :
    IsIso (R.relativeMatchingMap j (𝟙 F)) := by
  have limId : limMap ((R.matchingForget j).whiskerLeft (𝟙 F)) = 𝟙 _ := by
    refine limit.hom_ext fun x ↦ ?_
    rw [limMap_π]
    refine (Category.comp_id _).trans ?_
    exact (Category.id_comp _).symm
  have isoM : IsIso (limMap ((R.matchingForget j).whiskerLeft (𝟙 F))) := by
    rw [limId]
    infer_instance
  have retr : R.relativeMatchingMap j (𝟙 F) ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
  refine ⟨⟨pullback.snd _ _, retr, ?_⟩⟩
  rw [← cancel_mono (pullback.snd _ _), Category.assoc, retr]
  simp

/-- If every object has degree `⊥`, so that all latching objects are initial, then a diagram is
Reedy cofibrant exactly when each of its values is cofibrant. -/
theorem isReedyCofibrant_iff_of_deg_eq_bot
    [ModelCategory M] (F : J ⥤ M) [∀ x, HasColimit (R.latchingForget x ⋙ F)]
    (hbot : ∀ x, R.deg x = ⊥) :
    R.IsReedyCofibrant F ↔ ∀ x, IsCofibrant (F.obj x) := by
  refine forall_congr' fun x ↦ ?_
  obtain ⟨isInit⟩ := R.nonempty_isInitial_latchingObject x F (hbot x)
  rw [isCofibrant_iff_of_isInitial (R.latchingMap F x) isInit, cofibration_iff]

/-- If every object has degree `⊥`, so that all matching objects are terminal, then a diagram is
Reedy fibrant exactly when each of its values is fibrant. -/
theorem isReedyFibrant_iff_of_deg_eq_bot
    [ModelCategory M] (F : J ⥤ M) [∀ x, HasLimit (R.matchingForget x ⋙ F)]
    (hbot : ∀ x, R.deg x = ⊥) :
    R.IsReedyFibrant F ↔ ∀ x, IsFibrant (F.obj x) := by
  refine forall_congr' fun x ↦ ?_
  obtain ⟨isTerm⟩ := R.nonempty_isTerminal_matchingObject x F (hbot x)
  rw [isFibrant_iff_of_isTerminal (R.matchingMap F x) isTerm, fibration_iff]

/-- The constant diagram at the initial object of a model category is Reedy cofibrant. Indeed a
colimit of initial objects is initial, so every latching map goes between initial objects and is
therefore an isomorphism. -/
theorem isReedyCofibrant_const_initial
    [ModelCategory M] [HasInitial M]
    [∀ x, HasColimit (R.latchingForget x ⋙ (Functor.const J).obj (⊥_ M))] :
    R.IsReedyCofibrant ((Functor.const J).obj (⊥_ M)) := fun x ↦ by
  have isInit : IsInitial (colimit (R.latchingForget x ⋙ (Functor.const J).obj (⊥_ M))) := by
    refine IsInitial.ofUniqueHom
      (fun B ↦ colimit.desc _
        ⟨B, { app _ := initial.to B, naturality _ _ _ := initial.hom_ext _ _ }⟩) ?_
    intro _ _
    exact colimit.hom_ext fun _ ↦ initial.hom_ext _ _
  have := isIso_of_isInitial isInit initialIsInitial (R.latchingMap _ x)
  rw [← cofibration_iff]
  infer_instance

/-- The constant diagram at the terminal object `⊤_ M` of a model category `M` is Reedy fibrant.
Indeed a limit of terminal objects is terminal, so every matching map goes between terminal
objects and is therefore an isomorphism. -/
theorem isReedyFibrant_const_terminal
    [ModelCategory M] [HasTerminal M]
    [∀ x, HasLimit (R.matchingForget x ⋙ (Functor.const J).obj (⊤_ M))] :
    R.IsReedyFibrant ((Functor.const J).obj (⊤_ M)) := fun x ↦ by
  have isTerm : IsTerminal (limit (R.matchingForget x ⋙ (Functor.const J).obj (⊤_ M))) := by
    refine IsTerminal.ofUniqueHom
      (fun B ↦ limit.lift (R.matchingForget x ⋙ (Functor.const J).obj (⊤_ M))
        ⟨B, { app _ := terminal.from B, naturality _ _ _ := terminal.hom_ext _ _ }⟩) ?_
    intro _ _
    exact limit.hom_ext fun _ ↦ terminal.hom_ext _ _
  have := isIso_of_isTerminal terminalIsTerminal isTerm
    (R.matchingMap ((Functor.const J).obj (⊤_ M)) x)
  rw [← fibration_iff]
  infer_instance

end HomotopicalAlgebra.ReedyStructure
