import Canon.HigherFusion.Condensation.Proofs.Fibration.InnerComplete
import Canon.HigherFusion.Condensation.Proofs.Fibration.InnerPowers
import Canon.HigherFusion.Condensation.Proofs.Fibration.MeetingFibres
import Canon.Bridge.Proofs.HigherCat.FibrationComponents

/-!
# Restriction of powers over inner constant diagrams

Let `f` be a map of diagrams in the inner directions which, multiplied by any complete fold
space, is inverted by the fibres over the constant sections of a right fibration over a complete
base. Then restriction of the powers along `f` is a weak equivalence on the maps over the base
out of every inner constant diagram: their underlying fold spaces agree on the fibres.

## Main results

* `HigherFusion.Condensation.IsRightFibration.isWeakEquivalence_postcompOver_powerMap`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

attribute [local instance] Functor.functorCategoryMonoidalClosed

universe u

namespace HigherFusion.Condensation

open Canon Canon.MultiSimplicialSpace

/-- The identification of mapping spaces into the values of a right adjoint of a restriction is
natural in the source. -/
theorem precomp_adjointIso {I J : Type} [SmallCategory I] [SmallCategory J] {F : I ⥤ J}
    {G : (I ⥤ SSet.{u}) ⥤ (J ⥤ SSet.{u})}
    (adj : (Functor.whiskeringLeft I J SSet.{u}).obj F ⊣ G) {W W' : J ⥤ SSet.{u}} (g : W ⟶ W')
    (A : I ⥤ SSet.{u}) :
    mapSpace.precomp g (G.obj A) ≫ (mapSpace.adjointIso adj W A).hom =
      (mapSpace.adjointIso adj W' A).hom ≫ mapSpace.precomp (Functor.whiskerLeft F g) A :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun φ =>
    adj.homEquiv_naturality_left_symm (Functor.whiskerRight g _) φ

variable {n : ℕ}

/-- A diagram constant in the first index is inner constant when it is a fold space. -/
theorem isInnerConstant_innerConst {T : MultiSimplicialSpace.{u} n} (hT : T.IsNFoldSegalSpace) :
    IsInnerConstant ((innerConst n).obj T) := fun _ i v hv => hT.essentiallyConstant i v hv

/-- The constant point is a complete fold space. -/
theorem isCompleteNFoldSegalSpace_pointDiagram (n : ℕ) :
    (pointDiagram.{u} n).IsCompleteNFoldSegalSpace where
  isKan _ := kanComplex_point
  isSegal i k := (isCompleteSegalSpace_direction_pointDiagram i k).toIsSegalSpace
  essentiallyConstant _ _ _ := .id _
  isComplete i k _ := isCompleteSegalSpace_direction_pointDiagram i k

/-- A fibre product along an injective fibration of complete fold spaces is one. -/
theorem isCompleteNFoldSegalSpace_of_isPullback {P A B C : MultiSimplicialSpace.{u} n}
    {p₁ : P ⟶ A} {p₂ : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C} (sq : IsPullback p₁ p₂ f g)
    (hf : IsInjectiveFibration f) (fB : IsInjectivelyFibrant B) (fC : IsInjectivelyFibrant C)
    (hA : A.IsCompleteNFoldSegalSpace) (hB : B.IsCompleteNFoldSegalSpace)
    (hC : C.IsCompleteNFoldSegalSpace) : P.IsCompleteNFoldSegalSpace where
  toIsNFoldSegalSpace := isNFoldSegalSpace_of_isPullback sq hf hA.toIsNFoldSegalSpace
    hB.toIsNFoldSegalSpace hC.toIsNFoldSegalSpace
  isComplete i k hk := isCompleteSegalSpace_direction_of_isPullback sq hf fB fC
    (hA.isComplete i k hk) (hB.isComplete i k hk) (hC.isComplete i k hk)

/-- Restriction along the products on either side with a diagram are weak equivalences
together. -/
theorem isWeakEquivalence_precomp_whiskerRight {J : Type} [SmallCategory J]
    {A A' T G : J ⥤ SSet.{u}} (f : A ⟶ A')
    (h : IsWeakEquivalence (mapSpace.precomp (T ◁ f) G)) :
    IsWeakEquivalence (mapSpace.precomp (f ▷ T) G) := by
  have e : f ▷ T = ((β_ A T).hom ≫ T ◁ f) ≫ (β_ A' T).symm.hom := by simp
  have hiso : ∀ {X Y : J ⥤ SSet.{u}} (i : X ≅ Y), IsIso (mapSpace.precomp i.hom G) := fun i =>
    ⟨mapSpace.precomp i.inv G, by rw [← mapSpace.precomp_comp, i.inv_hom_id,
      mapSpace.precomp_id], by rw [← mapSpace.precomp_comp, i.hom_inv_id,
      mapSpace.precomp_id]⟩
  have := hiso (β_ A T)
  have := hiso (β_ A' T).symm
  rw [e, mapSpace.precomp_comp, mapSpace.precomp_comp]
  exact (IsWeakEquivalence.of_isIso _).comp (h.comp (IsWeakEquivalence.of_isIso _))

/-- Restriction of exponentials along `f` is inverted by the maps out of a diagram constant in
the first index when the product with its values is inverted at the vertex. -/
theorem isWeakEquivalence_postcomp_pre_innerConst {A A' T : MultiSimplicialSpace.{u} n}
    (f : A ⟶ A') (F : MultiSimplicialSpace.{u} (n + 1))
    (h : IsWeakEquivalence (mapSpace.precomp (T ◁ f) ((vertexSlice n).obj F))) :
    IsWeakEquivalence (mapSpace.postcomp ((innerConst n).obj T)
      ((MonoidalClosed.pre ((innerConst n).map f)).app F)) := by
  rw [← IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso
    (mapSpace.diagramExpIso ((innerConst n).obj A) ((innerConst n).obj T) F).hom),
    mapSpace.diagramExpIso_postcomp, IsWeakEquivalence.comp_iff_right
    (IsWeakEquivalence.of_isIso _)]
  have h' := isWeakEquivalence_precomp_whiskerRight f h
  rw [← IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso
    (mapSpace.adjointIso (innerConstAdjunction n) _ F).hom), precomp_adjointIso,
    IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso _)] at h'
  exact h'

/-- A base change of an injective fibration inverted by the maps out of a diagram is inverted by
them. -/
theorem isWeakEquivalence_postcomp_of_isPullback {J : Type} [SmallCategory J]
    {P V R F X : J ⥤ SSet.{u}} {a : P ⟶ V} {ξ : P ⟶ F} {θ : V ⟶ R} {e : F ⟶ R}
    (sq : IsPullback a ξ θ e) (hθ : IsInjectiveFibration θ) (hR : IsInjectivelyFibrant R)
    (h : IsWeakEquivalence (mapSpace.postcomp X θ)) :
    IsWeakEquivalence (mapSpace.postcomp X ξ) := by
  have := hθ.fibration_postcomp X
  have := mapSpace.kanComplex (X := X) hR
  exact .of_rlp (MorphismProperty.of_isPullback (mapSpace.isPullback_postcomp sq X)
    h.rlp_of_fibration)

variable {E B : MultiSimplicialSpace.{u} (n + 1)} {p : E ⟶ B}

/-- A map into a power restricts to the fibres over a constant section. -/
theorem exists_fibre_lift {C : MultiSimplicialSpace.{u} n}
    {V : MultiSimplicialSpace.{u} (n + 1)} (θ : V ⟶ power p C) (t : pointDiagram (n + 1) ⟶ B) :
    ∃ ζ : pullback (θ ≫ powerProj p C) t ⟶ diagramExp ((innerConst n).obj C) (pullback p t),
      IsPullback (pullback.fst (θ ≫ powerProj p C) t) ζ θ (fibreToPower p C t) := by
  have hpt := isTerminalPointDiagram.{u} (n + 1)
  have sq := isPullback_fibreToPower p C t
  refine ⟨sq.lift (pullback.fst _ _ ≫ θ) (hpt.from _) ?_, IsPullback.of_bot ?_
    (sq.lift_fst _ _ _).symm sq⟩
  · rw [Category.assoc, pullback.condition]
    exact congrArg (· ≫ t) (hpt.hom_ext _ _)
  · rw [sq.lift_snd, hpt.hom_ext (hpt.from _) (pullback.snd (θ ≫ powerProj p C) t)]
    exact IsPullback.of_hasPullback _ _

section Comparison

variable {A A' : MultiSimplicialSpace.{u} n} {f : A ⟶ A'} {U U' : MultiSimplicialSpace.{u} (n + 1)}
  {η : U ⟶ power p A} {η' : U' ⟶ power p A'}

/-- The fibres of complete fold spaces over a complete fold base are complete fold spaces. -/
theorem isCompleteNFoldSegalSpace_vertexSlice_fibre (hB : IsInjectivelyFibrant B)
    (hBc : B.IsCompleteNFoldSegalSpace) {V : MultiSimplicialSpace.{u} (n + 1)} {q : V ⟶ B}
    (hq : IsInjectiveFibration q) (hV : (V.slice.obj (op ⦋0⦌)).IsCompleteNFoldSegalSpace)
    (t : pointDiagram (n + 1) ⟶ B) :
    IsInjectivelyFibrant ((vertexSlice n).obj (pullback q t)) ∧
      ((vertexSlice n).obj (pullback q t)).IsCompleteNFoldSegalSpace :=
  ⟨((hq.of_isPullback (IsPullback.of_hasPullback q t)).isInjectivelyFibrant
      isInjectivelyFibrant_pointDiagram).of_adjunction (innerConstAdjunction n),
    isCompleteNFoldSegalSpace_of_isPullback ((IsPullback.of_hasPullback q t).map (vertexSlice n))
      (isInjectiveFibration_vertexSlice_map n hq)
      (isInjectivelyFibrant_pointDiagram.of_adjunction (innerConstAdjunction n))
      (hB.of_adjunction (innerConstAdjunction n)) hV (isCompleteNFoldSegalSpace_pointDiagram n)
      ⟨hBc.toIsNFoldSegalSpace.slice ⦋0⦌, fun i v _ =>
        (isCompleteSegalSpace_direction_succ_iff hB i ((MultiSimplex.cons n).obj (⦋0⦌, v))).2
          (hBc.isCompleteSegalSpace_direction hB i.succ _)⟩⟩

/-- A map of underlying fibrations over restriction of powers is a weak equivalence on the
fibres over a constant section, out of complete fold spaces. -/
theorem isWeakEquivalence_postcomp_fibreMap (hη : IsInjectiveFibration η)
    (hη' : IsInjectiveFibration η') (hR : ∀ C, IsInjectivelyFibrant (power p C))
    (hu : ∀ W, IsInnerConstant W → IsWeakEquivalence (mapSpace.postcomp W η))
    (hu' : ∀ W, IsInnerConstant W → IsWeakEquivalence (mapSpace.postcomp W η'))
    {g : U' ⟶ U} (hg : g ≫ η = η' ≫ powerMap p f)
    (hgp : g ≫ η ≫ powerProj p A = η' ≫ powerProj p A') (t : pointDiagram (n + 1) ⟶ B)
    {T : MultiSimplicialSpace.{u} n} (hT : T.IsCompleteNFoldSegalSpace)
    (hloc : IsWeakEquivalence (mapSpace.precomp (T ◁ f) ((vertexSlice n).obj (pullback p t)))) :
    IsWeakEquivalence (mapSpace.postcomp T ((vertexSlice n).map
      (pullback.map (η' ≫ powerProj p A') t (η ≫ powerProj p A) t g (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hgp.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)))) := by
  refine (mapSpace.isWeakEquivalence_postcomp_map_iff (innerConstAdjunction n) T _).2 ?_
  have hW := isInnerConstant_innerConst hT.toIsNFoldSegalSpace
  obtain ⟨ζ, hζ⟩ := exists_fibre_lift η t
  obtain ⟨ζ', hζ'⟩ := exists_fibre_lift η' t
  have e : pullback.map (η' ≫ powerProj p A') t (η ≫ powerProj p A) t g (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans hgp.symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ ζ =
      ζ' ≫ (MonoidalClosed.pre ((innerConst n).map f)).app (pullback p t) := by
    refine (isPullback_fibreToPower p A t).hom_ext ?_ ((isTerminalPointDiagram _).hom_ext _ _)
    rw [Category.assoc, ← hζ.w, ← Category.assoc, pullback.lift_fst, Category.assoc, hg,
      Category.assoc, ← fibreToPower_powerMap p t f, ← Category.assoc, ← Category.assoc, hζ'.w]
  refine (IsWeakEquivalence.comp_iff_left
    (isWeakEquivalence_postcomp_of_isPullback hζ hη (hR A) (hu _ hW))).1 ?_
  refine (congrArg IsWeakEquivalence ((mapSpace.postcomp_comp _ _ _).symm.trans
    ((congrArg (mapSpace.postcomp _) e).trans (mapSpace.postcomp_comp _ _ _)))).mpr ?_
  exact (isWeakEquivalence_postcomp_of_isPullback hζ' hη' (hR A') (hu' _ hW)).comp
    (isWeakEquivalence_postcomp_pre_innerConst f _ hloc)

/-- A map over the base which is a weak equivalence on fibres over constant sections is one at
the levels where the first index vanishes. -/
theorem isWeakEquivalence_app_of_fibres (hB : IsInjectivelyFibrant B)
    (hBf : B.IsNFoldSegalSpace) {V V' : MultiSimplicialSpace.{u} (n + 1)} {q : V ⟶ B}
    {q' : V' ⟶ B} (hq : IsInjectiveFibration q) (hq' : IsInjectiveFibration q') {g : V' ⟶ V}
    (w : g ≫ q = q')
    (h : ∀ z, IsLevelwiseWeakEquivalence ((vertexSlice n).map
      (pullback.map q' (constSection z) q (constSection z) g (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans w.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))))
    (v : MultiSimplex n) : IsWeakEquivalence (g.app (op ((vertexIndex n).obj v))) := by
  let k := op ((vertexIndex n).obj v)
  have := hB.kanComplex_obj k
  have := hq.fibration_app k
  have := hq'.fibration_app k
  refine isWeakEquivalence_of_fibres_meeting (p := q'.app k) (p' := q.app k)
    (by rw [← NatTrans.comp_app, w]) fun b => ?_
  obtain ⟨c, hc⟩ := (MultiSimplicialSpace.isWeakEquivalence_map_toZero hBf
    (k := (vertexIndex n).obj v) rfl).bijective_mapπ₀.2
    (SSet.π₀.mk b)
  obtain ⟨z, rfl⟩ := c.mk_surjective
  refine ⟨(B.map (MultiSimplex.toZero ((vertexIndex n).obj v)).op).app _ z,
    (SSet.mapπ₀_mk _ _).symm.trans hc, ?_⟩
  have hz : (constSection z).app k = SSet.const (X := Δ[0])
      ((B.map (MultiSimplex.toZero ((vertexIndex n).obj v)).op).app _ z) :=
    SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
      (SSet.yonedaEquiv_const _).symm)
  have sq' := (IsPullback.of_hasPullback q' (constSection z)).map
    ((evaluation _ SSet.{u}).obj k)
  have sq := (IsPullback.of_hasPullback q (constSection z)).map ((evaluation _ SSet.{u}).obj k)
  rw [show ((evaluation _ SSet.{u}).obj k).map (constSection z) = _ from hz] at sq' sq
  refine (IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso sq'.isoPullback.hom)).1 ?_
  have e : sq'.isoPullback.hom ≫ pullback.map _ _ _ _ (g.app k) (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id]; exact (NatTrans.congr_app w k).symm) (by simp) =
      ((vertexSlice n).map (pullback.map q' (constSection z) q (constSection z) g (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans w.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))).app (op v) ≫
        sq.isoPullback.hom := by
    refine pullback.hom_ext ?_ ?_
    · simp only [pullback.map, Category.assoc, pullback.lift_fst,
        IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_fst_assoc]
      exact (NatTrans.congr_app (pullback.lift_fst (f := q) (g := constSection z)
        (pullback.fst q' (constSection z) ≫ g) (pullback.snd q' (constSection z) ≫ 𝟙 _)
        (by rw [Category.assoc, w, Category.comp_id, pullback.condition])) k).symm
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  exact (congrArg IsWeakEquivalence e).mpr ((h z (op v)).comp (IsWeakEquivalence.of_isIso _))

end Comparison

/-- A power of a right fibration with complete fibres over a complete base receives an
underlying fibration with complete fold spaces as its values at each first index. -/
theorem IsRightFibration.exists_underlying_powerProj (hp : IsRightFibration p)
    (hB : IsInjectivelyFibrant B) (hBc : B.IsCompleteNFoldSegalSpace)
    (hfib : ∀ z, ((pullback p (constSection z)).slice.obj (op ⦋0⦌)).IsCompleteNFoldSegalSpace)
    (C : MultiSimplicialSpace.{u} n) :
    ∃ (U : MultiSimplicialSpace.{u} (n + 1)) (η : U ⟶ power p C),
      IsInjectiveFibration η ∧ IsRightFibration (η ≫ powerProj p C) ∧
      (∀ a, IsUnderlyingNFold (sliceMap η a) ∧
        (U.slice.obj (op a)).IsCompleteNFoldSegalSpace) ∧
      ∀ W, IsInnerConstant W → IsWeakEquivalence (mapSpace.postcomp W η) ∧
        ∀ b : W ⟶ B, IsWeakEquivalence (postcompOver η
          (rfl : η ≫ powerProj p C = η ≫ powerProj p C) b) := by
  have hE : IsInjectivelyFibrant E := hp.isInjectiveFibration.isInjectivelyFibrant hB
  have hq := hp.isRightFibration_powerProj hB C
  have hR := hq.isInjectiveFibration.isInjectivelyFibrant hB
  have hEl : ∀ (i : Fin n) k, (E.direction i.succ k).IsCompleteSegalSpace := fun i =>
    hp.isCompleteSegalSpace_direction_succ hB hBc hfib i
  have hBl : ∀ (i : Fin n) k, (B.direction i.succ k).IsCompleteSegalSpace := fun i =>
    hBc.isCompleteSegalSpace_direction hB i.succ
  have hRl : ∀ a (i : Fin n) v,
      (((power p C).slice.obj (op a)).direction i v).IsCompleteSegalSpace := fun a i v => by
    refine (isCompleteSegalSpace_direction_succ_iff hR i
      ((MultiSimplex.cons n).obj (a, v))).2 ?_
    exact isCompleteSegalSpace_direction_of_isPullback (IsPullback.of_hasPullback _ _)
      (isInjectiveFibration_ihom_map p hp.isInjectiveFibration _) hB
      (isInjectivelyFibrant_diagramExp _ hB)
      (isCompleteSegalSpace_direction_exponential hE (hEl i) _ _) (hBl i _)
      (isCompleteSegalSpace_direction_exponential hB (hBl i) _ _)
  exact hq.exists_underlying hB (fun a => hBc.toIsNFoldSegalSpace.slice a)
    (fun a => ⟨fun _ => hR.kanComplex_obj _, fun i v => (hRl a i v).toIsSegalSpace⟩)
    fun a i v _ => hRl a i v

/-- **Restriction of powers.** If `f`, multiplied by complete fold spaces, is inverted by the
fibres of a right fibration over a complete base, then restriction of powers along it is a weak
equivalence on maps over the base out of inner constant diagrams. -/
theorem IsRightFibration.isWeakEquivalence_postcompOver_powerMap (hp : IsRightFibration p)
    (hB : IsInjectivelyFibrant B) (hBc : B.IsCompleteNFoldSegalSpace)
    (hfib : ∀ z, ((pullback p (constSection z)).slice.obj (op ⦋0⦌)).IsCompleteNFoldSegalSpace)
    {A A' : MultiSimplicialSpace.{u} n} (f : A ⟶ A')
    (hloc : ∀ z (T : MultiSimplicialSpace.{u} n), T.IsCompleteNFoldSegalSpace →
      IsWeakEquivalence
        (mapSpace.precomp (T ◁ f) ((pullback p (constSection z)).slice.obj (op ⦋0⦌))))
    {W : MultiSimplicialSpace.{u} (n + 1)} (hW : IsInnerConstant W) (b : W ⟶ B) :
    IsWeakEquivalence (postcompOver (powerMap p f) (powerMap_proj p f) b) := by
  have hq := fun C => hp.isRightFibration_powerProj hB C
  have hR := fun C => (hq C).isInjectiveFibration.isInjectivelyFibrant hB
  obtain ⟨U, η, hη, hU, hUs, hUu⟩ := hp.exists_underlying_powerProj hB hBc hfib A
  obtain ⟨U', η', hη', hU', hUs', hUu'⟩ := hp.exists_underlying_powerProj hB hBc hfib A'
  -- a strict map of the underlying fibrations
  have hU'W : IsInnerConstant U' := fun a i v hv =>
    (hUs' a).2.essentiallyConstant i v hv
  obtain ⟨g, hg⟩ : ∃ g : U' ⟶ U, g ≫ η = η' ≫ powerMap p f := by
    have := hη.fibration_postcomp U'
    have := mapSpace.kanComplex (X := U') (hR A)
    obtain ⟨c, hc⟩ := (hUu U' hU'W).1.bijective_mapπ₀.2
      (SSet.π₀.mk (mapSpace.ofHom (η' ≫ powerMap p f)))
    obtain ⟨x, rfl⟩ := c.mk_surjective
    obtain ⟨x', hx'⟩ := HigherCat.Bridge.exists_app_eq_of_π₀_mk_eq (mapSpace.postcomp U' η) x _
      ((SSet.mapπ₀_mk _ _).symm.trans hc)
    obtain ⟨g, rfl⟩ := mapSpace.ofHom_surjective x'
    rw [mapSpace.postcomp_ofHom] at hx'
    exact ⟨g, mapSpace.ofHom_injective hx'⟩
  have hgp : g ≫ η ≫ powerProj p A = η' ≫ powerProj p A' := by
    rw [← Category.assoc, hg, Category.assoc, powerMap_proj]
  -- it is a weak equivalence on the fibres, so wherever the first index vanishes, hence everywhere
  have hg₀ : ∀ k : MultiSimplex (n + 1), k 0 = ⦋0⦌ → IsWeakEquivalence (g.app (op k)) := by
    intro k hk
    obtain ⟨v, rfl⟩ : ∃ v, k = (vertexIndex n).obj v := ⟨Fin.tail k, by
      funext i
      induction i using Fin.cases with
      | zero => exact hk
      | succ j => rfl⟩
    refine isWeakEquivalence_app_of_fibres hB hBc.toIsNFoldSegalSpace hU.isInjectiveFibration
      hU'.isInjectiveFibration hgp (fun z => ?_) v
    obtain ⟨fT, cT⟩ := isCompleteNFoldSegalSpace_vertexSlice_fibre hB hBc
      hU.isInjectiveFibration (hUs ⦋0⦌).2 (constSection z)
    obtain ⟨fT', cT'⟩ := isCompleteNFoldSegalSpace_vertexSlice_fibre hB hBc
      hU'.isInjectiveFibration (hUs' ⦋0⦌).2 (constSection z)
    exact mapSpace.isLevelwiseWeakEquivalence_of_postcomp _ fT' fT
      (isWeakEquivalence_postcomp_fibreMap hη hη' hR (fun W hW => (hUu W hW).1)
        (fun W hW => (hUu' W hW).1) hg hgp _ cT' (hloc z _ cT'))
      (isWeakEquivalence_postcomp_fibreMap hη hη' hR (fun W hW => (hUu W hW).1)
        (fun W hW => (hUu' W hW).1) hg hgp _ cT (hloc z _ cT))
  have hgw := hU'.isLevelwiseWeakEquivalence_of_first_zero hU hB hgp hg₀
  refine isWeakEquivalence_postcompOver (hq A').isInjectiveFibration (hq A).isInjectiveFibration
    hB _ b ?_
  refine (IsWeakEquivalence.comp_iff_right (hUu' W hW).1).1 ?_
  rw [← mapSpace.postcomp_comp, ← hg, mapSpace.postcomp_comp]
  exact (mapSpace.isWeakEquivalence_postcomp_of_levelwise hgw
    (hU'.isInjectiveFibration.isInjectivelyFibrant hB)
    (hU.isInjectiveFibration.isInjectivelyFibrant hB) W).comp (hUu W hW).1

end HigherFusion.Condensation
