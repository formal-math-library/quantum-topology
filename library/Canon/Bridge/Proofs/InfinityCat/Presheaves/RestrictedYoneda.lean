import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedFamilies
import Canon.Lemmas.FurtherTheory.Yoneda.SimplicialSetEmbedding
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.IsofibrationEquivalence
import Canon.Lemmas.InfinityCat.OverObjectsTarget
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowEnds
import Canon.Lemmas.InfinityCat.PrRLimits.IsofibrationOp
import Canon.Lemmas.InfinityCat.Proofs.FullFunctorColimits
import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.InfinityCat.LocalObjects.OverContraction
import Canon.Lemmas.InfinityCat.Multilinear.Basic

/-!
# The Yoneda embedding of a full subcategory

Let `D` be a full subcategory of an infinity-category `C`.  The twisted arrows of `D` are those of
`C` between objects of `D`, so a Yoneda embedding of `C` followed by restriction of presheaves to
`D` is on `D` a Yoneda embedding.  By the Yoneda lemma the slice of presheaves over a presheaf `F`,
pulled back along a Yoneda embedding, is the right fibration that `F` classifies.

See more: Lurie, *Higher topos theory*, Section 5.1.3 and Lemma 5.1.5.2.

## Main results

* `SSet.TwistedArrow.isPullback_of_isFullInclusion`: the twisted arrows of a full subcategory.
* `InfinityFoundations.IsYonedaEmbedding.comp_restriction`: the restricted Yoneda embedding.
* `InfinityFoundations.IsYonedaEmbedding.isClassifiedBySpaces_restriction`: it classifies slices.
* `InfinityFoundations.isClassifiedBySpaces_op_slice`,
  `InfinityFoundations.IsYonedaEmbedding.exists_isEquivalenceOver_slice`: the slice over a presheaf.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits SSet

noncomputable section

namespace SSet.TwistedArrow

variable {C D : SSet.{u}}

/-- The twisted arrows of a full subcategory `D` of `C` are the twisted arrows of `C` between
objects of `D`. -/
theorem isPullback_of_isFullInclusion {i : D ⟶ C} (hi : IsFullInclusion i) :
    IsPullback (edgewiseSubdivision.map i) (twistedDiagonal D) (twistedDiagonal C)
      (opFunctor.map i ⊗ₘ i) := by
  have := hi.mono
  have hm : ∀ n, Function.Injective (i.app n) := fun n =>
    (mono_iff_injective _).1 inferInstance
  have hw : edgewiseSubdivision.map i ≫ twistedDiagonal C =
      twistedDiagonal D ≫ (opFunctor.map i ⊗ₘ i) := by
    rw [map_comp_twistedDiagonal, Category.assoc, tensorHom_def']
  refine IsPullback.of_forall_isPullback_app fun n => (Types.isPullback_iff _ _ _ _).2
    ⟨congrArg (fun f => f.app n) hw, fun x y h => hm _ h.1, fun x y h => ?_⟩
  have h₁ : C.map (AugmentedSimplexCategory.inl' (SimplexCategory.rev.obj n.unop) n.unop).op x =
      i.app _ y.1 := congrArg Prod.fst h
  have h₂ : C.map (AugmentedSimplexCategory.inr' n.unop n.unop).op x = i.app _ y.2 :=
    congrArg Prod.snd h
  have hv {v w : ⦋0⦌ ⟶ SimplexCategory.edgewise.obj n.unop}
      (h : v.toOrderHom 0 = w.toOrderHom 0) : v = w :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => by rwa [Fin.fin_one_eq_zero k]))
  have key {m : SimplexCategory} (f : m ⟶ SimplexCategory.edgewise.obj n.unop) {z : D.obj (op m)}
      (hz : C.map f.op x = i.app _ z) (v : ⦋0⦌ ⟶ SimplexCategory.edgewise.obj n.unop) (w : ⦋0⦌ ⟶ m)
      (h : (w ≫ f).toOrderHom 0 = v.toOrderHom 0) : C.map v.op x ∈ Set.range (i.app _) := by
    refine ⟨D.map w.op z, (NatTrans.naturality_apply i w.op z).trans ?_⟩
    rw [← hv h, ← hz]
    exact (C.map_comp_apply _ _ x).symm
  let x' : C.obj (op (SimplexCategory.edgewise.obj n.unop)) := x
  obtain ⟨g, hg⟩ := hi.exists_lift (SSet.yonedaEquiv.symm x') fun v => by
    rcases SimplexCategory.exists_copy ((stdSimplex.objEquiv v).toOrderHom 0) with
      ⟨a, ha⟩ | ⟨a, ha⟩
    · exact key _ h₁ _ (SimplexCategory.const ⦋0⦌ (SimplexCategory.rev.obj n.unop) a.rev) ha
    · exact key _ h₂ _ (SimplexCategory.const ⦋0⦌ n.unop a) ha
  obtain ⟨z, rfl⟩ : ∃ z : D.obj (op (SimplexCategory.edgewise.obj n.unop)), i.app _ z = x :=
    ⟨SSet.yonedaEquiv g, (SSet.yonedaEquiv_comp g i).symm.trans
      ((congrArg SSet.yonedaEquiv hg).trans (Equiv.apply_symm_apply _ x'))⟩
  exact ⟨z, rfl, Prod.ext (hm _ ((NatTrans.naturality_apply i _ z).trans h₁))
    (hm _ ((NatTrans.naturality_apply i _ z).trans h₂))⟩

end SSet.TwistedArrow

namespace InfinityFoundations

open InfinityCat

variable {C D : SSet.{w + 1}}

/-- **A Yoneda embedding restricted to a full subcategory.**  On a full subcategory `D` of `C` a
Yoneda embedding of `C` followed by restriction of presheaves to `D` is a Yoneda embedding. -/
theorem IsYonedaEmbedding.comp_restriction {y : C ⟶ presheaves.{w} C} (hy : IsYonedaEmbedding y)
    {i : D ⟶ C} (hi : IsFullInclusion i) :
    IsYonedaEmbedding (i ≫ y ≫ (pre (opFunctor.map i)).app kanComplexNerve.{w}) := by
  rw [IsYonedaEmbedding, FurtherTheory.adjointFunctor_comp_restriction]
  exact hy.comp (TwistedArrow.isPullback_of_isFullInclusion hi)

end InfinityFoundations

namespace SSet.leftFibrations

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}

/-- Left fibrations with left anodyne vertices over the same object are equivalent over the base. -/
theorem exists_isEquivalenceOver_of_leftAnodyne (hp : leftFibrations p) (hq : leftFibrations q)
    {x : (Δ[0] : SSet.{u}) ⟶ X} {y : Δ[0] ⟶ Y} (hx : leftAnodyne x) (hy : leftAnodyne y)
    (h : x ≫ p = y ≫ q) : ∃ e, InfinityCat.IsEquivalenceOver p q e := by
  have hmono {Z : SSet.{u}} (k : (Δ[0] : SSet.{u}) ⟶ Z) : Mono k :=
    stdSimplex.isTerminalObj₀.mono_from k
  have := hmono x
  have := hmono y
  have := hx _ hq
  have := hy _ hp
  have sq : CommSq y x q p := ⟨h.symm⟩
  have sq' : CommSq x y p q := ⟨h⟩
  obtain ⟨H, H₀, H₁, hH, -⟩ := hp.exists_homotopy_of_leftAnodyne x hx (𝟙 _) (sq.lift ≫ sq'.lift)
    (by rw [sq.fac_left_assoc, sq'.fac_left, Category.comp_id])
    (by rw [Category.assoc, sq'.fac_right, sq.fac_right, Category.id_comp])
  obtain ⟨K, K₀, K₁, hK, -⟩ := hq.exists_homotopy_of_leftAnodyne y hy (sq'.lift ≫ sq.lift) (𝟙 _)
    (by rw [sq'.fac_left_assoc, sq.fac_left, Category.comp_id])
    (by rw [Category.assoc, sq.fac_right, sq'.fac_right, Category.id_comp])
  exact ⟨sq.lift, sq.fac_right, sq'.lift, sq'.fac_right, hp.areNaturallyEquivalentOver H H₀ H₁ hH,
    hq.areNaturallyEquivalentOver K K₀ K₁ hK⟩

end SSet.leftFibrations

namespace InfinityCat

variable {C D : SSet.{u}} {F : C ⟶ D}

/-- A map whose opposite is an isofibration is one. -/
theorem IsIsofibration.of_op (h : IsIsofibration (opFunctor.map F)) : IsIsofibration F := by
  have h' := h.op
  have := h'.2.1
  have : Quasicategory ((opFunctor ⋙ opFunctor).obj C) := h'.1
  have : Quasicategory C := quasicategory_of_iso (opFunctorCompOpFunctorIso.app C)
  have e : F = opFunctorCompOpFunctorIso.inv.app C ≫ opFunctor.map (opFunctor.map F) ≫
      opFunctorCompOpFunctorIso.hom.app D := by
    rw [← Functor.comp_map, opFunctorCompOpFunctorIso.hom.naturality]
    simp
  rw [e]
  exact (isIsofibration_isoMap _).trans (h'.trans (isIsofibration_isoMap _))

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}

attribute [local instance] SSet.opFunctor_isEquivalence

/-- Right fibrations over a quasicategory whose opposites are equivalent over the opposite base are
equivalent over the base. -/
theorem exists_isEquivalenceOver_of_op [Quasicategory S] (hp : leftFibrations (opFunctor.map p))
    (hq : leftFibrations (opFunctor.map q)) {e : X.op ⟶ Y.op}
    (he : IsEquivalenceOver (opFunctor.map p) (opFunctor.map q) e) :
    ∃ e', IsEquivalenceOver p q e' := by
  have := SSet.JoyalHorn.quasicategory_op (S := S)
  have hp' := (isIsofibration_of_isCoCartesianFibration hp.isCoCartesianFibration).of_op
  have hq' := (isIsofibration_of_isCoCartesianFibration hq.isCoCartesianFibration).of_op
  have := hp'.1
  have := hq'.1
  have := SSet.JoyalHorn.quasicategory_op (S := X)
  have := SSet.JoyalHorn.quasicategory_op (S := Y)
  let e' : X ⟶ Y := opFunctor.preimage e
  have he' : opFunctor.map e' = e := opFunctor.map_preimage e
  refine ⟨e', IsEquivalence.isEquivalenceOver_of_isIsofibration hp' hq' ?_
    (opFunctor.map_injective ?_)⟩
  · exact IsEquivalence.of_op (he' ▸ he.isEquivalence)
  · rw [Functor.map_comp, he', he.1]

end InfinityCat

namespace InfinityCat

variable {C P : SSet.{u}}

/-- The slice over an object `X`, pulled back along a functor `j`, has as its opposite the arrows
from the values of `j` to `X`. -/
theorem exists_isEquivalenceOver_op_slice [Quasicategory P] (j : C ⟶ P) (X : P _⦋0⦌) {M : SSet.{u}}
    {i : M ⟶ edgewiseSubdivision.obj P} {t : M ⟶ C.op}
    (h : IsPullback i t P.twistedDiagonal (lift (opFunctor.map j) (SSet.const X))) :
    ∃ e, IsEquivalenceOver (opFunctor.map (pullback.snd
      (altSliceOver.forget (SSet.yonedaEquiv.symm X : Δ[0] ⟶ P)) j)) t e := by
  have hπ := (LiftsHomotopiesFromOne.altSliceOver_forget X).leftFibrations_op
  -- the arrows to `X`
  let b : P.op ⟶ P.op ⊗ P := lift (𝟙 _) (SSet.const X)
  have hb := IsPullback.of_hasPullback P.twistedDiagonal b
  have hq : leftFibrations (pullback.snd P.twistedDiagonal b) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hb
      (TwistedArrow.leftFibrations_twistedDiagonal P)
  have hb' : IsPullback b (stdSimplex.isTerminalObj₀.from _) (snd P.op P)
      (SSet.const X : Δ[0] ⟶ P) := by
    refine IsPullback.mk' (by rw [lift_snd, comp_const]) (fun Z φ φ' h' _ ↦ ?_) fun Z a c h' ↦
      ⟨a ≫ fst _ _, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_,
        stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    · simpa only [b, Category.assoc, lift_fst, Category.comp_id] using
        congrArg (fun m ↦ m ≫ fst P.op P) h'
    · rw [Category.assoc, lift_fst, Category.comp_id]
    · rw [Category.assoc, lift_snd, comp_const, h', comp_const]
  obtain ⟨v, hv, hvX⟩ := exists_app_of_isPullback hb (TwistedArrow.idArrow X) (opObjEquiv.symm X)
    ((TwistedArrow.twistedDiagonal_idArrow X).trans
      (congrArg (opObjEquiv.symm X, ·) (SSet.const_app_vertex _ _).symm))
  obtain ⟨y, hy, hyX⟩ := altSliceOver.exists_leftAnodyne_op X
  obtain ⟨e, he⟩ := hπ.exists_isEquivalenceOver_of_leftAnodyne hq hy
    (TwistedArrow.isStronglyInitial_of_isPullback (hb.paste_vert hb') hv).leftAnodyne
    (hyX.trans ((congrArg SSet.yonedaEquiv.symm hvX.symm).trans
      (SSet.yonedaEquiv_symm_comp _ _).symm))
  have : opFunctor.{u}.IsEquivalence := opEquivalence.{u}.isEquivalence_functor
  have hM : IsPullback (pullback.lift i (t ≫ opFunctor.map j) (by
      rw [h.w, Category.assoc, comp_lift, comp_lift, comp_lift, Category.comp_id, comp_const,
        ← Category.assoc, comp_const])) t (pullback.snd P.twistedDiagonal b) (opFunctor.map j) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) hb
    rw [pullback.lift_fst, comp_lift, Category.comp_id, comp_const]
    exact h
  exact he.exists_of_isPullback hπ hq
    (Functor.map_isPullback opFunctor (IsPullback.of_hasPullback _ j)) hM

end InfinityCat

namespace InfinityFoundations

open InfinityCat

variable {C D : SSet.{w + 1}} {j : D ⟶ presheaves.{w} D}

/-- **The slice over a presheaf is the right fibration that the presheaf classifies.**  Here the
slice is pulled back along `j`, for which the Yoneda lemma holds. -/
theorem isClassifiedBySpaces_op_slice
    {φ : mapsFromRepresentables j ⟶ classifiedFibration (evaluation D)}
    (hφ : IsEquivalenceOver (mapsFromRepresentables.proj j)
      (classifiedFibration.proj (evaluation D)) φ) (F : (presheaves.{w} D) _⦋0⦌) :
    IsClassifiedBySpaces (opFunctor.map (pullback.snd
      (altSliceOver.forget (SSet.yonedaEquiv.symm F : Δ[0] ⟶ presheaves.{w} D)) j))
      (homOfVertex F) := by
  have : SSet.Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have : Quasicategory (presheaves.{w} D) := inferInstance
  let b : D.op ⟶ D.op ⊗ presheaves.{w} D := lift (𝟙 _) (SSet.const F)
  have hp : leftFibrations (mapsFromRepresentables.proj j) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _)
      (TwistedArrow.leftFibrations_twistedDiagonal _)
  have hb := IsPullback.of_hasPullback (mapsFromRepresentables.proj j) b
  have hbF : b ≫ evaluation D = homOfVertex F := by
    simp only [b, homOfVertex, InfinityFoundations.evaluation, MonoidalClosed.uncurry_eq,
      ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, SSet.yonedaEquiv_symm_zero,
      comp_const]
  rw [← hbF]
  obtain ⟨ht, χ, hχ⟩ := IsClassifiedBySpaces.comp ⟨hp, φ, hφ⟩ hb
  have hM : IsPullback (pullback.fst (mapsFromRepresentables.proj j) b ≫ pullback.fst _ _)
      (pullback.snd (mapsFromRepresentables.proj j) b) (presheaves.{w} D).twistedDiagonal
      (lift (opFunctor.map j) (SSet.const F)) := by
    have := hb.paste_horiz (IsPullback.of_hasPullback (presheaves.{w} D).twistedDiagonal
      (opFunctor.map j ▷ presheaves.{w} D))
    rwa [CartesianMonoidalCategory.lift_whiskerRight, Category.id_comp] at this
  obtain ⟨e, he⟩ := exists_isEquivalenceOver_op_slice j F hM
  have hs : leftFibrations (opFunctor.map (pullback.snd
      (altSliceOver.forget (SSet.yonedaEquiv.symm F : Δ[0] ⟶ presheaves.{w} D)) j)) :=
    ((LiftsHomotopiesFromOne.altSliceOver_forget F).of_isPullback
      (IsPullback.of_hasPullback _ j)).leftFibrations_op
  exact ⟨hs, e ≫ χ, he.trans_of_leftFibrations hs (leftFibrations_classifiedFibration_proj _) hχ⟩

/-- **The restricted Yoneda embedding classifies the slices.**  Restricted along `i : D ⟶ C`, the
presheaf represented by `X` classifies the right fibration over `D` of the arrows `i d ⟶ X`. -/
theorem IsYonedaEmbedding.isClassifiedBySpaces_restriction [Quasicategory C]
    {y : C ⟶ presheaves.{w} C} (hy : IsYonedaEmbedding y) {i : D ⟶ C} {X : C _⦋0⦌}
    {T : SSet.{w + 1}} {s : T ⟶ altSliceOver (SSet.yonedaEquiv.symm X : Δ[0] ⟶ C)} {t : T ⟶ D}
    (sq : IsPullback s t (altSliceOver.forget _) i) :
    IsClassifiedBySpaces (opFunctor.map t)
      (homOfVertex ((y ≫ (pre (opFunctor.map i)).app kanComplexNerve.{w}).app _ X)) := by
  have hM := IsPullback.of_hasPullback C.twistedDiagonal (lift (opFunctor.map i) (SSet.const X))
  have hF : lift (opFunctor.map i) (SSet.const X) ≫ adjointFunctor y =
      homOfVertex ((y ≫ (pre (opFunctor.map i)).app kanComplexNerve.{w}).app _ X) := by
    refine Eq.trans ?_ (homOfVertex_pre (opFunctor.map i) (y.app _ X)).symm
    rw [homOfVertex_app_eq_lift_comp_uncurry, comp_lift_assoc, Category.comp_id, comp_const,
      MonoidalClosed.uncurry_eq]
    rfl
  rw [← hF]
  obtain ⟨ht, χ, hχ⟩ := hy.comp hM
  obtain ⟨e, he⟩ := exists_isEquivalenceOver_op_slice i X hM
  have hs := ((LiftsHomotopiesFromOne.altSliceOver_forget X).of_isPullback
    (IsPullback.of_hasPullback _ i)).leftFibrations_op
  have h : IsClassifiedBySpaces _ _ :=
    ⟨hs, e ≫ χ, he.trans_of_leftFibrations hs (leftFibrations_classifiedFibration_proj _) hχ⟩
  exact h.comp (a := 𝟙 _) (IsPullback.of_horiz_isIso (fst := opFunctor.map sq.isoPullback.hom)
    ⟨((opFunctor.map_comp _ _).symm.trans (congrArg _ sq.isoPullback_hom_snd)).trans
      (Category.comp_id _).symm⟩)

/-- Right fibrations classified by the same presheaf are equivalent. -/
theorem exists_isEquivalenceOver_of_isClassifiedBySpaces {X Y : SSet.{w + 1}} [Quasicategory D]
    {p : X ⟶ D} {q : Y ⟶ D} {F : D.op ⟶ kanComplexNerve.{w}}
    (hp : IsClassifiedBySpaces (opFunctor.map p) F)
    (hq : IsClassifiedBySpaces (opFunctor.map q) F) : ∃ e, IsEquivalenceOver p q e := by
  obtain ⟨hp, χ, hχ⟩ := hp
  obtain ⟨hq, χ', hχ'⟩ := hq
  obtain ⟨e, he⟩ := hχ'.exists_symm hq (leftFibrations_classifiedFibration_proj F)
  exact exists_isEquivalenceOver_of_op hp hq (hχ.trans_of_leftFibrations hp hq he)

/-- **The slice over a presheaf `F` along a Yoneda embedding is the right fibration that `F`
classifies.** -/
theorem IsYonedaEmbedding.exists_isEquivalenceOver_slice [Quasicategory D]
    [∀ n, Small.{w} (D.obj n)] (hj : IsYonedaEmbedding j) {E : SSet.{w + 1}} {q : E ⟶ D}
    {F : (presheaves.{w} D) _⦋0⦌} (hq : IsClassifiedBySpaces (opFunctor.map q) (homOfVertex F)) :
    ∃ e, IsEquivalenceOver q (pullback.snd
      (altSliceOver.forget (SSet.yonedaEquiv.symm F : Δ[0] ⟶ presheaves.{w} D)) j) e := by
  obtain ⟨φ, -, hφ⟩ := exists_isYonedaEvaluation hj hj.2.choose_spec
  exact exists_isEquivalenceOver_of_isClassifiedBySpaces hq (isClassifiedBySpaces_op_slice hφ F)

end InfinityFoundations
