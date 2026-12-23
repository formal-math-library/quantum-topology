import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.CollageShape

/-!
# Values of the collages at words

The members of the family of the collages take values at words in the target of the adjunction.
An action moves the words, and at a marked unit arrow the values at the two ends agree up to paths,
the columns being complete.

## Main definitions

* `HigherFusion.expPoint`: the value of an exponential at a point.
* `HigherFusion.AdjunctionOver.collageValue`: the value of a member at a word.

## Main results

* `HigherFusion.AdjunctionOver.innerSection_collageAct_value`
* `HigherFusion.AdjunctionOver.π₀_mk_collageValue_eq`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift toUnit)
open SSet.Subcomplex (range homOfLE)

attribute [local instance] Functor.functorCategoryMonoidalClosed

namespace HigherFusion

open Canon Canon.SimplicialSpace Canon.MultiSimplicialSpace HigherFusion.Condensation WordCollage

variable {K K' W : SSet.{0}}

/-- The value of an exponential at a point. -/
noncomputable def expPoint (x : K _⦋0⦌) (X : MultiSimplicialSpace.{0} 2) :
    diagramExp (innerCylinder K) X ⟶ X :=
  lift (toUnit _ ≫ innerPoint x) (𝟙 _) ≫ (ihom.ev (innerCylinder K)).app X

theorem comp_expPoint (x : K _⦋0⦌) {X Z : MultiSimplicialSpace.{0} 2}
    (ψ : Z ⟶ diagramExp (innerCylinder K) X) :
    ψ ≫ expPoint x X = lift (toUnit _ ≫ innerPoint x) (𝟙 _) ≫ uncurry ψ := by
  rw [expPoint, uncurry_eq, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

theorem constantSection_expPoint (x : K _⦋0⦌) (X : MultiSimplicialSpace.{0} 2) :
    constantSection (innerCylinder K) X ≫ expPoint x X = 𝟙 X := by
  rw [comp_expPoint, uncurry_curry, CartesianMonoidalCategory.lift_snd]

/-- When the constant maps are all maps, their inverse is evaluation at a point. -/
theorem inv_constantSection (x : K _⦋0⦌) (X : MultiSimplicialSpace.{0} 2)
    [IsIso (constantSection (innerCylinder K) X)] :
    inv (constantSection (innerCylinder K) X) = expPoint x X :=
  IsIso.inv_eq_of_hom_inv_id (constantSection_expPoint x X)

theorem innerPoint_innerCylinderMap (c : K' ⟶ K) (x : K' _⦋0⦌) :
    innerPoint x ≫ innerCylinderMap c = innerPoint (c.app _ x) :=
  NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    NatTrans.naturality_apply c _ x)

@[reassoc]
theorem pre_expPoint (c : K' ⟶ K) (x : K' _⦋0⦌) (X : MultiSimplicialSpace.{0} 2) :
    (MonoidalClosed.pre (innerCylinderMap c)).app X ≫ expPoint x X = expPoint (c.app _ x) X := by
  rw [comp_expPoint, uncurry_pre, expPoint, ← innerPoint_innerCylinderMap, ← Category.assoc]
  exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

@[reassoc]
theorem map_expPoint {X Y : MultiSimplicialSpace.{0} 2} (f : X ⟶ Y) (x : K _⦋0⦌) :
    (ihom (innerCylinder K)).map f ≫ expPoint x Y = expPoint x X ≫ f := by
  rw [comp_expPoint, expPoint, Category.assoc, uncurry_eq]
  exact congrArg (_ ≫ ·) ((ihom.ev _).naturality f)

/-- Evaluation after an action at a vertex is evaluation at the point acted on. -/
theorem innerSection_expAct_expPoint (c : W ⊗ K' ⟶ K) (w : W _⦋0⦌) (x : K' _⦋0⦌)
    (X : MultiSimplicialSpace.{0} 2) :
    innerSection (diagramExp (innerCylinder K) X) w ≫ expAct c X ≫ expPoint x X =
      expPoint ((actAt c w).app _ x) X := by
  rw [← Category.assoc, innerSection_expAct, pre_expPoint]

/-- The components of the values of two composites at a vertex. -/
theorem mapπ₀_mk_of_eq {Z₁ Z₂ Z₃ Z₄ Z₅ : SSet.{0}} {a : Z₁ ⟶ Z₂} {b : Z₂ ⟶ Z₅} {c : Z₁ ⟶ Z₃}
    {d : Z₃ ⟶ Z₄} {e : Z₄ ⟶ Z₅} (h : a ≫ b = c ≫ d ≫ e) (y : Z₁ _⦋0⦌) :
    SSet.mapπ₀ b (SSet.mapπ₀ a (SSet.π₀.mk y)) =
      SSet.π₀.mk (e.app _ (d.app _ (c.app _ y))) := by
  rw [← SSet.mapπ₀_comp_apply, h, SSet.mapπ₀_mk]
  rfl

/-- A commuting square of simplicial sets at a vertex. -/
theorem app_app_eq {Z₁ Z₂ Z₃ Z₄ : SSet.{0}} {a : Z₁ ⟶ Z₂} {b : Z₂ ⟶ Z₄} {c : Z₁ ⟶ Z₃}
    {d : Z₃ ⟶ Z₄} (h : a ≫ b = c ≫ d) (y : Z₁ _⦋0⦌) :
    b.app _ (a.app _ y) = d.app _ (c.app _ y) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) y

/-- The ends of an invertible edge of a complete Segal space lie in one component. -/
theorem π₀_mk_ends_eq_of_invertible {X : SimplicialSpace.{0}} (hX : X.IsCompleteSegalSpace)
    {e : (X _⦋1⦌) _⦋0⦌} (he : SSet.π₀.mk e ∈ X.invertibleClasses) :
    SSet.π₀.mk ((X.map (SimplexCategory.δ (1 : Fin 2)).op).app _ e) =
      SSet.π₀.mk ((X.map (SimplexCategory.δ (0 : Fin 2)).op).app _ e) := by
  let e' : (X.invertibleEdges : SSet.{0}) _⦋0⦌ :=
    ⟨e, fun j ↦ Eq.subst (motive := fun y ↦ SSet.π₀.mk y ∈ X.invertibleClasses)
      ((congrArg (fun g ↦ (X _⦋1⦌).map g e)
        (Quiver.Hom.unop_inj (Subsingleton.elim _ (𝟙 (⦋0⦌ : SimplexCategory))))).trans
          (ConcreteCategory.congr_hom ((X _⦋1⦌).map_id (op ⦋0⦌)) e)).symm he⟩
  obtain ⟨c, hc⟩ := hX.complete.bijective_mapπ₀.2 (SSet.π₀.mk e')
  obtain ⟨z, rfl⟩ := c.mk_surjective
  have h := congrArg (SSet.mapπ₀ X.invertibleEdges.ι) hc
  simp only [SSet.mapπ₀_mk] at h
  have key : ∀ i : Fin 2, SSet.π₀.mk ((X.map (SimplexCategory.δ i).op).app _ e) =
      SSet.π₀.mk z := fun i ↦ by
    refine ((SSet.mapπ₀_mk (X.map (SimplexCategory.δ i).op) e).symm.trans ?_)
    refine (congrArg (SSet.mapπ₀ _) h.symm).trans ((SSet.mapπ₀_mk _ _).trans ?_)
    refine congrArg SSet.π₀.mk ?_
    change (X.map (SimplexCategory.σ (0 : Fin 1)).op ≫ X.map (SimplexCategory.δ i).op).app _ z = z
    rw [← X.map_comp, ← op_comp, Subsingleton.elim (SimplexCategory.δ i ≫ _) (𝟙 ⦋0⦌), op_id,
      X.map_id]
    rfl
  exact (key 1).trans (key 0).symm

/-- Values which factor the ends of an invertible edge through an isomorphism agree up to
paths. -/
theorem π₀_mk_eq_of_invertible_factor {C : SimplicialSpace.{0}} (hC : C.IsCompleteSegalSpace)
    {Z Z₀ T : SSet.{0}} (v : Z ⟶ C _⦋1⦌) (ev₀ : Z₀ ⟶ C _⦋0⦌) [IsIso ev₀]
    (g : Fin 2 → (Z ⟶ Z₀)) (hg : ∀ i, v ≫ C.map (SimplexCategory.δ i).op = g i ≫ ev₀)
    (p : Z₀ ⟶ T) {y : Z _⦋0⦌} (hy : SSet.π₀.mk (v.app _ y) ∈ C.invertibleClasses) :
    SSet.π₀.mk ((g 1 ≫ p).app _ y) = SSet.π₀.mk ((g 0 ≫ p).app _ y) := by
  have hend := π₀_mk_ends_eq_of_invertible hC hy
  rw [app_app_eq (hg 1) y, app_app_eq (hg 0) y] at hend
  have h := congrArg (SSet.mapπ₀ p) ((HigherCat.isWeakEquivalence_of_isIso ev₀).bijective_mapπ₀.1
    ((SSet.mapπ₀_mk _ _).trans (hend.trans (SSet.mapπ₀_mk _ _).symm)))
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h

/-- The values at the ends of an edge with invertible value agree up to paths. -/
theorem π₀_mk_expPoint_ends_eq {X : MultiSimplicialSpace.{0} 2} {k : MultiSimplex 2}
    (hC : (columnPower X k).IsCompleteSegalSpace) {P : K.Subcomplex} (f : Δ[1] ⟶ K)
    (hf : range f ≤ P) (y : ((diagramExp (innerCylinder (P : SSet.{0})) X).obj (op k)) _⦋0⦌)
    (hv : SSet.π₀.mk (((expLevelIso X (P : SSet.{0}) k).hom ≫
      faceValue (columnPower X k) f hf).app _ y) ∈ (columnPower X k).invertibleClasses)
    (x₁ x₀ : (P : SSet.{0}) _⦋0⦌)
    (e₁ : x₁.1 = K.map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv f))
    (e₀ : x₀.1 = K.map (SimplexCategory.δ (0 : Fin 2)).op (SSet.yonedaEquiv f)) :
    SSet.π₀.mk (((expPoint x₁ X).app (op k)).app _ y) =
      SSet.π₀.mk (((expPoint x₀ X).app (op k)).app _ y) := by
  let pt : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  have l : ∀ i : Fin 2, range (SSet.stdSimplex.map (SimplexCategory.δ i) ≫ f) ≤ P := fun i ↦ by
    rintro _ _ ⟨q, rfl⟩
    exact hf _ ⟨_, rfl⟩
  let g : Fin 2 → ((Δ[0] : SSet.{0}) ⟶ (P : SSet.{0})) := fun i ↦
    SSet.Subcomplex.lift (SSet.stdSimplex.map (SimplexCategory.δ i) ≫ f) (l i)
  have hpt : ∀ (i : Fin 2) (x : (P : SSet.{0}) _⦋0⦌),
      x.1 = K.map (SimplexCategory.δ i).op (SSet.yonedaEquiv f) →
      ((MonoidalClosed.pre (innerCylinderMap (g i))).app X).app (op k) ≫
        (expPoint pt X).app (op k) = (expPoint x X).app (op k) := fun i x hx ↦ by
    have e : (g i).app _ pt = x := Subtype.ext (Eq.trans
      ((SSet.yonedaEquiv_comp _ _).symm.trans (SSet.yonedaEquiv.symm.injective
        (((Equiv.symm_apply_apply _ _).trans (congrArg (_ ≫ ·)
          (SSet.yonedaEquiv.symm_apply_apply f).symm)).trans
            ((SSet.yonedaEquiv_symm_naturality_left _ _).trans rfl)))) hx.symm)
    rw [← NatTrans.comp_app, pre_expPoint, e]
  have h := π₀_mk_eq_of_invertible_factor hC
    ((expLevelIso X (P : SSet.{0}) k).hom ≫ faceValue (columnPower X k) f hf)
    ((expLevelIso X (Δ[0] : SSet.{0}) k).hom ≫ (evalStd ⦋0⦌ (columnPower X k)).hom)
    (fun i ↦ ((MonoidalClosed.pre (innerCylinderMap (g i))).app X).app (op k))
    (fun i ↦ by
      rw [Category.assoc, faceValue_map _ f hf (SimplexCategory.δ i) (l i), faceValue,
        ← Category.assoc, ← expLevelIso_pre, Category.assoc])
    ((expPoint pt X).app (op k)) hv
  rwa [hpt 1 x₁ e₁, hpt 0 x₀ e₀] at h

namespace AdjunctionOver

variable {B : MultiSimplicialSpace.{0} 2} {E₀ E₁ : Over B} (A : AdjunctionOver E₀ E₁)
  (hB : IsInjectivelyFibrant B) (h₀ : FibredColumns E₀) (h₁ : FibredColumns E₁) {s : Bool}

/-- The value of a member of the family at a word, in the target. -/
noncomputable def collageValue (x : (nerve (WordCollage s)) _⦋0⦌) :
    (A.collageMember hB h₀ h₁ s).left ⟶ E₁.left :=
  (A.markedPart hB h₀ h₁ (leftWords s) (unitEdges s) (counitEdges s) ⊤).ι ≫
    pullback.fst _ _ ≫ pullback.snd _ _ ≫
      expPoint (⟨x, trivial⟩ : ((⊤ : (nerve (WordCollage s)).Subcomplex) : SSet.{0}) _⦋0⦌) E₁.left

/-- Evaluation out of `2` is the value at the word of no letters. -/
theorem collageEval₁_left :
    (A.collageEval₁ hB h₀ h₁).left = A.collageValue hB h₀ h₁ (freePoint true).1 := by
  have := isIso_constantSection (freePoint true) E₁.left
  change A.collageFree hB h₀ h₁ true ≫ A.freeValue₁ = _
  rw [freeValue₁, inv_constantSection (freePoint true)]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  rw [mixedPowerRestrict_fst_assoc, mixedExpRestrict_snd_assoc, pre_expPoint]
  rfl

/-- Evaluation out of `1`, then the left adjoint, is the value at the word of no letters. -/
theorem collageEval₀_left_comp :
    (A.collageEval₀ hB h₀ h₁).left ≫ A.left.left =
      A.collageValue hB h₀ h₁ (freePoint false).1 := by
  let x : (((leftWords false).preimage (𝟙 (nerve (WordCollage false))) ⊓ freeSubcomplex false :
      (nerve (WordCollage false)).Subcomplex) : SSet.{0}) _⦋0⦌ :=
    ⟨(freePoint false).1, leftWords_inf_free_false.ge _ (freePoint false).2⟩
  have := isIso_constantSection x E₀.left
  change (A.collageFree hB h₀ h₁ false ≫ A.freeValue₀) ≫ A.left.left = _
  rw [freeValue₀, inv_constantSection x]
  refine ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans (congrArg (_ ≫ ·) ?_)
  simp only [Category.assoc]
  rw [← map_expPoint, pullback.condition_assoc, pre_expPoint, mixedPowerRestrict_fst_assoc,
    mixedExpRestrict_snd_assoc, pre_expPoint]
  rfl

/-- **An action moves the words**: at a vertex the value at a word is that at the word acted
on. -/
theorem innerSection_collageAct_value {a b : ℕ} (w : FreeAdjunctionCell a b) {i j : Fin (a + 1)}
    (h : i ≤ j) (r : (Δ[b] : SSet.{0}) _⦋0⦌) (x : (nerve (WordCollage (w.atTwo j))) _⦋0⦌) :
    innerSection (A.collageMember hB h₀ h₁ (w.atTwo i)).left r ≫ A.collageAct hB h₀ h₁ w h ≫
        A.collageValue hB h₀ h₁ x =
      A.collageValue hB h₀ h₁ ((actAt (concatNerve w h) r).app _ x) := by
  refine (congrArg (_ ≫ ·) ((A.markedAct_ι_assoc hB h₀ h₁ _ _ _ _).trans
    (congrArg (_ ≫ ·) (mixedPowerAct_fst_snd_assoc _ _ _ _)))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (innerSection_naturality _ r)).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (innerSection_naturality _ r)).trans ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (_ ≫ ·) (innerSection_expAct_expPoint _ _ _ _)).trans (Category.assoc _ _ _)

/-- **At a unit arrow the values at the two ends agree up to paths.** -/
theorem π₀_mk_collageValue_eq (e : (nerve (WordCollage s)) _⦋1⦌) (he : e ∈ unitEdges s)
    (k : MultiSimplex 2) (z : ((A.collageMember hB h₀ h₁ s).left.obj (op k)) _⦋0⦌) :
    SSet.π₀.mk (((A.collageValue hB h₀ h₁
      ((nerve (WordCollage s)).map (SimplexCategory.δ (1 : Fin 2)).op e)).app (op k)).app _ z) =
    SSet.π₀.mk (((A.collageValue hB h₀ h₁
      ((nerve (WordCollage s)).map (SimplexCategory.δ (0 : Fin 2)).op e)).app (op k)).app _ z) := by
  let N := nerve (WordCollage s)
  let Q := A.markedPart hB h₀ h₁ (leftWords s) (unitEdges s) (counitEdges s) ⊤
  let L := (leftWords s).preimage (𝟙 N)
  let f : Δ[1] ⟶ N := SSet.yonedaEquiv.symm e
  have ef : SSet.yonedaEquiv f = e := Equiv.apply_symm_apply _ e
  let y : ((diagramExp (innerCylinder ((⊤ : N.Subcomplex) : SSet.{0})) E₁.left).obj
      (op k)) _⦋0⦌ :=
    ((pullback.snd _ _ : mixedExp A.left.left L ⊤ ⟶ _).app (op k)).app _
      (((pullback.fst _ _ : mixedPower A.left.left E₁.hom L ⊤ ⟶ _).app (op k)).app _
        ((Q.ι.app (op k)).app _ z))
  have hm := (π₀_mk_mem_of_componentsSubcomplex (Q.carrier k) z).1 f le_top
    (by rw [Category.comp_id, ef]; exact he)
  have hval : mixedPowerValue A.left.left E₁.hom L k ⊤ ≫
      pullback.snd _ _ ≫ faceValue (columnPower E₁.left k) f le_top =
        (pullback.fst _ _ : mixedPower A.left.left E₁.hom L ⊤ ⟶ _).app (op k) ≫
          (pullback.snd _ _ : mixedExp A.left.left L ⊤ ⟶ _).app (op k) ≫
            (expLevelIso E₁.left _ k).hom ≫ faceValue (columnPower E₁.left k) f le_top := by
    rw [mixedPowerValue, Category.assoc, mixedExpLevelIso_hom_snd_assoc]
  have hm' := Eq.subst (motive := fun t ↦ t ∈ (columnPower E₁.left k).invertibleClasses)
    (mapπ₀_mk_of_eq hval ((Q.ι.app (op k)).app _ z)) hm
  exact π₀_mk_expPoint_ends_eq
    (isCompleteSegalSpace_power (h₁.complete (k 0)) (h₁.isDiscretelyFibrant hB _) (k 1).len)
    f le_top y hm' ⟨_, trivial⟩ ⟨_, trivial⟩
    (congrArg (fun t ↦ N.map (SimplexCategory.δ (1 : Fin 2)).op t) ef.symm :)
    (congrArg (fun t ↦ N.map (SimplexCategory.δ (0 : Fin 2)).op t) ef.symm :)

end AdjunctionOver

end HigherFusion
