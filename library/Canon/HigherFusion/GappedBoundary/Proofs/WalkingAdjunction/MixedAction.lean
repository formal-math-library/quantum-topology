import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.MixedExponential

/-!
# Actions on mixed powers

A map `W ⊗ N' ⟶ N` of simplicial sets acts by composition from a mixed power by `N` times `W` to
one by `N'`. The actions compose, and at a vertex of `W` the action is composition with a map.

## Main definitions

* `HigherFusion.expAct`, `HigherFusion.mixedPowerAct`

## Main results

* `HigherFusion.mixedPowerAct_snd'`, `HigherFusion.mixedPowerAct_comp`
* `HigherFusion.innerSection_expAct`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift toUnit)

attribute [local instance] Functor.functorCategoryMonoidalClosed

namespace HigherFusion

open Canon Canon.SimplicialSpace HigherFusion.Condensation

variable {W K K' K'' : SSet.{0}}

/-- Evaluation after a map into an exponential. -/
theorem lift_comp_ev {Y T A X : MultiSimplicialSpace.{0} 2} (u : T ⟶ Y) (v : T ⟶ A)
    (h : A ⟶ (ihom Y).obj X) :
    lift u (v ≫ h) ≫ (ihom.ev Y).app X = lift u v ≫ uncurry h := by
  rw [uncurry_eq, CartesianMonoidalCategory.lift_whiskerLeft_assoc]

/-- A map out of a product of simplicial sets, in the second index. -/
def innerPair (c : W ⊗ K' ⟶ K) : innerCylinder W ⊗ innerCylinder K' ⟶ innerCylinder K where
  app k :=
    { app := fun _ ↦ ↾fun x ↦ c.app (op (k.unop 1)) ((x.1, x.2) :
        W.obj (op (k.unop 1)) × K'.obj (op (k.unop 1)))
      naturality := fun _ _ _ ↦ rfl }
  naturality k _ f := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    NatTrans.naturality_apply c (f.unop 1).op
      ((x.1, x.2) : W.obj (op (k.unop 1)) × K'.obj (op (k.unop 1)))

theorem innerPair_map {W' : SSet.{0}} (d : W' ⟶ W) (c : W ⊗ K' ⟶ K) :
    innerCylinderMap d ▷ innerCylinder K' ≫ innerPair c = innerPair (d ▷ K' ≫ c) :=
  rfl

theorem innerPair_snd : innerPair (snd W K) = snd (innerCylinder W) (innerCylinder K) :=
  rfl

theorem innerPair_comp (c : W ⊗ K' ⟶ K) (c' : W ⊗ K'' ⟶ K') :
    lift (fst _ _) (innerPair c') ≫ innerPair c = innerPair (lift (fst _ _) c' ≫ c) :=
  rfl

theorem innerPair_comp_map {L L' : SSet.{0}} (a : L' ⟶ K') (b : L ⟶ K) (c : W ⊗ K' ⟶ K)
    (c₁ : W ⊗ L' ⟶ L) (h : W ◁ a ≫ c = c₁ ≫ b) :
    innerCylinder W ◁ innerCylinderMap a ≫ innerPair c = innerPair c₁ ≫ innerCylinderMap b :=
  NatTrans.ext (funext fun k ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app h (op (k.unop 1)))
      ((x.1, x.2) : W.obj (op (k.unop 1)) × L'.obj (op (k.unop 1))))

theorem innerPoint_innerPair (w : W _⦋0⦌) (c : W ⊗ K' ⟶ K) :
    lift (toUnit (innerCylinder K') ≫ innerPoint w) (𝟙 _) ≫ innerPair c =
      innerCylinderMap (lift (SSet.const w) (𝟙 K') ≫ c) :=
  NatTrans.ext (funext fun k ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    congrArg (c.app (op (k.unop 1))) (Prod.ext rfl rfl))

variable (c : W ⊗ K' ⟶ K) (X : MultiSimplicialSpace.{0} 2)

/-- Composition with a map out of a product. -/
noncomputable def expAct :
    diagramExp (innerCylinder K) X ⊗ innerCylinder W ⟶ diagramExp (innerCylinder K') X :=
  curry (lift (lift (snd _ _ ≫ snd _ _) (fst _ _) ≫ innerPair c) (snd _ _ ≫ fst _ _) ≫
    (ihom.ev (innerCylinder K)).app X)

theorem uncurry_comp_expAct {A : MultiSimplicialSpace.{0} 2}
    (a : A ⟶ diagramExp (innerCylinder K) X ⊗ innerCylinder W) :
    uncurry (a ≫ expAct c X) =
      lift (lift (snd _ _ ≫ a ≫ snd _ _) (fst _ _) ≫ innerPair c) (snd _ _ ≫ a ≫ fst _ _) ≫
        (ihom.ev (innerCylinder K)).app X := by
  rw [expAct, uncurry_natural_left, uncurry_curry, ← Category.assoc]
  simp only [CartesianMonoidalCategory.comp_lift, ← Category.assoc,
    CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.whiskerLeft_fst]

theorem uncurry_expAct :
    uncurry (expAct c X) =
      lift (lift (snd _ _ ≫ snd _ _) (fst _ _) ≫ innerPair c) (snd _ _ ≫ fst _ _) ≫
        (ihom.ev (innerCylinder K)).app X := by
  rw [expAct, uncurry_curry]

variable {c X}

@[reassoc]
theorem expAct_map {Y : MultiSimplicialSpace.{0} 2} (f : X ⟶ Y) :
    (ihom (innerCylinder K)).map f ▷ innerCylinder W ≫ expAct c Y =
      expAct c X ≫ (ihom (innerCylinder K')).map f := by
  refine uncurry_injective ?_
  rw [uncurry_comp_expAct, uncurry_natural_right, uncurry_expAct,
    CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.whiskerRight_fst,
    ← Category.assoc (snd _ _), lift_comp_ev, uncurry_eq, ihom.ev_naturality, Category.assoc]

theorem expAct_pre {L L' : SSet.{0}} (a : L' ⟶ K') (b : L ⟶ K) (c₁ : W ⊗ L' ⟶ L)
    (h : W ◁ a ≫ c = c₁ ≫ b) :
    (MonoidalClosed.pre (innerCylinderMap b)).app X ▷ innerCylinder W ≫ expAct c₁ X =
      expAct c X ≫ (MonoidalClosed.pre (innerCylinderMap a)).app X := by
  refine uncurry_injective ?_
  rw [uncurry_comp_expAct, uncurry_pre_app, uncurry_expAct,
    CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.whiskerRight_fst,
    ← Category.assoc (snd _ _) (fst _ _), lift_comp_ev, uncurry_pre, ← Category.assoc,
    ← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst_assoc]
    rw [← innerPair_comp_map a b c c₁ h, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ innerPair c) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  · simp

theorem constantSection_expAct :
    constantSection (innerCylinder K) X ▷ innerCylinder W ≫ expAct c X =
      fst _ _ ≫ constantSection (innerCylinder K') X := by
  refine uncurry_injective ?_
  rw [uncurry_comp_expAct, CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc (snd _ _),
    lift_comp_ev, uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
    CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.lift_snd_assoc,
    CartesianMonoidalCategory.whiskerLeft_snd]

theorem expAct_naturality {W' : SSet.{0}} (d : W' ⟶ W) :
    diagramExp (innerCylinder K) X ◁ innerCylinderMap d ≫ expAct c X =
      expAct (d ▷ K' ≫ c) X := by
  refine uncurry_injective ?_
  rw [uncurry_comp_expAct, uncurry_expAct, ← innerPair_map]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp only [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.whiskerLeft_snd]
    rw [← Category.assoc _ _ (innerPair c)]
    exact congrArg (· ≫ innerPair c) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  · simp

theorem expAct_snd : expAct (snd W K) X = fst _ _ := by
  refine uncurry_injective ?_
  rw [uncurry_expAct, innerPair_snd, CartesianMonoidalCategory.lift_snd, uncurry_eq]
  exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

theorem expAct_comp (c' : W ⊗ K'' ⟶ K') :
    lift (expAct c X) (snd _ _) ≫ expAct c' X = expAct (lift (fst _ _) c' ≫ c) X := by
  refine uncurry_injective ?_
  rw [uncurry_comp_expAct, uncurry_expAct, CartesianMonoidalCategory.lift_snd,
    CartesianMonoidalCategory.lift_fst, lift_comp_ev, uncurry_expAct, ← innerPair_comp,
    ← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
    rw [← Category.assoc, ← Category.assoc _ _ (innerPair c)]
    exact congrArg (· ≫ innerPair c) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  · simp

theorem innerSection_expAct (w : W _⦋0⦌) :
    innerSection (diagramExp (innerCylinder K) X) w ≫ expAct c X =
      (MonoidalClosed.pre (innerCylinderMap (lift (SSet.const w) (𝟙 K') ≫ c))).app X := by
  refine uncurry_injective ?_
  rw [uncurry_comp_expAct, innerSection, CartesianMonoidalCategory.lift_fst,
    CartesianMonoidalCategory.lift_snd, uncurry_pre, ← innerPoint_innerPair]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp only [CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.lift_fst]
    rw [← Category.assoc (fst _ _), CartesianMonoidalCategory.comp_lift, Category.comp_id,
      ← Category.assoc (fst _ _), ← Category.assoc (snd _ _),
      CartesianMonoidalCategory.toUnit_unique (snd _ _ ≫ toUnit _) (fst _ _ ≫ toUnit _)]
  · simp

section Mixed

variable {N N' N'' : SSet.{0}} {X₀ X₁ B : MultiSimplicialSpace.{0} 2} (F : X₀ ⟶ X₁)
  (p : X₁ ⟶ B) {L : N.Subcomplex} {L' : N'.Subcomplex} {L'' : N''.Subcomplex} {c : W ⊗ N' ⟶ N}
  (hc : ∀ d (w : W.obj d) (x : N'.obj d), x ∈ L'.obj d →
    c.app d ((w, x) : W.obj d × N'.obj d) ∈ L.obj d)

/-- The action on the left parts. -/
def leftPair : W ⊗ ((L' ⊓ ⊤ : N'.Subcomplex) : SSet.{0}) ⟶
    ((L ⊓ ⊤ : N.Subcomplex) : SSet.{0}) :=
  SSet.Subcomplex.lift (W ◁ (L' ⊓ ⊤).ι ≫ c) (by
    rintro d _ ⟨x, rfl⟩
    exact ⟨hc d x.1 _ x.2.2.1, trivial⟩)

/-- The action on all of a simplicial set. -/
def topPair (c : W ⊗ N' ⟶ N) :
    W ⊗ ((⊤ : N'.Subcomplex) : SSet.{0}) ⟶ ((⊤ : N.Subcomplex) : SSet.{0}) :=
  W ◁ (⊤ : N'.Subcomplex).ι ≫ c ≫ (SSet.Subcomplex.topIso N).inv

theorem whiskerLeft_topPair :
    W ◁ SSet.Subcomplex.homOfLE (inf_le_right : L' ⊓ ⊤ ≤ ⊤) ≫ topPair c =
      leftPair hc ≫ SSet.Subcomplex.homOfLE (inf_le_right : L ⊓ ⊤ ≤ ⊤) :=
  rfl

/-- The action on mixed exponentials. -/
noncomputable def mixedExpAct : mixedExp F L ⊤ ⊗ innerCylinder W ⟶ mixedExp F L' ⊤ :=
  pullback.lift (pullback.fst _ _ ▷ innerCylinder W ≫ expAct (leftPair hc) X₀)
    (pullback.snd _ _ ▷ innerCylinder W ≫ expAct (topPair c) X₁) (by
      rw [Category.assoc, ← expAct_map, ← MonoidalCategory.comp_whiskerRight_assoc,
        pullback.condition, MonoidalCategory.comp_whiskerRight_assoc, Category.assoc]
      exact congrArg (_ ≫ ·) (expAct_pre _ _ _ (whiskerLeft_topPair hc)))

/-- The action on mixed powers. -/
noncomputable def mixedPowerAct : mixedPower F p L ⊤ ⊗ innerCylinder W ⟶ mixedPower F p L' ⊤ :=
  pullback.lift (pullback.fst _ _ ▷ innerCylinder W ≫ mixedExpAct F hc)
    (fst _ _ ≫ pullback.snd _ _) (by
      rw [Category.assoc, ← Category.assoc (mixedExpAct F hc), mixedExpAct,
        pullback.lift_snd, Category.assoc, ← expAct_map, ← MonoidalCategory.comp_whiskerRight_assoc,
        ← MonoidalCategory.comp_whiskerRight_assoc, Category.assoc, pullback.condition,
        MonoidalCategory.comp_whiskerRight_assoc, constantSection_expAct,
        CartesianMonoidalCategory.whiskerRight_fst_assoc]
      simp only [Category.assoc])

@[reassoc]
theorem mixedPowerAct_fst_fst :
    mixedPowerAct F p hc ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      (pullback.fst _ _ ≫ pullback.fst _ _) ▷ innerCylinder W ≫ expAct (leftPair hc) X₀ := by
  rw [← Category.assoc, mixedPowerAct, pullback.lift_fst, Category.assoc, mixedExpAct,
    pullback.lift_fst, MonoidalCategory.comp_whiskerRight_assoc]

@[reassoc]
theorem mixedPowerAct_fst_snd :
    mixedPowerAct F p hc ≫ pullback.fst _ _ ≫ pullback.snd _ _ =
      (pullback.fst _ _ ≫ pullback.snd _ _) ▷ innerCylinder W ≫ expAct (topPair c) X₁ := by
  rw [← Category.assoc, mixedPowerAct, pullback.lift_fst, Category.assoc, mixedExpAct,
    pullback.lift_snd, MonoidalCategory.comp_whiskerRight_assoc]

@[reassoc (attr := simp)]
theorem mixedPowerAct_snd :
    mixedPowerAct F p hc ≫ pullback.snd _ _ = fst _ _ ≫ pullback.snd _ _ :=
  pullback.lift_snd _ _ _

variable {F p}

/-- Maps into a mixed power are determined by their three components. -/
theorem mixedPower_ext {P : N.Subcomplex} {U : MultiSimplicialSpace.{0} 2}
    {u v : U ⟶ mixedPower F p L P}
    (h₀ : u ≫ pullback.fst _ _ ≫ pullback.fst _ _ = v ≫ pullback.fst _ _ ≫ pullback.fst _ _)
    (h₁ : u ≫ pullback.fst _ _ ≫ pullback.snd _ _ = v ≫ pullback.fst _ _ ≫ pullback.snd _ _)
    (h : u ≫ pullback.snd _ _ = v ≫ pullback.snd _ _) : u = v :=
  pullback.hom_ext (pullback.hom_ext (by simpa only [Category.assoc] using h₀)
    (by simpa only [Category.assoc] using h₁)) h

variable (F p)

/-- The projection acts trivially. -/
theorem mixedPowerAct_snd' (hs : ∀ d (w : W.obj d) (x : N.obj d), x ∈ L.obj d →
      (snd W N).app d ((w, x) : W.obj d × N.obj d) ∈ L.obj d) :
    mixedPowerAct F p hs = fst _ _ := by
  refine mixedPower_ext ?_ ?_ (mixedPowerAct_snd F p hs)
  · rw [mixedPowerAct_fst_fst, show leftPair hs = snd _ _ from rfl, expAct_snd,
      CartesianMonoidalCategory.whiskerRight_fst]
  · rw [mixedPowerAct_fst_snd, show topPair (snd W N) = snd _ _ from rfl, expAct_snd,
      CartesianMonoidalCategory.whiskerRight_fst]

/-- Actions compose. -/
theorem mixedPowerAct_comp {c' : W ⊗ N'' ⟶ N'}
    (hc' : ∀ d (w : W.obj d) (x : N''.obj d), x ∈ L''.obj d →
      c'.app d ((w, x) : W.obj d × N''.obj d) ∈ L'.obj d)
    (hcc : ∀ d (w : W.obj d) (x : N''.obj d), x ∈ L''.obj d →
      (lift (fst W N'') c' ≫ c).app d ((w, x) : W.obj d × N''.obj d) ∈ L.obj d) :
    lift (mixedPowerAct F p hc) (snd _ _) ≫ mixedPowerAct F p hc' = mixedPowerAct F p hcc := by
  refine mixedPower_ext ?_ ?_ ?_
  · rw [Category.assoc, mixedPowerAct_fst_fst, mixedPowerAct_fst_fst,
      show leftPair hcc = lift (fst _ _) (leftPair hc') ≫ leftPair hc from rfl, ← expAct_comp,
      CartesianMonoidalCategory.lift_whiskerRight_assoc, mixedPowerAct_fst_fst, ← Category.assoc]
    exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _
      (by simp only [Category.assoc, CartesianMonoidalCategory.lift_fst])
      (by simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.whiskerRight_snd]))
  · rw [Category.assoc, mixedPowerAct_fst_snd, mixedPowerAct_fst_snd,
      show topPair (lift (fst W N'') c' ≫ c) = lift (fst _ _) (topPair c') ≫ topPair c from rfl,
      ← expAct_comp, CartesianMonoidalCategory.lift_whiskerRight_assoc, mixedPowerAct_fst_snd,
      ← Category.assoc]
    exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _
      (by simp only [Category.assoc, CartesianMonoidalCategory.lift_fst])
      (by simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.whiskerRight_snd]))
  · simp only [Category.assoc, mixedPowerAct_snd, CartesianMonoidalCategory.lift_fst_assoc]

/-- Actions are natural in the parameter. -/
theorem mixedPowerAct_naturality {W' : SSet.{0}} (d : W' ⟶ W)
    (hd : ∀ n (w : W'.obj n) (x : N'.obj n), x ∈ L'.obj n →
      (d ▷ N' ≫ c).app n ((w, x) : W'.obj n × N'.obj n) ∈ L.obj n) :
    mixedPower F p L ⊤ ◁ innerCylinderMap d ≫ mixedPowerAct F p hc = mixedPowerAct F p hd := by
  refine mixedPower_ext ?_ ?_ ?_
  · rw [Category.assoc, mixedPowerAct_fst_fst, mixedPowerAct_fst_fst,
      show leftPair hd = d ▷ _ ≫ leftPair hc from rfl, ← expAct_naturality,
      whisker_exchange_assoc]
  · rw [Category.assoc, mixedPowerAct_fst_snd, mixedPowerAct_fst_snd,
      show topPair (d ▷ N' ≫ c) = d ▷ _ ≫ topPair c from rfl, ← expAct_naturality,
      whisker_exchange_assoc]
  · rw [Category.assoc, mixedPowerAct_snd, mixedPowerAct_snd,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc]

end Mixed

end HigherFusion
