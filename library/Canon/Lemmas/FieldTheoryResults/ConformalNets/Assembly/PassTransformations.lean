/-
The identity passes as invertible 2-morphisms.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.IdentityPasses
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Operations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.TwoIso
import Canon.Lemmas.FieldTheoryResults.Dicategory.StrictPairs.Monoidality

/-!
# The identity passes are invertible 2-morphisms

The identity passes are natural. When they respect tensor products, through the comparisons of
whiskers, identity sectors and vertical composites, they are invertible 2-morphisms between the
composites of vertical composition with a whisker and an identity sector.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.VerticalBraiding.isMonoidal_lift`: monoidality of families
  between vertical composites of two lifts, from tensor products.
* `FieldTheoryResults.ConformalNets.Choices.passL_isTwoIso_of_tensor`,
  `FieldTheoryResults.ConformalNets.Choices.passR_isTwoIso_of_tensor`: the two 2-morphisms.
-/

noncomputable section

open CategoryTheory MonoidalCategory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConcreteTwoCategory (smc lift fst snd IsTwoIso)
open Functor.LaxMonoidal (μ)

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory SectorObj.monoidalCategory SectorObj.symmetricCategory
  DefectObj.srcBraided DefectObj.tgtBraided SectorObj.upperBraided SectorObj.lowerBraided
  identityBraided Operations.compBraided Operations.vacuumBraided
  ConcreteTwoCategory.liftBraided

open SectorObj (upperFunctor lowerFunctor)
open Operations (tensor_vertComposable tensor_leftWhiskerable tensor_whiskerable)

namespace Operations

variable {O : Operations} (b : O.VerticalBraiding)

/-- **A family between vertical composites of two lifts is monoidal** when at tensor products it
is the tensor product, through the comparisons of the lifted functors and of vertical composites. -/
theorem VerticalBraiding.isMonoidal_lift {F G F' G' : SectorObj ⥤ SectorObj} [F.Braided]
    [G.Braided] [F'.Braided] [G'.Braided] (h : F ⋙ lowerFunctor = G ⋙ upperFunctor)
    (h' : F' ⋙ lowerFunctor = G' ⋙ upperFunctor) [NatTrans.IsMonoidal (eqToHom h)]
    [NatTrans.IsMonoidal (eqToHom h')]
    (e : StrictPullback.lift F G h ⋙ O.vertFunctor ≅ StrictPullback.lift F' G' h' ⋙ O.vertFunctor)
    (f : ∀ x y, SectorObj.tensor (F.obj x) (F.obj y) ⟶ F.obj (SectorObj.tensor x y))
    (g : ∀ x y, SectorObj.tensor (G.obj x) (G.obj y) ⟶ G.obj (SectorObj.tensor x y))
    (f' : ∀ x y, SectorObj.tensor (F'.obj x) (F'.obj y) ⟶ F'.obj (SectorObj.tensor x y))
    (g' : ∀ x y, SectorObj.tensor (G'.obj x) (G'.obj y) ⟶ G'.obj (SectorObj.tensor x y))
    (hf : ∀ x y, μ F x y = f x y) (hg : ∀ x y, μ G x y = g x y)
    (hf' : ∀ x y, μ F' x y = f' x y) (hg' : ∀ x y, μ G' x y = g' x y)
    (hT : ∀ (x y : SectorObj)
      (w : lowerFunctor.map (f x y) ≫ eqToHom (Functor.congr_obj h (SectorObj.tensor x y)) =
        eqToHom (tensor_vertComposable (Functor.congr_obj h x) (Functor.congr_obj h y)) ≫
          upperFunctor.map (g x y))
      (w' : lowerFunctor.map (f' x y) ≫ eqToHom (Functor.congr_obj h' (SectorObj.tensor x y)) =
        eqToHom (tensor_vertComposable (Functor.congr_obj h' x) (Functor.congr_obj h' y)) ≫
          upperFunctor.map (g' x y))
      (k : SectorObj.tensor (O.vertObj (Functor.congr_obj h' x))
          (O.vertObj (Functor.congr_obj h' y)) ⟶
        O.vertObj (Functor.congr_obj h' (SectorObj.tensor x y))),
      O.splitVert (Functor.congr_obj h' x) (Functor.congr_obj h' y) ≫ k =
          O.vertMap (tensor_vertComposable (Functor.congr_obj h' x) (Functor.congr_obj h' y))
            (Functor.congr_obj h' (SectorObj.tensor x y)) (f' x y) (g' x y) w' →
        O.vertMap (tensor_vertComposable (Functor.congr_obj h x) (Functor.congr_obj h y))
            (Functor.congr_obj h (SectorObj.tensor x y)) (f x y) (g x y) w ≫
            e.hom.app (SectorObj.tensor x y) =
          O.splitVert (Functor.congr_obj h x) (Functor.congr_obj h y) ≫
            SectorObj.tensorMap (e.hom.app x) (e.hom.app y) ≫ k) :
    letI := b.braided
    NatTrans.IsMonoidal e.hom := by
  let := b.braided
  refine b.splitting.isMonoidal_comp (StrictPullback.lift F G h) e fun x y => ?_
  let L := StrictPullback.lift F G h
  let R := StrictPullback.lift F' G' h'
  let c := (StrictPullback.tensorIso (L.obj x) (L.obj y)).inv ≫ μ L x y
  let c' := (StrictPullback.tensorIso (R.obj x) (R.obj y)).inv ≫ μ R x y
  have e₁ := (StrictPullback.lift_μ_fst h x y).trans (hf x y)
  have e₂ := (StrictPullback.lift_μ_snd h x y).trans (hg x y)
  have e₁' := (StrictPullback.lift_μ_fst h' x y).trans (hf' x y)
  have e₂' := (StrictPullback.lift_μ_snd h' x y).trans (hg' x y)
  have w := c.w
  rw [e₁, e₂] at w
  have w' := c'.w
  rw [e₁', e₂'] at w'
  have ec : c = ⟨f x y, g x y, w⟩ := StrictPullback.hom_ext e₁ e₂
  have ec' : c' = ⟨f' x y, g' x y, w'⟩ := StrictPullback.hom_ext e₁' e₂'
  have hk := b.splitting.split_comp_μ R x y
  rw [b.split_hom] at hk
  refine (congrArg (O.vertFunctor.map · ≫ _) ec).trans ?_
  rw [b.split_hom]
  exact hT x y w w' _ (hk.trans (congrArg O.vertFunctor.map ec'))

end Operations

namespace Choices

variable (C : Choices) (M : C.op.MiddleSplitting) (b : C.op.VerticalBraiding)

/-- **The left identity pass is an invertible 2-morphism**, when it respects tensor products. -/
theorem passL_isTwoIso_of_tensor
    (hT :
      letI : (C.op.leftTwisting C.isLeftTwist).pairFunctor.Braided := C.op.leftPairBraided
      ∀ (x y : SectorObj)
        (m : SectorObj.tensor (C.op.whiskerLeftObj (identityFunctor.obj x.src) x rfl)
            (C.op.whiskerLeftObj (identityFunctor.obj y.src) y rfl) ⟶
          C.op.whiskerLeftObj (identityFunctor.obj (SectorObj.tensor x y).src)
            (SectorObj.tensor x y) rfl)
        (w₀ : (identityComparison x.src y.src).tgt ≫ eqToHom rfl =
          eqToHom (tensor_leftWhiskerable (Y := identityFunctor.obj x.src)
              (Y' := identityFunctor.obj y.src) (H := x) (H' := y) rfl rfl) ≫
            (𝟙 (SectorObj.tensor x y) : _ ⟶ _).src)
        (_hm : C.op.splitWhiskerLeft M (Y := identityFunctor.obj x.src)
            (Y' := identityFunctor.obj y.src) (H := x) (H' := y) rfl rfl ≫ m =
          C.op.whiskerLeftMap (tensor_leftWhiskerable (Y := identityFunctor.obj x.src)
              (Y' := identityFunctor.obj y.src) (H := x) (H' := y) rfl rfl) rfl
            (identityComparison x.src y.src) (𝟙 (SectorObj.tensor x y)) w₀)
        (w₁ : lowerFunctor.map m ≫ eqToHom (C.leftPass_above (SectorObj.tensor x y)) =
          eqToHom (tensor_vertComposable (C.leftPass_above x) (C.leftPass_above y)) ≫
            upperFunctor.map (Operations.Twisting.comparison
              (C.op.leftUnit_isTensorCompatible C.isLeftTwist)
              (lowerFunctor.obj x) (lowerFunctor.obj y)))
        (w₂ : lowerFunctor.map (Operations.Twisting.comparison
              (C.op.leftUnit_isTensorCompatible C.isLeftTwist)
              (upperFunctor.obj x) (upperFunctor.obj y)) ≫
            eqToHom (C.leftPass_below (SectorObj.tensor x y)) =
          eqToHom (tensor_vertComposable (C.leftPass_below x) (C.leftPass_below y)) ≫
            upperFunctor.map (𝟙 (SectorObj.tensor x y)))
        (k : SectorObj.tensor (C.op.vertObj (C.leftPass_below x))
            (C.op.vertObj (C.leftPass_below y)) ⟶
          C.op.vertObj (C.leftPass_below (SectorObj.tensor x y))),
        C.op.splitVert (C.leftPass_below x) (C.leftPass_below y) ≫ k =
            C.op.vertMap (tensor_vertComposable (C.leftPass_below x) (C.leftPass_below y))
              (C.leftPass_below (SectorObj.tensor x y))
              (Operations.Twisting.comparison (C.op.leftUnit_isTensorCompatible C.isLeftTwist)
                (upperFunctor.obj x) (upperFunctor.obj y)) (𝟙 (SectorObj.tensor x y)) w₂ →
          C.op.vertMap (tensor_vertComposable (C.leftPass_above x) (C.leftPass_above y))
              (C.leftPass_above (SectorObj.tensor x y)) m
              (Operations.Twisting.comparison (C.op.leftUnit_isTensorCompatible C.isLeftTwist)
                (lowerFunctor.obj x) (lowerFunctor.obj y)) w₁ ≫
              (C.passLeft (SectorObj.tensor x y)).hom =
            C.op.splitVert (C.leftPass_above x) (C.leftPass_above y) ≫
              SectorObj.tensorMap (C.passLeft x).hom (C.passLeft y).hom ≫ k) :
    IsTwoIso (C.operations M b).passLSrc (C.operations M b).passLTgt fun h => C.passLeft h := by
  let : (C.op.leftTwisting C.isLeftTwist).pairFunctor.Braided := C.op.leftPairBraided
  have : IsIsofibration (netCells.s₁ ≫ netCells.s₀).toFunctor :=
    inferInstanceAs (IsIsofibration (upperFunctor ⋙ DefectObj.srcFunctor))
  suffices key : ∀ (wi : (netCells.s₁ ≫ netCells.s₀ ≫ identityHom) ≫ netCells.t₀ =
      𝟙 netCells.C₂ ≫ netCells.s₁ ≫ netCells.s₀)
      (wo : ((lift (netCells.s₁ ≫ netCells.s₀ ≫ identityHom) (𝟙 _) wi :
          netCells.C₂ ⟶ netCells.L) ≫ C.op.whiskerLeftHom M) ≫ netCells.t₁ =
        (netCells.t₁ ≫ C.leftIdHom) ≫ netCells.s₁)
      (wt : (netCells.s₁ ≫ C.leftIdHom) ≫ netCells.t₁ = 𝟙 netCells.C₂ ≫ netCells.s₁),
      IsTwoIso
        ((lift ((lift (netCells.s₁ ≫ netCells.s₀ ≫ identityHom) (𝟙 _) wi :
            netCells.C₂ ⟶ netCells.L) ≫ C.op.whiskerLeftHom M) (netCells.t₁ ≫ C.leftIdHom) wo :
          netCells.C₂ ⟶ netCells.V) ≫ C.op.vertHom b)
        ((lift (netCells.s₁ ≫ C.leftIdHom) (𝟙 _) wt : netCells.C₂ ⟶ netCells.V) ≫ C.op.vertHom b)
        fun h => C.passLeft h from key _ _ _
  intro wi wo wt
  let hI : netCells.C₂ ⟶ netCells.L := lift (netCells.s₁ ≫ netCells.s₀ ≫ identityHom) (𝟙 _) wi
  let I : SectorObj ⥤ LeftWhiskerPairs := hI.toFunctor
  let : I.Braided := hI.str
  let : C.op.whiskerLeftFunctor.Braided := C.op.whiskerLeftBraided M
  let : C.op.vertFunctor.Braided := b.braided
  let : (C.op.leftTwisting C.isLeftTwist).functor.Braided :=
    Operations.Twisting.functorBraided (C.op.leftUnit_isTensorCompatible C.isLeftTwist)
  have sI : (⟨(upperFunctor ⋙ DefectObj.srcFunctor ⋙ identityFunctor) ⋙ DefectObj.tgtFunctor,
      inferInstance⟩ : Σ J : SectorObj ⥤ FiniteNet, J.Braided) =
      ⟨𝟭 SectorObj ⋙ upperFunctor ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : netCells.C₂ ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : SectorObj ⥤ FiniteNet, J.Braided)) wi
  have sL : (⟨(I ⋙ C.op.whiskerLeftFunctor) ⋙ lowerFunctor, inferInstance⟩ :
      Σ J : SectorObj ⥤ DefectObj, J.Braided) =
      ⟨(lowerFunctor ⋙ (C.op.leftTwisting C.isLeftTwist).functor) ⋙ upperFunctor,
        inferInstance⟩ :=
    congrArg (fun k : netCells.C₂ ⟶ netCells.C₁ => (⟨k.toFunctor, k.str⟩ :
      Σ J : SectorObj ⥤ DefectObj, J.Braided)) wo
  have sR : (⟨(upperFunctor ⋙ (C.op.leftTwisting C.isLeftTwist).functor) ⋙ lowerFunctor,
      inferInstance⟩ : Σ J : SectorObj ⥤ DefectObj, J.Braided) =
      ⟨𝟭 SectorObj ⋙ upperFunctor, inferInstance⟩ :=
    congrArg (fun k : netCells.C₂ ⟶ netCells.C₁ => (⟨k.toFunctor, k.str⟩ :
      Σ J : SectorObj ⥤ DefectObj, J.Braided)) wt
  have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sI
  have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sL
  have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sR
  let L := StrictPullback.lift _ _ (congrArg Sigma.fst sL)
  let R := StrictPullback.lift _ _ (congrArg Sigma.fst sR)
  let e : L ⋙ C.op.vertFunctor ≅ R ⋙ C.op.vertFunctor :=
    NatIso.ofComponents (fun h => C.passLeft h) fun {h k} f =>
      C.passLeft_natural f (I.map f).w (L.map f).w (R.map f).w
  refine ConcreteTwoCategory.isTwoIso_smc _ _ _ (fun f => e.hom.naturality f) ?_
  have hIf : ∀ x y, ((StrictPullback.tensorIso (I.obj x) (I.obj y)).inv ≫ μ I x y).fst =
      identityComparison x.src y.src := fun x y =>
    (StrictPullback.lift_μ_fst (congrArg Sigma.fst sI) x y).trans
      ((congrArg (_ ≫ ·) ((DefectObj.srcFunctor ⋙ identityFunctor).map_id _)).trans
        ((Category.comp_id _).trans
          ((congrArg (_ ≫ ·) (identityFunctor.map_id _)).trans (Category.comp_id _))))
  have hIs : ∀ x y, ((StrictPullback.tensorIso (I.obj x) (I.obj y)).inv ≫ μ I x y).snd =
      𝟙 (SectorObj.tensor x y) :=
    StrictPullback.lift_μ_snd (congrArg Sigma.fst sI)
  let φ := C.op.leftTwisting C.isLeftTwist
  refine b.isMonoidal_lift (congrArg Sigma.fst sL) (congrArg Sigma.fst sR) e
    (fun x y => μ (I ⋙ C.op.whiskerLeftFunctor) x y)
    (fun x y => Operations.Twisting.comparison (C.op.leftUnit_isTensorCompatible C.isLeftTwist)
      (lowerFunctor.obj x) (lowerFunctor.obj y))
    (fun x y => Operations.Twisting.comparison (C.op.leftUnit_isTensorCompatible C.isLeftTwist)
      (upperFunctor.obj x) (upperFunctor.obj y))
    (fun x y => 𝟙 (SectorObj.tensor x y)) (fun _ _ => rfl)
    (fun _ _ => (congrArg (_ ≫ ·) (φ.functor.map_id _)).trans (Category.comp_id _))
    (fun _ _ => (congrArg (_ ≫ ·) (φ.functor.map_id _)).trans (Category.comp_id _))
    (fun _ _ => rfl) fun x y w w' k hk => ?_
  let c := (StrictPullback.tensorIso (I.obj x) (I.obj y)).inv ≫ μ I x y
  have wI := c.w
  rw [hIf, hIs] at wI
  exact hT x y (μ (I ⋙ C.op.whiskerLeftFunctor) x y) wI
    (((C.op.whiskerLeftSplitting M).split_comp_μ I x y).trans
      (congrArg C.op.whiskerLeftFunctor.map (StrictPullback.hom_ext (g := ⟨_, _, wI⟩)
        (hIf x y) (hIs x y)))) w w' k hk

/-- **The right identity pass is an invertible 2-morphism**, when it respects tensor products. -/
theorem passR_isTwoIso_of_tensor
    (hT :
      letI : (C.op.rightTwisting C.isRightTwist).pairFunctor.Braided := C.op.rightPairBraided
      ∀ (x y : SectorObj)
        (m : SectorObj.tensor (C.op.whiskerRightObj x (identityFunctor.obj x.tgt) rfl)
            (C.op.whiskerRightObj y (identityFunctor.obj y.tgt) rfl) ⟶
          C.op.whiskerRightObj (SectorObj.tensor x y)
            (identityFunctor.obj (SectorObj.tensor x y).tgt) rfl)
        (w₀ : (𝟙 (SectorObj.tensor x y) : _ ⟶ _).tgt ≫ eqToHom rfl =
          eqToHom (tensor_whiskerable (H := x) (H' := y) (Y := identityFunctor.obj x.tgt)
              (Y' := identityFunctor.obj y.tgt) rfl rfl) ≫ (identityComparison x.tgt y.tgt).src)
        (_hm : C.op.splitWhiskerRight M (H := x) (H' := y) (Y := identityFunctor.obj x.tgt)
            (Y' := identityFunctor.obj y.tgt) rfl rfl ≫ m =
          C.op.whiskerRightMap (tensor_whiskerable (H := x) (H' := y)
              (Y := identityFunctor.obj x.tgt) (Y' := identityFunctor.obj y.tgt) rfl rfl) rfl
            (𝟙 (SectorObj.tensor x y)) (identityComparison x.tgt y.tgt) w₀)
        (w₁ : lowerFunctor.map m ≫ eqToHom (C.rightPass_above (SectorObj.tensor x y)) =
          eqToHom (tensor_vertComposable (C.rightPass_above x) (C.rightPass_above y)) ≫
            upperFunctor.map (Operations.Twisting.comparison
              (C.op.rightUnit_isTensorCompatible C.isRightTwist)
              (lowerFunctor.obj x) (lowerFunctor.obj y)))
        (w₂ : lowerFunctor.map (Operations.Twisting.comparison
              (C.op.rightUnit_isTensorCompatible C.isRightTwist)
              (upperFunctor.obj x) (upperFunctor.obj y)) ≫
            eqToHom (C.rightPass_below (SectorObj.tensor x y)) =
          eqToHom (tensor_vertComposable (C.rightPass_below x) (C.rightPass_below y)) ≫
            upperFunctor.map (𝟙 (SectorObj.tensor x y)))
        (k : SectorObj.tensor (C.op.vertObj (C.rightPass_below x))
            (C.op.vertObj (C.rightPass_below y)) ⟶
          C.op.vertObj (C.rightPass_below (SectorObj.tensor x y))),
        C.op.splitVert (C.rightPass_below x) (C.rightPass_below y) ≫ k =
            C.op.vertMap (tensor_vertComposable (C.rightPass_below x) (C.rightPass_below y))
              (C.rightPass_below (SectorObj.tensor x y))
              (Operations.Twisting.comparison (C.op.rightUnit_isTensorCompatible C.isRightTwist)
                (upperFunctor.obj x) (upperFunctor.obj y)) (𝟙 (SectorObj.tensor x y)) w₂ →
          C.op.vertMap (tensor_vertComposable (C.rightPass_above x) (C.rightPass_above y))
              (C.rightPass_above (SectorObj.tensor x y)) m
              (Operations.Twisting.comparison (C.op.rightUnit_isTensorCompatible C.isRightTwist)
                (lowerFunctor.obj x) (lowerFunctor.obj y)) w₁ ≫
              (C.passRight (SectorObj.tensor x y)).hom =
            C.op.splitVert (C.rightPass_above x) (C.rightPass_above y) ≫
              SectorObj.tensorMap (C.passRight x).hom (C.passRight y).hom ≫ k) :
    IsTwoIso (C.operations M b).passRSrc (C.operations M b).passRTgt fun h => C.passRight h := by
  let : (C.op.rightTwisting C.isRightTwist).pairFunctor.Braided := C.op.rightPairBraided
  suffices key : ∀ (wi : 𝟙 netCells.C₂ ≫ netCells.t₁ ≫ netCells.t₀ =
      (netCells.t₁ ≫ netCells.t₀ ≫ identityHom) ≫ netCells.s₀)
      (wo : ((lift (𝟙 _) (netCells.t₁ ≫ netCells.t₀ ≫ identityHom) wi :
          netCells.C₂ ⟶ netCells.R) ≫ C.op.whiskerRightHom M) ≫ netCells.t₁ =
        (netCells.t₁ ≫ C.rightIdHom) ≫ netCells.s₁)
      (wt : (netCells.s₁ ≫ C.rightIdHom) ≫ netCells.t₁ = 𝟙 netCells.C₂ ≫ netCells.s₁),
      IsTwoIso
        ((lift ((lift (𝟙 _) (netCells.t₁ ≫ netCells.t₀ ≫ identityHom) wi :
            netCells.C₂ ⟶ netCells.R) ≫ C.op.whiskerRightHom M) (netCells.t₁ ≫ C.rightIdHom) wo :
          netCells.C₂ ⟶ netCells.V) ≫ C.op.vertHom b)
        ((lift (netCells.s₁ ≫ C.rightIdHom) (𝟙 _) wt : netCells.C₂ ⟶ netCells.V) ≫ C.op.vertHom b)
        fun h => C.passRight h from key _ _ _
  intro wi wo wt
  let hI : netCells.C₂ ⟶ netCells.R := lift (𝟙 _) (netCells.t₁ ≫ netCells.t₀ ≫ identityHom) wi
  let I : SectorObj ⥤ RightWhiskerPairs := hI.toFunctor
  let : I.Braided := hI.str
  let : C.op.whiskerRightFunctor.Braided := C.op.whiskerRightBraided M
  let : C.op.vertFunctor.Braided := b.braided
  let : (C.op.rightTwisting C.isRightTwist).functor.Braided :=
    Operations.Twisting.functorBraided (C.op.rightUnit_isTensorCompatible C.isRightTwist)
  have sI : (⟨𝟭 SectorObj ⋙ lowerFunctor ⋙ DefectObj.tgtFunctor, inferInstance⟩ :
        Σ J : SectorObj ⥤ FiniteNet, J.Braided) =
      ⟨(lowerFunctor ⋙ DefectObj.tgtFunctor ⋙ identityFunctor) ⋙ DefectObj.srcFunctor,
        inferInstance⟩ :=
    congrArg (fun k : netCells.C₂ ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : SectorObj ⥤ FiniteNet, J.Braided)) wi
  have sL : (⟨(I ⋙ C.op.whiskerRightFunctor) ⋙ lowerFunctor, inferInstance⟩ :
      Σ J : SectorObj ⥤ DefectObj, J.Braided) =
      ⟨(lowerFunctor ⋙ (C.op.rightTwisting C.isRightTwist).functor) ⋙ upperFunctor,
        inferInstance⟩ :=
    congrArg (fun k : netCells.C₂ ⟶ netCells.C₁ => (⟨k.toFunctor, k.str⟩ :
      Σ J : SectorObj ⥤ DefectObj, J.Braided)) wo
  have sR : (⟨(upperFunctor ⋙ (C.op.rightTwisting C.isRightTwist).functor) ⋙ lowerFunctor,
      inferInstance⟩ : Σ J : SectorObj ⥤ DefectObj, J.Braided) =
      ⟨𝟭 SectorObj ⋙ upperFunctor, inferInstance⟩ :=
    congrArg (fun k : netCells.C₂ ⟶ netCells.C₁ => (⟨k.toFunctor, k.str⟩ :
      Σ J : SectorObj ⥤ DefectObj, J.Braided)) wt
  have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sI
  have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sL
  have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sR
  let L := StrictPullback.lift _ _ (congrArg Sigma.fst sL)
  let R := StrictPullback.lift _ _ (congrArg Sigma.fst sR)
  let e : L ⋙ C.op.vertFunctor ≅ R ⋙ C.op.vertFunctor :=
    NatIso.ofComponents (fun h => C.passRight h) fun {h k} f =>
      C.passRight_natural f (I.map f).w (L.map f).w (R.map f).w
  refine ConcreteTwoCategory.isTwoIso_smc _ _ _ (fun f => e.hom.naturality f) ?_
  have hIs : ∀ x y, ((StrictPullback.tensorIso (I.obj x) (I.obj y)).inv ≫ μ I x y).snd =
      identityComparison x.tgt y.tgt := fun x y =>
    (StrictPullback.lift_μ_snd (congrArg Sigma.fst sI) x y).trans
      ((congrArg (_ ≫ ·) ((DefectObj.tgtFunctor ⋙ identityFunctor).map_id _)).trans
        ((Category.comp_id _).trans
          ((congrArg (_ ≫ ·) (identityFunctor.map_id _)).trans (Category.comp_id _))))
  have hIf : ∀ x y, ((StrictPullback.tensorIso (I.obj x) (I.obj y)).inv ≫ μ I x y).fst =
      𝟙 (SectorObj.tensor x y) :=
    StrictPullback.lift_μ_fst (congrArg Sigma.fst sI)
  let φ := C.op.rightTwisting C.isRightTwist
  refine b.isMonoidal_lift (congrArg Sigma.fst sL) (congrArg Sigma.fst sR) e
    (fun x y => μ (I ⋙ C.op.whiskerRightFunctor) x y)
    (fun x y => Operations.Twisting.comparison (C.op.rightUnit_isTensorCompatible C.isRightTwist)
      (lowerFunctor.obj x) (lowerFunctor.obj y))
    (fun x y => Operations.Twisting.comparison (C.op.rightUnit_isTensorCompatible C.isRightTwist)
      (upperFunctor.obj x) (upperFunctor.obj y))
    (fun x y => 𝟙 (SectorObj.tensor x y)) (fun _ _ => rfl)
    (fun _ _ => (congrArg (_ ≫ ·) (φ.functor.map_id _)).trans (Category.comp_id _))
    (fun _ _ => (congrArg (_ ≫ ·) (φ.functor.map_id _)).trans (Category.comp_id _))
    (fun _ _ => rfl) fun x y w w' k hk => ?_
  let c := (StrictPullback.tensorIso (I.obj x) (I.obj y)).inv ≫ μ I x y
  have wI := c.w
  rw [hIf, hIs] at wI
  exact hT x y (μ (I ⋙ C.op.whiskerRightFunctor) x y) wI
    (((C.op.whiskerRightSplitting M).split_comp_μ I x y).trans
      (congrArg C.op.whiskerRightFunctor.map (StrictPullback.hom_ext (g := ⟨_, _, wI⟩)
        (hIf x y) (hIs x y)))) w w' k hk

end Choices

end FieldTheoryResults.ConformalNets

end
