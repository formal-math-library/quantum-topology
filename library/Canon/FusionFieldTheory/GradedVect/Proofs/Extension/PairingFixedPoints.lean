/-
Constant fixed points of theories on bordisms with classes of frames.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.ClassesTheory
import Canon.Lemmas.FusionFieldTheory.FixedPoints.DiscreteFibres
import Canon.Lemmas.FusionFieldTheory.FixedPoints.PairingFixedPoints

/-!
# Constant fixed points from homotopies of pairings

A theory on bordisms with classes of frames of a classifying pair gives a homotopy fixed point
through the pairing of framed bordisms with the points of the pair. When this pairing is joined,
by a homotopy of pairings that do not change when both arguments are moved, to a map of
diagrams `β` that ignores the universal space, the fixed point lies in the component of the
constant one at the theory pulled back along `β`.

* `FusionFieldTheory.Extension.exists_constFixedPoint_eq_of_pairingHomotopy`: the statement.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism
open homotopyFixedPoints (universalSpace)

attribute [local instance] CobordismLow.framedBordModObj CobordismLow.framedBordIsModHom

noncomputable section

namespace FusionFieldTheory.Extension

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)

/-- **Constant fixed points from homotopies of pairings.** -/
theorem exists_constFixedPoint_eq_of_pairingHomotopy
    {Q : Type} [TopologicalSpace Q] [MulAction G Q] [ContinuousSMul G Q] {pr : Q → X}
    {φ : Q → (Bundle.orthonormalFrameBundle n E).TotalSpace}
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌)
    (W : (coherentNat (CobordismLow.Opens.fieldBord
      (structureClassType n (Bundle.OrthonormalFrameB n E))) (Functor.uncurry.obj C)) _⦋0⦌)
    (β : CobordismLow.Opens.fieldBord (frameType n n) ⟶
      CobordismLow.Opens.fieldBord (structureClassType n (Bundle.OrthonormalFrameB n E)))
    (ι : ∀ d, (Functor.uncurry.obj (PBordFrGamma n n)).obj d ⊗
        (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop G) ⊗ Δ[1]) ⟶
      (CobordismLow.Opens.fieldBord (structureClassType n (Bundle.OrthonormalFrameB n E))).obj d)
    (hι : ∀ (d d' : CobordismLow.Local.Index n) (f : d ⟶ d'),
      (Functor.uncurry.obj (PBordFrGamma n n)).map f ▷ _ ≫ ι d' = ι d ≫
        (CobordismLow.Opens.fieldBord
          (structureClassType n (Bundle.OrthonormalFrameB n E))).map f)
    (hinv : ∀ (d : CobordismLow.Local.Index n) (c : SimplexCategoryᵒᵖ)
      (g : (ContinuousMap.yonedaPresheaf extSimplexTop G).obj c)
      (x : ((Functor.uncurry.obj (PBordFrGamma n n)).obj d).obj c)
      (e : (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop G)).obj c)
      (t : (Δ[1] : SSet.{0}).obj c),
      (ι d).app c (smulApp
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)) _
          ((extSing.map (χ : C(G, Matrix.orthogonalGroup (Fin n) ℝ))).app c g) x,
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop G) _ g e, t)) =
        (ι d).app c (x, (e, t)))
    (h₀ : ∀ d, (Functor.uncurry.obj (PBordFrGamma n n)).obj d ◁ SSet.ι₀ ≫ ι d =
      (Functor.uncurry.obj (PBordFrGamma n n)).obj d ◁
          (fixedPointMap u ≫ extSing.map ⟨φ, hφ.2.2.1⟩) ≫
        CobordismLow.smoothPointPairing (Bundle.OrthonormalFrameB n E) d)
    (h₁ : ∀ d, (Functor.uncurry.obj (PBordFrGamma n n)).obj d ◁ SSet.ι₁ ≫ ι d =
      fst _ _ ≫ (TwoDim.toFrames n ≫ β).app d) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
    ∃ r : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (symmMonoidalFun (PBordFrGamma n n) C).core) _⦋0⦌,
      r.1 = Functor.HomObj.ofNatTrans (SSet.const ((TwoDim.fromFieldModel C).app (op ⦋0⦌)
        ((coherentNat.precomp β (Functor.uncurry.obj C)).app (op ⦋0⦌) W))) ∧
      SSet.π₀.mk r = SSet.π₀.mk ((coherentNat.precomp
            (fst _ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
              (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n)) ≫
              CobordismLow.strToFieldBord E) (Functor.uncurry.obj C) ≫
          PBordStrGamma.toHomotopyFixedPoints χ E hφ ≫ homotopyFixedPoints.precomp u).app
            (op ⦋0⦌) W) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
  let O : SSet.{0} := ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)
  let SG : SSet.{0} := ContinuousMap.yonedaPresheaf extSimplexTop G
  let R : CobordismLow.Local.Diagram n :=
    CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n)
  let F₀ : CobordismLow.Local.Diagram n := Functor.uncurry.obj (PBordFrGamma n n)
  let _ : ∀ d, ModObj O ((F₀ ⊗ R).obj d) := fun d ↦ tensorLeftModObj O (F₀.obj d) (R.obj d)
  have _ : ∀ (d d' : CobordismLow.Local.Index n) (f : d ⟶ d'), IsModHom O ((F₀ ⊗ R).map f) :=
    fun _ _ f ↦ isModHom_tensorHom O _ (F₀.map f) (R.map f)
  let κ₀ : ∀ d, (F₀ ⊗ R).obj d ⊗ universalSpace SG ⟶ _ := fun d ↦
    fst (F₀.obj d) (R.obj d) ▷ _ ≫ F₀.obj d ◁ SSet.ι₀ ≫ ι d
  let κ₁ : ∀ d, (F₀ ⊗ R).obj d ⊗ universalSpace SG ⟶ _ := fun d ↦
    fst (F₀.obj d) (R.obj d) ▷ _ ≫ F₀.obj d ◁ SSet.ι₁ ≫ ι d
  let κ : ∀ d, (F₀ ⊗ R).obj d ⊗ (universalSpace SG ⊗ Δ[1]) ⟶ _ := fun d ↦
    fst (F₀.obj d) (R.obj d) ▷ _ ≫ ι d
  have hnat : ∀ {S : SSet.{0}} (i : S ⟶ universalSpace SG ⊗ Δ[1])
      (d d' : CobordismLow.Local.Index n) (f : d ⟶ d'),
      (F₀ ⊗ R).map f ▷ S ≫ fst (F₀.obj d') (R.obj d') ▷ S ≫ F₀.obj d' ◁ i ≫ ι d' =
        (fst (F₀.obj d) (R.obj d) ▷ S ≫ F₀.obj d ◁ i ≫ ι d) ≫ _ := fun i d d' f ↦ by
    ext c ⟨⟨x, r⟩, s⟩
    let z : (F₀.obj d ⊗ (universalSpace SG ⊗ Δ[1])).obj c := (x, i.app c s)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hι d d' f) c) z
  have hκ : ∀ (d d' : CobordismLow.Local.Index n) (f : d ⟶ d'),
      (F₀ ⊗ R).map f ▷ _ ≫ κ d' = κ d ≫ _ := fun d d' f ↦ by
    ext c ⟨⟨x, r⟩, s⟩
    let z : (F₀.obj d ⊗ (universalSpace SG ⊗ Δ[1])).obj c := (x, s)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hι d d' f) c) z
  -- equivariance of the three restrictions
  let _ : ModObj SG (coherentNat (F₀ ⊗ R) (Functor.uncurry.obj C)) :=
    PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
  let _ : ModObj SG (universalSpace SG ⊗ Δ[1]) := tensorLeftModObj SG _ _
  have hW : ∀ (c : SimplexCategoryᵒᵖ) (g : SG.obj c) (e : (universalSpace SG).obj c)
      (t : (Δ[1] : SSet.{0}).obj c),
      (coherentNat.restrict κ hκ W).app c (smulApp SG _ g e, t) =
        smulApp SG (coherentNat (F₀ ⊗ R) (Functor.uncurry.obj C)) g
          ((coherentNat.restrict κ hκ W).app c (e, t)) := fun c g e t ↦
    restrict_smulApp_of_invariant (extSing.map (χ : C(G, Matrix.orthogonalGroup (Fin n) ℝ)))
      κ hκ (fun d c g x s ↦ by
        refine Eq.trans ?_ ((hinv d c g x.1 s.1 s.2).trans ?_)
        · rfl
        · rfl) W c g (e, t)
  have hW₀ : IsModHom SG (coherentNat.restrict κ₀ (hnat SSet.ι₀) W :
      universalSpace SG ⟶ coherentNat (F₀ ⊗ R) (Functor.uncurry.obj C)) :=
    (isModHom_iff_smulApp _ _ _ _).2 fun c g e ↦
      restrict_smulApp_of_invariant (extSing.map (χ : C(G, Matrix.orthogonalGroup (Fin n) ℝ)))
        κ₀ (hnat SSet.ι₀) (fun d c g x s ↦ by
          refine Eq.trans ?_ ((hinv d c g x.1 s (SSet.ι₀.app c s).2).trans ?_)
          · rfl
          · rfl) W c g e
  have hW₁ : IsModHom SG (coherentNat.restrict κ₁ (hnat SSet.ι₁) W :
      universalSpace SG ⟶ coherentNat (F₀ ⊗ R) (Functor.uncurry.obj C)) :=
    (isModHom_iff_smulApp _ _ _ _).2 fun c g e ↦
      restrict_smulApp_of_invariant (extSing.map (χ : C(G, Matrix.orthogonalGroup (Fin n) ℝ)))
        κ₁ (hnat SSet.ι₁) (fun d c g x s ↦ by
          refine Eq.trans ?_ ((hinv d c g x.1 s (SSet.ι₁.app c s).2).trans ?_)
          · rfl
          · rfl) W c g e
  refine ⟨pairingFixedPoint SG κ₁ (hnat SSet.ι₁) W hW₁, ?_, ?_⟩
  · refine (pairingFixedPoint_of_constant SG κ₁ (hnat SSet.ι₁) W hW₁
      ((fst F₀ R ≫ TwoDim.toFrames n) ≫ β) fun d ↦ ?_).trans ?_
    · rw [show κ₁ d = fst (F₀.obj d) (R.obj d) ▷ _ ≫ fst _ _ ≫ (TwoDim.toFrames n ≫ β).app d from
        congrArg (fst (F₀.obj d) (R.obj d) ▷ _ ≫ ·) (h₁ d)]
      rfl
    · refine congrArg (fun w ↦ Functor.HomObj.ofNatTrans (SSet.const w)) ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (coherentNat.precomp_comp
        (fst F₀ R ≫ TwoDim.toFrames n) β (Functor.uncurry.obj C)) (op ⦋0⦌)) W
  · refine (π₀_mk_pairingFixedPoint_eq SG κ₀ κ₁ (hnat SSet.ι₀) (hnat SSet.ι₁) W hW₀ hW₁
      κ hκ hW (fun _ ↦ rfl) fun _ ↦ rfl).symm.trans (congrArg SSet.π₀.mk ?_)
    refine (eq_pairingFixedPoint SG κ₀ (hnat SSet.ι₀) W hW₀ _ fun c b e ↦ ?_).symm
    change ((homotopyFixedPoints.precomp u).app (op ⦋0⦌)
      ((PBordStrGamma.toHomotopyFixedPoints χ E hφ).app (op ⦋0⦌) _)).1.app c b e = _
    rw [homotopyFixedPoints.precomp_app_zero, homotopyFixedPoints.map_app_zero_val]
    obtain rfl : b = (c.unop.const ⦋0⦌ 0).op :=
      congrArg Quiver.Hom.op (Subsingleton.elim _ _)
    change (PBordStrGamma.restrictFramesMap E C).app c
      ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.map
        (c.unop.const ⦋0⦌ 0).op
        ((coherentNat.precomp (fst _ R ≫ CobordismLow.strToFieldBord E)
          (Functor.uncurry.obj C)).app (op ⦋0⦌) W),
        (extSing.map ⟨φ, hφ.2.2.1⟩).app c ((fixedPointMap u).app c e)) = _
    refine (congrArg (fun Z ↦ (PBordStrGamma.restrictFramesMap E C).app c
      (Z, (extSing.map ⟨φ, hφ.2.2.1⟩).app c ((fixedPointMap u).app c e)))
        (NatTrans.naturality_apply (coherentNat.precomp (fst _ R ≫ CobordismLow.strToFieldBord E)
          (Functor.uncurry.obj C)) (c.unop.const ⦋0⦌ 0).op W).symm).trans ?_
    refine Subtype.ext (funext fun m ↦ funext fun σ ↦ ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ((coherentNat _ _).map
      (c.unop.const ⦋0⦌ 0).op W).1 m σ) ?_)
    refine NatTrans.ext (funext fun k ↦ ?_)
    ext y
    refine Prod.ext ?_ rfl
    let z : ((Functor.uncurry.obj (PBordFrGamma n n)).obj σ.left ⊗
        universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop G)).obj k :=
      (y.1.1, (SSet.yonedaEquiv.symm e).app k y.2.2)
    have hz := ConcreteCategory.congr_hom (NatTrans.congr_app (h₀ σ.left) k) z
    refine (CobordismLow.strToFields_frame (a := k.unop)
      ((SSet.yonedaEquiv.symm ((extSing.map ⟨φ, hφ.2.2.1⟩).app c ((fixedPointMap u).app c e))).app
        k y.2.2) y.1.1).trans ?_
    refine Eq.trans (congrArg (fun b ↦ CobordismLow.frameFamily (a := k.unop)
      (CobordismLow.stdRestrict b) (FramedTuple.toOfDim y.1.1)) ?_)
      hz.symm
    exact congrArg (fun ψ ↦ ψ.app k y.2.2)
      (SSet.yonedaEquiv_symm_comp e (fixedPointMap u ≫ extSing.map ⟨φ, hφ.2.2.1⟩)).symm

end FusionFieldTheory.Extension
