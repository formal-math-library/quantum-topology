import Canon.CobordismLow.Structured.Proofs.Local.Evaluation
import Canon.CobordismLow.Structured.Proofs.Semiadditive.Target

/-!
# The axes of a finite power

The axes of a finite power of a diagram need no base points: off the axis they are the images
under the maps to the base point of `Γ`, which keep the parameters. For a diagram weakly
contractible at the point of `Γ` the disjoint union of the axes maps locally to the power.

## Main definitions

* `CobordismLow.Semiadditive.powerAxis F i`: the axis of the power at a factor.

## Main results

* `CobordismLow.Semiadditive.isLocal_sigmaDesc_of_levelwise_power`: the axes of a diagram
  equivalent to a power.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CartesianMonoidalCategory (toUnit)
open CobordismLow.Local

namespace CobordismLow.Semiadditive

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [SmallCategory K]
  (F : SegalGamma × K ⥤ SSet.{0})

/-- The diagonal to an axis: the unit of the projection to the member. -/
noncomputable def diagToAxis (i : ι) (K : Type) [SmallCategory K] : diag ι K ⟶ axis i K where
  app U := (prodId (axisAdjunction i) K).unit.app ((diag ι K).obj U)
  naturality _ _ f := (prodId (axisAdjunction i) K).unit.naturality ((diag ι K).map f)

/-- A diagram mapped diagonally to its power. -/
noncomputable def toPower : F ⟶ prodDiagram fun _ : ι ↦ F where
  app U := Pi.lift fun _ ↦ 𝟙 (F.obj U)
  naturality U _ f := Pi.hom_ext _ _ fun j ↦
    (Category.assoc _ _ _).trans ((congrArg (F.map f ≫ ·) (Pi.lift_π _ j)).trans
      ((Category.comp_id _).trans ((Category.id_comp _).symm.trans
        ((congrArg (· ≫ F.map f) (Pi.lift_π (fun _ : ι ↦ 𝟙 (F.obj U)) j).symm).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
            (boxProd_map_π (fun _ : ι ↦ F) ((diag ι K).map f) j).symm).trans
              (Category.assoc _ _ _).symm))))))

/-- A diagram mapped to the values of its power on an axis. -/
noncomputable def toPowerAxis (i : ι) : F ⟶ axis i K ⋙ boxProd fun _ : ι ↦ F :=
  toPower F ≫ Functor.whiskerRight (diagToAxis i K) (boxProd fun _ : ι ↦ F)

/-- The axis of a power at a factor. -/
noncomputable def powerAxis (i : ι) : F ⟶ prodDiagram fun _ : ι ↦ F :=
  toPowerAxis F i ≫ Functor.whiskerRight (axisToDiag i K) (boxProd fun _ : ι ↦ F)

omit [Fintype ι] in
/-- The components of a diagram mapped to an axis. -/
theorem toPowerAxis_app_π (i j : ι) (U : SegalGamma × K) :
    (toPowerAxis F i).app U ≫ Pi.π (fun t ↦ F.obj (((axis i K).obj U).1 t, U.2)) j =
      F.map ((axisHomEquiv i ((gammaDiag ι).obj U.1) U.1 (𝟙 _) j, 𝟙 U.2) :
        U ⟶ (axisObj i U.1 j, U.2)) := by
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (boxProd_map_π _ _ j)).trans ((Category.assoc _ _ _).symm.trans ?_))
  have h₁ : (toPower (ι := ι) F).app U ≫ Pi.π (fun _ : ι ↦ F.obj U) j = 𝟙 (F.obj U) :=
    Pi.lift_π (fun _ : ι ↦ 𝟙 (F.obj U)) j
  let d : U ⟶ ((axisObj i U.1 j, U.2) : SegalGamma × K) :=
    (((diagToAxis i K).app U).1 j, ((diagToAxis i K).app U).2)
  refine (congrArg (· ≫ F.map d) h₁).trans ((Category.id_comp _).trans ?_)
  refine congrArg F.map (Prod.ext ?_ rfl)
  simp [d]
  rfl

/-- An axis of a power is the identity at its factor and the map to the base point elsewhere. -/
theorem powerAxis_prodProj_app (i j : ι) (U : SegalGamma × K) :
    (powerAxis F i).app U ≫ (prodProj (fun _ : ι ↦ F) j).app U =
      if j = i then 𝟙 (F.obj U) else F.map (zeroMap U.1 U.1, 𝟙 U.2) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (boxProd_map_π _ _ j)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (toPowerAxis_app_π F i j U)).trans
      ((F.map_comp _ _).symm.trans ?_))))
  have e := gammaAxisToDiag_app i U.1 j
  split_ifs with h
  · subst h
    refine (congrArg F.map (Prod.ext ?_ (Category.id_comp _) : _ = 𝟙 U)).trans (F.map_id U)
    refine (congrArg (axisHomEquiv j ((gammaDiag ι).obj U.1) U.1 (𝟙 _) j ≫ ·)
      (e.trans (dif_pos rfl))).trans ?_
    simp [axisHomEquiv]
    erw [Category.id_comp, eqToHom_trans]
    rfl
  · refine congrArg F.map (Prod.ext ?_ (Category.id_comp _))
    exact (congrArg (axisHomEquiv i ((gammaDiag ι).obj U.1) U.1 (𝟙 _) j ≫ ·)
      (e.trans (dif_neg h))).trans (comp_zeroMap _)

variable {F}

/-- A diagram is weakly equivalent to the values of its power on an axis. -/
theorem isWeakEquivalence_toPowerAxis_app
    (h₀ : ∀ k : K, Canon.IsWeakEquivalence (toUnit (F.obj (origin, k)))) (i : ι)
    (U : SegalGamma × K) : Canon.IsWeakEquivalence ((toPowerAxis F i).app U) := by
  let W : ι → SSet.{0} := fun j ↦ F.obj (axisObj i U.1 j, U.2)
  have hπ := isWeakEquivalence_pi_π W i fun j hj ↦ by
    have e : W j = F.obj (origin, U.2) := by simp only [W, axisObj, if_neg hj]
    exact e ▸ h₀ U.2
  refine (Canon.IsWeakEquivalence.comp_iff_left hπ).1 ?_
  refine (congrArg Canon.IsWeakEquivalence (toPowerAxis_app_π F i i U)).mpr ?_
  have hU : axisObj i U.1 i = U.1 := if_pos rfl
  let u : U ⟶ ((axisObj i U.1 i, U.2) : SegalGamma × K) := (eqToHom hU.symm, 𝟙 U.2)
  have : IsIso u := ⟨(eqToHom hU, 𝟙 U.2),
    Prod.ext ((eqToHom_trans hU.symm hU).trans (eqToHom_refl U.1 rfl)) (Category.id_comp _),
    Prod.ext ((eqToHom_trans hU hU.symm).trans (eqToHom_refl _ rfl)) (Category.id_comp _)⟩
  have eu : ((axisHomEquiv i ((gammaDiag ι).obj U.1) U.1 (𝟙 _) i, 𝟙 U.2) :
      U ⟶ (axisObj i U.1 i, U.2)) = u := by
    refine Prod.ext ?_ rfl
    simp [axisHomEquiv, u]
    rfl
  exact (congrArg Canon.IsWeakEquivalence (congrArg F.map eu)).mpr
    (Canon.IsWeakEquivalence.of_isIso _)

/-- Restriction along the axes identifies maps out of a finite power into a special injectively
fibrant diagram with families of maps out of the diagram. -/
theorem isWeakEquivalence_lift_precomp_powerAxis {G : SegalGamma × K ⥤ SSet.{0}}
    (hG : Canon.IsInjectivelyFibrant G) (hs : IsSpecial ι G)
    (h₀ : ∀ k : K, Canon.IsWeakEquivalence (toUnit (F.obj (origin, k)))) :
    Canon.IsWeakEquivalence (Pi.lift fun i : ι ↦ Canon.mapSpace.precomp (powerAxis F i) G) := by
  have e : (Pi.lift fun i : ι ↦ Canon.mapSpace.precomp (powerAxis F i) G) =
      (Pi.lift fun i : ι ↦ Canon.mapSpace.precomp
        (Functor.whiskerRight (axisToDiag i K) (boxProd fun _ : ι ↦ F)) G) ≫
        Limits.Pi.map fun i : ι ↦ Canon.mapSpace.precomp (toPowerAxis F i) G :=
    Pi.hom_ext _ _ fun i ↦ by
      let P : ∀ j : ι, Canon.mapSpace (prodDiagram fun _ : ι ↦ F) G ⟶
          Canon.mapSpace (axis j K ⋙ boxProd fun _ : ι ↦ F) G :=
        fun j ↦ Canon.mapSpace.precomp
          (Functor.whiskerRight (axisToDiag j K) (boxProd fun _ : ι ↦ F)) G
      let Q : ∀ j : ι, Canon.mapSpace (axis j K ⋙ boxProd fun _ : ι ↦ F) G ⟶ Canon.mapSpace F G :=
        fun j ↦ Canon.mapSpace.precomp (toPowerAxis F j) G
      refine (Pi.lift_π (fun j : ι ↦ Canon.mapSpace.precomp (powerAxis F j) G) i).trans
        ((Canon.mapSpace.precomp_comp (toPowerAxis F i) _ G).trans ?_)
      show P i ≫ Q i = (Pi.lift P ≫ Limits.Pi.map Q) ≫ Pi.π _ i
      rw [Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc]
  rw [e]
  exact (isWeakEquivalence_lift_precomp_axisToDiag hG hs _).comp
    (Canon.isWeakEquivalence_piMap _ fun i ↦ Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
      (isWeakEquivalence_toPowerAxis_app h₀ i) hG)

/-- The axes of a diagram levelwise weakly equivalent to a power, with the axes going to the axes,
are jointly local. -/
theorem isLocal_sigmaDesc_of_levelwise_power {N : ℕ} (F : Diagram N)
    (h₀ : ∀ k, Canon.IsWeakEquivalence (toUnit (F.obj (origin, k)))) {P : Diagram N}
    (p : P ⟶ prodDiagram fun _ : ι ↦ F) (hp : ∀ d, IsWeakEquivalence (p.app d))
    (f : ι → (F ⟶ P)) (hf : ∀ i j U, (f i).app U ≫ (p ≫ prodProj _ j).app U =
      if j = i then 𝟙 _ else F.map (zeroMap U.1 U.1, 𝟙 U.2)) :
    IsLocal (sigmaDesc f) := by
  refine IsLocal.of_comp_right (isLocal_of_levelwise hp) ?_
  have e : sigmaDesc f ≫ p = sigmaDesc fun i ↦ powerAxis F i :=
    sigma_hom_ext fun i ↦ prodDiagram_hom_ext _ fun j ↦ NatTrans.ext (funext fun U ↦
      ((Category.assoc _ _ _).trans (hf i j U)).trans (powerAxis_prodProj_app F i j U).symm)
  rw [e]
  refine isLocal_iff.2 fun C hC ↦ ?_
  let Z := Local.model C
  let κ := Pi.lift fun i ↦ Canon.mapSpace.precomp (sigmaι (X := fun _ : ι ↦ F) i) Z
  have : IsIso κ := isIso_mapSpace_sigma _ Z
  refine (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso κ)).1 ?_
  have e' : Canon.mapSpace.precomp (sigmaDesc fun i ↦ powerAxis F i) Z ≫ κ =
      Pi.lift fun i : ι ↦ Canon.mapSpace.precomp (powerAxis F i) Z :=
    Pi.hom_ext _ _ fun i ↦ by
      rw [Category.assoc, Pi.lift_π, Pi.lift_π, ← Canon.mapSpace.precomp_comp]
      rfl
  exact e' ▸ isWeakEquivalence_lift_precomp_powerAxis (isInjectivelyFibrant_model hC)
    (isSpecial_cobar (isSpecial_uncurry hC.special)) h₀

end CobordismLow.Semiadditive
