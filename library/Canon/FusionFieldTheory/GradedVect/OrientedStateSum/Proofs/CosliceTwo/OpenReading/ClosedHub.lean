/-
The closed cells at the ends of a point in the closed cells of the target.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedValues
import Canon.Lemmas.HigherCat.ClosedCells
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.LevelComponents

/-!
# The closed cells at a point in the closed cells of the target

An edge of points of a fibrant diagram moves the homotopy fibre over its start to the one over its
end: the paths to the start are prolonged along the edge, over the projection.  So the cells
closed at the ends of a point in the component of a cell of the unit map to the closed cells of
the target, over the cells and by weak equivalences, the point itself to the empty leg.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_basePointMove`: **prolonging paths along an edge.**
* `FusionFieldTheory.CosliceTwo.exists_closedHub`: **the closed cells at a point in the hub.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (lift fst snd toUnit toUnit_unique lift_fst lift_snd)
open FusionFieldTheory.Codiagonal (pairIndex pairHom)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

section Move

variable {F F' Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}

/-- An end of the cylinders of a diagram. -/
def cylinderVertex (v : Fin 2) (F : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    F ⟶ F ⋙ tensorRight (Δ[1] : SSet.{0}) where
  app q := lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v))
  naturality q q' u := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [SSet.comp_const]

/-- An edge of points as a map from the cylinder of the point. -/
def edgeMap (g : Δ[1] ⟶ Y.obj (op (zeroIndex 2))) :
    (𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0})) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Y where
  app q := snd _ _ ≫ g ≫ Y.map (toZero q.unop).op
  naturality q q' u := by
    have h : (toZero q.unop).op ≫ u = (toZero q'.unop).op :=
      Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
    have e : Y.map (toZero q.unop).op ≫ Y.map u = Y.map (toZero q'.unop).op := by
      rw [← Y.map_comp, h]
    change ((𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0})).map u ▷ Δ[1]) ≫ snd _ _ ≫ g ≫ _ =
      (snd _ _ ≫ g ≫ _) ≫ Y.map u
    rw [CartesianMonoidalCategory.whiskerRight_snd_assoc, Category.assoc, Category.assoc, e]

/-- The ends of an edge of points. -/
theorem cylinderVertex_edgeMap (g : Δ[1] ⟶ Y.obj (op (zeroIndex 2))) (v : Fin 2) :
    cylinderVertex v _ ≫ edgeMap g =
      pointMapOf Y (g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm v)) := by
  refine NatTrans.ext (funext fun q ↦ (CartesianMonoidalCategory.lift_snd_assoc _ _ _).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (SSet.const_comp _ _))

/-- The ends of the cylinders are natural. -/
theorem cylinderVertex_naturality (v : Fin 2) (α : F ⟶ F') :
    cylinderVertex v F ≫ Functor.whiskerRight α (tensorRight (Δ[1] : SSet.{0})) =
      α ≫ cylinderVertex v F' := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    simp [cylinderVertex, SSet.comp_const]

/-- An end of a cylinder is a weak equivalence. -/
theorem isWeakEquivalence_cylinderVertex (v : Fin 2) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((cylinderVertex v F).app q) :=
  (isWeakEquivalence_fst_stdSimplex_one _).of_comp_right (by
    rw [cylinderVertex]
    simp only [lift_fst]
    exact isWeakEquivalence_id _)

/-- A point over an end of an edge, with constant paths. -/
abbrev overPoint (f : F ⟶ Y) {g : Δ[1] ⟶ Y.obj (op (zeroIndex 2))}
    {ε : Δ[1] ⟶ F.obj (op (zeroIndex 2))} (hε : ε ≫ f.app _ = g) (v : Fin 2) :
    𝟙_ SSet.{0} ⟶ (hoPullbackFunctor f
      (pointMapOf Y (g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm v)))).obj
        (op (zeroIndex 2)) :=
  hoPullback.lift (a := SSet.const (ε.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm v)))
    (b := 𝟙 _) (by
      rw [SSet.const_comp, Category.id_comp]
      subst hε
      exact ((congrArg (fun t ↦ SSet.const _ ≫ Y.map t) (show (toZero (zeroIndex 2)).op = 𝟙 _ from
        Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))).trans
          ((congrArg (SSet.const _ ≫ ·) (Y.map_id _)).trans (Category.comp_id _))).symm)

/-- **Prolonging paths along an edge**: the homotopy fibre over the start of an edge maps to the
one over its end, over the projection, by weak equivalences, and a point over the start of a
lifted edge goes to the component of the point over its end. -/
theorem exists_basePointMove (hF : Canon.IsInjectivelyFibrant F)
    (hY : Canon.IsInjectivelyFibrant Y) (f : F ⟶ Y) (g : Δ[1] ⟶ Y.obj (op (zeroIndex 2))) :
    ∃ κ : hoPullbackFunctor f (pointMapOf Y (g.app _ (SSet.stdSimplex.obj₀Equiv.symm 0))) ⟶
        hoPullbackFunctor f (pointMapOf Y (g.app _ (SSet.stdSimplex.obj₀Equiv.symm 1))),
      κ ≫ hoPullbackFunctor.fst _ _ = hoPullbackFunctor.fst _ _ ∧
      (∀ q, IsWeakEquivalence (κ.app q)) ∧
      ∀ {ε : Δ[1] ⟶ F.obj (op (zeroIndex 2))} (hε : ε ≫ f.app _ = g),
        SSet.π₀.mk ((overPoint f hε 0 ≫ κ.app _).app (op ⦋0⦌) PUnit.unit) =
          SSet.π₀.mk ((overPoint f hε 1).app (op ⦋0⦌) PUnit.unit) := by
  let p := fun v : Fin 2 ↦ g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm v)
  let C := hoPullbackFunctor f (pointMapOf Y (p 0))
  let B := C ⋙ tensorRight (Δ[1] : SSet.{0})
  let i := cylinderVertex 0 C
  have : ∀ q, Mono (i.app q) := fun q ↦ mono_of_mono_fac (lift_fst (𝟙 (C.obj q)) _)
  have : Mono i := NatTrans.mono_of_mono_app _
  let b : B ⟶ (𝟙_ _) ⋙ tensorRight (Δ[1] : SSet.{0}) :=
    Functor.whiskerRight (hoPullbackFunctor.snd f (pointMapOf Y (p 0))) (tensorRight Δ[1])
  let a : B ⟶ F :=
    { app := fun q ↦ fst _ _ ≫ (hoPullbackFunctor.fst f (pointMapOf Y (p 0))).app q
      naturality := fun q q' u ↦ by
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (CartesianMonoidalCategory.whiskerRight_fst (C.map u) _)).trans ?_)
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          ((hoPullbackFunctor.fst f (pointMapOf Y (p 0))).naturality u)).trans
            (Category.assoc _ _ _).symm) }
  have ha : ∀ v, cylinderVertex v C ≫ a = hoPullbackFunctor.fst f _ := fun v ↦
    NatTrans.ext (funext fun q ↦ CartesianMonoidalCategory.lift_fst_assoc _ _ _ |>.trans
      (Category.id_comp _))
  have hb : ∀ v, cylinderVertex v C ≫ b ≫ edgeMap g =
      hoPullbackFunctor.snd f _ ≫ pointMapOf Y (p v) := fun v ↦ by
    rw [← Category.assoc, cylinderVertex_naturality, Category.assoc, cylinderVertex_edgeMap]
  obtain ⟨r, hr, he⟩ := exists_paths_extension hY i
    (fun q ↦ (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_cylinderVertex 0 q))
    (hoPullbackPaths f (pointMapOf Y (p 0))) ![a ≫ f, b ≫ edgeMap g] (fun v ↦ by
      fin_cases v
      · refine Eq.trans ?_ (congrArg (· ≫ f) (ha 0)).symm |>.trans (Category.assoc _ _ _)
        exact NatTrans.ext (funext fun q ↦ (hoPullback.condition₀ _ _).symm)
      · refine Eq.trans ?_ (hb 0).symm
        exact NatTrans.ext (funext fun q ↦ (hoPullback.condition₁ _ _).symm))
  have h₀ : ∀ v, (cylinderVertex v C ≫ r) ≫ Canon.pathDiagram.eval Y 0 =
      hoPullbackFunctor.fst f _ ≫ f := fun v ↦
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (he 0)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (ha v))))
  have h₁ : ∀ v, (cylinderVertex v C ≫ r) ≫ Canon.pathDiagram.eval Y 1 =
      hoPullbackFunctor.snd f _ ≫ pointMapOf Y (p v) := fun v ↦
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (he 1)).trans (hb v))
  let κ : C ⟶ hoPullbackFunctor f (pointMapOf Y (p 1)) :=
    hoPullbackMk _ _ _ (h₀ 1) (h₁ 1)
  let W := hoPullbackFunctor f (edgeMap g)
  let G : B ⟶ W := hoPullbackMk a b r (he 0) (he 1)
  have hf : f ≫ 𝟙 Y = 𝟙 F ≫ f := by rw [Category.comp_id, Category.id_comp]
  have hg : ∀ v, pointMapOf Y (p v) ≫ 𝟙 Y = cylinderVertex v _ ≫ edgeMap g := fun v ↦ by
    rw [Category.comp_id, cylinderVertex_edgeMap]
  let ι : ∀ v, hoPullbackFunctor f (pointMapOf Y (p v)) ⟶ W := fun v ↦
    hoPullbackFunctor.map (𝟙 F) (cylinderVertex v _) (𝟙 Y) hf (hg v)
  have hkF := fun q ↦ hF.kanComplex_obj q
  have hkY := fun q ↦ hY.kanComplex_obj q
  have hι : ∀ v q, IsWeakEquivalence ((ι v).app q) := fun v q ↦ by
    have := hkF q
    have := hkY q
    exact @isWeakEquivalence_of_isPullback_cylinder_end _ _
      (hoPullback.snd (f.app q) ((edgeMap g).app q))
      (fibration_hoPullback_snd (f.app q) ((edgeMap g).app q)) v _ _ _
      (isPullback_hoPullback_map_snd_of_eq ((cylinderVertex v (𝟙_ _)).app q) (f.app q)
        ((edgeMap g).app q) (NatTrans.congr_app (hg v) q))
  have hι₁ : ∀ v, ι v ≫ hoPullbackFunctor.fst f _ = hoPullbackFunctor.fst f _ := fun v ↦
    NatTrans.ext (funext fun q ↦ (hoPullback.map_fst _ _ _ (NatTrans.congr_app hf q)
      (NatTrans.congr_app (hg v) q)).trans (Category.comp_id _))
  have hι₂ : ∀ v, ι v ≫ hoPullbackFunctor.snd f _ =
      hoPullbackFunctor.snd f _ ≫ cylinderVertex v _ := fun v ↦
    NatTrans.ext (funext fun q ↦ hoPullback.map_snd _ _ _ (NatTrans.congr_app hf q)
      (NatTrans.congr_app (hg v) q))
  have hι₃ : ∀ v, ι v ≫ hoPullbackPaths f _ = hoPullbackPaths f _ := fun v ↦
    NatTrans.ext (funext fun q ↦ (hoPullback.map_path _ _ _
      (NatTrans.congr_app hf q) (NatTrans.congr_app (hg v) q)).trans
      ((congrArg (hoPullback.path _ _ ≫ ·) ((ihom Δ[1]).map_id _)).trans (Category.comp_id _)))
  have e₀ : i ≫ G = ι 0 :=
    hoPullback_ext
      ((Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (hoPullbackMk_fst _ _ _ _ _)).trans
        ((ha 0).trans (hι₁ 0).symm)))
      ((Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (hoPullbackMk_snd _ _ _ _ _)).trans
        ((cylinderVertex_naturality 0 _).trans (hι₂ 0).symm)))
      ((Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (hoPullbackMk_path _ _ _ _ _)).trans
        (hr.trans (hι₃ 0).symm)))
  have e₁ : cylinderVertex 1 C ≫ G = κ ≫ ι 1 :=
    hoPullback_ext
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullbackMk_fst _ _ _ _ _)).trans
        ((ha 1).trans ((hoPullbackMk_fst _ _ _ _ _).symm.trans
          ((congrArg (κ ≫ ·) (hι₁ 1).symm).trans (Category.assoc _ _ _).symm)))))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullbackMk_snd _ _ _ _ _)).trans
        ((cylinderVertex_naturality 1 _).trans
          ((congrArg (· ≫ _) (hoPullbackMk_snd _ _ _ _ _).symm).trans ((Category.assoc _ _ _).trans
            ((congrArg (κ ≫ ·) (hι₂ 1).symm).trans (Category.assoc _ _ _).symm))))))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullbackMk_path _ _ _ _ _)).trans
        ((hoPullbackMk_path _ _ _ _ _).symm.trans
          ((congrArg (κ ≫ ·) (hι₃ 1).symm).trans (Category.assoc _ _ _).symm))))
  refine ⟨κ, hoPullbackMk_fst _ _ _ _ _, fun q ↦ ?_, fun {ε} hε ↦ ?_⟩
  · have hG : IsWeakEquivalence (G.app q) :=
      (isWeakEquivalence_cylinderVertex 0 q).of_comp_left
        ((congrArg IsWeakEquivalence (NatTrans.congr_app e₀ q)).mpr (hι 0 q))
    exact (hι 1 q).of_comp_right ((congrArg IsWeakEquivalence (NatTrans.congr_app e₁ q)).mp
      ((isWeakEquivalence_cylinderVertex 1 q).comp hG))
  · refine (hι 1 (op (zeroIndex 2))).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    let z := op (zeroIndex 2)
    have hd : ∀ (T : Δ[1] ⟶ W.obj z) (v w : Fin 2),
        SSet.π₀.mk (T.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm v)) =
          SSet.π₀.mk (T.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm w)) := fun T v w ↦
      congrArg (SSet.mapπ₀ T) (Subsingleton.elim
        (SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.symm v)) (SSet.π₀.mk _))
    let L : Δ[1] ⟶ W.obj z :=
      hoPullback.lift (a := ε) (b := lift (toUnit _) (𝟙 _)) (by
        subst hε
        refine Eq.trans ?_ (CartesianMonoidalCategory.lift_snd_assoc _ _ _).symm
        rw [Category.id_comp]
        exact ((congrArg (fun t ↦ _ ≫ Y.map t) (show (toZero (zeroIndex 2)).op = 𝟙 _ from
          Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))).trans
            ((congrArg (_ ≫ ·) (Y.map_id _)).trans (Category.comp_id _))).symm)
    have hL : ∀ v, SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) ≫ L =
        overPoint f hε v ≫ (ι v).app z := fun v ↦ by
      refine Eq.trans (hoPullback.comp_lift _ _) (Eq.trans ?_
        (hoPullback.lift_map _ _ _ _ (NatTrans.congr_app hf z)
          (NatTrans.congr_app (hg v) z)).symm)
      refine hoPullback.lift_congr _ ?_ ?_
      · exact (SSet.const_comp _ _).trans (Category.comp_id _).symm
      · refine Eq.trans ?_ (Category.id_comp _).symm
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · exact toUnit_unique _ _
        · simp [cylinderVertex]
    let K : Δ[1] ⟶ W.obj z :=
      lift (toUnit _ ≫ overPoint f hε 0) (𝟙 _) ≫ G.app z
    have hK : ∀ v, SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) ≫ K =
        overPoint f hε 0 ≫ (cylinderVertex v C ≫ G).app z := fun v ↦ by
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
      refine congrArg (· ≫ G.app z) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · simp only [Category.assoc, cylinderVertex, lift_fst]
        rw [← Category.assoc, toUnit_unique (_ ≫ toUnit _) (𝟙 _), Category.id_comp]
        exact (Category.comp_id _).symm
      · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_snd _ _))).trans
          ((Category.comp_id _).trans ?_)
        exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
          (SSet.comp_const _ _))).symm
    have eK := fun v ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (hK v) (op ⦋0⦌)) PUnit.unit
    have eL := fun v ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (hL v) (op ⦋0⦌)) PUnit.unit
    have k₀ := (eK 0).trans (congrArg (fun t : C ⟶ W ↦
      (overPoint f hε 0 ≫ t.app z).app (op ⦋0⦌) PUnit.unit) e₀)
    have k₁ := (eK 1).trans (congrArg (fun t : C ⟶ W ↦
      (overPoint f hε 0 ≫ t.app z).app (op ⦋0⦌) PUnit.unit) e₁)
    exact (congrArg SSet.π₀.mk k₁).symm.trans ((hd K 1 0).trans
      ((congrArg SSet.π₀.mk (k₀.trans (eL 0).symm)).trans
        ((hd L 0 1).trans (congrArg SSet.π₀.mk (eL 1)))))

/-- The value of a point at the index without steps. -/
theorem pointMapOf_zero {T : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (x : (T.obj (op (zeroIndex 2))) _⦋0⦌) :
    (pointMapOf T x).app (op (zeroIndex 2)) = SSet.const x :=
  (congrArg (fun t ↦ SSet.const x ≫ T.map t) (show (toZero (zeroIndex 2)).op = 𝟙 _ from
    Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))).trans
      ((congrArg (SSet.const x ≫ ·) (T.map_id _)).trans (Category.comp_id _))

/-- A point with constant paths lies over the start of an edge from it. -/
theorem constantPoint_overPoint {f : F ⟶ Y} {g : Δ[1] ⟶ Y.obj (op (zeroIndex 2))}
    {ε : Δ[1] ⟶ F.obj (op (zeroIndex 2))} (hε : ε ≫ f.app _ = g) (v : Fin 2)
    (h₀ : (pointMapOf Y (g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm v)) ≫ constPaths Y) ≫
        Canon.pathDiagram.eval Y 0 =
      pointMapOf F (ε.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm v)) ≫ f)
    (h₁ : (pointMapOf Y (g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm v)) ≫ constPaths Y) ≫
        Canon.pathDiagram.eval Y 1 =
      𝟙 _ ≫ pointMapOf Y (g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm v))) :
    (hoPullbackMk _ _ _ h₀ h₁).app (op (zeroIndex 2)) = overPoint f hε v := by
  subst hε
  refine hoPullback.hom_ext ?_ ?_ ?_
  · exact ((NatTrans.congr_app (hoPullbackMk_fst _ _ _ h₀ h₁) _).trans (pointMapOf_zero _)).trans
      (hoPullback.lift_fst _).symm
  · exact toUnit_unique _ _
  · refine (NatTrans.congr_app (hoPullbackMk_path _ _ _ h₀ h₁) _).trans
      (Eq.trans ?_ (hoPullback.lift_path _).symm)
    exact congrArg (fun t ↦ t ≫ (constPaths Y).app (op (zeroIndex 2)))
      ((pointMapOf_zero ((ε ≫ f.app _).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm v))).trans
        (SSet.const_comp (ε.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm v))
          (f.app (op (zeroIndex 2)))).symm)

end Move

section Hub

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- The cells of the unit among the cells with fixed steps in the first direction. -/
abbrev stepsUnit (n : SimplexCategory) : stepCells Z 0 n ⟶ stepCells Z m n :=
  (stepFamily Z n).map (SegalGamma.unitHom (m : ℕ))

/-- The pairs of numbers of steps the other way round. -/
def hubPlace : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory) :=
  Functor.pi' ![Pi.eval _ 1, Pi.eval _ 0]

/-- The index of the cells with fixed steps in the first direction, curried. -/
def hubIndex (n : SimplexCategory) (q : Fin 2 → SimplexCategory) :
    (consFunctor 2).obj (n, hubPlace.obj q) ≅ (stepPlace n).obj q :=
  Pi.isoMk fun i ↦ match i with
    | 0 => Iso.refl n
    | 1 => Iso.refl (q 1)
    | 2 => Iso.refl (q 0)

/-- The cells with fixed steps in the first direction are those of the curried target. -/
def hubIso (n : SimplexCategory) :
    stepCells Z m n ≅ hubPlace.op ⋙
      ((HigherCat.Bridge.ofGammaSpace Z).obj (m : SegalGamma)).curry.obj (op n) :=
  NatIso.ofComponents (fun q ↦ Z.mapIso (Iso.prod (Iso.refl _) (hubIndex n q.unop).op))
    fun u ↦ by
      refine (Z.map_comp _ _).symm.trans ((congrArg Z.map ?_).trans (Z.map_comp _ _))
      refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
      fin_cases i <;> rfl

/-- The cells of the unit are carried to those of the unit. -/
theorem stepsUnit_hubIso (n : SimplexCategory) :
    stepsUnit Z m n ≫ (hubIso Z m n).hom = (hubIso Z 0 n).hom ≫
      Functor.whiskerLeft hubPlace.op ((curryMap ((HigherCat.Bridge.ofGammaSpace Z).map
        (SegalGamma.unitHom (m : ℕ)))).app (op n)) :=
  NatTrans.ext (funext fun _ ↦ (Z.map_comp _ _).symm.trans ((congrArg Z.map
    (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))).trans (Z.map_comp _ _)))

/-- The cells of the unit commute with the ends. -/
theorem stepsUnit_stepEnds :
    stepsUnit Z m ⦋1⦌ ≫ stepEnds Z m =
      stepEnds Z 0 ≫ (stepsUnit Z m ⦋0⦌ ⊗ₘ stepsUnit Z m ⦋0⦌) := by
  have h : ∀ e, stepsUnit Z m ⦋1⦌ ≫ endCells Z m e = endCells Z 0 e ≫ stepsUnit Z m ⦋0⦌ :=
    fun e ↦ NatTrans.ext (funext fun q ↦ (Z.map_comp _ _).symm.trans ((congrArg Z.map
      (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm))).trans (Z.map_comp _ _)))
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [stepEnds, h]

/-- The curried cells have the ends of the target. -/
theorem stepEnds_hubIso :
    stepEnds Z m ≫ ((hubIso Z m ⦋0⦌).hom ⊗ₘ (hubIso Z m ⦋0⦌).hom) =
      (hubIso Z m ⦋1⦌).hom ≫ Functor.whiskerLeft hubPlace.op
        ((HigherCat.Bridge.ofGammaSpace Z).obj (m : SegalGamma)).ends := by
  have h : ∀ e, endCells Z m e ≫ (hubIso Z m ⦋0⦌).hom = (hubIso Z m ⦋1⦌).hom ≫
      Functor.whiskerLeft hubPlace.op (((HigherCat.Bridge.ofGammaSpace Z).obj
        (m : SegalGamma)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op) := fun e ↦
    NatTrans.ext (funext fun q ↦ by
      change _ = Z.map _ ≫ Z.map (placeMap m ((consFunctor 2).map
        ((SimplexCategory.const ⦋0⦌ ⦋1⦌ e, 𝟙 (hubPlace.obj q.unop)) :
          (⦋0⦌, hubPlace.obj q.unop) ⟶ (⦋1⦌, hubPlace.obj q.unop))))
      refine (Z.map_comp _ _).symm.trans ((congrArg Z.map ?_).trans (Z.map_comp _ _))
      exact Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl)))
  refine NatTrans.ext (funext fun q ↦ ?_)
  let X := (HigherCat.Bridge.ofGammaSpace Z).obj (m : SegalGamma)
  let k := hubPlace.op.obj q
  change lift ((endCells Z m 0).app q) ((endCells Z m 1).app q) ≫
      ((hubIso Z m ⦋0⦌).hom.app q ⊗ₘ (hubIso Z m ⦋0⦌).hom.app q) =
    (hubIso Z m ⦋1⦌).hom.app q ≫
      lift ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app k)
        ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app k)
  rw [CartesianMonoidalCategory.lift_map, CartesianMonoidalCategory.comp_lift]
  exact congrArg₂ lift (NatTrans.congr_app (h 0) q) (NatTrans.congr_app (h 1) q)

/-- The places of the hub over those of the cells. -/
def hubShift (s a : SimplexCategory) :
    (cellIndexFunctor 1 2).obj (s, a) ≅ hubPlace.obj (pairIndex a s) :=
  Pi.isoMk fun i ↦ match i with
    | 0 => Iso.refl s
    | 1 => Iso.refl a

/-- The place of a closed cell over the pair of its numbers of steps. -/
def hubCellPlace (s a : SimplexCategory) :
    loopIndex 1 ((cellIndexFunctor 1 2).obj (s, a)) ⟶ (stepPlace ⦋1⦌).obj (pairIndex a s) :=
  (consFunctor 2).map ((𝟙 ⦋1⦌, (hubShift s a).hom) :
    (⦋1⦌, (cellIndexFunctor 1 2).obj (s, a)) ⟶ (⦋1⦌, hubPlace.obj (pairIndex a s))) ≫
      (hubIndex ⦋1⦌ (pairIndex a s)).hom

/-- A diagram on pairs read through the other order, as the cells of a bisimplicial space. -/
def hubTransport (X : NUpleSimplicialSpace.{0} 2) :
    stepSpace (hubPlace.op ⋙ X) ⟶ X.cells 1 where
  app s :=
    { app := fun a ↦ X.map (hubShift s.unop a.unop).hom.op
      naturality := fun a b t ↦ by
        refine (X.map_comp _ _).symm.trans ((congrArg X.map ?_).trans (X.map_comp _ _))
        exact Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl) }
  naturality s s' t := NatTrans.ext (funext fun a ↦ by
    refine (X.map_comp _ _).symm.trans ((congrArg X.map ?_).trans (X.map_comp _ _))
    exact Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl))

/-- Reading through the other order keeps the cells. -/
theorem hubTransport_toCell {U X : NUpleSimplicialSpace.{0} (2 + 1)} (u : U ⟶ X)
    (s a : SimplexCategoryᵒᵖ) :
    ((hubTransport (relHom u)).app s).app a ≫
        relLooping.toCell 1 (n := 2) u ((cellIndexFunctor 1 2).obj (s.unop, a.unop)) =
      hoPullback.fst (X.ends.app (hubPlace.op.obj (op (pairIndex a.unop s.unop))))
          (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app
            (hubPlace.op.obj (op (pairIndex a.unop s.unop)))) ≫
        (X.curry _⦋1⦌).map (hubShift s.unop a.unop).hom.op :=
  (congrArg ((relHom u).map (hubShift s.unop a.unop).hom.op ≫ ·) (Category.id_comp _)).trans
    ((hoPullbackFunctor.fst X.ends
      ((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌))).naturality
        (hubShift s.unop a.unop).hom.op)

variable (y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌)

/-- The ends of a cell of the unit, curried. -/
def unitEnds : 𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ⟶ hubPlace.op ⋙
    (((HigherCat.Bridge.ofGammaSpace Z).obj (0 : ℕ)).curry _⦋0⦌ ⊗
      ((HigherCat.Bridge.ofGammaSpace Z).obj (0 : ℕ)).curry _⦋0⦌) :=
  pointMapOf (stepCells Z 0 ⦋1⦌) y ≫ (hubIso Z 0 ⦋1⦌).hom ≫
    Functor.whiskerLeft hubPlace.op ((HigherCat.Bridge.ofGammaSpace Z).obj (0 : ℕ)).ends

/-- The ends of a cell of the unit are curried to those of the curried cell. -/
theorem pointMapOf_hubIso {p : ((stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌).obj
      (op (zeroIndex 2))) _⦋0⦌}
    (hp : p = ((stepsUnit Z m ⦋1⦌ ≫ stepEnds Z m).app _).app (op ⦋0⦌) y) :
    pointMapOf _ p ≫ ((hubIso Z m ⦋0⦌).hom ⊗ₘ (hubIso Z m ⦋0⦌).hom) =
      unitEnds Z y ≫ Functor.whiskerLeft hubPlace.op
        ((curryMap ((HigherCat.Bridge.ofGammaSpace Z).map
            (SegalGamma.unitHom (m : ℕ)))).app (op ⦋0⦌) ⊗ₘ
          (curryMap ((HigherCat.Bridge.ofGammaSpace Z).map
            (SegalGamma.unitHom (m : ℕ)))).app (op ⦋0⦌)) := by
  rw [hp, ← pointMapOf_comp y (stepsUnit Z m ⦋1⦌ ≫ stepEnds Z m), unitEnds, Category.assoc,
    Category.assoc, Category.assoc, Category.assoc]
  refine congrArg (pointMapOf (stepCells Z 0 ⦋1⦌) y ≫ ·) (NatTrans.ext (funext fun q ↦ ?_))
  let u := (HigherCat.Bridge.ofGammaSpace Z).map (SegalGamma.unitHom (m : ℕ))
  let k := hubPlace.op.obj q
  have h₁ := NatTrans.congr_app (stepEnds_hubIso Z m) q
  have h₂ := NatTrans.congr_app (stepsUnit_hubIso Z m ⦋1⦌) q
  have h₃ := (NatTrans.congr_app (ends_comp_tensorHom u) k).symm
  exact (congrArg ((stepsUnit Z m ⦋1⦌).app q ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₂).trans ((Category.assoc _ _ _).trans
      (congrArg ((hubIso Z 0 ⦋1⦌).hom.app q ≫ ·) h₃))))

variable {Z m y} {p : ((stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌}
  (hp : p = ((stepsUnit Z m ⦋1⦌ ≫ stepEnds Z m).app _).app (op ⦋0⦌) y)

/-- The cells closed at the ends of a cell of the unit, curried. -/
def closedHubMap : hoPullbackFunctor (stepEnds Z m) (pointMapOf _ p) ⟶ hubPlace.op ⋙
    relHom ((HigherCat.Bridge.ofGammaSpace Z).map (SegalGamma.unitHom (m : ℕ))) where
  app q := hoPullback.map ((hubIso Z m ⦋1⦌).hom.app q) ((unitEnds Z y).app q)
    (((hubIso Z m ⦋0⦌).hom ⊗ₘ (hubIso Z m ⦋0⦌).hom).app q)
    (NatTrans.congr_app (stepEnds_hubIso Z m) q)
    (NatTrans.congr_app (pointMapOf_hubIso Z m y hp) q)
  naturality _ _ v := (hoPullbackFunctor.map (hubIso Z m ⦋1⦌).hom (unitEnds Z y)
    ((hubIso Z m ⦋0⦌).hom ⊗ₘ (hubIso Z m ⦋0⦌).hom) (stepEnds_hubIso Z m)
    (pointMapOf_hubIso Z m y hp)).naturality v

/-- Currying keeps the cells. -/
theorem closedHubMap_fst (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (closedHubMap hp).app q ≫ hoPullback.fst
        (((HigherCat.Bridge.ofGammaSpace Z).obj (m : SegalGamma)).ends.app (hubPlace.op.obj q))
        (((curryMap ((HigherCat.Bridge.ofGammaSpace Z).map
            (SegalGamma.unitHom (m : ℕ)))).app (op ⦋0⦌) ⊗ₘ
          (curryMap ((HigherCat.Bridge.ofGammaSpace Z).map
            (SegalGamma.unitHom (m : ℕ)))).app (op ⦋0⦌)).app (hubPlace.op.obj q)) =
      hoPullback.fst ((stepEnds Z m).app q) ((pointMapOf _ p).app q) ≫
        (hubIso Z m ⦋1⦌).hom.app q :=
  hoPullback.map_fst _ _ _ (NatTrans.congr_app (stepEnds_hubIso Z m) q)
    (NatTrans.congr_app (pointMapOf_hubIso Z m y hp) q)

/-- Currying is a weak equivalence. -/
theorem isWeakEquivalence_closedHubMap (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((closedHubMap hp).app q) := by
  let A := HigherCat.Bridge.ofGammaSpace Z
  have hk : ∀ (M : SegalGamma) K, SSet.KanComplex ((A.obj M).obj K) := fun M K ↦
    hZ'.kanComplex_obj _
  have hY := Canon.isInjectivelyFibrant_tensor (isInjectivelyFibrant_stepCells m hZ' ⦋0⦌)
    (isInjectivelyFibrant_stepCells m hZ' ⦋0⦌)
  have := (isInjectivelyFibrant_stepCells m hZ' ⦋1⦌).kanComplex_obj q
  have := hY.kanComplex_obj q
  have : SSet.KanComplex ((𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0})).obj q) :=
    isInjectivelyFibrant_tensorUnit.kanComplex_obj q
  let K := hubPlace.obj q.unop
  have : SSet.KanComplex ((hubPlace.op ⋙ (A.obj (m : SegalGamma)).curry _⦋1⦌).obj q) :=
    hk _ (op ((consFunctor 2).obj (⦋1⦌, K)))
  have k₀ : ∀ M : SegalGamma, SSet.KanComplex (((A.obj M).curry _⦋0⦌).obj (op K)) := fun M ↦
    hk M (op ((consFunctor 2).obj (⦋0⦌, K)))
  have := k₀ (m : SegalGamma)
  have := k₀ (0 : ℕ)
  have hiso : IsIso (((hubIso Z m ⦋0⦌).hom ⊗ₘ (hubIso Z m ⦋0⦌).hom).app q) :=
    inferInstanceAs (IsIso ((hubIso Z m ⦋0⦌).hom.app q ⊗ₘ (hubIso Z m ⦋0⦌).hom.app q))
  have : SSet.KanComplex ((hubPlace.op ⋙ (A.obj (m : SegalGamma)).curry _⦋0⦌ ⊗
      hubPlace.op ⋙ (A.obj (m : SegalGamma)).curry _⦋0⦌).obj q) :=
    kanComplex_tensor (((A.obj (m : SegalGamma)).curry _⦋0⦌).obj (op K))
      (((A.obj (m : SegalGamma)).curry _⦋0⦌).obj (op K))
  have : SSet.KanComplex ((hubPlace.op ⋙ ((A.obj (0 : ℕ)).curry _⦋0⦌ ⊗
      (A.obj (0 : ℕ)).curry _⦋0⦌)).obj q) :=
    kanComplex_tensor (((A.obj (0 : ℕ)).curry _⦋0⦌).obj (op K))
      (((A.obj (0 : ℕ)).curry _⦋0⦌).obj (op K))
  refine isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_of_isIso _) ?_ (@isWeakEquivalence_of_isIso _ _ _ hiso)
    (NatTrans.congr_app (stepEnds_hubIso Z m) q)
    (NatTrans.congr_app (pointMapOf_hubIso Z m y hp) q)
  have hd := (Bridge.isWeakEquivalence_iff _).2
    ((Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ).1.isWeakEquivalence_toUnit_obj_zero
      (op ((consFunctor 2).obj (⦋0⦌, K))))
  let C₀ := ((A.obj (0 : ℕ)).curry _⦋0⦌).obj (op K)
  have hP' : IsWeakEquivalence (toUnit (C₀ ⊗ C₀)) := by
    rw [toUnit_unique (toUnit _) ((toUnit C₀ ⊗ₘ toUnit C₀) ≫ (λ_ (𝟙_ SSet.{0})).hom)]
    exact ((Bridge.isWeakEquivalence_iff _).1 (hd.tensorHom hd)).comp
      (isWeakEquivalence_of_isIso _)
  have hP : IsWeakEquivalence (toUnit ((hubPlace.op ⋙ ((A.obj (0 : ℕ)).curry _⦋0⦌ ⊗
      (A.obj (0 : ℕ)).curry _⦋0⦌)).obj q)) := hP'
  exact hP.of_comp_right ((congrArg IsWeakEquivalence (toUnit_unique _ (𝟙 _))).mpr
    (isWeakEquivalence_id _))

variable (Z m)

/-- The curried point over a cell of the unit is the cell of the unit. -/
theorem overPoint_closedHubMap {g : Δ[1] ⟶ (stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌).obj _}
    {ε : Δ[1] ⟶ (stepCells Z m ⦋1⦌).obj (op (zeroIndex 2))}
    (hε : ε ≫ (stepEnds Z m).app _ = g)
    (h₁ : ε.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) =
      ((stepsUnit Z m ⦋1⦌).app _).app (op ⦋0⦌) y)
    (hg : g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) =
      ((stepsUnit Z m ⦋1⦌ ≫ stepEnds Z m).app _).app (op ⦋0⦌) y) :
    overPoint (stepEnds Z m) hε 1 ≫ (closedHubMap hg).app _ =
      (SSet.const y ≫ (hubIso Z 0 ⦋1⦌).hom.app _) ≫
        (relUnit ((HigherCat.Bridge.ofGammaSpace Z).map (SegalGamma.unitHom (m : ℕ)))).app
          (hubPlace.op.obj (op (zeroIndex 2))) := by
  let u := (HigherCat.Bridge.ofGammaSpace Z).map (SegalGamma.unitHom (m : ℕ))
  let k := hubPlace.op.obj (op (zeroIndex 2))
  have w : ((curryMap u).app (op ⦋1⦌)).app k ≫ (ends _).app k =
      ((HigherCat.Bridge.ofGammaSpace Z).obj (0 : ℕ)).ends.app k ≫
        ((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app k :=
    NatTrans.congr_app (ends_comp_tensorHom u).symm k
  change _ = _ ≫ hoPullback.lift w
  refine Eq.trans ?_ (hoPullback.comp_lift w _).symm
  refine (hoPullback.lift_map _ _ _ _ (NatTrans.congr_app (stepEnds_hubIso Z m) _)
    (NatTrans.congr_app (pointMapOf_hubIso Z m y hg) _)).trans ?_
  refine hoPullback.lift_congr _ ?_ ?_
  · rw [h₁, ← SSet.const_comp y, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (NatTrans.congr_app (stepsUnit_hubIso Z m ⦋1⦌) _)
  · refine (Category.id_comp _).trans ?_
    exact (congrArg (· ≫ _) (pointMapOf_zero y)).trans (Category.assoc _ _ _).symm

variable {Z}

/-- The cells closed at the ends of a point in the component of a cell of the unit, curried. -/
theorem exists_hubMove (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z)
    (o : ((stepCells Z m ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌)
    (y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌)
    (ho : SSet.π₀.mk o = SSet.π₀.mk (((stepsUnit Z m ⦋1⦌).app _).app (op ⦋0⦌) y)) :
    ∃ ψ : closedSteps m o ⟶ hubPlace.op ⋙
        relHom ((HigherCat.Bridge.ofGammaSpace Z).map (SegalGamma.unitHom (m : ℕ))),
      (∀ q, ψ.app q ≫ hoPullback.fst
          (((HigherCat.Bridge.ofGammaSpace Z).obj (m : SegalGamma)).ends.app (hubPlace.op.obj q))
          (((curryMap ((HigherCat.Bridge.ofGammaSpace Z).map
              (SegalGamma.unitHom (m : ℕ)))).app (op ⦋0⦌) ⊗ₘ
            (curryMap ((HigherCat.Bridge.ofGammaSpace Z).map
              (SegalGamma.unitHom (m : ℕ)))).app (op ⦋0⦌)).app (hubPlace.op.obj q)) =
        hoPullback.fst ((stepEnds Z m).app q) ((pointMapOf _ (endsPoint m o)).app q) ≫
          (hubIso Z m ⦋1⦌).hom.app q) ∧
      (∀ q, IsWeakEquivalence (ψ.app q)) ∧
      SSet.π₀.mk (((closedStepsPoint m o).app (op (zeroIndex 2)) ≫
          ψ.app (op (zeroIndex 2))).app (op ⦋0⦌) PUnit.unit) =
        SSet.π₀.mk (((relUnit ((HigherCat.Bridge.ofGammaSpace Z).map
          (SegalGamma.unitHom (m : ℕ)))).app (hubPlace.op.obj (op (zeroIndex 2)))).app (op ⦋0⦌)
            (((SSet.const y : 𝟙_ SSet.{0} ⟶ _) ≫
              (hubIso Z 0 ⦋1⦌).hom.app (op (zeroIndex 2))).app (op ⦋0⦌) PUnit.unit)) := by
  have hF := isInjectivelyFibrant_stepCells m hZ' ⦋1⦌
  have hY := Canon.isInjectivelyFibrant_tensor (isInjectivelyFibrant_stepCells m hZ' ⦋0⦌)
    (isInjectivelyFibrant_stepCells m hZ' ⦋0⦌)
  have := hF.kanComplex_obj (op (zeroIndex 2))
  obtain ⟨e⟩ := Canon.nonempty_edge_of_π₀_mk_eq ho
  let ε : Δ[1] ⟶ (stepCells Z m ⦋1⦌).obj (op (zeroIndex 2)) := SSet.yonedaEquiv.symm e.edge
  have hv : ∀ (v i : Fin 2), SimplexCategory.const ⦋0⦌ ⦋1⦌ v = SimplexCategory.δ i →
      ε.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm v) =
        SimplicialObject.δ ((stepCells Z m ⦋1⦌).obj (op (zeroIndex 2))) i e.edge := fun v i h ↦
    congrArg (fun t : ⦋0⦌ ⟶ ⦋1⦌ ↦
      ((stepCells Z m ⦋1⦌).obj (op (zeroIndex 2))).map t.op e.edge) h
  have h₀ : ε.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = o :=
    (hv 0 1 (by ext x; fin_cases x; rfl)).trans e.src_eq
  have h₁ : ε.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) =
      ((stepsUnit Z m ⦋1⦌).app _).app (op ⦋0⦌) y :=
    (hv 1 0 (by ext x; fin_cases x; rfl)).trans e.tgt_eq
  clear_value ε
  subst h₀
  let z := op (zeroIndex 2)
  have hε : ε ≫ (stepEnds Z m).app z = ε ≫ (stepEnds Z m).app z := rfl
  obtain ⟨κ, hκ, hκw, hκp⟩ := exists_basePointMove hF hY (stepEnds Z m)
    (ε ≫ (stepEnds Z m).app z)
  have hg : (ε ≫ (stepEnds Z m).app z).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) =
      ((stepsUnit Z m ⦋1⦌ ≫ stepEnds Z m).app _).app (op ⦋0⦌) y :=
    congrArg (((stepEnds Z m).app _).app (op ⦋0⦌)) h₁
  refine ⟨κ ≫ closedHubMap hg, fun q ↦ ?_, fun q ↦ ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (κ.app q ≫ ·) (closedHubMap_fst hg q)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (NatTrans.congr_app hκ q))))
  · exact (hκw q).comp (isWeakEquivalence_closedHubMap hg hZ hZ' q)
  · have key := congrArg (SSet.mapπ₀ ((closedHubMap hg).app z)) (hκp hε)
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at key
    refine (congrArg (fun t ↦ SSet.π₀.mk ((t ≫ κ.app z ≫ (closedHubMap hg).app z).app (op ⦋0⦌)
      PUnit.unit)) (constantPoint_overPoint hε 0 _ _)).trans (key.trans ?_)
    exact congrArg SSet.π₀.mk (ConcreteCategory.congr_hom
      (NatTrans.congr_app (overPoint_closedHubMap Z m hε h₁ hg) (op ⦋0⦌)) PUnit.unit)

/-- A map of a diagram on pairs to a diagram read through the other order, as a map to cells. -/
def hubReading {C : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {X : NUpleSimplicialSpace.{0} 2}
    (ψ : C ⟶ hubPlace.op ⋙ X) : stepSpace C ⟶ X.cells 1 :=
  ({ app := fun s ↦ Functor.whiskerLeft (rowLine s.unop).op ψ
     naturality := fun _ _ _ ↦ NatTrans.ext (funext fun _ ↦ ψ.naturality _) } :
    stepSpace C ⟶ stepSpace (hubPlace.op ⋙ X)) ≫ hubTransport X

/-- Reading keeps weak equivalences. -/
theorem isWeakEquivalence_hubReading {C : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    {X : NUpleSimplicialSpace.{0} 2} {ψ : C ⟶ hubPlace.op ⋙ X}
    (h : ∀ q, IsWeakEquivalence (ψ.app q)) (s a : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (((hubReading ψ).app s).app a) :=
  (h (op (pairIndex a.unop s.unop))).comp (@isWeakEquivalence_of_isIso _ _ _
    (Functor.map_isIso X (hubShift s.unop a.unop).hom.op))

/-- Reading keeps the cells. -/
theorem hubReading_toCell {C : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    {U X : NUpleSimplicialSpace.{0} (2 + 1)} {u : U ⟶ X} (ψ : C ⟶ hubPlace.op ⋙ relHom u)
    (s a : SimplexCategoryᵒᵖ) :
    ((hubReading ψ).app s).app a ≫
        relLooping.toCell 1 (n := 2) u ((cellIndexFunctor 1 2).obj (s.unop, a.unop)) =
      (ψ.app (op (pairIndex a.unop s.unop)) ≫
        hoPullback.fst (X.ends.app (hubPlace.op.obj (op (pairIndex a.unop s.unop))))
          (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app
            (hubPlace.op.obj (op (pairIndex a.unop s.unop))))) ≫
        (X.curry _⦋1⦌).map (hubShift s.unop a.unop).hom.op :=
  (Category.assoc (ψ.app _) _ _).trans ((congrArg (ψ.app _ ≫ ·) (hubTransport_toCell u s a)).trans
    (Category.assoc _ _ _).symm)

/-- The cells closed at a point in the component of a cell of the unit, in the relative cells. -/
theorem exists_hubCells (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z)
    (o : ((stepCells Z m ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌)
    (y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌)
    (ho : SSet.π₀.mk o = SSet.π₀.mk (((stepsUnit Z m ⦋1⦌).app _).app (op ⦋0⦌) y)) :
    ∃ θ : stepSpace (closedSteps m o) ⟶ (relHom ((HigherCat.Bridge.ofGammaSpace Z).map
        (SegalGamma.unitHom (m : ℕ)))).cells 1,
      (∀ (s a : SimplexCategoryᵒᵖ), (θ.app s).app a ≫
          relLooping.toCell 1 (n := 2) ((HigherCat.Bridge.ofGammaSpace Z).map
              (SegalGamma.unitHom (m : ℕ))) ((cellIndexFunctor 1 2).obj (s.unop, a.unop)) =
        (hoPullbackFunctor.fst (stepEnds Z m) (pointMapOf _ (endsPoint m o))).app
            (op (pairIndex a.unop s.unop)) ≫
          Z.map (placeMap m (hubCellPlace s.unop a.unop))) ∧
      (∀ s a, IsWeakEquivalence ((θ.app s).app a)) ∧
      ∀ w, SSet.π₀.mk (((θ.app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
          (((closedStepsPoint m o).app (op (pairIndex ⦋0⦌ ⦋0⦌))).app (op ⦋0⦌) PUnit.unit)) =
        SSet.π₀.mk (((relUnit ((HigherCat.Bridge.ofGammaSpace Z).map
          (SegalGamma.unitHom (m : ℕ)))).app
            (op ((cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌)))).app (op ⦋0⦌) w) := by
  obtain ⟨ψ, hψ, hψw, hψp⟩ := exists_hubMove m hZ hZ' o y ho
  let u := (HigherCat.Bridge.ofGammaSpace Z).map (SegalGamma.unitHom (m : ℕ))
  refine ⟨hubReading ψ, fun s a ↦ ?_, fun s a ↦ ?_, fun w ↦ ?_⟩
  · refine (hubReading_toCell ψ s a).trans ((congrArg (· ≫ _) (hψ _)).trans
      ((Category.assoc _ _ _).trans ?_))
    refine congrArg (_ ≫ ·) ((Z.map_comp _ _).symm.trans (congrArg Z.map ?_))
    exact Prod.ext (Category.id_comp _) rfl
  · exact isWeakEquivalence_hubReading hψw s a
  · have hsub : Subsingleton (SSet.π₀ ((((HigherCat.Bridge.ofGammaSpace Z).obj (0 : ℕ)).curry
        _⦋1⦌).obj (op ((cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌))))) := by
      have : Subsingleton (SSet.π₀ (𝟙_ SSet.{0})) :=
        ⟨fun a b ↦ by induction a with | _ a => induction b with | _ b => rfl⟩
      exact (((Bridge.isSymmetricMonoidalComplete_ofGammaSpace
        hZ).1.isWeakEquivalence_toUnit_obj_zero _).bijective_mapπ₀.1).subsingleton
    suffices ∀ (q : (Fin 2 → SimplexCategory)ᵒᵖ)
        (v : hubPlace.op.obj q ⟶ op ((cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌))),
        q = op (zeroIndex 2) →
        ∃ w', SSet.π₀.mk (((closedStepsPoint m o).app q ≫ ψ.app q ≫
          (relHom u).map v).app (op ⦋0⦌) PUnit.unit) =
            SSet.π₀.mk (((relUnit u).app _).app (op ⦋0⦌) w') by
      obtain ⟨w', hw⟩ := this (op (pairIndex ⦋0⦌ ⦋0⦌)) (hubShift ⦋0⦌ ⦋0⦌).hom.op
        (congrArg op (funext fun i ↦ by fin_cases i <;> rfl))
      exact hw.trans (congrArg (SSet.mapπ₀ ((relUnit u).app _))
        (Subsingleton.elim (SSet.π₀.mk w') (SSet.π₀.mk w)))
    rintro q v rfl
    refine ⟨((((HigherCat.Bridge.ofGammaSpace Z).obj (0 : ℕ)).curry _⦋1⦌).map v).app (op ⦋0⦌)
      (((SSet.const y : 𝟙_ SSet.{0} ⟶ _) ≫
        (hubIso Z 0 ⦋1⦌).hom.app _).app (op ⦋0⦌) PUnit.unit), ?_⟩
    exact (congrArg (SSet.mapπ₀ ((relHom u).map v)) hψp).trans (congrArg SSet.π₀.mk
      (ConcreteCategory.congr_hom (NatTrans.congr_app ((relUnit u).naturality v) (op ⦋0⦌))
        _).symm)

/-- **The closed cells at a point in the hub**: when a point lies in the component of a cell of
the unit, the cells closed at its ends map to the closed cells of the target over the projection
to the cells and by weak equivalences, the point to the component of the cells of the unit. -/
theorem exists_closedHub (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z)
    (o : ((stepCells Z 1 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌)
    (y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌)
    (ho : SSet.π₀.mk o = SSet.π₀.mk (((stepsUnit Z 1 ⦋1⦌).app _).app (op ⦋0⦌) y)) :
    ∃ θ : stepSpace (closedSteps 1 o) ⟶
        (closedCells 1 (n := 2) (HigherCat.Bridge.ofGammaSpace Z)).cells 1,
      (∀ (s a : SimplexCategoryᵒᵖ), (θ.app s).app a ≫
          closedCells.toCell 1 (HigherCat.Bridge.ofGammaSpace Z)
            ((cellIndexFunctor 1 2).obj (s.unop, a.unop)) =
        (hoPullbackFunctor.fst (stepEnds Z 1) (pointMapOf _ (endsPoint 1 o))).app
            (op (pairIndex a.unop s.unop)) ≫
          Z.map (placeMap 1 (hubCellPlace s.unop a.unop))) ∧
      (∀ s a, IsWeakEquivalence ((θ.app s).app a)) ∧
      ∀ w, SSet.π₀.mk (((θ.app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
          (((closedStepsPoint 1 o).app (op (pairIndex ⦋0⦌ ⦋0⦌))).app (op ⦋0⦌) PUnit.unit)) =
        SSet.π₀.mk (((relUnit ((HigherCat.Bridge.ofGammaSpace Z).map
          (SegalGamma.unitHom (1 : ℕ)))).app
            (op ((cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌)))).app (op ⦋0⦌) w) :=
  exists_hubCells 1 hZ hZ' o y ho

end Hub

end FusionFieldTheory.CosliceTwo
