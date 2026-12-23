import Canon.Lemmas.CobordismLow.Equivariant.OrbitLift
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.VertexPower
import Canon.HigherCat.EquivariantHomotopy

/-!
# Actions on path spaces and on mapping path spaces

A simplicial group acting on `Y` acts on the paths in `Y` pointwise, and so on the homotopy fibre
product of two equivariant maps.

## Main definitions and results

* `CobordismLow.pathModObj`: the pointwise action on paths.
* `CobordismLow.hoPullbackModObj`: the action on a homotopy fibre product, for which the two
  projections are equivariant (`CobordismLow.isModHom_hoPullback_fst`,
  `CobordismLow.isModHom_hoPullback_snd`).
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat

namespace CobordismLow

variable (G : SSet.{u}) [GrpObj G]

/-- The pointwise action of a simplicial group on the paths in a simplicial set on which it
acts. -/
abbrev pathModObj (Y : SSet.{u}) [ModObj G Y] : ModObj G (pathSpace Y) where
  smul :=
    { app := fun n => ↾fun x =>
        { app := fun c b => ↾fun t => smulApp G Y (G.map b x.1) (x.2.app c b t)
          naturality := fun {c d} θ b => by
            ext t
            refine Eq.trans ?_ (map_smulApp G Y θ (G.map b x.1) (x.2.app c b t)).symm
            exact congrArg₂ (smulApp G Y) (Functor.map_comp_apply G b θ x.1)
              (congrArg (fun f => f t) (x.2.naturality θ b)) }
      naturality := fun n m θ => by
        ext x
        refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
        ext t
        exact congrArg (fun g => smulApp G Y g (x.2.app c (θ ≫ b) t))
          (Functor.map_comp_apply G θ b x.1).symm }
  one_smul := by
    refine NatTrans.ext (funext fun n => ?_)
    ext x
    refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
    ext t
    exact (congrArg (fun g => smulApp G Y g (x.2.app c b t)) (map_oneApp G b)).trans
      (oneApp_smulApp G Y _)
  mul_smul := by
    refine NatTrans.ext (funext fun n => ?_)
    ext x
    refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
    ext t
    have h : G.map b (mulApp G x.1.1 x.1.2) = mulApp G (G.map b x.1.1) (G.map b x.1.2) :=
      (congrArg (fun f => f (x.1.1, x.1.2)) ((MonObj.mul (X := G)).naturality b)).symm
    exact (congrArg (fun g => smulApp G Y g (x.2.app c b t)) h).trans (mulApp_smulApp G Y _ _ _)

/-- Evaluation of paths at either end is equivariant. -/
theorem isModHom_pathSpace_ev (Y : SSet.{u}) [ModObj G Y] (i : Fin 2) :
    letI := pathModObj G Y
    IsModHom G (pathSpace.ev Y i) := by
  let _ := pathModObj G Y
  refine (isModHom_iff_smulApp G _ _ _).2 fun n g γ => ?_
  exact congrArg (fun g' => smulApp G Y g' _) (Functor.map_id_apply G n g)

variable {G} {X₁ X₂ B : SSet.{u}} [ModObj G X₁] [ModObj G X₂] [ModObj G B]

/-- Simplices of a pullback with equal projections are equal. -/
theorem pullback_app_ext (p : X₁ ⟶ B) (q : X₂ ⟶ B) {n : SimplexCategory}
    {z z' : (pullback p q).obj (op n)}
    (h₁ : (pullback.fst p q).app (op n) z = (pullback.fst p q).app (op n) z')
    (h₂ : (pullback.snd p q).app (op n) z = (pullback.snd p q).app (op n) z') : z = z' := by
  refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_) <;>
    apply SSet.yonedaEquiv.injective
  · simpa [SSet.yonedaEquiv_comp] using h₁
  · simpa [SSet.yonedaEquiv_comp] using h₂

/-- The action on the pairs of simplices. -/
noncomputable def pullbackSmul (p : X₁ ⟶ B) (q : X₂ ⟶ B) [IsModHom G p] [IsModHom G q] :
    G ⊗ pullback p q ⟶ pullback p q :=
  pullback.lift (G ◁ pullback.fst p q ≫ ModObj.smul (M := G) (X := X₁))
    (G ◁ pullback.snd p q ≫ ModObj.smul (M := G) (X := X₂)) (by
      refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
      refine ((isModHom_iff_smulApp G _ _ p).1 inferInstance n x.1 _).trans (Eq.trans ?_
        ((isModHom_iff_smulApp G _ _ q).1 inferInstance n x.1 _).symm)
      exact congrArg (smulApp G B x.1)
        (congrArg (fun φ : pullback p q ⟶ B => φ.app n x.2) pullback.condition))

/-- The first entry of a translated pair. -/
theorem fst_pullbackSmul_app (p : X₁ ⟶ B) (q : X₂ ⟶ B) [IsModHom G p] [IsModHom G q]
    {n : SimplexCategoryᵒᵖ} (g : G.obj n) (z : (pullback p q).obj n) :
    (pullback.fst p q).app n ((pullbackSmul (G := G) p q).app n (g, z)) =
      smulApp G X₁ g ((pullback.fst p q).app n z) :=
  congrArg (fun φ : G ⊗ pullback p q ⟶ X₁ => φ.app n (g, z))
    (pullback.lift_fst (f := p) (g := q) _ _ _)

/-- The second entry of a translated pair. -/
theorem snd_pullbackSmul_app (p : X₁ ⟶ B) (q : X₂ ⟶ B) [IsModHom G p] [IsModHom G q]
    {n : SimplexCategoryᵒᵖ} (g : G.obj n) (z : (pullback p q).obj n) :
    (pullback.snd p q).app n ((pullbackSmul (G := G) p q).app n (g, z)) =
      smulApp G X₂ g ((pullback.snd p q).app n z) :=
  congrArg (fun φ : G ⊗ pullback p q ⟶ X₂ => φ.app n (g, z))
    (pullback.lift_snd (f := p) (g := q) _ _ _)

/-- A simplicial group acts on the pullback of two equivariant maps. -/
noncomputable abbrev pullbackModObj (p : X₁ ⟶ B) (q : X₂ ⟶ B) [IsModHom G p] [IsModHom G q] :
    ModObj G (pullback p q) where
  smul := pullbackSmul p q
  one_smul := by
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact pullback_app_ext p q
      ((fst_pullbackSmul_app p q (oneApp G n) x.2).trans (oneApp_smulApp G X₁ _))
      ((snd_pullbackSmul_app p q (oneApp G n) x.2).trans (oneApp_smulApp G X₂ _))
  mul_smul := by
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact pullback_app_ext p q
      (((fst_pullbackSmul_app p q (mulApp G x.1.1 x.1.2) x.2).trans
        (mulApp_smulApp G X₁ _ _ _)).trans
        ((fst_pullbackSmul_app p q x.1.1 _).trans
          (congrArg (smulApp G X₁ x.1.1) (fst_pullbackSmul_app p q x.1.2 x.2))).symm)
      (((snd_pullbackSmul_app p q (mulApp G x.1.1 x.1.2) x.2).trans
        (mulApp_smulApp G X₂ _ _ _)).trans
        ((snd_pullbackSmul_app p q x.1.1 _).trans
          (congrArg (smulApp G X₂ x.1.1) (snd_pullbackSmul_app p q x.1.2 x.2))).symm)

/-- The first projection of a pullback of equivariant maps is equivariant. -/
theorem isModHom_pullback_fst (p : X₁ ⟶ B) (q : X₂ ⟶ B) [IsModHom G p] [IsModHom G q] :
    letI := pullbackModObj (G := G) p q
    IsModHom G (pullback.fst p q) :=
  letI := pullbackModObj (G := G) p q
  (isModHom_iff_smulApp G _ _ _).2 fun _ g z => fst_pullbackSmul_app p q g z

/-- The pairing of two equivariant maps is equivariant for the diagonal action. -/
theorem isModHom_lift (f : B ⟶ X₁) (g : B ⟶ X₂) [IsModHom G f] [IsModHom G g] :
    letI := tensorModObj G X₁ X₂
    IsModHom G (lift f g) := by
  let _ := tensorModObj G X₁ X₂
  exact (isModHom_iff_smulApp G _ _ _).2 fun n a x => Prod.ext
    (((isModHom_iff_smulApp G _ _ f).1 inferInstance) n a x)
    (((isModHom_iff_smulApp G _ _ g).1 inferInstance) n a x)

section HoPullback

variable {X Y Z : SSet.{u}} [ModObj G X] [ModObj G Y] [ModObj G Z] (f : X ⟶ Z) (g : Y ⟶ Z)
  [IsModHom G f] [IsModHom G g]

/-- The map of the product of the sources to the square of the target is equivariant. -/
theorem isModHom_cospan :
    letI := tensorModObj G X Y
    letI := tensorModObj G Z Z
    IsModHom G (lift (fst X Y ≫ f) (snd X Y ≫ g)) :=
  letI := tensorModObj G X Y
  haveI := isModHom_fst_tensorModObj (G := G) X Y
  haveI := isModHom_snd_tensorModObj (G := G) X Y
  isModHom_lift (G := G) (fst X Y ≫ f) (snd X Y ≫ g)

/-- The map of paths to their two ends is equivariant. -/
theorem isModHom_ends :
    letI := pathModObj G Z
    letI := tensorModObj G Z Z
    IsModHom G (lift (pathSpace.ev Z 0) (pathSpace.ev Z 1)) :=
  letI := pathModObj G Z
  haveI := isModHom_pathSpace_ev G Z 0
  haveI := isModHom_pathSpace_ev G Z 1
  isModHom_lift (G := G) (pathSpace.ev Z 0) (pathSpace.ev Z 1)

/-- A simplicial group acts on the homotopy fibre product of two equivariant maps. -/
noncomputable abbrev hoPullbackModObj : ModObj G (hoPullback f g) :=
  letI := tensorModObj G X Y
  letI := tensorModObj G Z Z
  letI := pathModObj G Z
  haveI := isModHom_cospan (G := G) f g
  haveI := isModHom_ends (G := G) (Z := Z)
  pullbackModObj (G := G) (lift (fst X Y ≫ f) (snd X Y ≫ g))
    (lift (pathSpace.ev Z 0) (pathSpace.ev Z 1))

/-- The first projection of the homotopy fibre product is equivariant. -/
theorem isModHom_hoPullback_fst :
    letI := hoPullbackModObj (G := G) f g
    IsModHom G (hoPullback.fst f g) := by
  let _ := tensorModObj G X Y
  let _ := tensorModObj G Z Z
  let _ := pathModObj G Z
  have := isModHom_cospan (G := G) f g
  have := isModHom_ends (G := G) (Z := Z)
  let _ := hoPullbackModObj (G := G) f g
  have := isModHom_fst_tensorModObj (G := G) X Y
  have := isModHom_pullback_fst (G := G) (lift (fst X Y ≫ f) (snd X Y ≫ g))
    (lift (pathSpace.ev Z 0) (pathSpace.ev Z 1))
  let _ := pullbackModObj (G := G) (lift (fst X Y ≫ f) (snd X Y ≫ g))
    (lift (pathSpace.ev Z 0) (pathSpace.ev Z 1))
  exact inferInstanceAs (IsModHom G (pullback.fst (lift (fst X Y ≫ f) (snd X Y ≫ g))
    (lift (pathSpace.ev Z 0) (pathSpace.ev Z 1)) ≫ fst X Y))

/-- The second projection of the homotopy fibre product is equivariant. -/
theorem isModHom_hoPullback_snd :
    letI := hoPullbackModObj (G := G) f g
    IsModHom G (hoPullback.snd f g) := by
  let _ := tensorModObj G X Y
  let _ := tensorModObj G Z Z
  let _ := pathModObj G Z
  have := isModHom_cospan (G := G) f g
  have := isModHom_ends (G := G) (Z := Z)
  let _ := hoPullbackModObj (G := G) f g
  have := isModHom_snd_tensorModObj (G := G) X Y
  have := isModHom_pullback_fst (G := G) (lift (fst X Y ≫ f) (snd X Y ≫ g))
    (lift (pathSpace.ev Z 0) (pathSpace.ev Z 1))
  let _ := pullbackModObj (G := G) (lift (fst X Y ≫ f) (snd X Y ≫ g))
    (lift (pathSpace.ev Z 0) (pathSpace.ev Z 1))
  exact inferInstanceAs (IsModHom G (pullback.fst (lift (fst X Y ≫ f) (snd X Y ≫ g))
    (lift (pathSpace.ev Z 0) (pathSpace.ev Z 1)) ≫ snd X Y))

/-- The comparison of a strictly commuting square of equivariant maps with the homotopy fibre
product is equivariant. -/
theorem isModHom_hoPullback_lift {W : SSet.{u}} [ModObj G W] {a : W ⟶ X} {b : W ⟶ Y}
    [IsModHom G a] [IsModHom G b] (w : a ≫ f = b ≫ g) :
    letI := hoPullbackModObj (G := G) f g
    IsModHom G (hoPullback.lift w) := by
  let _ := tensorModObj G X Y
  let _ := tensorModObj G Z Z
  let _ := pathModObj G Z
  have := isModHom_cospan (G := G) f g
  have := isModHom_ends (G := G) (Z := Z)
  let _ := hoPullbackModObj (G := G) f g
  have : IsModHom G (pathSpace.const Z) := (isModHom_iff_smulApp G _ _ _).2 fun n a z =>
    Functor.HomObj.ext (funext fun c => funext fun b => by
      ext t
      exact map_smulApp G Z b a z)
  have hl := isModHom_lift (G := G) a b
  let r := lift (fst X Y ≫ f) (snd X Y ≫ g)
  let e := lift (pathSpace.ev Z 0) (pathSpace.ev Z 1)
  let _ := pullbackModObj (G := G) r e
  refine (isModHom_iff_smulApp G _ _ _).2 fun n c z => ?_
  have h₁ : hoPullback.lift w ≫ pullback.fst r e = lift a b := pullback.lift_fst _ _ _
  have h₂ : hoPullback.lift w ≫ pullback.snd r e = a ≫ f ≫ pathSpace.const Z :=
    pullback.lift_snd _ _ _
  refine pullback_app_ext r e ?_ ?_
  · refine Eq.trans ?_ (fst_pullbackSmul_app r e c _).symm
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) _).trans
      (((isModHom_iff_smulApp G _ _ _).1 hl n c z).trans ?_)
    exact congrArg (smulApp G (X ⊗ Y) c)
        (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) z).symm
  · refine Eq.trans ?_ (snd_pullbackSmul_app r e c _).symm
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) _).trans
      (((isModHom_iff_smulApp G _ _ (a ≫ f ≫ pathSpace.const Z)).1 inferInstance n c z).trans ?_)
    exact congrArg (smulApp G (pathSpace Z) c)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) z).symm

end HoPullback

end CobordismLow
