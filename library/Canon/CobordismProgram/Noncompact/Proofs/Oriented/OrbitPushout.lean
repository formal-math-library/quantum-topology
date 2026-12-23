import Canon.CobordismLow.Structured.Proofs.Local.Subdiagram
import Canon.CobordismLow.Structured.Proofs.Mapping.OrbitFunctoriality
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Orbits of pushouts of diagrams with an action

A simplicial group acts on the four diagrams of a pushout square whose maps are equivariant, and
on a simplicial set `S`.  The orbits of the diagrams paired with `S` form a pushout square again,
and a pushout of diagrams with an action carries a unique action for which the square is
equivariant.

## Main definitions

* `CobordismProgram.Oriented.pushoutModObj`: the action on a pushout.

## Main results

* `CobordismProgram.Oriented.isModHom_pushout_map`: the maps of a pushout with an action are
  equivariant.
* `CobordismProgram.Oriented.isPushout_orbits`: orbits preserve pushouts.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CobordismLow (PairOrbit.diagram PairOrbit.map PairOrbit.pairing PairOrbit.pairing_invariant
  PairOrbit.pairing_natural app_smulApp)

noncomputable section

namespace CobordismProgram.Oriented

variable {N : ℕ} {W X Y Z : CobordismLow.Local.Diagram N}
  {a : W ⟶ X} {b : W ⟶ Y} {c : X ⟶ Z} {e : Y ⟶ Z}

/-- A pushout of diagrams of simplicial sets is one of sets in each index and dimension. -/
theorem isPushout_app_app (sq : IsPushout a b c e)
    (d : CobordismLow.Local.Index N) (L : SimplexCategoryᵒᵖ) :
    IsPushout ((a.app d).app L) ((b.app d).app L) ((c.app d).app L) ((e.app d).app L) :=
  (sq.map ((evaluation _ SSet.{0}).obj d)).map ((evaluation _ Type).obj L)

/-- Every simplex of a pushout comes from one of the two corners. -/
theorem exists_of_isPushout (sq : IsPushout a b c e)
    {d : CobordismLow.Local.Index N} {L : SimplexCategoryᵒᵖ}
    (z : (Z.obj d).obj L) :
    (∃ x, (c.app d).app L x = z) ∨ ∃ y, (e.app d).app L y = z :=
  Types.eq_or_eq_of_isPushout (isPushout_app_app sq d L) z

variable (G : SSet.{0}) [GrpObj G] [∀ d, ModObj G (W.obj d)] [∀ d, ModObj G (X.obj d)]
  [∀ d, ModObj G (Y.obj d)] [∀ d, IsModHom G (a.app d)] [∀ d, IsModHom G (b.app d)]

/-- Translation by a simplex on a pushout of diagrams with an action. -/
def pushoutSmul (sq : IsPushout a b c e)
    (d : CobordismLow.Local.Index N) {L : SimplexCategoryᵒᵖ} (g : G.obj L) :
    (Z.obj d).obj L ⟶ (Z.obj d).obj L :=
  (isPushout_app_app sq d L).desc (↾fun x ↦ (c.app d).app L (smulApp G (X.obj d) g x))
    (↾fun y ↦ (e.app d).app L (smulApp G (Y.obj d) g y)) (by
      ext w
      change (c.app d).app L (smulApp G (X.obj d) g ((a.app d).app L w)) =
        (e.app d).app L (smulApp G (Y.obj d) g ((b.app d).app L w))
      rw [← app_smulApp (a.app d), ← app_smulApp (b.app d)]
      exact ConcreteCategory.congr_hom (isPushout_app_app sq d L).w _)

/-- Translation on simplices from the first corner. -/
theorem pushoutSmul_left (sq : IsPushout a b c e)
    (d : CobordismLow.Local.Index N) {L : SimplexCategoryᵒᵖ} (g : G.obj L)
    (x : (X.obj d).obj L) :
    pushoutSmul G sq d g ((c.app d).app L x) = (c.app d).app L (smulApp G (X.obj d) g x) :=
  ConcreteCategory.congr_hom ((isPushout_app_app sq d L).inl_desc _ _ _) x

/-- Translation on simplices from the second corner. -/
theorem pushoutSmul_right (sq : IsPushout a b c e)
    (d : CobordismLow.Local.Index N) {L : SimplexCategoryᵒᵖ} (g : G.obj L)
    (y : (Y.obj d).obj L) :
    pushoutSmul G sq d g ((e.app d).app L y) = (e.app d).app L (smulApp G (Y.obj d) g y) :=
  ConcreteCategory.congr_hom ((isPushout_app_app sq d L).inr_desc _ _ _) y

/-- The action on a pushout of diagrams with an action. -/
@[instance_reducible]
def pushoutModObj (sq : IsPushout a b c e)
    (d : CobordismLow.Local.Index N) : ModObj G (Z.obj d) where
  smul :=
    { app := fun L ↦ ↾fun z ↦ pushoutSmul G sq d z.1 z.2
      naturality := fun L L' f ↦ by
        ext ⟨g, z⟩
        change pushoutSmul G sq d (G.map f g) ((Z.obj d).map f z) =
          (Z.obj d).map f (pushoutSmul G sq d g z)
        rcases exists_of_isPushout sq z with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · rw [← NatTrans.naturality_apply, pushoutSmul_left, pushoutSmul_left,
            ← NatTrans.naturality_apply, map_smulApp]
        · rw [← NatTrans.naturality_apply, pushoutSmul_right, pushoutSmul_right,
            ← NatTrans.naturality_apply, map_smulApp] }
  one_smul := by
    ext L ⟨u, z⟩
    change pushoutSmul G sq d (oneApp G L) z = z
    rcases exists_of_isPushout sq z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [pushoutSmul_left, oneApp_smulApp]
    · rw [pushoutSmul_right, oneApp_smulApp]
  mul_smul := by
    ext L ⟨⟨g, h⟩, z⟩
    change pushoutSmul G sq d (mulApp G g h) z = pushoutSmul G sq d g (pushoutSmul G sq d h z)
    rcases exists_of_isPushout sq z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [pushoutSmul_left, pushoutSmul_left, pushoutSmul_left, mulApp_smulApp]
    · rw [pushoutSmul_right, pushoutSmul_right, pushoutSmul_right, mulApp_smulApp]

/-- The two maps into a pushout are equivariant for its action. -/
theorem isModHom_pushoutModObj (sq : IsPushout a b c e) (d : CobordismLow.Local.Index N) :
    letI := pushoutModObj G sq d
    IsModHom G (c.app d) ∧ IsModHom G (e.app d) := by
  let _ := pushoutModObj G sq d
  exact ⟨(isModHom_iff_smulApp G _ _ _).2 fun L g x ↦ (pushoutSmul_left G sq d g x).symm,
    (isModHom_iff_smulApp G _ _ _).2 fun L g y ↦ (pushoutSmul_right G sq d g y).symm⟩

variable [∀ (d d' : CobordismLow.Local.Index N) (f : d ⟶ d'), IsModHom G (X.map f)]
  [∀ (d d' : CobordismLow.Local.Index N) (f : d ⟶ d'), IsModHom G (Y.map f)]

/-- The maps of a pushout of diagrams with an action are equivariant. -/
theorem isModHom_pushout_map (sq : IsPushout a b c e)
    {d d' : CobordismLow.Local.Index N} (f : d ⟶ d') :
    letI := pushoutModObj G sq d
    letI := pushoutModObj G sq d'
    IsModHom G (Z.map f) := by
  let _ := pushoutModObj G sq d
  let _ := pushoutModObj G sq d'
  refine (isModHom_iff_smulApp G _ _ _).2 fun L g z ↦ ?_
  change (Z.map f).app L (pushoutSmul G sq d g z) = pushoutSmul G sq d' g ((Z.map f).app L z)
  have hc : ∀ x, (Z.map f).app L ((c.app d).app L x) = (c.app d').app L ((X.map f).app L x) :=
    fun x ↦ (ConcreteCategory.congr_hom (NatTrans.congr_app (c.naturality f) L) x).symm
  have he : ∀ y, (Z.map f).app L ((e.app d).app L y) = (e.app d').app L ((Y.map f).app L y) :=
    fun y ↦ (ConcreteCategory.congr_hom (NatTrans.congr_app (e.naturality f) L) y).symm
  rcases exists_of_isPushout sq z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · rw [pushoutSmul_left, hc, hc, pushoutSmul_left, app_smulApp (X.map f)]
  · rw [pushoutSmul_right, he, he, pushoutSmul_right, app_smulApp (Y.map f)]

variable [∀ d, ModObj G (Z.obj d)] [∀ d, IsModHom G (c.app d)] [∀ d, IsModHom G (e.app d)]
  [∀ (d d' : CobordismLow.Local.Index N) (f : d ⟶ d'), IsModHom G (W.map f)]
  [∀ (d d' : CobordismLow.Local.Index N) (f : d ⟶ d'), IsModHom G (Z.map f)]
  (S : SSet.{0}) [ModObj G S] [IsModHom G (𝟙 S)]

/-- **Orbits preserve pushouts** of diagrams with an action. -/
theorem isPushout_orbits (sq : IsPushout a b c e) :
    IsPushout (PairOrbit.map (G := G) a (𝟙 S)) (PairOrbit.map (G := G) b (𝟙 S))
      (PairOrbit.map (G := G) c (𝟙 S)) (PairOrbit.map (G := G) e (𝟙 S)) := by
  have hw : PairOrbit.map (G := G) a (𝟙 S) ≫ PairOrbit.map (G := G) c (𝟙 S) =
      PairOrbit.map (G := G) b (𝟙 S) ≫ PairOrbit.map (G := G) e (𝟙 S) := by
    ext d L z
    induction z using Quot.ind with
    | _ z =>
      obtain ⟨w, u⟩ := z
      change Quot.mk _ ((c.app d).app L ((a.app d).app L w), u) =
        Quot.mk _ ((e.app d).app L ((b.app d).app L w), u)
      exact congrArg (fun x ↦ Quot.mk _ (x, u))
        (ConcreteCategory.congr_hom (isPushout_app_app sq d L).w w)
  refine CobordismLow.Local.Sub.isPushout_of_app hw fun d L ↦ ?_
  let T := isPushout_app_app sq d L
  let lift (t : PushoutCocone (((PairOrbit.map (G := G) a (𝟙 S)).app d).app L)
      (((PairOrbit.map (G := G) b (𝟙 S)).app d).app L)) (u : S.obj L) :
      (Z.obj d).obj L ⟶ t.pt :=
    T.desc (↾fun x ↦ t.inl (Quot.mk _ (x, u))) (↾fun y ↦ t.inr (Quot.mk _ (y, u))) (by
      ext w
      exact ConcreteCategory.congr_hom t.condition (Quot.mk _ (w, u)))
  have lift_left : ∀ t u x, lift t u ((c.app d).app L x) = t.inl (Quot.mk _ (x, u)) :=
    fun t u x ↦ ConcreteCategory.congr_hom (T.inl_desc _ _ _) x
  have lift_right : ∀ t u y, lift t u ((e.app d).app L y) = t.inr (Quot.mk _ (y, u)) :=
    fun t u y ↦ ConcreteCategory.congr_hom (T.inr_desc _ _ _) y
  refine ⟨⟨NatTrans.congr_app (NatTrans.congr_app hw d) L⟩,
    ⟨PushoutCocone.IsColimit.mk _ (fun t ↦ ↾Quot.lift (fun z ↦ lift t z.2 z.1) ?_)
      (fun t ↦ ?_) (fun t ↦ ?_) fun t m hl hr ↦ ?_⟩⟩
  · rintro ⟨z, u⟩ _ ⟨g, rfl⟩
    dsimp only
    rcases exists_of_isPushout sq z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [← app_smulApp (c.app d), lift_left, lift_left]
      exact congrArg t.inl (Quot.sound ⟨g, rfl⟩)
    · rw [← app_smulApp (e.app d), lift_right, lift_right]
      exact congrArg t.inr (Quot.sound ⟨g, rfl⟩)
  · ext z
    induction z using Quot.ind with
    | _ z => exact lift_left t z.2 z.1
  · ext z
    induction z using Quot.ind with
    | _ z => exact lift_right t z.2 z.1
  · ext z
    induction z using Quot.ind with
    | _ z =>
      change m (Quot.mk _ z) = lift t z.2 z.1
      obtain ⟨z, u⟩ := z
      rcases exists_of_isPushout sq z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact (ConcreteCategory.congr_hom hl (Quot.mk _ (x, u))).trans (lift_left t u x).symm
      · exact (ConcreteCategory.congr_hom hr (Quot.mk _ (y, u))).trans (lift_right t u y).symm

end CobordismProgram.Oriented
