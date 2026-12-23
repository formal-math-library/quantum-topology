/-
The cells of the loop round a puncture, read as an equation of elements.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Elements
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.AttachReading
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.LoopLift
import Canon.FactorizationHomology.PunctureLoop
import Canon.Lemmas.FactorizationHomology.PunctureTurn

/-!
# The cells of the loop round a puncture, read

A homotopy is a loop at a morphism, and the morphism carried along the loop is itself followed by
the value of the loop. For the turn round a puncture this reads the monodromy in the functor on
all families read from a map on surfaces; as the turn is homotopic to the loop of the nearer of two
attached discs, that loop is read as the monodromy too.

## Main definitions

* `DiskFunctor.Elements.along`, `alongThree`: an object carried by a morphism, or by three, as
  a morphism of elements.

## Main results

* `FactorizationHomology.Bridge.exists_move_edge`: the equation for one morphism.
* `FactorizationHomology.Bridge.exists_move_punctureLoop`: the monodromy.
-/

universe w v u vC uC

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Simplicial Opposite

noncomputable section

namespace FactorizationHomology.Bridge

namespace DiskFunctor.Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P}

/-- An object carried by a morphism, as a morphism of elements. -/
abbrev along {X Y : {D : C // P D}} (f : X.1 ⟶ Y.1) (x : F.obj X) :
    (⟨X, x⟩ : F.Elements) ⟶ ⟨Y, (F.app f).obj x⟩ :=
  ⟨f, 𝟙 _⟩

/-- An object carried by three morphisms one after the other. -/
def alongThree {X Y Z T : {D : C // P D}} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) (l : Z.1 ⟶ T.1)
    (x : F.obj X) :
    (⟨X, x⟩ : F.Elements) ⟶ ⟨T, (F.app l).obj ((F.app g).obj ((F.app f).obj x))⟩ :=
  ⟨f ≫ g ≫ l, (F.mapComp f (g ≫ l) _ rfl).hom.app x ≫
    (F.mapComp g l _ rfl).hom.app ((F.app f).obj x)⟩

/-- It is the composite of the three. -/
theorem alongThree_eq {X Y Z T : {D : C // P D}} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1)
    (l : Z.1 ⟶ T.1) (x : F.obj X) :
    alongThree f g l x = along f x ≫ along g ((F.app f).obj x) ≫
      along l ((F.app g).obj ((F.app f).obj x)) := by
  refine congrArg (Hom.mk (X := ⟨X, x⟩)
    (Y := ⟨T, (F.app l).obj ((F.app g).obj ((F.app f).obj x))⟩) (f ≫ g ≫ l)) ?_
  change _ = _ ≫ (F.app (g ≫ l)).map (𝟙 _) ≫ _ ≫ (F.app l).map (𝟙 _) ≫ 𝟙 _
  simp only [CategoryTheory.Functor.map_id, Category.comp_id]
  exact congrArg (_ ≫ ·) (Category.id_comp _).symm

/-- Three morphisms carried along a loop of the last are followed by what the last is. -/
theorem move_alongThree {X Y Z T : {D : C // P D}} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1)
    (l : Z.1 ⟶ T.1) (x : F.obj X) {γ : Path l l} {δ : Path (f ≫ g ≫ l) (f ≫ g ≫ l)}
    {φ : (F.app l).obj ((F.app g).obj ((F.app f).obj x)) ⟶
      (F.app l).obj ((F.app g).obj ((F.app f).obj x))}
    (hγ : move (along l ((F.app g).obj ((F.app f).obj x))) (g := l) γ.symm =
      along l ((F.app g).obj ((F.app f).obj x)) ≫ lift φ)
    (hδ : (pathPrecomp hC f (pathPrecomp hC g γ (h := g ≫ l) (h' := g ≫ l) rfl rfl)
      (h := f ≫ g ≫ l) (h' := f ≫ g ≫ l) rfl rfl).Homotopic δ) :
    move (alongThree f g l x) (g := f ≫ g ≫ l) δ.symm = alongThree f g l x ≫ lift φ := by
  have key : ∀ (m m' : (⟨X, x⟩ : F.Elements) ⟶
        ⟨T, (F.app l).obj ((F.app g).obj ((F.app f).obj x))⟩), m = m' →
      ∀ (hm : Hom.base (X := ⟨X, x⟩) (Y := ⟨T, _⟩) m = f ≫ g ≫ l)
        (hm' : Hom.base (X := ⟨X, x⟩) (Y := ⟨T, _⟩) m' = f ≫ g ≫ l),
      move m (δ.symm.cast hm rfl) = move m' (δ.symm.cast hm' rfl) := by
    rintro m _ rfl _ _
    rfl
  refine (key _ _ (alongThree_eq f g l x) rfl rfl).trans ?_
  rw [alongThree_eq, Category.assoc, Category.assoc, ← hγ, comp_move, comp_move]
  exact move_congr _ hδ.symm₂.symm

end DiskFunctor.Elements

open PrTensor PrTensor.PrOp.Fam DiskFunctor DiskFunctor.Elements

section Read

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {C' : Type (w + 2)} [Category.{w + 1} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {P : NervePart U hC C'} {k : Type w} [CommRing k] (D : CellMap k (P.sub : SSet.{w + 2}))

/-- A morphism carried along a loop, read from the homotopy that presents it. -/
theorem exists_move_edge {Z W : {X : C' // P.mem X}} (g₂ : Z.1 ⟶ W.1) (γ : Path g₂ g₂)
    {Z₀ W₀ : PrOp.Fam.{w} k} {g₂₀ : Z₀ ⟶ W₀} {p : g₂₀ ⟶ g₂₀}
    (hH : D.tri (partTriangle g₂ (𝟙 W.1) (γ.cast rfl (Category.comp_id _))) =
      ⟨Z₀, W₀, W₀, g₂₀, 𝟙 W₀, g₂₀, p⟩) :
    ∃ ℓ : readHom D g₂ ⟶ readHom D g₂,
      (⟨_, _, readHom D g₂⟩ : Arr k) = ⟨Z₀, W₀, g₂₀⟩ ∧
      (∀ (hZ : readObj D Z = Z₀) (hW : readObj D W = W₀)
          (hh : (⟨_, _, readHom D g₂⟩ : Arr k) = ⟨Z₀, W₀, g₂₀⟩) (z₀ : Z₀.total),
        cellApp ℓ ((totalCast hZ.symm).obj z₀) ≫ (castBack hh hZ hW).hom.app z₀ =
          (castBack hh hZ hW).hom.app z₀ ≫ (totalCast hW.symm).map (cellApp p z₀)) ∧
      ∀ y : (readFunctor D).obj Z,
        move (along g₂ y) (g := g₂) γ.symm = along g₂ y ≫
          lift (X := W) (u := (app (readFunctor D) g₂).obj y)
            (v := (app (readFunctor D) g₂).obj y) (cellApp ℓ y) := by
  obtain ⟨eZ, eW, -, hg, -, -, hp'⟩ := Tri.mk.inj hH
  subst eZ eW
  obtain rfl := eq_of_heq hg
  have hγ : readPath D γ = p := by
    refine eq_of_heq (HEq.trans ?_ hp')
    change HEq _ (readCell D _ _ _)
    rw [readCell_eq D (Category.comp_id _) _ γ (Path.Homotopic.refl _), readComp_id_right]
    exact (heq_comp_eqToHom_iff _ _ _).2 HEq.rfl
  refine ⟨p, rfl, fun hZ hW hh z₀ => ?_, fun y => ?_⟩
  · change cellApp p z₀ ≫ 𝟙 _ = 𝟙 _ ≫ cellApp p z₀
    rw [Category.comp_id, Category.id_comp]
  refine Eq.trans ?_ (comp_lift (along g₂ y) _).symm
  refine congrArg (Hom.mk (X := ⟨Z, y⟩) (Y := ⟨W, (app (readFunctor D) g₂).obj y⟩) g₂) ?_
  have hγ' : readPath D γ.symm.symm = p := (congrArg (readPath D) (Path.symm_symm γ)).trans hγ
  exact (congrArg (fun q => cellApp q y ≫ _) hγ').trans
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- Three morphisms carried along a loop of the last, with the cell whiskered by the first two. -/
theorem move_alongThree_whiskerLeft {X Y Z W : {X : C' // P.mem X}} (f : X.1 ⟶ Y.1)
    (g : Y.1 ⟶ Z.1) (g₂ : Z.1 ⟶ W.1) {γ : Path g₂ g₂} {δ : Path (f ≫ g ≫ g₂) (f ≫ g ≫ g₂)}
    (ℓ : readHom D g₂ ⟶ readHom D g₂)
    (hγ : ∀ y : (readFunctor D).obj Z, move (along g₂ y) (g := g₂) γ.symm = along g₂ y ≫
      lift (X := W) (u := (app (readFunctor D) g₂).obj y)
        (v := (app (readFunctor D) g₂).obj y) (cellApp ℓ y))
    (hδ : (pathPrecomp P.continuous_comp f (pathPrecomp P.continuous_comp g γ
      (h := g ≫ g₂) (h' := g ≫ g₂) rfl rfl) (h := f ≫ g ≫ g₂) (h' := f ≫ g ≫ g₂) rfl rfl).Homotopic δ)
    (x : (readFunctor D).obj X) :
    move (alongThree f g g₂ x) (g := f ≫ g ≫ g₂) δ.symm = alongThree f g g₂ x ≫
      lift (X := W) (u := (app (readFunctor D) g₂).obj ((app (readFunctor D) g).obj
          ((app (readFunctor D) f).obj x)))
        (v := (app (readFunctor D) g₂).obj ((app (readFunctor D) g).obj
          ((app (readFunctor D) f).obj x)))
        (cellApp (whiskerLeft (readHom D f) (whiskerLeft (readHom D g) ℓ)) x) := by
  have hw : cellApp (whiskerLeft (readHom D f) (whiskerLeft (readHom D g) ℓ)) x =
      cellApp ℓ ((app (readFunctor D) g).obj ((app (readFunctor D) f).obj x)) :=
    (cellApp_whiskerLeft _ _ _).trans (cellApp_whiskerLeft _ _ _)
  exact (move_alongThree f g g₂ x (hγ _) hδ).trans
    (congrArg (fun z => alongThree f g g₂ x ≫ lift (X := W)
      (u := (app (readFunctor D) g₂).obj ((app (readFunctor D) g).obj
          ((app (readFunctor D) f).obj x)))
      (v := (app (readFunctor D) g₂).obj ((app (readFunctor D) g).obj
          ((app (readFunctor D) f).obj x))) z) hw.symm)

end Read

open Mfld2Op Disk2Op MonoidalCategory

variable {k : Type w} [CommRing k] {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}

/-- A triangle of families of surfaces with a known value, read. -/
theorem tri_familiesData {X Y Z : {X // IsFamily.{w} X}} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1)
    {e : X.1 ⟶ Z.1} (γ : Path e (f ≫ g)) {A B C : PrOp.Fam.{w} k} {f' : A ⟶ B} {g' : B ⟶ C}
    {e' : A ⟶ C} {a : e' ⟶ f' ≫ g'}
    (h : 𝔽.app (op ⦋2⦌) (OperadicNerve.triangle f g γ) = PrOp.triangle f' g' a) :
    (familiesData 𝔽).tri (partTriangle (P := fullPart IsFamily.{w}) f g γ) =
      ⟨A, B, C, f', g', e', a⟩ := by
  refine CellMap.tri_eq_of_app_triangle _ _ f' g' a (Eq.trans ?_ h)
  exact congrArg (fun z => 𝔽.app (op ⦋2⦌) z)
    (congrArg (OperadicNerve.triangle f g) (Path.ext (funext fun _ => rfl)))

variable (𝔽) in
/-- The readings of the attaching of two discs, composed. -/
abbrev attachedTwiceHom {S' : Surface.{w + 1} false} (c : Surface.plane.{w + 1} false ⟶ S')
    (hc : Surface.IsProperAtEnd c) :
    readObj (familiesData 𝔽) ⟨twoPlanes, trivial⟩ ⟶
      readObj (familiesData 𝔽) ⟨single S', trivial⟩ :=
  readHom (familiesData 𝔽) (X := ⟨twoPlanes, trivial⟩) (Y := ⟨withTwoDisks S', trivial⟩)
      (discsHom S') ≫
    readHom (familiesData 𝔽) (X := ⟨withTwoDisks S', trivial⟩) (Y := ⟨withDisk S', trivial⟩)
        (attachLeftHom c hc) ≫
      readHom (familiesData 𝔽) (X := ⟨withDisk S', trivial⟩) (Y := ⟨single S', trivial⟩)
        (attachHom c hc)

variable (𝔽) in
/-- Two labelled discs attached one after the other, as a morphism of elements. -/
abbrev attachedTwice {S' : Surface.{w + 1} false} (c : Surface.plane.{w + 1} false ⟶ S')
    (hc : Surface.IsProperAtEnd c) (x : (familiesReading 𝔽).obj ⟨twoPlanes, trivial⟩) :
    (⟨⟨twoPlanes, trivial⟩, x⟩ : (familiesReading 𝔽).Elements) ⟶
      ⟨⟨single S', trivial⟩, (Hom.functor (attachedTwiceHom 𝔽 c hc)).obj x⟩ :=
  alongThree (X := ⟨twoPlanes, trivial⟩) (Y := ⟨withTwoDisks S', trivial⟩)
    (Z := ⟨withDisk S', trivial⟩) (T := ⟨single S', trivial⟩) (discsHom S') (attachLeftHom c hc)
    (attachHom c hc) x

variable {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  {c : Surface.plane.{w + 1} false ⟶ S'} {A M : CategoryTheory.Pr.{w, w, w + 1} k}
  [MonoidalCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
  {Γ : ∀ (m : M.carrier) (a : A.carrier),
    MonoidalRightAction.actionObj m a ≅ MonoidalRightAction.actionObj m a}

/-- The monodromy round a puncture, read in the functor on all families: the attaching of a disc
carries a cell that is the monodromy, and two discs attached one after the other, carried along
the lift of the loop of the nearer one, are followed by this cell. -/
theorem exists_move_punctureLoop [BraidedCategory A.carrier]
    (h : IsPunctureMonodromyOf 𝔽 e j c A M Γ) :
    ∃ (hc : Surface.IsProperAtEnd c)
      (ℓ : Path (discsHom S' ≫ attachLeftHom c hc ≫ attachHom c hc)
        (discsHom S' ≫ attachLeftHom c hc ≫ attachHom c hc))
      (hM : IsCocontinuousMultilinear k
        (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))
      (hΓ : ∀ {m m' : M.carrier} {a a' : A.carrier} (f : m ⟶ m') (g : a ⟶ a'),
        MonoidalRightAction.actionHom f g ≫ (Γ m' a').hom =
          (Γ m a).hom ≫ MonoidalRightAction.actionHom f g)
      (l : readHom (familiesData 𝔽) (X := ⟨withDisk S', trivial⟩) (Y := ⟨single S', trivial⟩)
          (attachHom c hc) ⟶
        readHom (familiesData 𝔽) (X := ⟨withDisk S', trivial⟩) (Y := ⟨single S', trivial⟩)
          (attachHom c hc)),
      (∀ t, ℓ t ≫ singleHom j = twoNearLoop e t) ∧
      (⟨_, _, familiesReadHom 𝔽 (attachHom c hc)⟩ : Arr k) = ⟨_, _, actionHom A M hM⟩ ∧
      (∀ (hZ : familiesReadObj 𝔽 (withDisk S') = pair M A)
          (hW : familiesReadObj 𝔽 (single S') = PrOp.Fam.single M)
          (hh : (⟨_, _, familiesReadHom 𝔽 (attachHom c hc)⟩ : Arr k) =
            ⟨_, _, actionHom A M hM⟩)
          (z₀ : (pair M A).total),
        cellApp l ((totalCast hZ.symm).obj z₀) ≫ (castBack hh hZ hW).hom.app z₀ =
          (castBack hh hZ hW).hom.app z₀ ≫
            (totalCast hW.symm).map (cellApp (actionAutomorphism A M hM Γ hΓ) z₀)) ∧
      ∀ x : (familiesReading 𝔽).obj ⟨twoPlanes, trivial⟩,
        move (attachedTwice 𝔽 c hc x) (g := discsHom S' ≫ attachLeftHom c hc ≫ attachHom c hc)
            ℓ.symm =
          attachedTwice 𝔽 c hc x ≫ lift (X := ⟨single S', trivial⟩)
            (cellApp (whiskerLeft (familiesReadHom 𝔽 (discsHom S'))
              (whiskerLeft (familiesReadHom 𝔽 (attachLeftHom c hc)) l)) x) := by
  obtain ⟨-, hbe, _, ⟨hc, γ, hγ, rfl⟩, hM, hΓ, hH⟩ := h
  obtain ⟨ℓ, hℓ⟩ := Puncture.exists_loopPath hbe hc
  obtain ⟨l, h₂, hl₀, hl⟩ := exists_move_edge (familiesData 𝔽) (Z := ⟨withDisk S', trivial⟩)
    (W := ⟨single S', trivial⟩) (attachHom c hc) γ (tri_familiesData _ _ _ hH)
  refine ⟨hc, ℓ, hM, hΓ, l, hℓ, h₂, hl₀, fun x => ?_⟩
  exact move_alongThree_whiskerLeft (familiesData 𝔽) (X := ⟨twoPlanes, trivial⟩)
    (Y := ⟨withTwoDisks S', trivial⟩) (Z := ⟨withDisk S', trivial⟩) (W := ⟨single S', trivial⟩)
    (discsHom S') (attachLeftHom c hc) (attachHom c hc) (γ := γ) (δ := ℓ) l hl
    ((congrArg (Path.Homotopic · ℓ) (Path.ext (funext fun _ => rfl))).mp
      (homotopic_isPunctureTurn_twoNearLoop hbe hγ ℓ hℓ)) x

end FactorizationHomology.Bridge

end
