import Canon.Bridge.Proofs.HigherCat.RestrictionTower.Basic
import Canon.Bridge.Proofs.HigherCat.Tower.Cocone
import Canon.Bridge.Proofs.HigherCat.Tower.Double

/-!
# Towers of restrictions out of approximating sources

Let the diagrams `T m` on the shapes of a sequence approximate the restrictions of a diagram `F`:
maps `T m ⟶ ι^* T (m + 1)` commute with maps `a m : T m ⟶ Φ^* F`, they are monomorphisms, and at
every stage the colimit of the iterated restrictions of the `T` is weakly equivalent to the
restriction of `F`. Then precomposition with the `a m` is a weak equivalence of homotopy limits
from the tower of transformations out of the restrictions of `F` to that out of the `T m`: both
are the diagonal of the double tower of transformations out of the iterated restrictions.

## Main definitions and results

* `HigherCat.Bridge.stage`, `stageSequence`, `stageCocone`: the iterated restrictions.
* `HigherCat.Bridge.sourceTower`, `toSourceTower`: the tower out of the `T m` and the map to it.
* `HigherCat.Bridge.isWeakEquivalence_toSourceTower`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits

namespace HigherCat.Bridge

variable {E : Type} [SmallCategory E] {D : ℕ → Type} [∀ m, SmallCategory (D m)]
  (Φ : ∀ m, D m ⥤ E) (ι : ∀ m, D m ⥤ D (m + 1)) (hι : ∀ m, ι m ⋙ Φ (m + 1) = Φ m)
  (F G : E ⥤ SSet.{u}) (T : ∀ m, D m ⥤ SSet.{u}) (s : ∀ m, T m ⟶ ι m ⋙ T (m + 1))
  (a : ∀ m, T m ⟶ Φ m ⋙ F)
  (w : ∀ m, s m ≫ Functor.whiskerLeft (ι m) (a (m + 1)) ≫
    eqToHom (congrArg (· ⋙ F) (hι m)) = a m)

/-- The source of the stage `m + j`, restricted to the stage `m`. -/
def stage : ℕ → ∀ m, D m ⥤ SSet.{u}
  | 0 => T
  | j + 1 => fun m => ι m ⋙ stage j (m + 1)

/-- The map from one iterated restriction to the next. -/
def stageStep : ∀ j m, stage ι T j m ⟶ stage ι T (j + 1) m
  | 0 => s
  | j + 1 => fun m => Functor.whiskerLeft (ι m) (stageStep j (m + 1))

/-- The map of an iterated restriction to the restriction of `F`. -/
def stageLeg : ∀ j m, stage ι T j m ⟶ Φ m ⋙ F
  | 0 => a
  | j + 1 => fun m => Functor.whiskerLeft (ι m) (stageLeg j (m + 1)) ≫
      eqToHom (congrArg (· ⋙ F) (hι m))

include w in
/-- The maps to the restriction of `F` commute with the maps of the sequence. -/
theorem stageStep_stageLeg : ∀ j m,
    stageStep ι T s j m ≫ stageLeg Φ ι hι F T a (j + 1) m = stageLeg Φ ι hι F T a j m
  | 0, m => w m
  | j + 1, m => by
    change Functor.whiskerLeft (ι m) (stageStep ι T s j (m + 1)) ≫
      Functor.whiskerLeft (ι m) (stageLeg Φ ι hι F T a (j + 1) (m + 1)) ≫ eqToHom _ = _
    rw [← Category.assoc, ← Functor.whiskerLeft_comp, stageStep_stageLeg j (m + 1)]
    rfl

/-- The sequence of iterated restrictions at a stage. -/
def stageSequence (m : ℕ) : ℕ ⥤ D m ⥤ SSet.{u} :=
  Functor.ofSequence (X := fun j => stage ι T j m) fun j => stageStep ι T s j m

/-- A map of the sequence of iterated restrictions. -/
theorem stageSequence_map_succ (m j : ℕ) :
    (stageSequence ι T s m).map (homOfLE (Nat.le_succ j)) = stageStep ι T s j m :=
  Functor.ofSequence_map_homOfLE_succ _ j

/-- The cocone of iterated restrictions under the restriction of `F`. -/
def stageCocone (m : ℕ) : Cocone (stageSequence ι T s m) where
  pt := Φ m ⋙ F
  ι := NatTrans.ofSequence (fun j => stageLeg Φ ι hι F T a j m) fun j => by
    simp only [stageSequence, Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
    exact (stageStep_stageLeg Φ ι hι F T s a w j m).trans (Category.comp_id _).symm

/-- Restriction from the stage `m + 1` to the stage `m` of transformations out of the sources. -/
def sourceStep (m : ℕ) :
    coherentNat (T (m + 1)) (Φ (m + 1) ⋙ G) ⟶ coherentNat (T m) (Φ m ⋙ G) :=
  coherentNat.reindex (ι m) _ _ ≫ coherentNat.precomp (s m) _ ≫
    coherentNat.postcomp _ (eqToHom (congrArg (· ⋙ G) (hι m)))

/-- The tower of coherent transformations out of the sources. -/
def sourceTower : ℕᵒᵖ ⥤ SSet.{u} :=
  Functor.ofOpSequence (X := fun m => coherentNat (T m) (Φ m ⋙ G))
    fun m => sourceStep Φ ι hι G T s m

include w in
/-- Precomposition with the approximations commutes with the transitions. -/
theorem restrictionStep_precomp_source (m : ℕ) :
    restrictionStep Φ ι hι F G m ≫ coherentNat.precomp (a m) _ =
      coherentNat.precomp (a (m + 1)) _ ≫ sourceStep Φ ι hι G T s m := by
  rw [restrictionStep, sourceStep, ← Category.assoc (coherentNat.precomp (a (m + 1)) _),
    coherentNat.precomp_reindex]
  simp only [Category.assoc]
  congr 1
  simp only [coherentNat.precomp_postcomp, ← Category.assoc, ← coherentNat.precomp_comp]
  congr 2
  rw [← w m, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Precomposition with the approximations, as a map of towers. -/
def toSourceTower : restrictionTower Φ ι hι F G ⟶ sourceTower Φ ι hι G T s :=
  NatTrans.ofOpSequence (fun m => coherentNat.precomp (a m) _) fun m => by
    rw [restrictionTower_map_succ]
    exact (restrictionStep_precomp_source Φ ι hι F G T s a w m).trans (congrArg
      (coherentNat.precomp (a (m + 1)) _ ≫ ·) (Functor.ofOpSequence_map_homOfLE_succ
        (X := fun m => coherentNat (T m) (Φ m ⋙ G)) (fun m => sourceStep Φ ι hι G T s m) m).symm)

/-- Restriction to the stage before, followed by a precomposition there. -/
theorem precomp_reindex_postcomp (m : ℕ) {A B : D (m + 1) ⥤ SSet.{u}} (f : A ⟶ B) :
    coherentNat.precomp f (Φ (m + 1) ⋙ G) ≫ coherentNat.reindex (ι m) A _ ≫
        coherentNat.postcomp _ (eqToHom (congrArg (· ⋙ G) (hι m)) : ι m ⋙ Φ (m + 1) ⋙ G ⟶ Φ m ⋙ G) =
      (coherentNat.reindex (ι m) B _ ≫
        coherentNat.postcomp _
          (eqToHom (congrArg (· ⋙ G) (hι m)) : ι m ⋙ Φ (m + 1) ⋙ G ⟶ Φ m ⋙ G)) ≫
          coherentNat.precomp (Functor.whiskerLeft (ι m) f) (Φ m ⋙ G) := by
  rw [← Category.assoc, coherentNat.precomp_reindex, Category.assoc, Category.assoc,
    coherentNat.precomp_postcomp]

/-- Restriction to the stage before, of transformations out of a restriction of `F`. -/
theorem restrictionStep_precomp_leg (m : ℕ) {A : D (m + 1) ⥤ SSet.{u}}
    (f : A ⟶ Φ (m + 1) ⋙ F) :
    restrictionStep Φ ι hι F G m ≫ coherentNat.precomp
        (Functor.whiskerLeft (ι m) f ≫ eqToHom (congrArg (· ⋙ F) (hι m))) _ =
      coherentNat.precomp f _ ≫ coherentNat.reindex (ι m) A _ ≫
        coherentNat.postcomp _
          (eqToHom (congrArg (· ⋙ G) (hι m)) : ι m ⋙ Φ (m + 1) ⋙ G ⟶ Φ m ⋙ G) := by
  rw [restrictionStep, precomp_reindex_postcomp Φ ι hι G m f]
  simp only [Category.assoc]
  congr 1
  simp only [coherentNat.precomp_postcomp, ← Category.assoc, ← coherentNat.precomp_comp]
  congr 2
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The transformations out of the iterated restrictions at a stage, as a tower. -/
def stageTower (m : ℕ) : ℕᵒᵖ ⥤ SSet.{u} :=
  (stageSequence ι T s m).op ⋙ coherentNatFunctor (Φ m ⋙ G)

/-- Restriction from the iterated restrictions at one stage to those at the stage before. -/
def stageShift (m : ℕ) :
    stageTower Φ ι G T s (m + 1) ⟶ succFunctor.op ⋙ stageTower Φ ι G T s m :=
  NatTrans.ofOpSequence (fun j => coherentNat.reindex (ι m) (stage ι T j (m + 1)) _ ≫
    coherentNat.postcomp _ (eqToHom (congrArg (· ⋙ G) (hι m)))) fun j => by
    change coherentNat.precomp ((stageSequence ι T s (m + 1)).map (homOfLE (Nat.le_succ j))) _ ≫ _ =
      _ ≫ coherentNat.precomp ((stageSequence ι T s m).map (homOfLE (Nat.le_succ (j + 1)))) _
    rw [stageSequence_map_succ, stageSequence_map_succ]
    exact precomp_reindex_postcomp Φ ι hι G m (stageStep ι T s j (m + 1))

/-- The index of the iterated restriction at the stage `m` with a given total stage. -/
def rowIndex (m : ℕ) : ℕ ⥤ ℕ :=
  (show Monotone fun n => n - m from fun _ _ h => Nat.sub_le_sub_right h m).functor

/-- The index of the next row lies below. -/
def rowIndexShift (m : ℕ) :
    (rowIndex (m + 1)).op ⋙ succFunctor.op ⟶ (rowIndex m).op where
  app n := (homOfLE (show n.unop - m ≤ n.unop - (m + 1) + 1 by omega) :
    (rowIndex m).obj n.unop ⟶ succFunctor.obj ((rowIndex (m + 1)).obj n.unop)).op
  naturality _ _ _ := Subsingleton.elim _ _

/-- The rows of the double tower. -/
def rows : ℕᵒᵖ ⥤ ℕᵒᵖ ⥤ SSet.{u} :=
  Functor.ofOpSequence (X := fun m => (rowIndex m).op ⋙ stageTower Φ ι G T s m) fun m =>
    Functor.whiskerLeft (rowIndex (m + 1)).op (stageShift Φ ι hι G T s m) ≫
      Functor.whiskerRight (rowIndexShift m) (stageTower Φ ι G T s m)

/-- The map of a row from the transformations out of the restriction of `F`. -/
def rowCone (m : ℕ) :
    (Functor.const ℕᵒᵖ).obj (coherentNat (Φ m ⋙ F) (Φ m ⋙ G)) ⟶
      (rowIndex m).op ⋙ stageTower Φ ι G T s m :=
  Functor.whiskerLeft (rowIndex m).op
    ((coherentNatFunctor (Φ m ⋙ G)).mapCone (stageCocone Φ ι hι F T s a w m).op).π

/-- The maps of the rows commute with restriction. -/
theorem rowCone_naturality (m : ℕ) (n : ℕᵒᵖ) :
    restrictionStep Φ ι hι F G m ≫ (rowCone Φ ι hι F G T s a w m).app n =
      (rowCone Φ ι hι F G T s a w (m + 1)).app n ≫
        (stageShift Φ ι hι G T s m).app ((rowIndex (m + 1)).op.obj n) ≫
          (stageTower Φ ι G T s m).map ((rowIndexShift m).app n) := by
  obtain ⟨n⟩ := n
  refine Eq.trans (congrArg (restrictionStep Φ ι hι F G m ≫ ·)
    (((coherentNatFunctor (Φ m ⋙ G)).mapCone (stageCocone Φ ι hι F T s a w m).op).w
      ((rowIndexShift m).app (op n)))).symm ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg
    (· ≫ (stageTower Φ ι G T s m).map ((rowIndexShift m).app (op n))) ?_).trans
      (Category.assoc _ _ _))
  exact restrictionStep_precomp_leg Φ ι hι F G m (stageLeg Φ ι hι F T a (n - (m + 1)) (m + 1))

/-- The maps of all the rows. -/
def rowsCone :
    restrictionTower Φ ι hι F G ⋙ Functor.const ℕᵒᵖ ⟶ rows Φ ι hι G T s :=
  NatTrans.ofOpSequence (fun m => rowCone Φ ι hι F G T s a w m) fun m => by
    refine NatTrans.ext (funext fun n => ?_)
    simp only [Functor.comp_map,
      restrictionTower_map_succ, rows, Functor.ofOpSequence_map_homOfLE_succ]
    exact rowCone_naturality Φ ι hι F G T s a w m n

/-- The double tower of transformations out of the iterated restrictions. -/
abbrev doubleTower : ℕᵒᵖ × ℕᵒᵖ ⥤ SSet.{u} :=
  Functor.uncurry.obj (rows Φ ι hι G T s)

/-- The map of double towers from the constant rows. -/
def toDoubleTower :
    CategoryTheory.Prod.fst ℕᵒᵖ ℕᵒᵖ ⋙ restrictionTower Φ ι hι F G ⟶ doubleTower Φ ι hι G T s where
  app p := (rowCone Φ ι hι F G T s a w p.1.unop).app p.2
  naturality p q f := by
    change (restrictionTower Φ ι hι F G).map f.1 ≫
        (rowCone Φ ι hι F G T s a w q.1.unop).app q.2 =
      ((rowsCone Φ ι hι F G T s a w).app p.1).app p.2 ≫
        ((rows Φ ι hι G T s).map f.1).app p.2 ≫ ((rows Φ ι hι G T s).obj q.1).map f.2
    have h := congrArg (fun t => t.app p.2) ((rowsCone Φ ι hι F G T s a w).naturality f.1)
    dsimp only [Functor.comp_map, NatTrans.comp_app] at h
    rw [← Category.assoc, ← h, Category.assoc]
    refine congrArg ((restrictionTower Φ ι hι F G).map f.1 ≫ ·) ?_
    exact ((Category.id_comp _).symm.trans
      (((rowsCone Φ ι hι F G T s a w).app q.1).naturality f.2))

/-- The diagonal of the double tower maps to the tower out of the sources. -/
def diagonalToSource :
    diagonalIndex ⋙ doubleTower Φ ι hι G T s ⟶ sourceTower Φ ι hι G T s :=
  NatTrans.ofOpSequence (fun m => eqToHom (congrArg (fun j => coherentNat (stage ι T j m) _)
      (Nat.sub_self m))) fun m => by
    have key : ∀ (j j' : ℕ) (hj : j = 0) (hj' : j' = 0) (h : j' ≤ j + 1),
        ((stageShift Φ ι hι G T s m).app (op j) ≫
          (stageTower Φ ι G T s m).map (homOfLE h).op) ≫
            eqToHom (congrArg (fun j => coherentNat (stage ι T j m) (Φ m ⋙ G)) hj') =
          eqToHom (congrArg (fun j => coherentNat (stage ι T j (m + 1)) (Φ (m + 1) ⋙ G)) hj) ≫
            sourceStep Φ ι hι G T s m := by
      rintro j j' rfl rfl h
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      change (coherentNat.reindex (ι m) (T (m + 1)) _ ≫ coherentNat.postcomp _ _) ≫
        coherentNat.precomp ((stageSequence ι T s m).map (homOfLE h)) _ = _
      refine (Category.assoc _ _ _).trans (congrArg (coherentNat.reindex (ι m) _ _ ≫ ·) ?_)
      refine Eq.trans (congrArg (coherentNat.postcomp (ι m ⋙ T (m + 1)) _ ≫
        coherentNat.precomp · (Φ m ⋙ G)) (stageSequence_map_succ ι T s m 0)) ?_
      exact coherentNat.precomp_postcomp (s m) _
    simp only [sourceTower, Functor.ofOpSequence_map_homOfLE_succ, Functor.comp_map,
      Functor.prod'_map, Functor.id_map, Functor.uncurry_obj_map, rows, NatTrans.comp_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app]
    refine Eq.trans (congrArg (· ≫ eqToHom _) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((stageTower Φ ι G T s m).map_comp _ _).symm))) ?_
    exact key _ _ (Nat.sub_self (m + 1)) (Nat.sub_self m) _

/-- Precomposition with the approximations is the diagonal of the map of double towers. -/
theorem whiskerLeft_toDoubleTower_diagonalToSource :
    Functor.whiskerLeft diagonalIndex (toDoubleTower Φ ι hι F G T s a w) ≫
        diagonalToSource Φ ι hι G T s =
      toSourceTower Φ ι hι F G T s a w := by
  refine NatTrans.ext (funext fun ⟨m⟩ => ?_)
  have key : ∀ (j : ℕ) (hj : j = 0),
      coherentNat.precomp (stageLeg Φ ι hι F T a j m) (Φ m ⋙ G) ≫
          eqToHom (congrArg (fun j => coherentNat (stage ι T j m) (Φ m ⋙ G)) hj) =
        coherentNat.precomp (a m) _ := by
    rintro j rfl
    exact Category.comp_id _
  exact key _ (Nat.sub_self m)

variable {F G} in
/-- Precomposition with approximations of the restrictions of a diagram is a weak equivalence of
homotopy limits. -/
theorem isWeakEquivalence_toSourceTower (hG : ∀ e, SSet.KanComplex (G.obj e))
    (hs : ∀ m, Mono (s m))
    (hdesc : ∀ (m : ℕ) (c : Cocone (stageSequence ι T s m)) (hc : IsColimit c) (d : D m),
      IsWeakEquivalence ((hc.desc (stageCocone Φ ι hι F T s a w m)).app d)) :
    IsWeakEquivalence (coherentNat.postcomp (𝟙_ (ℕᵒᵖ ⥤ SSet.{u}))
      (toSourceTower Φ ι hι F G T s a w)) := by
  have hV : ∀ p, SSet.KanComplex
      ((CategoryTheory.Prod.fst ℕᵒᵖ ℕᵒᵖ ⋙ restrictionTower Φ ι hι F G).obj p) :=
    fun p => kanComplex_coherentNat _ fun _ => hG _
  have hW : ∀ p, SSet.KanComplex ((doubleTower Φ ι hι G T s).obj p) :=
    fun p => kanComplex_coherentNat _ fun _ => hG _
  have hmono : ∀ j m, Mono (stageStep ι T s j m) := by
    intro j
    induction j with
    | zero => exact hs
    | succ j ih =>
      intro m
      have := ih (m + 1)
      change Mono (Functor.whiskerLeft (ι m) (stageStep ι T s j (m + 1)))
      have : ∀ d, Mono ((Functor.whiskerLeft (ι m) (stageStep ι T s j (m + 1))).app d) :=
        fun d => inferInstanceAs (Mono ((stageStep ι T s j (m + 1)).app _))
      exact NatTrans.mono_of_mono_app _
  rw [← whiskerLeft_toDoubleTower_diagonalToSource, coherentNat.postcomp_comp]
  refine IsWeakEquivalence.comp (isWeakEquivalence_postcomp_diagonal hV hW _ fun m => ?_)
    (isWeakEquivalence_postcomp _ (fun ⟨m⟩ => ?_) (fun _ => hW _)
      fun _ => kanComplex_coherentNat _ fun _ => hG _)
  · let i : (Functor.const ℕᵒᵖ).obj ((restrictionTower Φ ι hι F G).obj m) ≅
        Prod.sectR m ℕᵒᵖ ⋙ CategoryTheory.Prod.fst ℕᵒᵖ ℕᵒᵖ ⋙ restrictionTower Φ ι hι F G :=
      NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (Category.comp_id _).symm.trans
          (congrArg (𝟙 _ ≫ ·) ((restrictionTower Φ ι hι F G).map_id m)).symm
    let j : (rows Φ ι hι G T s).obj m ≅ Prod.sectR m ℕᵒᵖ ⋙ doubleTower Φ ι hι G T s :=
      NatIso.ofComponents (fun _ => Iso.refl _) fun {n n'} f => by
        change _ ≫ 𝟙 _ = 𝟙 _ ≫ ((rows Φ ι hι G T s).map (𝟙 m)).app n ≫
          ((rows Φ ι hι G T s).obj m).map f
        simp
    have e : Functor.whiskerLeft (Prod.sectR m ℕᵒᵖ) (toDoubleTower Φ ι hι F G T s a w) =
        i.inv ≫ rowCone Φ ι hι F G T s a w m.unop ≫ j.hom :=
      NatTrans.ext (funext fun n => ((Category.id_comp _).trans (Category.comp_id _)).symm)
    have hiso : ∀ {X Y : ℕᵒᵖ ⥤ SSet.{u}} (f : X ≅ Y),
        IsWeakEquivalence (coherentNat.postcomp (𝟙_ (ℕᵒᵖ ⥤ SSet.{u})) f.hom) := fun f => by
      have : IsIso (coherentNat.postcomp (𝟙_ (ℕᵒᵖ ⥤ SSet.{u})) f.hom) :=
        ⟨coherentNat.postcomp _ f.inv, by
          rw [← coherentNat.postcomp_comp, f.hom_inv_id, coherentNat.postcomp_id], by
          rw [← coherentNat.postcomp_comp, f.inv_hom_id, coherentNat.postcomp_id]⟩
      exact isWeakEquivalence_of_isIso _
    rw [e, coherentNat.postcomp_comp]
    erw [coherentNat.postcomp_comp]
    refine (hiso i.symm).comp (IsWeakEquivalence.comp ?_ (hiso j))
    refine isWeakEquivalence_postcomp_cocone (fun n => ?_) (rowIndex m.unop)
      (fun n => ⟨n + m.unop, le_of_eq (Nat.add_sub_cancel n m.unop).symm⟩)
      (fun n => show n + 1 - m.unop ≤ n - m.unop + 1 by omega) _ (hdesc _) fun _ => hG _
    rw [stageSequence, Functor.ofSequence_map_homOfLE_succ]
    exact hmono n m.unop
  · exact isWeakEquivalence_of_isIso (eqToHom (congrArg
      (fun j => coherentNat (stage ι T j m) (Φ m ⋙ G)) (Nat.sub_self m)))

end HigherCat.Bridge
