import Canon.HigherFusion.Condensation.Proofs.Presheaves.SliceChains

/-!
# The nerve of slices maps to the base

The simplices of chains of maps of slices form a map from the nerve of the enriched category of
slices at a family of objects to the base.

## Main definitions

* `HigherFusion.Condensation.sliceNerveMap`

## Main results

* `HigherFusion.Condensation.chainSimplex_map`: naturality in the later indices and the degree.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace HigherFusion.Condensation

open Canon HigherCat

variable {n : ℕ} {B : MultiSimplicialSpace.{u} (n + 1)} {ι : Type u}
  {y : ι → (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌} {k k' : (MultiSimplex n)ᵒᵖ}
  {l l' : SimplexCategoryᵒᵖ}

/-- A map of later indices, the first one being fixed. -/
def laterMap (φ : k ⟶ k') (a : ℕ) : consIndex a k' ⟶ consIndex a k :=
  indexHom (𝟙 (⦋a⦌ : SimplexCategory)) φ.unop

/-- An operator in the later directions preserves the top. -/
theorem preservesTop_laterMap (φ : k ⟶ k') (a : ℕ) : PreservesTop (laterMap φ a) :=
  rfl

/-- The operators in the later directions keep the point of a shape. -/
theorem laterMap_shapePoint (φ : k ⟶ k') (ψ : l ⟶ l') (a : ℕ) :
    (((levelShape.{u} n).map ((𝟙 k.unop, ψ.unop) : (k.unop, l'.unop) ⟶ (k.unop, l.unop))).app _).app
        l'
      ((((levelShape.{u} n).map ((φ.unop, 𝟙 l'.unop) : (k'.unop, l'.unop) ⟶ (k.unop, l'.unop))).app
        _).app l' (shapePoint a k' l')) =
      (((levelShape.{u} n).obj (k.unop, l.unop)).map (laterMap φ a).op).app l'
        ((((levelShape.{u} n).obj (k.unop, l.unop)).obj (op (consIndex a k))).map ψ
          (shapePoint a k l)) := by
  refine Prod.ext (ULift.ext _ _ (Quiver.Hom.unop_inj (funext fun j => ?_)))
    (SSet.stdSimplex.objEquiv.injective ?_)
  · induction j using Fin.cases with
    | zero => exact Subsingleton.elim (α := (⦋a⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _
    | succ j =>
      change (𝟙 (k'.unop j) ≫ φ.unop j) ≫ 𝟙 (k.unop j) = φ.unop j ≫ 𝟙 (k.unop j)
      simp
  · change (𝟙 l'.unop ≫ 𝟙 l'.unop) ≫ ψ.unop = ψ.unop ≫ 𝟙 l.unop
    simp

/-- The value of a moved morphism of slices at a moved simplex. -/
theorem applyHom_levelMap (φ : k ⟶ k') (ψ : l ⟶ l')
    {i j : LevelCat (FamilyOver (slices y)) k l} (f : i ⟶ j) {a : ℕ}
    (x : ((slice B (y i)).obj (op (consIndex a k))).obj l) :
    applyHom ((LevelCat.map φ ψ).map f)
        (((slice B (y i)).map (laterMap φ a).op).app l'
          (((slice B (y i)).obj (op (consIndex a k))).map ψ x)) =
      ((slice B (y j)).map (laterMap φ a).op).app l'
        (((slice B (y j)).obj (op (consIndex a k))).map ψ (applyHom f x)) := by
  let p : ((slice B (y i) ⊗ (levelShape n).obj (k.unop, l.unop)).obj (op (consIndex a k))).obj l :=
    (x, shapePoint a k l)
  refine Eq.trans (congrArg
    (fun e : (((levelShape.{u} n).obj (k.unop, l.unop)).obj (op (consIndex a k'))).obj l' =>
      ((underlyingMap f).app _).app l'
        ((((slice B (y i)).map (laterMap φ a).op).app l'
          (((slice B (y i)).obj (op (consIndex a k))).map ψ x), e) :
          ((slice B (y i)).obj (op (consIndex a k'))).obj l' ×
            (((levelShape.{u} n).obj (k.unop, l.unop)).obj (op (consIndex a k'))).obj l'))
    (laterMap_shapePoint φ ψ a)) ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((underlyingMap f).naturality (laterMap φ a).op) l')
      (((slice B (y i) ⊗ (levelShape n).obj (k.unop, l.unop)).obj
        (op (consIndex a k))).map ψ p)).trans ?_
  exact congrArg (((slice B (y j)).map (laterMap φ a).op).app l')
    (NatTrans.naturality_apply ((underlyingMap f).app (op (consIndex a k))) ψ p)

/-- The simplex of a chain is natural in the later indices and the degree. -/
theorem chainSimplex_map (φ : k ⟶ k') (ψ : l ⟶ l') : ∀ (a : ℕ)
    (s : ComposableArrows (LevelCat (FamilyOver (slices y)) k l) a),
    (chainSimplex B k' l' a (s ⋙ LevelCat.map φ ψ)).1 =
      act B (laterMap φ a) ((B.obj (op (consIndex a k))).map ψ (chainSimplex B k l a s).1) := by
  intro a
  induction a with
  | zero =>
    intro s
    exact ((congrArg (act B (laterMap φ 0)) (degenerateAt_simplexMap B _ _ ψ)).trans
      (degenerateAt_map B _ (laterMap φ 0).op l')).symm
  | succ a ih =>
    intro s
    let s' := s.whiskerLeft (inclFront (Nat.le_succ a)).toOrderHom.monotone.functor
    let f := s.map (homOfLE (Fin.le_last ((inclFront (Nat.le_succ a)).toOrderHom (Fin.last a))))
    let σ := chainSimplex B k l a s'
    have hx : extend (chainSimplex B k' l' a (s' ⋙ LevelCat.map φ ψ)).1
        (chainSimplex B k' l' a (s' ⋙ LevelCat.map φ ψ)).2 =
        ((slice B _).map (laterMap φ a).op).app l'
          (((slice B _).obj (op (consIndex a k))).map ψ (extend σ.1 σ.2)) :=
      ((extend_congr (ih s') _).trans
        (extend_act _ (σ.2.simplexMap ψ) (preservesTop_laterMap φ a))).trans
        (congrArg _ (extend_simplexMap σ.1 σ.2 ψ))
    change act B (consShift a k') (applyHom ((LevelCat.map φ ψ).map f)
      (extend (chainSimplex B k' l' a (s' ⋙ LevelCat.map φ ψ)).1
        (chainSimplex B k' l' a (s' ⋙ LevelCat.map φ ψ)).2)).1 = _
    refine (congrArg (fun t => act B (consShift a k')
      (applyHom ((LevelCat.map φ ψ).map f) t).1) hx).trans ?_
    refine (congrArg (fun t => act B (consShift a k') t)
      (congrArg Subtype.val (applyHom_levelMap φ ψ f (extend σ.1 σ.2)))).trans ?_
    let w := (applyHom f (extend σ.1 σ.2)).1
    change act B (consShift a k') (act B (shiftFirst.map (laterMap φ a))
        ((B.obj (op (shiftFirst.obj (consIndex a k)))).map ψ w)) =
      act B (laterMap φ (a + 1))
        ((B.obj (op (consIndex (a + 1) k))).map ψ (act B (consShift a k) w))
    rw [← act_simplexMap, act_comp, act_comp]
    refine congrArg (fun t => act B t _) (funext fun j => ?_)
    induction j using Fin.cases with
    | zero =>
      change 𝟙 (⦋a + 1⦌ : SimplexCategory) ≫ shiftTop.map (𝟙 (⦋a⦌ : SimplexCategory)) =
        𝟙 (⦋a + 1⦌ : SimplexCategory) ≫ 𝟙 _
      rw [shiftTop.map_id]
      rfl
    | succ j =>
      change 𝟙 (k'.unop j) ≫ φ.unop j = φ.unop j ≫ 𝟙 (k.unop j)
      simp

/-- The later entries of a multi-index. -/
abbrev laterIndex (K : (MultiSimplex (n + 1))ᵒᵖ) : (MultiSimplex n)ᵒᵖ :=
  op fun j => K.unop j.succ

/-- The relabelling of a multi-index by its first entry and its later ones. -/
def relabelIndex (K : (MultiSimplex (n + 1))ᵒᵖ) :
    K.unop ⟶ consIndex (K.unop 0).len (laterIndex K) :=
  indexHom (𝟙 (K.unop 0)) fun j => 𝟙 (K.unop j.succ)

variable (B y) in
/-- **The map from the nerve of slices to the base.** -/
def sliceNerveMap : enrichedNerve (n := n) (FamilyOver (slices (B := B) y)) ⟶ B where
  app K :=
    { app := fun l => ↾fun s =>
        act B (relabelIndex K) (chainSimplex B (laterIndex K) l (K.unop 0).len s).1
      naturality := fun l l' ψ => ConcreteCategory.hom_ext _ _ fun s => by
        refine Eq.trans (congrArg (act B (relabelIndex K)) (chainSimplex_map (𝟙 _) ψ _ s)) ?_
        refine (act_comp B _ _ _).trans (Eq.trans ?_ (act_simplexMap B (relabelIndex K) ψ _))
        refine congrArg (fun t => act B t _) (funext fun j => ?_)
        induction j using Fin.cases with
        | zero => exact Category.comp_id (𝟙 (K.unop 0))
        | succ j => exact Category.comp_id (𝟙 (K.unop j.succ)) }
  naturality K K' Φ := SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun s => by
    let φ : laterIndex K ⟶ laterIndex K' :=
      Quiver.Hom.op fun j => Φ.unop j.succ
    let θ : (⦋(K'.unop 0).len⦌ : SimplexCategory) ⟶ ⦋(K.unop 0).len⦌ := Φ.unop 0
    refine Eq.trans (congrArg (act B (relabelIndex K')) ((chainSimplex_map φ (𝟙 l) _
      (s.whiskerLeft θ.toOrderHom.monotone.functor)).trans (congrArg (act B (laterMap φ _))
        ((ConcreteCategory.congr_hom ((B.obj _).map_id l) _).trans
          (chainSimplex_restrict _ s θ))))) ?_
    refine Eq.trans ((act_comp B _ _ _).trans (act_comp B _ _ _)) ?_
    refine Eq.trans ?_ (act_comp B (relabelIndex K) Φ.unop _).symm
    refine congrArg (fun t => act B t _) (funext fun j => ?_)
    induction j using Fin.cases with
    | zero =>
      change (𝟙 (K'.unop 0) ≫ 𝟙 (K'.unop 0)) ≫ Φ.unop 0 = Φ.unop 0 ≫ 𝟙 (K.unop 0)
      simp
    | succ j =>
      change (𝟙 (K'.unop j.succ) ≫ Φ.unop j.succ) ≫ 𝟙 (K.unop j.succ) =
        Φ.unop j.succ ≫ 𝟙 (K.unop j.succ)
      simp

end HigherFusion.Condensation
