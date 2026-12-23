import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.HigherFusion.Condensation.Proofs.Calculus.Products

/-!
# Degenerate composition witnesses as maps of spaces of arrows

The two degeneracies of an arrow give maps from a space of arrows to spaces of composition
witnesses. Each is a section of two of the edges, and its third edge factors through the space of
objects with a path to the source, or to the target, which is levelwise contractible.

## Main definitions

* `HigherFusion.Condensation.nearObj X p`: the objects with a path to `p`.
* `HigherFusion.Condensation.degenerateLeft`, `HigherFusion.Condensation.degenerateRight`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)}

/-- A map of levelwise homotopy fibre products induced by identities is the identity. -/
theorem hoPullbackFunctor_map_eq_id {J : Type*} [Category J] {F G H : J ⥤ SSet.{u}} {f : F ⟶ H}
    {g : G ⟶ H} {a : F ⟶ F} {b : G ⟶ G} {c : H ⟶ H} (h₁ : f ≫ c = a ≫ f) (h₂ : g ≫ c = b ≫ g)
    (ha : a = 𝟙 F) (hb : b = 𝟙 G) (hc : c = 𝟙 H) :
    hoPullbackFunctor.map a b c h₁ h₂ = 𝟙 (hoPullbackFunctor f g) := by
  subst ha hb hc
  ext j : 2
  exact hoPullback.map_id _ _

/-- The n-uple simplicial space of objects of `X` with a path to the object `p`. -/
noncomputable def nearObj (X : NUpleSimplicialSpace.{u} (n + 1)) (p : X.Obj) :
    NUpleSimplicialSpace.{u} n :=
  hoPullbackFunctor (𝟙 (X.curry _⦋0⦌)) (X.objPoint p)

/-- The map from objects with a path to a fixed object to the point. -/
noncomputable def nearObjToPoint (X : NUpleSimplicialSpace.{u} (n + 1)) (p : X.Obj) :
    nearObj X p ⟶ (Functor.const _).obj Δ[0] where
  app _ := hoPullback.snd _ _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The space of objects with a path to a fixed object is levelwise contractible. -/
theorem isWeakEquivalence_nearObjToPoint_app (p : X.Obj) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((nearObjToPoint X p).app K) :=
  have : IsIso ((𝟙 (X.curry _⦋0⦌) : _ ⟶ _).app K) := inferInstance
  isWeakEquivalence_hoPullback_snd_of_isIso _ _

/-- The levels of the space of objects with a path to a fixed object are Kan complexes. -/
theorem kanComplex_nearObj_obj (hX : ∀ K, SSet.KanComplex (X.obj K)) (p : X.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((nearObj X p).obj K) :=
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) :=
    hX (op ((consFunctor n).obj (⦋0⦌, K.unop)))
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj Δ[0]).obj K) :=
    (kanComplex_stdSimplex_zero : SSet.KanComplex (Δ[0] : SSet.{u}))
  kanComplex_hoPullback _ _

/-- The map induced on objects with a path to a fixed object. -/
noncomputable def nearObjMap (f : X ⟶ Y) {p : X.Obj} {p' : Y.Obj} (hp : objMap f p = p') :
    nearObj X p ⟶ nearObj Y p' :=
  hoPullbackFunctor.map ((curryMap f).app (op ⦋0⦌)) (𝟙 _) ((curryMap f).app (op ⦋0⦌)) (by simp)
    (by subst hp; simp [objPoint_comp_curryMap])

/-- The source of an arrow, with its path to the named source. -/
noncomputable def homSource (X : NUpleSimplicialSpace.{u} (n + 1)) (p q : X.Obj) :
    X.homSpace p q ⟶ nearObj X p :=
  hoPullbackFunctor.map (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (𝟙 _) (fst _ _)
    (by simp) (by simp)

/-- The target of an arrow, with its path to the named target. -/
noncomputable def homTarget (X : NUpleSimplicialSpace.{u} (n + 1)) (p q : X.Obj) :
    X.homSpace p q ⟶ nearObj X q :=
  hoPullbackFunctor.map (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) (𝟙 _) (snd _ _)
    (by simp) (by simp)

/-- The degenerate arrow of an object with a path to `p`. -/
noncomputable def nearIdHom (X : NUpleSimplicialSpace.{u} (n + 1)) (p : X.Obj) :
    nearObj X p ⟶ X.homSpace p p :=
  hoPullbackFunctor.map (X.curry.σ 0) (𝟙 _) (lift (𝟙 _) (𝟙 _))
    (by
      have h : ∀ j : Fin 2, SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ :=
        fun j => Subsingleton.elim _ _
      ext : 1 <;> simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp, h])
    (by ext : 1 <;> simp)

/-- An arrow as the composite of a degenerate arrow at its source and itself. -/
noncomputable def degenerateLeft (X : NUpleSimplicialSpace.{u} (n + 1)) (p q : X.Obj) :
    X.homSpace p q ⟶ X.compSpace p p q :=
  hoPullbackFunctor.map (X.curry.σ 0) (𝟙 _) (lift (fst _ _) (lift (fst _ _) (snd _ _)))
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]
        rfl
      · ext : 1 <;> simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp,
          SimplexCategory.const_comp] <;> rfl)
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      ext : 1 <;> simp)

/-- An arrow as the composite of itself and a degenerate arrow at its target. -/
noncomputable def degenerateRight (X : NUpleSimplicialSpace.{u} (n + 1)) (p q : X.Obj) :
    X.homSpace p q ⟶ X.compSpace p q q :=
  hoPullbackFunctor.map (X.curry.σ 1) (𝟙 _) (lift (fst _ _) (lift (snd _ _) (snd _ _)))
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]
        rfl
      · ext : 1 <;> simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp,
          SimplexCategory.const_comp] <;> rfl)
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      ext : 1 <;> simp)

variable (p q : X.Obj)

/-- The first edge of a left degenerate witness is degenerate at the source. -/
theorem degenerateLeft_comp_compFirst :
    degenerateLeft X p q ≫ X.compFirst p p q = homSource X p q ≫ nearIdHom X p := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [SimplicialObject.σ, SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
    congr 2
    decide
  · ext : 1 <;> simp

/-- The second edge of a left degenerate witness is the arrow. -/
theorem degenerateLeft_comp_compSecond :
    degenerateLeft X p q ≫ X.compSecond p p q = 𝟙 (X.homSpace p q) := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (hoPullbackFunctor_map_eq_id _ _ ?_ (Category.comp_id _) (by ext : 1 <;> simp))
  exact X.curry.δ_comp_σ_self (i := (0 : Fin 2))

/-- The composite edge of a left degenerate witness is the arrow. -/
theorem degenerateLeft_comp_compComposite :
    degenerateLeft X p q ≫ X.compComposite p p q = 𝟙 (X.homSpace p q) := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (hoPullbackFunctor_map_eq_id _ _ ?_ (Category.comp_id _) (by ext : 1 <;> simp))
  exact X.curry.δ_comp_σ_succ (i := (0 : Fin 2))

/-- The first edge of a right degenerate witness is the arrow. -/
theorem degenerateRight_comp_compFirst :
    degenerateRight X p q ≫ X.compFirst p q q = 𝟙 (X.homSpace p q) := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (hoPullbackFunctor_map_eq_id _ _ ?_ (Category.comp_id _) (by ext : 1 <;> simp))
  exact X.curry.δ_comp_σ_succ (i := (1 : Fin 2))

/-- The second edge of a right degenerate witness is degenerate at the target. -/
theorem degenerateRight_comp_compSecond :
    degenerateRight X p q ≫ X.compSecond p q q = homTarget X p q ≫ nearIdHom X q := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [SimplicialObject.σ, SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
    congr 2
    decide
  · ext : 1 <;> simp

/-- The composite edge of a right degenerate witness is the arrow. -/
theorem degenerateRight_comp_compComposite :
    degenerateRight X p q ≫ X.compComposite p q q = 𝟙 (X.homSpace p q) := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (hoPullbackFunctor_map_eq_id _ _ ?_ (Category.comp_id _) (by ext : 1 <;> simp))
  exact X.curry.δ_comp_σ_self (i := (1 : Fin 2))

variable {p q} (f : X ⟶ Y) {p' q' : Y.Obj} (hp : objMap f p = p') (hq : objMap f q = q')

/-- The left degenerate witness is natural. -/
theorem degenerateLeft_naturality :
    degenerateLeft X p q ≫ compSpaceMapOfEq f hp hp hq =
      homSpaceMapOfEq f hp hq ≫ degenerateLeft Y p' q' := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ (curryMap_naturality f _) rfl ?_
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  ext : 1 <;> simp

/-- The right degenerate witness is natural. -/
theorem degenerateRight_naturality :
    degenerateRight X p q ≫ compSpaceMapOfEq f hp hq hq =
      homSpaceMapOfEq f hp hq ≫ degenerateRight Y p' q' := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ (curryMap_naturality f _) rfl ?_
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  ext : 1 <;> simp

/-- The source of an arrow is natural. -/
theorem homSource_naturality :
    homSource X p q ≫ nearObjMap f hp = homSpaceMapOfEq f hp hq ≫ homSource Y p' q' := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ (curryMap_naturality f _) rfl ?_
  simp

/-- The target of an arrow is natural. -/
theorem homTarget_naturality :
    homTarget X p q ≫ nearObjMap f hq = homSpaceMapOfEq f hp hq ≫ homTarget Y p' q' := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ (curryMap_naturality f _) rfl ?_
  simp

/-- The degenerate arrow is natural. -/
theorem nearIdHom_naturality :
    nearIdHom X p ≫ homSpaceMapOfEq f hp hp = nearObjMap f hp ≫ nearIdHom Y p' := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ (curryMap_naturality f _) rfl ?_
  ext : 1 <;> simp

end HigherFusion.Condensation
