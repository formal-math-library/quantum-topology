import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.ExactSpans
import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.LabelSquares
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.GlobularComposites

/-!
# Strict triangles along a map of spaces

A map of spaces carries strict triangles to strict triangles, and their witnesses of composition
to each other.

## Main definitions and results

* `triMap`: the map on strict triangles; `triTo_comp_compSpaceMap`: it carries witnesses to
  witnesses.
* `objMap_compSpaceMapTo_triWitness`: a square of maps carries witnesses to witnesses.
* `StrictCells4.Composites.witnessOne`: the witnesses for composites of labelled 1-morphisms;
  `StrictCells4.LiesOver.witnessOne`: a map that carries cells to cells carries them to each other.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open PrTensor (SubBrTens CentralAlg CenteredBimod topOne)
open Canon.MultiSimplicialSpace (Hom mapHom Object sliceMap faceMap homSubcomplex Simplices
  IsComposite faceMap_comp_sliceMap)
open FurtherTheory.FusionLoops.HigherFusion (compSpaceMapTo)

namespace BraidedDualizability.BrTensModel

variable {n : ℕ} {W' W V' V : NUpleSimplicialSpace.{u} (n + 1)} (g : W' ⟶ W)

/-- The map that `g` induces on strict triangles. -/
def triMap (x y z : W'.Obj) : triSpace x y z ⟶ triSpace (objMap g x) (objMap g y) (objMap g z) where
  app k := SSet.Subcomplex.lift
    ((triSubcomplex x y z k.unop).ι ≫ (sliceMap g (op ⦋2⦌)).app k) (fun m ↦ by
      rintro _ ⟨⟨σ, h₂, h₀, h₁⟩, rfl⟩
      have key : ∀ (a b : W'.Obj) (i : Fin 3),
          ((faceMap W' i).app k).app m σ ∈ (homSubcomplex a b k.unop).obj m →
          ((faceMap W i).app k).app m (((sliceMap g (op ⦋2⦌)).app k).app m σ) ∈
            (homSubcomplex (objMap g a) (objMap g b) k.unop).obj m := fun a b i h ↦
        (congrArg (· ∈ (homSubcomplex (objMap g a) (objMap g b) k.unop).obj m)
          (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
            (faceMap_comp_sliceMap g i) k) m) σ)).mp (((mapHom g a b).app k).app m ⟨_, h⟩).2
      exact ⟨key _ _ _ h₂, key _ _ _ h₀, key _ _ _ h₁⟩)
  naturality k k' f := by
    ext m σ; apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((sliceMap g _).naturality f) m) σ.1

/-- A map carries the witnesses of strict triangles to those of their images. -/
theorem triTo_comp_compSpaceMap (x y z : W'.Obj) :
    triTo x y z ≫ compSpaceMap g x y z =
      triMap g x y z ≫ triTo (objMap g x) (objMap g y) (objMap g z) :=
  hoPullbackFunctor.lift_comp_map _ _ _ _ _ _ _ _
    ((Category.assoc _ _ _).trans ((congrArg (triι x y z ≫ ·)
      (sliceMap_comp_sliceIso g _).symm).trans (Category.assoc _ _ _).symm))
    (hom_const_point_ext _ _)

variable {g} {φ' : W' ⟶ V'} {F : V' ⟶ V} {φ : W ⟶ V} {x' y' z' : W'.Obj} {x y z : W.Obj}

/-- A square of maps carries the witness of a strict triangle to that of its image. -/
theorem objMap_compSpaceMapTo_triWitness (h : φ' ≫ F = g ≫ φ) (hx : objMap g x' = x)
    (hy : objMap g y' = y) (hz : objMap g z' = z) (ex : objMap F (objMap φ' x') = objMap φ x)
    (ey : objMap F (objMap φ' y') = objMap φ y) (ez : objMap F (objMap φ' z') = objMap φ z)
    {f' : (Hom x' y').Object} {g' : (Hom y' z').Object} {h' : (Hom x' z').Object}
    {σ' : Simplices W' 2} (hσ' : IsComposite f' g' h' σ') {f₁ : (Hom x y).Object}
    {g₁ : (Hom y z).Object} {h₁ : (Hom x z).Object} {σ : Simplices W 2}
    (hσ : IsComposite f₁ g₁ h₁ σ) (e : σ'.map (sliceMap g (op ⦋2⦌)) = σ) :
    objMap (compSpaceMapTo F ex ey ez) (objMap (triWitness φ' x' y' z') (triObj σ' hσ')) =
      objMap (triWitness φ x y z) (triObj σ hσ) := by
  subst hx hy hz e
  have key : ∀ (t : W' ⟶ V) (_ : φ' ≫ F = t) (ex : objMap F (objMap φ' x') = objMap t x')
      (ey : objMap F (objMap φ' y') = objMap t y') (ez : objMap F (objMap φ' z') = objMap t z'),
      triWitness φ' x' y' z' ≫ compSpaceMapTo F ex ey ez =
        triTo x' y' z' ≫ compSpaceMap t x' y' z' := by
    rintro _ rfl _ _ _
    exact (Category.assoc _ _ _).trans
      (congrArg (triTo x' y' z' ≫ ·) (compSpaceMap_comp x' y' z' φ' F).symm)
  have e := (key _ h ex ey ez).trans ((congrArg (triTo x' y' z' ≫ ·)
    (compSpaceMap_comp x' y' z' g φ)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (triTo_comp_compSpaceMap g x' y' z')).trans (Category.assoc _ _ _))))
  exact congrArg (fun t ↦ objMap t (triObj σ' hσ')) e

section Composites

open Reading (OneTriple)

variable {k : Type u} [Field k] {S : SubBrTens k} {X' X : Canon.GammaSpace.{u + 1} 4}
  {V' V W : NUpleSimplicialSpace.{u + 1} 4} {K' : StrictCells4 S X'}
  {K : StrictCells4 (⊤ : SubBrTens k) X}

/-- The witness of a labelled composite, from the triangle of strict cells. -/
abbrev StrictCells4.Composites.witnessOne {K : StrictCells4 S X} (C : K.Composites)
    (φ : X.level 1 ⟶ W) {A B E : S.Obj} (τ : OneTriple A B E) :
    (W.compSpace (K.labelObj φ A) (K.labelObj φ B) (K.labelObj φ E)).Obj :=
  objMap (triWitness φ (K.obj A) (K.obj B) (K.obj E))
    (triObj (C.oneComp τ.2) (C.isComposite_oneComp τ.2))

/-- These witnesses have the labels as their sides, naturally in the 2-morphisms. -/
theorem StrictCells4.Composites.isExactSpan_one {K : StrictCells4 S X} (hK : K.Composites)
    (φ : X.level 1 ⟶ W) (A B E : S.Obj) :
    IsExactSpan (W.compFirst (K.labelObj φ A) (K.labelObj φ B) (K.labelObj φ E))
      (W.compSecond (K.labelObj φ A) (K.labelObj φ B) (K.labelObj φ E))
      (W.compComposite (K.labelObj φ A) (K.labelObj φ B) (K.labelObj φ E))
      (T := OneTriple A B E)
      (S := fun τ τ' => Σ s : S.Two τ.1.1 τ'.1.1 × S.Two τ.1.2.1 τ'.1.2.1 ×
        S.Two τ.1.2.2 τ'.1.2.2, CenteredBimod.HComposite s.1.1 s.2.1.1 τ.2 τ'.2 s.2.2.1)
      (fun τ => (K.labelOne φ τ.1.1, K.labelOne φ τ.1.2.1, K.labelOne φ τ.1.2.2))
      (fun s => (K.labelTwo φ s.1.1, K.labelTwo φ s.1.2.1, K.labelTwo φ s.1.2.2))
      (hK.witnessOne φ) := by
  have := isExactSpan_triangles
    (T := OneTriple A B E)
    (S := fun τ τ' => Σ s : S.Two τ.1.1 τ'.1.1 × S.Two τ.1.2.1 τ'.1.2.1 ×
      S.Two τ.1.2.2 τ'.1.2.2, CenteredBimod.HComposite s.1.1 s.2.1.1 τ.2 τ'.2 s.2.2.1)
    φ (K.obj A) (K.obj B) (K.obj E) (fun τ => K.one τ.1.1)
    (fun τ => K.one τ.1.2.1) (fun τ => K.one τ.1.2.2) (fun s => K.two s.1.1)
    (fun s => K.two s.1.2.1) (fun s => K.two s.1.2.2) (fun τ => hK.oneComp τ.2)
    (fun τ => hK.isComposite_oneComp τ.2)
    fun s => ⟨hK.twoHComp s.2, hK.faces_twoHComp s.2⟩
  with_reducible exact this

/-- A map of spaces carries the triangles of composites of central algebras of a sub-4-category to
those of `BrTens`. -/
def StrictCells4.Composites.LiesOver (C' : K'.Composites) (C : K.Composites)
    (g : X'.level 1 ⟶ X.level 1) : Prop :=
  ∀ {A B E : S.Obj} {D : S.One A B} {D' : S.One B E} {D'' : S.One A E}
    (c : CentralAlg.Composite D.1 D'.1 D''.1),
      (C'.oneComp c).map (sliceMap g (op ⦋2⦌)) =
        C.oneComp (C := topOne D) (D := topOne D') (CD := topOne D'') c

/-- The triangles in the globular parts lie over each other too. -/
theorem StrictCells4.Composites.LiesOver.globular {C' : K'.Composites} {C : K.Composites}
    {g : X'.level 1 ⟶ X.level 1} (h : C'.LiesOver C g) :
    C'.globular.LiesOver C.globular (globularMap g) :=
  fun c ↦ Subtype.ext (h c)

/-- A map carries the witnesses of strict cells to those of the cells below them. -/
theorem StrictCells4.LiesOver.witnessOne {C' : K'.Composites} {C : K.Composites}
    {g : X'.level 1 ⟶ X.level 1} (hK : K'.LiesOver K g) (hC : C'.LiesOver C g)
    {φ' : X'.level 1 ⟶ V'} {φ : X.level 1 ⟶ V} {F : V' ⟶ V} (h : φ' ≫ F = g ≫ φ) {A B E : S.Obj}
    (τ : OneTriple A B E) :
    objMap (compSpaceMapTo F (hK.labelObj h A) (hK.labelObj h B) (hK.labelObj h E))
      (C'.witnessOne φ' τ) = C.witnessOne φ τ.toTop :=
  objMap_compSpaceMapTo_triWitness h (hK.obj A) (hK.obj B) (hK.obj E) _ _ _
    (C'.isComposite_oneComp τ.2) (C.isComposite_oneComp τ.toTop.2) (hC τ.2)

end Composites

end BraidedDualizability.BrTensModel
