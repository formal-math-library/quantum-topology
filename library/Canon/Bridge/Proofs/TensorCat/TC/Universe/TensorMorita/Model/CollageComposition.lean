import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CellCollage
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CodeComposition
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageEdgeInvertible
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.LevelStringOps
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.UnitEquivalence

/-!
# Composition of morphisms of edges of bimodule functors

The morphism of collages of a composite of bimodule functors is the composite of theirs, up to an
icon trivial at both ends, associatively and naturally. An icon comparing a composite with a
morphism of collages gives one between their extensions to level diagrams, with the same cells.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

universe wk

noncomputable section

open CategoryTheory Simplicial

namespace Canon

universe w v u

namespace FiniteBimoduleCat

variable {k : Type w} [Field k] {S T : FiniteTensorCat.{w, v, u} k}
  (M N R R' : FiniteBimoduleCat.{w, v, u} k S.carrier T.carrier)

/-- The morphism of edges of a composite is the composite of theirs, up to an icon. -/
def collageMapComp (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier)
    (G : BimoduleFunctor k S.carrier T.carrier N.carrier R.carrier) :
    ((M.collageMap N).obj F).comp ((N.collageMap R).obj G) ≅ (M.collageMap R).obj (F.comp G) :=
  eqToIso (Collage.edgeMap_comp ((M.codeMap N).obj F) ((N.codeMap R).obj G)).symm ≪≫
    (Collage.edgeFunctor S.code T.code M.code R.code).mapIso (M.codeMapComp N R F G)

variable {M N R R'}

theorem collageMapComp_app (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier)
    (G : BimoduleFunctor k S.carrier T.carrier N.carrier R.carrier) (i j : Fin (1 + 1))
    (h : i ≤ j) :
    (M.collageMapComp N R F G).hom.app i j h =
      eqToHom (congrArg (fun K : CollageHom M.collage R.collage ↦ K.app i j h)
        (Collage.edgeMap_comp ((M.codeMap N).obj F) ((N.codeMap R).obj G)).symm) ≫
        (Collage.edgeIcon (M.codeMapComp N R F G).hom).app i j h := by
  exact congrArg (· ≫ (Collage.edgeIcon (M.codeMapComp N R F G).hom).app i j h)
    (CollageHom.eqToHom_component
      (Collage.edgeMap_comp ((M.codeMap N).obj F) ((N.codeMap R).obj G)).symm i j h)

/-- At the first end the comparison of composites is the identity. -/
theorem collageMapComp_source (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier)
    (G : BimoduleFunctor k S.carrier T.carrier N.carrier R.carrier) :
    (M.collageMapComp N R F G).hom.app 0 0 le_rfl = 𝟙 _ := by
  rw [collageMapComp_app]
  exact Category.comp_id _

/-- At the second end the comparison of composites is the identity. -/
theorem collageMapComp_target (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier)
    (G : BimoduleFunctor k S.carrier T.carrier N.carrier R.carrier) :
    (M.collageMapComp N R F G).hom.app 1 1 le_rfl = 𝟙 _ := by
  rw [collageMapComp_app]
  exact Category.comp_id _

/-- On the edge the comparison of composites is that of the codes. -/
theorem collageMapComp_edge (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier)
    (G : BimoduleFunctor k S.carrier T.carrier N.carrier R.carrier) :
    (M.collageMapComp N R F G).hom.app 0 1 (Fin.zero_le _) =
      (M.codeMapComp N R F G).hom.toNatTrans := by
  rw [collageMapComp_app]
  exact Category.id_comp _

/-- The comparisons of composites are associative. -/
theorem collageMapComp_assoc (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier)
    (G : BimoduleFunctor k S.carrier T.carrier N.carrier R.carrier)
    (H : BimoduleFunctor k S.carrier T.carrier R.carrier R'.carrier) (i j : Fin (1 + 1))
    (h : i ≤ j) (X : M.collage.Cell i j h) :
    (((R.collageMap R').obj H).app i j h).map
          (((M.collageMapComp N R F G).hom.app i j h).app X) ≫
        ((M.collageMapComp R R' (F.comp G) H).hom.app i j h).app X =
      ((N.collageMapComp R R' G H).hom.app i j h).app
          ((((M.collageMap N).obj F).app i j h).obj X) ≫
        ((M.collageMapComp N R' F (G.comp H) ≪≫ eqToIso (congrArg (M.collageMap R').obj
          (BimoduleFunctor.comp_assoc F G H).symm)).hom.app i j h).app X := by
  change _ = _ ≫ ((M.collageMapComp N R' F (G.comp H)).hom.app i j h).app X ≫
    ((eqToHom (congrArg (M.collageMap R').obj (BimoduleFunctor.comp_assoc F G H).symm)).app
      i j h).app X
  rw [CollageHom.eqToHom_component]
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · erw [collageMapComp_source, collageMapComp_source, collageMapComp_source,
      collageMapComp_source]
    exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
      (congrArg (_ ≫ ·) (Category.comp_id _).symm)
  · erw [collageMapComp_edge, collageMapComp_edge, collageMapComp_edge, collageMapComp_edge]
    exact (M.codeMapComp_assoc N R R' F G H X).trans
      (congrArg (_ ≫ ·) (Category.comp_id _).symm)
  · erw [collageMapComp_target, collageMapComp_target, collageMapComp_target,
      collageMapComp_target]
    exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
      (congrArg (_ ≫ ·) (Category.comp_id _).symm)

/-- The comparisons of composites are natural. -/
theorem collageMapComp_naturality
    {F F' : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier}
    {G G' : BimoduleFunctor k S.carrier T.carrier N.carrier R.carrier} (η : F ⟶ F') (θ : G ⟶ G')
    (ζ : F.comp G ⟶ F'.comp G')
    (hζ : ∀ m : M.carrier, ζ.toNatTrans.app m =
      G.toFunctor.map (η.toNatTrans.app m) ≫ θ.toNatTrans.app (F'.toFunctor.obj m)) :
    (M.collageMapComp N R F G).hom ≫ (M.collageMap R).map ζ =
      CollageHom.hcomp ((M.collageMap N).map η) ((N.collageMap R).map θ) ≫
        (M.collageMapComp N R F' G').hom := by
  refine CollageHom.hom_ext fun i j h ↦ ?_
  change (M.collageMapComp N R F G).hom.app i j h ≫ _ = _ ≫ _
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · erw [collageMapComp_source, collageMapComp_source]
    ext X
    exact (Category.comp_id _).trans
      ((Category.comp_id _).trans (Category.id_comp _)).symm
  · erw [collageMapComp_edge, collageMapComp_edge]
    ext X
    exact M.codeMapComp_naturality N R η θ ζ hζ X
  · erw [collageMapComp_target, collageMapComp_target]
    ext X
    exact (Category.comp_id _).trans
      ((Category.comp_id _).trans (Category.id_comp _)).symm

end FiniteBimoduleCat

namespace LevelHom

open UnitVect

variable {k : Type wk} [Field k] {P : Type} [Preorder P] {B₀ B₁ B₂ B₃ : Collage k P}
  {f : CollageHom B₀ B₁} {g : CollageHom B₁ B₂} {h : CollageHom B₀ B₂}

/-- An icon from a composite of morphisms of collages, on the extensions. -/
def ofCollageHomComp (a : f.comp g ≅ h) :
    (ofCollageHom f).comp (ofCollageHom g) ≅ ofCollageHom h :=
  eqToIso (ofCollageHom_comp f g).symm ≪≫ ofCollageHomFunctor.mapIso a

theorem eqToHom_app {L L' : LevelData k 1 P} {F G : LevelHom L L'} (p : F = G)
    (S : Fin 1 → Bool) :
    (eqToHom p).app S = eqToHom (congrArg (fun K : LevelHom L L' ↦ K.hom S) p) := by
  subst p
  rfl

/-- The components of an extended comparison of composites. -/
theorem ofCollageHomComp_app (a : f.comp g ≅ h) (S : Fin 1 → Bool) :
    (ofCollageHomComp a).hom.app S =
      eqToHom (congrArg (fun K : LevelHom (LevelData.ofCollage B₀) (LevelData.ofCollage B₂) ↦
        K.hom S) (ofCollageHom_comp f g).symm) ≫ colourIcon a.hom (S 0) :=
  congrArg (· ≫ colourIcon a.hom (S 0)) (eqToHom_app (ofCollageHom_comp f g).symm S)

/-- Over the colour, an extended comparison of composites is the comparison. -/
theorem colourCell_true (a : f.comp g ⟶ h)
    (p : (colourHom f true).comp (colourHom g true) = colourHom (f.comp g) true) {i j : P}
    (e : i ≤ j) (X : B₀.Cell i j e) :
    ((eqToHom p ≫ colourIcon a true).app i j e).app X = (a.app i j e).app X := by
  change ((eqToHom p).app i j e ≫ a.app i j e).app X = _
  rw [CollageHom.eqToHom_component]
  exact Category.id_comp _

/-- Over the other colour, an extended comparison of composites is the identity. -/
theorem colourCell_false (a : f.comp g ⟶ h)
    (p : (colourHom f false).comp (colourHom g false) = colourHom (f.comp g) false) {i j : P}
    (e : i ≤ j) (X : (trivialCollage k P).Cell i j e) :
    ((eqToHom p ≫ colourIcon a false).app i j e).app X = 𝟙 X := by
  change ((eqToHom p).app i j e ≫ 𝟙 _).app X = _
  rw [CollageHom.eqToHom_component]
  exact Category.id_comp _

/-- Compatible comparisons of composites of collages extend to compatible ones. -/
theorem ofCollageHomComp_naturality {f' : CollageHom B₀ B₁} {g' : CollageHom B₁ B₂}
    {h' : CollageHom B₀ B₂} (a : f.comp g ≅ h) (a' : f'.comp g' ≅ h') {η : f ⟶ f'} {θ : g ⟶ g'}
    {ζ : h ⟶ h'} (w : a.hom ≫ ζ = CollageHom.hcomp η θ ≫ a'.hom) :
    (ofCollageHomComp a).hom ≫ ofCollageHomFunctor.map ζ =
      LevelHom.hcomp (ofCollageHomFunctor.map η) (ofCollageHomFunctor.map θ) ≫
        (ofCollageHomComp a').hom := by
  refine LevelHom.hom_ext_cell fun S i j e X ↦ ?_
  change (((ofCollageHomComp a).hom.app S ≫ colourIcon ζ (S 0)).app i j e).app X =
    ((CollageHom.hcomp (colourIcon η (S 0)) (colourIcon θ (S 0)) ≫
      (ofCollageHomComp a').hom.app S).app i j e).app X
  rw [ofCollageHomComp_app, ofCollageHomComp_app]
  have key : ∀ (b : Bool) (p : (colourHom f b).comp (colourHom g b) = colourHom (f.comp g) b)
      (p' : (colourHom f' b).comp (colourHom g' b) = colourHom (f'.comp g') b)
      (X : (colourCollage B₀ b).Cell i j e),
      (((eqToHom p ≫ colourIcon a.hom b) ≫ colourIcon ζ b).app i j e).app X =
        ((CollageHom.hcomp (colourIcon η b) (colourIcon θ b) ≫
          eqToHom p' ≫ colourIcon a'.hom b).app i j e).app X := by
    intro b p p' X
    cases b
    · refine Eq.trans (congrArg (· ≫ 𝟙 X) (colourCell_false a.hom p e X)) ?_
      refine Eq.symm (Eq.trans (congrArg (((CollageHom.hcomp (colourIcon η false)
        (colourIcon θ false)).app i j e).app X ≫ ·) (colourCell_false a'.hom p' e X)) ?_)
      exact congrArg (· ≫ 𝟙 X) (Category.id_comp _)
    · refine Eq.trans (congrArg (· ≫ (ζ.app i j e).app X) (colourCell_true a.hom p e X)) ?_
      refine Eq.trans ?_ (congrArg (((CollageHom.hcomp η θ).app i j e).app X ≫ ·)
        (colourCell_true a'.hom p' e X)).symm
      exact congrArg (fun u : f.comp g ⟶ h' ↦ (u.app i j e).app X) w
  exact key (S 0) _ _ X

/-- An extended comparison has identity cells where the comparison has. -/
theorem heq_cellApp_ofCollageHomComp (a : f.comp g ≅ h) {i j : P} (e : i ≤ j)
    (w : ∀ X, HEq ((a.hom.app i j e).app X) (𝟙 (((f.comp g).app i j e).obj X)))
    (S : Fin 1 → Bool) (X : ((LevelData.ofCollage B₀).collage S).Cell i j e) :
    HEq (LevelHom.Icon.cellApp (ofCollageHomComp a).hom S e X)
      (𝟙 (((((ofCollageHom f).comp (ofCollageHom g)).hom S).app i j e).obj X)) := by
  unfold LevelHom.Icon.cellApp
  rw [ofCollageHomComp_app]
  have key : ∀ (b : Bool) (p : (colourHom f b).comp (colourHom g b) = colourHom (f.comp g) b)
      (X : (colourCollage B₀ b).Cell i j e),
      HEq (((eqToHom p ≫ colourIcon a.hom b).app i j e).app X)
        (𝟙 ((((colourHom f b).comp (colourHom g b)).app i j e).obj X)) := by
    intro b p X
    cases b
    · exact heq_of_eq (colourCell_false a.hom p e X)
    · exact (heq_of_eq (colourCell_true a.hom p e X)).trans (w X)
  exact key (S 0) _ X

variable {k' : CollageHom B₂ B₃} {j' : CollageHom B₁ B₃} {m' : CollageHom B₀ B₃}

/-- Associative comparisons of composites of collages extend to tetrahedra. -/
theorem isTetrahedron_ofCollageHomComp
    (a₃ : f.comp g ≅ h) (a₁ : h.comp k' ≅ m') (a₂ : f.comp j' ≅ m') (a₀ : g.comp k' ≅ j')
    (w : ∀ (i j : P) (e : i ≤ j) (X : B₀.Cell i j e),
      (k'.app i j e).map ((a₃.hom.app i j e).app X) ≫ (a₁.hom.app i j e).app X =
        (a₀.hom.app i j e).app ((f.app i j e).obj X) ≫ (a₂.hom.app i j e).app X)
    (S : Fin 1 → Bool) {i j : P} (e : i ≤ j)
    (X : ((LevelData.ofCollage B₀).collage S).Cell i j e) :
    (((ofCollageHom k').hom S).app i j e).map
          (LevelHom.Icon.cellApp (ofCollageHomComp a₃).hom S e X) ≫
        LevelHom.Icon.cellApp (ofCollageHomComp a₁).hom S e X =
      LevelHom.Icon.cellApp (ofCollageHomComp a₀).hom S e
          ((((ofCollageHom f).hom S).app i j e).obj X) ≫
        LevelHom.Icon.cellApp (ofCollageHomComp a₂).hom S e X := by
  unfold LevelHom.Icon.cellApp
  rw [ofCollageHomComp_app, ofCollageHomComp_app, ofCollageHomComp_app, ofCollageHomComp_app]
  have key : ∀ (b : Bool)
      (p₃ : (colourHom f b).comp (colourHom g b) = colourHom (f.comp g) b)
      (p₁ : (colourHom h b).comp (colourHom k' b) = colourHom (h.comp k') b)
      (p₀ : (colourHom g b).comp (colourHom k' b) = colourHom (g.comp k') b)
      (p₂ : (colourHom f b).comp (colourHom j' b) = colourHom (f.comp j') b)
      (X : (colourCollage B₀ b).Cell i j e),
      ((colourHom k' b).app i j e).map (((eqToHom p₃ ≫ colourIcon a₃.hom b).app i j e).app X) ≫
          ((eqToHom p₁ ≫ colourIcon a₁.hom b).app i j e).app X =
        ((eqToHom p₀ ≫ colourIcon a₀.hom b).app i j e).app
            (((colourHom f b).app i j e).obj X) ≫
          ((eqToHom p₂ ≫ colourIcon a₂.hom b).app i j e).app X := by
    intro b p₃ p₁ p₀ p₂ X
    cases b
    · repeat erw [colourCell_false]
      exact congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)
    · repeat erw [colourCell_true]
      exact w i j e X
  exact key (S 0) _ _ _ _ X

end LevelHom

end Canon

end
