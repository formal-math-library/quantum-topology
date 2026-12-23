import Canon.AlgebraicGeometry.Perverse.SpaceDiagram
import Canon.Lemmas.MicrolocalSheaf.Derived.StalkGerm
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# Stalks of sheaves on a diagram of spaces

## Main results

* `ComplementaryLemmas.DiagramSheaf.isCartesian_iff`: a sheaf is cartesian if the transition maps are
  isomorphisms on stalks.
* `ComplementaryLemmas.DiagramSheaf.isZero_of_isZero_stalk`: a sheaf with zero stalks is zero.
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open TopCat.Sheaf.Microlocal (moduleStalk stalkTranspose pullbackStalkHom isIso_pullbackStalkHom
  stalkTranspose_comp comp_stalkTranspose)

noncomputable section

namespace ComplementaryLemmas.DiagramSheaf

variable {D : Type u} [SmallCategory D] {X : D ⥤ TopCat.{u}} {k : Type u} [Ring k]

/-- A sheaf on a diagram of spaces is cartesian if and only if its transition maps are isomorphisms
on stalks. -/
theorem isCartesian_iff {F : DiagramSheaf X k} : F.IsCartesian ↔
    ∀ ⦃d d' : D⦄ (f : d ⟶ d') (x : X.obj d),
      IsIso (stalkTranspose (X.map f) (F.transition f).hom x) := by
  refine forall_congr' fun d => forall_congr' fun d' => forall_congr' fun f => ?_
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) (X.map f)
  let β := (adj.homEquiv ((restrict X k d').obj F) ((restrict X k d).obj F)).symm (F.transition f)
  have e (x : X.obj d) : pullbackStalkHom (X.map f) ((restrict X k d').obj F) x ≫
      (moduleStalk k x).map β = stalkTranspose (X.map f) (F.transition f).hom x := by
    refine (stalkTranspose_comp (g := X.map f) (adj.unit.app _).hom β.hom x).symm.trans ?_
    refine congrArg (fun α => stalkTranspose (X.map f) α x) (congrArg (·.hom)
      ((adj.homEquiv_unit _ _ β).symm.trans ((adj.homEquiv _ _).apply_symm_apply _)))
  refine (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso β).trans (forall_congr' fun x => ?_)
  have h := isIso_pullbackStalkHom (X.map f) ((restrict X k d').obj F) x
  rw [← e]
  exact ⟨fun h' => IsIso.comp_isIso' h h', fun h' => @IsIso.of_isIso_comp_left _ _ _ _ _
    (pullbackStalkHom (X.map f) _ x) ((moduleStalk k x).map β) h h'⟩

/-- The transition maps of a cartesian sheaf identify its stalks. -/
def IsCartesian.stalkIso {F : DiagramSheaf X k} (hF : F.IsCartesian) {d d' : D} (f : d ⟶ d')
    (x : X.obj d) : (moduleStalk k (X.map f x)).obj ((restrict X k d').obj F) ≅
      (moduleStalk k x).obj ((restrict X k d).obj F) :=
  @asIso _ _ _ _ (stalkTranspose (X.map f) (F.transition f).hom x) (isCartesian_iff.1 hF f x)

/-- A sheaf on a diagram of spaces is zero if its stalks are zero. -/
theorem isZero_of_isZero_stalk {F : DiagramSheaf X k}
    (h : ∀ (d : D) (x : X.obj d), IsZero ((moduleStalk k x).obj ((restrict X k d).obj F))) :
    IsZero F := by
  refine IsZero.of_full_of_faithful_of_isZero (sheafToPresheaf _ _) F ?_
  refine (Functor.isZero_iff _).2 fun V => ?_
  let G := (restrict X k V.unop.index).obj F
  have : Subsingleton (G.obj.obj (op V.unop.opens)) := ⟨fun s t =>
    TopCat.Presheaf.section_ext G V.unop.opens s t fun x hx =>
      (ModuleCat.subsingleton_of_isZero (h V.unop.index x)).elim _ _⟩
  exact ModuleCat.isZero_of_subsingleton (G.obj.obj (op V.unop.opens))

/-- A zero sheaf on a diagram of spaces is cartesian. -/
theorem isCartesian_of_isZero {F : DiagramSheaf X k} (hF : IsZero F) : F.IsCartesian :=
  isCartesian_iff.2 fun d d' f x =>
    have h (d : D) (x : X.obj d) : IsZero ((moduleStalk k x).obj ((restrict X k d).obj F)) :=
      (moduleStalk k x).map_isZero ((restrict X k d).map_isZero hF)
    ⟨0, (h d' (X.map f x)).eq_of_src _ _, (h d x).eq_of_src _ _⟩

/-- A sheaf isomorphic to a cartesian one is cartesian. -/
theorem IsCartesian.of_iso {F G : DiagramSheaf X k} (hF : F.IsCartesian) (φ : F ≅ G) :
    G.IsCartesian := by
  refine isCartesian_iff.2 fun d d' f x => ?_
  have e : F.transition f ≫ (TopCat.Sheaf.pushforward (ModuleCat.{u} k) (X.map f)).map
      ((restrict X k d).map φ.hom) = (restrict X k d').map φ.hom ≫ G.transition f :=
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => φ.hom.hom.naturality _))
  have e' := congrArg (fun α => stalkTranspose (X.map f) α.hom x) e
  have e'' := (stalkTranspose_comp (g := X.map f) (F.transition f).hom
    ((restrict X k d).map φ.hom).hom x).symm.trans (e'.trans
      (comp_stalkTranspose (g := X.map f) ((restrict X k d').map φ.hom).hom (G.transition f).hom x))
  have h₁ := isCartesian_iff.1 hF f x
  have h₂ := ((restrict X k d ⋙ moduleStalk k x).mapIso φ).isIso_hom
  have h₃ := ((restrict X k d' ⋙ moduleStalk k (X.map f x)).mapIso φ).isIso_hom
  exact @IsIso.of_isIso_comp_left _ _ _ _ _
    ((restrict X k d' ⋙ moduleStalk k (X.map f x)).map φ.hom) _ h₃
    (e'' ▸ IsIso.comp_isIso' h₁ h₂)

/-- A cartesian sheaf on a simplicial space is zero if its stalks at the vertices are zero. -/
theorem IsCartesian.isZero_of_vertices {X : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} {k : Type} [Ring k]
    {F : DiagramSheaf X k} (hF : F.IsCartesian) (h : ∀ x : X.obj (op (.mk 0)),
      IsZero ((moduleStalk k x).obj ((restrict X k (op (.mk 0))).obj F))) : IsZero F :=
  isZero_of_isZero_stalk fun d x =>
    (h _).of_iso (hF.stalkIso (SimplexCategory.const (.mk 0) d.unop 0).op x).symm

end ComplementaryLemmas.DiagramSheaf
