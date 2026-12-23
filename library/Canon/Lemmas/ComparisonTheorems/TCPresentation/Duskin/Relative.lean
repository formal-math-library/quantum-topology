/-
Restriction of diagrams of diagrams along maps of their shapes.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Reading

/-!
# Restriction of diagrams of diagrams

A diagram of shape `L` in the bicategory of diagrams of shape `K` is restricted along a map to `K`.

* `ComparisonTheorems.TCPresentation.restrictDiagram`: the restriction.
* `ComparisonTheorems.TCPresentation.curry_comap_whiskerRight`: it is the restriction of diagrams on the
  product of `K` and `L`.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve Opposite
open MonoidalCategoryStruct (tensorObj)

namespace ComparisonTheorems.TCPresentation

section

variable {K K' L : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B] (g : K' ⟶ K)

namespace Diagrams

/-- The restriction of a diagram. -/
abbrev restrictObj (X : Diagrams K B) : Diagrams K' B where
  as := X.as.comap g

variable {X Y Z : Diagrams K B}

/-- The restriction of a transformation. -/
abbrev restrictMap (σ : X ⟶ Y) : restrictObj g X ⟶ restrictObj g Y :=
  Trans.mk (fun x => σ.app (g.app _ x)) (fun e => σ.naturality (e.map g))
    fun t => σ.naturality_comp (t.map g)

/-- The restriction of modifications. -/
@[simps]
def restrictFunctor (X Y : Diagrams K B) : (X ⟶ Y) ⥤ (restrictObj g X ⟶ restrictObj g Y) where
  obj σ := restrictMap g σ
  map α := Modification.mk (fun x => α.app (g.app _ x)) fun e => α.naturality (e.map g)

end Diagrams

/-- The restriction of a diagram of diagrams along a map of the shapes. -/
@[simps]
def restrictDiagram (W : Diagram L (Diagrams K B)) : Diagram L (Diagrams K' B) where
  obj l := Diagrams.restrictObj g (W.obj l)
  map a := Diagrams.restrictMap g (W.map a)
  comp T := (Diagrams.restrictFunctor g _ _).mapIso (W.comp T)
  map_id l := congrArg (Diagrams.restrictMap g) (W.map_id l)
  comp_idComp a := (congrArg (Diagrams.restrictFunctor g _ _).map (W.comp_idComp a)).trans
    (((Diagrams.restrictFunctor g _ _).map_comp _ _).trans
      (congrArg (· ≫ _) (eqToHom_map (Diagrams.restrictFunctor g _ _) _)))
  comp_compId a := (congrArg (Diagrams.restrictFunctor g _ _).map (W.comp_compId a)).trans
    (((Diagrams.restrictFunctor g _ _).map_comp _ _).trans
      (congrArg (· ≫ _) (eqToHom_map (Diagrams.restrictFunctor g _ _) _)))
  comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ :=
    congrArg (Diagrams.restrictFunctor g _ _).map (W.comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃)

/-- The diagram of diagrams is natural in the first factor. -/
theorem curry_comap_whiskerRight (Z : Diagram (tensorObj K L) B) :
    curry (Z.comap (MonoidalCategoryStruct.whiskerRight g L)) = restrictDiagram g (curry Z) := by
  have hmap {l m : L _⦋0⦌} (a : Edge l m) :
      Curry.map (Z.comap (MonoidalCategoryStruct.whiskerRight g L)) a ≍
        Diagrams.restrictMap g (Curry.map Z a) :=
    Diagrams.trans_heq rfl rfl (fun x => Z.map_heq (Prod.ext (σ_naturality_apply g 0 x) rfl))
      fun e => naturality_heq Z (Prod.ext (σ_naturality_apply g 1 _) rfl)
        (Prod.ext (σ_naturality_apply g 0 _) rfl)
  exact Diagram.ext_heq (fun _ => rfl) hmap fun T => Diagrams.iso_heq rfl rfl rfl (hmap _)
    (hmap _) (hmap _) fun x => Z.comp_heq (Prod.ext ((σ_naturality_apply g 0 _).trans
      (congrArg (K.σ 0) (σ_naturality_apply g 0 x))) rfl)

namespace Choices

variable {W : Diagram L (Diagrams K B)} (G : Choices W)

/-- The prescribed choice at an edge of the second factor, for another name of the vertex. -/
theorem iso_of_eq_id_left {x : K _⦋0⦌} {e : Edge x x} (he : e = .id x) {l m : L _⦋0⦌} (a : Edge l m)
    {p q : (W.obj l).as.obj x ⟶ (W.obj m).as.obj x} (hp : _ = p) (hq : G.map e a = q)
    (h : p = (W.map a).app x ≫ 𝟙 _) (h' : (W.map a).app x = q) :
    eqToHom hp.symm ≫ (G.iso e a).hom ≫ eqToHom hq =
      eqToHom h ≫ (ρ_ ((W.map a).app x)).hom ≫ eqToHom h' := by
  subst he hp hq
  rw [G.iso_id_left]
  simp

/-- The restriction of choices along a map of the first factor. -/
@[simps]
def restrict : Choices (restrictDiagram g W) where
  map e _ _ a := G.map (e.map g) a
  iso e _ _ a := G.iso (e.map g) a
  map_id_left x l m a := by rw [Edge.map_id, G.map_id_left]; rfl
  map_id_right e l := G.map_id_right _ l
  iso_id_left x l m a := by
    have h := G.iso_of_eq_id_left (Edge.map_id x g) a rfl rfl (by
      rw [Edge.map_id, (W.obj m).as.map_id]) (by rw [Edge.map_id, G.map_id_left])
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h
    exact h
  iso_id_right e l := G.iso_id_right _ l

/-- Choices on a subcomplex of the first factor satisfy the conditions on degenerate edges. -/
theorem IsNormal.eq_restrict {C : K.Subcomplex} (G : Choices (restrictDiagram C.ι W)) {x y : K _⦋0⦌}
    {e : Edge x y} {l m : L _⦋0⦌} {a : Edge l m} {c : Cell W e a} (hc : IsNormal W e a c)
    (h : e.edge ∈ C.obj (op ⦋1⦌)) : c = ⟨G.map (liftEdge e h) a, G.iso (liftEdge e h) a⟩ := by
  cases hc with
  | left x =>
    have hl : liftEdge (.id _) h = .id _ := Edge.ext (Subtype.ext rfl)
    have hm := (congrArg (fun e => G.map e a) hl).trans (G.map_id_left _ a)
    refine mk_eq_mk hm ?_
    have H := G.iso_of_eq_id_left hl a rfl rfl (by
      rw [hl]
      exact congrArg (_ ≫ ·) ((W.obj m).as.map_id x)) hm.symm
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at H
    exact H.trans (Category.assoc _ _ _).symm
  | right e =>
    exact mk_eq_mk (G.map_id_right (liftEdge e h) l)
      ((G.iso_id_right (liftEdge e h) l).trans (Category.assoc _ _ _).symm)

end Choices

end

end ComparisonTheorems.TCPresentation
