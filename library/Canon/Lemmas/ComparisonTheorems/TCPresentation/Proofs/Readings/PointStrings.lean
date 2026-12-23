/-
The points of a collage as strings of 1-cells of a bicategory to which the collage is mapped.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Chains
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Readings.FilledStrings

/-!
# The points of a collage as strings of 1-cells

A collage is a bicategory, and a pseudofunctor from it to a bicategory `E` sends a point of the
collage to a string of 1-cells of `E` with chosen composites.  So the composites of the string over
the intervals of a monotone map form the string of the restricted point, compatibly with
composition.

* `ComparisonTheorems.TCPresentation.FilledStr.map`: the image of a filled string under a pseudofunctor.
* `ComparisonTheorems.TCPresentation.pointStr`: a point of a collage as a filled string.
* `ComparisonTheorems.TCPresentation.stringsOver`: the strings of the points over a family of indices.
* `ComparisonTheorems.TCPresentation.restrictStringsIso`: restriction of points is composition of strings.
-/

universe w v u v' u'

open CategoryTheory Bicategory

noncomputable section

namespace ComparisonTheorems.TCPresentation

section Map

variable {E : Type u} [Bicategory.{w, v} E] {E' : Type u'} [Bicategory.{w, v'} E']

/-- A pseudofunctor respects associative composites. -/
theorem map_associator_eq (F : E ⥤ᵖ E') {x y z t : E} {f : x ⟶ y} {g : y ⟶ z} {h : z ⟶ t}
    {p : x ⟶ z} {q : y ⟶ t} {s : x ⟶ t} {c₁ : f ≫ g ⟶ p} {c₂ : p ≫ h ⟶ s} {c₃ : g ≫ h ⟶ q}
    {c₄ : f ≫ q ⟶ s} (H : c₁ ▷ h ≫ c₂ = (α_ f g h).hom ≫ f ◁ c₃ ≫ c₄) :
    ((F.mapComp f g).inv ≫ F.map₂ c₁) ▷ F.map h ≫ (F.mapComp p h).inv ≫ F.map₂ c₂ =
      (α_ _ _ _).hom ≫ F.map f ◁ ((F.mapComp g h).inv ≫ F.map₂ c₃) ≫ (F.mapComp f q).inv ≫
        F.map₂ c₄ := by
  have H' := congrArg F.map₂ H
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_associator, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.cancel_iso_hom_left] at H'
  rw [comp_whiskerRight_assoc, H', whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- A pseudofunctor respects composites with units on the left. -/
theorem map_leftUnitor_eq (F : E ⥤ᵖ E') {x y : E} {f : x ⟶ y} {u : x ⟶ x} {ε : 𝟙 x ⟶ u}
    {c : u ≫ f ⟶ f} (H : ε ▷ f ≫ c = (λ_ f).hom) :
    ((F.mapId x).inv ≫ F.map₂ ε) ▷ F.map f ≫ (F.mapComp u f).inv ≫ F.map₂ c = (λ_ _).hom := by
  have H' := congrArg F.map₂ H
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_left_unitor, Category.assoc, Iso.cancel_iso_hom_left] at H'
  rw [comp_whiskerRight_assoc, H', ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp]

/-- A pseudofunctor respects composites with units on the right. -/
theorem map_rightUnitor_eq (F : E ⥤ᵖ E') {x y : E} {f : x ⟶ y} {u : y ⟶ y} {ε : 𝟙 y ⟶ u}
    {c : f ≫ u ⟶ f} (H : f ◁ ε ≫ c = (ρ_ f).hom) :
    F.map f ◁ ((F.mapId y).inv ≫ F.map₂ ε) ≫ (F.mapComp f u).inv ≫ F.map₂ c = (ρ_ _).hom := by
  have H' := congrArg F.map₂ H
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_right_unitor, Category.assoc, Iso.cancel_iso_hom_left] at H'
  rw [whiskerLeft_comp_assoc, H', ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
    Category.id_comp]

/-- A pseudofunctor respects squares of 2-cells between composites. -/
theorem map_comp_square (F : E ⥤ᵖ E') {x y z : E} {f f' : x ⟶ y} {g g' : y ⟶ z} {p p' : x ⟶ z}
    {α : f ⟶ f'} {β : g ⟶ g'} {γ : p ⟶ p'} {c : f ≫ g ⟶ p} {c' : f' ≫ g' ⟶ p'}
    (H : c ≫ γ = (α ▷ g ≫ f' ◁ β) ≫ c') :
    ((F.mapComp f g).inv ≫ F.map₂ c) ≫ F.map₂ γ =
      (F.map₂ α ▷ F.map g ≫ F.map f' ◁ F.map₂ β) ≫ (F.mapComp f' g').inv ≫ F.map₂ c' := by
  rw [Category.assoc, ← PrelaxFunctor.map₂_comp, H, PrelaxFunctor.map₂_comp,
    PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_whisker_left]
  simp

/-- The image of a filled string under a pseudofunctor. -/
def FilledStr.map (F : E ⥤ᵖ E') {n : ℕ} {a : Fin (n + 1) → E} (T : FilledStr a) :
    FilledStr fun i => F.obj (a i) where
  arrow h := F.map (T.arrow h)
  comp h h' := (F.mapComp _ _).symm ≪≫ F.map₂Iso (T.comp h h')
  unit i := (F.mapId _).symm ≪≫ F.map₂Iso (T.unit i)
  comp_assoc h h' h'' := map_associator_eq F (T.comp_assoc h h' h'')
  unit_comp h := map_leftUnitor_eq F (T.unit_comp h)
  comp_unit h := map_rightUnitor_eq F (T.comp_unit h)

end Map

open Canon
open Published3.Links.CollagePoint (ofCell)

variable {k : Type w} [Field k] {N r q s : ℕ} {B : Collage k (Fin (N + 1))}

/-- An index of a collage as an object of the bicategory that the collage is. -/
abbrev node (B : Collage k (Fin (N + 1))) (i : Fin (N + 1)) : Published3.Links.CollagePoint B :=
  ⟨i⟩

/-- A point of a collage over a family of indices as a filled string in the bicategory that the
collage is. -/
def pointStr (c : Fin (r + 1) →o Fin (N + 1)) (p : CollagePoint (B.restrict c)) :
    FilledStr fun i => node B (c i) where
  arrow {i j} h := (ofCell (node B (c i)) (node B (c j)) (c.monotone h)).obj (p.cell i j h)
  comp h h' := (ofCell _ _ _).mapIso (p.compIso h h')
  unit i := (ofCell _ _ _).mapIso (p.unitIso i)
  comp_assoc h h' h'' := p.compIso_assoc h h' h''
  unit_comp h := p.compIso_lu h
  comp_unit h := p.compIso_ru h

variable {E : Type u} [Bicategory.{w, v} E] (F : Published3.Links.CollagePoint B ⥤ᵖ E)

/-- The strings of the 1-cells of `E` to which the cells of the points of a collage over consecutive
indices are mapped. -/
def stringsOver (c : Fin (r + 1) →o Fin (N + 1)) :
    CollagePoint (B.restrict c) ⥤ Str fun i => F.obj (node B (c i)) :=
  Functor.pi' fun t => cellFunctor (B.restrict c) t.castSucc t.succ Fin.castSucc_lt_succ.le ⋙
    ofCell (node B _) (node B _) _ ⋙ F.mapFunctor _ _

/-- The composites of the string of a point over the intervals of a monotone map form the string of
the restricted point. -/
def restrictStringsIso (c : Fin (r + 1) →o Fin (N + 1)) (t : Fin (q + 1) →o Fin (r + 1)) :
    stringsOver F c ⋙ Str.coarsen _ t ≅
      restrictPoints (B.restrict c) t ⋙ stringsOver F (c.comp t) :=
  NatIso.ofComponents (fun p => ((pointStr c p).map F).coarsenIso t) fun {p p'} φ =>
    funext fun _ => FilledStr.mapHom_composeIso (T := (pointStr c p).map F)
      (T' := (pointStr c p').map F) (fun {i j} h => F.map₂ ((ofCell _ _ _).map (φ.app i j h)))
      (fun h h' => map_comp_square F (φ.comp_comm h h'))
      (fun i => (Category.assoc _ _ _).trans (congrArg _
        ((F.map₂_comp _ _).symm.trans (congrArg F.map₂ (φ.unit_comm i))))) _

/-- The composites of the string of a point over the intervals of a monotone map form the string of
the restricted point; the families of indices are prescribed. -/
def restrictStringsTo {c : Fin (r + 1) →o Fin (N + 1)} {c' : Fin (q + 1) →o Fin (N + 1)}
    {t : Fin (q + 1) →o Fin (r + 1)} : ∀ (h : c.comp t = c')
    (h' : (fun i => F.obj (node B (c i))) ∘ t = fun i => F.obj (node B (c' i))),
    stringsOver F c ⋙ Str.restrict t h' ≅ restrictTo B t h ⋙ stringsOver F c'
  | rfl, _ => restrictStringsIso F c t

/-- The identifications of the composites of the string of a point with the string of the restricted
point are compatible with composition. -/
theorem restrictStringsTo_comp {c : Fin (r + 1) →o Fin (N + 1)} {c' : Fin (q + 1) →o Fin (N + 1)}
    {c'' : Fin (s + 1) →o Fin (N + 1)} {t : Fin (q + 1) →o Fin (r + 1)}
    {v : Fin (s + 1) →o Fin (q + 1)} {u : Fin (s + 1) →o Fin (r + 1)} (h : c.comp t = c')
    (h₁ : (fun i => F.obj (node B (c i))) ∘ t = fun i => F.obj (node B (c' i)))
    (h' : c'.comp v = c'')
    (h₂ : (fun i => F.obj (node B (c' i))) ∘ v = fun i => F.obj (node B (c'' i)))
    (e : t.comp v = u) (h'' : c.comp u = c'')
    (h₃ : (fun i => F.obj (node B (c i))) ∘ u = fun i => F.obj (node B (c'' i)))
    (p : CollagePoint (B.restrict c)) :
    (Str.restrictComp h₁ h₂ h₃ e).hom.app ((stringsOver F c).obj p) ≫
        (restrictStringsTo F h'' h₃).hom.app p =
      (Str.restrict v h₂).map ((restrictStringsTo F h h₁).hom.app p) ≫
        (restrictStringsTo F h' h₂).hom.app ((restrictTo B t h).obj p) ≫
          (stringsOver F c'').map ((eqToIso (restrictTo_comp B h h' e h'')).hom.app p) := by
  subst h h' e
  have h := ((pointStr c p).map F).coarsenComp_comp_coarsenIso t v
  refine h.trans (congrArg (_ ≫ ·) ?_)
  have h' := (stringsOver F (c.comp (t.comp v))).map_id ((restrictTo B (t.comp v) rfl).obj p)
  exact ((congrArg (_ ≫ ·) h').trans (Category.comp_id _)).symm

end ComparisonTheorems.TCPresentation
