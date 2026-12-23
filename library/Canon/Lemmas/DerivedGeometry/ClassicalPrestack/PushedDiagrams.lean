import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration

/-!
# Pushed diagrams of points of a prestack in groupoids

Points reached by morphisms from those of a diagram form a diagram again, over any compatible
diagram of their algebras.  Two diagrams of points over one diagram of algebras are a diagram of
pairs.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.pushed`, with `toPushed`: the pushed diagram.
* `DerivedGeometry.ClassicalPrestack.prodDiagram`: the diagram of pairs.
-/

universe u v w

open CategoryTheory

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {V W : ClassicalPrestack k} {D : Type w} [Category.{v} D]

section Pushed

variable (F : D ⥤ V.obj) {P : D → V.obj} (a : ∀ d, F.obj d ⟶ P d)
  (b : ∀ {d e : D}, (d ⟶ e) → (V.p.obj (P d) ⟶ V.p.obj (P e)))
  (h : ∀ {d e : D} (f : d ⟶ e), V.p.map (a d) ≫ b f = V.p.map (F.map f ≫ a e))

/-- The map of pushed points under a map of points. -/
def pushedMap {d e : D} (f : d ⟶ e) : P d ⟶ P e :=
  (V.existsUnique_factor (a d) (F.map f ≫ a e) (b f) (h f)).choose

/-- It lies over the given map of algebras. -/
theorem map_pushedMap {d e : D} (f : d ⟶ e) : V.p.map (pushedMap F a b h f) = b f :=
  (V.existsUnique_factor (a d) (F.map f ≫ a e) (b f) (h f)).choose_spec.1.1

/-- It commutes with the map of points. -/
theorem comp_pushedMap {d e : D} (f : d ⟶ e) :
    a d ≫ pushedMap F a b h f = F.map f ≫ a e :=
  (V.existsUnique_factor (a d) (F.map f ≫ a e) (b f) (h f)).choose_spec.1.2

/-- A map with these two properties is the map of pushed points. -/
theorem eq_pushedMap {d e : D} (f : d ⟶ e) {χ : P d ⟶ P e} (h₁ : V.p.map χ = b f)
    (h₂ : a d ≫ χ = F.map f ≫ a e) : χ = pushedMap F a b h f :=
  (V.existsUnique_factor (a d) (F.map f ≫ a e) (b f) (h f)).choose_spec.2 χ ⟨h₁, h₂⟩

variable (hid : ∀ d, b (𝟙 d) = 𝟙 _)
  (hcomp : ∀ {d e c : D} (f : d ⟶ e) (g : e ⟶ c), b (f ≫ g) = b f ≫ b g)

/-- **The diagram of pushed points.** -/
def pushed : D ⥤ V.obj where
  obj := P
  map := pushedMap F a b h
  map_id d := (eq_pushedMap F a b h _ ((V.p.map_id _).trans (hid d).symm)
    (by rw [Category.comp_id, F.map_id, Category.id_comp])).symm
  map_comp f g := (eq_pushedMap F a b h _
    (by rw [V.p.map_comp, map_pushedMap, map_pushedMap, hcomp])
    (by rw [← Category.assoc, comp_pushedMap, Category.assoc, comp_pushedMap, F.map_comp,
      Category.assoc])).symm

/-- The points map to the pushed points. -/
def toPushed : F ⟶ pushed F a b h hid hcomp where
  app := a
  naturality _ _ f := (comp_pushedMap F a b h f).symm

end Pushed

/-- **A diagram of pairs** of points over the same algebras. -/
def prodDiagram (F : D ⥤ V.obj) (G : D ⥤ W.obj) (h : F ⋙ V.p = G ⋙ W.p) : D ⥤ (V.prod W).obj where
  obj d :=
    { fst := F.obj d
      snd := G.obj d
      iso := eqToIso (Functor.congr_obj h d)
      isHomLift := IsHomLift.of_fac' (𝟭 _) _ _ rfl (Functor.congr_obj h d).symm
        ((Category.id_comp _).trans (Category.id_comp _)).symm }
  map f :=
    { fst := F.map f
      snd := G.map f
      w := by
        have e := Functor.congr_hom h f
        simp only [Functor.comp_map] at e
        change V.p.map (F.map f) ≫ eqToHom (Functor.congr_obj h _) =
          eqToHom (Functor.congr_obj h _) ≫ W.p.map (G.map f)
        simp [e] }
  map_id _ := FiberProductPoint.Hom.ext (F.map_id _) (G.map_id _)
  map_comp _ _ := FiberProductPoint.Hom.ext (F.map_comp _ _) (G.map_comp _ _)

end DerivedGeometry.ClassicalPrestack

end
