import Canon.CobordismLow.DimensionTwo.Proofs.Universal.Configuration
import Canon.CobordismLurie.HomotopyBicategory.Proofs.DiagramReading

/-!
# Composites of a Segal diagram read in a marked space

For a Segal diagram read in a marked space, the comparison of a composite with the composite of
edges is natural in each morphism and reads folding along any 2-simplex of a labelled simplex as
the bracket of that triangle in the simplex of the object.

## Main results

* `CobordismLurie.HomotopyBicategory.bracket_congr_triangle`: brackets depend only on triangles.
* `DiagramReading.comp_left`, `DiagramReading.comp_right`: naturality in each morphism.
* `DiagramReading.comp_fold`: folding is read as a bracket.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace CobordismLurie.HomotopyBicategory

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c : MarkedBicat h}
  {f : MarkedArr h a b} {g : MarkedArr h b c} {N M : ℕ} {ω : levelPoint W N} {ω' : levelPoint W M}

/-- The bracket of a triangle only depends on the triangle. -/
theorem bracket_congr_triangle {i j k : Fin (N + 1)} {i' j' k' : Fin (M + 1)} (hij : i ≤ j)
    (hjk : j ≤ k) (hij' : i' ≤ j') (hjk' : j' ≤ k')
    (e : triangleOf W ω' i' j' k' = triangleOf W ω i j k)
    (e₀₁ : edgeOf W ω' i' j' = edgeOf W ω i j) (e₁₂ : edgeOf W ω' j' k' = edgeOf W ω j k)
    (e₀₂ : edgeOf W ω' i' k' = edgeOf W ω i k)
    (α : h.isPinned.Cell (edgeOf W ω i j) f.edge) (β : h.isPinned.Cell (edgeOf W ω j k) g.edge) :
    bracket hij' hjk' (eqToHom (congrArg HoPoint.mk e₀₁) ≫ α)
        (eqToHom (congrArg HoPoint.mk e₁₂) ≫ β) =
      eqToHom (congrArg HoPoint.mk e₀₂) ≫ bracket hij hjk α β := by
  have key : paste h.isPinned hij' hjk' hij hjk (eqToHom (congrArg HoPoint.mk e₀₁))
      (eqToHom (congrArg HoPoint.mk e₁₂)) = eqToHom (congrArg HoPoint.mk e₀₂) := by
    rw [paste_eq_face h.isPinned (eqToHom (congrArg HoPoint.mk e)) (face_eqToHom _ _ _ _ e)
      (face_eqToHom _ _ _ _ e)]
    exact face_eqToHom _ _ _ _ e
  rw [← key, paste_bracket]

/-- The bracket of identifications of a triangle, read in another copy of the triangle. -/
theorem bracket_eqToHom {i j k : Fin (N + 1)} {i' j' k' : Fin (M + 1)} (hij : i ≤ j)
    (hjk : j ≤ k) (hij' : i' ≤ j') (hjk' : j' ≤ k')
    (e : triangleOf W ω' i' j' k' = triangleOf W ω i j k) {p q r : HoPoint (h.isPinned.segal 1)}
    (u₁ : (⟨edgeOf W ω' i' j'⟩ : HoPoint (h.isPinned.segal 1)) = p) (v₁ : p = f.point)
    (u₂ : (⟨edgeOf W ω' j' k'⟩ : HoPoint (h.isPinned.segal 1)) = q) (v₂ : q = g.point)
    (u₀ : (⟨edgeOf W ω' i' k'⟩ : HoPoint (h.isPinned.segal 1)) = r)
    (a₁ : (⟨edgeOf W ω i j⟩ : HoPoint (h.isPinned.segal 1)) = f.point)
    (a₂ : (⟨edgeOf W ω j k⟩ : HoPoint (h.isPinned.segal 1)) = g.point)
    (w : r = (⟨edgeOf W ω i k⟩ : HoPoint (h.isPinned.segal 1))) :
    inv (eqToHom u₀) ≫ bracket hij' hjk' (eqToHom u₁ ≫ eqToHom v₁) (eqToHom u₂ ≫ eqToHom v₂) =
      eqToHom w ≫ bracket hij hjk (eqToHom a₁) (eqToHom a₂) := by
  subst u₁ u₂ u₀
  have t₀₁ : edgeOf W ω' i' j' = edgeOf W ω i j :=
    (IsPinned.levelMap_δ_two _ i' j' k').symm.trans
      ((congrArg (levelMap _) e).trans (IsPinned.levelMap_δ_two _ _ _ _))
  have t₁₂ : edgeOf W ω' j' k' = edgeOf W ω j k :=
    (IsPinned.levelMap_δ_zero _ hij' hjk').symm.trans
      ((congrArg (levelMap _) e).trans (IsPinned.levelMap_δ_zero _ hij hjk))
  have t₀₂ : edgeOf W ω' i' k' = edgeOf W ω i k := congrArg HoPoint.point w
  simp only [eqToHom_refl, IsIso.inv_id, Category.id_comp]
  rw [← bracket_congr_triangle hij hjk hij' hjk' e t₀₁ t₁₂ t₀₂, eqToHom_trans,
    eqToHom_trans]

section Diagram

open LabelledSimplex CategoryTheory.Prod

variable {O : Type u} {P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{u, u}} (R : DiagramReading P h)

namespace DiagramReading

variable (hP : IsSegalDiagram P)

/-- The comparison is natural in the second arrow. -/
theorem comp_left {a b c : O} (x : level P (pair a b)) {y y' : level P (pair b c)}
    (ψ : y ⟶ y') :
    asCell ((R.hom a c).map ((hP.compFunctor a b c).map (𝟙 x ×ₘ ψ))) ≫
        asCell (R.comp hP x y').hom =
      asCell (R.comp hP x y).hom ≫
        horCell (𝟙 ((R.hom a b).obj x).point) (asCell ((R.hom b c).map ψ)) := by
  rw [R.comp_naturality hP, CategoryTheory.Functor.map_id (R.hom a b) x, asCell_id]

/-- The comparison is natural in the first arrow. -/
theorem comp_right {a b c : O} {x x' : level P (pair a b)} (φ : x ⟶ x')
    (y : level P (pair b c)) :
    asCell ((R.hom a c).map ((hP.compFunctor a b c).map (φ ×ₘ 𝟙 y))) ≫
        asCell (R.comp hP x' y).hom =
      asCell (R.comp hP x y).hom ≫
        horCell (asCell ((R.hom a b).map φ)) (𝟙 ((R.hom b c).obj y).point) := by
  rw [R.comp_naturality hP, CategoryTheory.Functor.map_id (R.hom b c) y, asCell_id]

omit hP in
/-- An edge of a labelled simplex is the edge between the positions of its vertices. -/
theorem edge_eq_mkOfLe {t : LabelledSimplex O} {a b : O} (e : pair a b ⟶ t) :
    e.1 = SimplexCategory.mkOfLe (pos e 0) (pos e 0 ⊔ pos e 1) le_sup_left := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q => ?_))
  have h₁ : pos e 0 ≤ pos e 1 := e.1.toOrderHom.monotone (Fin.zero_le _)
  fin_cases q
  · rfl
  · exact (sup_of_le_right h₁).symm

omit hP in
/-- An edge of the simplex of an object is the edge of its image. -/
theorem edgeOf_functor {t : LabelledSimplex O} {a b : O} (e : pair a b ⟶ t) (x : level P t) :
    edgeOf W ((R.real t).obj x).point (pos e 0) (pos e 1) =
      ((R.hom a b).obj ((pr P e).obj x)).edge := by
  refine Eq.trans ?_ (congrArg HoPoint.point (Functor.congr_obj (R.natural e) x)).symm
  exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋t.len⦌ => levelMap θ ((R.real t).obj x).point)
    (edge_eq_mkOfLe e).symm

/-- The cell from an edge of the simplex of an object to the image of that edge. -/
noncomputable def edgeSide {t : LabelledSimplex O} {a b : O} (e : pair a b ⟶ t) (x : level P t) :
    h.isPinned.Cell (edgeOf W ((R.real t).obj x).point (pos e 0) (pos e 1))
      ((R.hom a b).obj ((pr P e).obj x)).edge :=
  eqToHom (congrArg HoPoint.mk (R.edgeOf_functor e x))

instance {t : LabelledSimplex O} {a b : O} (e : pair a b ⟶ t) (x : level P t) :
    IsIso (R.edgeSide e x) :=
  inferInstanceAs (IsIso (eqToHom _))

omit hP in
/-- The functors on morphisms keep identifications. -/
theorem asCell_map_eqToHom {a b : O} {x y : level P (pair a b)} (e : x = y) :
    asCell ((R.hom a b).map (eqToHom e)) =
      eqToHom (congrArg (fun z => ((R.hom a b).obj z).point) e) := by
  subst e
  exact (R.hom a b).map_id x

omit hP in
/-- The sides of a triangle reading are identifications. -/
theorem reading_cells {a b c : O} (x : level P (triple a b c)) :
    (R.reading a b c).firstCell x = eqToHom (congrArg (fun F => F.obj x)
        (R.natural (edge₀₁ a b c)).symm) ∧
      (R.reading a b c).secondCell x = eqToHom (congrArg (fun F => F.obj x)
        (R.natural (edge₁₂ a b c)).symm) ∧
      (R.reading a b c).longCell x = eqToHom (congrArg (fun F => F.obj x)
        (R.natural (edge₀₂ a b c)).symm) :=
  ⟨eqToHom_app (R.natural (edge₀₁ a b c)).symm x, eqToHom_app (R.natural (edge₁₂ a b c)).symm x,
    eqToHom_app (R.natural (edge₀₂ a b c)).symm x⟩

/-- The comparison of the composite of the two short edges of a triangle. -/
theorem comp_pair {a b c : O} (x : level P (triple a b c)) :
    asCell (R.comp hP ((pr P (edge₀₁ a b c)).obj x) ((pr P (edge₁₂ a b c)).obj x)).hom =
      asCell ((R.hom a c).map ((hP.pairIso a b c).hom.app x)) ≫
        inv ((R.reading a b c).longCell x) ≫
          bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide)
            ((R.reading a b c).firstCell x) ((R.reading a b c).secondCell x) := by
  have := hP.isEquivalence_pairFunctor a b c
  let E := (IsSegalDiagram.pairFunctor P a b c).asEquivalence
  have hε : E.functor.map (E.unitIso.inv.app x) = E.counitIso.hom.app (E.functor.obj x) := by
    exact (E.counit_app_functor x).symm
  have e : (hP.pairIso a b c).hom.app x = (pr P (edge₀₂ a b c)).map (E.unitIso.inv.app x) := by
    refine Eq.trans ?_ (Category.comp_id _)
    refine Eq.trans ?_ (Category.id_comp _)
    rfl
  rw [e]
  refine ((R.reading a b c).compComparison_eq (lift := E.inverse) E.counitIso
    (x := E.functor.obj x) (t := x) (E.unitIso.inv.app x) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (congrArg Prod.fst hε))
    ((Category.comp_id _).trans (congrArg Prod.snd hε))).trans ?_
  refine congrArg (_ ≫ ·) ?_
  refine (congrArg (_ ≫ ·) ((congrArg₂ horCell (congrArg asCell ((R.hom a b).map_id _))
    (congrArg asCell ((R.hom b c).map_id _))).trans (horCell_id _ _))).trans ?_
  exact Category.comp_id _

/-- Folding along a 2-simplex of a labelled simplex is read as the bracket of that triangle. -/
theorem comp_fold {t : LabelledSimplex O} {a b c : O} {ea : pair a b ⟶ t} {eb : pair b c ⟶ t}
    {ec : pair a c ⟶ t} (s : TriangleOn ea eb ec) {V : level P t} {x : level P (pair a b)}
    {y : level P (pair b c)} (ix : x ⟶ (pr P ea).obj V) (iy : y ⟶ (pr P eb).obj V)
    (hij : pos ec 0 ≤ pos ea 1) (hjk : pos ea 1 ≤ pos ec 1) :
    asCell (R.comp hP x y).hom ≫
        horCell (asCell ((R.hom a b).map ix)) (asCell ((R.hom b c).map iy)) =
      asCell ((R.hom a c).map (hP.fold s ix iy)) ≫ inv (R.edgeSide ec V) ≫
        bracket hij hjk
          (eqToHom (congrArg HoPoint.mk
              (congrArg (fun i => edgeOf W _ i (pos ea 1)) s.values.1)) ≫ R.edgeSide ea V)
          (eqToHom (congrArg HoPoint.mk (congrArg₂ (fun i j => edgeOf W _ i j) s.values.2.1.symm
            s.values.2.2)) ≫ R.edgeSide eb V) := by
  rw [← R.comp_naturality hP ix iy, IsSegalDiagram.fold, Functor.map_comp, asCell_comp,
    Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  clear ix iy
  have hS := R.natural s.map
  let S := (pr P s.map).obj V
  have ha : (pr P ea).obj V = (pr P (edge₀₁ a b c)).obj S :=
    Functor.congr_obj (IsSegalDiagram.pr_comp _ _ s.fst_eq) V
  have hb : (pr P eb).obj V = (pr P (edge₁₂ a b c)).obj S :=
    Functor.congr_obj (IsSegalDiagram.pr_comp _ _ s.snd_eq) V
  have transport : ∀ {x x' : level P (pair a b)} {y y' : level P (pair b c)} (e₁ : x = x')
      (e₂ : y = y'), asCell (R.comp hP x y).hom =
        eqToHom (congrArg₂ (fun p q => ((R.hom a c).obj
            ((hP.compFunctor a b c).obj (p, q))).point) e₁ e₂) ≫
          asCell (R.comp hP x' y').hom ≫
            horCell (eqToHom (congrArg (fun z => ((R.hom a b).obj z).point) e₁.symm))
              (eqToHom (congrArg (fun z => ((R.hom b c).obj z).point) e₂.symm)) := by
    intro x x' y y' e₁ e₂
    subst e₁ e₂
    simp only [eqToHom_refl, horCell_id, Category.comp_id, Category.id_comp]
  rw [transport ha hb, R.comp_pair hP]
  simp only [IsSegalDiagram.splitIso, IsSegalDiagram.cmp, Iso.trans_hom, NatTrans.comp_app,
    eqToIso.hom, eqToHom_app, Iso.symm_hom, eqToIso.inv, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.map_comp, asCell_comp, asCell_map_eqToHom, Category.assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  rw [bracket_horCell]
  obtain ⟨e₁, e₂, e₃⟩ := R.reading_cells S
  simp only [e₁, e₂, e₃, eqToHom_trans, inv_eqToHom, edgeSide, eqToHom_trans_assoc]
  have eω : ((R.real (triple a b c)).obj S).point =
      levelMap s.map.1 ((R.real t).obj V).point :=
    congrArg HoPoint.point (Functor.congr_obj hS V)
  have hθ : s.map.1 = SimplexCategory.mkOfLeComp (pos ec 0) (pos ec 0 ⊔ pos ea 1)
      (pos ec 0 ⊔ pos ea 1 ⊔ pos ec 1) le_sup_left le_sup_left := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q => ?_))
    fin_cases q
    · exact congrArg (fun f : pair a c ⟶ t => pos f 0) s.long_eq
    · exact (congrArg (fun f : pair a b ⟶ t => pos f 1) s.fst_eq).trans (sup_of_le_right hij).symm
    · refine (congrArg (fun f : pair a c ⟶ t => pos f 1) s.long_eq).trans ?_
      exact ((congrArg (· ⊔ pos ec 1) (sup_of_le_right hij)).trans (sup_of_le_right hjk)).symm
  have tri : triangleOf W ((R.real (triple a b c)).obj S).point 0 1 2 =
      triangleOf W ((R.real t).obj V).point (pos ec 0) (pos ea 1) (pos ec 1) :=
    (triangleOf_self _).trans (eω.trans (congrArg (fun θ => levelMap θ _) hθ))
  have ev := s.values
  have p₁ : edgeOf W ((R.real t).obj V).point (pos ec 0) (pos ea 1) =
      ((R.hom a b).obj ((pr P ea).obj V)).edge := by
    rw [ev.1]; exact R.edgeOf_functor ea V
  have p₂ : edgeOf W ((R.real t).obj V).point (pos ea 1) (pos ec 1) =
      ((R.hom b c).obj ((pr P eb).obj V)).edge := by
    rw [← ev.2.1, ev.2.2]; exact R.edgeOf_functor eb V
  exact bracket_eqToHom hij hjk _ _ tri _ _ _ _ _ (congrArg HoPoint.mk p₁) (congrArg HoPoint.mk p₂)
    _

end DiagramReading

end Diagram

end CobordismLurie.HomotopyBicategory
