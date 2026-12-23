import Canon.CobordismLurie.HomotopyBicategory.Proofs.DiagramComposites
import Canon.CobordismLurie.HomotopyBicategory.Proofs.UnitorCells

/-!
# Units of a Segal diagram read in a marked space

For a Segal diagram read in a marked space the unit at a label, the degenerate edge on the chosen
object, is isomorphic to the identity edge of the mark, and the comparison of composites carries
the unitors of the diagram to those of the homotopy bicategory of the marked space.

## Main definitions and results

* `DiagramReading.unit`: the comparison of units.
* `DiagramReading.map_leftIso`, `DiagramReading.map_rightIso`: the unitors agree.
* `DiagramReading.exists_bracket_leftIso`, `DiagramReading.exists_bracket_rightIso`: each of them
  as a bracket with a degenerate side.
-/

universe u

open CategoryTheory CategoryTheory.Prod Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace CobordismLurie.HomotopyBicategory

open LabelledSimplex
open IsSegalDiagram hiding assocIso assocIso_naturality

variable {W : SimplicialObject (SimplicialObject SSet.{u})}

/-- An identification before a cell does not change its arrow. -/
theorem arrow_eqToHom_comp_cell {a : ℕ} {hW : IsPinned W} {p q r : HoPoint (hW.segal a)}
    (e : p = q) (f : q ⟶ r) : HoPoint.arrow (eqToHom e ≫ f) = HoPoint.arrow f := by
  subst e
  rw [eqToHom_refl, Category.id_comp]

namespace DiagramReading

variable {O S : Type u} {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ}
  {P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{u, u}} (R : DiagramReading P h) (hP : IsSegalDiagram P)
  (base : ∀ a : O, level P (point a)) {a b : O} {t : LabelledSimplex O}

omit hP in
/-- The chosen point at a label has the mark of the label. -/
theorem markOf_real_base (a : O) :
    markOf σ ((R.real (point a)).obj (base a)).point = (R.mark a).mark :=
  (congrArg (markOf σ) (levelMap_const_self _)).symm.trans (R.marks (point a) (base a) (0 : Fin 1))

omit hP in
/-- The degenerate edge on a point is the edge of its image along the degeneracy. -/
theorem levelMap_σ_real (a : O) (v : level P (point a)) :
    levelMap (SimplexCategory.σ (0 : Fin 1)) ((R.real (point a)).obj v).point =
      ((R.hom a a).obj ((pr P (degen a)).obj v)).edge :=
  (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => levelMap θ ((R.real (point a)).obj v).point)
    (show SimplexCategory.σ (0 : Fin 1) = (degen a).1 by ext q; fin_cases q <;> rfl)).trans
    (congrArg HoPoint.point (Functor.congr_obj (R.natural (degen a)) v).symm)

/-- The comparison of units. -/
noncomputable def unit (a : O) :
    (R.hom a a).obj (unitObj base a) ≅ idArr (R.mark a) :=
  isoOfCell (unitIso (R.levelMap_σ_real a (base a)) (R.markOf_real_base base a))

omit hP in
/-- The arrow of the image of the image of a morphism is the image of its arrow. -/
theorem arrow_hom_map {A B : level P t} (f : pair a b ⟶ t) (φ : A ⟶ B) :
    HoPoint.arrow (asCell ((R.hom a b).map ((pr P f).map φ))) =
      (HoPoint.arrow ((R.real t).map φ)).map (W.map f.1.op) := by
  refine (congrArg HoPoint.arrow (Functor.congr_hom (R.natural f) φ)).trans ?_
  refine (arrow_eqToHom_comp_cell (hW := h.isPinned) _ _).trans ?_
  have e : ∀ {p q r : HoPoint (h.isPinned.segal 1)} (f : p ⟶ q) (e : q = r),
      HoPoint.arrow (f ≫ eqToHom e) = HoPoint.arrow f := by
    intro p q r f e
    subst e
    simp
  exact e _ _

/-- The degenerate side followed by the comparison of units is the unit cell. -/
theorem edgeSide_baseIso {A : level P t} (w : point a ⟶ t) {i : Fin (t.len + 1)}
    (hi : pos w 0 = i) {x : HoPoint (h.isPinned.segal 1)}
    (e : (⟨edgeOf W ((R.real t).obj A).point i i⟩ : HoPoint (h.isPinned.segal 1)) = x)
    (e' : x = ((R.hom a a).obj ((pr P (degen a ≫ w)).obj A)).point)
    (hm : markAt σ ((R.real t).obj A).point i = (R.mark a).mark) :
    eqToHom e ≫ eqToHom e' ≫
      asCell ((R.hom a a).map (hP.baseIso base w A).inv) ≫ asCell (R.unit base a).hom =
        unitCell ((R.real t).obj A).point i hm := by
  subst hi e
  let v := (pr P w).obj A
  have hA : (pr P (degen a ≫ w)).obj A = (pr P (degen a)).obj v :=
    Functor.congr_obj (pr_comp (degen a) w rfl) A
  have hv : levelMap (SimplexCategory.σ (0 : Fin 1)) ((R.real (point a)).obj v).point =
      edgeOf W ((R.real t).obj A).point (pos w 0) (pos w 0) :=
    (R.levelMap_σ_real a v).trans ((congrArg (fun B => ((R.hom a a).obj B).edge) hA).symm.trans
      (congrArg HoPoint.point e').symm)
  have e₁ : eqToHom e' ≫ asCell ((R.hom a a).map (hP.baseIso base w A).inv) =
      h.isPinned.face _ hv (R.levelMap_σ_real a (base a))
        ((R.real (point a)).map (hP.zeroIso (base a) v).inv) := by
    apply HoPoint.arrow_injective
    rw [arrow_eqToHom_comp_cell (hW := h.isPinned)]
    refine Eq.trans ?_ (h.isPinned.arrow_face _ _ _ _).symm
    rw [show (hP.baseIso base w A).inv = eqToHom hA ≫
        (pr P (degen a)).map (hP.zeroIso (base a) v).inv by
      simp [IsSegalDiagram.baseIso, IsSegalDiagram.cmp, eqToHom_app, v],
      Functor.map_comp, asCell_comp, R.asCell_map_eqToHom]
    refine (arrow_eqToHom_comp_cell (hW := h.isPinned) _ _).trans ((R.arrow_hom_map _ _).trans ?_)
    refine congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => HoArrow.map (W.map θ.op) _) ?_
    ext q
    fin_cases q <;> rfl
  rw [eqToHom_refl, Category.id_comp, ← Category.assoc, e₁]
  exact degenerate_comp_unitIso (hm := R.markOf_real_base base a) hv _ hm

/-- The bracket of the degenerate triangle on the source, followed by the left unitor. -/
theorem bracket_unitLeft (x : level P (pair a b)) :
    asCell ((R.hom a b).map (idIso.app x).hom) ≫ inv (R.edgeSide (𝟙 (pair a b)) x) ≫
      bracket (i := (0 : Fin 2)) (j := (0 : Fin 2)) (k := (1 : Fin 2)) le_rfl (Fin.zero_le _)
        (eqToHom rfl ≫ R.edgeSide (degen a ≫ (pair a b).vertex 0) x)
        (eqToHom rfl ≫ R.edgeSide (𝟙 (pair a b)) x) ≫
      horCell (asCell ((R.hom a a).map (hP.baseIso base ((pair a b).vertex 0) x).inv) ≫
          asCell (R.unit base a).hom)
        (asCell ((R.hom a b).map (idIso.app x).inv)) ≫
      (leftUnitorIso ((R.hom a b).obj x)).hom = 𝟙 _ := by
  have hid : x = (pr P (𝟙 (pair a b))).obj x :=
    Functor.congr_obj (congrArg Cat.Hom.toFunctor (P.map_id (op (pair a b)))).symm x
  rw [show idIso.app x = eqToIso hid from Iso.ext (eqToHom_app _ x), eqToIso.hom, eqToIso.inv,
    R.asCell_map_eqToHom, R.asCell_map_eqToHom]
  simp only [edgeSide, inv_eqToHom]
  refine (congrArg (fun u => eqToHom _ ≫ eqToHom _ ≫ u) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (bracket_horCell _ _ _ _)))).trans ?_
  have hu := R.edgeSide_baseIso hP base ((pair a b).vertex 0) (A := x) (i := (0 : Fin 2)) rfl rfl
    (congrArg HoPoint.mk (R.edgeOf_functor (degen a ≫ (pair a b).vertex 0) x))
    (R.marks (pair a b) x (0 : Fin 2))
  refine (congrArg (fun u => eqToHom _ ≫ eqToHom _ ≫
    (bracket (i := (0 : Fin 2)) (j := (0 : Fin 2)) (k := (1 : Fin 2)) le_rfl (Fin.zero_le _) u _ ≫
      (leftUnitorIso ((R.hom a b).obj x)).hom)) ((Category.assoc _ _ _).trans hu)).trans ?_
  refine (congrArg (fun u => eqToHom _ ≫ eqToHom _ ≫ u)
    (bracket_leftUnitor (f := (R.hom a b).obj x) (Fin.zero_le _)
      (R.marks (pair a b) x (0 : Fin 2)) _)).trans ?_
  exact ((congrArg (fun u => eqToHom _ ≫ eqToHom _ ≫ u) ((congrArg (· ≫ eqToHom _)
    (eqToHom_trans _ _)).trans (eqToHom_trans _ _))).trans ((congrArg (eqToHom _ ≫ ·)
    (eqToHom_trans _ _)).trans (eqToHom_trans _ _))).trans (eqToHom_refl _ _)

/-- The bracket of the degenerate triangle on the target, followed by the right unitor. -/
theorem bracket_unitRight (x : level P (pair a b)) :
    asCell ((R.hom a b).map (idIso.app x).hom) ≫ inv (R.edgeSide (𝟙 (pair a b)) x) ≫
      bracket (i := (0 : Fin 2)) (j := (1 : Fin 2)) (k := (1 : Fin 2)) (Fin.zero_le _) le_rfl
        (eqToHom rfl ≫ R.edgeSide (𝟙 (pair a b)) x)
        (eqToHom rfl ≫ R.edgeSide (degen b ≫ (pair a b).vertex 1) x) ≫
      horCell (asCell ((R.hom a b).map (idIso.app x).inv))
        (asCell ((R.hom b b).map (hP.baseIso base ((pair a b).vertex 1) x).inv) ≫
          asCell (R.unit base b).hom) ≫
      (rightUnitorIso ((R.hom a b).obj x)).hom = 𝟙 _ := by
  have hid : x = (pr P (𝟙 (pair a b))).obj x :=
    Functor.congr_obj (congrArg Cat.Hom.toFunctor (P.map_id (op (pair a b)))).symm x
  rw [show idIso.app x = eqToIso hid from Iso.ext (eqToHom_app _ x), eqToIso.hom, eqToIso.inv,
    R.asCell_map_eqToHom, R.asCell_map_eqToHom]
  simp only [edgeSide, inv_eqToHom]
  refine (congrArg (fun u => eqToHom _ ≫ eqToHom _ ≫ u) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (bracket_horCell _ _ _ _)))).trans ?_
  have hu := R.edgeSide_baseIso hP base ((pair a b).vertex 1) (A := x) (i := (1 : Fin 2)) rfl rfl
    (congrArg HoPoint.mk (R.edgeOf_functor (degen b ≫ (pair a b).vertex 1) x))
    (R.marks (pair a b) x (1 : Fin 2))
  refine (congrArg (fun u => eqToHom _ ≫ eqToHom _ ≫
    (bracket (i := (0 : Fin 2)) (j := (1 : Fin 2)) (k := (1 : Fin 2)) (Fin.zero_le _) le_rfl _ u ≫
      (rightUnitorIso ((R.hom a b).obj x)).hom)) ((Category.assoc _ _ _).trans hu)).trans ?_
  refine (congrArg (fun u => eqToHom _ ≫ eqToHom _ ≫ u)
    (bracket_rightUnitor (f := (R.hom a b).obj x) (Fin.zero_le _)
      (R.marks (pair a b) x (1 : Fin 2)) _)).trans ?_
  exact ((congrArg (fun u => eqToHom _ ≫ eqToHom _ ≫ u) ((congrArg (· ≫ eqToHom _)
    (eqToHom_trans _ _)).trans (eqToHom_trans _ _))).trans ((congrArg (eqToHom _ ≫ ·)
    (eqToHom_trans _ _)).trans (eqToHom_trans _ _))).trans (eqToHom_refl _ _)

/-- The comparison of composites carries left unitors to left unitors. -/
theorem map_leftIso (x : level P (pair a b)) :
    asCell (R.comp hP (unitObj base a) x).hom ≫
        horCell (asCell (R.unit base a).hom) (𝟙 ((R.hom a b).obj x).point) ≫
        (leftUnitorIso ((R.hom a b).obj x)).hom =
      asCell ((R.hom a b).map (hP.leftIso base x).hom) := by
  let w : point a ⟶ pair a b := (pair a b).vertex 0
  let i₀ := hP.baseIso base w x
  let i₁ : x ≅ (pr P (𝟙 (pair a b))).obj x := idIso.app x
  have hu : horCell (asCell ((R.hom a a).map i₀.hom)) (asCell ((R.hom a b).map i₁.hom)) ≫
      horCell (asCell ((R.hom a a).map i₀.inv) ≫ asCell (R.unit base a).hom)
        (asCell ((R.hom a b).map i₁.inv)) = horCell (asCell (R.unit base a).hom) (𝟙 _) := by
    rw [horCell_comp, ← Category.assoc]
    simp only [← asCell_comp, Iso.map_hom_inv_id, asCell_id, Category.id_comp]
  rw [← hu, Category.assoc, ← Category.assoc (asCell (R.comp hP _ x).hom),
    R.comp_fold hP (TriangleOn.unitLeft w (𝟙 (pair a b)) rfl) i₀.hom i₁.hom (Fin.zero_le _)
      (Fin.zero_le _),
    ← hP.leftIso_fold base w rfl (TriangleOn.unitLeft w (𝟙 (pair a b)) rfl) i₁.hom,
    Functor.map_comp,
    asCell_comp]
  simp only [Category.assoc]
  exact (congrArg (_ ≫ ·) (R.bracket_unitLeft hP base x)).trans (Category.comp_id _)

/-- The comparison of composites carries right unitors to right unitors. -/
theorem map_rightIso (x : level P (pair a b)) :
    asCell (R.comp hP x (unitObj base b)).hom ≫
        horCell (𝟙 ((R.hom a b).obj x).point) (asCell (R.unit base b).hom) ≫
        (rightUnitorIso ((R.hom a b).obj x)).hom =
      asCell ((R.hom a b).map (hP.rightIso base x).hom) := by
  let w : point b ⟶ pair a b := (pair a b).vertex 1
  let i₀ := hP.baseIso base w x
  let i₁ : x ≅ (pr P (𝟙 (pair a b))).obj x := idIso.app x
  have hu : horCell (asCell ((R.hom a b).map i₁.hom)) (asCell ((R.hom b b).map i₀.hom)) ≫
      horCell (asCell ((R.hom a b).map i₁.inv))
        (asCell ((R.hom b b).map i₀.inv) ≫ asCell (R.unit base b).hom) =
        horCell (𝟙 _) (asCell (R.unit base b).hom) := by
    rw [horCell_comp, ← Category.assoc]
    simp only [← asCell_comp, Iso.map_hom_inv_id, asCell_id, Category.id_comp]
  rw [← hu, Category.assoc, ← Category.assoc (asCell (R.comp hP x _).hom),
    R.comp_fold hP (TriangleOn.unitRight (𝟙 (pair a b)) w rfl) i₁.hom i₀.hom (Fin.zero_le _)
      le_rfl,
    ← hP.rightIso_fold base w rfl (TriangleOn.unitRight (𝟙 (pair a b)) w rfl) i₁.hom,
    Functor.map_comp,
    asCell_comp]
  simp only [Category.assoc]
  exact (congrArg (_ ≫ ·) (R.bracket_unitRight hP base x)).trans (Category.comp_id _)

/-- The left unitor of the diagram, read in the simplex of the morphism as a bracket with a
degenerate side. -/
theorem exists_bracket_leftIso (x : level P (pair a b)) :
    ∃ (N : ℕ) (ω : levelPoint W N) (i l : Fin (N + 1)) (hil : i ≤ l)
      (hi : markAt σ ω i = (R.mark a).mark)
      (θ : h.isPinned.Cell (edgeOf W ω i l)
        ((R.hom a b).obj ((hP.compFunctor a a b).obj (unitObj base a, x))).edge), IsIso θ ∧
      θ ≫ asCell (R.comp hP (unitObj base a) x).hom ≫
          horCell (asCell (R.unit base a).hom) (𝟙 ((R.hom a b).obj x).point) =
        bracket le_rfl hil (unitCell ω i hi)
          (θ ≫ asCell ((R.hom a b).map (hP.leftIso base x).hom)) := by
  let y := (R.hom a b).obj ((hP.compFunctor a a b).obj (unitObj base a, x))
  refine ⟨1, y.edge, 0, 1, Fin.zero_le _, (markAt_self y).1, selfCell y, inferInstance, ?_⟩
  rw [← cancel_mono (leftUnitorIso ((R.hom a b).obj x)).hom, bracket_leftUnitor,
    ← R.map_leftIso hP base x]
  simp only [Category.assoc]

/-- The right unitor of the diagram, read in the simplex of the morphism as a bracket with a
degenerate side. -/
theorem exists_bracket_rightIso (x : level P (pair a b)) :
    ∃ (N : ℕ) (ω : levelPoint W N) (i l : Fin (N + 1)) (hil : i ≤ l)
      (hl : markAt σ ω l = (R.mark b).mark)
      (θ : h.isPinned.Cell (edgeOf W ω i l)
        ((R.hom a b).obj ((hP.compFunctor a b b).obj (x, unitObj base b))).edge), IsIso θ ∧
      θ ≫ asCell (R.comp hP x (unitObj base b)).hom ≫
          horCell (𝟙 ((R.hom a b).obj x).point) (asCell (R.unit base b).hom) =
        bracket hil le_rfl (θ ≫ asCell ((R.hom a b).map (hP.rightIso base x).hom))
          (unitCell ω l hl) := by
  let y := (R.hom a b).obj ((hP.compFunctor a b b).obj (x, unitObj base b))
  refine ⟨1, y.edge, 0, 1, Fin.zero_le _, (markAt_self y).2, selfCell y, inferInstance, ?_⟩
  rw [← cancel_mono (rightUnitorIso ((R.hom a b).obj x)).hom, bracket_rightUnitor,
    ← R.map_rightIso hP base x]
  simp only [Category.assoc]

end DiagramReading

end CobordismLurie.HomotopyBicategory
