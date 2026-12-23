import Canon.CobordismLurie.HomotopyBicategory.Proofs.AssociatorComparison
import Canon.CobordismLurie.SegalDiagram

/-!
# Segal diagrams read in a marked space

A diagram of categories over labelled simplices is read in a marked bisimplicial space when each
of its categories goes to the simplices of that dimension with the marks of the labels, strictly
compatibly with faces and degeneracies.  Then the morphisms of a Segal diagram go to the edges
between marks, the composition is compared with the composition of edges, and the associators
agree.

## Main definitions and results

* `CobordismLurie.HomotopyBicategory.DiagramReading`
* `DiagramReading.hom`, `DiagramReading.reading`, `DiagramReading.comp`
* `DiagramReading.exists_bracket_assocIso`: the associators agree.
-/

universe u

open CategoryTheory CategoryTheory.Prod Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace CobordismLurie.HomotopyBicategory

open LabelledSimplex IsSegalDiagram

variable {O : Type u} {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S}

/-- A diagram of categories over labelled simplices read in the simplices of a marked space. -/
structure DiagramReading (P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{u, u}) (h : IsMarked σ) where
  /-- The mark of a label. -/
  mark : O → MarkedBicat h
  /-- The simplices of a category of the diagram. -/
  real (s : LabelledSimplex O) : level P s ⥤ HoPoint (h.isPinned.segal s.len)
  /-- The simplices commute strictly with faces and degeneracies. -/
  natural {s t : LabelledSimplex O} (f : s ⟶ t) :
    pr P f ⋙ real s = real t ⋙ HoPoint.map (W.map f.1.op)
  /-- The vertices of the simplices carry the marks of the labels. -/
  marks (s : LabelledSimplex O) (x : level P s) (i : Fin (s.len + 1)) :
    markAt σ ((real s).obj x).point i = (mark (s.vert i)).mark

namespace DiagramReading

variable {P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{u, u}} {h : IsMarked σ} (R : DiagramReading P h)
  {a b c d : O} {t : LabelledSimplex O}

/-- The edge of a morphism of the diagram, between the marks of its ends. -/
noncomputable def homObj (a b : O) (x : level P (pair a b)) :
    MarkedArr h (R.mark a) (R.mark b) where
  edge := ((R.real (pair a b)).obj x).point
  start_eq := (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ =>
      markOf σ (levelMap θ ((R.real (pair a b)).obj x).point))
    (by decide : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).trans
      (R.marks (pair a b) x 0)
  end_eq := (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ =>
      markOf σ (levelMap θ ((R.real (pair a b)).obj x).point))
    (by decide : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).trans
      (R.marks (pair a b) x 1)

/-- The functor from the morphisms of the diagram to the edges between the marks. -/
noncomputable def hom (a b : O) : level P (pair a b) ⥤ MarkedArr h (R.mark a) (R.mark b) where
  obj := R.homObj a b
  map φ := (R.real (pair a b)).map φ
  map_id x := (R.real (pair a b)).map_id x
  map_comp φ ψ := (R.real (pair a b)).map_comp φ ψ

/-- The edge of the simplex of an object under an edge of its labelled simplex. -/
noncomputable abbrev edgeAt (f : pair a b ⟶ t) (x : level P t) :
    HoPoint (h.isPinned.segal 1) :=
  (HoPoint.map (W.map f.1.op)).obj ((R.real t).obj x)

/-- That edge is the edge of the image of the object. -/
theorem edgeAt_eq (f : pair a b ⟶ t) (x : level P t) :
    R.edgeAt f x = (R.real (pair a b)).obj ((pr P f).obj x) :=
  (Functor.congr_obj (R.natural f) x).symm

/-- An edge read as an edge between marks, through a morphism out of the image of the object. -/
noncomputable def side (f : pair a b ⟶ t) {x : level P t} {y : level P (pair a b)}
    (i : (pr P f).obj x ⟶ y) : R.edgeAt f x ⟶ (R.homObj a b y).point :=
  eqToHom (R.edgeAt_eq f x) ≫ (R.real (pair a b)).map i

/-- The triangles of the diagram over three labels, read in the marked space. -/
noncomputable def reading (a b c : O) :
    TriangleReading (R.mark a) (R.mark b) (R.mark c) (R.hom a b) (R.hom b c) (R.hom a c)
      (pr P (edge₀₁ a b c)) (pr P (edge₁₂ a b c)) (pr P (edge₀₂ a b c)) where
  tri := R.real (triple a b c)
  first := eqToIso ((R.natural (edge₀₁ a b c)).symm.trans rfl)
  second := eqToIso ((R.natural (edge₁₂ a b c)).symm.trans rfl)
  long := eqToIso ((R.natural (edge₀₂ a b c)).symm.trans rfl)

/-- The first cell of a triangle is the side along its first edge. -/
theorem firstCell_reading (x : level P (triple a b c)) {y : level P (pair a b)}
    (i : (pr P (edge₀₁ a b c)).obj x ⟶ y) :
    (R.reading a b c).firstCell x ≫ asCell ((R.hom a b).map i) = R.side (edge₀₁ a b c) i := by
  exact congrArg (fun u => u ≫ (R.real _).map i)
    (eqToHom_app ((R.natural (edge₀₁ a b c)).symm.trans rfl) x)

/-- The second cell of a triangle is the side along its second edge. -/
theorem secondCell_reading (x : level P (triple a b c)) {y : level P (pair b c)}
    (i : (pr P (edge₁₂ a b c)).obj x ⟶ y) :
    (R.reading a b c).secondCell x ≫ asCell ((R.hom b c).map i) = R.side (edge₁₂ a b c) i := by
  exact congrArg (fun u => u ≫ (R.real _).map i)
    (eqToHom_app ((R.natural (edge₁₂ a b c)).symm.trans rfl) x)

/-- The long cell of a triangle is the side along its long edge. -/
theorem longCell_reading (x : level P (triple a b c)) {y : level P (pair a c)}
    (i : (pr P (edge₀₂ a b c)).obj x ⟶ y) :
    (R.reading a b c).longCell x ≫ asCell ((R.hom a c).map i) = R.side (edge₀₂ a b c) i := by
  exact congrArg (fun u => u ≫ (R.real _).map i)
    (eqToHom_app ((R.natural (edge₀₂ a b c)).symm.trans rfl) x)

variable (hP : IsSegalDiagram P)

/-- The inverse of the pairs functor, which lifts two morphisms to a triangle. -/
noncomputable def pairLift (a b c : O) :
    level P (pair a b) × level P (pair b c) ⥤ level P (triple a b c) :=
  haveI := hP.isEquivalence_pairFunctor a b c
  (pairFunctor P a b c).asEquivalence.inverse

/-- The sides of a lift of two morphisms are those morphisms. -/
noncomputable def pairCounit (a b c : O) :
    pairLift hP a b c ⋙ (pr P (edge₀₁ a b c)).prod' (pr P (edge₁₂ a b c)) ≅
      𝟭 (level P (pair a b) × level P (pair b c)) :=
  haveI := hP.isEquivalence_pairFunctor a b c
  (pairFunctor P a b c).asEquivalence.counitIso

/-- The edge of a composite of the diagram is isomorphic to the composite of the edges. -/
noncomputable def comp (x : level P (pair a b)) (y : level P (pair b c)) :
    (R.hom a c).obj ((hP.compFunctor a b c).obj (x, y)) ≅
      compArr ((R.hom a b).obj x) ((R.hom b c).obj y) :=
  (R.reading a b c).compComparison (pairCounit hP a b c) (x, y)

/-- The comparison of composites is natural. -/
theorem comp_naturality {x x' : level P (pair a b)} {y y' : level P (pair b c)} (φ : x ⟶ x')
    (ψ : y ⟶ y') :
    asCell ((R.hom a c).map ((hP.compFunctor a b c).map (φ ×ₘ ψ))) ≫
        asCell (R.comp hP x' y').hom =
      asCell (R.comp hP x y).hom ≫
        horCell (asCell ((R.hom a b).map φ)) (asCell ((R.hom b c).map ψ)) :=
  (R.reading a b c).compComparison_naturality (pairCounit hP a b c) (φ ×ₘ ψ)

/-- A side of the image of an object under a map is the side of the object along the composite
edge. -/
theorem side_cmp {s : LabelledSimplex O} (f : pair a b ⟶ s) (g : s ⟶ t) {f' : pair a b ⟶ t}
    (e : f ≫ g = f') {x : level P t} {y : level P (pair a b)} (i : (pr P f').obj x ⟶ y)
    (e' : R.edgeAt f ((pr P g).obj x) = R.edgeAt f' x) :
    R.side f (((cmp (P := P) f g e).app x).inv ≫ i) = eqToHom e' ≫ R.side f' i := by
  simp [side, IsSegalDiagram.cmp, eqToHom_map]
  exact (eqToHom_trans_assoc _ _ _).trans (eqToHom_trans_assoc _ _ _).symm

variable {ea : pair a b ⟶ t} {eb : pair b c ⟶ t} {ec : pair a c ⟶ t} (s : TriangleOn ea eb ec)
  {V : level P t} {x : level P (pair a b)} {y : level P (pair b c)} (ix : x ≅ (pr P ea).obj V)
  (iy : y ≅ (pr P eb).obj V)

/-- The morphism from the lift of two morphisms to a triangle of an object with those sides. -/
noncomputable def toSplit : (pairLift hP a b c).obj (x, y) ⟶ (pr P s.map).obj V :=
  haveI := hP.isEquivalence_pairFunctor a b c
  (pairLift hP a b c).map
      ((ix ≪≫ (cmp (P := P) _ _ s.fst_eq).app V).hom ×ₘ
        (iy ≪≫ (cmp (P := P) _ _ s.snd_eq).app V).hom) ≫
    (pairFunctor P a b c).asEquivalence.unitInv.app ((pr P s.map).obj V)

instance : IsIso (toSplit hP s ix iy) := by
  have := hP.isEquivalence_pairFunctor a b c
  have : IsIso ((ix ≪≫ (cmp (P := P) _ _ s.fst_eq).app V).hom ×ₘ
      (iy ≪≫ (cmp (P := P) _ _ s.snd_eq).app V).hom) :=
    ((ix ≪≫ (cmp (P := P) _ _ s.fst_eq).app V).prod
      (iy ≪≫ (cmp (P := P) _ _ s.snd_eq).app V)).isIso_hom
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso (pairLift hP a b c) _)
    ((pairFunctor P a b c).asEquivalence.unitIso.symm.app ((pr P s.map).obj V)).isIso_hom

/-- The sides of that morphism agree with the counit. -/
theorem toSplit_sides :
    (pr P (edge₀₁ a b c)).map (toSplit hP s ix iy) ≫
        (ix ≪≫ (cmp (P := P) _ _ s.fst_eq).app V).inv =
      ((pairCounit hP a b c).hom.app (x, y)).1 ∧
    (pr P (edge₁₂ a b c)).map (toSplit hP s ix iy) ≫
        (iy ≪≫ (cmp (P := P) _ _ s.snd_eq).app V).inv =
      ((pairCounit hP a b c).hom.app (x, y)).2 := by
  have := hP.isEquivalence_pairFunctor a b c
  let E := (pairFunctor P a b c).asEquivalence
  let u := (ix ≪≫ (cmp (P := P) _ _ s.fst_eq).app V).hom ×ₘ
    (iy ≪≫ (cmp (P := P) _ _ s.snd_eq).app V).hom
  let T := (pr P s.map).obj V
  have e : E.functor.map (toSplit hP s ix iy) = E.counit.app (x, y) ≫ u := by
    refine (E.functor.map_comp (E.inverse.map u) (E.unitInv.app T)).trans ?_
    have h₁ : E.functor.map (E.unitInv.app T) = E.counit.app (E.functor.obj T) :=
      (E.counit_app_functor T).symm
    refine (congrArg (E.functor.map (E.inverse.map u) ≫ ·) h₁).trans ?_
    exact E.counit.naturality u
  constructor
  · refine (congrArg (· ≫ (ix ≪≫ (cmp (P := P) _ _ s.fst_eq).app V).inv)
      (congrArg Prod.fst e)).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg _ (Iso.hom_inv_id _)).trans (Category.comp_id _))
  · refine (congrArg (· ≫ (iy ≪≫ (cmp (P := P) _ _ s.snd_eq).app V).inv)
      (congrArg Prod.snd e)).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg _ (Iso.hom_inv_id _)).trans (Category.comp_id _))

/-- Folding passes through that morphism. -/
theorem fold_eq_toSplit :
    hP.fold s ix.hom iy.hom =
      (pr P (edge₀₂ a b c)).map (toSplit hP s ix iy) ≫
        ((cmp (P := P) _ _ s.long_eq).app V).inv := by
  have := hP.isEquivalence_pairFunctor a b c
  let a₁ := (cmp (P := P) _ _ s.fst_eq).app V
  let a₂ := (cmp (P := P) _ _ s.snd_eq).app V
  have e : ∀ {X X' : level P (pair a b)} {Y Y' : level P (pair b c)} (h₁ : X = X') (h₂ : Y = Y'),
      (hP.compFunctor a b c).map (eqToHom h₁ ×ₘ eqToHom h₂) =
        eqToHom (congrArg₂ (fun p q => (hP.compFunctor a b c).obj (p, q)) h₁ h₂) := by
    intro X X' Y Y' h₁ h₂
    subst h₁ h₂
    exact (hP.compFunctor a b c).map_id _
  have h₁₂ : (hP.compFunctor a b c).map ((ix ≪≫ a₁).hom ×ₘ (iy ≪≫ a₂).hom) =
      (hP.compFunctor a b c).map (ix.hom ×ₘ iy.hom) ≫
        (hP.compFunctor a b c).map (a₁.hom ×ₘ a₂.hom) :=
    (hP.compFunctor a b c).map_comp (ix.hom ×ₘ iy.hom) (a₁.hom ×ₘ a₂.hom)
  have hw : (pr P (edge₀₂ a b c)).map (toSplit hP s ix iy) =
      (hP.compFunctor a b c).map ((ix ≪≫ a₁).hom ×ₘ (iy ≪≫ a₂).hom) ≫
        (hP.pairIso a b c).hom.app ((pr P s.map).obj V) := by
    refine ((pr P (edge₀₂ a b c)).map_comp _ _).trans ?_
    simp [IsSegalDiagram.pairIso, IsSegalDiagram.compFunctor, pairLift, a₁, a₂]
    exact congrArg (_ ≫ ·) (Category.comp_id _).symm
  rw [hw, h₁₂]
  simp only [IsSegalDiagram.fold, IsSegalDiagram.splitIso, a₁, a₂, IsSegalDiagram.cmp,
    Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app, Iso.symm_hom, eqToIso.inv,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.app_hom, Iso.app_inv, e,
    Category.assoc]
  exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm

/-- The inverse of that morphism on the long sides is the inverse of folding. -/
theorem inv_toSplit_long :
    inv ((pr P (edge₀₂ a b c)).map (toSplit hP s ix iy)) =
      ((cmp (P := P) _ _ s.long_eq).app V).inv ≫ (hP.foldIso s ix iy).inv := by
  refine IsIso.inv_eq_of_hom_inv_id ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (fold_eq_toSplit hP s ix iy).symm).trans (hP.foldIso s ix iy).hom_inv_id)

omit s ix iy in
/-- The edge of the image of an object is the edge along the composite. -/
theorem edgeAt_comp {r : LabelledSimplex O} (f : pair a b ⟶ r) (g : r ⟶ t) {f' : pair a b ⟶ t}
    (e : f ≫ g = f') (v : level P t) : R.edgeAt f ((pr P g).obj v) = R.edgeAt f' v :=
  (R.edgeAt_eq f _).trans ((congrArg _ (Functor.congr_obj (pr_comp f g e) v).symm).trans
    (R.edgeAt_eq f' v).symm)

omit s ix iy in
/-- The simplex of a face of an object is that face of its simplex. -/
theorem levelMap_real {r : LabelledSimplex O} (g : r ⟶ t) {θ : ⦋r.len⦌ ⟶ ⦋t.len⦌} (e : g.1 = θ)
    (v : level P t) :
    levelMap θ ((R.real t).obj v).point = ((R.real r).obj ((pr P g).obj v)).point := by
  subst e
  exact congrArg HoPoint.point (Functor.congr_obj (R.natural g) v).symm

omit s ix iy in
/-- The associator of the diagram goes to the associator of the marked space: in the simplex of
the lift of three morphisms it is the change from one bracketing to the other. -/
theorem exists_bracket_assocIso (x : level P (pair a b)) (y : level P (pair b c))
    (z : level P (pair c d)) :
    ∃ (ω : levelPoint W 3) (A : h.isPinned.Cell (edgeOf W ω 0 1) (R.homObj a b x).edge)
      (B : h.isPinned.Cell (edgeOf W ω 1 2) (R.homObj b c y).edge)
      (C : h.isPinned.Cell (edgeOf W ω 2 3) (R.homObj c d z).edge)
      (θ : h.isPinned.Cell (edgeOf W ω 0 3)
        (R.homObj a d ((hP.compFunctor a c d).obj ((hP.compFunctor a b c).obj (x, y), z))).edge),
      IsIso θ ∧
      θ ≫ asCell (R.comp hP ((hP.compFunctor a b c).obj (x, y)) z).hom ≫
          horCell (asCell (R.comp hP x y).hom) (𝟙 (R.homObj c d z).point) =
        bracket (i := 0) (j := 2) (k := 3) (by decide) (by decide)
          (bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide) A B) C ∧
      θ ≫ asCell ((R.hom a d).map (hP.assocIso x y z).hom) ≫
          asCell (R.comp hP x ((hP.compFunctor b c d).obj (y, z))).hom ≫
          horCell (𝟙 (R.homObj a b x).point) (asCell (R.comp hP y z).hom) =
        bracket (i := 0) (j := 1) (k := 3) (by decide) (by decide)
          A (bracket (i := 1) (j := 2) (k := 3) (by decide) (by decide) B C) := by
  let V := hP.lift (spineTriple x y z)
  let i₁ := hP.tripleIso₁ x y z
  let i₂ := hP.tripleIso₂ x y z
  let i₃ := hP.tripleIso₃ x y z
  let s₃ := face₀₁₂ a b c d
  let s₀ := face₁₂₃ a b c d
  let s₁ := face₀₂₃ a b c d
  let s₂ := face₀₁₃ a b c d
  let iP : (pr P (edge₀₂ a b c)).obj ((pairLift hP a b c).obj (x, y)) ≅
      (pr P (quadEdge₀₂ a b c d)).obj V := hP.foldIso s₃ i₁ i₂
  let iQ : (pr P (edge₀₂ b c d)).obj ((pairLift hP b c d).obj (y, z)) ≅
      (pr P (quadEdge₁₃ a b c d)).obj V := hP.foldIso s₀ i₂ i₃
  have : IsIso ((pr P (edge₀₂ a c d)).map (toSplit hP s₁ iP i₃)) :=
    @Functor.map_isIso _ _ _ _ _ _ _ (toSplit hP s₁ iP i₃) (by infer_instance)
  have : IsIso ((pr P (edge₀₂ a b d)).map (toSplit hP s₂ i₁ iQ)) :=
    @Functor.map_isIso _ _ _ _ _ _ _ (toSplit hP s₂ i₁ iQ) (by infer_instance)
  let k₁ : (pr P (edge₀₂ a c d)).obj ((pr P s₁.map).obj V) ⟶ (pr P (edge₀₂ a c d)).obj
      ((pairLift hP a c d).obj ((pr P (edge₀₂ a b c)).obj ((pairLift hP a b c).obj (x, y)), z)) :=
    inv ((pr P (edge₀₂ a c d)).map (toSplit hP s₁ iP i₃))
  have hk₁ : k₁ ≫ (pr P (edge₀₂ a c d)).map (toSplit hP s₁ iP i₃) = 𝟙 _ := IsIso.inv_hom_id _
  have : IsIso k₁ := inferInstanceAs (IsIso (inv ((pr P (edge₀₂ a c d)).map (toSplit hP s₁ iP i₃))))
  let k₂ := inv ((pr P (edge₀₂ a b d)).map (toSplit hP s₂ i₁ iQ))
  have hk₂ : k₂ ≫ (pr P (edge₀₂ a b d)).map (toSplit hP s₂ i₁ iQ) = 𝟙 _ := IsIso.inv_hom_id _
  refine ⟨((R.real (quadruple a b c d)).obj V).point, R.side (quadEdge₀₁ a b c d) i₁.inv,
    R.side (quadEdge₁₂ a b c d) i₂.inv, R.side (quadEdge₂₃ a b c d) i₃.inv, ?_⟩
  refine TriangleReading.compComparison_associator (R.reading a b c) (R.reading a c d)
    (R.reading b c d) (R.reading a b d) (pairCounit hP a b c) (pairCounit hP a c d)
    (pairCounit hP b c d) (pairCounit hP a b d) (ω := ((R.real (quadruple a b c d)).obj V).point)
    (t₃ := (pr P s₃.map).obj V) (t₁ := (pr P s₁.map).obj V) (t₀ := (pr P s₀.map).obj V)
    (t₂ := (pr P s₂.map).obj V)
    (R.levelMap_real s₀.map (by ext q; fin_cases q <;> rfl) V)
    (R.levelMap_real s₁.map (by ext q; fin_cases q <;> rfl) V)
    (R.levelMap_real s₂.map (by ext q; fin_cases q <;> rfl) V)
    (R.levelMap_real s₃.map (by ext q; fin_cases q <;> rfl) V) _ _ _
    (toSplit hP s₃ i₁ i₂) _ _ (toSplit_sides hP s₃ i₁ i₂).1 (toSplit_sides hP s₃ i₁ i₂).2
    (inv ((pr P (edge₀₂ a b c)).map (toSplit hP s₃ i₁ i₂))) (IsIso.inv_hom_id _)
    (toSplit hP s₀ i₂ i₃) _ _ (toSplit_sides hP s₀ i₂ i₃).1 (toSplit_sides hP s₀ i₂ i₃).2
    (inv ((pr P (edge₀₂ b c d)).map (toSplit hP s₀ i₂ i₃))) (IsIso.inv_hom_id _)
    (toSplit hP s₁ iP i₃) _ _ (toSplit_sides hP s₁ iP i₃).1 (toSplit_sides hP s₁ iP i₃).2
    k₁ hk₁
    (toSplit hP s₂ i₁ iQ) _ _ (toSplit_sides hP s₂ i₁ iQ).1 (toSplit_sides hP s₂ i₁ iQ).2
    k₂ hk₂
    (congrArg HoPoint.point (R.edgeAt_comp _ _ s₃.fst_eq V))
    (congrArg HoPoint.point (R.edgeAt_comp _ _ s₃.snd_eq V))
    (congrArg HoPoint.point ((R.edgeAt_comp _ _ s₁.fst_eq V).trans
      (R.edgeAt_comp _ _ s₃.long_eq V).symm))
    (congrArg HoPoint.point (R.edgeAt_comp _ _ s₁.snd_eq V))
    (congrArg HoPoint.point (R.edgeAt_comp _ _ s₀.fst_eq V))
    (congrArg HoPoint.point (R.edgeAt_comp _ _ s₀.snd_eq V))
    (congrArg HoPoint.point (R.edgeAt_comp _ _ s₂.fst_eq V))
    (congrArg HoPoint.point ((R.edgeAt_comp _ _ s₂.snd_eq V).trans
      (R.edgeAt_comp _ _ s₀.long_eq V).symm))
    (congrArg HoPoint.point ((R.edgeAt_comp _ _ s₁.long_eq V).trans
      (R.edgeAt_comp _ _ s₂.long_eq V).symm))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (R.firstCell_reading _ _).trans (R.side_cmp _ _ s₃.fst_eq _ _)
  · exact (R.secondCell_reading _ _).trans (R.side_cmp _ _ s₃.snd_eq _ _)
  · exact (R.firstCell_reading _ _).trans (R.side_cmp _ _ s₀.fst_eq _ _)
  · exact (R.secondCell_reading _ _).trans (R.side_cmp _ _ s₀.snd_eq _ _)
  · refine (R.firstCell_reading _ _).trans ((R.side_cmp _ _ s₁.fst_eq _
      (R.edgeAt_comp _ _ s₁.fst_eq V)).trans ?_)
    rw [R.longCell_reading, inv_toSplit_long]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (R.side_cmp _ _ s₃.long_eq _
      (R.edgeAt_comp _ _ s₃.long_eq V))).symm
    exact (eqToHom_trans_assoc _ _ _).symm
  · exact (R.secondCell_reading _ _).trans (R.side_cmp _ _ s₁.snd_eq _ _)
  · exact (R.firstCell_reading _ _).trans (R.side_cmp _ _ s₂.fst_eq _ _)
  · refine (R.secondCell_reading _ _).trans ((R.side_cmp _ _ s₂.snd_eq _
      (R.edgeAt_comp _ _ s₂.snd_eq V)).trans ?_)
    rw [R.longCell_reading, inv_toSplit_long]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (R.side_cmp _ _ s₀.long_eq _
      (R.edgeAt_comp _ _ s₀.long_eq V))).symm
    exact (eqToHom_trans_assoc _ _ _).symm
  · rw [R.longCell_reading, R.longCell_reading]
    simp only [k₁, k₂, inv_toSplit_long]
    refine ((congrArg (R.side _) (Category.assoc _ _ _)).trans
      (R.side_cmp _ _ s₁.long_eq _ (R.edgeAt_comp _ _ s₁.long_eq V))).trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (R.side_cmp _ _ s₂.long_eq _
      (R.edgeAt_comp _ _ s₂.long_eq V))).symm
    refine Eq.trans ?_ (eqToHom_trans_assoc _ _ _).symm
    refine congrArg (fun u => _ ≫ R.side _ u) ?_
    exact (hP.foldIso s₁ iP i₃).inv_hom_id_assoc _

end DiagramReading

end CobordismLurie.HomotopyBicategory
