import Canon.CobordismLurie.HomotopyBicategory.Proofs.BracketNatural

/-!
# Composites read in the bicategory of a marked space

Let three categories be sent to the arrows between three marks of a marked space and a fourth,
whose objects are to be read as triangles, to the triangles of the space, compatibly with three
functors giving the sides. The bracket of a triangle then compares its long side with the chosen
composite of its short sides, naturally. Whenever composites are formed by lifting a pair of
arrows to a triangle, they are therefore compared with the composites of the bicategory, and the
comparison may be computed in any triangle with a morphism from the chosen one.

## Main definitions and results

* `CobordismLurie.HomotopyBicategory.TriangleReading`: the data.
* `TriangleReading.longSide`: the comparison in a triangle, natural by `longSide_naturality`.
* `TriangleReading.compComparison`: the comparison of composites, natural by
  `compComparison_naturality` and computed in any triangle by `compComparison_eq` and
  `longCell_compComparison`.
-/

universe v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace CobordismLurie.HomotopyBicategory

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ}

/-- An arrow between two marks as a point of the level of edges. -/
noncomputable def pointFunctor (a b : MarkedBicat h) :
    MarkedArr h a b ⥤ HoPoint (h.isPinned.segal 1) where
  obj f := f.point
  map φ := φ
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A cell between arrows as a morphism of points. -/
noncomputable def asCell {a b : MarkedBicat h} {f g : MarkedArr h a b} (φ : f ⟶ g) :
    f.point ⟶ g.point :=
  φ

/-- A composite of cells. -/
theorem asCell_comp {a b : MarkedBicat h} {f g k : MarkedArr h a b} (φ : f ⟶ g) (ψ : g ⟶ k) :
    asCell (φ ≫ ψ) = asCell φ ≫ asCell ψ :=
  rfl

/-- An identity cell. -/
theorem asCell_id {a b : MarkedBicat h} (f : MarkedArr h a b) : asCell (𝟙 f) = 𝟙 f.point :=
  rfl

variable (h) in
/-- The functor taking the edge between two vertices of a simplex. -/
noncomputable def edgeFunctor {N : ℕ} (i j : Fin (N + 1)) :
    HoPoint (h.isPinned.segal N) ⥤ HoPoint (h.isPinned.segal 1) :=
  HoPoint.map (W.map (SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left).op)

variable {a b c : MarkedBicat h} {P : Type u₁} [Category.{v₁} P] {Q : Type u₂} [Category.{v₂} Q]
  {R : Type u₃} [Category.{v₃} R] {T : Type u₄} [Category.{v₄} T]

/-- A category read as triangles of a marked space over three marks, with functors for the sides
to categories read as the arrows between the marks. -/
structure TriangleReading (a b c : MarkedBicat h) (Fp : P ⥤ MarkedArr h a b)
    (Fq : Q ⥤ MarkedArr h b c) (Fr : R ⥤ MarkedArr h a c) (d₂ : T ⥤ P) (d₀ : T ⥤ Q)
    (d₁ : T ⥤ R) where
  /-- The triangle of an object. -/
  tri : T ⥤ HoPoint (h.isPinned.segal 2)
  /-- Its first side. -/
  first : tri ⋙ edgeFunctor h 0 1 ≅ d₂ ⋙ Fp ⋙ pointFunctor a b
  /-- Its second side. -/
  second : tri ⋙ edgeFunctor h 1 2 ≅ d₀ ⋙ Fq ⋙ pointFunctor b c
  /-- Its long side. -/
  long : tri ⋙ edgeFunctor h 0 2 ≅ d₁ ⋙ Fr ⋙ pointFunctor a c

namespace TriangleReading

variable {Fp : P ⥤ MarkedArr h a b} {Fq : Q ⥤ MarkedArr h b c} {Fr : R ⥤ MarkedArr h a c}
  {d₂ : T ⥤ P} {d₀ : T ⥤ Q} {d₁ : T ⥤ R} (D : TriangleReading a b c Fp Fq Fr d₂ d₀ d₁)

/-- The first side of a triangle, as a cell. -/
noncomputable abbrev firstCell (t : T) :
    h.isPinned.Cell (edgeOf W (D.tri.obj t).point 0 1) (Fp.obj (d₂.obj t)).edge :=
  D.first.hom.app t

/-- The second side of a triangle, as a cell. -/
noncomputable abbrev secondCell (t : T) :
    h.isPinned.Cell (edgeOf W (D.tri.obj t).point 1 2) (Fq.obj (d₀.obj t)).edge :=
  D.second.hom.app t

/-- The long side of a triangle, as a cell. -/
noncomputable abbrev longCell (t : T) :
    h.isPinned.Cell (edgeOf W (D.tri.obj t).point 0 2) (Fr.obj (d₁.obj t)).edge :=
  D.long.hom.app t

instance (t : T) : IsIso (D.firstCell t) := (D.first.app t).isIso_hom

instance (t : T) : IsIso (D.secondCell t) := (D.second.app t).isIso_hom

instance (t : T) : IsIso (D.longCell t) := (D.long.app t).isIso_hom

/-- The bracket of a triangle between its sides. -/
noncomputable def sideBracket (t : T) :
    h.isPinned.Cell (edgeOf W (D.tri.obj t).point 0 2)
      (compArr (Fp.obj (d₂.obj t)) (Fq.obj (d₀.obj t))).edge :=
  bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide) (D.firstCell t) (D.secondCell t)

instance (t : T) : IsIso (D.sideBracket t) :=
  isIso_bracket (D.firstCell t) (D.secondCell t)

/-- The comparison of the long side of a triangle with the composite of its short sides. -/
noncomputable def longSide (t : T) :
    Fr.obj (d₁.obj t) ≅ compArr (Fp.obj (d₂.obj t)) (Fq.obj (d₀.obj t)) :=
  isoOfCell ((asIso (D.longCell t)).symm ≪≫ asIso (D.sideBracket t))

/-- The comparison, after the long side, is the bracket. -/
theorem longCell_longSide (t : T) :
    D.longCell t ≫ (asCell (D.longSide t).hom) = D.sideBracket t :=
  IsIso.hom_inv_id_assoc (D.longCell t) (D.sideBracket t)

/-- The comparison is natural in the triangle. -/
theorem longSide_naturality {t t' : T} (w : t ⟶ t') :
    asCell (Fr.map (d₁.map w)) ≫ asCell (D.longSide t').hom =
      asCell (D.longSide t).hom ≫
        horCell (asCell (Fp.map (d₂.map w)))
          (asCell (Fq.map (d₀.map w))) := by
  refine (cancel_epi (D.longCell t)).1 ?_
  have h₁ : edgeFace h.isPinned (D.tri.map w) 0 2 ≫ D.longCell t' =
      D.longCell t ≫ asCell (Fr.map (d₁.map w)) :=
    D.long.hom.naturality w
  rw [← Category.assoc, ← h₁, Category.assoc, longCell_longSide, ← Category.assoc,
    longCell_longSide]
  exact face_comp_bracket_horCell (D.tri.map w) (by decide) (by decide) _ _ _ _ _ _
    (D.first.hom.naturality w) (D.second.hom.naturality w)

variable {lift : P × Q ⥤ T} (counit : lift ⋙ d₂.prod' d₀ ≅ 𝟭 (P × Q))

/-- The image of the counit on the first side. -/
noncomputable abbrev firstCounit (x : P × Q) :
    (Fp.obj (d₂.obj (lift.obj x))).point ⟶ (Fp.obj x.1).point :=
  asCell (Fp.map (counit.hom.app x).1)

/-- The image of the counit on the second side. -/
noncomputable abbrev secondCounit (x : P × Q) :
    (Fq.obj (d₀.obj (lift.obj x))).point ⟶ (Fq.obj x.2).point :=
  asCell (Fq.map (counit.hom.app x).2)

/-- Two composites of images are the images of composites. -/
theorem horCell_asCell_comp {p p' p'' : P} {q q' q'' : Q} (φ : p ⟶ p') (φ' : p' ⟶ p'')
    (ψ : q ⟶ q') (ψ' : q' ⟶ q'') :
    horCell (asCell (Fp.map φ)) (asCell (Fq.map ψ)) ≫
        horCell (asCell (Fp.map φ')) (asCell (Fq.map ψ')) =
      horCell (asCell (Fp.map (φ ≫ φ'))) (asCell (Fq.map (ψ ≫ ψ'))) := by
  rw [horCell_comp, Functor.map_comp, Functor.map_comp, asCell_comp, asCell_comp]

/-- The horizontal composite of the images of identities. -/
theorem horCell_asCell_id (p : P) (q : Q) :
    horCell (asCell (Fp.map (𝟙 p))) (asCell (Fq.map (𝟙 q))) =
      𝟙 (compArr (Fp.obj p) (Fq.obj q)).point := by
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, asCell_id, asCell_id,
    horCell_id]

/-- The counit of a pair, read between composites. -/
noncomputable def counitCompose (x : P × Q) :
    (compArr (Fp.obj (d₂.obj (lift.obj x))) (Fq.obj (d₀.obj (lift.obj x)))).point ≅
      (compArr (Fp.obj x.1) (Fq.obj x.2)).point where
  hom := horCell (firstCounit counit x) (secondCounit counit x)
  inv := horCell (asCell (Fp.map (counit.inv.app x).1)) (asCell (Fq.map (counit.inv.app x).2))
  hom_inv_id := (horCell_asCell_comp _ _ _ _).trans
    ((congrArg₂ (fun u v => horCell (asCell (Fp.map u)) (asCell (Fq.map v)))
      (congrArg Prod.fst (counit.hom_inv_id_app x))
      (congrArg Prod.snd (counit.hom_inv_id_app x))).trans (horCell_asCell_id _ _))
  inv_hom_id := (horCell_asCell_comp _ _ _ _).trans
    ((congrArg₂ (fun u v => horCell (asCell (Fp.map u)) (asCell (Fq.map v)))
      (congrArg Prod.fst (counit.inv_hom_id_app x))
      (congrArg Prod.snd (counit.inv_hom_id_app x))).trans (horCell_asCell_id _ _))

/-- The comparison of the composite of a pair, the long side of its lift, with the composite in
the bicategory. -/
noncomputable def compComparison (x : P × Q) :
    Fr.obj (d₁.obj (lift.obj x)) ≅ compArr (Fp.obj x.1) (Fq.obj x.2) :=
  D.longSide (lift.obj x) ≪≫ isoOfCell (counitCompose counit x)

/-- The comparison on points. -/
theorem asCell_compComparison (x : P × Q) :
    asCell (D.compComparison counit x).hom =
      asCell (D.longSide (lift.obj x)).hom ≫
        horCell (firstCounit counit x) (secondCounit counit x) :=
  rfl

/-- The comparison may be computed in any triangle that the lift maps to: for cells `α`, `β`
after its sides that agree with the counit, it is the image of the long side followed by the
comparison in that triangle and the horizontal composite of `α` and `β`. -/
theorem compComparison_eq {x : P × Q} {t : T} (w : lift.obj x ⟶ t) (α : d₂.obj t ⟶ x.1)
    (β : d₀.obj t ⟶ x.2) (hα : d₂.map w ≫ α = (counit.hom.app x).1)
    (hβ : d₀.map w ≫ β = (counit.hom.app x).2) :
    asCell (D.compComparison counit x).hom =
      asCell (Fr.map (d₁.map w)) ≫ asCell (D.longSide t).hom ≫
        horCell (asCell (Fp.map α)) (asCell (Fq.map β)) := by
  rw [← Category.assoc, longSide_naturality, Category.assoc, horCell_asCell_comp, hα, hβ]
  rfl

/-- The comparison is natural. -/
theorem compComparison_naturality {x y : P × Q} (φ : x ⟶ y) :
    asCell (Fr.map (d₁.map (lift.map φ))) ≫ asCell (D.compComparison counit y).hom =
      asCell (D.compComparison counit x).hom ≫
        horCell (asCell (Fp.map φ.1)) (asCell (Fq.map φ.2)) := by
  have e₂ : d₂.map (lift.map φ) ≫ (counit.hom.app y).1 = (counit.hom.app x).1 ≫ φ.1 :=
    congrArg Prod.fst (counit.hom.naturality φ)
  have e₀ : d₀.map (lift.map φ) ≫ (counit.hom.app y).2 = (counit.hom.app x).2 ≫ φ.2 :=
    congrArg Prod.snd (counit.hom.naturality φ)
  rw [asCell_compComparison, asCell_compComparison, ← Category.assoc, longSide_naturality,
    Category.assoc, Category.assoc, horCell_asCell_comp, horCell_asCell_comp, e₂, e₀]

/-- The comparison, before the long side of any triangle with a morphism to it from the lift, is
the bracket of the short sides followed by the cells after them. -/
theorem longCell_compComparison {x : P × Q} {t : T} (w : lift.obj x ⟶ t)
    (α : d₂.obj t ⟶ x.1) (β : d₀.obj t ⟶ x.2) (hα : d₂.map w ≫ α = (counit.hom.app x).1)
    (hβ : d₀.map w ≫ β = (counit.hom.app x).2) (k : d₁.obj t ⟶ d₁.obj (lift.obj x))
    (hk : k ≫ d₁.map w = 𝟙 _) :
    D.longCell t ≫ asCell (Fr.map k) ≫ asCell (D.compComparison counit x).hom =
      bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide)
        (D.firstCell t ≫ asCell (Fp.map α)) (D.secondCell t ≫ asCell (Fq.map β)) := by
  rw [D.compComparison_eq counit w α β hα hβ, ← Category.assoc (asCell (Fr.map k)), ← asCell_comp,
    ← Functor.map_comp, hk, CategoryTheory.Functor.map_id, asCell_id, Category.id_comp,
    ← Category.assoc, longCell_longSide, sideBracket, bracket_horCell]

end TriangleReading

end CobordismLurie.HomotopyBicategory
