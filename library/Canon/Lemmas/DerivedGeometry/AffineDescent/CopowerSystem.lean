import Canon.Lemmas.DerivedGeometry.AffineStack.UnitDiagram
import Canon.Lemmas.DerivedGeometry.AffineDescent.DiagramClasses
import Canon.Lemmas.DerivedGeometry.BaseChange.FlatPushout
import Canon.Lemmas.DerivedGeometry.FlatDescent.Conerve
import Canon.Lemmas.DerivedGeometry.FlatDescent.PushoutSystem
import Canon.Lemmas.DerivedGeometry.FlatDescent.VertexFlatness

/-!
# The pushout system of a diagram of copowers

Let a coherent diagram of semifree algebras have, on the simplices, classes on homology that are
those of copowers of a flat cell extension `E` of `R`: each lies under the class of `R`, that at
`⦋0⦌` also under that of `E`, and each first coface is the cobase change of `E`.  Then the rings
`H₀` of the algebras form a pushout system along `H₀(R) → H₀(E)`.

## Main definitions and results

* `DerivedGeometry.CopowerStructure`: the hypothesis on classes;
* `DerivedGeometry.CellExtension.exists_iso_push`: cobase changes of two extensions along each
  other;
* `DerivedGeometry.unitDiagram.copowerSystem`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat CoherentNerve CommDGAlgCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : (semifreeAlgebras k).Obj}

open CellExtension in
/-- The classes of copowers of a cell extension on the simplices. -/
structure CopowerStructure (E : CellExtension R.1)
    (K : SmallSimplex.{u} ⥤ HomologyClasses k) where
  /-- The class from `R`. -/
  base : ∀ Δ : SimplexCategory, (homologyClasses k).obj R ⟶ K.obj (AsSmall.up.obj Δ)
  /-- It is natural. -/
  base_map : ∀ {Δ Δ' : SimplexCategory} (f : Δ ⟶ Δ'),
    base Δ ≫ K.map (AsSmall.up.map f) = base Δ'
  /-- The class from the extension. -/
  point : (homologyClasses k).obj (semifreeTotal E) ⟶ K.obj (smallSimplex 0)
  /-- It is under `R`. -/
  incl_point : (homologyClasses k).map (homOfMap (X := R) (Y := semifreeTotal E) E.incl) ≫ point =
    base ⦋0⦌
  /-- The first cofaces are cobase changes. -/
  coface : ∀ n : ℕ, ∃ (F : CellExtension R.1)
    (κ : K.obj (smallSimplex n) ≅ (homologyClasses k).obj (semifreeTotal F))
    (κ' : K.obj (smallSimplex (n + 1)) ≅ (homologyClasses k).obj (semifreePushout F E)),
    base ⦋n⦌ ≫ κ.hom = (homologyClasses k).map (homOfMap (X := R) (Y := semifreeTotal F) F.incl) ∧
    K.map (AsSmall.up.map (SimplexCategory.δ (0 : Fin (n + 2)))) ≫ κ'.hom =
      κ.hom ≫ (homologyClasses k).map (homOfMap (X := semifreeTotal F)
        (Y := semifreePushout F E) (E.push F.incl).incl) ∧
    point ≫ K.map (AsSmall.up.map (ModuleDiagram.firstVertex (n + 1))) ≫ κ'.hom =
      (homologyClasses k).map (homOfMap (X := semifreeTotal E)
        (Y := semifreePushout F E) (E.pushHom F.incl))

namespace CellExtension

variable (E F : CellExtension R.1)

/-- The cobase change of `E` along `F` is that of `F` along `E`. -/
theorem exists_iso_push : ∃ π : (E.push F.incl).total ≅ (F.push E.incl).total,
    E.pushHom F.incl ≫ π.hom = (F.push E.incl).incl ∧
      (E.push F.incl).incl ≫ π.hom = F.pushHom E.incl :=
  ⟨(E.isPushout_pushHom F.incl).isoIsPushout _ _ (F.isPushout_pushHom E.incl).flip,
    IsPushout.inl_isoIsPushout_hom _ _ _ _, IsPushout.inr_isoIsPushout_hom _ _ _ _⟩

variable {E}

/-- The cobase change of a flat extension along any extension is flat. -/
theorem isFlatMap_incl_push_incl (hE : IsFlatMap E.incl) : IsFlatMap (E.push F.incl).incl := by
  obtain ⟨π, -, hπ⟩ := E.exists_iso_push F
  refine IsFlatMap.of_comp_bijective (g := π.hom)
    (isHomologyBijective_of_inverse π.hom_inv_id π.inv_hom_id) ?_
  rw [hπ]
  exact F.isFlatMap_pushHom (eq_zero_of_isSemifree_of_neg R.2) hE

/-- The rings `H₀` of the cobase change of a flat extension along any extension are a pushout. -/
theorem isPushout_zeroRingMap_push (hE : IsFlatMap E.incl) :
    IsPushout (zeroRingMap E.incl) (zeroRingMap F.incl) (zeroRingMap (E.pushHom F.incl))
      (zeroRingMap (E.push F.incl).incl) := by
  obtain ⟨π, h₁, h₂⟩ := E.exists_iso_push F
  have : IsIso (zeroRingMap π.hom) :=
    ⟨zeroRingMap π.inv, by rw [← zeroRingMap_comp, π.hom_inv_id, zeroRingMap_id],
      by rw [← zeroRingMap_comp, π.inv_hom_id, zeroRingMap_id]⟩
  exact (F.isPushout_homologyZero_push (eq_zero_of_isSemifree_of_neg R.2) hE).of_iso'
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso (zeroRingMap π.hom))
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    (by rw [asIso_hom, ← zeroRingMap_comp, h₁, Iso.refl_hom, Category.id_comp])
    (by rw [asIso_hom, ← zeroRingMap_comp, h₂, Iso.refl_hom, Category.id_comp])

end CellExtension

namespace unitDiagram

variable {Q : Type (u + 1)} [Category.{u + 1} Q] (c : nerve Q ⟶ DGAlgebra k) {P : Type u}
  [Category.{u} P] (w : P ⥤ Q)

/-- The class of the value at an object is that of its algebra. -/
theorem diagramClasses_obj (p : P) :
    (diagramClasses c).obj (w.obj p) = (homologyClasses k).obj (algebra c w p) := by
  refine Eq.trans ?_ (congrArg (homologyClasses k).obj
    (obj_app_comp (c := c) (w := w) (ComposableArrows.mk₀ p) ⟨0⟩))
  exact congrArg (fun S : ComposableArrows Q 0 =>
    ((homologyNerve k).app (op ⦋0⦌) (c.app (op ⦋0⦌) S) : ComposableArrows (HomologyClasses k) 0).obj 0)
    (ComposableArrows.ext₀ (G := ComposableArrows.mk₀ p ⋙ w) rfl)

/-- The class of an arrow is that of its map of algebras. -/
theorem diagramClasses_map {p q : P} (g : p ⟶ q) :
    Arrow.mk ((diagramClasses c).map (w.map g)) = Arrow.mk ((homologyClasses k).map
      (homOfMap (X := algebra c w p) (Y := algebra c w q) ((unitDiagram c w).algebraHom g))) := by
  refine ComposableArrows.arrowEquiv.symm.injective ?_
  refine (nerve.mk₁_homEquiv_apply _).trans ((ComposableArrows.mk₁_hom _).trans ?_)
  refine Eq.trans ?_ (homologyNerve_app_algebraEdge _)
  refine congrArg ((homologyNerve k).app (op ⦋1⦌)) ?_
  have h₁ := (unitDiagram c w).toAlgebra_simplex_mk₁ g
  rw [simplex_eq] at h₁
  refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app (unitSection_algebra k)
    (op ⦋1⦌)) _).symm.trans h₁)
  exact congrArg (c.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The ring `H₀` of the class at an object, as the homology ring of degree zero there. -/
def classRingIso (p : P) :
    (classesZeroRing k).obj ((diagramClasses c).obj (w.obj p)) ≅
      CommRingCat.of ((unitDiagram c w).zeroRing p) :=
  (classesZeroRing k).mapIso (eqToIso (diagramClasses_obj c w p)) ≪≫
    (zeroClassEquiv (algebra c w p).1).symm.toCommRingCatIso

variable {c w}

/-- The comparisons of the rings commute with the arrows. -/
theorem classRingIso_naturality {p q : P} (g : p ⟶ q) :
    (classesZeroRing k).map ((diagramClasses c).map (w.map g)) ≫ (classRingIso c w q).hom =
      (classRingIso c w p).hom ≫ CommRingCat.ofHom ((unitDiagram c w).zeroMap g) := by
  obtain ⟨e₁, e₂, e⟩ := (Arrow.mk_eq_mk_iff _ _).1 (diagramClasses_map c w g)
  have key : (diagramClasses c).map (w.map g) ≫ eqToHom (diagramClasses_obj c w q) =
      eqToHom (diagramClasses_obj c w p) ≫ (homologyClasses k).map (homOfMap
        (X := algebra c w p) (Y := algebra c w q) ((unitDiagram c w).algebraHom g)) := by
    rw [e]
    simp
  have hsq : zeroRingMap ((unitDiagram c w).algebraHom g) ≫
        (zeroClassEquiv (algebra c w q).1).symm.toCommRingCatIso.hom =
      (zeroClassEquiv (algebra c w p).1).symm.toCommRingCatIso.hom ≫
        CommRingCat.ofHom ((unitDiagram c w).zeroMap g) :=
    CommRingCat.hom_ext (RingHom.ext fun r => (zeroClassEquiv (algebra c w q).1).symm_apply_eq.2
      ((congrArg (homologyZeroMap ((unitDiagram c w).algebraHom g))
        ((zeroClassEquiv (algebra c w p).1).apply_symm_apply r).symm).trans
        (zeroClassEquiv_zeroHomologyMap ((unitDiagram c w).algebraHom g) _).symm))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (((classesZeroRing k).map_comp _ _).symm.trans ((congrArg (classesZeroRing k).map key).trans
      (((classesZeroRing k).map_comp _ _).trans (congrArg (_ ≫ ·)
        (classesZeroRing_map_homOfMap (A := algebra c w p) (B := algebra c w q) _)))))).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hsq).trans (Category.assoc _ _ _).symm)

variable {E : CellExtension R.1} {F : SmallSimplex.{u} ⥤ P}

/-- The scalars of a diagram of copowers. -/
def copowerScalars (h : CopowerStructure E (F ⋙ w ⋙ diagramClasses c)) (Δ : SimplexCategory) :
    R.1.homologyZero →+* (unitDiagram c w).zeroRing (F.obj (AsSmall.up.obj Δ)) :=
  ((classesZeroRing k).map (h.base Δ) ≫ (classRingIso c w _).hom).hom

/-- The coefficients of a diagram of copowers. -/
def copowerCoeff (h : CopowerStructure E (F ⋙ w ⋙ diagramClasses c)) :
    (CellExtension.semifreeTotal E).1.homologyZero →+*
      (unitDiagram c w).zeroRing (F.obj (smallSimplex 0)) :=
  ((classesZeroRing k).map h.point ≫ (classRingIso c w _).hom).hom

/-- The scalars are natural. -/
theorem zeroMap_copowerScalars (h : CopowerStructure E (F ⋙ w ⋙ diagramClasses c))
    {Δ Δ' : SimplexCategory} (f : Δ ⟶ Δ') (r : R.1.homologyZero) :
    (unitDiagram c w).zeroMap (ModuleDiagram.simplexArrow F f) (copowerScalars h Δ r) =
      copowerScalars h Δ' r := by
  refine RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (?_ : ((classesZeroRing k).map (h.base Δ) ≫ (classRingIso c w _).hom) ≫
      CommRingCat.ofHom ((unitDiagram c w).zeroMap (ModuleDiagram.simplexArrow F f)) =
        (classesZeroRing k).map (h.base Δ') ≫ (classRingIso c w _).hom)) r
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (classRingIso_naturality _).symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact ((classesZeroRing k).map_comp _ _).symm.trans
    (congrArg (classesZeroRing k).map (h.base_map f))

/-- The coefficients are over the scalars. -/
theorem copowerCoeff_base (h : CopowerStructure E (F ⋙ w ⋙ diagramClasses c))
    (r : R.1.homologyZero) :
    copowerCoeff h (homologyZeroMap E.incl r) = copowerScalars h ⦋0⦌ r := by
  refine RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (?_ : zeroRingMap E.incl ≫ ((classesZeroRing k).map h.point ≫ (classRingIso c w _).hom) =
        (classesZeroRing k).map (h.base ⦋0⦌) ≫ (classRingIso c w _).hom)) r
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine (congrArg (· ≫ _) (classesZeroRing_map_homOfMap (A := R)
    (B := CellExtension.semifreeTotal E) E.incl).symm).trans ?_
  exact ((classesZeroRing k).map_comp _ _).symm.trans
    (congrArg (classesZeroRing k).map h.incl_point)

/-- The squares at the first vertex and the first coface are pushouts. -/
theorem isPushout_copower (hE : IsFlatMap E.incl)
    (h : CopowerStructure E (F ⋙ w ⋙ diagramClasses c)) (n : ℕ) :
    IsPushout (CommRingCat.ofHom (R := R.1.homologyZero)
        (S := (CellExtension.semifreeTotal E).1.homologyZero) (homologyZeroMap E.incl))
      (CommRingCat.ofHom (copowerScalars h ⦋n⦌))
      (CommRingCat.ofHom (((unitDiagram c w).zeroMap
        (ModuleDiagram.simplexArrow F (ModuleDiagram.firstVertex (n + 1)))).comp (copowerCoeff h)))
      (CommRingCat.ofHom ((unitDiagram c w).zeroMap
        (ModuleDiagram.simplexArrow F (SimplexCategory.δ (0 : Fin (n + 2)))))) := by
  obtain ⟨G, κ, κ', h₁, h₂, h₃⟩ := h.coface n
  let Z := classesZeroRing k
  refine (CellExtension.isPushout_zeroRingMap_push (E := E) (F := G) hE).of_iso (Iso.refl _) (Iso.refl _)
    (Z.mapIso κ.symm ≪≫ classRingIso c w _) (Z.mapIso κ'.symm ≪≫ classRingIso c w _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ?_ ?_ ?_
  · refine Eq.trans ?_ (Category.id_comp _).symm
    refine (Category.assoc _ _ _).symm.trans ?_
    refine congrArg (· ≫ _) ?_
    refine (congrArg (· ≫ _) (classesZeroRing_map_homOfMap (A := R)
      (B := CellExtension.semifreeTotal G) G.incl).symm).trans ((Z.map_comp _ _).symm.trans ?_)
    exact congrArg Z.map (κ.comp_inv_eq.2 h₁.symm)
  · refine Eq.trans ?_ (Category.id_comp _).symm
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_
      ((congrArg (Z.map h.point ≫ ·) (classRingIso_naturality _)).trans
        (Category.assoc _ _ _).symm))
    refine (congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _)
    refine (congrArg (· ≫ _) (classesZeroRing_map_homOfMap (A := CellExtension.semifreeTotal E)
      (B := CellExtension.semifreePushout G E) (E.pushHom G.incl)).symm).trans
        ((Z.map_comp _ _).symm.trans (Eq.trans ?_ (Z.map_comp _ _)))
    exact congrArg Z.map (κ'.comp_inv_eq.2 (h₃.symm.trans (Category.assoc _ _ _).symm))
  · refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_
      ((congrArg (Z.map κ.inv ≫ ·) (classRingIso_naturality _)).trans (Category.assoc _ _ _).symm))
    refine (congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _)
    refine (congrArg (· ≫ _) (classesZeroRing_map_homOfMap (A := CellExtension.semifreeTotal G)
      (B := CellExtension.semifreePushout G E) (E.push G.incl).incl).symm).trans
        ((Z.map_comp _ _).symm.trans (Eq.trans ?_ (Z.map_comp _ _)))
    exact congrArg Z.map ((κ'.comp_inv_eq).2 (((congrArg (κ.inv ≫ ·) h₂).trans
      (κ.inv_hom_id_assoc _)).symm.trans (Category.assoc _ _ _).symm))

/-- The first cofaces are flat. -/
theorem isFlatMap_copower (hE : IsFlatMap E.incl)
    (h : CopowerStructure E (F ⋙ w ⋙ diagramClasses c)) (n : ℕ) :
    IsFlatMap ((unitDiagram c w).algebraHom
      (ModuleDiagram.simplexArrow F (SimplexCategory.δ (0 : Fin (n + 2))))) := by
  obtain ⟨G, κ, κ', -, h₂, -⟩ := h.coface n
  let g := ModuleDiagram.simplexArrow F (SimplexCategory.δ (0 : Fin (n + 2)))
  let m : (CellExtension.semifreeTotal G).1 ⟶ (CellExtension.semifreePushout G E).1 :=
    (E.push G.incl).incl
  obtain ⟨a, a', ha, ha', hh⟩ := exists_square_of_iso
    (A' := CellExtension.semifreeTotal G) (B' := CellExtension.semifreePushout G E)
    ((unitDiagram c w).algebraHom g) m
    (eqToIso (diagramClasses_map c w g).symm ≪≫ Arrow.isoMk κ κ' h₂.symm)
  exact IsFlatMap.of_comp_bijective ha' (IsFlatMap.of_homologyMap_eq
    ((isFlatMap_of_isHomologyBijective ha).comp (CellExtension.isFlatMap_incl_push_incl (E := E) (F := G) hE)) hh.symm)

/-- **The pushout system of a diagram of copowers of a flat extension.** -/
def copowerSystem (hE : IsFlatMap E.incl) (h : CopowerStructure E (F ⋙ w ⋙ diagramClasses c)) :
    (unitDiagram c w).PushoutSystem F (R := R.1.homologyZero)
      (S := (CellExtension.semifreeTotal E).1.homologyZero) (homologyZeroMap E.incl) where
  scalars := copowerScalars h
  zeroMap_scalars := zeroMap_copowerScalars h
  coeff := copowerCoeff h
  coeff_base := copowerCoeff_base h
  isPushout := isPushout_copower hE h
  isSemilinearBaseChange_δ_zero n e := by
    refine (unitDiagram c w).isSemilinearBaseChange_homologyMap _ (isFlatMap_copower hE h n) ?_ e
    rw [simplex_eq]
    exact isCoCartesianEdge_unitSection _

end unitDiagram

end DerivedGeometry

end
