import Canon.ClassicalLanglands.DiscSubtuple
import Canon.Lemmas.ClassicalLanglands.DiscInclusion.Basic
import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing

/-!
# Maps of punctured discs to the curve

The disc around a tuple of points over an algebra maps to the product of the curve with the test
scheme, by the map that restricts to the inclusion on every neighbourhood of the graphs.  So does
its part away from some of the graphs, hence the spectrum of the functions there.  These maps
compose with changes of algebras on both sides and with restriction to punctured discs of fewer
points.

## Main definitions

* `LanglandsStatement.IsDiscToCurve`: the maps from punctured discs to the curve.
-/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
  ClassicalLanglands

namespace ClassicalLanglands

variable {B : Scheme.{u}} {X S S' : Over B} {ι : Type v} [Fintype ι] {κ : Type w} [Fintype κ]
  [IsAffine S'.left]

/-- The functions on the test scheme as functions on the disc. -/
def testToDisc (x : κ → (S' ⟶ X)) : Γ(S'.left, ⊤) ⟶ discRing x :=
  limit.lift ((graphsNeighbourhood x).op ⋙ Scheme.Γ)
    { pt := Γ(S'.left, ⊤)
      π :=
        { app := fun n => ((graphsIdeal x ^ (n.unop + 1)).subschemeι ≫ pullback.snd _ _).appTop
          naturality := fun n m f => by
            refine (Category.id_comp _).trans (Eq.trans ?_ (Scheme.Hom.comp_appTop
              ((graphsNeighbourhood x).map f.unop) _))
            exact congrArg Scheme.Hom.appTop
              (Scheme.IdealSheafData.inclusion_subschemeι_assoc _ _).symm } }

/-- The disc lies over the test scheme. -/
def discToTest (x : κ → (S' ⟶ X)) : affineDisc x ⟶ S'.left :=
  Spec.map (testToDisc x) ≫ S'.left.isoSpec.inv

theorem neighbourhoodToDisc_discToTest (x : κ → (S' ⟶ X)) (n : ℕ) :
    neighbourhoodToDisc x n ≫ discToTest x =
      (graphsIdeal x ^ (n + 1)).subschemeι ≫ pullback.snd _ _ := by
  have hl : testToDisc x ≫ limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ) (op n) =
      ((graphsIdeal x ^ (n + 1)).subschemeι ≫ pullback.snd X.hom S'.hom).appTop :=
    limit.lift_π _ _
  have comp : ∀ {Z : Scheme.{u}} {R R' R'' : CommRingCat.{u}} (t : Z ⟶ Spec R) (g : R' ⟶ R)
      (g' : R'' ⟶ R') (j : Spec R'' ⟶ S'.left),
      (t ≫ Spec.map g) ≫ Spec.map g' ≫ j = (t ≫ Spec.map (g' ≫ g)) ≫ j := by
    intros; simp
  refine (comp (((graphsNeighbourhood x).obj n).toSpecΓ)
    (limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ) (op n)) (testToDisc x) _).trans ?_
  refine (congrArg (fun m : Γ(S'.left, ⊤) ⟶ Γ((graphsNeighbourhood x).obj n, ⊤) =>
    (_ ≫ Spec.map m) ≫ _) hl).trans ?_
  refine (congrArg (· ≫ S'.left.isoSpec.inv) (Scheme.toSpecΓ_naturality
    ((graphsIdeal x ^ (n + 1)).subschemeι ≫ pullback.snd _ _)).symm).trans ?_
  rw [Category.assoc, ← Scheme.isoSpec_hom, Iso.hom_inv_id, Category.comp_id]

omit [IsAffine S'.left] in
/-- Changes of test scheme compose. -/
theorem testMap_comp_testMap {T : Over B} (b : T ⟶ S') (a : S' ⟶ S) :
    testMap (X := X) b ≫ testMap a = testMap (b ≫ a) := by
  apply pullback.hom_ext
  · simp only [testMap, pullback.map]
    rw [Category.assoc]
    erw [pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst]
    simp
  · simp only [testMap, pullback.map]
    rw [Category.assoc]
    erw [pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd]
    simp

variable [IsSeparated X.hom] {a : S' ⟶ S} {x : ι → (S ⟶ X)} {x' : κ → (S' ⟶ X)}

omit [IsAffine S'.left] in
/-- The map of the affine discs of a subtuple. -/
abbrev IsSubtuple.affineMap (h : IsSubtuple a x x') : affineDisc x' ⟶ affineDisc x :=
  Spec.map h.discMap

omit [IsAffine S'.left] in
/-- Restriction of discs on the neighbourhoods. -/
theorem IsSubtuple.neighbourhoodToDisc_discMap (h : IsSubtuple a x x') (n : ℕ) :
    neighbourhoodToDisc x' n ≫ h.affineMap =
      h.neighbourhoodMap.app n ≫ neighbourhoodToDisc x n := by
  change (_ ≫ Spec.map _) ≫ Spec.map _ = _ ≫ _ ≫ Spec.map _
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Spec.map_comp h.discMap _).symm).trans ?_)
  refine (congrArg (fun m => _ ≫ Spec.map m) (limMap_π _ _)).trans ?_
  refine (congrArg (_ ≫ ·) (Spec.map_comp _ _)).trans ?_
  exact (Scheme.toSpecΓ_naturality_assoc (h.neighbourhoodMap.app n) _).symm

/-- The disc of a subtuple has an inclusion compatible with one of the disc of the tuple. -/
theorem IsSubtuple.exists_isDiscInclusion [B.IsSeparated] [IsAffine S.left] (h : IsSubtuple a x x')
    {i : affineDisc x ⟶ pullback X.hom S.hom} (hi : IsDiscInclusion x i) :
    ∃ i', IsDiscInclusion x' i' ∧ i' ≫ testMap a = h.affineMap ≫ i := by
  have hfst : ∀ n, neighbourhoodToDisc x' n ≫ h.affineMap ≫ i ≫ pullback.fst _ _ =
      (graphsIdeal x' ^ (n + 1)).subschemeι ≫ pullback.fst _ _ := fun n => by
    rw [← Category.assoc, h.neighbourhoodToDisc_discMap, Category.assoc, ← Category.assoc _ i]
    refine (congrArg (_ ≫ ·) (congrArg (· ≫ _) (hi n))).trans ?_
    refine (h.neighbourhoodMap_ι_assoc n _).trans ((Category.assoc _ _ _).trans
      (congrArg ((graphsIdeal x' ^ (n + 1)).subschemeι ≫ ·) ?_))
    rw [testMap, pullback.map, pullback.lift_fst, Category.comp_id]
  have hsnd := neighbourhoodToDisc_discToTest x'
  have w : (h.affineMap ≫ i ≫ pullback.fst _ _) ≫ X.hom = discToTest x' ≫ S'.hom := by
    have hB : ∀ n, neighbourhoodToDisc x' n ≫
        ((h.affineMap ≫ i ≫ pullback.fst _ _) ≫ X.hom) =
          neighbourhoodToDisc x' n ≫ discToTest x' ≫ S'.hom := fun n => by
      rw [← Category.assoc, hfst, ← Category.assoc (neighbourhoodToDisc x' n), hsnd]
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm)
    exact hom_ext_of_tower (Z := fun n => (graphsNeighbourhood x').obj n)
      (fun n => limit.π ((graphsNeighbourhood x').op ⋙ Scheme.Γ) (op n))
      (fun r hr => eq_zero_of_forall_mem_discKer x' r fun n => (mem_discKer x').2 (hr n))
      fun n => (Category.assoc _ _ _).symm.trans (Eq.trans (hB n) (Category.assoc _ _ _))
  have hi' : IsDiscInclusion x' (pullback.lift _ _ w) := fun n => by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (hfst n))
    · exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (hsnd n))
  have := isSeparated_pullback (X := X) (S := S)
  refine ⟨_, hi', hom_ext_of_tower (Z := fun n => (graphsNeighbourhood x').obj n)
    (fun n => limit.π ((graphsNeighbourhood x').op ⋙ Scheme.Γ) (op n))
    (fun r hr => eq_zero_of_forall_mem_discKer x' r fun n => (mem_discKer x').2 (hr n))
    fun n => (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))⟩
  change neighbourhoodToDisc x' n ≫ _ = neighbourhoodToDisc x' n ≫ _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ testMap a) (hi' n)).trans ?_)
  refine (h.neighbourhoodMap_ι n).symm.trans ?_
  refine (congrArg (h.neighbourhoodMap.app n ≫ ·) (hi n)).symm.trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ i) (h.neighbourhoodToDisc_discMap n)).symm.trans (Category.assoc _ _ _))

end ClassicalLanglands

namespace LanglandsStatement

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- A map from the spectrum of the functions on a punctured disc to the curve times a test scheme,
over a map of algebras, is the one given by the inclusion of the disc: on the punctured disc its
first component is that of an inclusion of the disc, and its second one is the map of algebras. -/
def IsDiscToCurve {R : CommAlgCat.{u} k} (D : PuncturedDiscData X) (φ : R ⟶ D.algebra)
    (g : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ X ⊗ testScheme R) : Prop :=
  ∃ i, IsDiscInclusion D.tuple i ∧
    (puncturedAt D.tuple D.puncturedLabels).toSpecΓ ≫ g.left =
      (puncturedAt D.tuple D.puncturedLabels).ι ≫ i ≫ testMap (testHom φ)

/-- A further map of algebras on the side of the curve. -/
theorem IsDiscToCurve.comp_testHom {R R' : CommAlgCat.{u} k} {D : PuncturedDiscData X}
    {φ : R' ⟶ D.algebra} {g : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶
      X ⊗ testScheme R'} (h : IsDiscToCurve D φ g) (ψ : R ⟶ R') :
    IsDiscToCurve D (ψ ≫ φ) (g ≫ X ◁ testHom ψ) := by
  obtain ⟨i, hi, e⟩ := h
  refine ⟨i, hi, ?_⟩
  have hw : (X ◁ testHom ψ).left = testMap (X := X) (testHom ψ) := rfl
  have hc : testMap (X := X) (testHom φ) ≫ testMap (testHom ψ) = testMap (testHom (ψ ≫ φ)) :=
    (testMap_comp_testMap _ _).trans (congrArg testMap (PuncturedDiscData.testHom_comp ψ φ).symm)
  rw [Over.comp_left, hw]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    (congrArg (fun m => _ ≫ i ≫ m) hc))

/-- A restriction to a punctured disc of fewer points. -/
theorem IsDiscToCurve.functionsTestHom_comp {R : CommAlgCat.{u} k} {D D' : PuncturedDiscData X}
    {φ : R ⟶ D.algebra} {g : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶
      X ⊗ testScheme R} (h : IsDiscToCurve D φ g) (f : D ⟶ D') :
    IsDiscToCurve D' (φ ≫ f.map) (testHom (PuncturedDiscData.functionsFunctor.map f) ≫ g) := by
  obtain ⟨i, hi, e⟩ := h
  obtain ⟨i', hi', hmap⟩ := (PuncturedDiscData.isSubtuple f).exists_isDiscInclusion hi
  refine ⟨i', hi', ?_⟩
  let s := (PuncturedDiscData.isSubtuple f)
  have he := PuncturedDiscData.puncturedAt_le f
  change _ ≫ Spec.map ((Spec.map s.discMap).appLE _ _ he) ≫ g.left = _
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [Scheme.Opens.toSpecΓ_SpecMap_appLE]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [Scheme.Hom.resLE_comp_ι, PuncturedDiscData.testHom_comp]
  have hc : testMap (X := X) (testHom f.map) ≫ testMap (testHom φ) =
      testMap (testHom f.map ≫ testHom φ) := testMap_comp_testMap _ _
  rw [← hc]
  exact (Category.assoc (puncturedAt D'.tuple D'.puncturedLabels).ι _ _).trans (congrArg (_ ≫ ·)
    (((Category.assoc s.affineMap i _).symm.trans (congrArg (· ≫ _) hmap.symm)).trans
      (Category.assoc i' _ _)))

end LanglandsStatement
