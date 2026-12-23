/-
Tests of the complexes of tangles up to homotopy.
-/
import Canon.BarNatan.DottedOperationAbove
import Canon.BarNatan.FormalComplex.Sanity
import Canon.FoamCategories.Kirby.LocalMove.TangleHomotopy
import Canon.Lemmas.BarNatan.DottedInvariance
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.NonzeroSummands
import Canon.Lemmas.FoamCategories.Kirby.WhiskerBijective
import Canon.Lemmas.FoamCategories.Kirby.Windows.CircleBlock

/-!
# Tests of complexes of tangles up to homotopy

* Every object and every map is a class; maps have equal classes exactly when they are homotopic,
  and complexes have isomorphic classes exactly when they are homotopy equivalent.
* The complexes of finite length are a full subcategory.
* In each homological degree the shifted smoothings and their morphisms of degree zero are a full
  subcategory; between different degrees there are no maps.
* Degrees add under composition and under planar arc diagrams, so a dotted cobordism of degree
  `q - q'` is a map from `O{q}` to `O'{q'}`, and the composite of two is their composite.
* Straight strands with different shifts are not isomorphic, and a circle is the sum of two shifted
  copies of the empty smoothing.
* Planar arc diagrams act on the classes, of maps and of complexes.
* The Khovanov complexes of two diagrams of one tangle have isomorphic classes.
-/

noncomputable section

namespace FurtherNotions.TangleHomotopy

open CategoryTheory CategoryTheory.Limits BarNatan FoamCat

variable {k : Type} [CommRing k] {n : ℕ}

section Classes

variable {X Y : CochainComplex (Mat_ (ShiftedDotted k n)) ℤ}

/-- **Maps have equal classes exactly when they are homotopic.** -/
theorem map_eq_iff (f g : X ⟶ Y) :
    (tangleClass k n).map f = (tangleClass k n).map g ↔ Nonempty (Homotopy f g) :=
  ⟨fun h => ⟨HomotopyCategory.homotopyOfEq _ _ h⟩,
    fun ⟨h⟩ => HomotopyCategory.eq_of_homotopy _ _ h⟩

/-- **Complexes have isomorphic classes exactly when they are homotopy equivalent.** -/
theorem nonempty_iso_iff :
    Nonempty ((tangleClass k n).obj X ≅ (tangleClass k n).obj Y) ↔
      Nonempty (HomotopyEquiv X Y) :=
  ⟨fun ⟨e⟩ => ⟨HomotopyCategory.homotopyEquivOfIso e⟩,
    fun ⟨e⟩ => ⟨HomotopyCategory.isoOfHomotopyEquiv e⟩⟩

/-- Every map is the class of a chain map. -/
theorem exists_map_eq (f : (tangleClass k n).obj X ⟶ (tangleClass k n).obj Y) :
    ∃ g : X ⟶ Y, (tangleClass k n).map g = f :=
  (tangleClass k n).map_surjective f

/-- Every object is the class of one complex. -/
theorem existsUnique_obj_eq (Z : TangleHomotopyCategory k n) :
    ∃! K : CochainComplex (Mat_ (ShiftedDotted k n)) ℤ, (tangleClass k n).obj K = Z :=
  ⟨Z.as, rfl, fun _ h => congrArg CategoryTheory.Quotient.as h⟩

end Classes

/-- **Complexes of finite length**, as in the source, form a full subcategory, `KomH`.  It consists
of the complexes that are homotopy equivalent to one of finite length. -/
theorem exists_fullyFaithful_komH (k : Type) [CommRing k] (n : ℕ) :
    ∃ F : KomH (Mat_ (ShiftedDotted k n)) ⥤ TangleHomotopyCategory k n, F.Full ∧ F.Faithful ∧
      KomH.quotient _ ⋙ F = (finiteLength (Mat_ (ShiftedDotted k n))).ι ⋙ tangleClass k n ∧
      ∀ K, F.essImage ((tangleClass k n).obj K) ↔
        ∃ L, finiteLength _ L ∧ Nonempty (HomotopyEquiv L K) := by
  obtain ⟨F, hf, hf', hF⟩ := FormalComplexSanity.exists_fullyFaithful_to_homotopyCategory
    (C := Mat_ (ShiftedDotted k n))
  refine ⟨F, hf, hf', hF, fun K => ⟨fun ⟨L, ⟨e⟩⟩ => ⟨L.as.obj, L.as.property, ?_⟩,
    fun ⟨L, hL, ⟨e⟩⟩ => ⟨(KomH.quotient _).obj ⟨L, hL⟩, ?_⟩⟩⟩
  · exact ⟨HomotopyCategory.homotopyEquivOfIso (eqToIso (Functor.congr_obj hF L.as).symm ≪≫ e)⟩
  · exact ⟨eqToIso (Functor.congr_obj hF ⟨L, hL⟩) ≪≫ HomotopyCategory.isoOfHomotopyEquiv e⟩

section Degrees

variable (k n) in
/-- Shifted smoothings, and their morphisms of degree zero, in the homological degree `a`. -/
def inDegree (a : ℤ) : ShiftedDotted k n ⥤ TangleHomotopyCategory k n where
  obj X := (tangleClass k n).obj (oneSummand _ a X)
  map f := (tangleClass k n).map (oneSummandHom a f)
  map_id X := (congrArg (tangleClass k n).map (HomologicalComplex.hom_ext _ _ fun i => funext fun x =>
    funext fun y => by
      obtain rfl : x = y := Subsingleton.elim (α := PLift (i = a)) _ _
      exact (Mat_.id_apply_self ((oneSummand (ComplexShape.up ℤ) a X).X i) x).symm)).trans
    ((tangleClass k n).map_id _)
  map_comp f g := (congrArg (tangleClass k n).map (HomologicalComplex.hom_ext _ _ fun i =>
    funext fun x => funext fun _ =>
      (Fintype.sum_subsingleton (fun _ : PLift (i = a) => f ≫ g) x).symm)).trans
    ((tangleClass k n).map_comp _ _)

instance inDegree_additive (a : ℤ) : (inDegree k n a).Additive where
  map_add {_ _ f g} := (congrArg (tangleClass k n).map (HomologicalComplex.hom_ext
    (oneSummandHom a (f + g)) (oneSummandHom a f + oneSummandHom a g) fun _ => rfl)).trans
    ((tangleClass k n).map_add)

/-- **In each homological degree the morphisms of degree zero are all the maps.** -/
theorem bijective_inDegree (a : ℤ) (X Y : ShiftedDotted k n) :
    Function.Bijective ((inDegree k n a).map : (X ⟶ Y) → _) :=
  map_oneSummandHom_bijective a

/-- Between different homological degrees there are no maps. -/
theorem eq_zero_of_ne {a b : ℤ} (h : a ≠ b) {X Y : ShiftedDotted k n}
    (f : (inDegree k n a).obj X ⟶ (inDegree k n b).obj Y) : f = 0 :=
  eq_zero_of_oneSummand h f

variable {O O' O'' : Smoothing n}

variable (k) in
/-- A dotted cobordism as a map of shifted smoothings, its degree being the difference of the
shifts. -/
def cobordism (C : DottedCobordism O O') {q q' : ℤ} (h : C.deg = q - q') :
    ShiftedDotted.of k O q ⟶ ShiftedDotted.of k O' q' :=
  ShiftedDotted.homMk k (Cob3Dotl.homMk k C) (ShiftedDotted.homMk_mem_shiftedHom_of_deg C h)

/-- **Degrees add under composition**, and the classes of two dotted cobordisms compose to the
class of their composite. -/
theorem cobordism_comp (a : ℤ) (C : DottedCobordism O O') (C' : DottedCobordism O' O'')
    {q q' q'' : ℤ} (h : C.deg = q - q') (h' : C'.deg = q' - q'') :
    ∃ h'' : (C.comp C').deg = q - q'',
      (inDegree k n a).map (cobordism k C h) ≫ (inDegree k n a).map (cobordism k C' h') =
        (inDegree k n a).map (cobordism k (C.comp C') h'') := by
  have h'' : (C.comp C').deg = q - q'' := by rw [DottedCobordism.deg_comp, h, h']; ring
  exact ⟨h'', ((inDegree k n a).map_comp _ _).symm.trans (congrArg _
    (WideSubcategory.hom_ext _ (Cob3Dotl.homMk_comp k C C')))⟩

/-- **Degrees add under planar arc diagrams**, and so do the shifts. -/
theorem deg_planar {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} (D : ArcDiagram ι ks n)
    (hD : D.IsDrawable) {P Q : ∀ i, Smoothing (ks i)} (C : ∀ i, DottedCobordism (P i) (Q i))
    {q q' : ι → ℤ} (h : ∀ i, (C i).deg = q i - q' i) :
    ∃ h' : (D.dotMap C).deg = (∑ i, q i) - ∑ i, q' i,
      (D.shiftedDotOp hD).map (fun i => cobordism k (C i) (h i)) = cobordism k (D.dotMap C) h' := by
  have h' : (D.dotMap C).deg = (∑ i, q i) - ∑ i, q' i := by
    rw [D.deg_dotMap hD, Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib]
  exact ⟨h', WideSubcategory.hom_ext _ (D.dotlMap_homMk k hD C)⟩

/-- Straight strands, in the homological degree `a` and with the shift `q`. -/
abbrev strands (k : Type) [CommRing k] (n : ℕ) (a q : ℤ) : TangleHomotopyCategory k (n + n) :=
  (inDegree k (n + n) a).obj
    (ShiftedDotted.of k (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) q)

/-- Straight strands have no map to straight strands of a smaller shift. -/
theorem eq_zero_of_lt {a q q' : ℤ} (h : q' < q) (f : strands k n a q ⟶ strands k n a q') :
    f = 0 := by
  obtain ⟨g, rfl⟩ := (bijective_inDegree a _ _).2 f
  have : IsEmpty (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)).Loop :=
    Fintype.card_eq_zero_iff.1 (Smoothing.loopCount_ofDiagram _)
  rw [eq_zero_of_bareDisks_deg_lt _ _ ?_ g, Functor.map_zero]
  have h1 := two_mul_arcCircles_of_pair_eq
    (O := Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))
    (O' := Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) rfl
  have h2 := two_mul_card_even (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))
  have h3 := deg_bareDisks (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))
    (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))
  rw [Fintype.card_eq_zero] at h3
  change (bareDisks (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))
    (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))).deg < q - q'
  omega

/-- **Both degrees are seen**: shifted straight strands are isomorphic only if they agree. -/
theorem strands_iso_iff [Nontrivial k] {a a' q q' : ℤ} :
    Nonempty (strands k n a q ≅ strands k n a' q') ↔ a = a' ∧ q = q' := by
  refine ⟨fun ⟨e⟩ => ?_, fun ⟨h, h'⟩ => h ▸ h' ▸ ⟨Iso.refl _⟩⟩
  have key : ∀ b r, 𝟙 (strands k n b r) ≠ 0 := fun b r h0 =>
    id_shiftedDotted_ne_zero _ ((bijective_inDegree b _ _).1
      (((inDegree k (n + n) b).map_id _).trans (h0.trans (Functor.map_zero _ _ _).symm)))
  have ha : a = a' := by
    by_contra h
    exact key a q (by rw [← e.hom_inv_id, eq_zero_of_ne h e.hom, zero_comp])
  subst ha
  refine ⟨rfl, le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)⟩
  · exact key a q (by rw [← e.hom_inv_id, eq_zero_of_lt h e.hom, zero_comp])
  · exact key a q (by rw [← e.hom_inv_id, eq_zero_of_lt h e.inv, comp_zero])

/-- **Delooping**: a circle is the sum of two empty smoothings, shifted down and up by one. -/
theorem circle_summands (a q : ℤ) :
    Nonempty (TwoSummands ((inDegree k 0 a).obj (ShiftedDotted.of k (Smoothing.circles 1) q))
      ((inDegree k 0 a).obj (ShiftedDotted.of k (Smoothing.circles 0) (q - 1)))
      ((inDegree k 0 a).obj (ShiftedDotted.of k (Smoothing.circles 0) (q + 1)))) :=
  ⟨(ShiftedDotted.circleSummands q).map (inDegree k 0 a)⟩

end Degrees

section Planar

variable {ι : Type} [Fintype ι] [LinearOrder ι] {ks : ι → ℕ} (D : ArcDiagram ι ks n)
  (hD : D.IsDrawable) {Ω Ω' : ∀ i, CochainComplex (Mat_ (ShiftedDotted k (ks i))) ℤ}
  (hΩ : ∀ i, boundedAbove (Ω i)) (hΩ' : ∀ i, boundedAbove (Ω' i))

/-- **Planar arc diagrams act on classes of maps.** -/
theorem planar_map_eq {f g : ∀ i, Ω i ⟶ Ω' i}
    (h : ∀ i, (tangleClass k (ks i)).map (f i) = (tangleClass k (ks i)).map (g i)) :
    (tangleClass k n).map (boundedAboveMap (ArcDiagram.isSlotAdditive_shiftedDotOp k D hD)
        (Or.inl rfl) hΩ hΩ' f) =
      (tangleClass k n).map (boundedAboveMap (ArcDiagram.isSlotAdditive_shiftedDotOp k D hD)
        (Or.inl rfl) hΩ hΩ' g) :=
  (map_eq_iff _ _).2 (nonempty_homotopy_boundedAboveMap hΩ hΩ' _ _ f g fun i =>
    ((map_eq_iff _ _).1 (h i)).some)

/-- **Planar arc diagrams act on classes of complexes.** -/
theorem planar_obj_iso
    (h : ∀ i, Nonempty ((tangleClass k (ks i)).obj (Ω i) ≅ (tangleClass k (ks i)).obj (Ω' i))) :
    Nonempty ((tangleClass k n).obj (D.aboveComplexOp hD (Or.inl rfl) Ω hΩ) ≅
      (tangleClass k n).obj (D.aboveComplexOp hD (Or.inl rfl) Ω' hΩ')) :=
  nonempty_iso_iff.2 (nonempty_homotopyEquiv_boundedAboveOperation hΩ hΩ' _ _ fun i =>
    nonempty_iso_iff.1 (h i))

end Planar

/-- **The class of the Khovanov complex is an invariant of the tangle.** -/
theorem khovanov_invariant {s : List Bool} {T T' : OrientedTangleDiagram s}
    (h : (Quot.mk _ T : OrientedTangle s) = Quot.mk _ T') (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (lo' : LinearOrder T'.Crossing) (so' : LinearOrder T'.State) :
    Nonempty ((tangleClass k s.length).obj (dottedKhovanovComplex k T lo so).obj ≅
      (tangleClass k s.length).obj (dottedKhovanovComplex k T' lo' so').obj) :=
  nonempty_iso_iff.2 ((KomH.nonempty_iso_iff _ _).1
    (nonempty_komH_iso_dottedKhovanovComplex k h lo so lo' so'))

end FurtherNotions.TangleHomotopy

end
