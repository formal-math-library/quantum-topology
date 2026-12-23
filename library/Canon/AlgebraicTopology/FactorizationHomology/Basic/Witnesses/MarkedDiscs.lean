import Canon.AlgebraicTopology.FactorizationHomology.Marked

/-!
# The disjoint union of marked discs

Marked manifolds, with the embeddings that reach every marked point, are symmetric monoidal under
disjoint union, and a disjoint union of marked discs is one again. So a disc algebra is a module
over itself: its value at a marked disc is the one at the disc without the mark.

* `AdditionalLemmas.DiscAlgebra.markedMonoidal`, `AdditionalLemmas.DiscAlgebra.markedSymmetric`: the disjoint
  union of marked manifolds.
* `AdditionalLemmas.DiscAlgebra.forgetMarksModule`: a disc algebra as a module over itself.
* `AdditionalLemmas.DiscAlgebra.act`: the action of a disc algebra on a module.
* `AdditionalLemmas.DiscAlgebra.markedBool`: products along pairs of morphisms of marked discs that do
  not make a module.
-/

open CategoryTheory MonoidalCategory Topology

noncomputable section

namespace AdditionalLemmas.DiscAlgebra

variable {n : ℕ} {L : Type}

/-- Forgetting the marks. -/
def forgetMarks (n : ℕ) (L : Type) : MarkedMfld n L ⥤ OrientedMfld n where
  obj := MarkedMfld.toOrientedMfld
  map φ := φ.1

instance : (forgetMarks n L).Faithful where
  map_injective h := Subtype.ext h

/-- An isomorphism of oriented manifolds that respects the labels is one of marked manifolds. -/
def markedIso {M N : MarkedMfld n L} (e : M.toOrientedMfld ≅ N.toOrientedMfld)
    (he : ∀ p, N.mark (e.hom.1 p) = M.mark p) : M ≅ N where
  hom := ⟨e.hom, he, fun q _ => ⟨e.inv.1 q, congr($(e.inv_hom_id).1 q)⟩⟩
  inv := ⟨e.inv, fun q => (he _).symm.trans (congrArg N.mark congr($(e.inv_hom_id).1 q)),
    fun p _ => ⟨e.hom.1 p, congr($(e.hom_inv_id).1 p)⟩⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

/-- The disjoint union of marked manifolds. -/
def markedSum (M N : MarkedMfld n L) : MarkedMfld n L where
  toOrientedMfld := M.toOrientedMfld ⊗ N.toOrientedMfld
  mark := Sum.elim M.mark N.mark
  finite_mark := ((M.finite_mark.image Sum.inl).union (N.finite_mark.image Sum.inr)).subset <| by
    rintro (p | p) hp
    exacts [Or.inl ⟨p, hp, rfl⟩, Or.inr ⟨p, hp, rfl⟩]

/-- The disjoint union of two embeddings of marked manifolds. -/
def markedSumMap {M M' N N' : MarkedMfld n L} (f : M ⟶ M') (g : N ⟶ N') :
    markedSum M N ⟶ markedSum M' N' :=
  ⟨f.1 ⊗ₘ g.1, by rintro (p | p); exacts [f.2.1 p, g.2.1 p], by
    rintro (q | q) hq
    · obtain ⟨p, hp⟩ := f.2.2 q hq
      exact ⟨Sum.inl p, congrArg Sum.inl hp⟩
    · obtain ⟨p, hp⟩ := g.2.2 q hq
      exact ⟨Sum.inr p, congrArg Sum.inr hp⟩⟩

/-- The disjoint union of marked manifolds with its coherence isomorphisms. -/
abbrev markedStruct (n : ℕ) (L : Type) : MonoidalCategoryStruct (MarkedMfld n L) where
  tensorObj := markedSum
  whiskerLeft M _ _ f := markedSumMap (𝟙 M) f
  whiskerRight f N := markedSumMap f (𝟙 N)
  tensorHom := markedSumMap
  tensorUnit := MarkedMfld.unmarked (𝟙_ _)
  associator M N P := markedIso (α_ M.toOrientedMfld N.toOrientedMfld P.toOrientedMfld) (by
    rintro ((p | p) | p) <;> rfl)
  leftUnitor M := markedIso (λ_ M.toOrientedMfld) (by rintro (p | p); exacts [p.elim, rfl])
  rightUnitor M := markedIso (ρ_ M.toOrientedMfld) (by rintro (p | p); exacts [rfl, p.elim])

attribute [local instance] markedStruct

/-- The disjoint union of marked manifolds is that of oriented manifolds. -/
def markedInducing (n : ℕ) (L : Type) : Monoidal.InducingFunctorData (forgetMarks n L) where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  tensorHom_eq f g := Subtype.ext (SmoothMfld.hom_ext (by rintro (x | x) <;> rfl))
  whiskerRight_eq f N := Subtype.ext (SmoothMfld.hom_ext (by rintro (x | x) <;> rfl))
  whiskerLeft_eq M _ _ f := Subtype.ext (SmoothMfld.hom_ext (by rintro (x | x) <;> rfl))
  rightUnitor_eq M := Subtype.ext (SmoothMfld.hom_ext (by rintro (x | x); exacts [rfl, x.elim]))
  leftUnitor_eq M := Subtype.ext (SmoothMfld.hom_ext (by rintro (x | x); exacts [x.elim, rfl]))
  associator_eq M N P := Subtype.ext (SmoothMfld.hom_ext (by rintro ((x | x) | x) <;> rfl))

/-- Marked manifolds are monoidal under disjoint union. -/
abbrev markedMonoidal (n : ℕ) (L : Type) : MonoidalCategory (MarkedMfld n L) :=
  Monoidal.induced _ (markedInducing n L)

attribute [local instance] markedMonoidal

/-- The disjoint union of marked manifolds is symmetric. -/
abbrev markedSymmetric (n : ℕ) (L : Type) : SymmetricCategory (MarkedMfld n L) where
  braiding M N := markedIso (β_ M.toOrientedMfld N.toOrientedMfld) (by rintro (p | p) <;> rfl)
  braiding_naturality_left f Z :=
    Subtype.ext (BraidedCategory.braiding_naturality_left f.1 Z.toOrientedMfld)
  braiding_naturality_right X _ _ f :=
    Subtype.ext (BraidedCategory.braiding_naturality_right X.toOrientedMfld f.1)
  symmetry X Y := Subtype.ext (SymmetricCategory.symmetry X.toOrientedMfld Y.toOrientedMfld)
  hexagon_reverse X Y Z := Subtype.ext
    (BraidedCategory.hexagon_reverse X.toOrientedMfld Y.toOrientedMfld Z.toOrientedMfld)
  hexagon_forward X Y Z := Subtype.ext
    (BraidedCategory.hexagon_forward X.toOrientedMfld Y.toOrientedMfld Z.toOrientedMfld)

attribute [local instance] markedSymmetric

/-- Forgetting the marks commutes with disjoint union. -/
abbrev forgetMarksBraided (n : ℕ) (L : Type) : (forgetMarks n L).Braided where
  __ := Monoidal.fromInducedMonoidal _ (markedInducing n L)
  braided _ _ := Subtype.ext (SmoothMfld.hom_ext (by rintro (x | x) <;> rfl))

attribute [local instance] forgetMarksBraided

/-- The disjoint union of two disjoint unions of marked discs is one. -/
theorem isMonoidal_markedDisc (n : ℕ) (L : Type) :
    (MarkedMfld.IsDiscUnion (n := n) (L := L)).IsMonoidal where
  prop_unit := ⟨0, fun i => i.elim0, fun i => i.elim0, Set.eq_univ_of_forall fun x => x.elim,
    fun i => i.elim0⟩
  prop_tensor := by
    rintro M N ⟨k, ι, hd, hc, hm⟩ ⟨l, κ, hd', hc', hm'⟩
    refine ⟨k + l, Fin.addCases (fun i => ι i ≫ unionInl M.toOrientedMfld N.toOrientedMfld)
      fun i => κ i ≫ unionInr M.toOrientedMfld N.toOrientedMfld,
      fun a b => ?_, Set.eq_univ_of_forall ?_, fun a => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
        refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;> intro hij <;>
        simp only [Fin.addCases_left, Fin.addCases_right] <;>
        rw [Set.disjoint_left] <;> rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      · exact Set.disjoint_left.1 (hd fun h => hij (congrArg _ h)) ⟨x, rfl⟩
          ⟨y, Sum.inl_injective hy⟩
      · exact Sum.inr_ne_inl hy
      · exact Sum.inl_ne_inr hy
      · exact Set.disjoint_left.1 (hd' fun h => hij (congrArg _ h)) ⟨x, rfl⟩
          ⟨y, Sum.inr_injective hy⟩
    · rintro (x | x)
      · obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 (hc ▸ Set.mem_univ x)
        exact Set.mem_iUnion.2 ⟨Fin.castAdd l i, y, by simp only [Fin.addCases_left]; rfl⟩
      · obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 (hc' ▸ Set.mem_univ x)
        exact Set.mem_iUnion.2 ⟨Fin.natAdd k i, y, by simp only [Fin.addCases_right]; rfl⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
        simp only [Fin.addCases_left, Fin.addCases_right] <;>
        rintro _ ⟨⟨x, rfl⟩, hx⟩ _ ⟨⟨y, rfl⟩, hy⟩
      exacts [congrArg Sum.inl (hm i ⟨⟨x, rfl⟩, hx⟩ ⟨⟨y, rfl⟩, hy⟩),
        congrArg Sum.inr (hm' i ⟨⟨x, rfl⟩, hx⟩ ⟨⟨y, rfl⟩, hy⟩)]

attribute [local instance] isMonoidal_markedDisc

/-- The disc without the mark. -/
def forgetMarksDisc (n : ℕ) (L : Type) :
    MarkedDisc n L ⥤ (OrientedMfld.IsDiscUnion (n := n)).FullSubcategory :=
  ObjectProperty.lift _ (MarkedMfld.IsDiscUnion.ι ⋙ forgetMarks n L) fun U =>
    let ⟨k, disc, hdisj, hcover, _⟩ := U.property
    ⟨k, disc, hdisj, hcover⟩

theorem discHom_ext {X Y : (OrientedMfld.IsDiscUnion (n := n)).FullSubcategory} {f g : X ⟶ Y}
    (h : ∀ x, f.hom.1 x = g.hom.1 x) : f = g :=
  InducedCategory.hom_ext (Subtype.ext (SmoothMfld.hom_ext h))

/-- Forgetting the marks of discs commutes with disjoint union. -/
abbrev forgetMarksDiscBraided (n : ℕ) (L : Type) : (forgetMarksDisc n L).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => discHom_ext (by rintro (x | x) <;> rfl)
      μIso_hom_natural_right := fun _ _ => discHom_ext (by rintro (x | x) <;> rfl)
      associativity := fun _ _ _ => discHom_ext (by rintro ((x | x) | x) <;> rfl)
      left_unitality := fun _ => discHom_ext (by rintro (x | x); exacts [x.elim, rfl])
      right_unitality := fun _ => discHom_ext (by rintro (x | x); exacts [rfl, x.elim]) }
  braided _ _ := discHom_ext (by rintro (x | x) <;> rfl)

attribute [local instance] forgetMarksDiscBraided

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- The marked discs as manifolds. -/
abbrev markedU (n : ℕ) (L : Type) : MarkedDisc n L ⥤ SmoothMfld n :=
  MarkedMfld.IsDiscUnion.ι ⋙ forgetMarks n L ⋙ OrientedMfld.toSmooth n

theorem continuous_forgetMarksDisc_map {X Y : MarkedDisc n L} :
    Continuous fun φ : X ⟶ Y => (forgetMarksDisc n L).map φ :=
  continuous_induced_rng.2 ((continuous_induced_dom (f := fun φ : X.obj ⟶ Y.obj => φ.1)).comp
    (continuous_induced_dom (f := fun φ : X ⟶ Y => φ.hom)))

/-- A disc algebra, seen on marked discs. -/
def forgetMarksAlgebra (L : Type)
    (F : IsotopyDiscAlgebra (OrientedMfld.IsDiscUnion.ι ⋙ OrientedMfld.toSmooth n) C) :
    IsotopyDiscAlgebra (markedU n L) C :=
  let G := forgetMarksDisc n L
  { toFunctor := G ⋙ F.toFunctor
    isotopy := fun h => F.isotopy (h.map continuous_forgetMarksDisc_map)
    unit := fun X => F.unit (G.obj X)
    isIso_unit := fun X => F.isIso_unit (G.obj X)
    mul := fun i j => F.mul (G.map i) (G.map j)
    isIso_mul := fun i j => F.isIso_mul (G.map i) (G.map j)
    mul_natural := fun i j i' j' hij hij' a b c hi hj => F.mul_natural (G.map i) (G.map j)
      (G.map i') (G.map j') hij hij' (G.map a) (G.map b) (G.map c) (congrArg G.map hi)
      (congrArg G.map hj)
    mul_comm := fun i j => F.mul_comm (G.map i) (G.map j)
    mul_assoc := fun a b w k c d i w' hab hwk hcd hiw h₁ h₂ h₃ => F.mul_assoc (G.map a) (G.map b)
      (G.map w) (G.map k) (G.map c) (G.map d) (G.map i) (G.map w') hab hwk hcd hiw
      (congrArg G.map h₁) (congrArg G.map h₂) (congrArg G.map h₃)
    unit_mul := fun e => F.unit_mul (G.map e) }

/-- The products of a disc algebra, seen on marked discs. -/
abbrev forgetMarksProducts (L : Type)
    (F : IsotopyDiscAlgebra (OrientedMfld.IsDiscUnion.ι ⋙ OrientedMfld.toSmooth n) C) :
    UnionProducts (forgetMarksAlgebra L F) where
  toBraided := inferInstanceAs (forgetMarksDisc n L ⋙ F.toFunctor).Braided
  μ_map {X Y Z} i j hij e hi hj := by
    refine Eq.trans ?_ (UnionProducts.μ_map (F := F) ((forgetMarksDisc n L).map i)
      ((forgetMarksDisc n L).map j) hij ((forgetMarksDisc n L).map e) hi hj)
    exact congrArg (· ≫ _) ((Functor.LaxMonoidal.comp_μ (forgetMarksDisc n L) F.toFunctor X Y).trans
      ((congrArg _ (F.toFunctor.map_id _)).trans (Category.comp_id _)))

theorem eq_zero_of_mark_ne_none {l : L} {x : EuclideanSpace ℝ (Fin n)}
    (hx : (MarkedMfld.markedEuclidean n l).mark x ≠ none) : x = 0 := by
  by_contra h
  exact hx (if_neg h)

/-- The disc with its centre marked. -/
def markedDisc (n : ℕ) (l : L) : MarkedDisc n L where
  obj := MarkedMfld.markedEuclidean n l
  property := ⟨1, fun _ => 𝟙 _, fun i j hij => (hij (Subsingleton.elim i j)).elim,
    Set.iUnion_eq_univ_iff.2 fun x => ⟨0, x, rfl⟩, fun _ _ hx _ hy =>
      (eq_zero_of_mark_ne_none hx.2).trans (eq_zero_of_mark_ne_none hy.2).symm⟩

/-- A disc algebra as a module over itself: the value at a marked disc is that at the disc. -/
def forgetMarksModule (l : L)
    (F : IsotopyDiscAlgebra (OrientedMfld.IsDiscUnion.ι ⋙ OrientedMfld.toSmooth n) C) :
    DiscModule _ C (markedU n L) (MarkedDisc.ofDisc n L) (markedDisc n l) F where
  toDiscAlgebra := forgetMarksAlgebra L F
  products := forgetMarksProducts L F
  forgetIso := Iso.refl _
  restrict := Iso.refl _
  restrict_mul i k _ _ := by
    refine Eq.trans ?_ (Category.comp_id _).symm
    exact (congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)
  restrict_unit X hX _ := Category.comp_id _

/-- The action of the algebra on a module by an embedding `e` of discs `X` and the marked disc, side
by side, in the marked disc. -/
def act {D : Type*} [Category D] {U : D ⥤ SmoothMfld n} [∀ X Y : D, TopologicalSpace (X ⟶ Y)]
    {Dm : Type*} [Category Dm] [MonoidalCategory Dm] [SymmetricCategory Dm]
    [∀ X Y : Dm, TopologicalSpace (X ⟶ Y)] {Um : Dm ⥤ SmoothMfld n} [Um.Braided] {j : D ⥤ Dm}
    {marked : Dm} {A : IsotopyDiscAlgebra U C} (M : DiscModule U C Um j marked A) {X : D}
    (e : j.obj X ⊗ marked ⟶ marked) : A.toFunctor.obj X ⊗ M.obj ⟶ M.obj :=
  M.restrict.inv.app X ▷ M.obj ≫
    Functor.LaxMonoidal.μ M.toDiscAlgebra.toFunctor (j.obj X) marked ≫
      M.toDiscAlgebra.toFunctor.map e

/-- Having a marked point. -/
def IsMarked (Z : MarkedDisc n L) : Prop :=
  ∃ p, Z.obj.mark p ≠ none

theorem isMarked_iff_of_hom {Z Z' : MarkedDisc n L} (f : Z ⟶ Z') : IsMarked Z ↔ IsMarked Z' := by
  refine ⟨fun ⟨p, hp⟩ => ⟨f.hom.1.1 p, fun h => hp ((f.hom.2.1 p).symm.trans h)⟩, fun ⟨q, hq⟩ => ?_⟩
  obtain ⟨p, rfl⟩ := f.hom.2.2 q hq
  exact ⟨p, fun h => hq ((f.hom.2.1 p).trans h)⟩

/-- A disjoint union of two marked manifolds has no marked point if both are embedded by morphisms,
since both reach every marked point. -/
theorem not_isMarked_of_isDisjointCover {X Y Z : MarkedDisc n L} {i : X ⟶ Z} {j : Y ⟶ Z}
    (hij : IsotopyDiscAlgebra.IsDisjointCover (markedU n L) i j) : ¬IsMarked Z := fun ⟨p, hp⟩ =>
  Set.disjoint_left.1 hij.1 (i.hom.2.2 p hp) (j.hom.2.2 p hp)

/-- The set with one element at the discs without marked point and a set with two elements at all
others, however many marked points they have. -/
def markedBool (n : ℕ) (L : Type) : IsotopyDiscAlgebra (markedU n L) Type where
  toFunctor :=
    { obj := fun Z => IsMarked Z → Bool
      map := fun f => TypeCat.ofHom fun g h => g ((isMarked_iff_of_hom f).2 h) }
  isotopy _ := rfl
  unit X hX := TypeCat.ofHom fun _ h => (hX.false h.choose).elim
  isIso_unit X hX := (isIso_iff_bijective _).2
    ⟨fun _ _ _ => rfl, fun g => ⟨PUnit.unit, funext fun h => (hX.false h.choose).elim⟩⟩
  mul i j hij := TypeCat.ofHom fun _ h => (not_isMarked_of_isDisjointCover hij h).elim
  isIso_mul i j hij := by
    have h := not_isMarked_of_isDisjointCover hij
    have hi := mt (isMarked_iff_of_hom i).1 h
    have hj := mt (isMarked_iff_of_hom j).1 h
    exact (isIso_iff_bijective _).2
      ⟨fun p q _ => Prod.ext (funext fun h => (hi h).elim) (funext fun h => (hj h).elim),
        fun g => ⟨(fun h => (hi h).elim, fun h => (hj h).elim), funext fun h' => (h h').elim⟩⟩
  mul_natural _ _ _ _ _ hij' _ _ _ _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
    funext fun h => (not_isMarked_of_isDisjointCover hij' h).elim
  mul_comm _ _ hij _ := ConcreteCategory.hom_ext _ _ fun _ =>
    funext fun h => (not_isMarked_of_isDisjointCover hij h).elim
  mul_assoc _ _ _ _ _ _ _ _ _ hwk _ _ _ _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
    funext fun h => (not_isMarked_of_isDisjointCover hwk h).elim
  unit_mul _ _ he := ConcreteCategory.hom_ext _ _ fun _ =>
    funext fun h => (not_isMarked_of_isDisjointCover he h).elim

/-- This is no module over its value at the disc: that at two marked discs is not the product of
those at each of them. -/
theorem isEmpty_unionProducts_markedBool (n : ℕ) (l : L) :
    IsEmpty (UnionProducts (markedBool n L)) := by
  refine ⟨fun h => ?_⟩
  let F := (markedBool n L).toFunctor
  let Z := markedDisc n l
  have hZ : IsMarked Z := ⟨(0 : EuclideanSpace ℝ (Fin n)), fun h => by
    simpa using (if_pos rfl).symm.trans h⟩
  have hZZ : IsMarked (Z ⊗ Z) := ⟨Sum.inl hZ.choose, hZ.choose_spec⟩
  have e : (IsMarked Z → Bool) × (IsMarked Z → Bool) ≃ (IsMarked (Z ⊗ Z) → Bool) :=
    (Functor.Monoidal.μIso F Z Z).toEquiv
  have : Unique (IsMarked Z) := ⟨⟨hZ⟩, fun _ => rfl⟩
  have : Unique (IsMarked (Z ⊗ Z)) := ⟨⟨hZZ⟩, fun _ => rfl⟩
  have e' := ((Equiv.funUnique _ _).prodCongr (Equiv.funUnique _ _)).symm.trans
    (e.trans (Equiv.funUnique _ _))
  simpa using Fintype.card_congr e'

end AdditionalLemmas.DiscAlgebra
