/-
The values of objects cut into pieces and the morphisms from their pieces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.Data
import Canon.Bridge.Proofs.FactorizationHomology.Products.UniversalHom

/-!
# Values of objects cut into pieces

An object cut into pieces gets a universal target of the categories of its pieces, the category
of the piece itself when there is only one.  Over every
family of such objects this gives a morphism with universal coordinates, through which the
isomorphisms of morphisms of families are read.

* `Cutting.value`: the category of an object.
* `Cutting.leg`, `Cutting.isUniversalHom_leg`: the morphism from the categories of the pieces.
* `IsUniversalHom.exists_cell`, `IsUniversalHom.cell_eq`: isomorphisms after such a morphism.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam OperadicNerve

universe w

section Cells

variable {k : Type w} [CommRing k] {X Y Z : PrOp.Fam.{w} k}

/-- An isomorphism of functors between morphisms with equal index maps, as an isomorphism of
morphisms of families. -/
def cellOfIso {g g' : Y ⟶ Z} (h : PrOp.Fam.Hom.index g = PrOp.Fam.Hom.index g')
    (e : PrOp.Fam.Hom.functor g ≅ PrOp.Fam.Hom.functor g') : g ⟶ g' :=
  ⟨e, funext fun o => by
    cases o with
    | none => exact g.2.1.trans g'.2.1.symm
    | some i => exact congrFun h i⟩

/-- Isomorphic morphisms of families have the same index map. -/
theorem index_eq_of_cell {g g' : Y ⟶ Z} (a : g ⟶ g') :
    PrOp.Fam.Hom.index g = PrOp.Fam.Hom.index g' :=
  funext fun i => congrFun a.2 (some i)

/-- The components of an isomorphism of morphisms of families cancel. -/
theorem cellApp_cancel {g g' : Y ⟶ Z} (a : g ⟶ g') {y : Y.total} {o : Z.total}
    {u v : o ⟶ (PrOp.Fam.Hom.functor g).obj y} (h : u ≫ cellApp a y = v ≫ cellApp a y) : u = v :=
  (cancel_mono (a.1.app y).hom).1 h

namespace IsUniversalHom

variable {e : X ⟶ Y}

/-- Isomorphisms after a morphism with universal coordinates are agreed on its values. -/
theorem cell_eq (he : IsUniversalHom e) {g g' : Y ⟶ Z} {a a' : g ⟶ g'}
    (h : ∀ x, cellApp a ((PrOp.Fam.Hom.functor e).obj x) =
      cellApp a' ((PrOp.Fam.Hom.functor e).obj x)) : a = a' :=
  hom₂_ext ((he.bijective_whiskerLeft g g' (index_eq_of_cell a)).1
    (NatTrans.ext (funext h)))

/-- An isomorphism of the composites with a morphism with universal coordinates comes from an
isomorphism. -/
theorem exists_cell (he : IsUniversalHom e) {g g' : Y ⟶ Z}
    (h : PrOp.Fam.Hom.index g = PrOp.Fam.Hom.index g') (a : e ≫ g ⟶ e ≫ g') :
    ∃ b : g ⟶ g', ∀ x, cellApp b ((PrOp.Fam.Hom.functor e).obj x) = cellApp a x := by
  obtain ⟨η, hη⟩ := (he.bijective_whiskerLeft g g' h).2 a.1.hom
  obtain ⟨η', hη'⟩ := (he.bijective_whiskerLeft g' g h.symm).2 a.1.inv
  have h₁ : η ≫ η' = 𝟙 _ := (he.bijective_whiskerLeft g g rfl).1 <|
    (Functor.whiskerLeft_comp _ η η').trans ((congrArg₂ (· ≫ ·) hη hη').trans
      (a.1.hom_inv_id.trans (Functor.whiskerLeft_id' _).symm))
  have h₂ : η' ≫ η = 𝟙 _ := (he.bijective_whiskerLeft g' g' rfl).1 <|
    (Functor.whiskerLeft_comp _ η' η).trans ((congrArg₂ (· ≫ ·) hη' hη).trans
      (a.1.inv_hom_id.trans (Functor.whiskerLeft_id' _).symm))
  exact ⟨cellOfIso h ⟨η, η', h₁, h₂⟩, fun x => congr_app hη x⟩

end IsUniversalHom

end Cells

/-- The functor of an equality of categories. -/
def carrierCast {k : Type w} [CommRing k] {C C' : Pr.{w, w, w+1} k} (h : C = C') :
    C.carrier ⥤ C'.carrier :=
  match h with
  | rfl => 𝟭 _

/-- A universal functor stays universal when its variables are renamed by a bijection. -/
theorem isUniversal_of_bijective {k : Type w} [CommRing k] {I J : Type} [DecidableEq I]
    [DecidableEq J] (ι : J → I) (hι : Function.Bijective ι) (C : I → Pr.{w, w, w+1} k)
    (C' : J → Pr.{w, w, w+1} k) (h : ∀ j, C (ι j) = C' j) {P : Pr.{w, w, w+1} k}
    {T : (∀ j, (C' j).carrier) ⥤ P.carrier}
    (hT : IsUniversal (piTests fun j => idTests (C' j)) (idTests P) T) :
    IsUniversal (piTests fun i => idTests (C i)) (idTests P)
      (Functor.pi' (fun j => Pi.eval (fun i => (C i).carrier) (ι j) ⋙ carrierCast (h j)) ⋙ T) := by
  obtain rfl : (fun j => C (ι j)) = C' := funext h
  exact (IsUniversal.of_equivalence
    (Pi.equivalenceOfEquiv (fun i => (C i).carrier) (Equiv.ofBijective ι hι)).symm
    fun D G => isTested_comap_iff (Equiv.ofBijective ι hι) fun i => idTests (C i)).comp hT

/-- A functor of one variable is universal: evaluation. -/
theorem isUniversal_eval_of_card_eq_one {k : Type w} [CommRing k] {n : ℕ} (hn : n = 1)
    (C : Fin n → Pr.{w, w, w+1} k) (i : Fin n) :
    IsUniversal (piTests fun j => idTests (C j)) (idTests (C i))
      (Pi.eval (fun j => (C j).carrier) i) := by
  subst hn
  obtain rfl : i = 0 := Subsingleton.elim _ _
  let e : (∀ j, (C j).carrier) ≌ (C 0).carrier := CategoryTheory.Equivalence.mk
    (Pi.eval (fun j => (C j).carrier) 0)
    (Functor.pi' fun j => match j with | 0 => 𝟭 _)
    (NatIso.pi' fun j => match j with | 0 => Iso.refl _) (Iso.refl _)
  have key : ∀ x : ∀ j, (C j).carrier, single x 0 ⋙ Pi.eval (fun j => (C j).carrier) 0 = 𝟭 _ :=
    fun x => single_comp_eval_self x 0
  refine IsUniversal.of_equivalence e fun D G => ?_
  rw [isTested_pi_iff]
  refine ⟨fun h j x => ?_, fun h => ?_⟩
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact Eq.mpr (congrArg (IsTested _) ((congrArg (· ⋙ G) (key x)).trans G.id_comp)) h
  · let x₀ : ∀ j, (C j).carrier := fun j => (nonempty_carrier (C j)).some
    exact Eq.mp (congrArg (IsTested _) ((congrArg (· ⋙ G) (key x₀)).trans G.id_comp)) (h 0 x₀)

namespace Cutting

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {Q : FamClass U hC} {κ : Type} {piece : κ → C} {P : C → Prop}
  (d : Cutting U piece P) (A : κ → Pr.{w, w, w+1} k)

open scoped Classical in
/-- The category of an object with a universal functor from those of its pieces: the coordinate
when there is one piece. -/
def valueData (M : C) (h : P M) :
    Σ' P' : Pr.{w, w, w+1} k, {T : (∀ a, (A (d.colour M h a)).carrier) ⥤ P'.carrier //
      IsUniversal (piTests fun a => idTests (A (d.colour M h a))) (idTests P') T} :=
  if hc : d.card M h = 1 then
    ⟨A (d.colour M h ⟨0, hc.symm ▸ zero_lt_one⟩), _,
      isUniversal_eval_of_card_eq_one hc (fun a => A (d.colour M h a)) ⟨0, hc.symm ▸ zero_lt_one⟩⟩
  else
    ⟨(exists_isUniversal _ fun a => A (d.colour M h a)).choose,
      (exists_isUniversal _ fun a => A (d.colour M h a)).choose_spec.choose,
      (exists_isUniversal _ fun a => A (d.colour M h a)).choose_spec.choose_spec⟩

/-- The category of an object: that of its piece when there is one, and otherwise a universal
target of the categories of its pieces. -/
def value (M : C) (h : P M) : Pr.{w, w, w+1} k :=
  (d.valueData A M h).1

/-- The universal functor from the categories of the pieces to that of the object. -/
def unionFunctor (M : C) (h : P M) :
    (∀ a, (A (d.colour M h a)).carrier) ⥤ (d.value A M h).carrier :=
  (d.valueData A M h).2.1

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
theorem isUniversal_unionFunctor (M : C) (h : P M) :
    IsUniversal (piTests fun a => idTests (A (d.colour M h a))) (idTests (d.value A M h))
      (d.unionFunctor A M h) :=
  (d.valueData A M h).2.2

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
/-- An object with one piece has its category. -/
theorem value_eq_of_card_eq_one {M : C} {h : P M} (hc : d.card M h = 1)
    (a : Fin (d.card M h)) : d.value A M h = A (d.colour M h a) := by
  rw [value, valueData, dif_pos hc]
  refine congrArg (fun b => A (d.colour M h b)) (Fin.ext ?_)
  have := a.2
  omega

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
/-- At one piece the universal functor is the coordinate. -/
theorem unionFunctor_of_card_eq_one {M : C} {h : P M} (hc : d.card M h = 1)
    (a : Fin (d.card M h)) :
    d.unionFunctor A M h ⋙ carrierCast (d.value_eq_of_card_eq_one A hc a) =
      Pi.eval (fun b => (A (d.colour M h b)).carrier) a := by
  have e : ∀ (v : Σ' P' : Pr.{w, w, w+1} k,
      {T : (∀ a, (A (d.colour M h a)).carrier) ⥤ P'.carrier //
        IsUniversal (piTests fun a => idTests (A (d.colour M h a))) (idTests P') T}) hT,
      v = ⟨A (d.colour M h a), Pi.eval (fun b => (A (d.colour M h b)).carrier) a, hT⟩ →
        ∀ h₁ : v.1 = A (d.colour M h a),
          v.2.1 ⋙ carrierCast h₁ = Pi.eval (fun b => (A (d.colour M h b)).carrier) a := by
    rintro _ hT rfl h₁
    rfl
  refine e _ (isUniversal_eval_of_card_eq_one hc (fun b => A (d.colour M h b)) a) ?_ _
  obtain rfl : a = ⟨0, hc.symm ▸ zero_lt_one⟩ := Fin.ext (by have := a.2; omega)
  rw [valueData, dif_pos hc]

/-- The categories of the members of a family. -/
abbrev memberValues (X : Q.In P) : PrOp.Fam.{w} k :=
  PrOp.Fam.of fun j => d.value A (X.1.fam.2 j) (X.2 j)

theorem index_union_place (X : Q.In P) (j : Fin X.1.fam.1) (a : Fin (d.memberCard X j)) :
    OperadicNerve.Fam.Hom.index (d.union X) (d.place X ⟨j, a⟩) = some j :=
  (d.index_union X _).trans (congrArg (fun p => some p.1) ((d.place X).symm_apply_apply ⟨j, a⟩))

/-- The pieces of a member, among those sent to it. -/
abbrev pieceAt (X : Q.In P) (j : Fin X.1.fam.1) (a : Fin (d.memberCard X j)) :
    {i // OperadicNerve.Fam.Hom.index (d.union X) i = some j} :=
  ⟨d.place X ⟨j, a⟩, d.index_union_place X j a⟩

theorem bijective_pieceAt (X : Q.In P) (j : Fin X.1.fam.1) :
    Function.Bijective (d.pieceAt X j) := by
  refine ⟨fun a b e => ?_, fun i => ?_⟩
  · exact eq_of_heq (Sigma.mk.inj ((d.place X).injective (congrArg Subtype.val e))).2
  · obtain ⟨⟨j', a⟩, hi⟩ := (d.place X).surjective i.1
    have hj : j' = j := Option.some_injective _ <|
      (d.index_union_place X j' a).symm.trans
        ((congrArg (OperadicNerve.Fam.Hom.index (d.union X)) hi).trans i.2)
    subst hj
    exact ⟨a, Subtype.ext hi⟩

/-- A coordinate of the morphism from the categories of the pieces: the universal functor of the
member at its pieces. -/
def legCoord (X : Q.In P) (j : Fin X.1.fam.1) :
    (∀ i : {i // OperadicNerve.Fam.Hom.index (d.union X) i = some j},
      (A (d.flatColour X i.1)).carrier) ⥤ (d.value A (X.1.fam.2 j) (X.2 j)).carrier :=
  Functor.pi' (fun a => Pi.eval
      (fun i : {i // OperadicNerve.Fam.Hom.index (d.union X) i = some j} =>
        (A (d.flatColour X i.1)).carrier) (d.pieceAt X j a) ⋙
        carrierCast (congrArg A (d.flatColour_place X j a))) ⋙
    d.unionFunctor A (X.1.fam.2 j) (X.2 j)

theorem isUniversal_legCoord (X : Q.In P) (j : Fin X.1.fam.1) :
    IsUniversal
      (piTests fun i : {i // OperadicNerve.Fam.Hom.index (d.union X) i = some j} =>
        idTests (A (d.flatColour X i.1)))
      (idTests (d.value A (X.1.fam.2 j) (X.2 j))) (d.legCoord A X j) :=
  isUniversal_of_bijective (d.pieceAt X j) (d.bijective_pieceAt X j) _ _
    (fun a => congrArg A (d.flatColour_place X j a)) (d.isUniversal_unionFunctor A _ (X.2 j))

/-- The morphism from the categories of the pieces over a family. -/
def leg (X : Q.In P) : piecesValue A (d.flatColour X) ⟶ d.memberValues A X :=
  let α := OperadicNerve.Fam.Hom.index (d.union X)
  PrOp.Fam.Hom.mk' (Y := d.memberValues A X) α (d.legCoord A X)
    fun j => isTested_multi_iff.1 ((d.isUniversal_legCoord A X j).tested (G := 𝟭 _)
      (isTested_id_iff.2 ⟨inferInstance, inferInstance, inferInstance⟩))

theorem index_leg (X : Q.In P) :
    PrOp.Fam.Hom.index (d.leg A X) = OperadicNerve.Fam.Hom.index (d.union X) :=
  rfl

theorem isUniversalHom_leg (X : Q.In P) : IsUniversalHom (d.leg A X) :=
  fun j => ⟨d.legCoord A X j, d.isUniversal_legCoord A X j, rfl⟩

/-- A coordinate of the morphism from the categories of the pieces only reads the pieces of its
member, through the universal functor of the member. -/
theorem functor_leg_eval (X : Q.In P) (j : Fin X.1.fam.1) :
    PrOp.Fam.Hom.functor (d.leg A X) ⋙ Pi.eval (fun l => (d.memberValues A X).cat l) j =
      Functor.pi' (fun a => Pi.eval (fun i => (A (d.flatColour X i)).carrier) (d.place X ⟨j, a⟩) ⋙
          carrierCast (congrArg A (d.flatColour_place X j a))) ⋙
        d.unionFunctor A (X.1.fam.2 j) (X.2 j) :=
  rfl

end Cutting

end FactorizationHomology.Bridge

end
