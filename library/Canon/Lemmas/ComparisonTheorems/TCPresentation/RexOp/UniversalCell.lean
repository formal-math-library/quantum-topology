/-
1-cells of families of finitely cocomplete linear categories with universal coordinates.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Multilinear.Substitution
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Multilinear.Universal
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.Cells
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Rows.SymmetricMonoidal

/-!
# 1-cells with universal coordinates

A 1-cell of families has universal coordinates when each of its coordinates is, as a functor of the
variables sent to it, a universal functor of several variables.  Composition with such a 1-cell is
an equivalence between the 1-cells over a map of indices and the 1-cells over the composite.

* `ComparisonTheorems.TCPresentation.RexOp.IsUniversalHom`: the condition.
* `ComparisonTheorems.TCPresentation.RexOp.IsUniversalHom.isUniversalCell`: composition with such a 1-cell
  is an equivalence.
-/

universe w

open CategoryTheory CategoryTheory.Limits TensorCat

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [CommRing k]

/-- A functor of several variables is universal when composition with it is an equivalence between
the functors that are right exact and linear in each variable. -/
theorem isUniversal_iff {I : Type} [DecidableEq I] {C : I → RexCat.{w, w, w + 1} k}
    {P : RexCat.{w, w, w + 1} k} {T : (∀ i, C i) ⥤ P} :
    IsUniversal (piTests fun i => idTests (C i)) (idTests P) T ↔ IsUniversalMultilinear k T := by
  constructor
  · intro h
    refine ⟨?_, fun E F hF => ?_, fun E G G' hG hG' => ?_⟩
    · exact isTested_multi_iff.1 ((h.tested (G := 𝟭 P) (isTested_id_iff.2
        ⟨inferInstance, inferInstance, inferInstance⟩)).of_iso T.rightUnitor)
    · obtain ⟨G, hG, e⟩ := h.exists_factor (isTested_multi_iff.2 hF)
      exact ⟨G, isTested_id_iff.1 hG, e⟩
    · exact h.bijective (isTested_id_iff.2 hG) (isTested_id_iff.2 hG')
  · intro h
    refine ⟨fun {D G} hG => ?_, fun {D G G'} hG hG' => ?_, fun {D F} hF => ?_⟩
    · exact isTested_multi_iff.2 fun i x => rexFunctors_comp k D (F := PrTensor.single x i ⋙ T)
        (h.isRightExactMultilinear i x) (isTested_id_iff.1 hG)
    · exact h.bijective_whiskerLeft D G G' (isTested_id_iff.1 hG) (isTested_id_iff.1 hG')
    · obtain ⟨G, hG, e⟩ := h.exists_comp_iso D F (isTested_multi_iff.1 hF)
      exact ⟨G, isTested_id_iff.2 hG, e⟩

section Cat

variable {A B C : Type*} [Category A] [Category B] [Category C]

/-- Composition with `A₁` is bijective on transformations between functors factoring through
`B₁` when the compositions with `B₁` and with `A₁ ⋙ B₁` are. -/
theorem bijective_whiskerLeft_of_comp {E : Type*} [Category E] (A₁ : A ⥤ B) (B₁ : B ⥤ C)
    {S : A ⥤ C} (h : A₁ ⋙ B₁ = S) {G G' : C ⥤ E} {H H' : B ⥤ E} (hH : H = B₁ ⋙ G)
    (hH' : H' = B₁ ⋙ G')
    (hB : Function.Bijective fun η : G ⟶ G' => Functor.whiskerLeft B₁ η)
    (hS : Function.Bijective fun η : G ⟶ G' => Functor.whiskerLeft S η) :
    Function.Bijective fun η : H ⟶ H' => Functor.whiskerLeft A₁ η := by
  subst h hH hH'
  exact (Function.Bijective.of_comp_iff _ hB).1 hS

/-- Composition with a functor is bijective on transformations between functors to a product
when it is so in each coordinate. -/
theorem bijective_whiskerLeft_pi {L : Type*} {Z : L → Type*} [∀ l, Category (Z l)] (A₁ : A ⥤ B)
    {F F' : B ⥤ ∀ l, Z l}
    (h : ∀ l, Function.Bijective fun η : F ⋙ Pi.eval Z l ⟶ F' ⋙ Pi.eval Z l =>
      Functor.whiskerLeft A₁ η) :
    Function.Bijective fun η : F ⟶ F' => Functor.whiskerLeft A₁ η := by
  refine ⟨fun η η' e => NatTrans.ext (funext fun y => funext fun l => ?_), fun θ => ?_⟩
  · exact congr_app ((h l).1 (a₁ := Functor.whiskerRight η (Pi.eval Z l))
      (a₂ := Functor.whiskerRight η' (Pi.eval Z l))
      (congrArg (fun τ : A₁ ⋙ F ⟶ A₁ ⋙ F' => Functor.whiskerRight τ (Pi.eval Z l)) e)) y
  · choose η hη using fun l => (h l).2 (Functor.whiskerRight θ (Pi.eval Z l))
    refine ⟨{ app := fun y l => (η l).app y
              naturality := fun y y' u => funext fun l => (η l).naturality u },
      NatTrans.ext (funext fun x => funext fun l => congr_app (hη l) x)⟩

end Cat

namespace RexOp

variable {X Y Z : RexOp.{w} k}

/-- Forgetting variables is fully faithful on natural transformations. -/
theorem bijective_whiskerLeft_comap (X : RexOp.{w} k) (p : Fin X.size → Prop) {D : Type*}
    [Category D] (G G' : (∀ i : {i // p i}, X.cat i.1) ⥤ D) :
    Function.Bijective fun η : G ⟶ G' =>
      Functor.whiskerLeft (Pi.comap (fun i => (X.cat i : Type (w + 1))) Subtype.val) η := by
  have := fun i => nonempty_cat X i
  have := essSurj_comap_val (fun i => (X.cat i : Type (w + 1))) p
  have := full_comap_val (fun i => (X.cat i : Type (w + 1))) p
  exact (Function.bijective_iff_existsUnique _).2 fun θ => existsUnique_whiskerLeft_eq _ θ

/-- A 1-cell of families has universal coordinates when every coordinate is a universal functor of
the variables sent to it. -/
def IsUniversalHom (e : X ⟶ Y) : Prop :=
  ∀ j : Fin Y.size, ∃ T : (∀ i : {i : Fin X.size // e.index i = some j}, X.cat i.1) ⥤ Y.cat j,
    IsUniversalMultilinear k T ∧
      e.functor ⋙ Pi.eval (fun j => (Y.cat j : Type (w + 1))) j =
        Pi.comap (fun i => (X.cat i : Type (w + 1))) Subtype.val ⋙ T

/-- The coordinates of a 1-cell, with respect to a map equal to its index map. -/
theorem exists_coord (g : X ⟶ Z) {α : Fin X.size → Option (Fin Z.size)} (hα : g.index = α)
    (l : Fin Z.size) :
    ∃ G : (∀ i : {i : Fin X.size // α i = some l}, X.cat i.1) ⥤ Z.cat l,
      IsRightExactMultilinear k G ∧
        g.functor ⋙ Pi.eval (fun l => (Z.cat l : Type (w + 1))) l =
          Pi.comap (fun i => (X.cat i : Type (w + 1))) Subtype.val ⋙ G := by
  subst hα
  exact g.2 l

namespace IsUniversalHom

variable {e : X ⟶ Y}

/-- After a 1-cell with universal coordinates, the variables used by a coordinate of a second
1-cell receive a universal functor. -/
theorem exists_substitution (he : IsUniversalHom e) (β : Fin Y.size → Option (Fin Z.size))
    (l : Fin Z.size) :
    ∃ P : (∀ i : {i : Fin X.size // (e.index i).bind β = some l}, X.cat i.1) ⥤
        ∀ j : {j : Fin Y.size // β j = some l}, Y.cat j.1,
      IsUniversal
          (piTests fun i : {i : Fin X.size // (e.index i).bind β = some l} => idTests (X.cat i.1))
          (piTests fun j : {j : Fin Y.size // β j = some l} => idTests (Y.cat j.1)) P ∧
        e.functor ⋙ Pi.comap (fun j => (Y.cat j : Type (w + 1))) Subtype.val =
          Pi.comap (fun i => (X.cat i : Type (w + 1))) Subtype.val ⋙ P := by
  choose T hT hTeq using fun j : {j : Fin Y.size // β j = some l} => he j.1
  let ι : ∀ j : {j : Fin Y.size // β j = some l}, {i : Fin X.size // e.index i = some j.1} →
      {i : Fin X.size // (e.index i).bind β = some l} :=
    fun j i => ⟨i.1, by rw [i.2]; exact j.2⟩
  have hι : Function.Bijective fun p : Σ j : {j : Fin Y.size // β j = some l},
      {i : Fin X.size // e.index i = some j.1} => ι p.1 p.2 := by
    refine ⟨?_, fun i => ?_⟩
    · rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ ⟨⟨j', hj'⟩, ⟨i', hi'⟩⟩ h
      obtain rfl : i = i' := congrArg Subtype.val h
      obtain rfl : j = j' := Option.some_injective _ (hi.symm.trans hi')
      rfl
    · obtain ⟨j, hij, hjl⟩ := Option.bind_eq_some_iff.1 i.2
      exact ⟨⟨⟨j, hjl⟩, ⟨i.1, hij⟩⟩, rfl⟩
  refine ⟨_, IsUniversal.substitution
    (C := fun i : {i : Fin X.size // (e.index i).bind β = some l} => X.cat i.1) ι hι
    (P := fun j => Y.cat j.1) (T := T) fun j => isUniversal_iff.2 (hT j), ?_⟩
  exact Functor.pi_ext _ _ fun j => hTeq j

/-- Composition with a 1-cell with universal coordinates is fully faithful on the natural
transformations between 1-cells with the same index map. -/
theorem bijective_whiskerLeft (he : IsUniversalHom e) (g g' : Y ⟶ Z) (h : g.index = g'.index) :
    Function.Bijective fun η : g.functor ⟶ g'.functor => Functor.whiskerLeft e.functor η := by
  refine bijective_whiskerLeft_pi _ fun l => ?_
  obtain ⟨P, hP, hPeq⟩ := he.exists_substitution g.index l
  obtain ⟨G, hG, hGeq⟩ := exists_coord g rfl l
  obtain ⟨G', hG', hG'eq⟩ := exists_coord g' h.symm l
  refine bijective_whiskerLeft_of_comp _ _ hPeq hGeq hG'eq
    (bijective_whiskerLeft_comap Y _ G G') ?_
  exact (bijective_whiskerLeft_comap X _ (P ⋙ G) (P ⋙ G')).comp
    (hP.bijective (isTested_multi_iff.2 hG) (isTested_multi_iff.2 hG'))

/-- Every 1-cell over a composite map of indices factors, up to isomorphism, through a 1-cell with
universal coordinates. -/
theorem exists_comp_iso (he : IsUniversalHom e) (h : X ⟶ Z) (β : Fin Y.size → Option (Fin Z.size))
    (hh : h.index = fun i => (e.index i).bind β) :
    ∃ g : Y ⟶ Z, g.index = β ∧ Nonempty ((e ≫ g).functor ≅ h.functor) := by
  have key : ∀ l : Fin Z.size,
      ∃ G : (∀ j : {j : Fin Y.size // β j = some l}, Y.cat j.1) ⥤ Z.cat l,
        IsRightExactMultilinear k G ∧
          Nonempty (e.functor ⋙ Pi.comap (fun j => (Y.cat j : Type (w + 1))) Subtype.val ⋙ G ≅
            h.functor ⋙ Pi.eval (fun l => (Z.cat l : Type (w + 1))) l) := by
    intro l
    obtain ⟨P, hP, hPeq⟩ := he.exists_substitution β l
    obtain ⟨H, hH, hHeq⟩ := exists_coord h hh l
    obtain ⟨G, hG, ⟨e'⟩⟩ := hP.exists_factor (isTested_multi_iff.2 hH)
    refine ⟨G, isTested_multi_iff.1 hG, ⟨?_⟩⟩
    rw [← Functor.assoc, hPeq, hHeq, Functor.assoc]
    exact Functor.isoWhiskerLeft _ e'
  choose G hG hGiso using key
  exact ⟨Hom.ofFamily β G hG, rfl, ⟨NatIso.pi' fun l => (hGiso l).some⟩⟩

/-- **Composition with a 1-cell with universal coordinates is an equivalence** between the 1-cells
over a map of indices and the 1-cells over the composite. -/
theorem isUniversalCell (he : IsUniversalHom e) : IsUniversalCell (baseMap (proj k)) e where
  exists_comp_iso {Z} h β hβ := by
    obtain ⟨g, hg, ⟨i⟩⟩ := he.exists_comp_iso h β hβ.symm
    exact ⟨g, hg, ⟨isoMk i ((congrArg (e.index ≫ ·) hg).trans hβ)⟩⟩
  bijective {Z} g g' h := by
    have hb := he.bijective_whiskerLeft g g' h
    refine ⟨fun θ θ' h' => hom₂_ext (hb.1 (congrArg Hom₂.natTrans h')), fun κ => ?_⟩
    obtain ⟨η, hη⟩ := hb.2 κ.natTrans
    exact ⟨⟨η, h⟩, hom₂_ext hη⟩

end IsUniversalHom

end RexOp

end ComparisonTheorems.TCPresentation
