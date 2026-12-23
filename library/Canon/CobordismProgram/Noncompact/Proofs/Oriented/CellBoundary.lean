import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CellShape

/-!
# The boundary of the shape of a 2-morphism with unital sides

The shape of a 2-morphism with unital sides is the square glued to its two rows, which are shapes
of 1-morphisms, and its two columns of ends.  A column carries no information when the values at
the unit are contractible, so families on the boundary are pairs of families on the two rows, and
restriction of families on the shape to the pair of rows is a fibration.

## Main definitions

* `CobordismProgram.Oriented.rowPlaces`, `endPlaces`, `boundaryPlaces`: parts of the shape.
* `CobordismProgram.Oriented.rowRestrict`: restriction to a row.

## Main results

* `CobordismProgram.Oriented.fibration_rowPairs`: restriction to the two rows.
* `CobordismProgram.Oriented.isWeakEquivalence_boundaryPlaces_rows`: the boundary is the rows.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CobordismProgram.Oriented

/-- A row of the shape: the places at a height. -/
def rowPlaces (j : Fin 2) : Subfunctor shapePoint where
  obj w := {_x | w.1 = some j}
  map f _ h := vertex_eq_of_hom f.1 h

/-- A column of the shape: the places at an end. -/
def endPlaces (v : Fin 2) : Subfunctor shapePoint where
  obj w := {_x | w.2.obj.2 = some v}
  map f _ h := vertex_eq_of_hom f.2.hom.2 h

/-- The two rows. -/
abbrev rowsPlaces : Subfunctor shapePoint := rowPlaces 0 ⊔ rowPlaces 1

/-- The boundary of the shape. -/
abbrev boundaryPlaces : Subfunctor shapePoint := rowsPlaces ⊔ (endPlaces 0 ⊔ endPlaces 1)

/-- The one element over each place of the shape of a 1-morphism. -/
abbrev arrowPoint : UnitalArrowShape ⥤ Type := (Functor.const UnitalArrowShape).obj PUnit

variable (H : Shape ⥤ SSet.{0})

/-- Families on part of the shape containing a row, restricted to the shape of 1-morphisms. -/
def rowRestrict (j : Fin 2) {A : Subfunctor shapePoint} (h : rowPlaces j ≤ A) :
    setsNat H A ⟶ setsNat (Prod.sectR (C := Ends) (some j) UnitalArrowShape ⋙ H)
      (⊤ : Subfunctor arrowPoint) :=
  coherentNat.reindex (Prod.sectR (C := Ends) (some j) UnitalArrowShape) _ _ ≫
    coherentNat.precomp (Functor.whiskerRight
      ({ app := fun w ↦ ↾fun _ ↦ ⟨(), h (some j, w) rfl⟩
         naturality := fun _ _ _ ↦ rfl } :
        (⊤ : Subfunctor arrowPoint).toFunctor ⟶
          Prod.sectR (C := Ends) (some j) UnitalArrowShape ⋙ A.toFunctor) discrete) _

variable {H}

/-- A map to a place from one in the same row. -/
def rowArrow {j : Fin 2} (w : Shape) (hw : w.1 = some j) :
    @Quiver.Hom Shape _ (some j, w.2) w :=
  (eqToHom hw.symm, 𝟙 _)

/-- **A row is the shape of 1-morphisms.** -/
theorem isIso_rowRestrict (j : Fin 2) : IsIso (rowRestrict H j (le_refl (rowPlaces j))) := by
  let S := Prod.sectR (C := Ends) (some j) UnitalArrowShape
  refine (NatTrans.isIso_iff_isIso_app _).2 fun Δ ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro φ ψ e
    refine setsNat_ext fun m σ q x r ↦ ?_
    have hσ : ∀ k, (σ.obj k).1 = some j := fun k ↦
      vertex_eq_of_hom (σ.map (homOfLE (Fin.zero_le k))).1 x.2
    have hS : σ ⋙ CategoryTheory.Prod.snd Ends UnitalArrowShape ⋙ S = σ :=
      CategoryTheory.Functor.ext (fun k ↦ Prod.ext (hσ k).symm rfl)
        fun _ _ _ ↦ Subsingleton.elim _ _
    have key : ∀ τ : ComposableArrows Shape m, τ = σ → ∀ x' : (rowPlaces j).toFunctor.obj τ.left,
        (φ.1 m τ).app q (x', r) = (ψ.1 m τ).app q (x', r) →
          (φ.1 m σ).app q (x, r) = (ψ.1 m σ).app q (x, r) := fun τ hτ x' h ↦ by
      subst hτ
      obtain rfl : x' = x := Subtype.ext rfl
      exact h
    exact key _ hS ⟨(), rfl⟩ (congrArg (fun χ : (setsNat (S ⋙ H)
      (⊤ : Subfunctor arrowPoint)).obj Δ ↦
      (χ.1 m (σ ⋙ CategoryTheory.Prod.snd Ends UnitalArrowShape)).app q
        (⟨(), trivial⟩, r)) e)
  · intro ψ
    let χ : CoherentFamily ((rowPlaces j).toFunctor ⋙ discrete) H (SSet.stdSimplex.obj Δ.unop) :=
      fun m σ ↦ discreteDesc fun x ↦
        lift (SSet.const (Y := discrete.obj ((⊤ : Subfunctor arrowPoint).toFunctor.obj
          (σ.left).2)) ⟨(), trivial⟩) (𝟙 _) ≫
          ψ.1 m (σ ⋙ CategoryTheory.Prod.snd Ends UnitalArrowShape) ≫
            H.map (rowArrow σ.right (vertex_eq_of_hom σ.hom.1 x.2))
    refine ⟨⟨χ, fun k n θ σ ↦ NatTrans.ext (funext fun q ↦ ConcreteCategory.hom_ext _ _
      fun z ↦ ?_)⟩, setsNat_ext fun m σ q x r ↦ ?_⟩
    · obtain ⟨x, r⟩ := z
      have hc := congrArg (fun f ↦ f.app q ((⟨(), trivial⟩ :
        (⊤ : Subfunctor arrowPoint).toFunctor.obj σ.left.2), r))
          (ψ.2 k n θ (σ ⋙ CategoryTheory.Prod.snd Ends UnitalArrowShape))
      refine Eq.trans ?_ (congrArg
        ((H.map (rowArrow σ.right (vertex_eq_of_hom σ.hom.1 x.2))).app q) hc)
      have hthin : ∀ {w₁ w₂ w₂' w₃ : Shape} (f : w₁ ⟶ w₂) (g : w₂ ⟶ w₃) (f' : w₁ ⟶ w₂')
          (g' : w₂' ⟶ w₃) y,
          (H.map g).app q ((H.map f).app q y) = (H.map g').app q ((H.map f').app q y) :=
        fun f g f' g' y ↦ by
          show (H.map f ≫ H.map g).app q y = _
          rw [← H.map_comp, Subsingleton.elim (f ≫ g) (f' ≫ g'), H.map_comp]
          rfl
      exact hthin _ _ _ _ _
    · refine (congrArg (fun f ↦ (H.map f).app q
        ((ψ.1 m σ).app q (x, r))) (Subsingleton.elim _ (𝟙 _))).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (H.map_id _) q) _

variable (H) in
/-- Restriction to the two rows. -/
def rowPairs {A : Subfunctor shapePoint} (h : rowsPlaces ≤ A) :
    setsNat H A ⟶ setsNat (Prod.sectR (C := Ends) (some 0) UnitalArrowShape ⋙ H)
        (⊤ : Subfunctor arrowPoint) ⊗
      setsNat (Prod.sectR (C := Ends) (some 1) UnitalArrowShape ⋙ H) (⊤ : Subfunctor arrowPoint) :=
  lift (rowRestrict H 0 (le_sup_left.trans h)) (rowRestrict H 1 (le_sup_right.trans h))

/-- Restriction to the two rows factors through larger parts. -/
theorem setsRestrict_rowPairs {A B : Subfunctor shapePoint} (h : rowsPlaces ≤ A) (h' : A ≤ B) :
    setsRestrict H h' ≫ rowPairs H h = rowPairs H (h.trans h') :=
  CartesianMonoidalCategory.hom_ext _ _ rfl rfl

/-- **The two rows are two shapes of 1-morphisms.** -/
theorem isIso_rowPairs : IsIso (rowPairs H (le_refl rowsPlaces)) := by
  have := fun j ↦ isIso_rowRestrict (H := H) j
  have he : ∀ w (x : shapePoint.obj w), x ∉ (rowPlaces 0 ⊓ rowPlaces 1).obj w := fun w x h ↦
    Fin.zero_ne_one (Option.some.inj (h.1.symm.trans h.2))
  refine (NatTrans.isIso_iff_isIso_app _).2 fun Δ ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro φ ψ e
    refine (Types.isPullback_iff _ _ _ _).1 ((isPullback_setsRestrict H (rowPlaces 0)
      (rowPlaces 1)).app Δ) |>.2.1 φ ψ ⟨?_, ?_⟩
    · exact ((isIso_iff_bijective ((rowRestrict H 0 (le_refl _)).app Δ)).1 inferInstance).1
        (congrArg Prod.fst e)
    · exact ((isIso_iff_bijective ((rowRestrict H 1 (le_refl _)).app Δ)).1 inferInstance).1
        (congrArg Prod.snd e)
  · rintro ⟨a, b⟩
    obtain ⟨a, rfl⟩ :=
      ((isIso_iff_bijective ((rowRestrict H 0 (le_refl _)).app Δ)).1 inferInstance).2 a
    obtain ⟨b, rfl⟩ :=
      ((isIso_iff_bijective ((rowRestrict H 1 (le_refl _)).app Δ)).1 inferInstance).2 b
    obtain ⟨χ, h₁, h₂⟩ := (Types.isPullback_iff _ _ _ _).1 ((isPullback_setsRestrict H (rowPlaces 0)
      (rowPlaces 1)).app Δ) |>.2.2 a b (setsNat_ext fun _ _ _ x _ ↦ (he _ x.1 x.2).elim)
    exact ⟨χ, Prod.ext (congrArg ((rowRestrict H 0 (le_refl _)).app Δ) h₁)
      (congrArg ((rowRestrict H 1 (le_refl _)).app Δ) h₂)⟩

/-- **Restriction to the two rows is a fibration.** -/
theorem fibration_rowPairs (hH : ∀ w, SSet.KanComplex (H.obj w)) {A : Subfunctor shapePoint}
    (h : rowsPlaces ≤ A) : HomotopicalAlgebra.Fibration (rowPairs H h) := by
  rw [show rowPairs H h = setsRestrict H h ≫ rowPairs H le_rfl from
    (setsRestrict_rowPairs le_rfl h).symm]
  have := fibration_setsRestrict h hH
  have := isIso_rowPairs (H := H)
  infer_instance

/-- The first place of a column is universal. -/
def endElement (v : Fin 2) :
    UniversalElement (endPlaces v).toFunctor ((none, ⟨(0, some v), Or.inr nofun⟩) : Shape) where
  elt := ⟨(), rfl⟩
  arrow {w} p := (fromCenter w.1, ObjectProperty.homMk (homOfLE (Fin.zero_le _), eqToHom p.2.symm))
  map_arrow _ := Subtype.ext rfl
  arrow_map _ := Subsingleton.elim _ _

/-- The first place of a column in a row is universal. -/
def endRowElement (v j : Fin 2) :
    UniversalElement (endPlaces v ⊓ rowPlaces j).toFunctor
      ((some j, ⟨(0, some v), Or.inr nofun⟩) : Shape) where
  elt := ⟨(), rfl, rfl⟩
  arrow {_w} p := (eqToHom p.2.2.symm,
    ObjectProperty.homMk (homOfLE (Fin.zero_le _), eqToHom p.2.1.symm))
  map_arrow _ := Subtype.ext rfl
  arrow_map _ := Subsingleton.elim _ _

/-- **The boundary is the two rows** when the values at the unit are contractible. -/
theorem isWeakEquivalence_boundaryPlaces_rows (hH : ∀ w, SSet.KanComplex (H.obj w))
    (hc : ∀ (b : Ends) (v : Fin 2), IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from
      (H.obj (b, ⟨(0, some v), Or.inr nofun⟩)))) :
    IsWeakEquivalence (rowPairs H (le_sup_left : rowsPlaces ≤ boundaryPlaces)) := by
  have := isIso_rowPairs (H := H)
  have hbot : ∀ {A : Subfunctor shapePoint}, (∀ w x, x ∉ A.obj w) →
      IsWeakEquivalence (setsRestrict H (bot_le : ⊥ ≤ A)) := fun {A} hA ↦ by
    have := isIso_of_empty (A := A) (B := (⊥ : Subfunctor shapePoint)) hA (fun _ _ h ↦ h)
      (setsRestrict H bot_le)
    exact isWeakEquivalence_of_isIso _
  have hend : ∀ v, IsWeakEquivalence (setsRestrict H (bot_le : ⊥ ≤ endPlaces v)) :=
    fun v ↦ isWeakEquivalence_setsRestrict_bot (endElement v) (hc none v)
  have hrow : ∀ v, IsWeakEquivalence
      (setsRestrict H (bot_le : ⊥ ≤ endPlaces v ⊓ rowPlaces 0 ⊔ endPlaces v ⊓ rowPlaces 1)) :=
    fun v ↦ isWeakEquivalence_setsRestrict_bot_sup hH
      (isWeakEquivalence_setsRestrict_bot (endRowElement v 0) (hc (some 0) v))
      (isWeakEquivalence_setsRestrict_bot (endRowElement v 1) (hc (some 1) v))
      (hbot fun _ _ h ↦ Fin.zero_ne_one (Option.some.inj (h.1.2.symm.trans h.2.2)))
  have hdisj : ∀ w x, x ∉ (endPlaces 0 ⊓ endPlaces 1).obj w := fun w x h ↦
    Fin.zero_ne_one (Option.some.inj (h.1.symm.trans h.2))
  have hcols : IsWeakEquivalence (setsRestrict H (bot_le : ⊥ ≤ endPlaces 0 ⊔ endPlaces 1)) :=
    isWeakEquivalence_setsRestrict_bot_sup hH (hend 0) (hend 1) (hbot hdisj)
  have hinter : IsWeakEquivalence
      (setsRestrict H (bot_le : ⊥ ≤ rowsPlaces ⊓ (endPlaces 0 ⊔ endPlaces 1))) := by
    rw! (castMode := .all) [show rowsPlaces ⊓ (endPlaces 0 ⊔ endPlaces 1) =
        (endPlaces 0 ⊓ rowPlaces 0 ⊔ endPlaces 0 ⊓ rowPlaces 1) ⊔
          (endPlaces 1 ⊓ rowPlaces 0 ⊔ endPlaces 1 ⊓ rowPlaces 1) from
      Subfunctor.ext (funext fun w ↦ Set.ext fun x ↦ by
        show (_ ∨ _) ∧ (_ ∨ _) ↔ (_ ∧ _ ∨ _ ∧ _) ∨ (_ ∧ _ ∨ _ ∧ _)
        tauto)]
    exact isWeakEquivalence_setsRestrict_bot_sup hH (hrow 0) (hrow 1)
      (hbot fun w x h ↦ hdisj w x ⟨h.1.elim And.left And.left, h.2.elim And.left And.left⟩)
  have hres : IsWeakEquivalence
      (setsRestrict H (le_sup_left : rowsPlaces ≤ boundaryPlaces)) :=
    isWeakEquivalence_setsRestrict_sup hH (hinter.of_comp_right (by
      rw [setsRestrict_comp]
      exact hcols))
  rw [show rowPairs H (le_sup_left : rowsPlaces ≤ boundaryPlaces) =
    setsRestrict H le_sup_left ≫ rowPairs H le_rfl from
      (setsRestrict_rowPairs le_rfl le_sup_left).symm]
  exact hres.comp (isWeakEquivalence_of_isIso _)

end CobordismProgram.Oriented
