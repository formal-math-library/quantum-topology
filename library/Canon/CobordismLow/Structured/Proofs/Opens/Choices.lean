import Canon.CobordismLow.Structured.Proofs.Local.Degrees

/-!
# Resolutions of diagrams by simplices of choices

For a family of non-empty meet semilattices of choices, the simplicial set of increasing tuples
of choices is weakly equivalent to the set of parameters.  So a simplicial diagram over a diagram
whose simplices are increasing tuples of choices over those of the diagram has for diagonal a
diagram that maps locally to it.

## Main definitions

* `CobordismLow.Opens.choices F`: the increasing tuples of choices, `choicesProjection` to the
  parameters.
* `CobordismLow.Opens.augmentation p`: the map out of a diagonal given by an augmentation.

## Main results

* `CobordismLow.Opens.isWeakEquivalence_choicesProjection`.
* `CobordismLow.Opens.isLocal_augmentation`: locality of augmentations by weak equivalences
  degree by degree.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

namespace CobordismLow.Opens

section Choices

variable {Y : Type} (F : Y → Type) [∀ y, SemilatticeInf (F y)]

/-- The simplicial set of increasing tuples of choices. -/
def choices : SSet.{0} where
  obj q := Σ y, Fin (q.unop.len + 1) →o F y
  map α := ↾fun x ↦ ⟨x.1, x.2.comp α.unop.toOrderHom⟩

/-- The parameter of a tuple of choices. -/
def choicesProjection : choices F ⟶ discrete.obj Y where
  app _ := ↾fun x ↦ x.1

variable {F} {m : ℕ} (f₀ : ∀ y, F y)

/-- The tuples of one choice for each parameter. -/
def choicesSection : discrete.obj Y ⟶ choices F where
  app _ := ↾fun y ↦ ⟨y, OrderHom.const _ (f₀ y)⟩

/-- The meet with the chosen choice on the first part of a tuple. -/
def meetFirst (x : Σ y, Fin (m + 1) →o F y) (e : Fin (m + 1) →o Fin 2) :
    Σ y, Fin (m + 1) →o F y :=
  ⟨x.1, ⟨fun i ↦ if e i = 0 then x.2 i ⊓ f₀ x.1 else x.2 i, fun i j h ↦ by
    show (if e i = 0 then _ else _) ≤ if e j = 0 then _ else _
    by_cases hj : e j = 0
    · rw [if_pos (le_antisymm (hj ▸ e.monotone h) (Fin.zero_le _)), if_pos hj]
      exact inf_le_inf_right _ (x.2.monotone h)
    · rw [if_neg hj]
      split
      · exact inf_le_left.trans (x.2.monotone h)
      · exact x.2.monotone h⟩⟩

/-- The chosen choice on the last part of a tuple, its meet on the first. -/
def chosenLast (x : Σ y, Fin (m + 1) →o F y) (e : Fin (m + 1) →o Fin 2) :
    Σ y, Fin (m + 1) →o F y :=
  ⟨x.1, ⟨fun i ↦ if e i = 0 then x.2 i ⊓ f₀ x.1 else f₀ x.1, fun i j h ↦ by
    show (if e i = 0 then _ else _) ≤ if e j = 0 then _ else _
    by_cases hj : e j = 0
    · rw [if_pos (le_antisymm (hj ▸ e.monotone h) (Fin.zero_le _)), if_pos hj]
      exact inf_le_inf_right _ (x.2.monotone h)
    · rw [if_neg hj]
      split
      · exact inf_le_right
      · exact le_rfl⟩⟩

/-- **Choices are contractible.** The increasing tuples of choices are weakly equivalent to the
parameters. -/
theorem isWeakEquivalence_choicesProjection [∀ y, Nonempty (F y)] :
    IsWeakEquivalence (choicesProjection F) := by
  let f₀ : ∀ y, F y := fun y ↦ Classical.arbitrary _
  let M : choices F ⊗ Δ[1] ⟶ choices F :=
    { app := fun _ ↦ ↾fun x ↦ meetFirst f₀ x.1 (SSet.stdSimplex.asOrderHom x.2)
      naturality := fun _ _ _ ↦ rfl }
  let C : choices F ⊗ Δ[1] ⟶ choices F :=
    { app := fun _ ↦ ↾fun x ↦ chosenLast f₀ x.1 (SSet.stdSimplex.asOrderHom x.2)
      naturality := fun _ _ _ ↦ rfl }
  have h₀ : SSet.ι₀ ≫ M = SSet.ι₀ ≫ C := by
    ext q x
    exact Sigma.ext rfl (heq_of_eq (OrderHom.ext _ _ (funext fun _ ↦ rfl)))
  have hM : SSet.ι₁ ≫ M = 𝟙 _ := by
    ext q x
    exact Sigma.ext rfl (heq_of_eq (OrderHom.ext _ _ (funext fun i ↦
      if_neg (t := x.2 i ⊓ f₀ x.1) (show ¬ ((1 : Fin 2) = 0) by decide))))
  have hC : SSet.ι₁ ≫ C = choicesProjection F ≫ choicesSection f₀ := by
    ext q x
    exact Sigma.ext rfl (heq_of_eq (OrderHom.ext _ _ (funext fun i ↦
      if_neg (t := x.2 i ⊓ f₀ x.1) (show ¬ ((1 : Fin 2) = 0) by decide))))
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (Canon.IsWeakEquivalence.of_isHomotopic (g := choicesSection f₀) ?_
      (Canon.IsHomotopic.of_eq rfl))
  exact ((Canon.IsHomotopic.of_homotopy C h₀.symm hC).symm).trans
    (Canon.IsHomotopic.of_homotopy M rfl hM)

end Choices

variable {n : ℕ} {Z : SimplexCategoryᵒᵖ ⥤ Local.Diagram n} {S : Local.Diagram n}

/-- The map out of the diagonal given by an augmentation of a simplicial diagram. -/
def augmentation (p : Z ⟶ (Functor.const _).obj S) : Local.diagonal.obj Z ⟶ S where
  app d :=
    { app := fun a ↦ ↾fun z ↦ ((p.app a).app d).app a z
      naturality := fun a b f ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        change ((p.app b).app d).app b
          (((Z.obj b).obj d).map f (((Z.map f).app d).app a z)) = _
        rw [NatTrans.naturality_apply ((p.app b).app d) f]
        exact congrArg ((S.obj d).map f)
          (ConcreteCategory.congr_hom
              (NatTrans.congr_app (NatTrans.congr_app (p.naturality f) d) a) z) }
  naturality d d' u := NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app ((p.app a).naturality u) a) z)

variable (Z) in
/-- The simplicial degrees of a simplicial diagram, with the two simplicial directions exchanged. -/
abbrev transpose : SimplexCategoryᵒᵖ ⥤ Local.Diagram n :=
  evaluation SimplexCategoryᵒᵖ (Type 0) ⋙ Functor.whiskeringRight SimplexCategoryᵒᵖ _ _ ⋙
    (Functor.whiskeringLeft (Local.Index n) (SimplexCategoryᵒᵖ ⥤ SSet.{0}) SSet.{0}).obj Z.flip

/-- The augmentation in one simplicial degree of the diagram, as a map to its discrete values. -/
def degreeAugmentation (p : Z ⟶ (Functor.const _).obj S) :
    transpose Z ⟶ Local.degrees S where
  app L :=
    { app := fun d ↦
        { app := fun q ↦ ↾fun z ↦ ((p.app q).app d).app L z
          naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun z ↦
            ConcreteCategory.congr_hom
              (NatTrans.congr_app (NatTrans.congr_app (p.naturality f) d) L) z }
      naturality := fun _ _ u ↦ NatTrans.ext (funext fun q ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        ConcreteCategory.congr_hom (NatTrans.congr_app ((p.app q).naturality u) L) z) }
  naturality _ _ f := NatTrans.ext (funext fun d ↦ NatTrans.ext (funext fun q ↦
    ConcreteCategory.hom_ext _ _ fun z ↦ NatTrans.naturality_apply ((p.app q).app d) f z))

variable (Z) in
/-- Exchanging the simplicial directions does not change the diagonal. -/
def diagonalTransposeIso : Local.diagonal.obj (transpose Z) ≅ Local.diagonal.obj Z :=
  NatIso.ofComponents (fun d ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {a b} f ↦ by
    ext z
    exact (NatTrans.naturality_apply ((Z.map f).app d) f z).trans rfl) fun _ ↦ by ext a z; rfl

/-- **Resolutions are local.** An augmentation that is a weak equivalence onto the discrete
values at each index and degree gives a local map out of the diagonal. -/
theorem isLocal_augmentation (p : Z ⟶ (Functor.const _).obj S)
    (h : ∀ L d, IsWeakEquivalence (((degreeAugmentation p).app L).app d)) :
    Local.IsLocal (augmentation p) :=
  (Local.isLocal_diagonal_map_of_levelwise (degreeAugmentation p) h).of_arrowIso
    (Arrow.isoMk (diagonalTransposeIso Z) (Local.degreesIso S) (by ext d a z; rfl))

end CobordismLow.Opens
