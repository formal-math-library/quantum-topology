import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.CobordismGeneral.Values.Proofs.Reverse.Second
import Canon.CobordismGeneral.Values.Proofs.Reverse.Target

/-!
# Duals in a target with one direction read backwards

The cells of `j`- and `(j + 1)`-morphisms of a space read backwards in one direction are those of
the space, or these read backwards in their first or in their second direction.  Either reversal
exchanges left and right adjoints.  So adjoints for morphisms are kept, and as the bar
construction commutes with reversing a later direction, so are duals.

## Main results

* `CobordismGeneral.Values.cellsRevFirstIso`, `cellsRevSecondIso`, `cellsRevOtherIso`
* `CobordismGeneral.Values.admitsAdjoints_revDirections`
* `CobordismGeneral.Values.hasDuals_revTarget`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow.DimensionTwo

namespace CobordismGeneral.Values

section Index

variable {n : ℕ} (i : Fin n) {j : ℕ}

/-- The index of cells whose first direction is the reversed one. -/
theorem cellIndexFunctor_comp_revDirections_fst (h : (i : ℕ) + 1 = j) :
    cellIndexFunctor j n ⋙ revDirections i =
      SimplexCategory.rev.prod (𝟭 SimplexCategory) ⋙ cellIndexFunctor j n := by
  refine Functor.pi_ext _ _ fun l ↦ ?_
  rw [Functor.assoc, revDirections_comp_eval, ← Functor.assoc,
    Functor.assoc (SimplexCategory.rev.prod _), cellIndexFunctor, Functor.pi'_eval]
  by_cases h₁ : (l : ℕ) + 1 < j
  · rw [if_pos h₁, if_neg (show l ≠ i from fun e ↦ by subst e; omega)]
    rfl
  · rw [if_neg h₁]
    by_cases h₂ : (l : ℕ) + 1 = j
    · rw [if_pos h₂, if_pos (show l = i from Fin.ext (by omega))]
      rfl
    · rw [if_neg h₂, if_neg (show l ≠ i from fun e ↦ h₂ (by rw [e]; exact h))]
      split_ifs <;> rfl

/-- The index of cells whose second direction is the reversed one. -/
theorem cellIndexFunctor_comp_revDirections_snd (h : (i : ℕ) = j) :
    cellIndexFunctor j n ⋙ revDirections i =
      (𝟭 SimplexCategory).prod SimplexCategory.rev ⋙ cellIndexFunctor j n := by
  refine Functor.pi_ext _ _ fun l ↦ ?_
  rw [Functor.assoc, revDirections_comp_eval, ← Functor.assoc,
    Functor.assoc ((𝟭 SimplexCategory).prod _), cellIndexFunctor, Functor.pi'_eval]
  by_cases h₁ : (l : ℕ) + 1 < j
  · rw [if_pos h₁, if_neg (show l ≠ i from fun e ↦ by subst e; omega)]
    rfl
  · rw [if_neg h₁]
    by_cases h₂ : (l : ℕ) + 1 = j
    · rw [if_pos h₂, if_neg (show l ≠ i from fun e ↦ by subst e; omega)]
      rfl
    · rw [if_neg h₂]
      by_cases h₃ : (l : ℕ) = j
      · rw [if_pos h₃, if_pos (show l = i from Fin.ext (by omega))]
        rfl
      · rw [if_neg h₃, if_neg (show l ≠ i from fun e ↦ h₃ (by rw [e]; exact h))]
        rfl

/-- The index of cells is unchanged by reversing another direction. -/
theorem cellIndexFunctor_comp_revDirections_of_ne (h₁ : (i : ℕ) + 1 ≠ j) (h₂ : (i : ℕ) ≠ j) :
    cellIndexFunctor j n ⋙ revDirections i = cellIndexFunctor j n := by
  refine Functor.pi_ext _ _ fun l ↦ ?_
  rw [Functor.assoc, revDirections_comp_eval, ← Functor.assoc, cellIndexFunctor, Functor.pi'_eval]
  by_cases h : l = i
  · subst h
    rw [if_neg h₁, if_neg h₂, if_pos rfl]
    split_ifs <;> exact const_comp_rev _
  · rw [if_neg h]
    rfl

variable (X : NUpleSimplicialSpace.{u} n)

/-- The cells whose first direction is the reversed one. -/
def cellsRevFirstIso (h : (i : ℕ) + 1 = j) :
    NUpleSimplicialSpace.cells j ((revDirections i).op ⋙ X) ≅ reverseFirst.obj (X.cells j) :=
  NatIso.ofComponents (fun a ↦ NatIso.ofComponents (fun b ↦ Iso.refl _) fun {b b'} η ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine congrArg (fun f ↦ X.map (Quiver.Hom.op f)) ((eq_of_heq (Functor.hcongr_hom
        (cellIndexFunctor_comp_revDirections_fst i h)
          (Prod.mkHom (𝟙 a.unop) η.unop : (a.unop, b'.unop) ⟶ (a.unop, b.unop)))).trans ?_)
      exact congrArg (fun θ : a.unop ⟶ a.unop ↦ (cellIndexFunctor j n).map
        (Prod.mkHom θ η.unop : (a.unop, b'.unop) ⟶ (a.unop, b.unop)))
        (SimplexCategory.rev.map_id a.unop))
    fun {a a'} θ ↦ by
      refine NatTrans.ext (funext fun b ↦ ?_)
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg (fun f ↦ X.map (Quiver.Hom.op f)) (eq_of_heq (Functor.hcongr_hom
        (cellIndexFunctor_comp_revDirections_fst i h)
          (Prod.mkHom θ.unop (𝟙 b.unop) : (a'.unop, b.unop) ⟶ (a.unop, b.unop))))

/-- The cells whose second direction is the reversed one. -/
def cellsRevSecondIso (h : (i : ℕ) = j) :
    NUpleSimplicialSpace.cells j ((revDirections i).op ⋙ X) ≅ revSecond.obj (X.cells j) :=
  NatIso.ofComponents (fun a ↦ NatIso.ofComponents (fun b ↦ Iso.refl _) fun {b b'} η ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg (fun f ↦ X.map (Quiver.Hom.op f)) (eq_of_heq (Functor.hcongr_hom
        (cellIndexFunctor_comp_revDirections_snd i h)
          (Prod.mkHom (𝟙 a.unop) η.unop : (a.unop, b'.unop) ⟶ (a.unop, b.unop)))))
    fun {a a'} θ ↦ by
      refine NatTrans.ext (funext fun b ↦ ?_)
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine congrArg (fun f ↦ X.map (Quiver.Hom.op f)) ((eq_of_heq (Functor.hcongr_hom
        (cellIndexFunctor_comp_revDirections_snd i h)
          (Prod.mkHom θ.unop (𝟙 b.unop) : (a'.unop, b.unop) ⟶ (a.unop, b.unop)))).trans ?_)
      exact congrArg (fun η : b.unop ⟶ b.unop ↦ (cellIndexFunctor j n).map
        (Prod.mkHom θ.unop η : (a'.unop, b.unop) ⟶ (a.unop, b.unop)))
        (SimplexCategory.rev.map_id b.unop)

/-- The cells are unchanged by reversing another direction. -/
def cellsRevOtherIso (h₁ : (i : ℕ) + 1 ≠ j) (h₂ : (i : ℕ) ≠ j) :
    NUpleSimplicialSpace.cells j ((revDirections i).op ⋙ X) ≅ X.cells j :=
  NatIso.ofComponents (fun a ↦ NatIso.ofComponents (fun b ↦ Iso.refl _) fun {b b'} η ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg (fun f ↦ X.map (Quiver.Hom.op f)) (eq_of_heq (Functor.hcongr_hom
        (cellIndexFunctor_comp_revDirections_of_ne i h₁ h₂)
          (Prod.mkHom (𝟙 a.unop) η.unop : (a.unop, b'.unop) ⟶ (a.unop, b.unop)))))
    fun {a a'} θ ↦ by
      refine NatTrans.ext (funext fun b ↦ ?_)
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg (fun f ↦ X.map (Quiver.Hom.op f)) (eq_of_heq (Functor.hcongr_hom
        (cellIndexFunctor_comp_revDirections_of_ne i h₁ h₂)
          (Prod.mkHom θ.unop (𝟙 b.unop) : (a'.unop, b.unop) ⟶ (a.unop, b.unop))))

end Index

section Cells

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}

/-- Isomorphisms keep adjoints up to paths. -/
theorem admitsAdjointCells_of_iso (e : Y' ≅ Y) (h : AdmitsAdjointCells Y) :
    AdmitsAdjointCells Y' := fun f ↦ by
  refine HasAdjointCells.congr (congrArg SSet.π₀.mk ?_)
    ((h (mapPoint e.hom f)).map e.inv)
  exact congrArg (fun φ : Y' ⟶ Y' ↦ mapPoint φ f) e.hom_inv_id

/-- In complete rows adjoints are adjoints up to paths. -/
theorem admitsAdjointCells_of_forall_isAdjointPair (hc : IsCompleteSegalSpace (Y _⦋1⦌))
    (h : ∀ f : levelPoint Y 1, (∃ l, AdmitsAdjoints.IsAdjointPair Y l f) ∧
      ∃ r, AdmitsAdjoints.IsAdjointPair Y f r) : AdmitsAdjointCells Y := fun f ↦ by
  obtain ⟨⟨l, ω, hω, -, e, he, hes, het⟩, ⟨r, ω', hω', ⟨e', he', hes', het'⟩, -⟩⟩ := h f
  have h₁ := DualPart.π₀_eq_of_isIso_arrow hc e he
  have h₂ := DualPart.π₀_eq_of_isIso_arrow hc e' he'
  rw [hes, het] at h₁
  rw [hes', het'] at h₂
  exact ⟨⟨ω', hω', h₂.symm⟩, ω, hω, h₁.symm⟩

variable (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) (hc : IsCompleteSegalSpace (Y _⦋2⦌))

include hrows hcols hc in
/-- The first direction read backwards keeps adjoints up to paths. -/
theorem admitsAdjointCells_reverseFirst (h : AdmitsAdjointCells Y) :
    AdmitsAdjointCells (reverseFirst.obj Y) := fun f ↦ by
  obtain ⟨⟨z, hz, e⟩, ⟨z', hz', e'⟩⟩ := h f
  obtain ⟨ω, hω, -, h₂⟩ := DualPart.exists_isAdjunctionCell_reverseFirst hrows hcols hc hz
  obtain ⟨ω', hω', h₁, -⟩ := DualPart.exists_isAdjunctionCell_reverseFirst hrows hcols hc hz'
  exact ⟨⟨ω', hω', h₁.trans e'⟩, ω, hω, h₂.trans e⟩

include hrows hcols hc in
/-- The second direction read backwards keeps adjoints up to paths. -/
theorem admitsAdjointCells_revSecond (h : AdmitsAdjointCells Y) :
    AdmitsAdjointCells (revSecond.obj Y) := fun f ↦ by
  obtain ⟨⟨z, hz, e⟩, ⟨z', hz', e'⟩⟩ := h f
  obtain ⟨ω, hω, -, h₂⟩ := exists_isAdjunctionCell_revSecond hrows hcols hc hz
  obtain ⟨ω', hω', h₁, -⟩ := exists_isAdjunctionCell_revSecond hrows hcols hc hz'
  exact ⟨⟨ω', hω', h₁.trans e'⟩, ω, hω, h₂.trans e⟩

end Cells

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} n}

/-- **Reversing a direction keeps adjoints for morphisms.** -/
theorem admitsAdjoints_revDirections (hS : IsNUpleSegal X) {j : ℕ} (hj₀ : 0 < j) (hj : j < n)
    (hc : SatisfiesCSS X ⟨j, hj⟩) (h : AdmitsAdjoints j X) (i : Fin n) :
    AdmitsAdjoints j ((revDirections i).op ⋙ X) := by
  have hrows := fun a ↦ hS.isSegalSpace_cells_row hj a
  have hcols := fun b ↦ hS.isSegalSpace_cells_column hj₀ hj b
  have hrow := CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row hj hc
  have hX := admitsAdjointCells_of_forall_isAdjointPair (hrow _) h
  have hK : ∀ k, SSet.KanComplex (((revDirections i).op ⋙ X).obj k) := fun k ↦
    hS.kanComplex_obj ⟨j, hj⟩ k.unop
  refine AdmitsAdjointCells.admitsAdjoints hK ?_
  by_cases h₁ : (i : ℕ) + 1 = j
  · exact admitsAdjointCells_of_iso (cellsRevFirstIso i X h₁)
      (admitsAdjointCells_reverseFirst hrows hcols (hrow _) hX)
  · by_cases h₂ : (i : ℕ) = j
    · exact admitsAdjointCells_of_iso (cellsRevSecondIso i X h₂)
        (admitsAdjointCells_revSecond hrows hcols (hrow _) hX)
    · exact admitsAdjointCells_of_iso (cellsRevOtherIso i X h₁ h₂) hX

/-- The bar construction commutes with reversing a direction. -/
theorem deloopingSpace_revTarget (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (i : Fin n) :
    deloopingSpace ((revTarget i).obj C) = (revDirections i.succ).op ⋙ deloopingSpace C := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun K K' g ↦ heq_of_eq ?_
  change (C.map (SegalGamma.ofSimplex.map (g.unop 0).op)).app _ ≫
      (C.obj _).map (revMap i (fun l ↦ g.unop l.succ)).op =
    (C.map (SegalGamma.ofSimplex.map (revMap i.succ g.unop 0).op)).app _ ≫
      (C.obj _).map (Quiver.Hom.op fun l ↦ revMap i.succ g.unop l.succ)
  rw [revMap_of_ne i.succ g.unop (Fin.succ_ne_zero i).symm]
  refine congrArg (_ ≫ ·) (congrArg (fun f ↦ (C.obj _).map (Quiver.Hom.op f)) (funext fun l ↦ ?_))
  simp only [revMap, Fin.succ_inj]

/-- **Reversing a direction keeps duals.** -/
theorem hasDuals_revTarget {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C) (i : Fin n) :
    HasDuals ((revTarget i).obj C) := by
  refine ⟨?_, fun j hj₀ hj ↦ admitsAdjoints_revDirections (hC.2 _).1.1 hj₀ hj
    ((hC.2 _).2.2 _) (hd.2 j hj₀ hj) i⟩
  rw [deloopingSpace_revTarget]
  have hn : 0 < n := i.pos
  exact admitsAdjoints_revDirections
    (hC.1.isNFoldSegal_deloopingSpace fun m K ↦ (hC.2 m).2.1 K.unop).1 one_pos (by omega)
    (CobordismGeneral.DualPart.satisfiesCSS_deloopingSpace_succ (i := ⟨0, hn⟩)
      fun m ↦ (hC.2 m).2.2 _) hd.1 i.succ

end CobordismGeneral.Values
