import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairBoxes
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CellShape

/-!
# The faces of a 2-cell without its label

A map out of the index of a 2-cell which sends the label to the base point carries no information
for targets whose levels over no labels are contractible: such maps through a face have a
universal element over no labels.  So restriction from the proper faces to the sides is a weak
equivalence.

## Main definitions

* `CobordismProgram.Oriented.emptyMaps`: the maps which forget the label.
* `CobordismProgram.Oriented.cellTopIso`: the top of the shape as the index of a 2-cell.

## Main results

* `CobordismProgram.Oriented.isWeakEquivalence_setsRestrict_sides`: restriction to the sides.
* `CobordismProgram.Oriented.mem_sup_iff_face_mem_boundary`: the proper faces are the sides and
  these maps.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismLow.Local (Index unitIndex)

noncomputable section

namespace CobordismProgram.Oriented

/-- The maps which send the label to the base point. -/
def emptyMaps : Subfunctor cellMaps where
  obj _ := {f | f.1.hom.toFun (1 : Fin 2) = (0 : Fin _)}
  map {_ _} a f h := by
    show a.1.hom.toFun (f.1.hom.toFun (1 : Fin 2)) = _
    rw [show f.1.hom.toFun (1 : Fin 2) = (0 : Fin _) from h]
    exact a.1.hom.map_point

/-- The index of a place without labels. -/
abbrev emptyPlace (b a : Ends) : Index 2 :=
  (((0 : ℕ) : SegalGamma), (unitalCellIndex.obj (place b a)).2)

/-- The maps through a face which forget the label have a universal element over no labels. -/
def emptyElement (b a : Ends) :
    UniversalElement (emptyMaps ⊓ faceMaps b a).toFunctor (emptyPlace b a) where
  elt := ⟨(SegalGamma.zeroHom (1 : ℕ), (topHom (place b a)).2), rfl, topHom_mem_faceMaps b a⟩
  arrow {d} p := (SegalGamma.unitHom d.1, (exists_back b a).choose.2 ≫ p.1.2)
  map_arrow {d} p := by
    refine Subtype.ext (Prod.ext (InducedCategory.hom_ext (Pointed.Hom.ext
      (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))) ?_)
    · exact p.1.1.hom.map_point.symm
    · exact Eq.symm p.2.1
    · exact (congrArg Prod.snd ((exists_back b a).choose_spec.2 p.1 p.2.2) :)
  arrow_map {d} g := by
    refine Prod.ext (SegalGamma.hom_zero_ext _ _) ?_
    show (exists_back b a).choose.2 ≫ (topHom (place b a)).2 ≫ g.2 = g.2
    have e := congrArg Prod.snd (exists_back b a).choose_spec.1
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g.2) e).trans (Category.id_comp _))

variable {G : Index 2 ⥤ SSet.{0}} (hG : ∀ d, SSet.KanComplex (G.obj d))
  (hG₀ : ∀ k, IsWeakEquivalence
    (SSet.stdSimplex.isTerminalObj₀.from (G.obj (((0 : ℕ) : SegalGamma), k))))

/-- A part without elements carries no information. -/
theorem isWeakEquivalence_setsRestrict_bot_of_empty {A : Subfunctor cellMaps}
    (h : ∀ d x, x ∉ A.obj d) : IsWeakEquivalence (setsRestrict G (bot_le : ⊥ ≤ A)) :=
  have := isIso_of_empty (B := (⊥ : Subfunctor cellMaps)) h (fun _ _ h ↦ h)
    (setsRestrict G (bot_le : ⊥ ≤ A))
  isWeakEquivalence_of_isIso _

include hG hG₀ in
/-- Maps through a side which forget the label carry no information. -/
theorem isWeakEquivalence_setsRestrict_bot_emptySides :
    IsWeakEquivalence (setsRestrict G (bot_le : ⊥ ≤ emptyMaps ⊓ sideMaps)) := by
  have face : ∀ b a, IsWeakEquivalence
      (setsRestrict G (bot_le : ⊥ ≤ emptyMaps ⊓ faceMaps b a)) := fun b a ↦
    isWeakEquivalence_setsRestrict_bot (emptyElement b a) (hG₀ _)
  have disjoint : ∀ A B : Subfunctor cellMaps, (∀ d x, x ∈ A.obj d → x ∉ B.obj d) →
      IsWeakEquivalence (setsRestrict G (bot_le : ⊥ ≤ A)) →
      IsWeakEquivalence (setsRestrict G (bot_le : ⊥ ≤ B)) →
      IsWeakEquivalence (setsRestrict G (bot_le : ⊥ ≤ A ⊔ B)) := fun A B h hA hB ↦
    isWeakEquivalence_setsRestrict_bot_sup hG hA hB
      (isWeakEquivalence_setsRestrict_bot_of_empty fun d x hx ↦ h d x hx.1 hx.2)
  have hb : ∀ (a a' : Ends) d x, x ∈ (faceMaps (some 0) a).obj d →
      x ∉ (faceMaps (some 1) a').obj d := fun _ _ d x hx hx' ↦
    Fin.zero_ne_one ((hx.1 0 rfl 0).symm.trans (hx'.1 1 rfl 0))
  have ha : ∀ (b b' : Ends) d x, x ∈ (faceMaps b (some 0)).obj d →
      x ∉ (faceMaps b' (some 1)).obj d := fun _ _ d x hx hx' ↦
    Fin.zero_ne_one ((hx.2 0 rfl 0).symm.trans (hx'.2 1 rfl 0))
  have pairB : ∀ a, IsWeakEquivalence (setsRestrict G (bot_le :
      ⊥ ≤ (emptyMaps ⊓ faceMaps (some 0) a) ⊔ (emptyMaps ⊓ faceMaps (some 1) a))) := fun a ↦
    disjoint _ _ (fun d x hx hx' ↦ hb a a d x hx.2 hx'.2) (face _ _) (face _ _)
  have pairA : ∀ b, IsWeakEquivalence (setsRestrict G (bot_le :
      ⊥ ≤ (emptyMaps ⊓ faceMaps b (some 0)) ⊔ (emptyMaps ⊓ faceMaps b (some 1)))) := fun b ↦
    disjoint _ _ (fun d x hx hx' ↦ ha b b d x hx.2 hx'.2) (face _ _) (face _ _)
  have corners : IsWeakEquivalence (setsRestrict G (bot_le :
      ⊥ ≤ ((emptyMaps ⊓ faceMaps (some 0) (some 0)) ⊔ (emptyMaps ⊓ faceMaps (some 0) (some 1))) ⊔
        ((emptyMaps ⊓ faceMaps (some 1) (some 0)) ⊔
          (emptyMaps ⊓ faceMaps (some 1) (some 1))))) :=
    disjoint _ _ (fun d x hx hx' ↦ by
      rcases hx with h | h <;> rcases hx' with h' | h' <;> exact hb _ _ d x h.2 h'.2)
      (pairA _) (pairA _)
  have hinf : ∀ (u v : Fin 2) d x, x ∈ (faceMaps (some u) (some v)).obj d ↔
      x ∈ (faceMaps (some u) none).obj d ∧ x ∈ (faceMaps none (some v)).obj d := fun u v _ x ↦
    ⟨fun h ↦ ⟨⟨h.1, (fun _ e ↦ nomatch e)⟩, ⟨(fun _ e ↦ nomatch e), h.2⟩⟩,
      fun h ↦ ⟨h.1.1, h.2.2⟩⟩
  have e₁ : ((emptyMaps ⊓ faceMaps (some 0) none) ⊔ (emptyMaps ⊓ faceMaps (some 1) none)) ⊓
      ((emptyMaps ⊓ faceMaps none (some 0)) ⊔ (emptyMaps ⊓ faceMaps none (some 1))) =
      ((emptyMaps ⊓ faceMaps (some 0) (some 0)) ⊔ (emptyMaps ⊓ faceMaps (some 0) (some 1))) ⊔
        ((emptyMaps ⊓ faceMaps (some 1) (some 0)) ⊔
          (emptyMaps ⊓ faceMaps (some 1) (some 1))) := by
    refine Subfunctor.ext (funext fun d ↦ Set.ext fun x ↦ ?_)
    show (_ ∧ _ ∨ _ ∧ _) ∧ (_ ∧ _ ∨ _ ∧ _) ↔ (_ ∧ _ ∨ _ ∧ _) ∨ (_ ∧ _ ∨ _ ∧ _)
    rw [hinf 0 0 d x, hinf 0 1 d x, hinf 1 0 d x, hinf 1 1 d x]
    tauto
  have e₂ : ((emptyMaps ⊓ faceMaps (some 0) none) ⊔ (emptyMaps ⊓ faceMaps (some 1) none)) ⊔
      ((emptyMaps ⊓ faceMaps none (some 0)) ⊔ (emptyMaps ⊓ faceMaps none (some 1))) =
      emptyMaps ⊓ sideMaps := by
    refine Subfunctor.ext (funext fun d ↦ Set.ext fun x ↦ ?_)
    show (_ ∧ _ ∨ _ ∧ _) ∨ (_ ∧ _ ∨ _ ∧ _) ↔ _ ∧ ((_ ∨ _) ∨ (_ ∨ _))
    tauto
  have key : ∀ A : Subfunctor cellMaps, ((emptyMaps ⊓ faceMaps (some 0) none) ⊔
      (emptyMaps ⊓ faceMaps (some 1) none)) ⊔ ((emptyMaps ⊓ faceMaps none (some 0)) ⊔
        (emptyMaps ⊓ faceMaps none (some 1))) = A →
      IsWeakEquivalence (setsRestrict G (bot_le : ⊥ ≤ A)) := fun A e ↦ by
    subst e
    refine isWeakEquivalence_setsRestrict_bot_sup hG (pairB none) (pairA none) ?_
    rw [e₁]
    exact corners
  exact key _ e₂

include hG hG₀ in
/-- **Restriction to the sides**: the maps which forget the label add nothing. -/
theorem isWeakEquivalence_setsRestrict_sides :
    IsWeakEquivalence (setsRestrict G (le_sup_left : sideMaps ≤ sideMaps ⊔ emptyMaps)) := by
  refine isWeakEquivalence_setsRestrict_sup hG ?_
  have whole : ∀ A : Subfunctor cellMaps, emptyMaps ⊓ faceMaps none none = A →
      IsWeakEquivalence (setsRestrict G (bot_le : ⊥ ≤ A)) := fun A e ↦ by
    subst e
    exact isWeakEquivalence_setsRestrict_bot (emptyElement none none) (hG₀ _)
  have part : ∀ A : Subfunctor cellMaps, emptyMaps ⊓ sideMaps = A →
      IsWeakEquivalence (setsRestrict G (bot_le : ⊥ ≤ A)) := fun A e ↦ by
    subst e
    exact isWeakEquivalence_setsRestrict_bot_emptySides hG hG₀
  refine (part _ (inf_comm _ _)).of_comp_right ?_
  rw [setsRestrict_comp (G := G) bot_le inf_le_right]
  exact whole _ (inf_eq_left.2 fun _ _ _ ↦
    ⟨(fun _ e ↦ nomatch e), (fun _ e ↦ nomatch e)⟩)

/-- The index of a square of cells, as the top of the shape. -/
def cellTopIso : cellTop ≅ Index.mk 1 unitIndex where
  hom := (𝟙 _, Quiver.Hom.op fun i ↦ match i with
    | 0 => 𝟙 ⦋1⦌
    | 1 => 𝟙 ⦋1⦌)
  inv := (𝟙 _, Quiver.Hom.op fun i ↦ match i with
    | 0 => 𝟙 ⦋1⦌
    | 1 => 𝟙 ⦋1⦌)
  hom_inv_id := Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun i ↦ by
    fin_cases i <;> rfl))
  inv_hom_id := Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun i ↦ by
    fin_cases i <;> rfl))

/-- A family of vertices of an interval misses one exactly when it is constant. -/
theorem image_ne_univ_iff {m : ℕ} (h : Fin (m + 1) → Fin 2) :
    Finset.univ.image h ≠ Finset.univ ↔ (∀ j, h j = 0) ∨ ∀ j, h j = 1 := by
  rw [Ne, Finset.eq_univ_iff_forall, Fin.forall_fin_two, not_and_or]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  refine (or_comm.trans (or_congr (forall_congr' fun j ↦ ?_) (forall_congr' fun j ↦ ?_)))
  · exact ⟨fun e ↦ by omega, fun e ↦ by omega⟩
  · exact ⟨fun e ↦ by omega, fun e ↦ by omega⟩

/-- **The proper faces are the sides and the maps which forget the label.** -/
theorem mem_sup_iff_face_mem_boundary {d : Index 2} (f : cellTop ⟶ d) :
    f ∈ (sideMaps ⊔ emptyMaps).obj d ↔
      CobordismLow.Local.face (cellTopIso.inv ≫ f) ∈ CobordismLow.Local.boundary 1 unitIndex := by
  have hlab : f ∈ emptyMaps.obj d ↔
      CobordismLow.Local.labels (cellTopIso.inv ≫ f) ≠ Finset.univ := by
    rw [Ne, Finset.eq_univ_iff_forall, Fin.forall_fin_one, CobordismLow.Local.mem_labels, not_not]
    rfl
  have hsides : f ∈ sideMaps.obj d ↔
      ∃ i, Finset.univ.image (CobordismLow.Local.vertexMap (cellTopIso.inv ≫ f) i) ≠
        Finset.univ := by
    rw [Fin.exists_fin_two]
    constructor
    · rintro ((h | h) | (h | h))
      · exact Or.inr ((image_ne_univ_iff _).2 (Or.inl fun j ↦ h.1 0 rfl j))
      · exact Or.inr ((image_ne_univ_iff _).2 (Or.inr fun j ↦ h.1 1 rfl j))
      · exact Or.inl ((image_ne_univ_iff _).2 (Or.inl fun j ↦ h.2 0 rfl j))
      · exact Or.inl ((image_ne_univ_iff _).2 (Or.inr fun j ↦ h.2 1 rfl j))
    · rintro (h | h) <;> obtain h | h := (image_ne_univ_iff _).1 h
      · exact Or.inr (Or.inl ⟨(fun _ e ↦ nomatch e), fun v hv j ↦ by cases hv; exact h j⟩)
      · exact Or.inr (Or.inr ⟨(fun _ e ↦ nomatch e), fun v hv j ↦ by cases hv; exact h j⟩)
      · exact Or.inl (Or.inl ⟨fun v hv j ↦ by cases hv; exact h j, (fun _ e ↦ nomatch e)⟩)
      · exact Or.inl (Or.inr ⟨fun v hv j ↦ by cases hv; exact h j, (fun _ e ↦ nomatch e)⟩)
  show f ∈ sideMaps.obj d ∨ f ∈ emptyMaps.obj d ↔ _
  rw [hlab, hsides]
  show _ ↔ CobordismLow.Local.face (cellTopIso.inv ≫ f) ≠ CobordismLow.Local.topFace _ _
  simp only [CobordismLow.Local.face, CobordismLow.Local.topFace, ne_eq, Prod.mk.injEq,
    not_and_or, funext_iff, not_forall]

end CobordismProgram.Oriented
