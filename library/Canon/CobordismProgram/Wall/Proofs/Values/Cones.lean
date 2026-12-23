import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Cylinder
import Canon.CobordismLow.Structured.Proofs.Assembly.TwoMembers
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Order.UpperLower.Principal

/-!
# Extending along cones, over components

Give to each downward closed family of sets of vertices a subdiagram, with unions and
intersections, and fix components at an apex.  If over them each face through the apex is
determined by the opposite face and the apex, then so is each cone by its base and the apex, and
each simplex through the apex by its boundary.  In any number of directions.

## Main definitions

* `CobordismProgram.Walls.ExtendsFrom`: extension between families over components at the apex.
* `CobordismProgram.Walls.coneOn`: the cone with given apex on a family.

## Main results

* `CobordismProgram.Walls.extendsFrom_coneOn`: cones.
* `CobordismProgram.Walls.extendsFrom_boundary`: simplices through the apex.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace CobordismProgram.Walls

section Cancel

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {X Y W : Local.Diagram N}

/-- Extensions cancel from the left. -/
theorem extendsOver_of_comp (hC : Local.IsTarget C) {α : X ⟶ Y} {β : Y ⟶ W} [Mono α] [Mono β]
    {T : Set (SSet.π₀ (mapSpace X (Local.model C)))} (hα : Local.ExtendsOver C T α)
    (h : Local.ExtendsOver C T (α ≫ β)) :
    Local.ExtendsOver C (Local.classesOver α T) β := by
  have := Local.kanComplex_mapSpace_model hC W
  let j : (componentsSubcomplex _ (Local.classesOver β (Local.classesOver α T)) : SSet.{0}) ⟶
      (componentsSubcomplex _ (Local.classesOver (α ≫ β) T) : SSet.{0}) :=
    componentsLift _ (componentsSubcomplex _ _).ι fun z ↦ by
      rw [Local.classesOver_comp]
      exact Canon.π₀_mk_mem_of_componentsSubcomplex _ z
  have hj : Canon.IsWeakEquivalence j := Canon.isWeakEquivalence_componentsLift
    (Canon.IsWeakEquivalence.of_isIso (𝟙 _))
    (fun c ↦ by
      obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
      rw [Local.classesOver_comp, SSet.mapπ₀_mk]
      exact Iff.rfl)
    ((Canon.componentsLift_ι _ _ _).trans (Category.comp_id _).symm)
  have e : Local.restrictOver β (Local.classesOver α T) ≫ Local.restrictOver α T =
      j ≫ Local.restrictOver (α ≫ β) T := by
    refine (cancel_mono (componentsSubcomplex _ T).ι).1 ?_
    simp only [Category.assoc, Local.restrictOver_ι, Local.restrictOver_ι_assoc,
      Canon.componentsLift_ι_assoc, j, Canon.mapSpace.precomp_comp]
  refine (Local.extendsOver_iff hC β _).2
    ((Canon.IsWeakEquivalence.comp_iff_left ((Local.extendsOver_iff hC α T).1 hα)).1 ?_)
  rw [e]
  exact hj.comp ((Local.extendsOver_iff hC _ T).1 h)

end Cancel

section Shape

variable {N : ℕ} {P : Local.Diagram N} {α : Type} [DecidableEq α]

/-- The cone with apex `a` on a family. -/
def coneOn (a : α) (A : LowerSet (Finset α)) : LowerSet (Finset α) :=
  ⟨{U | U.erase a ∈ A ∨ U.erase a = ∅}, fun _ _ hVU hU ↦
    hU.imp (A.lower (Finset.erase_subset_erase _ hVU))
      fun h ↦ Finset.subset_empty.1 ((Finset.erase_subset_erase _ hVU).trans h.le)⟩

/-- The apex lies in every cone. -/
theorem Iic_le_coneOn (a : α) (A : LowerSet (Finset α)) :
    LowerSet.Iic {a} ≤ coneOn a A := fun _ hU ↦
  Or.inr (Finset.subset_empty.1 fun _ hx ↦ absurd
    (Finset.mem_singleton.1 (hU (Finset.mem_of_mem_erase hx))) (Finset.ne_of_mem_erase hx))

/-- A family lies in its cone. -/
theorem le_coneOn (a : α) (A : LowerSet (Finset α)) : A ≤ coneOn a A :=
  fun _ hU ↦ Or.inl (A.lower (Finset.erase_subset _ _) hU)

variable (Q : LowerSet (Finset α) →o Local.Sub P) (a : α)
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N)
  (T₀ : Set (SSet.π₀ (mapSpace (Q (LowerSet.Iic {a})).toDiagram (Local.model C))))

/-- Maps on the family `A`, in the chosen components at the apex, extend uniquely to `B`. -/
def ExtendsFrom (A B : LowerSet (Finset α)) : Prop :=
  ∃ (hA : LowerSet.Iic {a} ≤ A) (h : A ≤ B),
    Local.ExtendsOver C (Local.classesOver (Local.Sub.homOfLE (Q.mono hA)) T₀)
      (Local.Sub.homOfLE (Q.mono h))

variable {Q a C T₀} {A B D : LowerSet (Finset α)}

omit [DecidableEq α] in
/-- An equality of families extends. -/
theorem ExtendsFrom.refl (hA : LowerSet.Iic {a} ≤ A) : ExtendsFrom Q a C T₀ A A :=
  ⟨hA, le_rfl, fun _ _ _ _ u v e _ ↦ by
    rw [show Local.Sub.homOfLE (Q.mono (le_refl A)) = 𝟙 _ from rfl,
      Canon.mapSpace.precomp_id, Category.comp_id] at e
    exact ⟨v, e.symm, by
      rw [show Local.Sub.homOfLE (Q.mono (le_refl A)) = 𝟙 _ from rfl,
        Canon.mapSpace.precomp_id, Category.comp_id]⟩⟩

omit [DecidableEq α] in
/-- Such extensions compose. -/
theorem ExtendsFrom.trans (h : ExtendsFrom Q a C T₀ A B) (h' : ExtendsFrom Q a C T₀ B D) :
    ExtendsFrom Q a C T₀ A D := by
  obtain ⟨hA, h, hh⟩ := h
  obtain ⟨hB, h', hh'⟩ := h'
  refine ⟨hA, h.trans h', ?_⟩
  rw [← Local.Sub.homOfLE_comp (Q.mono h) (Q.mono h')]
  refine hh.comp ?_
  rw [← Local.classesOver_comp, Local.Sub.homOfLE_comp]
  exact hh'

omit [DecidableEq α] in
/-- Extensions from inside are extensions of unions. -/
theorem ExtendsFrom.sup (hinf : ∀ A B, Local.Sub.inter (Q A) (Q B) ≤ Q (A ⊓ B))
    (hsup : ∀ A B, Q (A ⊔ B) ≤ Local.Sub.union (Q A) (Q B))
    (hA : LowerSet.Iic {a} ≤ A) (h : ExtendsFrom Q a C T₀ (A ⊓ D) D) :
    ExtendsFrom Q a C T₀ A (A ⊔ D) := by
  obtain ⟨hAD, _, hh⟩ := h
  have sq := Local.Sub.isPushout_of_le_union (Q.mono (inf_le_left : A ⊓ D ≤ A))
    (Q.mono (inf_le_right : A ⊓ D ≤ D)) (Q.mono (le_sup_left : A ≤ A ⊔ D))
    (Q.mono (le_sup_right : D ≤ A ⊔ D)) (hinf A D) (hsup A D)
  refine ⟨hA, le_sup_left, Local.ExtendsOver.of_isPushout sq hh (le_of_eq ?_)⟩
  rw [← Local.classesOver_comp, Local.Sub.homOfLE_comp]

omit [DecidableEq α] in
/-- Extensions cancel from the left. -/
theorem ExtendsFrom.of_trans_right (hC : Local.IsTarget C) (hBD : B ≤ D)
    (h : ExtendsFrom Q a C T₀ A B) (h' : ExtendsFrom Q a C T₀ A D) :
    ExtendsFrom Q a C T₀ B D := by
  obtain ⟨hA, h, hh⟩ := h
  obtain ⟨_, h', hh'⟩ := h'
  refine ⟨hA.trans h, hBD, ?_⟩
  rw [← Local.Sub.homOfLE_comp (Q.mono hA) (Q.mono h), Local.classesOver_comp]
  refine extendsOver_of_comp hC hh ?_
  rw [Local.Sub.homOfLE_comp]
  exact hh'

variable (hC : Local.IsTarget C) (hinf : ∀ A B, Local.Sub.inter (Q A) (Q B) ≤ Q (A ⊓ B))
  (hsup : ∀ A B, Q (A ⊔ B) ≤ Local.Sub.union (Q A) (Q B))
  (hface : ∀ T : Finset α, a ∉ T → T.Nonempty →
    ExtendsFrom Q a C T₀ (LowerSet.Iic T ⊔ LowerSet.Iic {a}) (LowerSet.Iic (insert a T)))

include hC hinf hsup hface

/-- A face through the apex is determined by the opposite face and the cone on the boundary of
that, when this cone is determined by its base. -/
theorem extendsFrom_face_coneOn (T : Finset α) (hT : a ∉ T) (hne : T.Nonempty)
    (hcone : ExtendsFrom Q a C T₀ (LowerSet.Iic {a} ⊔ LowerSet.Iio T)
      (coneOn a (LowerSet.Iio T))) :
    ExtendsFrom Q a C T₀ (LowerSet.Iic T ⊔ coneOn a (LowerSet.Iio T))
      (LowerSet.Iic (insert a T)) := by
  have e : (LowerSet.Iic T ⊔ LowerSet.Iic {a}) ⊓ coneOn a (LowerSet.Iio T) =
      LowerSet.Iic {a} ⊔ LowerSet.Iio T := by
    refine le_antisymm (fun U ⟨h, h'⟩ ↦ ?_) (sup_le (le_inf le_sup_right (Iic_le_coneOn a _))
      (le_inf ((fun U (hU : U < T) ↦ Or.inl hU.le :
        LowerSet.Iio T ≤ LowerSet.Iic T ⊔ LowerSet.Iic {a})) (le_coneOn a _)))
    rcases h with h | h
    · have ha : U.erase a = U := Finset.erase_eq_of_notMem fun hm ↦ hT (h hm)
      rcases h' with h' | h'
      · exact Or.inr (ha ▸ h')
      · exact Or.inl ((ha ▸ h') ▸ Finset.empty_subset _)
    · exact Or.inl h
  have h₁ := (e.symm ▸ hcone).sup hinf hsup (A := LowerSet.Iic T ⊔ LowerSet.Iic {a}) le_sup_right
  rw [sup_assoc, sup_eq_right.2 (Iic_le_coneOn a _)] at h₁
  refine h₁.of_trans_right hC (sup_le (fun U (hU : U ≤ T) ↦ hU.trans (Finset.subset_insert a T))
    fun U hU ↦ ?_) (hface T hT hne)
  refine Finset.subset_insert_iff.2 ?_
  rcases hU with hU | hU
  · exact (hU : U.erase a < T).le
  · exact hU ▸ Finset.empty_subset _

/-- **A cone is determined by its base and apex.** -/
theorem extendsFrom_coneOn [Fintype α] (A : LowerSet (Finset α)) (hA : ∀ U ∈ A, a ∉ U) :
    ExtendsFrom Q a C T₀ (LowerSet.Iic {a} ⊔ A) (coneOn a A) := by
  classical
  induction hc : (A : Set (Finset α)).ncard using Nat.strong_induction_on generalizing A with
  | _ c ih =>
  by_cases h0 : ∀ U ∈ A, U = ∅
  · have e : LowerSet.Iic {a} ⊔ A = coneOn a A := by
      refine le_antisymm (sup_le (Iic_le_coneOn a A) (le_coneOn a A)) fun U hU ↦ Or.inl ?_
      have hU' : U.erase a = ∅ := hU.elim (h0 _) id
      exact fun x hx ↦ Finset.mem_singleton.2 (of_not_not fun h ↦
        absurd (Finset.mem_erase.2 ⟨h, hx⟩) (hU' ▸ Finset.notMem_empty x))
    exact e ▸ ExtendsFrom.refl le_sup_left
  · obtain ⟨U₀, hU₀, hne₀⟩ := not_forall₂.1 h0
    obtain ⟨T, hUT, hTA, hTmax⟩ := (Set.toFinite (A : Set (Finset α))).exists_le_maximal hU₀
    have hne : T.Nonempty := (Finset.nonempty_iff_ne_empty.2 hne₀).mono hUT
    have hT : a ∉ T := hA T hTA
    let A' : LowerSet (Finset α) := ⟨{U | U ∈ A ∧ U ≠ T}, fun U V hVU hU ↦
      ⟨A.lower hVU hU.1, fun h ↦ hU.2 (le_antisymm (hTmax hU.1 (h ▸ hVU)) (h ▸ hVU))⟩⟩
    have hlt : (A' : Set (Finset α)).ncard < c := hc ▸ Set.ncard_lt_ncard
      ⟨fun U hU ↦ hU.1, fun h ↦ (h hTA).2 rfl⟩
    have hTA' : LowerSet.Iio T ≤ A' := fun U hU ↦ ⟨A.lower hU.le hTA, ne_of_lt hU⟩
    have hlt' : (LowerSet.Iio T : Set (Finset α)).ncard < c :=
      lt_of_le_of_lt (Set.ncard_le_ncard hTA') hlt
    have e₁ : (LowerSet.Iic {a} ⊔ A) ⊓ coneOn a A' = LowerSet.Iic {a} ⊔ A' := by
      refine le_antisymm (fun U ⟨h, h'⟩ ↦ ?_) (le_inf (sup_le_sup_left (fun U hU ↦ hU.1) _)
        (sup_le (Iic_le_coneOn a _) (le_coneOn a _)))
      rcases h with h | h
      · exact Or.inl h
      · have ha : U.erase a = U := Finset.erase_eq_of_notMem (hA U h)
        rcases h' with h' | h'
        · exact Or.inr (ha ▸ h')
        · exact Or.inl ((ha ▸ h') ▸ Finset.empty_subset _)
    have h₁ := (e₁.symm ▸ ih _ hlt A' (fun U hU ↦ hA U hU.1) rfl).sup hinf hsup
      (A := LowerSet.Iic {a} ⊔ A) le_sup_left
    have hb := extendsFrom_face_coneOn hC hinf hsup hface T hT hne
      (ih _ hlt' (LowerSet.Iio T) (fun U hU h ↦ hT ((LowerSet.mem_Iio_iff.1 hU).le h)) rfl)
    have e₂ : ((LowerSet.Iic {a} ⊔ A) ⊔ coneOn a A') ⊓ LowerSet.Iic (insert a T) =
        LowerSet.Iic T ⊔ coneOn a (LowerSet.Iio T) := by
      refine le_antisymm (fun U hU ↦ ?_) (sup_le (le_inf ?_ ?_) (le_inf ?_ ?_))
      · obtain ⟨h, h'⟩ := hU
        have hs : U.erase a ≤ T := Finset.subset_insert_iff.1 h'
        by_cases he : U.erase a = T
        · rcases h with (h | h) | h | h
          · exact absurd (he.symm.trans (Finset.subset_empty.1 fun x hx ↦ absurd
              (Finset.mem_singleton.1 (h (Finset.mem_of_mem_erase hx)))
              (Finset.ne_of_mem_erase hx))) hne.ne_empty
          · exact Or.inl ((Finset.erase_eq_of_notMem (hA U h)).symm.trans he).le
          · exact absurd he h.2
          · exact absurd (he.symm.trans h) hne.ne_empty
        · exact Or.inr (Or.inl (lt_of_le_of_ne hs he))
      · exact fun U (hU : U ≤ T) ↦ Or.inl (Or.inr (A.lower hU hTA))
      · exact fun U (hU : U ≤ T) ↦ hU.trans (Finset.subset_insert a T)
      · exact fun U hU ↦ Or.inr (hU.imp (fun h ↦ hTA' h) id)
      · intro U hU
        refine Finset.subset_insert_iff.2 ?_
        rcases hU with hU | hU
        · exact (hU : U.erase a < T).le
        · exact hU ▸ Finset.empty_subset _
    have h₂ := (e₂.symm ▸ hb).sup hinf hsup (A := (LowerSet.Iic {a} ⊔ A) ⊔ coneOn a A')
      (le_sup_of_le_left le_sup_left)
    have e₃ : ((LowerSet.Iic {a} ⊔ A) ⊔ coneOn a A') ⊔ LowerSet.Iic (insert a T) =
        coneOn a A := by
      refine le_antisymm (sup_le (sup_le (sup_le (Iic_le_coneOn a _) (le_coneOn a _))
        fun U hU ↦ hU.imp And.left id)
        fun U hU ↦ Or.inl (A.lower (Finset.subset_insert_iff.1 hU) hTA)) fun U hU ↦ ?_
      rcases hU with hU | hU
      · by_cases he : U.erase a = T
        · exact Or.inr (Finset.subset_insert_iff.2 he.le)
        · exact Or.inl (Or.inr (Or.inl ⟨hU, he⟩))
      · exact Or.inl (Or.inr (Or.inr hU))
    exact e₃ ▸ h₁.trans h₂

/-- **A simplex through the apex is determined by its boundary.** -/
theorem extendsFrom_boundary [Fintype α] (T : Finset α) (hT : a ∉ T) (hne : T.Nonempty) :
    ExtendsFrom Q a C T₀ (LowerSet.Iio (insert a T)) (LowerSet.Iic (insert a T)) := by
  have e : LowerSet.Iic T ⊔ coneOn a (LowerSet.Iio T) = LowerSet.Iio (insert a T) := by
    refine le_antisymm (sup_le (fun U (hU : U ≤ T) ↦ lt_of_le_of_lt hU
      (Finset.ssubset_insert hT)) fun U hU ↦ ?_) fun U hU ↦ ?_
    · refine lt_of_le_of_ne (Finset.subset_insert_iff.2
        (hU.elim (fun h ↦ (h : U.erase a < T).le) fun h ↦ h ▸ Finset.empty_subset _)) fun h ↦ ?_
      subst h
      replace hU : (insert a T).erase a < T ∨ (insert a T).erase a = ∅ := hU
      rw [Finset.erase_insert hT] at hU
      exact hU.elim (fun h ↦ lt_irrefl T h) hne.ne_empty
    · have hs : U.erase a ≤ T := Finset.subset_insert_iff.1 (LowerSet.mem_Iio_iff.1 hU).le
      by_cases he : U.erase a = T
      · by_cases ha : a ∈ U
        · refine absurd ?_ (LowerSet.mem_Iio_iff.1 hU).ne
          rw [← he, Finset.insert_erase ha]
        · exact Or.inl ((Finset.erase_eq_of_notMem ha).symm.trans he).le
      · exact Or.inr (Or.inl (lt_of_le_of_ne hs he))
  exact e ▸ extendsFrom_face_coneOn hC hinf hsup hface T hT hne
    (extendsFrom_coneOn hC hinf hsup hface _ fun U hU h ↦
      hT ((LowerSet.mem_Iio_iff.1 hU).le h))

end Shape

end CobordismProgram.Walls

end
