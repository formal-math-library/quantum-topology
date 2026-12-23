/-
Split arcs under rows of hooks.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.MergeHooks
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Deletion
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.BraidCabling

/-!
# Split arcs

Arcs which carry a pure braid on their first legs and are clasped, split by middle cups, hook
any bands as the braid with the split strands doubled.  Hence a morphism of the arcs which absorbs
gadgets on each arc sees a row of arcs with the doubled braid in place of the split arcs.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.HooksAs`: what a row of arcs puts on the bands it hooks.

## Main results

* `FiniteTypeFoundations.LinkedRings.hooksAs_clasped`, `HooksAs.split`.
* `FiniteTypeFoundations.LinkedRings.HooksAs.slotEq_plug`: the arcs are exchanged.
* `FiniteTypeFoundations.LinkedRings.slotEq_gadgets_leafPlat`: plats absorb gadgets.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

open PureBraid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {s s' : C}

omit [BraidedCategory C] in
/-- One more arc beside equal rows. -/
private theorem whiskerLeft_eqToHom_arcs {x y : ℕ} (h : x = y) :
    (s ⊗ s') ◁ eqToHom (congrArg (arcsObj s s') h) =
      eqToHom (congrArg (fun z => arcsObj s s' (z + 1)) h) := by
  subst h
  exact MonoidalCategory.whiskerLeft_id _ _

omit [BraidedCategory C] in
/-- The split of the arc at a place is the split there among blocks. -/
theorem splitArc_eqToHom (η' : 𝟙_ C ⟶ s' ⊗ s) (a b : C) : ∀ (A B : List C) {n : ℕ} (i : Fin n)
    (h₁ : n = (A ++ (a ⊗ b) :: B).length) (h₂ : n + 1 = (A ++ a :: b :: B).length),
    (i : ℕ) = A.length →
    splitArc η' i ≫ eqToHom (congrArg (arcsObj s s') h₂) =
      eqToHom (congrArg (arcsObj s s') h₁) ≫ splitAmong η' a b A B
  | [], B, n, i, h₁, h₂, hi => by
    subst h₁
    rw [show i = ⟨0, Nat.succ_pos _⟩ from Fin.ext hi]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | c :: A, B, n, i, h₁, h₂, hi => by
    subst h₁
    obtain ⟨i, hn⟩ := i
    subst hi
    have h₃ : (A ++ (a ⊗ b) :: B).length + 1 = (A ++ a :: b :: B).length := by simp [Nat.add_assoc]
    have h := splitArc_eqToHom η' a b A B
      (⟨A.length, by simp⟩ : Fin (A ++ (a ⊗ b) :: B).length) rfl h₃ rfl
    rw [eqToHom_refl, Category.id_comp] at h ⊢
    show (s ⊗ s') ◁ splitArc η' _ ≫ _ = (s ⊗ s') ◁ splitAmong η' a b A B
    rw [← h, MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom_arcs h₃]

omit [BraidedCategory C] in
/-- The bands of a list with two neighbours merged go into the list. -/
theorem mergeIso_hom_eq (a b : C) : ∀ A B : List C,
    (mergeIso a b A B).hom =
      intoBlock A [a, b] B (a := a ⊗ b) (a ◁ (ρ_ b).inv)
  | [], B => by
    show (α_ a b (prodList B)).hom = (λ_ _).inv ≫ 𝟙_ C ◁ ((a ◁ (ρ_ b).inv) ▷ prodList B ≫
      ((α_ a (b ⊗ 𝟙_ C) (prodList B)).hom ≫ a ◁ ((α_ b (𝟙_ C) (prodList B)).hom ≫
        b ◁ (λ_ (prodList B)).hom))) ≫ (λ_ _).hom
    monoidal
  | c :: A, B => by
    show c ◁ (mergeIso a b A B).hom =
      ((c ◁ (appendIso A ((a ⊗ b) :: B)).inv) ≫ (α_ c (prodList A) _).inv) ≫
        (c ⊗ prodList A) ◁ ((a ◁ (ρ_ b).inv) ▷ prodList B ≫ (appendIso [a, b] B).hom) ≫
        ((α_ c (prodList A) _).hom ≫ c ◁ (appendIso A ([a, b] ++ B)).hom)
    rw [mergeIso_hom_eq a b A B]
    dsimp only [intoBlock]
    monoidal

variable (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C) {v w : C} {α : Type*} (Ψ : (v ⟶ w) → α)

/-- The row `χ` of arcs puts the pure braid `u` on whatever bands it hooks. -/
def HooksAs {n : ℕ} (χ : 𝟙_ C ⟶ arcsObj s s' n) (u : ↥(PureBraidGroup n)) : Prop :=
  ∀ (P : List C) (hP : P.length = n),
    SlotEq Ψ ((λ_ _).inv ≫ (χ ≫ eqToHom (congrArg (arcsObj s s') hP.symm)) ▷ prodList P ≫
      hookMany ev P) (braidMap P hP u)

variable {Ψ}
variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
/-- **Clasped arcs put their braid on the bands.** -/
theorem hooksAs_clasped {n : ℕ} (c : ↥(PureBraidGroup n)) :
    HooksAs ev Ψ (clasped η ev n (braidMap (List.replicate n s) List.length_replicate c)) c := by
  intro P hP
  subst hP
  obtain ⟨c, hc⟩ := c
  obtain ⟨ws, rfl⟩ : ∃ ws, BraidGroup.mk P.length (FreeGroup.mk ws) = c := by
    obtain ⟨q, rfl⟩ := BraidGroup.mk_surjective P.length c
    exact ⟨q.toWord, by rw [FreeGroup.mk_toWord]⟩
  simp only [braidMap, bandsHom_mk, eqToHom_refl, Category.comp_id]
  exact wordArcs_claspHookMany η ev hpair P (permuteBy_positions_of_mem hc List.length_range)

omit [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] in
/-- A list with two neighbours marked. -/
private theorem exists_marked {n : ℕ} (P : List C) (hP : P.length = n + 1) (i : Fin n) :
    ∃ (A : List C) (a b : C) (B : List C),
      P = A ++ a :: b :: B ∧ A.length = i ∧ B.length = n - (i + 1) := by
  refine ⟨P.take i, P[(i : ℕ)]'(by omega), P[(i : ℕ) + 1]'(by omega), P.drop (i + 1 + 1), ?_,
    by simp; omega, by simp; omega⟩
  rw [List.getElem_cons_drop, List.getElem_cons_drop, List.take_append_drop]

/-- **A split arc puts the braid with the strand doubled on the bands.** -/
theorem HooksAs.split (η' : 𝟙_ C ⟶ s' ⊗ s)
    (hsnake : (ρ_ s).inv ≫ s ◁ η' ⊗≫ ev ▷ s ≫ (λ_ s).hom = 𝟙 s) {n : ℕ}
    {χ : 𝟙_ C ⟶ arcsObj s s' n} {u : ↥(PureBraidGroup n)} (h : HooksAs ev Ψ χ u) (i : Fin n) :
    HooksAs ev Ψ (χ ≫ splitArc η' i) (doubleAt i u) := by
  intro P hP
  obtain ⟨A, a, b, B, rfl, hA, hB⟩ := exists_marked P hP i
  have h₁ : n = (A ++ (a ⊗ b) :: B).length := by simp; omega
  rw [Category.assoc χ, splitArc_eqToHom η' a b A B i h₁ hP.symm hA.symm, ← Category.assoc χ]
  specialize h (A ++ (a ⊗ b) :: B) h₁.symm
  revert h
  generalize χ ≫ eqToHom (congrArg (arcsObj s s') h₁) = χ'
  intro h
  refine (SlotEq.of_eq ?_).trans
    (((h.comp_right (mergeIso a b A B).hom).comp_left (mergeIso a b A B).inv).trans (.of_eq ?_))
  · rw [comp_whiskerRight, Category.assoc, splitAmong_hookMany ev η' hsnake a b A B,
      ← whisker_exchange_assoc]
    simp
  · obtain ⟨u, hu⟩ := u
    obtain ⟨ws, rfl⟩ : ∃ ws, BraidGroup.mk n (FreeGroup.mk ws) = u := by
      obtain ⟨q, rfl⟩ := BraidGroup.mk_surjective n u
      exact ⟨q.toWord, by rw [FreeGroup.mk_toWord]⟩
    obtain ⟨ws', hpos, hmk⟩ := exists_word_doubleAt (c := ⟨_, hu⟩) (v := ws) rfl i
    have hu' : BraidGroup.mk (n + 1) (FreeGroup.mk ws') ∈ PureBraidGroup (n + 1) :=
      hmk ▸ (doubleAt i _).2
    rw [show doubleAt i ⟨_, hu⟩ = ⟨_, hu'⟩ from Subtype.ext hmk.symm]
    simp only [braidMap, bandsHom_mk, hpos]
    rw [← hB, ← hA]
    rw [mergeIso_hom_eq]
    erw [wordMap_intoBlock A [a, b] B _ (permuteBy_positions_of_mem hu (by simp; omega))]
    rw [← Category.assoc, ← mergeIso_hom_eq]
    erw [Iso.inv_hom_id, Category.id_comp]
    rfl

/-- Gadgets on a row of arcs bring what the arcs hook onto the first legs of new ones. -/
theorem comp_tensorMany_bandGadget (m : ℕ) (χ : 𝟙_ C ⟶ arcsObj s s' m) :
    χ ≫ tensorMany (bandGadget η ev) m = cupsMany η m ≫ (λ_ _).inv ≫
      legsMap s s' m (𝟙_ C ◁ ((λ_ _).inv ≫ χ ▷ _ ≫ hookStrands ev s m)) ≫ (λ_ _).hom := by
  rw [legsMap_hook, ← cups_hookArcs, ← Category.assoc (ρ_ (s ⊗ s')).inv, ← tensorMany_comp,
    ← whiskerLeft_cupsMany_pairArcs]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  calc _ = ((λ_ (𝟙_ C)).inv ≫ (χ ▷ 𝟙_ C ≫ arcsObj s s' m ◁ cupsMany η m)) ≫
        pairArcs s s' s s' m ≫ tensorMany (hookArcs ev) m := by simp [unitors_inv_equal]
    _ = _ := by rw [← whisker_exchange]; simp

/-- **Arcs may be exchanged** for clasped arcs which carry what they put on the bands, under a
morphism which absorbs gadgets. -/
theorem HooksAs.slotEq_plug {Z T : C} {n : ℕ} {χ : 𝟙_ C ⟶ arcsObj s s' n}
    {u : ↥(PureBraidGroup n)} (h : HooksAs ev Ψ χ u) {W : Z ⊗ arcsObj s s' n ⟶ T}
    (hW : SlotEq Ψ (Z ◁ tensorMany (bandGadget η ev ≫ claspArcs η ev) n ≫ W) W) :
    SlotEq Ψ ((ρ_ Z).inv ≫ Z ◁ χ ≫ W) (plug η ev u W) := by
  have hhook : SlotEq Ψ ((λ_ _).inv ≫ χ ▷ _ ≫ hookStrands ev s n)
      (braidMap (List.replicate n s) List.length_replicate u) := by
    have key : ∀ (n' : ℕ) (e : n = n')
        (H : arcsObj s s' n' ⊗ prodList (List.replicate n s) ⟶ prodList (List.replicate n s)),
        HEq H (hookStrands ev s n) →
        SlotEq Ψ ((λ_ _).inv ≫ (χ ≫ eqToHom (congrArg (arcsObj s s') e)) ▷ _ ≫ H)
          (braidMap (List.replicate n s) List.length_replicate u) →
        SlotEq Ψ ((λ_ _).inv ≫ χ ▷ _ ≫ hookStrands ev s n)
          (braidMap (List.replicate n s) List.length_replicate u) := by
      rintro n' rfl H hH hh
      cases eq_of_heq hH
      simpa using hh
    exact key _ List.length_replicate.symm _ (hookMany_replicate ev s n)
      (h _ List.length_replicate)
  refine ((hW.comp_left (Z ◁ χ)).comp_left (ρ_ Z).inv).symm.trans ?_
  refine (SlotEq.of_eq ?_).trans (((((((hhook.whiskerLeft (𝟙_ C)).legsMap.comp_right
    ((λ_ (arcsObj s s' n)).hom ≫ claspMany η ev n)).comp_left
      (λ_ (arcsObj s s' n)).inv).comp_left (cupsMany η n)).whiskerLeft Z).comp_left
        (ρ_ Z).inv).comp_right W |>.trans (.of_eq ?_))
  · rw [← tensorMany_comp, ← claspMany_eq_tensorMany, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← Category.assoc χ, comp_tensorMany_bandGadget]
    simp only [Category.assoc]
  · simp only [plug, clasped, Category.assoc]

include hpair in
/-- **A plat absorbs gadgets on its leaves**, when its caps are standard ones after a family. -/
theorem slotEq_gadgets_leafPlat {Z T : C} {n N : ℕ} {L : List C}
    (hN : (L ++ legsList s s' n).length = N) (ι : Z ⟶ prodList L) (x : ↥(PureBraidGroup N))
    (τ : prodList L ⟶ T) {κ : Fin n → (s ⊗ s' ⟶ 𝟙_ C)}
    {K : ∀ P : List C, prodList P ⟶ prodList P}
    (hK : IsEventFamilyEach Ψ (2 * n) fun P : List C => prodList L ◁ K P)
    (hκ : (legsIso s s' n).hom ≫ capsList κ =
      K (legsList s s' n) ≫ (legsIso s s' n).hom ≫ capsMany ev n) :
    SlotEq Ψ (Z ◁ tensorMany (bandGadget η ev ≫ claspArcs η ev) n ≫ leafPlat hN ι x τ κ)
      (leafPlat hN ι x τ κ) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨ws, rfl⟩ : ∃ ws, BraidGroup.mk N (FreeGroup.mk ws) = x := by
    obtain ⟨q, rfl⟩ := BraidGroup.mk_surjective N x
    exact ⟨q.toWord, by rw [FreeGroup.mk_toWord]⟩
  have hlen : L.length + 2 * n = N := by simpa [length_legsList] using hN
  have hF : IsEventFamilyEach Ψ (2 * n)
      fun P : List C => platFamily L ws P ≫ prodList L ◁ K P := fun l r hm => by
    refine ((isEventFamilyEach_platFamily η ev hpair L hx hlen l r hm).comp
      (hK l r hm)).congr fun a => ?_
    simp [platFamily, ← MonoidalCategory.whiskerLeft_comp_assoc (prodList L)
      (bandAt l r a).inv (bandAt l r a).hom]
  have h := (((hF.cappedRow η ev hpair ev n).comp_right τ).comp_left
    (ι ▷ arcsObj s s' n))
  have e : ∀ (g : arcsObj s s' n ⟶ arcsObj s s' n), Z ◁ g ≫ leafPlat hN ι ⟨_, hx⟩ τ κ =
      ι ▷ arcsObj s s' n ≫ (prodList L ◁ (g ≫ (legsIso s s' n).inv) ≫
        (platFamily L ws (legsList s s' n) ≫ prodList L ◁ K (legsList s s' n)) ≫
        prodList L ◁ ((legsIso s s' n).hom ≫ capsMany ev n) ≫ (ρ_ (prodList L)).hom) ≫ τ := by
    intro g
    have q : ∀ {A B : C} (e : A ⟶ B) (f : prodList L ⊗ B ⟶ prodList L ⊗ B) (d : B ⟶ 𝟙_ C)
        (g : A ⟶ A), Z ◁ g ≫ (ι ⊗ₘ e) ≫ f ≫ (τ ⊗ₘ d) ≫ (ρ_ T).hom =
          ι ▷ A ≫ (prodList L ◁ (g ≫ e) ≫ f ≫ prodList L ◁ d ≫ (ρ_ (prodList L)).hom) ≫ τ := by
      intro A B e f d g
      simp only [tensorHom_def' τ, tensorHom_def ι, Category.assoc]
      rw [whisker_exchange_assoc ι g]
      monoidal
    simp only [leafPlat, braidMap, bandsHom_mk]
    rw [← Category.assoc (appendIso L _).hom, ← Category.assoc ((appendIso L _).hom ≫ _),
      q, hκ]
    simp [platFamily]
  refine ((SlotEq.of_eq (e _)).trans h).trans (.of_eq ?_)
  simpa using (e (𝟙 _)).symm

end FiniteTypeFoundations.LinkedRings

end
