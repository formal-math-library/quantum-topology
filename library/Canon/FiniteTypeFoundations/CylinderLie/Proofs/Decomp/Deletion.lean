/-
Leaves under trivial caps are deleted.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.TwistCaps
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LegsGather
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.CappedRow

/-!
# Deletion of leaves

Arcs clasped with capped arcs, with nothing on their first legs, take the legs of the latter to
nothing: the leaves of a plat are deleted.

## Main results

* `FiniteTypeFoundations.LinkedRings.isEventFamilyEach_platFamily`: a pure braid of some bands and
  further ones is an event family in each of the latter.
* `FiniteTypeFoundations.LinkedRings.plug_one_leafPlat`: the leaves of a plat are deleted.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}

/-- A family between further morphisms. -/
theorem IsEventFamilyEach.conj {X X' Y Y' : C} {m : ℕ}
    {F : ∀ P : List C, X ⊗ prodList P ⟶ Y ⊗ prodList P} (hF : IsEventFamilyEach Ψ m F)
    (i : X' ⟶ X) (j : Y ⟶ Y') :
    IsEventFamilyEach Ψ m fun P : List C => i ▷ prodList P ≫ F P ≫ j ▷ prodList P :=
  fun l r hm => by
  refine (((isEventFamily_whiskerRight (Ψ := Ψ) (i ▷ prodList (l ++ r))).comp (hF l r hm)).comp
    (isEventFamily_whiskerRight (Ψ := Ψ) (j ▷ prodList (l ++ r)))).congr fun a => ?_
  dsimp only
  generalize F (l ++ a :: r) = f
  calc _ = 𝟙 _ ⊗≫ (i ▷ (prodList (l ++ r) ⊗ a) ≫ X ◁ (bandAt l r a).hom) ⊗≫ f ⊗≫
        (Y ◁ (bandAt l r a).inv ≫ j ▷ (prodList (l ++ r) ⊗ a)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange i, whisker_exchange j]; monoidal

/-- A family with its first band fixed. -/
theorem IsEventFamilyEach.fixOne {X Y : C} {m : ℕ}
    {F : ∀ P : List C, X ⊗ prodList P ⟶ Y ⊗ prodList P} (b : C)
    (hF : IsEventFamilyEach Ψ (m + 1) F) :
    IsEventFamilyEach Ψ m fun P : List C =>
      (α_ X b (prodList P)).hom ≫ F (b :: P) ≫ (α_ Y b (prodList P)).inv := fun l r hm => by
  refine (((isEventFamily_whiskerRight (Ψ := Ψ) (α_ X b (prodList (l ++ r))).hom).comp
    (hF (b :: l) r (by simp only [List.length_cons]; omega))).comp
      (isEventFamily_whiskerRight (Ψ := Ψ) (α_ Y b (prodList (l ++ r))).inv)).congr fun x => ?_
  obtain ⟨f, hf⟩ : ∃ f : X ⊗ (b ⊗ prodList (l ++ x :: r)) ⟶ Y ⊗ (b ⊗ prodList (l ++ x :: r)),
      f = F (b :: (l ++ x :: r)) := ⟨_, rfl⟩
  show ((α_ X b (prodList (l ++ r))).hom ▷ x ≫
    ((α_ X (b ⊗ prodList (l ++ r)) x).hom ≫ X ◁ ((α_ b _ x).hom ≫ b ◁ (bandAt l r x).hom) ≫
      F (b :: (l ++ x :: r)) ≫ Y ◁ (b ◁ (bandAt l r x).inv ≫ (α_ b _ x).inv) ≫
      (α_ Y (b ⊗ prodList (l ++ r)) x).inv)) ≫ (α_ Y b (prodList (l ++ r))).inv ▷ x =
    (α_ (X ⊗ b) (prodList (l ++ r)) x).hom ≫ (X ⊗ b) ◁ (bandAt l r x).hom ≫
      ((α_ X b (prodList (l ++ x :: r))).hom ≫ F (b :: (l ++ x :: r)) ≫
        (α_ Y b (prodList (l ++ x :: r))).inv) ≫
      (Y ⊗ b) ◁ (bandAt l r x).inv ≫ (α_ (Y ⊗ b) (prodList (l ++ r)) x).inv
  erw [← hf]
  monoidal

/-- A family with a list of first bands fixed. -/
theorem IsEventFamilyEach.fixList {m : ℕ} : ∀ (L : List C) {X Y : C}
    {F : ∀ P : List C, X ⊗ prodList P ⟶ Y ⊗ prodList P},
    IsEventFamilyEach Ψ (L.length + m) F →
    IsEventFamilyEach Ψ m fun P : List C =>
      (α_ X (prodList L) (prodList P)).hom ≫ X ◁ (appendIso L P).hom ≫ F (L ++ P) ≫
        Y ◁ (appendIso L P).inv ≫ (α_ Y (prodList L) (prodList P)).inv
  | [], X, Y, F, hF => by
    rw [List.length_nil, Nat.zero_add] at hF
    have h := hF.conj (ρ_ X).hom (ρ_ Y).inv
    intro l r hm
    refine (h l r hm).congr fun a => ?_
    simp only [List.nil_append, appendIso, prodList]
    monoidal
  | b :: L, X, Y, F, hF => by
    have hF' : IsEventFamilyEach Ψ (L.length + m + 1) F := by
      rwa [List.length_cons, Nat.add_right_comm] at hF
    have h := ((hF'.fixOne b).fixList L).conj (α_ X b (prodList L)).inv (α_ Y b (prodList L)).hom
    intro l r hm
    refine (h l r hm).congr fun a => ?_
    obtain ⟨f, hf⟩ : ∃ f : X ⊗ (b ⊗ prodList (L ++ (l ++ a :: r))) ⟶
        Y ⊗ (b ⊗ prodList (L ++ (l ++ a :: r))), f = F (b :: (L ++ (l ++ a :: r))) := ⟨_, rfl⟩
    show _ = (α_ (X ⊗ (b ⊗ prodList L)) (prodList (l ++ r)) a).hom ≫
      (X ⊗ (b ⊗ prodList L)) ◁ (bandAt l r a).hom ≫
        ((α_ X (b ⊗ prodList L) (prodList (l ++ a :: r))).hom ≫
          X ◁ ((α_ b (prodList L) _).hom ≫ b ◁ (appendIso L (l ++ a :: r)).hom) ≫
          F (b :: (L ++ (l ++ a :: r))) ≫
          Y ◁ (b ◁ (appendIso L (l ++ a :: r)).inv ≫ (α_ b (prodList L) _).inv) ≫
          (α_ Y (b ⊗ prodList L) (prodList (l ++ a :: r))).inv) ≫
        (Y ⊗ (b ⊗ prodList L)) ◁ (bandAt l r a).inv ≫
          (α_ (Y ⊗ (b ⊗ prodList L)) (prodList (l ++ r)) a).inv
    dsimp only
    erw [← hf]
    monoidal

variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)
variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

/-- The pure word of a braid on the bands `L` and further ones, after the former. -/
def platFamily {N : ℕ} (L : List C) (v : List (Fin (N - 1) × Bool)) (P : List C) :
    prodList L ⊗ prodList P ⟶ prodList L ⊗ prodList P :=
  (appendIso L P).hom ≫ wordMap (positions v) (L ++ P) ≫ (appendIso L P).inv

include hpair in
/-- **A pure braid of some bands and further ones** is an event family in each of the latter. -/
theorem isEventFamilyEach_platFamily {N : ℕ} {m : ℕ} (L : List C)
    {v : List (Fin (N - 1) × Bool)}
    (hv : BraidGroup.mk N (FreeGroup.mk v) ∈ PureBraidGroup N) (hN : L.length + m = N) :
    IsEventFamilyEach Ψ m fun P : List C =>
      (platFamily L v P : prodList L ⊗ prodList P ⟶ prodList L ⊗ prodList P) := by
  have h := ((isEventFamilyEach_wordMap η ev hpair (Ψ := Ψ) (𝟙_ C) (m := L.length + m)
    (permuteBy_positions_of_mem hv (by simp [hN]))).fixList L).conj
      (λ_ (prodList L)).inv (λ_ (prodList L)).hom
  intro l r hm
  refine (h l r hm).congr fun a => ?_
  simp only [platFamily]
  monoidal

/-- Nothing on the arcs: they are clasped rings. -/
theorem clasped_id : ∀ m : ℕ,
    clasped η ev m (𝟙 (prodList (List.replicate m s))) = cupsMany η m ≫ claspMany η ev m := by
  intro m
  simp [clasped, legsMap_eq]

/-- The units of a row of empty arcs. -/
def emptyArcs : ∀ m, 𝟙_ C ≅ arcsObj (𝟙_ C) (𝟙_ C) m
  | 0 => Iso.refl _
  | m + 1 => (λ_ (𝟙_ C)).symm ≪≫ tensorIso (λ_ (𝟙_ C)).symm (emptyArcs m)

omit [BraidedCategory C] in
/-- Empty arcs with nothing on them. -/
theorem emptyArcs_capsMany : ∀ n,
    (emptyArcs (C := C) n).hom ≫ capsMany (λ_ (𝟙_ C)).hom n = 𝟙 _
  | 0 => Category.id_comp _
  | n + 1 => by
    show ((λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ⊗ₘ (emptyArcs n).hom)) ≫
      ((λ_ (𝟙_ C)).hom ⊗ₘ capsMany (λ_ (𝟙_ C)).hom n) ≫ (λ_ (𝟙_ C)).hom = 𝟙 _
    simp [MonoidalCategory.tensorHom_comp_tensorHom_assoc, emptyArcs_capsMany n]

omit [BraidedCategory C] in
/-- The legs of empty arcs. -/
theorem legsList_unit : ∀ n,
    legsList (𝟙_ C) (𝟙_ C) n = List.replicate (2 * n) (𝟙_ C)
  | 0 => rfl
  | n + 1 => by simp [legsList, legsList_unit n, Nat.mul_succ, List.replicate_succ]

/-- Clasped rings are gadgets of empty arcs. -/
theorem cupsMany_claspMany : ∀ m : ℕ, cupsMany η m ≫ claspMany η ev m =
    (emptyArcs m).hom ≫ tensorMany (bandGadget η (λ_ (𝟙_ C)).hom ≫ claspArcs η ev) m
  | 0 => rfl
  | m + 1 => by
    have hg : (λ_ (𝟙_ C)).inv ≫ bandGadget η (λ_ (𝟙_ C)).hom = η := by
      simp [bandGadget, cohookBand, clasp, unitors_equal]
      monoidal
    show ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ cupsMany η m)) ≫ (claspArcs η ev ⊗ₘ claspMany η ev m) =
      ((λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ⊗ₘ (emptyArcs m).hom)) ≫
        ((bandGadget η (λ_ (𝟙_ C)).hom ≫ claspArcs η ev) ⊗ₘ
          tensorMany (bandGadget η (λ_ (𝟙_ C)).hom ≫ claspArcs η ev) m)
    simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, cupsMany_claspMany m,
      reassoc_of% hg]

include hpair in
/-- **The leaves of a plat under trivial caps are deleted**: their legs become empty bands, also
when operations which are event families in the band stand before the caps. -/
theorem plug_one_leafPlat {Z T : C} {n N : ℕ} {L : List C}
    (hN : (L ++ legsList s s' n).length = N) (ι : Z ⟶ prodList L) (x : ↥(PureBraidGroup N))
    (τ : prodList L ⟶ T) (ψ : Fin n → ∀ a : C, a ⟶ a)
    (hψ : ∀ i (X : C), IsEventFamily Ψ fun a => X ◁ ψ i a) (hψ₁ : ∀ i, ψ i (𝟙_ C) = 𝟙 _) :
    SlotEq Ψ (plug η ev 1 (leafPlat hN ι x τ fun i => ψ i s ▷ s' ≫ ev))
      (ι ≫ (ρ_ _).inv ≫ prodList L ◁ ((emptyArcs n).hom ≫ (legsIso (𝟙_ C) (𝟙_ C) n).inv) ≫
        (appendIso L (legsList (𝟙_ C) (𝟙_ C) n)).hom ≫
        braidMap (L ++ legsList (𝟙_ C) (𝟙_ C) n)
          (by simpa [length_legsList] using hN) x ≫
        (appendIso L (legsList (𝟙_ C) (𝟙_ C) n)).inv ≫
        prodList L ◁ ((legsIso (𝟙_ C) (𝟙_ C) n).hom ≫ capsMany (λ_ (𝟙_ C)).hom n) ≫
        (ρ_ _).hom ≫ τ) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨v, rfl⟩ : ∃ v, BraidGroup.mk N (FreeGroup.mk v) = x := by
    obtain ⟨q, rfl⟩ := BraidGroup.mk_surjective N x
    exact ⟨q.toWord, by rw [FreeGroup.mk_toWord]⟩
  have hlen : L.length + 2 * n = N := by simpa [length_legsList] using hN
  have hops : ∀ {k : ℕ} (φ : Fin k → ∀ a : C, a ⟶ a),
      (∀ i (X : C), IsEventFamily Ψ fun a => X ◁ φ i a) → ∀ f ∈ pairOps φ,
        ∀ X : C, IsEventFamily Ψ fun a => X ◁ f a := by
    intro k
    induction k with
    | zero => intro φ _ f hf; simp [pairOps] at hf
    | succ k ih =>
      intro φ hφ f hf X
      simp only [pairOps, List.mem_cons] at hf
      rcases hf with rfl | rfl | hf
      · exact hφ 0 X
      · exact (isEventFamily_whiskerRight (𝟙 X)).congr fun a => by simp
      · exact ih _ (fun i => hφ i.succ) f hf X
  have hone : ∀ {k : ℕ} (φ : Fin k → ∀ a : C, a ⟶ a), (∀ i, φ i (𝟙_ C) = 𝟙 _) →
      bandOps (pairOps φ) (legsList (𝟙_ C) (𝟙_ C) k) = 𝟙 _ := by
    intro k
    induction k with
    | zero => intro φ _; rfl
    | succ k ih =>
      intro φ hφ
      show φ 0 (𝟙_ C) ⊗ₘ (𝟙 (𝟙_ C) ⊗ₘ bandOps (pairOps fun i => φ i.succ)
        (legsList (𝟙_ C) (𝟙_ C) k)) = _
      rw [hφ 0, ih _ fun i => hφ i.succ, id_tensorHom_id, id_tensorHom_id]
      rfl
  have h := ((((((isEventFamilyEach_platFamily η ev hpair L hx hlen).comp
    (isEventFamilyEach_bandOps (pairOps ψ) (hops ψ hψ) (prodList L) (2 * n))).cappedRow η ev hpair
    (λ_ (𝟙_ C)).hom n).comp_left (prodList L ◁ (emptyArcs n).hom)).comp_left
      (ρ_ (prodList L)).inv).comp_left ι).comp_right τ
  have hcaps : ∀ (k : ℕ), capsList (n := k) (fun _ => ev) = capsMany ev k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => simp [capsList, capsMany, ih]
  have hops_caps : (legsIso s s' n).hom ≫ capsList (fun i => ψ i s ▷ s' ≫ ev) =
      bandOps (pairOps ψ) (legsList s s' n) ≫ (legsIso s s' n).hom ≫ capsMany ev n := by
    rw [← hcaps]; exact (bandOps_pairOps_capsList ψ fun _ => ev).symm
  refine (SlotEq.of_eq ?_).trans (h.trans (.of_eq ?_))
  · have key : ∀ {A B : C} (j : 𝟙_ C ⟶ A) (e : A ⟶ B) (d : B ⟶ 𝟙_ C)
        (f : prodList L ⊗ B ⟶ prodList L ⊗ B),
        (ρ_ Z).inv ≫ Z ◁ j ≫ (ι ⊗ₘ e) ≫ f ≫ (τ ⊗ₘ d) ≫ (ρ_ T).hom =
          (ι ≫ (ρ_ (prodList L)).inv ≫ prodList L ◁ (j ≫ e) ≫ f ≫
            prodList L ◁ d ≫ (ρ_ (prodList L)).hom) ≫ τ := by
      intro A B j e d f
      simp only [Category.assoc, tensorHom_def' τ, tensorHom_def ι]
      rw [whisker_exchange_assoc ι j]
      monoidal
    simp only [plug, braidMap_one, clasped_id, leafPlat, hops_caps, braidMap, bandsHom_mk]
    rw [cupsMany_claspMany]
    rw [← Category.assoc ((appendIso L _).hom), ← Category.assoc ((appendIso L _).hom ≫ _)]
    rw [key]
    simp [platFamily, Category.assoc]
  · simp [platFamily, hone ψ hψ₁, braidMap, bandsHom_mk, Category.assoc]

end FiniteTypeFoundations.LinkedRings

end
