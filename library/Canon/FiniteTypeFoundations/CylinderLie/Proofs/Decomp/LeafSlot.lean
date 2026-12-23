/-
The left leg of a capped leaf in a plat, straightened.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.CarriedBraids
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.CappedLegs

/-!
# The left leg of a leaf in a plat

A pure braid of two bands and further ones is a family in each of the two.  Read on the first
under a cap of the two it is again a pure braid, of the first band and more, whose twists of the
first band come from those of the braid.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.pairBands`: the braid on two bands beside the others.

## Main results

* `FiniteTypeFoundations.LinkedRings.exists_straightLeg_pairBands`.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A pure braid of two bands and the bands `M`, with the two written last. -/
def pairBands (M : List C) (y : ↥(PureBraidGroup (M.length + 2))) (b b' : C) :
    prodList M ⊗ (b ⊗ b') ⟶ prodList M ⊗ (b ⊗ b') :=
  (β_ (prodList M) (b ⊗ b')).hom ≫ (α_ b b' (prodList M)).hom ≫
    braidMap (b :: b' :: M) (by simp) y ≫ (α_ b b' (prodList M)).inv ≫
      (β_ (prodList M) (b ⊗ b')).inv

variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)
variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
/-- The braid is a family in the second band. -/
theorem isEventFamily_pairBands_snd (M : List C) (y : ↥(PureBraidGroup (M.length + 2))) (b : C) :
    IsEventFamily Ψ fun x => (α_ (prodList M) b x).hom ≫ pairBands M y b x ≫
      (α_ (prodList M) b x).inv := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨u, rfl⟩ : ∃ u, BraidGroup.mk (M.length + 2) (FreeGroup.mk u) = y := by
    obtain ⟨q, rfl⟩ := BraidGroup.mk_surjective _ y
    exact ⟨q.toWord, by rw [FreeGroup.mk_toWord]⟩
  have h := isEventFamilyEach_wordMap η ev hpair (𝟙_ C)
    (permuteBy_positions_of_mem hy List.length_range) [b] M
    (by simp only [List.length_singleton]; omega) (Ψ := Ψ)
  let g : prodList M ⊗ b ⟶ 𝟙_ C ⊗ (b ⊗ prodList M) :=
    (β_ (prodList M) b).hom ≫ (λ_ _).inv
  refine (((isEventFamily_whiskerRight (Ψ := Ψ) g).comp h).comp
    (isEventFamily_whiskerRight (Ψ := Ψ) ((λ_ _).hom ≫ (β_ (prodList M) b).inv))).congr
      fun x => ?_
  obtain ⟨f, hf⟩ : ∃ f : b ⊗ (x ⊗ prodList M) ⟶ b ⊗ (x ⊗ prodList M),
      f = wordMap (positions u) (b :: x :: M) := ⟨_, rfl⟩
  show (g ▷ x ≫ (α_ (𝟙_ C) (b ⊗ prodList M) x).hom ≫
      𝟙_ C ◁ ((α_ b (prodList M) x).hom ≫ b ◁ (β_ (prodList M) x).hom) ≫
      𝟙_ C ◁ wordMap (positions u) (b :: x :: M) ≫
      𝟙_ C ◁ (b ◁ (β_ (prodList M) x).inv ≫ (α_ b (prodList M) x).inv) ≫
      (α_ (𝟙_ C) (b ⊗ prodList M) x).inv) ≫
    ((λ_ _).hom ≫ (β_ (prodList M) b).inv) ▷ x = _
  simp only [pairBands, braidMap, bandsHom_mk]
  erw [← hf]
  simp only [g, BraidedCategory.braiding_tensor_right_hom,
    BraidedCategory.braiding_tensor_right_inv]
  monoidal

include hpair in
/-- The braid is a family in the first band, the second being the leg. -/
theorem isEventFamily_pairBands_fst (M : List C) (y : ↥(PureBraidGroup (M.length + 2))) :
    IsEventFamily Ψ fun b => (α_ (prodList M) s b).hom ≫ prodList M ◁ (β_ b s).inv ≫
      pairBands M y b s ≫ prodList M ◁ (β_ b s).hom ≫ (α_ (prodList M) s b).inv := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨u, rfl⟩ : ∃ u, BraidGroup.mk (M.length + 2) (FreeGroup.mk u) = y := by
    obtain ⟨q, rfl⟩ := BraidGroup.mk_surjective _ y
    exact ⟨q.toWord, by rw [FreeGroup.mk_toWord]⟩
  have h := isEventFamilyEach_wordMap η ev hpair (𝟙_ C)
    (permuteBy_positions_of_mem hy List.length_range) [] (s :: M)
    (by simp only [List.length_nil, List.length_cons]; omega) (Ψ := Ψ)
  let g : prodList M ⊗ s ⟶ 𝟙_ C ⊗ (s ⊗ prodList M) :=
    (β_ (prodList M) s).hom ≫ (λ_ _).inv
  refine ((((((isEventFamily_clasp η ev hpair false s).whiskerLeft (prodList M)).comp
    (isEventFamily_whiskerRight (Ψ := Ψ) g)).comp h).comp
      (isEventFamily_whiskerRight (Ψ := Ψ) ((λ_ _).hom ≫ (β_ (prodList M) s).inv))).comp
        ((isEventFamily_clasp η ev hpair true s).whiskerLeft (prodList M))).congr fun b => ?_
  obtain ⟨f, hf⟩ : ∃ f : b ⊗ (s ⊗ prodList M) ⟶ b ⊗ (s ⊗ prodList M),
      f = wordMap (positions u) (b :: s :: M) := ⟨_, rfl⟩
  show (((((α_ (prodList M) s b).hom ≫ prodList M ◁ clasp false s b ≫
      (α_ (prodList M) s b).inv) ≫ g ▷ b) ≫
      (α_ (𝟙_ C) (s ⊗ prodList M) b).hom ≫ 𝟙_ C ◁ (β_ (s ⊗ prodList M) b).hom ≫
      𝟙_ C ◁ wordMap (positions u) (b :: s :: M) ≫
      𝟙_ C ◁ (β_ (s ⊗ prodList M) b).inv ≫ (α_ (𝟙_ C) (s ⊗ prodList M) b).inv) ≫
    ((λ_ _).hom ≫ (β_ (prodList M) s).inv) ▷ b) ≫
      ((α_ (prodList M) s b).hom ≫ prodList M ◁ clasp true s b ≫
        (α_ (prodList M) s b).inv) = _
  simp only [pairBands, braidMap, bandsHom_mk]
  erw [← hf]
  have hin : prodList M ◁ (β_ b s).inv ≫ (β_ (prodList M) (b ⊗ s)).hom =
      prodList M ◁ clasp false s b ≫ (β_ (prodList M) (s ⊗ b)).hom ≫
        (β_ s b).hom ▷ prodList M := by
    rw [show (β_ b s).inv = clasp false s b ≫ (β_ s b).hom by simp [clasp],
      MonoidalCategory.whiskerLeft_comp, Category.assoc,
      BraidedCategory.braiding_naturality_right]
  have hout : (β_ (prodList M) (b ⊗ s)).inv ≫ prodList M ◁ (β_ b s).hom =
      (β_ s b).inv ▷ prodList M ≫ (β_ (prodList M) (s ⊗ b)).inv ≫
        prodList M ◁ clasp true s b := by
    rw [show (β_ b s).hom = (β_ s b).inv ≫ clasp true s b by simp [clasp, Pivotal.monodromy],
      MonoidalCategory.whiskerLeft_comp,
      ← BraidedCategory.braiding_inv_naturality_left_assoc]
  show _ = (α_ (prodList M) s b).hom ≫ prodList M ◁ (β_ b s).inv ≫
    ((β_ (prodList M) (b ⊗ s)).hom ≫ (α_ b s (prodList M)).hom ≫ f ≫
      (α_ b s (prodList M)).inv ≫ (β_ (prodList M) (b ⊗ s)).inv) ≫
    prodList M ◁ (β_ b s).hom ≫ (α_ (prodList M) s b).inv
  simp only [g, Category.assoc]
  rw [reassoc_of% hin, reassoc_of% hout]
  simp only [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_right_inv, BraidedCategory.braiding_tensor_left_inv]
  monoidal

/-- The clasped arc and the hook on the first band, as crossings. -/
private def hookWord : List (ℕ × Bool) :=
  [(2, true), (2, true), (0, false), (1, false), (2, false), (3, true), (3, true), (2, true),
    (1, true), (0, true)]

/-- Those crossings on a band and the legs of two arcs. -/
private def hookBraid (b : C) :
    b ⊗ (s ⊗ (s' ⊗ (s ⊗ (s' ⊗ 𝟙_ C)))) ⟶ b ⊗ (s ⊗ (s' ⊗ (s ⊗ (s' ⊗ 𝟙_ C)))) :=
  wordMap hookWord [b, s, s', s, s']

private theorem hookBraid_eq (b : C) :
    hookBraid (s := s) (s' := s') b =
      b ◁ s ◁ ((α_ s' s _).inv ≫ (β_ s' s).hom ▷ _ ≫ (α_ s s' _).hom) ≫
      b ◁ s ◁ ((α_ s s' _).inv ≫ (β_ s s').hom ▷ _ ≫ (α_ s' s _).hom) ≫
      ((α_ b s _).inv ≫ (β_ s b).inv ▷ _ ≫ (α_ s b _).hom) ≫
      s ◁ ((α_ b s' _).inv ≫ (β_ s' b).inv ▷ _ ≫ (α_ s' b _).hom) ≫
      s ◁ s' ◁ ((α_ b s _).inv ≫ (β_ s b).inv ▷ _ ≫ (α_ s b _).hom) ≫
      s ◁ s' ◁ s ◁ ((α_ b s' _).inv ≫ (β_ b s').hom ▷ _ ≫ (α_ s' b _).hom) ≫
      s ◁ s' ◁ s ◁ ((α_ s' b _).inv ≫ (β_ s' b).hom ▷ _ ≫ (α_ b s' _).hom) ≫
      s ◁ s' ◁ ((α_ s b _).inv ≫ (β_ s b).hom ▷ _ ≫ (α_ b s _).hom) ≫
      s ◁ ((α_ s' b _).inv ≫ (β_ s' b).hom ▷ _ ≫ (α_ b s' _).hom) ≫
      ((α_ s b _).inv ≫ (β_ s b).hom ▷ _ ≫ (α_ b s _).hom) ≫ 𝟙 _ :=
  wordMap_eq (Sigma.ext rfl (heq_of_eq rfl))

/-- A clasped arc which hooks a band is a pure word of the band and the legs of two arcs. -/
private theorem claspArcs_crossHook (b : C) :
    b ◁ claspArcs η ev ≫ crossHook ev b =
      b ◁ ((ρ_ (s ⊗ s')).inv ≫ (s ⊗ s') ◁ η) ⊗≫ hookBraid (s := s) (s' := s') b ⊗≫
        b ◁ (ev ▷ (s ⊗ s') ≫ (λ_ _).hom ≫ ev) ⊗≫ 𝟙 b := by
  have hcap : ev ▷ b = (β_ (s ⊗ s') b).hom ≫ b ◁ ev ≫ (β_ (𝟙_ C) b).inv := by
    rw [← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
  have hback : (β_ (s ⊗ s') b).inv ≫ ev ▷ b = b ◁ ev ≫ (β_ (𝟙_ C) b).inv := by
    rw [hcap, Iso.inv_hom_id_assoc]
  have hK : crossHook ev b = 𝟙 _ ⊗≫ (β_ s b).inv ▷ s' ⊗≫ s ◁ (β_ b s').hom ⊗≫
      s ◁ (β_ s' b).hom ⊗≫ (β_ s b).hom ▷ s' ⊗≫ b ◁ ev ⊗≫ 𝟙 b := by
    simp only [crossHook, hcap, BraidedCategory.braiding_tensor_left_hom,
      braiding_inv_tensorUnit_left]
    monoidal
  let X : b ⊗ (s ⊗ s') ⟶ b ⊗ (s ⊗ s') := 𝟙 _ ⊗≫ (β_ s b).inv ▷ s' ⊗≫ s ◁ (β_ b s').hom ⊗≫
      s ◁ (β_ s' b).hom ⊗≫ (β_ s b).hom ▷ s' ⊗≫ 𝟙 _
  symm
  calc _ = 𝟙 _ ⊗≫ b ◁ (s ⊗ s') ◁ η ⊗≫ (b ⊗ s) ◁ Pivotal.monodromy s' s ▷ s' ⊗≫
        (β_ (s ⊗ s') b).inv ▷ (s ⊗ s') ⊗≫ (s ⊗ s') ◁ X ⊗≫
        ((β_ (s ⊗ s') b).hom ≫ b ◁ ev ≫ (β_ (𝟙_ C) b).inv) ▷ (s ⊗ s') ⊗≫
          b ◁ ev ⊗≫ 𝟙 b := by
        simp only [hookBraid_eq, X, Pivotal.monodromy, braiding_inv_tensorUnit_left,
          BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_left_inv]
        monoidal
    _ = 𝟙 _ ⊗≫ b ◁ (s ⊗ s') ◁ η ⊗≫ (b ⊗ s) ◁ Pivotal.monodromy s' s ▷ s' ⊗≫
        (β_ (s ⊗ s') b).inv ▷ (s ⊗ s') ⊗≫ ((s ⊗ s') ◁ X ≫ ev ▷ (b ⊗ (s ⊗ s'))) ⊗≫
          b ◁ ev ⊗≫ 𝟙 b := by
        rw [← hcap]; monoidal
    _ = 𝟙 _ ⊗≫ b ◁ (s ⊗ s') ◁ η ⊗≫ (b ⊗ s) ◁ Pivotal.monodromy s' s ▷ s' ⊗≫
        ((β_ (s ⊗ s') b).inv ≫ ev ▷ b) ▷ (s ⊗ s') ⊗≫ X ⊗≫ b ◁ ev ⊗≫ 𝟙 b := by
        rw [whisker_exchange]; monoidal
    _ = _ := by
        rw [hback, hK]
        simp only [claspArcs, X, braiding_inv_tensorUnit_left]
        monoidal

variable (s s') in
/-- **The straightened leg is a pure braid** of the band and further ones, whose twists of the
band come from those of the first band of the pair. -/
theorem exists_straightLeg_pairBands (M : List C) :
    ∃ (R : List C) (φ : ↥(PureBraidGroup (M.length + 2)) →* ↥(PureBraidGroup (R.length + 1)))
      (u₀ : ↥(PureBraidGroup (R.length + 1))) (pre : prodList M ⟶ prodList R)
      (post : prodList R ⟶ prodList M),
      (∀ x, PureBraid.IsTwistAt 0 x → PureBraid.IsTwistAt 0 (φ x)) ∧
      ∀ y Q, (β_ (prodList M) Q).inv ≫ straightLeg η ev (pairBands M y) Q ≫
          (β_ (prodList M) Q).hom =
        Q ◁ pre ≫ braidMap (Q :: R) rfl (u₀ * φ y) ≫ Q ◁ post := by
  let m := M.length + 2
  obtain ⟨u, hu, hword⟩ := exists_appendWord (n := 5) M (w := hookWord) (C := C) (by decide)
  let u₀ : ↥(PureBraidGroup (m + 1 + 1 + 1)) := ⟨_, mem_pureBraidGroup_braidWordOf (w := u)
    (by rwa [show m + 1 + 1 + 1 = 5 + M.length by omega])⟩
  let g := carryBraid (m + 1 + 1 + 1) (blockWord true 2 3)
  let sh : ↥(PureBraidGroup m) →* ↥(PureBraidGroup (m + 1 + 1 + 1)) :=
    (PureBraid.shiftHomPure (m + 1 + 1)).comp
      ((PureBraid.shiftHomPure (m + 1)).comp (PureBraid.shiftHomPure m))
  let φ : ↥(PureBraidGroup m) →* ↥(PureBraidGroup (m + 1 + 1 + 1)) :=
    (MulAut.conjNormal (H := PureBraidGroup (m + 1 + 1 + 1)) g⁻¹).toMonoidHom.comp sh
  have hg : BraidGroup.toPerm (m + 1 + 1 + 1) g ⟨0, by omega⟩ = ⟨3, by omega⟩ := by
    refine toPerm_carryBraid ?_
    have hr : List.range (m + 1 + 1 + 1) = List.range 2 ++ ((List.range 3).map (2 + ·) ++
        ((List.range M.length).map (3 + ·)).map (2 + ·)) := by
      rw [show m + 1 + 1 + 1 = 2 + (3 + M.length) by omega, List.range_add, List.range_add,
        List.map_append]
    show (permuteBy (blockWord true 2 3) (List.range (m + 1 + 1 + 1)))[3]? = some 0
    rw [hr, show permuteBy (blockWord true 2 3) _ = _ from permuteBy_blockWord true (List.range 2)
        ((List.range 3).map (2 + ·)) ((((List.range M.length).map (3 + ·))).map (2 + ·))]
    rfl
  refine ⟨s :: s' :: s :: s' :: M, φ, u₀,
    (λ_ (prodList M)).inv ≫ (η ≫ (ρ_ (s ⊗ s')).inv ≫ (s ⊗ s') ◁ η) ▷ prodList M ⊗≫
      𝟙 (s ⊗ (s' ⊗ (s ⊗ (s' ⊗ prodList M)))),
    𝟙 (s ⊗ (s' ⊗ (s ⊗ (s' ⊗ prodList M)))) ⊗≫ ev ▷ ((s ⊗ s') ⊗ prodList M) ⊗≫
      ev ▷ prodList M ≫ (λ_ _).hom, fun x hx => ?_, fun y Q => ?_⟩
  · have h := (((hx.shift).shift).shift)
    have h' := PureBraid.IsTwistAt.conj (p := (⟨3, by omega⟩ : Fin (m + 1 + 1 + 1))) h g⁻¹
    rw [← hg, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h'
    exact h'
  · -- the braid on the bands with those of the arcs
    let T : C := s' ⊗ (s ⊗ (s' ⊗ 𝟙_ C))
    obtain ⟨ρy, hρy⟩ : ∃ ρy : Q ⊗ (s ⊗ prodList M) ⟶ Q ⊗ (s ⊗ prodList M),
        ρy = braidMap (Q :: s :: M) rfl y := ⟨_, rfl⟩
    obtain ⟨ρφ, hρφ⟩ : ∃ ρφ : Q ⊗ (s ⊗ (s' ⊗ (s ⊗ (s' ⊗ prodList M)))) ⟶
        Q ⊗ (s ⊗ (s' ⊗ (s ⊗ (s' ⊗ prodList M)))),
        ρφ = braidMap (Q :: s :: s' :: s :: s' :: M) rfl (φ y) := ⟨_, rfl⟩
    have hsh : braidMap (s' :: s :: s' :: Q :: s :: M) rfl (sh y) = s' ◁ s ◁ s' ◁ ρy := by
      subst hρy
      show braidMap _ _ (PureBraid.shiftHomPure (m + 1 + 1)
        (PureBraid.shiftHomPure (m + 1) (PureBraid.shiftHomPure m y))) = _
      rw [braidMap_shift s' (L := s :: s' :: Q :: s :: M) (N := m + 1 + 1) rfl
          (p := PureBraid.shiftHomPure (m + 1) (PureBraid.shiftHomPure m y))
          (PureBraid.coe_shiftHomPure _),
        braidMap_shift s (L := s' :: Q :: s :: M) (N := m + 1) rfl
          (p := PureBraid.shiftHomPure m y) (PureBraid.coe_shiftHomPure _),
        braidMap_shift s' (L := Q :: s :: M) (N := m) rfl (p := y) (PureBraid.coe_shiftHomPure _)]
      rfl
    have hφ : ρφ = 𝟙 _ ⊗≫ (Q ⊗ s) ◁ (β_ (prodList M) T).inv ⊗≫ ρy ▷ T ⊗≫
        (Q ⊗ s) ◁ (β_ (prodList M) T).hom ⊗≫ 𝟙 _ := by
      have hc := comp_braidMap_carry (L := Q :: s :: s' :: s :: s' :: M)
        (M := s' :: s :: s' :: Q :: s :: M) (N := m + 1 + 1 + 1) rfl rfl
        (crossTo_blockWord true [Q, s] [s', s, s'] M) (sh y)
      rw [hsh] at hc
      obtain ⟨k, hk⟩ : ∃ k : Q ⊗ (s ⊗ (s' ⊗ (s ⊗ (s' ⊗ prodList M)))) ⟶
          s' ⊗ (s ⊗ (s' ⊗ (Q ⊗ (s ⊗ prodList M)))),
          k = 𝟙 _ ⊗≫ (β_ (Q ⊗ (s ⊗ 𝟙_ C)) T).hom ▷ prodList M ⊗≫ 𝟙 _ := ⟨_, rfl⟩
      have hkey : k ≫ s' ◁ s ◁ s' ◁ ρy = ρφ ≫ k := by
        have hκ : k = ((appendIso [Q, s] ([s', s, s'] ++ M)).inv ≫
            prodList [Q, s] ◁ (appendIso [s', s, s'] M).inv ≫ (α_ _ _ _).inv ≫
            crossPair true (prodList [Q, s]) (prodList [s', s, s']) ▷ prodList M ≫
            (α_ _ _ _).hom ≫ prodList [s', s, s'] ◁ (appendIso [Q, s] M).hom ≫
            (appendIso [s', s, s'] ([Q, s] ++ M)).hom) := by
          rw [hk]
          show _ = (Q ◁ (s ◁ (λ_ _).inv ≫ (α_ s (𝟙_ C) _).inv) ≫ (α_ Q _ _).inv) ≫
            (Q ⊗ (s ⊗ 𝟙_ C)) ◁ (s' ◁ (s ◁ (s' ◁ (λ_ (prodList M)).inv ≫ (α_ s' _ _).inv) ≫
              (α_ s _ _).inv) ≫ (α_ s' _ _).inv) ≫ (α_ _ _ _).inv ≫
            (β_ (Q ⊗ (s ⊗ 𝟙_ C)) T).hom ▷ prodList M ≫ (α_ _ _ _).hom ≫
            T ◁ ((α_ Q _ _).hom ≫ Q ◁ ((α_ s (𝟙_ C) _).hom ≫ s ◁ (λ_ _).hom)) ≫
            ((α_ s' _ _).hom ≫ s' ◁ ((α_ s _ _).hom ≫ s ◁ ((α_ s' (𝟙_ C) _).hom ≫
              s' ◁ (λ_ _).hom)))
          simp only [T]
          monoidal
        subst hρφ
        rw [hκ]
        exact hc
      have hnat : ρy ▷ T ≫ (β_ (Q ⊗ (s ⊗ prodList M)) T).hom =
          (β_ (Q ⊗ (s ⊗ prodList M)) T).hom ≫ T ◁ ρy :=
        BraidedCategory.braiding_naturality_left ρy T
      have hiso : ρy ▷ T = (β_ (Q ⊗ (s ⊗ prodList M)) T).hom ≫ T ◁ ρy ≫
          (β_ (Q ⊗ (s ⊗ prodList M)) T).inv := by
        rw [← reassoc_of% hnat, Iso.hom_inv_id, Category.comp_id]
      have hinv : k ≫ (𝟙 _ ⊗≫ (β_ (Q ⊗ (s ⊗ 𝟙_ C)) T).inv ▷ prodList M ⊗≫ 𝟙 _) = 𝟙 _ := by
        rw [hk]
        calc _ = 𝟙 _ ⊗≫ ((β_ (Q ⊗ (s ⊗ 𝟙_ C)) T).hom ≫ (β_ (Q ⊗ (s ⊗ 𝟙_ C)) T).inv) ▷ prodList M ⊗≫ 𝟙 _ := by
              monoidal
          _ = _ := by rw [Iso.hom_inv_id]; monoidal
      calc ρφ = (ρφ ≫ k) ≫ (𝟙 _ ⊗≫ (β_ (Q ⊗ (s ⊗ 𝟙_ C)) T).inv ▷ prodList M ⊗≫ 𝟙 _) := by
            rw [Category.assoc, hinv, Category.comp_id]
        _ = 𝟙 _ ⊗≫ (Q ⊗ s) ◁ ((β_ (prodList M) T).inv ≫ (β_ (prodList M) T).hom) ⊗≫
              (β_ (Q ⊗ (s ⊗ 𝟙_ C)) T).hom ▷ prodList M ⊗≫ T ◁ ρy ⊗≫ (β_ (Q ⊗ (s ⊗ 𝟙_ C)) T).inv ▷ prodList M ⊗≫
              (Q ⊗ s) ◁ ((β_ (prodList M) T).inv ≫ (β_ (prodList M) T).hom) ⊗≫ 𝟙 _ := by
            rw [← hkey, hk, Iso.inv_hom_id]; simp only [T]; monoidal
        _ = _ := by
            rw [hiso]
            simp only [BraidedCategory.braiding_tensor_left_hom,
              BraidedCategory.braiding_tensor_left_inv, braiding_tensorUnit_left,
              braiding_inv_tensorUnit_left]
            monoidal
    have hu₀ : braidMap (Q :: s :: s' :: s :: s' :: M) rfl u₀ =
        (appendIso [Q, s, s', s, s'] M).inv ≫ hookBraid Q ▷ prodList M ≫
          (appendIso [Q, s, s', s, s'] M).hom := by
      refine (bandsHom_mk (Q :: s :: s' :: s :: s' :: M) rfl _ _).trans
        ((wordMap_eq ?_).trans (hword [Q, s, s', s, s'] rfl))
      rw [crossTo_positions_braidWordOf (n := m + 1 + 1 + 1) u _ rfl,
        crossTo_eq_wordMap (permuteBy_eq_self hu (by simp; omega))]
      rfl
    let P := prodList M
    let L₀ : C := s ⊗ (s' ⊗ 𝟙_ C)
    have hcup : ∀ {L : C} (j : 𝟙_ C ⟶ L),
        P ◁ j ≫ (β_ P L).hom = (ρ_ P).hom ≫ (λ_ P).inv ≫ j ▷ P := fun j => by
      rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
      simp
    have hback' : ∀ {L : C} (j : 𝟙_ C ⟶ L),
        j ▷ P ≫ (β_ P L).inv = (λ_ P).hom ≫ (ρ_ P).inv ≫ P ◁ j := fun j => by
      rw [BraidedCategory.braiding_inv_naturality_left, braiding_inv_tensorUnit_right]
      simp
    have hfront : (β_ P Q).inv ≫ P ◁ ((ρ_ Q).inv ≫ Q ◁ η) ⊗≫ (β_ P (Q ⊗ s)).hom ▷ s' =
        Q ◁ ((λ_ P).inv ≫ η ▷ P) ⊗≫ (Q ⊗ s) ◁ (β_ P s').inv ⊗≫ 𝟙 (((Q ⊗ s) ⊗ P) ⊗ s') := by
      calc _ = 𝟙 _ ⊗≫ (β_ P Q).inv ▷ 𝟙_ C ⊗≫
            ((P ⊗ Q) ◁ η ≫ (β_ P Q).hom ▷ (s ⊗ s')) ⊗≫ Q ◁ (β_ P s).hom ▷ s' ⊗≫ 𝟙 _ := by
            simp only [BraidedCategory.braiding_tensor_right_hom]; monoidal
        _ = 𝟙 _ ⊗≫ ((β_ P Q).inv ≫ (β_ P Q).hom) ▷ 𝟙_ C ⊗≫
            Q ◁ (P ◁ η ⊗≫ (β_ P s).hom ▷ s' ⊗≫ s ◁ (β_ P s').hom) ⊗≫
              (Q ⊗ s) ◁ (β_ P s').inv ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]
            symm
            calc _ = 𝟙 _ ⊗≫ (β_ P Q).inv ▷ 𝟙_ C ⊗≫ (β_ P Q).hom ▷ 𝟙_ C ⊗≫
                  (Q ⊗ P) ◁ η ⊗≫ Q ◁ (β_ P s).hom ▷ s' ⊗≫
                    (Q ⊗ s) ◁ ((β_ P s').hom ≫ (β_ P s').inv) ⊗≫ 𝟙 _ := by monoidal
              _ = _ := by rw [Iso.hom_inv_id]; monoidal
        _ = 𝟙 _ ⊗≫ Q ◁ (P ◁ η ≫ (β_ P (s ⊗ s')).hom) ⊗≫
              (Q ⊗ s) ◁ (β_ P s').inv ⊗≫ 𝟙 _ := by
            rw [Iso.inv_hom_id, BraidedCategory.braiding_tensor_right_hom]; monoidal
        _ = _ := by rw [hcup]; monoidal
    have hend : ∀ K : Q ⊗ (s ⊗ s') ⟶ Q, (β_ P (Q ⊗ s)).inv ▷ s' ⊗≫ P ◁ K ≫ (β_ P Q).hom =
        𝟙 _ ⊗≫ (Q ⊗ s) ◁ (β_ P s').hom ⊗≫ K ▷ P := fun K => by
      calc _ = 𝟙 _ ⊗≫ (β_ P (Q ⊗ s)).inv ▷ s' ⊗≫
            (P ◁ ((α_ Q s s').hom ≫ K) ≫ (β_ P Q).hom) := by monoidal
        _ = 𝟙 _ ⊗≫ ((β_ P (Q ⊗ s)).inv ≫ (β_ P (Q ⊗ s)).hom) ▷ s' ⊗≫
            (Q ⊗ s) ◁ (β_ P s').hom ⊗≫ K ▷ P := by
            rw [BraidedCategory.braiding_naturality_right,
              BraidedCategory.braiding_tensor_right_hom P (Q ⊗ s) s']
            monoidal
        _ = _ := by rw [Iso.inv_hom_id]; monoidal
    have hG : pairBands M y Q s = (β_ P (Q ⊗ s)).hom ≫ (α_ Q s P).hom ≫ ρy ≫
        (α_ Q s P).inv ≫ (β_ P (Q ⊗ s)).inv := by
      rw [hρy]; rfl
    let K : Q ⊗ (s ⊗ s') ⟶ Q := Q ◁ ((ρ_ (s ⊗ s')).inv ≫ (s ⊗ s') ◁ η) ⊗≫
      hookBraid (s := s) (s' := s') Q ⊗≫ Q ◁ (ev ▷ (s ⊗ s') ≫ (λ_ _).hom ≫ ev) ⊗≫ 𝟙 Q
    let j : 𝟙_ C ⟶ L₀ := η ≫ s ◁ (ρ_ s').inv
    rw [braidMap_mul, hu₀, ← hρφ, hφ, straightLeg, claspArcs_crossHook, hG]
    show (β_ P Q).inv ≫ (P ◁ ((ρ_ Q).inv ≫ Q ◁ η) ⊗≫
      ((β_ P (Q ⊗ s)).hom ≫ (α_ Q s P).hom ≫ ρy ≫ (α_ Q s P).inv ≫
        (β_ P (Q ⊗ s)).inv) ▷ s' ⊗≫ P ◁ K) ≫ (β_ P Q).hom = _
    calc _ = ((β_ P Q).inv ≫ P ◁ ((ρ_ Q).inv ≫ Q ◁ η) ⊗≫ (β_ P (Q ⊗ s)).hom ▷ s') ⊗≫
          ρy ▷ s' ⊗≫ ((β_ P (Q ⊗ s)).inv ▷ s' ⊗≫ P ◁ K ≫ (β_ P Q).hom) := by monoidal
      _ = 𝟙 _ ⊗≫ Q ◁ η ▷ P ⊗≫ (Q ⊗ s) ◁ (β_ P s').inv ⊗≫
          (ρy ▷ s' ▷ 𝟙_ C ≫ ((Q ⊗ (s ⊗ P)) ⊗ s') ◁ j) ⊗≫
          (Q ⊗ s) ◁ (β_ P s').hom ▷ L₀ ⊗≫ (Q ⊗ s ⊗ s') ◁ (β_ P L₀).hom ⊗≫
          hookBraid (s := s) (s' := s') Q ▷ P ⊗≫
          Q ◁ ((ev ▷ (s ⊗ s') ≫ (λ_ _).hom ≫ ev) ▷ P) ⊗≫ 𝟙 _ := by
        rw [hfront, hend]
        symm
        calc _ = 𝟙 _ ⊗≫ Q ◁ η ▷ P ⊗≫ (Q ⊗ s) ◁ (β_ P s').inv ⊗≫ ρy ▷ s' ⊗≫
              (((Q ⊗ s) ⊗ (P ⊗ s')) ◁ j ≫ ((Q ⊗ s) ◁ (β_ P s').hom) ▷ L₀) ⊗≫
              (Q ⊗ s ⊗ s') ◁ (β_ P L₀).hom ⊗≫ hookBraid (s := s) (s' := s') Q ▷ P ⊗≫
              Q ◁ ((ev ▷ (s ⊗ s') ≫ (λ_ _).hom ≫ ev) ▷ P) ⊗≫ 𝟙 _ := by monoidal
          _ = 𝟙 _ ⊗≫ Q ◁ η ▷ P ⊗≫ (Q ⊗ s) ◁ (β_ P s').inv ⊗≫ ρy ▷ s' ⊗≫
              (Q ⊗ s) ◁ (β_ P s').hom ⊗≫ (Q ⊗ s ⊗ s') ◁ (P ◁ j ≫ (β_ P L₀).hom) ⊗≫
              hookBraid (s := s) (s' := s') Q ▷ P ⊗≫
              Q ◁ ((ev ▷ (s ⊗ s') ≫ (λ_ _).hom ≫ ev) ▷ P) ⊗≫ 𝟙 _ := by
              rw [whisker_exchange]; monoidal
          _ = _ := by rw [hcup]; simp only [K, j]; monoidal
      _ = 𝟙 _ ⊗≫ Q ◁ η ▷ P ⊗≫ (Q ⊗ s ⊗ s') ◁ (j ▷ P ≫ (β_ P L₀).inv) ⊗≫
          (Q ⊗ s) ◁ (β_ P s').inv ▷ L₀ ⊗≫ ρy ▷ s' ▷ L₀ ⊗≫
          (Q ⊗ s) ◁ (β_ P s').hom ▷ L₀ ⊗≫ (Q ⊗ s ⊗ s') ◁ (β_ P L₀).hom ⊗≫
          hookBraid (s := s) (s' := s') Q ▷ P ⊗≫
          Q ◁ ((ev ▷ (s ⊗ s') ≫ (λ_ _).hom ≫ ev) ▷ P) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, hback']
        symm
        calc _ = 𝟙 _ ⊗≫ Q ◁ η ▷ P ⊗≫
              (((Q ⊗ s) ⊗ (s' ⊗ P)) ◁ j ≫ ((Q ⊗ s) ◁ (β_ P s').inv) ▷ L₀) ⊗≫ ρy ▷ s' ▷ L₀ ⊗≫
              (Q ⊗ s) ◁ (β_ P s').hom ▷ L₀ ⊗≫ (Q ⊗ s ⊗ s') ◁ (β_ P L₀).hom ⊗≫
              hookBraid (s := s) (s' := s') Q ▷ P ⊗≫
              Q ◁ ((ev ▷ (s ⊗ s') ≫ (λ_ _).hom ≫ ev) ▷ P) ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by rw [whisker_exchange]; monoidal
      _ = _ := by
        simp only [T, j, BraidedCategory.braiding_tensor_right_hom P s' L₀,
          BraidedCategory.braiding_tensor_right_inv P s' L₀, P, L₀]
        dsimp only [appendIso, Iso.trans, whiskerLeftIso]
        monoidal

end FiniteTypeFoundations.LinkedRings

end
