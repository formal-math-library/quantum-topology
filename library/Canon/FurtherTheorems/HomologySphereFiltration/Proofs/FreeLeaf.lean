/-
A free leaf of a frame leaves its plat by itself.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.DeletedLeaves
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.PairFactor
import Canon.FurtherTheorems.HomologySphereFiltration.Proofs.LeafSweep

/-!
# A free leaf factors out

When the second leaf of a frame is free, the clasps of the frame avoid its two legs, and so pass
its cap.  The plat of the frame is then the cap of this leaf, beside the others, followed by a
morphism without it.

## Main definitions

* `FurtherTheorems.HomologySphereFiltration.arcCap`: a neighbouring pair of bands closed.

## Main results

* `FurtherTheorems.HomologySphereFiltration.exists_braidMap_arcCap`: twists beside the pair pass it.
* `FurtherTheorems.HomologySphereFiltration.exists_frameLegs_free`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Braid
open FiniteTypeFoundations FiniteTypeFoundations.LinkedRings FiniteTypeFoundations.PureBraid
open FiniteTypeFoundations.CylinderLie

universe v u

noncomputable section

namespace FurtherTheorems.HomologySphereFiltration

section Caps

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (a b : C)

/-- A neighbouring pair of bands closed by a morphism. -/
def arcCap (A B : List C) (k : a ⊗ b ⟶ 𝟙_ C) :
    prodList (A ++ ([a, b] ++ B)) ⟶ prodList (A ++ B) :=
  (appendIso A _).inv ≫
    prodList A ◁ (show a ⊗ (b ⊗ prodList B) ⟶ prodList B from
      (α_ a b _).inv ≫ k ▷ prodList B ≫ (λ_ (prodList B)).hom) ≫
    (appendIso A B).hom

/-- A pair closed and forgotten. -/
theorem outOfBlock_intoBlock_eq (A B : List C) (k : a ⊗ b ⟶ 𝟙_ C) :
    outOfBlock A [a, b] B (a ◁ (ρ_ b).hom ≫ k) ≫ intoBlock A [] B (𝟙 (𝟙_ C)) =
      arcCap a b A B k := by
  have h : ∀ {X L M P S O T : C} (i : S ⟶ X ⊗ L) (j : X ⊗ M ≅ P) (o : X ⊗ O ⟶ T)
      (f : L ⟶ M) (g : M ⟶ O),
      (i ≫ X ◁ f ≫ j.hom) ≫ j.inv ≫ X ◁ g ≫ o = i ≫ X ◁ (f ≫ g) ≫ o := by
    intros
    simp
  refine (h _ _ _ _ _).trans ?_
  refine congrArg (fun m => (appendIso A _).inv ≫ prodList A ◁ m ≫ (appendIso A B).hom) ?_
  show (((a ◁ ((b ◁ (λ_ _).inv) ≫ (α_ b (𝟙_ C) _).inv)) ≫ (α_ a _ _).inv) ≫
      (a ◁ (ρ_ b).hom ≫ k) ▷ prodList B) ≫ (𝟙 (𝟙_ C) ▷ _ ≫ (λ_ _).hom) = _
  simp only [id_whiskerRight]
  monoidal

variable [BraidedCategory C]

/-- **The twists beside a pair pass its cap.** -/
theorem exists_braidMap_arcCap {A B : List C} {N : ℕ} (hP : (A ++ ([a, b] ++ B)).length = N)
    (k : a ⊗ b ⟶ 𝟙_ C) {x : ↥(PureBraidGroup N)} (hx : x ∈ Subgroup.closure {z | ∃ p q : Fin N,
      (p.val < A.length ∨ A.length + 2 ≤ p.val) ∧ (q.val < A.length ∨ A.length + 2 ≤ q.val) ∧
        z = pureA p q}) :
    ∃ z : prodList (A ++ B) ⟶ prodList (A ++ B),
      braidMap _ hP x ≫ arcCap a b A B k = arcCap a b A B k ≫ z := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 + 1 := ⟨N - 2, by simp at hP; omega⟩
  have hn : (A ++ B).length = n := by simp at hP ⊢; omega
  let P : ↥(PureBraidGroup (n + 1 + 1)) → Prop := fun x =>
    (∃ z, braidMap _ hP x ≫ arcCap a b A B k = arcCap a b A B k ≫ z) ∧
      ∃ z, braidMap _ hP x⁻¹ ≫ arcCap a b A B k = arcCap a b A B k ≫ z
  suffices h : P x from h.1
  refine Subgroup.closure_induction (p := fun x _ => P x) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨p, q, hp, hq, rfl⟩
    let f : Fin n → Fin (n + 1 + 1) := fun x =>
      ⟨if x.val < A.length then x.val else x.val + 2, by split_ifs <;> omega⟩
    have hlift : ∀ p : Fin (n + 1 + 1), p.val < A.length ∨ A.length + 2 ≤ p.val →
        ∃ p₀ : Fin n, f p₀ = p := fun p h =>
      ⟨⟨if p.val < A.length then p.val else p.val - 2, by
        simp at hn; split_ifs <;> omega⟩, Fin.ext (by simp only [f]; split_ifs <;> omega)⟩
    obtain ⟨p, rfl⟩ := hlift p hp
    obtain ⟨q, rfl⟩ := hlift q hq
    have key : braidMap _ hP (pureA (f p) (f q)) ≫ arcCap a b A B k =
        arcCap a b A B k ≫ braidMap (A ++ B) hn (pureA p q) := by
      rw [← outOfBlock_intoBlock_eq]
      exact braidMap_pureA_capPair a b _ hP hn (f := f) (fun x => rfl) p q
    exact ⟨⟨_, key⟩, ⟨_, braidMap_comm_inv hP hn key⟩⟩
  · exact ⟨⟨𝟙 _, by simp [braidMap_one]⟩, ⟨𝟙 _, by simp [braidMap_one]⟩⟩
  · rintro x y - - ⟨⟨z, hz⟩, ⟨z', hz'⟩⟩ ⟨⟨w, hw⟩, ⟨w', hw'⟩⟩
    refine ⟨⟨w ≫ z, ?_⟩, ⟨z' ≫ w', ?_⟩⟩
    · rw [braidMap_mul, Category.assoc, hz, reassoc_of% hw]
    · rw [mul_inv_rev, braidMap_mul, Category.assoc, hw', reassoc_of% hz']
  · rintro x - ⟨h, h'⟩
    exact ⟨h', by rwa [inv_inv]⟩

end Caps

variable {g r : ℕ}

/-- The clasps of a frame avoid the legs of a free leaf. -/
theorem frameBraid_free {m : ℕ} {col : Fin m → LeafSite g m} (hcol : IsFramePlaces col)
    {i : Fin m} {t : ℤ} (h : col i = .free t) :
    frameBraid col ∈ Subgroup.closure {z : ↥(PureBraidGroup (2 * (g + m + g))) | ∃ p q,
        (p.val < 2 * (g + i) ∨ 2 * (g + i) + 2 ≤ p.val) ∧
          (q.val < 2 * (g + i) ∨ 2 * (g + i) + 2 ≤ q.val) ∧ z = pureA p q} := by
  set S := Subgroup.closure {z : ↥(PureBraidGroup (2 * (g + m + g))) | ∃ p q,
    (p.val < 2 * (g + i) ∨ 2 * (g + i) + 2 ≤ p.val) ∧
      (q.val < 2 * (g + i) ∨ 2 * (g + i) + 2 ≤ q.val) ∧ z = pureA p q}
  let avoid : ℕ → Prop := fun x => x < 2 * (g + i) ∨ 2 * (g + i) + 2 ≤ x
  have hi₀ : ∀ b σ, col i ≠ .pair b σ := fun b σ e => by rw [h] at e; cases e
  have hne : ∀ a b σ, col a = .pair b σ → a ≠ i ∧ b ≠ i := fun a b σ hab =>
    ⟨fun e => hi₀ b σ (e ▸ hab), fun e => hi₀ a σ (e ▸ (hcol _ _ _ hab).2)⟩
  have hleg : ∀ (a : Fin m) σ, a ≠ i → avoid (leafLeg g a σ) := fun a σ ha => by
    have := σ.toNat_le
    have : (a : ℕ) ≠ i := fun e => ha (Fin.ext e)
    simp only [avoid, leafLeg]
    omega
  refine Subgroup.list_prod_mem _ fun z hz => ?_
  obtain ⟨pq, hpq, rfl⟩ := List.mem_map.1 hz
  have hpq' : avoid pq.1 ∧ avoid pq.2 := by
    have hi := i.isLt
    simp only [framePairs, List.mem_reverse, List.mem_append, List.mem_flatMap, List.mem_finRange,
      true_and, List.mem_singleton] at hpq
    rcases hpq with ⟨a, hpq⟩ | ⟨j, ⟨a, hpq⟩ | rfl | ⟨a, hpq⟩⟩
    · cases hx : col a <;> simp only [hx, pairStrands, List.not_mem_nil] at hpq
      rename_i b σ
      split_ifs at hpq
      · obtain rfl := List.mem_singleton.1 hpq
        have hb : (b : ℕ) ≠ i := fun e => (hne a b σ hx).2 (Fin.ext e)
        exact ⟨hleg a σ (hne a b σ hx).1, by simp only [avoid]; omega⟩
      · simp at hpq
    · cases hx : col a <;> simp only [hx, bottomStrands, List.not_mem_nil] at hpq
      split_ifs at hpq
      · obtain rfl := List.mem_singleton.1 hpq
        exact ⟨Or.inl (by simp only; omega), hleg a _ fun e => by
          rw [e, h] at hx; cases hx⟩
      · simp at hpq
    · exact ⟨Or.inl (by simp only; omega), Or.inr (by simp only; omega)⟩
    · cases hx : col a <;> simp only [hx, topStrands, List.not_mem_nil] at hpq
      split_ifs at hpq
      · obtain rfl := List.mem_singleton.1 hpq
        exact ⟨hleg a _ (fun e => by rw [e, h] at hx; cases hx), Or.inr (by simp only; omega)⟩
      · simp at hpq
  by_cases hr : pq.1 < 2 * (g + m + g) ∧ pq.2 < 2 * (g + m + g)
  · rw [claspBraid, dif_pos hr]
    exact inv_mem (show pureA (⟨pq.1, hr.1⟩ : Fin _) ⟨pq.2, hr.2⟩ ∈ S from
      Subgroup.subset_closure ⟨⟨_, hr.1⟩, ⟨_, hr.2⟩, hpq'.1, hpq'.2, rfl⟩)
  · rw [claspBraid, dif_neg hr]
    exact one_mem _

/-- **A free leaf leaves the plat of its frame through its cap.** -/
theorem exists_frameLegs_free {col : Fin (r + 2) → LeafSite g (r + 2)} (hcol : IsFramePlaces col)
    {t : ℤ} (h : col 1 = .free t) :
    ∃ (κ : pt true ⊗ pt false ⟶ 𝟙_ RibbonCat)
      (W₀ : ofList (pairSigns g) ⊗ ((pt true ⊗ pt false) ⊗ arcsObj (pt true) (pt false) r) ⟶
        ofList (pairSigns g)),
      leafPlat (length_frameBands g (r + 2)) (frameEnds g) (frameLegsBraid col) (frameTops g)
          (frameCap col) =
        ofList (pairSigns g) ◁ ((pt true ⊗ pt false) ◁ dropOne r κ) ≫ W₀ := by
  let s : RibbonCat := pt true
  let s' : RibbonCat := pt false
  let R : RibbonCat := arcsObj s s' r
  let b : RibbonCat := ofList (pairSigns g)
  -- the pair closed, among the leaves and in the middle
  let K : (s ⊗ s' ⟶ 𝟙_ RibbonCat) → (arcsObj s s' (r + 2) ⟶ arcsObj s s' (r + 1)) := fun k =>
    (s ⊗ s') ◁ (k ▷ R ≫ (λ_ R).hom)
  let A : List RibbonCat := (pairSigns (g + 1)).map pt
  let B : List RibbonCat := (pairSigns (r + g)).map pt
  have hlist : ((pairSigns (g + (r + 2) + g)).map pt : List RibbonCat) =
      A ++ ([s, s'] ++ B) := by
    simp only [A, B, s, s', show g + (r + 2) + g = g + 1 + (1 + (r + g)) by omega,
      pairSigns_add, List.map_append]
    rfl
  have hlist' : ((pairSigns (g + (r + 1) + g)).map pt : List RibbonCat) = A ++ B := by
    simp only [A, B, ← List.map_append, ← pairSigns_add,
      show g + (r + 1) + g = g + 1 + (r + g) by omega]
  have hmid : ∀ k : s ⊗ s' ⟶ 𝟙_ RibbonCat,
      eqToHom (by rw [prodList_frameOrder, arcsObj_eq_ofList]) ≫ b ◁ (K k ▷ b) ≫
          eqToHom (by rw [prodList_frameOrder, arcsObj_eq_ofList]) =
        eqToHom (congrArg prodList hlist) ≫ arcCap s s' A B k ≫
          eqToHom (congrArg prodList hlist'.symm) := fun k => by
    have eA : prodList A = b ⊗ (s ⊗ s') := by
      simp only [A, prodList_map_pt, pairSigns_add]
      rfl
    have eB : prodList B = R ⊗ b := by
      simp only [B, R, s, s', prodList_map_pt, pairSigns_add, arcsObj_eq_ofList]
      rfl
    have hmv : ∀ {t t' c S X Y : RibbonCat} (k : t ⊗ t' ⟶ 𝟙_ RibbonCat)
        (hX : X = c ⊗ (t ⊗ t')) (hY : Y = S ⊗ c),
        X ◁ ((α_ t t' Y).inv ≫ k ▷ Y ≫ (λ_ Y).hom) =
          eqToHom (by subst hX hY; simp only [associator_eq]) ≫
            c ◁ (((t ⊗ t') ◁ (k ▷ S ≫ (λ_ S).hom)) ▷ c) ≫
            eqToHom (by subst hX hY; simp only [associator_eq]) := by
      intro t t' c S X Y k hX hY
      subst hX hY
      simp [associator_hom_eq, associator_inv_eq, tensor_whiskerLeft, whiskerRight_tensor,
        whisker_assoc]
    have hend : ∀ {a₀ a₁ a₂ P Q c₂ c₁ c₀ : RibbonCat} (M : P ⟶ Q) (e₀ : a₀ = P) (f₀ : Q = c₀)
        (e : a₀ = a₁) (e' : a₁ = a₂) (e'' : a₂ = P) (f'' : Q = c₂) (f' : c₂ = c₁) (f : c₁ = c₀),
        eqToHom e₀ ≫ M ≫ eqToHom f₀ = eqToHom e ≫ eqToHom e' ≫
          ((eqToHom e'' ≫ M ≫ eqToHom f'') ≫ eqToHom f') ≫ eqToHom f := by
      intros
      subst_vars
      simp
    rw [arcCap]
    erw [hmv k eA eB]
    simp only [appendIso_hom, appendIso_inv, Category.assoc]
    exact hend _ _ _ _ _ _ _ _ _
  have hlen : (A ++ ([s, s'] ++ B)).length = 2 * (g + (r + 2) + g) := by
    rw [← hlist, List.length_map, length_pairSigns]
  have hAlen : A.length = 2 * (g + ((1 : Fin (r + 2)) : ℕ)) := by
    simp [A, length_pairSigns]
  have hy := frameBraid_free hcol h
  rw [← hAlen] at hy
  let κ₀ := frameCap col 1
  obtain ⟨z, hz⟩ := exists_braidMap_arcCap s s' hlen κ₀ hy
  let z' : prodList ((pairSigns (g + (r + 1) + g)).map pt) ⟶
      prodList ((pairSigns (g + (r + 1) + g)).map pt) :=
    eqToHom (congrArg prodList hlist') ≫ z ≫ eqToHom (congrArg prodList hlist'.symm)
  -- the braid of the frame passes the cap
  have hBM : braidMap ((pairSigns (g + (r + 2) + g)).map pt) (by simp [length_pairSigns])
        (frameBraid col) ≫ eqToHom (by rw [prodList_frameOrder, arcsObj_eq_ofList]) ≫
          b ◁ (K κ₀ ▷ b) ≫ eqToHom (by rw [prodList_frameOrder, arcsObj_eq_ofList]) =
      (eqToHom (by rw [prodList_frameOrder, arcsObj_eq_ofList]) ≫ b ◁ (K κ₀ ▷ b) ≫
          eqToHom (by rw [prodList_frameOrder, arcsObj_eq_ofList])) ≫ z' := by
    rw [hmid, braidMap_eqToHom hlist _ hlen]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, z']
    rw [reassoc_of% hz]
  -- the leaves and the carried cups
  let κ' : Fin (r + 1) → (s ⊗ s' ⟶ 𝟙_ RibbonCat) :=
    Fin.cons (frameCap col 0) fun i => frameCap col i.succ.succ
  have hcaps : capsList (frameCap col) = K κ₀ ≫ capsList κ' := by
    show (frameCap col 0 ⊗ₘ ((frameCap col 1 ⊗ₘ
        capsList fun i => frameCap col i.succ.succ) ≫ (λ_ _).hom)) ≫ (λ_ _).hom =
      (s ⊗ s') ◁ (κ₀ ▷ R ≫ (λ_ R).hom) ≫
        (frameCap col 0 ⊗ₘ capsList fun i => frameCap col i.succ.succ) ≫ (λ_ _).hom
    have hmv : ∀ {P X : RibbonCat} (f₀ f₁ : P ⟶ 𝟙_ RibbonCat) (w : X ⟶ 𝟙_ RibbonCat),
        (f₀ ⊗ₘ ((f₁ ⊗ₘ w) ≫ (λ_ _).hom)) ≫ (λ_ _).hom =
          P ◁ (f₁ ▷ X ≫ (λ_ X).hom) ≫ (f₀ ⊗ₘ w) ≫ (λ_ _).hom := fun {P X} f₀ f₁ w => by
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc,
        ← leftUnitor_naturality, MonoidalCategory.tensorHom_def f₁ w, Category.assoc]
    exact hmv _ _ _
  have hcarry : ∀ m : ℕ, (appendIso (frameBands g) (legsList s s' m)).inv ≫
      prodList (frameBands g) ◁ (legsIso s s' m).hom ≫ (arcsCarry g m).hom =
      (cupsCarryIso g m).hom := fun m => by
    simp only [arcsCarry, cupsCarryIso, Iso.trans_hom, whiskerLeftIso_hom, eqToIso.hom]
    rw [braiding_eqToHom (rfl : ofList (pairSigns g) = _) (arcsObj_eq_ofList m)]
    simp [appendIso_inv, legsIso_hom, s, s']
  refine ⟨κ₀, frameEnds g ▷ arcsObj s s' (r + 1) ≫ (arcsCarry g (r + 1)).hom ≫ z' ≫
    (arcsCarry g (r + 1)).inv ≫ (frameTops g ⊗ₘ capsList κ') ≫ (ρ_ _).hom, ?_⟩
  have hx : braidMap (frameBands g ++ legsList (pt true) (pt false) (r + 2))
      (length_frameBands g (r + 2)) (frameLegsBraid col) =
      (cupsCarryIso g (r + 2)).hom ≫ braidMap ((pairSigns (g + (r + 2) + g)).map pt)
        (by simp [length_pairSigns]) (frameBraid col) ≫ (cupsCarryIso g (r + 2)).inv := by
    rw [reassoc_of% (braidMap_legsLastBraid (frameBraid col)), Iso.hom_inv_id, Category.comp_id]
  have hback : (arcsCarry g (r + 2)).inv ≫ prodList (frameBands g) ◁ K κ₀ =
      (eqToHom (by rw [prodList_frameOrder, arcsObj_eq_ofList]) ≫ b ◁ (K κ₀ ▷ b) ≫
        eqToHom (by rw [prodList_frameOrder, arcsObj_eq_ofList])) ≫
          (arcsCarry g (r + 1)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← arcsCarry_natural, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hpl : leafPlat (length_frameBands g (r + 2)) (frameEnds g) (frameLegsBraid col)
        (frameTops g) (frameCap col) =
      frameEnds g ▷ arcsObj s s' (r + 2) ≫ (arcsCarry g (r + 2)).hom ≫
        braidMap ((pairSigns (g + (r + 2) + g)).map pt) (by simp [length_pairSigns])
          (frameBraid col) ≫
        (arcsCarry g (r + 2)).inv ≫ (frameTops g ⊗ₘ capsList (frameCap col)) ≫ (ρ_ _).hom := by
    have hinv : (cupsCarryIso g (r + 2)).inv = (arcsCarry g (r + 2)).inv ≫
        prodList (frameBands g) ◁ (legsIso s s' (r + 2)).inv ≫
          (appendIso (frameBands g) (legsList s s' (r + 2))).hom := by
      rw [← cancel_epi (cupsCarryIso g (r + 2)).hom, Iso.hom_inv_id, ← hcarry]
      simp
    rw [leafPlat, hx, hinv, ← hcarry]
    simp [MonoidalCategory.tensorHom_def, s, s']
    rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id]
    simp
  rw [hpl, hcaps]
  have hsplit : (frameTops g ⊗ₘ K κ₀ ≫ capsList κ') =
      prodList (frameBands g) ◁ K κ₀ ≫ (frameTops g ⊗ₘ capsList κ') := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [hsplit]
  simp only [Category.assoc]
  rw [reassoc_of% hback]
  simp only [Category.assoc] at hBM ⊢
  rw [reassoc_of% hBM, ← reassoc_of% (arcsCarry_natural (g := g) (K κ₀)),
    ← reassoc_of% (whisker_exchange (frameEnds g) (K κ₀))]
  rfl

end FurtherTheorems.HomologySphereFiltration

end
