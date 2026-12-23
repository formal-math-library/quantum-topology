/-
Leaves whose strands carry nothing are deleted.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.DeletedPlat
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.MovesSound
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.SlotRows
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.BandWords

/-!
# Leaves whose strands carry nothing

A plat with a braid in its slots which is straight on the last strands is the plat without those
leaves, whose braid forgets their legs.

## Main results

* `FiniteTypeFoundations.PureBraid.exists_dropLast`: the last strands forgotten.
* `FiniteTypeFoundations.LinkedRings.braidMap_append_units`: pure braids on bands the last of which
  are empty.
* `FiniteTypeFoundations.LinkedRings.slotEq_plug_inclLE`: the last leaves deleted.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations

/-- **The last strands forgotten**, as a retraction of the stabilisation. -/
theorem PureBraid.exists_dropLast {N M : ℕ} (h : N ≤ M) :
    ∃ r : ↥(PureBraidGroup M) →* ↥(PureBraidGroup N), ∀ a b : Fin M,
      r (pureA a b) = if hh : a.val < N ∧ b.val < N then pureA ⟨a, hh.1⟩ ⟨b, hh.2⟩ else 1 := by
  obtain ⟨f, hf⟩ := PureBraid.exists_forget (Finset.univ.filter fun a : Fin M => N ≤ a.val)
  obtain ⟨r, hr⟩ := PureBraidGroup.exists_leftInverse_inclLE h
  refine ⟨r.comp f, fun a b => ?_⟩
  rw [MonoidHom.comp_apply, hf a b (pureA a b) rfl]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hh : a.val < N ∧ b.val < N
  · rw [dif_pos hh, if_neg (by omega)]
    have e : PureBraidGroup.inclLE h (pureA ⟨a, hh.1⟩ ⟨b, hh.2⟩) = pureA a b :=
      PureBraidGroup.inclLE_mk_A h _ _
    rw [← e]
    exact DFunLike.congr_fun hr _
  · rw [dif_neg hh, if_pos (by omega), map_one]

namespace LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Pure braids on equal lists of bands. -/
theorem braidMap_eqToHom {N : ℕ} {M M' : List C} (e : M = M') (h : M.length = N)
    (h' : M'.length = N) (x : ↥(PureBraidGroup N)) :
    braidMap M h x =
      eqToHom (congrArg prodList e) ≫ braidMap M' h' x ≫ eqToHom (congrArg prodList e.symm) := by
  subst e
  simp

/-- **On bands the last of which are empty** a pure braid acts as the braid without those
strands. -/
theorem braidMap_append_units {K N p : ℕ} (hKN : K ≤ N) (L : List C) (hL : L.length = K)
    (hN : (L ++ List.replicate p (𝟙_ C)).length = N)
    {r : ↥(PureBraidGroup N) →* ↥(PureBraidGroup K)}
    (hr : ∀ a b : Fin N, r (pureA a b) =
      if hh : a.val < K ∧ b.val < K then pureA ⟨a, hh.1⟩ ⟨b, hh.2⟩ else 1)
    (x : ↥(PureBraidGroup N)) :
    braidMap (L ++ List.replicate p (𝟙_ C)) hN x =
      (appendIso L _).inv ≫ braidMap L hL (r x) ▷ prodList (List.replicate p (𝟙_ C)) ≫
        (appendIso L _).hom := by
  rw [← braidMap_inclLE hKN L _ hL hN]
  refine braidMap_units_forget hL hN (r := (PureBraidGroup.inclLE hKN).comp r) (fun a b z hz => ?_)
    x
  obtain rfl : z = pureA a b := Subtype.ext hz
  rw [MonoidHom.comp_apply, hr]
  split_ifs with hh hk hk
  · omega
  · exact PureBraidGroup.inclLE_mk_A hKN ⟨a, hh.1⟩ ⟨b, hh.2⟩
  · exact map_one _
  · omega

variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)

omit [BraidedCategory C] in
/-- The caps of two rows. -/
theorem capsList_rowsIso : ∀ (m n N : ℕ) (h : m + n = N) (κ : Fin N → (s ⊗ s' ⟶ 𝟙_ C)),
    ((rowsIso s s' m n).hom ≫ eqToHom (congrArg (arcsObj s s') h)) ≫ capsList κ =
      (capsList (fun i => κ (Fin.cast h (Fin.castAdd n i))) ⊗ₘ
        capsList (fun i => κ (Fin.cast h (Fin.natAdd m i)))) ≫ (λ_ (𝟙_ C)).hom
  | 0, n, N, h, κ => by
    obtain rfl : n = N := by omega
    rw [rowsIso_zero s s' h]
    show _ = (𝟙 (𝟙_ C) ⊗ₘ _) ≫ _
    rw [show (fun i => κ (Fin.cast h (Fin.natAdd 0 i))) = κ from
      funext fun i => congrArg κ (Fin.ext (by simp)), id_tensorHom]
    exact (leftUnitor_naturality _).symm
  | m + 1, n, 0, h, _ => absurd h (by omega)
  | m + 1, n, N + 1, h, κ => by
    have h0 : m + n = N := by omega
    rw [rowsIso_succ s s' h0 h]
    have ih := capsList_rowsIso m n N h0 fun i => κ i.succ
    have e1 : (fun i => κ (Fin.cast h0 (Fin.castAdd n i)).succ) =
        fun i => κ (Fin.cast h (Fin.castAdd n i.succ)) :=
      funext fun i => congrArg κ (Fin.ext (by simp))
    have e2 : (fun i => κ (Fin.cast h0 (Fin.natAdd m i)).succ) =
        fun i => κ (Fin.cast h (Fin.natAdd (m + 1) i)) :=
      funext fun i => congrArg κ (Fin.ext (by simp; omega))
    have e0 : Fin.cast h (Fin.castAdd n (0 : Fin (m + 1))) = 0 := Fin.ext rfl
    rw [e1, e2] at ih
    obtain ⟨J, hJ⟩ : ∃ J, J = (rowsIso s s' m n).hom ≫
      eqToHom (congrArg (arcsObj s s') h0) := ⟨_, rfl⟩
    rw [← hJ] at ih ⊢
    show _ ≫ (κ 0 ⊗ₘ capsList fun i => κ i.succ) ≫ (λ_ (𝟙_ C)).hom =
      (((κ (Fin.cast h (Fin.castAdd n 0))) ⊗ₘ _) ≫ (λ_ (𝟙_ C)).hom ⊗ₘ _) ≫ _
    rw [e0]
    calc _ = (α_ _ _ _).hom ≫ (κ 0 ⊗ₘ (J ≫ capsList fun i => κ i.succ)) ≫ (λ_ (𝟙_ C)).hom := by
          rw [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
      _ = _ := by rw [ih]; monoidal

variable {Z T : C} (L : List C) {ℓ : ℕ} (hℓ : L.length = ℓ) (ι : Z ⟶ prodList L)
variable (τ : prodList L ⟶ T) (θ : ℤ → ∀ a : C, a ⟶ a)

variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

/-- A plat over two rows of leaves is the plat of the second row over the first. -/
theorem rows_leafPlat {n p N : ℕ} (hN : (L ++ legsList s s' (n + p)).length = N)
    (hN' : ((L ++ legsList s s' n) ++ legsList s s' p).length = N) (x : ↥(PureBraidGroup N))
    (κ : Fin (n + p) → (s ⊗ s' ⟶ 𝟙_ C)) :
    (α_ Z (arcsObj s s' n) (arcsObj s s' p)).hom ≫ Z ◁ (rowsIso s s' n p).hom ≫
        leafPlat hN ι x τ κ =
      leafPlat hN' ((ι ⊗ₘ (legsIso s s' n).inv) ≫ (appendIso L (legsList s s' n)).hom) x
        ((appendIso L (legsList s s' n)).inv ≫
          (τ ⊗ₘ ((legsIso s s' n).hom ≫ capsList fun i => κ (Fin.castAdd p i))) ≫ (ρ_ T).hom)
        (fun i => κ (Fin.natAdd n i)) := by
  have e : (L ++ legsList s s' n) ++ legsList s s' p = L ++ legsList s s' (n + p) := by
    rw [List.append_assoc, legsList_add]
  have hc := capsList_rowsIso n p (n + p) rfl κ
  simp only [Fin.cast_refl, id_eq, eqToHom_refl, Category.comp_id] at hc
  have hA := appendIso_assoc L (legsList s s' n) (legsList s s' p)
  let E := eqToHom (congrArg prodList (legsList_add s s' n p).symm)
  have hlegs : (legsIso s s' (n + p)).hom = eqToHom (congrArg prodList (legsList_add s s' n p)) ≫
      (appendIso _ _).inv ≫ ((legsIso s s' n).hom ⊗ₘ (legsIso s s' p).hom) ≫
        (rowsIso s s' n p).hom := by
    simp [rowsIso]
  have hrows : (rowsIso s s' n p).hom ≫ (legsIso s s' (n + p)).inv =
      ((legsIso s s' n).inv ⊗ₘ (legsIso s s' p).inv) ≫ (appendIso _ _).hom ≫ E := by
    simp [rowsIso, E]
  have hE : prodList L ◁ E ≫ (appendIso L (legsList s s' (n + p))).hom =
      (appendIso L _).hom ≫
        eqToHom (congrArg (fun M => prodList (L ++ M)) (legsList_add s s' n p).symm) := by
    have g : ∀ {M M' : List C} (q : M = M'), prodList L ◁ eqToHom (congrArg prodList q) ≫
        (appendIso L M').hom =
          (appendIso L M).hom ≫ eqToHom (congrArg (fun M => prodList (L ++ M)) q) := by
      rintro M M' rfl
      simp
    exact g (legsList_add s s' n p).symm
  -- the two beginnings
  have hι : (α_ Z (arcsObj s s' n) (arcsObj s s' p)).hom ≫ Z ◁ (rowsIso s s' n p).hom ≫
      (ι ⊗ₘ (legsIso s s' (n + p)).inv) ≫ (appendIso L (legsList s s' (n + p))).hom =
        (((ι ⊗ₘ (legsIso s s' n).inv) ≫ (appendIso L (legsList s s' n)).hom) ⊗ₘ
          (legsIso s s' p).inv) ≫ (appendIso _ _).hom ≫ eqToHom (congrArg prodList e) := by
    calc _ = (α_ Z _ _).hom ≫ (ι ⊗ₘ ((rowsIso s s' n p).hom ≫ (legsIso s s' (n + p)).inv)) ≫
          (appendIso L (legsList s s' (n + p))).hom := by
            rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
      _ = ((ι ⊗ₘ (legsIso s s' n).inv) ⊗ₘ (legsIso s s' p).inv) ≫ (α_ _ _ _).hom ≫
          prodList L ◁ (appendIso (legsList s s' n) (legsList s s' p)).hom ≫
          (prodList L ◁ E ≫ (appendIso L (legsList s s' (n + p))).hom) := by
        rw [hrows]; monoidal
      _ = _ := by
        rw [hE, ← reassoc_of% hA, eqToHom_trans, ← tensorHom_id,
          tensorHom_comp_tensorHom_assoc, Category.comp_id]
  -- the two ends
  have hτ : eqToHom (congrArg prodList e) ≫ (appendIso L (legsList s s' (n + p))).inv ≫
      (τ ⊗ₘ ((legsIso s s' (n + p)).hom ≫ capsList κ)) ≫ (ρ_ T).hom =
        (appendIso _ _).inv ≫ (((appendIso L (legsList s s' n)).inv ≫
          (τ ⊗ₘ ((legsIso s s' n).hom ≫ capsList fun i => κ (Fin.castAdd p i))) ≫ (ρ_ T).hom) ⊗ₘ
            ((legsIso s s' p).hom ≫ capsList fun i => κ (Fin.natAdd n i))) ≫ (ρ_ T).hom := by
    rw [← cancel_epi ((appendIso (L ++ legsList s s' n) (legsList s s' p)).hom),
      ← cancel_epi ((appendIso L (legsList s s' n)).hom ▷ prodList (legsList s s' p))]
    rw [Iso.hom_inv_id_assoc]
    have hE' : eqToHom (congrArg prodList e) =
        eqToHom (congrArg prodList (List.append_assoc L _ _)) ≫
          eqToHom (congrArg (fun M => prodList (L ++ M)) (legsList_add s s' n p).symm) := by simp
    rw [hE', Category.assoc, reassoc_of% hA, ← reassoc_of% hE, Iso.hom_inv_id_assoc]
    have hcap : (appendIso (legsList s s' n) (legsList s s' p)).hom ≫ E ≫
        (legsIso s s' (n + p)).hom ≫ capsList κ =
          (((legsIso s s' n).hom ≫ capsList fun i => κ (Fin.castAdd p i)) ⊗ₘ
            ((legsIso s s' p).hom ≫ capsList fun i => κ (Fin.natAdd n i))) ≫ (λ_ (𝟙_ C)).hom := by
      rw [hlegs]
      simp only [E, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        Iso.hom_inv_id_assoc, hc, MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    rw [← id_tensorHom, ← id_tensorHom]
    simp only [MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp]
    rw [hcap, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_assoc,
      Category.id_comp]
    generalize (legsIso s s' n).hom ≫ (capsList fun i => κ (Fin.castAdd p i)) = a
    generalize (legsIso s s' p).hom ≫ (capsList fun i => κ (Fin.natAdd n i)) = b
    simp only [MonoidalCategory.tensorHom_def]
    monoidal
  simp only [leafPlat, braidMap_eqToHom e hN' hN x, Category.assoc]
  rw [reassoc_of% hι, ← hτ]
  simp

include hpair in
/-- **The last leaves are deleted**: a plat with a braid straight on their strands in its slots is
the plat without them, its braid without their legs. -/
theorem slotEq_plug_inclLE (hθfam : ∀ e X, IsEventFamily Ψ fun a => X ◁ θ e a)
    (hθ₁ : ∀ e, θ e (𝟙_ C) = 𝟙 _) {n m : ℕ} (h : n ≤ m) (c : ↥(PureBraidGroup n))
    (x : ↥(PureBraidGroup (ℓ + 2 * m))) (t : Fin m → ℤ)
    {r : ↥(PureBraidGroup (ℓ + 2 * m)) →* ↥(PureBraidGroup (ℓ + 2 * n))}
    (hr : ∀ a b : Fin (ℓ + 2 * m), r (pureA a b) =
      if hh : a.val < ℓ + 2 * n ∧ b.val < ℓ + 2 * n then pureA ⟨a, hh.1⟩ ⟨b, hh.2⟩ else 1) :
    SlotEq Ψ (plug η ev (PureBraidGroup.inclLE h c) (framedPlat ev L hℓ ι τ θ x t))
      (plug η ev c (framedPlat ev L hℓ ι τ θ (r x) fun i => t (Fin.castLE h i))) := by
  obtain ⟨p, rfl⟩ : ∃ p, m = n + p := ⟨m - n, by omega⟩
  have hbeside : PureBraidGroup.inclLE h c = besideBraid c (1 : ↥(PureBraidGroup p)) := by
    refine Subtype.ext ?_
    rw [Braid.BraidGroup.coe_inclLE]
    show _ = BraidGroup.shiftHom 0 _ c.1 * BraidGroup.shiftHom n _ 1
    rw [map_one, mul_one]
  have hN' : ((L ++ legsList s s' n) ++ legsList s s' p).length = ℓ + 2 * (n + p) := by
    simp [length_legsList, hℓ]; omega
  let ι' := (ι ⊗ₘ (legsIso s s' n).inv) ≫ (appendIso L (legsList s s' n)).hom
  let τ' := (appendIso L (legsList s s' n)).inv ≫ (τ ⊗ₘ ((legsIso s s' n).hom ≫
    capsList fun i => θ (t (Fin.castAdd p i)) s ▷ s' ≫ ev)) ≫ (ρ_ T).hom
  -- the row of the straight strands
  have hplug : plug η ev (PureBraidGroup.inclLE h c) (framedPlat ev L hℓ ι τ θ x t) =
      plug η ev c (plug η ev 1 (leafPlat hN' ι' x τ' fun i =>
        θ (t (Fin.natAdd n i)) s ▷ s' ≫ ev)) := by
    rw [hbeside]
    simp only [plug, framedPlat, clasped_besideBraid, ι', τ']
    rw [← rows_leafPlat (L := L) (ι := ι) (τ := τ)
      (show (L ++ legsList s s' (n + p)).length = ℓ + 2 * (n + p) by simp [length_legsList, hℓ])
      hN' x fun i => θ (t i) s ▷ s' ≫ ev]
    have key : ∀ {A B R : C} (a : 𝟙_ C ⟶ A) (b : 𝟙_ C ⟶ B) (J : A ⊗ B ⟶ R) (G : Z ⊗ R ⟶ T),
        (ρ_ Z).inv ≫ Z ◁ ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b) ≫ J) ≫ G =
          (ρ_ Z).inv ≫ Z ◁ a ≫ (ρ_ (Z ⊗ A)).inv ≫ (Z ⊗ A) ◁ b ≫
            (α_ Z A B).hom ≫ Z ◁ J ≫ G := by
      intro A B R a b J G
      simp only [MonoidalCategory.tensorHom_def]
      monoidal
    exact key _ _ _ _
  have hdel := plug_one_leafPlat η ev hpair hN' ι' x τ' (fun i => θ (t (Fin.natAdd n i)))
    (fun i X => hθfam _ X) fun i => hθ₁ _
  rw [hplug]
  refine ((hdel.comp_left _).comp_left _).trans (.of_eq ?_)
  -- the empty legs
  have hK : (L ++ legsList s s' n).length = ℓ + 2 * n := by simp [length_legsList, hℓ]
  have eU := legsList_unit (C := C) p
  have hNU : ((L ++ legsList s s' n) ++ List.replicate (2 * p) (𝟙_ C)).length =
      ℓ + 2 * (n + p) := by
    simp [length_legsList, hℓ]; omega
  have hbraid : braidMap ((L ++ legsList s s' n) ++ legsList (𝟙_ C) (𝟙_ C) p)
      (by simpa [length_legsList] using hN') x =
        (appendIso _ _).inv ≫ braidMap (L ++ legsList s s' n) hK (r x) ▷ _ ≫
          (appendIso _ _).hom := by
    rw [braidMap_eqToHom (congrArg _ eU) _ hNU,
      braidMap_append_units (by omega) (L ++ legsList s s' n) hK hNU hr x]
    have g : ∀ {U U' : List C} (q : U' = U) (f : prodList (L ++ legsList s s' n) ⟶
        prodList (L ++ legsList s s' n)),
        eqToHom (congrArg prodList (congrArg (L ++ legsList s s' n ++ ·) q)) ≫
          ((appendIso (L ++ legsList s s' n) U).inv ≫ f ▷ prodList U ≫
            (appendIso (L ++ legsList s s' n) U).hom) ≫
          eqToHom (congrArg prodList (congrArg (L ++ legsList s s' n ++ ·) q.symm)) =
        (appendIso _ U').inv ≫ f ▷ prodList U' ≫ (appendIso _ U').hom := by
      rintro U U' rfl f
      simp
    exact g eU _
  have hempty := emptyArcs_capsMany (C := C) p
  have key : ∀ {E : C} (j : 𝟙_ C ⟶ E) (d : E ⟶ 𝟙_ C) (_ : j ≫ d = 𝟙 _) {P : C}
      (f : P ⟶ P) (a : Z ⊗ arcsObj s s' n ⟶ P) (b : P ⟶ T),
      a ≫ (ρ_ P).inv ≫ P ◁ j ≫ f ▷ E ≫ P ◁ d ≫ (ρ_ P).hom ≫ b = a ≫ f ≫ b := by
    intro E j d hjd P f a b
    rw [whisker_exchange_assoc f, ← MonoidalCategory.whiskerLeft_comp_assoc, hjd]
    simp
  simp only [plug, framedPlat, leafPlat, hbraid, Category.assoc, Iso.hom_inv_id_assoc]
  congr 2
  rw [key _ _ (by simp [hempty])]
  simp [ι', τ', show ∀ i, Fin.castLE h i = Fin.castAdd p i from fun i => rfl]

end LinkedRings

end FiniteTypeFoundations

end
