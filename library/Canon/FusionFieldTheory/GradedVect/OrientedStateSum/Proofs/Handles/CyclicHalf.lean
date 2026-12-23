/-
A cell into a circle which all cells of the circle take to multiples of itself.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.FoldSlab
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.NullHoms
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SelectedAdjoint
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SlabPairs
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereCut

/-!
# A scalar half

Let a side out of the regular bimodule category have only scalar transformations of itself and
let a cell into a circle after it be taken to a multiple of itself by every transformation of the
circle.  Through the right adjoint of the side every cell there is the image of this one, so there
is a line of them and the cell is invertible.  A side back with only scalar transformations and
composite the identity is then right adjoint to the first, so the cell and any non-zero cell out
of the circle make a sphere whose vector is not zero.

## Main results

* `FusionFieldTheory.Handles.isIso_of_scalar_action`: **a scalar half is invertible.**
* `FusionFieldTheory.Handles.comp_whiskerLeft_ne_zero_of_scalar_action`: **its sphere.**
* `FusionFieldTheory.Handles.not_isNullHom_pasting`: **in a bicategory so read**, when cells
  that span those of the circle move the first half by cells of its side alone;
  `not_isNullHom_pasting_of_isIso`: when the first half is invertible.
-/

open CategoryTheory Bicategory Limits Module TensorCat TensorCat.FinBimodCat
open TensorCat.FinTensorCat (vect)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

variable {k : Type} [Field k] {Q : FinBimodCat k (vect k) (vect k)}
  {p : regular (vect k) ⟶ Q}

section Adjoint

variable {t : Q ⟶ regular (vect k)} (a : Bicategory.Adjunction p t)

/-- The mates of cells into a right adjoint are natural. -/
theorem homEquiv₁_symm_comp {g : regular (vect k) ⟶ regular (vect k)}
    {b b' : Q ⟶ regular (vect k)} (u : t ≫ g ⟶ b) (v : b ⟶ b') :
    a.homEquiv₁.symm (u ≫ v) = a.homEquiv₁.symm u ≫ p ◁ v := by
  simp only [Bicategory.Adjunction.homEquiv₁_symm_apply, whiskerLeft_comp, Category.assoc]

/-- The mates of cells into a right adjoint are linear. -/
theorem homEquiv₁_symm_smul {g : regular (vect k) ⟶ regular (vect k)}
    {b : Q ⟶ regular (vect k)} (c : k) (u : t ≫ g ⟶ b) :
    a.homEquiv₁.symm (c • u) = c • a.homEquiv₁.symm u := by
  have h : p ◁ (c • u) = c • p ◁ u := (Bicategory.precomp _ p).map_smul (f := u) c
  simp only [Bicategory.Adjunction.homEquiv₁_symm_apply, h, Linear.comp_smul]

include a in
/-- The cells into the composite of a side with only scalar transformations and its right adjoint
are the multiples of the unit. -/
theorem exists_eq_smul_unit (hend : ∀ u : p ⟶ p, ∃ c : k, u = c • 𝟙 p)
    (x : 𝟙 (regular (vect k)) ⟶ p ≫ t) : ∃ c : k, x = c • a.homEquiv₂ (λ_ p).hom := by
  obtain ⟨c, hc⟩ := hend ((λ_ p).inv ≫ a.homEquiv₂.symm x)
  have h : a.homEquiv₂.symm x = c • (λ_ p).hom := by
    rw [← cancel_epi (λ_ p).inv, hc, Linear.comp_smul, Iso.inv_hom_id]
  refine ⟨c, a.homEquiv₂.symm.injective ?_⟩
  rw [h]
  have hs : ∀ u : (𝟙 (regular (vect k))) ≫ p ⟶ p, a.homEquiv₂ (c • u) = c • a.homEquiv₂ u :=
    fun u => by
      have hw : (c • u) ▷ t = c • u ▷ t :=
        (Bicategory.postcomp (regular (vect k)) t).map_smul (f := u) c
      simp only [Bicategory.Adjunction.homEquiv₂_apply, hw, Linear.comp_smul]
  exact (a.homEquiv₂.symm_apply_eq.2 (hs _).symm).symm

include a in
/-- So has its right adjoint. -/
theorem exists_eq_smul_id_rightAdjoint (hend : ∀ u : p ⟶ p, ∃ c : k, u = c • 𝟙 p)
    (u : t ⟶ t) : ∃ c : k, u = c • 𝟙 t := by
  obtain ⟨c, hc⟩ := exists_eq_smul_unit a hend (a.homEquiv₁.symm ((ρ_ t).hom ≫ u))
  obtain ⟨c₀, hc₀⟩ := exists_eq_smul_unit a hend (a.homEquiv₁.symm (ρ_ t).hom)
  by_cases h₀ : c₀ = 0
  · refine ⟨0, (cancel_epi (ρ_ t).hom).1 (a.homEquiv₁.symm.injective ?_)⟩
    rw [zero_smul, Limits.comp_zero, homEquiv₁_symm_comp, hc₀, h₀, zero_smul, zero_comp]
    exact ((homEquiv₁_symm_smul a (0 : k) (0 : t ≫ 𝟙 _ ⟶ t)).trans (zero_smul k _)).symm.trans
      (by rw [zero_smul])
  · refine ⟨c / c₀, (cancel_epi (ρ_ t).hom).1 (a.homEquiv₁.symm.injective ?_)⟩
    rw [hc, Linear.comp_smul, Category.comp_id, homEquiv₁_symm_smul, hc₀, smul_smul,
      div_mul_cancel₀ c h₀]

end Adjoint

variable [PerfectField k] [IsSemisimple Q.carrier]

/-- **A scalar half is invertible.** -/
theorem isIso_of_scalar_action (hend : ∀ u : p ⟶ p, ∃ c : k, u = c • 𝟙 p)
    {b : Q ⟶ regular (vect k)} {δ : 𝟙 (regular (vect k)) ⟶ p ≫ b} (hδ : δ ≠ 0)
    (hact : ∀ φ : b ⟶ b, ∃ c : k, δ ≫ p ◁ φ = c • δ) : IsIso δ := by
  have : IsSemisimple (regular (vect k)).carrier :=
    (FinTensorCat.isSeparable_vect (k := k)).2.1.toIsSemisimple
  obtain ⟨t, ⟨a⟩⟩ := FinBimodCat.exists_rightAdjoint_of_isSemisimple p
  let d : t ≫ 𝟙 (regular (vect k)) ⟶ b := a.homEquiv₁ δ
  have hd : a.homEquiv₁.symm d = δ := a.homEquiv₁.symm_apply_apply δ
  obtain ⟨g, hg⟩ := Dualizable.exists_bimodule_regular FinTensorCat.isSeparable_vect
    FinTensorCat.isSeparable_vect d
  obtain ⟨c, hc⟩ := exists_eq_smul_id_rightAdjoint a hend ((ρ_ t).inv ≫ d ≫ g ≫ (ρ_ t).hom)
  have hdg : d ≫ g = c • 𝟙 _ := by
    rw [← cancel_mono (ρ_ t).hom, ← cancel_epi (ρ_ t).inv, Category.assoc, hc, Linear.smul_comp,
      Category.id_comp, Linear.comp_smul, Iso.inv_hom_id]
  have hd₀ : d ≠ 0 := fun h => hδ (by
    rw [← hd, h, ← zero_smul k (0 : t ≫ 𝟙 (regular (vect k)) ⟶ b), homEquiv₁_symm_smul,
      zero_smul])
  have hc₁ : c = 1 := smul_left_injective k hd₀ (show c • d = (1 : k) • d by
    rw [one_smul]; nth_rw 2 [← hg]; rw [← Category.assoc, hdg, Linear.smul_comp, Category.id_comp])
  have hline : ∀ x : 𝟙 (regular (vect k)) ⟶ p ≫ b, ∃ c : k, x = c • δ := fun x => by
    obtain ⟨e, he⟩ := hact (g ≫ a.homEquiv₁ x)
    refine ⟨e, ?_⟩
    rw [← he, ← hd, ← homEquiv₁_symm_comp, ← Category.assoc, hdg, hc₁, one_smul,
      Category.id_comp, Equiv.symm_apply_apply]
  have hrank : finrank k (t ⟶ b) = 1 := by
    refine finrank_eq_one ((ρ_ t).inv ≫ d) (fun h => hd₀ ?_) fun y => ?_
    · rw [← cancel_epi (ρ_ t).inv, h, Limits.comp_zero]
    · obtain ⟨e, he⟩ := hline (a.homEquiv₁.symm ((ρ_ t).hom ≫ y))
      refine ⟨e, ?_⟩
      rw [← hd, ← homEquiv₁_symm_smul, a.homEquiv₁.symm.apply_eq_iff_eq] at he
      rw [← cancel_epi (ρ_ t).hom, he, Linear.comp_smul, Iso.hom_inv_id_assoc]
  let o : FinBimodCat k (vect k) (vect k) := regular (vect k)
  have := isEquivalence_evalUnit_vect (k := k) o
  let V : FGModuleCat.{0} k :=
    (p ≫ b).toFunctor.obj (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k))
  have hV : finrank k V = 1 := (finrank_hom_of_adjunction a b).symm.trans hrank
  obtain ⟨l⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (R := k) (M := V) (M' := k) (hV.trans (finrank_self k).symm)
  let i : (evalUnit o).obj (p ≫ b) ≅ (evalUnit o).obj (𝟙 o) :=
    (l.toFGModuleCatIso : V ≅ MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k))
  let j : p ≫ b ≅ 𝟙 o := (evalUnit o).preimageIso i
  obtain ⟨e, he⟩ := exists_eq_smul_id_regular (δ ≫ j.hom)
  have he₀ : e ≠ 0 := fun h => hδ (by
    rw [← cancel_mono j.hom, he, h, zero_smul, Limits.zero_comp])
  refine ⟨e⁻¹ • j.hom, ?_, ?_⟩
  · rw [Linear.comp_smul, he, smul_smul, inv_mul_cancel₀ he₀, one_smul]
  · have h₁ : δ = e • j.inv := by
      rw [← cancel_mono j.hom, he, Linear.smul_comp, Iso.inv_hom_id]
    rw [h₁, Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ he₀, Iso.hom_inv_id,
      one_smul]

/-- **The sphere of a scalar half.** If the side back has only scalar transformations and the
composite of the sides is the identity, the pasting of the half and a non-zero second one is not
zero. -/
theorem comp_whiskerLeft_ne_zero_of_scalar_action
    (hend : ∀ u : p ⟶ p, ∃ c : k, u = c • 𝟙 p) {q b : Q ⟶ regular (vect k)}
    (hend' : ∀ u : q ⟶ q, ∃ c : k, u = c • 𝟙 q)
    (hpq : Nonempty (p ≫ q ≅ 𝟙 (regular (vect k))))
    {δ : 𝟙 (regular (vect k)) ⟶ p ≫ b} (hδ : δ ≠ 0)
    (hact : ∀ φ : b ⟶ b, ∃ c : k, δ ≫ p ◁ φ = c • δ)
    {γ : b ⟶ q ≫ 𝟙 (regular (vect k))} (hγ : γ ≠ 0)
    {x : regular (vect k) ⟶ regular (vect k)} (ψ : p ≫ q ≫ 𝟙 (regular (vect k)) ≅ x) :
    δ ≫ p ◁ γ ≫ ψ.hom ≠ 0 := by
  obtain ⟨t, ⟨a⟩⟩ := FinBimodCat.exists_rightAdjoint_of_isSemisimple p
  obtain ⟨i⟩ := hpq
  have h₂ : finrank k (t ⟶ q) = 1 := (finrank_hom_of_adjunction a q).trans
    ((FGModuleCat.isoToLinearEquiv ((evalUnit (regular (vect k))).mapIso i)).finrank_eq.trans
      (Module.finrank_self k))
  have ht₀ : 𝟙 t ≠ 0 := fun h => by
    have : Subsingleton (t ⟶ q) := ⟨fun u v => by
      rw [← Category.id_comp u, ← Category.id_comp v, h, Limits.zero_comp, Limits.zero_comp]⟩
    exact one_ne_zero (h₂.symm.trans Module.finrank_zero_of_subsingleton)
  obtain ⟨adj⟩ := nonempty_adjunction_of_scalar a
    (finrank_eq_one (𝟙 t) ht₀ fun u => (exists_eq_smul_id_rightAdjoint a hend u).imp
      fun _ h => h.symm) (by rw [h₂]; exact one_ne_zero) hend'
  have := isIso_of_scalar_action hend hδ hact
  exact comp_whiskerLeft_ne_zero_of_isIso adj ⟨i⟩ δ hγ ψ

omit [IsSemisimple Q.carrier] [PerfectField k] in
/-- When cells spanning those of a circle move a half only by transformations of a side with
only scalar ones, every cell of the circle takes it to a multiple of itself. -/
theorem exists_smul_of_moved (hend : ∀ u : p ⟶ p, ∃ c : k, u = c • 𝟙 p)
    {x : regular (vect k) ⟶ regular (vect k)} {b : Q ⟶ regular (vect k)} {δ : x ⟶ p ≫ b}
    {J : Type*} [Fintype J] (A : J → (b ⟶ b))
    (hspan : ∀ φ : b ⟶ b, ∃ f : J → k, φ = ∑ g, f g • A g)
    (hmoved : ∀ g, ∃ u : p ⟶ p, δ ≫ p ◁ A g = δ ≫ u ▷ b) (φ : b ⟶ b) :
    ∃ c : k, δ ≫ p ◁ φ = c • δ := by
  have hc : ∀ g, ∃ c : k, δ ≫ p ◁ A g = c • δ := fun g => by
    obtain ⟨u, hu⟩ := hmoved g
    obtain ⟨c, rfl⟩ := hend u
    refine ⟨c, ?_⟩
    have hw : (c • 𝟙 p : p ⟶ p) ▷ b = c • 𝟙 (p ≫ b) :=
      ((Bicategory.postcomp (regular (vect k)) b).map_smul (f := 𝟙 p) c).trans
        (congrArg (c • ·) (Bicategory.id_whiskerRight p b))
    rw [hu, hw, Linear.comp_smul, Category.comp_id]
  choose c hc using hc
  obtain ⟨f, rfl⟩ := hspan φ
  refine ⟨∑ g, f g * c g, ?_⟩
  have hs : p ◁ (∑ g, f g • A g) = ∑ g, f g • p ◁ A g :=
    ((Bicategory.precomp (regular (vect k)) p).map_sum _ _).trans
      (Finset.sum_congr rfl fun g _ =>
        (Bicategory.precomp (regular (vect k)) p).map_smul (f := A g) (f g))
  rw [hs, Preadditive.comp_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun g _ => by rw [Linear.comp_smul, hc g, smul_smul]

/-- The pasting of two cells is read as the pasting of their readings. -/
theorem HomReading.map_comp_whiskerLeft {R S : Type*} [Bicategory R] [Bicategory S] {ι : Type*}
    {a : ι → R} {c : ι → S} (E : HomReading a c) {i j n : ι} {x : a i ⟶ a n} {p : a i ⟶ a j}
    {b b' : a j ⟶ a n} (δ : x ⟶ p ≫ b) (γ : b ⟶ b') :
    (E.hom i n).map (δ ≫ p ◁ γ) ≫ (E.compIso p b').inv =
      ((E.hom i n).map δ ≫ (E.compIso p b).inv) ≫ (E.hom i j).obj p ◁ (E.hom j n).map γ := by
  rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, E.compIso_natural_right p γ,
    Iso.inv_hom_id_assoc, Functor.map_comp]

/-- A cell moved on its side is read as the moved reading. -/
theorem HomReading.map_comp_whiskerRight {R S : Type*} [Bicategory R] [Bicategory S] {ι : Type*}
    {a : ι → R} {c : ι → S} (E : HomReading a c) {i j n : ι} {x : a i ⟶ a n} {p p' : a i ⟶ a j}
    {b : a j ⟶ a n} (δ : x ⟶ p ≫ b) (σ : p ⟶ p') :
    (E.hom i n).map (δ ≫ σ ▷ b) ≫ (E.compIso p' b).inv =
      ((E.hom i n).map δ ≫ (E.compIso p b).inv) ≫ (E.hom i j).map σ ▷ (E.hom j n).obj b := by
  rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, E.compIso_natural_left σ b,
    Iso.inv_hom_id_assoc, Functor.map_comp]

/-- The transpose of a pasting is the transpose of its first cell followed by the reading of the
second. -/
theorem HomReading.transpose_comp_whiskerLeft {R S : Type*} [Bicategory R] [Bicategory S]
    {ι : Type*} {a : ι → R} {c : ι → S} (E : HomReading a c) {i j n : ι} {x : a i ⟶ a n}
    {z : c i ⟶ c n} (u : (E.hom i n).obj x ≅ z) {p : a i ⟶ a j} {b b' : a j ⟶ a n}
    (δ : x ⟶ p ≫ b) (v : b ⟶ b') :
    u.inv ≫ (E.hom i n).map (δ ≫ p ◁ v) ≫ (E.compIso p b').inv =
      (u.inv ≫ (E.hom i n).map δ ≫ (E.compIso p b).inv) ≫
        (E.hom i j).obj p ◁ (E.hom j n).map v :=
  (congrArg (u.inv ≫ ·) (E.map_comp_whiskerLeft δ v)).trans (Category.assoc _ _ _).symm

section Reading

variable {S : Type*} [Bicategory S] {a : Fin 3 → S}
  (E : HomReading a ![regular (vect k), Q, regular (vect k)])

/-- **In a bicategory so read**: when every transformation of the circle takes the reading of the
first half to a multiple of itself, two halves which are not null paste to a cell which is not
null. -/
theorem not_isNullHom_pasting_of_action [(E.hom 0 2).IsEquivalence] [(E.hom 1 2).IsEquivalence]
    {c₀ c₃ : a 0 ⟶ a 2} (u₀ : (E.hom 0 2).obj c₀ ≅ 𝟙 (regular (vect k)))
    (u₃ : (E.hom 0 2).obj c₃ ≅ 𝟙 (regular (vect k)))
    {p : a 0 ⟶ a 1} {q : a 1 ⟶ a 0} {b : a 1 ⟶ a 2} {δ : c₀ ⟶ p ≫ b} {γ : b ⟶ q ≫ c₃}
    (hend : ∀ u : (E.hom 0 1).obj p ⟶ (E.hom 0 1).obj p, ∃ c : k, u = c • 𝟙 _)
    (hend' : ∀ u : (E.hom 1 0).obj q ⟶ (E.hom 1 0).obj q, ∃ c : k, u = c • 𝟙 _)
    (hpq : Nonempty ((E.hom 0 1).obj p ≫ (E.hom 1 0).obj q ≅ 𝟙 (regular (vect k))))
    (hact : let P : regular (vect k) ⟶ Q := (E.hom 0 1).obj p
      let B : Q ⟶ regular (vect k) := (E.hom 1 2).obj b
      let δ' : 𝟙 (regular (vect k)) ⟶ P ≫ B :=
        u₀.inv ≫ (E.hom 0 2).map δ ≫ (E.compIso p b).inv
      ∀ φ : B ⟶ B, ∃ c : k, δ' ≫ P ◁ φ = c • δ')
    (hδ : ¬IsNullHom δ) (hγ : ¬IsNullHom γ) : ¬IsNullHom (δ ≫ p ◁ γ) := by
  have : HasZeroObject ((![regular (vect k), Q, regular (vect k)] : Fin 3 → _) 1 ⟶
      (![regular (vect k), Q, regular (vect k)] : Fin 3 → _) 2) :=
    hasZeroObject_hom ((E.hom 1 0).obj q)
  have : HasZeroObject ((![regular (vect k), Q, regular (vect k)] : Fin 3 → _) 0 ⟶
      (![regular (vect k), Q, regular (vect k)] : Fin 3 → _) 2) := hasZeroObject_hom (𝟙 _)
  let P : regular (vect k) ⟶ Q := (E.hom 0 1).obj p
  let T : Q ⟶ regular (vect k) := (E.hom 1 0).obj q
  let B : Q ⟶ regular (vect k) := (E.hom 1 2).obj b
  let δ' : 𝟙 (regular (vect k)) ⟶ P ≫ B := u₀.inv ≫ (E.hom 0 2).map δ ≫ (E.compIso p b).inv
  let l : (E.hom 1 2).obj (q ≫ c₃) ≅ T ≫ 𝟙 (regular (vect k)) :=
    (E.compIso q c₃).symm ≪≫ Bicategory.whiskerLeftIso T u₃
  let γ' : B ⟶ T ≫ 𝟙 (regular (vect k)) := (E.hom 1 2).map γ ≫ l.hom
  have hδ' : δ' ≠ 0 := fun h => hδ ((IsNullHom.map_iff (E.hom 0 2)).1 (isNullHom_iff_eq_zero.2
    ((cancel_mono (E.compIso p b).inv).1 (((Iso.inv_comp_eq u₀).1 h).trans
      (comp_zero.trans zero_comp.symm)))))
  have hγ' : γ' ≠ 0 := fun h => hγ ((IsNullHom.map_iff (E.hom 1 2)).1 (isNullHom_iff_eq_zero.2
    ((cancel_mono l.hom).1 (h.trans zero_comp.symm))))
  intro h
  refine comp_whiskerLeft_ne_zero_of_scalar_action (Q := Q) hend hend' hpq hδ' hact hγ'
    (Iso.refl (P ≫ T ≫ 𝟙 (regular (vect k)))) ?_
  have h₀ : δ' ≫ P ◁ (E.hom 1 2).map γ = 0 :=
    (E.transpose_comp_whiskerLeft u₀ δ γ).symm.trans ((congrArg (fun v => u₀.inv ≫ v ≫ _)
      ((IsNullHom.map_iff (E.hom 0 2)).2 h).eq_zero).trans
        ((congrArg (u₀.inv ≫ ·) zero_comp).trans comp_zero))
  refine (congrArg (δ' ≫ ·) (Category.comp_id _)).trans ?_
  refine (congrArg (δ' ≫ ·) (Bicategory.whiskerLeft_comp _ _ _)).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₀).trans zero_comp)

/-- **In a bicategory so read**: when cells which span those of the circle move the first half
only by cells of its side, two halves which are not null paste to a cell which is not null. -/
theorem not_isNullHom_pasting [(E.hom 0 2).IsEquivalence] [(E.hom 1 2).IsEquivalence]
    {c₀ c₃ : a 0 ⟶ a 2} (u₀ : (E.hom 0 2).obj c₀ ≅ 𝟙 (regular (vect k)))
    (u₃ : (E.hom 0 2).obj c₃ ≅ 𝟙 (regular (vect k)))
    {p : a 0 ⟶ a 1} {q : a 1 ⟶ a 0} {b : a 1 ⟶ a 2} {δ : c₀ ⟶ p ≫ b} {γ : b ⟶ q ≫ c₃}
    (hend : ∀ u : (E.hom 0 1).obj p ⟶ (E.hom 0 1).obj p, ∃ c : k, u = c • 𝟙 _)
    (hend' : ∀ u : (E.hom 1 0).obj q ⟶ (E.hom 1 0).obj q, ∃ c : k, u = c • 𝟙 _)
    (hpq : Nonempty ((E.hom 0 1).obj p ≫ (E.hom 1 0).obj q ≅ 𝟙 (regular (vect k))))
    {J : Type*} [Fintype J] (A : J → (b ⟶ b))
    (hspan : ∀ φ : (E.hom 1 2).obj b ⟶ (E.hom 1 2).obj b,
      ∃ f : J → k, φ = ∑ g, f g • (E.hom 1 2).map (A g))
    (hmoved : ∀ g, ∃ σ : p ⟶ p, δ ≫ p ◁ A g = δ ≫ σ ▷ b)
    (hδ : ¬IsNullHom δ) (hγ : ¬IsNullHom γ) : ¬IsNullHom (δ ≫ p ◁ γ) := by
  refine not_isNullHom_pasting_of_action E u₀ u₃ hend hend' hpq
    (exists_smul_of_moved hend (fun g => (E.hom 1 2).map (A g)) hspan fun g => ?_) hδ hγ
  obtain ⟨σ, hσ⟩ := hmoved g
  refine ⟨(E.hom 0 1).map σ, (E.transpose_comp_whiskerLeft u₀ δ (A g)).symm.trans ?_⟩
  refine (congrArg (u₀.inv ≫ ·) ((congrArg (fun v => (E.hom 0 2).map v ≫ _) hσ).trans
    (E.map_comp_whiskerRight δ σ))).trans ?_
  exact (Category.assoc _ _ _).symm

/-- **In a bicategory so read**: an invertible first half which is not null and a second half
which is not null paste to a cell which is not null. -/
theorem not_isNullHom_pasting_of_isIso [(E.hom 0 2).IsEquivalence] [(E.hom 1 2).IsEquivalence]
    {c₀ c₃ : a 0 ⟶ a 2} (u₀ : (E.hom 0 2).obj c₀ ≅ 𝟙 (regular (vect k)))
    (u₃ : (E.hom 0 2).obj c₃ ≅ 𝟙 (regular (vect k)))
    {p : a 0 ⟶ a 1} {q : a 1 ⟶ a 0} {b : a 1 ⟶ a 2} (δ : c₀ ⟶ p ≫ b) [IsIso δ]
    {γ : b ⟶ q ≫ c₃}
    (hend : ∀ u : (E.hom 0 1).obj p ⟶ (E.hom 0 1).obj p, ∃ c : k, u = c • 𝟙 _)
    (hend' : ∀ u : (E.hom 1 0).obj q ⟶ (E.hom 1 0).obj q, ∃ c : k, u = c • 𝟙 _)
    (hpq : Nonempty ((E.hom 0 1).obj p ≫ (E.hom 1 0).obj q ≅ 𝟙 (regular (vect k))))
    (hδ : ¬IsNullHom δ) (hγ : ¬IsNullHom γ) : ¬IsNullHom (δ ≫ p ◁ γ) := by
  have key : ∀ {Y : regular (vect k) ⟶ regular (vect k)} (e : 𝟙 (regular (vect k)) ≅ Y)
      (ψ : Y ⟶ Y), ∃ c : k, e.hom ≫ ψ = c • e.hom := fun e ψ => by
    obtain ⟨c, hc⟩ := exists_eq_smul_id_regular (e.hom ≫ ψ ≫ e.inv)
    refine ⟨c, (cancel_mono e.inv).1 ?_⟩
    rw [Category.assoc, hc, Linear.smul_comp, Iso.hom_inv_id]
  exact not_isNullHom_pasting_of_action E u₀ u₃ hend hend' hpq (fun φ => key
    (u₀.symm ≪≫ (E.hom 0 2).mapIso (asIso δ) ≪≫ (E.compIso p b).symm)
    ((E.hom 0 1).obj p ◁ φ)) hδ hγ

end Reading

end FusionFieldTheory.Handles
