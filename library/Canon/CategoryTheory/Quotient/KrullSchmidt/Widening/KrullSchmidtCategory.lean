import Canon.CategoryTheory.Quotient.KrullSchmidt
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Module.Equiv.Basic


namespace KrullSchmidtWidening

open CategoryTheory CategoryTheory.Limits

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

theorem hasKrullSchmidtDecomposition_matInt :
    HasKrullSchmidtDecomposition (Mat_ (SingleObj ℤ)) := by
  let P : Mat_ (SingleObj ℤ) := ⟨PUnit, fun _ => SingleObj.star ℤ⟩
  let E : ∀ X : Mat_ (SingleObj ℤ), (P ⟶ X) ≃+ (X.ι → ℤ) := fun X =>
    { toFun := fun f i => f PUnit.unit i
      invFun := fun v _ i => v i
      left_inv := fun f => by
        funext u i
        rfl
      right_inv := fun v => rfl
      map_add' := fun f g => rfl }
  have hr : ∀ X : Mat_ (SingleObj ℤ), Module.finrank ℤ (P ⟶ X) = Fintype.card X.ι := by
    intro X
    rw [(E X).toIntLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card]
  have h1 : ∀ {X Y : Mat_ (SingleObj ℤ)}, (X ≅ Y) → Fintype.card X.ι = Fintype.card Y.ι := by
    intro X Y e
    rw [← hr X, ← hr Y]
    let a : (P ⟶ X) ≃+ (P ⟶ Y) :=
      { toFun := fun f => f ≫ e.hom
        invFun := fun g => g ≫ e.inv
        left_inv := fun f => by simp
        right_inv := fun g => by simp
        map_add' := fun f g => Preadditive.add_comp _ _ _ _ _ _ }
    exact a.toIntLinearEquiv.finrank_eq
  have h2 : ∀ X Y : Mat_ (SingleObj ℤ), Fintype.card X.ι = Fintype.card Y.ι →
      Nonempty (X ≅ Y) := by
    intro X Y h
    exact ⟨Mat_.isoBiproductEmbedding X ≪≫
      biproduct.whiskerEquiv (f := fun i => (Mat_.embedding (SingleObj ℤ)).obj (X.X i))
        (g := fun j => (Mat_.embedding (SingleObj ℤ)).obj (Y.X j))
        (Fintype.equivOfCardEq h) (fun _ => Iso.refl _) ≪≫
      (Mat_.isoBiproductEmbedding Y).symm⟩
  have h3 : ∀ {n : ℕ} (S : Fin n → Mat_ (SingleObj ℤ)),
      Fintype.card (⨁ S).ι = ∑ i, Fintype.card (S i).ι := by
    intro n S
    let a : (P ⟶ ⨁ S) ≃+ ((i : Fin n) → (P ⟶ S i)) :=
      { toFun := fun g i => g ≫ biproduct.π S i
        invFun := fun h => biproduct.lift h
        left_inv := fun g => biproduct.hom_ext _ _ fun i => by simp only [biproduct.lift_π]
        right_inv := fun h => by
          funext i
          simp only [biproduct.lift_π]
        map_add' := fun f g => by
          funext i
          exact Preadditive.add_comp _ _ _ _ _ _ }
    rw [← hr, (a.trans (AddEquiv.piCongrRight fun i => E (S i))).toIntLinearEquiv.finrank_eq,
      Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ => Module.finrank_fintype_fun_eq_card ℤ
  have h4 : ∀ Y Z : Mat_ (SingleObj ℤ),
      Fintype.card (Y ⊞ Z).ι = Fintype.card Y.ι + Fintype.card Z.ι := by
    intro Y Z
    let a : (P ⟶ Y ⊞ Z) ≃+ (P ⟶ Y) × (P ⟶ Z) :=
      { toFun := fun g => (g ≫ biprod.fst, g ≫ biprod.snd)
        invFun := fun p => biprod.lift p.1 p.2
        left_inv := fun _ => biprod.hom_ext _ _ (biprod.lift_fst _ _) (biprod.lift_snd _ _)
        right_inv := fun _ => Prod.ext (biprod.lift_fst _ _) (biprod.lift_snd _ _)
        map_add' := fun _ _ =>
          Prod.ext (Preadditive.add_comp _ _ _ _ _ _) (Preadditive.add_comp _ _ _ _ _ _) }
    rw [← hr, (a.trans ((E Y).prodCongr (E Z))).toIntLinearEquiv.finrank_eq,
      Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card]
  have h5 : ∀ X : Mat_ (SingleObj ℤ), IsZero X ↔ Fintype.card X.ι = 0 := by
    intro X
    constructor
    · intro hX
      have : Subsingleton (P ⟶ X) := ⟨fun f g => hX.eq_of_tgt f g⟩
      rw [← hr]
      exact Module.finrank_zero_of_subsingleton
    · intro hX
      have : IsEmpty X.ι := Fintype.card_eq_zero_iff.1 hX
      rw [IsZero.iff_id_eq_zero]
      exact Mat_.hom_ext _ _ fun i => isEmptyElim i
  have hP : Fintype.card P.ι = 1 := Fintype.card_punit
  have h6 : ∀ X : Mat_ (SingleObj ℤ), Fintype.card X.ι = 1 → Indecomposable X := by
    intro X hX
    refine ⟨fun h => ?_, fun Y Z e => ?_⟩
    · rw [h5] at h
      omega
    · have := (h1 e).trans (h4 Y Z)
      rw [h5, h5]
      omega
  have h7 : ∀ X : Mat_ (SingleObj ℤ), Indecomposable X → Fintype.card X.ι = 1 := by
    intro X hX
    obtain ⟨h0, hsplit⟩ := hX
    rcases hn : Fintype.card X.ι with _ | _ | k
    · exact absurd ((h5 X).2 hn) h0
    · rfl
    · exfalso
      let Z : Mat_ (SingleObj ℤ) := ⟨Fin (k + 1), fun _ => SingleObj.star ℤ⟩
      have hZ : Fintype.card Z.ι = k + 1 := Fintype.card_fin (k + 1)
      obtain ⟨e⟩ := h2 X (P ⊞ Z) (by rw [h4, hP, hZ, hn]; omega)
      rcases hsplit _ _ e with hz | hz
      · rw [h5, hP] at hz
        omega
      · rw [h5, hZ] at hz
        omega
  refine ⟨fun X => ?_, fun {m n} Y Z hY hZ => ?_⟩
  · refine ⟨Fintype.card X.ι, fun _ => P, fun _ => h6 P hP, h2 _ _ ?_⟩
    rw [h3]
    simp
  · rintro ⟨e⟩
    have hmn : m = n := by
      have := h1 e
      rw [h3, h3, Finset.sum_congr rfl fun i _ => h7 _ (hY i),
        Finset.sum_congr rfl fun j _ => h7 _ (hZ j)] at this
      simpa using this
    subst hmn
    exact ⟨Equiv.refl _, fun i => h2 _ _ ((h7 _ (hY i)).trans (h7 _ (hZ i)).symm)⟩

theorem isEmpty_abelian_matInt : IsEmpty (Abelian (Mat_ (SingleObj ℤ))) := by
  let P : Mat_ (SingleObj ℤ) := ⟨PUnit, fun _ => SingleObj.star ℤ⟩
  let t : P ⟶ P := fun _ _ => (2 : ℤ)
  have hm : Mono t := by
    refine Preadditive.mono_of_cancel_zero t fun {Q} g hg => ?_
    refine Mat_.hom_ext _ _ fun i j => ?_
    cases j
    have := congr_fun (congr_fun hg i) PUnit.unit
    simp only [Mat_.comp_apply, Finset.univ_unique, Finset.sum_singleton] at this
    have key : ∀ x : ℤ, 2 * x = 0 → x = 0 := fun x hx => by omega
    exact key (g i PUnit.unit) this
  have he : Epi t := by
    refine Preadditive.epi_of_cancel_zero t fun {Q} g hg => ?_
    refine Mat_.hom_ext _ _ fun i j => ?_
    cases i
    have := congr_fun (congr_fun hg PUnit.unit) j
    simp only [Mat_.comp_apply, Finset.univ_unique, Finset.sum_singleton] at this
    have key : ∀ x : ℤ, x * 2 = 0 → x = 0 := fun x hx => by omega
    exact key (g PUnit.unit j) this
  have hn : ¬IsIso t := by
    intro h
    have := congr_fun (congr_fun (IsIso.hom_inv_id t) PUnit.unit) PUnit.unit
    simp only [Mat_.comp_apply, Finset.univ_unique, Finset.sum_singleton,
      Mat_.id_apply_self] at this
    have key : ∀ x : ℤ, x * 2 ≠ 1 := fun x hx => by omega
    exact key ((inv t) PUnit.unit PUnit.unit) this
  refine ⟨fun h => hn ?_⟩
  have : IsRegularEpiCategory (Mat_ (SingleObj ℤ)) :=
    @regularEpiCategoryOfNormalEpiCategory _ _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ h.toPreadditive) h.toIsNormalEpiCategory
  exact isIso_of_mono_of_epi t

end KrullSchmidtWidening
