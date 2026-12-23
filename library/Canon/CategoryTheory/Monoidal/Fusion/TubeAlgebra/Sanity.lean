/-
Tests for the tube algebras of a spherical fusion category.
-/
import Canon.CategoryTheory.Monoidal.Frobenius.Canonical
import Canon.CategoryTheory.Monoidal.Fusion.TubeAlgebra
import Canon.CategoryTheory.Monoidal.Module.Twisted
import Canon.Lemmas.StateSum.Examples
import Canon.TensorCat.SemisimpleSpherical.Sanity

/-!
# Tests for tube algebras

* `exists_equiv_setting`: settings on one category agree up to labels and sign.
* `exists_algEquiv_withScalar`, `exists_algEquiv_right_withScalar`: another scalar gives isomorphic
  tube algebras.
* `exists_setting`: over any field non-zero dimension gives a setting.
* `exists_mulEquiv_end_corner`, `exists_mulEquiv_end_rightCorner`: the two algebras are the
  endomorphism algebras of `J ŶL J̄` and `J ŶR J̄` in the bicategory of `Q`.
* `exists_iso_of_simple`: the representatives stand for every simple object.
* `ofCoords_bijective`, `ofCoords_mul`: Müger's formulas (5.1) and (5.2).
* `one_comp_counit`, `comul_comp_mul`, `isNormalized_canonicalFrobenius`: the normalisation of `Q`.
* `yHatL_spec`, `yHatR_spec`, `finrank_rightTubeAlgebra`: the two sides.
* `exists_setting_vec`, `kleinSetting`, `klein_mul`: vector spaces and the Klein four group;
  `exists_setting_rat`: a category whose dimension has no root in the field; `isEmpty_char_two`: a
  category of dimension zero has no setting.
-/

universe w v u

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory Opposite MonObj ComonObj TensorNetwork StateSum
open scoped TensorProduct

attribute [local instance] CategoryTheory.Linear.opLinear
  TensorCat.BoxOp.monoidalPreadditive_op TensorCat.BoxOp.monoidalLinear_op
  CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon TensorCat.matCompletionLinear
  CategoryTheory.Mat_.monoidalLinear_envelope

section Entry

variable {A : Type u} [Category.{v} A] [Preadditive A] [MonoidalCategory A] [MonoidalPreadditive A]
  (Q : Mat_ A) [FrobeniusObj Q]

open BoxOp in
/-- An entry of the vertical composite of two matrices. -/
theorem moritaComp_apply {X Y Z : Mat_ A} (s : X ⊗ Q ⟶ Q ⊗ Y) (t : Y ⊗ Q ⟶ Q ⊗ Z) (i : X.ι)
    (j c' : Q.ι) (l : Z.ι) :
    FrobeniusObj.moritaComp Q s t (i, j) (c', l) =
      ∑ ab : Q.ι × Q.ι, ∑ cy : Q.ι × Y.ι, ∑ e : Q.ι,
        X.X i ◁ Δ[Q] j ab ≫ (α_ (X.X i) (Q.X ab.1) (Q.X ab.2)).inv ≫
          s (i, ab.1) cy ▷ Q.X ab.2 ≫ (α_ (Q.X cy.1) (Y.X cy.2) (Q.X ab.2)).hom ≫
            Q.X cy.1 ◁ t (cy.2, ab.2) (e, l) ≫ (α_ (Q.X cy.1) (Q.X e) (Z.X l)).inv ≫
              μ[Q] (cy.1, e) c' ▷ Z.X l := by
  unfold FrobeniusObj.moritaComp
  rw [whiskerLeft_comp_apply]
  refine Finset.sum_congr rfl fun ab _ => ?_
  obtain ⟨a, b⟩ := ab
  rw [associator_inv_comp_apply, whiskerRight_comp_apply]
  simp only [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun cy _ => ?_
  obtain ⟨c, y⟩ := cy
  rw [associator_hom_comp_apply, whiskerLeft_comp_apply]
  simp only [Preadditive.comp_sum]
  refine (Fintype.sum_prod_type _).trans ?_
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_eq_single l]
  · rw [associator_inv_comp_apply]
    exact congrArg (fun z => _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ z)
      (Mat_.whiskerRight_apply_self μ[Q] Z (c, e) c' l)
  · intro l' _ h
    rw [associator_inv_comp_apply]
    refine (congrArg (fun z => _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ z)
      (Mat_.whiskerRight_apply_of_ne μ[Q] Z (c, e) c' h)).trans ?_
    simp
  · exact fun h => absurd (Finset.mem_univ _) h

end Entry

/-- A multiple of the comultiplication multiplies the vertical composition. -/
theorem moritaComp_of_comul_eq_smul {k : Type w} [Field k] {A : Type u} [Category.{v} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    {Q : A} (F F' : FrobeniusObj Q) (c : k) (hμ : F'.mul = F.mul) (hΔ : F'.comul = c • F.comul)
    {X Y Z : A} (s : X ⊗ Q ⟶ Q ⊗ Y) (t : Y ⊗ Q ⟶ Q ⊗ Z) :
    @FrobeniusObj.moritaComp A _ _ Q F' X Y Z s t =
      c • @FrobeniusObj.moritaComp A _ _ Q F X Y Z s t := by
  unfold FrobeniusObj.moritaComp
  rw [hμ, hΔ, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]

namespace TubeSetting

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {Γ : Type} [Fintype Γ] (T : TubeSetting k C Γ)

/-! ### The setting -/

/-- Two settings on one category differ by a relabelling of the representatives and, if the
dimension has a square root, by the sign of the root. -/
theorem exists_equiv_setting {Γ' : Type} [Fintype Γ'] (T' : TubeSetting k C Γ') :
    ∃ e : Γ ≃ Γ', (∀ i, Nonempty (T.X i ≅ T'.X (e i))) ∧
      (IsSquare (∑ i, PivotalCategoryB.scalarDim k (T.X i) ^ 2) →
        T'.lam = T.lam ∨ T'.lam = -T.lam) := by
  choose f hf using fun i => T'.exists_iso _ (T.isSimpleObject i)
  have hbij : Function.Bijective f := by
    refine ⟨fun i i' h => T.eq_of_iso i i' ?_, fun j => ?_⟩
    · obtain ⟨u⟩ := hf i
      obtain ⟨u'⟩ := hf i'
      exact ⟨u ≪≫ eqToIso (congrArg T'.X h) ≪≫ u'.symm⟩
    · obtain ⟨i, ⟨u⟩⟩ := T.exists_iso _ (T'.isSimpleObject j)
      obtain ⟨u'⟩ := hf i
      exact ⟨i, (T'.eq_of_iso _ _ ⟨u ≪≫ u'⟩).symm⟩
  have hsum : ∑ i, PivotalCategoryB.scalarDim k (T.X i) ^ 2 =
      ∑ i, PivotalCategoryB.scalarDim k (T'.X i) ^ 2 := by
    refine Fintype.sum_equiv (Equiv.ofBijective f hbij) _ _ fun i => ?_
    obtain ⟨u⟩ := hf i
    exact congrArg (· ^ 2) (PivotalCategoryB.scalarDim_eq_of_iso k u)
  refine ⟨Equiv.ofBijective f hbij, hf, fun h => sq_eq_sq_iff_eq_or_eq_neg.1 ?_⟩
  rw [T.lam_sq h, T'.lam_sq (hsum ▸ h), hsum]

open SemisimpleSphericalSanity in
omit [Fintype Γ] in
/-- The source's situation gives a setting: over any field a finite semisimple spherical category
of non-zero dimension has representatives with `𝟙` among them and a scalar to normalise by. -/
theorem exists_setting [IsAdditiveSpherical k C]
    (hC : IsFiniteSemisimpleSpherical k C)
    (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0) :
    ∃ (n : ℕ), Nonempty (TubeSetting k C (Fin n)) := by
  classical
  obtain ⟨J, hJ, huniq, hsum⟩ := exists_finset_categoryDim_eq_sum k hC
  obtain ⟨a₀, ⟨ha₀, ⟨u⟩⟩, -⟩ := huniq _ (isSimpleObject_unit k hC.1)
  let f : Fin J.card → J := J.equivFin.symm
  let X : Fin J.card → C := fun i => if f i = ⟨a₀, ha₀⟩ then 𝟙_ C else (f i : C)
  have w : ∀ i, Nonempty (X i ≅ (f i : C)) := fun i => by
    by_cases h : f i = ⟨a₀, ha₀⟩
    · exact ⟨eqToIso (if_pos h) ≪≫ u ≪≫ eqToIso (congrArg Subtype.val h).symm⟩
    · exact ⟨eqToIso (if_neg h)⟩
  have hd : ∑ i, PivotalCategoryB.scalarDim k (X i) ^ 2 =
      IsAdditiveSpherical.categoryDim k C := by
    rw [hsum, Finset.sum_congr rfl fun i _ => congrArg (· ^ 2)
      (PivotalCategoryB.scalarDim_eq_of_iso k (w i).some),
      Equiv.sum_comp J.equivFin.symm fun a : J => PivotalCategoryB.scalarDim k (a : C) ^ 2,
      Finset.sum_coe_sort J fun a => PivotalCategoryB.scalarDim k a ^ 2]
  obtain ⟨r, hr, hr0⟩ : ∃ r : k, (IsSquare (IsAdditiveSpherical.categoryDim k C) →
      r ^ 2 = IsAdditiveSpherical.categoryDim k C) ∧ r ≠ 0 := by
    by_cases h : IsSquare (IsAdditiveSpherical.categoryDim k C)
    · obtain ⟨r, hr⟩ := h
      exact ⟨r, fun _ => (sq r).trans hr.symm, fun h0 => hdim (by rw [hr, h0, mul_zero])⟩
    · exact ⟨1, fun h' => absurd h' h, one_ne_zero⟩
  refine ⟨J.card, ⟨{
    isSemisimpleSpherical := hC.1
    X := X
    zero := J.equivFin ⟨a₀, ha₀⟩
    X_zero := if_pos (J.equivFin.symm_apply_apply _)
    isSimpleObject := fun i => isSimpleObject_of_iso k (hJ _ (f i).2) (w i).some.symm
    eq_of_iso := fun i j ⟨e⟩ => J.equivFin.symm.injective (Subtype.ext
      ((huniq _ (hJ _ (f i).2)).unique ⟨(f i).2, ⟨Iso.refl _⟩⟩
        ⟨(f j).2, ⟨(w i).some.symm ≪≫ e ≪≫ (w j).some⟩⟩))
    exists_iso := fun Y hY => by
      obtain ⟨a, ⟨ha, ⟨e⟩⟩, -⟩ := huniq Y hY
      exact ⟨J.equivFin ⟨a, ha⟩, ⟨e ≪≫ eqToIso (congrArg Subtype.val
        (J.equivFin.symm_apply_apply ⟨a, ha⟩)).symm ≪≫ (w _).some.symm⟩⟩
    lam := r
    lam_sq := by rwa [hd]
    lam_ne_zero := hr0 }⟩⟩

/-! ### The algebra -/

/-- The underlying vector space of `Ξ_L` is `Hom(ŶL Q, Q ŶL)`. -/
def homLinearEquiv :
    T.TubeAlgebra ≃ₗ[k] (T.yHatL ⊗ T.canonicalAlgebra ⟶ T.canonicalAlgebra ⊗ T.yHatL) :=
  LinearEquiv.refl _ _

/-- The product of `Ξ_L` is vertical composition, the right factor first. -/
theorem tubeAlgebra_mul_hom (f g : T.TubeAlgebra) :
    (f * g).hom = FrobeniusObj.moritaComp T.canonicalAlgebra g.hom f.hom :=
  rfl

/-- The object `J ŶL J̄` of the bicategory. -/
def corner : FrobeniusObj.MoritaDualObj T.canonicalAlgebra where
  X := T.yHatL
  p := FrobeniusObj.cornerUnit T.canonicalAlgebra T.yHatL
  idem := FrobeniusObj.moritaComp_one_left _ _

/-- `Ξ_L` is the algebra of endomorphisms of `J ŶL J̄` in the bicategory of `Q`. -/
theorem exists_mulEquiv_end_corner :
    ∃ e : T.TubeAlgebra ≃* End T.corner, ∀ f, (e f).1 = f.hom :=
  ⟨{ toFun := fun f => ⟨f.hom, by
        simp only [corner]
        rw [FrobeniusObj.moritaComp_one_left, FrobeniusObj.moritaComp_one_right]⟩
     invFun := fun s => s.1
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_mul' := fun _ _ => rfl }, fun _ => rfl⟩

/-- The object `J ŶR J̄` of the bicategory. -/
def rightCorner : FrobeniusObj.MoritaDualObj T.canonicalAlgebra where
  X := T.yHatR
  p := FrobeniusObj.cornerUnit T.canonicalAlgebra T.yHatR
  idem := FrobeniusObj.moritaComp_one_left _ _

/-- `Ξ_R` is the algebra of endomorphisms of `J ŶR J̄` in the bicategory of `Q`. -/
theorem exists_mulEquiv_end_rightCorner :
    ∃ e : T.RightTubeAlgebra ≃* End T.rightCorner, ∀ f, (e f).1 = f.hom :=
  ⟨{ toFun := fun f => ⟨f.hom, by
        simp only [rightCorner]
        rw [FrobeniusObj.moritaComp_one_left, FrobeniusObj.moritaComp_one_right]⟩
     invFun := fun s => s.1
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_mul' := fun _ _ => rfl }, fun _ => rfl⟩

/-- A simple object in the sense of monomorphisms is isomorphic to a representative: over any
field the representatives stand for all classes of simple objects. -/
theorem exists_iso_of_simple [Limits.HasZeroObject C] (Y : C) [Simple Y] :
    ∃ i, Nonempty (Y ≅ T.X i) := by
  classical
  obtain ⟨hsimple, horth, hsum⟩ := isSplittingFamily_iff.1 T.isSplittingFamily
  obtain ⟨n, a, ha⟩ := hsum Y
  obtain ⟨m, m', hne⟩ : ∃ m m', (a m).2.2 ≫ (a m').2.1 ≠ 0 := by
    by_contra! h
    apply id_nonzero Y
    calc 𝟙 Y = 𝟙 Y ≫ 𝟙 Y := (Category.comp_id _).symm
      _ = 0 := by
        rw [← ha]
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
        refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun m' _ => ?_
        rw [← Category.assoc (a _).2.2, h, Limits.zero_comp, Limits.comp_zero]
  rcases hm : a m with ⟨i, f, g⟩
  rcases hm' : a m' with ⟨j, f', g'⟩
  rw [hm, hm'] at hne
  obtain rfl : i = j := by_contra fun h => hne (horth i j h _)
  obtain ⟨c, hc⟩ := (hsimple i).exists_smul_id_eq (g ≫ f')
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hne (by rw [← hc, zero_smul])
  have : IsSplitMono g := IsSplitMono.mk' ⟨c⁻¹ • f', by
    rw [Linear.comp_smul, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
  have hg : g ≠ 0 := fun h => hne (by simp [h])
  have : IsIso g := isIso_of_mono_of_nonzero hg
  exact ⟨i, ⟨(asIso g).symm⟩⟩

/-! ### Coordinates -/

/-- The summand `(Xᵢ, 𝟙)` of `ŶL`. -/
abbrev lObj (i : Γ) : LinearProduct k C Cᵒᵖ :=
  (T.X i, op (𝟙_ C))

/-- The summand `(Xᵢ, op Xᵢ)` of `Q`. -/
abbrev qObj (i : Γ) : LinearProduct k C Cᵒᵖ :=
  BoxOp.box k (T.X i)

/-- The morphism `Xᵢ 𝟙 ⟶ 𝟙 Xᵢ` read in `Cᵒᵖ`. -/
def swapUnit (j : Γ) : op (𝟙_ C) ⊗ op (T.X j) ⟶ op (T.X j) ⊗ op (𝟙_ C) :=
  ((ρ_ (T.X j)).hom ≫ (λ_ (T.X j)).inv).op

/-- The entry at `(i, j)`, `(j, l)` of the coordinate `u[i, j, l]`. -/
def entryOf (i j l : Γ) :
    (T.X i ⊗ T.X j ⟶ T.X j ⊗ T.X l) →ₗ[k]
      (T.lObj i ⊗ T.qObj j ⟶ T.qObj j ⊗ T.lObj l) where
  toFun f := LinearProduct.homMk (p := T.lObj i ⊗ T.qObj j) (q := T.qObj j ⊗ T.lObj l) f
    (T.swapUnit j)
  map_add' f g :=
    LinearProduct.homMk_add_left (p := T.lObj i ⊗ T.qObj j) (q := T.qObj j ⊗ T.lObj l) f g _
  map_smul' a f :=
    LinearProduct.homMk_smul_left (p := T.lObj i ⊗ T.qObj j) (q := T.qObj j ⊗ T.lObj l) a f _

/-- An entry of the product that leaves the member `j` of `Q` for another one is zero. -/
theorem entry_eq_zero {i j c l : Γ} (h : c ≠ j)
    (s : T.lObj i ⊗ T.qObj j ⟶ T.qObj c ⊗ T.lObj l) : s = 0 := by
  induction s using LinearProduct.hom_induction with
  | homMk f g =>
    have hg : g = 0 := by
      apply Quiver.Hom.unop_inj
      have h0 := T.isSplittingFamily.eq_zero_of_ne h ((ρ_ (T.X c)).inv ≫ g.unop ≫ (λ_ (T.X j)).hom)
      have h1 := congrArg (fun z => (ρ_ (T.X c)).hom ≫ z ≫ (λ_ (T.X j)).inv) h0
      simpa using h1
    rw [hg]
    exact LinearProduct.homMk_zero_right f
  | add s t hs ht => rw [hs, ht, add_zero]

/-- Every entry at `(i, j)`, `(j, l)` comes from one coordinate. -/
theorem entryOf_bijective (i j l : Γ) : Function.Bijective (T.entryOf i j l) := by
  have hb : Function.Bijective fun a : k => a • T.swapUnit j := by
    refine ⟨fun a b h => (T.isSimpleObject j).1 ?_, fun g => ?_⟩
    · have := congrArg (fun z => (ρ_ (T.X j)).inv ≫ z.unop ≫ (λ_ (T.X j)).hom) h
      change (ρ_ (T.X j)).inv ≫ (a • ((ρ_ (T.X j)).hom ≫ (λ_ (T.X j)).inv)) ≫ (λ_ (T.X j)).hom =
        (ρ_ (T.X j)).inv ≫ (b • ((ρ_ (T.X j)).hom ≫ (λ_ (T.X j)).inv)) ≫ (λ_ (T.X j)).hom at this
      simpa [Algebra.algebraMap_eq_smul_one, End.one_def] using this
    · obtain ⟨a, ha⟩ :=
        (T.isSimpleObject j).exists_smul_id_eq ((ρ_ (T.X j)).inv ≫ g.unop ≫ (λ_ (T.X j)).hom)
      refine ⟨a, Quiver.Hom.unop_inj ?_⟩
      change a • ((ρ_ (T.X j)).hom ≫ (λ_ (T.X j)).inv) = g.unop
      have := congrArg (fun z => (ρ_ (T.X j)).hom ≫ z ≫ (λ_ (T.X j)).inv) ha
      simpa using this
  let e : k ≃ₗ[k] (op (𝟙_ C) ⊗ op (T.X j) ⟶ op (T.X j) ⊗ op (𝟙_ C)) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (T.swapUnit j)) hb
  have h := ((TensorProduct.rid k (T.X i ⊗ T.X j ⟶ T.X j ⊗ T.X l)).symm ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl k _) e).bijective
  change Function.Bijective
    (fun f => f ⊗ₜ[k] T.swapUnit j : (T.X i ⊗ T.X j ⟶ T.X j ⊗ T.X l) →
      (T.X i ⊗ T.X j ⟶ T.X j ⊗ T.X l) ⊗[k] (op (𝟙_ C) ⊗ op (T.X j) ⟶ op (T.X j) ⊗ op (𝟙_ C)))
  refine Eq.mpr (congrArg Function.Bijective (funext fun f => ?_)) h
  change f ⊗ₜ[k] T.swapUnit j = TensorProduct.congr (LinearEquiv.refl k _) e (f ⊗ₜ[k] (1 : k))
  rw [TensorProduct.congr_tmul]
  simp [e, LinearEquiv.ofBijective_apply, LinearMap.toSpanSingleton_apply]

/-- The entry at `(i, j)`, `(c, l)` of a coordinate `u[i, j, l]`: zero unless `c = j`. -/
def ofEntry (i j c l : Γ) :
    (T.X i ⊗ T.X j ⟶ T.X j ⊗ T.X l) →ₗ[k]
      (T.lObj i ⊗ T.qObj j ⟶ T.qObj c ⊗ T.lObj l) := by
  classical
  exact if h : j = c then
    (Linear.rightComp k (T.lObj i ⊗ T.qObj j)
      (eqToHom (by rw [h]) : T.qObj j ⊗ T.lObj l ⟶ T.qObj c ⊗ T.lObj l)).comp
        (T.entryOf i j l)
  else 0

/-- The element of `Ξ_L` with given coordinates. -/
def ofCoords : (∀ i j l, T.X i ⊗ T.X j ⟶ T.X j ⊗ T.X l) →ₗ[k] T.TubeAlgebra where
  toFun u := fun p q => T.ofEntry p.1 p.2 q.1 q.2 (u p.1 p.2 q.2)
  map_add' u v := funext fun p => funext fun q =>
    map_add (T.ofEntry p.1 p.2 q.1 q.2) (u p.1 p.2 q.2) (v p.1 p.2 q.2)
  map_smul' a u := funext fun p => funext fun q =>
    map_smul (T.ofEntry p.1 p.2 q.1 q.2) a (u p.1 p.2 q.2)

/-- The entry at `(i, j)`, `(j, l)` of the element with given coordinates. -/
theorem ofCoords_apply (u : ∀ i j l, T.X i ⊗ T.X j ⟶ T.X j ⊗ T.X l) (i j l : Γ) :
    (T.ofCoords u).hom (i, j) (j, l) = T.entryOf i j l (u i j l) := by
  change T.ofEntry i j j l (u i j l) = _
  unfold ofEntry
  rw [dif_pos rfl]
  exact Category.comp_id (T.entryOf i j l (u i j l))

/-- An entry off the diagonal of the element with given coordinates is zero. -/
theorem ofCoords_apply_ne (u : ∀ i j l, T.X i ⊗ T.X j ⟶ T.X j ⊗ T.X l) {i j c l : Γ}
    (h : c ≠ j) : (T.ofCoords u).hom (i, j) (c, l) = 0 :=
  T.entry_eq_zero h _

/-- Müger's (5.1): `Ξ_L` is the sum of the spaces `Hom(Xᵢ Xⱼ, Xⱼ X_l)`. -/
theorem ofCoords_bijective : Function.Bijective T.ofCoords := by
  refine ⟨fun u v h => funext fun i => funext fun j => funext fun l => ?_, fun s => ?_⟩
  · apply (T.entryOf_bijective i j l).1
    rw [← T.ofCoords_apply u, ← T.ofCoords_apply v, h]
  · choose u hu using fun i j l => (T.entryOf_bijective i j l).2 (s.hom (i, j) (j, l))
    refine ⟨u, ?_⟩
    apply Mat_.hom_ext
    rintro ⟨i, j⟩ ⟨c, l⟩
    by_cases h : c = j
    · subst h
      exact (T.ofCoords_apply u i c l).trans (hu i c l)
    · exact (T.ofCoords_apply_ne u h).trans (T.entry_eq_zero h _).symm

/-- Müger's (5.1) for dimensions. -/
theorem finrank_tubeAlgebra :
    Module.finrank k T.TubeAlgebra =
      ∑ i, ∑ j, ∑ l, Module.finrank k (T.X i ⊗ T.X j ⟶ T.X j ⊗ T.X l) := by
  have := T.isSemisimpleSpherical.1.finite_hom
  rw [← (LinearEquiv.ofBijective T.ofCoords T.ofCoords_bijective).finrank_eq]
  simp only [Module.finrank_pi_fintype]

/-! ### The product -/

section Entries

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- Whiskering a pure tensor on the right. -/
theorem homMk_whiskerRight {p q : LinearProduct k C Cᵒᵖ} (f : p.1 ⟶ q.1) (g : p.2 ⟶ q.2)
    (z : LinearProduct k C Cᵒᵖ) :
    LinearProduct.homMk f g ▷ z =
      LinearProduct.homMk (p := p ⊗ z) (q := q ⊗ z) (f ▷ z.1) (g ▷ z.2) := by
  change LinearProduct.homMk (p := p ⊗ z) (q := q ⊗ z) (f ⊗ₘ 𝟙 z.1) (g ⊗ₘ 𝟙 z.2) = _
  rw [MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id]

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- Whiskering a pure tensor on the left. -/
theorem whiskerLeft_homMk {p q : LinearProduct k C Cᵒᵖ} (z : LinearProduct k C Cᵒᵖ)
    (f : p.1 ⟶ q.1) (g : p.2 ⟶ q.2) :
    z ◁ LinearProduct.homMk f g =
      LinearProduct.homMk (p := z ⊗ p) (q := z ⊗ q) (z.1 ◁ f) (z.2 ◁ g) := by
  change LinearProduct.homMk (p := z ⊗ p) (q := z ⊗ q) (𝟙 z.1 ⊗ₘ f) (𝟙 z.2 ⊗ₘ g) = _
  rw [MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom]

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Seven pure tensors in a row. -/
theorem homMk_comp₇ {p0 p1 p2 p3 p4 p5 p6 p7 : LinearProduct k C Cᵒᵖ}
    (f0 : p0.1 ⟶ p1.1) (g0 : p0.2 ⟶ p1.2)
    (f1 : p1.1 ⟶ p2.1) (g1 : p1.2 ⟶ p2.2)
    (f2 : p2.1 ⟶ p3.1) (g2 : p2.2 ⟶ p3.2)
    (f3 : p3.1 ⟶ p4.1) (g3 : p3.2 ⟶ p4.2)
    (f4 : p4.1 ⟶ p5.1) (g4 : p4.2 ⟶ p5.2)
    (f5 : p5.1 ⟶ p6.1) (g5 : p5.2 ⟶ p6.2)
    (f6 : p6.1 ⟶ p7.1) (g6 : p6.2 ⟶ p7.2)
    :
    LinearProduct.homMk f0 g0 ≫ LinearProduct.homMk f1 g1 ≫ LinearProduct.homMk f2 g2 ≫ LinearProduct.homMk f3 g3 ≫ LinearProduct.homMk f4 g4 ≫ LinearProduct.homMk f5 g5 ≫ LinearProduct.homMk f6 g6 =
      LinearProduct.homMk (f0 ≫ f1 ≫ f2 ≫ f3 ≫ f4 ≫ f5 ≫ f6)
        (g0 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ g6) := by
  simp only [LinearProduct.homMk_comp_homMk]

end Entries

/-- Two coordinates between a splitting and a joining of a member of `Q`: the second components
collapse to the scalar of the loop. -/
theorem chain_entry {i j l a b y : Γ} (t : T.X j ⟶ T.X a ⊗ T.X b) (t' : T.X a ⊗ T.X b ⟶ T.X j)
    (s : T.X j ⟶ T.X a ⊗ T.X b) (s' : T.X a ⊗ T.X b ⟶ T.X j)
    (f : T.X i ⊗ T.X a ⟶ T.X a ⊗ T.X y) (g : T.X y ⊗ T.X b ⟶ T.X b ⊗ T.X l)
    (c : k) (hc : s ≫ t' = c • 𝟙 (T.X j)) :
    T.lObj i ◁ (BoxOp.pair (k := k) t t' : T.qObj j ⟶ T.qObj a ⊗ T.qObj b) ≫
      (α_ (T.lObj i) (T.qObj a) (T.qObj b)).inv ≫ T.entryOf i a y f ▷ T.qObj b ≫
        (α_ (T.qObj a) (T.lObj y) (T.qObj b)).hom ≫ T.qObj a ◁ T.entryOf y b l g ≫
          (α_ (T.qObj a) (T.qObj b) (T.lObj l)).inv ≫
            (BoxOp.pair (k := k) s' s : T.qObj a ⊗ T.qObj b ⟶ T.qObj j) ▷ T.lObj l =
      c • T.entryOf i j l (T.X i ◁ t ≫ (α_ (T.X i) (T.X a) (T.X b)).inv ≫ f ▷ T.X b ≫
        (α_ (T.X a) (T.X y) (T.X b)).hom ≫ T.X a ◁ g ≫ (α_ (T.X a) (T.X b) (T.X l)).inv ≫
          s' ▷ T.X l) := by
  change T.lObj i ◁ LinearProduct.homMk (p := T.qObj j) (q := T.qObj a ⊗ T.qObj b) t t'.op ≫
      LinearProduct.homMk (p := T.lObj i ⊗ (T.qObj a ⊗ T.qObj b))
        (q := (T.lObj i ⊗ T.qObj a) ⊗ T.qObj b)
        (α_ (T.X i) (T.X a) (T.X b)).inv
        (α_ (op (𝟙_ C)) (op (T.X a)) (op (T.X b))).inv ≫
      LinearProduct.homMk (p := T.lObj i ⊗ T.qObj a) (q := T.qObj a ⊗ T.lObj y) f (T.swapUnit a)
        ▷ T.qObj b ≫
      LinearProduct.homMk (p := (T.qObj a ⊗ T.lObj y) ⊗ T.qObj b)
        (q := T.qObj a ⊗ (T.lObj y ⊗ T.qObj b))
        (α_ (T.X a) (T.X y) (T.X b)).hom
        (α_ (op (T.X a)) (op (𝟙_ C)) (op (T.X b))).hom ≫
      T.qObj a ◁
        LinearProduct.homMk (p := T.lObj y ⊗ T.qObj b) (q := T.qObj b ⊗ T.lObj l) g (T.swapUnit b) ≫
      LinearProduct.homMk (p := T.qObj a ⊗ (T.qObj b ⊗ T.lObj l))
        (q := (T.qObj a ⊗ T.qObj b) ⊗ T.lObj l)
        (α_ (T.X a) (T.X b) (T.X l)).inv
        (α_ (op (T.X a)) (op (T.X b)) (op (𝟙_ C))).inv ≫
      LinearProduct.homMk (p := T.qObj a ⊗ T.qObj b) (q := T.qObj j) s' s.op ▷ T.lObj l =
    c • LinearProduct.homMk (p := T.lObj i ⊗ T.qObj j) (q := T.qObj j ⊗ T.lObj l) _ (T.swapUnit j)
  simp only [homMk_whiskerRight, whiskerLeft_homMk]
  refine (homMk_comp₇ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (LinearProduct.homMk_smul_right (p := T.lObj i ⊗ T.qObj j)
    (q := T.qObj j ⊗ T.lObj l) c _ (T.swapUnit j))
  refine congrArg (fun z => LinearProduct.homMk (p := T.lObj i ⊗ T.qObj j)
    (q := T.qObj j ⊗ T.lObj l) _ z) (Quiver.Hom.unop_inj ?_)
  change ((((((s ▷ 𝟙_ C) ≫ (α_ (T.X a) (T.X b) (𝟙_ C)).hom) ≫
      T.X a ◁ ((ρ_ (T.X b)).hom ≫ (λ_ (T.X b)).inv)) ≫ (α_ (T.X a) (𝟙_ C) (T.X b)).inv) ≫
      ((ρ_ (T.X a)).hom ≫ (λ_ (T.X a)).inv) ▷ T.X b) ≫ (α_ (𝟙_ C) (T.X a) (T.X b)).hom) ≫
      𝟙_ C ◁ t' = c • ((ρ_ (T.X j)).hom ≫ (λ_ (T.X j)).inv)
  calc _ = 𝟙 _ ⊗≫ (s ≫ t') ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [hc]
      simp [monoidalComp]

open Classical in
/-- Only the entries with the same member of `Q` on both sides contribute to a product. -/
theorem ofCoords_mul_apply (u v : ∀ i j l, T.X i ⊗ T.X j ⟶ T.X j ⊗ T.X l) (i j l : Γ) :
    (T.ofCoords v * T.ofCoords u).hom (i, j) (j, l) =
      ∑ a, ∑ b, ∑ y,
        T.lObj i ◁ (Δ[T.canonicalAlgebra] j (a, b) : T.qObj j ⟶ T.qObj a ⊗ T.qObj b) ≫
          (α_ (T.lObj i) (T.qObj a) (T.qObj b)).inv ≫ T.entryOf i a y (u i a y) ▷ T.qObj b ≫
            (α_ (T.qObj a) (T.lObj y) (T.qObj b)).hom ≫ T.qObj a ◁ T.entryOf y b l (v y b l) ≫
              (α_ (T.qObj a) (T.qObj b) (T.lObj l)).inv ≫
                (μ[T.canonicalAlgebra] (a, b) j : T.qObj a ⊗ T.qObj b ⟶ T.qObj j) ▷ T.lObj l := by
  rw [tubeAlgebra_mul_hom]
  refine (moritaComp_apply T.canonicalAlgebra (X := T.yHatL) (Y := T.yHatL) (Z := T.yHatL)
    (T.ofCoords u).hom (T.ofCoords v).hom i j j l).trans ?_
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun a _ => ?_)
  refine Finset.sum_congr rfl fun b _ => ?_
  refine (Fintype.sum_prod_type _).trans ?_
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single b]
    · rw [T.ofCoords_apply u i a y, T.ofCoords_apply v y b l]
      rfl
    · intro e _ he
      dsimp only
      erw [T.ofCoords_apply_ne v he]
      simp
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro c _ hc
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun e _ => ?_
    dsimp only
    erw [T.ofCoords_apply_ne u hc]
    simp
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Müger's (5.2): the coordinates of the product `v * u`, where `t` and `t'` are families dual
for the trace pairing. -/
theorem ofCoords_mul {τ : Γ → Γ → Γ → Type*} [∀ j m n, Fintype (τ j m n)]
    (t : ∀ j m n, τ j m n → (T.X j ⟶ T.X m ⊗ T.X n))
    (t' : ∀ j m n, τ j m n → (T.X m ⊗ T.X n ⟶ T.X j))
    (ht : ∀ j m n, IsDualPair (tracePairing (scalarTraceForm k) (T.X j) (T.X m ⊗ T.X n))
      (t j m n) (t' j m n))
    (u v : ∀ i j l, T.X i ⊗ T.X j ⟶ T.X j ⊗ T.X l) :
    T.ofCoords v * T.ofCoords u = T.ofCoords fun i j l => T.lam⁻¹ •
      ∑ m, ∑ n, ∑ y, (PivotalCategoryB.scalarDim k (T.X m) *
          PivotalCategoryB.scalarDim k (T.X n)) •
        ∑ α, T.X i ◁ t j m n α ≫ (α_ (T.X i) (T.X m) (T.X n)).inv ≫ u i m y ▷ T.X n ≫
          (α_ (T.X m) (T.X y) (T.X n)).hom ≫ T.X m ◁ v y n l ≫
            (α_ (T.X m) (T.X n) (T.X l)).inv ≫ t' j m n α ▷ T.X l := by
  have hC := T.isSemisimpleSpherical
  apply Mat_.hom_ext
  rintro ⟨(i : Γ), (j : Γ)⟩ ⟨(c : Γ), (l : Γ)⟩
  by_cases h : c = j
  swap
  · exact (T.entry_eq_zero h _).trans (T.entry_eq_zero h _).symm
  subst h
  refine (T.ofCoords_mul_apply u v i c l).trans (Eq.trans ?_ (T.ofCoords_apply _ i c l).symm)
  simp only [map_smul, map_sum, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun y _ => ?_
  have hd := scalarDim_ne_zero_of_isSimpleObject k hC.1.algebraMap_bijective hC.2.1
    (T.isSimpleObject c)
  -- the loop through a member of `Q`
  have hloop : ∀ β α, t c a b β ≫ t' c a b α =
      (scalarTraceForm k (T.X c) (t c a b β ≫ t' c a b α) *
        (PivotalCategoryB.scalarDim k (T.X c))⁻¹) • 𝟙 (T.X c) := fun β α => by
    obtain ⟨x, hx⟩ := (T.isSimpleObject c).exists_smul_id_eq (t c a b β ≫ t' c a b α)
    rw [← hx, map_smul, scalarTraceForm_id k hC.1.algebraMap_bijective, smul_eq_mul, _root_.mul_assoc,
      mul_inv_cancel₀ hd, _root_.mul_one]
  change T.lObj i ◁ ((T.lam⁻¹ * PivotalCategoryB.scalarDim k (T.X c)) •
      BoxOp.casimir hC (T.X c) (T.X a ⊗ T.X b) : T.qObj c ⟶ T.qObj a ⊗ T.qObj b) ≫
      (α_ (T.lObj i) (T.qObj a) (T.qObj b)).inv ≫ T.entryOf i a y (u i a y) ▷ T.qObj b ≫
        (α_ (T.qObj a) (T.lObj y) (T.qObj b)).hom ≫ T.qObj a ◁ T.entryOf y b l (v y b l) ≫
          (α_ (T.qObj a) (T.qObj b) (T.lObj l)).inv ≫
            ((PivotalCategoryB.scalarDim k (T.X a) * PivotalCategoryB.scalarDim k (T.X b)) •
              BoxOp.casimir hC (T.X a ⊗ T.X b) (T.X c) :
                T.qObj a ⊗ T.qObj b ⟶ T.qObj c) ▷ T.lObj l = _
  erw [BoxOp.casimir_eq_sum hC (ht c a b),
    BoxOp.casimir_eq_sum hC (BoxOp.isDualPair_flip (ht c a b))]
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, smul_smul]
  rw [whiskerLeft_sum, sum_whiskerRight]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Finset.smul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun α _ => ?_)
  simp only [T.chain_entry _ _ _ _ _ _ _ (hloop _ α), smul_smul]
  have key : ∀ β,
      PivotalCategoryB.scalarDim k (T.X a) * PivotalCategoryB.scalarDim k (T.X b) *
        (T.lam⁻¹ * PivotalCategoryB.scalarDim k (T.X c)) *
        (scalarTraceForm k (T.X c) (t c a b β ≫ t' c a b α) *
          (PivotalCategoryB.scalarDim k (T.X c))⁻¹) =
      (T.lam⁻¹ * (PivotalCategoryB.scalarDim k (T.X a) * PivotalCategoryB.scalarDim k (T.X b))) *
        scalarTraceForm k (T.X c) (t c a b β ≫ t' c a b α) := fun β => by field_simp
  simp only [key, mul_smul _ (scalarTraceForm k (T.X c) _), ← Finset.smul_sum]
  refine congrArg (_ • ·) ?_
  simp only [← map_smul, ← map_sum]
  refine congrArg _ ?_
  simp only [← Linear.comp_smul, ← MonoidalLinear.smul_whiskerRight, ← Preadditive.comp_sum,
    ← sum_whiskerRight]
  rw [show ∑ β, scalarTraceForm k (T.X c) (t c a b β ≫ t' c a b α) • t' c a b β = t' c a b α from
    (ht c a b).2 (t' c a b α)]

/-! ### The normalisation of `Q` -/

/-- Unit and counit compose to `lam`. -/
theorem one_comp_counit : T.canonicalFrobenius.1.one ≫ T.canonicalFrobenius.1.counit =
    T.lam • 𝟙 (𝟙_ (DeligneProduct k C Cᵒᵖ)) :=
  T.canonicalFrobenius.2.1

/-- Comultiplication and multiplication compose to the dimension divided by `lam`. -/
theorem comul_comp_mul : T.canonicalFrobenius.1.comul ≫ T.canonicalFrobenius.1.mul =
    (T.lam⁻¹ * ∑ i, PivotalCategoryB.scalarDim k (T.X i) ^ 2) • 𝟙 T.canonicalAlgebra :=
  BoxOp.diagonalComul_diagonalMul _ T.isSplittingFamily T.lam

/-- Comultiplication and multiplication compose to the square root of the dimension, if there is
one. -/
theorem comul_comp_mul_of_isSquare
    (h : IsSquare (∑ i, PivotalCategoryB.scalarDim k (T.X i) ^ 2)) :
    T.canonicalFrobenius.1.comul ≫ T.canonicalFrobenius.1.mul = T.lam • 𝟙 T.canonicalAlgebra := by
  rw [comul_comp_mul, ← T.lam_sq h, sq, inv_mul_cancel_left₀ T.lam_ne_zero]

include T in
/-- The endomorphisms of the unit object of `C ⊠ Cᵒᵖ` are the scalars. -/
theorem exists_smul_id_unit
    (l : 𝟙_ (DeligneProduct k C Cᵒᵖ) ⟶ 𝟙_ (DeligneProduct k C Cᵒᵖ)) :
    ∃ c : k, c • 𝟙 (𝟙_ (DeligneProduct k C Cᵒᵖ)) = l := by
  have h1 : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1 :=
    T.X_zero ▸ (isSimpleObject_iff_finrank (T.X T.zero)).1 (T.isSimpleObject T.zero)
  have h2 : Module.finrank k (op (𝟙_ C) ⟶ op (𝟙_ C)) = 1 := h1 ▸
    ({ toFun := fun f => f.unop
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl
       invFun := fun g => g.op
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } : (op (𝟙_ C) ⟶ op (𝟙_ C)) ≃ₗ[k] (𝟙_ C ⟶ 𝟙_ C)).finrank_eq
  have h : Module.finrank k (𝟙_ (DeligneProduct k C Cᵒᵖ) ⟶ 𝟙_ (DeligneProduct k C Cᵒᵖ)) = 1 := by
    change Module.finrank k (∀ _ : PUnit, ∀ _ : PUnit,
      (𝟙_ C ⟶ 𝟙_ C) ⊗[k] (op (𝟙_ C) ⟶ op (𝟙_ C))) = 1
    have := Module.finite_of_finrank_eq_succ h1
    have := Module.finite_of_finrank_eq_succ h2
    simp only [Module.finrank_pi_fintype, Module.finrank_tensorProduct, h1, h2, Fintype.sum_unique]
  have := Module.nontrivial_of_finrank_eq_succ h
  refine (finrank_eq_one_iff_of_nonzero' _ fun h0 => ?_).1 h l
  obtain ⟨x, hx⟩ := exists_ne (0 : 𝟙_ (DeligneProduct k C Cᵒᵖ) ⟶ 𝟙_ (DeligneProduct k C Cᵒᵖ))
  exact hx (by rw [← Category.comp_id x, h0, Limits.comp_zero])

/-- `Q` is a normalised canonical Frobenius algebra, if the dimension has a square root. -/
theorem isNormalized_canonicalFrobenius
    (h : IsSquare (∑ i, PivotalCategoryB.scalarDim k (T.X i) ^ 2)) :
    ∃ _ : IsEndUnitLinear (DeligneProduct k C Cᵒᵖ),
      @FrobeniusObj.IsNormalized _ _ _ _ T.canonicalAlgebra T.canonicalFrobenius.1 := by
  have hE : IsEndUnitLinear (DeligneProduct k C Cᵒᵖ) := ⟨fun l X Y s => by
    obtain ⟨c, rfl⟩ := T.exists_smul_id_unit l
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, id_whiskerRight,
      whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Linear.smul_comp, Linear.comp_smul]
    simp⟩
  have hl : (λ_ T.canonicalAlgebra).inv ≫ (T.lam • 𝟙 (𝟙_ (DeligneProduct k C Cᵒᵖ))) ▷
      T.canonicalAlgebra ≫ (λ_ T.canonicalAlgebra).hom = T.lam • 𝟙 T.canonicalAlgebra := by
    rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Iso.inv_hom_id]
  have hi : IsIso (T.lam • 𝟙 (𝟙_ (DeligneProduct k C Cᵒᵖ))) :=
    ⟨T.lam⁻¹ • 𝟙 _, by simp [smul_smul, T.lam_ne_zero], by simp [smul_smul, T.lam_ne_zero]⟩
  exact ⟨hE, @FrobeniusObj.IsNormalized.mk _ _ _ _ _ T.canonicalFrobenius.1
    (@FrobeniusObj.IsCanonical.mk _ _ _ _ _ T.canonicalFrobenius.1
      ⟨_, hi, (T.comul_comp_mul_of_isSquare h).trans hl.symm⟩ (by rwa [T.one_comp_counit]))
    (by rw [T.comul_comp_mul_of_isSquare h, T.one_comp_counit, hl])⟩

/-! ### The right tube algebra and the sums of simple objects -/

/-- The product of `Ξ_R` is vertical composition, the right factor first. -/
theorem rightTubeAlgebra_mul_hom (f g : T.RightTubeAlgebra) :
    (f * g).hom = FrobeniusObj.moritaComp T.canonicalAlgebra g.hom f.hom :=
  rfl

/-- `ŶL` lies in `C ⊠ 1` and contains every simple object there. -/
theorem yHatL_spec :
    (∀ a, (T.yHatL.X a).2 = op (𝟙_ C)) ∧
      ∀ Y, IsSimpleObject k Y → ∃ a, Nonempty (Y ≅ (T.yHatL.X a).1) :=
  ⟨fun _ => rfl, T.exists_iso⟩

/-- `ŶR` lies in `1 ⊠ Cᵒᵖ` and contains every simple object there. -/
theorem yHatR_spec :
    (∀ a, (T.yHatR.X a).1 = 𝟙_ C) ∧
      ∀ Y, IsSimpleObject k Y → ∃ a, Nonempty (Y ≅ (T.yHatR.X a).2.unop) :=
  ⟨fun _ => rfl, T.exists_iso⟩

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] in
/-- Morphisms of `Cᵒᵖ` and of `C` form spaces of the same dimension. -/
theorem finrank_hom_op (X Y : C) : Module.finrank k (op X ⟶ op Y) = Module.finrank k (Y ⟶ X) :=
  ({ toFun := fun f => f.unop
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl
     invFun := fun g => g.op
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl } : (op X ⟶ op Y) ≃ₗ[k] (Y ⟶ X)).finrank_eq

/-! ### The members of `Q` -/

/-- Duality permutes the representatives. -/
theorem exists_dual_index : ∃ e : Γ ≃ Γ, ∀ i, Nonempty (T.X (e i) ≅ ((T.X i)ᘁ : C)) :=
  StateSum.exists_equiv_rightDual T.isSimpleObject T.eq_of_iso T.exists_iso

/-- The members of `Q` are simple: their endomorphisms form a line. -/
theorem finrank_end_qObj (i : Γ) : Module.finrank k (T.qObj i ⟶ T.qObj i) = 1 := by
  change Module.finrank k ((T.X i ⟶ T.X i) ⊗[k] (op (T.X i) ⟶ op (T.X i))) = 1
  rw [Module.finrank_tensorProduct, finrank_hom_op,
    (isSimpleObject_iff_finrank _).1 (T.isSimpleObject i)]

/-- The multiplication of `Q` in any pair of bases dual for the trace, as in the source. -/
theorem mul_apply_eq_sum (a b c : Γ) {κ : Type*} [Fintype κ]
    (t : κ → (T.X a ⊗ T.X b ⟶ T.X c)) (t' : κ → (T.X c ⟶ T.X a ⊗ T.X b))
    (ht : IsDualPair (tracePairing (scalarTraceForm k) (T.X a ⊗ T.X b) (T.X c)) t t') :
    (T.canonicalFrobenius.1.mul (a, b) c : T.qObj a ⊗ T.qObj b ⟶ T.qObj c) =
      (PivotalCategoryB.scalarDim k (T.X a) * PivotalCategoryB.scalarDim k (T.X b)) •
        ∑ α, (BoxOp.pair (k := k) (t α) (t' α) : T.qObj a ⊗ T.qObj b ⟶ T.qObj c) :=
  congrArg (_ • ·) (BoxOp.casimir_eq_sum T.isSemisimpleSpherical ht)

/-- The unit of `Q` lives on the member `0`. -/
theorem one_apply_of_ne {r : Γ} (h : r ≠ T.zero) (z) : T.canonicalFrobenius.1.one z r = 0 := by
  change BoxOp.casimir T.isSemisimpleSpherical (𝟙_ C) (T.X r) = 0
  refine BoxOp.casimir_eq_zero _ fun x => ?_
  have h0 := T.isSplittingFamily.eq_zero_of_ne (Ne.symm h) (eqToHom T.X_zero ≫ x)
  simpa using congrArg (eqToHom T.X_zero.symm ≫ ·) h0

/-- `Q` contains the unit object once: the space of morphisms from the unit to it is a line. -/
theorem finrank_unit_hom_canonicalAlgebra :
    Module.finrank k (𝟙_ (DeligneProduct k C Cᵒᵖ) ⟶ T.canonicalAlgebra) = 1 := by
  classical
  have := T.isSemisimpleSpherical.1.finite_hom
  have hop : ∀ X Y : C, Module.Finite k (op X ⟶ op Y) := fun X Y =>
    Module.Finite.equiv
      ({ toFun := fun g => g.op
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl
         invFun := fun f => f.unop
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } : (Y ⟶ X) ≃ₗ[k] (op X ⟶ op Y))
  change Module.finrank k (∀ _ : PUnit, ∀ r : Γ,
    (𝟙_ C ⟶ T.X r) ⊗[k] (op (𝟙_ C) ⟶ op (T.X r))) = 1
  simp only [Module.finrank_pi_fintype, Module.finrank_tensorProduct, finrank_hom_op,
    Fintype.sum_unique]
  rw [Finset.sum_eq_single T.zero]
  · rw [T.X_zero]
    have h1 := (isSimpleObject_iff_finrank (T.X T.zero)).1 (T.isSimpleObject T.zero)
    rw [T.X_zero] at h1
    rw [h1]
  · intro r _ hr
    have : Subsingleton (𝟙_ C ⟶ T.X r) := by
      refine ⟨fun x y => ?_⟩
      have hx : ∀ x : 𝟙_ C ⟶ T.X r, x = 0 := fun x => by
        have h0 := T.isSplittingFamily.eq_zero_of_ne (Ne.symm hr) (eqToHom T.X_zero ≫ x)
        simpa using congrArg (eqToHom T.X_zero.symm ≫ ·) h0
      rw [hx x, hx y]
    rw [Module.finrank_zero_of_subsingleton, Nat.zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

open Classical in
/-- The dimension of `Ξ_R`. -/
theorem finrank_rightTubeAlgebra :
    Module.finrank k T.RightTubeAlgebra =
      ∑ i, ∑ j, ∑ l, Module.finrank k (T.X j ⊗ T.X l ⟶ T.X i ⊗ T.X j) := by
  have := T.isSemisimpleSpherical.1.finite_hom
  have hop : ∀ X Y : Cᵒᵖ, Module.Finite k (X ⟶ Y) := fun X Y =>
    Module.Finite.equiv
      ({ toFun := fun g => g.op
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl
         invFun := fun f => f.unop
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } : (Y.unop ⟶ X.unop) ≃ₗ[k] (X ⟶ Y))
  have hone : ∀ j c, Module.finrank k (𝟙_ C ⊗ T.X j ⟶ T.X c ⊗ 𝟙_ C) =
      if j = c then 1 else 0 := fun j c => by
    rw [← CategoryTheory.IsSplittingFamily.finrank_hom T.isSplittingFamily j c]
    exact (Linear.homCongr k (λ_ (T.X j)) (ρ_ (T.X c))).finrank_eq
  change Module.finrank k (∀ p : Γ × Γ, ∀ q : Γ × Γ,
    (𝟙_ C ⊗ T.X p.2 ⟶ T.X q.1 ⊗ 𝟙_ C) ⊗[k]
      (op (T.X p.1 ⊗ T.X p.2) ⟶ op (T.X q.1 ⊗ T.X q.2))) = _
  simp only [Module.finrank_pi_fintype, Module.finrank_tensorProduct, Fintype.sum_prod_type,
    finrank_hom_op, hone, ite_mul, _root_.one_mul, Nat.zero_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j (fun c _ hc => Finset.sum_eq_zero fun l _ => if_neg (Ne.symm hc))
    (fun h => absurd (Finset.mem_univ _) h)]
  exact Finset.sum_congr rfl fun l _ => if_pos rfl

end TubeSetting



namespace TubeSetting

/-! ### Examples -/

/-- The pointed category of the Klein four group over `ℚ`. -/
abbrev Klein : Type :=
  Pointed (Pointed.trivialBicharacter ℚ (ZMod 2 × ZMod 2))

/-- Its pivotal structure with all dimensions `1`. -/
@[reducible]
def kleinPivotal : PivotalCategoryB Klein :=
  Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ (ZMod 2 × ZMod 2))
    (fun _ => (1 : ℚˣ)) (fun _ _ => (_root_.one_mul 1).symm)

attribute [local instance] kleinPivotal

/-- The Klein four category is a setting, with `√4 = 2`. -/
def kleinSetting : TubeSetting ℚ Klein (ZMod 2 × ZMod 2) where
  isSemisimpleSpherical := SemisimpleSphericalSanity.isSemisimpleSpherical_pointed _ _ _ fun _ => _root_.one_mul 1
  X g := ⟨g⟩
  zero := 0
  X_zero := rfl
  isSimpleObject _ := SemisimpleSphericalSanity.isSimpleObject_pointed _ _
  eq_of_iso _ _ h := h.elim Pointed.deg_eq_of_iso
  exists_iso Y _ := ⟨Y.deg, ⟨Iso.refl _⟩⟩
  lam := 2
  lam_sq _ := by
    rw [Finset.sum_congr rfl fun g _ => by rw [Pointed.scalarDim_pivotalOfCharacter]]
    simp
    norm_num
  lam_ne_zero := two_ne_zero

/-- Its tube algebra has dimension `16`. -/
theorem finrank_tubeAlgebra_klein : Module.finrank ℚ kleinSetting.TubeAlgebra = 16 := by
  rw [finrank_tubeAlgebra]
  change ∑ i, ∑ j, ∑ l, Module.finrank ℚ ((⟨i + j⟩ : Klein) ⟶ ⟨j + l⟩) = 16
  simp only [Pointed.finrank_hom]
  decide

/-- Its right tube algebra has dimension `16`. -/
theorem finrank_rightTubeAlgebra_klein :
    Module.finrank ℚ kleinSetting.RightTubeAlgebra = 16 := by
  rw [finrank_rightTubeAlgebra]
  change ∑ i, ∑ j, ∑ l, Module.finrank ℚ ((⟨j + l⟩ : Klein) ⟶ ⟨i + j⟩) = 16
  simp only [Pointed.finrank_hom]
  decide

/-- The coordinate `a` at every `[i, j, i]`. -/
def kleinCoord (a : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 → ℚ) :
    ∀ i j l, kleinSetting.X i ⊗ kleinSetting.X j ⟶ kleinSetting.X j ⊗ kleinSetting.X l :=
  fun i j l => if h : i = l then Pointed.ofScalar (a i j) (by
    subst h
    exact add_comm i j) else 0

/-- The product of the Klein four tube algebra is half the convolution in the middle index. -/
theorem klein_mul (a b : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 → ℚ) :
    kleinSetting.ofCoords (kleinCoord b) * kleinSetting.ofCoords (kleinCoord a) =
      kleinSetting.ofCoords (kleinCoord fun i j => ∑ m, a i m * b i (j - m) / 2) := by
  classical
  rw [kleinSetting.ofCoords_mul (τ := fun j m n => {_u : Unit // j = m + n})
    (fun _ _ _ h => Pointed.ofScalar 1 h.2) (fun _ _ _ h => Pointed.ofScalar 1 h.2.symm)]
  swap
  · intro j m n
    by_cases h : j = m + n
    · refine ⟨fun x => ?_, fun x => ?_⟩
      · rw [Fintype.sum_subsingleton _ ⟨(), h⟩]
        apply Pointed.hom_ext
        rw [tracePairing_apply, Pointed.scalarTraceForm_pivotalOfCharacter]
        change ((1 : ℚˣ)⁻¹ : ℚˣ) * (Pointed.scalar x * 1) * 1 = Pointed.scalar x
        simp
      · rw [Fintype.sum_subsingleton _ ⟨(), h⟩]
        apply Pointed.hom_ext
        rw [tracePairing_apply, Pointed.scalarTraceForm_pivotalOfCharacter]
        change ((1 : ℚˣ)⁻¹ : ℚˣ) * (1 * Pointed.scalar x) * 1 = Pointed.scalar x
        simp
    · have : IsEmpty {_u : Unit // j = m + n} := ⟨fun u => h u.2⟩
      exact ⟨fun x => by rw [Pointed.eq_zero_of_deg_ne x h]; simp,
        fun x => by rw [Pointed.eq_zero_of_deg_ne x (Ne.symm h)]; simp⟩
  refine congrArg _ (funext fun i => funext fun j => funext fun l => Pointed.hom_ext ?_)
  by_cases hil : i = l
  · subst hil
    simp only [kleinCoord, dif_pos, Pointed.scalar_smul, Pointed.scalar_ofScalar, smul_eq_mul]
    have hsum : ∀ {κ : Type} (s : Finset κ)
        (f : κ → (kleinSetting.X i ⊗ kleinSetting.X j ⟶ kleinSetting.X j ⊗ kleinSetting.X i)),
        Pointed.scalar (∑ x ∈ s, f x) = ∑ x ∈ s, Pointed.scalar (f x) := fun s f =>
      map_sum (AddMonoidHom.mk' (fun g => Pointed.scalar g) fun g g' => Pointed.scalar_add g g') f s
    simp only [hsum, Pointed.scalar_smul, smul_eq_mul, Pointed.scalarDim_pivotalOfCharacter]
    simp [show kleinSetting.lam = 2 from rfl]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_eq_single (j - m), Finset.sum_eq_single i]
    · rw [Fintype.sum_subsingleton _ (⟨(), (add_sub_cancel m j).symm⟩ :
        {_u : Unit // j = m + (j - m)}), dif_pos rfl, dif_pos rfl]
      change 2⁻¹ * (1 * (a i m * (b i (j - m) * 1))) = a i m * b i (j - m) / 2
      ring
    · intro y _ hy
      rw [dif_neg (Ne.symm hy)]
      simp
    · simp
    · intro n _ hn
      have : IsEmpty {_u : Unit // j = m + n} := ⟨fun u => hn (eq_sub_of_add_eq' u.2.symm)⟩
      simp
    · simp
  · have h0 : ∀ g : kleinSetting.X i ⊗ kleinSetting.X j ⟶ kleinSetting.X j ⊗ kleinSetting.X l,
        Pointed.scalar g = 0 := fun g =>
      Pointed.scalar_eq_zero g fun h => hil (add_right_cancel (h.trans (add_comm _ _)))
    rw [h0, h0]

/-- In the Klein four category the scalar is `2` or `-2`. -/
theorem lam_eq_klein (T : TubeSetting ℚ Klein (ZMod 2 × ZMod 2)) : T.lam = 2 ∨ T.lam = -2 := by
  have h : ∑ i, PivotalCategoryB.scalarDim ℚ (T.X i) ^ 2 = 2 ^ 2 := by
    rw [Finset.sum_congr rfl fun g _ => by rw [Pointed.scalarDim_pivotalOfCharacter]]
    simp
    norm_num
  exact sq_eq_sq_iff_eq_or_eq_neg.1 ((T.lam_sq (h ▸ IsSquare.sq 2)).trans h)

/-- The normalisation of `Q` in every setting on the Klein four category. -/
theorem one_comp_counit_klein (T : TubeSetting ℚ Klein (ZMod 2 × ZMod 2)) :
    η[T.canonicalAlgebra] ≫ ε[T.canonicalAlgebra] =
      T.lam • 𝟙 (𝟙_ (DeligneProduct ℚ Klein Kleinᵒᵖ)) :=
  T.one_comp_counit

/-- The left sum in every setting on the Klein four category. -/
theorem yHatL_spec_klein (T : TubeSetting ℚ Klein (ZMod 2 × ZMod 2)) :
    (∀ a, (T.yHatL.X a).2 = op (𝟙_ Klein)) ∧
      ∀ Y, IsSimpleObject ℚ Y → ∃ a, Nonempty (Y ≅ (T.yHatL.X a).1) :=
  T.yHatL_spec

/-- The right sum in every setting on the Klein four category. -/
theorem yHatR_spec_klein (T : TubeSetting ℚ Klein (ZMod 2 × ZMod 2)) :
    (∀ a, (T.yHatR.X a).1 = 𝟙_ Klein) ∧
      ∀ Y, IsSimpleObject ℚ Y → ∃ a, Nonempty (Y ≅ (T.yHatR.X a).2.unop) :=
  T.yHatR_spec

/-- `Ξ_L` is `End(J ŶL J̄)`, with the same morphisms, for every setting on the Klein four
category. -/
theorem exists_mulEquiv_end_corner_klein (T : TubeSetting ℚ Klein (ZMod 2 × ZMod 2)) :
    ∀ A : AlgCat ℚ, A = T.TubeAlgebra →
      ∃ e : A ≃* End (FrobeniusObj.MoritaDualObj.mk T.yHatL
          (FrobeniusObj.cornerUnit T.canonicalAlgebra T.yHatL)
          (FrobeniusObj.moritaComp_one_left T.canonicalAlgebra _)),
        ∀ f, HEq (e f).1 f := by
  rintro A rfl
  obtain ⟨e, he⟩ := T.exists_mulEquiv_end_corner
  exact ⟨e, fun f => heq_of_eq (he f)⟩

/-- `Ξ_R` is `End(J ŶR J̄)`, with the same morphisms, for every setting on the Klein four
category. -/
theorem exists_mulEquiv_end_rightCorner_klein (T : TubeSetting ℚ Klein (ZMod 2 × ZMod 2)) :
    ∀ A : AlgCat ℚ, A = T.RightTubeAlgebra →
      ∃ e : A ≃* End (FrobeniusObj.MoritaDualObj.mk T.yHatR
          (FrobeniusObj.cornerUnit T.canonicalAlgebra T.yHatR)
          (FrobeniusObj.moritaComp_one_left T.canonicalAlgebra _)),
        ∀ f, HEq (e f).1 f := by
  rintro A rfl
  obtain ⟨e, he⟩ := T.exists_mulEquiv_end_rightCorner
  exact ⟨e, fun f => heq_of_eq (he f)⟩

/-- There are no tube algebras for a dimension zero: the pointed category of `ℤ/2` over the
field with two elements has no setting. -/
theorem isEmpty_char_two (Γ : Type) [Fintype Γ] :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter (ZMod 2) (ZMod 2))
      (fun _ => (1 : (ZMod 2)ˣ)) (fun _ _ => (_root_.one_mul 1).symm)
    IsEmpty (TubeSetting (ZMod 2) (Pointed (Pointed.trivialBicharacter (ZMod 2) (ZMod 2))) Γ) := by
  intro _
  refine ⟨fun T => ?_⟩
  have he : Function.Bijective fun i => (T.X i).deg := by
    refine ⟨fun i j h => T.eq_of_iso i j ⟨Pointed.isoOfUnit 1 h⟩, fun g => ?_⟩
    obtain ⟨i, ⟨e⟩⟩ := T.exists_iso ⟨g⟩ (SemisimpleSphericalSanity.isSimpleObject_pointed _ _)
    exact ⟨i, (Pointed.deg_eq_of_iso e).symm⟩
  have h : ∑ i, PivotalCategoryB.scalarDim (ZMod 2) (T.X i) ^ 2 = 0 := by
    rw [Finset.sum_congr rfl fun g _ => by rw [Pointed.scalarDim_pivotalOfCharacter]]
    simp only [inv_one, Units.val_one, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_of_bijective he, ZMod.card, nsmul_eq_mul, _root_.mul_one]
    exact ZMod.natCast_self 2
  exact T.lam_ne_zero (pow_eq_zero_iff two_ne_zero |>.1 ((T.lam_sq (h ▸ IsSquare.zero)).trans h))

/-- The dimension need not have a root in the field: the pointed category of `ℤ/2` over `ℚ`, of
dimension `2`, is a setting for every non-zero scalar, and its tube algebra has dimension `4`. -/
theorem exists_setting_rat (r : ℚ) (hr : r ≠ 0) :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ (ZMod 2))
      (fun _ => (1 : ℚˣ)) (fun _ _ => (_root_.one_mul 1).symm)
    ∃ T : TubeSetting ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) (ZMod 2),
      T.lam = r ∧ ¬ IsSquare (∑ i, PivotalCategoryB.scalarDim ℚ (T.X i) ^ 2) ∧
        Module.finrank ℚ T.TubeAlgebra = 4 := by
  intro _
  have h : ¬ IsSquare (∑ g : ZMod 2, PivotalCategoryB.scalarDim ℚ
      (⟨g⟩ : Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) ^ 2) := by
    rw [Finset.sum_congr rfl fun g _ => by rw [Pointed.scalarDim_pivotalOfCharacter]]
    simp only [inv_one, Units.val_one, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, _root_.mul_one, Rat.isSquare_natCast_iff]
    exact Nat.prime_two.prime.irreducible.not_isSquare
  let T : TubeSetting ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) (ZMod 2) :=
    { isSemisimpleSpherical :=
        SemisimpleSphericalSanity.isSemisimpleSpherical_pointed _ _ _ fun _ => _root_.one_mul 1
      X := fun g => ⟨g⟩
      zero := 0
      X_zero := rfl
      isSimpleObject := fun _ => SemisimpleSphericalSanity.isSimpleObject_pointed _ _
      eq_of_iso := fun _ _ h => h.elim Pointed.deg_eq_of_iso
      exists_iso := fun Y _ => ⟨Y.deg, ⟨Iso.refl _⟩⟩
      lam := r
      lam_sq := fun h' => absurd h' h
      lam_ne_zero := hr }
  refine ⟨T, rfl, h, ?_⟩
  rw [finrank_tubeAlgebra]
  change ∑ i, ∑ j, ∑ l, Module.finrank ℚ
    ((⟨i + j⟩ : Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) ⟶ ⟨j + l⟩) = 4
  simp only [Pointed.finrank_hom]
  decide

/-- Finite-dimensional vector spaces, which have all direct sums, form a setting with `λ = 1`,
and their tube algebra is one-dimensional. -/
theorem exists_setting_vec :
    ∃ (_ : PivotalCategoryB (FGModuleCat.{0} ℚ)) (T : TubeSetting ℚ (FGModuleCat.{0} ℚ) Unit),
      T.lam = 1 ∧ Module.finrank ℚ T.TubeAlgebra = 1 := by
  obtain ⟨P, _⟩ := fgModuleCat_exists_pivotalCategory (K := ℚ)
  have hs : IsSimpleObject ℚ (𝟙_ (FGModuleCat.{0} ℚ)) :=
    (fgModuleCat_bijective_algebraMap_end_iff _).2 (Module.finrank_self ℚ)
  let T : TubeSetting ℚ (FGModuleCat.{0} ℚ) Unit :=
    { isSemisimpleSpherical :=
        (SemisimpleSphericalSanity.isFiniteSemisimpleSpherical_fgModuleCat ℚ).1
      X := fun _ => 𝟙_ _
      zero := ()
      X_zero := rfl
      isSimpleObject := fun _ => hs
      eq_of_iso := fun _ _ _ => rfl
      exists_iso := fun Y hY => by
        have := (SemisimpleSphericalSanity.isSimpleObject_fgModuleCat_iff_simple ℚ Y).1 hY
        exact ⟨(), fgModuleCat_simple_iso Y⟩
      lam := 1
      lam_sq := fun _ => by
        rw [Fintype.sum_unique, fgModuleCat_scalarDim]
        change (1 : ℚ) ^ 2 = ((Module.finrank ℚ ℚ : ℕ) : ℚ) ^ 2
        rw [Module.finrank_self]
        norm_num
      lam_ne_zero := one_ne_zero }
  refine ⟨P, T, rfl, ?_⟩
  rw [finrank_tubeAlgebra]
  simp only [Fintype.sum_unique]
  exact (Linear.homCongr ℚ (λ_ _) (ρ_ _)).finrank_eq.trans
    ((isSimpleObject_iff_finrank _).1 hs)

end TubeSetting

namespace TubeSetting

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {Γ : Type} [Fintype Γ] (T : TubeSetting k C Γ)

/-- The setting with another scalar to normalise by. -/
def withScalar (r : k) (hr : IsSquare (∑ i, PivotalCategoryB.scalarDim k (T.X i) ^ 2) →
    r ^ 2 = ∑ i, PivotalCategoryB.scalarDim k (T.X i) ^ 2) (h0 : r ≠ 0) : TubeSetting k C Γ where
  __ := T
  lam := r
  lam_sq := hr
  lam_ne_zero := h0

section

variable (r : k) (hr : IsSquare (∑ i, PivotalCategoryB.scalarDim k (T.X i) ^ 2) →
  r ^ 2 = ∑ i, PivotalCategoryB.scalarDim k (T.X i) ^ 2) (h0 : r ≠ 0)

/-- Another scalar multiplies the comultiplication of `Q`. -/
theorem comul_withScalar : (T.withScalar r hr h0).canonicalFrobenius.1.comul =
    (T.lam * r⁻¹) • T.canonicalFrobenius.1.comul := by
  have h : T.lam ≠ 0 := T.lam_ne_zero
  funext l p
  exact (congrArg (· • BoxOp.casimir T.isSemisimpleSpherical (T.X l) (T.X p.1 ⊗ T.X p.2))
    (show r⁻¹ * PivotalCategoryB.scalarDim k (T.X l) =
      T.lam * r⁻¹ * (T.lam⁻¹ * PivotalCategoryB.scalarDim k (T.X l)) by field_simp)).trans
    (mul_smul _ _ _)

/-- The vertical composite for another scalar is a multiple. -/
theorem moritaComp_withScalar {X Y Z : DeligneProduct k C Cᵒᵖ}
    (s : X ⊗ T.canonicalAlgebra ⟶ T.canonicalAlgebra ⊗ Y)
    (t : Y ⊗ T.canonicalAlgebra ⟶ T.canonicalAlgebra ⊗ Z) :
    FrobeniusObj.moritaComp (T.withScalar r hr h0).canonicalAlgebra s t =
      (T.lam * r⁻¹) • FrobeniusObj.moritaComp T.canonicalAlgebra s t :=
  moritaComp_of_comul_eq_smul T.canonicalFrobenius.1 (T.withScalar r hr h0).canonicalFrobenius.1
    _ rfl (T.comul_withScalar r hr h0) s t

/-- The tube algebra does not depend on the scalar: a multiple of the identity is an isomorphism
of algebras. -/
theorem exists_algEquiv_withScalar :
    ∃ e : T.TubeAlgebra ≃ₐ[k] (T.withScalar r hr h0).TubeAlgebra,
      ∀ f, (e f).hom = (r * T.lam⁻¹) • f.hom := by
  let L : T.TubeAlgebra ≃ₗ[k] (T.withScalar r hr h0).TubeAlgebra :=
    LinearEquiv.smulOfNeZero k (T.yHatL ⊗ T.canonicalAlgebra ⟶ T.canonicalAlgebra ⊗ T.yHatL)
      (r * T.lam⁻¹) (mul_ne_zero h0 (inv_ne_zero T.lam_ne_zero))
  have h : ∀ f g, L (f * g) = L f * L g := fun f g => by
    have h1 : T.lam ≠ 0 := T.lam_ne_zero
    refine Eq.trans ?_ (T.moritaComp_withScalar r hr h0 _ _).symm
    refine Eq.trans ?_ (congrArg ((T.lam * r⁻¹) • ·)
      (smul_mul_smul_comm (r * T.lam⁻¹) f (r * T.lam⁻¹) g).symm)
    have h2 : r * T.lam⁻¹ = T.lam * r⁻¹ * (r * T.lam⁻¹ * (r * T.lam⁻¹)) := by field_simp
    exact (congrArg (fun c : k => c • (f * g)) h2).trans (mul_smul _ _ _)
  exact ⟨AlgEquiv.ofLinearEquiv L (MulEquiv.map_one { L.toEquiv with map_mul' := h }) h,
    fun _ => rfl⟩

/-- The right tube algebra does not depend on the scalar either. -/
theorem exists_algEquiv_right_withScalar :
    ∃ e : T.RightTubeAlgebra ≃ₐ[k] (T.withScalar r hr h0).RightTubeAlgebra,
      ∀ f, (e f).hom = (r * T.lam⁻¹) • f.hom := by
  let L : T.RightTubeAlgebra ≃ₗ[k] (T.withScalar r hr h0).RightTubeAlgebra :=
    LinearEquiv.smulOfNeZero k (T.yHatR ⊗ T.canonicalAlgebra ⟶ T.canonicalAlgebra ⊗ T.yHatR)
      (r * T.lam⁻¹) (mul_ne_zero h0 (inv_ne_zero T.lam_ne_zero))
  have h : ∀ f g, L (f * g) = L f * L g := fun f g => by
    have h1 : T.lam ≠ 0 := T.lam_ne_zero
    refine Eq.trans ?_ (T.moritaComp_withScalar r hr h0 _ _).symm
    refine Eq.trans ?_ (congrArg ((T.lam * r⁻¹) • ·)
      (smul_mul_smul_comm (r * T.lam⁻¹) f (r * T.lam⁻¹) g).symm)
    have h2 : r * T.lam⁻¹ = T.lam * r⁻¹ * (r * T.lam⁻¹ * (r * T.lam⁻¹)) := by field_simp
    exact (congrArg (fun c : k => c • (f * g)) h2).trans (mul_smul _ _ _)
  exact ⟨AlgEquiv.ofLinearEquiv L (MulEquiv.map_one { L.toEquiv with map_mul' := h }) h,
    fun _ => rfl⟩

end

end TubeSetting

end TensorCat

namespace CategoryTheory

section MathlibAgreement

open MonoidalCategory MonObj

/-- Agreement of `MonObj.IsSeparable` with the source's definition: a monoid object `B` is
separable iff its multiplication `μ : B ⊗ B → B` has a section `s : B → B ⊗ B` (`s ≫ μ = 𝟙`)
that is a map of `B`-bimodules, `B ⊗ B` carrying the left action `α⁻¹ ≫ μ ▷ B` and the right
action `α ≫ B ◁ μ`. -/
theorem isSeparable_agreement {D : Type u} [Category.{v} D] [MonoidalCategory D] (B : D)
    [MonObj B] :
    MonObj.IsSeparable B ↔ ∃ s : B ⟶ B ⊗ B, s ≫ μ[B] = 𝟙 B ∧
      (B ◁ s ≫ (α_ B B B).inv ≫ μ[B] ▷ B = μ[B] ≫ s) ∧
      (s ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B] = μ[B] ≫ s) :=
  Iff.rfl

/-- Agreement of Mathlib's `Bimod A B` and `Bimod.Hom` with the source's `Bimod_C(A, B)` and
`Hom_{A-B}(M, N)`: a morphism `f : M → N` in `C` underlies a morphism of the category
`Bimod A B` iff it is simultaneously a left `A`-module map and a right `B`-module map. -/
theorem bimod_hom_agreement {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon C}
    (M N : Bimod A B) (f : M.X ⟶ N.X) :
    (∃ g : M ⟶ N, (g : Bimod.Hom M N).hom = f) ↔
      (M.actLeft ≫ f = A.X ◁ f ≫ N.actLeft ∧ M.actRight ≫ f = f ▷ B.X ≫ N.actRight) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.left_act_hom, g.right_act_hom⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨f, h₁, h₂⟩, rfl⟩

end MathlibAgreement

end CategoryTheory
