import Canon.AlgebraicTopology.Spectrum.Symmetric.NaiveToTrue

open CategoryTheory Limits Equiv FinInjOmega InjectionMonoid Opposite

noncomputable section
attribute [local instance high] Rep.hV2
universe w v u

namespace SymmetricSpectrum.NaiveToTrueSanity

/-- `π^0 𝕊`, `π_n Sⁿ = ℤ` with identity stabilisations and `γ_* = sgn(γ)`. -/
def signLevels : LevelHomotopy.{0} where
  levels := (Functor.const ℕ).obj (AddCommGrpCat.of ℤ)
  act _ :=
    { toFun σ := ((Perm.sign σ : ℤˣ) : ℤ) • LinearMap.id
      map_one' := by
        ext
        simp only [Functor.const_obj_obj, Perm.sign_one, Units.val_one,
          ← Module.End.one_eq_id, one_smul]
      map_mul' σ τ := by
        ext
        simp only [Functor.const_obj_obj, Perm.sign_mul, Units.val_mul,
          ← Module.End.one_eq_id, mul_smul, zsmul_eq_mul, mul_one] }
  act_map _ σ γ _ x := by
    show ((Perm.sign γ : ℤˣ) : ℤ) • x = ((Perm.sign γ * Perm.sign σ : ℤˣ) : ℤ) •
      (((Perm.sign σ : ℤˣ) : ℤ) • x)
    rw [smul_smul, ← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one]

/-- `sgn(γ) γ_* ι^{m-n}` depends only on `γ` restricted to `{1, …, n}`. -/
theorem sign_act_indep (D : LevelHomotopy.{0}) {n m : ℕ} (h : n ≤ m) (γ γ' : Perm (Fin m))
    (hγ : ∀ j, γ (Fin.castLE h j) = γ' (Fin.castLE h j)) (x : D.levels.obj n) :
    ((Perm.sign γ' : ℤˣ) : ℤ) • D.act m γ' (D.levels.map (homOfLE h) x) =
      ((Perm.sign γ : ℤˣ) : ℤ) • D.act m γ (D.levels.map (homOfLE h) x) := by
  obtain ⟨τ, rfl⟩ : ∃ τ, γ' = γ * τ := ⟨γ⁻¹ * γ', by rw [mul_inv_cancel_left]⟩
  have hτ := D.act_map h 1 τ (fun j => γ.injective (hγ j).symm) x
  simp only [map_one, Module.End.one_apply, mul_one] at hτ
  rw [Perm.sign_mul, map_mul, Module.End.mul_apply, hτ]
  simp only [map_zsmul, smul_smul, ← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one]

/-- `π^0 𝕊` (`π_n Sⁿ = ℤ`, `Σₙ` acting by sign, `ι = id`) is the constant `I`-functor
`ℤ`: every `α_*` is the identity, the sign of `γ` cancelling the sign of `γ_*`.
Catalogue: ht-con-i-functor-k-x-associated-to-a-symmetric-spectrum. -/
theorem iFunctor_sphere_map {p q : FinitePart} (α : p ⟶ q) (x : signLevels.iFunctor.obj p) :
    signLevels.iFunctor.map α x = x := by
  have e : signLevels.iFunctor.map α x =
      ((Perm.sign (LevelHomotopy.extendingPerm α.hom
          (Fin.le_of_embedding α.hom)).1 : ℤˣ) : ℤ) •
        ((Perm.sign (LevelHomotopy.extendingPerm α.hom
          (Fin.le_of_embedding α.hom)).1 : ℤˣ) : ℤ) • x := rfl
  rw [e, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

/-- Characterisation: `α_*(x) = sgn(γ) γ_*(ι^{m-n} x)` for EVERY `γ ∈ Σₘ` extending `α`.
Catalogue: ht-con-i-functor-k-x-associated-to-a-symmetric-spectrum. -/
theorem iFunctor_map_ofEmb (D : LevelHomotopy.{0}) {n m : ℕ} (e : Fin n ↪ Fin m) (h : n ≤ m)
    (γ : Perm (Fin m)) (hγ : ∀ j, γ (Fin.castLE h j) = e j) (x : D.levels.obj n) :
    D.iFunctor.map (FinitePart.ofEmb e) x =
      ((Perm.sign γ : ℤˣ) : ℤ) • D.act m γ (D.levels.map (homOfLE h) x) :=
  sign_act_indep D h γ (LevelHomotopy.extendingPerm e (Fin.le_of_embedding e)).1
    (fun j => (hγ j).trans ((LevelHomotopy.extendingPerm e (Fin.le_of_embedding e)).2 j).symm) x

/-- Characterisation: on `σ ∈ Σₙ = I(n, n)`, `σ_*(x) = sgn(σ) · σ(x)`.
Catalogue: ht-con-i-functor-k-x-associated-to-a-symmetric-spectrum. -/
theorem iFunctor_map_perm (D : LevelHomotopy.{0}) {n : ℕ} (σ : Perm (Fin n))
    (x : D.levels.obj n) :
    (D.iFunctor.map (X := n) (Y := n) (InducedCategory.homMk σ.toEmbedding)).hom x =
      ((Perm.sign σ : ℤˣ) : ℤ) • D.act n σ x := by
  have hx : (D.levels.map (homOfLE (le_refl n))).hom x = x := by
    have h1 : (homOfLE (le_refl n) : n ⟶ n) = 𝟙 n := Subsingleton.elim _ _
    rw [h1, CategoryTheory.Functor.map_id]
    rfl
  refine (iFunctor_map_ofEmb D σ.toEmbedding le_rfl σ (fun j => ?_) x).trans ?_
  · simp only [Fin.castLE_refl, Function.Embedding.coeFn_mk]
  · rw [hx]

/-- Characterisation: on the inclusion `n → m`, `α_*` is the iterated stabilisation `ι^{m-n}`.
Catalogue: ht-con-i-functor-k-x-associated-to-a-symmetric-spectrum. -/
theorem iFunctor_map_incl (D : LevelHomotopy.{0}) {n m : ℕ} (h : n ≤ m) (x : D.levels.obj n) :
    (D.iFunctor.map (inclusions.map (homOfLE h))).hom x = (D.levels.map (homOfLE h)).hom x := by
  refine (iFunctor_map_ofEmb D (Fin.castLEEmb h) h 1 (fun j => rfl) x).trans ?_
  simp only [Units.val_one, map_one, homOfLE_leOfHom, Module.End.one_apply, one_smul]
  rfl

section Actions
variable {C : Type u} [Category.{v} C] {S : HomotopySetting.{0} C} (P : LevelSetting S) (k : ℤ)

/-- Degenerate case: `(π^k X)(n) = 0` when `k + n < 2`.
Catalogue: ht-con-i-functor-k-x-associated-to-a-symmetric-spectrum. -/
theorem levelSetting_iFunctor_obj_subsingleton (X : C) (n : ℕ) (hn : k + n < 2) :
    Subsingleton ((P.iFunctor k X).obj n) :=
  P.subsingleton k X n hn

/-- Characterisation: the internal action on `colim_{n∈N} π̂_k H(n)` restricts on each
`π̂_k H(n)` to the `M`-action of Construction 8.2.
Catalogue: ht-con-internal-and-external-m-actions-on-the-colimit-of-k-h-n-and. -/
theorem colimitModule_internal (H : FinitePart ⥤ C) (n : ℕ) (f : InjectionMonoid)
    (x : (P.homotopy k (H.obj (inclusions.obj n))).naive) :
    (P.colimitModule k H).V.ρ f ((colimit.ι (inclusions ⋙ H ⋙ P.naiveRep k) n).hom x) =
      (colimit.ι (inclusions ⋙ H ⋙ P.naiveRep k) n).hom
        ((P.action k (H.obj (inclusions.obj n))).ρ f x) :=
  (Rep.hom_comm_apply (colimit.ι (inclusions ⋙ H ⋙ P.naiveRep k) n) f x).symm

/-- For a constant `I`-spectrum `H = const X` the external action is trivial.
Catalogue: ht-con-internal-and-external-m-actions-on-the-colimit-of-k-h-n-and. -/
theorem colimitModule_const_ρ (X : C) (f : InjectionMonoid) :
    (P.colimitModule k ((Functor.const FinitePart).obj X)).ρ f = 𝟙 _ := by
  have key : ∀ a b : ℕ, a ≤ b →
      colimit.ι (inclusions ⋙ (Functor.const FinitePart).obj X ⋙ P.naiveRep k) a =
        colimit.ι (inclusions ⋙ (Functor.const FinitePart).obj X ⋙ P.naiveRep k) b :=
    fun a b h => by
      rw [← colimit.w _ (homOfLE h)]
      simp only [Functor.comp_obj, Functor.const_obj_obj, homOfLE_leOfHom, Functor.comp_map,
        Functor.const_obj_map, CategoryTheory.Functor.map_id, Category.id_comp]
  have key' : ∀ a b : ℕ,
      colimit.ι (inclusions ⋙ (Functor.const FinitePart).obj X ⋙ P.naiveRep k) a =
        colimit.ι (inclusions ⋙ (Functor.const FinitePart).obj X ⋙ P.naiveRep k) b :=
    fun a b => (key a (max a b) (le_max_left _ _)).trans (key b (max a b) (le_max_right _ _)).symm
  apply colimit.hom_ext
  intro n
  simp only [LevelSetting.colimitModule, InjectionMonoid.colimitAction]
  refine (colimit.ι_desc _ _).trans ?_
  simp only [Functor.comp_obj, Functor.const_obj_obj, Functor.comp_map, Functor.const_obj_map,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  exact key' _ _

/-- For a constant `I`-spectrum `H = const X` the diagonal action is the internal action
(the external one being trivial).
Catalogue: ht-con-internal-and-external-m-actions-on-the-colimit-of-k-h-n-and. -/
theorem diagonalAction_const (X : C) (f : InjectionMonoid) :
    P.diagonalAction k ((Functor.const FinitePart).obj X) f =
      (P.colimitModule k ((Functor.const FinitePart).obj X)).V.ρ f := by
  ext v
  change (P.colimitModule k ((Functor.const FinitePart).obj X)).V.ρ f
      (((P.colimitModule k ((Functor.const FinitePart).obj X)).ρ f).hom v) = _
  rw [colimitModule_const_ρ]
  rfl

/-- Characterisation: (8.35) sends the class of `x ∈ π_{k+n} H(n)ₙ` to the image of its class
in `π̂_k H(n)`.
Catalogue: ht-con-internal-and-external-m-actions-on-the-colimit-of-k-h-n-and. -/
theorem diagonalComparison_ι (H : FinitePart ⥤ C) (n : ℕ) (x : (P.diagonalLevels k H).obj n) :
    (P.diagonalComparison k H).hom ((colimit.ι (P.diagonalLevels k H) n).hom x) =
      Rep.Hom.hom (colimit.ι (inclusions ⋙ H ⋙ P.naiveRep k) n)
        ((colimit.ι (P.homotopy k (H.obj n)).levels n).hom x) := by
  change ((colimit.ι (P.diagonalLevels k H) n ≫ P.diagonalComparison k H).hom x) = _
  simp only [LevelSetting.diagonalComparison]
  exact ConcreteCategory.congr_hom (colimit.ι_desc _ _) x

end Actions

section Relative
variable {C : Type u} [Category.{w} C] (S : HomotopySetting.{w} C)

/-- Degenerate case: relative to the empty class, `π_k^∅ A = 0`.
Catalogue: ht-def-homotopy-group-relative-to-a-class-c. -/
theorem relativeHomotopyGroup_bot_subsingleton (k : ℤ) (A : C) :
    Subsingleton (S.RelativeHomotopyGroup ⊥ k A) :=
  ⟨fun _ _ => NatTrans.ext (funext fun X => False.elim X.property)⟩

/-- Evaluation `π_k^𝒞 A → π̂_k A` at the class of `𝟙 A`, for `A ∈ 𝒞`. -/
def evalId (k : ℤ) {𝒞 : ObjectProperty C} {A : C} (hA : 𝒞 A)
    (τ : S.RelativeHomotopyGroup 𝒞 k A) : (S.naive k).obj A :=
  (τ.app ⟨A, hA⟩).hom (FreeAbelianGroup.of (𝟙 A))

/-- Test (Yoneda): for `A ∈ 𝒞`, evaluation at `[𝟙 A]` is a bijection `π_k^𝒞 A ≅ π̂_k A`.
Catalogue: ht-def-homotopy-group-relative-to-a-class-c. -/
theorem evalId_bijective (k : ℤ) {𝒞 : ObjectProperty C} {A : C} (hA : 𝒞 A) :
    Function.Bijective (evalId S k hA) := by
  constructor
  · intro x y hxy
    apply NatTrans.ext
    funext Y
    apply AddCommGrpCat.hom_ext
    apply FreeAbelianGroup.lift_ext
    intro g
    have hg : (FreeAbelianGroup.of (𝟙 A ≫ g) : FreeAbelianGroup (A ⟶ Y.obj)) =
        FreeAbelianGroup.of g := by
      rw [Category.id_comp]
    have nat : ∀ z : S.RelativeHomotopyGroup 𝒞 k A, (z.app Y).hom (FreeAbelianGroup.of g) =
        ((S.naive k).map g).hom ((z.app ⟨A, hA⟩).hom (FreeAbelianGroup.of (𝟙 A))) := by
      intro z
      rw [← hg]
      exact ConcreteCategory.congr_hom (z.naturality
        (ObjectProperty.homMk g : (⟨A, hA⟩ : 𝒞.FullSubcategory) ⟶ Y))
        (FreeAbelianGroup.of (𝟙 A))
    exact (nat x).trans ((congrArg (AddCommGrpCat.Hom.hom ((S.naive k).map g)) hxy).trans
      (nat y).symm)
  · intro z
    refine ⟨{ app := fun Y => AddCommGrpCat.ofHom
                (FreeAbelianGroup.lift (fun g : A ⟶ Y.obj => ((S.naive k).map g).hom z))
              naturality := ?_ }, ?_⟩
    · intro Y Y' φ
      apply AddCommGrpCat.hom_ext
      apply FreeAbelianGroup.lift_ext
      intro g
      change (FreeAbelianGroup.lift (fun g : A ⟶ Y'.obj => ((S.naive k).map g).hom z))
          (FreeAbelianGroup.map (fun g' : A ⟶ Y.obj => g' ≫ φ.hom) (FreeAbelianGroup.of g)) =
        ((S.naive k).map φ.hom).hom
          ((FreeAbelianGroup.lift (fun g : A ⟶ Y.obj => ((S.naive k).map g).hom z))
            (FreeAbelianGroup.of g))
      rw [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of, CategoryTheory.Functor.map_comp, AddCommGrpCat.hom_comp,
        AddMonoidHom.comp_apply]
    · change (FreeAbelianGroup.lift (fun g : A ⟶ A => ((S.naive k).map g).hom z))
          (FreeAbelianGroup.of (𝟙 A)) = z
      rw [FreeAbelianGroup.lift_apply_of, CategoryTheory.Functor.map_id]
      rfl

end Relative

section Semistable
variable (S : HomotopySetting.{u} SSet.SymmetricSpectrum.{u})

/-- For `A` with `c : π̂_l A → π_l A` an isomorphism in every degree (semistable, by
Theorem 8.25 (iv)), evaluation at `[𝟙 A]` is a bijection `π_k^{sS} A ≅ π̂_k A`.
Catalogue: ht-def-homotopy-group-relative-to-semistable-symmetric-spectra-of-s. -/
theorem semistableHomotopyGroup_eval_bijective (k : ℤ) (A : SSet.SymmetricSpectrum.{u})
    (hA : ∀ l, IsIso ((S.comparison l).app A)) :
    Function.Bijective fun τ : SSet.SymmetricSpectrum.SemistableHomotopyGroup S k A =>
      (τ.app ⟨A, hA⟩).hom (FreeAbelianGroup.of (𝟙 A)) :=
  evalId_bijective S k (𝒞 := fun X => ∀ l, IsIso ((S.comparison l).app X)) hA

/-- Non-degeneracy: every Ω-spectrum lies in the class of `SemistableHomotopyGroup`.
Catalogue: ht-def-homotopy-group-relative-to-semistable-symmetric-spectra-of-s. -/
theorem isOmegaSpectrum_le_semistable :
    S.IsOmegaSpectrum ≤ (fun X => ∀ l, IsIso ((S.comparison l).app X)) := fun X hX l =>
  S.isIso_naive l (S.η.app X) (S.stableEquivalence_η X) hX (S.isOmegaSpectrum_Q X)

end Semistable

end SymmetricSpectrum.NaiveToTrueSanity
