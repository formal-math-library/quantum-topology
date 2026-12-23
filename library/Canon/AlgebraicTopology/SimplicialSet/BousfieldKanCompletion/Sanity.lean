import Canon.AlgebraicTopology.SimplicialSet.BousfieldKanCompletion
import Mathlib.CategoryTheory.Monad.Types

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

namespace CategoryTheory.Monad

variable (R : Type u) [CommRing R]

/-- Over a nontrivial ring there is no affine combination of elements of the empty type. -/
theorem affineCombination_obj_pempty_isEmpty [Nontrivial R] :
    IsEmpty ((affineCombination R).obj PEmpty.{u + 1}) := by
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨g, hg⟩ := f
  rw [Subsingleton.elim g 0, map_zero] at hg
  exact zero_ne_one hg

/-- Over a type with at most one element there is at most one affine combination (`R ∗ = ∗`). -/
theorem affineCombination_obj_subsingleton (S : Type u) [Subsingleton S] :
    Subsingleton ((affineCombination R).obj S) := by
  refine ⟨fun ⟨f, hf⟩ ⟨g, hg⟩ ↦ Subtype.ext (Finsupp.ext fun s ↦ ?_)⟩
  have key : ∀ k : S →₀ R, Finsupp.linearCombination R (fun _ ↦ (1 : R)) k = k s := fun k ↦ by
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_eq_single s (fun b _ hb ↦ absurd (Subsingleton.elim b s) hb)
        (fun _ ↦ zero_smul _ _), smul_eq_mul, mul_one]
  change f s = g s
  rw [← key f, ← key g, hf, hg]

/-- In every monad resolution for the `Option` monad the two cofaces `T X ⇉ T² X` differ:
`δ⁰ = η_{TX}` and `δ¹ = T η_X` disagree on `none`. -/
theorem cosimplicialResolution_option_δ_ne (X : Type u)
    (Y : (ofTypeMonad Option).CosimplicialResolution X) :
    Y.toAugmented.right.δ (n := 0) 0 ≠ Y.toAugmented.right.δ 1 := by
  intro h
  rw [Y.δ_eq, Y.δ_eq] at h
  simp only [Iso.cancel_iso_hom_left, Iso.cancel_iso_inv_right] at h
  have h' := types_congr_hom h (none : Option X)
  change (some none : Option (Option X)) = none at h'
  exact Option.some_ne_none _ h'

/-- In every monad resolution for the `Option` monad the two codegeneracies `T³ X ⇉ T² X` differ:
`σ⁰ = μ_{TX}` and `σ¹ = T μ_X` disagree on `some none`. -/
theorem cosimplicialResolution_option_σ_ne (X : Type u)
    (Y : (ofTypeMonad Option).CosimplicialResolution X) :
    Y.toAugmented.right.σ (n := 1) 0 ≠ Y.toAugmented.right.σ 1 := by
  intro h
  rw [Y.σ_eq, Y.σ_eq] at h
  simp only [Iso.cancel_iso_hom_left, Iso.cancel_iso_inv_right] at h
  have h' := types_congr_hom h (some none : Option (Option (Option X)))
  change (none : Option (Option X)) = some none at h'
  cases h'

/-- For the identity monad every coface of a resolution is an isomorphism (the resolution is
constant at `X`). -/
theorem cosimplicialResolution_id_δ_isIso {C : Type*} [Category* C] (X : C)
    (Y : (Monad.id C).CosimplicialResolution X) (n : ℕ) (i : Fin (n + 2)) :
    IsIso (Y.toAugmented.right.δ i) := by
  have hη (Z : C) : IsIso ((Monad.id C).η.app Z) := (inferInstance : IsIso (𝟙 Z))
  have key : ∀ m j : ℕ, IsIso ((Monad.id C).insertUnit X m j) := by
    intro m
    induction m with
    | zero => intro j; cases j <;> exact hη _
    | succ m ih =>
      intro j
      cases j with
      | zero => exact hη _
      | succ j => exact ih j
  have := key (n + 1) i
  rw [Y.δ_eq]
  infer_instance

/-- The augmentation in degree `1` is `η_X` followed by either coface `T X ⇉ T² X`; in particular
the augmentation `η_X` equalises `δ 0` and `δ 1`. -/
theorem cosimplicialResolution_hom_app_one {C : Type*} [Category* C] {T : Monad C} {X : C}
    (Y : T.CosimplicialResolution X) (i : Fin 2) :
    Y.toAugmented.hom.app ⦋1⦌ = Y.isoLeft.hom ≫ Y.augmentation ≫ Y.toAugmented.right.δ i := by
  have h : 𝟙 _ ≫ _ = _ ≫ Y.toAugmented.right.δ i :=
    Y.toAugmented.hom.naturality (SimplexCategory.δ i)
  rw [Category.id_comp, Y.hom_eq] at h
  simp only [h, CosimplicialResolution.augmentation, Category.assoc]

end CategoryTheory.Monad

namespace SSet

variable (R : Type u) [CommRing R]

/-- The simplicial point with every level `PUnit`. -/
def constPoint : SSet.{u} := (Functor.const _).obj PUnit.{u + 1}

/-- The empty simplicial set. -/
def constEmpty : SSet.{u} := (Functor.const _).obj PEmpty.{u + 1}

/-- `R(∗) = ∗`: every level of `R` applied to the point has at most one simplex. -/
theorem bousfieldKanMonad_obj_constPoint_subsingleton (n : SimplexCategoryᵒᵖ) :
    Subsingleton (((bousfieldKanMonad R).obj constPoint).obj n) :=
  Monad.affineCombination_obj_subsingleton R PUnit

/-- `R ⊗ ∅ = 0`: every level of the free simplicial module on the empty simplicial set is zero. -/
theorem freeSimplicialModule_obj_constEmpty_isZero (n : SimplexCategoryᵒᵖ) :
    IsZero (((freeSimplicialModule R).obj constEmpty).obj n) := by
  have : Subsingleton (PEmpty.{u + 1} →₀ R) := inferInstance
  exact @ModuleCat.isZero_of_subsingleton _ _ _ this

/-- Over a nontrivial ring, level `0` of `R ⊗ Δ⁰` is nonzero (it contains `1 · v` for the
vertex `v`). -/
theorem freeSimplicialModule_obj_stdSimplex_zero_not_isZero [Nontrivial R] :
    ¬ IsZero (((freeSimplicialModule R).obj Δ[0]).obj (op ⦋0⦌)) := fun h ↦ by
  have := ModuleCat.subsingleton_of_isZero h
  exact Finsupp.single_ne_zero.2 one_ne_zero
    (@Subsingleton.elim _ this (Finsupp.single (yonedaEquiv (𝟙 Δ[0])) (1 : R)) 0)

/-- The reduced free simplicial module of `Δ⁰` at its vertex is zero. -/
theorem reducedFreeSimplicialModule_stdSimplex_zero_isZero :
    IsZero (reducedFreeSimplicialModule R Δ[0] (yonedaEquiv (𝟙 Δ[0]))) := by
  have : Epi ((freeSimplicialModule R).map (yonedaEquiv.symm (yonedaEquiv (𝟙 Δ[0])))) := by
    rw [Equiv.symm_apply_apply, CategoryTheory.Functor.map_id]; infer_instance
  exact isZero_cokernel_of_epi _

/-- `H̃_n(Δ⁰; R) = 0` for every `n`. -/
theorem reducedHomology_stdSimplex_zero_isZero (n : ℕ) :
    IsZero (reducedHomology R Δ[0] (yonedaEquiv (𝟙 Δ[0])) n) := by
  have h1 := (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} R)).map_isZero
    (reducedFreeSimplicialModule_stdSimplex_zero_isZero R)
  exact ShortComplex.isZero_homology_of_isZero_X₂
    (hS := (HomologicalComplex.eval _ _ n).map_isZero h1)

/-- The constant simplicial set on `R`. -/
def constRing : SSet.{u} := (Functor.const _).obj R

/-- The map `Δ⁰ ⟶ constRing R` picking `r`. -/
def constRingPt (r : R) : Δ[0] ⟶ constRing R where
  app _ := ↾fun _ ↦ r
  naturality _ _ _ := rfl

/-- The map `S⁰ = Δ⁰ ⨿ Δ⁰ ⟶ constRing R` sending the left vertex to `0` and the right one to `1`. -/
noncomputable def sphereZeroIndicator : (Δ[0] ⨿ Δ[0] : SSet.{u}) ⟶ constRing R :=
  coprod.desc (constRingPt R 0) (constRingPt R 1)

/-- The map `R ⊗ S⁰ ⟶ R` (constant simplicial module) taking the coefficient of the right
vertex. -/
noncomputable def sphereZeroCoeff :
    (freeSimplicialModule R).obj (Δ[0] ⨿ Δ[0]) ⟶ (Functor.const _).obj (ModuleCat.of R R) where
  app n := ModuleCat.freeDesc (M := ModuleCat.of R R) ((sphereZeroIndicator R).app n)
  naturality m n f := ModuleCat.free_hom_ext fun x ↦ by
    change ModuleCat.freeDesc (M := ModuleCat.of R R) ((sphereZeroIndicator R).app n)
      ((ModuleCat.free R).map ((Δ[0] ⨿ Δ[0] : SSet.{u}).map f) (ModuleCat.freeMk x)) =
      ModuleCat.freeDesc (M := ModuleCat.of R R) ((sphereZeroIndicator R).app m)
        (ModuleCat.freeMk x)
    rw [ModuleCat.free_map_apply]
    exact (ModuleCat.freeDesc_apply _ _).trans
      ((types_congr_hom ((sphereZeroIndicator R).naturality f) x).trans
        (ModuleCat.freeDesc_apply (M := ModuleCat.of R R) ((sphereZeroIndicator R).app m) x).symm)

/-- Over a nontrivial ring, `H̃_0(S⁰; R) ≠ 0` for `S⁰ = Δ⁰ ⨿ Δ⁰` based at its left vertex. -/
theorem reducedHomology_sphereZero_zero_not_isZero [Nontrivial R] :
    ¬ IsZero (reducedHomology R (Δ[0] ⨿ Δ[0] : SSet.{u}) (yonedaEquiv coprod.inl) 0) := by
  intro hZ
  set A := reducedFreeSimplicialModule R (Δ[0] ⨿ Δ[0] : SSet.{u}) (yonedaEquiv coprod.inl)
  set K := (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} R)).obj A
  have hτ : (freeSimplicialModule R).map (yonedaEquiv.symm (yonedaEquiv coprod.inl)) ≫
      sphereZeroCoeff R = 0 := by
    rw [Equiv.symm_apply_apply]
    refine NatTrans.ext (funext fun n ↦ ModuleCat.free_hom_ext (R := R) fun x ↦ ?_)
    change ModuleCat.freeDesc (M := ModuleCat.of R R) ((sphereZeroIndicator R).app n)
      ((ModuleCat.free R).map ((coprod.inl : Δ[0] ⟶ (Δ[0] ⨿ Δ[0] : SSet.{u})).app n)
        (ModuleCat.freeMk x)) = 0
    rw [ModuleCat.free_map_apply]
    exact (ModuleCat.freeDesc_apply _ _).trans
      (types_congr_hom (congr_app (coprod.inl_desc (constRingPt R 0) (constRingPt R 1)) n) x)
  let σ : A ⟶ (Functor.const _).obj (ModuleCat.of R R) := cokernel.desc _ _ hτ
  have hex : K.ExactAt 0 := (K.exactAt_iff_isZero_homology 0).2 hZ
  rw [K.exactAt_iff' 1 0 0 (by simp) (by simp)] at hex
  have : Epi (K.d 1 0) := (ShortComplex.exact_iff_epi _ (K.shape 0 0 (by simp))).1 hex
  have hn : ∀ i : Fin 2, A.δ i ≫ σ.app (op ⦋0⦌) = σ.app (op ⦋1⦌) :=
    fun i ↦ (σ.naturality _).trans (Category.comp_id _)
  have hd : K.d 1 0 ≫ σ.app (op ⦋0⦌) = 0 := by
    rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d,
      AlgebraicTopology.AlternatingFaceMapComplex.objD, Preadditive.sum_comp, Fin.sum_univ_two,
      Preadditive.zsmul_comp, Preadditive.zsmul_comp, hn, hn]
    simp
  have h0 : σ.app (op ⦋0⦌) = 0 := (cancel_epi (K.d 1 0)).1 (hd.trans comp_zero.symm)
  have h1 : (sphereZeroCoeff R).app (op ⦋0⦌) = 0 := by
    rw [← cokernel.π_desc _ _ hτ, NatTrans.comp_app]
    exact (congrArg _ h0).trans comp_zero
  have h2 := congrArg (fun g ↦ g (ModuleCat.freeMk
    ((coprod.inr : Δ[0] ⟶ (Δ[0] ⨿ Δ[0] : SSet.{u})).app _ (yonedaEquiv (𝟙 Δ[0]))))) h1
  change ModuleCat.freeDesc (M := ModuleCat.of R R) ((sphereZeroIndicator R).app _) _ = 0 at h2
  exact one_ne_zero (α := R) (((types_congr_hom (congr_app (coprod.inr_desc (constRingPt R 0)
    (constRingPt R 1)) (op ⦋0⦌)) (yonedaEquiv (𝟙 Δ[0]))).symm.trans
      (ModuleCat.freeDesc_apply (M := ModuleCat.of R R) ((sphereZeroIndicator R).app (op ⦋0⦌))
        ((coprod.inr : Δ[0] ⟶ (Δ[0] ⨿ Δ[0] : SSet.{u})).app _ (yonedaEquiv (𝟙 Δ[0])))).symm).trans
      h2)

/-- Over the zero ring, `R_∞ X` has at most one simplex in each degree. -/
theorem bousfieldKanCompletion_subsingleton [Subsingleton R] {X : SSet.{u}}
    (Y : (bousfieldKanMonad R).CosimplicialResolution X) (m : ℕ) :
    Subsingleton ((bousfieldKanCompletion R Y) _⦋m⦌) := by
  have hT : ∀ (Z : SSet.{u}) (k : SimplexCategoryᵒᵖ),
      Subsingleton (((bousfieldKanMonad R).obj Z).obj k) :=
    fun Z k ↦ ⟨fun a b ↦ Subtype.ext (Finsupp.ext fun _ ↦ Subsingleton.elim _ _)⟩
  have hmap : ∀ (A : SSet.{u}) (j : SimplexCategory) (f g : A ⟶ Y.toAugmented.right.obj j),
      f = g := by
    intro A j f g
    rw [← cancel_mono (Y.iso j.len).hom]
    ext k a
    exact (hT _ k).elim _ _
  refine ⟨fun s t ↦ yonedaEquiv.symm.injective ?_⟩
  exact end_.hom_ext fun j ↦ MonoidalClosed.uncurry_injective (hmap _ j _ _)

/-- Over a nontrivial ring, `R_∞ ∅ = ∅`: the completion of the empty simplicial set has no
simplices. -/
theorem bousfieldKanCompletion_constEmpty_isEmpty [Nontrivial R]
    (Y : (bousfieldKanMonad R).CosimplicialResolution constEmpty) (m : ℕ) :
    IsEmpty ((bousfieldKanCompletion R Y) _⦋m⦌) := by
  refine ⟨fun s ↦ ?_⟩
  let g : Δ[m] ⟶ (ihom Δ[0]).obj (Y.toAugmented.right.obj ⦋0⦌) :=
    yonedaEquiv.symm s ≫ end_.π _ ⦋0⦌
  let e := yonedaEquiv (CartesianMonoidalCategory.lift
    (SSet.stdSimplex.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0)) (𝟙 Δ[m]) ≫
      MonoidalClosed.uncurry g ≫ (Y.iso 0).hom)
  exact (Monad.affineCombination_obj_pempty_isEmpty R).false e

/-- The `0`-th end projection of `φ : X ⟶ R_∞ X` is the curried augmentation `X ⟶ (RX)^{Δ⁰}`. -/
theorem toBousfieldKanCompletion_π_zero {X : SSet.{u}}
    (Y : (bousfieldKanMonad R).CosimplicialResolution X) :
    toBousfieldKanCompletion R Y ≫ end_.π _ ⦋0⦌ =
      MonoidalClosed.curry (CartesianMonoidalCategory.snd _ _ ≫ Y.augmentation) := by
  refine (end_.lift_π _ _ _).trans ?_
  rw [Y.hom_eq, Iso.inv_hom_id_assoc]
  rfl

end SSet

namespace CategoryTheory.Monad.OptionResolution

/-- The maybe monad `X ↦ X ⊔ {∗}` on `Type`: unit `some`, multiplication `join`. -/
abbrev maybe : Monad Type := ofTypeMonad Option

variable (X : Type)

/-- The cosimplicial type `[n] ↦ [n] ⊔ X`, a monotone map acting on the vertices. -/
def maybeRes : CosimplicialObject Type where
  obj n := Fin (n.len + 1) ⊕ X
  map f := ↾Sum.map f.toOrderHom _root_.id
  map_id _ := by ext (k | x) <;> rfl
  map_comp _ _ := by ext (k | x) <;> rfl

/-- The augmented cosimplicial type `X → [•] ⊔ X`, augmented by the inclusion of `X`. -/
def maybeAug : CosimplicialObject.Augmented Type where
  left := X
  right := maybeRes X
  hom := { app _ := ↾Sum.inr, naturality _ _ _ := rfl }

/-- `Optionⁿ X → Fin n ⊕ X`: the point added at depth `k` (from the outside) goes to `k`. -/
def flat (n : ℕ) (b : maybe.powObj X n) : Fin n ⊕ X :=
  match n, b with
  | 0, x => Sum.inr x
  | n + 1, b => Option.elim (α := maybe.powObj X n) b (Sum.inl 0)
      (fun b' => Sum.map Fin.succ _root_.id (flat n b'))

/-- `Fin n ⊕ X → Optionⁿ X`, the inverse of `flat`. -/
def unflat (n : ℕ) (p : Fin n ⊕ X) : maybe.powObj X n :=
  match n, p with
  | 0, Sum.inr x => x
  | 0, Sum.inl k => k.elim0
  | n + 1, Sum.inl ⟨0, _⟩ => (none : Option (maybe.powObj X n))
  | n + 1, Sum.inl ⟨k + 1, h⟩ =>
      (some (unflat n (Sum.inl ⟨k, Nat.lt_of_succ_lt_succ h⟩)) : Option (maybe.powObj X n))
  | n + 1, Sum.inr x => (some (unflat n (Sum.inr x)) : Option (maybe.powObj X n))

/-- `flat` is a left inverse of `unflat`. -/
theorem flat_unflat (n : ℕ) (p : Fin n ⊕ X) : flat X n (unflat X n p) = p :=
  match n, p with
  | 0, Sum.inr _ => rfl
  | 0, Sum.inl k => k.elim0
  | n + 1, Sum.inl ⟨0, _⟩ => rfl
  | n + 1, Sum.inl ⟨k + 1, h⟩ => by
    change Sum.map Fin.succ _root_.id (flat X n (unflat X n (Sum.inl ⟨k, _⟩))) = _
    rw [flat_unflat n]
    rfl
  | n + 1, Sum.inr x => by
    change Sum.map Fin.succ _root_.id (flat X n (unflat X n (Sum.inr x))) = _
    rw [flat_unflat n]
    rfl

/-- `unflat` is a left inverse of `flat`. -/
theorem unflat_flat (n : ℕ) (b : maybe.powObj X n) : unflat X n (flat X n b) = b :=
  match n, b with
  | 0, _ => rfl
  | n + 1, b => by
    match b with
    | (none : Option (maybe.powObj X n)) => rfl
    | some b' =>
      have ih := unflat_flat n b'
      change unflat X (n + 1) (Sum.map Fin.succ _root_.id (flat X n b')) = some b'
      rcases hb : flat X n b' with ⟨k, hk⟩ | x
      · rw [hb] at ih
        exact congrArg some ih
      · rw [hb] at ih
        exact congrArg some ih

open Simplicial in
/-- `Optionⁿ⁺¹ X ≅ [n] ⊔ X`. -/
def maybeIso (n : ℕ) : (maybeRes X).obj ⦋n⦌ ≅ maybe.powObj X (n + 1) :=
  Equiv.toIso ⟨unflat X (n + 1), flat X (n + 1), fun p => flat_unflat X (n + 1) p,
    fun b => unflat_flat X (n + 1) b⟩

/-- Under `flat`, the coface `Tⁱ η` acts on the added points as `Fin.succAbove i`. -/
theorem flat_insertUnit (n i : ℕ) (hi : i < n + 1) (b : maybe.powObj X n) :
    flat X (n + 1) (maybe.insertUnit X n i b) =
      Sum.map (Fin.succAbove ⟨i, hi⟩) _root_.id (flat X n b) :=
  match n, i, hi, b with
  | n, 0, _, b => by
    rw [Monad.insertUnit.eq_1]
    change Sum.map Fin.succ _root_.id (flat X n b) = _
    rw [Fin.zero_eta, Fin.succAbove_zero]
  | 0, _ + 1, hi, _ => absurd hi (by omega)
  | n + 1, i + 1, hi, b => by
    rw [Monad.insertUnit.eq_3]
    match b with
    | (none : Option (maybe.powObj X n)) =>
      change Sum.inl 0 = Sum.inl ((Fin.succ ⟨i, by omega⟩).succAbove 0)
      rw [Fin.succ_succAbove_zero]
    | some b' =>
      change Sum.map Fin.succ _root_.id (flat X (n + 1) (maybe.insertUnit X n i b')) =
        Sum.map (Fin.succ ⟨i, by omega⟩).succAbove _root_.id
          (Sum.map Fin.succ _root_.id (flat X n b'))
      rw [flat_insertUnit n i (by omega) b']
      rcases flat X n b' with k | x
      · exact congrArg Sum.inl (Fin.succ_succAbove_succ _ k).symm
      · rfl

/-- Under `flat`, the codegeneracy `Tⁱ μ` acts on the added points as `Fin.predAbove i`. -/
theorem flat_multiplyAt (n i : ℕ) (hi : i < n + 1) (b : maybe.powObj X (n + 2)) :
    flat X (n + 1) (maybe.multiplyAt X n i b) =
      Sum.map (Fin.predAbove ⟨i, hi⟩) _root_.id (flat X (n + 2) b) :=
  match n, i, hi, b with
  | n, 0, _, b => by
    rw [Fin.zero_eta, Monad.multiplyAt.eq_1]
    match b with
    | (none : Option (Option (maybe.powObj X n))) =>
      change Sum.inl 0 = Sum.inl ((0 : Fin (n + 1)).predAbove 0)
      rw [Fin.predAbove_right_zero]
    | some (none : Option (maybe.powObj X n)) =>
      change Sum.inl 0 = Sum.inl ((0 : Fin (n + 1)).predAbove (Fin.succ 0))
      rw [Fin.predAbove_zero_succ]
    | some (some c) =>
      change Sum.map Fin.succ _root_.id (flat X n c) =
        Sum.map (Fin.predAbove 0) _root_.id
          (Sum.map Fin.succ _root_.id (Sum.map Fin.succ _root_.id (flat X n c)))
      rcases flat X n c with k | x
      · exact congrArg Sum.inl Fin.predAbove_zero_succ.symm
      · rfl
  | 0, _ + 1, hi, _ => absurd hi (by omega)
  | n + 1, i + 1, hi, b => by
    rw [Monad.multiplyAt.eq_3]
    match b with
    | (none : Option (maybe.powObj X (n + 2))) =>
      change Sum.inl 0 = Sum.inl ((Fin.succ ⟨i, by omega⟩).predAbove 0)
      rw [Fin.predAbove_right_zero]
    | some b' =>
      change Sum.map Fin.succ _root_.id (flat X (n + 1) (maybe.multiplyAt X n i b')) =
        Sum.map (Fin.succ ⟨i, by omega⟩).predAbove _root_.id
          (Sum.map Fin.succ _root_.id (flat X (n + 2) b'))
      rw [flat_multiplyAt n i (by omega) b']
      rcases flat X (n + 2) b' with k | x
      · exact congrArg Sum.inl (Fin.succ_predAbove_succ _ k).symm
      · rfl

/-- The monad resolution `X → [•] ⊔ X` of `X` for the maybe monad on `Type`. -/
def maybeResolution : maybe.CosimplicialResolution X where
  toAugmented := maybeAug X
  iso := maybeIso X
  isoLeft := Iso.refl X
  δ_eq n i := by
    ext p
    change Sum.map (SimplexCategory.δ i).toOrderHom _root_.id (p : Fin (n + 1) ⊕ X) =
      flat X (n + 2) (maybe.insertUnit X (n + 1) i (unflat X (n + 1) p))
    rw [flat_insertUnit X (n + 1) i i.isLt]
    exact (congrArg (Sum.map (Fin.succAbove i) _root_.id) (flat_unflat X (n + 1) p)).symm
  σ_eq n i := by
    ext p
    change Sum.map (SimplexCategory.σ i).toOrderHom _root_.id (p : Fin (n + 2) ⊕ X) =
      flat X (n + 1) (maybe.multiplyAt X n i (unflat X (n + 2) p))
    rw [flat_multiplyAt X n i i.isLt]
    exact (congrArg (Sum.map (Fin.predAbove i) _root_.id) (flat_unflat X (n + 2) p)).symm
  hom_eq := by
    ext x
    change Sum.inr x = flat X 1 (some x)
    rfl

end CategoryTheory.Monad.OptionResolution

namespace CategoryTheory.Monad

/-- The monad resolution `Bool → Option Bool ⇉ Option² Bool ⋯` of `X = Bool` for the maybe monad
`X ↦ X ⊔ {∗}` on types, in the form `[n] ↦ [n] ⊔ Bool`; the cofaces `Tⁱ η` and codegeneracies
`Tⁱ μ` act on the added points as `δ i` and `σ i` act on vertices. Its two cofaces
`T X ⇉ T² X` differ (`cosimplicialResolution_option_δ_ne`).
Original citation: Riehl, Categorical Homotopy Theory, p. 199-200.
See more: Bousfield, Cosimplicial resolutions and homotopy spectral sequences in model categories,
arXiv:math/0312531, §7.1 (the monad resolution); Riehl, Verity, Homotopy coherent adjunctions and
the formal theory of monads, arXiv:1310.8279.
Catalogue: ht-con-cosimplicial-resolution-associated-to-a-monad. -/
def optionBool_prepWitness : OptionResolution.maybe.CosimplicialResolution Bool :=
  OptionResolution.maybeResolution Bool

end CategoryTheory.Monad

