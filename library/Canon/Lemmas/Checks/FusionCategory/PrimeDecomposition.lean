/-
The prime decomposition of a modular category.
-/
import Canon.Lemmas.TensorCat.CentralizerCharge
import Canon.Lemmas.TensorCat.FreeMod.CentralFactorization
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.ModularDeligneProduct
import Canon.Lemmas.TensorCat.ProdBraided
import Canon.TensorCat.Prime

/-!
# Müger's prime decomposition of a modular category

Let `C` be a modular category over an algebraically closed field.  By Müger's factorization
theorem `C` is the direct product of a modular subcategory and its centralizer.  Since `C` has
finitely many classes of simple objects, it is a finite direct product of prime modular categories
(Müger, *On the structure of modular categories*, Theorem 4.5).

* `isPrimeSubcategory_iff`: a modular subcategory is a prime modular category when it is not trivial
  and every modular subcategory of `C` in it is trivial or all of it.
* `exists_prime_decomposition`: `C` is a product of prime modular subcategories.
* `range_eq_setOf_isPrimeSubcategory`: when the unit object is the only invertible simple object,
  the factors are all the prime modular subcategories of `C`, so the decomposition is unique
  (Remark 4.6 there).
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace Checks.PrimeDecomposition

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-! ### Modular subcategories of modular subcategories -/

/-- A modular category is a modular subcategory of itself. -/
theorem isModularSubcategory_top (hθ : IsModular k θ) : IsModularSubcategory k θ ⊤ := by
  have h : (𝟭 C).essImage = ⊤ := top_unique fun X _ => ⟨X, ⟨Iso.refl X⟩⟩
  exact h ▸ isModularSubcategory_essImage (𝟭 C) hθ fun X => rfl

/-- A modular subcategory of `C` that is contained in a subcategory `D` is a modular subcategory
of `D`. -/
theorem isModularSubcategory_inverseImage {P D : ObjectProperty C}
    (hP : IsModularSubcategory k θ P) [D.IsMonoidal] (hD : ∀ X : C, D X → D Xᘁ) (h : P ≤ D) :
    letI := D.rightRigidFullSubcategory hD
    IsModularSubcategory k (restrictTwist D θ) (P.inverseImage D.ι) := by
  let _ := D.rightRigidFullSubcategory hD
  obtain ⟨hPt, hPd, hPm⟩ := (isModularSubcategory_iff_isThickMonoidal k θ P).1 hP
  let _ := P.rightRigidFullSubcategory hPd
  have h1 : (ObjectProperty.ιOfLE h).essImage = P.inverseImage D.ι := by
    funext X
    exact propext ⟨fun ⟨Y, ⟨e⟩⟩ => P.prop_of_iso (D.ι.mapIso e) Y.property, fun hX =>
      ⟨⟨X.obj, hX⟩, ⟨Iso.refl _⟩⟩⟩
  rw [← h1]
  have : (ObjectProperty.ιOfLE h).Additive := { map_add := rfl }
  have : (ObjectProperty.ιOfLE h).Linear k := { map_smul := fun _ _ => rfl }
  exact isModularSubcategory_essImage (ObjectProperty.ιOfLE h) hPm fun X => rfl

/-- A modular subcategory of a subcategory `D` of `C` is a modular subcategory of `C`. -/
theorem isModularSubcategory_of_fullSubcategory {D : ObjectProperty C} [IsThickMonoidal D]
    (hD : ∀ X : C, D X → D Xᘁ) {Q : ObjectProperty D.FullSubcategory}
    (hQ : letI := D.rightRigidFullSubcategory hD
      IsModularSubcategory k (restrictTwist D θ) Q) :
    IsModularSubcategory k θ fun X => ∃ h : D X, Q ⟨X, h⟩ := by
  let _ := D.rightRigidFullSubcategory hD
  obtain ⟨hQt, hQd, hQm⟩ := (isModularSubcategory_iff_isThickMonoidal k _ Q).1 hQ
  let _ := Q.rightRigidFullSubcategory hQd
  have h1 : (Q.ι ⋙ D.ι).essImage = fun X => ∃ h : D X, Q ⟨X, h⟩ := by
    funext X
    refine propext ⟨fun ⟨Y, ⟨e⟩⟩ => ?_, fun ⟨hX, hX'⟩ => ⟨⟨⟨X, hX⟩, hX'⟩, ⟨Iso.refl _⟩⟩⟩
    have hX : D X := D.prop_of_iso e Y.obj.property
    exact ⟨hX, Q.prop_of_iso (D.isoMk e : Y.obj ≅ ⟨X, hX⟩) Y.property⟩
  rw [← h1]
  exact isModularSubcategory_essImage (Q.ι ⋙ D.ι) hQm fun X => rfl

/-! ### Prime modular subcategories -/

/-- A full subcategory of a braided category with twist is a *prime modular subcategory* when it is
closed under direct sums, retracts, tensor products and duals and is a prime modular category. -/
def IsPrimeSubcategory (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    (P : ObjectProperty C) : Prop :=
  ∃ (_ : IsThickMonoidal P) (h : ∀ X : C, P X → P Xᘁ),
    letI := P.rightRigidFullSubcategory h
    IsPrimeModular k (restrictTwist P θ)

/-- A modular subcategory is prime exactly when it is not trivial and every modular subcategory of
`C` in it is trivial or all of it. -/
theorem isPrimeSubcategory_iff [IsFusion k C] (P : ObjectProperty C) :
    IsPrimeSubcategory k θ P ↔ IsModularSubcategory k θ P ∧
      (∃ X : C, P X ∧ Simple X ∧ IsEmpty (X ≅ 𝟙_ C)) ∧
      ∀ Q ≤ P, IsModularSubcategory k θ Q →
        (∀ X : C, Q X → Simple X → Nonempty (X ≅ 𝟙_ C)) ∨ P ≤ Q := by
  constructor
  · rintro ⟨hPt, hPd, hPm, ⟨X, hX, hne⟩, hmin⟩
    let _ := P.rightRigidFullSubcategory hPd
    refine ⟨(isModularSubcategory_iff_isThickMonoidal k θ P).2 ⟨hPt, hPd, hPm⟩,
      ⟨X.obj, X.property, (SemisimpleAbelian.simple_fullSubcategory_iff k P X).1 hX,
        ⟨fun e => hne.false (P.isoMk e)⟩⟩, fun Q hQP hQ => ?_⟩
    refine (hmin _ (isModularSubcategory_inverseImage hQ hPd hQP)).imp (fun h Y hY hYs => ?_)
      fun h Y hY => h ⟨Y, hY⟩
    obtain ⟨e⟩ := h ⟨Y, hQP Y hY⟩ hY ((SemisimpleAbelian.simple_fullSubcategory_iff k P _).2 hYs)
    exact ⟨P.ι.mapIso e⟩
  · rintro ⟨hP, ⟨X, hX, hXs, hXne⟩, hmin⟩
    obtain ⟨hPt, hPd, hPm⟩ := (isModularSubcategory_iff_isThickMonoidal k θ P).1 hP
    let _ := P.rightRigidFullSubcategory hPd
    refine ⟨hPt, hPd, hPm, ⟨⟨X, hX⟩, (SemisimpleAbelian.simple_fullSubcategory_iff k P _).2 hXs,
      ⟨fun e => hXne.false (P.ι.mapIso e)⟩⟩, fun Q hQ => ?_⟩
    refine (hmin _ (fun Y hY => hY.1) (isModularSubcategory_of_fullSubcategory hPd hQ)).imp
      (fun h Y hY hYs => ?_) fun h Y => (h Y.obj Y.property).2
    obtain ⟨e⟩ := h Y.obj ⟨Y.property, hY⟩
      ((SemisimpleAbelian.simple_fullSubcategory_iff k P Y).1 hYs)
    exact ⟨P.isoMk e⟩

/-- Every modular subcategory `D` with a simple object other than the unit contains a prime one. -/
theorem exists_isPrimeSubcategory_le [IsFusion k C] {D : ObjectProperty C}
    (hD : IsModularSubcategory k θ D) {S : C} (hS : Simple S) (hDS : D S)
    (hne : IsEmpty (S ≅ 𝟙_ C)) : ∃ P ≤ D, IsPrimeSubcategory k θ P := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let cls : ObjectProperty C → Set (SimpleClass C) := fun P => {a | P a.out}
  let good : Set (ObjectProperty C) := {P | P ≤ D ∧ IsModularSubcategory k θ P ∧
    ∃ X : C, P X ∧ Simple X ∧ IsEmpty (X ≅ 𝟙_ C)}
  -- the one with the smallest number of classes of simple objects
  obtain ⟨P, hP, hmin⟩ := (measure fun P : ObjectProperty C => (cls P).ncard).wf.has_min good
    ⟨D, le_rfl, hD, S, hDS, hS, hne⟩
  refine ⟨P, hP.1, (isPrimeSubcategory_iff P).2 ⟨hP.2.1, hP.2.2, fun Q hQP hQ => ?_⟩⟩
  by_contra! hcon
  obtain ⟨⟨X, hX, hXs, hXne⟩, Y, hY, hYQ⟩ := hcon
  have hle : (cls P).ncard ≤ (cls Q).ncard :=
    not_lt.1 (hmin Q ⟨hQP.trans hP.1, hQ, X, hX, hXs, hXne⟩)
  have heq : cls Q = cls P := Set.eq_of_subset_of_ncard_le (fun a ha => hQP _ ha) hle
  obtain ⟨hQt, -, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ Q).1 hQ
  obtain ⟨hPt, -, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ P).1 hP.2.1
  have := IsLocallyFinite.hasFiniteBiproducts k C
  obtain ⟨Dec⟩ := nonempty_decomposition_out k Y
  refine hYQ (IsThickMonoidal.prop_of_decomposition Q Dec fun j => ?_)
  have h1 : Dec.idx j ∈ cls P := P.prop_of_retract ⟨Dec.ι j, Dec.π j, Dec.ι_π j⟩ hY
  rwa [← heq] at h1

/-! ### The decomposition -/

section Decomposition

variable [IsAlgClosed k]

/-- The centralizer of a modular subcategory `P` in a larger modular subcategory `D` is modular. -/
theorem isModularSubcategory_inf_centralizer {P D : ObjectProperty C}
    (hP : IsModularSubcategory k θ P) (hD : IsModularSubcategory k θ D) (h : P ≤ D) :
    IsModularSubcategory k θ (D ⊓ centralizer P) := by
  obtain ⟨hDt, hDd, hDm⟩ := (isModularSubcategory_iff_isThickMonoidal k θ D).1 hD
  let _ := D.rightRigidFullSubcategory hDd
  have hF := hDm.1.1
  have h1 := isModularSubcategory_of_fullSubcategory hDd
    ((isModularSubcategory_inverseImage hP hDd h).centralizer k _ hDm
      fun X _ => IsLocallyFinite.bijective_algebraMap_end k X)
  convert h1 using 1
  funext X
  refine propext ⟨fun ⟨hX, hX'⟩ => ⟨hX, fun Y hY => ?_⟩, fun ⟨hX, hX'⟩ => ⟨hX, fun Y hY => ?_⟩⟩
  · exact ObjectProperty.hom_ext _ (hX' Y.obj hY)
  · exact congrArg (fun f => f.hom) (hX' ⟨Y, h Y hY⟩ hY)

/-- Between products of an object of a modular subcategory `P` and an object that centralizes `P`
the dimensions of the morphism spaces multiply. -/
theorem finrank_hom_tensor (hθ : IsModular k θ) {P : ObjectProperty C}
    (hP : IsModularSubcategory k θ P) {X X' Y Y' : C} (hX : P X) (hX' : P X')
    (hY : centralizer P Y) (hY' : centralizer P Y') :
    Module.finrank k (X ⊗ Y ⟶ X' ⊗ Y') =
      Module.finrank k (X ⟶ X') * Module.finrank k (Y ⟶ Y') := by
  obtain ⟨hPt, -, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ P).1 hP
  obtain ⟨e, -⟩ := (hP.isDeligneProduct_tensor_centralizer hθ).exists_homEquiv
    ⟨X, hX⟩ ⟨X', hX'⟩ ⟨Y, hY⟩ ⟨Y', hY'⟩
  refine e.finrank_eq.symm.trans ?_
  rw [Module.finrank_tensorProduct]
  exact congrArg₂ (· * ·) InducedCategory.homLinearEquiv.finrank_eq
    InducedCategory.homLinearEquiv.finrank_eq

/-- A simple object of a modular subcategory `D` is the product of a simple object of a modular
subcategory `P` of `D` and a simple object of the centralizer of `P` in `D`. -/
theorem exists_iso_tensor [IsFusion k C] {P D : ObjectProperty C}
    (hP : IsModularSubcategory k θ P) (hD : IsModularSubcategory k θ D) (h : P ≤ D) (S : C)
    [hS : Simple S] (hDS : D S) :
    ∃ X Y : C, P X ∧ Simple X ∧ (D ⊓ centralizer P) Y ∧ Simple Y ∧ Nonempty (S ≅ X ⊗ Y) := by
  obtain ⟨hPt, hPd, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ P).1 hP
  obtain ⟨hDt, hDd, hDm⟩ := (isModularSubcategory_iff_isThickMonoidal k θ D).1 hD
  let _ := D.rightRigidFullSubcategory hDd
  have hP' := isModularSubcategory_inverseImage hP hDd h
  obtain ⟨hPt', hPd', hPm'⟩ := (isModularSubcategory_iff_isThickMonoidal k _ _).1 hP'
  have hFD : IsFusion k D.FullSubcategory := hDm.1.1
  have hQ' := hP'.centralizer k _ hDm fun X _ => IsLocallyFinite.bijective_algebraMap_end k X
  obtain ⟨hQt', hQd', hQm'⟩ := (isModularSubcategory_iff_isThickMonoidal k _ _).1 hQ'
  have := hPm'.1.1
  have := hQm'.1.1
  obtain ⟨X, Y, hX, hY, ⟨e⟩⟩ :=
    ((hP'.isDeligneProduct_tensor_centralizer hDm).simple_iff_exists_iso_obj ⟨S, hDS⟩).1
      ((SemisimpleAbelian.simple_fullSubcategory_iff k D _).2 hS)
  refine ⟨X.obj.obj, Y.obj.obj, X.property, (SemisimpleAbelian.simple_fullSubcategory_iff k D _).1
      ((SemisimpleAbelian.simple_fullSubcategory_iff k _ _).1 hX), ⟨Y.obj.property, fun Z hZ => ?_⟩,
    (SemisimpleAbelian.simple_fullSubcategory_iff k D _).1
      ((SemisimpleAbelian.simple_fullSubcategory_iff k _ _).1 hY), ⟨D.ι.mapIso e⟩⟩
  exact congrArg (fun f => f.hom) (Y.property ⟨Z, h Z hZ⟩ hZ)

/-- The tensor product `X 0 ⊗ (X 1 ⊗ (⋯ ⊗ 𝟙))` of a finite family of objects. -/
def tensorFamily {C : Type u} [Category.{v} C] [MonoidalCategory C] {n : ℕ} (X : Fin n → C) : C :=
  (List.ofFn X).foldr (· ⊗ ·) (𝟙_ C)

/-- A class of objects closed under tensor products contains the products of its families. -/
theorem prop_tensorFamily {C : Type u} [Category.{v} C] [MonoidalCategory C] (P : ObjectProperty C)
    [P.IsMonoidal] {n : ℕ} {X : Fin n → C} (h : ∀ i, P (X i)) : P (tensorFamily X) := by
  induction n with
  | zero => exact P.prop_unit
  | succ n ih =>
    rw [tensorFamily, List.ofFn_succ]
    exact P.prop_tensor (h 0) (ih fun i => h i.succ)

/-- The decomposition of a modular subcategory `D` with `n` classes of simple objects. -/
private theorem exists_decomposition (hθ : IsModular k θ) [IsFusion k C] (n : ℕ) :
    ∀ D : ObjectProperty C, IsModularSubcategory k θ D → {a : SimpleClass C | D a.out}.ncard = n →
      ∃ (m : ℕ) (P : Fin m → ObjectProperty C), (∀ i, P i ≤ D ∧ IsPrimeSubcategory k θ (P i)) ∧
        (∀ i j, i ≠ j → P i ≤ centralizer (P j)) ∧
        (∀ X Y : Fin m → C, (∀ i, P i (X i)) → (∀ i, P i (Y i)) →
          Module.finrank k (tensorFamily X ⟶ tensorFamily Y) =
            ∏ i, Module.finrank k (X i ⟶ Y i)) ∧
        ∀ S : C, D S → Simple S → ∃ X : Fin m → C, (∀ i, P i (X i) ∧ Simple (X i)) ∧
          Nonempty (S ≅ tensorFamily X) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D hD hn
  have h1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  by_cases htriv : ∀ S : C, D S → Simple S → Nonempty (S ≅ 𝟙_ C)
  · refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun X Y _ _ => ?_,
      fun S hDS hS => ⟨fun i => i.elim0, fun i => i.elim0, htriv S hDS hS⟩⟩
    have := IsLocallyFinite.hasKernels k C
    have := IsLocallyFinite.finite_hom (k := k) (𝟙_ C) (𝟙_ C)
    rw [tensorFamily, tensorFamily, List.ofFn_zero, List.ofFn_zero, Finset.univ_eq_empty,
      Finset.prod_empty]
    exact finrank_endomorphism_simple_eq_one k (𝟙_ C)
  push Not at htriv
  obtain ⟨S, hDS, hS, hne⟩ := htriv
  obtain ⟨P, hPD, hPp⟩ := exists_isPrimeSubcategory_le hD hS hDS hne
  obtain ⟨hP, ⟨X, hX, hXs, hXne⟩, -⟩ := (isPrimeSubcategory_iff P).1 hPp
  have hE := isModularSubcategory_inf_centralizer hP hD hPD
  obtain ⟨hDt, -, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ D).1 hD
  obtain ⟨hPt, -, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ P).1 hP
  obtain ⟨hEt, -, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ _).1 hE
  -- the centralizer of `P` in `D` has fewer simple objects
  have hlt : {a : SimpleClass C | (D ⊓ centralizer P) a.out}.ncard < n := by
    rw [← hn]
    refine Set.ncard_lt_ncard ⟨fun a ha => ha.1, fun h => ?_⟩
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
    obtain ⟨-, hX'⟩ := h (show D (SimpleClass.mk X).out from D.prop_of_iso e.symm (hPD X hX))
    obtain ⟨e'⟩ := hP.nonempty_iso_unit_of_centralizer k θ hθ.1
      (fun X _ => IsLocallyFinite.bijective_algebraMap_end k X) P hXs hX (centralizer_of_iso e hX')
    exact hXne.false e'
  obtain ⟨m, Q, hQ, hQc, hQh, hQs⟩ := ih _ hlt _ hE rfl
  refine ⟨m + 1, Fin.cons P Q, Fin.cases ⟨hPD, hPp⟩ fun i => ⟨(hQ i).1.trans inf_le_left, (hQ i).2⟩,
    Fin.cases (Fin.cases (fun h => absurd rfl h) fun j _ X hX Y hY => (((hQ j).1 Y hY).2 X hX).symm)
      fun i => Fin.cases (fun _ X hX => ((hQ i).1 X hX).2)
        fun j hij => hQc i j fun h => hij (congrArg Fin.succ h), fun X Y hX hY => ?_,
    fun S hDS hS => ?_⟩
  · rw [tensorFamily, tensorFamily, List.ofFn_succ, List.ofFn_succ, Fin.prod_univ_succ,
      ← hQh _ _ (fun i => hX i.succ) fun i => hY i.succ]
    exact finrank_hom_tensor hθ hP (hX 0) (hY 0)
      (prop_tensorFamily _ fun i => (hQ i).1 _ (hX i.succ)).2
      (prop_tensorFamily _ fun i => (hQ i).1 _ (hY i.succ)).2
  · obtain ⟨X, Y, hX, hXs, hY, hYs, ⟨e⟩⟩ := exists_iso_tensor hP hD hPD S hDS
    obtain ⟨Z, hZ, ⟨e'⟩⟩ := hQs Y hY hYs
    refine ⟨Fin.cons X Z, Fin.cases ⟨hX, hXs⟩ hZ, ⟨?_⟩⟩
    rw [tensorFamily, List.ofFn_cons]
    exact e ≪≫ whiskerLeftIso X e'

/-- **Müger's prime decomposition theorem.**  Every modular category over an algebraically closed
field is a finite product of prime modular categories.  It has prime modular subcategories
`P 0, …, P (n - 1)` that centralize each other; between tensor products of objects of the `P i` the
dimensions of the morphism spaces multiply, so that products of simple objects are simple and
isomorphic only if their factors are; and every simple object is such a product. -/
theorem exists_prime_decomposition (hθ : IsModular k θ) :
    ∃ (n : ℕ) (P : Fin n → ObjectProperty C), (∀ i, IsPrimeSubcategory k θ (P i)) ∧
      (∀ i j, i ≠ j → P i ≤ centralizer (P j)) ∧
      (∀ X Y : Fin n → C, (∀ i, P i (X i)) → (∀ i, P i (Y i)) →
        Module.finrank k (tensorFamily X ⟶ tensorFamily Y) =
          ∏ i, Module.finrank k (X i ⟶ Y i)) ∧
      ∀ S : C, Simple S → ∃ X : Fin n → C, (∀ i, P i (X i) ∧ Simple (X i)) ∧
        Nonempty (S ≅ tensorFamily X) := by
  have hF : IsFusion k C := hθ.1.1
  obtain ⟨n, P, hP, hc, hh, hs⟩ := exists_decomposition hθ _ ⊤ (isModularSubcategory_top hθ) rfl
  exact ⟨n, P, fun i => (hP i).2, hc, hh, fun S => hs S trivial⟩

end Decomposition

/-! ### Uniqueness -/

section Unique

variable [IsAlgClosed k] [IsFusion k C]
  (hinv : ∀ X : C, Simple X → IsInvertible X → Nonempty (X ≅ 𝟙_ C))

include hinv

/-- If the unit object is the only invertible simple object, a modular subcategory contains both
factors of each of its simple objects. -/
theorem prop_of_prop_tensor (hθ : IsModular k θ) {P : ObjectProperty C}
    (hP : IsModularSubcategory k θ P) {A B : C} (hA : Simple A) (hB : Simple B)
    (hAB : Simple (A ⊗ B)) (h : P (A ⊗ B)) : P A ∧ P B := by
  obtain ⟨hPt, -, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ P).1 hP
  have hP' := hP.centralizer k θ hθ fun X _ => IsLocallyFinite.bijective_algebraMap_end k X
  obtain ⟨hPt', -, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ _).1 hP'
  have htop := isModularSubcategory_top hθ
  have := IsLocallyFinite.hasKernels k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have h1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  obtain ⟨A₁, A₂, hA₁, hA₁s, ⟨-, hA₂⟩, hA₂s, ⟨eA⟩⟩ := exists_iso_tensor hP htop le_top A trivial
  obtain ⟨B₁, B₂, hB₁, hB₁s, ⟨-, hB₂⟩, hB₂s, ⟨eB⟩⟩ := exists_iso_tensor hP htop le_top B trivial
  have := isIso_tensorμ A₁ A₂ B₁ B₂
  let e : A ⊗ B ≅ (A₁ ⊗ B₁) ⊗ (A₂ ⊗ B₂) := (eA ⊗ᵢ eB) ≪≫ asIso (tensorμ A₁ A₂ B₁ B₂)
  have hs : Simple ((A₁ ⊗ B₁) ⊗ (A₂ ⊗ B₂)) := Simple.of_iso e.symm
  have hm₁ : P (A₁ ⊗ B₁) := P.prop_tensor hA₁ hB₁
  have hm₂ : centralizer P (A₂ ⊗ B₂) := (centralizer P).prop_tensor hA₂ hB₂
  -- the second factor is simple and receives a morphism from the unit
  have h2 : Module.finrank k (A₂ ⊗ B₂ ⟶ A₂ ⊗ B₂) = 1 := by
    have h := finrank_hom_tensor hθ hP hm₁ hm₁ hm₂ hm₂
    rw [finrank_endomorphism_simple_eq_one k] at h
    exact Nat.eq_one_of_mul_eq_one_left h.symm
  have h3 : Module.finrank k (𝟙_ C ⟶ A₂ ⊗ B₂) = 1 := by
    have h := finrank_hom_tensor hθ hP h hm₁ (centralizer P).prop_unit hm₂
    rw [(Linear.homCongr k (ρ_ (A ⊗ B)) e.symm).finrank_eq,
      finrank_endomorphism_simple_eq_one k] at h
    exact Nat.eq_one_of_mul_eq_one_left h.symm
  have hs₂ : Simple (A₂ ⊗ B₂) := simple_of_finrank_end_eq_one k _ h2
  obtain ⟨f, hf⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).1 (h3 ▸ one_pos)
  have := isIso_of_hom_simple hf
  obtain ⟨uA⟩ := hinv A₂ hA₂s (.of_tensorIso (asIso f).symm (β_ B₂ A₂ ≪≫ (asIso f).symm))
  obtain ⟨uB⟩ := hinv B₂ hB₂s (.of_tensorIso (β_ B₂ A₂ ≪≫ (asIso f).symm) (asIso f).symm)
  exact ⟨P.prop_of_iso (eA ≪≫ whiskerLeftIso A₁ uA ≪≫ ρ_ A₁).symm hA₁,
    P.prop_of_iso (eB ≪≫ whiskerLeftIso B₁ uB ≪≫ ρ_ B₁).symm hB₁⟩

/-- If the unit object is the only invertible simple object, the intersection of two modular
subcategories is modular. -/
theorem isModularSubcategory_inf (hθ : IsModular k θ) {P Q : ObjectProperty C}
    (hP : IsModularSubcategory k θ P) (hQ : IsModularSubcategory k θ Q) :
    IsModularSubcategory k θ (P ⊓ Q) := by
  classical
  obtain ⟨hPt, hPd, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ P).1 hP
  obtain ⟨hQt, hQd, hQm⟩ := (isModularSubcategory_iff_isThickMonoidal k θ Q).1 hQ
  have hQ' := hQ.centralizer k θ hθ fun X _ => IsLocallyFinite.bijective_algebraMap_end k X
  obtain ⟨hQt', hQd', hQm'⟩ := (isModularSubcategory_iff_isThickMonoidal k θ _).1 hQ'
  have := IsThickMonoidal.inf P Q
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let K := Finset.univ.filter fun a : SimpleClass C => (P ⊓ Q) a.out
  let L := Finset.univ.filter fun a : SimpleClass C => P a.out
  have hK : ∀ a, a ∈ K ↔ (P ⊓ Q) a.out := by simp [K]
  have hL : ∀ a, a ∈ L ↔ P a.out := by simp [L]
  have hdL := (isModularSubcategory_iff_isUnit_det k θ P hPd hθ.1 L hL).1 hP
  refine (isModularSubcategory_iff_isUnit_det k θ (P ⊓ Q) (fun X hX => ⟨hPd X hX.1, hQd X hX.2⟩)
    hθ.1 K hK).2 (isUnit_iff_ne_zero.2 fun h0 => hdL.ne_zero ?_)
  -- a vector in the kernel of the block of `P ⊓ Q`, extended by zero, is one for the block of `P`
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  let w : SimpleClass C → k := fun a => if h : a ∈ K then v ⟨a, h⟩ else 0
  have hw : ∀ a : K, w a = v a := fun a => dif_pos a.2
  have hKL : K ⊆ L := fun a ha => (hL a).2 ((hK a).1 ha).1
  -- since each row of the larger block is a multiple of a row of the smaller one
  have hS : ∀ x ∈ L, ∃ a : K, ∃ d : k, ∀ b : K, sMatrix k θ x b = sMatrix k θ a b * d := by
    intro x hx
    obtain ⟨A, B, hA, hAs, ⟨-, hB⟩, hBs, ⟨e⟩⟩ :=
      exists_iso_tensor hQ (isModularSubcategory_top hθ) le_top x.out trivial
    have hAP : P A := (prop_of_prop_tensor hinv hθ hP hAs hBs (Simple.of_iso e.symm)
      (P.prop_of_iso e ((hL x).1 hx))).1
    obtain ⟨eA⟩ := SimpleClass.nonempty_out_mk_iso A
    let _ := Q.rightRigidFullSubcategory hQd
    let _ := (centralizer Q).rightRigidFullSubcategory hQd'
    have hFQ : IsFusion k Q.FullSubcategory := hQm.1.1
    have hFQ' : IsFusion k (centralizer Q).FullSubcategory := hQm'.1.1
    refine ⟨⟨SimpleClass.mk A, (hK _).2 ⟨P.prop_of_iso eA.symm hAP, Q.prop_of_iso eA.symm hA⟩⟩,
      endScalar k (sPairing (restrictTwist (centralizer Q) θ) ⟨B, hB⟩ (𝟙_ _)), fun b => ?_⟩
    have h := endScalar_sPairing_map_prod (hQ.isDeligneProduct_tensor_centralizer hθ)
      (isProdBraided_tensor_centralizer Q) (θ := restrictTwist Q θ)
      (θ' := restrictTwist (centralizer Q) θ) (θE := θ)
      (fun X Y => hθ.1.2.1.app_tensor_of_centralize (Y.property X.obj X.property).symm)
      (IsTensor.unit_end (k := k)) (IsTensor.unit_end (k := k)) ⟨A, hA⟩
      ⟨b.1.out, ((hK _).1 b.2).2⟩ ⟨B, hB⟩ (𝟙_ _)
    rw [endScalar_fullSubcategory, sPairing_restrictTwist_hom,
      ← sPairing_congr θ eA (Iso.refl b.1.out)] at h
    exact (congrArg (endScalar k) (sPairing_congr θ e (ρ_ b.1.out).symm)).trans h
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun a => w a, fun h => hv ?_, ?_⟩
  · funext a
    rw [← hw]
    exact congrFun h ⟨a, hKL a.2⟩
  · funext x
    obtain ⟨a, d, had⟩ := hS x x.2
    have h1 : ∑ b : K, sMatrix k θ a b * v b = 0 := congrFun hv0 a
    calc ∑ b : L, sMatrix k θ x b * w b = ∑ b ∈ L, sMatrix k θ x b * w b :=
          Finset.sum_coe_sort L fun b => sMatrix k θ x b * w b
      _ = ∑ b ∈ K, sMatrix k θ x b * w b :=
          (Finset.sum_subset hKL fun b _ hb => by simp [w, hb]).symm
      _ = ∑ b : K, sMatrix k θ x b * w b :=
          (Finset.sum_coe_sort K fun b => sMatrix k θ x b * w b).symm
      _ = (∑ b : K, sMatrix k θ a b * v b) * d := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by rw [had, hw]; ring
      _ = 0 := by rw [h1, zero_mul]

/-- **Uniqueness of the prime decomposition.**  Let the unit object be the only invertible simple
object of a modular category.  If every simple object is a product of simple objects of the prime
modular subcategories `P i`, then these are all the prime modular subcategories. -/
theorem range_eq_setOf_isPrimeSubcategory (hθ : IsModular k θ) {n : ℕ}
    {P : Fin n → ObjectProperty C} (hP : ∀ i, IsPrimeSubcategory k θ (P i))
    (hS : ∀ S : C, Simple S → ∃ X : Fin n → C, (∀ i, P i (X i) ∧ Simple (X i)) ∧
      Nonempty (S ≅ tensorFamily X)) :
    Set.range P = {Q | IsPrimeSubcategory k θ Q} := by
  refine Set.Subset.antisymm (Set.range_subset_iff.2 hP) fun Q hQ => ?_
  by_contra hne
  obtain ⟨hQm, ⟨X, hX, hXs, hXne⟩, hQmin⟩ := (isPrimeSubcategory_iff Q).1 hQ
  have hQ' := hQm.centralizer k θ hθ fun X _ => IsLocallyFinite.bijective_algebraMap_end k X
  obtain ⟨hQt', -, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ _).1 hQ'
  -- each `P i` centralizes `Q`
  have hc : ∀ i (Y : C), P i Y → Simple Y → centralizer Q Y := by
    intro i Y hY hYs
    obtain ⟨hPm, ⟨Z, hZ, hZs, hZne⟩, hPmin⟩ := (isPrimeSubcategory_iff (P i)).1 (hP i)
    obtain ⟨hPt, -, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ _).1 hPm
    rcases hPmin _ inf_le_left (isModularSubcategory_inf hinv hθ hPm hQm) with h | h
    · obtain ⟨A, B, hA, hAs, ⟨-, hB⟩, hBs, ⟨e⟩⟩ :=
        exists_iso_tensor hQm (isModularSubcategory_top hθ) le_top Y trivial
      obtain ⟨u⟩ := h A ⟨(prop_of_prop_tensor hinv hθ hPm hAs hBs (Simple.of_iso e.symm)
        ((P i).prop_of_iso e hY)).1, hA⟩ hAs
      exact centralizer_of_iso (e ≪≫ whiskerRightIso u B ≪≫ λ_ B).symm hB
    · have hPQ : P i ≤ Q := h.trans inf_le_right
      rcases hQmin _ hPQ hPm with h' | h'
      · exact (hZne.false (h' Z hZ hZs).some).elim
      · exact (hne ⟨i, le_antisymm hPQ h'⟩).elim
  obtain ⟨Z, hZ, ⟨e⟩⟩ := hS X hXs
  obtain ⟨e'⟩ := hQm.nonempty_iso_unit_of_centralizer k θ hθ.1
    (fun X _ => IsLocallyFinite.bijective_algebraMap_end k X) Q hXs hX
    (centralizer_of_iso e.symm (prop_tensorFamily _ fun i => hc i _ (hZ i).1 (hZ i).2))
  exact hXne.false e'

end Unique

end Checks.PrimeDecomposition
