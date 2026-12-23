/-
The braid group representations of a category with the fusion rules of `Fib × Fib`: the
representation of `τ × τ` as a tensor product.
-/
import Canon.BraidRep.HomRep
import Canon.FusionRules.SmallRank
import Canon.Lemmas.BraidRep.TensorProduct
import Canon.Lemmas.DeligneProduct.TensorHom
import Canon.Lemmas.TensorCat.DoubleBraidingScalar
import Canon.Lemmas.TensorCat.FusionRulesLabels
import Canon.Lemmas.TensorCat.HasFusionRulesFPdim
import Mathlib.RepresentationTheory.Intertwining

/-!
# The tensor product decomposition for `Fib × Fib`

Let `C` be a braided fusion category over `ℂ` with the fusion rules `FusionRules.fibFib`, its
simple objects being `L 0 ≅ 𝟙`, `X = L 1`, `Y = L 2` and `Z = L 3`.

* `BraidRep.fibFib_nonempty_tensor_iso`: `X ⊗ Y ≅ Z`.
* `BraidRep.fibFib_doubleBraiding`: the double braiding of `X` and `Y` is the identity.
* `BraidRep.fibFib_nonempty_tprod_equiv`: for every `n` the representation of the braid group `B_n`
  on `Hom(Y, Z^{⊗n})` is equivalent to the tensor product of its representations on
  `Hom(L 0, X^{⊗n})` and on `Hom(Y, Y^{⊗n})`.

The last statement rests on a general fact about a linear monoidal category
(`CategoryTheory.unitHomTensor`): the map `Hom(𝟙, A) ⊗ Hom(Y, B) → Hom(Y, A ⊗ B)`,
`f ⊗ g ↦ (Y ≅ 𝟙 ⊗ Y) ≫ (f ⊗ g)`, is bijective when `A` is a finite direct sum of objects `a`
that are isomorphic to the unit object, with only scalar morphisms from the unit, or have no
nonzero morphisms `𝟙 ⟶ a` and `Y ⟶ a ⊗ B`.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory TensorProduct

section UnitHomTensor

variable (k : Type*) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The linear map `Hom(𝟙, A) ⊗ Hom(Y, B) → Hom(Y, A ⊗ B)` that sends `f ⊗ g` to the composite
of the unitor `Y ≅ 𝟙 ⊗ Y` and the tensor product `f ⊗ g : 𝟙 ⊗ Y ⟶ A ⊗ B`. -/
def unitHomTensor (Y A B : C) : (𝟙_ C ⟶ A) ⊗[k] (Y ⟶ B) →ₗ[k] (Y ⟶ A ⊗ B) :=
  Linear.leftComp k (A ⊗ B) (λ_ Y).inv ∘ₗ tensorHomLinear k (𝟙_ C) A Y B

variable {k}

/-- The value of `unitHomTensor` on a pure tensor. -/
theorem unitHomTensor_tmul {Y A B : C} (f : 𝟙_ C ⟶ A) (g : Y ⟶ B) :
    unitHomTensor k Y A B (f ⊗ₜ[k] g) = (λ_ Y).inv ≫ (f ⊗ₘ g) :=
  rfl

/-- The map `unitHomTensor` is natural in the object `A`. -/
theorem unitHomTensor_map_left {Y A A' B : C} (φ : A ⟶ A') (t : (𝟙_ C ⟶ A) ⊗[k] (Y ⟶ B)) :
    unitHomTensor k Y A' B (TensorProduct.map (Linear.rightComp k (𝟙_ C) φ) LinearMap.id t) =
      unitHomTensor k Y A B t ≫ φ ▷ B := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    rw [TensorProduct.map_tmul, unitHomTensor_tmul, unitHomTensor_tmul, Linear.rightComp_apply,
      LinearMap.id_apply, Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
      Category.comp_id]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Preadditive.add_comp]

/-- If the object `A` is a finite direct sum of objects `a i`, given by inclusions and
projections whose idempotents add up to the identity, and `unitHomTensor` is bijective for every
`a i`, then it is bijective for `A`. -/
theorem unitHomTensor_bijective_of_sum {I : Type*} [Fintype I] (Y B : C) {A : C} (a : I → C)
    (inc : ∀ i, a i ⟶ A) (prj : ∀ i, A ⟶ a i) (hsum : ∑ i, prj i ≫ inc i = 𝟙 A)
    (h : ∀ i, Function.Bijective (unitHomTensor k Y (a i) B)) :
    Function.Bijective (unitHomTensor k Y A B) := by
  have hmap : ∀ t : (𝟙_ C ⟶ A) ⊗[k] (Y ⟶ B),
      t = ∑ i, TensorProduct.map (Linear.rightComp k (𝟙_ C) (inc i)) LinearMap.id
        (TensorProduct.map (Linear.rightComp k (𝟙_ C) (prj i)) LinearMap.id t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      simp only [TensorProduct.map_tmul, Linear.rightComp_apply, LinearMap.id_apply]
      rw [← TensorProduct.sum_tmul]
      congr 1
      rw [Finset.sum_congr rfl fun i _ => Category.assoc f (prj i) (inc i),
        ← Preadditive.comp_sum, hsum, Category.comp_id]
    | add x y hx hy =>
      simp only [map_add, Finset.sum_add_distrib]
      rw [← hx, ← hy]
  refine ⟨?_, fun x => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro t ht
    rw [hmap t]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : TensorProduct.map (Linear.rightComp k (𝟙_ C) (prj i)) LinearMap.id t = 0 := by
      apply (h i).1
      rw [map_zero, unitHomTensor_map_left, ht, Limits.zero_comp]
    rw [h1, map_zero]
  · choose s hs using fun i => (h i).2 (x ≫ prj i ▷ B)
    refine ⟨∑ i, TensorProduct.map (Linear.rightComp k (𝟙_ C) (inc i)) LinearMap.id (s i), ?_⟩
    rw [map_sum]
    have h2 : ∀ i, unitHomTensor k Y A B
        (TensorProduct.map (Linear.rightComp k (𝟙_ C) (inc i)) LinearMap.id (s i)) =
        x ≫ (prj i ≫ inc i) ▷ B := fun i => by
      rw [unitHomTensor_map_left, hs i, Category.assoc, ← comp_whiskerRight]
    rw [Finset.sum_congr rfl fun i _ => h2 i, ← Preadditive.comp_sum, ← sum_whiskerRight, hsum,
      id_whiskerRight, Category.comp_id]

/-- The map `unitHomTensor` is bijective when `A` is isomorphic to the unit object and every
morphism from the unit object to `A` is a scalar multiple of this isomorphism. -/
theorem unitHomTensor_bijective_of_iso (Y B : C) {A : C} (u : 𝟙_ C ≅ A)
    (hu : ∀ f : 𝟙_ C ⟶ A, ∃ c : k, f = c • u.hom) :
    Function.Bijective (unitHomTensor k Y A B) := by
  have hform : ∀ t : (𝟙_ C ⟶ A) ⊗[k] (Y ⟶ B), ∃ g : Y ⟶ B, t = u.hom ⊗ₜ[k] g := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, (TensorProduct.tmul_zero _ _).symm⟩
    | tmul f g =>
      obtain ⟨c, rfl⟩ := hu f
      exact ⟨c • g, TensorProduct.smul_tmul c u.hom g⟩
    | add x y hx hy =>
      obtain ⟨g, rfl⟩ := hx
      obtain ⟨g', rfl⟩ := hy
      exact ⟨g + g', (TensorProduct.tmul_add _ _ _).symm⟩
  have hinv : ∀ g : Y ⟶ B,
      unitHomTensor k Y A B (u.hom ⊗ₜ[k] g) ≫ u.inv ▷ B ≫ (λ_ B).hom = g := by
    intro g
    rw [unitHomTensor_tmul, Category.assoc, ← tensorHom_id, ← Category.assoc (u.hom ⊗ₘ g),
      tensorHom_comp_tensorHom, u.hom_inv_id, Category.comp_id, id_tensorHom,
      leftUnitor_naturality, Iso.inv_hom_id_assoc]
  refine ⟨?_, fun x => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨g, rfl⟩ := hform t
    have h1 := hinv g
    rw [ht, Limits.zero_comp] at h1
    rw [← h1, TensorProduct.tmul_zero]
  · refine ⟨u.hom ⊗ₜ[k] (x ≫ u.inv ▷ B ≫ (λ_ B).hom), ?_⟩
    rw [unitHomTensor_tmul]
    have h1 : u.hom ⊗ₘ (x ≫ u.inv ▷ B ≫ (λ_ B).hom) =
        𝟙_ C ◁ x ≫ 𝟙_ C ◁ u.inv ▷ B ≫ 𝟙_ C ◁ (λ_ B).hom ≫ u.hom ▷ B := by
      rw [tensorHom_def', MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, Category.assoc]
    rw [h1, ← leftUnitor_inv_naturality_assoc, ← leftUnitor_inv_naturality_assoc,
      ← leftUnitor_inv_naturality_assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight,
      u.inv_hom_id, id_whiskerRight, Category.comp_id]

/-- The map `unitHomTensor` is bijective when its source and its target are both zero: there
are no nonzero morphisms `𝟙 ⟶ A` and no nonzero morphisms `Y ⟶ A ⊗ B`. -/
theorem unitHomTensor_bijective_of_eq_zero (Y B : C) {A : C} (h1 : ∀ f : 𝟙_ C ⟶ A, f = 0)
    (h2 : ∀ f : Y ⟶ A ⊗ B, f = 0) : Function.Bijective (unitHomTensor k Y A B) := by
  have hzero : ∀ t : (𝟙_ C ⟶ A) ⊗[k] (Y ⟶ B), t = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul f g => rw [h1 f, TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun s t _ => (hzero s).trans (hzero t).symm, fun x => ⟨0, (h2 _).trans (h2 x).symm⟩⟩

end UnitHomTensor

end CategoryTheory

namespace BraidRep

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Module

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] {L : Fin 4 → C}

/-- In a fusion category with the fusion rules of `Fib × Fib`, the product of the objects
`τ × 1` and `1 × τ` is the object `τ × τ`. -/
theorem fibFib_nonempty_tensor_iso (h : HasFusionRules ℂ FusionRules.fibFib L) :
    Nonempty (L 1 ⊗ L 2 ≅ L 3) :=
  RealisesFusionRules.nonempty_tensor_iso h 1 2 3 (by decide)

/-- In a fusion category with the fusion rules of `Fib × Fib`, only the unit object and
`τ × 1` occur in the tensor powers of `τ × 1`. -/
theorem fibFib_hom_tensorPow_one_eq_zero (h : HasFusionRules ℂ FusionRules.fibFib L) (n : ℕ)
    {l : Fin 4} (hl : l ≠ 0 ∧ l ≠ 1) (f : L l ⟶ tensorPow (L 1) n) : f = 0 := by
  have key : ∀ a l : Fin 4, (a = 0 ∨ a = 1) → FusionRules.fibFib 1 a l ≠ 0 → (l = 0 ∨ l = 1) := by
    decide
  exact RealisesFusionRules.hom_tensorPow_eq_zero h 1 {a | a = 0 ∨ a = 1} (Or.inl rfl)
    (fun a ha l hal => key a l ha hal) n l (fun h' => h'.elim hl.1 hl.2) f

/-- In a fusion category with the fusion rules of `Fib × Fib`, only the unit object and
`1 × τ` occur in the tensor powers of `1 × τ`. -/
theorem fibFib_hom_tensorPow_two_eq_zero (h : HasFusionRules ℂ FusionRules.fibFib L) (n : ℕ)
    {l : Fin 4} (hl : l ≠ 0 ∧ l ≠ 2) (f : L l ⟶ tensorPow (L 2) n) : f = 0 := by
  have key : ∀ a l : Fin 4, (a = 0 ∨ a = 2) → FusionRules.fibFib 2 a l ≠ 0 → (l = 0 ∨ l = 2) := by
    decide
  exact RealisesFusionRules.hom_tensorPow_eq_zero h 2 {a | a = 0 ∨ a = 2} (Or.inl rfl)
    (fun a ha l hal => key a l ha hal) n l (fun h' => h'.elim hl.1 hl.2) f

/-- In a fusion category with the fusion rules of `Fib × Fib`, every morphism from `1 × τ` to
the product of a tensor power of `τ × 1` and a tensor power of `1 × τ` is a sum of tensor
products of morphisms from the unit object to the first power and from `1 × τ` to the second,
in a unique way: the map `unitHomTensor` is bijective. -/
theorem fibFib_unitHomTensor_bijective (h : HasFusionRules ℂ FusionRules.fibFib L) (n : ℕ) :
    haveI := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    haveI := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
    Function.Bijective (unitHomTensor ℂ (L 2) (tensorPow (L 1) n) (tensorPow (L 2) n)) := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := IsLocallyFinite.hasKernels ℂ C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := ℂ) X Y
  obtain ⟨m, c, inc, prj, hip, hsum⟩ :=
    RealisesFusionRules.exists_decomposition h (tensorPow (L 1) n)
  obtain ⟨e₀⟩ := RealisesFusionRules.unit_iso h
  refine unitHomTensor_bijective_of_sum (L 2) _ (fun a => L (c a)) inc prj hsum fun a => ?_
  have hc : c a = 0 ∨ c a = 1 := by
    by_contra hne
    have h1 := fibFib_hom_tensorPow_one_eq_zero h n (not_or.1 hne) (inc a)
    have h2 := hip a
    rw [h1, zero_comp] at h2
    have := RealisesFusionRules.simple h (c a)
    exact id_nonzero (L (c a)) h2.symm
  rcases hc with hc | hc
  · rw [hc]
    refine unitHomTensor_bijective_of_iso (L 2) _ e₀.symm fun f => ?_
    obtain ⟨x, hx⟩ := (IsFusion.unit_end (k := ℂ) (C := C)).2 (f ≫ e₀.hom)
    refine ⟨x, ?_⟩
    have h1 : f ≫ e₀.hom = x • 𝟙 (𝟙_ C) := by
      rw [← hx, Algebra.algebraMap_eq_smul_one]
      rfl
    have h2 : f = (f ≫ e₀.hom) ≫ e₀.inv := by
      rw [Category.assoc, e₀.hom_inv_id, Category.comp_id]
    rw [h2, h1, Linear.smul_comp, Category.id_comp]
    rfl
  · rw [hc]
    refine unitHomTensor_bijective_of_eq_zero (L 2) _ (fun f => ?_) (fun f => ?_)
    · have h1 : finrank ℂ (L 0 ⟶ L 1) = 0 := by
        rw [RealisesFusionRules.finrank_hom h, if_neg (by decide)]
      have h2 : e₀.hom ≫ f = 0 := (finrank_zero_iff (R := ℂ)).1 h1 |>.elim _ _
      have h3 : f = e₀.inv ≫ e₀.hom ≫ f := by rw [e₀.inv_hom_id_assoc]
      rw [h3, h2, comp_zero]
    · have key : ∀ a : Fin 4, FusionRules.fibFib 1 a 2 ≠ 0 → a ≠ 0 ∧ a ≠ 2 := by decide
      exact RealisesFusionRules.hom_tensor_eq_zero h 1 2 (tensorPow (L 2) n)
        (fun a ha g => fibFib_hom_tensorPow_two_eq_zero h n (key a ha) g) f

variable [BraidedCategory C]

/-- In a braided fusion category with the fusion rules of `Fib × Fib`, the objects `τ × 1` and
`1 × τ` centralise each other: their double braiding is the identity. -/
theorem fibFib_doubleBraiding (h : HasFusionRules ℂ FusionRules.fibFib L) :
    (β_ (L 1) (L 2)).hom ≫ (β_ (L 2) (L 1)).hom = 𝟙 (L 1 ⊗ L 2) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := IsLocallyFinite.hasKernels ℂ C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := ℂ) X Y
  obtain ⟨e⟩ := fibFib_nonempty_tensor_iso h
  have hs : Simple (L 1 ⊗ L 2) := by
    have := RealisesFusionRules.simple h 3
    exact Simple.of_iso e
  obtain ⟨s, hs'⟩ :=
    endomorphism_simple_eq_smul_id ℂ ((β_ (L 1) (L 2)).hom ≫ (β_ (L 2) (L 1)).hom)
  obtain ⟨n, c, b, ⟨hb⟩, ⟨e'⟩, hcount⟩ := RealisesFusionRules.exists_bicone h 2 2
  have hj : ∃ j, c j = 2 := by
    by_contra hne
    have : IsEmpty {j // c j = 2} := ⟨fun j => hne ⟨j.1, j.2⟩⟩
    have h1 := hcount 2
    rw [Nat.card_of_isEmpty] at h1
    exact absurd h1 (by decide)
  obtain ⟨j, hj⟩ := hj
  have r : Retract (L 2) (L 2 ⊗ L 2) :=
    ⟨eqToHom (by rw [hj]) ≫ b.ι j ≫ e'.inv, e'.hom ≫ b.π j ≫ eqToHom (by rw [hj]), by simp⟩
  have h2 := doubleBraiding_of_retract_of_smul r
    (doubleBraiding_tensor_right_of_smul hs'.symm hs'.symm)
  have h3 : (s - s * s) • 𝟙 (L 1 ⊗ L 2) = 0 := by
    rw [sub_smul, hs', h2, sub_self]
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hs'
    have h4 : 𝟙 (L 1 ⊗ L 2) = 0 := by
      rw [← (β_ (L 1) (L 2)).hom_inv_id, ← Category.comp_id (β_ (L 1) (L 2)).hom,
        ← (β_ (L 2) (L 1)).hom_inv_id, ← Category.assoc (β_ (L 1) (L 2)).hom, ← hs']
      simp
    exact id_nonzero _ h4
  have h5 : s - s * s = 0 := (smul_eq_zero.1 h3).resolve_right (id_nonzero _)
  have h6 : s = 1 := by
    have h7 : s * (1 - s) = 0 := by rw [mul_sub, mul_one]; exact h5
    rcases mul_eq_zero.1 h7 with h8 | h8
    · exact absurd h8 hs0
    · exact (sub_eq_zero.1 h8).symm
  rw [← hs', h6, one_smul]

/-- **The representation of `τ × τ` is a tensor product.** In a braided fusion category with the
fusion rules of `Fib × Fib`, with simple objects `L 0 ≅ 𝟙`, `X = L 1`, `Y = L 2` and
`Z = L 3 ≅ X ⊗ Y`, the representation of the braid group `B_n` on `Hom(Y, Z^{⊗n})` is
equivalent to the tensor product of its representations on `Hom(L 0, X^{⊗n})` and on
`Hom(Y, Y^{⊗n})`, for every `n`. -/
theorem fibFib_nonempty_tprod_equiv (h : HasFusionRules ℂ FusionRules.fibFib L) (n : ℕ) :
    Nonempty (((homRep ℂ (L 0) (L 1) n).tprod (homRep ℂ (L 2) (L 2) n)).Equiv
      (homRep ℂ (L 2) (L 3) n)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨e⟩ := fibFib_nonempty_tensor_iso h
  obtain ⟨e₀⟩ := RealisesFusionRules.unit_iso h
  have hd := fibFib_doubleBraiding h
  let E1 : (L 0 ⟶ tensorPow (L 1) n) ≃ₗ[ℂ] (𝟙_ C ⟶ tensorPow (L 1) n) :=
    Linear.homCongr ℂ e₀ (Iso.refl _)
  let E2 := LinearEquiv.ofBijective _ (fibFib_unitHomTensor_bijective h n)
  let E3 : (L 2 ⟶ tensorPow (L 1) n ⊗ tensorPow (L 2) n) ≃ₗ[ℂ] (L 2 ⟶ tensorPow (L 3) n) :=
    Linear.homCongr ℂ (Iso.refl _)
      ((tensorPowTensorIso (L 1) (L 2) n).symm ≪≫ tensorPowCongr e n)
  refine ⟨Representation.Equiv.mk
    ((TensorProduct.congr E1 (LinearEquiv.refl ℂ _)).trans (E2.trans E3)) fun b => ?_⟩
  apply TensorProduct.ext'
  intro f g
  have h1 : (rep (L 1) n b).hom ⊗ₘ (rep (L 2) n b).hom =
      (tensorPowTensorIso (L 1) (L 2) n).inv ≫ (rep (L 1 ⊗ L 2) n b).hom ≫
        (tensorPowTensorIso (L 1) (L 2) n).hom := by
    rw [rep_tensor_of_monodromy_eq_id (L 1) (L 2) hd n b, Iso.inv_hom_id_assoc]
  have h2 : (rep (L 1 ⊗ L 2) n b).hom ≫ (tensorPowCongr e n).hom =
      (tensorPowCongr e n).hom ≫ (rep (L 3) n b).hom := by
    have h3 := congrArg (fun φ => φ b) (congrArg DFunLike.coe (conjAut_comp_rep e n))
    have h4 : (tensorPowCongr e n).inv ≫ (rep (L 1 ⊗ L 2) n b).hom ≫ (tensorPowCongr e n).hom =
        (rep (L 3) n b).hom := congrArg Iso.hom h3
    rw [← h4, Iso.hom_inv_id_assoc]
  change E3 (E2 (TensorProduct.map E1 LinearMap.id
      ((homRep ℂ (L 0) (L 1) n b f) ⊗ₜ[ℂ] (homRep ℂ (L 2) (L 2) n b g)))) =
    homRep ℂ (L 2) (L 3) n b (E3 (E2 (TensorProduct.map E1 LinearMap.id (f ⊗ₜ[ℂ] g))))
  simp only [TensorProduct.map_tmul, LinearMap.id_apply]
  have hrep : ∀ (A X : C) (f : A ⟶ tensorPow X n),
      homRep ℂ A X n b f = f ≫ (rep X n b).hom := fun _ _ _ => rfl
  simp only [E1, E2, E3, LinearEquiv.coe_coe, Linear.homCongr_apply,
    LinearEquiv.ofBijective_apply, unitHomTensor_tmul, hrep, Iso.refl_hom, Iso.refl_inv,
    Iso.trans_hom, Iso.symm_hom, Category.id_comp, Category.comp_id, Category.assoc]
  rw [← Category.assoc e₀.inv, ← tensorHom_comp_tensorHom, h1]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [h2]

end BraidRep
