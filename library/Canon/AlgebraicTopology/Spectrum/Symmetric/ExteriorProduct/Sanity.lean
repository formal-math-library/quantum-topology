import Canon.AlgebraicTopology.Spectrum.Symmetric.ExteriorProduct
import Canon.AlgebraicTopology.Spectrum.Symmetric.HomotopyRing

open CategoryTheory MonoidalCategory MonObj MonoidalOpposite

universe w v v' u u'

namespace SymmetricSpectrum.SymmetricSpherePairingData

open HomotopySetting SpherePairingData

variable {C : Type u} [Category.{v} C] {S : HomotopySetting.{w} C} {D : Type u'} [Category.{v'} D]
  {L : C ⥤ D} [L.IsLocalization S.stableEquivalence]

/-- Evaluation is natural. -/
private theorem evalSHC_comp' (n : ℤ) {Y Z : D} (f : S.sphereObj L n ⟶ Y) (g : Y ⟶ Z) :
    S.evalSHC L n (f ≫ g) = (S.trueHomotopyLift L n).map g (S.evalSHC L n f) := by
  simp only [evalSHC, CategoryTheory.Functor.map_comp]
  rfl

/-- `πₖ(γf)` on a lifted class. -/
private theorem map_map_liftingInv' {k : ℤ} {X Y : C} (f : X ⟶ Y) (x : (S.trueHomotopy k).obj X) :
    (S.trueHomotopyLift L k).map (L.map f)
        ((Localization.Lifting.iso L S.stableEquivalence (S.trueHomotopy k)
          (S.trueHomotopyLift L k)).inv.app X x) =
      (Localization.Lifting.iso L S.stableEquivalence (S.trueHomotopy k)
          (S.trueHomotopyLift L k)).inv.app Y ((S.trueHomotopy k).map f x) :=
  (ConcreteCategory.congr_hom ((Localization.Lifting.iso L S.stableEquivalence
    (S.trueHomotopy k) (S.trueHomotopyLift L k)).inv.naturality f) x).symm

/-- `ιₐ` moved along `Sᵃ = Sᵇ`. -/
private theorem evalSHC_eqToHom' {a b : ℤ} (h : a = b) :
    S.evalSHC L a (eqToHom (congrArg (S.sphereObj L) h)) =
      (Localization.Lifting.iso L S.stableEquivalence (S.trueHomotopy a)
          (S.trueHomotopyLift L a)).inv.app _
        ((eqToHom (congrArg (fun k => (S.trueHomotopy k).obj (S.gradedSphere b)) h.symm))
          (S.gradedFundamentalClass b)) := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, evalSHC, CategoryTheory.Functor.map_id]
  rfl

variable [MonoidalCategory D] (Q : SpherePairingData S L)

/-- The unit isomorphism, typed on `S⁰`. -/
private noncomputable def u0 : S.sphereObj L 0 ≅ 𝟙_ D := Q.unitIso

/-- A representative of `evalSHC f` is `f`. -/
private theorem evalEquiv_symm_evalSHC' (n : ℤ) {Y : D} (f : S.sphereObj L n ⟶ Y) :
    (Q.evalEquiv n Y).symm (S.evalSHC L n f) = f :=
  (Q.evalEquiv n Y).symm_apply_apply f

/-- The fundamental class is represented by the identity. -/
private theorem evalEquiv_symm_fundamentalClass' (n : ℤ) :
    (Q.evalEquiv n _).symm (S.shcFundamentalClass L n) = 𝟙 (S.sphereObj L n) := by
  apply (Q.evalEquiv n _).injective
  rw [Equiv.apply_symm_apply]
  change _ = (S.trueHomotopyLift L n).map (𝟙 _) (S.shcFundamentalClass L n)
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- A representative of `f_*(x)` is `g_x ≫ f`. -/
private theorem evalEquiv_symm_map' (n : ℤ) {Y Z : D} (f : Y ⟶ Z)
    (x : (S.trueHomotopyLift L n).obj Y) :
    (Q.evalEquiv n Z).symm ((S.trueHomotopyLift L n).map f x) = (Q.evalEquiv n Y).symm x ≫ f := by
  apply (Q.evalEquiv n Z).injective
  rw [Equiv.apply_symm_apply]
  change _ = S.evalSHC L n _
  rw [evalSHC_comp']
  exact congrArg _ ((Q.evalEquiv n Y).apply_symm_apply x).symm

/-- A representative of a class moved along `a = b`. -/
private theorem evalEquiv_symm_eqToHom' {a b : ℤ} (h : a = b) {Y : D}
    (z : (S.trueHomotopyLift L a).obj Y) :
    (Q.evalEquiv b Y).symm ((eqToHom (congrArg (fun k => (S.trueHomotopyLift L k).obj Y) h)) z) =
      eqToHom (congrArg (S.sphereObj L) h.symm) ≫ (Q.evalEquiv a Y).symm z := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp]
  rfl

/-- Flatness at `(m, 0)`. -/
private theorem flatIso_hom_zero_right' (m : ℤ) :
    (Q.flatIso m 0).hom = L.map (Q.smashRightUnit.hom.app (S.gradedSphere m)) ≫
      (ρ_ _).inv ≫ (S.sphereObj L m ◁ Q.unitIso.inv) := by
  have h1 := Q.smashComparison_unit_right (S.gradedSphere m)
  have h2 : L.map (Q.smashRightUnit.hom.app (S.gradedSphere m)) =
      (Q.flatIso m 0).hom ≫ (S.sphereObj L m ◁ Q.unitIso.hom) ≫ (ρ_ _).hom := by
    rw [← h1]
    erw [← Q.flatIso_inv m 0]
    erw [whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc]
  erw [h2, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv,
    Category.comp_id]

/-- Flatness at `(0, n)`. -/
private theorem flatIso_hom_zero_left' (n : ℤ) :
    (Q.flatIso 0 n).hom = L.map (Q.smashLeftUnit.hom.app (S.gradedSphere n)) ≫
      (λ_ _).inv ≫ (Q.unitIso.inv ▷ S.sphereObj L n) := by
  have h1 := Q.smashComparison_unit_left (S.gradedSphere n)
  have h2 : L.map (Q.smashLeftUnit.hom.app (S.gradedSphere n)) =
      (Q.flatIso 0 n).hom ≫ (Q.unitIso.hom ▷ S.sphereObj L n) ≫ (λ_ _).hom := by
    rw [← h1]
    erw [← Q.flatIso_inv 0 n]
    erw [hom_inv_whiskerRight_assoc, Iso.hom_inv_id_assoc]
  erw [h2, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight,
    Category.comp_id]

/-- `α_{m,0}` is `Sᵐ ≅ Sᵐ ∧ 𝟙 ≅ Sᵐ ∧ S⁰`. -/
private theorem spherePairing_zero_right' (m : ℤ) :
    Q.spherePairing m 0 = eqToHom (congrArg (S.sphereObj L) (add_zero m)) ≫
      (ρ_ (S.sphereObj L m)).inv ≫ (S.sphereObj L m ◁ (u0 Q).inv) := by
  apply (Q.evalEquiv (m + 0) _).injective
  rw [spherePairing, Equiv.apply_symm_apply]
  change Q.fundamentalProduct m 0 = S.evalSHC L (m + 0) _
  rw [fundamentalProduct, flatIso_hom_zero_right']
  erw [evalSHC_comp', evalSHC_eqToHom' (add_zero m)]
  erw [CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply, map_map_liftingInv',
    Q.pairing_unit_right m (S.gradedSphere m) (S.gradedFundamentalClass m)]
  rfl

/-- `α_{0,n}` is `Sⁿ ≅ 𝟙 ∧ Sⁿ ≅ S⁰ ∧ Sⁿ`. -/
private theorem spherePairing_zero_left' (n : ℤ) :
    Q.spherePairing 0 n = eqToHom (congrArg (S.sphereObj L) (zero_add n)) ≫
      (λ_ (S.sphereObj L n)).inv ≫ ((u0 Q).inv ▷ S.sphereObj L n) := by
  apply (Q.evalEquiv (0 + n) _).injective
  rw [spherePairing, Equiv.apply_symm_apply]
  change Q.fundamentalProduct 0 n = S.evalSHC L (0 + n) _
  rw [fundamentalProduct, flatIso_hom_zero_left']
  erw [evalSHC_comp', evalSHC_eqToHom' (zero_add n)]
  erw [CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply, map_map_liftingInv',
    Q.pairing_unit_left n (S.gradedSphere n) (S.gradedFundamentalClass n)]
  rfl

variable [SymmetricCategory D] (P : SymmetricSpherePairingData S L) (E : D) [MonObj E]

/-- The unit class `ι ∈ E^0(S) = [S, E]_0`, `S⁰ ∧ S ≅ S⁰ ≅ 𝟙 → E`. -/
noncomputable def unitClass : S.gradedHom L 0 (𝟙_ D) E :=
  (ρ_ _).hom ≫ (u0 P.toSpherePairingData).hom ≫ η[E]

omit [MonObj E] in
/-- `Id_E` through the typed unit isomorphism. -/
private theorem idClass_eq : P.idClass E = ((u0 P.toSpherePairingData).hom ▷ E) ≫ (λ_ E).hom :=
  rfl

/-- `E × f` twists `Sⁿ` past `E`, applies `f`, multiplies. -/
private theorem idCross_eq {X : D} {n : ℤ} (f : S.gradedHom L n X E) :
    P.idCross E f = (α_ _ _ _).inv ≫ ((β_ (S.sphereObj L n) E).hom ▷ X) ≫ (α_ _ _ _).hom ≫
      (E ◁ f) ≫ μ[E] := by
  rw [idCross, cohomologyCross, gradedSmash, spherePairing_zero_left' P.toSpherePairingData]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    comp_whiskerRight_assoc, ← tensorHom_id (u0 P.toSpherePairingData).inv (S.sphereObj L n),
    tensorμ_natural_left_assoc, tensorHom_comp_tensorHom_assoc, idClass_eq,
    inv_hom_whiskerRight_assoc, id_whiskerRight, Category.id_comp]
  simp only [tensorμ, tensorHom_def]
  monoidal

/-- `f × E` is `f ∧ E` followed by `µ`. -/
private theorem crossId_eq {X : D} {n : ℤ} (f : S.gradedHom L n X E) :
    (eqToHom (congrArg (S.sphereObj L) (add_zero n).symm) ▷ (X ⊗ E)) ≫
      P.cohomologyCross E f (P.idClass E) = (α_ _ _ _).inv ≫ (f ▷ E) ≫ μ[E] := by
  rw [cohomologyCross, gradedSmash, spherePairing_zero_right' P.toSpherePairingData]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    comp_whiskerRight_assoc, ← id_tensorHom (S.sphereObj L n) (u0 P.toSpherePairingData).inv,
    tensorμ_natural_left_assoc, tensorHom_comp_tensorHom_assoc, idClass_eq,
    inv_hom_whiskerRight_assoc, id_whiskerRight, Category.id_comp]
  simp only [tensorμ, braiding_tensorUnit_left, tensorHom_def]
  monoidal

omit [L.IsLocalization S.stableEquivalence] [MonObj E] in
/-- The hexagon, `Sⁿ ∧ τ̄_{X,E}` then `τ̄_{Sⁿ,E} ∧ X` is `τ̄_{Sⁿ ∧ X, E}`. -/
private theorem twist_hexagon {X : D} (n : ℤ) :
    (S.sphereObj L n ◁ (β_ X E).hom) ≫ (α_ _ _ _).inv ≫ ((β_ (S.sphereObj L n) E).hom ▷ X) ≫
      (α_ _ _ _).hom = (α_ _ _ _).inv ≫ (β_ (S.sphereObj L n ⊗ X) E).hom := by
  rw [BraidedCategory.braiding_tensor_left_hom, Iso.inv_hom_id_assoc]

/-- `E × ι = Id_E` through `E ∧ S ≅ E`. -/
private theorem idCross_unitClass :
    P.idCross E (unitClass P E) =
      ((u0 P.toSpherePairingData).hom ▷ (E ⊗ 𝟙_ D)) ≫ (λ_ (E ⊗ 𝟙_ D)).hom ≫ (ρ_ E).hom := by
  have h1 : ((β_ (S.sphereObj L 0) E).hom ▷ 𝟙_ D) ≫ (α_ _ _ _).hom ≫
      (E ◁ (ρ_ (S.sphereObj L 0)).hom) = (ρ_ _).hom ≫ (β_ _ E).hom := by
    rw [← rightUnitor_naturality]
    monoidal
  rw [idCross_eq, unitClass, MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, MonObj.mul_one, reassoc_of% h1,
    ← BraidedCategory.braiding_naturality_left_assoc, braiding_tensorUnit_left_assoc,
    Iso.inv_hom_id, Category.comp_id, ← whiskerLeft_rightUnitor_assoc, whisker_exchange_assoc,
    leftUnitor_naturality]

/-- Test (6.7) at `X = Y = S`: the homology exterior product of `x, y ∈ E_*(S)` is, under
`E_*(S) ≅ π_*E`, the ring multiplication of `π_*E` in the order `x · y`.
Catalogue: ht-con-exterior-product-in-generalized-homology-and-cohomology. -/
theorem homologyCross_unit_unit {k l : ℤ} (x : (S.trueHomotopyLift L k).obj (E ⊗ 𝟙_ D))
    (y : (S.trueHomotopyLift L l).obj (E ⊗ 𝟙_ D)) :
    (S.trueHomotopyLift L (k + l)).map ((E ◁ (λ_ (𝟙_ D)).hom) ≫ (ρ_ E).hom)
        (P.homologyCross E x y) =
      P.homotopyMul E ((S.trueHomotopyLift L k).map (ρ_ E).hom x)
        ((S.trueHomotopyLift L l).map (ρ_ E).hom y) := by
  have key : ∀ {A B : D} (a : A ⟶ E ⊗ 𝟙_ D) (b : B ⟶ E ⊗ 𝟙_ D),
      (a ⊗ₘ b) ≫ (tensorμ E (𝟙_ D) E (𝟙_ D) ≫ μ[E] ▷ (𝟙_ D ⊗ 𝟙_ D)) ≫
        (E ◁ (λ_ (𝟙_ D)).hom) ≫ (ρ_ E).hom = ((a ≫ (ρ_ E).hom) ⊗ₘ (b ≫ (ρ_ E).hom)) ≫ μ[E] := by
    intro A B a b
    simp only [tensorμ, braiding_tensorUnit_left, tensorHom_def]
    monoidal
  simp only [homologyCross, homotopyMul, SpherePairingData.derivedPairing, ← evalSHC_comp',
    evalEquiv_symm_map']
  congr 1
  simp only [Category.assoc, ← key]

/-- Test (6.8) at `X = Y = S`: on `[S, E]_*` the cohomology exterior product is `α_{n,n'}`,
then `f ∧ g`, then `µ`, in the order `f · g`.
Catalogue: ht-con-exterior-product-in-generalized-homology-and-cohomology. -/
theorem cohomologyCross_unit_unit {n n' : ℤ} (f : S.gradedHom L n (𝟙_ D) E)
    (g : S.gradedHom L n' (𝟙_ D) E) :
    (ρ_ _).inv ≫ (_ ◁ (λ_ (𝟙_ D)).inv) ≫ P.cohomologyCross E f g =
      P.spherePairing n n' ≫ (((ρ_ _).inv ≫ f) ⊗ₘ ((ρ_ _).inv ≫ g)) ≫ μ[E] := by
  have h : ((S.sphereObj L n ⊗ S.sphereObj L n') ◁ (λ_ (𝟙_ D)).inv) ≫ tensorμ _ _ _ _ =
      (ρ_ _).hom ≫ ((ρ_ _).inv ⊗ₘ (ρ_ _).inv) := by
    rw [tensor_right_unitality]
    simp only [Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id, id_tensorHom_id,
      Category.comp_id]
  rw [cohomologyCross, gradedSmash]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, reassoc_of% h,
    Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc]

/-- The product `homotopyMul` on `π_*E` of this module is the library's
coefficient ring product `coeffMul` on `[S, E]_*` (HomotopyRing), under
`π_l E ≃ SHC(Sˡ, E) ≃ [S, E]_l`.
Catalogue: ht-con-exterior-product-in-generalized-homology-and-cohomology. -/
theorem homotopyMul_eq_coeffMul {l l' : ℤ} (a : (S.trueHomotopyLift L l).obj E)
    (b : (S.trueHomotopyLift L l').obj E) :
    (ρ_ _).hom ≫ (P.evalEquiv (l + l') E).symm (P.homotopyMul E a b) =
      P.coeffMul E ((ρ_ _).hom ≫ (P.evalEquiv l E).symm a)
        ((ρ_ _).hom ≫ (P.evalEquiv l' E).symm b) := by
  have h2 : ∀ (n : ℤ) {Y Z : D} (h : S.sphereObj L n ⟶ Y) (g : Y ⟶ Z),
      (S.trueHomotopyLift L n).map g (S.evalSHC L n h) = S.evalSHC L n (h ≫ g) := by
    intros
    simp only [evalSHC, CategoryTheory.Functor.map_comp]
    rfl
  rw [homotopyMul, derivedPairing, h2]
  erw [(P.evalEquiv (l + l') E).symm_apply_apply]
  rw [coeffMul, gradedSmash]
  simp only [tensorμ, braiding_tensorUnit_right, tensorHom_def,
    Category.assoc]
  monoidal

/-- The Kronecker pairing with the unit `ι ∈ E^0(S)` is the identity,
`⟨ι, w⟩ = w` through `S ∧ Y ≅ Y` (on representatives, `π_{0+j} = π_j`).
Catalogue: ht-con-kronecker-pairing-between-homology-and-cohomology. -/
theorem kroneckerPairing_unitClass {Y : D} {j : ℤ}
    (w : (S.trueHomotopyLift L j).obj (E ⊗ (𝟙_ D ⊗ Y))) :
    (P.evalEquiv (0 + j) (E ⊗ Y)).symm (P.kroneckerPairing E (unitClass P E) w) =
      eqToHom (congrArg (S.sphereObj L) (zero_add j)) ≫ (P.evalEquiv j _).symm w ≫
        (E ◁ (λ_ Y).hom) := by
  simp only [kroneckerPairing, SpherePairingData.gradedAction, SpherePairingData.derivedPairing,
    ← evalSHC_comp', evalEquiv_symm_evalSHC', evalEquiv_symm_fundamentalClass',
    evalEquiv_symm_map', id_tensorHom, idCross_unitClass,
    spherePairing_zero_left' P.toSpherePairingData, Category.assoc]
  congr 1
  rw [comp_whiskerRight, comp_whiskerRight, ← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc, inv_hom_whiskerRight_assoc, ← leftUnitor_inv_naturality_assoc,
    Category.assoc]
  congr 1
  monoidal

/-- The pairing (6.16) with `ι ∈ E^0(S)` is `E_j(S) ≅ π_j E`, `⟨ι, x⟩ = ρ_*(x)`.
Catalogue: ht-con-kronecker-pairing-between-homology-and-cohomology-2. -/
theorem kroneckerPairingSphere_unitClass {j : ℤ} (x : (S.trueHomotopyLift L j).obj (E ⊗ 𝟙_ D)) :
    (P.evalEquiv (0 + j) E).symm (P.kroneckerPairingSphere E (unitClass P E) x) =
      eqToHom (congrArg (S.sphereObj L) (zero_add j)) ≫ (P.evalEquiv j _).symm x ≫
        (ρ_ E).hom := by
  rw [kroneckerPairingSphere, evalEquiv_symm_map', kroneckerPairing_unitClass,
    evalEquiv_symm_map']
  simp only [Category.assoc]
  congr 2
  monoidal

/-- Characterisation (6.12), easiest instance: `E_*(S) ≅ π_*E` (`ρ_*`) is a graded right
`π_*E`-module map, i.e. `IsRightLinear`.
Catalogue: ht-con-adjoint-of-the-kronecker-pairing-cohomology-to-homology-dual. -/
theorem isRightLinear_rightUnitor :
    P.IsRightLinear E (X := 𝟙_ D) fun j x => (S.trueHomotopyLift L j).map (ρ_ E).hom x := by
  refine ⟨fun j x x' => map_add _ x x', fun j l x a => ?_⟩
  have key : ∀ {A B : D} (a : A ⟶ E ⊗ 𝟙_ D) (b : B ⟶ E),
      (a ⊗ₘ (b ≫ (ρ_ E).inv)) ≫ (tensorμ E (𝟙_ D) E (𝟙_ D) ≫ μ[E] ▷ (𝟙_ D ⊗ 𝟙_ D)) ≫
        (E ◁ (ρ_ (𝟙_ D)).hom) ≫ (ρ_ E).hom = ((a ≫ (ρ_ E).hom) ⊗ₘ b) ≫ μ[E] := by
    intro A B a b
    simp only [tensorμ, braiding_tensorUnit_left, tensorHom_def]
    monoidal
  simp only [homologyActRight, homologyCross, homotopyMul, SpherePairingData.derivedPairing,
    ← evalSHC_comp', evalEquiv_symm_map']
  congr 1
  simp only [Category.assoc, ← key]

/-- The unit `ι ∈ E^0(S)` is central (for every homotopy ring spectrum `E`).
Catalogue: ht-def-central-e-cohomology-class. -/
theorem isCentral_unitClass : P.IsCentral E (unitClass P E) := by
  have key : η[E] ▷ E ≫ μ[E] = η[E] ▷ E ≫ (β_ E E).hom ≫ μ[E] := by
    rw [BraidedCategory.braiding_naturality_left_assoc, MonObj.mul_one,
      braiding_tensorUnit_left_assoc, Iso.inv_hom_id, Category.comp_id, MonObj.one_mul]
  rw [IsCentral, crossId_eq, idCross_eq, reassoc_of% (twist_hexagon E 0),
    ← BraidedCategory.braiding_naturality_left_assoc]
  simp only [unitClass, comp_whiskerRight, Category.assoc, key]

/-- If `E` is homotopy commutative, every class `f ∈ [X, E]_n` is central.
Catalogue: ht-def-central-e-cohomology-class. -/
theorem isCentral_of_isCommMonObj [IsCommMonObj E] {X : D} {n : ℤ} (f : S.gradedHom L n X E) :
    P.IsCentral E f := by
  rw [IsCentral, crossId_eq, idCross_eq, reassoc_of% (twist_hexagon E n),
    ← BraidedCategory.braiding_naturality_left_assoc, IsCommMonObj.mul_comm]

/-- Exclusion test: `Id_E ∈ E^0(E)` is central iff `E` is homotopy commutative,
`µ ∘ τ̄_{E,E} = µ`; so a non-commutative `E` has a non-central class.
Catalogue: ht-def-central-e-cohomology-class. -/
theorem isCentral_idClass_iff : P.IsCentral E (P.idClass E) ↔ (β_ E E).hom ≫ μ[E] = μ[E] := by
  rw [IsCentral, crossId_eq, idCross_eq, reassoc_of% (twist_hexagon E 0),
    ← BraidedCategory.braiding_naturality_left_assoc, cancel_epi, idClass_eq,
    comp_whiskerRight_assoc, comp_whiskerRight_assoc, cancel_epi, cancel_epi]
  exact eq_comm

/-- `E × f` is natural in `X`, `E × (f' ∘ (Sⁿ ∧ φ)) = (E × f') ∘ (Sⁿ ∧ E ∧ φ)`. -/
private theorem idCross_natural {X X' : D} {n : ℤ} (φ : X ⟶ X') (f' : S.gradedHom L n X' E) :
    P.idCross E ((S.sphereObj L n ◁ φ) ≫ f') =
      (S.sphereObj L n ◁ (E ◁ φ)) ≫ P.idCross E f' := by
  rw [idCross_eq, idCross_eq, MonoidalCategory.whiskerLeft_comp_assoc,
    ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← associator_inv_naturality_right_assoc]

/-- Characterisation Prop. 6.15(ii), naturality in `Y`:
`(E ∧ ψ)_*⟨f, w⟩ = ⟨f, (E ∧ X ∧ ψ)_* w⟩`.
Catalogue: ht-con-kronecker-pairing-between-homology-and-cohomology. -/
theorem kroneckerPairing_natural_right {X Y Y' : D} {n j : ℤ} (f : S.gradedHom L n X E)
    (ψ : Y ⟶ Y') (w : (S.trueHomotopyLift L j).obj (E ⊗ (X ⊗ Y))) :
    (S.trueHomotopyLift L (n + j)).map (E ◁ ψ) (P.kroneckerPairing E f w) =
      P.kroneckerPairing E f ((S.trueHomotopyLift L j).map (E ◁ (X ◁ ψ)) w) := by
  apply (P.evalEquiv (n + j) _).symm.injective
  simp only [kroneckerPairing, SpherePairingData.gradedAction, SpherePairingData.derivedPairing,
    ← evalSHC_comp', evalEquiv_symm_evalSHC', evalEquiv_symm_map', Category.assoc]
  rw [← whisker_exchange]
  monoidal

/-- Characterisation Prop. 6.17(i), naturality in `X`:
`⟨f' ∘ (Sⁿ ∧ φ), x⟩ = ⟨f', (E ∧ φ)_* x⟩`.
Catalogue: ht-con-kronecker-pairing-between-homology-and-cohomology-2. -/
theorem kroneckerPairingSphere_natural {X X' : D} {n j : ℤ} (φ : X ⟶ X')
    (f' : S.gradedHom L n X' E) (x : (S.trueHomotopyLift L j).obj (E ⊗ X)) :
    P.kroneckerPairingSphere E ((S.sphereObj L n ◁ φ) ≫ f') x =
      P.kroneckerPairingSphere E f' ((S.trueHomotopyLift L j).map (E ◁ φ) x) := by
  apply (P.evalEquiv (n + j) _).symm.injective
  simp only [kroneckerPairingSphere, kroneckerPairing, SpherePairingData.gradedAction,
    SpherePairingData.derivedPairing, ← evalSHC_comp', evalEquiv_symm_evalSHC',
    evalEquiv_symm_map', idCross_natural, Category.assoc]
  monoidal

/-- The adjoint (6.19) sends the central class `ι ∈ E^0(S)` to the isomorphism
`E_*(S) ≅ π_*E`.
Catalogue: ht-con-adjoint-of-the-kronecker-pairing-cohomology-to-homology-dual. -/
theorem kroneckerAdjoint_unitClass (j : ℤ) (x : (S.trueHomotopyLift L j).obj (E ⊗ 𝟙_ D)) :
    (P.evalEquiv j E).symm (P.kroneckerAdjoint E ⟨unitClass P E, isCentral_unitClass P E⟩ j x) =
      (P.evalEquiv j _).symm x ≫ (ρ_ E).hom := by
  rw [kroneckerAdjoint, evalEquiv_symm_eqToHom' P.toSpherePairingData (zero_add j),
    kroneckerPairingSphere_unitClass,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Exclusion test for `IsRightLinear`: a right `π_*E`-linear family is additive, so it sends
`0` to `0` in every degree (a family with `φ_j(0) ≠ 0` is excluded).
Catalogue: ht-con-adjoint-of-the-kronecker-pairing-cohomology-to-homology-dual. -/
theorem IsRightLinear.map_zero {X : D}
    {φ : ∀ j, (S.trueHomotopyLift L j).obj (E ⊗ X) → (S.trueHomotopyLift L j).obj E}
    (h : P.IsRightLinear E φ) (j : ℤ) : φ j 0 = 0 := by
  simpa only [add_zero, left_eq_add] using h.1 j 0 0

end SymmetricSpectrum.SymmetricSpherePairingData

namespace CategoryTheory.ModObj

attribute [local instance] MonoidalCategory.MonoidalLeftAction.monoidalOppositeLeftAction

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] (E : D) [MonObj E]

/-- Test (Mathlib's `IsModHom` over `mop E`): identities and composites of morphisms
of homotopy `E`-modules are morphisms of homotopy `E`-modules, and so is the inverse of one that
is an isomorphism.
Catalogue: ht-def-module-homomorphism-over-a-ring-spectrum. -/
theorem isModHom_id_comp_inv {M N O : D} [ModObj (mop E) M] [ModObj (mop E) N]
    [ModObj (mop E) O] (ϕ : M ⟶ N) (ψ : N ⟶ O) (e : M ≅ N) [IsModHom (mop E) ϕ]
    [IsModHom (mop E) ψ] [IsModHom (mop E) e.hom] :
    Nonempty (IsModHom (mop E) (𝟙 M)) ∧ Nonempty (IsModHom (mop E) (ϕ ≫ ψ)) ∧
      Nonempty (IsModHom (mop E) e.inv) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩⟩

/-- Test (the side of the action): under the local action, `IsModHom (mop E) ϕ` is the square
`a_N ∘ (ϕ ∧ E) = ϕ ∘ a_M` for the RIGHT actions `M ∧ E → M`, `N ∧ E → N`.
Catalogue: ht-def-module-homomorphism-over-a-ring-spectrum. -/
theorem isModHom_iff {M N : D} [ModObj (mop E) M] [ModObj (mop E) N] (ϕ : M ⟶ N) :
    IsModHom (mop E) ϕ ↔
      (ModObj.smul (M := mop E) (X := M) : M ⊗ E ⟶ M) ≫ ϕ =
        (ϕ ▷ E) ≫ (ModObj.smul (M := mop E) (X := N) : N ⊗ E ⟶ N) :=
  ⟨fun h => h.smul_hom, fun h => ⟨h⟩⟩

/-- Characterisation: the action `a_M : M ∧ E → M` of a homotopy `E`-module is a morphism of
`E`-modules out of the free module `M ∧ E` (it is associative).
Catalogue: ht-def-module-homomorphism-over-a-ring-spectrum. -/
theorem isModHom_smul_freeRight {M : D} [ModObj (mop E) M] :
    letI := ModObj.freeRight E M
    IsModHom (mop E) (ModObj.smul (M := mop E) (X := M) : M ⊗ E ⟶ M) := by
  let _ := ModObj.freeRight E M
  have hM : M ◁ μ[E] ≫ ModObj.smul (M := mop E) (X := M) =
      (α_ M E E).inv ≫ (ModObj.smul (M := mop E) (X := M) ▷ E) ≫
        ModObj.smul (M := mop E) (X := M) := ModObj.mul_smul (M := mop E) M
  refine ⟨?_⟩
  change ((α_ M E E).hom ≫ M ◁ μ[E]) ≫ ModObj.smul (M := mop E) (X := M) =
    (ModObj.smul (M := mop E) (X := M) ▷ E) ≫ ModObj.smul (M := mop E) (X := M)
  rw [Category.assoc, hM, Iso.hom_inv_id_assoc]

/-- The free `E`-module on `S` is `E` with its own multiplication: through
`S ∧ E ≅ E` the action of `freeRight E 𝟙` is `µ`.
Catalogue: ht-def-free-module-over-a-ring-spectrum. -/
theorem freeRight_unit_smul [SymmetricCategory D] :
    ((λ_ E).inv ▷ E) ≫ (ModObj.freeRight E (𝟙_ D)).smul ≫ (λ_ E).hom = μ[E] := by
  change ((λ_ E).inv ▷ E) ≫ ((α_ (𝟙_ D) E E).hom ≫ (𝟙_ D ◁ μ[E])) ≫ (λ_ E).hom = μ[E]
  monoidal

/-- Characterisation (freeness, existence half): for `g : X → N` into a homotopy `E`-module,
`a_N ∘ (g ∧ E) : X ∧ E → N` is a morphism of `E`-modules out of the free module.
Catalogue: ht-def-free-module-over-a-ring-spectrum. -/
theorem isModHom_freeRight_lift {N : D} [ModObj (mop E) N] {X : D} (g : X ⟶ N) :
    letI := ModObj.freeRight E X
    Nonempty (IsModHom (mop E) ((g ▷ E) ≫ ModObj.smul (M := mop E) (X := N))) := by
  let _ := ModObj.freeRight E X
  have hN : N ◁ μ[E] ≫ ModObj.smul (M := mop E) (X := N) =
      (α_ N E E).inv ≫ (ModObj.smul (M := mop E) (X := N) ▷ E) ≫
        ModObj.smul (M := mop E) (X := N) := ModObj.mul_smul (M := mop E) N
  refine ⟨⟨?_⟩⟩
  change ((α_ X E E).hom ≫ X ◁ μ[E]) ≫ (g ▷ E ≫ ModObj.smul (M := mop E) (X := N)) =
    ((g ▷ E ≫ ModObj.smul (M := mop E) (X := N)) ▷ E) ≫ ModObj.smul (M := mop E) (X := N)
  rw [Category.assoc, whisker_exchange_assoc, hN, comp_whiskerRight_assoc,
    associator_inv_naturality_left_assoc, Iso.hom_inv_id_assoc]

end CategoryTheory.ModObj
