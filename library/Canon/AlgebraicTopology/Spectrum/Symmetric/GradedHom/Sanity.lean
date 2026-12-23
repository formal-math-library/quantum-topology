import Canon.AlgebraicTopology.Spectrum.Symmetric.GradedHom

open CategoryTheory MonoidalCategory

universe w v v' u u'

namespace SymmetricSpectrum.HomotopySetting

variable {C : Type u} [Category.{v} C] {S : HomotopySetting.{w} C} {D : Type u'} [Category.{v'} D]
  {L : C ⥤ D}

/-- Degree one: `[X, Y]_1 = SHC(Σ^∞S¹ ∧^L X, Y)` with `Σ^∞S¹ = F₀S¹` (homological grading: not
the desuspension `F₁S⁰ = S⁻¹`). -/
theorem gradedHom_one [MonoidalCategory D] (X Y : D) :
    S.gradedHom L 1 X Y = (L.obj (S.free 0 1) ⊗ X ⟶ Y) := rfl

/-- Evaluation is natural, `(f ≫ g)_*(ιₙ) = g_*(f_*(ιₙ))`. -/
theorem evalSHC_comp [L.IsLocalization S.stableEquivalence] (n : ℤ) {Y Z : D}
    (f : S.sphereObj L n ⟶ Y) (g : Y ⟶ Z) :
    S.evalSHC L n (f ≫ g) = (S.trueHomotopyLift L n).map g (S.evalSHC L n f) := by
  simp only [evalSHC, CategoryTheory.Functor.map_comp]
  rfl

/-- Evaluation at the fundamental class of the identity, `(id)_*(ιₙ) = ιₙ`. -/
theorem evalSHC_id [L.IsLocalization S.stableEquivalence] (n : ℤ) :
    S.evalSHC L n (𝟙 (S.sphereObj L n)) = S.shcFundamentalClass L n := by
  rw [evalSHC, CategoryTheory.Functor.map_id]
  rfl

/-- `πₖ(γf)` on a class moved along `L ⋙ πₖ ≅ πₖ` is `πₖ(f)` of the class, moved. -/
theorem map_map_liftingInv [L.IsLocalization S.stableEquivalence] {k : ℤ} {X Y : C}
    (f : X ⟶ Y) (x : (S.trueHomotopy k).obj X) :
    (S.trueHomotopyLift L k).map (L.map f)
        ((Localization.Lifting.iso L S.stableEquivalence (S.trueHomotopy k)
          (S.trueHomotopyLift L k)).inv.app X x) =
      (Localization.Lifting.iso L S.stableEquivalence (S.trueHomotopy k)
          (S.trueHomotopyLift L k)).inv.app Y ((S.trueHomotopy k).map f x) :=
  (ConcreteCategory.congr_hom ((Localization.Lifting.iso L S.stableEquivalence
    (S.trueHomotopy k) (S.trueHomotopyLift L k)).inv.naturality f) x).symm

/-- `ιₐ` moved along `Sᵃ = Sᵇ` (`a = b`) is `ι_b` moved along `π_b = πₐ`. -/
theorem evalSHC_eqToHom [L.IsLocalization S.stableEquivalence] {a b : ℤ} (h : a = b) :
    S.evalSHC L a (eqToHom (congrArg (S.sphereObj L) h)) =
      (Localization.Lifting.iso L S.stableEquivalence (S.trueHomotopy a)
          (S.trueHomotopyLift L a)).inv.app _
        ((eqToHom (congrArg (fun k => (S.trueHomotopy k).obj (S.gradedSphere b)) h.symm))
          (S.gradedFundamentalClass b)) := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, evalSHC, CategoryTheory.Functor.map_id]
  rfl

/-- Evaluation after `Sᵃ = Sᵇ` (`a = b`) is evaluation, moved along `π_b = πₐ`. -/
theorem evalSHC_eqToHom_comp [L.IsLocalization S.stableEquivalence] {a b : ℤ} (h : a = b)
    {Y : D} (f : S.sphereObj L b ⟶ Y) :
    S.evalSHC L a (eqToHom (congrArg (S.sphereObj L) h) ≫ f) =
      (eqToHom (congrArg (fun k => (S.trueHomotopyLift L k).obj Y) h.symm)) (S.evalSHC L b f) := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp]
  rfl

/-- The lifted class commutes with a transport of degrees `a = b`. -/
theorem map_liftingInv_eqToHom [L.IsLocalization S.stableEquivalence] {a b : ℤ} (h : a = b)
    {X : C} {Y : D} (f : L.obj X ⟶ Y) (z : (S.trueHomotopy a).obj X) :
    (S.trueHomotopyLift L b).map f
        ((Localization.Lifting.iso L S.stableEquivalence (S.trueHomotopy b)
          (S.trueHomotopyLift L b)).inv.app X
            ((eqToHom (congrArg (fun k => (S.trueHomotopy k).obj X) h)) z)) =
      (eqToHom (congrArg (fun k => (S.trueHomotopyLift L k).obj Y) h))
        ((S.trueHomotopyLift L a).map f
          ((Localization.Lifting.iso L S.stableEquivalence (S.trueHomotopy a)
            (S.trueHomotopyLift L a)).inv.app X z)) := by
  subst h
  rfl

end SymmetricSpectrum.HomotopySetting

namespace SymmetricSpectrum.SpherePairingData

open HomotopySetting

variable {C : Type u} [Category.{v} C] {S : HomotopySetting.{w} C}
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] {L : C ⥤ D}
  [L.IsLocalization S.stableEquivalence] (P : SpherePairingData S L)

/-- `[X, Y]_0 = SHC(X, Y)`: precomposition with `𝕊 ∧^L X ≅ 𝟙 ∧^L X ≅ X` is a bijection
`SHC(X, Y) → [X, Y]_0`. -/
theorem gradedHom_zero_bijective (X Y : D) :
    Function.Bijective
      (fun f : X ⟶ Y => ((P.unitIso.hom ▷ X) ≫ (λ_ X).hom ≫ f : S.gradedHom L 0 X Y)) := by
  have key : ∀ {A B : D} (i : A ⟶ B) [IsIso i], Function.Bijective (fun f : B ⟶ Y => i ≫ f) :=
    fun i _ => ⟨fun _ _ h => (cancel_epi i).1 h, fun g => ⟨inv i ≫ g, IsIso.hom_inv_id_assoc i g⟩⟩
  have h := key ((P.unitIso.hom ▷ X) ≫ (λ_ X).hom)
  simp only [Category.assoc] at h
  exact h

/-- The fundamental class is represented by the identity of `Sⁿ`. -/
theorem evalEquiv_symm_fundamentalClass (n : ℤ) :
    (P.evalEquiv n _).symm (S.shcFundamentalClass L n) = 𝟙 (S.sphereObj L n) := by
  apply (P.evalEquiv n _).injective
  rw [Equiv.apply_symm_apply]
  change _ = (S.trueHomotopyLift L n).map (𝟙 _) (S.shcFundamentalClass L n)
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- A representative of `f_*(x)` is `g_x ≫ f`. -/
theorem evalEquiv_symm_map (n : ℤ) {Y Z : D} (f : Y ⟶ Z) (x : (S.trueHomotopyLift L n).obj Y) :
    (P.evalEquiv n Z).symm ((S.trueHomotopyLift L n).map f x) = (P.evalEquiv n Y).symm x ≫ f := by
  apply (P.evalEquiv n Z).injective
  rw [Equiv.apply_symm_apply]
  change _ = S.evalSHC L n _
  rw [evalSHC_comp]
  exact congrArg _ ((P.evalEquiv n Y).apply_symm_apply x).symm

/-- Flatness at `(m, 0)` is the point-set right unit, then `ρ⁻¹`, then `unitIso⁻¹`
(from the right unit law of the comparison). -/
theorem flatIso_hom_zero_right (m : ℤ) :
    (P.flatIso m 0).hom = L.map (P.smashRightUnit.hom.app (S.gradedSphere m)) ≫
      (ρ_ _).inv ≫ (S.sphereObj L m ◁ P.unitIso.inv) := by
  have h1 := P.smashComparison_unit_right (S.gradedSphere m)
  have h2 : L.map (P.smashRightUnit.hom.app (S.gradedSphere m)) =
      (P.flatIso m 0).hom ≫ (S.sphereObj L m ◁ P.unitIso.hom) ≫ (ρ_ _).hom := by
    rw [← h1]
    erw [← P.flatIso_inv m 0]
    erw [whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc]
  erw [h2, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv,
    Category.comp_id]

theorem flatIso_hom_zero_left (n : ℤ) :
    (P.flatIso 0 n).hom = L.map (P.smashLeftUnit.hom.app (S.gradedSphere n)) ≫
      (λ_ _).inv ≫ (P.unitIso.inv ▷ S.sphereObj L n) := by
  have h1 := P.smashComparison_unit_left (S.gradedSphere n)
  have h2 : L.map (P.smashLeftUnit.hom.app (S.gradedSphere n)) =
      (P.flatIso 0 n).hom ≫ (P.unitIso.hom ▷ S.sphereObj L n) ≫ (λ_ _).hom := by
    rw [← h1]
    erw [← P.flatIso_inv 0 n]
    erw [hom_inv_whiskerRight_assoc, Iso.hom_inv_id_assoc]
  erw [h2, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight,
    Category.comp_id]

/-- Characterisation: `(α_{m,n})_*(ι_{m+n}) = ιₘ · ιₙ` (moved to `Sᵐ ∧^L Sⁿ` by flatness). -/
theorem evalSHC_spherePairing (m n : ℤ) :
    S.evalSHC L (m + n) (P.spherePairing m n) = P.fundamentalProduct m n :=
  (P.evalEquiv (m + n) _).apply_symm_apply _

/-- Uniqueness: every `f : S^{m+n} → Sᵐ ∧^L Sⁿ` with `f_*(ι_{m+n}) = ιₘ · ιₙ` is `α_{m,n}`. -/
theorem spherePairing_unique (m n : ℤ)
    (f : S.sphereObj L (m + n) ⟶ S.sphereObj L m ⊗ S.sphereObj L n)
    (hf : S.evalSHC L (m + n) f = P.fundamentalProduct m n) : f = P.spherePairing m n :=
  (P.evalEquiv (m + n) _).injective (hf.trans (P.evalSHC_spherePairing m n).symm)

theorem spherePairing_zero_right (m : ℤ) :
    P.spherePairing m 0 = eqToHom (congrArg (S.sphereObj L) (add_zero m)) ≫
      (ρ_ (S.sphereObj L m)).inv ≫ (S.sphereObj L m ◁ P.unitIso.inv) := by
  apply (P.evalEquiv (m + 0) _).injective
  rw [spherePairing, Equiv.apply_symm_apply]
  change P.fundamentalProduct m 0 = S.evalSHC L (m + 0) _
  rw [fundamentalProduct, flatIso_hom_zero_right]
  erw [evalSHC_comp, evalSHC_eqToHom (add_zero m)]
  erw [CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply, map_map_liftingInv,
    P.pairing_unit_right m (S.gradedSphere m) (S.gradedFundamentalClass m)]
  rfl

theorem spherePairing_zero_left (n : ℤ) :
    P.spherePairing 0 n = eqToHom (congrArg (S.sphereObj L) (zero_add n)) ≫
      (λ_ (S.sphereObj L n)).inv ≫ (P.unitIso.inv ▷ S.sphereObj L n) := by
  apply (P.evalEquiv (0 + n) _).injective
  rw [spherePairing, Equiv.apply_symm_apply]
  change P.fundamentalProduct 0 n = S.evalSHC L (0 + n) _
  rw [fundamentalProduct, flatIso_hom_zero_left]
  erw [evalSHC_comp, evalSHC_eqToHom (zero_add n)]
  erw [CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply, map_map_liftingInv,
    P.pairing_unit_left n (S.gradedSphere n) (S.gradedFundamentalClass n)]
  rfl

/-- `α_{0,0} : S⁰ → S⁰ ∧^L S⁰` is the inverse of the unit isomorphism
`S⁰ ∧^L S⁰ ≅ 𝟙 ∧^L S⁰ ≅ S⁰` (normalization, (4.3) and Proposition 4.4). -/
theorem spherePairing_zero_zero :
    P.spherePairing 0 0 = eqToHom (congrArg (S.sphereObj L) (add_zero 0)) ≫
      (whiskerRightIso P.unitIso (S.sphereObj L 0) ≪≫ λ_ (S.sphereObj L 0)).inv := by
  rw [spherePairing_zero_left]
  rfl

/-- Proposition 4.4 over the carrier: every sphere pairing `α_{m,n}` is an isomorphism. -/
theorem isIso_spherePairing (m n : ℤ) : IsIso (P.spherePairing m n) := by
  have hb : ∀ Y : D, Function.Bijective (fun f : S.sphereObj L m ⊗ S.sphereObj L n ⟶ Y =>
      (S.trueHomotopyLift L (m + n)).map f (P.fundamentalProduct m n)) := fun Y => by
    have hpre : Function.Bijective (fun f : S.sphereObj L m ⊗ S.sphereObj L n ⟶ Y =>
        (P.flatIso m n).hom ≫ f) :=
      ⟨fun _ _ h => (cancel_epi _).1 h, fun g => ⟨(P.flatIso m n).inv ≫ g,
        Iso.hom_inv_id_assoc _ g⟩⟩
    convert (P.represents_pairing m n Y).comp hpre using 1
    funext f
    rw [Function.comp_apply, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
    rfl
  obtain ⟨β, hβ⟩ := (hb _).2 (S.shcFundamentalClass L (m + n))
  refine ⟨β, (P.represents (m + n) _).1 ?_, (hb _).1 ?_⟩
  · rw [evalSHC_comp, evalSHC_spherePairing, evalSHC_id]
    exact hβ
  · change (S.trueHomotopyLift L (m + n)).map (β ≫ P.spherePairing m n) _ =
      (S.trueHomotopyLift L (m + n)).map (𝟙 _) _
    have hβ' : (S.trueHomotopyLift L (m + n)).map β (P.fundamentalProduct m n) =
        S.shcFundamentalClass L (m + n) := hβ
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
      ConcreteCategory.comp_apply, hβ']
    exact P.evalSHC_spherePairing m n

/-- The derived product of fundamental classes is the point-set product `ιₘ · ιₙ` moved along
flatness (the derived and point-set pairings agree on spheres). -/
theorem derivedPairing_fundamentalClass (m n : ℤ) :
    P.derivedPairing (S.shcFundamentalClass L m) (S.shcFundamentalClass L n) =
      P.fundamentalProduct m n := by
  rw [derivedPairing, evalEquiv_symm_fundamentalClass, evalEquiv_symm_fundamentalClass,
    id_tensorHom_id, Category.comp_id]
  exact P.evalSHC_spherePairing m n

/-- Naturality in the left variable: `f_*(x) · y = (f ∧ Y')_*(x · y)`. -/
theorem derivedPairing_map_left {n n' : ℤ} {Y Z Y' : D} (f : Y ⟶ Z)
    (x : (S.trueHomotopyLift L n).obj Y) (y : (S.trueHomotopyLift L n').obj Y') :
    P.derivedPairing ((S.trueHomotopyLift L n).map f x) y =
      (S.trueHomotopyLift L (n + n')).map (f ▷ Y') (P.derivedPairing x y) := by
  rw [derivedPairing, derivedPairing, ← evalSHC_comp, evalEquiv_symm_map]
  congr 1
  simp only [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]

/-- `g_*(x)` is the class of `S^{n+m} → Sⁿ ∧^L Sᵐ → Sⁿ ∧^L X → Y` (`α_{n,m}`, `Sⁿ ∧ g_x`, `g`). -/
theorem gradedAction_eq {n m : ℤ} {X Y : D} (g : S.gradedHom L n X Y)
    (x : (S.trueHomotopyLift L m).obj X) :
    P.gradedAction g x = S.evalSHC L (n + m)
      (P.spherePairing n m ≫ (S.sphereObj L n ◁ (P.evalEquiv m X).symm x) ≫ g) := by
  rw [gradedAction, derivedPairing, evalEquiv_symm_fundamentalClass, id_tensorHom,
    ← evalSHC_comp, Category.assoc]

/-- Unitality: the unit class `𝕊 ∧^L X ≅ 𝟙 ∧^L X ≅ X` of `[X, X]_0` acts as the identity of
`πₘ X`, along `0 + m = m`. -/
theorem gradedAction_unit {m : ℤ} {X : D} (x : (S.trueHomotopyLift L m).obj X) :
    P.gradedAction ((P.unitIso.hom ▷ X) ≫ (λ_ X).hom : S.gradedHom L 0 X X) x =
      (eqToHom (congrArg (fun k => (S.trueHomotopyLift L k).obj X) (zero_add m).symm)) x := by
  have h : ((λ_ (S.sphereObj L m)).inv ≫ (P.unitIso.inv ▷ S.sphereObj L m)) ≫
      (S.sphereObj L 0 ◁ (P.evalEquiv m X).symm x) ≫ (P.unitIso.hom ▷ X) ≫ (λ_ X).hom =
        (P.evalEquiv m X).symm x := by
    erw [Category.assoc, whisker_exchange_assoc, inv_hom_whiskerRight_assoc,
      leftUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [gradedAction_eq, spherePairing_zero_left]
  erw [Category.assoc, h, evalSHC_eqToHom_comp (zero_add m)]
  exact congrArg _ ((P.evalEquiv m X).apply_symm_apply x)

/-- The action is graded composition on `[𝕊, −]_*`: `g_*(x)` is the class of `g ∘ g_x`, with
`g_x ∈ [𝕊, X]_m` representing `x`. -/
theorem gradedAction_eq_gradedComp {n m : ℤ} {X Y : D} (g : S.gradedHom L n X Y)
    (x : (S.trueHomotopyLift L m).obj X) :
    P.gradedAction g x = S.evalSHC L (n + m)
      ((ρ_ _).inv ≫ P.gradedComp g ((ρ_ _).hom ≫ (P.evalEquiv m X).symm x)) := by
  rw [gradedAction_eq]
  congr 1
  simp only [gradedComp, whiskerRight_id, whiskerLeft_comp, whiskerLeft_rightUnitor,
    Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]

/-- Graded composition is natural in the target: `(k ∘ f) ∘ g = k ∘ (f ∘ g)` for `k : Z → W`. -/
theorem gradedComp_comp {m n : ℤ} {X Y Z W : D} (f : S.gradedHom L m Y Z)
    (g : S.gradedHom L n X Y) (k : Z ⟶ W) :
    P.gradedComp (f ≫ k) g = P.gradedComp f g ≫ k := by
  simp only [gradedComp, Category.assoc]

/-- Left unitality: the unit class `𝕊 ∧^L Y ≅ 𝟙 ∧^L Y ≅ Y` of `[Y, Y]_0` is a left unit for
graded composition, along `0 + n = n`. -/
theorem gradedComp_unit_left {n : ℤ} {X Y : D} (g : S.gradedHom L n X Y) :
    P.gradedComp ((P.unitIso.hom ▷ Y) ≫ (λ_ Y).hom : S.gradedHom L 0 Y Y) g =
      (eqToHom (congrArg (S.sphereObj L) (zero_add n)) ▷ X) ≫ g := by
  rw [gradedComp, spherePairing_zero_left]
  erw [comp_whiskerRight, comp_whiskerRight, Category.assoc]
  congr 1
  erw [Category.assoc, associator_naturality_left_assoc, whisker_exchange_assoc,
    inv_hom_whiskerRight_assoc, leftUnitor_naturality, leftUnitor_tensor_hom, Category.assoc,
    Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc]

/-- Right unitality: the unit class `𝕊 ∧^L X ≅ 𝟙 ∧^L X ≅ X` of `[X, X]_0` is a right unit for
graded composition, along `m + 0 = m`. -/
theorem gradedComp_unit_right {m : ℤ} {X Y : D} (f : S.gradedHom L m X Y) :
    P.gradedComp f ((P.unitIso.hom ▷ X) ≫ (λ_ X).hom : S.gradedHom L 0 X X) =
      (eqToHom (congrArg (S.sphereObj L) (add_zero m)) ▷ X) ≫ f := by
  rw [gradedComp, spherePairing_zero_right]
  erw [comp_whiskerRight, comp_whiskerRight, Category.assoc]
  congr 1
  erw [Category.assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    inv_hom_whiskerRight_assoc, triangle_assoc_comp_right_inv_assoc, whiskerLeft_inv_hom_assoc]

section Symmetric

variable [SymmetricCategory D] (P : SymmetricSpherePairingData S L)

/-- On `[𝕊, −]_*` the graded smash pairing is `α_{n,n'}` followed by `g ∧^L g'`. -/
theorem gradedSmash_unit {n n' : ℤ} {Y Y' : D} (g : S.gradedHom L n (𝟙_ D) Y)
    (g' : S.gradedHom L n' (𝟙_ D) Y') :
    (ρ_ _).inv ≫ (_ ◁ (λ_ (𝟙_ D)).inv) ≫ P.gradedSmash g g' =
      P.spherePairing n n' ≫ (((ρ_ _).inv ≫ g) ⊗ₘ ((ρ_ _).inv ≫ g')) := by
  have h : ((S.sphereObj L n ⊗ S.sphereObj L n') ◁ (λ_ (𝟙_ D)).inv) ≫ tensorμ _ _ _ _ =
      (ρ_ _).hom ≫ ((ρ_ _).inv ⊗ₘ (ρ_ _).inv) := by
    rw [tensor_right_unitality]
    simp only [Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id, id_tensorHom_id,
      Category.comp_id]
  rw [SymmetricSpherePairingData.gradedSmash, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc, reassoc_of% h, Iso.inv_hom_id_assoc,
    tensorHom_comp_tensorHom]

/-- The derived pairing is the graded smash pairing at `X = X' = 𝕊`, read through evaluation
(the source's definition of (4.13) from (4.7)). -/
theorem derivedPairing_eq_gradedSmash {n n' : ℤ} {Y Y' : D} (x : (S.trueHomotopyLift L n).obj Y)
    (y : (S.trueHomotopyLift L n').obj Y') :
    P.derivedPairing x y = S.evalSHC L (n + n') ((ρ_ _).inv ≫ (_ ◁ (λ_ (𝟙_ D)).inv) ≫
      P.gradedSmash ((ρ_ _).hom ≫ (P.evalEquiv n Y).symm x)
        ((ρ_ _).hom ≫ (P.evalEquiv n' Y').symm y)) := by
  rw [gradedSmash_unit]
  simp only [Iso.inv_hom_id_assoc]
  rfl

/-- `ιₙ ∧ ι_{n'} = α_{n,n'}`: the graded smash of the identity classes in `[𝕊, Sⁿ]_n` and
`[𝕊, S^{n'}]_{n'}` is the sphere pairing. -/
theorem gradedSmash_fundamental (n n' : ℤ) :
    (ρ_ _).inv ≫ (_ ◁ (λ_ (𝟙_ D)).inv) ≫
      P.gradedSmash (ρ_ (S.sphereObj L n)).hom (ρ_ (S.sphereObj L n')).hom =
        P.spherePairing n n' := by
  rw [gradedSmash_unit]
  simp only [Iso.inv_hom_id, id_tensorHom_id, Category.comp_id]

end Symmetric

end SymmetricSpectrum.SpherePairingData

namespace SymmetricSpectrum.SymmetricSpherePairingData

open HomotopySetting SpherePairingData

variable {C : Type u} [Category.{v} C] {S : HomotopySetting.{w} C}
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [SymmetricCategory D] {L : C ⥤ D}
  [L.IsLocalization S.stableEquivalence] (P : SymmetricSpherePairingData S L)

/-- Flatness carries the symmetry of `∧^L` to the point-set twist,
`(Sᵐ ∧^L Sⁿ ≅ γ(Sᵐ ∧ Sⁿ)) ≫ τ̄ = γ(τ) ≫ (Sⁿ ∧^L Sᵐ ≅ γ(Sⁿ ∧ Sᵐ))`. -/
theorem flatIso_hom_braiding (m n : ℤ) :
    (P.flatIso m n).hom ≫ (β_ _ _).hom =
      L.map ((P.smashTwist.hom.app (S.gradedSphere m)).app (S.gradedSphere n)) ≫
        (P.flatIso n m).hom := by
  rw [← cancel_epi (P.flatIso m n).inv, Iso.inv_hom_id_assoc, P.flatIso_inv m n,
    ← Category.assoc, ← P.smashComparison_braiding, Category.assoc, ← P.flatIso_inv n m,
    Iso.inv_hom_id, Category.comp_id]

/-- Graded commutativity of the sphere pairing, `τ̄ ∘ α_{m,n} = (−1)^{mn} α_{n,m}` (after
`S^{m+n} = S^{n+m}`), read through representability of `π_{m+n}` by `S^{m+n}` (Schwede, (4.3)
and Theorem I.6.16): the two morphisms have evaluations differing by the sign `(−1)^{mn}`. -/
theorem evalSHC_spherePairing_braiding (m n : ℤ) :
    S.evalSHC L (m + n) (P.spherePairing m n ≫ (β_ _ _).hom) =
      ((m * n).negOnePow : ℤ) • S.evalSHC L (m + n)
        (eqToHom (congrArg (S.sphereObj L) (add_comm m n)) ≫ P.spherePairing n m) := by
  rw [evalSHC_comp, evalSHC_spherePairing, evalSHC_eqToHom_comp (add_comm m n),
    evalSHC_spherePairing, fundamentalProduct, fundamentalProduct,
    ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, flatIso_hom_braiding,
    CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply, map_map_liftingInv,
    P.pairing_comm n m, map_zsmul, map_zsmul, map_zsmul, smul_smul, mul_comm n m,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  erw [map_liftingInv_eqToHom (add_comm m n)]
  have key : ∀ {A B : AddCommGrpCat.{w}} (p : A = B) (q : B = A) (a : A),
      (eqToHom q) ((eqToHom p) a) = a := fun p _ _ => by subst p; rfl
  exact (key _ _ _).symm

end SymmetricSpectrum.SymmetricSpherePairingData

namespace SymmetricSpectrum.SpherePairingData

open HomotopySetting

variable {C : Type u} [Category.{v} C] {S : HomotopySetting.{w} C}
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] {L : C ⥤ D}
  [L.IsLocalization S.stableEquivalence] (P : SpherePairingData S L)

section Shift

variable {susp : D ⥤ D} (e : susp ≅ tensorLeft (S.sphereObj L 1))

/-- `ν^* : [X, Y]_{n+1} → [ΣX, Y]_n` is a bijection. -/
theorem gradedHomSuspSource_bijective [∀ m k, IsIso (P.spherePairing m k)] (n : ℤ) (X Y : D) :
    Function.Bijective (P.gradedHomSuspSource e n (X := X) (Y := Y)) :=
  ⟨fun f g h => (cancel_epi (P.gradingShiftIso e n X).hom).1 h,
    fun g => ⟨(P.gradingShiftIso e n X).inv ≫ g, by
      simp only [gradedHomSuspSource, Iso.hom_inv_id_assoc]⟩⟩

/-- In symmetric monoidal `SHC`, `ν^*` inverts graded composition with the suspension class
`σ_X ∈ [X, ΣX]_1`: `(ν^* g) ∘ σ_X = g`. -/
theorem gradedComp_gradedHomSuspSource [SymmetricCategory D] [∀ m k, IsIso (P.spherePairing m k)]
    (n : ℤ) {X Y : D}
    (g : S.gradedHom L (n + 1) X Y) :
    P.gradedComp (P.gradedHomSuspSource e n g) (e.inv.app X : S.gradedHom L 1 X (susp.obj X)) =
      g := by
  have h : (P.spherePairing n 1 ▷ X) ≫ (α_ _ _ _).hom ≫ (S.sphereObj L n ◁ e.inv.app X) =
      (P.gradingShiftIso e n X).inv := by
    simp only [gradingShiftIso, curriedTensor_obj_obj, Iso.trans_inv, whiskerRightIso_inv,
      Iso.symm_inv, asIso_hom, whiskerLeftIso_inv, Iso.app_inv, Category.assoc]
  rw [gradedComp, gradedHomSuspSource, reassoc_of% h, Iso.inv_hom_id_assoc]

/-- `ν̄^* ∘ Σ` is graded composition with the suspension class `σ_Y ∈ [Y, ΣY]_1`. -/
theorem gradedHomSuspTarget_eq_gradedComp {n : ℤ} {X Y : D} (g : S.gradedHom L n X Y) :
    P.gradedHomSuspTarget e g =
      P.gradedComp (e.inv.app Y : S.gradedHom L 1 Y (susp.obj Y)) g := by
  rw [gradedHomSuspTarget, gradedComp, ← e.inv.naturality g]
  rfl

/-- `ν̄^* ∘ Σ` is natural in `Y`: `Σ(h ∘ g) ∘ ν̄ = Σh ∘ (Σg ∘ ν̄)`. -/
theorem gradedHomSuspTarget_comp {n : ℤ} {X Y Y' : D} (g : S.gradedHom L n X Y) (h : Y ⟶ Y') :
    P.gradedHomSuspTarget e (g ≫ h) = P.gradedHomSuspTarget e g ≫ susp.map h := by
  simp only [gradedHomSuspTarget, Functor.map_comp, Category.assoc]

end Shift

end SymmetricSpectrum.SpherePairingData
