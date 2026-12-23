import Canon.Lemmas.DerivedGeometry.EtaleLift.ModelComparison
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothModel
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareTests
import Canon.Lemmas.DerivedGeometry.EtaleLift.TestTransfer

/-!
# Tests near a point of standard smoothness

Let `φ : R ⟶ B` be flat and `c` a cycle of degree zero of `B` such that `H₀(B)_c` is standard
smooth over `H₀(R)`.  A test of positive degree into a module on which `c` is invertible extends
to a model of the localisation, which has the homology of a standard smooth model, and is null.

## Main results

* `DerivedGeometry.SquareExtension.exists_extension_to_shift`: extension of tests.
* `CommDGAlgCat.exists_primitive_of_isStandardSmooth`: local nullity.
-/

universe u

open CategoryTheory DirectSum TrivSqZeroExt DerivedGeometry

namespace DerivedGeometry.SquareExtension

open CommDGAlgCat

variable {k : Type u} [CommRing k] {B C : CommDGAlgCat.{u} k} {L : B ⟶ C} {n : ℕ}
  {f : Fin n → MvPolynomial (Fin n) (zeroCycles B)} (P : SquareExtension L f) {T : Type u}
  [CommRing T] [Algebra k T] {N : Type u} [AddCommGroup N] [Module k N] [Module T N]
  [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] {j : ℤ}

include P in
/-- A map to `T ⊕ N[j]` extends along an extension by square cells once its part in degree zero
extends to a ring map on `H₀`. -/
theorem exists_extension_to_shift (hj : j ≠ 0) (τ : B ⟶ squareZeroShift k T N j)
    (χ : C.homologyZero →+* T)
    (hχ : ∀ z : zeroCycles B, χ (zeroCycleClass C (zeroCyclesMap L z)) =
      TrivSqZeroExt.fst (τ.hom.toAlgHom z.1 : TrivSqZeroExt T N)) :
    ∃ τ' : C ⟶ squareZeroShift k T N j, L ≫ τ' = τ := by
  let a : Fin n → zeroCycles (squareZeroShift k T N j) := fun i =>
    ⟨(inl (χ (zeroCycleClass C (P.x i))) : TrivSqZeroExt T N),
      ⟨fun h => absurd rfl h, fun _ => snd_inl N _⟩, rfl⟩
  let π : zeroCycles (squareZeroShift k T N j) →+* T :=
    (fstHom k T N).toRingHom.comp (zeroCycles (squareZeroShift k T N j)).val.toRingHom
  obtain ⟨τ', h, -, -⟩ := P.exists_desc τ a (fun _ => 0) fun l => by
    set v := MvPolynomial.eval₂ (zeroCyclesMap τ).toRingHom a (f l) with hv
    suffices h : π v = 0 by
      refine (map_zero (squareZeroShift k T N j).obj.d).trans (Eq.symm ?_)
      exact TrivSqZeroExt.ext (x := (v.1 : TrivSqZeroExt T N)) (y := 0) h (v.2.1.2 hj.symm)
    rw [hv, MvPolynomial.eval₂_comp_left,
      show π.comp (zeroCyclesMap τ).toRingHom =
        (χ.comp (zeroCycleClass C)).comp (zeroCyclesMap L).toRingHom from
        RingHom.ext fun z => (hχ z).symm,
      show ⇑π ∘ a = ⇑(χ.comp (zeroCycleClass C)) ∘ P.x from funext fun i => fst_inl N _,
      ← MvPolynomial.eval₂_comp_left, RingHom.comp_apply,
      (zeroCycleClass_eq_zero_iff _).2 ⟨(P.y l).1, by simp, P.d_y l⟩, map_zero]
  exact ⟨τ', h⟩

end DerivedGeometry.SquareExtension

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R B : CommDGAlgCat.{u} k} {φ : R ⟶ B}
  {T : Type u} [CommRing T] [Algebra k T] {ε : B.obj.carrier →ₐ[k] T} {N : Type u}
  [AddCommGroup N] [Module k N] [Module T N] [IsScalarTower k T N] {j : ℤ}

/-- **Tests of positive degree of flat maps that are standard smooth on `H₀` are null.** -/
theorem exists_primitive_of_isStandardSmooth_homologyZero (hR : IsSemifree R) (hB : IsSemifree B)
    (hlift : HasSectionLifts φ) (hflat : IsFlatMap φ) (hs : (homologyZeroMap φ).IsStandardSmooth)
    (hε₀ : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ B.obj.deg n, ε x = 0) (hεd : ∀ x, ε (B.obj.d x) = 0)
    (hj : 0 < j) {D : B.obj.carrier →ₗ[k] N} (hD : IsDerivationInto φ ε D j)
    (hDd : ∀ x, D (B.obj.d x) = 0) :
    ∃ h : B.obj.carrier →ₗ[k] N, IsDerivationInto φ ε h (j - 1) ∧
      ∀ x, D x = h (B.obj.d x) := by
  obtain ⟨d, n, f, M, F, e, he, hM, Q, t, ht⟩ :=
    exists_standard_smooth_model (A := R) (B₀ := B.homologyZero) (homologyZeroMap φ) hs
  obtain ⟨m, hm, hm₀⟩ := exists_map_of_zeroCycleClass hR Q φ e he
  have hbij := bijective_homologyModuleMap hm hm₀ hM.2 hflat.2
  obtain ⟨GM⟩ := FreeGenerators.nonempty_of_isSemifree
    (Q.isSemifree (isSemifree_adjoinVariables hR d))
  obtain ⟨GB⟩ := FreeGenerators.nonempty_of_isSemifree hB
  have hpull : IsDerivationInto (toAdjoinVariables R (Fin d) ≫ F) (ε.comp m.hom.toAlgHom)
      (D ∘ₗ m.hom.toAlgHom.toLinearMap) j :=
    ⟨fun i hi x hx => hD.eq_zero_of_ne i hi _ (m.hom.map_mem hx), fun r => by
      refine Eq.trans (congrArg D ?_) (hD.map_image r)
      exact congrArg (fun G : R ⟶ B => G.hom.toAlgHom r) hm,
    fun a b => by
      show D (m.hom.toAlgHom (a * b)) = _
      rw [map_mul, hD.leibniz]
      rfl⟩
  obtain ⟨h₁, hh₁, hDh₁⟩ := Q.exists_primitive ht (fun i hi a ha => GM.eq_zero_of_neg hi ha)
    (fun i hi x hx => hε₀ i hi _ (m.hom.map_mem hx))
    (fun x => by show ε (m.hom.toAlgHom _) = 0; rw [m.hom.map_d, hεd]) hj
    (hpull.map_toAdjoinVariables hj.ne') fun x => by
      show D (m.hom.toAlgHom _) = 0
      rw [m.hom.map_d, hDd]
  exact exists_primitive_of_quasiIso m hm hlift
    (fun i hi a ha => GB.eq_zero_of_neg hi ha) hε₀ hεd
    (fun q b hb hdb a ha hba => exists_primitive_of_injective m q (hbij q).1 hb hdb ha hba)
    (fun q a ha hda => exists_preimage_of_surjective m q (hbij q).2 ha hda)
    hD hDd ⟨hh₁.eq_zero_of_ne, fun r => hh₁.map_image _, hh₁.leibniz⟩ fun x => hDh₁ x

/-- **Tests into modules supported where `B` is standard smooth over `R` are null.** -/
theorem exists_primitive_of_isStandardSmooth (hR : IsSemifree R) (hB : IsSemifree B)
    (hlift : HasSectionLifts φ) (hflat : IsFlatMap φ) (c : zeroCycles B)
    (hc : ((algebraMap B.homologyZero (Localization.Away (zeroCycleClass B c))).comp
      (homologyZeroMap φ)).IsStandardSmooth)
    (hε₀ : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ B.obj.deg n, ε x = 0) (hεd : ∀ x, ε (B.obj.d x) = 0)
    (hN : IsUnit (algebraMap T (Module.End T N) (ε c.1))) (hj : 0 < j)
    {D : B.obj.carrier →ₗ[k] N} (hD : IsDerivationInto φ ε D j) (hDd : ∀ x, D (B.obj.d x) = 0) :
    ∃ h : B.obj.carrier →ₗ[k] N, IsDerivationInto φ ε h (j - 1) ∧
      ∀ x, D x = h (B.obj.d x) := by
  -- the module over `T` with `ε c` inverted
  have : IsLocalizedModule (Submonoid.powers (ε c.1)) (LinearMap.id : N →ₗ[T] N) :=
    { map_units := by
        rintro ⟨_, m, rfl⟩
        show IsUnit (algebraMap T (Module.End T N) (ε c.1 ^ m))
        rw [map_pow]
        exact hN.pow m
      surj := fun y => ⟨⟨y, 1⟩, one_smul _ y⟩
      exists_of_eq := fun h => ⟨1, congrArg _ h⟩ }
  let T' := Localization.Away (ε c.1)
  let : Module T' N := IsLocalizedModule.module (Submonoid.powers (ε c.1))
    (LinearMap.id : N →ₗ[T] N)
  have : IsScalarTower T T' N := IsLocalizedModule.isScalarTower_module
    (Submonoid.powers (ε c.1)) (LinearMap.id : N →ₗ[T] N)
  have : IsScalarTower k T' N := IsScalarTower.of_algebraMap_smul fun r n => by
    rw [IsScalarTower.algebraMap_apply k T T', algebraMap_smul, algebraMap_smul]
  let : Module T'ᵐᵒᵖ N :=
    Module.compHom N ((RingEquiv.toOpposite T').symm : T'ᵐᵒᵖ ≃+* T').toRingHom
  have : IsCentralScalar T' N := ⟨fun _ _ => rfl⟩
  let ε₁ : B.obj.carrier →ₐ[k] T' := (IsScalarTower.toAlgHom k T T').comp ε
  have hD₁ : IsDerivationInto φ ε₁ D j := ⟨hD.eq_zero_of_ne, hD.map_image, fun a b => by
    rw [hD.leibniz]
    exact congrArg₂ (· + ·) (algebraMap_smul T' _ _).symm (algebraMap_smul T' _ _).symm⟩
  let τ := testHom (fun n hn x hx => show algebraMap T T' (ε x) = 0 by rw [hε₀ n hn x hx, map_zero])
    (fun x => show algebraMap T T' (ε (B.obj.d x)) = 0 by rw [hεd, map_zero]) hD₁ hDd
  -- the localisation and its model
  obtain ⟨n, f, C, L, e, he, hL, P, -, -⟩ := exists_standard_model
    (algebraMap B.homologyZero (Localization.Away (zeroCycleClass B c)))
    (RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (zeroCycleClass B c)))
  let ε₀ : B.homologyZero →+* T' :=
    (zeroCycleClass B).liftOfSurjective zeroCycleClass_surjective
      ⟨(algebraMap T T').comp (ε.toRingHom.comp (zeroCycles B).val.toRingHom), fun z hz => by
        obtain ⟨y, -, hy⟩ := (zeroCycleClass_eq_zero_iff z).1 hz
        show algebraMap T T' (ε z.1) = 0
        rw [← hy, hεd, map_zero]⟩
  have hε₀' : ∀ z, ε₀ (zeroCycleClass B z) = algebraMap T T' (ε z.1) := fun z =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ z
  have hunit : IsUnit (ε₀ (zeroCycleClass B c)) := by
    rw [hε₀']
    exact IsLocalization.Away.algebraMap_isUnit _
  let χ : C.homologyZero →+* T' :=
    (IsLocalization.Away.lift (S := Localization.Away (zeroCycleClass B c))
      (zeroCycleClass B c) hunit).comp e.symm.toRingHom
  obtain ⟨τ', hτ'⟩ := P.exists_extension_to_shift hj.ne' τ χ fun z => by
    have h₁ : e.symm (zeroCycleClass C (zeroCyclesMap L z)) =
        algebraMap B.homologyZero _ (zeroCycleClass B z) :=
      e.symm_apply_eq.2 (he (zeroCycleClass B z)).symm
    show IsLocalization.Away.lift (zeroCycleClass B c) hunit
      (e.symm (zeroCycleClass C (zeroCyclesMap L z))) = _
    rw [h₁, IsLocalization.Away.lift_eq, hε₀']
    show _ = (inl (ε₁ z.1) + inr (D z.1) : TrivSqZeroExt T' N).fst
    simp [ε₁]
  let ψ : C.obj.carrier →ₐ[k] TrivSqZeroExt T' N := τ'.hom.toAlgHom
  let ε' : C.obj.carrier →ₐ[k] T' := (fstHom k T' N).comp ψ
  let D' : C.obj.carrier →ₗ[k] N :=
    (sndHom T' N).restrictScalars k ∘ₗ ψ.toLinearMap
  have hτL : ∀ x, ψ (L.hom.toAlgHom x) = (inl (ε₁ x) + inr (D x) : TrivSqZeroExt T' N) := fun x =>
    (congrArg (fun F : B ⟶ squareZeroShift k T' N j => F.hom.toAlgHom x) hτ')
  have hεL : ∀ x, ε' (L.hom.toAlgHom x) = ε₁ x := fun x => by
    show (ψ (L.hom.toAlgHom x)).fst = _
    rw [hτL]
    simp
  have hDL : ∀ x, D' (L.hom.toAlgHom x) = D x := fun x => by
    show (ψ (L.hom.toAlgHom x)).snd = _
    rw [hτL]
    simp
  have hε'₀ : ∀ m : ℤ, m ≠ 0 → ∀ x ∈ C.obj.deg m, ε' x = 0 := fun m hm x hx =>
    (τ'.hom.map_mem hx).1 hm
  have hψd : ∀ x, ψ (C.obj.d x) = 0 := fun x => τ'.hom.map_d x
  have hε'd : ∀ x, ε' (C.obj.d x) = 0 := fun x => by
    show (ψ (C.obj.d x)).fst = 0
    rw [hψd, fst_zero]
  have hD' : IsDerivationInto (φ ≫ L) ε' D' j := ⟨fun m hm x hx => (τ'.hom.map_mem hx).2 hm,
    fun r => (hDL _).trans (hD.map_image r), fun a b => by
      show (ψ (a * b)).snd = (ψ a).fst • (ψ b).snd + (ψ b).fst • (ψ a).snd
      rw [map_mul, snd_mul, op_smul_eq_smul]⟩
  have hD'd : ∀ x, D' (C.obj.d x) = 0 := fun x => by
    show (ψ (C.obj.d x)).snd = 0
    rw [hψd, snd_zero]
  have hs : (homologyZeroMap (φ ≫ L)).IsStandardSmooth := by
    rw [homologyZeroMap_comp,
      show homologyZeroMap L = e.toRingHom.comp
          (algebraMap B.homologyZero (Localization.Away (zeroCycleClass B c))) from
        RingHom.ext fun z => (he z).symm, RingHom.comp_assoc]
    exact RingHom.isStandardSmooth_respectsIso.1 _ e hc
  obtain ⟨h', hh', hDh'⟩ := exists_primitive_of_isStandardSmooth_homologyZero hR (P.isSemifree hB)
    (hlift.comp P.hasSectionLifts) (hflat.comp hL) hs hε'₀ hε'd hj hD' hD'd
  refine ⟨h' ∘ₗ L.hom.toAlgHom.toLinearMap,
    ⟨fun i hi x hx => hh'.eq_zero_of_ne i hi _ (L.hom.map_mem hx), fun r => hh'.map_image r,
      fun a b => ?_⟩, fun x => ?_⟩
  · show h' (L.hom.toAlgHom (a * b)) = _
    rw [map_mul, hh'.leibniz, hεL, hεL]
    exact congrArg₂ (· + ·) (algebraMap_smul T' (ε a) _) (algebraMap_smul T' (ε b) _)
  · show D x = h' (L.hom.toAlgHom (B.obj.d x))
    rw [L.hom.map_d, ← hDh', hDL]

end CommDGAlgCat
