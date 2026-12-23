import Canon.AlgebraicGeometry.AbelianVariety.Polarization
import Canon.Lemmas.ComplementaryLemmas.WeilPairing.Comparison
import Canon.Lemmas.ComplementaryLemmas.WeilPairing.Polarization

/-!
# The Weil pairing of a Néron–Severi datum

The Weil pairing `⟨x, y⟩ : V_f A × V_f A^∨ → 𝔸_f(1)` of an abelian variety `A`, given on the Tate
modules by the pairings `e_n` of the points of order `n`, exists and is unique, and the polarization
forms `⟨x, φ_L(y)⟩` are alternating.

## Main results

* `ComplementaryLemmas.WeilPairing.isWeilValue_iff`: the pairing of points of order `n` has one value.
* `Unique N.WeilPairing`: the Weil pairing exists and is unique.
* `ComplementaryLemmas.WeilPairing.toLinearMap_dualEnd`: `⟨u(x), y⟩ = ⟨x, u^∨(y)⟩` for `u ∈ End⁰(A)`.
* `ComplementaryLemmas.WeilPairing.toLinearMap_smul_smul`: Galois equivariance, `⟨σx, σy⟩ = σ⟨x, y⟩`.
* `ComplementaryLemmas.WeilPairing.isAlt_polarizationForm`: the polarization forms are alternating.
* `ComplementaryLemmas.WeilPairing.polarizationForm_classOf_eq`: the polarization form of a line bundle
  does not depend on the Néron–Severi datum.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.WeilPairing

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem snd_zeroSection_appTop {S : Scheme.{u}} {A T : Over S} [GrpObj A] (b : Γ(T.left, ⊤)) :
    (zeroSection A T).left.appTop ((snd A T).left.appTop b) = b := by
  change ((snd A T).left.appTop ≫ (zeroSection A T).left.appTop) b = b
  rw [← Scheme.Hom.comp_appTop, ← Over.comp_left, zeroSection_snd, Over.id_left,
    Scheme.Hom.id_appTop]
  rfl

theorem unitAutEquiv_inv {X : Scheme.{u}}
    (θ : SheafOfModules.unit X.ringCatSheaf ≅ SheafOfModules.unit X.ringCatSheaf) :
    (unitAutEquiv θ)⁻¹.1 = unitEndEval θ.inv :=
  rfl

theorem factor_inv {X Y : Scheme.{u}} {q : X ⟶ Y} {t : X ⟶ X} {L : Y.Modules} (ht : t ≫ q = q)
    (e : (Scheme.Modules.pullback q).obj L ≅ SheafOfModules.unit X.ringCatSheaf) :
    (factor ht e)⁻¹.1 = Hom.app ((translateTriv ht e).inv ≫ e.hom) ⊤ (1 : Γ(X, ⊤)) := by
  rw [factor, unitAutEquiv_inv, Iso.trans_inv, Iso.symm_inv]
  rfl

theorem factor_inv_eq_iff {X Y : Scheme.{u}} {q : X ⟶ Y} {t : X ⟶ X} {L : Y.Modules}
    (ht : t ≫ q = q) (e : (Scheme.Modules.pullback q).obj L ≅ SheafOfModules.unit X.ringCatSheaf)
    (b : Γ(X, ⊤)) :
    (factor ht e)⁻¹.1 = b ↔
      let e' : (Scheme.Modules.pullback q).obj L ≅ SheafOfModules.unit X.ringCatSheaf :=
        ((Scheme.Modules.pullbackCongr ht).app L).symm ≪≫
          ((Scheme.Modules.pullbackComp _ _).app L).symm ≪≫
            (Scheme.Modules.pullback t).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso t
      Scheme.Modules.Hom.app (e'.inv ≫ e.hom) ⊤ (1 : Γ(X, ⊤)) = b := by
  rw [factor_inv, translateTriv]

theorem exists_factor_inv_iff {X Y : Scheme.{u}} {q q' : X ⟶ Y} {t t' : X ⟶ X} {L : Y.Modules}
    (ht : t ≫ q = q) (ht' : t' ≫ q' = q') (h : t = t') (h' : q = q') (b : Γ(X, ⊤)) :
    (∃ e : (Scheme.Modules.pullback q).obj L ≅ SheafOfModules.unit X.ringCatSheaf,
      (factor ht e)⁻¹.1 = b) ↔
    ∃ e : (Scheme.Modules.pullback q').obj L ≅ SheafOfModules.unit X.ringCatSheaf,
      (factor ht' e)⁻¹.1 = b := by
  subst h h'
  rfl

section Value

variable {S : Scheme.{u}} {A T : Over S} [GrpObj A] [IsCommMonObj A] {L : (A ⊗ T).left.Modules}
  {n : ℕ} {x : T ⟶ A}

theorem value_eq_factor (h : HasBaseFunctions A T) (hL : L.IsInvertible) (hx : x ^ n = 1)
    (hc : LineClass.along (power A T n) (LineClass.mk L hL) = 1)
    (g : (Scheme.Modules.pullback (power A T n).left).obj L ≅
      SheafOfModules.unit (A ⊗ T).left.ringCatSheaf) :
    (value hx hc).1 = (zeroSection A T).left.appTop
      (factor (translate_left_comp_power hx) g)⁻¹.1 := by
  rw [value, classFactor_mk _ (h.translate_appTop x) hL g]
  rfl

omit [IsCommMonObj A] in
theorem translation_eq (x : T ⟶ A) : translation x = translate x :=
  rfl

theorem isWeilValue_iff_exists (hx : x ^ n = 1) {ζ : Γ(T.left, ⊤)} :
    IsWeilValue L n x ζ ↔ ∃ g : (Scheme.Modules.pullback (power A T n).left).obj L ≅
      SheafOfModules.unit (A ⊗ T).left.ringCatSheaf,
      (factor (translate_left_comp_power hx) g)⁻¹.1 = (snd A T).left.appTop ζ := by
  have h : (translation x).left ≫ ((𝟙 A ^ n) ▷ T).left = ((𝟙 A ^ n) ▷ T).left :=
    translate_left_comp_power hx
  refine Iff.trans ?_ (exists_factor_inv_iff h (translate_left_comp_power hx)
    (congrArg Over.Hom.left (translation_eq x)) rfl _)
  exact ⟨fun ⟨h, g, hg⟩ => ⟨g, (factor_inv_eq_iff h g _).2 hg⟩,
    fun ⟨g, hg⟩ => ⟨h, g, (factor_inv_eq_iff _ g _).1 hg⟩⟩

/-- **The value of the Weil pairing is the one of the definition**, so it is unique. -/
theorem isWeilValue_iff (h : HasBaseFunctions A T) (hL : L.IsInvertible) (hx : x ^ n = 1)
    (hc : LineClass.along (power A T n) (LineClass.mk L hL) = 1) {ζ : Γ(T.left, ⊤)} :
    IsWeilValue L n x ζ ↔ ζ = (value hx hc).1 := by
  rw [isWeilValue_iff_exists hx]
  constructor
  · rintro ⟨g, hg⟩
    rw [value_eq_factor h hL hx hc g, hg, snd_zeroSection_appTop]
  · rintro rfl
    obtain ⟨g⟩ := LineClass.mk_eq_one_iff.1 (show LineClass.pullback (power A T n).left
      (LineClass.mk L hL) = 1 from hc)
    obtain ⟨b, hb⟩ := h (factor (translate_left_comp_power hx) g)⁻¹.1
    exact ⟨g, by rw [value_eq_factor h hL hx hc g, ← hb, snd_zeroSection_appTop]⟩

end Value

section NeronSeveri

variable {K : Type u} [Field K] {A : IsogenyCategory K ℚ} (N : NeronSeveri A)

/-- The pairing of points is the one of the definition. -/
theorem isWeilValue_iff_dualValue {n : ℕ} {x : geometricPointOver K ⟶ A.toOver}
    {y : geometricPointOver K ⟶ N.dual.toOver} (hx : x ^ n = 1) (hy : y ^ n = 1)
    (ζ : (AlgebraicClosure K)ˣ) :
    IsWeilValue (N.poincare.pullback y).bundle.1 n x
        ((Scheme.ΓSpecIso (.of (AlgebraicClosure K))).inv (ζ : AlgebraicClosure K)) ↔
      ζ = dualValue N.isDual N.isTensorLaw hx hy := by
  have hc := along_power_pointClass N.isDual N.isTensorLaw hy
  have hm := mk_pullback_bundle (P := N.poincare) y
  have hc' : LineClass.along (power A.toOver (geometricPointOver K) n)
      (LineClass.mk _ (N.poincare.pullback y).bundle.2) = 1 := by
    rw [hm]
    exact hc
  let e := Scheme.ΓSpecIso (.of (AlgebraicClosure K))
  rw [isWeilValue_iff hasBaseFunctions_geometricPoint (N.poincare.pullback y).bundle.2 hx hc',
    value_congr rfl rfl hx hx hm hc' hc, dualValue, Units.ext_iff]
  change e.inv (ζ : AlgebraicClosure K) = _ ↔ _ = e.hom _
  constructor
  · intro h
    rw [← h]
    exact (ConcreteCategory.congr_hom e.inv_hom_id _).symm
  · intro h
    rw [h]
    exact ConcreteCategory.congr_hom e.hom_inv_id _

/-- The pairing of the definition is the one of the rational Tate modules. -/
theorem toLinearMap_eq (e : N.WeilPairing) :
    e.toLinearMap = rationalPairing N.isDual N.isTensorLaw :=
  rational_bilinear_ext fun x y => by
    obtain ⟨ζ, h, hζ⟩ := e.exists_isWeilValue x.toMul y.toMul
    refine h.trans ?_
    change _ = rationalPairing N.isDual N.isTensorLaw (1 ⊗ₜ .ofMul x.toMul) (1 ⊗ₜ .ofMul y.toMul)
    rw [rationalPairing_tmul_tmul, _root_.one_mul]
    refine congrArg (fun z => (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul z) (Subtype.ext (funext fun n => ?_))
    exact (isWeilValue_iff_dualValue N (adelicTateModule_pow_eq_one x.toMul n)
      (adelicTateModule_pow_eq_one y.toMul n) _).1 (hζ n)

/-- **The Weil pairing exists and is unique.** -/
instance : Unique N.WeilPairing where
  default :=
    { toLinearMap := rationalPairing N.isDual N.isTensorLaw
      exists_isWeilValue := fun x y => ⟨tatePairing N.isDual N.isTensorLaw x y, by
        rw [rationalPairing_tmul_tmul, _root_.one_mul], fun n =>
          (isWeilValue_iff_dualValue N (adelicTateModule_pow_eq_one x n)
            (adelicTateModule_pow_eq_one y n) _).2 rfl⟩ }
  uniq e := by
    have h := toLinearMap_eq N e
    cases e
    congr

theorem polarizationForm_apply (e : N.WeilPairing) (p : ℚ ⊗[ℤ] N.carrier)
    (x y : rationalAdelicTateModule A.toOver) :
    N.polarizationForm e p x y = e.toLinearMap x (IsogenyCategory.tateMap (N.homQ p) y) :=
  rfl

theorem polarizationForm_tmul (e : N.WeilPairing) (q : ℚ) (c : N.carrier) :
    N.polarizationForm e (q ⊗ₜ c) = q • (rationalPairing N.isDual N.isTensorLaw).compl₂
      (HomGroup.tateMap (N.toHom c)) := by
  refine LinearMap.ext₂ fun x y => ?_
  rw [polarizationForm_apply, toLinearMap_eq]
  change rationalPairing N.isDual N.isTensorLaw x (q • HomGroup.tateMap (N.toHom c) y) = _
  rw [LinearMap.map_smul]
  rfl

theorem along_toHom (L : A.toOver.left.Modules) (hL : L.IsInvertible) :
    LineClass.along μ[A.toOver] (LineClass.mk L hL) =
      LineClass.along (A.toOver ◁ (N.toHom (N.classOf (.mk L hL))).hom)
          (LineClass.mk N.poincare.bundle.1 N.poincare.bundle.2) *
        (LineClass.along (fst A.toOver A.toOver) (LineClass.mk L hL) *
          LineClass.along (snd A.toOver A.toOver) (LineClass.mk L hL)) :=
  LineClass.mk_eq_mk_iff.2 (N.isPolarizationHom L hL)

/-- **The polarization forms are alternating.** -/
theorem isAlt_polarizationForm (e : N.WeilPairing) (p : ℚ ⊗[ℤ] N.carrier) :
    (N.polarizationForm e p).IsAlt := fun x => by
  induction p using TensorProduct.induction_on with
  | zero => rw [polarizationForm_apply, map_zero, map_zero, LinearMap.zero_apply, map_zero]
  | add p p' hp hp' =>
    rw [polarizationForm_apply] at hp hp' ⊢
    rw [map_add, map_add, LinearMap.add_apply, map_add, hp, hp', add_zero]
  | tmul q c =>
    obtain ⟨l, rfl⟩ := N.classOf_surjective c
    obtain ⟨⟨L, hL⟩, rfl⟩ := Quotient.exists_rep l
    rw [polarizationForm_tmul, LinearMap.smul_apply, LinearMap.smul_apply]
    have h := isAlt_rationalPairing N.isDual N.isTensorLaw (along_toHom N L hL) x
    exact (congrArg (q • ·) h).trans (smul_zero q)

theorem pointClass_eq_along {A B S : Over (Spec (CommRingCat.of K))} [GrpObj A]
    {P : RigidifiedLineBundle η[A] B} (b : S ⟶ B) :
    pointClass P b = LineClass.along (A ◁ b) (LineClass.mk P.bundle.1 P.bundle.2) := by
  rw [pointClass, classAt]
  congr 1

/-- **The polarization form of a line bundle does not depend on the choices**: the duals of two
Néron–Severi data of `A` are isomorphic, with their Poincaré bundles. -/
theorem polarizationForm_classOf_eq (N' : NeronSeveri A) (e : N.WeilPairing) (e' : N'.WeilPairing)
    (L : A.toOver.left.Modules) (hL : L.IsInvertible) :
    N.polarizationForm e ((1 : ℚ) ⊗ₜ N.classOf (.mk L hL)) =
      N'.polarizationForm e' ((1 : ℚ) ⊗ₜ N'.classOf (.mk L hL)) := by
  obtain ⟨g, _, hg⟩ := exists_transpose N.isDual N.isTensorLaw N'.isDual N'.isTensorLaw
    (𝟙 A.toOver)
  have hφ : (N.toHom (N.classOf (.mk L hL))).hom = (N'.toHom (N'.classOf (.mk L hL))).hom ≫ g := by
    refine N.isDual.eq_of_classAt_eq N.isTensorLaw ?_
    change pointClass N.poincare _ = pointClass N.poincare _
    rw [pointClass_transpose hg, pointClass_eq_along, pointClass_eq_along, LineClass.along_along,
      id_whiskerRight, Category.id_comp]
    exact mul_right_cancel ((along_toHom N L hL).symm.trans (along_toHom N' L hL))
  rw [polarizationForm_tmul, polarizationForm_tmul, one_smul, one_smul]
  refine rational_bilinear_ext fun x y => ?_
  have h := tatePairing_transpose N.isDual N.isTensorLaw N'.isDual N'.isTensorLaw hg x.toMul
    (adelicTateModule.map (IsMonHom.monoidHom (N'.toHom (N'.classOf (.mk L hL))).hom _) y.toMul)
  refine (rationalPairing_tmul_tmul _ _ 1 1 x.toMul (adelicTateModule.map (IsMonHom.monoidHom
    (N.toHom (N.classOf (.mk L hL))).hom _) y.toMul)).trans (Eq.trans ?_
      (rationalPairing_tmul_tmul _ _ 1 1 x.toMul (adelicTateModule.map (IsMonHom.monoidHom
        (N'.toHom (N'.classOf (.mk L hL))).hom _) y.toMul)).symm)
  refine congrArg (fun z => (1 * 1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul z) (Eq.trans ?_ (h.trans ?_))
  · exact congrArg (tatePairing N.isDual N.isTensorLaw x.toMul) (Subtype.ext (funext fun n =>
      (congrArg (y.toMul.1 n ≫ ·) hφ).trans (Category.assoc _ _ _).symm))
  · exact congrArg (fun z => tatePairing N'.isDual N'.isTensorLaw z _) (Subtype.ext (funext fun n =>
      Category.comp_id (x.toMul.1 n)))

theorem rationalPairing_dualEnd (u : End A) (x : rationalAdelicTateModule A.toOver)
    (y : rationalAdelicTateModule N.dual.toOver) :
    rationalPairing N.isDual N.isTensorLaw (IsogenyCategory.tateMap u x) y =
      rationalPairing N.isDual N.isTensorLaw x
        (IsogenyCategory.tateMap (N.dualEnd u).unop y) := by
  let F : End A →+ AdelicTwist K := AddMonoidHom.mk' (fun u =>
    rationalPairing N.isDual N.isTensorLaw (IsogenyCategory.tateMap u x) y) fun u v => by
      rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply]
  let G : End A →+ AdelicTwist K := AddMonoidHom.mk' (fun u =>
    rationalPairing N.isDual N.isTensorLaw x (IsogenyCategory.tateMap (N.dualEnd u).unop y))
      fun u v => by
        rw [map_add, MulOpposite.unop_add, map_add, LinearMap.add_apply, map_add]
  have h (u : ℚ ⊗[ℤ] HomGroup A.toOver A.toOver) : F u = G u := by
    induction u using TensorProduct.induction_on with
    | zero => exact F.map_zero.trans G.map_zero.symm
    | add u v hu hv => exact (F.map_add u v).trans ((congrArg₂ (· + ·) hu hv).trans
        (G.map_add u v).symm)
    | tmul q f =>
      obtain ⟨g, hg, h⟩ := N.exists_isTranspose f
      have h' : (N.dualEnd (q ⊗ₜ[ℤ] f)).unop = q ⊗ₜ[ℤ] g := by
        rw [tmul_eq_smul q g, ← h, tmul_eq_smul q f]
        exact congrArg MulOpposite.unop (LinearMap.map_smul N.dualEnd.toLinearMap q _)
      change rationalPairing N.isDual N.isTensorLaw (q • HomGroup.tateMap f x) y =
        rationalPairing N.isDual N.isTensorLaw x (IsogenyCategory.tateMap _ y)
      rw [h']
      change _ = rationalPairing N.isDual N.isTensorLaw x (q • HomGroup.tateMap g y)
      rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.smul_apply]
      exact congrArg (q • ·) (rationalPairing_transpose N.isDual N.isTensorLaw N.isDual
        N.isTensorLaw hg x y).symm
  exact h u

/-- **Galois equivariance**: `⟨σx, σy⟩ = σ⟨x, y⟩`. -/
theorem toLinearMap_smul_smul (e : N.WeilPairing) (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (x : rationalAdelicTateModule A.toOver) (y : rationalAdelicTateModule N.dual.toOver) :
    e.toLinearMap (σ • x) (σ • y) =
      (MonoidHom.toAdditive (rootsMap (σ : AlgebraicClosure K →* AlgebraicClosure K))
        ).toIntLinearMap.baseChange ℚ (e.toLinearMap x y) := by
  rw [toLinearMap_eq]
  exact rationalPairing_smul_smul N.isDual N.isTensorLaw σ x y

/-- **Transposes**: `⟨u(x), y⟩ = ⟨x, u^∨(y)⟩` for `u ∈ End⁰(A)`. -/
theorem toLinearMap_dualEnd (e : N.WeilPairing) (u : End A)
    (x : rationalAdelicTateModule A.toOver) (y : rationalAdelicTateModule N.dual.toOver) :
    e.toLinearMap (IsogenyCategory.tateMap u x) y =
      e.toLinearMap x (IsogenyCategory.tateMap (N.dualEnd u).unop y) := by
  rw [toLinearMap_eq]
  exact rationalPairing_dualEnd N u x y

end NeronSeveri

end ComplementaryLemmas.WeilPairing
