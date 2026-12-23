import Canon.Lemmas.ClassicalLanglands.Picard.Infinitesimal.Tangent
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Smooth.Basic

/-!
# A ring classifying bundles is smooth, with tangent spaces `H¹(O)`

Let a bundle over `B` be universal near its points: a point of `B` is determined by the pulled
back bundle, and a bundle over a nil thickening whose reduction is pulled back from `B` is itself
pulled back. Then `B` is formally smooth and at every rational point its point derivations are
the cokernel of the Čech complex of the structure bundle.
-/

open scoped TensorProduct DualNumber

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] {C : TwoChartCurve k}

namespace Bundle

variable {R R' B : Type u} [CommRing R] [CommRing R'] [CommRing B] [Algebra k R] [Algebra k R']
  [Algebra k B]

/-- The pullback of a bundle along a map of algebras. -/
noncomputable def pullback (χ : R →ₐ[k] R') (L : C.Bundle R) : C.Bundle R' :=
  letI := χ.toRingHom.toAlgebra
  haveI : IsScalarTower k R R' := .of_algebraMap_eq fun a ↦ (χ.commutes a).symm
  L.baseChange R'

/-- Pullbacks compose. -/
theorem nonempty_iso_pullback_comp (χ : B →ₐ[k] R) (ψ : R →ₐ[k] R') (L : C.Bundle B) :
    Nonempty (Bundle.Iso ((L.pullback χ).pullback ψ) (L.pullback (ψ.comp χ))) := by
  let := χ.toRingHom.toAlgebra
  let := ψ.toRingHom.toAlgebra
  let := (ψ.comp χ).toRingHom.toAlgebra
  have : IsScalarTower k B R := .of_algebraMap_eq fun a ↦ (χ.commutes a).symm
  have : IsScalarTower k R R' := .of_algebraMap_eq fun a ↦ (ψ.commutes a).symm
  have : IsScalarTower k B R' := .of_algebraMap_eq fun a ↦ ((ψ.comp χ).commutes a).symm
  have : IsScalarTower B R R' := .of_algebraMap_eq fun _ ↦ rfl
  exact ⟨L.baseChangeBaseChange R R'⟩

/-- Isomorphisms pull back. -/
theorem nonempty_iso_pullback_congr (χ : R →ₐ[k] R') {L L' : C.Bundle R}
    (e : Bundle.Iso L L') : Nonempty (Bundle.Iso (L.pullback χ) (L'.pullback χ)) := by
  let := χ.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq fun a ↦ (χ.commutes a).symm
  exact ⟨e.baseChange R'⟩

/-- Twists pull back. -/
theorem nonempty_iso_pullback_twistBy (χ : R →ₐ[k] R') (L : C.Bundle R) (a : (R ⊗[k] C.A)ˣ) :
    Nonempty (Bundle.Iso ((L.twistBy a).pullback χ)
      ((L.pullback χ).twistBy (Units.map (scalarsMap C.A χ).toMonoidHom a))) := by
  let := χ.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq fun a ↦ (χ.commutes a).symm
  exact L.nonempty_iso_baseChange_twistBy a

/-- The twist by one changes nothing. -/
theorem nonempty_iso_twistBy_one (L : C.Bundle R) : Nonempty (Bundle.Iso (L.twistBy 1) L) :=
  ⟨⟨.refl _ _, .refl _ _, .refl _ _, fun _ ↦ rfl, fun p ↦ by
    let q : L.M₁ := p
    change (1 : R ⊗[k] C.A) • L.ι₁ q = L.ι₁ q
    rw [one_smul]⟩⟩

/-- Isomorphic bundles have isomorphic twists. -/
theorem nonempty_iso_twistBy_congr {L L' : C.Bundle R} (e : Bundle.Iso L L')
    (a : (R ⊗[k] C.A)ˣ) : Nonempty (Bundle.Iso (L.twistBy a) (L'.twistBy a)) :=
  ⟨⟨e.equiv₀, e.equiv₁, e.equiv, e.equiv_ι₀, fun p ↦ by
    let q : L.M₁ := p
    change e.equiv ((a : R ⊗[k] C.A) • L.ι₁ q) = (a : R ⊗[k] C.A) • L'.ι₁ (e.equiv₁ q)
    rw [map_smul, e.equiv_ι₁]⟩⟩

end Bundle

variable {B : Type u} [CommRing B] [Algebra k B] (U : C.Bundle B)
  (hinj : ∀ (R : Type u) [CommRing R] [Algebra k R] (χ χ' : B →ₐ[k] R),
    Bundle.Iso (U.pullback χ) (U.pullback χ') → χ = χ')
  (hlift : ∀ (R R₀ : Type u) [CommRing R] [Algebra k R] [CommRing R₀] [Algebra k R₀]
    (f : R →ₐ[k] R₀), Function.Surjective f → RingHom.ker f ≤ nilradical R →
      ∀ (L : C.Bundle R) (χ : B →ₐ[k] R₀), Bundle.Iso (L.pullback f) (U.pullback χ) →
        ∃ χ' : B →ₐ[k] R, Nonempty (Bundle.Iso L (U.pullback χ')))

include U hinj hlift

/-- A ring classifying bundles is formally smooth, as bundles lift along nil thickenings. -/
theorem formallySmooth_of_universal : Algebra.FormallySmooth k B := by
  refine Algebra.FormallySmooth.of_comp_surjective fun R _ _ I hI χ ↦ ?_
  have hnil : RingHom.ker (algebraMap R (R ⧸ I)) ≤ nilradical R := fun x hx ↦ by
    rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker] at hx
    exact mem_nilradical.2 ⟨2, Ideal.mem_bot.1 (hI ▸ Ideal.pow_mem_pow hx 2)⟩
  obtain ⟨L, g, h₀, h₁, h⟩ := Bundle.exists_lift_baseChange (R' := R)
    Ideal.Quotient.mk_surjective hnil (U.pullback χ)
  let f := Ideal.Quotient.mkₐ k I
  have e : Bundle.Iso (L.pullback f) (U.pullback χ) :=
    ⟨.ofBijective g.map₀ h₀, .ofBijective g.map₁ h₁, .ofBijective g.map h, g.map_ι₀, g.map_ι₁⟩
  obtain ⟨χ', ⟨e'⟩⟩ := hlift R (R ⧸ I) f Ideal.Quotient.mk_surjective hnil L χ e
  obtain ⟨ec⟩ := Bundle.nonempty_iso_pullback_congr f e'
  obtain ⟨ec'⟩ := U.nonempty_iso_pullback_comp χ' f
  exact ⟨χ', hinj _ _ _ ((ec.trans ec').symm.trans e)⟩

/-- At a rational point of a ring classifying bundles the point derivations are the first
cohomology of the structure bundle. -/
theorem finrank_derivation_of_universal [Algebra B k] [IsScalarTower k B k] :
    Module.finrank k (Derivation k B k) = Module.finrank k
      (C.A ⧸ LinearMap.range (C.i₀.toLinearMap.coprod C.i₁.toLinearMap)) := by
  obtain ⟨χ, hχ⟩ : ∃ χ : B →ₐ[k] k, ∀ b (x : k), b • x = χ b * x :=
    ⟨IsScalarTower.toAlgHom k B k, fun b x ↦ Algebra.smul_def b x⟩
  let W := Module.Dual k (Derivation k B k)
  let ev : B →ₗ[k] W :=
    { toFun := fun b ↦
        { toFun := fun D ↦ D b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      map_add' := fun b b' ↦ LinearMap.ext fun D ↦ D.map_add b b'
      map_smul' := fun c b ↦ LinearMap.ext fun D ↦ D.map_smul c b }
  let ψ : B →ₐ[k] TrivSqZeroExt k W := AlgHom.ofLinearMap
    ((TrivSqZeroExt.inlAlgHom k k W).toLinearMap ∘ₗ χ.toLinearMap +
      ((TrivSqZeroExt.inrHom k W).restrictScalars k) ∘ₗ ev)
    (by
      have h1 : ev 1 = 0 := LinearMap.ext fun D ↦ D.map_one_eq_zero
      simp [h1])
    (fun b b' ↦ by
      refine TrivSqZeroExt.ext (by simp) (LinearMap.ext fun D ↦ ?_)
      simp [ev, hχ]
      rfl)
  let inlχ : B →ₐ[k] TrivSqZeroExt k W := (TrivSqZeroExt.inlAlgHom k k W).comp χ
  let inlε : B →ₐ[k] k[ε] := (TrivSqZeroExt.inlAlgHom k k k).comp χ
  let fstW := TrivSqZeroExt.fstHom k k W
  let := fstW.toRingHom.toAlgebra
  have : IsScalarTower k (TrivSqZeroExt k W) k := .of_algebraMap_eq fun a ↦ (fstW.commutes a).symm
  have hfs : Function.Surjective (algebraMap (TrivSqZeroExt k W) k) :=
    fun x ↦ ⟨TrivSqZeroExt.inl x, TrivSqZeroExt.fst_inl W x⟩
  have hnil : RingHom.ker (algebraMap (TrivSqZeroExt k W) k) ≤ nilradical _ := fun x hx ↦
    mem_nilradical.2 ⟨2, by
      have h0 : TrivSqZeroExt.fst x = 0 := hx
      ext <;> simp [pow_two, h0]⟩
  have hcomp : fstW.comp ψ = fstW.comp inlχ := AlgHom.ext fun b ↦ by simp [ψ, inlχ, fstW]
  obtain ⟨e₁⟩ := U.nonempty_iso_pullback_comp inlχ fstW
  obtain ⟨e₂⟩ := U.nonempty_iso_pullback_comp ψ fstW
  obtain ⟨a, ha, ⟨ea⟩⟩ := Bundle.exists_twistBy_of_baseChange_iso hfs hnil (U.pullback inlχ)
    (U.pullback ψ) (e₁.trans (hcomp ▸ e₂.symm))
  let a' : TrivSqZeroExt k W ⊗[k] C.A := a
  have hfst : ∀ z : TrivSqZeroExt k W ⊗[k] C.A,
      scalarsMap C.A fstW z = fstW.toLinearMap.rTensor C.A z := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => rw [map_add, map_add, hz, hz']
    | tmul x y => rfl
  have ha1 : TensorProduct.lid k C.A (fstW.toLinearMap.rTensor C.A a') = 1 := by
    rw [← hfst, show scalarsMap C.A fstW a' = 1 from ha]
    simp [Algebra.TensorProduct.one_def]
  let cl : Derivation k B k →ₗ[k] C.A :=
    { toFun := fun D ↦ TensorProduct.lid k C.A
        (((Module.Dual.eval k _ D) ∘ₗ TrivSqZeroExt.sndHom k W).rTensor C.A a')
      map_add' := fun D D' ↦ by
        rw [map_add, LinearMap.add_comp, LinearMap.rTensor_add, LinearMap.add_apply, map_add]
      map_smul' := fun c D ↦ by
        rw [map_smul, LinearMap.smul_comp, LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul,
          RingHom.id_apply] }
  let p : Derivation k B k → (TrivSqZeroExt k W →ₐ[k] k[ε]) := fun D ↦
    TrivSqZeroExt.map (Module.Dual.eval k _ D)
  have hinlp : ∀ D, (p D).comp inlχ = inlε := fun D ↦ AlgHom.ext fun b ↦ by
    ext <;> simp [p, inlχ, inlε]
  have hψ : ∀ D b, TrivSqZeroExt.snd ((p D).comp ψ b) = D b := fun D b ↦ by
    simp [p, ψ, ev]
    rfl
  have hψ' : ∀ D b, TrivSqZeroExt.fst ((p D).comp ψ b) = χ b := fun D b ↦ by simp [p, ψ]
  have key : ∀ D, Nonempty (Bundle.Iso (U.pullback ((p D).comp ψ))
      ((U.pullback inlε).twistBy (C.oneAddEps (cl D)))) := fun D ↦ by
    have hu : Units.map (scalarsMap C.A (p D)).toMonoidHom a = C.oneAddEps (cl D) := Units.ext <| by
      change scalarsMap C.A (p D) a' = _
      rw [scalarsMap_trivSqZeroExtMap, ha1]
      rfl
    obtain ⟨e₃⟩ := U.nonempty_iso_pullback_comp ψ (p D)
    obtain ⟨e₄⟩ := U.nonempty_iso_pullback_comp inlχ (p D)
    obtain ⟨e₅⟩ := Bundle.nonempty_iso_pullback_congr (p D) ea
    obtain ⟨e₆⟩ := (U.pullback inlχ).nonempty_iso_pullback_twistBy (p D) a
    rw [hinlp] at e₄
    rw [hu] at e₆
    obtain ⟨e₇⟩ := Bundle.nonempty_iso_twistBy_congr e₄ (C.oneAddEps (cl D))
    exact ⟨e₃.symm.trans (e₅.symm.trans (e₆.trans e₇))⟩
  refine (LinearEquiv.ofBijective ((Submodule.mkQ _).comp cl) ⟨?_, ?_⟩).finrank_eq
  · refine (injective_iff_map_eq_zero _).2 fun D hD ↦ ?_
    obtain ⟨e⟩ := key D
    have hmem : cl D - 0 ∈ LinearMap.range (C.i₀.toLinearMap.coprod C.i₁.toLinearMap) := by
      rw [sub_zero]
      exact (Submodule.Quotient.mk_eq_zero _).1 hD
    obtain ⟨e'⟩ := ((U.pullback inlε).twistBy_oneAddEps_iso_iff 0 (cl D)).2 hmem
    rw [oneAddEps_zero] at e'
    obtain ⟨e''⟩ := (U.pullback inlε).nonempty_iso_twistBy_one
    have h := hinj _ _ _ (e.trans (e'.symm.trans e''))
    ext b
    rw [← hψ D b, h]
    rfl
  · intro z
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ z
    let f := TrivSqZeroExt.fstHom k k k
    obtain ⟨e₃⟩ := (U.pullback inlε).nonempty_iso_pullback_twistBy f (C.oneAddEps c)
    have hu : Units.map (scalarsMap C.A f).toMonoidHom (C.oneAddEps c) = 1 := Units.ext
      (scalarsMap_oneAddEps f rfl c)
    rw [hu] at e₃
    obtain ⟨e₄⟩ := ((U.pullback inlε).pullback f).nonempty_iso_twistBy_one
    obtain ⟨e₅⟩ := U.nonempty_iso_pullback_comp inlε f
    obtain ⟨χ', ⟨e₆⟩⟩ := hlift k[ε] k f (fun x ↦ ⟨TrivSqZeroExt.inl x, rfl⟩)
      (fun x hx ↦ mem_nilradical.2 ⟨2, by
        have h0 : TrivSqZeroExt.fst x = 0 := hx
        ext <;> simp [pow_two, h0]⟩)
      ((U.pullback inlε).twistBy (C.oneAddEps c)) (f.comp inlε) (e₃.trans (e₄.trans e₅))
    obtain ⟨e₇⟩ := Bundle.nonempty_iso_pullback_congr f e₆
    obtain ⟨e₈⟩ := U.nonempty_iso_pullback_comp χ' f
    have hfst' : ∀ b, TrivSqZeroExt.fst (χ' b) = χ b := fun b ↦
      (AlgHom.congr_fun (hinj _ _ _
        ((e₇.trans e₈).symm.trans (e₃.trans (e₄.trans e₅)))) b).trans (by simp [f, inlε])
    let D : Derivation k B k := Derivation.mk'
      ((TrivSqZeroExt.sndHom k k).restrictScalars k ∘ₗ χ'.toLinearMap) fun b b' ↦ by
        simp [hfst', hχ, mul_comm]
    refine ⟨D, ?_⟩
    obtain ⟨e⟩ := key D
    have hD : (p D).comp ψ = χ' := AlgHom.ext fun b ↦
      TrivSqZeroExt.ext ((hψ' D b).trans (hfst' b).symm) (hψ D b)
    rw [hD] at e
    have hmem := ((U.pullback inlε).twistBy_oneAddEps_iso_iff c (cl D)).1 ⟨e₆.trans e⟩
    exact (Submodule.Quotient.eq _).2 hmem

end ClassicalLanglands.Picard.TwoChartCurve
