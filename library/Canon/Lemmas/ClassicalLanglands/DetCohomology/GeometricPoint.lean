import Canon.Lemmas.ClassicalLanglands.DetCohomology.PointAction
import Canon.Lemmas.FurtherNotions.SemistableBundles.CurveExtension
import Canon.Lemmas.PolynomialRep.Basic

/-!
# The determinant of cohomology over a geometric point

Over a geometric point `Spec K` of the base the sections of the determinant of cohomology of a
vector bundle `E` on a curve are the line `det H⁰(X_K, E) ⊗ (det H¹(X_K, E))⁻¹`, naturally in
isomorphisms of `E`. Both sides are lines on which automorphisms of `E` act by the same scalars, so
that an identification for one bundle of each isomorphism class extends to all of them.

## Main results

* `AlgebraicGeometry.DetCohomology.detCohomology_geometricPoint`
-/

noncomputable section

universe w w' u

open CategoryTheory Limits ClassicalLanglands TensorProduct Module
open AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.DetCohomology

section Linear

variable {K V V' V'' W W' W'' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V']
  [Module K V'] [AddCommGroup V''] [Module K V''] [AddCommGroup W] [Module K W] [AddCommGroup W']
  [Module K W'] [AddCommGroup W''] [Module K W''] (m n : ℕ)

/-- The map `⋀ᵐ V ⊗ (⋀ⁿ W)⁻¹ → ⋀ᵐ V' ⊗ (⋀ⁿ W')⁻¹` of linear maps `V → V'` and `W' → W`. -/
abbrev powerLineMap (u : V →ₗ[K] V') (w : W' →ₗ[K] W) :
    ⋀[K]^m V ⊗[K] Dual K (⋀[K]^n W) →ₗ[K] ⋀[K]^m V' ⊗[K] Dual K (⋀[K]^n W') :=
  TensorProduct.map (exteriorPower.map m u) (exteriorPower.map n w).dualMap

theorem powerLineMap_comp (u : V →ₗ[K] V') (w : W' →ₗ[K] W) (u' : V' →ₗ[K] V'')
    (w' : W'' →ₗ[K] W') :
    powerLineMap m n (u' ∘ₗ u) (w ∘ₗ w') = powerLineMap m n u' w' ∘ₗ powerLineMap m n u w := by
  rw [powerLineMap, exteriorPower.map_comp, exteriorPower.map_comp,
    ← LinearMap.dualMap_comp_dualMap, TensorProduct.map_comp]

theorem powerLineMap_id :
    powerLineMap m n (LinearMap.id : V →ₗ[K] V) (LinearMap.id : W →ₗ[K] W) = LinearMap.id := by
  rw [powerLineMap, exteriorPower.map_id, exteriorPower.map_id, LinearMap.dualMap_id,
    TensorProduct.map_id]

variable [FiniteDimensional K V] [FiniteDimensional K W]

/-- On `det V ⊗ (det W)⁻¹` automorphisms of `V` and `W` act by the quotient of determinants. -/
theorem det_smul_powerLineMap (u : Module.End K V) {w w' : Module.End K W} (h : w * w' = 1) :
    LinearMap.det w' • powerLineMap (finrank K V) (finrank K W) u w =
      LinearMap.det u • LinearMap.id := by
  have hw : LinearMap.det w' * LinearMap.det w = 1 := by
    rw [mul_comm, ← map_mul, h, map_one]
  have hd (c : K) : (c • LinearMap.id : Module.End K (⋀[K]^(finrank K W) W)).dualMap =
      c • LinearMap.id := LinearMap.ext fun φ => LinearMap.ext fun x => map_smul φ c x
  rw [powerLineMap, exteriorPower.map_finrank_eq_det_smul, exteriorPower.map_finrank_eq_det_smul,
    hd, TensorProduct.map_smul_left, TensorProduct.map_smul_right, TensorProduct.map_id, smul_comm,
    smul_smul, smul_smul, mul_assoc, hw, mul_one]

variable (K V W) in
/-- The space `det V ⊗ (det W)⁻¹` is a line. -/
theorem exists_bijective_smul_powerLine :
    ∃ t : ⋀[K]^(finrank K V) V ⊗[K] Dual K (⋀[K]^(finrank K W) W),
      Function.Bijective fun c : K => c • t := by
  have h : finrank K K = finrank K (⋀[K]^(finrank K V) V ⊗[K] Dual K (⋀[K]^(finrank K W) W)) := by
    rw [finrank_self, finrank_tensorProduct, Subspace.dual_finrank_eq, exteriorPower.finrank_eq,
      exteriorPower.finrank_eq, Nat.choose_self, Nat.choose_self]
  let e := LinearEquiv.ofFinrankEq _ _ h
  refine ⟨e 1, ?_⟩
  convert! e.bijective using 1
  exact funext fun c => (map_smul e c 1).symm.trans (congrArg e (mul_one c))

end Linear

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k K : Type u} [Field k] [Field K] {X : Scheme.{u}} {g : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {E E' E'' : (Total g S).Modules}

/-- Isomorphisms act bijectively on the sections of determinants of cohomology. -/
theorem bijective_detCohomologyMap_app (e : E ≅ E') :
    Function.Bijective ((detCohomologyMap e).app ⊤).hom := by
  refine Function.bijective_iff_has_inverse.2 ⟨(detCohomologyMap e.symm).app ⊤,
    fun ω => ?_, fun ω => ?_⟩
  · exact congrArg (fun e : E ≅ E => (detCohomologyMap e).app ⊤ ω) e.self_symm_id
  · exact congrArg (fun e : E' ≅ E' => (detCohomologyMap e).app ⊤ ω) e.symm_self_id

variable {f : Total g S ⟶ Spec (.of K)} [HasDerivedCategory.{w} (Total g S).Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of K))] (m n : ℕ)

/-- The map `⋀ᵐ H⁰(E) ⊗ (⋀ⁿ H¹(E))⁻¹ → ⋀ᵐ H⁰(E') ⊗ (⋀ⁿ H¹(E'))⁻¹` of an isomorphism. -/
abbrev cohomologyLineMap (e : E ≅ E') :
    ⋀[K]^m (cohomologyModule f E 0) ⊗[K] Dual K (⋀[K]^n (cohomologyModule f E 1)) →ₗ[K]
      ⋀[K]^m (cohomologyModule f E' 0) ⊗[K] Dual K (⋀[K]^n (cohomologyModule f E' 1)) :=
  powerLineMap m n ((cohomologyFunctor f 0).map e.hom).hom ((cohomologyFunctor f 1).map e.inv).hom

theorem cohomologyLineMap_trans (e : E ≅ E') (e' : E' ≅ E'') :
    cohomologyLineMap (f := f) m n (e ≪≫ e') =
      cohomologyLineMap m n e' ∘ₗ cohomologyLineMap m n e := by
  refine Eq.trans ?_ (powerLineMap_comp m n _ _ _ _)
  exact congrArg₂ (powerLineMap m n)
    (congrArg ModuleCat.Hom.hom ((cohomologyFunctor f 0).map_comp e.hom e'.hom))
    (congrArg ModuleCat.Hom.hom ((cohomologyFunctor f 1).map_comp e'.inv e.inv))

theorem cohomologyLineMap_refl :
    cohomologyLineMap (f := f) m n (Iso.refl E) = LinearMap.id := by
  refine Eq.trans ?_ (powerLineMap_id m n)
  exact congrArg₂ (powerLineMap m n)
    (congrArg ModuleCat.Hom.hom ((cohomologyFunctor f 0).map_id E))
    (congrArg ModuleCat.Hom.hom ((cohomologyFunctor f 1).map_id E))

theorem cohomologyLineMap_symm (e : E ≅ E') :
    cohomologyLineMap (f := f) m n e.symm ∘ₗ cohomologyLineMap m n e = LinearMap.id := by
  rw [← cohomologyLineMap_trans, e.self_symm_id, cohomologyLineMap_refl]

theorem bijective_cohomologyLineMap (e : E ≅ E') :
    Function.Bijective (cohomologyLineMap (f := f) m n e) :=
  Function.bijective_iff_has_inverse.2 ⟨cohomologyLineMap m n e.symm,
    LinearMap.congr_fun (cohomologyLineMap_symm m n e),
    LinearMap.congr_fun (cohomologyLineMap_symm m n e.symm)⟩

variable [IsAlgClosed k] [IsAlgClosed K] [IsSmoothProjectiveCurve g] [IsSmoothProjectiveCurve f]
  {θ : K →+* Γ(S.left, ⊤)} (hθ : Function.Bijective θ) (hS : IsAffineOpen (⊤ : S.left.Opens))

include hθ hS in
/-- For one bundle, over a point, the sections of the determinant of cohomology are the line
`det H⁰ ⊗ (det H¹)⁻¹`, compatibly with automorphisms. -/
theorem exists_equiv_cohomologyLine (E : (Total g S).Modules)
    (hθf : ∀ (U : X.Opens) (c : K) (m : Γ(E, box g S U ⊤)),
      (show Γ(Total g S, box g S U ⊤) from baseToSections f _ c) • m = θ c • m) :
    ∃ t : Γ(detCohomology g S E, ⊤) →+
        ⋀[K]^m (cohomologyModule f E 0) ⊗[K] Dual K (⋀[K]^n (cohomologyModule f E 1)),
      (E.IsVectorBundle → finrank K (cohomologyModule f E 0) = m →
        finrank K (cohomologyModule f E 1) = n → Function.Bijective t) ∧
      (∀ (c : K) (ω : Γ(detCohomology g S E, ⊤)), t (θ c • ω) = c • t ω) ∧
      ∀ (e : E ≅ E) (ω : Γ(detCohomology g S E, ⊤)),
        t ((detCohomologyMap e).app ⊤ ω) = cohomologyLineMap m n e (t ω) := by
  by_cases hE : E.IsVectorBundle ∧ finrank K (cohomologyModule f E 0) = m ∧
    finrank K (cohomologyModule f E 1) = n
  swap
  · exact ⟨0, fun h h₀ h₁ => (hE ⟨h, h₀, h₁⟩).elim, fun c ω => (smul_zero c).symm,
      fun e ω => (map_zero (cohomologyLineMap (f := f) m n e)).symm⟩
  obtain ⟨hE, rfl, rfl⟩ := hE
  obtain ⟨⟨ω₀, hω₀⟩, hdet⟩ := exists_generator_det_smul hE hθ hθf hS
  obtain ⟨h₀, h₁⟩ := finite_cohomology_of_isVectorBundle (f := f) hE
  obtain ⟨t₀, ht₀⟩ := exists_bijective_smul_powerLine K (cohomologyModule f E 0)
    (cohomologyModule f E 1)
  let eω : K ≃+ Γ(detCohomology g S E, ⊤) := (RingEquiv.ofBijective θ hθ).toAddEquiv.trans
    (AddEquiv.ofBijective (LinearMap.toSpanSingleton Γ(S.left, ⊤) _ ω₀).toAddMonoidHom hω₀)
  let t := eω.symm.trans
    (AddEquiv.ofBijective (LinearMap.toSpanSingleton K _ t₀).toAddMonoidHom ht₀)
  have ht (c : K) : t (θ c • ω₀) = c • t₀ :=
    congrArg (fun c : K => c • t₀) (eω.symm_apply_apply c)
  have hlin (c : K) (ω : Γ(detCohomology g S E, ⊤)) : t (θ c • ω) = c • t ω := by
    obtain ⟨c', rfl⟩ := eω.surjective ω
    refine (congrArg t ((smul_smul _ _ ω₀).trans (congrArg (· • ω₀) (map_mul θ c c').symm))).trans
      ((ht _).trans ((mul_smul c c' t₀).trans (congrArg (c • ·) (ht c').symm)))
  refine ⟨t, fun _ _ _ => t.bijective, hlin, fun e ω => ?_⟩
  let v : Module.End K (cohomologyModule f E 1) := ((cohomologyFunctor f 1).map e.hom).hom
  let v' : Module.End K (cohomologyModule f E 1) := ((cohomologyFunctor f 1).map e.inv).hom
  have hv : v' * v = 1 := by
    refine (congrArg ModuleCat.Hom.hom ((cohomologyFunctor f 1).map_comp e.hom e.inv)).symm.trans ?_
    rw [e.hom_inv_id, CategoryTheory.Functor.map_id]
    rfl
  have hne : LinearMap.det v ≠ 0 := fun h => one_ne_zero <|
    (map_one LinearMap.det).symm.trans ((congrArg LinearMap.det hv.symm).trans
      ((map_mul LinearMap.det v' v).trans ((congrArg (_ * ·) h).trans (mul_zero _))))
  refine smul_right_injective _ hne ?_
  exact (hlin _ _).symm.trans ((congrArg t (hdet e ω)).trans ((hlin _ _).trans
    (LinearMap.congr_fun (det_smul_powerLineMap _ hv) (t ω)).symm))

include hθ hS in
/-- Over a point the sections of determinants of cohomology of vector bundles on a curve are the
lines `det H⁰ ⊗ (det H¹)⁻¹`, naturally in isomorphisms. -/
theorem exists_natural_cohomologyLine
    (hθf : ∀ (E : (Total g S).Modules) (U : X.Opens) (c : K) (m : Γ(E, box g S U ⊤)),
      (show Γ(Total g S, box g S U ⊤) from baseToSections f _ c) • m = θ c • m) :
    ∃ τ : ∀ E : (Total g S).Modules, Γ(detCohomology g S E, ⊤) →+
        ⋀[K]^m (cohomologyModule f E 0) ⊗[K] Dual K (⋀[K]^n (cohomologyModule f E 1)),
      (∀ E, E.IsVectorBundle → finrank K (cohomologyModule f E 0) = m →
        finrank K (cohomologyModule f E 1) = n → Function.Bijective (τ E)) ∧
      (∀ E (c : K) (ω : Γ(detCohomology g S E, ⊤)), τ E (θ c • ω) = c • τ E ω) ∧
      ∀ {E E' : (Total g S).Modules} (e : E ≅ E') (ω : Γ(detCohomology g S E, ⊤)),
        τ E' ((detCohomologyMap e).app ⊤ ω) = cohomologyLineMap m n e (τ E ω) := by
  choose t ht hlin haut using fun E => exists_equiv_cohomologyLine m n hθ hS E (hθf E)
  have hex (x : Quotient (isIsomorphicSetoid (Total g S).Modules)) :
      ∃ R : (Total g S).Modules, Quotient.mk _ R = x ∧
        ∀ E : (Total g S).Modules, Quotient.mk _ E = x → E.IsVectorBundle → R.IsVectorBundle := by
    by_cases h : ∃ E : (Total g S).Modules, Quotient.mk _ E = x ∧ E.IsVectorBundle
    · exact ⟨h.choose, h.choose_spec.1, fun _ _ _ => h.choose_spec.2⟩
    · exact ⟨x.out, x.out_eq, fun E hx hE => (h ⟨E, hx, hE⟩).elim⟩
  choose R hR hvb using hex
  let i (E : (Total g S).Modules) : R (Quotient.mk _ E) ≅ E := (Quotient.exact (hR _)).some
  refine ⟨fun E => (cohomologyLineMap m n (i E)).toAddMonoidHom.comp
    ((t _).comp ((detCohomologyMap (i E).symm).app ⊤).hom), fun E hE h₀ h₁ => ?_, fun E c ω => ?_,
    fun {E E'} e ω => ?_⟩
  · have hi (j : ℤ) : finrank K (cohomologyModule f (R (Quotient.mk _ E)) j) =
        finrank K (cohomologyModule f E j) :=
      ((cohomologyFunctor f j).mapIso (i E)).toLinearEquiv.finrank_eq
    exact (bijective_cohomologyLineMap m n (i E)).comp ((ht _ (hvb _ E rfl hE) ((hi 0).trans h₀)
      ((hi 1).trans h₁)).comp (bijective_detCohomologyMap_app (i E).symm))
  · refine (congrArg (cohomologyLineMap m n (i E)) ((congrArg (t _) ?_).trans (hlin _ c
      ((detCohomologyMap (i E).symm).app ⊤ ω)))).trans (map_smul (cohomologyLineMap m n (i E)) c _)
    exact (detCohomologyMap (i E).symm).app_smul (θ c) ω
  · have key : ∀ {x y} (_ : x = y) (j : R x ≅ E) (j' : R y ≅ E'),
        cohomologyLineMap m n j'
            (t _ ((detCohomologyMap j'.symm).app ⊤ ((detCohomologyMap e).app ⊤ ω))) =
          cohomologyLineMap m n e
            (cohomologyLineMap m n j (t _ ((detCohomologyMap j.symm).app ⊤ ω))) := by
      rintro x _ rfl j j'
      have h : (detCohomologyMap (j ≪≫ e ≪≫ j'.symm)).app ⊤ ((detCohomologyMap j.symm).app ⊤ ω) =
          (detCohomologyMap j'.symm).app ⊤ ((detCohomologyMap e).app ⊤ ω) :=
        congrArg (fun j : E ≅ E => (detCohomologyMap j'.symm).app ⊤
          ((detCohomologyMap e).app ⊤ ((detCohomologyMap j).app ⊤ ω))) j.symm_self_id
      have hj : (j ≪≫ e ≪≫ j'.symm) ≪≫ j' = j ≪≫ e := by
        rw [Iso.trans_assoc, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
      refine (congrArg (fun η => cohomologyLineMap m n j' (t _ η)) h).symm.trans
        ((congrArg (cohomologyLineMap m n j') (haut _ _ _)).trans
          ((LinearMap.congr_fun (cohomologyLineMap_trans m n _ j') _).symm.trans ?_))
      exact hj ▸ LinearMap.congr_fun (cohomologyLineMap_trans m n j e) _
    exact key (Quotient.sound ⟨e⟩) _ _

variable (g) in
/-- **The determinant of cohomology over a geometric point.** For vector bundles `E` on the curve
`X_K`, with `H⁰` of dimension `m` and `H¹` of dimension `n`, the sections of `D(E)` over the
geometric point `Spec K` are the line `det H⁰(X_K, E) ⊗ (det H¹(X_K, E))⁻¹`, linearly over `K` and
naturally in isomorphisms of `E`. -/
theorem detCohomology_geometricPoint (q : Spec (.of K) ⟶ Spec (.of k))
    [HasDerivedCategory.{w} (pullback g q).Modules] :
    ∃ τ : ∀ E : (pullback g q).Modules, Γ(detCohomology g (Over.mk q) E, ⊤) →+
        ⋀[K]^m (cohomologyModule (pullback.snd g q) E 0) ⊗[K]
          Dual K (⋀[K]^n (cohomologyModule (pullback.snd g q) E 1)),
      (∀ E, E.IsVectorBundle → finrank K (cohomologyModule (pullback.snd g q) E 0) = m →
        finrank K (cohomologyModule (pullback.snd g q) E 1) = n → Function.Bijective (τ E)) ∧
      (∀ E (c : K) (ω : Γ(detCohomology g (Over.mk q) E, ⊤)),
        τ E ((show Γ((Over.mk q).left, ⊤) from (Scheme.ΓSpecIso (.of K)).inv c) • ω) =
          c • τ E ω) ∧
      ∀ {E E' : (pullback g q).Modules} (e : E ≅ E') (ω : Γ(detCohomology g (Over.mk q) E, ⊤)),
        τ E' ((detCohomologyMap (S := Over.mk q) e).app ⊤ ω) =
          TensorProduct.map
            (exteriorPower.map m ((cohomologyFunctor (pullback.snd g q) 0).map e.hom).hom)
            (exteriorPower.map n
              ((cohomologyFunctor (pullback.snd g q) 1).map e.inv).hom).dualMap (τ E ω) := by
  have : IsSmoothProjectiveCurve (Over.mk g).hom := ‹IsSmoothProjectiveCurve g›
  have : IsSmoothProjectiveCurve (pullback.snd g (Over.mk q).hom) :=
    FurtherNotions.SemistableBundles.isSmoothProjectiveCurve_snd (Over.mk g) q
  let _ : HasDerivedCategory.{w} (Total g (Over.mk q)).Modules :=
    ‹HasDerivedCategory.{w} (pullback g q).Modules›
  exact exists_natural_cohomologyLine (S := Over.mk q) (f := pullback.snd g (Over.mk q).hom) m n
    (θ := (Scheme.ΓSpecIso (.of K)).inv.hom)
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv)
    (isAffineOpen_top (Spec (.of K))) fun _ _ _ _ => rfl

end AlgebraicGeometry.DetCohomology

end
