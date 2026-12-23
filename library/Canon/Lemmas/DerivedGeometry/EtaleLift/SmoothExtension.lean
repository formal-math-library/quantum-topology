import Canon.Lemmas.DerivedGeometry.EtaleLift.HomologySplitting
import Canon.Lemmas.DerivedGeometry.EtaleLift.LiftZeroHomology
import Canon.Lemmas.DerivedGeometry.EtaleLift.ModelComparison
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothModel
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothTests
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareSemifree
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveModel
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedSmooth
import Canon.Lemmas.LanglandsStatement.Whittaker.SmoothRetraction

/-!
# Smooth algebras over `H₀` lift to cell extensions

A smooth algebra `B₀` over `H₀(R)`, `R` semifree, is `H₀` of a flat cell extension of `R`.  It is a
retract of an algebra étale over polynomials, which has a model; the idempotent of the model lifts
to an endomorphism under `R`, and the telescope of that splits it.

## Main results

* `CommDGAlgCat.exists_cellExtension_of_isFlatMap`: cell extensions replacing flat smooth maps.
* `CommDGAlgCat.exists_smooth_extension`: the lifts.
-/

universe u

open CategoryTheory DerivedGeometry

noncomputable section

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k}

omit [Algebra ℚ k] in
/-- The comparison in degree zero commutes with the maps induced by a map. -/
theorem zeroClassEquiv_mapZeroHomology {A B : CommDGAlgCat.{u} k} (f : A ⟶ B)
    (r : A.zeroHomology) :
    zeroClassEquiv B (mapZeroHomology f r) = homologyZeroMap f (zeroClassEquiv A r) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective r
  rfl

/-- A flat map out of a semifree algebra that is smooth on `H₀` factors as a flat cell extension,
smooth on `H₀`, and a map bijective on `H₀`. -/
theorem exists_cellExtension_of_isFlatMap (hR : IsSemifree R) {T : CommDGAlgCat.{u} k}
    (hT : ∀ m : ℤ, m < 0 → ∀ t ∈ T.obj.deg m, t = 0) {f : R ⟶ T} (hf : IsFlatMap f)
    (hs : (homologyZeroMap f).Smooth) :
    ∃ (E : CellExtension R) (e : E.total.homologyZero ≃+* T.homologyZero),
      IsSemifree E.total ∧ IsFlatMap E.incl ∧ (homologyZeroMap E.incl).Smooth ∧
        ∀ c, e (homologyZeroMap E.incl c) = homologyZeroMap f c := by
  obtain ⟨E, q, hq, hsurj, hker⟩ :=
    CellExtension.exists_factorization f (eq_zero_of_isSemifree_of_neg hR) hT
  have hqb := isHomologyBijective_of_acyclic_kernel q hsurj hker
  let e := RingEquiv.ofBijective _ (bijective_homologyZeroMap_of_isHomologyBijective hqb)
  have he : ∀ c, e (homologyZeroMap E.incl c) = homologyZeroMap f c := fun c => by
    rw [← hq, homologyZeroMap_comp]
    rfl
  refine ⟨E, e, CellExtension.isSemifree_total _ hR, ?_, ?_, he⟩
  · exact IsFlatMap.of_comp_bijective hqb (hq ▸ hf)
  · rw [show homologyZeroMap E.incl = e.symm.toRingHom.comp (homologyZeroMap f) from
      RingHom.ext fun c => (e.symm_apply_eq.2 (he c).symm).symm]
    exact RingHom.Smooth.respectsIso.1 _ e.symm hs

/-- An endomorphism of `H₀` of a flat smooth cell extension of a semifree algebra that fixes the
image of `H₀` of the base comes from an endomorphism under the base. -/
theorem exists_endomorphism_of_homologyZero (hR : IsSemifree R) {E : CellExtension R}
    (hflat : IsFlatMap E.incl) (hs : (homologyZeroMap E.incl).Smooth)
    (η : E.total.homologyZero →+* E.total.homologyZero)
    (hη : ∀ c, η (homologyZeroMap E.incl c) = homologyZeroMap E.incl c) :
    ∃ F : E.total ⟶ E.total, E.incl ≫ F = E.incl ∧ homologyZeroMap F = η := by
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree (CellExtension.isSemifree_total _ hR)
  let c := zeroClassEquiv E.total
  have hfix : ∀ r, c.symm (η (c (mapZeroHomology E.incl r))) = mapZeroHomology E.incl r := fun r => by
    rw [zeroClassEquiv_mapZeroHomology, hη, ← zeroClassEquiv_mapZeroHomology]
    exact c.symm_apply_apply _
  let ψ : E.total.zeroHomology →ₐ[k] E.total.zeroHomology :=
    { toRingHom := (c.symm.toRingHom.comp η).comp c.toRingHom
      commutes' := fun a => by
        rw [← (mapZeroHomology E.incl).commutes a]
        exact hfix _ }
  obtain ⟨F, hF, hF₀⟩ := CellExtension.exists_lift_zeroHomology GA GA
    (eq_zero_of_isSemifree_of_neg hR) E.incl ψ (AlgHom.ext hfix) fun j hj =>
      CellExtension.nullTests_of_isFlatMap_of_smooth GA hR hflat
        ((smooth_homologyZeroMap_iff E.incl).1 hs) (le_trans one_le_two hj)
  refine ⟨F, hF, RingHom.ext fun x => ?_⟩
  obtain ⟨r, rfl⟩ := c.surjective x
  rw [← zeroClassEquiv_mapZeroHomology, hF₀]
  exact c.apply_symm_apply _

/-- A smooth algebra is a retract of `H₀` of a flat smooth cell extension, by an idempotent that
lifts. -/
theorem exists_idempotent_extension (hR : IsSemifree R) {B₀ : Type u} [CommRing B₀]
    (φ : R.homologyZero →+* B₀) (hφ : φ.Smooth) :
    ∃ (E : CellExtension R) (g : E.total ⟶ E.total) (i : B₀ →+* E.total.homologyZero)
      (r : E.total.homologyZero →+* B₀),
      IsSemifree E.total ∧ IsFlatMap E.incl ∧ (homologyZeroMap E.incl).Smooth ∧
        E.incl ≫ g = E.incl ∧ (∀ b, r (i b) = b) ∧
          (∀ c, i (φ c) = homologyZeroMap E.incl c) ∧ ∀ x, homologyZeroMap g x = i (r x) := by
  algebraize [φ]
  obtain ⟨N, C₂, _, _, _, _, _, i, r, hri⟩ :=
    Algebra.Smooth.exists_etale_retraction R.homologyZero B₀
  let p := RingEquiv.ofBijective _ (variablesPresentation_bijective R (Fin N))
  have hψ : ((algebraMap (MvPolynomial (Fin N) R.homologyZero) C₂).comp p.symm.toRingHom).Etale :=
    RingHom.Etale.respectsIso.2 _ p.symm (RingHom.etale_algebraMap.2 inferInstance)
  obtain ⟨n, f, E', F, e', he', hF, P, t, ht⟩ := exists_standard_model _ hψ
  let G := toAdjoinVariables R (Fin N) ≫ F
  have hG : ∀ c, homologyZeroMap G c = e' (algebraMap R.homologyZero C₂ c) := fun c => by
    rw [homologyZeroMap_comp, RingHom.comp_apply, ← he',
      IsScalarTower.algebraMap_apply R.homologyZero (MvPolynomial (Fin N) R.homologyZero) C₂,
      RingHom.comp_apply]
    refine congrArg (fun x => e' (algebraMap _ C₂ x)) (p.symm_apply_eq.2 ?_)
    obtain ⟨c, rfl⟩ := zeroCycleClass_surjective c
    exact (MvPolynomial.eval₂Hom_C _ _ _).symm
  have hGs : (homologyZeroMap G).Smooth := by
    rw [show homologyZeroMap G = e'.toRingHom.comp (algebraMap R.homologyZero C₂) from
      RingHom.ext hG]
    refine RingHom.Smooth.respectsIso.1 _ e' (RingHom.smooth_algebraMap.2 ?_)
    have : Algebra.Smooth R.homologyZero (MvPolynomial (Fin N) R.homologyZero) :=
      ⟨inferInstance, inferInstance⟩
    exact Algebra.Smooth.comp R.homologyZero (MvPolynomial (Fin N) R.homologyZero) C₂
  obtain ⟨E, ε, hE, hflat, hsm, hε⟩ := exists_cellExtension_of_isFlatMap hR
    (eq_zero_of_isSemifree_of_neg (P.isSemifree (isSemifree_adjoinVariables hR N)))
    ((isFlatMap_toAdjoinVariables R (Fin N)).comp hF) hGs
  let u : C₂ ≃+* E.total.homologyZero := e'.trans ε.symm
  have hu : ∀ c, u (algebraMap R.homologyZero C₂ c) = homologyZeroMap E.incl c := fun c => by
    show ε.symm (e' _) = _
    rw [← hG, ε.symm_apply_eq, hε]
  let η : E.total.homologyZero →+* E.total.homologyZero :=
    u.toRingHom.comp ((i.toRingHom.comp r.toRingHom).comp u.symm.toRingHom)
  have hη : ∀ x, η (u x) = u (i (r x)) := fun x => congrArg (fun y => u (i (r y))) (u.symm_apply_apply x)
  have hri' : ∀ b, r (i b) = b := fun b => AlgHom.congr_fun hri b
  obtain ⟨g, hg, hg₀⟩ := exists_endomorphism_of_homologyZero hR hflat hsm η fun c => by
    rw [← hu, hη, r.commutes, i.commutes]
  refine ⟨E, g, u.toRingHom.comp i.toRingHom, r.toRingHom.comp u.symm.toRingHom, hE, hflat, hsm,
    hg, fun b => ?_, fun c => ?_, fun x => RingHom.congr_fun hg₀ x⟩
  · exact (congrArg r (u.symm_apply_apply (i b))).trans (hri' b)
  · exact (congrArg u (i.commutes c)).trans (hu c)

/-- **Lifts of smooth algebras.** -/
theorem exists_smooth_extension (hR : IsSemifree R) {B₀ : Type u} [CommRing B₀]
    (φ : R.homologyZero →+* B₀) (hφ : φ.Smooth) :
    ∃ (E : CellExtension R) (e : B₀ ≃+* E.total.homologyZero),
      IsSemifree E.total ∧ IsFlatMap E.incl ∧ (homologyZeroMap E.incl).Smooth ∧
        ∀ c, e (φ c) = homologyZeroMap E.incl c := by
  obtain ⟨E, g, i, r, hE, hflat, hsm, hg, hri, hi, hg₀⟩ := exists_idempotent_extension hR φ hφ
  obtain ⟨T, j, hT, hflat', hsm', hsurj, hker⟩ := exists_homology_splitting hflat hsm
    (eq_zero_of_isSemifree_of_neg hE) g hg fun x => by rw [hg₀, hg₀, hri]
  have hw : Function.Bijective ((homologyZeroMap j).comp i) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun b hb => ?_, fun y => ?_⟩
    · have h := (hker (i b)).1 hb
      rw [hg₀, hri] at h
      rw [← hri b, h, map_zero]
    · obtain ⟨a, rfl⟩ := hsurj y
      refine ⟨r a, sub_eq_zero.1 ?_⟩
      rw [RingHom.comp_apply, ← map_sub, hker, hg₀, map_sub, hri, sub_self, map_zero]
  obtain ⟨E₁, ε₁, hE₁, hflat₁, hsm₁, hε₁⟩ := exists_cellExtension_of_isFlatMap hR hT hflat' hsm'
  refine ⟨E₁, (RingEquiv.ofBijective _ hw).trans ε₁.symm, hE₁, hflat₁, hsm₁, fun c => ?_⟩
  rw [RingEquiv.trans_apply, ε₁.symm_apply_eq, hε₁, homologyZeroMap_comp, RingHom.comp_apply,
    RingEquiv.ofBijective_apply, RingHom.comp_apply, hi]

end CommDGAlgCat

end
