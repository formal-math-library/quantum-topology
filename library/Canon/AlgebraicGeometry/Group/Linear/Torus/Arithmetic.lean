import Canon.AlgebraicGeometry.Group.MultiplicativeType
import Canon.NumberTheory.ArithmeticDuality.Torus
import Mathlib.FieldTheory.KrullTopology
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

universe u

open CategoryTheory IsDedekindDomain
open scoped NumberField

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme

variable {k : Type u} [CommRing k]

/-- The largest anisotropic subtorus `T^a` of a torus `T`: `T^a(R) = ⋂_χ Ker(χ_R) ⊆ T(R)`, the
intersection over all characters `χ : T → 𝔾_m` rational over the base. Defined for every group
functor; that for a torus it is the largest anisotropic subtorus is Remark 5.27.
See more: clay-harmonic-analysis-trace-formula, Theorem 5.26, statement (notation T^a).
Catalogue: nt-con-largest-anisotropic-subtorus. -/
def largestAnisotropicSubtorus (T : CommAlgCat.{u} k ⥤ GrpCat.{u}) :
    CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (⨅ χ : T ⟶ multiplicativeGroup k, (χ.app R).hom.ker : Subgroup (T.obj R))
  map {R S} φ := GrpCat.ofHom <| MonoidHom.codRestrict ((T.map φ).hom.comp (Subgroup.subtype _)) _
    fun t => Subgroup.mem_iInf.2 fun χ => by
      have h := congrArg (fun f => f.hom t.1) (χ.naturality φ)
      have ht : (χ.app R).hom t.1 = 1 := MonoidHom.mem_ker.1 (Subgroup.mem_iInf.1 t.2 χ)
      simp only [GrpCat.hom_comp, MonoidHom.comp_apply, ht, map_one] at h
      simpa only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply,
        MonoidHom.mem_ker, NatTrans.naturality_apply] using h
  map_id R := GrpCat.hom_ext <| MonoidHom.ext fun t => Subtype.ext
    (congrArg (fun f => f.hom t.1) (T.map_id R) :)
  map_comp φ ψ := GrpCat.hom_ext <| MonoidHom.ext fun t => Subtype.ext
    (congrArg (fun f => f.hom t.1) (T.map_comp φ ψ) :)

/-- The inclusion `T^a → T` of the largest anisotropic subtorus.
See more: clay-harmonic-analysis-trace-formula, Theorem 5.26, statement (notation T^a).
Catalogue: nt-con-largest-anisotropic-subtorus. -/
def largestAnisotropicSubtorus.ι (T : CommAlgCat.{u} k ⥤ GrpCat.{u}) :
    largestAnisotropicSubtorus T ⟶ T where
  app _ := GrpCat.ofHom (Subgroup.subtype _)
  naturality _ _ _ := GrpCat.hom_ext <| MonoidHom.ext fun _ => rfl

end AlgebraicGeometry.AffineGroupScheme

namespace AlgebraicGroup

variable {k : Type u} [CommRing k] (T : CommAlgCat.{u} k ⥤ CommGrpCat.{u})

/-- The `n`-th power map `[n] : T → T`, `t ↦ t^n` on `R`-points, of a commutative group functor
(a torus, in the source).
See more: clay-harmonic-analysis-trace-formula, §18.9, unnumbered example.
Catalogue: nt-con-n-torsion-subgroup-scheme-of-a-torus. -/
def powMap (n : ℕ) : T ⟶ T where
  app _ := CommGrpCat.ofHom (powMonoidHom n)
  naturality _ _ φ := CommGrpCat.hom_ext <| MonoidHom.ext fun t => (map_pow (T.map φ).hom t n).symm

/-- The `n`-torsion subgroup scheme `T_n = Ker [n]`: `T_n(R) = {t ∈ T(R) | t^n = 1}`.
See more: clay-harmonic-analysis-trace-formula, §18.9, unnumbered example.
Catalogue: nt-con-n-torsion-subgroup-scheme-of-a-torus. -/
def torsionBy (n : ℕ) : CommAlgCat.{u} k ⥤ CommGrpCat.{u} where
  obj R := CommGrpCat.of ((powMap T n).app R).hom.ker
  map {R S} φ := CommGrpCat.ofHom <| MonoidHom.codRestrict
    ((T.map φ).hom.comp (Subgroup.subtype _)) _ fun t => by
      have h := congrArg (fun f => f.hom t.1) ((powMap T n).naturality φ)
      have ht : ((powMap T n).app R).hom t.1 = 1 := MonoidHom.mem_ker.1 t.2
      simp only [CommGrpCat.hom_comp, MonoidHom.comp_apply, ht, map_one] at h
      simpa only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply,
        MonoidHom.mem_ker, NatTrans.naturality_apply] using h
  map_id R := CommGrpCat.hom_ext <| MonoidHom.ext fun t => Subtype.ext
    (congrArg (fun f => f.hom t.1) (T.map_id R) :)
  map_comp φ ψ := CommGrpCat.hom_ext <| MonoidHom.ext fun t => Subtype.ext
    (congrArg (fun f => f.hom t.1) (T.map_comp φ ψ) :)

/-- The inclusion `T_n → T` of the `n`-torsion subgroup scheme, given by `Subgroup.subtype` on
`R`-points.
See more: clay-harmonic-analysis-trace-formula, §18.9, unnumbered example.
Catalogue: nt-con-n-torsion-subgroup-scheme-of-a-torus. -/
def torsionBy.ι (n : ℕ) : torsionBy T n ⟶ T where
  app _ := CommGrpCat.ofHom (Subgroup.subtype _)
  naturality _ _ _ := CommGrpCat.hom_ext <| MonoidHom.ext fun _ => rfl

variable (k) in
/-- The diagonalizable group `Λ* = Spec k[Λ]` with character group `Λ`: `Λ*(R) = Hom(Λ, Rˣ)`, a
homomorphism `φ : R → S` acting by composition with `φ : Rˣ → Sˣ`. The dual direction, `A ↦ A*`
the character group of a diagonalizable `A`, is `AlgebraicGroup.characterGroup A (.of k k)`.
See more: ngo-lemme-fondamental, §3.9, p. 50, prose.
Catalogue: nt-not-cartier-duality-for-diagonalizable-groups. -/
def diagonalizableDual (Λ : Type u) [AddCommGroup Λ] : CommAlgCat.{u} k ⥤ CommGrpCat.{u} where
  obj R := CommGrpCat.of (Multiplicative Λ →* Rˣ)
  map {R S} φ := CommGrpCat.ofHom
    { toFun := fun f => (Units.map (φ.hom : R →* S)).comp f
      map_one' := MonoidHom.ext fun _ => map_one (Units.map (φ.hom : R →* S))
      map_mul' := fun _ _ => MonoidHom.ext fun _ => map_mul (Units.map (φ.hom : R →* S)) _ _ }
  map_id _ := CommGrpCat.hom_ext <| MonoidHom.ext fun _ => MonoidHom.ext fun _ => Units.ext rfl
  map_comp _ _ := CommGrpCat.hom_ext <| MonoidHom.ext fun _ => MonoidHom.ext fun _ => Units.ext rfl

end AlgebraicGroup

namespace NumberField

section Restriction

variable {K : Type} [Field K] (F : Type) [Field F] [Algebra K F]

/-- A `K`-embedding `K^s → F^s` of the separable closure of `K` into that of an extension `F`. The
choice changes the restriction map below by an inner automorphism of `Gal(K^s/K)`. -/
def closureEmbedding : SeparableClosure K →ₐ[K] SeparableClosure F :=
  IsSepClosed.lift

/-- The restriction `Gal(F^s/F) → Gal(K^s/K)`, `τ ↦ σ` with `i σ = τ i`
(`i = closureEmbedding F`): for a completion `F = K_v`, the map `G_v → G_K`. -/
def galoisRestriction : (SeparableClosure F ≃ₐ[F] SeparableClosure F) →ₜ*
    (SeparableClosure K ≃ₐ[K] SeparableClosure K) :=
  letI : Algebra (SeparableClosure K) (SeparableClosure F) := (closureEmbedding F).toAlgebra
  haveI : IsScalarTower K (SeparableClosure K) (SeparableClosure F) :=
    .of_algebraMap_eq fun x ↦ ((closureEmbedding F).commutes x).symm
  { toMonoidHom :=
      (AlgEquiv.restrictNormalHom (SeparableClosure K)).comp (AlgEquiv.restrictScalarsHom K)
    continuous_toFun := by
      refine continuous_of_continuousAt_one (M := SeparableClosure K ≃ₐ[K] SeparableClosure K)
        ((AlgEquiv.restrictNormalHom (SeparableClosure K)).comp (AlgEquiv.restrictScalarsHom K))
        (continuousAt_def.mpr fun N hN ↦ ?_)
      rw [map_one, krullTopology_mem_nhds_one_iff] at hN
      obtain ⟨L, hL, hLN⟩ := hN
      obtain ⟨t, ht⟩ := Module.finite_def.mp hL
      let S : Set (SeparableClosure F) :=
        (fun y : L ↦ closureEmbedding F (y : SeparableClosure K)) '' t
      have : Finite S := (t.finite_toSet.image _).to_subtype
      refine Filter.mem_of_superset ((krullTopology_mem_nhds_one_iff F _ _).mpr
        ⟨IntermediateField.adjoin F S, IntermediateField.finiteDimensional_adjoin
          fun x _ ↦ Algebra.IsIntegral.isIntegral x, subset_rfl⟩) fun τ hτ ↦ hLN ?_
      rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hτ ⊢
      intro x hx
      have hfix : ∀ y ∈ (t : Set L),
          ((τ.restrictScalars K).restrictNormal (SeparableClosure K)) y = y :=
        fun y hy ↦ (closureEmbedding F).injective <|
          (AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) (SeparableClosure K) y).trans
            (hτ _ (IntermediateField.subset_adjoin F S ⟨y, hy, rfl⟩))
      have hx' : (⟨x, hx⟩ : L) ∈ Submodule.span K (t : Set L) := ht ▸ Submodule.mem_top
      exact LinearMap.eqOn_span'
        (f := ((τ.restrictScalars K).restrictNormal (SeparableClosure K)).toLinearMap.comp
          L.val.toLinearMap)
        (g := L.val.toLinearMap) (fun y hy ↦ hfix y hy) hx' }

end Restriction

/-- The separable closure of an archimedean completion `K_w`, `ℝ` or `ℂ`, is finite over it, so its
Galois group `G_w` is finite. -/
instance finiteDimensional_separableClosure_completion {K : Type*} [Field K]
    (w : InfinitePlace K) :
    FiniteDimensional w.Completion (SeparableClosure w.Completion) := by
  obtain ⟨i, hi⟩ : ∃ i : ℝ →+* w.Completion, i.Finite := by
    rcases w.isReal_or_isComplex with h | h
    · exact ⟨(InfinitePlace.Completion.ringEquivRealOfIsReal h).symm.toRingHom,
        .of_surjective _ (RingEquiv.surjective _)⟩
    · exact ⟨(InfinitePlace.Completion.ringEquivComplexOfIsComplex h).symm.toRingHom.comp
        (algebraMap ℝ ℂ), .comp (.of_surjective _ (RingEquiv.surjective _))
          (RingHom.finite_algebraMap.2 inferInstance)⟩
  let := i.toAlgebra
  have : Module.Finite ℝ w.Completion := hi
  have : Algebra.IsAlgebraic ℝ (SeparableClosure w.Completion) := .trans ℝ w.Completion _
  let j : SeparableClosure w.Completion →ₐ[ℝ] ℂ := IsAlgClosed.lift
  have : FiniteDimensional ℝ (SeparableClosure w.Completion) := .of_injective j.toLinearMap
    j.injective
  exact .of_restrictScalars_finite ℝ _ _

variable {K k : Type} [Field K] [CommRing k]
  (M : Rep.{0} k (SeparableClosure K ≃ₐ[K] SeparableClosure K)) [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul k M]
  (hM : Continuous fun p : (SeparableClosure K ≃ₐ[K] SeparableClosure K) × M => M.ρ p.1 p.2)

/-- The (unrestricted) Tate–Shafarevich group `Ш^r(K,M) = Ker(H^r(K,M) → ∏_v H^r(K_v,M))` of a
discrete `G_K`-module `M` over a coefficient ring `k` (the source: `k = ℤ`), with `v` over all
places of the number field `K`: the finite ones (continuous cohomology of `G_v = Gal(K_v^s/K_v)`)
and the archimedean ones (Tate cohomology of the finite `G_w`), both through `galoisRestriction`.
See more: milne-adt, p.66 (pdf p.74), prose.
Catalogue: nt-def-tate-shafarevich-group-5. -/
def tateShafarevich [NumberField K] (r : ℕ) :
    Submodule k (ContinuousCohomology.inhomogeneousCohomology M hM r) :=
  ContinuousCohomology.tateShafarevich M hM
    (fun v : HeightOneSpectrum (𝓞 K) ↦ galoisRestriction (v.adicCompletion K))
    (fun w : InfinitePlace K ↦ (galoisRestriction w.Completion).toMonoidHom) r

end NumberField
