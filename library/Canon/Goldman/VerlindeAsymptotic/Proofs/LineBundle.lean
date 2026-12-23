/-
The basic line bundle on the stack of bundles of a compact group.
-/
import Canon.Goldman.VerlindeAsymptotic.Proofs.FactorBundle
import Canon.Lemmas.Supplements.BasicLineBundle.DeterminantRoot
import Canon.Lemmas.Supplements.BasicLineBundle.UnitaryGroup
import Canon.Lemmas.Lie.FaithfulRepresentation
import Canon.Lemmas.FurtherProofs.BundleProducts.BasicProduct
import Canon.Lemmas.FurtherProofs.BundleProducts.ExternalSections
import Canon.Lemmas.FurtherProofs.BundleQuotient.Representation
import Canon.Lemmas.FurtherProofs.CompactFactors.ProductSchemes
import Canon.Lemmas.FurtherProofs.CompactFactors.Proofs.FactorData
import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.ExternalProduct
import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.GroupIsomorphism

/-!
# The basic line bundle of a compact group

The stack of bundles of the complexification of a simply connected compact group has a basic line
bundle: the external product of those for the simple factors.

## Main results

* `Goldman.exists_lineBundle`: the bundle, with the dimensions of the spaces of sections.
* `Goldman.existsUnique_mem_sections`: its sections over the semistable bundles.
-/

noncomputable section

universe u

open CategoryTheory Limits CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open BundleQuotient HopfAlgebra FurtherNotions Polynomial StatementNotions TensorProduct
open FurtherProofs.CompactFactors
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCover)

attribute [local instance] isAffineHom_asOver flat_asOver locallyOfFinitePresentation_asOver

namespace Goldman

section

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- The projections of a product of affine group schemes, with sections. -/
theorem exists_isLimit_fan_section {J : Type*} {B : J → Type u} [∀ j, CommRing (B j)]
    [∀ j, HopfAlgebra k (B j)] {p : ∀ j, B j →ₐc[k] A} {s : ∀ j, A →ₐc[k] B j}
    (hps : ∀ j x, s j (p j x) = x)
    (hps' : ∀ i j, i ≠ j → ∀ x, s i (p j x) = algebraMap k (B i) (Coalgebra.counit x))
    (hp : ∀ (R : Type u) [CommRing R] [Algebra k R] (u : ∀ j, B j →ₐ[k] R),
      ∃! v : A →ₐ[k] R, ∀ j, v.comp (p j : B j →ₐ[k] A) = u j) :
    ∃ (P : ∀ j, (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k)) ⟶
      (Spec (CommRingCat.of (B j))).asOver (Spec (CommRingCat.of k))) (_ : ∀ j, IsMonHom (P j)),
      Nonempty (IsLimit (Fan.mk _ P)) ∧
      (∀ j, algHomEquivSpec (s j : A →ₐ[k] B j) ≫ P j = 𝟙 _) ∧
      ∀ i j, j ≠ i → algHomEquivSpec (s i : A →ₐ[k] B i) ≫ P j = toUnit _ ≫ MonObj.one := by
  obtain ⟨P, hP, hPl, hlim⟩ := exists_isLimit_fan p hp
  have hP' (j) : P j = algHomEquivSpec (p j : B j →ₐ[k] A) := Over.OverMorphism.ext (hPl j)
  refine ⟨P, hP, hlim, fun j ↦ ?_, fun i j h ↦ ?_⟩
  · rw [hP', ← algHomEquivSpec_comp, ← algHomEquivSpec_id]
    exact congrArg _ (AlgHom.ext (hps j))
  · rw [hP', ← algHomEquivSpec_comp]
    exact (congrArg _ (AlgHom.ext (hps' i j h.symm))).trans algHomEquivSpec_one

/-- The external product of one ample generator is one. -/
theorem isAmpleGenerator_externalProduct [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k A]
    {X : Over (Spec (CommRingCat.of k))} {B : Fin 1 → Type u} [∀ j, CommRing (B j)]
    [∀ j, HopfAlgebra k (B j)] [∀ j, Algebra.FiniteType k (B j)]
    {P : ∀ j, (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k)) ⟶
      (Spec (CommRingCat.of (B j))).asOver (Spec (CommRingCat.of k))} [∀ j, IsMonHom (P j)]
    (hP : IsLimit (Fan.mk _ P)) {N : ∀ j, StackModule (Bun.toBase (C := X)
      (G := (Spec (CommRingCat.of (B j))).asOver (Spec (CommRingCat.of k))))}
    (hN : IsAmpleGenerator Bun.IsSemistable (N 0)) :
    IsAmpleGenerator Bun.IsSemistable (externalProduct P N) := by
  obtain ⟨i⟩ := nonempty_externalProduct_iso P hN.1
  have : IsIso (P 0) := by
    let s (j : Fin 1) : (Spec (CommRingCat.of (B 0))).asOver (Spec (CommRingCat.of k)) ⟶
        (Spec (CommRingCat.of (B j))).asOver (Spec (CommRingCat.of k)) :=
      Fin.cases (𝟙 _) (fun j ↦ j.elim0) j
    refine ⟨hP.lift (Fan.mk _ s), hP.hom_ext fun ⟨j⟩ ↦ ?_, hP.fac _ ⟨0⟩⟩
    obtain rfl := Subsingleton.elim 0 j
    exact (Category.assoc _ _ _).trans ((congrArg (P 0 ≫ ·) (hP.fac _ ⟨0⟩)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  exact hN.of_iso_pullbackAlong (P 0) i

end

open scoped ContDiff DirectSum Manifold

variable (X : Over (Spec (CommRingCat.of ℂ))) [IsSmoothProjectiveCurve X.hom] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : Type} [TopologicalSpace G]
  [T2Space G] [CompactSpace G] [SimplyConnectedSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] {A : Type} [CommRing A]
  [HopfAlgebra ℂ A] [Algebra.FiniteType ℂ A]
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
  {H : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G)}
  (hB : H.IsLongRootNormalized (-(B.baseChange ℂ))) {ι : G →* WithConv (A →ₐ[ℂ] ℂ)}
  (hι : IsComplexification ι) {δ : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℝ] PointDerivation ℂ A}
  (hδ : IsDifferential 𝓘(ℝ, E) ι δ) (hspan : Submodule.span ℂ (Set.range δ) = ⊤)
  {b : LinearMap.BilinForm ℂ (PointDerivation ℂ A)} (hb : ∀ Z W, b (δ Z) (δ W) = -(B Z W : ℂ))

include hB hι hδ hspan hb

/-- The complexification has an irreducible representation for the normalised form; for some cover
of the curve by two charts any two bundles lie on a line, and the bundles have smooth charts. -/
theorem exists_isIrreducible_line :
    IsDomain A ∧ IsReductive ℂ A ∧ ∃ (V : BlockRepresentation ℂ A) (m : ℕ)
      (C : TwoChartCover X.hom) (J : Type) (x : J → Bun X ((Spec (.of A)).asOver (Spec (.of ℂ)))),
        V.IsIrreducible ∧ 0 < m ∧ (FDComod.ofMatrix V.c V.isComatrix).traceForm = m • b ∧
        (∀ T T' : TwoChartTorsor A C.toTwoChartCurve ℂ,
          ∃ F : TwoChartTorsor A C.toTwoChartCurve ℂ[X],
            Nonempty (TwoChartTorsor.Hom (aeval (0 : ℂ)) F T) ∧
              Nonempty (TwoChartTorsor.Hom (aeval (1 : ℂ)) F T')) ∧
        IsSmoothCover Bun.toBase x := by
  obtain ⟨h, _, I, N, D, hD⟩ := exists_cellDatum_of_isComplexification E hι
  have hA : IsReductive ℂ A := isReductive_of_isKilling
  obtain ⟨V, -, m, hm, -, hV, -, -, -, -, htr⟩ := exists_isIrreducible hι hδ hspan hb hB
  obtain ⟨C, ⟨d⟩⟩ := exists_disc X
  obtain ⟨-, J, x, hx, -⟩ := D.isCoveredByAffineSpaces hA hD d
  exact ⟨h, hA, V, m, C, J, x, hV, hm, htr, D.exists_family_line d hD, hx⟩

/-- **Sections over the semistable bundles** of a power of the basic line bundle are restrictions of
sections over all bundles. -/
theorem existsUnique_mem_sections {L : StackModule (Bun.toBase (C := X)
      (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))))}
    (hL : Bun.IsBasicLineBundle X b L) {𝓜 : Over (Spec (CommRingCat.of ℂ))}
    {q : ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := A)) ⋙ Bun.toBase ⟶
      (Functor.const _).obj 𝓜} (hq : IsModuliSpace ⟨𝓜, q⟩) [UniversallyClosed 𝓜.hom]
    [QuasiCompact 𝓜.hom] (k : ℕ)
    {σ : ∀ z, Γ(((L.tensorPow k).pullback (ObjectProperty.ι Bun.HasSemistableAdjoint)).obj z, ⊤)}
    (hσ : σ ∈ ((L.tensorPow k).pullback (ObjectProperty.ι Bun.HasSemistableAdjoint)).sections) :
    ∃! τ, τ ∈ (L.tensorPow k).sections ∧
      ∀ z, τ ((ObjectProperty.ι Bun.HasSemistableAdjoint).obj z) = σ z := by
  obtain ⟨_, hA, V, m, C, J, x, hV, hm, htr, hline, hx⟩ :=
    exists_isIrreducible_line X hB hι hδ hspan hb
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType ℂ A›
  obtain ⟨T, M, hM⟩ := exists_model_hasSemistableAdjoint A C hA
  exact existsUnique_extension_of_isDeterminantRoot hA hline hV M hM hx
    (Supplements.isDeterminantRoot_of_isBasicLineBundle hL) hm htr hq k hσ

/-- The form on the Lie algebra of the complexification is normalised by long roots. -/
theorem exists_isLongRootNormalized :
    ∃ T : LieSubalgebra ℂ (PointDerivation ℂ A), T.IsLongRootNormalized b := by
  obtain ⟨Δ, hΔ⟩ := exists_lieEquiv_pointDerivation hι hδ
  have hΔ' (Z) : Δ.symm (δ Z) = 1 ⊗ₜ Z := by rw [← hΔ, Δ.symm_apply_apply]
  refine ⟨_, isLongRootNormalized_comap Δ.symm (LinearMap.congr_fun₂ (f := b)
    (g := (-(B.baseChange ℂ)).compl₁₂ Δ.symm.toLinearMap Δ.symm.toLinearMap) ?_) hB⟩
  refine LinearMap.ext_on hspan ?_
  rintro _ ⟨Z, rfl⟩
  refine LinearMap.ext_on hspan ?_
  rintro _ ⟨W, rfl⟩
  simp [hb, hΔ', LinearMap.BilinForm.baseChange_tmul]

/-- **The basic line bundle** on the stack of bundles is an external product of ample generators,
and its powers have the products of the Verlinde numbers of the factors as dimensions of the spaces
of sections. -/
theorem exists_lineBundle {g : ℕ} {S : Type} [TopologicalSpace S] (hS : Surface.IsOfType S g 0 0)
    (hX : Nonempty (analyticPoints X ≃ₜ S)) {r : ℕ} {I : Fin r → ℕ}
    {C : ∀ j, QuantumGroup.CartanDatum (Fin (I j))}
    (hC : ∀ j, (C j).IsFiniteType ∧ (C j).IsIndecomposable)
    (hL : Nonempty ((ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) ≃ₗ⁅ℂ⁆
      ⨁ j, Matrix.ToLieAlgebra ℂ (C j).cartan)) :
    let R := Γ(Spec (CommRingCat.of ℂ), ⊤)
    ∃ (L : StackModule (Bun.toBase (C := X)
        (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))))) (h : ℕ → ℕ),
      Bun.IsBasicLineBundle X b L ∧ IsProductOfAmpleGenerators L ∧
      (r ≤ 1 → IsAmpleGenerator Bun.IsSemistable L) ∧
      ∀ k, Module.Finite R (L.tensorPow k).sections ∧
        Module.finrank R (L.tensorPow k).sections = h k ∧
        h k = ∏ j, Verlinde.number (C j) k g := by
  intro R
  obtain ⟨n, K, _, φ, hφ, hfac⟩ := exists_factorData hB hι hδ hb hC hL
  have hF (j) := exists_factorBundle (X := X) hS hX (hC j) (hφ j)
  choose A' _ _ _ κ η β hκ hβ hcov N hN hamp hdim using hF
  obtain ⟨p, s, hps, hps', hv, hdom, hbβ⟩ := hfac A' κ hκ η β hβ
  obtain ⟨P, _, ⟨hP⟩, hi, hi'⟩ := exists_isLimit_fan_section hps hps' hv
  have hroot : IsDeterminantRoot X b (externalProduct P N) :=
    Bun.isDeterminantRoot_externalProduct hP hi hi' hcov fun j ↦ by
      convert Supplements.isDeterminantRoot_of_isBasicLineBundle (hN j)
      exact LinearMap.ext₂ (hbβ j)
  have hprod : IsProductOfAmpleGenerators (externalProduct P N) := ⟨r, A', _, _, _, P, _, N, ⟨hP⟩,
    fun j ↦ ⟨(hdom j).1, (hdom j).2, hamp j⟩, ⟨Iso.refl _⟩⟩
  have hsec (k : ℕ) : Module.Finite R ((externalProduct P N).tensorPow k).sections ∧
      (Module.finrank R ((externalProduct P N).tensorPow k).sections : ℂ) =
        ∏ j, Verlinde.number (C j) k g := by
    obtain ⟨i⟩ := Bun.nonempty_tensorPow_externalProduct (p := P) (fun j ↦ (hamp j).1) k
    have := fun j ↦ (hdim j k).1
    obtain ⟨h₁, h₂⟩ := StackModule.finite_and_finrank_of_iso i
      (Bun.finrank_sections_externalProduct hP (fun j ↦ (hamp j).1.tensorPow k)
        fun j ↦ ⟨_, _, (hcov j).2.choose_spec.choose_spec.1⟩)
    refine ⟨h₁, ?_⟩
    rw [h₂, Nat.cast_prod]
    exact Finset.prod_congr rfl fun j _ ↦ (hdim j k).2
  obtain ⟨d, ρ, hρ, hinj, hu⟩ := LieGroup.exists_injective_unitary_representation E G
  refine ⟨externalProduct P N, fun k ↦ _, ⟨hprod, exists_isLongRootNormalized hB hι hδ hspan hb, d,
    Supplements.exists_unitarySubgroup (ρ := ρ.codRestrict _ hu) (hρ.subtype_mk _)
      (fun _ _ h ↦ hinj (congrArg Subtype.val h)) hι⟩, hprod, fun hr ↦ ?_,
    fun k ↦ ⟨(hsec k).1, rfl, (hsec k).2⟩⟩
  obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 hr
  · -- the group is trivial
    obtain ⟨_, hA, V, m, Cv, -, -, hV, hm, htr, hline, -⟩ :=
      exists_isIrreducible_line X hB hι hδ hspan hb
    have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType ℂ A›
    rw [Bun.isSemistable_eq_hasSemistableAdjoint hA]
    refine isAmpleGenerator_of_isDeterminantRoot hA hV hm htr hline hroot
      (fun L' hL' ↦ ⟨0, .inl ?_⟩) fun k h0 ↦ ?_
    · have (j : Fin 0) : IsMonHom (algHomEquivSpec (s j : A →ₐ[ℂ] A' j)) := j.elim0
      exact Bun.nonempty_iso_const_of_factors hP hi hi' hcov hL' fun j ↦ j.elim0
    · have h := (hsec k).2
      rw [h0, finrank_bot] at h
      simp at h
  · exact isAmpleGenerator_externalProduct hP (hamp 0)

end Goldman

end
