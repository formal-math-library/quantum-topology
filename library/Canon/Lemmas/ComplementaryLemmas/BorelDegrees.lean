import Canon.Lemmas.LanglandsSpectral.HK.BundleSectionsBaseChange
import Canon.Lemmas.MainEquivalence.Push.TypeDegree
import Canon.Lemmas.FurtherNotions.BorelBundle.InducedFamilies
import Canon.Lemmas.FurtherNotions.LineRiemannRoch
import Canon.Lemmas.FurtherNotions.Semistable.UnstableBundle
import Canon.MainEquivalence.BorelDegree

/-!
# Degrees of reductions to a Borel subgroup

On a curve there are bundles for a reductive group with a reduction to a Borel subgroup of any given
degrees. The degrees do not change when the bundle is restricted to a larger field.

## Main results

* `ComplementaryLemmas.exists_bundle_of_borelDegree`
* `ComplementaryLemmas.hasBorelDegree_restrict`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus MainEquivalence
  LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

namespace ComplementaryLemmas

section MapOver

universe u

variable {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G'] {φ : G' ⟶ G} {Y Y' : Over B}
  {f : Y' ⟶ Y}

/-- A map of torsors along a homomorphism has an inverse image. -/
theorem exists_mapAlong_of_mapOver {E : SchemeTorsor G Y} {E' : SchemeTorsor G Y'}
    (m : MapOver f E' E) {T : SchemeTorsor G' Y} {T' : SchemeTorsor G' Y'} (m' : MapOver f T' T)
    {j : T.tot ⟶ E.tot} (hj : j ≫ E.proj = T.proj)
    (hj' : T.act ≫ j = lift (fst _ _ ≫ j) (snd _ _ ≫ φ) ≫ E.act) :
    ∃ j' : T'.tot ⟶ E'.tot, j' ≫ E'.proj = T'.proj ∧
      T'.act ≫ j' = lift (fst _ _ ≫ j') (snd _ _ ≫ φ) ≫ E'.act := by
  let j' := m.isPullback.lift (m'.hom ≫ j) T'.proj (by rw [Category.assoc, hj, m'.isPullback.w])
  have h₁ : j' ≫ m.hom = m'.hom ≫ j := m.isPullback.lift_fst _ _ _
  have h₂ : j' ≫ E'.proj = T'.proj := m.isPullback.lift_snd _ _ _
  refine ⟨j', h₂, m.isPullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, h₁, Category.assoc, m.act_hom, reassoc_of% m'.act_hom, hj',
      comp_lift_assoc, comp_lift_assoc]
    simp [h₁]
  · rw [Category.assoc, h₂, Category.assoc, E'.act_proj, T'.act_proj, lift_fst_assoc,
      Category.assoc, h₂]

/-- The degree of the line of a character on the inverse image of a bundle. -/
theorem hasFibreDegree_character_of_mapOver {k Λ : Type u} [Field k] [AddCommGroup Λ]
    {X S S' : Over (Spec (CommRingCat.of k))} {s : S' ⟶ S}
    {F' : SchemeTorsor (SplitTorus.scheme k Λ) (X ⊗ S')}
    {F : SchemeTorsor (SplitTorus.scheme k Λ) (X ⊗ S)}
    (m : MapOver (X ◁ s) F' F) {χ : Λ} {d : ℤ}
    (h : HasFibreDegree (F.associatedBundle (FDComod.character k χ)) d) :
    HasFibreDegree (F'.associatedBundle (FDComod.character k χ)) d := fun K _ b t => by
  have := LanglandsSpectral.isIso_pullbackComparison m (FDComod.character k χ)
  exact (h.pullback s K b t).of_iso ((Scheme.Modules.pullback _).mapIso
    (asIso (LanglandsSpectral.pullbackComparison m (FDComod.character k χ))))

end MapOver

variable {k H Λ : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hH : IsReductive k H) {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))}

include hH in
/-- The degrees of a reduction to the Borel subgroup do not change under restriction to a larger
field. -/
theorem hasBorelDegree_restrict {K : Type} [Field K] [Algebra k K]
    {s : (algSpec (.of k)).obj (op (.of k K)) ⟶ (algSpec (.of k)).obj (op (.of k k))}
    {E' : SchemeTorsor P.ambientGroup (X ⊗ (algSpec (.of k)).obj (op (.of k K)))}
    {E : SchemeTorsor P.ambientGroup (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
    (m : MapOver (X ◁ s) E' E) {d : Λ →+ ℤ} (h : HasBorelDegree P ⟨.of k k, E⟩ d) :
    HasBorelDegree P ⟨.of k K, E'⟩ d := by
  obtain ⟨B, F, j, t, hj, ht, hF⟩ := h
  have ht' := (FurtherNotions.BorelBundle.inducesTorusTorsor_iff hH).1 ht
  obtain ⟨j', hj₁, hj₂⟩ := exists_mapAlong_of_mapOver m (.ofPullback B _)
    (hj.comp_proj.trans (Category.comp_id _)) hj.equivariant
  obtain ⟨t', ht₁, ht₂⟩ := exists_mapAlong_of_mapOver (.ofPullback F _) (.ofPullback B (X ◁ s))
    (ht'.1.trans (Category.comp_id _)) ht'.2
  exact ⟨_, _, j', t', ⟨hj₁.trans (Category.comp_id _).symm, hj₂⟩,
    (FurtherNotions.BorelBundle.inducesTorusTorsor_iff hH).2
      ⟨ht₁.trans (Category.comp_id _).symm, ht₂⟩,
    fun χ => hasFibreDegree_character_of_mapOver (.ofPullback _ _) (hF χ)⟩

variable (P X) [IsSmoothProjectiveCurve X.hom]

include hH in
/-- On a curve there are bundles with a reduction to a torus, and to a Borel subgroup, of any
degrees. -/
theorem exists_bundle_of_borelDegree (d : Λ →+ ℤ) :
    ∃ (F : SchemeTorsor P.torusGroup (X ⊗ (algSpec (.of k)).obj (op (.of k k))))
      (E : SchemeTorsor P.ambientGroup (X ⊗ (algSpec (.of k)).obj (op (.of k k))))
      (q : F.tot ⟶ E.tot), q ≫ E.proj = F.proj ∧
        F.act ≫ q = lift (fst _ _ ≫ q) (snd _ _ ≫ P.torusInclusion ≫ P.borelInclusion) ≫ E.act ∧
          (∀ χ : Λ, Scheme.Modules.IsLocallyFreeOfRank 1
            (F.associatedBundle (FDComod.character k χ)) ∧ (Scheme.Modules.det
              (F.associatedBundle (FDComod.character k χ)) 1).HasLineDegree (snd X _).left (d χ)) ∧
            HasBorelDegree P ⟨.of k k, E⟩ d := by
  let S := (algSpec (.of k)).obj (op (.of k k))
  let f : (X ⊗ S).left ⟶ Spec (.of k) := (snd X S).left
  have : IsSmoothProjectiveCurve f :=
    (inferInstance :
      IsSmoothProjectiveCurve (snd X ((Spec (.of k)).asOver (Spec (.of k)))).left)
  have := CurveBridge.isIntegral f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace (X ⊗ S).left := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨y, -, hy⟩ := isClosed_univ.exists_closed_singleton
    (Set.univ_nonempty (α := (X ⊗ S).left))
  obtain ⟨F, -, -, -, -, hF⟩ := SchemeTorsor.exists_reduction_degree f
    (𝟙 P.torusGroup) ⟨y, hy⟩ d
  let B := inducedAlong P.torusInclusion F
  have ht := FurtherNotions.BorelBundle.torusInclusion_torusProjection hH P
  obtain ⟨t, ⟨-, ht₁, ht₂⟩, -⟩ := FurtherNotions.BorelBundle.existsUnique_extension
    (π₁ := P.torusInclusion) (π₂ := FurtherNotions.BorelBundle.torusProjection P hH) (E := F) (F := F)
    (q := 𝟙 _) (𝟙 _) (by simp) (by simp [ht])
  exact ⟨F, inducedAlong P.borelInclusion B, toInducedAlong _ F ≫ toInducedAlong _ B,
    by rw [Category.assoc, toInducedAlong_proj, toInducedAlong_proj],
    SatakeTheory.Tori.act_toInducedAlong_toInducedAlong _ _ _, hF, B, F, toInducedAlong _ B, t,
    ⟨by simp, act_toInducedAlong _ _⟩,
    (FurtherNotions.BorelBundle.inducesTorusTorsor_iff hH).2 ⟨ht₁, ht₂⟩,
    fun χ => hasFibreDegree_of_hasLineDegree ((hF χ).2.of_iso
      (FurtherNotions.nonempty_det_one_iso _).some)⟩

end ComplementaryLemmas
