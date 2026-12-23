import Canon.AlgebraicGeometry.Variety.RationallyConnected
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineChart

/-!
# Rationally connected varieties are rationally chain connected

A family of rational curves over `B` is a rational map from the affine line over `B`. The affine
line over `B` is open and dense in the projective line over `B`, which is proper over `B` and whose
fibres are rational curves.

## Main results

* `ComplementaryLemmas.RationallyConnected.exists_affineLine_hom`: the affine line as a dense open part of
  any base change of the projective line.
* `ComplementaryLemmas.RationallyConnected.isRationallyChainConnected`: a rationally connected scheme is
  rationally chain connected.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComplementaryLemmas.RationallyConnected

variable {k : Type u} [Field k]

/-- The affine line over a field as an open part of the projective line. -/
noncomputable def affineLineHom (k : Type u) [Field k] :
    𝔸(ULift.{u} (Fin 1); Spec (.of k)) ⟶ (projectiveLine k).left :=
  (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).hom ≫
    Spec.map (CommRingCat.ofHom (MvPolynomial.renameEquiv k Equiv.ulift.symm :
      MvPolynomial (Fin 1) k ≃ₐ[k] _).toRingHom) ≫ projectiveLine.chart k 0

instance : IsOpenImmersion (affineLineHom k) := by
  have : IsIso (Spec.map (CommRingCat.ofHom (MvPolynomial.renameEquiv k Equiv.ulift.symm :
      MvPolynomial (Fin 1) k ≃ₐ[k] MvPolynomial (ULift.{u} (Fin 1)) k).toRingHom)) :=
    inferInstanceAs (IsIso (Spec.map (RingEquiv.toCommRingCatIso
      (MvPolynomial.renameEquiv k Equiv.ulift.symm :
      MvPolynomial (Fin 1) k ≃ₐ[k] MvPolynomial (ULift.{u} (Fin 1)) k).toRingEquiv).hom))
  unfold affineLineHom
  infer_instance

theorem affineLineHom_hom :
    affineLineHom k ≫ (projectiveLine k).hom = 𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ _ := by
  rw [affineLineHom, Category.assoc, Category.assoc, projectiveLine.chart_hom, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← Iso.eq_inv_comp, AffineSpace.SpecIso_inv_over]
  congr 2
  ext a
  simp

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The projective line over a field is irreducible. -/
instance : IrreducibleSpace (projectiveLine k).left := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
  have hbot : ¬HomogeneousIdeal.irrelevant 𝒜 ≤ ⊥ := fun h =>
    MvPolynomial.X_ne_zero (R := k) (0 : Fin 2) (Ideal.mem_bot.1
      (show MvPolynomial.X 0 ∈ (⊥ : HomogeneousIdeal 𝒜).toIdeal from
        h (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (MvPolynomial.isHomogeneous_X k 0))))
  let η : ProjectiveSpectrum 𝒜 := ⟨⊥, by simpa using Ideal.isPrime_bot, hbot⟩
  show IrreducibleSpace (ProjectiveSpectrum 𝒜)
  have h : closure {η} = Set.univ := Set.eq_univ_of_forall fun x =>
    (ProjectiveSpectrum.le_iff_mem_closure _ _ _).1
      (show η.asHomogeneousIdeal ≤ x.asHomogeneousIdeal from bot_le)
  rw [irreducibleSpace_def, Set.top_eq_univ, ← h]
  exact isIrreducible_singleton.closure

instance : Nonempty 𝔸(ULift.{u} (Fin 1); Spec (.of k)) := by
  obtain ⟨x, -⟩ := (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)).surjective
    (⊥ : PrimeSpectrum k)
  exact ⟨x⟩

/-- The affine line is dense in the projective line. -/
instance : IsDominant (affineLineHom k) :=
  ⟨(affineLineHom k).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩

/-- Every base change of the projective line over a field contains the affine line as a dense open
part. -/
theorem exists_affineLine_hom {C T : Scheme.{u}} {q : C ⟶ (projectiveLine k).left} {t : C ⟶ T}
    {h : T ⟶ Spec (.of k)} (H : IsPullback q t (projectiveLine k).hom h) :
    ∃ j : 𝔸(ULift.{u} (Fin 1); T) ⟶ C, IsOpenImmersion j ∧ IsDominant j ∧
      j ≫ t = 𝔸(ULift.{u} (Fin 1); T) ↘ T := by
  have hw : (AffineSpace.map (ULift.{u} (Fin 1)) h ≫ affineLineHom k) ≫ (projectiveLine k).hom =
      𝔸(ULift.{u} (Fin 1); T) ↘ T ≫ h := by
    rw [Category.assoc, affineLineHom_hom, AffineSpace.map_over]
  have hj : IsPullback (AffineSpace.map (ULift.{u} (Fin 1)) h)
      (H.lift (AffineSpace.map (ULift.{u} (Fin 1)) h ≫ affineLineHom k)
        (𝔸(ULift.{u} (Fin 1); T) ↘ T) hw) (affineLineHom k) q := by
    refine IsPullback.of_bot ?_ (H.lift_fst _ _ _).symm H
    rw [affineLineHom_hom, H.lift_snd]
    exact AffineSpace.isPullback_map h
  have hq : IsOpenMap q := by
    have : UniversallyOpen q := MorphismProperty.of_isPullback H.flip inferInstance
    exact q.isOpenMap
  have : IsDominant (pullback.snd (affineLineHom k) q) := ⟨by
    rw [DenseRange, Scheme.Pullback.range_snd]
    exact (affineLineHom k).denseRange.preimage hq⟩
  exact ⟨_, MorphismProperty.of_isPullback hj inferInstance,
    hj.isoPullback_hom_snd ▸ inferInstance, H.lift_snd _ _ _⟩

/-- The projective line over a field is geometrically irreducible. -/
instance : GeometricallyIrreducible (projectiveLine k).hom := ⟨fun K _ h C _ _ H ↦ by
  obtain ⟨j, -, hj, -⟩ := exists_affineLine_hom H
  have : IrreducibleSpace (Spec (.of K)) := inferInstanceAs (IrreducibleSpace (PrimeSpectrum K))
  rw [irreducibleSpace_def, Set.top_eq_univ, ← j.denseRange.closure_range,
    isIrreducible_iff_closure, ← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _ j.continuous.continuousOn⟩

/-- If the affine line maps to `F` with dense image, any two points of `F` are joined by a rational
curve. -/
theorem isJoinedByRationalCurve_of_isDominant {F : Scheme.{u}} (t : F ⟶ Spec (.of k))
    (i : 𝔸(ULift.{u} (Fin 1); Spec (.of k)) ⟶ F) [IsDominant i]
    (hi : i ≫ t = 𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)) (c c' : F) :
    IsJoinedByRationalCurve t c c' := by
  let : F.Over (Spec (.of k)) := ⟨t⟩
  have : i.IsOver (Spec (.of k)) := ⟨hi⟩
  have h : closure (Set.range i.toPartialMap.hom) = Set.univ :=
    i.toPartialMap.hom.denseRange.closure_range
  exact ⟨⟨i.toRationalMap, inferInstance⟩, i.toPartialMap, rfl, h ▸ trivial, h ▸ trivial⟩

/-- If `U ×_B U → X ×_S X` factors through `V ×_B V` and is dominant, then so is the map from
`V ×_B V`. -/
theorem isDominant_of_pair {U V B X S : Scheme.{u}} {a : U ⟶ B} {b : V ⟶ B} (e : U ⟶ V)
    (he : a = e ≫ b) {f : X ⟶ S} {ψ : V ⟶ X} {Φ : pullback a a ⟶ pullback f f} (hΦ : IsDominant Φ)
    {Ψ : pullback b b ⟶ pullback f f} (h₁ : Φ ≫ pullback.fst f f = pullback.fst a a ≫ e ≫ ψ)
    (h₂ : Φ ≫ pullback.snd f f = pullback.snd a a ≫ e ≫ ψ)
    (h₃ : Ψ ≫ pullback.fst f f = pullback.fst b b ≫ ψ)
    (h₄ : Ψ ≫ pullback.snd f f = pullback.snd b b ≫ ψ) : IsDominant Ψ := by
  have h : pullback.lift (pullback.fst a a ≫ e) (pullback.snd a a ≫ e)
      (by rw [Category.assoc, Category.assoc, ← he, pullback.condition]) ≫ Ψ = Φ := by
    apply pullback.hom_ext
    · rw [Category.assoc, h₃, pullback.lift_fst_assoc, Category.assoc, h₁]
    · rw [Category.assoc, h₄, pullback.lift_snd_assoc, Category.assoc, h₂]
  rw [← h] at hΦ
  exact @IsDominant.of_comp _ _ _ _ Ψ hΦ

/-- A rationally connected scheme is rationally chain connected: a family of rational curves over
`B` is a rational map from the projective line over `B`. -/
theorem isRationallyChainConnected {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    (hf : IsRationallyConnected f) : IsRationallyChainConnected f := by
  obtain ⟨hX, B, g, hg, hg', -, ψ, hψ, -, hdom⟩ := hf
  obtain ⟨C, q, π, HB⟩ : ∃ (C : Scheme.{u}) (q : C ⟶ _) (π : C ⟶ B),
      IsPullback q π (projectiveLine k).hom g := ⟨_, _, _, IsPullback.of_hasPullback _ g⟩
  obtain ⟨j, hj, hj', hjB⟩ := exists_affineLine_hom HB
  have hπ : IsProper π := MorphismProperty.of_isPullback HB inferInstance
  have hπ' : GeometricallyIrreducible π := MorphismProperty.of_isPullback HB inferInstance
  have hdense : Dense (j ''ᵁ ψ.domain : Set C) := by
    simpa using j.denseRange.dense_image j.continuous ψ.dense_domain
  have hι : (j.isoImage ψ.domain).inv ≫ ψ.domain.ι ≫ 𝔸(ULift.{u} (Fin 1); B) ↘ B =
      (j ''ᵁ ψ.domain).ι ≫ π := by
    rw [← hjB, j.isoImage_inv_ι_assoc]
  refine ⟨hX, B, C, g, π, hg, hg', hπ, fun b _ ↦ ⟨inferInstance, fun c ↦ ?_⟩,
    ⟨j ''ᵁ ψ.domain, hdense, (j.isoImage ψ.domain).inv ≫ ψ.hom⟩, ?_, fun b _ ↦ ?_, ?_⟩
  · obtain ⟨i, hi, hi', hib⟩ := exists_affineLine_hom
      ((IsPullback.of_hasPullback π (B.fromSpecResidueField b)).flip.paste_vert HB.flip).flip
    exact isJoinedByRationalCurve_of_isDominant (k := B.residueField b) _ i hib c c
  · dsimp only
    rw [Category.assoc, hψ, ← hι]
    simp only [Category.assoc]
  · dsimp only
    have h : IsPreirreducible (π ⁻¹' {b}) := by
      rw [← π.range_fiberι, ← Set.image_univ]
      exact (PreirreducibleSpace.isPreirreducible_univ).image _ (π.fiberι b).continuous.continuousOn
    have : PreirreducibleSpace (((j ''ᵁ ψ.domain).ι ≫ π) ⁻¹' {b}) :=
      Subtype.preirreducibleSpace (h.preimage (j ''ᵁ ψ.domain).ι.isOpenEmbedding)
    have := (((j ''ᵁ ψ.domain).ι ≫ π).fiberHomeo b).symm.surjective.preirreducibleSpace
      (Homeomorph.continuous _)
    infer_instance
  · refine isDominant_of_pair (ψ := (j.isoImage ψ.domain).inv ≫ ψ.hom) (j.isoImage ψ.domain).hom
      (by rw [← hι, Iso.hom_inv_id_assoc]) hdom ?_ ?_ (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _)
    · rw [Iso.hom_inv_id_assoc]
      exact pullback.lift_fst _ _ _
    · rw [Iso.hom_inv_id_assoc]
      exact pullback.lift_snd _ _ _

end ComplementaryLemmas.RationallyConnected
