import Canon.Lemmas.EtaleDuality.Basic
import Canon.Lemmas.StatementNotions.EtaleCohomology.EtaleLift

/-!
# The étale site of a closed subscheme

Let `i : Z ⟶ X` be a closed immersion. Every étale scheme over `Z` is covered by base changes of
étale schemes over `X`, and the same is true for morphisms. So the direct image of étale sheaves
along `i` is fully faithful.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas
open StatementNotions.EtaleCohomology Polynomial TensorProduct

set_option backward.isDefEq.respectTransparency.types false

namespace EtaleDuality

/-- Every étale algebra over a quotient ring is covered, near each prime ideal, by the quotient of
an étale algebra over the whole ring. -/
theorem exists_etale_quotient {A : Type u} [CommRing A] (I : Ideal A) (S : Type u)
    [CommRing S] [Algebra (A ⧸ I) S] [Algebra.Etale (A ⧸ I) S] (Q : PrimeSpectrum S) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra.Etale A B)
      (ψ : S →ₐ[A ⧸ I] (A ⧸ I) ⊗[A] B), Q ∈ Set.range (PrimeSpectrum.comap ψ.toRingHom) := by
  obtain ⟨r, hr, hst⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A ⧸ I) Q.asIdeal
  obtain ⟨P⟩ := hst.nonempty_standardEtalePresentation
  obtain ⟨P', n, hf, hg⟩ := exists_standardEtalePair_lift I P.P
  have hasMap_iff {T : Type u} [CommRing T] [Algebra A T] [Algebra (A ⧸ I) T]
      [IsScalarTower A (A ⧸ I) T] (x : T) : P'.HasMap x ↔ P.P.HasMap x := by
    have h (p : A[X]) : aeval x (p.map (Ideal.Quotient.mk I)) = aeval x p :=
      aeval_map_algebraMap (A ⧸ I) x p
    rw [StandardEtalePair.HasMap, StandardEtalePair.HasMap, ← hf, h, ← h P'.g, hg, map_pow,
      isUnit_pow_succ_iff]
  let : Algebra A (Localization.Away r) :=
    ((algebraMap (A ⧸ I) (Localization.Away r)).comp (algebraMap A (A ⧸ I))).toAlgebra
  have : IsScalarTower A (A ⧸ I) (Localization.Away r) := .of_algebraMap_eq' rfl
  let B := P'.Ring
  have hP : P'.HasMap P.x := (hasMap_iff _).2 P.hasMap
  have hx : P.P.HasMap (1 ⊗ₜ P'.X : (A ⧸ I) ⊗[A] B) :=
    (hasMap_iff _).1 (P'.hasMap_X.map (Algebra.TensorProduct.includeRight (A := A ⧸ I)))
  let χ : Localization.Away r →ₐ[A ⧸ I] (A ⧸ I) ⊗[A] B :=
    (P.P.lift _ hx).comp P.equivRing.toAlgHom
  let φ : (A ⧸ I) ⊗[A] B →ₐ[A ⧸ I] Localization.Away r :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) (P'.lift P.x hP) fun _ _ ↦ .all _ _
  have h : φ.comp χ = AlgHom.id _ _ := P.hom_ext <| by
    have h₁ : χ P.x = 1 ⊗ₜ P'.X := by simp [χ]
    have h₂ : φ (1 ⊗ₜ P'.X) = 1 * P'.lift P.x hP P'.X := by
      rw [← map_one (Algebra.ofId (A ⧸ I) (Localization.Away r))]
      exact Algebra.TensorProduct.lift_tmul _ _ _ _ _
    exact (congrArg φ h₁).trans (h₂.trans ((one_mul _).trans (P'.lift_X P.x hP)))
  obtain ⟨Q', rfl⟩ : Q ∈ Set.range (PrimeSpectrum.comap (algebraMap S (Localization.Away r))) := by
    rwa [PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]
  refine ⟨B, inferInstance, inferInstance, inferInstance,
    χ.comp (IsScalarTower.toAlgHom (A ⧸ I) S (Localization.Away r)), Q'.comap φ.toRingHom, ?_⟩
  ext s
  exact congr($h (algebraMap S _ s) ∈ Q'.asIdeal).to_iff

/-- Over a closed subscheme `Q` of an affine scheme, an affine étale scheme is covered, near every
point, by the restriction of an étale scheme over the whole affine scheme. -/
theorem exists_lift_of_affine {A T : CommRingCat.{u}} {Q : Scheme.{u}} (q : Q ⟶ Spec A)
    [IsClosedImmersion q] (h : Spec T ⟶ Q) [AlgebraicGeometry.Etale h] (t : Spec T) :
    ∃ (C : CommRingCat.{u}) (f : Spec C ⟶ Spec A) (b : pullback q f ⟶ Spec T),
      AlgebraicGeometry.Etale f ∧ t ∈ Set.range b ∧ b ≫ h = pullback.fst q f := by
  obtain ⟨I, e, rfl⟩ := IsClosedImmersion.Spec_iff.1 ‹IsClosedImmersion q›
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (h ≫ e.hom)
  let : Algebra (A ⧸ I) T := ψ.hom.toAlgebra
  have : AlgebraicGeometry.Etale (Spec.map ψ) := hψ ▸ inferInstance
  have : Algebra.Etale (A ⧸ I) T :=
    (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)).1 this
  obtain ⟨C, _, _, _, φ, t', ht'⟩ := exists_etale_quotient I T t
  let c : Spec (.of (A ⧸ I)) ⟶ Spec A := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let f : Spec (.of C) ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A C))
  let m : pullback (e.hom ≫ c) f ⟶ pullback c f :=
    pullback.map _ _ _ _ e.hom (𝟙 _) (𝟙 _) (by simp) (by simp)
  let p : pullback c f ≅ Spec (.of ((A ⧸ I) ⊗[A] C)) := pullbackSpecIso A (A ⧸ I) C
  let φ' : Spec (.of ((A ⧸ I) ⊗[A] C)) ⟶ Spec T := Spec.map (CommRingCat.ofHom φ.toRingHom)
  refine ⟨.of C, f, m ≫ p.hom ≫ φ', HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 ‹_›),
    ⟨(p.inv ≫ inv m) t', ?_⟩, ?_⟩
  · have h : (p.inv ≫ inv m) ≫ m ≫ p.hom ≫ φ' = φ' := by simp
    exact congr($h t').trans ht'
  · rw [← cancel_mono e.hom, Category.assoc, Category.assoc, Category.assoc, ← hψ]
    have : φ' ≫ Spec.map ψ =
        Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ I) ((A ⧸ I) ⊗[A] C))) := by
      rw [← Spec.map_comp]
      congr 1
      ext x
      exact φ.commutes x
    rw [this]
    refine (congrArg (m ≫ ·) (pullbackSpecIso_hom_fst' A (A ⧸ I) C)).trans ?_
    exact pullback.lift_fst _ _ _

/-- Let `W` be étale over a closed subscheme `Q` of `V`. Every point of `W` lies in the image of the
restriction of an étale scheme over `V`. -/
theorem exists_lift {Q V W : Scheme.{u}} (c : Q ⟶ V) [IsClosedImmersion c] (g : W ⟶ Q)
    [AlgebraicGeometry.Etale g] (w : W) : ∃ (C : CommRingCat.{u}) (f : Spec C ⟶ V),
      AlgebraicGeometry.Etale f ∧ ∀ {P : Scheme.{u}} {p : P ⟶ Q} {q : P ⟶ Spec C},
        IsPullback p q c f → ∃ b : P ⟶ W, b ≫ g = p ∧ w ∈ Set.range b := by
  obtain ⟨A, j, _, ⟨x, hx⟩, -⟩ :=
    exists_affine_mem_range_and_range_subset (TopologicalSpace.Opens.mem_top (c (g w)))
  obtain ⟨y, hy, -⟩ := Pullback.exists_preimage_pullback (f := c) (g := j) (g w) x hx.symm
  obtain ⟨z, hz, -⟩ := Pullback.exists_preimage_pullback (f := g) (g := pullback.fst c j)
    w y hy.symm
  let k₁ := pullback.fst g (pullback.fst c j)
  obtain ⟨T, k, _, ⟨t, rfl⟩, hk⟩ := exists_affine_mem_range_and_range_subset
    (x := w) (U := k₁.opensRange) ⟨z, hz⟩
  let h := IsOpenImmersion.lift k₁ k hk ≫ pullback.snd g (pullback.fst c j)
  have hh : h ≫ pullback.fst c j = k ≫ g := by
    rw [Category.assoc, ← pullback.condition]
    exact IsOpenImmersion.lift_fac_assoc k₁ k hk g
  obtain ⟨C, f, b, _, ⟨t', ht'⟩, hb⟩ := exists_lift_of_affine (pullback.snd c j) h t
  refine ⟨C, f ≫ j, inferInstance, fun {P p q} hP ↦ ?_⟩
  let l := pullback.lift p (q ≫ f) (by rw [hP.w, Category.assoc])
  have hl : IsPullback l q (pullback.snd c j) f :=
    .of_right (by rwa [pullback.lift_fst]) (pullback.lift_snd _ _ _) (.of_hasPullback c j)
  refine ⟨hl.isoPullback.hom ≫ b ≫ k, ?_, hl.isoPullback.inv t', ?_⟩
  · rw [Category.assoc, Category.assoc, ← hh, reassoc_of% hb, hl.isoPullback_hom_fst_assoc,
      pullback.lift_fst]
  · have h : hl.isoPullback.inv ≫ hl.isoPullback.hom ≫ b ≫ k = b ≫ k := by simp
    exact congr($h t').trans congr(k $ht')

set_option backward.isDefEq.respectTransparency false in
/-- The base change of a morphism of étale schemes forms a Cartesian square with the projections. -/
theorem isPullback_etaleBaseChange {X Y : Scheme.{u}} (q : Y ⟶ X) {U V : X.Etale} (f : U ⟶ V) :
    IsPullback (q.etaleBaseChange.map f).left (pullback.fst U.hom q) (pullback.fst V.hom q)
      f.left := by
  refine (IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback V.hom q)).flip
  · have h₁ : (q.etaleBaseChange.map f).left ≫ pullback.snd V.hom q = pullback.snd U.hom q :=
      pullback.lift_snd _ _ _
    have h₂ : f.left ≫ V.hom = U.hom := MorphismProperty.Over.w f
    rw [h₁, h₂]
    exact IsPullback.of_hasPullback U.hom q
  · exact (pullback.lift_fst _ _ _).symm

section

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- Étale schemes over the base change of `V` to a closed subscheme are covered by base changes of
étale schemes over `V`. -/
theorem mem_smallEtaleTopology_of_forall_lift {V : X.Etale} {W : Z.Etale}
    (g : W ⟶ i.etaleBaseChange.obj V) (R : Sieve W)
    (hR : ∀ (V' : X.Etale) (f : V' ⟶ V) (b : i.etaleBaseChange.obj V' ⟶ W),
      b ≫ g = i.etaleBaseChange.map f → R b) : R ∈ Z.smallEtaleTopology W := by
  refine (mem_smallEtaleTopology_iff R).2 fun w ↦ ?_
  let c : (i.etaleBaseChange.obj V).left ⟶ V.left := pullback.fst V.hom i
  have : IsClosedImmersion c := inferInstanceAs (IsClosedImmersion (pullback.fst V.hom i))
  obtain ⟨C, f, _, h⟩ := exists_lift c g.left w
  let V' : X.Etale := Etale.mk (f ≫ V.hom)
  let f' : V' ⟶ V := MorphismProperty.Over.homMk f rfl
  obtain ⟨b, hb, hw⟩ := h (isPullback_etaleBaseChange i f')
  let b' : i.etaleBaseChange.obj V' ⟶ W := MorphismProperty.Over.homMk b <| by
    rw [← MorphismProperty.Over.w g, reassoc_of% hb]
    exact MorphismProperty.Over.w (i.etaleBaseChange.map f')
  exact ⟨_, b', hR V' f' b' (MorphismProperty.Over.Hom.ext hb), hw⟩

/-- Étale schemes over a closed subscheme are covered by base changes. -/
instance isCoverDense_etaleBaseChange : i.etaleBaseChange.IsCoverDense Z.smallEtaleTopology where
  is_cover W := by
    let g : W ⟶ i.etaleBaseChange.obj (Etale.mk (𝟙 X)) :=
      MorphismProperty.Over.homMk (pullback.lift (W.hom ≫ i) W.hom (Category.comp_id _))
        (pullback.lift_snd _ _ _)
    exact mem_smallEtaleTopology_of_forall_lift i g _ fun V' _ b _ ↦ Presieve.in_coverByImage _ b

/-- Base change to a closed subscheme is locally full. -/
instance isLocallyFull_etaleBaseChange : i.etaleBaseChange.IsLocallyFull Z.smallEtaleTopology where
  functorPushforward_imageSieve_mem {U V} f := by
    have : PreservesFiniteLimits i.etaleBaseChange :=
      inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.pullback _ ⊤ i))
    let e := PreservesLimitPair.iso i.etaleBaseChange U V
    let g := prod.lift (𝟙 _) f ≫ e.inv
    have hg₁ : g ≫ i.etaleBaseChange.map prod.fst = 𝟙 _ := by
      rw [Category.assoc, PreservesLimitPair.iso_inv_fst]
      exact prod.lift_fst _ _
    have hg₂ : g ≫ i.etaleBaseChange.map prod.snd = f := by
      rw [Category.assoc, PreservesLimitPair.iso_inv_snd]
      exact prod.lift_snd _ _
    refine mem_smallEtaleTopology_of_forall_lift i g _ fun V' a b h ↦ ?_
    have hb : b = i.etaleBaseChange.map (a ≫ prod.fst) := by
      rw [Functor.map_comp, ← h, Category.assoc, hg₁, Category.comp_id]
    refine ⟨V', a ≫ prod.fst, 𝟙 _, ⟨a ≫ prod.snd, ?_⟩, by rw [Category.id_comp, hb]⟩
    rw [← hb, Functor.map_comp, ← h, Category.assoc, hg₂]

variable {κ : Type u} [CommRing κ]

/-- The direct image from a closed subscheme is full. -/
instance full_push_of_isClosedImmersion : (EtaleSheaf.push κ i).Full := inferInstance

/-- The direct image from a closed subscheme is faithful. -/
instance faithful_push_of_isClosedImmersion : (EtaleSheaf.push κ i).Faithful := inferInstance

end

end EtaleDuality
