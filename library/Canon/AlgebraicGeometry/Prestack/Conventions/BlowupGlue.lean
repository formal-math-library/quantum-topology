import Canon.AlgebraicGeometry.Prestack.Conventions.BlowupCocycle
import Mathlib.AlgebraicGeometry.Gluing

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

open Ideal

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- The restriction `Proj ⨁ₙ (I·A_g)ⁿ → Proj ⨁ₙ Iⁿ` of the blow-up to `D(g)` is an open
immersion: it is the base change of the open immersion `Spec A_g → Spec A`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394 (the blow-up `Bl_V(Z)`; its gluing is not printed).
Catalogue: rt-def-affine-blow-up. -/
theorem isOpenImmersion_reesBlowupAwayMap (g : A) : IsOpenImmersion (reesBlowupAwayMap I g) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_reesBlowupAwayMap I g).flip inferInstance

/-- The image of the chart `Proj ⨁ₙ (I·A_g)ⁿ` in `Bl_{V(I)}(Spec A)` is the preimage of the basic
open `D(g)` under the blow-down.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem range_reesBlowupAwayMap (g : A) :
    Set.range (reesBlowupAwayMap I g) =
      reesBlowup I ⁻¹' (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum A)) := by
  have h := isPullback_reesBlowupAwayMap I g
  have hS : Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g)))) =
      (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum A)) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away g) g
  rw [← hS, ← Scheme.Pullback.range_fst]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨h.isoPullback.hom y, by rw [← Scheme.Hom.comp_apply, h.isoPullback_hom_fst]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨h.isoPullback.inv z, by rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_fst]⟩

/-- **The open cover of the blow-up by the blow-ups over basic opens.** For `g : ι → A` with
`Ideal.span (Set.range g) = ⊤` (the `D(gᵢ)` cover `Spec A`), the charts
`reesBlowupAwayMap I (g i) : Proj ⨁ₙ (I·A_{gᵢ})ⁿ → Proj ⨁ₙ Iⁿ` form an open cover of
`Bl_{V(I)}(Spec A)`: chart `i` is the blow-up of `Spec A_{gᵢ}` along `V(I·A_{gᵢ})`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394 (the blow-up `Bl_V(Z)`; its gluing is not printed).
Catalogue: rt-def-affine-blow-up. -/
noncomputable def reesBlowupOpenCover {ι : Type u} (g : ι → A)
    (hg : Ideal.span (Set.range g) = ⊤) : Scheme.OpenCover.{u} (Proj I.reesGrading) :=
  Scheme.Cover.mkOfCovers ι
    (fun i => Proj (I.map (algebraMap A (Localization.Away (g i)))).reesGrading)
    (fun i => reesBlowupAwayMap I (g i))
    (fun x => by
      have : ∃ i, g i ∉ (reesBlowup I x).asIdeal := by
        by_contra! hx
        apply (reesBlowup I x).2.ne_top
        rwa [← top_le_iff, ← hg, Ideal.span_le, Set.range_subset_iff]
      obtain ⟨i, hi⟩ := this
      have hx : x ∈ Set.range (reesBlowupAwayMap I (g i)) := by
        rw [range_reesBlowupAwayMap]
        exact hi
      obtain ⟨y, hy⟩ := hx
      exact ⟨i, y, hy⟩)
    (fun i => isOpenImmersion_reesBlowupAwayMap I (g i))

/-- **The gluing datum of the blow-up over a cover of `Spec A` by basic opens.** The
`Scheme.GlueData` of the open cover `reesBlowupOpenCover I g hg`: the pieces are the blow-ups
`Proj ⨁ₙ (I·A_{gᵢ})ⁿ`, the overlaps their intersections in `Bl_{V(I)}(Spec A)` (the twofold
blow-ups, `isPullback_reesBlowupTransition`), the transitions the exchange of the factors
(`reesBlowupTransition` on the twofold blow-ups, `reesBlowupOverlapIso_hom_t`).

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394 (the blow-up `Bl_V(Z)`; its gluing is not printed).
Catalogue: rt-def-affine-blow-up. -/
noncomputable def reesBlowupGlueData {ι : Type u} (g : ι → A)
    (hg : Ideal.span (Set.range g) = ⊤) : Scheme.GlueData.{u} :=
  (reesBlowupOpenCover I g hg).gluedCover

/-- **The glued scheme is the blow-up.** Gluing the blow-ups over the `D(gᵢ)` gives
`Bl_{V(I)}(Spec A) = Proj ⨁ₙ Iⁿ`, whatever the cover, by the map that is the chart
`reesBlowupAwayMap I (g i)` on piece `i` (`ι_reesBlowupGluedIso_hom`).

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394 (the blow-up `Bl_V(Z)`; its gluing is not printed).
Catalogue: rt-def-affine-blow-up. -/
noncomputable def reesBlowupGluedIso {ι : Type u} (g : ι → A)
    (hg : Ideal.span (Set.range g) = ⊤) : (reesBlowupGlueData I g hg).glued ≅ Proj I.reesGrading :=
  haveI : ∀ {X : Scheme.{u}} (𝒰 : Scheme.OpenCover.{u} X), IsIso 𝒰.fromGlued :=
    fun _ => inferInstance
  @asIso _ _ _ _ (reesBlowupOpenCover I g hg).fromGlued (this (reesBlowupOpenCover I g hg))

/-- Piece `i` of the glued scheme, followed by the isomorphism with the blow-up, is the chart
`reesBlowupAwayMap I (g i)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
@[reassoc]
theorem ι_reesBlowupGluedIso_hom {ι : Type u} (g : ι → A) (hg : Ideal.span (Set.range g) = ⊤)
    (i : ι) :
    (reesBlowupGlueData I g hg).ι i ≫ (reesBlowupGluedIso I g hg).hom =
      reesBlowupAwayMap I (g i) :=
  (reesBlowupOpenCover I g hg).ι_fromGlued i

/-- The glued scheme lies over `Spec A` as the blow-up does: piece `i`, mapped to `Spec A` through
the isomorphism and the blow-down, is the blow-down of `Proj ⨁ₙ (I·A_{gᵢ})ⁿ` to `Spec A_{gᵢ}`
followed by `Spec A_{gᵢ} → Spec A`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem ι_reesBlowupGluedIso_hom_reesBlowup {ι : Type u} (g : ι → A)
    (hg : Ideal.span (Set.range g) = ⊤) (i : ι) :
    (reesBlowupGlueData I g hg).ι i ≫ (reesBlowupGluedIso I g hg).hom ≫ reesBlowup I =
      reesBlowup _ ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (g i)))) := by
  rw [ι_reesBlowupGluedIso_hom_assoc]
  exact (isPullback_reesBlowupAwayMap I (g i)).w

section Overlap

variable (a b : A)

/-- The transitions `reesBlowupTransition I a b` and `reesBlowupTransition I b a` are inverse:
both commute with the open immersions into `Bl_{V(I)}(Spec A)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
@[reassoc]
theorem reesBlowupTransition_hom_hom :
    (reesBlowupTransition I a b).hom ≫ (reesBlowupTransition I b a).hom = 𝟙 _ := by
  have := isOpenImmersion_reesBlowupAwayMap I a
  have := isOpenImmersion_reesBlowupAwayMap (I.map (algebraMap A (Localization.Away a)))
    (algebraMap A (Localization.Away a) b)
  refine (cancel_mono (reesBlowupAwayMap (I.map (algebraMap A (Localization.Away a)))
    (algebraMap A (Localization.Away a) b) ≫ reesBlowupAwayMap I a)).1 ?_
  rw [Category.assoc, reesBlowupTransition_hom_comp, reesBlowupTransition_hom_comp,
    Category.id_comp]

/-- **The overlap of two charts is the twofold blow-up.** In `Bl_{V(I)}(Spec A)` the charts over
`D(a)` and `D(b)` meet in the blow-up `Proj ⨁ₙ (I·(A_a)_b)ⁿ` of `Spec (A_a)_b`: the square with
its restriction map to the chart over `D(a)`, and `reesBlowupTransition I a b` followed by the
restriction map to the chart over `D(b)`, is a pullback of the two charts.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394 (the blow-up `Bl_V(Z)`; its gluing is not printed).
Catalogue: rt-def-affine-blow-up. -/
theorem isPullback_reesBlowupTransition :
    IsPullback
      (reesBlowupAwayMap (I.map (algebraMap A (Localization.Away a)))
        (algebraMap A (Localization.Away a) b))
      ((reesBlowupTransition I a b).hom ≫
        reesBlowupAwayMap (I.map (algebraMap A (Localization.Away b)))
          (algebraMap A (Localization.Away b) a))
      (reesBlowupAwayMap I a) (reesBlowupAwayMap I b) := by
  have := isOpenImmersion_reesBlowupAwayMap I a
  have := isOpenImmersion_reesBlowupAwayMap (I.map (algebraMap A (Localization.Away b)))
    (algebraMap A (Localization.Away b) a)
  refine IsOpenImmersion.isPullback _ _ _ _ ?_ ?_
  · rw [Category.assoc, reesBlowupTransition_hom_comp]
  · apply TopologicalSpace.Opens.ext
    ext x
    change reesBlowupAwayMap I b x ∈ Set.range (reesBlowupAwayMap I a) ↔
      x ∈ Set.range ((reesBlowupTransition I a b).hom ≫
        reesBlowupAwayMap (I.map (algebraMap A (Localization.Away b)))
          (algebraMap A (Localization.Away b) a))
    have hw : reesBlowup I (reesBlowupAwayMap I b x) =
        Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away b)))
          (reesBlowup (I.map (algebraMap A (Localization.Away b))) x) := by
      rw [← Scheme.Hom.comp_apply, (isPullback_reesBlowupAwayMap I b).w, Scheme.Hom.comp_apply]
    have hR : Set.range ((reesBlowupTransition I a b).hom ≫
        reesBlowupAwayMap (I.map (algebraMap A (Localization.Away b)))
          (algebraMap A (Localization.Away b) a)) =
        Set.range (reesBlowupAwayMap (I.map (algebraMap A (Localization.Away b)))
          (algebraMap A (Localization.Away b) a)) := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
      · rintro ⟨z, rfl⟩
        exact ⟨(reesBlowupTransition I a b).inv z, by
          rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]⟩
    rw [range_reesBlowupAwayMap, hR, range_reesBlowupAwayMap]
    exact (congrArg (· ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A))) hw).to_iff

/-- The identification of the twofold blow-up `Proj ⨁ₙ (I·(A_a)_b)ⁿ` with the overlap
`pullback` of the charts over `D(a)` and `D(b)` (`isPullback_reesBlowupTransition`).

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
noncomputable def reesBlowupOverlapIso :
    Proj ((I.map (algebraMap A (Localization.Away a))).map (algebraMap (Localization.Away a)
      (Localization.Away (algebraMap A (Localization.Away a) b)))).reesGrading ≅
      pullback (reesBlowupAwayMap I a) (reesBlowupAwayMap I b) :=
  (isPullback_reesBlowupTransition I a b).isoPullback

/-- **The exchange of the factors of the overlap is `reesBlowupTransition`.** Read through the
identifications of the overlaps with the twofold blow-ups, the exchange of the factors of the
overlap is `reesBlowupTransition I a b`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394 (the blow-up `Bl_V(Z)`; its gluing is not printed).
Catalogue: rt-def-affine-blow-up. -/
theorem reesBlowupOverlapIso_hom_pullbackSymmetry :
    (reesBlowupOverlapIso I a b).hom ≫ (pullbackSymmetry _ _).hom =
      (reesBlowupTransition I a b).hom ≫ (reesBlowupOverlapIso I b a).hom := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackSymmetry_hom_comp_fst, Category.assoc, reesBlowupOverlapIso,
      reesBlowupOverlapIso, IsPullback.isoPullback_hom_snd, IsPullback.isoPullback_hom_fst]
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (pullbackSymmetry_hom_comp_snd _ _)).trans
      (isPullback_reesBlowupTransition I a b).isoPullback_hom_fst)).trans ?_
    exact (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (isPullback_reesBlowupTransition I b a).isoPullback_hom_snd)).trans
      (reesBlowupTransition_hom_hom_assoc I a b _)).symm

end Overlap

/-- **The gluing datum read on the twofold blow-ups.** For the gluing datum
`reesBlowupGlueData I g hg`, the overlap `V i j` is the twofold blow-up
`Proj ⨁ₙ (I·(A_{gᵢ})_{gⱼ})ⁿ` (`reesBlowupOverlapIso`), its inclusion `f i j` into piece `i` is the
restriction map of blow-ups, and its transition `t i j` is `reesBlowupTransition I gᵢ gⱼ`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394 (the blow-up `Bl_V(Z)`; its gluing is not printed).
Catalogue: rt-def-affine-blow-up. -/
theorem reesBlowupOverlapIso_hom_t {ι : Type u} (g : ι → A) (hg : Ideal.span (Set.range g) = ⊤)
    (i j : ι) :
    (reesBlowupOverlapIso I (g i) (g j)).hom ≫ (reesBlowupGlueData I g hg).f i j =
        reesBlowupAwayMap (I.map (algebraMap A (Localization.Away (g i))))
          (algebraMap A (Localization.Away (g i)) (g j)) ∧
      (reesBlowupOverlapIso I (g i) (g j)).hom ≫ (reesBlowupGlueData I g hg).t i j =
        (reesBlowupTransition I (g i) (g j)).hom ≫ (reesBlowupOverlapIso I (g j) (g i)).hom :=
  ⟨(isPullback_reesBlowupTransition I (g i) (g j)).isoPullback_hom_fst,
    reesBlowupOverlapIso_hom_pullbackSymmetry I (g i) (g j)⟩

section Local

open TopologicalSpace

variable (W : Scheme.{u})

/-- Two sections of `O_W` over an open `V` whose restrictions to every affine open inside `V`
agree are equal.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem Scheme.eq_of_res_affineOpens_eq {V : W.Opens} (s t : Γ(W, V))
    (h : ∀ U : W.affineOpens, ∀ hU : (U : W.Opens) ≤ V,
      W.presheaf.map (homOfLE hU).op s = W.presheaf.map (homOfLE hU).op t) : s = t := by
  refine W.sheaf.eq_of_locally_eq' (fun U : {U : W.affineOpens // (U : W.Opens) ≤ V} => U.1.1)
    V (fun U => homOfLE U.2) ?_ s t (fun U => h U.1 U.2)
  intro x hx
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open hx V.2
  exact Opens.mem_iSup.2 ⟨⟨⟨U, hU⟩, hUV⟩, hxU⟩

/-- Restrictions of sections of `O_W` compose: restricting from `T` to `V` and then to `U` is
restricting from `T` to `U`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem Scheme.presheaf_map_homOfLE_apply {U V T : W.Opens} (h₁ : U ≤ V) (i : V ⟶ T)
    (s : Γ(W, T)) :
    W.presheaf.map (homOfLE h₁).op (W.presheaf.map i.op s) =
      W.presheaf.map (homOfLE (h₁.trans i.le)).op s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- A global section of `O_W` whose restriction to every affine open is a non-zero-divisor is a
non-zero-divisor of `Γ(W, O_W)`: the first of the source's conditions (`W` is `E`-regular), read
on affine opens, gives the global one.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem Scheme.mem_nonZeroDivisors_of_affineOpens (r : Γ(W, ⊤))
    (h : ∀ U : W.affineOpens,
      W.presheaf.map (homOfLE (le_top : (U : W.Opens) ≤ ⊤)).op r ∈ nonZeroDivisors Γ(W, U)) :
    r ∈ nonZeroDivisors Γ(W, ⊤) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro s hs
  refine W.eq_of_res_affineOpens_eq s 0 (fun U hU => ?_)
  rw [map_zero]
  refine (mem_nonZeroDivisors_iff_right.1 (h U)) _ ?_
  rw [← map_mul, hs, map_zero]

variable (f : A)

/-- For `φ : A → Γ(W, O_W)` with `φ f` a non-zero-divisor on every affine open of `W` and
`I·O_W(U) ⊆ f·O_W(U)` on every affine open `U`, the inclusion holds on global sections:
`I·Γ(W, O_W) ⊆ f·Γ(W, O_W)`. The local quotients `a|_U = f·b_U` (`a ∈ I`) are unique, so they
agree on overlaps and glue. The second of the print's conditions (`f(W_E) ⊆ V`, that is, `f|_{W_E}`
factors through `V`), read on affine opens, gives the global one.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem Scheme.map_le_span_of_affineOpens (φ : A →+* Γ(W, ⊤))
    (hf : ∀ U : W.affineOpens,
      W.presheaf.map (homOfLE (le_top : (U : W.Opens) ≤ ⊤)).op (φ f) ∈ nonZeroDivisors Γ(W, U))
    (hI : ∀ U : W.affineOpens,
      I.map ((W.presheaf.map (homOfLE (le_top : (U : W.Opens) ≤ ⊤)).op).hom.comp φ) ≤
        Ideal.span {W.presheaf.map (homOfLE (le_top : (U : W.Opens) ≤ ⊤)).op (φ f)}) :
    I.map φ ≤ Ideal.span {φ f} := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap, Ideal.mem_span_singleton']
  have hloc : ∀ U : W.affineOpens, ∃ b : Γ(W, U),
      b * W.presheaf.map (homOfLE (le_top : (U : W.Opens) ≤ ⊤)).op (φ f) =
        W.presheaf.map (homOfLE (le_top : (U : W.Opens) ≤ ⊤)).op (φ a) := fun U =>
    Ideal.mem_span_singleton'.1 (hI U (Ideal.mem_map_of_mem _ ha))
  choose b hb using hloc
  have hx : ∀ (U : W.affineOpens) (U' : W.Opens) (h : U' ≤ U),
      W.presheaf.map (homOfLE h).op (b U) *
          W.presheaf.map (homOfLE (h.trans le_top)).op (φ f) =
        W.presheaf.map (homOfLE (h.trans le_top)).op (φ a) := by
    intro U U' h
    rw [← W.presheaf_map_homOfLE_apply h (homOfLE le_top) (φ f), ← map_mul, hb U,
      W.presheaf_map_homOfLE_apply]
  have hcomp : TopCat.Presheaf.IsCompatible W.presheaf
      (fun U : W.affineOpens => (U : W.Opens)) b := by
    intro U V
    refine W.eq_of_res_affineOpens_eq _ _ (fun U' hU' => ?_)
    rw [W.presheaf_map_homOfLE_apply, W.presheaf_map_homOfLE_apply, ← sub_eq_zero]
    refine (mem_nonZeroDivisors_iff_right.1 (hf U')) _ ?_
    rw [sub_mul, hx U U' (hU'.trans inf_le_left), hx V U' (hU'.trans inf_le_right), sub_self]
  have hcover : (⊤ : W.Opens) ≤ iSup (fun U : W.affineOpens => (U : W.Opens)) := by
    intro x _
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact Opens.mem_iSup.2 ⟨⟨U, hU⟩, hxU⟩
  obtain ⟨c, hc, -⟩ := W.sheaf.existsUnique_gluing' (fun U : W.affineOpens => (U : W.Opens)) ⊤
    (fun U => homOfLE le_top) hcover b hcomp
  let c' : Γ(W, ⊤) := c
  have hc' : ∀ U : W.affineOpens,
      W.presheaf.map (homOfLE (le_top : (U : W.Opens) ≤ ⊤)).op c' = b U := hc
  refine ⟨c', W.eq_of_res_affineOpens_eq _ _ (fun U hU => ?_)⟩
  exact (map_mul (W.presheaf.map (homOfLE hU).op).hom c' (φ f)).trans
    ((congrArg (· * _) (hc' U)).trans (hb U))

/-- **Lemma E.12.7 for a scheme `W` over `Z = Spec A`, with the print's local conditions.** Let
`W` be a scheme and `φ : A → Γ(W, O_W)` (the map `W → Spec A`) such that on every affine open `U`
of `W` the image of `f` is a non-zero-divisor of `O_W(U)` (`W` is `E`-regular, `E = V(f)`) and
`I·O_W(U) ⊆ f·O_W(U)` (`W_E → Z` factors through `V = V(I)`). Then `W → Spec A` lifts through
`affineBlowup I f : Spec A[I/f] → Spec A`, uniquely.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem existsUnique_comp_affineBlowup_of_affineOpens (φ : A →+* Γ(W, ⊤))
    (hf : ∀ U : W.affineOpens,
      W.presheaf.map (homOfLE (le_top : (U : W.Opens) ≤ ⊤)).op (φ f) ∈ nonZeroDivisors Γ(W, U))
    (hI : ∀ U : W.affineOpens,
      I.map ((W.presheaf.map (homOfLE (le_top : (U : W.Opens) ≤ ⊤)).op).hom.comp φ) ≤
        Ideal.span {W.presheaf.map (homOfLE (le_top : (U : W.Opens) ≤ ⊤)).op (φ f)}) :
    ∃! ψ : W ⟶ Spec (CommRingCat.of (I.dilatation f)),
      ψ ≫ affineBlowup I f = W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) :=
  existsUnique_comp_affineBlowup_of_Γ I f W φ (W.mem_nonZeroDivisors_of_affineOpens _ hf)
    (W.map_le_span_of_affineOpens I f φ hf hI)

end Local

end AlgebraicGeometry
