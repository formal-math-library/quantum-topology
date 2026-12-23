import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.PointClosure
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ChowLines
import Mathlib.Topology.NoetherianSpace

/-!
# A section of the Chow reduction near a generic point

The reduction of a proper morphism by Chow's lemma has, near the generic point of the closed set
it is made for, a section defined on an open of the ambient scheme: products of projective lines
are covered by affine spaces, into which maps from closed subschemes of affine schemes extend.
So an object supported on that closed set agrees, up to objects supported on smaller sets, with a
direct image from the product.

## Main results

* `AlgebraicGeometry.exists_chow_section`.
* `TopologicalSpace.NoetherianSpace.exists_inter_subset_closure_singleton`: a non-empty closed set
  is the closure of one of its points near that point.
-/

open CategoryTheory Limits TopologicalSpace

universe u

noncomputable section

/-- In a Noetherian sober space, a non-empty closed set is the closure of one of its points near
that point. -/
theorem TopologicalSpace.NoetherianSpace.exists_inter_subset_closure_singleton {X : Type u}
    [TopologicalSpace X] [NoetherianSpace X] [QuasiSober X] {Z : Set X} (hZ : IsClosed Z)
    (hne : Z.Nonempty) :
    ∃ η ∈ Z, ∃ V : Opens X, η ∈ V ∧ Z ∩ V ⊆ closure {η} := by
  obtain ⟨S, hSfin, hScl, hSirr, rfl⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  have hSne : S.Nonempty := by
    obtain ⟨x, t, ht, -⟩ := hne
    exact ⟨t, ht⟩
  obtain ⟨t₀, ht₀⟩ := hSfin.exists_maximal hSne
  have hgen := (hSirr t₀ ht₀.prop).isGenericPoint_genericPoint (hScl t₀ ht₀.prop)
  refine ⟨(hSirr t₀ ht₀.prop).genericPoint, ⟨t₀, ht₀.prop, hgen.mem⟩,
    ⟨(⋃₀ (S \ {t₀}))ᶜ,
      ((Set.sUnion_eq_biUnion ▸ (hSfin.sdiff.isClosed_biUnion fun t ht => hScl t ht.1)) :
        IsClosed (⋃₀ (S \ {t₀}))).isOpen_compl⟩,
    ?_, ?_⟩
  · rintro ⟨t, ⟨htS, htne⟩, hmem⟩
    have hle : t₀ ⊆ t := hgen.mem_closed_set_iff (hScl t htS) |>.mp hmem
    exact htne (Set.Subset.antisymm (ht₀.le_of_ge htS hle) hle)
  · rintro x ⟨⟨t, ht, hxt⟩, hx⟩
    rw [hgen.def]
    by_contra hx₀
    exact hx ⟨t, ⟨ht, fun h => hx₀ (h ▸ hxt)⟩, hxt⟩

namespace AlgebraicGeometry

variable {A : Type u} [CommRing A]

/-- Every point of the projective line has an open neighbourhood to which maps from closed
subschemes of affine schemes extend. -/
theorem projectiveLine.exists_extension (x : (projectiveLine A).left) :
    ∃ O : (projectiveLine A).left.Opens, x ∈ O ∧
      ∀ ⦃V W : Scheme.{u}⦄ [IsAffine V] (v : V ⟶ Spec (.of A)) (i : W ⟶ V) [IsClosedImmersion i]
        (b : W ⟶ (projectiveLine A).left), b ≫ (projectiveLine A).hom = i ≫ v →
          Set.range b ⊆ O → ∃ c : V ⟶ (projectiveLine A).left,
            c ≫ (projectiveLine A).hom = v ∧ i ≫ c = b := by
  obtain ⟨k, hk⟩ := Opens.mem_iSup.mp
    (show x ∈ ⨆ k, (chart A k).opensRange from iSup_opensRange_chart A ▸ trivial)
  refine ⟨_, hk, fun V W _ v i _ b hb hrange => ?_⟩
  let b₀ := IsOpenImmersion.lift (chart A k) b hrange
  have hb₀ : b₀ ≫ chart A k = b := IsOpenImmersion.lift_fac _ _ _
  have : IsAffine W := isAffine_of_isAffineHom i
  obtain ⟨z, hz⟩ := i.app_surjective ⊤ (isAffineOpen_top V)
    (((Scheme.ΓSpecIso (.of (MvPolynomial (Fin 1) A))).inv ≫ b₀.appTop) (MvPolynomial.X 0))
  let φ : CommRingCat.of A ⟶ Γ(V, ⊤) := (Scheme.ΓSpecIso (.of A)).inv ≫ v.appTop
  let ψ : CommRingCat.of (MvPolynomial (Fin 1) A) ⟶ Γ(V, ⊤) :=
    CommRingCat.ofHom (MvPolynomial.eval₂Hom φ.hom fun _ => z)
  have hv : v = V.toSpecΓ ≫ Spec.map φ :=
    ext_to_Spec (ΓSpecIso_inv_comp_toSpecΓ_appTop φ).symm
  refine ⟨V.toSpecΓ ≫ Spec.map ψ ≫ chart A k, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, chart_hom, ← Spec.map_comp, hv]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun r => MvPolynomial.eval₂Hom_C _ _ r)
  · rw [← hb₀, ← Category.assoc, ← Category.assoc, cancel_mono]
    have key : ψ ≫ i.appTop =
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 1) A))).inv ≫ b₀.appTop := by
      refine CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun r => ?_) fun j => ?_)
      · have h₀ : CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin 1) A)) ≫
            (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 1) A))).inv ≫ b₀.appTop =
              φ ≫ i.appTop := by
          rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop, ← chart_hom A k,
            reassoc_of% hb₀, hb, Scheme.Hom.comp_appTop, Category.assoc]
        exact (congrArg i.appTop (MvPolynomial.eval₂Hom_C _ _ r)).trans
          (congrArg (fun w => w r) h₀).symm
      · rw [Subsingleton.elim j 0]
        exact (congrArg i.appTop (MvPolynomial.eval₂Hom_X' _ _ _)).trans hz
    refine ext_to_Spec ?_
    change (Scheme.ΓSpecIso _).inv ≫ (i ≫ V.toSpecΓ ≫ Spec.map ψ).appTop = _
    rw [Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp, ΓSpecIso_inv_comp_toSpecΓ_appTop]
    exact key

/-- **A section of the Chow reduction.** Let `f : Y ⟶ Y'` be proper, `Y'` separated and of finite
type over a ring `A`, `η` a point of `Y` and `V₁` a neighbourhood of it, and `C` a class of
`A`-schemes that contains the projective line and is closed under fibre products. There are a
proper member `Q` of `C`, a closed subscheme `Z'` of `Y ×[A] Q` that maps onto the closure of `η`
and stays closed in `Y' ×[A] Q`, and a section of `Y ×[A] Q` over an affine neighbourhood
`V ≤ V₁` of `η` that carries the closure of `η` into `Z'`. -/
theorem exists_chow_section {Y Y' : Scheme.{u}} (a : Y' ⟶ Spec (.of A)) [IsSeparated a]
    [LocallyOfFiniteType a] [QuasiCompact a] (f : Y ⟶ Y') [IsProper f]
    (C : ∀ ⦃Q : Scheme.{u}⦄, (Q ⟶ Spec (.of A)) → Prop)
    (hline : C (projectiveLine A).hom)
    (hprod : ∀ ⦃Q R : Scheme.{u}⦄ (q : Q ⟶ Spec (.of A)) (r : R ⟶ Spec (.of A)),
      C q → C r → C (pullback.fst q r ≫ q))
    (η : Y) (V₁ : Y.Opens) (hη : η ∈ V₁) :
    ∃ (Q : Scheme.{u}) (t : Q ⟶ Spec (.of A)) (Z' : Scheme.{u})
      (h : Z' ⟶ pullback (f ≫ a) t) (V : Y.Opens) (γ : V.toScheme ⟶ pullback (f ≫ a) t),
      C t ∧ IsProper t ∧ IsIntegral Z' ∧ IsClosedImmersion h ∧
        IsClosedImmersion
          (h ≫ pullback.map (f ≫ a) t a t f (𝟙 Q) (𝟙 _) (by simp) (by simp)) ∧
        Set.range (h ≫ pullback.fst (f ≫ a) t) = closure {η} ∧ η ∈ V ∧ V ≤ V₁ ∧
        IsAffineOpen V ∧ γ ≫ pullback.fst (f ≫ a) t = V.ι ∧
        Set.MapsTo γ (V.ι ⁻¹' closure {η}) (Set.range h) := by
  obtain ⟨Z, i, hi, hZ, hrange⟩ := Scheme.exists_isClosedImmersion_range_eq_closure η
  -- maps from closed subschemes of affine schemes extend near every point of the targets
  let E : ∀ ⦃Q : Scheme.{u}⦄, (Q ⟶ Spec (.of A)) → Prop := fun Q t => ∀ x : Q,
    ∃ O : Q.Opens, x ∈ O ∧
      ∀ ⦃V W : Scheme.{u}⦄ [IsAffine V] (v : V ⟶ Spec (.of A)) (i : W ⟶ V) [IsClosedImmersion i]
        (b : W ⟶ Q), b ≫ t = i ≫ v → Set.range b ⊆ O → ∃ c : V ⟶ Q, c ≫ t = v ∧ i ≫ c = b
  obtain ⟨Q, t, Z', π, h, U, ⟨hCt, hE⟩, ht, hZ', hπ, hsurj, ⟨⟨x₀, hx₀⟩⟩, hiso, hh, hhm, hfst⟩ :=
    exists_chow_lineProduct a f (fun Q t => C t ∧ E t)
      ⟨hline, projectiveLine.exists_extension⟩ (fun Q R q r ⟨hq, hEq⟩ ⟨hr, hEr⟩ =>
        ⟨hprod q r hq hr, fun x => by
          obtain ⟨O₁, hx₁, h₁⟩ := hEq (pullback.fst q r x)
          obtain ⟨O₂, hx₂, h₂⟩ := hEr (pullback.snd q r x)
          refine ⟨pullback.fst q r ⁻¹ᵁ O₁ ⊓ pullback.snd q r ⁻¹ᵁ O₂, ⟨hx₁, hx₂⟩,
            fun V W _ v i _ b hb hrange => ?_⟩
          obtain ⟨c₁, hc₁, hic₁⟩ := h₁ v i (b ≫ pullback.fst q r) (by rw [Category.assoc, hb]) (by
            rintro _ ⟨w, rfl⟩
            exact (hrange ⟨w, rfl⟩).1)
          obtain ⟨c₂, hc₂, hic₂⟩ := h₂ v i (b ≫ pullback.snd q r)
            (by rw [Category.assoc, ← pullback.condition, hb]) (by
              rintro _ ⟨w, rfl⟩
              exact (hrange ⟨w, rfl⟩).2)
          refine ⟨pullback.lift c₁ c₂ (hc₁.trans hc₂.symm),
            by rw [pullback.lift_fst_assoc, hc₁], pullback.hom_ext ?_ ?_⟩
          · rw [Category.assoc, pullback.lift_fst, hic₁]
          · rw [Category.assoc, pullback.lift_snd, hic₂]⟩) i
  have hgen : i (genericPoint Z) = η := by
    have h₁ : closure {i (genericPoint Z)} = closure {η} := by
      rw [← hrange, ← Set.image_univ, ← (genericPoint_spec Z).def,
        ← i.isClosedEmbedding.closure_image_eq, Set.image_singleton]
    exact (inseparable_iff_closure_eq.mpr h₁).eq
  have hzU : genericPoint Z ∈ U :=
    ((genericPoint_spec Z).mem_open_set_iff U.isOpen).mpr ⟨x₀, trivial, hx₀⟩
  let e : U.toScheme ⟶ Z' := inv (π ∣_ U) ≫ (π ⁻¹ᵁ U).ι
  have he : e ≫ π = U.ι := by
    rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  let σ : U.toScheme ⟶ Q := e ≫ h ≫ pullback.snd (f ≫ a) t
  obtain ⟨O, hzO, hO⟩ := hE (σ ⟨genericPoint Z, hzU⟩)
  obtain ⟨V₂, hV₂, hVU⟩ :=
    i.isClosedEmbedding.isInducing.isOpen_iff.mp (U.ι ''ᵁ (σ ⁻¹ᵁ O)).isOpen
  obtain ⟨_, ⟨(V : Y.Opens), hV, rfl⟩, hηV, hVle⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (show η ∈ (V₁ : Set Y) ∩ V₂ from ⟨hη, hgen ▸ hVU.ge ⟨⟨_, hzU⟩, hzO, rfl⟩⟩)
    (V₁.isOpen.inter hV₂)
  have hW (z : Z) (hz : z ∈ i ⁻¹ᵁ V) : z ∈ U.ι ''ᵁ (σ ⁻¹ᵁ O) := hVU.le (hVle hz).2
  have hWU : i ⁻¹ᵁ V ≤ U := fun z hz => U.ι_image_le _ (hW z hz)
  let b : (i ⁻¹ᵁ V).toScheme ⟶ Z' := Z.homOfLE hWU ≫ e
  have hb : b ≫ h ≫ pullback.fst (f ≫ a) t = (i ∣_ V) ≫ V.ι := by
    rw [hfst, morphismRestrict_ι, Category.assoc, reassoc_of% he, Scheme.homOfLE_ι_assoc]
  have : IsAffine V.toScheme := hV
  obtain ⟨c, hc, hic⟩ := hO (V.ι ≫ f ≫ a) (i ∣_ V) (b ≫ h ≫ pullback.snd (f ≫ a) t)
    (by
      have := hb =≫ (f ≫ a)
      simpa [pullback.condition] using this) (by
      rintro _ ⟨z, rfl⟩
      obtain ⟨z', hz', hzz'⟩ := hW z.1 z.2
      have : z' = (Z.homOfLE hWU) z :=
        U.ι.isOpenEmbedding.injective (hzz'.trans
          (congrArg (fun g : (i ⁻¹ᵁ V).toScheme ⟶ Z => g z) (Z.homOfLE_ι hWU)).symm)
      subst this
      exact hz')
  let γ : V.toScheme ⟶ pullback (f ≫ a) t := pullback.lift V.ι c hc.symm
  have hγ : (i ∣_ V) ≫ γ = b ≫ h := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, hb]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, hic]
  refine ⟨Q, t, Z', h, V, γ, hCt, ht, hZ', hh, hhm, ?_, hηV, fun y hy => (hVle hy).1, hV,
    pullback.lift_fst _ _ _, fun v hv => ?_⟩
  · rw [hfst, Scheme.Hom.comp_base, TopCat.coe_comp, π.surjective.range_comp, hrange]
  · obtain ⟨z, hz⟩ : V.ι v ∈ Set.range i := hrange ▸ hv
    let w : (i ⁻¹ᵁ V).toScheme := ⟨z, show i z ∈ V from hz ▸ v.2⟩
    have hw : (i ∣_ V) w = v :=
      Subtype.ext ((morphismRestrict_base_coe i V w).trans hz)
    exact ⟨b w, by rw [← hw, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hγ]⟩

end AlgebraicGeometry
