import Canon.Lemmas.ComplementaryLemmas.EtalePush.Finite
import Canon.Lemmas.EtaleDuality.Integral.FibreSections
import Mathlib.AlgebraicGeometry.Morphisms.Descent

/-!
# Étale neighbourhoods of a geometric fibre

Let `f : Y ⟶ X` be an integral morphism. A map from a geometric fibre of `f` to an étale `Y`-scheme
extends to the base change of `Y` to an étale neighbourhood of the geometric point of `X`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme TensorProduct ComplementaryLemmas
open StatementNotions StatementNotions.EtaleCohomology

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality

lemma isoSpec_inv_appTop (W : Scheme.{u}) [IsAffine W] :
    W.isoSpec.inv.appTop = (ΓSpecIso Γ(W, ⊤)).inv := by
  rw [← cancel_mono (ΓSpecIso Γ(W, ⊤)).hom, Iso.inv_hom_id, ← toSpecΓ_appTop, ← Hom.comp_appTop,
    toSpecΓ_isoSpec_inv, Hom.id_appTop]

/-- Homomorphisms to the functions on a scheme are given by maps to an affine scheme. -/
lemma exists_appTop_eq {N W : Scheme.{u}} [IsAffine W] (γ : Γ(W, ⊤) ⟶ Γ(N, ⊤)) :
    ∃ m : N ⟶ W, m.appTop = γ := by
  refine ⟨N.toSpecΓ ≫ Spec.map γ ≫ W.isoSpec.inv, ?_⟩
  rw [Hom.comp_appTop, Hom.comp_appTop, isoSpec_inv_appTop, toSpecΓ_appTop]
  simp

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The affine case of `exists_etale_lift`. -/
theorem exists_etale_lift_of_isAffine {V U W N : Scheme.{u}} [IsAffine V] [IsAffine W] (r : U ⟶ V)
    [IsIntegralHom r] (π : W ⟶ U) [Etale π] {s : Spec (.of Ω) ⟶ V} {g' : N ⟶ U}
    {f' : N ⟶ Spec (.of Ω)} (h : IsPullback g' f' r s) (τ : N ⟶ W) (hτ : τ ≫ π = g') :
    ∃ (V' : Scheme.{u}) (e : V' ⟶ V) (v : Spec (.of Ω) ⟶ V'), AlgebraicGeometry.Etale e ∧
      v ≫ e = s ∧ ∀ {M : Scheme.{u}} (a : M ⟶ V') (b : M ⟶ U), a ≫ e = b ≫ r →
        ∃ m : M ⟶ W, m ≫ π = b ∧ ∀ c : N ⟶ M, c ≫ a = f' ≫ v → c ≫ b = g' → c ≫ m = τ := by
  have : IsAffine U := isAffine_of_isAffineHom r
  let _ : Algebra Γ(V, ⊤) Γ(U, ⊤) := r.appTop.hom.toAlgebra
  let _ : Algebra Γ(U, ⊤) Γ(W, ⊤) := π.appTop.hom.toAlgebra
  let _ : Algebra Γ(V, ⊤) Ω := (s.appTop ≫ (ΓSpecIso (.of Ω)).hom).hom.toAlgebra
  have : Algebra.IsIntegral Γ(V, ⊤) Γ(U, ⊤) := ⟨r.isIntegral_app ⊤ (isAffineOpen_top V)⟩
  have : Algebra.Etale Γ(U, ⊤) Γ(W, ⊤) := HasRingHomProperty.appTop @Etale π inferInstance
  have hN := isPushout_appTop_of_isPullback h
  let ι : Γ(U, ⊤) ⟶ .of (Γ(U, ⊤) ⊗[Γ(V, ⊤)] Ω) := CommRingCat.ofHom (algebraMap _ _)
  let ι' : CommRingCat.of Ω ⟶ .of (Γ(U, ⊤) ⊗[Γ(V, ⊤)] Ω) := CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : Ω →ₐ[Γ(V, ⊤)] Γ(U, ⊤) ⊗[Γ(V, ⊤)] Ω).toRingHom
  have hι : r.appTop ≫ ι = s.appTop ≫ (ΓSpecIso (.of Ω)).hom ≫ ι' := by
    ext a
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul a
  let ψ₀ := hN.desc ι ((ΓSpecIso (.of Ω)).hom ≫ ι') hι
  obtain ⟨E, _, _, _, φ, σ, hσ⟩ := exists_etale_map_comp_eq (A := Γ(V, ⊤)) (B := Γ(U, ⊤))
    (C := Γ(W, ⊤)) (Ω := Ω) ⟨(τ.appTop ≫ ψ₀).hom, fun b ↦ by
      have h : π.appTop ≫ τ.appTop ≫ ψ₀ = ι := by
        rw [← Hom.comp_appTop_assoc, hτ]
        exact hN.inl_desc _ _ _
      exact ConcreteCategory.congr_hom h b⟩
  have hE : AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom (algebraMap Γ(V, ⊤) E))) :=
    HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 inferInstance)
  refine ⟨Spec (.of E), Spec.map (CommRingCat.ofHom (algebraMap Γ(V, ⊤) E)) ≫ V.isoSpec.inv,
    Spec.map (CommRingCat.ofHom φ.toRingHom), inferInstance, ?_, fun {M} a b hab ↦ ?_⟩
  · have h : CommRingCat.ofHom (algebraMap Γ(V, ⊤) E) ≫ CommRingCat.ofHom φ.toRingHom =
        s.appTop ≫ (ΓSpecIso (.of Ω)).hom := by
      ext a
      exact φ.commutes a
    rw [← Spec.map_comp_assoc, h, ← cancel_mono V.isoSpec.hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, isoSpec_hom, toSpecΓ_naturality, ← isoSpec_hom, isoSpec_Spec_hom,
      Spec.map_comp]
  have h : r.appTop ≫ b.appTop =
      CommRingCat.ofHom (algebraMap Γ(V, ⊤) E) ≫ (ΓSpecIso (.of E)).inv ≫ a.appTop := by
    rw [ΓSpecIso_inv_naturality_assoc, ← Hom.comp_appTop, ← hab, Hom.comp_appTop,
      Hom.comp_appTop, isoSpec_inv_appTop, Category.assoc]
    rfl
  obtain ⟨ψ, hψ, hψ'⟩ := exists_ringHom_tensorProduct b.appTop.hom
    ((ΓSpecIso (.of E)).inv ≫ a.appTop).hom (congrArg CommRingCat.Hom.hom h)
  obtain ⟨m, hm⟩ := exists_appTop_eq (CommRingCat.ofHom (ψ.comp σ.toRingHom))
  refine ⟨m, ext_of_isAffine ?_, fun c hca hcb ↦ ext_of_isAffine ?_⟩
  · rw [Hom.comp_appTop, hm]
    ext x
    exact (congrArg ψ (σ.commutes x)).trans (hψ x)
  · have hw : r.appTop ≫ g'.appTop = (s.appTop ≫ (ΓSpecIso (.of Ω)).hom) ≫
        (ΓSpecIso (.of Ω)).inv ≫ f'.appTop := by
      rw [Category.assoc, Iso.hom_inv_id_assoc, hN.w]
    obtain ⟨ψ₁, hψ₁, hψ₁'⟩ := exists_ringHom_tensorProduct (A := Γ(V, ⊤)) (B := Γ(U, ⊤)) (C := Ω)
      g'.appTop.hom ((ΓSpecIso (.of Ω)).inv ≫ f'.appTop).hom (congrArg CommRingCat.Hom.hom hw)
    have h₀ : ψ₀ ≫ CommRingCat.ofHom ψ₁ = 𝟙 _ := by
      refine hN.hom_ext ?_ ?_
      · rw [hN.inl_desc_assoc, Category.comp_id]
        ext x
        exact hψ₁ x
      · rw [hN.inr_desc_assoc, Category.comp_id, Category.assoc, ← Iso.eq_inv_comp]
        ext x
        exact hψ₁' x
    have h₁ : c.appTop.hom.comp ψ = ψ₁.comp
        (Algebra.TensorProduct.map (AlgHom.id Γ(U, ⊤) Γ(U, ⊤)) φ).toRingHom := by
      refine Algebra.TensorProduct.ringHom_ext (RingHom.ext fun x ↦ ?_) (RingHom.ext fun x ↦ ?_)
      · have hx : b.appTop ≫ c.appTop = g'.appTop := by rw [← Hom.comp_appTop, hcb]
        refine (congrArg c.appTop (hψ x)).trans ((ConcreteCategory.congr_hom hx x).trans ?_)
        refine (hψ₁ x).symm.trans (congrArg ψ₁ ?_)
        exact ((Algebra.TensorProduct.map_tmul ..).trans (congrArg (x ⊗ₜ ·) (map_one φ))).symm
      · have hx : (ΓSpecIso (.of E)).inv ≫ a.appTop ≫ c.appTop =
            CommRingCat.ofHom φ.toRingHom ≫ (ΓSpecIso (.of Ω)).inv ≫ f'.appTop := by
          rw [← Hom.comp_appTop, hca, Hom.comp_appTop, ΓSpecIso_inv_naturality_assoc]
        refine (congrArg c.appTop (hψ' x)).trans ((ConcreteCategory.congr_hom hx x).trans ?_)
        exact (hψ₁' (φ x)).symm.trans (congrArg ψ₁
          (Algebra.TensorProduct.map_tmul (AlgHom.id Γ(U, ⊤) Γ(U, ⊤)) φ 1 x).symm)
    rw [Hom.comp_appTop, hm]
    ext x
    refine (DFunLike.congr_fun h₁ (σ x)).trans ((congrArg ψ₁ (DFunLike.congr_fun hσ x)).trans ?_)
    exact ConcreteCategory.congr_hom h₀ (τ.appTop x)

/-- An étale cover of a quasi-compact scheme is refined by one affine étale cover. -/
lemma exists_isAffine_etale_surjective {T N : Scheme.{u}} [CompactSpace N] (p : T ⟶ N) [Etale p]
    [Surjective p] : ∃ (T' : Scheme.{u}) (a : T' ⟶ T), IsAffine T' ∧ AlgebraicGeometry.Etale a ∧
      Surjective (a ≫ p) := by
  obtain ⟨(V : T.Opens), hV, h⟩ := p.isOpenMap.exists_opens_image_eq_of_prespectralSpace
    p.continuous (U := .univ) (by rw [p.surjective.range_eq]) isOpen_univ isCompact_univ
  have : CompactSpace V := isCompact_iff_compactSpace.1 hV
  obtain ⟨T', a, ha, ha', hT'⟩ :=
    exists_hom_isAffine_of_isZariskiLocalAtSource @AlgebraicGeometry.Etale V.toScheme
  refine ⟨T', a ≫ V.ι, hT', inferInstance, ⟨fun x ↦ ?_⟩⟩
  obtain ⟨t, ht, rfl⟩ := h.ge (Set.mem_univ x)
  obtain ⟨t', ht'⟩ := ha.surj ⟨t, ht⟩
  exact ⟨t', congr(p (V.ι $ht'))⟩

/-- Étale covers of an integral scheme over a separably closed field have sections. -/
theorem exists_section_of_isIntegral {T N : Scheme.{u}} (f : N ⟶ Spec (.of Ω)) [IsIntegralHom f]
    (p : T ⟶ N) [Etale p] [Surjective p] : ∃ t : N ⟶ T, t ≫ p = 𝟙 N := by
  have : IsAffine N := isAffine_of_isAffineHom f
  obtain ⟨T', a, _, _, _⟩ := exists_isAffine_etale_surjective p
  let _ : Algebra Γ(N, ⊤) Γ(T', ⊤) := (a ≫ p).appTop.hom.toAlgebra
  let _ : Algebra Ω Γ(N, ⊤) := ((ΓSpecIso (.of Ω)).inv ≫ f.appTop).hom.toAlgebra
  have : Algebra.IsIntegral Ω Γ(N, ⊤) := by
    have h : (f.appTop).hom.IsIntegral := f.isIntegral_app ⊤ (isAffineOpen_top _)
    exact ⟨RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _
      (ConcreteCategory.bijective_of_isIso (ΓSpecIso (.of Ω)).inv).2) h⟩
  have : Algebra.Etale Γ(N, ⊤) Γ(T', ⊤) := HasRingHomProperty.appTop @Etale (a ≫ p) inferInstance
  have : Module.FaithfullyFlat Γ(N, ⊤) Γ(T', ⊤) :=
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (a ≫ p)).1
      ⟨inferInstance, inferInstance⟩
  have := HasEtaleSections.of_isIntegral Ω Γ(N, ⊤)
  obtain ⟨t⟩ := HasEtaleSections.nonempty_algHom (C := Γ(N, ⊤)) Γ(T', ⊤)
  obtain ⟨t', ht'⟩ := exists_appTop_eq (CommRingCat.ofHom t.toRingHom)
  refine ⟨t' ≫ a, (Category.assoc _ _ _).trans (ext_of_isAffine ?_)⟩
  rw [Hom.comp_appTop, ht', Hom.id_appTop]
  ext x
  exact t.commutes x

/-- Let `r : U ⟶ V` be an integral morphism to an affine scheme. A map from a geometric fibre of `r`
to an étale `U`-scheme extends to the base change of `U` to an étale neighbourhood. -/
theorem exists_etale_lift {V U W N : Scheme.{u}} [IsAffine V] (r : U ⟶ V) [IsIntegralHom r]
    (π : W ⟶ U) [Etale π] {s : Spec (.of Ω) ⟶ V} {g' : N ⟶ U} {f' : N ⟶ Spec (.of Ω)}
    (h : IsPullback g' f' r s) (τ : N ⟶ W) (hτ : τ ≫ π = g') :
    ∃ (V' : Scheme.{u}) (e : V' ⟶ V) (v : Spec (.of Ω) ⟶ V'), AlgebraicGeometry.Etale e ∧
      v ≫ e = s ∧ ∀ {M : Scheme.{u}} (a : M ⟶ V') (b : M ⟶ U), a ≫ e = b ≫ r →
        ∃ m : M ⟶ W, m ≫ π = b ∧ ∀ c : N ⟶ M, c ≫ a = f' ≫ v → c ≫ b = g' → c ≫ m = τ := by
  have : IsIntegralHom f' := MorphismProperty.of_isPullback h ‹_›
  have : IsAffine N := isAffine_of_isAffineHom f'
  choose K hK hxK using fun x : N ↦ exists_isAffineOpen_mem_and_subset (U := ⊤) (x := τ x) trivial
  obtain ⟨I, hI⟩ := (isCompact_range τ.continuous).elim_finite_subcover (fun x ↦ (K x : Set W))
    (fun x ↦ (K x).2) (by
      rintro _ ⟨x, rfl⟩
      exact Set.mem_iUnion.2 ⟨x, (hxK x).1⟩)
  let k (i : I) : (K i).toScheme ⟶ W := (K i).ι
  have (i : I) : IsAffine (K i).toScheme := hK i
  have : AlgebraicGeometry.Etale (Sigma.desc k) := IsZariskiLocalAtSource.sigmaDesc fun i ↦
    inferInstanceAs (AlgebraicGeometry.Etale (K i).ι)
  have : Surjective (pullback.fst τ (Sigma.desc k)) := ⟨fun x ↦ by
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 (hI ⟨x, rfl⟩)
    have h : Sigma.desc k (Sigma.ι (fun i : I ↦ (K i).toScheme) ⟨i, hi⟩ ⟨τ x, hx⟩) = τ x :=
      congr($(Sigma.ι_desc k ⟨i, hi⟩) ⟨τ x, hx⟩)
    obtain ⟨z, hz, -⟩ := Pullback.exists_preimage_pullback _ _ h.symm
    exact ⟨z, hz⟩⟩
  obtain ⟨t, ht⟩ := exists_section_of_isIntegral f' (pullback.fst τ (Sigma.desc k))
  let τ' := t ≫ pullback.snd τ (Sigma.desc k)
  have hτ' : τ' ≫ Sigma.desc k = τ := by
    rw [Category.assoc, ← pullback.condition, reassoc_of% ht]
  obtain ⟨V', e, v, he, hv, H⟩ := exists_etale_lift_of_isAffine r (Sigma.desc k ≫ π) h τ'
    (by rw [reassoc_of% hτ', hτ])
  refine ⟨V', e, v, he, hv, fun a b hab ↦ ?_⟩
  obtain ⟨m, hm, hm'⟩ := H a b hab
  exact ⟨m ≫ Sigma.desc k, by rw [Category.assoc, hm], fun c hca hcb ↦ by
    rw [reassoc_of% hm' c hca hcb, hτ']⟩

/-- Let `f : Y ⟶ X` be an integral morphism. A map from a geometric fibre of `f` to an étale
`Y`-scheme extends to the base change of `Y` to an étale neighbourhood of the geometric point. -/
theorem exists_etaleBaseChange_hom {X Y N : Scheme.{u}} (f : Y ⟶ X) [IsIntegralHom f]
    {s : Spec (.of Ω) ⟶ X} {g' : N ⟶ Y} {f' : N ⟶ Spec (.of Ω)} (h : IsPullback g' f' f s)
    (W : Y.Etale) (τ : N ⟶ W.left) (hτ : τ ≫ W.hom = g') :
    ∃ (V : X.Etale) (v : Spec (.of Ω) ⟶ V.left) (σ : f.etaleBaseChange.obj V ⟶ W), v ≫ V.hom = s ∧
      ∀ c : N ⟶ pullback V.hom f, c ≫ pullback.fst _ _ = f' ≫ v → c ≫ pullback.snd _ _ = g' →
        c ≫ σ.left = τ := by
  obtain ⟨V₀, hV₀, hs, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := s default) trivial
  have : IsAffine V₀ := hV₀
  let s₀ : Spec (.of Ω) ⟶ V₀ := IsOpenImmersion.lift V₀.ι s (by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x default, V₀.range_ι]
    exact hs)
  have hs₀ : s₀ ≫ V₀.ι = s := IsOpenImmersion.lift_fac _ _ _
  let r : pullback V₀.ι f ⟶ V₀ := pullback.fst V₀.ι f
  let q : pullback V₀.ι f ⟶ Y := pullback.snd V₀.ι f
  have : IsIntegralHom r := MorphismProperty.pullback_fst V₀.ι f ‹_›
  let g₀ : N ⟶ pullback V₀.ι f := pullback.lift (f' ≫ s₀) g' (by
    rw [Category.assoc, hs₀, h.w])
  have hg₀ : g₀ ≫ q = g' := pullback.lift_snd _ _ _
  have h₀ : IsPullback g₀ f' r s₀ := .of_right (h₁₂ := q) (v₁₃ := f) (h₂₂ := V₀.ι)
    (by rwa [hg₀, hs₀]) (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback _ _).flip
  obtain ⟨V', e, v, he, hv, H⟩ := exists_etale_lift r (pullback.snd W.hom q) h₀
    (pullback.lift τ g₀ (hτ.trans hg₀.symm)) (pullback.lift_snd _ _ _)
  let V : X.Etale := Etale.mk (e ≫ V₀.ι)
  let b : pullback V.hom f ⟶ pullback V₀.ι f := pullback.lift (pullback.fst V.hom f ≫ e)
    (pullback.snd V.hom f) ((Category.assoc _ _ _).trans pullback.condition)
  obtain ⟨m, hm, hm'⟩ := H (pullback.fst V.hom f) b (pullback.lift_fst _ _ _).symm
  refine ⟨V, v, MorphismProperty.Over.homMk (m ≫ pullback.fst W.hom q) ?_, ?_, fun c hca hcb ↦ ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) pullback.condition).trans ?_)
    rw [reassoc_of% hm]
    exact pullback.lift_snd _ _ _
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V₀.ι) hv).trans hs₀)
  · have hc : c ≫ b = g₀ := by
      refine pullback.hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e) hca).trans ?_)
        refine (Category.assoc _ _ _).trans ((congrArg (f' ≫ ·) hv).trans ?_)
        exact (pullback.lift_fst _ _ _).symm
      · exact (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (pullback.lift_snd _ _ _)).trans
          (hcb.trans (pullback.lift_snd _ _ _).symm))
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ pullback.fst W.hom q) (hm' c hca hc)).trans (pullback.lift_fst _ _ _)

end EtaleDuality
