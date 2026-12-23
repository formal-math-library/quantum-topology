import Canon.Lemmas.Bordism.EmbeddedPush
import Canon.Lemmas.Manifold.EuclideanModel
import Canon.Lemmas.FurtherNotions.MathlibLinks.Submersion

/-!
# Smooth families of submanifolds: parametrised families, restriction and base change

A smooth family of closed submanifolds of a vector space `E` over a manifold `U` is a closed
submanifold of `U × E` that submerses onto `U`. This file shows that such families can be given by
a parametrisation, can be pulled back along a diffeomorphism from an open subset of `U × E` over `U`
(when the result is closed), and can be multiplied by a vector space of parameters.

## Main results

* `ComplementaryLemmas.Scanning.isSubmanifoldFamily_range`: families given by a parametrisation.
* `ComplementaryLemmas.Scanning.isSubmanifoldFamily_preimage`: preimages under a fibrewise diffeomorphism.
* `ComplementaryLemmas.Scanning.isSubmanifoldFamily_prod`: more parameters.
-/

noncomputable section

namespace ComplementaryLemmas.Scanning

open Function Set Topology Manifold
open scoped ContDiff Manifold

section Product

variable {E' E₁ E₂ : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
  [TopologicalSpace N] [ChartedSpace (ModelProd E₁ E₂) N]
  [hN : IsManifold (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) ∞ N]

/-- The immersions into a product manifold are the smooth maps with injective differentials. -/
theorem isImmersion_prod_iff {f : M → N} :
    IsImmersion 𝓘(ℝ, E') (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) ∞ f ↔
      ContMDiff 𝓘(ℝ, E') (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) ∞ f ∧
        ∀ x, Injective (mfderiv 𝓘(ℝ, E') (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) f x) := by
  simp only [← modelWithCornersSelf_prod] at hN ⊢
  let : ChartedSpace (E₁ × E₂) N := ‹ChartedSpace (ModelProd E₁ E₂) N›
  have : IsManifold 𝓘(ℝ, E₁ × E₂) ∞ N := hN
  exact isImmersion_iff_injective_mfderiv (E'' := E₁ × E₂) (by simp)

end Product

section Comp

variable {E₁ H₁ M E₂ H₂ N E₃ H₃ P : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [TopologicalSpace H₁] {I : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M] [ChartedSpace H₁ M]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂] {J : ModelWithCorners ℝ E₂ H₂}
  [TopologicalSpace N] [ChartedSpace H₂ N] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  [TopologicalSpace H₃] {K : ModelWithCorners ℝ E₃ H₃} [TopologicalSpace P] [ChartedSpace H₃ P]

/-- If the differential of a composite is injective, so is that of the first map. -/
theorem injective_mfderiv_of_comp {f : M → N} {g : N → P} {h : M → P} {x : M}
    (hg : MDifferentiableAt J K g (f x)) (hf : MDifferentiableAt I J f x) (hgf : g ∘ f = h)
    (hh : Injective (mfderiv I K h x)) : Injective (mfderiv I J f x) := by
  subst hgf
  rw [mfderiv_comp x hg hf] at hh
  exact Injective.of_comp hh

end Comp

/-- An injective endomorphism of a finite-dimensional space is surjective. -/
theorem surjective_of_injective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (L : V →L[ℝ] V) (hL : Injective L) : Surjective L :=
  LinearMap.injective_iff_surjective.1 (show Injective L.toLinearMap from hL)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {k d : ℕ} {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin k)) U]
  [IsManifold (𝓡 k) ∞ U]

/-- A closed embedding with injective differentials, whose composite to the base has surjective
differentials, parametrises a smooth family of closed submanifolds. -/
theorem isSubmanifoldFamily_range {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin (k + d))) S] [IsManifold (𝓡 (k + d)) ∞ S] {f : S → U × E}
    (hemb : IsEmbedding f) (hcl : IsClosed (range f))
    (hf : ContMDiff (𝓡 (k + d)) ((𝓡 k).prod 𝓘(ℝ, E)) ∞ f)
    (hinj : ∀ s, Injective (mfderiv (𝓡 (k + d)) ((𝓡 k).prod 𝓘(ℝ, E)) f s))
    (hsurj : ∀ s, Surjective (mfderiv (𝓡 (k + d)) (𝓡 k) (fun s => (f s).1) s)) :
    IsSubmanifoldFamily 𝓘(ℝ, E) k d (range f) := by
  let e : range f ≃ₜ S := hemb.toHomeomorph.symm
  have he : ∀ w : range f, f (e w) = w := fun w =>
    congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply w)
  let _ := LinearPush.carriedChartedSpace (H := EuclideanSpace ℝ (Fin (k + d))) e
  refine ⟨hcl, inferInstance, { toHasGroupoid := LinearPush.hasGroupoid_carried _ _ },
    ⟨?_, IsEmbedding.subtypeVal⟩, ?_⟩
  · exact (LinearPush.isImmersion_carried e (isImmersion_prod_iff.2 ⟨hf, hinj⟩)).congr (funext he)
  · have h := LinearPush.isSubmersion_carried e
      ((FurtherNotions.MathlibLinks.isSubmersion_iff_surjective_mfderiv (by simp)).2
        ⟨contMDiff_fst.comp hf, hsurj⟩)
    have heq : (Prod.fst ∘ f) ∘ e = fun w : range f => w.1.1 :=
      funext fun w => congrArg Prod.fst (he w)
    rw [← heq]
    exact h

/-- The preimage of a smooth family under a diffeomorphism between open subsets of `U × E` over `U`
is a smooth family when it is closed. -/
theorem isSubmanifoldFamily_preimage {W : Set (U × E)} (hW : IsSubmanifoldFamily 𝓘(ℝ, E) k d W)
    (Φ : OpenPartialHomeomorph (U × E) (U × E))
    (hΦ : ContMDiffOn ((𝓡 k).prod 𝓘(ℝ, E)) ((𝓡 k).prod 𝓘(ℝ, E)) ∞ Φ Φ.source)
    (hΦ' : ContMDiffOn ((𝓡 k).prod 𝓘(ℝ, E)) ((𝓡 k).prod 𝓘(ℝ, E)) ∞ Φ.symm Φ.target)
    (hfst : ∀ q ∈ Φ.source, (Φ q).1 = q.1) (hcl : IsClosed (Φ.source ∩ Φ ⁻¹' W)) :
    IsSubmanifoldFamily 𝓘(ℝ, E) k d (Φ.source ∩ Φ ⁻¹' W) := by
  obtain ⟨-, cs, hm, hemb, hsub⟩ := hW
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let S : TopologicalSpace.Opens W :=
    ⟨Subtype.val ⁻¹' Φ.target, Φ.open_target.preimage continuous_subtype_val⟩
  let f : S → U × E := fun s => Φ.symm s.1.1
  have hval : ContMDiff (𝓡 (k + d)) ((𝓡 k).prod 𝓘(ℝ, E)) ∞ fun s : S => s.1.1 :=
    hemb.contMDiff.comp contMDiff_subtype_val
  have hf : ContMDiff (𝓡 (k + d)) ((𝓡 k).prod 𝓘(ℝ, E)) ∞ f :=
    hΦ'.comp_contMDiff hval fun s => s.2
  have hΦf : ∀ s : S, Φ (f s) = s.1.1 := fun s => Φ.right_inv s.2
  have hsrc : ∀ s : S, f s ∈ Φ.source := fun s => Φ.map_target s.2
  have hrange : range f = Φ.source ∩ Φ ⁻¹' W := by
    ext q
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨hsrc s, by rw [mem_preimage, hΦf]; exact s.1.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨⟨Φ q, h2⟩, Φ.map_source h1⟩, Φ.left_inv h1⟩
  have hinc : ∀ s : S, Injective (mfderiv (𝓡 (k + d)) (𝓡 (k + d)) (Subtype.val : S → W) s) :=
    fun s => (IsImmersion.of_opens S).injective_mfderiv hn s
  have hvd : ∀ s : S, MDifferentiableAt (𝓡 (k + d)) (𝓡 (k + d)) (Subtype.val : S → W) s :=
    fun s => contMDiff_subtype_val.mdifferentiableAt (n := ∞) hn
  rw [← hrange] at hcl ⊢
  refine isSubmanifoldFamily_range ?_ hcl hf (fun s => ?_) fun s => ?_
  · let g : S → Φ.target := fun s => ⟨s.1.1, s.2⟩
    have hg : IsEmbedding g :=
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict _ _
    exact IsEmbedding.subtypeVal.comp (Φ.toHomeomorphSourceTarget.symm.isEmbedding.comp hg)
  · refine injective_mfderiv_of_comp (g := Φ) (h := Subtype.val ∘ Subtype.val)
      (((hΦ _ (hsrc s)).contMDiffAt (Φ.open_source.mem_nhds (hsrc s))).mdifferentiableAt hn)
      (hf.mdifferentiableAt hn) (funext hΦf) ?_
    rw [mfderiv_comp s (hemb.contMDiff.mdifferentiableAt hn) (hvd s)]
    exact ((isImmersion_prod_iff.1 hemb.isImmersion).2 s.1).comp (hinc s)
  · have heq : (fun s : S => (f s).1) = (fun w : W => w.1.1) ∘ Subtype.val := funext fun s => by
      rw [← hfst _ (hsrc s), hΦf]
      rfl
    rw [heq, mfderiv_comp s (hsub.contMDiff.mdifferentiableAt hn) (hvd s)]
    have h1 := (FurtherNotions.MathlibLinks.isSubmersion_iff_surjective_mfderiv hn).1 hsub
    have h2 : Surjective (mfderiv (𝓡 (k + d)) (𝓡 (k + d)) (Subtype.val : S → W) s) :=
      surjective_of_injective (V := EuclideanSpace ℝ (Fin (k + d))) _ (hinc s)
    exact (h1.2 s.1).comp h2

/-- If `U'` is `U × X` for a vector space `X`, the family over `U` that ignores `X` is a smooth
family over `U'`. -/
theorem isSubmanifoldFamily_prod {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {k' : ℕ} {U' : Type} [TopologicalSpace U']
    [ChartedSpace (EuclideanSpace ℝ (Fin k')) U'] [IsManifold (𝓡 k') ∞ U']
    (hk : k' = k + Module.finrank ℝ X) (Ψ : (U × X) ≃ₘ⟮(𝓡 k).prod 𝓘(ℝ, X), 𝓡 k'⟯ U')
    {W : Set (U × E)} (hW : IsSubmanifoldFamily 𝓘(ℝ, E) k d W) :
    IsSubmanifoldFamily 𝓘(ℝ, E) k' d {q : U' × E | ((Ψ.symm q.1).1, q.2) ∈ W} := by
  obtain ⟨hcl, cs, hm, hemb, hsub⟩ := hW
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨S, _, _, _, ⟨χ⟩⟩ := exists_diffeomorph_euclideanSpace ((𝓡 (k + d)).prod 𝓘(ℝ, X))
    (n := k' + d) (by
      rw [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin, hk]
      omega) ∞ (W × X)
  let f : S → U' × E := fun s => (Ψ ((χ.symm s).1.1.1, (χ.symm s).2), (χ.symm s).1.1.2)
  have hv : ContMDiff (𝓡 (k' + d)) ((𝓡 k).prod 𝓘(ℝ, E)) ∞ fun s => (χ.symm s).1.1 :=
    hemb.contMDiff.comp (contMDiff_fst.comp χ.symm.contMDiff)
  have hx : ContMDiff (𝓡 (k' + d)) 𝓘(ℝ, X) ∞ fun s => (χ.symm s).2 :=
    contMDiff_snd.comp χ.symm.contMDiff
  have hf : ContMDiff (𝓡 (k' + d)) ((𝓡 k').prod 𝓘(ℝ, E)) ∞ f :=
    (Ψ.contMDiff.comp ((contMDiff_fst.comp hv).prodMk hx)).prodMk (contMDiff_snd.comp hv)
  have hrange : range f = {q : U' × E | ((Ψ.symm q.1).1, q.2) ∈ W} := by
    ext q
    constructor
    · rintro ⟨s, rfl⟩
      simp [f]
    · intro h
      refine ⟨χ (⟨_, h⟩, (Ψ.symm q.1).2), ?_⟩
      simp [f]
  have hcl' : IsClosed {q : U' × E | ((Ψ.symm q.1).1, q.2) ∈ W} :=
    hcl.preimage ((continuous_fst.comp (Ψ.symm.continuous.comp continuous_fst)).prodMk
      continuous_snd)
  rw [← hrange] at hcl' ⊢
  have hχ : ∀ s, MDifferentiableAt (𝓡 (k' + d)) ((𝓡 (k + d)).prod 𝓘(ℝ, X)) χ.symm s :=
    fun s => χ.symm.contMDiff.mdifferentiableAt hn
  have hχi : ∀ s, Bijective (mfderiv (𝓡 (k' + d)) ((𝓡 (k + d)).prod 𝓘(ℝ, X)) χ.symm s) :=
    fun s => (χ.symm.mfderivToContinuousLinearEquiv hn s).bijective
  refine isSubmanifoldFamily_range ?_ hcl' hf (fun s => ?_) fun s => ?_
  · let e₁ : (U × E) × X ≃ₜ (U × X) × E :=
      { toFun := fun q => ((q.1.1, q.2), q.1.2)
        invFun := fun q => ((q.1.1, q.2), q.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact ((Ψ.toHomeomorph.prodCongr (Homeomorph.refl E)).isEmbedding.comp e₁.isEmbedding).comp
      ((IsEmbedding.subtypeVal.prodMap IsEmbedding.id).comp χ.symm.toHomeomorph.isEmbedding)
  · let g : U' × E → (U × E) × X := fun q => (((Ψ.symm q.1).1, q.2), (Ψ.symm q.1).2)
    have hg : ContMDiff ((𝓡 k').prod 𝓘(ℝ, E)) (((𝓡 k).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, X)) ∞ g :=
      ((contMDiff_fst.comp (Ψ.symm.contMDiff.comp contMDiff_fst)).prodMk contMDiff_snd).prodMk
        (contMDiff_snd.comp (Ψ.symm.contMDiff.comp contMDiff_fst))
    refine injective_mfderiv_of_comp (g := g) (h := Prod.map Subtype.val id ∘ χ.symm)
      (hg.mdifferentiableAt hn) (hf.mdifferentiableAt hn)
      (funext fun s => by simp [g, f]; rfl) ?_
    have hd : MDifferentiableAt (𝓡 (k + d)) ((𝓡 k).prod 𝓘(ℝ, E)) (Subtype.val : W → U × E)
      (χ.symm s).1 := hemb.contMDiff.mdifferentiableAt hn
    rw [mfderiv_comp s (hd.prodMap' mdifferentiableAt_id) (hχ s),
      mfderiv_prodMap hd mdifferentiableAt_id, mfderiv_id]
    exact (((isImmersion_prod_iff.1 hemb.isImmersion).2 _).prodMap injective_id).comp (hχi s).1
  · have hd : MDifferentiableAt (𝓡 (k + d)) (𝓡 k) (fun w : W => w.1.1) (χ.symm s).1 :=
      hsub.contMDiff.mdifferentiableAt hn
    have hp : MDifferentiableAt ((𝓡 (k + d)).prod 𝓘(ℝ, X)) ((𝓡 k).prod 𝓘(ℝ, X))
        (Prod.map (fun w : W => w.1.1) (id : X → X)) (χ.symm s) := hd.prodMap' mdifferentiableAt_id
    rw [show (fun s => (f s).1) = Ψ ∘ (Prod.map (fun w : W => w.1.1) id ∘ χ.symm) from rfl,
      mfderiv_comp s (Ψ.contMDiff.mdifferentiableAt hn) (hp.comp s (hχ s)),
      mfderiv_comp s hp (hχ s), mfderiv_prodMap hd mdifferentiableAt_id, mfderiv_id]
    exact (Ψ.mfderivToContinuousLinearEquiv hn _).surjective.comp
      (((((FurtherNotions.MathlibLinks.isSubmersion_iff_surjective_mfderiv hn).1 hsub).2 _).prodMap
        surjective_id).comp (hχi s).2)

end ComplementaryLemmas.Scanning
