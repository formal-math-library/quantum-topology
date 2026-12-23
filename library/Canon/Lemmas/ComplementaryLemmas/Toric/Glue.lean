import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Gluing schemes along charts

## Main results

* `exists_glue`: morphisms from the charts of a scheme to a separated scheme glue if they agree on a
  dense open part.
* `hom_ext_of_charts`: morphisms are determined by their restrictions to the charts.
* `isOpenImmersion_of_isLimit`: a finite product of open immersions is an open immersion.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComplementaryLemmas.Toric

variable {S : Scheme.{u}}

/-- An open part of a scheme in which a dense set lies is met densely. -/
theorem isDominant_of_comp {T P W : Scheme.{u}} (s : T ⟶ P) (j : P ⟶ W) [IsOpenImmersion j]
    [IsDominant (s ≫ j)] : IsDominant s := by
  refine ⟨((s ≫ j).denseRange.preimage j.isOpenEmbedding.isOpenMap).mono ?_⟩
  rintro x ⟨y, hy⟩
  refine ⟨y, j.isOpenEmbedding.injective ?_⟩
  rwa [Scheme.Hom.comp_apply] at hy

/-- **Gluing morphisms which agree generically**: morphisms from the charts of `X` to a separated
scheme `Y` glue if they agree on a dense open part. -/
theorem exists_glue {X Y : Over S} [IsSeparated Y.hom] {ι : Type*} {W : ι → Over S}
    [∀ i, IsReduced (W i).left] (a : ∀ i, W i ⟶ X) [∀ i, IsOpenImmersion (a i).left]
    (ha : ∀ x : X.left, ∃ i y, (a i).left y = x) (b : ∀ i, W i ⟶ Y)
    {T : Scheme.{u}} (t : ∀ i, T ⟶ (W i).left) [∀ i, IsDominant (t i)]
    (hta : ∀ i j, t i ≫ (a i).left = t j ≫ (a j).left)
    (htb : ∀ i j, t i ≫ (b i).left = t j ≫ (b j).left) :
    ∃ f : X ⟶ Y, ∀ i, a i ≫ f = b i := by
  let 𝒰 : X.left.OpenCover := .mkOfCovers ι (fun i => (W i).left) (fun i => (a i).left) ha
  have h : ∀ i j, pullback.fst (a i).left (a j).left ≫ (b i).left =
      pullback.snd (a i).left (a j).left ≫ (b j).left := fun i j => by
    have : IsReduced (pullback (a i).left (a j).left) :=
      isReduced_of_isOpenImmersion (pullback.fst (a i).left (a j).left)
    have : IsDominant (pullback.lift (t i) (t j) (hta i j) ≫
        pullback.fst (a i).left (a j).left) := by
      rw [pullback.lift_fst]
      infer_instance
    have := isDominant_of_comp (pullback.lift (t i) (t j) (hta i j))
      (pullback.fst (a i).left (a j).left)
    refine ext_of_isDominant_of_isSeparated Y.hom ?_ (pullback.lift (t i) (t j) (hta i j)) ?_
    · rw [Category.assoc, Category.assoc, Over.w, Over.w, ← Over.w (a i), ← Over.w (a j),
        pullback.condition_assoc]
    · rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, htb]
  have hf : ∀ i, (a i).left ≫ 𝒰.glueMorphisms (fun i => (b i).left) h = (b i).left :=
    𝒰.ι_glueMorphisms _ h
  refine ⟨Over.homMk (𝒰.glueMorphisms (fun i => (b i).left) h) (𝒰.hom_ext _ _ fun i => ?_),
    fun i => Over.OverMorphism.ext (hf i)⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y.hom) (hf i)).trans
    ((Over.w (b i)).trans (Over.w (a i)).symm))

/-- Morphisms are determined by their restrictions to the charts. -/
theorem hom_ext_of_charts {X Y : Over S} {ι : Type*} {W : ι → Over S} (a : ∀ i, W i ⟶ X)
    [∀ i, IsOpenImmersion (a i).left] (ha : ∀ x : X.left, ∃ i y, (a i).left y = x) {f g : X ⟶ Y}
    (h : ∀ i, a i ≫ f = a i ≫ g) : f = g :=
  Over.OverMorphism.ext (Scheme.Cover.hom_ext
    (.mkOfCovers ι (fun i => (W i).left) (fun i => (a i).left) ha : X.left.OpenCover) _ _
    fun i => congrArg CommaMorphism.left (h i))

/-- **A finite product of open immersions is an open immersion**, and its image consists of the
points all whose components lie in the images. -/
theorem isOpenImmersion_of_isLimit {J : Type*} [Finite J] {P U : J → Over S} {c : Fan P}
    {c' : Fan U} (hc : IsLimit c) (hc' : IsLimit c') (j : ∀ i, U i ⟶ P i) [∀ i, IsOpenImmersion (j i).left]
    (φ : c'.pt ⟶ c.pt) (hφ : ∀ i, φ ≫ c.proj i = c'.proj i ≫ j i) :
    IsOpenImmersion φ.left ∧
      ∀ x : c.pt.left, (∀ i, ∃ y, (j i).left y = (c.proj i).left x) → ∃ y, φ.left y = x := by
  have hmono (i : J) : Mono (j i) := Over.mono_of_mono_left _
  let V : c.pt.left.Opens := ⟨⋂ i, (c.proj i).left ⁻¹' (j i).left.opensRange,
    isOpen_iInter_of_finite fun i =>
      (j i).left.opensRange.isOpen.preimage (c.proj i).left.continuous⟩
  have hV (i : J) : Set.range (V.ι ≫ (c.proj i).left) ⊆ Set.range (j i).left := by
    rintro _ ⟨x, rfl⟩
    exact Set.mem_iInter.1 x.2 i
  let ι : Over.mk (V.ι ≫ c.pt.hom) ⟶ c.pt := Over.homMk V.ι
  let l (i : J) : Over.mk (V.ι ≫ c.pt.hom) ⟶ U i :=
    Over.homMk (IsOpenImmersion.lift (j i).left (V.ι ≫ (c.proj i).left) (hV i)) (by
      rw [← Over.w (j i), IsOpenImmersion.lift_fac_assoc, Category.assoc, Over.w]
      rfl)
  have hl (i : J) : l i ≫ j i = ι ≫ c.proj i :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ (hV i))
  let ψ : Over.mk (V.ι ≫ c.pt.hom) ⟶ c'.pt := Fan.IsLimit.lift hc' l
  have hψ : ψ ≫ φ = ι := Fan.IsLimit.hom_ext hc _ _ fun i => by
    rw [Category.assoc, hφ, ← Category.assoc, Fan.IsLimit.fac, hl]
  have hφV : Set.range φ.left ⊆ Set.range V.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact Set.mem_iInter.2 fun i => ⟨(c'.proj i).left y, by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Over.comp_left, ← Over.comp_left, hφ]⟩
  let φ' : c'.pt ⟶ Over.mk (V.ι ≫ c.pt.hom) :=
    Over.homMk (IsOpenImmersion.lift V.ι φ.left hφV)
      ((IsOpenImmersion.lift_fac_assoc V.ι φ.left hφV c.pt.hom).trans (Over.w φ))
  have hφ' : φ' ≫ ι = φ := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hφV)
  have h1 : φ' ≫ ψ = 𝟙 _ := Fan.IsLimit.hom_ext hc' _ _ fun i => by
    have hi : ψ ≫ c'.proj i = l i := Fan.IsLimit.fac hc' l i
    rw [← cancel_mono (j i), Category.assoc φ', hi, Category.assoc, hl, ← Category.assoc, hφ', hφ,
      Category.id_comp]
  have hι : Mono ι := Over.mono_of_mono_left _
  have h2 : ψ ≫ φ' = 𝟙 _ := by rw [← cancel_mono ι, Category.assoc, hφ', hψ, Category.id_comp]
  have : IsIso φ' := ⟨ψ, h1, h2⟩
  have : IsIso φ'.left := inferInstanceAs (IsIso ((Over.forget S).map φ'))
  refine ⟨hφ' ▸ inferInstanceAs (IsOpenImmersion (φ'.left ≫ V.ι)), fun x hx => ?_⟩
  have hx' : x ∈ V := Set.mem_iInter.2 hx
  exact ⟨ψ.left ⟨x, hx'⟩, congrArg (fun f => f.left ⟨x, hx'⟩) hψ⟩

end ComplementaryLemmas.Toric
