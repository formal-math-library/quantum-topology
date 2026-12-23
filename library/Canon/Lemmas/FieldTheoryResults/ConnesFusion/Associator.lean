/-
Uniqueness and naturality of the associator of Connes fusion.
-/
import Canon.Lemmas.VonNeumann.ConnesFusion.Coherence

/-!
# The associator of Connes fusion is unique and natural

Elementary triples `(ξ ⊠ η) ⊠ ζ` are total in `(X ⊠ Y) ⊠ Z`, and elementary quadruples in
`((X ⊠ Y) ⊠ Z) ⊠ W`.  So a map out of either space is determined by its values on them; in
particular the associator is the only map with its formula, and it commutes with maps of each
of the three factors.

## Main results

* `FieldTheoryResults.ConnesFusion.ext_triple`, `ext_quadruple`: totality.
* `FieldTheoryResults.ConnesFusion.associator_naturality_first`, `associator_naturality_second`,
  `associator_naturality_third`: naturality.
-/

universe u

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace FieldTheoryResults.ConnesFusion

open VonNeumannAlgebra VonNeumannAlgebra.StandardForm

variable {H K L G G' H' : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup G'] [InnerProductSpace ℂ G'] [CompleteSpace G']
  {M : VonNeumannAlgebra H} {M' : VonNeumannAlgebra H'} {N : VonNeumannAlgebra K}
  {P : VonNeumannAlgebra L} {Q : VonNeumannAlgebra G} {R : VonNeumannAlgebra G'}

section Pair

variable {S : StandardForm N} {T : StandardForm P} {X : Bimodule M N} {Y : Bimodule N P}
  (XY : RelativeTensorProduct S X Y)

/-- The bounded vector `v ↦ ξ ⊠ η v` of a fusion, made from two bounded vectors. -/
def pairVector (ξ : S.boundedVectors X) :
    T.boundedVectors Y →ₗ[ℂ] T.boundedVectors XY.toBimodule :=
  T.boundedVectorsComp (XY.creation ξ) (XY.creation_comp_right ξ)

/-- The values of `pairVector`. -/
@[simp] theorem pairVector_apply (ξ : S.boundedVectors X) (η : T.boundedVectors Y) (v : T.space) :
    (pairVector XY ξ η).1 v = XY.tmul ξ (η.1 v) := rfl

/-- A linear map on bounded vectors of a fusion that carries uniformly bounded, pointwise null
families to null families is zero as soon as it is zero on all pair vectors. -/
theorem eq_zero_of_pairVector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : T.boundedVectors XY.toBimodule →ₗ[ℂ] E)
    (hf : ∀ {α : Type u} {l : Filter α} (d : α → T.boundedVectors XY.toBimodule) (r : ℝ),
      (∀ a, ‖(d a).1‖ ≤ r) → (∀ v, Tendsto (fun a => (d a).1 v) l (𝓝 0)) →
        Tendsto (fun a => f (d a)) l (𝓝 0))
    (h : ∀ ξ η, f (pairVector XY ξ η) = 0) : f = 0 := by
  refine LinearMap.ext fun θ => ?_
  obtain ⟨α, l, hl, d, hd, hdn, hd0⟩ := XY.exists_approx θ
  have hzero : ∀ a, f (d a) = 0 := fun a => by
    refine LinearMap.mem_ker.1 ((Submodule.span_le.2 ?_ : _ ≤ LinearMap.ker f) (hd a))
    rintro _ ⟨ξ, η, rfl⟩
    exact LinearMap.mem_ker.2 (h ξ η)
  have hlim := hf (fun a => d a - θ) _ hdn hd0
  simp only [map_sub, hzero, zero_sub] at hlim
  simpa using (tendsto_nhds_unique tendsto_const_nhds hlim : -f θ = 0)

end Pair

variable {S : StandardForm N} {T : StandardForm P} {U : StandardForm Q}
  {X : Bimodule M N} {Y : Bimodule N P} {Z : Bimodule P Q}
  {XY : RelativeTensorProduct S X Y} (XY_Z : RelativeTensorProduct T XY.toBimodule Z)

/-- **Totality of elementary triples.** Maps out of `(X ⊠ Y) ⊠ Z` that agree on all
`(ξ ⊠ η) ⊠ ζ` are equal. -/
theorem ext_triple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : XY_Z.toBimodule.space →L[ℂ] E}
    (h : ∀ ξ η ζ, A (XY_Z.tmul (pairVector XY ξ η) ζ) = B (XY_Z.tmul (pairVector XY ξ η) ζ)) :
    A = B := by
  refine XY_Z.ext_tmul fun θ ζ => sub_eq_zero.1 ?_
  have hz : ((A - B : XY_Z.toBimodule.space →L[ℂ] E) : XY_Z.toBimodule.space →ₗ[ℂ] E) ∘ₗ
      XY_Z.tmulₗ.flip ζ = 0 :=
    eq_zero_of_pairVector XY _
      (fun d r hr hd => by
        have h0 := ((A - B).continuous.tendsto _).comp (XY_Z.tendsto_tmul_zero d hr hd ζ)
        rw [map_zero] at h0
        exact h0)
      fun ξ η => sub_eq_zero.2 (h ξ η ζ)
  exact LinearMap.congr_fun hz θ

variable {W : Bimodule Q R} (XY_Z_W : RelativeTensorProduct U XY_Z.toBimodule W)

/-- **Totality of elementary quadruples.** Maps out of `((X ⊠ Y) ⊠ Z) ⊠ W` that agree on all
`((ξ ⊠ η) ⊠ ζ) ⊠ w` are equal. -/
theorem ext_quadruple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : XY_Z_W.toBimodule.space →L[ℂ] E}
    (h : ∀ ξ η (ζ : U.boundedVectors Z) w,
      A (XY_Z_W.tmul (pairVector XY_Z (pairVector XY ξ η) ζ) w) =
        B (XY_Z_W.tmul (pairVector XY_Z (pairVector XY ξ η) ζ) w)) :
    A = B := by
  refine ext_triple XY_Z_W fun θ ζ w => sub_eq_zero.1 ?_
  let g : T.boundedVectors XY.toBimodule →ₗ[ℂ] U.boundedVectors XY_Z.toBimodule :=
    { toFun := fun θ => pairVector XY_Z θ ζ
      map_add' := fun a b => Subtype.ext (ContinuousLinearMap.ext fun v =>
        XY_Z.add_tmul a b (ζ.1 v))
      map_smul' := fun c a => Subtype.ext (ContinuousLinearMap.ext fun v =>
        XY_Z.smul_tmul c a (ζ.1 v)) }
  have hz : ((A - B : XY_Z_W.toBimodule.space →L[ℂ] E) : XY_Z_W.toBimodule.space →ₗ[ℂ] E) ∘ₗ
      (XY_Z_W.tmulₗ.flip w ∘ₗ g) = 0 :=
    eq_zero_of_pairVector XY _
      (fun {α l} d r hr hd => by
        have hn : ∀ a, ‖(g (d a)).1‖ ≤ |r| * ‖ζ.1‖ := fun a =>
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
            refine (XY_Z.norm_tmul_le (d a) (ζ.1 v)).trans ?_
            rw [mul_assoc]
            exact mul_le_mul ((hr a).trans (le_abs_self r)) (ζ.1.le_opNorm v) (norm_nonneg _)
              (abs_nonneg r)
        have h1 := XY_Z_W.tendsto_tmul_zero (fun a => g (d a)) hn
          (fun v => XY_Z.tendsto_tmul_zero d hr hd (ζ.1 v)) w
        have h0 := ((A - B).continuous.tendsto _).comp h1
        rw [map_zero] at h0
        exact h0)
      fun ξ η => sub_eq_zero.2 (h ξ η ζ w)
  exact LinearMap.congr_fun hz θ

section Naturality

variable {YZ : RelativeTensorProduct T Y Z} {X_YZ : RelativeTensorProduct S X YZ.toBimodule}
  {a : XY_Z.toBimodule.space →L[ℂ] X_YZ.toBimodule.space}
  (ha : ∀ ξ η ζ, a (XY_Z.tmul (pairVector XY ξ η) ζ) = X_YZ.tmul ξ (YZ.tmul η ζ))

include ha

/-- The associator commutes with maps of the first factor. -/
theorem associator_naturality_first {X' : Bimodule M' N} {XY' : RelativeTensorProduct S X' Y}
    {XY'_Z : RelativeTensorProduct T XY'.toBimodule Z}
    {X'_YZ : RelativeTensorProduct S X' YZ.toBimodule}
    {a' : XY'_Z.toBimodule.space →L[ℂ] X'_YZ.toBimodule.space}
    (ha' : ∀ ξ η ζ, a' (XY'_Z.tmul (pairVector XY' ξ η) ζ) = X'_YZ.tmul ξ (YZ.tmul η ζ))
    (f : X.space →L[ℂ] X'.space) (hf : ∀ y, f ∘L (X.right y).unop = (X'.right y).unop ∘L f)
    (hf' : ∀ z, XY.mapFirst XY' f hf ∘L (XY.toBimodule.right z).unop =
      (XY'.toBimodule.right z).unop ∘L XY.mapFirst XY' f hf) :
    a' ∘L XY_Z.mapFirst XY'_Z (XY.mapFirst XY' f hf) hf' =
      X_YZ.mapFirst X'_YZ f hf ∘L a :=
  ext_triple XY_Z fun ξ η ζ => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      RelativeTensorProduct.mapFirst_tmul, ha, RelativeTensorProduct.mapFirst_tmul]
    refine Eq.trans (congrArg (fun θ => a' (XY'_Z.tmul θ ζ)) ?_) (ha' _ η ζ)
    exact Subtype.ext (ContinuousLinearMap.ext fun v => XY.mapFirst_tmul XY' f hf ξ (η.1 v))

/-- The associator commutes with maps of the second factor. -/
theorem associator_naturality_second {Y' : Bimodule N P} {XY' : RelativeTensorProduct S X Y'}
    {XY'_Z : RelativeTensorProduct T XY'.toBimodule Z}
    {YZ' : RelativeTensorProduct T Y' Z}
    {X_YZ' : RelativeTensorProduct S X YZ'.toBimodule}
    {a' : XY'_Z.toBimodule.space →L[ℂ] X_YZ'.toBimodule.space}
    (ha' : ∀ ξ η ζ, a' (XY'_Z.tmul (pairVector XY' ξ η) ζ) = X_YZ'.tmul ξ (YZ'.tmul η ζ))
    (g : Y.space →L[ℂ] Y'.space) (hgl : ∀ n, g ∘L Y.left n = Y'.left n ∘L g)
    (hgr : ∀ z, g ∘L (Y.right z).unop = (Y'.right z).unop ∘L g)
    (hg' : ∀ z, XY.mapSecond XY' g hgl ∘L (XY.toBimodule.right z).unop =
      (XY'.toBimodule.right z).unop ∘L XY.mapSecond XY' g hgl)
    (hg'' : ∀ n, YZ.mapFirst YZ' g hgr ∘L YZ.toBimodule.left n =
      YZ'.toBimodule.left n ∘L YZ.mapFirst YZ' g hgr) :
    a' ∘L XY_Z.mapFirst XY'_Z (XY.mapSecond XY' g hgl) hg' =
      X_YZ.mapSecond X_YZ' (YZ.mapFirst YZ' g hgr) hg'' ∘L a :=
  ext_triple XY_Z fun ξ η ζ => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      RelativeTensorProduct.mapFirst_tmul, ha, RelativeTensorProduct.mapSecond_tmul,
      RelativeTensorProduct.mapFirst_tmul]
    refine Eq.trans (congrArg (fun θ => a' (XY'_Z.tmul θ ζ)) ?_) (ha' ξ _ ζ)
    exact Subtype.ext (ContinuousLinearMap.ext fun v => XY.mapSecond_tmul XY' g hgl ξ (η.1 v))

/-- The associator commutes with maps of the third factor. -/
theorem associator_naturality_third {Z' : Bimodule P R}
    {XY_Z' : RelativeTensorProduct T XY.toBimodule Z'}
    {YZ' : RelativeTensorProduct T Y Z'}
    {X_YZ' : RelativeTensorProduct S X YZ'.toBimodule}
    {a' : XY_Z'.toBimodule.space →L[ℂ] X_YZ'.toBimodule.space}
    (ha' : ∀ ξ η ζ, a' (XY_Z'.tmul (pairVector XY ξ η) ζ) = X_YZ'.tmul ξ (YZ'.tmul η ζ))
    (h : Z.space →L[ℂ] Z'.space) (hl : ∀ p, h ∘L Z.left p = Z'.left p ∘L h)
    (hl' : ∀ n, YZ.mapSecond YZ' h hl ∘L YZ.toBimodule.left n =
      YZ'.toBimodule.left n ∘L YZ.mapSecond YZ' h hl) :
    a' ∘L XY_Z.mapSecond XY_Z' h hl =
      X_YZ.mapSecond X_YZ' (YZ.mapSecond YZ' h hl) hl' ∘L a :=
  ext_triple XY_Z fun ξ η ζ => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      RelativeTensorProduct.mapSecond_tmul, ha', ha, RelativeTensorProduct.mapSecond_tmul,
      RelativeTensorProduct.mapSecond_tmul]

end Naturality

/-- The associator as a unique map: exactly one map has the formula on elementary triples, and it
is an isometric isomorphism of bimodules. -/
theorem exists_unique_associator (YZ : RelativeTensorProduct T Y Z)
    (X_YZ : RelativeTensorProduct S X YZ.toBimodule) :
    ∃ i : XY_Z.toBimodule ≅ X_YZ.toBimodule, (∀ v, ‖i.hom.toCLM v‖ = ‖v‖) ∧
      (∀ ξ η ζ, i.hom.toCLM (XY_Z.tmul (pairVector XY ξ η) ζ) = X_YZ.tmul ξ (YZ.tmul η ζ)) ∧
      ∀ a : XY_Z.toBimodule.space →L[ℂ] X_YZ.toBimodule.space,
        (∀ ξ η ζ, a (XY_Z.tmul (pairVector XY ξ η) ζ) = X_YZ.tmul ξ (YZ.tmul η ζ)) →
          a = i.hom.toCLM := by
  obtain ⟨i, hi, hi'⟩ := XY.exists_associator XY_Z YZ X_YZ
  have h : ∀ ξ η ζ, i.hom.toCLM (XY_Z.tmul (pairVector XY ξ η) ζ) =
      X_YZ.tmul ξ (YZ.tmul η ζ) :=
    fun ξ η ζ => hi' ξ η _ ζ fun v => rfl
  exact ⟨i, hi, h, fun a ha => ext_triple XY_Z fun ξ η ζ => (ha ξ η ζ).trans (h ξ η ζ).symm⟩

end FieldTheoryResults.ConnesFusion
