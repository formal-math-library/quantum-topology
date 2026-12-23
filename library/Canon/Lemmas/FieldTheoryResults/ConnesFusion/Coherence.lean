/-
Pentagon and triangle for Connes fusion.
-/
import Canon.Lemmas.FieldTheoryResults.ConnesFusion.Associator

/-!
# Coherence of Connes fusion

The associators and unitors of Connes fusion, given by their formulas on elementary tensors,
satisfy the pentagon and the triangle, the unitors are natural, and the two unitors of
`L²(N) ⊠ L²(N)` coincide.

## Main results

* `FieldTheoryResults.ConnesFusion.pentagon`, `triangle`: the two coherence laws.
* `FieldTheoryResults.ConnesFusion.leftUnitor_eq_rightUnitor`: the two unitors on `L²(N) ⊠ L²(N)`.
-/

universe u

open scoped InnerProductSpace

noncomputable section

namespace FieldTheoryResults.ConnesFusion

open VonNeumannAlgebra VonNeumannAlgebra.StandardForm

variable {H H' K L G G' : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup G'] [InnerProductSpace ℂ G'] [CompleteSpace G']
  {M : VonNeumannAlgebra H} {M' : VonNeumannAlgebra H'} {N : VonNeumannAlgebra K}
  {P : VonNeumannAlgebra L} {Q : VonNeumannAlgebra G} {R : VonNeumannAlgebra G'}
  {S : StandardForm N} {T : StandardForm P} {U : StandardForm Q}

/-- A bounded vector of the standard bimodule is the left action of an element of the algebra. -/
theorem exists_rep_eq (η : S.boundedVectors S.toBimodule) :
    ∃ x : N.toStarSubalgebra, S.rep x = η.1 := by
  refine S.mem_range_rep η.1 (Set.mem_centralizer_iff.2 fun z hz => ?_)
  obtain ⟨y, rfl⟩ := (S.mem_commutant z).1 hz
  exact (mem_boundedVectors.1 η.2 y).symm

section Pentagon

variable {X : Bimodule M N} {Y : Bimodule N P} {Z : Bimodule P Q} {W : Bimodule Q R}

/-- **Pentagon.** The two composites of associators from `((X ⊠ Y) ⊠ Z) ⊠ W` to
`X ⊠ (Y ⊠ (Z ⊠ W))` agree. -/
theorem pentagon {XY : RelativeTensorProduct S X Y} {YZ : RelativeTensorProduct T Y Z}
    {ZW : RelativeTensorProduct U Z W} {XY_Z : RelativeTensorProduct T XY.toBimodule Z}
    {X_YZ : RelativeTensorProduct S X YZ.toBimodule}
    {XY_ZW : RelativeTensorProduct T XY.toBimodule ZW.toBimodule}
    {YZ_W : RelativeTensorProduct U YZ.toBimodule W}
    {Y_ZW : RelativeTensorProduct T Y ZW.toBimodule}
    {XY_Z_W : RelativeTensorProduct U XY_Z.toBimodule W}
    {X_YZ_W : RelativeTensorProduct U X_YZ.toBimodule W}
    {X_YZW : RelativeTensorProduct S X YZ_W.toBimodule}
    {X_Y_ZW : RelativeTensorProduct S X Y_ZW.toBimodule}
    {a₁ : XY_Z_W.toBimodule.space →L[ℂ] XY_ZW.toBimodule.space}
    (ha₁ : ∀ θ ζ w, a₁ (XY_Z_W.tmul (pairVector XY_Z θ ζ) w) = XY_ZW.tmul θ (ZW.tmul ζ w))
    {a₂ : XY_ZW.toBimodule.space →L[ℂ] X_Y_ZW.toBimodule.space}
    (ha₂ : ∀ ξ η z, a₂ (XY_ZW.tmul (pairVector XY ξ η) z) = X_Y_ZW.tmul ξ (Y_ZW.tmul η z))
    {b : XY_Z.toBimodule.space →L[ℂ] X_YZ.toBimodule.space}
    (hb : ∀ ξ η ζ, b (XY_Z.tmul (pairVector XY ξ η) ζ) = X_YZ.tmul ξ (YZ.tmul η ζ))
    (hbr : ∀ y, b ∘L (XY_Z.toBimodule.right y).unop = (X_YZ.toBimodule.right y).unop ∘L b)
    {b₂ : X_YZ_W.toBimodule.space →L[ℂ] X_YZW.toBimodule.space}
    (hb₂ : ∀ ξ θ w, b₂ (X_YZ_W.tmul (pairVector X_YZ ξ θ) w) = X_YZW.tmul ξ (YZ_W.tmul θ w))
    {c : YZ_W.toBimodule.space →L[ℂ] Y_ZW.toBimodule.space}
    (hc : ∀ η ζ w, c (YZ_W.tmul (pairVector YZ η ζ) w) = Y_ZW.tmul η (ZW.tmul ζ w))
    (hcl : ∀ n, c ∘L YZ_W.toBimodule.left n = Y_ZW.toBimodule.left n ∘L c) :
    a₂ ∘L a₁ = X_YZW.mapSecond X_Y_ZW c hcl ∘L b₂ ∘L XY_Z_W.mapFirst X_YZ_W b hbr :=
  ext_quadruple XY_Z XY_Z_W fun ξ η ζ w => by
    simp only [ContinuousLinearMap.comp_apply]
    rw [ha₁, ha₂, RelativeTensorProduct.mapFirst_tmul]
    have h : U.boundedVectorsComp b hbr (pairVector XY_Z (pairVector XY ξ η) ζ) =
        pairVector X_YZ ξ (pairVector YZ η ζ) :=
      Subtype.ext (ContinuousLinearMap.ext fun v => hb ξ η (ζ.1 v))
    rw [h, hb₂, RelativeTensorProduct.mapSecond_tmul, hc]

end Pentagon

section Triangle

variable {X : Bimodule M N} {Y : Bimodule N P}

/-- **Triangle.** The associator followed by the left unitor inside is the right unitor outside. -/
theorem triangle {XN : RelativeTensorProduct S X S.toBimodule}
    {NY : RelativeTensorProduct S S.toBimodule Y}
    {XN_Y : RelativeTensorProduct S XN.toBimodule Y}
    {X_NY : RelativeTensorProduct S X NY.toBimodule} {XY : RelativeTensorProduct S X Y}
    {a : XN_Y.toBimodule.space →L[ℂ] X_NY.toBimodule.space}
    (ha : ∀ ξ η ζ, a (XN_Y.tmul (pairVector XN ξ η) ζ) = X_NY.tmul ξ (NY.tmul η ζ))
    {ρ : XN.toBimodule.space →L[ℂ] X.space} (hρ : ∀ ξ v, ρ (XN.tmul ξ v) = ξ.1 v)
    (hρr : ∀ y, ρ ∘L (XN.toBimodule.right y).unop = (X.right y).unop ∘L ρ)
    {l : NY.toBimodule.space →L[ℂ] Y.space}
    (hl : ∀ (η : S.boundedVectors S.toBimodule) (x : N.toStarSubalgebra) y,
      S.rep x = η.1 → l (NY.tmul η y) = Y.left x y)
    (hll : ∀ n, l ∘L NY.toBimodule.left n = Y.left n ∘L l) :
    X_NY.mapSecond XY l hll ∘L a = XN_Y.mapFirst XY ρ hρr :=
  ext_triple XN_Y fun ξ η ζ => by
    obtain ⟨x, hx⟩ := exists_rep_eq η
    simp only [ContinuousLinearMap.comp_apply]
    rw [ha, RelativeTensorProduct.mapSecond_tmul, RelativeTensorProduct.mapFirst_tmul,
      hl η x ζ hx]
    refine (XY.tmul_balanced ξ _ x ζ (ContinuousLinearMap.ext fun v => ?_)).symm
    show ρ (XN.tmul ξ (η.1 v)) = ξ.1 (S.rep x v)
    rw [hρ, hx]
    rfl

/-- The left unitor commutes with maps of the second factor. -/
theorem leftUnitor_naturality {Y' : Bimodule N Q} {NY : RelativeTensorProduct S S.toBimodule Y}
    {NY' : RelativeTensorProduct S S.toBimodule Y'}
    {l : NY.toBimodule.space →L[ℂ] Y.space}
    (hl : ∀ (η : S.boundedVectors S.toBimodule) (x : N.toStarSubalgebra) y,
      S.rep x = η.1 → l (NY.tmul η y) = Y.left x y)
    {l' : NY'.toBimodule.space →L[ℂ] Y'.space}
    (hl' : ∀ (η : S.boundedVectors S.toBimodule) (x : N.toStarSubalgebra) y,
      S.rep x = η.1 → l' (NY'.tmul η y) = Y'.left x y)
    (g : Y.space →L[ℂ] Y'.space) (hg : ∀ n, g ∘L Y.left n = Y'.left n ∘L g) :
    l' ∘L NY.mapSecond NY' g hg = g ∘L l :=
  NY.ext_tmul fun η y => by
    obtain ⟨x, hx⟩ := exists_rep_eq η
    simp only [ContinuousLinearMap.comp_apply]
    rw [RelativeTensorProduct.mapSecond_tmul, hl' η x _ hx, hl η x _ hx]
    exact (DFunLike.congr_fun (hg x) y).symm

/-- The right unitor commutes with maps of the first factor. -/
theorem rightUnitor_naturality {X' : Bimodule M' N}
    {XN : RelativeTensorProduct S X S.toBimodule}
    {XN' : RelativeTensorProduct S X' S.toBimodule}
    {ρ : XN.toBimodule.space →L[ℂ] X.space} (hρ : ∀ ξ v, ρ (XN.tmul ξ v) = ξ.1 v)
    {ρ' : XN'.toBimodule.space →L[ℂ] X'.space} (hρ' : ∀ ξ v, ρ' (XN'.tmul ξ v) = ξ.1 v)
    (f : X.space →L[ℂ] X'.space) (hf : ∀ y, f ∘L (X.right y).unop = (X'.right y).unop ∘L f) :
    ρ' ∘L XN.mapFirst XN' f hf = f ∘L ρ :=
  XN.ext_tmul fun ξ v => by
    simp only [ContinuousLinearMap.comp_apply, RelativeTensorProduct.mapFirst_tmul, hρ, hρ']
    rfl

/-- On `L²(N) ⊠ L²(N)` the left and the right unitor are the same map. -/
theorem leftUnitor_eq_rightUnitor {NN : RelativeTensorProduct S S.toBimodule S.toBimodule}
    {l : NN.toBimodule.space →L[ℂ] S.space}
    (hl : ∀ (η : S.boundedVectors S.toBimodule) (x : N.toStarSubalgebra) y,
      S.rep x = η.1 → l (NN.tmul η y) = S.rep x y)
    {ρ : NN.toBimodule.space →L[ℂ] S.space} (hρ : ∀ ξ v, ρ (NN.tmul ξ v) = ξ.1 v) :
    l = ρ :=
  NN.ext_tmul fun η y => by
    obtain ⟨x, hx⟩ := exists_rep_eq η
    rw [hl η x y hx, hρ, ← hx]
    rfl

end Triangle

end FieldTheoryResults.ConnesFusion
