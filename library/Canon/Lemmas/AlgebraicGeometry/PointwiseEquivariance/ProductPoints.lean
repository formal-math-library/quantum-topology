import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.SectionValue

/-!
# Points of a product separate functions

If the points of two affine schemes over a field separate functions, then so do the points of their
product.
-/

universe u

open CategoryTheory Limits

noncomputable section

/-- In a pushout of rings, the base change of a ring is a base change map. -/
theorem CommRingCat.isBaseChangeMap_of_isPushout {R S R' S' : CommRingCat.{u}} {φ : R ⟶ S}
    {θ : R ⟶ R'} {ι : S ⟶ S'} {ψ : R' ⟶ S'} (h : IsPushout φ θ ι ψ) :
    letI := Module.compHom R' θ.hom
    letI := Module.compHom S' ι.hom
    φ.hom.IsBaseChangeMap (ψ.hom : R' →+ S') :=
  isBaseChangeMap_comp_of_isPushout h
    { map_smul := map_mul ψ.hom
      existsUnique := fun P _ _ v hv => ⟨LinearMap.toSpanSingleton S' P (v 1), fun x => by
        change ψ.hom x • v 1 = v x
        rw [← hv, smul_eq_mul, mul_one], fun w hw => LinearMap.ext_ring (by
        rw [LinearMap.toSpanSingleton_apply, one_smul, ← hw 1]
        exact congrArg w (map_one ψ.hom).symm)⟩ }

namespace AlgebraicGeometry.Scheme

/-- **Points of a product separate functions.** -/
theorem eq_zero_of_pairs {S G H Z : Scheme.{u}} {q : Z ⟶ G} {p : Z ⟶ H} {a : G ⟶ S} {b : H ⟶ S}
    (hZ : IsPullback q p a b) [IsAffine S] [IsAffine G] [IsAffine H] (hS : IsField Γ(S, ⊤))
    {ι κ : Type*} {x : ι → (S ⟶ G)} (hx : ∀ f, (∀ i, (x i).appTop f = 0) → f = 0)
    {y : κ → (S ⟶ H)} (hy : ∀ f, (∀ k, (y k).appTop f = 0) → f = 0) (hxa : ∀ i, x i ≫ a = 𝟙 S)
    {z : ι → κ → (S ⟶ Z)} (hq : ∀ i k, z i k ≫ q = x i) (hp : ∀ i k, z i k ≫ p = y k)
    (hyb : ∀ k, y k ≫ b = 𝟙 S)
    {f : Γ(Z, ⊤)} (hf : ∀ i k, (z i k).appTop f = 0) : f = 0 := by
  let s (i : ι) : H ⟶ Z := hZ.lift (b ≫ x i) (𝟙 H) (by rw [Category.assoc, hxa, Category.comp_id,
    Category.id_comp])
  have hs (i : ι) (k : κ) : y k ≫ s i = z i k := hZ.hom_ext (by simp [s, hq, reassoc_of% hyb])
    (by simp [s, hp])
  have hu := CommRingCat.isBaseChangeMap_of_isPushout (isPushout_appTop_of_isPullback hZ)
  let := Module.compHom Γ(H, ⊤) b.appTop.hom
  let := Module.compHom Γ(Z, ⊤) q.appTop.hom
  refine hu.eq_zero_of_points hS (χ := fun i => (x i).appTop.hom) hx
    (ev := fun i => ((s i).appTop.hom : Γ(Z, ⊤) →+ Γ(H, ⊤))) (fun i r y => ?_) (fun i x => ?_)
    fun i => hy _ fun k => ?_
  · change (s i).appTop (q.appTop r * y) = b.appTop ((x i).appTop r) * (s i).appTop y
    rw [map_mul]
    congr 1
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      ← Scheme.Hom.comp_appTop, hZ.lift_fst]
  · change (s i).appTop (p.appTop x) = x
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hZ.lift_snd, Scheme.Hom.id_appTop]
    rfl
  · change (y k).appTop ((s i).appTop f) = 0
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hs, hf]

end AlgebraicGeometry.Scheme
