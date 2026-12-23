import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# Points and charts of a projective spectrum over a ring

## Main definitions

* `projOver 𝒜`: the projective spectrum of a graded algebra over `k`, as a scheme over `k`.

## Main results

* `specMap_awayι_eq`: a homomorphism from the graded ring which makes `f` and `g` invertible gives
  the same morphism in the charts of `f` and of `g`.
* `exists_chart`: the chart of `f`, as a scheme over `k`.
-/

universe u

open CategoryTheory AlgebraicGeometry HomogeneousLocalization Opposite

namespace ComplementaryLemmas.Toric

section Points

variable {σ : Type*} {A B : Type u} [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] (Φ : A →+* B) {f g : A} {m n : ℕ}

/-- A ring homomorphism which makes `f` invertible extends to the fractions `a / f ^ i` of degree
zero. -/
theorem exists_away_hom (hf : f ∈ 𝒜 m) (hu : IsUnit (Φ f)) : ∃ ψ : Away 𝒜 f →+* B,
    ∀ i a (ha : a ∈ 𝒜 (i • m)), ψ (Away.mk 𝒜 hf i a ha) * Φ f ^ i = Φ a := by
  refine ⟨(IsLocalization.Away.lift (S := Localization.Away f) f hu).comp
    (algebraMap (Away 𝒜 f) (Localization.Away f)), fun i a ha => ?_⟩
  have h : (Away.mk 𝒜 hf i a ha).val * algebraMap A _ (f ^ i) = algebraMap A _ a := by
    rw [Away.val_mk, Localization.mk_eq_mk', IsLocalization.mk'_spec]
  have h1 := congrArg (IsLocalization.Away.lift (S := Localization.Away f) f hu) h
  rwa [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, map_pow] at h1

variable {Φ}

/-- **Points of a projective spectrum**: a ring homomorphism from a graded ring which makes `f` and
`g` invertible gives one morphism, whether computed in the chart of `f` or in that of `g`. -/
theorem specMap_awayι_eq (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hfu : IsUnit (Φ f)) (hgu : IsUnit (Φ g)) {ψ : Away 𝒜 f →+* B} {χ : Away 𝒜 g →+* B}
    (hψ : ∀ i a (ha : a ∈ 𝒜 (i • m)), ψ (Away.mk 𝒜 hf i a ha) * Φ f ^ i = Φ a)
    (hχ : ∀ i a (ha : a ∈ 𝒜 (i • n)), χ (Away.mk 𝒜 hg i a ha) * Φ g ^ i = Φ a) :
    Spec.map (CommRingCat.ofHom ψ) ≫ Proj.awayι 𝒜 f hf hm =
      Spec.map (CommRingCat.ofHom χ) ≫ Proj.awayι 𝒜 g hg hn := by
  obtain ⟨θ, hθ⟩ := exists_away_hom 𝒜 Φ (SetLike.mul_mem_graded hf hg)
    (by rw [map_mul]; exact hfu.mul hgu)
  have h1 : θ.comp (awayMap 𝒜 hg rfl) = ψ := by
    ext z
    obtain ⟨i, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hf z
    refine (hfu.pow i).mul_right_cancel (((hgu.pow i).mul_right_cancel ?_).trans (hψ i a ha).symm)
    rw [RingHom.comp_apply, awayMap_mk, mul_assoc, ← mul_pow, ← map_mul, hθ, map_mul, map_pow]
  have h2 : θ.comp (awayMap 𝒜 hf (mul_comm f g)) = χ := by
    ext z
    obtain ⟨i, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hg z
    refine (hgu.pow i).mul_right_cancel (((hfu.pow i).mul_right_cancel ?_).trans (hχ i a ha).symm)
    have h : awayMap 𝒜 hf (mul_comm f g) (Away.mk 𝒜 hg i a ha) =
        Away.mk 𝒜 (SetLike.mul_mem_graded hf hg) i (a * f ^ i) (by
          rw [add_comm, smul_add]
          exact SetLike.mul_mem_graded ha (SetLike.pow_mem_graded i hf)) :=
      val_injective _ (by rw [awayMap_mk, Away.val_mk, Away.val_mk])
    rw [RingHom.comp_apply, h, mul_assoc, mul_comm (Φ g ^ i), ← mul_pow, ← map_mul, hθ, map_mul,
      map_pow]
  rw [← h1, ← h2, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
    Category.assoc, Category.assoc, Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]
  rfl

end Points

section Over

variable {k A B : Type u} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

/-- The projective spectrum of a graded algebra over `k`, as a scheme over `k`. -/
noncomputable abbrev projOver : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0))))

instance isSeparated_projOver : IsSeparated (projOver 𝒜).hom :=
  inferInstanceAs (IsSeparated (_ ≫ _))

/-- **The chart of an element of positive degree**, as a scheme over `k`. -/
theorem exists_chart {f : A} {m : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m) (φ : Away 𝒜 f ≃+* B)
    (hφ : ∀ r ha, φ (Away.mk 𝒜 hf 0 (algebraMap k A r) ha) = algebraMap k B r) :
    ∃ a : (algSpec (.of k)).obj (op (.of k B)) ⟶ projOver 𝒜,
      (∀ {C : Type u} [CommRing C] (α : B →+* C), Spec.map (CommRingCat.ofHom α) ≫ a.left =
        Spec.map (CommRingCat.ofHom (α.comp φ.toRingHom)) ≫ Proj.awayι 𝒜 f hf hm) ∧
      IsOpenImmersion a.left ∧ ∀ x ∈ Proj.basicOpen 𝒜 f, ∃ y, a.left y = x := by
  have : IsIso (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
    inferInstanceAs (IsIso (Spec.map φ.toCommRingCatIso.hom))
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
    inferInstanceAs (IsOpenImmersion (Spec.map φ.toCommRingCatIso.hom))
  have ho : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Proj.awayι 𝒜 f hf hm) :=
    inferInstance
  have hw : (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Proj.awayι 𝒜 f hf hm) ≫ (projOver 𝒜).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
    change (_ ≫ Proj.awayι 𝒜 f hf hm) ≫ Proj.toSpecZero 𝒜 ≫ _ = _
    rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun r => Eq.trans (congrArg φ ?_)
      (hφ r (by rw [zero_smul]; exact SetLike.algebraMap_mem_graded 𝒜 r)))
    refine HomogeneousLocalization.val_injective _ ?_
    rw [Away.val_mk]
    exact (HomogeneousLocalization.val_mk _).trans (Localization.mk_eq_mk_iff.2
      (Localization.r_of_eq (by simp; rfl)))
  refine ⟨Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Proj.awayι 𝒜 f hf hm) hw,
    fun α => ?_, ho, fun x hx => ?_⟩
  · rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    rfl
  rw [← Proj.opensRange_awayι 𝒜 f hf hm] at hx
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨z, rfl⟩ := (Spec.map (CommRingCat.ofHom φ.toRingHom)).surjective y
  exact ⟨z, rfl⟩

end Over

end ComplementaryLemmas.Toric
