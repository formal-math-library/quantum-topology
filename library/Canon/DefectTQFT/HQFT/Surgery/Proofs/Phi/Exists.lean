/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Contraction
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Family

/-!
# Intertwiners from related vectors

Let a filling relate some vectors of a theory `V` to vectors of a theory `H`, such that the first
entries span and against enough vectors of the reversed surface the pairing of the second entry is
a fixed multiple of that of the first.  Then there is one linear map taking the first entries to
the second ones, and if the relation follows gluings and disjoint unions, so do these maps.

## Main definitions

* `ShortProofs.SurgeryHQFT.IsPairSystem`: the conditions on the related vectors.
* `ShortProofs.SurgeryHQFT.IsPairSystem.intertwiner`: the linear map.

## Main results

* `ShortProofs.SurgeryHQFT.IsPairSystem.intertwiner_apply`: it takes first entries to second ones.
* `ShortProofs.SurgeryHQFT.IsPairSystem.intertwiner_glue`: it commutes with gluings.
* `ShortProofs.SurgeryHQFT.IsPairSystem.intertwiner_union`: it multiplies under disjoint unions.
* `ShortProofs.SurgeryHQFT.IsPairSystem.span_intertwiner_eq_top`: the images span.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open scoped TensorProduct

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- Conditions on pairs of vectors related by the fillings: the first entries span; on a spanning
set of the reversed surface the pairings of the second entries are multiples, by one scalar for
each vector and weight, of those of the first ones with some vector; the relation follows gluings
and disjoint unions; the second entries, carried, span. -/
structure IsPairSystem (V H : ExtendedHQFT X x k)
    (R : ∀ P : ExtendedFilling S φ, Set (V.space P.surface × H.space P.surface)) : Prop where
  /-- The first entries span. -/
  span_fst : ∀ P, Submodule.span k (Prod.fst '' R P) = ⊤
  /-- The pairings with a spanning set of the reversed surface are proportional. -/
  span_tests : ∀ P : ExtendedFilling S φ, Submodule.span k
    {t : H.space (revSurface P.surface) | ∃ t' : V.space (revSurface P.surface), ∀ n, ∃ κ : k,
      ∀ r ∈ R P, capPair H P.surface n t r.2 = κ * capPair V P.surface n t' r.1} = ⊤
  /-- Related vectors follow gluings. -/
  glue : ∀ P W f Q e, IsGlued P W f Q e → ∀ r ∈ R P,
    (V.act e (V.τ W (V.act f r.1)), H.act e (H.τ W (H.act f r.2))) ∈ R Q
  /-- Related vectors multiply under disjoint unions. -/
  union : ∀ (P P' Q : ExtendedFilling S φ)
    (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
    (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
    (F : P.toFilling.GraphImage Q.toFilling D₀.i) (F' : P'.toFilling.GraphImage Q.toFilling D₀.j),
    (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) →
    (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) →
    IsCompl (Set.range F.index) (Set.range F'.index) →
    Q.weight = P.weight + P'.weight →
    ∀ r ∈ R P, ∀ r' ∈ R P',
      ((V.tensorIso D₁).symm (r.1 ⊗ₜ r'.1), (H.tensorIso D₁).symm (r.2 ⊗ₜ r'.2)) ∈ R Q
  /-- The second entries span. -/
  span_snd : ∀ M : ExtendedXSurface X x, Submodule.span k
    {z | ∃ (P : ExtendedFilling S φ) (e : P.surface.Iso M), ∃ r ∈ R P, z = H.act e r.2} = ⊤

variable {V H : ExtendedHQFT X x k}
  {R : ∀ P : ExtendedFilling S φ, Set (V.space P.surface × H.space P.surface)}
  (hR : IsPairSystem V H R)
include hR

/-- Only zero is related to zero in the span of the related vectors. -/
theorem IsPairSystem.eq_zero_of_mem_span {P : ExtendedFilling S φ} {z : H.space P.surface}
    (h : (0, z) ∈ Submodule.span k (R P)) : z = 0 := by
  refine eq_zero_of_capPairing P.surface H z fun n t => ?_
  refine (H.unitIso _ (isEmpty_capW₁ P.surface n)).map_eq_zero_iff.1 ?_
  change capPair H P.surface n t z = 0
  have ht : t ∈ Submodule.span k _ := (hR.span_tests P).ge (Submodule.mem_top (x := t))
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨t', ht'⟩ := ht
    obtain ⟨κ, hκ⟩ := ht' n
    have hle : Submodule.span k (R P) ≤ LinearMap.eqLocus
        (capPair H P.surface n t ∘ₗ LinearMap.snd k _ _)
        (κ • capPair V P.surface n t' ∘ₗ LinearMap.fst k _ _) := Submodule.span_le.2 hκ
    simpa using hle h
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

/-- The first entries identify the span of the related vectors with the space. -/
theorem IsPairSystem.bijective_fst (P : ExtendedFilling S φ) :
    Function.Bijective (LinearMap.fst k (V.space P.surface) (H.space P.surface) ∘ₗ
      (Submodule.span k (R P)).subtype) := by
  refine ⟨(injective_iff_map_eq_zero _).2 ?_, LinearMap.range_eq_top.1 ?_⟩
  · rintro ⟨⟨y, z⟩, h⟩ (rfl : y = 0)
    simp [hR.eq_zero_of_mem_span h]
  · rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_span]
    exact hR.span_fst P

/-- The linear map that takes first entries to second ones. -/
def IsPairSystem.intertwiner (P : ExtendedFilling S φ) :
    V.space P.surface →ₗ[k] H.space P.surface :=
  LinearMap.snd k _ _ ∘ₗ (Submodule.span k (R P)).subtype ∘ₗ
    (LinearEquiv.ofBijective _ (hR.bijective_fst P)).symm.toLinearMap

/-- It takes first entries to second ones. -/
theorem IsPairSystem.intertwiner_apply {P : ExtendedFilling S φ}
    {r : V.space P.surface × H.space P.surface} (hr : r ∈ R P) :
    hR.intertwiner P r.1 = r.2 := by
  have h : (LinearEquiv.ofBijective _ (hR.bijective_fst P)).symm r.1 =
      ⟨r, Submodule.subset_span hr⟩ := (LinearEquiv.symm_apply_eq _).2 rfl
  simp only [intertwiner, LinearMap.comp_apply, LinearEquiv.coe_coe, h]
  rfl

/-- A linear condition on the intertwiner may be tested on related vectors. -/
theorem IsPairSystem.hom_ext {P : ExtendedFilling S φ} {A : Type*} [AddCommMonoid A] [Module k A]
    {f g : V.space P.surface →ₗ[k] A} (h : ∀ r ∈ R P, f r.1 = g r.1) : f = g :=
  LinearMap.ext_on (hR.span_fst P) fun _ ⟨r, hr, e⟩ => e ▸ h r hr

/-- The intertwiner of a glued filling intertwines the operators of the cobordism. -/
theorem IsPairSystem.intertwiner_glue {P W f Q e} (h : IsGlued (S := S) (φ := φ) P W f Q e)
    (y : V.space P.surface) :
    H.act e (H.τ W (H.act f (hR.intertwiner P y))) =
      hR.intertwiner Q (V.act e (V.τ W (V.act f y))) := by
  refine LinearMap.congr_fun (hR.hom_ext
    (f := (H.act e).toLinearMap ∘ₗ H.τ W ∘ₗ (H.act f).toLinearMap ∘ₗ hR.intertwiner P)
    (g := hR.intertwiner Q ∘ₗ (V.act e).toLinearMap ∘ₗ V.τ W ∘ₗ (V.act f).toLinearMap)
    fun r hr => ?_) y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hR.intertwiner_apply hr]
  exact (hR.intertwiner_apply (hR.glue P W f Q e h r hr)).symm

/-- The intertwiner of a disjoint union is the tensor product. -/
theorem IsPairSystem.intertwiner_union (P P' Q : ExtendedFilling S φ)
    (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
    (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
    (F : P.toFilling.GraphImage Q.toFilling D₀.i) (F' : P'.toFilling.GraphImage Q.toFilling D₀.j)
    (hi : ∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m)
    (hj : ∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m)
    (hc : IsCompl (Set.range F.index) (Set.range F'.index))
    (hw : Q.weight = P.weight + P'.weight) (y : V.space Q.surface) :
    H.tensorIso D₁ (hR.intertwiner Q y) =
      TensorProduct.map (hR.intertwiner P) (hR.intertwiner P') (V.tensorIso D₁ y) := by
  obtain ⟨t, rfl⟩ := (V.tensorIso D₁).symm.surjective y
  rw [LinearEquiv.apply_symm_apply]
  refine LinearMap.congr_fun (f := (H.tensorIso D₁).toLinearMap ∘ₗ hR.intertwiner Q ∘ₗ
    (V.tensorIso D₁).symm.toLinearMap) ?_ t
  refine TensorProduct.ext (hR.hom_ext fun r hr => hR.hom_ext fun r' hr' => ?_)
  have h := hR.intertwiner_apply (hR.union P P' Q D₀ D₁ F F' hi hj hc hw r hr r' hr')
  simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.map_tmul, hR.intertwiner_apply hr,
    hR.intertwiner_apply hr'] at h ⊢
  rw [h, LinearEquiv.apply_symm_apply]

/-- The images span. -/
theorem IsPairSystem.span_intertwiner_eq_top (M : ExtendedXSurface X x) : Submodule.span k
    {z | ∃ (P : ExtendedFilling S φ) (e : P.surface.Iso M) (y : V.space P.surface),
      z = H.act e (hR.intertwiner P y)} = ⊤ := by
  refine eq_top_iff.2 ((hR.span_snd M).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨P, e, r, hr, rfl⟩
  exact ⟨P, e, r.1, by rw [hR.intertwiner_apply hr]⟩

/-- A value that the related vectors of a closed filling have is the value of the intertwiner. -/
theorem IsPairSystem.unitIso_intertwiner {P : ExtendedFilling S φ}
    (h : IsEmpty P.surface.toXManifold.M) (c : k)
    (hc : ∀ r ∈ R P, H.unitIso P.surface h r.2 = c * V.unitIso P.surface h r.1)
    (y : V.space P.surface) :
    H.unitIso P.surface h (hR.intertwiner P y) = c * V.unitIso P.surface h y := by
  refine LinearMap.congr_fun (hR.hom_ext
    (f := (H.unitIso P.surface h).toLinearMap ∘ₗ hR.intertwiner P)
    (g := c • (V.unitIso P.surface h).toLinearMap) fun r hr => ?_) y
  simpa [hR.intertwiner_apply hr] using hc r hr

end ShortProofs.SurgeryHQFT

end
