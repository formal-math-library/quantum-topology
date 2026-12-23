/-
The ideal of a deformed crossing.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedLocus
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedUniversal
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Moves.Relations
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The ideal of a deformed crossing

Deformed chains with one parameter are related by a crossing when they have the same members away
from the index of the crossing.  As equality of framed members is a closed condition the related
pairs on a product of two deformed opens are cut out by an ideal, whose special fibre is the ideal
of the crossing.

## Main definitions and results

* `CautisKamnitzer.deformedCrossingRelation`: the relation.
* `CautisKamnitzer.exists_ideal_forall_coordMap_eq`: equality of framed members is closed.
* `CautisKamnitzer.exists_deformedCrossing_specialFibre`: the relation is closed, with special
  fibre the crossing.
* `CautisKamnitzer.mem_map_deformedCrossingIdeal_iff`: the special fibre of its ideal.
-/

noncomputable section

open DualNumber TrivSqZeroExt
open scoped TensorProduct

namespace Submodule

/-- **Equality of two framed submodules is a closed condition.** -/
theorem exists_ideal_forall_coordMap_eq {D : Type} [CommRing D] {ι κ : Type}
    [Fintype κ] [DecidableEq κ] {S T : Submodule D (ι → D)} {s t : κ → ι} (hS : S.IsFramed s)
    (hT : T.IsFramed t) : ∃ J : Ideal D, ∀ (A : Type) [CommRing A] (f : D →+* A),
      coordMap f S = coordMap f T ↔ J ≤ RingHom.ker f := by
  obtain ⟨M, hM⟩ := hS
  obtain ⟨M', hM'⟩ := hT
  refine ⟨Ideal.span (Set.range (fun p : ι × κ => (M * M'.submatrix s id - M') p.1 p.2) ∪
    Set.range fun p : ι × κ => (M' * M.submatrix t id - M) p.1 p.2), fun A _ f => ?_⟩
  have hf (K : Matrix ι κ D) (K' : Matrix ι κ D) (u : κ → ι) (x : ι) (y : κ) :
      f ((K * K'.submatrix u id - K') x y) =
        (K.map f * (K'.map f).submatrix u id - K'.map f) x y := by
    rw [Matrix.sub_apply, map_sub, Matrix.submatrix_map, ← Matrix.map_mul]
    rfl
  rw [Ideal.span_le, Set.union_subset_iff, Set.range_subset_iff, Set.range_subset_iff]
  simp only [SetLike.mem_coe, RingHom.mem_ker, hf, Prod.forall]
  refine ⟨fun e => ?_, fun ⟨h, h'⟩ => le_antisymm ?_ ?_⟩
  · have h1 := (hM.coordMap f).eq_mul_submatrix (K := M'.map f) fun b =>
      e ▸ (hM'.coordMap f).col_mem b
    have h2 := (hM'.coordMap f).eq_mul_submatrix (K := M.map f) fun b =>
      e.symm ▸ (hM.coordMap f).col_mem b
    exact ⟨fun x y => by rw [h1, sub_self]; rfl, fun x y => by rw [h2, sub_self]; rfl⟩
  · rw [(hM.coordMap f).2, (hM'.coordMap f).2, show M.map f = M'.map f * (M.map f).submatrix t id
      from Matrix.ext fun x y => (sub_eq_zero.1 (h' x y)).symm, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · rw [(hM.coordMap f).2, (hM'.coordMap f).2, show M'.map f = M.map f * (M'.map f).submatrix s id
      from Matrix.ext fun x y => (sub_eq_zero.1 (h x y)).symm, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

end Submodule

namespace CautisKamnitzer

open Submodule Chain Algebra.TensorProduct

variable {N n a : ℕ} {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra ℂ R₁] [Algebra ℂ R₂]

/-- **The deformed crossing**: the members agree away from the index `a + 1`. -/
def deformedCrossingRelation (N n a : ℕ) : DeformedRelation (Fin 2 × Fin N) :=
  fun _ _ _ _ M L => ∀ k ≤ n, k ≠ a + 1 → M k = L k

variable {L₁ : ℕ → Submodule R₁[ε] (Fin 2 × Fin N → R₁[ε])}
  {L₂ : ℕ → Submodule R₂[ε] (Fin 2 × Fin N → R₂[ε])} {S T : Finset (Frame N n)}
  {W₁ : Chain R₁ N n} {W₂ : Chain R₂ N n}

/-- The deformed members reduce to those of the universal chains. -/
theorem coordMap_comp_reduceBoth {A : Type} [CommRing A] [Algebra ℂ A]
    (h₁ : ∀ k ≤ n, coordMap (fstHom ℂ R₁ R₁).toRingHom (L₁ k) = W₁.member k)
    (h₂ : ∀ k ≤ n, coordMap (fstHom ℂ R₂ R₂).toRingHom (L₂ k) = W₂.member k)
    (φ : R₁ ⊗[ℂ] R₂ →ₐ[ℂ] A) {k : ℕ} (hk : k ≤ n) :
    coordMap ((φ.comp (reduceBoth R₁ R₂)).comp includeLeft).toRingHom (L₁ k) =
        (W₁.map (φ.comp includeLeft).toRingHom).member k ∧
      coordMap ((φ.comp (reduceBoth R₁ R₂)).comp includeRight).toRingHom (L₂ k) =
        (W₂.map (φ.comp includeRight).toRingHom).member k := by
  refine ⟨?_, ?_⟩
  · rw [AlgHom.comp_assoc, reduceBoth, map_comp_includeLeft, ← AlgHom.comp_assoc,
      ← coordMap_algHom_comp, h₁ k hk, member_map]
  · rw [AlgHom.comp_assoc, reduceBoth, map_comp_includeRight, ← AlgHom.comp_assoc,
      ← coordMap_algHom_comp, h₂ k hk, member_map]

/-- **The points of the special fibre** are the pairs of related chains. -/
theorem isRelatedAt_comp_reduceBoth_iff_crossRel {A : Type} [CommRing A] [Algebra ℂ A]
    (h₁ : ∀ k ≤ n, coordMap (fstHom ℂ R₁ R₁).toRingHom (L₁ k) = W₁.member k)
    (h₂ : ∀ k ≤ n, coordMap (fstHom ℂ R₂ R₂).toRingHom (L₂ k) = W₂.member k)
    (φ : R₁ ⊗[ℂ] R₂ →ₐ[ℂ] A) :
    IsRelatedAt (deformedCrossingRelation N n a) L₁ L₂ (φ.comp (reduceBoth R₁ R₂)) ↔
      CrossRel a (W₁.map (φ.comp includeLeft).toRingHom)
        (W₂.map (φ.comp includeRight).toRingHom) := by
  refine Iff.trans (and_iff_right ((reduceBoth_eps φ).1.trans (reduceBoth_eps φ).2.symm)) ?_
  refine ⟨fun h k hk hka => ?_, fun h k hk hka => ?_⟩
  · rw [← (coordMap_comp_reduceBoth h₁ h₂ φ hk).1, ← (coordMap_comp_reduceBoth h₁ h₂ φ hk).2]
    exact h k hk hka
  · show coordMap _ (L₁ k) = coordMap _ (L₂ k)
    rw [(coordMap_comp_reduceBoth h₁ h₂ φ hk).1, (coordMap_comp_reduceBoth h₁ h₂ φ hk).2]
    exact h k hk hka

/-- **The deformed crossing is closed** and has a special fibre. -/
theorem exists_deformedCrossing_specialFibre (hS : IsDeformedFramed S L₁) (hSn : S.Nonempty)
    (hT : IsDeformedFramed T L₂) (hTn : T.Nonempty) :
    IsClosedDeformedRelation (deformedCrossingRelation N n a) L₁ L₂ ∧
      ∃ I, HasSpecialFibre (deformedCrossingRelation N n a) L₁ L₂ I := by
  obtain ⟨s, hs⟩ := hSn
  obtain ⟨t, ht⟩ := hTn
  let D := R₁[ε] ⊗[ℂ] R₂[ε]
  let i₁ : R₁[ε] →+* D := (includeLeft : R₁[ε] →ₐ[ℂ] D).toRingHom
  let i₂ : R₂[ε] →+* D := (includeRight : R₂[ε] →ₐ[ℂ] D).toRingHom
  have hframe (k : ℕ) : ∃ J : Ideal D, k ≤ n → ∀ (A : Type) [CommRing A] (f : D →+* A),
      coordMap f (coordMap (B := D) i₁ (L₁ k)) =
          coordMap f (coordMap (B := D) i₂ (L₂ k)) ↔
        J ≤ RingHom.ker f := by
    by_cases hk : k ≤ n
    · obtain ⟨J, hJ⟩ := exists_ideal_forall_coordMap_eq
        ((IsDeformedFramed.map (B := D) hS i₁) s hs ⟨k, Nat.lt_succ_of_le hk⟩)
        ((IsDeformedFramed.map (B := D) hT i₂) t ht ⟨k, Nat.lt_succ_of_le hk⟩)
      exact ⟨J, fun _ => hJ⟩
    · exact ⟨⊥, fun h => absurd h hk⟩
  choose J hJ using hframe
  let E : Ideal D := Ideal.span {epsLeft R₁ R₂ - epsRight R₁ R₂} ⊔
    ⨆ k : {k // k ≤ n ∧ k ≠ a + 1}, J k
  have hE (A : Type) [CommRing A] [Algebra ℂ A] (φ : D →ₐ[ℂ] A) :
      (∀ x ∈ E, φ x = 0) ↔ IsRelatedAt (deformedCrossingRelation N n a) L₁ L₂ φ := by
    show E ≤ RingHom.ker φ.toRingHom ↔ _
    simp only [IsRelatedAt, deformedCrossingRelation, E, sup_le_iff, iSup_le_iff, Ideal.span_le,
      Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_sub, sub_eq_zero, Subtype.forall, and_imp]
    refine and_congr_right fun _ => forall₃_congr fun k hk _ => ?_
    rw [← AlgHom.toRingHom_eq_coe φ, ← hJ k hk A φ.toRingHom, coordMap_algHom_comp,
      coordMap_algHom_comp]
    rfl
  refine ⟨⟨E, hE⟩, E.map (reduceBoth R₁ R₂).toRingHom, fun A _ _ χ => ?_⟩
  rw [← hE A (χ.comp (reduceBoth R₁ R₂))]
  refine ⟨fun h x hx => h _ (Ideal.mem_map_of_mem _ hx), fun h x hx => ?_⟩
  exact RingHom.mem_ker.1 ((Ideal.map_le_iff_le_comap.2 (fun y hy => h y hy) :
    E.map (reduceBoth R₁ R₂).toRingHom ≤ RingHom.ker χ.toRingHom) hx)

/-- **The special fibre of the deformed crossing** is the crossing: if `I` consists of the functions
vanishing at the related pairs, it is the image of the deformed ideal. -/
theorem mem_map_deformedCrossingIdeal_iff
    (hS : IsDeformedFramed S L₁) (hSn : S.Nonempty) (hT : IsDeformedFramed T L₂)
    (hTn : T.Nonempty) (h₁ : ∀ k ≤ n, coordMap (fstHom ℂ R₁ R₁).toRingHom (L₁ k) = W₁.member k)
    (h₂ : ∀ k ≤ n, coordMap (fstHom ℂ R₂ R₂).toRingHom (L₂ k) = W₂.member k)
    (y : R₁ ⊗[ℂ] R₂) :
    (∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : R₁ ⊗[ℂ] R₂ →ₐ[ℂ] A),
      CrossRel a (W₁.map (φ.comp includeLeft).toRingHom) (W₂.map (φ.comp includeRight).toRingHom) →
        φ y = 0) ↔
      y ∈ (deformedLocusIdeal (deformedCrossingRelation N n a) L₁ L₂).map (reduceBoth R₁ R₂) := by
  obtain ⟨hE, I, hI⟩ := exists_deformedCrossing_specialFibre (a := a) hS hSn hT hTn
  rw [map_deformedLocusIdeal hI hE]
  refine ⟨fun hy => Ideal.Quotient.eq_zero_iff_mem.1 (hy _ (Ideal.Quotient.mkₐ ℂ I) ?_),
    fun hy A _ _ φ h => (hI A φ).2 ((isRelatedAt_comp_reduceBoth_iff_crossRel h₁ h₂ φ).2 h) y hy⟩
  exact (isRelatedAt_comp_reduceBoth_iff_crossRel h₁ h₂ _).1
    ((hI _ _).1 fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 hx)

end CautisKamnitzer

end
