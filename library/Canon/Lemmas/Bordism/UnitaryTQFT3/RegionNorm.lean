/-
The norms of the vectors of the regions of a closed 3-manifold in a unitary theory.
-/
import Canon.Lemmas.Bordism.UnitaryTQFT3.ClosedGluing
import Canon.Lemmas.Bordism.OutgoingRegion.Closed
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Norms of regions in a unitary theory

A compact region `P` of a closed oriented 3-manifold, bounded by a closed surface, is a bordism
from the empty surface in either of its two orientations.  The norm of its vector in a unitary
theory depends on `P` alone, is carried by diffeomorphisms, is multiplicative on disjoint regions,
and for the two sides of a separating surface it bounds the number of the closed manifold; when
the space of the surface is one-dimensional it gives this number exactly.

## Main definitions and results

* `BordismB.ClosedGluingTheory.HasRegionNorm`: the region `P` of `M` has norm `r`.
* `BordismB.ClosedGluingTheory.HasRegionNorm.unique`, `…map`, `…union`: the three rules.
* `BordismB.ClosedGluingTheory.exists_hasRegionNorm_of_cut`: the two sides of a surface.
* `BordismB.ClosedGluingTheory.exists_hasRegionNorm_sq_of_reflection`: the double of a region.
-/

open scoped Manifold ContDiff Topology TensorProduct
open Set Function CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

open ClosedOrientedManifold

/-- Vectors which agree up to a phase have the same norm. -/
theorem EqUpToPhase.norm_eq {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℂ V] {x y : V}
    (h : EqUpToPhase x y) : ‖x‖ = ‖y‖ := by
  obtain ⟨c, hc, rfl⟩ := h
  rw [norm_smul, hc, one_mul]

namespace ClosedGluingTheory

variable (Z : ClosedGluingTheory)

/-- The norm of the vector of the opposite bordism is the norm of the vector. -/
theorem norm_vec_opposite {L : ClosedOrientedManifold 2}
    (W : BordismB (empty 2) L) :
    ‖Z.vec (Hom.mk W.opposite)‖ = ‖Z.vec (Hom.mk W)‖ := by
  have h := (Z.vec_opposite (Hom.mk W)).norm_eq
  rw [LinearIsometryEquiv.norm_map] at h
  exact h

/-- The region `P` of the closed 3-manifold `M` has norm `r`: it is realised, with one of its two
orientations, by a bordism whose vector has norm `r`. -/
def HasRegionNorm (M : ClosedOrientedManifold 3) (P : Set M.carrier) (r : ℝ) : Prop :=
  ∃ (L : ClosedOrientedManifold 2) (W : BordismB (empty 2) L)
    (j : W.carrier → M.toBordism.carrier),
    (IsOutgoingRegion M.toBordism.orientation P W j ∨
      IsOutgoingRegion (-M.toBordism.orientation) P W j) ∧ ‖Z.vec (Hom.mk W)‖ = r

variable {Z} {M N : ClosedOrientedManifold 3} {P Q : Set M.carrier}

/-- A region with a norm is realised, with the orientation of `M`, by a bordism of that norm. -/
theorem HasRegionNorm.exists_region {r : ℝ} (h : Z.HasRegionNorm M P r) :
    ∃ (L : ClosedOrientedManifold 2) (W : BordismB (empty 2) L)
      (j : W.carrier → M.toBordism.carrier),
      IsOutgoingRegion M.toBordism.orientation P W j ∧ ‖Z.vec (Hom.mk W)‖ = r := by
  obtain ⟨L, W, j, h | h, hr⟩ := h
  · exact ⟨L, W, j, h, hr⟩
  · have h' := h.oppositeRegion
    rw [Manifold.Orientation.neg_neg] at h'
    exact ⟨L.reverse, W.opposite, j, h', (Z.norm_vec_opposite W).trans hr⟩

/-- The norm of a region depends on the region alone. -/
theorem HasRegionNorm.unique {r r' : ℝ} (h : Z.HasRegionNorm M P r)
    (h' : Z.HasRegionNorm M P r') : r = r' := by
  obtain ⟨L, W, j, hW, rfl⟩ := h.exists_region
  obtain ⟨L', W', j', hW', rfl⟩ := h'.exists_region
  obtain ⟨g, hg, heq, -⟩ := hW.exists_equiv_relabelOut hW' (φ := id)
    (fun x _ => (Diffeomorph.refl (𝓡∂ (2 + 1)) M.toBordism.carrier ∞).isLocalDiffeomorph x)
    (fun x _ => Manifold.Orientation.preservesAt_id _ x) (injOn_id _) (image_id _)
  obtain ⟨ψ, hψ, -, hout⟩ := equiv_iff_exists_boundary.1 heq
  have h1 := Z.U_vec g hg W W' ψ hψ fun x => by
    rw [← hout (g x)]
    change ψ (W.outCollar (Manifold.halfLineMk 0, x)) =
      ψ (W.outCollar (Manifold.halfLineMk 0, g.symm (g x)))
    rw [g.symm_apply_apply]
  rw [← (Z.U g hg).norm_map, h1.norm_eq]

/-- The whole manifold has as norm the absolute value of its number. -/
theorem hasRegionNorm_univ (M : ClosedOrientedManifold 3) :
    Z.HasRegionNorm M univ ‖Z.closedValue M‖ :=
  ⟨empty 2, M.toBordism, id, Or.inl
    ⟨continuous_id, injective_id, range_id,
      fun w _ => (Diffeomorph.refl (𝓡∂ (2 + 1)) M.toBordism.carrier ∞).isLocalDiffeomorph w,
      fun w _ => Manifold.Orientation.preservesAt_id _ w, fun y => isEmptyElim y⟩,
    (Z.unit.norm_map _).symm⟩

/-- A local diffeomorphism at the points of a region, injective on it and of constant orientation
sign there, carries it to a region of the same norm. -/
theorem HasRegionNorm.map {r : ℝ} (h : Z.HasRegionNorm M P r) {φ : M.carrier → N.carrier}
    (hφ : ∀ x ∈ P, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x)
    (hφo : (∀ x ∈ P, M.orientation.PreservesAt N.orientation φ x) ∨
      ∀ x ∈ P, M.orientation.PreservesAt (-N.orientation) φ x)
    (hinj : Set.InjOn φ P) : Z.HasRegionNorm N (φ '' P) r := by
  obtain ⟨L, W, j, hW, hr⟩ := h.exists_region
  let ι : M.toBordism.carrier → N.toBordism.carrier := fun y =>
    Manifold.OverHalfSpace.diffeomorph 3 N.carrier ∞
      (φ ((Manifold.OverHalfSpace.diffeomorph 3 M.carrier ∞).symm y))
  have hι : ∀ x ∈ P, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ ι x := fun x hx =>
    isLocalDiffeomorphAt_toBordism (hφ x hx)
  refine ⟨L, W, ι ∘ j, ?_, hr⟩
  rcases hφo with hp | hp
  · exact Or.inl (hW.map hι
      (fun x hx => preservesAt_toBordism (hp x hx) ((hφ x hx).mdifferentiableAt (by simp))) hinj)
  · refine Or.inr (hW.map hι (fun x hx => ?_) hinj)
    have h2 := preservesAt_toBordism (hp x hx) ((hφ x hx).mdifferentiableAt (by simp))
    have key : Manifold.OverHalfSpace.orientation (2 + 1) (-N.orientation) =
        -N.toBordism.orientation := Manifold.ModelChange.orientation_neg _ _ _
    exact key ▸ h2

/-- The union of two disjoint regions has the product of their norms. -/
theorem HasRegionNorm.union {a b : ℝ} (h : Z.HasRegionNorm M P a) (h' : Z.HasRegionNorm M Q b)
    (hd : Disjoint P Q) : Z.HasRegionNorm M (P ∪ Q) (a * b) := by
  obtain ⟨L, W, j, hW, rfl⟩ := h.exists_region
  obtain ⟨L', W', j', hW', rfl⟩ := h'.exists_region
  refine ⟨L.sum L', _, _, Or.inl (hW.sum hW' hd), ?_⟩
  have hmk : CategoryStruct.comp (λ_ (𝟙_ (ClosedOrientedManifold 2))).inv
      ((Hom.mk W : 𝟙_ (ClosedOrientedManifold 2) ⟶ L) ⊗ₘ
        (Hom.mk W' : 𝟙_ (ClosedOrientedManifold 2) ⟶ L')) =
      Hom.mk (IsOutgoingRegion.sumBordism W W') := by
    rw [leftUnitor_eq, mk_tensorHom_mk]
    exact Hom.mk_ofDiffeo_comp_mk _ (preserves_emptySum _).diffeomorph_symm (W.sum W')
  have h1 := (Z.vec_sum (Hom.mk W) (Hom.mk W')).norm_eq
  rw [hmk] at h1
  rw [h1, @norm_eq_sqrt_re_inner ℂ, Z.inner_tensor, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K, ← mul_pow]
  norm_cast
  exact Real.sqrt_sq (by positivity)

/-- **The two sides of a surface.**  They have norms, whose product bounds the absolute value of
the number of the manifold, and equals it when the space of the surface has dimension at most
one. -/
theorem exists_hasRegionNorm_of_cut (L : ClosedOrientedManifold 2)
    (β : ℝ × L.carrier → M.carrier) {δ : ℝ} (hδ : 0 < δ)
    (hβ : ∀ p : ℝ × L.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ β p)
    (hinj : Set.InjOn β {p | |p.1| < δ})
    (ho : ∀ p : ℝ × L.carrier, |p.1| < δ →
      (Manifold.lineOrientation.prod L.orientation).PreservesAt M.orientation β p)
    (hP : IsClosed P) (hQ : IsClosed Q) (hPQ : P ∪ Q = univ)
    (hβP : ∀ p : ℝ × L.carrier, |p.1| < δ → (β p ∈ P ↔ p.1 ≤ 0))
    (hβQ : ∀ p : ℝ × L.carrier, |p.1| < δ → (β p ∈ Q ↔ 0 ≤ p.1))
    (hmeet : P ∩ Q ⊆ β '' {p | p.1 = 0}) :
    ∃ a b : ℝ, Z.HasRegionNorm M P a ∧ Z.HasRegionNorm M Q b ∧
      ‖Z.closedValue M‖ ≤ a * b ∧
      (Module.finrank ℂ (Z.H L) ≤ 1 → ‖Z.closedValue M‖ = a * b) := by
  obtain ⟨W₁, W₂, j₁, j₂, h₁, h₂, hg⟩ :=
    ClosedOrientedManifold.exists_outgoingRegions_isGluing M L β hδ hβ hinj ho hP hQ hPQ hβP hβQ
      hmeet
  have hval : ‖Z.closedValue M‖ = ‖inner ℂ (Z.vec (Hom.mk W₂)) (Z.vec (Hom.mk W₁))‖ := by
    have h := (Z.vec_glue (Hom.mk W₁) (Hom.mk W₂)).norm_eq
    rw [show (Hom.mk W₂).reverse = Hom.mk W₂.reverse from rfl,
      Hom.mk_comp_mk_eq_of_isGluing hg] at h
    exact h
  refine ⟨_, _, ⟨L, W₁, j₁, Or.inl h₁, rfl⟩, ⟨L, W₂, j₂, Or.inr h₂, rfl⟩, ?_, fun hdim => ?_⟩
  · rw [hval, mul_comm]
    exact norm_inner_le_norm _ _
  · rw [hval]
    rcases eq_or_ne (Z.vec (Hom.mk W₁)) 0 with h0 | h0
    · simp [h0]
    · obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one
        (le_antisymm hdim (Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, h0⟩)) h0
        (Z.vec (Hom.mk W₂))
      rw [← hc, inner_smul_left, inner_self_eq_norm_sq_to_K, norm_mul, RCLike.norm_conj,
        norm_smul, norm_pow]
      simp
      ring

/-- **The number of a double.**  If a map carries one side of a surface onto the other, reversing
orientation and fixing the surface, the absolute value of the number is the square of the norm
of a side. -/
theorem exists_hasRegionNorm_sq_of_reflection (L : ClosedOrientedManifold 2)
    (β : ℝ × L.carrier → M.carrier) {δ : ℝ} (hδ : 0 < δ)
    (hβ : ∀ p : ℝ × L.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ β p)
    (hinj : Set.InjOn β {p | |p.1| < δ})
    (ho : ∀ p : ℝ × L.carrier, |p.1| < δ →
      (Manifold.lineOrientation.prod L.orientation).PreservesAt M.orientation β p)
    (hP : IsClosed P) (hQ : IsClosed Q) (hPQ : P ∪ Q = univ)
    (hβP : ∀ p : ℝ × L.carrier, |p.1| < δ → (β p ∈ P ↔ p.1 ≤ 0))
    (hβQ : ∀ p : ℝ × L.carrier, |p.1| < δ → (β p ∈ Q ↔ 0 ≤ p.1))
    (hmeet : P ∩ Q ⊆ β '' {p | p.1 = 0}) {φ : M.carrier → M.carrier}
    (hφ : ∀ x ∈ P, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x)
    (hφo : ∀ x ∈ P, M.orientation.PreservesAt (-M.orientation) φ x)
    (hφinj : Set.InjOn φ P) (hφP : φ '' P = Q) (hfix : ∀ x ∈ P ∩ Q, φ x = x) :
    ∃ a : ℝ, Z.HasRegionNorm M P a ∧ ‖Z.closedValue M‖ = a ^ 2 := by
  obtain ⟨W₁, W₂, j₁, j₂, h₁, h₂, hg⟩ :=
    ClosedOrientedManifold.exists_outgoingRegions_isGluing M L β hδ hβ hinj ho hP hQ hPQ hβP hβQ
      hmeet
  refine ⟨_, ⟨L, W₁, j₁, Or.inl h₁, rfl⟩, ?_⟩
  let ι : M.toBordism.carrier → M.toBordism.carrier := fun y =>
    Manifold.OverHalfSpace.diffeomorph 3 M.carrier ∞
      (φ ((Manifold.OverHalfSpace.diffeomorph 3 M.carrier ∞).symm y))
  have hι : ∀ x ∈ P, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ ι x := fun x hx =>
    isLocalDiffeomorphAt_toBordism (hφ x hx)
  have key : Manifold.OverHalfSpace.orientation (2 + 1) (-M.orientation) =
      -M.toBordism.orientation := Manifold.ModelChange.orientation_neg _ _ _
  have hιo : ∀ x ∈ P, M.toBordism.orientation.PreservesAt (-M.toBordism.orientation) ι x :=
    fun x hx =>
      key ▸ preservesAt_toBordism (hφo x hx) ((hφ x hx).mdifferentiableAt (by simp))
  obtain ⟨g, hgo, heq, hb⟩ :=
    h₁.exists_equiv_relabelOut h₂ (φ := ι) hι hιo hφinj hφP
  have hid : ∀ y, g y = y := fun y => by
    have hs : j₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) =
        j₂ (W₂.outCollar (Manifold.halfLineMk 0, y)) :=
      (hg.eq_iff _ _).2 ⟨y, rfl, rfl⟩
    have hmem : j₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) ∈ P ∩ Q :=
      ⟨h₁.range_eq.le (mem_range_self _), hs ▸ h₂.range_eq.le (mem_range_self _)⟩
    have hb' := hb y
    rw [show ι (j₁ (W₁.outCollar (Manifold.halfLineMk 0, y))) =
      j₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) from hfix _ hmem, hs] at hb'
    exact (Prod.mk.inj (W₂.injective_outCollar (h₂.injective hb'))).2
  have hsame : Hom.mk W₁ = Hom.mk W₂ := by
    obtain ⟨ψ, hψ, -, hout⟩ := equiv_iff_exists_boundary.1 heq
    refine Hom.mk_eq_mk (equiv_of_boundary ψ hψ (fun x => isEmptyElim x) fun y => ?_)
    refine Eq.trans ?_ (hout y)
    change ψ (W₁.outCollar (Manifold.halfLineMk 0, y)) =
      ψ (W₁.outCollar (Manifold.halfLineMk 0, g.symm y))
    rw [show g.symm y = y from g.injective ((g.apply_symm_apply y).trans (hid y).symm)]
  have h := (Z.vec_glue (Hom.mk W₁) (Hom.mk W₂)).norm_eq
  rw [show (Hom.mk W₂).reverse = Hom.mk W₂.reverse from rfl,
    Hom.mk_comp_mk_eq_of_isGluing hg] at h
  rw [show ‖Z.closedValue M‖ = _ from h, ← hsame, inner_self_eq_norm_sq_to_K, norm_pow]
  simp

/-- The space of a disjoint union has the product of the dimensions. -/
theorem finrank_H_sum (L L' : ClosedOrientedManifold 2) :
    Module.finrank ℂ (Z.H (L.sum L')) = Module.finrank ℂ (Z.H L) * Module.finrank ℂ (Z.H L') :=
  (Z.tensor L L').finrank_eq.symm.trans Module.finrank_tensorProduct

/-- The space of the surface with the opposite orientation has the same dimension. -/
theorem finrank_H_reverse (L : ClosedOrientedManifold 2) :
    Module.finrank ℂ (Z.H L.reverse) = Module.finrank ℂ (Z.H L) := by
  have h := lift_rank_eq_of_equiv_equiv (starRingEnd ℂ) (Z.conj L).toLinearEquiv.toAddEquiv
    (starRingAut (R := ℂ)).bijective fun r x => (Z.conj L).map_smulₛₗ r x
  have h' := congrArg Cardinal.toNat h
  rw [Cardinal.toNat_lift, Cardinal.toNat_lift] at h'
  exact h'.symm

end ClosedGluingTheory

end BordismB
