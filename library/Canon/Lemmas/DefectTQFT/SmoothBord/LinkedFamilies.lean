/-
Families of functions on a bordism that are joined by deformations and exchanges.
-/
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedDual
import Canon.Lemmas.Manifold.Largest.Exchange
import Canon.Lemmas.Manifold.Largest.Linked

/-!
# Linked families on a bordism

Families of functions on a bordism that are joined by deformations and exchanges in its interior
agree near the ends, so that with one of two smooth ones the other is transverse too.  Deformations
do not change the dual of a family, and neither do further functions that are never the largest.

## Main results

* `Manifold.AreJoined.exists_isCompact`: joined families agree outside a compact set.
* `BordismB.isTransverseFamily_iff_of_areJoined`: they are transverse together.
* `BordismB.IsTransverseFamily.toHom_dual_eq_of_haveSameLargest`: families with the same strata up
  to a diffeomorphism have the same dual.
* `BordismB.IsTransverseFamily.toHom_dual_append_zero`: functions that are never the largest do not
  change the dual.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : ℕ} {F F' : M → Fin N → ℝ} {U : Set M}

/-- Joined families agree outside a compact set. -/
theorem AreJoined.exists_isCompact (h : AreJoined I U F F') :
    ∃ K ⊆ U, IsCompact K ∧ ∀ x ∉ K, F' x = F x := by
  induction h with
  | rel F F' h =>
    rcases h with ⟨K, hKU, hK, h, -⟩ | ⟨x, g, Q, c, a, χ, s₀, h⟩
    · exact ⟨K, hKU, hK, h⟩
    · exact ⟨tsupport χ, h.subset, h.isCompact, fun y hy => by
        simp [h.eq_add, image_eq_zero_of_notMem_tsupport hy]⟩
  | refl F => exact ⟨∅, empty_subset U, isCompact_empty, fun _ _ => rfl⟩
  | symm F F' _ ih =>
    obtain ⟨K, hKU, hK, h⟩ := ih
    exact ⟨K, hKU, hK, fun x hx => (h x hx).symm⟩
  | trans F F' F'' _ _ ih ih' =>
    obtain ⟨K, hKU, hK, h⟩ := ih
    obtain ⟨K', hKU', hK', h'⟩ := ih'
    exact ⟨K ∪ K', union_subset hKU hKU', hK.union hK', fun x hx =>
      (h' x fun hx' => hx (Or.inr hx')).trans (h x fun hx' => hx (Or.inl hx'))⟩

/-- Smooth functions can be smoothed when the derivatives of the largest ones are independent. -/
theorem isSmoothable_of_contMDiff [IsManifold I ∞ M] (hUI : U ⊆ I.interior M)
    (hF : ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ F) (h : ∀ x ∈ U, AffineIndependent ℝ (P := E →L[ℝ] ℝ)
      fun i : {i // ∀ j, F x j ≤ F x i} => mfderiv I 𝓘(ℝ, ℝ) (fun y => F y i) x) :
    IsSmoothable I U F :=
  ⟨hF.continuous, ⟨∅, empty_subset U, isCompact_empty, fun x _ => hF x⟩,
    fun x hx => ((hF x).of_le (by simp)).isLipschitzAt (hUI hx),
    fun x hx => (isIndependentAt_iff ((hF x).of_le (by simp)) (hUI hx)).2 (h x hx)⟩

end Manifold

namespace BordismB

open Manifold OrientedStratified MaximalAtlas

variable {m : ℕ} {X Y : ClosedOrientedManifold m} {W : BordismB X Y} {V₁ V₂ : Type*}
  [LinearOrder V₁] [LinearOrder V₂] {l₁ : X.carrier → V₁ → ℝ}
  {l₂ : Y.carrier → V₂ → ℝ} {N : ℕ} {l l' : W.carrier → Fin N → ℝ}

/-- A closed set in the interior misses low parts of the collars. -/
theorem exists_collar_notMem {K : Set W.carrier} (hK : IsClosed K)
    (hKI : K ⊆ (𝓡∂ (m + 1)).interior W.carrier) :
    ∃ δ > 0, (∀ p, p.1.1 0 < δ → W.inCollar p ∉ K) ∧ ∀ p, p.1.1 0 < δ → W.outCollar p ∉ K := by
  have h (x) (hx : x ∈ (𝓡∂ (m + 1)).boundary W.carrier) : x ∈ Kᶜ := fun hxK =>
    (ModelWithCorners.disjoint_interior_boundary).le_bot ⟨hKI hxK, hx⟩
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_forall_halfLineCoord_lt_mem
    (hK.isOpen_compl.preimage W.isLocalDiffeomorph_inCollar.contMDiff.continuous)
    fun y => h _ (W.boundary_eq.ge (Or.inl ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩))
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_forall_halfLineCoord_lt_mem
    (hK.isOpen_compl.preimage W.isLocalDiffeomorph_outCollar.contMDiff.continuous)
    fun y => h _ (W.boundary_eq.ge (Or.inr ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩))
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp => h₁ p (hp.trans_le (min_le_left _ _)),
    fun p hp => h₂ p (hp.trans_le (min_le_right _ _))⟩

/-- Smooth families with independent largest functions are transverse in the interior. -/
theorem isTransverseAt_of_isSmoothable [Nonempty (Fin N)]
    (hl : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, Fin N → ℝ) ∞ l)
    (hs : IsSmoothable (𝓡∂ (m + 1)) ((𝓡∂ (m + 1)).interior W.carrier) l)
    (x : InnerManifold (m + 1) W.carrier) :
    IsTransverseAt (ofOrientation (innerOrientation W.orientation)) (fun x => l (innerVal x)) x :=
  have hx : innerVal x ∈ (𝓡∂ (m + 1)).interior W.carrier := range_innerVal.le ⟨x, rfl⟩
  isTransverseAt_innerVal _ (.of_forall fun y => hl y)
    ((isIndependentAt_iff (hl.of_le (by simp) _) hx).1 (hs.isIndependentAt _ hx))

/-- A smooth family with independent largest functions that agrees with a transverse one near the
ends is transverse. -/
theorem IsTransverseFamily.of_isSmoothable (h : W.IsTransverseFamily l₁ l₂ l)
    (hl' : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, Fin N → ℝ) ∞ l')
    (hs : IsSmoothable (𝓡∂ (m + 1)) ((𝓡∂ (m + 1)).interior W.carrier) l') {K : Set W.carrier}
    (hK : IsClosed K) (hKI : K ⊆ (𝓡∂ (m + 1)).interior W.carrier) (heq : ∀ x ∉ K, l' x = l x) :
    W.IsTransverseFamily l₁ l₂ l' := by
  obtain ⟨δ, hδ, hin, hout⟩ := exists_collar_notMem hK hKI
  obtain ⟨e₁, he₁, δ₁, hδ₁, h₁⟩ := h.exists_inCollar
  obtain ⟨e₂, he₂, δ₂, hδ₂, h₂⟩ := h.exists_outCollar
  refine ⟨fun x => ?_, ⟨e₁, he₁, min δ δ₁, lt_min hδ hδ₁, fun p hp => ?_⟩,
    ⟨e₂, he₂, min δ δ₂, lt_min hδ hδ₂, fun p hp => ?_⟩, h.exists_pos_in, h.exists_pos_out⟩
  · have := (h.isTransverseAt x).1
    exact isTransverseAt_of_isSmoothable hl' hs x
  · rw [heq _ (hin p (hp.trans_le (min_le_left _ _))), h₁ p (hp.trans_le (min_le_right _ _))]
  · rw [heq _ (hout p (hp.trans_le (min_le_left _ _))), h₂ p (hp.trans_le (min_le_right _ _))]

/-- Smooth families that are joined are transverse together. -/
theorem isTransverseFamily_iff_of_areJoined
    (hl : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, Fin N → ℝ) ∞ l)
    (hl' : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, Fin N → ℝ) ∞ l')
    (hs : IsSmoothable (𝓡∂ (m + 1)) ((𝓡∂ (m + 1)).interior W.carrier) l)
    (h : AreJoined (𝓡∂ (m + 1)) ((𝓡∂ (m + 1)).interior W.carrier) l l') :
    W.IsTransverseFamily l₁ l₂ l ↔ W.IsTransverseFamily l₁ l₂ l' := by
  obtain ⟨K, hKI, hK, heq⟩ := h.exists_isCompact
  exact ⟨fun hW => hW.of_isSmoothable hl' ((h.isSmoothable_iff subset_rfl).1 hs) hK.isClosed hKI
    heq, fun hW => hW.of_isSmoothable hl hs hK.isClosed hKI fun x hx => (heq x hx).symm⟩

/-- Functions which vanish everywhere and are never the largest keep a family transverse. -/
theorem IsTransverseFamily.append_zero (h : W.IsTransverseFamily l₁ l₂ l)
    (hl : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, Fin N → ℝ) ∞ l)
    (hs : IsSmoothable (𝓡∂ (m + 1)) ((𝓡∂ (m + 1)).interior W.carrier) l)
    (hpos : ∀ x, ∃ i, 0 < l x i) (k : ℕ) :
    W.IsTransverseFamily l₁ l₂ fun x => Fin.append (l x) (0 : Fin k → ℝ) := by
  obtain ⟨e₁, he₁, δ₁, hδ₁, h₁⟩ := h.exists_inCollar
  obtain ⟨e₂, he₂, δ₂, hδ₂, h₂⟩ := h.exists_outCollar
  refine ⟨fun x => ?_, ⟨_, (Fin.strictMono_castAdd k).comp he₁, δ₁, hδ₁, fun p hp => ?_⟩,
    ⟨_, (Fin.strictMono_castAdd k).comp he₂, δ₂, hδ₂, fun p hp => ?_⟩, h.exists_pos_in,
    h.exists_pos_out⟩
  · have := (h.isTransverseAt x).1
    have : Nonempty (Fin (N + k)) := this.map (Fin.castAdd k)
    have hs' : IsSmoothable (𝓡∂ (m + 1)) ((𝓡∂ (m + 1)).interior W.carrier)
        fun x => Fin.append (l x) (0 : Fin k → ℝ) := by
      simpa only [append_zero_eq_extend] using hs.extend_zero hpos (Fin.castAdd_injective N k)
    refine isTransverseAt_of_isSmoothable (contMDiff_pi_space.2 fun j => ?_) hs' x
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [Fin.append_left] using contMDiff_pi_space.1 hl i
    · simpa only [Fin.append_right] using contMDiff_const
  · rw [append_zero_eq_extend, h₁ p hp]
    exact (he₁.injective.extend_comp (Fin.castAdd_injective N k) (l₁ p.2) 0).symm
  · rw [append_zero_eq_extend, h₂ p hp]
    exact (he₂.injective.extend_comp (Fin.castAdd_injective N k) (l₂ p.2) 0).symm

end BordismB

namespace BordismB.IsTransverseFamily

open Manifold OrientedStratified MaximalAtlas DefectTQFT

universe u v₁ v₂

variable {m : ℕ} {L : Fin (m + 2) → Type u} {A : DualLabels L}
  {F : (adjacencyLevel.{u} (m + 1)).Maps L} {X Y : ClosedOrientedManifold m}
  {W : BordismB X Y} {V₁ : Type v₁} {V₂ : Type v₂} [Fintype V₁] [LinearOrder V₁] [Fintype V₂]
  [LinearOrder V₂] {l₁ : X.carrier → V₁ → ℝ} {l₂ : Y.carrier → V₂ → ℝ} {N : ℕ}
  {l l' : W.carrier → Fin N → ℝ} (hA : A.HasDualModels F)
  (h₁ : ∀ x, IsTransverseAt (ofOrientation (endOrientation X.orientation)) l₁ x)
  (h₂ : ∀ x, IsTransverseAt (ofOrientation (endOrientation Y.orientation)) l₂ x)

/-- Families with the same strata up to a diffeomorphism have the same dual. -/
theorem toHom_dual_eq_of_haveSameLargest (h : W.IsTransverseFamily l₁ l₂ l)
    (h' : W.IsTransverseFamily l₁ l₂ l')
    (hl : HaveSameLargest (𝓡∂ (m + 1)) ((𝓡∂ (m + 1)).interior W.carrier) l l') :
    (h.dual hA h₁ h₂).toHom = (h'.dual hA h₁ h₂).toHom := by
  obtain ⟨ψ, ho, ⟨K, hKI, hK, hψ⟩, hlarge, hdiff⟩ := hl
  obtain ⟨δ, hδ, hin, hout⟩ := exists_collar_notMem hK.isClosed hKI
  refine h.toHom_dual_eq hA h₁ h₂ h' ψ.toHomeomorph (fun x _ => ⟨ψ.isLocalDiffeomorph x, ho _ x, id,
    strictMono_id.strictMonoOn _, ?_, 1, ?_⟩) hδ (fun p hp => hψ _ (hin p hp))
    fun p hp => hψ _ (hout p hp)
  · ext i
    simp only [Finset.image_id, mem_largest]
    exact hlarge x i
  · have h3 : ∀ᶠ y in 𝓝 x, ∀ i ∈ largest (l x), ∀ j ∈ largest (l x),
        l' (ψ y) i - l' (ψ y) j = l y i - l y j :=
      (Finset.eventually_all _).2 fun i hi => (Finset.eventually_all _).2 fun j hj =>
        hdiff x i j (mem_largest.1 hi) (mem_largest.1 hj)
    exact h3.mono fun y hy => ⟨continuousAt_const, one_pos, fun i hi j hj =>
      (hy i hi j hj).trans (one_mul _).symm⟩

/-- Functions that are never the largest do not change the dual. -/
theorem toHom_dual_append_zero (h : W.IsTransverseFamily l₁ l₂ l) {k : ℕ}
    (h' : W.IsTransverseFamily l₁ l₂ fun x => Fin.append (l x) (0 : Fin k → ℝ))
    (hpos : ∀ x, ∃ i, 0 < l x i) : (h.dual hA h₁ h₂).toHom = (h'.dual hA h₁ h₂).toHom :=
  h.toHom_dual_eq hA h₁ h₂ h' (.refl _) (fun x _ => ⟨(Diffeomorph.refl _ _ _).isLocalDiffeomorph x,
    Orientation.Preserves.id _ x, keepsLargest_of_extend (Fin.strictMono_castAdd k) (hpos x)
      (.of_forall fun _ => append_zero_eq_extend _)⟩) one_pos (fun _ _ => rfl) fun _ _ => rfl

end BordismB.IsTransverseFamily

/-- Smoothed coordinates of a triangulated bordism are a smoothable family. -/
theorem DefectTQFT.SmoothedBordism.isSmoothable {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m}
    {W : BordismB X Y} {s : SmoothedTriangulation X} {t : SmoothedTriangulation Y}
    (u : SmoothedBordism W s t) :
    Manifold.IsSmoothable (𝓡∂ (m + 1)) ((𝓡∂ (m + 1)).interior W.carrier) u.coord :=
  Manifold.isSmoothable_of_contMDiff subset_rfl u.isSmoothed.contMDiff fun x _ =>
    u.isSmoothed.affineIndependent_mfderiv u.isOfClass (by unfold smoothingError; positivity)
      (fun _ => u.smoothingError_mul_card_le) x
