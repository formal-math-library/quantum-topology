/-
Essential crossings are carried out of a side and turned round.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.Setting
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.IsotopicGluing

/-!
# Essential crossings

An essential crossing stays one when the two sets change places, and a crossing of two subsets of
a side in circles that die nowhere in the side becomes an essential crossing of their images under
a homeomorphism that carries the open side onto an open set. A motion of a side that is still on
the edge extends by the identity.

## Main results

* `Manifold3.SeifertIsotopy.IsEssentialCrossing.symm`
* `Manifold3.SeifertIsotopy.exists_isIsotopicToIdRel_extend_side`
* `Manifold3.SeifertIsotopy.isEssentialCrossing_image`
-/

open Set Function Topology
open scoped Manifold

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A crossing depends on the sets only inside its open set. -/
theorem nonempty_crossing_of_inter_eq {X : Type*} [TopologicalSpace X] {S T S' T' O : Set X}
    (C : Canon.Crossing S T O) (hS : S' ∩ O = S ∩ O) (hT : T' ∩ O = T ∩ O) :
    Nonempty (Canon.Crossing S' T' O) := by
  have hST : S' ∩ T' ∩ O = S ∩ T ∩ O := by
    rw [inter_inter_distrib_right S', hS, hT, ← inter_inter_distrib_right]
  exact ⟨{
    left := fun q => C.left (Homeomorph.setCongr hS q.1, q.2)
    right := fun q => C.right (Homeomorph.setCongr hT q.1, q.2)
    tube := fun q => C.tube (Homeomorph.setCongr hST q.1, q.2)
    isCompact_inter := hST ▸ C.isCompact_inter
    isOpenEmbedding_left := C.isOpenEmbedding_left.comp
      ((Homeomorph.setCongr hS).prodCongr (Homeomorph.refl _)).isOpenEmbedding
    isOpenEmbedding_right := C.isOpenEmbedding_right.comp
      ((Homeomorph.setCongr hT).prodCongr (Homeomorph.refl _)).isOpenEmbedding
    isOpenEmbedding_tube := C.isOpenEmbedding_tube.comp
      ((Homeomorph.setCongr hST).prodCongr (Homeomorph.refl _)).isOpenEmbedding
    left_zero := fun x => C.left_zero _
    right_zero := fun x => C.right_zero _
    tube_zero := fun p => C.tube_zero _
    range_left := range_subset_iff.2 fun _ => C.range_left (mem_range_self _)
    range_right := range_subset_iff.2 fun _ => C.range_right (mem_range_self _)
    left_tube := fun p a b => by
      obtain ⟨h, he⟩ := C.left_tube (Homeomorph.setCongr hST p) a b
      exact ⟨hS.ge h, he⟩
    right_tube := fun p a b => by
      obtain ⟨h, he⟩ := C.right_tube (Homeomorph.setCongr hST p) a b
      exact ⟨hT.ge h, he⟩ }⟩

variable {M : Type} [TopologicalSpace M] {F G O : Set M}

/-- An essential crossing with the two sets exchanged. -/
theorem IsEssentialCrossing.symm (hE : IsEssentialCrossing F G O) :
    IsEssentialCrossing G F O := by
  refine ⟨hE.crossing.map Canon.Crossing.swap, inter_comm G F ▸ hE.inter_subset,
    fun p hp => inter_comm F G ▸ hE.circle p hp.symm, fun γ hγ => ?_⟩
  obtain ⟨h1, h2⟩ := hE.not_nullhomotopic
    ((⟨fun x => ⟨x, x.2.symm⟩, by fun_prop⟩ : C((G ∩ F : Set M), (F ∩ G : Set M))).comp γ)
    fun a b e => hγ (Subtype.ext (congrArg (fun x : (F ∩ G : Set M) => (x : M)) e))
  exact ⟨h2, h1⟩

/-- A motion of a side that is still on the edge extends by the identity over the rest. -/
theorem exists_isIsotopicToIdRel_extend_side [CompactSpace M] [T2Space M] {h : M → ℝ}
    (hh : Continuous h) {ψ : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}}
    (hψ : Canon.IsIsotopicToIdRel {x : {x // 0 ≤ h x} | h x = 0} ψ) :
    ∃ Ψ : M ≃ₜ M, Canon.IsIsotopicToIdRel {x | h x ≤ 0} Ψ ∧ ∀ x, Ψ x.1 = (ψ x).1 := by
  have hfix : ∀ x : {x // 0 ≤ h x}, h x.1 ≤ 0 → ψ x = x := fun x hx => by
    obtain ⟨H, -, -, h1, hA⟩ := hψ
    exact congrArg Prod.snd ((h1 x).symm.trans (hA 1 x (le_antisymm hx x.2)))
  have hC : IsClosed {x | 0 ≤ h x} := isClosed_le continuous_const hh
  have hB : IsClosed {x | h x ≤ 0} := isClosed_le hh continuous_const
  have hu : {x | 0 ≤ h x} ∪ {x | h x ≤ 0} = univ :=
    eq_univ_of_forall fun x => le_total 0 (h x)
  obtain ⟨Ψ, hΨψ, hΨB⟩ := Canon.exists_homeomorph_paste (A := {x | 0 ≤ h x})
    (B := {x | h x ≤ 0}) (A' := {x | 0 ≤ h x}) (B' := {x | h x ≤ 0}) hC hB hu hu ψ
    (Homeomorph.refl _) (fun x hx hx' => congrArg Subtype.val (hfix ⟨x, hx⟩ hx'))
    (fun x hx => by
      have h1 := ψ.injective (hfix (ψ x) hx)
      rwa [h1] at hx)
  exact ⟨Ψ, Canon.isIsotopicToIdRel_of_eqOn hC hB hu (fun x hx => hΨB ⟨x, hx⟩) ψ hΨψ
    (hψ.mono (B := {x : {x // 0 ≤ h x} | h x.1 ≤ 0}) fun x hx => le_antisymm hx x.2), hΨψ⟩

/-- **Out of a side.** The images of two subsets of a side that cross off the edge in circles,
each of which dies nowhere in the side, cross essentially in the image of the open side. -/
theorem isEssentialCrossing_image {h : M → ℝ} (hh : IsOpen {x | 0 < h x}) (e : M ≃ₜ M)
    (he : e '' {x | 0 < h x} = O)
    (hbd : Canon.manifoldBoundary 3 {x // 0 ≤ h x} = {x : {x // 0 ≤ h x} | h x = 0})
    {P Q : Set {x // 0 ≤ h x}} (hoff : ∀ x ∈ P ∩ Q, 0 < h x.1)
    (C : Canon.Crossing (Subtype.val '' (P ∩ Canon.manifoldInterior 3 {x // 0 ≤ h x}))
      (Subtype.val '' (Q ∩ Canon.manifoldInterior 3 {x // 0 ≤ h x})) {x | 0 < h x})
    (hcirc : ∀ x ∈ P ∩ Q, ∃ γ : C(Circle, {x // 0 ≤ h x}),
      Injective γ ∧ x ∈ range γ ∧ range γ ⊆ P ∩ Q)
    (hess : ∀ γ : C(Circle, {x // 0 ≤ h x}), Injective γ → range γ ⊆ P ∩ Q → ¬ γ.Nullhomotopic) :
    IsEssentialCrossing (e '' (Subtype.val '' P)) (e '' (Subtype.val '' Q)) O := by
  have hmid : ∀ R : Set {x // 0 ≤ h x},
      e '' (Subtype.val '' (R ∩ Canon.manifoldInterior 3 {x // 0 ≤ h x}) ∩ {x | 0 < h x}) =
        e '' (Subtype.val '' R) ∩ O := fun R => by
    rw [← he, ← image_inter e.injective]
    refine congrArg (e '' ·) (Subset.antisymm (inter_subset_inter_left _
      (image_mono inter_subset_left)) ?_)
    rintro _ ⟨⟨x, hx, rfl⟩, hx0⟩
    exact ⟨⟨x, ⟨hx, by_contra fun hb => (show 0 < h x.1 from hx0).ne' (hbd.le hb)⟩, rfl⟩, hx0⟩
  obtain ⟨C', -⟩ := C.exists_map hh (F := e) (e.isOpenEmbedding.comp hh.isOpenEmbedding_subtypeVal)
  rw [he, hmid, hmid] at C'
  have hval : ∀ {R : Set {x // 0 ≤ h x}} {y : M}, y ∈ e '' (Subtype.val '' R) →
      ∃ hy : 0 ≤ h (e.symm y), (⟨e.symm y, hy⟩ : {x // 0 ≤ h x}) ∈ R := by
    rintro R _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨by rw [e.symm_apply_apply]; exact x.2, ?_⟩
    rwa [show (⟨e.symm (e x.1), _⟩ : {x // 0 ≤ h x}) = x from Subtype.ext (e.symm_apply_apply _)]
  have hsub : e '' (Subtype.val '' P) ∩ e '' (Subtype.val '' Q) =
      e '' (Subtype.val '' (P ∩ Q)) := by
    rw [image_inter Subtype.val_injective, image_inter e.injective]
  refine ⟨nonempty_crossing_of_inter_eq C' (by rw [inter_assoc, inter_self])
    (by rw [inter_assoc, inter_self]), ?_, ?_, ?_⟩
  · rw [hsub, ← he]
    exact image_mono (image_subset_iff.2 fun x hx => hoff x hx)
  · rw [hsub]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨γ, hγ, ⟨u, hu⟩, hr⟩ := hcirc x hx
    exact ⟨⟨fun w => e (γ w).1, by fun_prop⟩, fun a b e' => hγ (Subtype.ext (e.injective e')),
      ⟨u, congrArg (fun w : {x // 0 ≤ h x} => e w.1) hu⟩,
      range_subset_iff.2 fun w => mem_image_of_mem _ (mem_image_of_mem _ (hr ⟨w, rfl⟩))⟩
  · intro γ hγ
    have hmem : ∀ u, ∃ hy, (⟨e.symm (γ u).1, hy⟩ : {x // 0 ≤ h x}) ∈ P ∩ Q := fun u =>
      hval (hsub.subset (γ u).2)
    let δ : C(Circle, {x // 0 ≤ h x}) :=
      ⟨fun u => ⟨e.symm (γ u).1, (hmem u).1⟩, by fun_prop⟩
    have hδ : ¬ δ.Nullhomotopic := hess δ (fun a b e' => hγ (Subtype.ext
      (e.symm.injective (congrArg Subtype.val e')))) (range_subset_iff.2 fun u => (hmem u).2)
    have hpull : ∀ R : Set M, (∀ y ∈ R, 0 ≤ h (e.symm y)) → ∀ γ' : C(Circle, R),
        (∀ u, (γ' u : M) = γ u) → ¬ γ'.Nullhomotopic := fun R hR γ' hγ' hn => by
      refine hδ ?_
      have := hn.comp_right (⟨fun y => ⟨e.symm y.1, hR _ y.2⟩, by fun_prop⟩ :
        C(R, {x // 0 ≤ h x}))
      rwa [show (⟨fun y : R => (⟨e.symm y.1, hR _ y.2⟩ : {x // 0 ≤ h x}), by fun_prop⟩ :
        C(R, {x // 0 ≤ h x})).comp γ' = δ from
          ContinuousMap.ext fun u => Subtype.ext (congrArg e.symm (hγ' u))] at this
    exact ⟨hpull _ (fun y hy => (hval hy).1) _ fun u => rfl,
      hpull _ (fun y hy => (hval hy).1) _ fun u => rfl⟩

end Manifold3.SeifertIsotopy
