/-
The regions of a cellular link are the faces of its diagram.
-/
import Canon.Lemmas.Checks.Proofs.VirtualGenus.PlacedLabels
import Canon.Lemmas.Perm.CycleCount
import Canon.Other.Proofs.Lemmas.Knot.Virtual.Cellular
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Regions and faces

The projection of a cellular link cuts the surface into open discs.  There is one for each face of
paired points that are placed on the projection, and the surface has one component for each of their
pieces.

## Main results

* `Canon.SurfaceLink.IsPlacing.card_regions`: the regions.
* `Canon.SurfaceLink.IsPlacing.card_components`: the components.
-/

noncomputable section

open Set Filter Function Equiv.Perm Metric Topology
open scoped Topology Manifold ContDiff

namespace Canon.SurfaceLink

/-- The plane without a disc is connected. -/
private theorem isPreconnected_compl_closedBall {r : ℝ} (hr : 0 ≤ r) :
    IsPreconnected (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)ᶜ := by
  have h : (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)ᶜ =
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.1 • p.2) '' (Ioi r ×ˢ sphere 0 1) := by
    ext x
    simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_image, mem_prod, mem_Ioi,
      mem_sphere_zero_iff_norm, Prod.exists]
    constructor
    · intro hx
      have hx0 : ‖x‖ ≠ 0 := (hr.trans_lt hx).ne'
      exact ⟨‖x‖, ‖x‖⁻¹ • x, ⟨hx, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0]⟩, by
        rw [smul_smul, mul_inv_cancel₀ hx0, one_smul]⟩
    · rintro ⟨t, y, ⟨ht, hy⟩, rfl⟩
      rwa [norm_smul, hy, mul_one, Real.norm_eq_abs, abs_of_pos (hr.trans_lt ht)]
  rw [h]
  exact (isPreconnected_Ioi.prod (isPreconnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)).image _
    (continuous_fst.smul continuous_snd).continuousOn

section Plane

variable {X F : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] {Γ : Set X} {x : X}

/-- A region is closed off the set that bounds it. -/
private theorem closure_connectedComponentIn_subset (hΓ : IsClosed Γ) :
    closure (connectedComponentIn Γᶜ x) ⊆ connectedComponentIn Γᶜ x ∪ Γ := by
  intro y hy
  by_contra! h
  rw [mem_union, not_or] at h
  obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hy _ (hΓ.isOpen_compl.connectedComponentIn (x := y))
    (mem_connectedComponentIn h.2)
  rw [connectedComponentIn_eq hw', ← connectedComponentIn_eq hw] at h
  exact h.1 (mem_connectedComponentIn h.2)

/-- A function that is locally constant near a closed set and off it is constant near the end of a
region that is a plane. -/
private theorem exists_eventually_eq_of_plane [CompactSpace X] [T2Space X] (hΓ : IsClosed Γ)
    {φ : EuclideanSpace ℝ (Fin 2) → X} (hφ : IsOpenEmbedding φ)
    (hr : range φ = connectedComponentIn Γᶜ x) {m : X → F}
    (hm : ∀ y ∈ Γ, ∀ᶠ w in 𝓝 y, w ∉ Γ → ∀ᶠ w' in 𝓝 w, m w' = m w) :
    ∃ f, ∀ y ∈ Γ, ∀ᶠ w in 𝓝 y, w ∈ range φ → m w = f := by
  set N := interior {w | w ∉ Γ → ∀ᶠ w' in 𝓝 w, m w' = m w}
  have hN : Γ ⊆ N := fun y hy => mem_interior_iff_mem_nhds.2 (hm y hy)
  have hrΓ : range φ ⊆ Γᶜ := hr ▸ connectedComponentIn_subset _ _
  have hK : IsCompact (φ ⁻¹' Nᶜ) := by
    rw [← preimage_range_inter, hφ.isInducing.isCompact_preimage_iff inter_subset_left]
    have h : range φ ∩ Nᶜ = closure (range φ) ∩ Nᶜ := by
      refine (inter_subset_inter_left _ subset_closure).antisymm fun w hw => ⟨?_, hw.2⟩
      have := closure_connectedComponentIn_subset hΓ (hr ▸ hw.1)
      rw [hr]
      exact this.resolve_right fun h => hw.2 (hN h)
    rw [h]
    exact (isClosed_closure.inter isOpen_interior.isClosed_compl).isCompact
  obtain ⟨r, hr0, hKr⟩ := hK.isBounded.subset_closedBall_lt 0 0
  have hconst : ∀ p ∈ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)ᶜ,
      ∀ q ∈ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)ᶜ, m (φ p) = m (φ q) := by
    intro p hp q hq
    refine (isPreconnected_compl_closedBall hr0.le).induction₂ (fun p q => m (φ p) = m (φ q))
      (fun p hp => nhdsWithin_le_nhds ?_) (fun p q r _ _ _ h h' => h.trans h')
      (fun p q _ _ h => h.symm) hp hq
    have h : φ p ∈ N := by
      by_contra h
      exact hp (hKr h)
    exact (hφ.continuous.continuousAt.eventually
      (interior_subset h (hrΓ ⟨p, rfl⟩))).mono fun q hq => hq.symm
  obtain ⟨p₀, hp₀⟩ : ((closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)ᶜ).Nonempty := by
    obtain ⟨p, hp⟩ := NormedSpace.exists_lt_norm ℝ (EuclideanSpace ℝ (Fin 2)) r
    exact ⟨p, by simpa using hp⟩
  refine ⟨m (φ p₀), fun y hy => ?_⟩
  have hy' : y ∉ φ '' closedBall 0 r := fun ⟨p, _, h⟩ => hrΓ ⟨p, h⟩ hy
  filter_upwards [((isCompact_closedBall 0 r).image hφ.continuous).isClosed.isOpen_compl.mem_nhds hy']
    with w hw
  rintro ⟨p, rfl⟩
  exact hconst p (fun hp => hw ⟨p, hp, rfl⟩) p₀ hp₀

end Plane

variable {S : ClosedOrientedManifold 2} {L : SurfaceLink S}

/-- Every component of the surface of a cellular link meets the projection. -/
theorem IsCellular.exists_mem_connectedComponent (hc : L.IsCellular) (x : S.carrier) :
    ∃ y ∈ L.shadowImage, y ∈ connectedComponent x := by
  by_contra! hno
  have hx : x ∉ L.shadowImage := fun h => hno x h mem_connectedComponent
  obtain ⟨φ, hφ, hφ', hr⟩ := hc x hx
  have h : connectedComponentIn L.shadowImageᶜ x = connectedComponent x :=
    (isPreconnected_connectedComponentIn.subset_connectedComponent
      (mem_connectedComponentIn hx)).antisymm
      (isPreconnected_connectedComponent.subset_connectedComponentIn mem_connectedComponent
        fun y hy h => hno y h hy)
  rw [h] at hr
  have hcomp := ((hφ'.isLocalHomeomorph.isOpenEmbedding_of_injective
    hφ).isInducing.isCompact_preimage_iff hr.superset).2 isClosed_connectedComponent.isCompact
  rw [← hr, preimage_range] at hcomp
  exact noncompact_univ _ hcomp

namespace IsPlacing

variable {P : Type} [Finite P] {τ : Equiv.Perm P} {A : PairedPoints P} {v : P → Fin L.numComponents × ℝ}

/-- The face of a region of a cellular link. -/
private theorem exists_regionFace [Nonempty P] (hL : L.IsGeneric) (hc : L.IsCellular)
    (hv : FollowsCircles τ v) (hp : L.IsPlacing A τ v) :
    ∃ f : S.carrier → Quotient (SameCycle.setoid (A.face τ)),
      (∀ x ∉ L.shadowImage, ∀ x' ∉ L.shadowImage, f x = f x' ↔
        connectedComponentIn L.shadowImageᶜ x = connectedComponentIn L.shadowImageᶜ x') ∧
      (∀ X, ∃ x ∉ L.shadowImage, f x = X) ∧
      ∀ y ∈ L.shadowImage, ∀ᶠ w in 𝓝 y, w ∉ L.shadowImage → ∃ (X : P × Bool) (q : P) (t : ℝ),
        ⟦X⟧ = f w ∧ (X.1 = q ∨ X.1 = A.mate q) ∧ L.shadow (v q).1 t = y := by
  have hΓ := L.isCompact_shadowImage.isClosed
  have : LocallyConnectedSpace S.carrier := ChartedSpace.locallyConnectedSpace
    (EuclideanSpace ℝ (Fin 2)) S.carrier
  obtain ⟨m, hm, hm'⟩ := exists_face hL hv hp
  have key : ∀ x ∉ L.shadowImage, ∃ f, ∀ y ∈ L.shadowImage, ∀ᶠ w in 𝓝 y,
      w ∈ connectedComponentIn L.shadowImageᶜ x → m w = f := fun x hx => by
    obtain ⟨φ, hφ, hφ', hr⟩ := hc x hx
    obtain ⟨f, hf⟩ := exists_eventually_eq_of_plane hΓ
      (hφ'.isLocalHomeomorph.isOpenEmbedding_of_injective hφ) hr
      fun y hy => (hm y hy).mono fun w hw hwΓ => (hw hwΓ).1
    exact ⟨f, hr ▸ hf⟩
  have : Nonempty (Quotient (SameCycle.setoid (A.face τ))) := ⟨⟦(Classical.arbitrary P, true)⟧⟩
  choose! f hf using key
  have hfreq : ∀ x ∉ L.shadowImage, ∃ y ∈ L.shadowImage, ∃ᶠ w in 𝓝 y,
      w ∈ connectedComponentIn L.shadowImageᶜ x := fun x hx => by
    by_contra hno
    obtain ⟨φ, hφ, hφ', hr⟩ := hc x hx
    have hcl : IsClosed (connectedComponentIn L.shadowImageᶜ x) :=
      isClosed_of_closure_subset fun y hy =>
        (closure_connectedComponentIn_subset hΓ hy).resolve_right fun h =>
          hno ⟨y, h, mem_closure_iff_frequently.1 hy⟩
    have hemb := hφ'.isLocalHomeomorph.isOpenEmbedding_of_injective hφ
    have hcomp := (hemb.isInducing.isCompact_preimage_iff hr.superset).2 hcl.isCompact
    rw [← hr, preimage_range] at hcomp
    exact noncompact_univ _ hcomp
  have hX : ∀ x ∉ L.shadowImage, ∃ X : P × Bool, ⟦X⟧ = f x ∧
      L.endRegion v X = connectedComponentIn L.shadowImageᶜ x := fun x hx => by
    obtain ⟨y, hy, hfr⟩ := hfreq x hx
    obtain ⟨w, hw, h1, h2⟩ := (hfr.and_eventually ((hm y hy).and (hf x hx y hy))).exists
    obtain ⟨-, X, -, -, hX, hr, -⟩ := h1 (connectedComponentIn_subset _ _ hw)
    exact ⟨X, hX.trans (h2 hw), hr.trans (connectedComponentIn_eq hw).symm⟩
  have heq : ∀ x ∉ L.shadowImage, ∀ x' ∉ L.shadowImage, f x = f x' ↔
      connectedComponentIn L.shadowImageᶜ x = connectedComponentIn L.shadowImageᶜ x' := by
    intro x hx x' hx'
    constructor
    · intro h
      obtain ⟨X, h1, h2⟩ := hX x hx
      obtain ⟨X', h3, h4⟩ := hX x' hx'
      rw [← h2, ← h4]
      exact endRegion_eq_of_sameCycle hL hp (Quotient.exact (h1.trans (h.trans h3.symm)))
    · intro h
      obtain ⟨y, hy, hfr⟩ := hfreq x hx
      obtain ⟨w, hw, h1, h2⟩ := (hfr.and_eventually ((hf x hx y hy).and (hf x' hx' y hy))).exists
      exact (h1 hw).symm.trans (h2 (h ▸ hw))
  have hsurj : ∀ X, ∃ x ∉ L.shadowImage, f x = X := fun X => by
    obtain ⟨X, rfl⟩ := Quotient.exists_rep X
    obtain ⟨x, hx, hr, y, hy, hfr⟩ := hm' X
    obtain ⟨w, ⟨hw, h1⟩, h2⟩ := (hfr.and_eventually (hf x hx y hy)).exists
    exact ⟨x, hx, (h2 (hr ▸ hw)).symm.trans h1⟩
  refine ⟨f, heq, hsurj, fun y hy => ?_⟩
  choose g hg hg' using hsurj
  filter_upwards [hm y hy, eventually_all.2 fun X => hf (g X) (hg X) y hy] with w h1 h2 hw
  obtain ⟨-, X, q, t, hX, -, hq, ht⟩ := h1 hw
  refine ⟨X, q, t, hX.trans ?_, hq, ht⟩
  rw [h2 (f w) ((heq _ hw _ (hg _)).1 (hg' (f w)).symm ▸ mem_connectedComponentIn hw), hg']

/-- **Regions.**  The projection of a cellular link cuts the surface into as many discs as the placed
points have faces. -/
theorem card_regions (hL : L.IsGeneric) (hc : L.IsCellular) (hv : FollowsCircles τ v)
    (hp : L.IsPlacing A τ v) :
    Finite (ConnectedComponents ↥L.shadowImageᶜ) ∧
      Nat.card (ConnectedComponents ↥L.shadowImageᶜ) =
        Nat.card (Quotient (SameCycle.setoid (A.face τ))) := by
  rcases isEmpty_or_nonempty P with hP | hP
  · have : IsEmpty S.carrier := ⟨fun x => by
      obtain ⟨y, hy, -⟩ := hc.exists_mem_connectedComponent x
      obtain ⟨i, -⟩ := mem_iUnion.1 hy
      exact isEmptyElim (hv.exists_mem i).choose⟩
    have : IsEmpty (ConnectedComponents ↥L.shadowImageᶜ) :=
      ⟨fun c => isEmptyElim (ConnectedComponents.surjective_coe c).choose.1⟩
    have : IsEmpty (Quotient (SameCycle.setoid (A.face τ))) := Quotient.instIsEmpty
    exact ⟨inferInstance, by simp⟩
  obtain ⟨f, hf, hsurj, -⟩ := exists_regionFace hL hc hv hp
  have hcomp : ∀ x y : ↥L.shadowImageᶜ, f x = f y ↔ (x : ConnectedComponents ↥L.shadowImageᶜ) = y := by
    intro x y
    rw [hf x x.2 y y.2, connectedComponentIn_eq_image x.2, connectedComponentIn_eq_image y.2,
      Subtype.val_injective.image_injective.eq_iff, ConnectedComponents.coe_eq_coe]
  choose r hr using ConnectedComponents.surjective_coe (α := ↥L.shadowImageᶜ)
  have hbij : Bijective fun c => f (r c) := by
    refine ⟨fun c c' h => ?_, fun X => ?_⟩
    · rw [← hr c, ← hr c']
      exact (hcomp _ _).1 h
    · obtain ⟨x, hx, rfl⟩ := hsurj X
      exact ⟨(⟨x, hx⟩ : ↥L.shadowImageᶜ), (hcomp _ ⟨x, hx⟩).2 (hr _)⟩
  exact ⟨Finite.of_injective _ hbij.1, Nat.card_congr (Equiv.ofBijective _ hbij)⟩

/-- **Components.**  The surface of a cellular link has as many components as the placed points have
pieces. -/
theorem card_components (hL : L.IsGeneric) (hc : L.IsCellular) (hv : FollowsCircles τ v)
    (hp : L.IsPlacing A τ v) : Nat.card (ConnectedComponents S.carrier) = A.numPieces τ := by
  have hΓ := L.isCompact_shadowImage.isClosed
  have hlc : LocallyConnectedSpace S.carrier := ChartedSpace.locallyConnectedSpace
    (EuclideanSpace ℝ (Fin 2)) S.carrier
  have hmk : ∀ i t t', (L.shadow i t : ConnectedComponents S.carrier) = L.shadow i t' :=
    fun i t t' => ConnectedComponents.coe_eq_coe'.2
      ((isPreconnected_range (L.contMDiff_shadow i).continuous).subset_connectedComponent
        ⟨t', rfl⟩ ⟨t, rfl⟩)
  let g : Quotient (A.pieceSetoid τ) → ConnectedComponents S.carrier :=
    Quotient.lift (fun q => (L.shadow (v q).1 (v q).2 : ConnectedComponents S.carrier)) fun q q' h =>
      PairedPoints.pieceSetoid_le (r := Setoid.ker fun q =>
          (L.shadow (v q).1 (v q).2 : ConnectedComponents S.carrier)) A τ
        (fun q => (hmk _ _ _).trans (congrArg (fun i => (L.shadow i (v (τ q)).2 :
          ConnectedComponents S.carrier)) (hv.component_next q).symm))
        (fun q => by
          by_cases hm : A.mate q = q
          · rw [hm]
          · exact congrArg _ (hp.shadow_mate q hm).symm) h
  refine (Nat.card_congr (Equiv.ofBijective g ⟨?_, fun x => ?_⟩)).symm
  · refine Quotient.ind₂ fun q₁ q₂ h => ?_
    have : Nonempty P := ⟨q₁⟩
    obtain ⟨f, hf, -, hfy⟩ := exists_regionFace hL hc hv hp
    have hτ : ∀ q, A.pieceSetoid τ q (τ q) := fun q => Relation.EqvGen.rel _ _ (Or.inl rfl)
    have hm : ∀ q, A.pieceSetoid τ q (A.mate q) := fun q => Relation.EqvGen.rel _ _ (Or.inr rfl)
    have hface : ∀ X, A.pieceSetoid τ X.1 (A.face τ X).1 := fun X => by
      have h1 : A.pieceSetoid τ X.1 (PairedPoints.edgeEnd τ X).1 := by
        obtain ⟨q, _ | _⟩ := X
        · exact (A.pieceSetoid τ).symm' (by simpa using hτ (τ.symm q))
        · exact hτ q
      refine (A.pieceSetoid τ).trans' h1 ?_
      rw [PairedPoints.face_apply, PairedPoints.turn]
      split_ifs
      exacts [(A.pieceSetoid τ).refl' _, hm _]
    let π : Quotient (SameCycle.setoid (A.face τ)) → Quotient (A.pieceSetoid τ) :=
      Quotient.lift (fun X => ⟦X.1⟧) fun X Y h => Quotient.sound <|
        sameCycle_setoid_le_of_step (A.face τ) ((A.pieceSetoid τ).comap Prod.fst) hface h
    have hex : ∀ w, ∃ κ, (w ∉ L.shadowImage → κ = π (f w)) ∧
        ∀ q t, L.shadow (v q).1 t = w → κ = (⟦q⟧ : Quotient (A.pieceSetoid τ)) := fun w => by
      by_cases hw : w ∈ L.shadowImage
      · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hw
        obtain ⟨q, rfl⟩ := hv.exists_mem i
        exact ⟨⟦q⟧, fun h => absurd hw h, fun q' t' h =>
          Quotient.sound (pieceSetoid_of_shadow_eq hL hv hp h.symm)⟩
      · exact ⟨π (f w), fun _ => rfl, fun q t h =>
          absurd (show w ∈ L.shadowImage from mem_iUnion.2 ⟨_, t, h⟩) hw⟩
    choose c hc₁ hc₂ using hex
    have hconst : IsLocallyConstant c := by
      refine (IsLocallyConstant.iff_eventually_eq c).2 fun w => ?_
      by_cases hw : w ∈ L.shadowImage
      · have hcurve : ∀ᶠ w' in 𝓝 w, ∀ i, w' ∈ range (L.shadow i) → w ∈ range (L.shadow i) :=
          eventually_all.2 fun i => by
            by_cases hwi : w ∈ range (L.shadow i)
            · exact .of_forall fun _ _ => hwi
            · have hcl : IsClosed (range (L.shadow i)) := (Periodic.compact_of_continuous
                (fun t => congrArg Prod.fst (L.isFamily.periodic i t)) one_ne_zero
                (L.contMDiff_shadow i).continuous).isClosed
              filter_upwards [hcl.isOpen_compl.mem_nhds hwi] with w' h h'
              exact absurd h' h
        filter_upwards [hfy w hw, hcurve] with w' h1 h2
        by_cases hw' : w' ∈ L.shadowImage
        · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hw'
          obtain ⟨q, rfl⟩ := hv.exists_mem i
          obtain ⟨t', ht'⟩ := h2 _ ⟨t, rfl⟩
          rw [hc₂ _ q t rfl, hc₂ _ q t' ht']
        · obtain ⟨X, q, t, hX, hq, ht⟩ := h1 hw'
          rw [hc₁ _ hw', hc₂ _ q t ht, ← hX]
          refine Quotient.sound ?_
          rcases hq with hq | hq <;> rw [hq]
          exact (A.pieceSetoid τ).symm' (hm q)
      · filter_upwards [hΓ.isOpen_compl.connectedComponentIn.mem_nhds
          (mem_connectedComponentIn hw)] with w' hw'
        have hw'' := connectedComponentIn_subset _ _ hw'
        rw [hc₁ _ hw, hc₁ _ hw'', (hf _ hw'' _ hw).2 (connectedComponentIn_eq hw').symm]
    rw [← hc₂ _ q₁ _ rfl, ← hc₂ _ q₂ _ rfl]
    exact hconst.apply_eq_of_isPreconnected isPreconnected_connectedComponent mem_connectedComponent
      (ConnectedComponents.coe_eq_coe'.1 h.symm)
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    obtain ⟨y, hy, hyx⟩ := hc.exists_mem_connectedComponent x
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨q, rfl⟩ := hv.exists_mem i
    exact ⟨⟦q⟧, (hmk _ _ _).trans (ConnectedComponents.coe_eq_coe'.2 hyx)⟩

end IsPlacing

end Canon.SurfaceLink

end
