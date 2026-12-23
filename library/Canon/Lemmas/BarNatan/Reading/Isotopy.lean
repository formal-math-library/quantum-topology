/-
The cobordisms that describe curtains and isotopic surfaces.
-/
import Canon.BarNatan.EmbeddedCob3
import Canon.Lemmas.BarNatan.Reading.Euler

/-!
# Curtains and isotopic surfaces

The vertical curtain over a curve is described by the identity, and surfaces that a homeomorphism
carries to each other which fixes the boundary of the cylinder are described by the same cobordism.

## Main results

* `BarNatan.Reading.isUnderlying_curtain`
* `BarNatan.Reading.IsUnderlying.image`
-/

open Set Metric Topology Function FurtherNotions AlgebraicTopology

noncomputable section

namespace BarNatan.Reading

open CylinderCobordism EmbeddedCob3
open Underlying (component component_eq eq_component eq_of_mem_pieces closedPieces
  image_connectedComponentIn_of_invOn nonempty_homeomorph_image)

/-- The components of a curtain are the curtains over the components of the curve. -/
theorem prod_mem_pieces_curtain {S K : Set ℂ} (hK : K ∈ pieces S) :
    K ×ˢ Icc (0 : ℝ) 1 ∈ pieces (curtain S) := by
  obtain ⟨z, hz, rfl⟩ := hK
  have h0 : ((z, 0) : ℂ × ℝ) ∈ curtain S := ⟨hz, by simp⟩
  refine ⟨(z, 0), h0, Subset.antisymm (fun p hp => ⟨?_, (connectedComponentIn_subset _ _ hp).2⟩)
    ((isPreconnected_connectedComponentIn.prod isPreconnected_Icc).subset_connectedComponentIn
      ⟨mem_connectedComponentIn hz, by simp⟩
      (prod_mono (connectedComponentIn_subset S z) subset_rfl))⟩
  refine (isPreconnected_connectedComponentIn.image Prod.fst
    continuous_fst.continuousOn).subset_connectedComponentIn ⟨_, mem_connectedComponentIn h0, rfl⟩
    (image_subset_iff.2 fun q hq => (connectedComponentIn_subset _ _ hq).1) (mem_image_of_mem _ hp)

variable {k : ℕ} {b : Fin k → ℂ} {S S' : Set ℂ} {C : Set (ℂ × ℝ)} {O O' : BarNatan.Smoothing k}
  {l : O.Loop → Set ℂ} {l' : O'.Loop → Set ℂ}

/-! ### Curtains -/

section Curtain

variable (hS : IsReading b S O l)
include hS

/-- Two ports are on one component of the identity exactly if they are on one part of the curve. -/
theorem id_rel_iff (x y : Port O O) :
    (Cobordism.id O).rel.r x y ↔
      part b S l (x.map id (Sum.elim id id)) = part b S l (y.map id (Sum.elim id id)) := by
  rw [hS.part_eq_part_iff]
  rcases x with i | K <;> rcases y with j | K'
  · rw [Cobordism.id_rel_inl_iff]
    simp [eq_comm]
  · refine iff_of_false (fun h => ?_) (by simp)
    rcases K' with K' | K' <;> exact Sum.inl_ne_inr h
  · refine iff_of_false (fun h => ?_) (by simp)
    rcases K with K | K <;> exact Sum.inr_ne_inl h
  · rw [Cobordism.id_rel_inr_iff]
    simp

variable (hC : IsSurface b S S (curtain S))
include hC

/-- The component of a curtain at a port is the curtain over a part of the curve. -/
theorem component_curtain (x : Port O O) :
    component (curtain S) (edge b l l x) =
      part b S l (x.map id (Sum.elim id id)) ×ˢ Icc (0 : ℝ) 1 := by
  have h := prod_mem_pieces_curtain (hS.part_mem_pieces (x.map id (Sum.elim id id)))
  obtain ⟨p, hp, hp'⟩ : ∃ p ∈ edge b l l x,
      p ∈ part b S l (x.map id (Sum.elim id id)) ×ˢ Icc (0 : ℝ) 1 := by
    rcases x with i | a | a
    · exact ⟨(b i, 0), ⟨rfl, by simp⟩, hS.mem_part_inl i, by simp⟩
    · obtain ⟨z, hz⟩ := nonempty_of_mem_pieces (hS.loop_mem a).1
      exact ⟨(z, 1), ⟨hz, rfl⟩, hz, by simp⟩
    · obtain ⟨z, hz⟩ := nonempty_of_mem_pieces (hS.loop_mem a).1
      exact ⟨(z, 0), ⟨hz, rfl⟩, hz, by simp⟩
  exact (eq_component (isConnected_edge hS hS x) (edge_subset hS hS hC x) h hp hp').symm

/-- **The cobordism that describes a curtain** is the identity. -/
theorem isUnderlying_curtain : IsUnderlying b l l (curtain S) (Cobordism.id O) := by
  refine ⟨fun x y => ?_, fun x => ?_, fun g => ?_⟩
  · rw [component_curtain hS hC, component_curtain hS hC, id_rel_iff hS,
      prod_eq_prod_iff_of_nonempty ((hS.isConnected_part _).nonempty.prod ⟨0, by simp⟩),
      and_iff_left rfl]
  · set K := part b S l (x.map id (Sum.elim id id)) with hK
    set T : Finset (Fin k ⊕ O.Loop) := Finset.univ.filter fun m => part b S l m = K with hT
    have hTK : ⋃ m ∈ T, part b S l m = K := Subset.antisymm
      (iUnion₂_subset fun m hm => (Finset.mem_filter.1 hm).2.subset)
      (subset_iUnion₂ (s := fun m (_ : m ∈ T) => part b S l m) _ (by simp [hT, hK]))
    obtain ⟨⟨N, hN⟩, hχ⟩ := eulerCharacteristic_iUnion_part hS T fun i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (hS.part_eq_part_iff.2 (Or.inr ⟨i, rfl, rfl⟩)).symm.trans (Finset.mem_filter.1 hi).2⟩
    rw [hTK] at hN hχ
    have : ContractibleSpace (Icc (0 : ℝ) 1) :=
      (convex_Icc 0 1).contractibleSpace ⟨0, by simp⟩
    have hw := Cobordism.weight_id O x
    have hp : pointCount T = pointCount ((Cobordism.id O).cls x) := by
      simp only [pointCount, hT, hK, Finset.mem_filter, Finset.mem_univ, true_and,
        Cobordism.mem_cls, id_rel_iff hS]
      exact congrArg Finset.card (Finset.filter_congr fun i _ => eq_comm)
    rw [component_curtain hS hC,
      eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.prod K (Icc 0 1)),
      hN.prod_of_contractibleSpace.2, hχ, hp]
    unfold Cobordism.weight partWeight at hw
    linarith
  · have h : closedPieces (curtain S) = ∅ := eq_empty_of_forall_notMem fun P hP => by
      obtain ⟨p, hp⟩ := nonempty_of_mem_pieces hP.1
      have hpS := subset_of_mem_pieces hP.1 hp
      have h1 := eq_of_mem_pieces hP.1 (prod_mem_pieces_curtain ⟨p.1, hpS.1, rfl⟩) hp
        ⟨mem_connectedComponentIn hpS.1, hpS.2⟩
      have h2 : (p.1, (0 : ℝ)) ∈ P := h1.symm.subset ⟨mem_connectedComponentIn hpS.1, by simp⟩
      exact lt_irrefl _ (hP.2 h2).2.1
    rw [h]
    simp [Cobordism.id]

end Curtain

/-! ### Isotopic surfaces -/

section Isotopic

/-- Every edge has a point on the top or on the bottom of the cylinder. -/
theorem exists_mem_edge (hS : IsReading b S O l) (hS' : IsReading b S' O' l') (x : Port O O') :
    ∃ p ∈ edge b l l' x, p.2 = 0 ∨ p.2 = 1 := by
  rcases x with i | a | a
  · exact ⟨(b i, 0), ⟨rfl, by simp⟩, Or.inl rfl⟩
  · obtain ⟨z, hz⟩ := nonempty_of_mem_pieces (hS.loop_mem a).1
    exact ⟨(z, 1), ⟨hz, rfl⟩, Or.inr rfl⟩
  · obtain ⟨z, hz⟩ := nonempty_of_mem_pieces (hS'.loop_mem a).1
    exact ⟨(z, 0), ⟨hz, rfl⟩, Or.inl rfl⟩

variable {X : Cobordism O O'} {C' : Set (ℂ × ℝ)} (hX : IsUnderlying b l l' C X)
  (hS : IsReading b S O l) (hS' : IsReading b S' O' l') (hC : IsSurface b S S' C)
include hX hS hS' hC

/-- **Invariance under homeomorphisms** that respect the edges and the boundary of the cylinder. -/
theorem IsUnderlying.of_invOn {S₁ S₁' : Set ℂ} {l₁ : O.Loop → Set ℂ} {l₁' : O'.Loop → Set ℂ}
    (hS₁ : IsReading b S₁ O l₁) (hS₁' : IsReading b S₁' O' l₁') (hC' : IsSurface b S₁ S₁' C')
    {f g : ℂ × ℝ → ℂ × ℝ}
    (hf : ContinuousOn f C) (hg : ContinuousOn g C') (hm : MapsTo f C C') (hm' : MapsTo g C' C)
    (hi : InvOn g f C C') (he : ∀ x : Port O O', ∃ p ∈ edge b l l' x, f p ∈ edge b l₁ l₁' x)
    (hin : ∀ p ∈ C, f p ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 ↔ p ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    IsUnderlying b l₁ l₁' C' X := by
  have hcomp : ∀ x, component C' (edge b l₁ l₁' x) = f '' component C (edge b l l' x) := by
    intro x
    obtain ⟨p, hp, hfp⟩ := he x
    rw [component_eq (isConnected_edge hS hS' x).isPreconnected (edge_subset hS hS' hC x) hp,
      component_eq (isConnected_edge hS₁ hS₁' x).isPreconnected (edge_subset hS₁ hS₁' hC' x) hfp,
      image_connectedComponentIn_of_invOn hf hg hm hi hm' (edge_subset hS hS' hC x hp)]
  have hsub : ∀ x, component C (edge b l l' x) ⊆ C := fun x =>
    subset_of_mem_pieces (component_edge_mem_pieces hS hS' hC x)
  have hinj : ∀ {P Q}, P ⊆ C → Q ⊆ C → (f '' P = f '' Q ↔ P = Q) := fun hP hQ =>
    hi.1.injOn.image_eq_image_iff hP hQ
  have hχ : ∀ {P}, P ⊆ C → eulerCharacteristic ↥(f '' P) = eulerCharacteristic P := fun hP => by
    obtain ⟨e⟩ := nonempty_homeomorph_image hf hg hm hi hP
    exact (eulerCharacteristic_eq_of_homeomorph e).symm
  refine ⟨fun x y => ?_, fun x => ?_, fun n => ?_⟩
  · rw [hcomp, hcomp, hinj (hsub x) (hsub y), hX.rel_iff]
  · rw [hcomp, hχ (hsub x), hX.euler_eq]
  have himg : {P ∈ closedPieces C' | eulerCharacteristic P = 2 - 2 * (n : ℤ)} =
      Set.image f '' {P ∈ closedPieces C | eulerCharacteristic P = 2 - 2 * (n : ℤ)} := by
    ext P
    constructor
    · rintro ⟨⟨⟨y, hy, rfl⟩, hPi⟩, hP⟩
      have h1 := image_connectedComponentIn_of_invOn hf hg hm hi hm' (hm' hy)
      rw [hi.2 hy] at h1
      have h2 := connectedComponentIn_subset C (g y)
      refine ⟨_, ⟨⟨⟨g y, hm' hy, rfl⟩, fun p hp => (hin p (h2 hp)).1 (hPi ?_)⟩, ?_⟩, h1⟩
      · exact h1 ▸ mem_image_of_mem f hp
      · rw [← hχ h2, h1, hP]
    · rintro ⟨_, ⟨⟨⟨x, hx, rfl⟩, hPi⟩, hP⟩, rfl⟩
      have h2 := connectedComponentIn_subset C x
      refine ⟨⟨⟨f x, hm hx, (image_connectedComponentIn_of_invOn hf hg hm hi hm' hx).symm⟩, ?_⟩, ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact (hin p (h2 hp)).2 (hPi hp)
      · rw [hχ h2, hP]
  rw [himg, InjOn.ncard_image fun P hP Q hQ => (hinj (subset_of_mem_pieces hP.1.1)
    (subset_of_mem_pieces hQ.1.1)).1, hX.count_closed]

/-- A homeomorphism of the space that respects the edges and the boundary of the cylinder. -/
theorem IsUnderlying.image_of_edge {S₁ S₁' : Set ℂ} {l₁ : O.Loop → Set ℂ} {l₁' : O'.Loop → Set ℂ}
    (hS₁ : IsReading b S₁ O l₁) (hS₁' : IsReading b S₁' O' l₁') {h : (ℂ × ℝ) ≃ₜ (ℂ × ℝ)}
    (hC' : IsSurface b S₁ S₁' (h '' C))
    (he : ∀ x : Port O O', ∃ p ∈ edge b l l' x, h p ∈ edge b l₁ l₁' x)
    (hin : ∀ p, h p ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 ↔ p ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    IsUnderlying b l₁ l₁' (h '' C) X := by
  refine hX.of_invOn hS hS' hC hS₁ hS₁' hC' (g := h.symm) h.continuous.continuousOn
    h.symm.continuous.continuousOn (mapsTo_image _ _) ?_ ⟨fun p _ => h.symm_apply_apply p,
      fun p _ => h.apply_symm_apply p⟩ he fun p _ => hin p
  rintro _ ⟨p, hp, rfl⟩
  rwa [h.symm_apply_apply]

/-- **Isotopic surfaces** are described by the same cobordism. -/
theorem IsUnderlying.image {h : (ℂ × ℝ) ≃ₜ (ℂ × ℝ)} (hC' : IsSurface b S S' (h '' C))
    (hh : ∀ p ∉ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1, h p = p) : IsUnderlying b l l' (h '' C) X := by
  refine hX.image_of_edge hS hS' hC hS hS' hC' (fun x => ?_) fun p => ?_
  · obtain ⟨p, hp, hp'⟩ := exists_mem_edge hS hS' x
    refine ⟨p, hp, (hh p fun h' => ?_).symm ▸ hp⟩
    exact hp'.elim h'.2.1.ne' h'.2.2.ne
  · by_cases hp : p ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1
    · refine iff_of_true ?_ hp
      by_contra h'
      exact h' (mem_of_eq_of_mem (h.injective (hh (h p) h')) hp)
    · rw [hh p hp]

end Isotopic

end BarNatan.Reading

end
