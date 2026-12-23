/-
Lemmas only: Riemann surfaces that contain another one without small discs.
-/
import Canon.Lemmas.BareCurves.Regluing.Components
import Canon.Lemmas.BareCurves.Regluing.Ends

/-!
# Riemann surfaces that contain another one without small discs

Let a compact Riemann surface contain another one without small discs.  If none of its components
is hidden in the discs, and its Euler characteristic is not smaller, then the rest of it consists of
one part for each disc, of Euler characteristic one.

## Main definitions

* `BareCurves.IsDiscs`: disjoint discs in a Riemann surface.
* `BareCurves.IsMost`: surfaces that contain another one without small discs.

## Main result

* `BareCurves.IsMost.exists_parts`: the parts.
-/

open AlgebraicTopology Function Manifold Metric Set Topology TopologicalSpace
open StableMappingClass.Moduli (ring)

noncomputable section

namespace BareCurves

variable {T D : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [TopologicalSpace D]
  [ChartedSpace ℂ D] {P : Type}

/-- Disjoint discs in a surface. -/
structure IsDiscs (φ : P → ℂ → T) : Prop where
  mdifferentiableOn : ∀ p, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (φ p) (ball 0 1)
  eq : ∀ {p q : P} {z w : ℂ}, z ∈ ball (0 : ℂ) 1 → w ∈ ball (0 : ℂ) 1 → φ p z = φ q w →
    p = q ∧ z = w

/-- The surface `D` contains, by `ψ`, the surface `T` without the discs of radius `r`.  All its
components are seen outside the discs of radius one, and its Euler characteristic is not smaller. -/
structure IsMost (r : ℝ) (φ : P → ℂ → T) (ψ : T → D) : Prop where
  mdifferentiableOn : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ψ (⋃ p, φ p '' closedBall 0 r)ᶜ
  injOn : InjOn ψ (⋃ p, φ p '' closedBall 0 r)ᶜ
  exists_mem : ∀ C : Set D, IsClopen C → C.Nonempty → ∃ x ∉ ⋃ p, φ p '' ball 0 1, ψ x ∈ C
  le : eulerCharacteristic T ≤ eulerCharacteristic D

variable [RiemannSurface T] {r : ℝ} {φ : P → ℂ → T} {ψ : T → D}

/-- An injective holomorphic map of an open set is an open embedding. -/
theorem isOpenEmbedding_of_injOn [RiemannSurface D] {f : T → D} {U : Set T} (hU : IsOpen U)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) (hi : InjOn f U) :
    IsOpenEmbedding fun x : U => f x := by
  refine .of_continuous_injective_isOpenMap (continuousOn_iff_continuous_domRestrict.1
    hf.continuousOn) (injOn_iff_injective.1 hi) fun V hV => ?_
  obtain ⟨V, hV', rfl⟩ := isOpen_induced_iff.1 hV
  rw [← image_image f Subtype.val, Subtype.image_preimage_coe]
  exact RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn (hU.inter hV')
    (hf.mono inter_subset_left) (hi.mono inter_subset_left)

omit [RiemannSurface T] in
theorem IsDiscs.injOn (hφ : IsDiscs φ) (p : P) : InjOn (φ p) (ball 0 1) :=
  fun _ hz _ hw h => (hφ.eq hz hw h).2

/-- Open parts of the discs are open. -/
theorem IsDiscs.isOpen_image (hφ : IsDiscs φ) (p : P) {U : Set ℂ} (hU : IsOpen U)
    (h : U ⊆ ball 0 1) : IsOpen (φ p '' U) :=
  RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn hU
    ((hφ.mdifferentiableOn p).mono h) ((hφ.injOn p).mono h)

/-- The union of the smaller closed discs is closed. -/
theorem IsDiscs.isClosed [Finite P] (hφ : IsDiscs φ) {s : ℝ} (hs : s < 1) :
    IsClosed (⋃ p, φ p '' closedBall 0 s) :=
  isClosed_iUnion_of_finite fun p => ((isCompact_closedBall 0 s).image_of_continuousOn
    ((hφ.mdifferentiableOn p).continuousOn.mono (closedBall_subset_ball hs))).isClosed

/-- What remains of a surface that contains another one without small discs consists of one part for
each disc, of Euler characteristic one. -/
theorem IsMost.exists_parts [RiemannSurface D] [CompactSpace T] [CompactSpace D] [Finite P]
    (hφ : IsDiscs φ) (hr : 0 < r) (hr1 : r < 1) (h : IsMost r φ ψ) {B : Set D}
    (hB : B = (ψ '' (⋃ p, φ p '' ball 0 1)ᶜ)ᶜ) : IsOpen B ∧ ∃ C : P → Set D,
      (∀ p, IsOpen (C p) ∧ IsConnected (C p) ∧ C p ⊆ B ∧ (∀ z ∈ ring r 1, ψ (φ p z) ∈ C p) ∧
        (∃ N, IsHomologyFinite ↥(C p) N) ∧ 1 ≤ eulerCharacteristic ↥(C p) ∧
        ∀ Z, IsPreconnected Z → Z ⊆ B → (Z ∩ C p).Nonempty → Z ⊆ C p) ∧
      Pairwise (Disjoint on C) ∧ ⋃ p, C p = B := by
  have := Fintype.ofFinite P
  have := ChartedSpace.locallyConnectedSpace ℂ D
  have hsub : ring r 1 ⊆ ball (0 : ℂ) 1 := fun u hu => mem_ball_zero_iff.2 hu.2
  have hball (p : P) : IsOpen (φ p '' ball 0 1) := hφ.isOpen_image p isOpen_ball subset_rfl
  set A : Set T := (⋃ p, φ p '' closedBall 0 r)ᶜ
  set O : Set T := ⋃ p, φ p '' ball 0 1
  have hA : IsOpen A := (hφ.isClosed hr1).isOpen_compl
  have hO : IsOpen O := isOpen_iUnion hball
  have hOA : Oᶜ ⊆ A := compl_subset_compl.2 (iUnion_mono fun p =>
    image_mono (closedBall_subset_ball hr1))
  have hAO : A ∪ O = univ := eq_univ_of_forall fun x => (em (x ∈ O)).symm.imp_left (hOA ·)
  let g : A → D := fun x => ψ x
  have hg : IsOpenEmbedding g := isOpenEmbedding_of_injOn hA h.mdifferentiableOn h.injOn
  have hrg : ψ '' Oᶜ ⊆ range g := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hOA hx⟩, rfl⟩
  have hBo : IsOpen B := hB ▸ (hO.isClosed_compl.isCompact.image_of_continuousOn
    (h.mdifferentiableOn.continuousOn.mono hOA)).isClosed.isOpen_compl
  have hgB {x : T} (hx : x ∈ A) : ψ x ∈ B ↔ x ∈ O := by
    rw [hB, mem_compl_iff, not_iff_comm]
    exact ⟨fun h1 => ⟨x, h1, rfl⟩, fun ⟨y, hy, h1⟩ => h.injOn (hOA hy) hx h1 ▸ hy⟩
  have hI : range g ∩ B = g '' (Subtype.val ⁻¹' O) := by
    ext y
    constructor
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, (hgB x.2).1 hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_range_self x, (hgB x.2).2 hx⟩
  -- the annuli
  have hAOr : A ∩ O = ⋃ p ∈ Finset.univ, φ p '' ring r 1 := by
    ext x
    simp only [Finset.mem_univ, iUnion_true, mem_inter_iff, mem_iUnion, A, O, mem_compl_iff]
    constructor
    · rintro ⟨h1, p, u, hu, rfl⟩
      exact ⟨p, u, ⟨not_le.1 fun h2 => h1 ⟨p, u, mem_closedBall_zero_iff.2 h2, rfl⟩,
        mem_ball_zero_iff.1 hu⟩, rfl⟩
    · rintro ⟨p, u, hu, rfl⟩
      refine ⟨fun ⟨q, v, hv, hvu⟩ => ?_, p, u, hsub hu, rfl⟩
      rw [(hφ.eq (closedBall_subset_ball hr1 hv) (hsub hu) hvu).2] at hv
      exact hu.1.not_ge (mem_closedBall_zero_iff.1 hv)
  have hdis {U : Set ℂ} (hU : U ⊆ ball 0 1) : Pairwise (Disjoint on fun p => φ p '' U) :=
    fun p q hpq => disjoint_left.2 fun _ ⟨z, hz, hz'⟩ ⟨w, hw, hw'⟩ =>
      hpq (hφ.eq (hU hz) (hU hw) (hz'.trans hw'.symm)).1
  have hhom (p : P) {U : Set ℂ} (hU : IsOpen U) (h : U ⊆ ball 0 1) : Nonempty (U ≃ₜ φ p '' U) :=
    ⟨(isOpenEmbedding_of_injOn hU ((hφ.mdifferentiableOn p).mono h)
      ((hφ.injOn p).mono h)).isEmbedding.toHomeomorph.trans (.setCongr (image_eq_range ..).symm)⟩
  obtain ⟨N₁, hN₁⟩ := exists_isHomologyFinite_of_compactSpace 𝓘(ℝ, ℂ) T
  obtain ⟨N₂, hN₂⟩ := exists_isHomologyFinite_of_compactSpace 𝓘(ℝ, ℂ) D
  obtain ⟨N₃, -, hN₃, -⟩ := exists_isHomologyFinite_of_parts (fun p => φ p '' ring r 1)
    (fun p => hφ.isOpen_image p (StableMappingClass.Moduli.isOpen_ring r 1) hsub) (hdis hsub)
    Finset.univ fun p _ => (isHomologyFinite_ring hr.le hr1).1.of_homeomorph
      (hhom p (StableMappingClass.Moduli.isOpen_ring r 1) hsub).some
  obtain ⟨-, -, -, hχ⟩ := exists_isHomologyFinite_of_parts (fun p => φ p '' ball 0 1)
    hball (hdis subset_rfl) Finset.univ fun p _ =>
      (isHomologyFinite_of_convex (convex_ball (0 : ℂ) 1)).of_homeomorph
        (hhom p isOpen_ball subset_rfl).some
  obtain ⟨hBf, h1⟩ := eulerCharacteristic_sub_eq (N := max N₁ (max N₂ N₃)) hA hO hAO hg hBo
    (eq_univ_of_forall fun y => (em (y ∈ B)).symm.imp_left fun hy => hrg
      (by_contra fun h2 => hy (hB.ge h2))) hI
    (hN₁.mono (by simp)) (hN₂.mono (by simp)) (hAOr ▸ hN₃.mono (by simp))
  have hcard : Nat.card P ≤ eulerCharacteristic ↥B := by
    have h2 (p : P) : eulerCharacteristic ↥(φ p '' ball (0 : ℂ) 1) = 1 := by
      have := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
      rw [← eulerCharacteristic_eq_of_homeomorph (hhom p isOpen_ball subset_rfl).some,
        BordismB.eulerCharacteristic_eq_one_of_contractibleSpace]
    have h3 : ⋃ p ∈ (Finset.univ : Finset P), φ p '' ball 0 1 = O := by simp [O]
    rw [h3, Finset.sum_congr rfl fun p _ => h2 p, Finset.sum_const, nsmul_one,
      Finset.card_univ, ← Nat.card_eq_fintype_card] at hχ
    have := h.le
    linarith
  -- the annulus in each part
  obtain ⟨hring, t₀, ht₀⟩ := StableMappingClass.Moduli.isPreconnected_ring_and_nonempty hr.le hr1
  have hmem (p : P) {z : ℂ} (hz : z ∈ ring r 1) : φ p z ∈ A ∩ O :=
    hAOr.ge (mem_iUnion₂.2 ⟨p, Finset.mem_univ p, z, hz, rfl⟩)
  have hRB (p : P) : ψ '' (φ p '' ring r 1) ⊆ B := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact (hgB (hmem p hz).1).2 (hmem p hz).2
  have hRc (p : P) : IsPreconnected (ψ '' (φ p '' ring r 1)) :=
    (hring.image _ ((hφ.mdifferentiableOn p).continuousOn.mono hsub)).image _
      (h.mdifferentiableOn.continuousOn.mono (image_subset_iff.2 fun z hz => (hmem p hz).1))
  let B' : Opens D := ⟨B, hBo⟩
  let f (p : P) : B' := ⟨ψ (φ p t₀), hRB p ⟨_, ⟨t₀, ht₀, rfl⟩, rfl⟩⟩
  have := ChartedSpace.locallyConnectedSpace ℂ B'
  have hC (y : B') : ¬IsClosed (Subtype.val '' connectedComponent y : Set D) := fun hy => by
    obtain ⟨x, hx, b, -, hb⟩ := h.exists_mem _
      ⟨hy, B'.isOpenEmbedding'.isOpenMap _ isOpen_connectedComponent⟩
        ⟨y, y, mem_connectedComponent, rfl⟩
    exact hx ((hgB (hOA hx)).1 (hb ▸ b.2))
  have hf (y : B') : ∃ p, f p ∈ connectedComponent y := by
    obtain ⟨x, hx, hx'⟩ := not_subset.1 fun h => hC y (isClosed_of_closure_subset h)
    have hxB : x ∉ B' := fun hxB => hx' ⟨⟨x, hxB⟩, by
      rw [← (isClosed_connectedComponent (x := y)).closure_eq, closure_subtype]
      exact hx, rfl⟩
    obtain ⟨_, hs, b, hb, rfl⟩ := mem_closure_iff.1 hx _ hg.isOpen_range
      (hrg (by_contra fun h2 => hxB (hB.ge h2)))
    obtain ⟨a, ha, hab⟩ := hI.le ⟨hs, b.2⟩
    obtain ⟨p, -, hp⟩ := mem_iUnion₂.1 (hAOr.le ⟨a.2, ha⟩)
    refine ⟨p, connectedComponent_eq hb ▸ (isPreconnected_preimage_opens (O := B') (hRB p)
      (hRc p)).subset_connectedComponent ?_ ?_⟩
    exacts [⟨a, hp, hab⟩, ⟨_, ⟨t₀, ht₀, rfl⟩, rfl⟩]
  obtain ⟨h2, h3⟩ := one_le_eulerCharacteristic_component (Y := B') hBf (fun y hy => hC y
    (hy.image continuous_subtype_val).isClosed) f hf hcard
  have hCf (p : P) : connectedComponentIn B (ψ (φ p t₀)) =
      Subtype.val '' connectedComponent (f p) := connectedComponentIn_eq_image (f p).2
  have e (p : P) : connectedComponent (f p) ≃ₜ ↥(connectedComponentIn B (ψ (φ p t₀))) :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans (.setCongr (hCf p).symm)
  refine ⟨hBo, fun p => connectedComponentIn B (ψ (φ p t₀)), fun p => ⟨hBo.connectedComponentIn,
    isConnected_connectedComponentIn_iff.2 (f p).2, connectedComponentIn_subset .., fun z hz =>
      (hRc p).subset_connectedComponentIn ⟨_, ⟨t₀, ht₀, rfl⟩, rfl⟩ (hRB p) ⟨_, ⟨z, hz, rfl⟩, rfl⟩,
    ⟨_, (h3 (f p)).1.of_homeomorph (e p)⟩, ?_, fun Z hZ hZB ⟨x, hxZ, hx⟩ => ?_⟩, fun p q hpq => ?_,
    ?_⟩
  · rw [← eulerCharacteristic_eq_of_homeomorph (e p)]
    exact (h3 (f p)).2
  · exact (hZ.subset_connectedComponentIn hxZ hZB).trans (connectedComponentIn_eq hx).ge
  · refine disjoint_left.2 fun y hy hy' => hpq (h2 p q ?_)
    have h4 := (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy').symm
    obtain ⟨b, hb, hb'⟩ := (hCf p).le (h4.ge (mem_connectedComponentIn (f q).2))
    exact (Subtype.ext hb' : b = f q) ▸ hb
  · refine (iUnion_subset fun p => connectedComponentIn_subset ..).antisymm fun y hy => ?_
    obtain ⟨p, hp⟩ := hf ⟨y, hy⟩
    exact mem_iUnion.2 ⟨p, (hCf p).ge ⟨⟨y, hy⟩, connectedComponent_eq hp ▸ mem_connectedComponent,
      rfl⟩⟩

end BareCurves
