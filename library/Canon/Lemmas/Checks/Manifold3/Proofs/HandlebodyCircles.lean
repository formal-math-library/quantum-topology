/-
A smooth handlebody is its boundary surface with two-handles and a three-handle.
-/
import Canon.Bridge.Proofs.Heegaard.NodeHandlebodies
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.HandlebodyCut
import Canon.Lemmas.Checks.Heegaard.Proofs.AttachingCircles
import Canon.Lemmas.Manifold3.SmoothHeegaard

/-!
# Handlebodies and their attaching circles

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 2.1, build a handlebody of genus `g` from its boundary: two-handles go along `g` disjoint
embedded circles with linearly independent classes in the first homology, and a three-handle fills
the rest.  Seen from inside, `g` disjoint discs span the circles and cut the body into a ball.
For a set with smooth boundary of genus `g` this says the same as `Manifold3.IsSmoothHandlebody`,
and the circles determine the body.

## Main results

* `Checks.HandlebodyCircles.exists_attachingCircles`: every smooth handlebody has such circles.
* `Checks.HandlebodyCircles.isSmoothHandlebody_iff`: and the sets that have them are handlebodies.
* `Checks.HandlebodyCircles.exists_homeomorph`: the circles determine the handlebody.
-/

noncomputable section

open Set Metric Function Topology BorderedFloer.Gluing
open scoped Manifold ContDiff

namespace Checks.HandlebodyCircles

open Manifold3

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {g : ℕ} {H : Set M}

/-- The circles `c` of the boundary of `H` are attaching circles: they are embedded and disjoint,
their classes in the first integral homology of the boundary are linearly independent, and `H` is
the boundary with two-handles along them and a three-handle, that is a ball in whose boundary
discs are identified in pairs, with the circles as their rims. -/
structure AreAttachingCircles (H : Set M) (c : Fin g → C(Circle, frontier H)) : Prop where
  /-- The circles are embedded. -/
  isEmbedding : ∀ i, IsEmbedding (c i)
  /-- They are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (range (c i)) (range (c j))
  /-- Their classes are independent. -/
  linearIndependent : LinearIndependent ℤ fun i => loopClass ℤ (c i)
  /-- The body cut along discs that span them is a ball. -/
  exists_isBallCut : ∃ G d, IsBallCut H (frontier H) (fun i => Subtype.val '' range (c i)) G d

omit [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] in
/-- The part of a surface off circles of it, in the topology of the surface. -/
theorem image_compl_circles {F : Set M} (c : Fin g → C(Circle, F)) :
    Subtype.val '' (⋃ i, range (c i))ᶜ = F \ ⋃ i, Subtype.val '' range (c i) := by
  rw [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe, image_iUnion]

/-- A map of the standard handlebody onto a smooth one, boundary onto boundary. -/
theorem exists_model_map (h : IsSmoothHandlebody g H) : ∃ φ : ℂ × ℝ → M,
    ContinuousOn φ (handlebody g) ∧ InjOn φ (handlebody g) ∧ φ '' handlebody g = H ∧
      φ '' frontier (handlebody g) = frontier H := by
  classical
  obtain ⟨e, he⟩ := h.exists_homeomorph_handlebody
  have hcl : IsClosed H := h.isCompact.isClosed
  obtain ⟨x₀, hx₀⟩ := h.isPathConnected.nonempty
  let φ : ℂ × ℝ → M := fun p => if hp : p ∈ handlebody g then e.symm ⟨p, hp⟩ else x₀
  have hφ : ∀ p (hp : p ∈ handlebody g), φ p = e.symm ⟨p, hp⟩ := fun p hp => dif_pos hp
  have hsub : frontier (handlebody g) ⊆ handlebody g :=
    (isCompact_handlebody g).isClosed.frontier_subset
  refine ⟨φ, ?_, fun p hp q hq hpq => ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.symm.continuous).congr fun p => (hφ p p.2).symm
  · rw [hφ p hp, hφ q hq] at hpq
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext hpq))
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hφ p hp ▸ (e.symm ⟨p, hp⟩).2
    · exact fun hx => ⟨e ⟨x, hx⟩, (e ⟨x, hx⟩).2, by rw [hφ _ (e ⟨x, hx⟩).2]; simp⟩
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [hφ p (hsub hp), he, e.apply_symm_apply]
      exact hp
    · intro hx
      have hxH : x ∈ H := hcl.frontier_subset hx
      exact ⟨e ⟨x, hxH⟩, (he ⟨x, hxH⟩).1 hx, by rw [hφ _ (e ⟨x, hxH⟩).2]; simp⟩

/-- The boundary of a smooth handlebody is a closed surface of genus `g`. -/
theorem isOfType_frontier (h : IsSmoothHandlebody g H) : Surface.IsOfType (frontier H) g 0 0 := by
  obtain ⟨φ, hφ, hinj, -, hfr⟩ := exists_model_map h
  have hsub : frontier (handlebody g) ⊆ handlebody g :=
    (isCompact_handlebody g).isClosed.frontier_subset
  have : CompactSpace (frontier (handlebody g)) :=
    isCompact_iff_compactSpace.1
      ((isCompact_handlebody g).of_isClosed_subset isClosed_frontier hsub)
  have hb : BijOn φ (frontier (handlebody g)) (frontier H) :=
    ⟨fun p hp => hfr ▸ mem_image_of_mem φ hp, hinj.mono hsub, hfr.ge⟩
  exact (isOfType_frontier_handlebody g).of_homeomorph (Continuous.homeoOfEquivCompactToT2
    (f := hb.equiv) (((hφ.mono hsub).comp_continuous continuous_subtype_val fun p => p.2).subtype_mk
      fun p => hb.mapsTo p.2))

/-- **Every smooth handlebody has attaching circles.** -/
theorem exists_attachingCircles (h : IsSmoothHandlebody g H) :
    ∃ c : Fin g → C(Circle, frontier H), AreAttachingCircles H c := by
  obtain ⟨φ, hφ, hinj, himage, hfr⟩ := exists_model_map h
  obtain ⟨c₀, ⟨P⟩, hs₀, hd₀, hk₀⟩ := exists_standardCut g
  have hsub : frontier (handlebody g) ⊆ handlebody g :=
    (isCompact_handlebody g).isClosed.frontier_subset
  have hs : ∀ i, Surface.IsSimpleClosedCurve (Subtype.val ⁻¹' (φ '' c₀ i) : Set (frontier H)) :=
    fun i => isSimpleClosedCurve_image hφ hinj hsub (P.curve_subset i) hfr (hs₀ i)
  choose γ hγ hγr using hs
  have hcut : ∃ G d, IsBallCut (φ '' handlebody g) (φ '' frontier (handlebody g))
      (fun i => φ '' c₀ i) G d := ⟨_, _, isBallCut_of_cuttingMap (P.transport hφ hinj)⟩
  rw [himage, hfr] at hcut
  obtain ⟨G, d, hcut⟩ := hcut
  have hr : ∀ i, Subtype.val '' range (γ i) = φ '' c₀ i := fun i => by
    rw [hγr, Subtype.image_preimage_coe, inter_eq_right]
    exact hcut.curve_subset i
  have hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)) := fun i j hij => by
    show Disjoint (range (γ i)) (range (γ j))
    rw [hγr, hγr]
    exact (disjoint_image_of_injOn hinj ((P.curve_subset i).trans hsub)
      ((P.curve_subset j).trans hsub) (hd₀ hij)).preimage _
  let c : Fin g → C(Circle, frontier H) := fun i => ⟨γ i, (hγ i).continuous⟩
  refine ⟨c, hγ, hd, ?_, ?_⟩
  · refine (Heegaard.isConnected_compl_iff_linearIndependent (isOfType_frontier h)
      (c := c) hγ hd).1 ?_
    have hk := isConnected_compl_preimage (isConnected_image_sdiff hφ hinj hsub
      (fun i => P.curve_subset i) hfr hk₀)
    rwa [show (⋃ i, range (c i)) = ⋃ i, (Subtype.val ⁻¹' (φ '' c₀ i) : Set (frontier H)) from
      iUnion_congr hγr]
  · exact ⟨_, _, (funext hr : (fun i => Subtype.val '' range (c i)) = _) ▸ hcut⟩

namespace AreAttachingCircles

variable {c : Fin g → C(Circle, frontier H)}

omit [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] in
/-- The surface is connected off the attaching circles. -/
theorem isConnected (h : AreAttachingCircles H c) (hS : Surface.IsOfType (frontier H) g 0 0) :
    IsConnected (frontier H \ ⋃ i, Subtype.val '' range (c i)) := by
  rw [← image_compl_circles]
  exact ((Heegaard.isConnected_compl_iff_linearIndependent hS h.isEmbedding h.disjoint).2
    h.linearIndependent).image _ continuous_subtype_val.continuousOn

omit [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] in
/-- They are simple closed curves of the surface. -/
theorem isSimpleClosedCurve (h : AreAttachingCircles H c) (i : Fin g) :
    Surface.IsSimpleClosedCurve
      (Subtype.val ⁻¹' (Subtype.val '' range (c i)) : Set (frontier H)) := by
  rw [preimage_image_eq _ Subtype.val_injective]
  exact ⟨c i, h.isEmbedding i, rfl⟩

omit [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] in
/-- They are disjoint in the manifold. -/
theorem disjoint_image (h : AreAttachingCircles H c) :
    Pairwise fun i j => Disjoint (Subtype.val '' range (c i)) (Subtype.val '' range (c j)) :=
  fun _ _ hij => disjoint_image_of_injective Subtype.val_injective (h.disjoint hij)

omit [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] in
/-- The body with attaching circles has a cutting map along them. -/
theorem nonempty_cuttingMap (h : AreAttachingCircles H c)
    (hS : Surface.IsOfType (frontier H) g 0 0) :
    Nonempty (Canon.CuttingMap H (frontier H) fun i => Subtype.val '' range (c i)) := by
  obtain ⟨G, d, hcut⟩ := h.exists_isBallCut
  obtain ⟨c', ⟨P'⟩, hs', hd', hk'⟩ := exists_standardCut g
  have : Nonempty M := ⟨(h.isConnected hS).nonempty.choose⟩
  obtain ⟨f, hf, hbij, himage⟩ := exists_bijOn_curves (isOfType_frontier_handlebody g) hS
    P'.curve_subset hcut.curve_subset hs' h.isSimpleClosedCurve hd' h.disjoint_image hk'
    (h.isConnected hS)
  exact hcut.nonempty_cuttingMap P' isClosed_frontier hf hbij himage

end AreAttachingCircles

/-- **Handlebodies are the bodies with attaching circles.**  A closed set whose boundary is a
smooth closed surface of genus `g` is a smooth handlebody of genus `g` exactly when its boundary
has `g` attaching circles. -/
theorem isSmoothHandlebody_iff {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S] {u : S × ℝ → M} (hu : Bridge.IsSideBicollar H u)
    (hS : Surface.IsOfType S g 0 0) :
    IsSmoothHandlebody g H ↔ ∃ c : Fin g → C(Circle, frontier H), AreAttachingCircles H c := by
  refine ⟨exists_attachingCircles, fun ⟨c, h⟩ => ?_⟩
  have hb : Bijective fun p : S => (⟨u (p, 0), hu.frontier_eq.ge ⟨p, rfl⟩⟩ : frontier H) :=
    ⟨fun p q e => congrArg Prod.fst (hu.injective (congrArg Subtype.val e)), fun ⟨x, hx⟩ => by
      obtain ⟨p, hp⟩ := hu.frontier_eq.le hx
      exact ⟨p, Subtype.ext hp⟩⟩
  have hF : Surface.IsOfType (frontier H) g 0 0 :=
    hS.of_homeomorph (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb)
      ((hu.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _))
  obtain ⟨G, d, hcut⟩ := h.exists_isBallCut
  obtain ⟨Φ, hΦ⟩ := hcut.exists_homeomorph_handlebody (Equiv.refl _) isClosed_frontier hF
    h.isSimpleClosedCurve h.disjoint_image (h.isConnected hF)
  exact Bridge.isSmoothHandlebody_of_isSideBicollar hu Φ hΦ

/-- **The attaching circles determine the handlebody**: a homeomorphism of the boundaries of two
handlebodies that carries attaching circles to attaching circles extends to the handlebodies. -/
theorem exists_homeomorph {M' : Type} [TopologicalSpace M'] [T2Space M'] [ChartedSpace E3 M']
    [IsManifold (𝓡 3) ∞ M'] {H' : Set M'} (hH : IsSmoothHandlebody g H)
    (hH' : IsSmoothHandlebody g H') {c : Fin g → C(Circle, frontier H)}
    {c' : Fin g → C(Circle, frontier H')} (h : AreAttachingCircles H c)
    (h' : AreAttachingCircles H' c') (φ : frontier H ≃ₜ frontier H')
    (hφ : ∀ i, φ '' range (c i) = range (c' i)) :
    ∃ Φ : H ≃ₜ H', ∀ (x : H) (hx : (x : M) ∈ frontier H), (Φ x : M') = φ ⟨x, hx⟩ := by
  classical
  obtain ⟨P⟩ := h.nonempty_cuttingMap (isOfType_frontier hH)
  obtain ⟨P'⟩ := h'.nonempty_cuttingMap (isOfType_frontier hH')
  obtain ⟨x₀, -⟩ := hH'.isPathConnected.nonempty
  let f : M → M' := fun x => if hx : x ∈ frontier H then φ ⟨x, hx⟩ else x₀
  have hf : ∀ x (hx : x ∈ frontier H), f x = φ ⟨x, hx⟩ := fun x hx => dif_pos hx
  have hfc : ContinuousOn f (frontier H) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp φ.continuous).congr fun x => (hf x x.2).symm
  have hfb : BijOn f (frontier H) (frontier H') := by
    refine ⟨fun x hx => hf x hx ▸ (φ _).2, fun x hx y hy e => ?_, fun y hy => ?_⟩
    · rw [hf x hx, hf y hy] at e
      exact congrArg Subtype.val (φ.injective (Subtype.ext e))
    · exact ⟨φ.symm ⟨y, hy⟩, (φ.symm ⟨y, hy⟩).2, by rw [hf _ (φ.symm ⟨y, hy⟩).2]; simp⟩
  have himage : ∀ i, f '' (Subtype.val '' range (c i)) = Subtype.val '' range (c' i) := fun i => by
    rw [← hφ i, image_image, image_image]
    exact image_congr fun x _ => hf x x.2
  obtain ⟨Ψ, hΨc, hΨb, hΨf⟩ := P'.exists_extend P isClosed_frontier isClosed_frontier hfc hfb himage
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := hΨb.equiv)
    ((hΨc.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _),
    fun x hx => (hΨf hx).trans (hf x hx)⟩

end Checks.HandlebodyCircles
