/-
The supporting genus of a virtual link is the least genus of a surface in a representation.
-/
import Canon.Bridge.Proofs.Checks.VirtualGenus.Destabilised
import Canon.Bridge.Proofs.Checks.VirtualGenus.DiagramPoints
import Canon.Bridge.Proofs.Checks.VirtualGenus.Joined
import Canon.Bridge.Proofs.Checks.VirtualGenus.Regions
import Canon.Bridge.Proofs.Checks.VirtualGenus.ShadowEuler
import Canon.Bridge.Proofs.Surface.EulerChar
import Canon.Bridge.Proofs.Surface.StandardModel
import Canon.Lemmas.Checks.Virtual.DetourCircles
import Canon.Virtual.SupportingGenus

/-!
# The surfaces in the representations of a virtual link

A representation of a virtual link is a link in a thickened closed oriented surface whose diagram on
the surface has the Gauss diagram of a diagram of the virtual link, the virtual crossings being
deleted.  The genus of a diagram, defined by its band surface, is the least genus of a connected
surface in a representation with the Gauss diagram of this diagram, and the supporting genus is the
least one in all representations.

## Main results

* `Checks.isLeast_genus_realisation`: the genus of a diagram.
* `Checks.isLeast_genus_representation`: the supporting genus.
-/

noncomputable section

open Set Function Canon Virtual Equiv.Perm
open Published3 (gaussDiagramOf)
open Published3.Links.GaussDiagrams

namespace Checks

namespace VirtualGenus

/-- The surface of a cellular link has the total genus of every virtual diagram with the Gauss
diagram of the link. -/
theorem two_mul_card_sub_eulerChar {L : LinkInThickenedSurface} (hc : L.link.IsCellular)
    (Y : OrientedDiagram) {B : LinkGaussDiagram}
    (hB : (gaussDiagramOf Y.code Y.orientation).IsDeletion
      ({c | Y.isVirtual c = true} : Finset Y.code.Crossing) B)
    (hL : (linkGaussEquiv B).IsGaussDiagramOf L.link) :
    2 * (Nat.card (ConnectedComponents L.surface.carrier) : ℤ) - L.eulerChar = 2 * Y.genus := by
  obtain ⟨P, _, τ, A, h1, h2, h3⟩ := exists_presents_two_mul_genus Y
  obtain ⟨f, hf⟩ := (h1 B).2 hB
  obtain ⟨v, hv, hp, -⟩ := SurfaceLink.exists_isPlacing hL hf
  have hregions := (hp.card_regions hL.1 hc hv).2
  have hcomponents := hp.card_components hL.1 hc hv
  have hχ := L.hasEulerChar_eulerChar.unique (hasEulerChar_of_isCellular hL hc).2
  have harrows : Nat.card {q // A.mate q ≠ q} = 2 * (linkGaussEquiv B).numArrows := by
    have h := Nat.card_congr (Equiv.ofBijective
      (fun x => (⟨f x, hf.mate_apply_ne x⟩ : {q // A.mate q ≠ q}))
      ⟨fun x y h => hf.follows.injective (congrArg Subtype.val h), fun q => by
        obtain ⟨x, hx⟩ := hf.mem_range q.1 q.2
        exact ⟨x, Subtype.ext hx⟩⟩)
    rw [← h, Nat.card_prod]
    simp [mul_comm]
  rw [hχ, hcomponents, hregions]
  omega

/-- A closed surface of some genus has one component. -/
theorem card_connectedComponents {S : Type} [TopologicalSpace S] {g : ℕ}
    (h : Surface.IsOfType S g 0 0) : Nat.card (ConnectedComponents S) = 1 := by
  have := h.connectedSpace
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩

/-- The Gauss diagram of a virtual diagram that is not empty has a circle. -/
theorem numCircles_pos {Y : OrientedDiagram} (h : 0 < Y.code.numComponentsB)
    {B : LinkGaussDiagram} {s : Finset Y.code.Crossing}
    (hB : (gaussDiagramOf Y.code Y.orientation).IsDeletion s B) : 0 < B.numCircles := by
  obtain ⟨-, -, -, -, hn⟩ := hB
  rw [hn, LinkGaussDiagram.numCircles]
  rcases isEmpty_or_nonempty Y.code.Crossing with hc | ⟨⟨c⟩⟩
  · have h0 : Diagram.numCycles (Y.code.oppPerm * Y.code.edgePerm) = 0 := by
      rw [Diagram.numCycles_eq_natCard]
      exact Nat.card_eq_zero.2 (.inl inferInstance)
    rw [Diagram.PD.numComponentsB, h0] at h
    rw [Nat.zero_div, zero_add] at h
    exact Nat.add_pos_right _ h
  · have : Nonempty (Quotient (SameCycle.setoid (gaussDiagramOf Y.code Y.orientation).next)) :=
      ⟨Quotient.mk _ (c, true)⟩
    exact Nat.add_pos_left Nat.card_pos _

end VirtualGenus

/-- **The genus of a diagram is the least genus of a surface that carries it.**  Let `Y` be an
oriented virtual link diagram that is not empty.  It is carried by a closed oriented surface `P.S`
when a link `P` in the thickened surface has a diagram on it with the Gauss diagram of `Y`, the
virtual crossings of `Y` being deleted.  The genus of `Y` is the least genus of a connected surface
that carries it. -/
theorem isLeast_genus_realisation {Y : OrientedDiagram} (hY : 0 < Y.code.numComponentsB) :
    IsLeast {g : ℕ | ∃ (P : Virtual.SurfaceLink) (G : GaussDiagramB P.n),
      Surface.IsOfType P.S g 0 0 ∧ P.HasGaussDiagram G ∧
        (gaussDiagramOf Y.code Y.orientation).IsDeletion
          ({c | Y.isVirtual c = true} : Finset Y.code.Crossing) G.toLinkGauss}
      Y.genus := by
  have hlower : ∀ (P : Virtual.SurfaceLink) (G : GaussDiagramB P.n) (g : ℕ),
      Surface.IsOfType P.S g 0 0 → P.HasGaussDiagram G →
        (gaussDiagramOf Y.code Y.orientation).IsDeletion
          ({c | Y.isVirtual c = true} : Finset Y.code.Crossing) G.toLinkGauss → Y.genus ≤ g := by
    intro P G g hg hG hB
    obtain ⟨L, hL⟩ := P.exists_isModelledBy
    obtain ⟨L₀, hc, -, hL₀, hle⟩ := VirtualGenus.exists_isCellular_le L
    have h := VirtualGenus.two_mul_card_sub_eulerChar hc Y hB (hL₀ _ (hL.isGaussDiagramOf hG))
    obtain ⟨e, -⟩ := hL
    have hg' : Surface.IsOfType L.surface.carrier g 0 0 := hg.of_homeomorph e.toHomeomorph
    have hχ := L.hasEulerChar_eulerChar.unique hg'.hasEulerChar
    have hcard := VirtualGenus.card_connectedComponents hg'
    omega
  refine ⟨?_, fun g ⟨P, G, h⟩ => hlower P G g h.1 h.2.1 h.2.2⟩
  -- a cellular link with the Gauss diagram of `Y`
  obtain ⟨Q, _, τ, A, h1, -⟩ := VirtualGenus.exists_presents_two_mul_genus Y
  obtain ⟨H, f, hf⟩ := PairedPoints.exists_realises τ A
  obtain ⟨B, rfl⟩ := linkGaussEquiv.surjective H
  have hB := (h1 B).1 ⟨f, hf⟩
  obtain ⟨L, hL⟩ := (linkGaussEquiv B).exists_linkInThickenedSurface
  obtain ⟨L₀, hc, -, hL₀, -⟩ := VirtualGenus.exists_isCellular_le L
  have h := VirtualGenus.two_mul_card_sub_eulerChar hc Y hB (hL₀ _ hL)
  -- its surface made connected
  have : Nonempty L₀.surface.carrier := by
    obtain ⟨-, v, hv, -⟩ := GaussDiagram.isGaussDiagramOf_iff_followsParameters.1 (hL₀ _ hL)
    have hn := VirtualGenus.numCircles_pos hY hB
    rw [← numCircles_linkGaussEquiv, hv.numCircles_eq] at hn
    exact ⟨L₀.link.shadow ⟨0, hn⟩ 0⟩
  obtain ⟨L₁, _, -, hL₁, hle⟩ := VirtualGenus.exists_connectedSpace_le L₀
  obtain ⟨g, e, -⟩ := StandardSurface.exists_diffeomorph_standardSurface L₁.surface
  obtain ⟨k⟩ := Surface.nonempty_homeomorph_closedModel_standard g
  have hg₁ : Surface.IsOfType L₁.surface.carrier g 0 0 :=
    Surface.isOfType_of_homeomorph_standard (e.toHomeomorph.trans k)
  obtain ⟨G, hG, hiso⟩ := (Published3.Links.SurfaceLink.isGaussDiagramOf_iff L₁.link
    L₁.meets_component _).1 (hL₁ _ (hL₀ _ hL))
  have hG' := (h1 G.toLinkGauss).1 (hf.of_isIso hiso)
  have hχ := L₁.hasEulerChar_eulerChar.unique hg₁.hasEulerChar
  have hg' := hlower (Published3.Links.SurfaceLink.official L₁.link L₁.meets_component) G g hg₁
    hG hG'
  obtain rfl : g = Y.genus := by omega
  exact ⟨Published3.Links.SurfaceLink.official L₁.link L₁.meets_component, G, hg₁, hG, hG'⟩

/-- **The supporting genus is the least genus of a surface in a representation.**  Let `X` be an
oriented virtual link diagram that is not empty.  A representation of its virtual link is a link
`P` in a thickened closed oriented surface `P.S` whose diagram on the surface has the Gauss diagram
of a diagram `Y` of the virtual link, the virtual crossings of `Y` being deleted.  The supporting
genus of `X` is the least genus of a connected surface in a representation. -/
theorem isLeast_genus_representation {X : OrientedDiagram} (hX : 0 < X.code.numComponentsB) :
    IsLeast {g : ℕ | ∃ (P : Virtual.SurfaceLink) (G : GaussDiagramB P.n) (Y : OrientedDiagram),
      Surface.IsOfType P.S g 0 0 ∧ P.HasGaussDiagram G ∧ X.Equivalent Y ∧
        (gaussDiagramOf Y.code Y.orientation).IsDeletion
          ({c | Y.isVirtual c = true} : Finset Y.code.Crossing) G.toLinkGauss}
      X.supportingGenus := by
  have hpos : ∀ {Y : OrientedDiagram}, X.Equivalent Y → 0 < Y.code.numComponentsB := fun hY =>
    VirtualDetour.numComponents_eq hY ▸ hX
  obtain ⟨Y, hY, hg⟩ : ∃ Y, X.Equivalent Y ∧ Y.genus = X.supportingGenus :=
    Nat.sInf_mem (s := {g | ∃ Y, X.Equivalent Y ∧ Y.genus = g}) ⟨_, X, .refl _, rfl⟩
  obtain ⟨P, G, h1, h2, h3⟩ := (isLeast_genus_realisation (hpos hY)).1
  refine ⟨⟨P, G, Y, hg ▸ h1, h2, hY, h3⟩, fun g ⟨P, G, Y, h1, h2, h3, h4⟩ => ?_⟩
  exact le_trans (Nat.sInf_le ⟨Y, h3, rfl⟩)
    ((isLeast_genus_realisation (hpos h3)).2 ⟨P, G, h1, h2, h4⟩)

end Checks

end
