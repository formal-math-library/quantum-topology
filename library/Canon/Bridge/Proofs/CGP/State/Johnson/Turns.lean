import Canon.Bridge.Proofs.CGP.State.Johnson.TurnAxis
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Pullback
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.TwistedReading

/-!
# Composites of turns

The twists of finitely many copies of space, each round a turn axis of a graph, compose to a map
that multiplies values with loops away from the copies by the product of the powers of the scalars.
Transferred through the map of a surgery, they turn a triple read in space into one read from the
turned graph.

## Main definitions

* `Canon.composeMaps`

## Main results

* `Canon.SpaceRibbonGraph.valueWithLoops_turns`
* `Canon.ColouredTriple.IsReadBy.exists_turned`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The composite of finitely many maps of a type to itself, the first applied first. -/
def composeMaps {X : Type*} : ∀ {N : ℕ}, (Fin N → X → X) → X → X
  | 0, _ => id
  | _ + 1, g => composeMaps (g ∘ Fin.succ) ∘ g 0

lemma composeMaps_succ {X : Type*} {N : ℕ} (g : Fin (N + 1) → X → X) :
    composeMaps g = composeMaps (g ∘ Fin.succ) ∘ g 0 := rfl

/-- A point that all the maps fix is fixed by the composite. -/
lemma composeMaps_eq_self {X : Type*} :
    ∀ {N : ℕ} {g : Fin N → X → X} {x : X}, (∀ i, g i x = x) → composeMaps g x = x
  | 0, _, _, _ => rfl
  | _ + 1, g, x, h => by
    rw [composeMaps_succ, comp_apply, h 0]
    exact composeMaps_eq_self fun i ↦ h i.succ

/-- Maps intertwined on a set that they keep have intertwined composites. -/
lemma composeMaps_semiconj {X Y : Type*} {ψ : X → Y} {U : Set X} :
    ∀ {N : ℕ} {g : Fin N → X → X} {h : Fin N → Y → Y}, (∀ i, MapsTo (g i) U U) →
      (∀ i, ∀ x ∈ U, h i (ψ x) = ψ (g i x)) →
      ∀ x ∈ U, composeMaps g x ∈ U ∧ composeMaps h (ψ x) = ψ (composeMaps g x)
  | 0, _, _, _, _, _, hx => ⟨hx, rfl⟩
  | _ + 1, g, h, hU, he, x, hx => by
    obtain ⟨h₁, h₂⟩ := composeMaps_semiconj (fun i ↦ hU i.succ)
      (fun i ↦ he i.succ) (g 0 x) (hU 0 hx)
    exact ⟨h₁, (congrArg (composeMaps (h ∘ Fin.succ)) (he 0 x hx)).trans h₂⟩

namespace SpaceRibbonGraph

variable {r : ℕ} [r.AtLeastTwo]

/-- The composite of turns fixes the graph and is a local diffeomorphism near it. -/
theorem exists_isOpen_turns : ∀ {N : ℕ} {T : SpaceRibbonGraph r} {φ : Fin N → E3 → E3}
    {c : Fin N → ℂ} (k : Fin N → ℤ), (∀ i, T.IsTurnAxis (φ i) (c i)) →
    ∃ V : Set E3, IsOpen V ∧ T.1.image ⊆ V ∧ ∀ x ∈ V,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (composeMaps fun i ↦ cylinderTwist (φ i) (k i)) x
  | 0, _, _, _, _, _ => ⟨univ, isOpen_univ, subset_univ _, fun x _ ↦
      (Diffeomorph.refl (𝓡 3) E3 ∞).isLocalDiffeomorph x⟩
  | _ + 1, T, φ, c, k, h => by
    obtain ⟨V, hV, hTV, hl⟩ := exists_isOpen_turns (fun i ↦ k i.succ) fun i ↦ h i.succ
    have hW := isOpen_compl_image_twistWall (h 0).isLocalDiffeomorphAt
    have hl₀ : ∀ x ∈ (φ 0 '' twistWall)ᶜ,
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (cylinderTwist (φ 0) (k 0)) x := fun x hx ↦
      isLocalDiffeomorphAt_cylinderTwist (h 0).isLocalDiffeomorphAt (h 0).injective _ hx
    refine ⟨(φ 0 '' twistWall)ᶜ ∩ cylinderTwist (φ 0) (k 0) ⁻¹' V,
      ContinuousOn.isOpen_inter_preimage
        (fun x hx ↦ (hl₀ x hx).contMDiffAt.continuousAt.continuousWithinAt) hW hV,
      fun x hx ↦ ⟨disjoint_left.1 (h 0).disjoint_image_twistWall hx, ?_⟩,
      fun x hx ↦ (hl₀ x hx.1).comp (K := 𝓡 3) (P := E3) (hl _ hx.2)⟩
    rw [mem_preimage, (h 0).cylinderTwist_of_mem_image _ hx]
    exact hTV hx

/-- The composite of turns round axes of a graph fixes its points. -/
theorem turns_of_mem_image {N : ℕ} {T : SpaceRibbonGraph r} {φ : Fin N → E3 → E3} {c : Fin N → ℂ}
    (k : Fin N → ℤ) (h : ∀ i, T.IsTurnAxis (φ i) (c i)) {x : E3} (hx : x ∈ T.1.image) :
    composeMaps (fun i ↦ cylinderTwist (φ i) (k i)) x = x :=
  composeMaps_eq_self fun i ↦ (h i).cylinderTwist_of_mem_image _ hx

/-- **Turns multiply values by the product of the powers of their scalars.** -/
theorem valueWithLoops_turns : ∀ {N : ℕ} {T T' : SpaceRibbonGraph r} {φ : Fin N → E3 → E3}
    {c : Fin N → ℂ} (k : Fin N → ℤ), (∀ i, T.IsTurnAxis (φ i) (c i)) →
    EmbeddedRibbonGraph.IsCarriedBy (composeMaps fun i ↦ cylinderTwist (φ i) (k i)) T.1 T'.1 →
    ∀ (L : FramedLink (𝓡 3) E3), (∀ i, Disjoint L.image (range (φ i))) →
      ∀ Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ,
        T'.valueWithLoops L Ω = (∏ i, c i ^ k i) * T.valueWithLoops L Ω
  | 0, T, T', _, _, _, _, hc, L, _, Ω => by
    have hiso := EmbeddedRibbonGraph.IsCarriedBy.isIsotopic (T := T) (T' := T') hc
    have him : T.1.image = T'.1.image := (image_id _).symm.trans hc.image_eq
    rw [Fin.prod_univ_zero, one_mul]
    by_cases hd : Disjoint L.image T.1.image
    · rw [valueWithLoops, valueWithLoops, dif_pos hd, dif_pos (him ▸ hd)]
      refine Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
      refine (value_eq_of_isIsotopic (EmbeddedRibbonGraph.IsCarriedBy.isIsotopic ?_)).symm
      exact EmbeddedRibbonGraph.IsCarriedBy.union
        (EmbeddedRibbonGraph.IsCarriedBy.of_tangentMap_eq (T := (L.toRibbonGraph k).1)
          (T' := (L.toRibbonGraph k).1) (f := _root_.id) (Equiv.refl _) (Equiv.refl _)
          (Equiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun _ _ ↦ congrFun tangentMap_id _) (fun _ _ _ ↦ congrFun tangentMap_id _)
          fun _ _ _ ↦ rfl)
        hc (by rwa [FramedLink.image_toRibbonGraph])
        (by rwa [FramedLink.image_toRibbonGraph, ← him])
    · rw [valueWithLoops, valueWithLoops, dif_neg hd, dif_neg (him ▸ hd)]
  | _ + 1, T, T', φ, c, k, h, hc, L, hL, Ω => by
    have h₀ := h 0
    obtain ⟨G, hn, hG⟩ := exists_isCarriedBy_cylinderTwist h₀.isLocalDiffeomorphAt h₀.injective
      T.1 h₀.disjoint_image_twistWall (k 0)
    let T₁ : SpaceRibbonGraph r := ⟨G, hn.trans T.2⟩
    have hfix : ∀ x ∈ T.1.image, cylinderTwist (φ 0) (k 0) x = x := fun x hx ↦
      h₀.cylinderTwist_of_mem_image _ hx
    have him : G.image = T.1.image :=
      hG.image_eq.symm.trans ((image_congr hfix).trans (image_id' _))
    have hW := isOpen_compl_image_twistWall (φ := φ 0) h₀.isLocalDiffeomorphAt
    have hl : ∀ l, ∀ x ∈ T.1.image,
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (cylinderTwist (φ 0) l) x := fun l x hx ↦
      isLocalDiffeomorphAt_cylinderTwist h₀.isLocalDiffeomorphAt h₀.injective l
        (disjoint_left.1 h₀.disjoint_image_twistWall hx)
    have hback : EmbeddedRibbonGraph.IsCarriedBy (cylinderTwist (φ 0) (-k 0)) G T.1 :=
      hG.symm_of_leftInverse hW
        (fun x hx ↦ disjoint_left.1 h₀.disjoint_image_twistWall (him.subset hx))
        (fun x hx ↦ (isLocalDiffeomorphAt_cylinderTwist h₀.isLocalDiffeomorphAt h₀.injective _
          hx).contMDiffAt.contMDiffWithinAt)
        (fun x hx ↦ (bijective_differential (hl _ x (him.subset hx)) (by simp)).injective)
        fun x hx ↦ ⟨(hl _ x hx).mdifferentiableAt (by simp),
          .of_forall (leftInverse_cylinderTwist h₀.injective _)⟩
    obtain ⟨V, hV, hTV, hlV⟩ := exists_isOpen_turns k h
    have hrest : EmbeddedRibbonGraph.IsCarriedBy
        (composeMaps fun i ↦ cylinderTwist (φ i.succ) (k i.succ)) G T'.1 :=
      (hback.trans_of_contMDiffOn (fun x hx ↦ (hl _ x (him.subset hx)).mdifferentiableAt (by simp))
        hV hTV (fun x hx ↦ (hlV x hx).contMDiffAt.contMDiffWithinAt)
        (fun x hx ↦ (bijective_differential (hlV x (hTV hx)) (by simp)).injective) hc).congr
        fun x _ ↦ .of_eq (funext fun y ↦ by
          have e := leftInverse_cylinderTwist h₀.injective (-k 0) y
          rw [neg_neg] at e
          simp only [composeMaps_succ, comp_apply, e]
          rfl)
    rw [valueWithLoops_turns (T := T₁) (fun i ↦ k i.succ)
        (fun i ↦ (h i.succ).of_isCarriedBy hG hfix) hrest L (fun i ↦ hL i.succ) Ω,
      h₀.valueWithLoops_cylinderTwist (T' := T₁) (k 0) hG L (hL 0) Ω, Fin.prod_univ_succ]
    ring

end SpaceRibbonGraph

namespace ColouredTriple

variable {r : ℕ} [r.AtLeastTwo]

/-- **Turned readings.** The graph of a triple turned round copies of space that come from turn
axes in space off the link is read through the same surgery from a graph at the same points whose
values with the link are those of the first times the powers of the scalars. -/
theorem IsReadBy.exists_turned {X : ColouredTriple r} {L : SpatialFramedLink}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X.manifold.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier} {T : SpaceRibbonGraph r}
    {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) (hR : X.IsReadBy L ψ T g)
    {N : ℕ} {φ : Fin N → E3 → E3} {c : Fin N → ℂ} (k : Fin N → ℤ)
    (hφ : ∀ i, T.IsTurnAxis (φ i) (c i))
    (hL : ∀ i, Disjoint L.toLink.image (range (φ i)))
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) X.manifold.carrier} (hG : G.numEnds = 0) (him : G.image = X.graph.image)
    {V : Set X.manifold.carrier} (hV : IsOpen V) (hXV : X.graph.image ⊆ V)
    (hl : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (composeMaps fun i ↦ cylinderTwist (ψ ∘ toSphereThree ∘ φ i) (k i)) x)
    (hc : EmbeddedRibbonGraph.IsCarriedBy
      (composeMaps fun i ↦ cylinderTwist (ψ ∘ toSphereThree ∘ φ i) (k i)) X.graph G)
    (ω' : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ (T₂ : SpaceRibbonGraph r) (g₂ : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      T₂.1.image = T.1.image ∧
      (⟨X.manifold, G, hG, ω'⟩ : ColouredTriple r).IsReadBy L ψ T₂ g₂ ∧
      ∀ Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ,
        T₂.valueWithLoops L.toFramedLink Ω =
          (∏ i, c i ^ k i) * T.valueWithLoops L.toFramedLink Ω := by
  set U : Set E3 := L.toLink.imageᶜ
  set Ψ : E3 → X.manifold.carrier := ψ ∘ toSphereThree
  have hUo : IsOpen U := L.toLink.isCompact_image.isClosed.isOpen_compl
  have hinj : InjOn Ψ U := hg.injOn_comp_toSphereThree
  have hΨ : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ x :=
    fun x hx ↦ hg.isLocalDiffeomorphAt_comp_toSphereThree hx
  have hTU : T.1.image ⊆ U := fun x hx ↦ disjoint_right.1 hR.disjoint hx
  have hφU : ∀ i, range (φ i) ⊆ U := fun i x hx ↦ disjoint_right.1 (hL i) hx
  set s : E3 → E3 := composeMaps fun i ↦ cylinderTwist (φ i) (k i)
  set t := composeMaps fun i ↦ cylinderTwist (Ψ ∘ φ i) (k i)
  have hconj : ∀ x ∈ U, s x ∈ U ∧ t (Ψ x) = Ψ (s x) := composeMaps_semiconj
    (fun i x hx ↦ cylinderTwist_mem (hφ i).injective (hφU i) _ hx)
    fun i x hx ↦ cylinderTwist_comp hinj (hφ i).injective (hφU i) _ hx
  have hXU : X.graph.image ⊆ Ψ '' U := hR.carried.image_eq.symm.trans_subset (image_mono hTU)
  obtain ⟨G₂, hn₂, hG₂U, hG₂⟩ := EmbeddedRibbonGraph.exists_isCarriedBy_of_injOn hUo hinj hΨ G
    (him.trans_subset hXU)
  obtain ⟨W, hW, hTW, hlW⟩ := SpaceRibbonGraph.exists_isOpen_turns k hφ
  have hcT : EmbeddedRibbonGraph.IsCarriedBy (Ψ ∘ s) T.1 G :=
    (hR.carried.trans_of_contMDiffOn (fun x hx ↦ (hΨ x (hTU hx)).mdifferentiableAt (by simp))
      hV hXV (fun y hy ↦ (hl y hy).contMDiffAt.contMDiffWithinAt)
      (fun y hy ↦ (bijective_differential (hl y (hXV hy)) (by simp)).injective) hc).congr
      fun x hx ↦ Filter.eventually_of_mem (hUo.mem_nhds (hTU hx)) fun y hy ↦ (hconj y hy).2.symm
  have hcs : EmbeddedRibbonGraph.IsCarriedBy s T.1 G₂ :=
    EmbeddedRibbonGraph.IsCarriedBy.of_comp hUo hinj hΨ hG₂U (fun x hx ↦
      ⟨(hlW x (hTW hx)).mdifferentiableAt (by simp),
        Filter.eventually_of_mem (hUo.mem_nhds (hTU hx)) fun y hy ↦ ⟨(hconj y hy).1, rfl⟩⟩)
      hcT hG₂
  let T₂ : SpaceRibbonGraph r := ⟨G₂, hn₂.trans hG⟩
  have him₂ : T₂.1.image = T.1.image := hcs.image_eq.symm.trans
    ((image_congr fun x hx ↦ SpaceRibbonGraph.turns_of_mem_image k hφ hx).trans (image_id' _))
  obtain ⟨g₂, hg₂⟩ := ColouredTriple.exists_isReadBy (X := ⟨X.manifold, G, hG, ω'⟩) (G := T₂) hg
    (him₂.symm ▸ hR.disjoint) hG₂
  refine ⟨T₂, g₂, him₂, hg₂, SpaceRibbonGraph.valueWithLoops_turns k hφ hcs L.toFramedLink
    fun i ↦ ?_⟩
  rw [SpatialFramedLink.toFramedLink_image_eq]
  exact hL i

end ColouredTriple

end Canon

end
