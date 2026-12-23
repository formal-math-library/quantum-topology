/-
The spine and the discs of a pants decomposition moved into the standard handlebody.
-/
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.CollarRetract
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.DualFamily
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.GraphTransfer
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.PantsFamily
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.PushRetract
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.SplittingPush
import Canon.Manifold3.EssentialDisc
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SpineEuler
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.EulerChar
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Union

/-!
# Pants decompositions of a Heegaard surface in the standard handlebody

The closed first handlebody of a splitting is pushed below a level of the collar of the standard
handlebody.  This carries discs bounded by the curves of a pants decomposition and a spine dual
to them to a smooth pants decomposition, an embedded spine and meridian discs nearly dual to it.

## Main results

* `Manifold3.IsTrivalentGraph.restrict`: a graph as a graph in a subspace that contains it;
* `Manifold3.IsTrivalentGraph.notMem_range_vert`: a point of one edge only is no vertex;
* `WRT.HeegaardSplitting.exists_dualData`: the data in the standard handlebody.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Manifold3.IsTrivalentGraph

variable {X : Type*} [TopologicalSpace X] {V E : Type*} {ends : V → Fin 3 → E} {vert : V → X}
  {edge : E → Set X}

/-- A trivalent graph inside a subspace is a trivalent graph of the subspace. -/
theorem restrict (h : IsTrivalentGraph ends vert edge) {H : Set X} (hH : ∀ e, edge e ⊆ H) :
    ∃ vert' : V → H, IsTrivalentGraph ends vert' fun e => Subtype.val ⁻¹' edge e := by
  obtain ⟨hv, hmem, hmeet, hedge⟩ := h
  have hvH : ∀ v, vert v ∈ H := fun v => hH _ ((hmem v _).2 ⟨0, rfl⟩)
  refine ⟨fun v => ⟨vert v, hvH v⟩, fun v w he => hv (congrArg Subtype.val he),
    fun v e => hmem v e, fun e e' he x hx => ?_, fun e => ?_⟩
  · obtain ⟨v, hvx⟩ := hmeet e e' he hx
    exact ⟨v, Subtype.ext hvx⟩
  · rcases hedge e with ⟨he, γ, hγ, hγe⟩ | ⟨p, q, hpq, he, c, hc, h0, h1, hinj⟩
    · have hγH : ∀ z, γ z ∈ H := fun z => hH e (hγe.subset ⟨z, rfl⟩)
      refine .inl ⟨he, fun z => ⟨γ z, hγH z⟩, hγ.codRestrict _ hγH, ?_⟩
      ext x
      rw [mem_preimage, ← hγe]
      exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩
    · have hcH : ∀ t, c t ∈ H := fun t => hH e (hc.subset ⟨t, rfl⟩)
      refine .inr ⟨p, q, hpq, he, ⟨fun t => ⟨c t, hcH t⟩, c.continuous.subtype_mk _⟩, ?_,
        Subtype.ext h0, Subtype.ext h1, fun s t hst => hinj s t (congrArg Subtype.val hst)⟩
      ext x
      rw [mem_preimage, ← hc]
      exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩

/-- A point that lies on one edge only is no vertex. -/
theorem notMem_range_vert (h : IsTrivalentGraph ends vert edge) {e : E} {x : X}
    (hx : ∀ e', x ∈ edge e' → e' = e) : x ∉ range vert := by
  rintro ⟨v, rfl⟩
  have he : ∀ i, ends v i = e := fun i => hx _ ((h.2.1 v _).2 ⟨i, rfl⟩)
  rcases h.2.2.2 e with ⟨hno, -⟩ | ⟨p, q, -, hpq, -⟩
  · exact hno v 0 (he 0)
  · have h0 := (hpq (v, 0)).1 (he 0)
    have h1 := (hpq (v, 1)).1 (he 1)
    have h2 := (hpq (v, 2)).1 (he 2)
    grind

end Manifold3.IsTrivalentGraph

namespace WRT.HeegaardSplitting

open Canon Canon.HandlebodyProfile

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {oF : Manifold.Orientation (𝓡 2) F} {g : ℕ}
  (s : HeegaardSplitting oF g)

/-- **Pants decompositions with dual spines in the standard handlebody.**  Discs of the closed
first handlebody bounded by the curves of a pants decomposition, and a spine dual to them, give a
smooth pants decomposition, an embedded spine of the standard handlebody and meridian discs
nearly dual to it. -/
theorem exists_dualData [T2Space F] [ConnectedSpace (Surface g)] (hg : 1 ≤ g)
    (e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower)
    {c : F × openUnitInterval → standardHandlebodyUnion [g]}
    (hec : ∀ p (t : openUnitInterval), 1 / 2 < (t : ℝ) →
      (e (c (p, t)) : SphereThree) = s.bicollar (p, -2 * (1 - (t : ℝ))))
    (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation oF.toOther)
      (standardHandlebodyOrientation [g]) c)
    (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (o : ManifoldOrientation (𝓡 2) (Surface g))
    (ho : IsOrientationPreserving o oF.toOther φ)
    {E V : Type*} {γ : E → Set F} (hγ : Injective γ)
    (hP : _root_.Surface.IsPantsDecomposition (range γ))
    (hγL : ∀ e, ∃ L : _root_.Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = γ e ×ˢ Icc (-1) 1)
    (D : E → Set SphereThree)
    (hD : ∀ e, Manifold3.IsProperDisc
      (X := ((s.upper : Set SphereThree)ᶜ : Set SphereThree)) (Subtype.val ⁻¹' D e))
    (hDH : ∀ e, D e ⊆ (s.upper : Set SphereThree)ᶜ)
    (hDγ : ∀ e, D e ∩ ((s.lower : Set SphereThree) ∪ s.upper)ᶜ =
      (fun p => s.bicollar (p, 0)) '' γ e)
    {ends : V → Fin 3 → E} {vert : V → SphereThree} {edge : E → Set SphereThree}
    (hΓ : Manifold3.IsTrivalentGraph ends vert edge)
    (hΓH : ∀ e, edge e ⊆ (s.upper : Set SphereThree)ᶜ)
    (hret : _root_.Topology.IsDeformationRetract
      (X := ((s.upper : Set SphereThree)ᶜ : Set SphereThree)) (Subtype.val ⁻¹' ⋃ e, edge e))
    (hmeet : ∀ e e', e ≠ e' → Disjoint (edge e) (D e'))
    (hone : ∀ e, ∃! x, x ∈ edge e ∩ D e) :
    ∃ (P : SimpleDiagram (𝓡 2) (Surface g))
      (d : Fin P.numComponents → openUnitDisc → standardHandlebodyUnion [g])
      (Γ : EmbeddedTrivalentGraph (standardHandlebodyUnion [g]))
      (ι : Fin P.numComponents ≃ Fin Γ.numEdges) (ε : Fin Γ.numEdges ≃ E),
      P.IsPantsDecomposition ∧ (∀ i, IsMeridianDisc (hc.comp_diffeomorph φ ho) (P.component i)
          (d i)) ∧
      Canon.IsDeformationRetract Γ.carrier ∧ Γ.IsNearlyDual d ι ∧
      (∀ i, φ '' (P.component i).range = γ (ε (ι i))) ∧
      Nat.card E = (if g = 1 then 1 else 3 * g - 3) ∧
      ∀ p, 3 ≤ p → Odd p → ∀ col : E → ℕ, Γ.IsEvenAdmissibleColouring p (fun i => col (ε i)) ↔
        col ∈ WRT.colourings p ends Empty.elim Empty.elim := by
  have := s.compactSpace
  have : CompactSpace ((s.upper : Set SphereThree)ᶜ : Set SphereThree) :=
    isCompact_iff_compactSpace.1 s.upper.isOpen.isClosed_compl.isCompact
  have : Nonempty F := Nonempty.map φ inferInstance
  obtain ⟨cs, hcs, hno, hdisj, hann⟩ :=
    exists_smoothCurves_of_pantsDecomposition hγ hP hγL φ o
  have hχ := Canon.StandardSurface.hasEulerChar_surface g
  obtain ⟨hfin, -⟩ := SimpleDiagram.finite_of_pairwise o hχ cs hno hdisj hann
  -- the push below the level `7 / 8`
  let a : openUnitInterval := ⟨7 / 8, by norm_num, by norm_num⟩
  obtain ⟨j, hj, hjr, hjb⟩ := s.exists_push e hec a rfl
  have hjlow : ∀ x, j x ∉ c '' (univ ×ˢ Ioi a) := fun x => hjr.subset (mem_range_self x)
  have himg : ∀ t : openUnitInterval,
      (c ∘ Prod.map φ id) '' (univ ×ˢ Ioi t) = c '' (univ ×ˢ Ioi t) := fun t => by
    rw [image_comp, prodMap_image_prod, image_univ, (EquivLike.surjective φ).range_eq, image_id]
  -- the discs
  choose f hf hfr hfb using hD
  let Δ : E → C(closedBall (0 : ℂ) 1, standardHandlebodyUnion [g]) := fun e =>
    j.comp ⟨f e, (hf e).continuous⟩
  have hΔr : ∀ e, range (Δ e) = j '' (Subtype.val ⁻¹' D e) := fun e => by
    rw [← hfr e, ← range_comp]
    rfl
  have hsph : ∀ e, f e '' {z | ‖(z : ℂ)‖ = 1} =
      Subtype.val ⁻¹' ((fun p => s.bicollar (p, 0)) '' γ e) := fun e => by
    rw [← hfb e, image_preimage_eq_range_inter, hfr, s.boundary_closedLower, ← preimage_inter,
      hDγ e]
  have hrim : ∀ e, Δ e '' {z | ‖(z : ℂ)‖ = 1} =
      (c ∘ Prod.map φ id) '' ((cs e).range ×ˢ {a}) := fun e => by
    rw [show ⇑(Δ e) = j ∘ f e from rfl, image_comp, hsph, image_comp, prodMap_image_prod, image_id,
      hcs]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx⟩, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨(p, a), ⟨hp, rfl⟩, (hjb p 0 hx a (by norm_num) le_rfl (by norm_num [a])).symm⟩
    · rintro _ ⟨⟨p, t⟩, ⟨hp, rfl : t = a⟩, rfl⟩
      have hm : s.bicollar (p, 0) ∈ (s.upper : Set SphereThree)ᶜ :=
        hDH e ((hDγ e).ge ⟨p, hp, rfl⟩).1
      exact ⟨⟨_, hm⟩, ⟨p, hp, rfl⟩, hjb p 0 hm a (by norm_num) le_rfl (by norm_num [a])⟩
  -- the graph
  choose x hx hxu using hone
  obtain ⟨vert', hΓ'⟩ := hΓ.restrict hΓH
  have hΓj := hΓ'.image (j.continuous.isClosedEmbedding hj).isEmbedding
  let pt : E → standardHandlebodyUnion [g] := fun e => j ⟨x e, hΓH e (hx e).1⟩
  obtain ⟨Γ, ε, hεr, hεc, hεend, hεcol⟩ := hΓj.exists_embedded pt
  have hpt : ∀ e, pt e ∉ range (j ∘ vert') := fun e => by
    rintro ⟨v, hv⟩
    refine hΓ'.notMem_range_vert (e := e) (fun e' he' => ?_) ⟨v, hj hv⟩
    by_contra hne
    exact disjoint_left.1 (hmeet e' e hne) he' (hx e).2
  have hret' : Canon.IsDeformationRetract Γ.carrier := by
    obtain ⟨M, hM0, hM1, hMfix⟩ := hc.exists_retraction a
    rw [hεc, show (⋃ e, j '' (Subtype.val ⁻¹' edge e)) = j '' (Subtype.val ⁻¹' ⋃ e, edge e) by
      rw [preimage_iUnion, image_iUnion]]
    exact isDeformationRetract_image_of_push hj hret M hM0 (fun y => hjr.symm.subset (hM1 y))
      fun z => hMfix _ (hjlow z)
  let P : SimpleDiagram (𝓡 2) (Surface g) :=
    { numComponents := Γ.numEdges
      component := fun i => cs (ε i)
      disjoint := fun i k hik => hdisj (ε.injective.ne hik)
      not_boundsDisc := fun i => hno _ }
  have hprim : P.IsPrimitive := fun i k hik => hann (ε.injective.ne hik)
  have hnum : Γ.numEdges = if g = 1 then 1 else 3 * g - 3 := by
    split_ifs with h1
    · subst h1
      exact (Γ.numVertices_eq_zero_and_numEdges_eq_one hret').2
    · have := Γ.numEdges_add_one hret' (by omega)
      have := Γ.numVertices_add_two hret' (by omega)
      omega
  have hPd : P.IsPantsDecomposition := by
    refine hprim.isPantsDecomposition_of_le o hχ ?_ ?_ <;>
    · show _ ≤ _
      simp only [P, hnum]
      split_ifs <;> omega
  obtain ⟨d, hd, hdual⟩ := (hc.comp_diffeomorph φ ho).exists_nearlyDual_discs o a P.component
    (fun i => Δ (ε i)) (fun i => hj.comp (hf (ε i)).injective)
    (fun i z => by rw [himg]; exact hjlow _) (fun i => hrim (ε i)) Γ (Equiv.refl _)
    (fun k t => by
      rw [himg]
      obtain ⟨y, -, hy⟩ := (hεr k).subset (mem_range_self t)
      exact hy ▸ hjlow y)
    (fun i k hik => by
      rw [show range (Γ.edge (Equiv.refl _ i)) = _ from hεr i, hΔr, disjoint_image_iff hj]
      exact (hmeet _ _ (ε.injective.ne hik)).preimage _)
    fun i => by
      obtain ⟨t₀, ht₀⟩ : pt (ε i) ∈ range (Γ.edge i) := by
        rw [hεr i]
        exact mem_image_of_mem _ (hx (ε i)).1
      have hiff : ∀ t, Γ.edge i t ∈ range (Δ (ε i)) ↔ Γ.edge i t = pt (ε i) := fun t => by
        constructor
        · intro h
          rw [hΔr] at h
          obtain ⟨y, hy, hye⟩ := h
          obtain ⟨y', hy', hye'⟩ := (hεr i).subset (mem_range_self t)
          obtain rfl : y' = y := hj (hye'.trans hye.symm)
          exact hye'.symm.trans (congrArg j (Subtype.ext (hxu (ε i) _ ⟨hy', hy⟩)))
        · intro h
          rw [h, hΔr]
          exact mem_image_of_mem _ (hx (ε i)).2
      refine ⟨t₀, fun t => (hiff t).trans ⟨fun h => ?_, fun h => h ▸ ht₀⟩⟩
      obtain ⟨h0, h1⟩ := hεend i t h (hpt _)
      obtain ⟨h0', h1'⟩ := hεend i t₀ ht₀ (hpt _)
      exact (Γ.injective i i t t₀ h1 (fun h => absurd h h0) h1' (fun h => absurd h h0')
        (h.trans ht₀.symm)).2
  refine ⟨P, d, Γ, Equiv.refl _, ε, hPd, hd, hret', hdual, fun i => hcs (ε i), ?_, hεcol⟩
  rw [← Nat.card_congr ε, Nat.card_eq_fintype_card, Fintype.card_fin, hnum]

end WRT.HeegaardSplitting

end
