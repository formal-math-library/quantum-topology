/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Refinement
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Refinement.Images
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Refinement.UnitImage
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Assoc
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Family
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.FillingWitness

/-!
# Refinements of glued fillings and of disjoint unions

A refinement of a filling gives one of every filling glued from it, and refinements of two
fillings one of their disjoint union.

## Main definitions

* `ShortProofs.SurgeryHQFT.Refinement.ofParts`: a refinement from images of refinements.

## Main results

* `ShortProofs.SurgeryHQFT.exists_refinement_glued`: refinements follow gluings.
* `ShortProofs.SurgeryHQFT.exists_refinement_union`: refinements follow disjoint unions.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open FieldTheoryResults.HQFTUnique
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- A larger graph is a refinement if each coupon outside the graph of the filling is the image of
one outside in a refinement. -/
def Refinement.ofParts (P : Filling S φ) (Γ : RibbonGraph P.bare.toCobordism)
    (map : C(↥Γ.supportᶜ, X))
    (hmap : ∀ p ∈ P.bare.base₁.basepoints, ∀ h : P.bare.incl₁ p ∈ Γ.supportᶜ,
      map ⟨P.bare.incl₁ p, h⟩ = x)
    (u : Colouring S φ Γ map) (H : P.GraphImage ⟨P.bare, P.isEmpty₀, Γ, map, hmap, u⟩ id)
    (hout : ∀ c ∉ range H.index, ∃ (P' : Filling S φ) (ρ : Refinement P')
      (j : ρ.toFilling.bare.W → P.bare.W)
      (K : ρ.toFilling.GraphImage ⟨P.bare, P.isEmpty₀, Γ, map, hmap, u⟩ j) (d : _),
      d ∉ range ρ.image.index ∧ K.index d = c) : Refinement P where
  graph := Γ
  map := map
  map_basepoint := hmap
  colouring := u
  image := H
  degree_eq_one a ha := by
    obtain ⟨P', ρ, j, K, d, hd, hc⟩ := hout a.1 ha
    obtain ⟨b, rfl⟩ := FurtherProofs.HQFTComparison.exists_arcImage K a ⟨d, hc⟩
    exact (FurtherProofs.HQFTComparison.degree_image K b).trans
      (ρ.degree_eq_one b ((K.index_injective hc).symm ▸ hd))
  hom_eq_unit c hc := by
    obtain ⟨P', ρ, j, K, d, hd, rfl⟩ := hout c hc
    exact (isUnitCoupon_image_iff K d).2 (ρ.hom_eq_unit d hd)

/-- **Refinements follow gluings.** -/
theorem exists_refinement_glued {P : ExtendedFilling S φ} {W : WeightedXCobordism X x}
    {f : P.surface.Iso W.base₀} {Q : ExtendedFilling S φ} {e : W.base₁.Iso Q.surface}
    (h : IsGlued P W f Q e) (ρ : Refinement P.toFilling) :
    ∃ ρ' : Refinement Q.toFilling, IsGlued ρ.toExtended W (isoTrans ρ.surfaceIso f) ρ'.toExtended
      (isoTrans e (isoSymm ρ'.surfaceIso)) := by
  obtain ⟨g, F, he, hF, hmapW, hwt⟩ := h
  let Ω : Set Q.toFilling.bare.W := (⋃ _ : Unit, g.j₀ '' ρ.graph.support)ᶜ
  have hout : ∀ w, g.j₀ w ∈ Ω → w ∈ ρ.graph.supportᶜ := fun w h h' =>
    h (mem_iUnion.2 ⟨(), w, h', rfl⟩)
  obtain ⟨G₀, hG₀, hG₁⟩ := exists_continuousMap_on_of_cover g.isClosedEmbedding₀
    g.isClosedEmbedding₁ g.range_union Ω
    (ρ.map.comp ⟨fun p => ⟨p.1, hout p.1 p.2⟩, continuous_subtype_val.subtype_mk _⟩)
    (W.toXCobordism.charMap.comp ⟨fun q => q.1, continuous_subtype_val⟩) fun p q e' => by
      obtain ⟨m, hm⟩ : g.j₀ p.1 ∈ range (g.j₀ ∘ P.bare.toXCobordism.incl₁) :=
        g.range_inter ▸ ⟨⟨p.1, rfl⟩, ⟨q.1, e'.symm⟩⟩
      have hp' : P.toFilling.bare.incl₁ m = p.1 := g.isClosedEmbedding₀.injective hm
      have hq' : W.toXCobordism.incl₀ (f.toXHomeomorph.toDiffeomorph m) = q.1 :=
        g.isClosedEmbedding₁.injective ((g.glue m).symm.trans (hm.trans e'))
      calc ρ.map ⟨p.1, hout p.1 p.2⟩
          = ρ.map ⟨P.toFilling.bare.incl₁ m, ρ.toFilling.incl₁_mem m⟩ :=
            congrArg ρ.map (Subtype.ext hp'.symm)
        _ = P.surface.toXManifold.charMap m := ρ.map_incl₁ m
        _ = W.toXCobordism.charMap (W.toXCobordism.incl₀ (f.toXHomeomorph.toDiffeomorph m)) :=
            (f.toXHomeomorph.charMap_comp m).symm
        _ = W.toXCobordism.charMap q.1 := congrArg W.toXCobordism.charMap hq'
  obtain ⟨Γ, map, hmap, u, K, hval, hsupp, hbij⟩ :=
    exists_filling_of_family (fun _ : Unit => ρ.toFilling) Q.toFilling.bare Q.toFilling.isEmpty₀
      (fun _ => g.j₀) (fun _ => g.contMDiff₀) (fun _ => g.isPreserving₀)
      (fun _ => g.isClosedEmbedding₀.injective) (fun a b h => absurd (Subsingleton.elim a b) h) G₀
      (fun _ w h h' => hG₀ ⟨w, h'⟩) fun p hp h => by
        obtain ⟨p', hp', rfl⟩ := (g.base₁.image_basepoints ▸ hp : p ∈ _ '' _)
        exact (congrArg G₀ (Subtype.ext (g.incl₁_comp p').symm)).trans
          ((hG₁ ⟨W.toXCobordism.incl₁ p', (congrArg (· ∈ Ω) (g.incl₁_comp p')).mpr h⟩).trans
            (W.toXCobordism.charMap_basepoint₁ p' hp'))
  have hone : ∀ w h, map ⟨g.j₁ w, h⟩ = W.toXCobordism.charMap w := fun w h =>
    (hval _ h (hsupp ▸ h)).trans (hG₁ ⟨w, (show g.j₁ w ∈ (⋃ _ : Unit, g.j₀ '' ρ.graph.support)ᶜ from hsupp ▸ h)⟩)
  let R : Filling S φ := ⟨Q.toFilling.bare, Q.toFilling.isEmpty₀, Γ, map, hmap, u⟩
  obtain ⟨K₀, hK₀⟩ := exists_graphImage_comp ρ.image (K ()) (J := g.j₀) fun _ => rfl
  obtain ⟨H, hH⟩ := exists_graphImage_descend (Q := Q.toFilling) (R := R) (J := id) F hF K₀ (fun _ => rfl)
    fun w h h' => by
      rcases (Set.ext_iff.1 g.range_union w).2 trivial with ⟨v, rfl⟩ | ⟨v, rfl⟩
      · have hv : v ∈ P.toFilling.graph.supportᶜ := notMem_support_of_graphImage F h
        have hv' : v ∈ ρ.graph.supportᶜ := notMem_support_of_graphImage (K ()) h'
        exact ((K ()).map_eq v hv' h').trans ((ρ.image.map_eq v hv hv').trans (F.map_eq v hv h).symm)
      · exact (hone v h').trans (hmapW v h).symm
  have hsurj : Function.Surjective (K ()).index := fun c => by
    obtain ⟨⟨_, d⟩, hd⟩ := hbij.2 c
    exact ⟨d, hd⟩
  let ρ' := Refinement.ofParts Q.toFilling Γ map hmap u H fun c hc => by
    obtain ⟨d, rfl⟩ := hsurj c
    refine ⟨P.toFilling, ρ, g.j₀, K (), d, ?_, rfl⟩
    rintro ⟨c₀, rfl⟩
    exact hc ⟨F.index c₀, (hH c₀).trans (congrFun hK₀ c₀)⟩
  exact ⟨ρ', g, K (), he, ⟨(K ()).index_injective, hsurj⟩, hone, hwt⟩

/-- **Refinements follow disjoint unions.** -/
theorem exists_refinement_union {P P' Q : ExtendedFilling S φ}
    (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
    (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
    (F : P.toFilling.GraphImage Q.toFilling D₀.i) (F' : P'.toFilling.GraphImage Q.toFilling D₀.j)
    (hc : IsCompl (range F.index) (range F'.index))
    (ρ : Refinement P.toFilling) (ρ' : Refinement P'.toFilling) :
    ∃ (σ : Refinement Q.toFilling)
      (D₁' : ρ.toExtended.surface.DisjointUnion ρ'.toExtended.surface σ.toExtended.surface)
      (K : ρ.toFilling.GraphImage σ.toFilling D₀.i)
      (K' : ρ'.toFilling.GraphImage σ.toFilling D₀.j),
      (∀ m, D₁'.toDisjointUnion.i m = D₁.toDisjointUnion.i m) ∧
      (∀ m, D₁'.toDisjointUnion.j m = D₁.toDisjointUnion.j m) ∧
      IsCompl (range K.index) (range K'.index) := by
  let M : Bool → Filling S φ := fun t => cond t ρ.toFilling ρ'.toFilling
  let j : ∀ t : Bool, (M t).bare.W → Q.toFilling.bare.W := fun t =>
    match t with
    | true => D₀.i
    | false => D₀.j
  let Ω : Set Q.toFilling.bare.W := (⋃ t, j t '' (M t).graph.support)ᶜ
  have hl : ∀ w, D₀.i w ∈ Ω → w ∈ ρ.graph.supportᶜ := fun w h h' =>
    h (mem_iUnion.2 ⟨true, w, h', rfl⟩)
  have hr : ∀ w, D₀.j w ∈ Ω → w ∈ ρ'.graph.supportᶜ := fun w h h' =>
    h (mem_iUnion.2 ⟨false, w, h', rfl⟩)
  have hci : ∀ {A B : XCobordism.{0} PUnit.{1} PUnit.unit 2} {i : A.W → B.W},
      IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ i → Function.Injective i →
      Topology.IsClosedEmbedding i := fun hi hinj => hi.contMDiff.continuous.isClosedEmbedding hinj
  obtain ⟨G₀, hG₀, hG₁⟩ := exists_continuousMap_on_of_cover
    (hci D₀.isLocalDiffeomorph_i D₀.injective_i) (hci D₀.isLocalDiffeomorph_j D₀.injective_j)
    D₀.isCompl_range.sup_eq_top Ω
    (ρ.map.comp ⟨fun p => ⟨p.1, hl p.1 p.2⟩, continuous_subtype_val.subtype_mk _⟩)
    (ρ'.map.comp ⟨fun p => ⟨p.1, hr p.1 p.2⟩, continuous_subtype_val.subtype_mk _⟩)
    fun p q e => (disjoint_left.1 D₀.isCompl_range.disjoint ⟨_, rfl⟩ ⟨_, e.symm⟩).elim
  obtain ⟨Γ, map, hmap, u, K, hval, hsupp, hbij⟩ :=
    exists_filling_of_family M Q.toFilling.bare Q.toFilling.isEmpty₀ j
      (fun t => by cases t; exacts [D₀.isLocalDiffeomorph_j.contMDiff,
        D₀.isLocalDiffeomorph_i.contMDiff])
      (fun t => by cases t; exacts [D₀.isPreserving_j, D₀.isPreserving_i])
      (fun t => by cases t; exacts [D₀.injective_j, D₀.injective_i])
      (fun t t' h => by
        cases t <;> cases t'
        exacts [absurd rfl h, D₀.isCompl_range.disjoint.symm, D₀.isCompl_range.disjoint,
          absurd rfl h])
      G₀ (fun t w h h' => by cases t; exacts [hG₁ ⟨w, h'⟩, hG₀ ⟨w, h'⟩]) (by
        intro p hp h
        rcases (D₀.base₁.basepoints.symm ▸ hp : p ∈ D₀.base₁.i '' P.toFilling.bare.base₁.basepoints ∪
          D₀.base₁.j '' P'.toFilling.bare.base₁.basepoints) with ⟨p, hp', rfl⟩ | ⟨p, hp', rfl⟩
        · exact (congrArg G₀ (Subtype.ext (D₀.incl₁_i p).symm)).trans
            ((hG₀ ⟨P.toFilling.bare.incl₁ p, (congrArg (· ∈ Ω) (D₀.incl₁_i p)).mpr h⟩).trans
              (ρ.map_basepoint p hp' _))
        · exact (congrArg G₀ (Subtype.ext (D₀.incl₁_j p).symm)).trans
            ((hG₁ ⟨P'.toFilling.bare.incl₁ p, (congrArg (· ∈ Ω) (D₀.incl₁_j p)).mpr h⟩).trans
              (ρ'.map_basepoint p hp' _)))
  let R : Filling S φ := ⟨Q.toFilling.bare, Q.toFilling.isEmpty₀, Γ, map, hmap, u⟩
  have hK : IsCompl (range (K true).index) (range (K false).index) := by
    refine ⟨disjoint_left.2 ?_, codisjoint_iff.2 (eq_univ_of_forall fun c => ?_)⟩
    · rintro _ ⟨c, rfl⟩ ⟨c', hc'⟩
      exact Bool.false_ne_true (congrArg Sigma.fst
        (hbij.1 (a₁ := ⟨false, c'⟩) (a₂ := ⟨true, c⟩) hc'))
    · obtain ⟨⟨t, c'⟩, hc'⟩ := hbij.2 c
      cases t
      exacts [Or.inr ⟨c', hc'⟩, Or.inl ⟨c', hc'⟩]
  obtain ⟨L, hL⟩ := exists_graphImage_comp ρ.image (K true) (J := D₀.i) fun _ => rfl
  obtain ⟨L', hL'⟩ := exists_graphImage_comp ρ'.image (K false) (J := D₀.j) fun _ => rfl
  obtain ⟨H, hH⟩ := exists_graphImage_of_union (Q := R) D₀.isCompl_range F F' hc L L'
    (hK.disjoint.mono (by rw [hL]; exact range_comp_subset_range _ _)
      (by rw [hL']; exact range_comp_subset_range _ _))
    (J := id) (fun _ => rfl) fun _ => rfl
  let σ := Refinement.ofParts Q.toFilling Γ map hmap u H fun c hc' => by
    rw [hH, hL, hL'] at hc'
    obtain ⟨⟨t, d⟩, rfl⟩ := hbij.2 c
    cases t
    · refine ⟨P'.toFilling, ρ', D₀.j, K false, d, ?_, rfl⟩
      intro hd
      obtain ⟨c₀, hc₀⟩ := hd
      exact hc' (Or.inr ⟨c₀, congrArg (K false).index hc₀⟩)
    · refine ⟨P.toFilling, ρ, D₀.i, K true, d, ?_, rfl⟩
      intro hd
      obtain ⟨c₀, hc₀⟩ := hd
      exact hc' (Or.inl ⟨c₀, congrArg (K true).index hc₀⟩)
  let D₁' : ρ.toExtended.surface.DisjointUnion ρ'.toExtended.surface σ.toExtended.surface :=
    { toDisjointUnion :=
        { i := D₁.toDisjointUnion.i
          j := D₁.toDisjointUnion.j
          isLocalDiffeomorph_i := D₁.toDisjointUnion.isLocalDiffeomorph_i
          isLocalDiffeomorph_j := D₁.toDisjointUnion.isLocalDiffeomorph_j
          injective_i := D₁.toDisjointUnion.injective_i
          injective_j := D₁.toDisjointUnion.injective_j
          isPreserving_i := D₁.toDisjointUnion.isPreserving_i
          isPreserving_j := D₁.toDisjointUnion.isPreserving_j
          isCompl_range := D₁.toDisjointUnion.isCompl_range
          basepoints := D₁.toDisjointUnion.basepoints
          charMap_i := fun m => (σ.map_incl₁ _).trans
            ((D₁.toDisjointUnion.charMap_i m).trans (ρ.map_incl₁ m).symm)
          charMap_j := fun m => (σ.map_incl₁ _).trans
            ((D₁.toDisjointUnion.charMap_j m).trans (ρ'.map_incl₁ m).symm) }
      lagrangian_eq := D₁.lagrangian_eq }
  exact ⟨σ, D₁', K true, K false, fun _ => rfl, fun _ => rfl, hK⟩

end ShortProofs.SurgeryHQFT

end
