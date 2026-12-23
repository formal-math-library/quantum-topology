/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Elbows
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.FillingUnion
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.GluingExists

/-!
# Gluings and disjoint unions of fillings

An X-cobordism without graph glues to a filling of its incoming base, and two fillings have a
disjoint union.

## Main results

* `FieldTheoryResults.HQFTUnique.exists_filling_glued`: the glued filling.
* `FieldTheoryResults.HQFTUnique.exists_filling_sum`: the disjoint union of two fillings.
-/

open Set Topology CategoryTheory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.HQFTUnique

/-- Continuous maps on the preimages of a set in two closed pieces that cover the space and
agree at points with the same image come from a continuous map on the set. -/
theorem exists_continuousMap_on_of_cover {A B Z Y : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace Z] [TopologicalSpace Y] {i : A → Z} {j : B → Z}
    (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j) (hu : range i ∪ range j = univ)
    (Ω : Set Z) (a : C(↥(i ⁻¹' Ω), Y)) (b : C(↥(j ⁻¹' Ω), Y))
    (h : ∀ p q, i p.1 = j q.1 → a p = b q) :
    ∃ c : C(↥Ω, Y), (∀ p, c ⟨i p.1, p.2⟩ = a p) ∧ ∀ q, c ⟨j q.1, q.2⟩ = b q := by
  let i' := Ω.restrictPreimage i
  let j' := Ω.restrictPreimage j
  have hi' : IsClosedEmbedding i' := hi.restrictPreimage Ω
  have hj' : IsClosedEmbedding j' := hj.restrictPreimage Ω
  have hs : Function.Surjective (Sum.elim i' j') := fun z => by
    rcases (Set.ext_iff.1 hu z.1).2 trivial with ⟨p, hp⟩ | ⟨q, hq⟩
    · exact ⟨.inl ⟨p, (congrArg (· ∈ Ω) hp).mpr z.2⟩, Subtype.ext hp⟩
    · exact ⟨.inr ⟨q, (congrArg (· ∈ Ω) hq).mpr z.2⟩, Subtype.ext hq⟩
  have hc : Continuous (Sum.elim i' j') := hi'.continuous.sumElim hj'.continuous
  let ij : C(↥(i ⁻¹' Ω) ⊕ ↥(j ⁻¹' Ω), ↥Ω) := ⟨Sum.elim i' j', hc⟩
  have hq : IsQuotientMap (Sum.elim i' j') :=
    (hi'.isClosedMap.sumElim hj'.isClosedMap).isQuotientMap hc hs
  let ab : C(↥(i ⁻¹' Ω) ⊕ ↥(j ⁻¹' Ω), Y) := ⟨Sum.elim a b, a.continuous.sumElim b.continuous⟩
  have hf : Function.FactorsThrough ab (Sum.elim i' j') := by
    rintro (p | p) (q | q) e
    · exact congrArg a (hi'.injective e)
    · exact h p q (congrArg Subtype.val e)
    · exact (h q p (congrArg Subtype.val e).symm).symm
    · exact congrArg b (hj'.injective e)
  refine ⟨IsQuotientMap.lift (f := ij) hq ab hf, fun p => ?_, fun q => ?_⟩
  · exact DFunLike.congr_fun (IsQuotientMap.lift_comp (f := ij) hq ab hf) (.inl p)
  · exact DFunLike.congr_fun (IsQuotientMap.lift_comp (f := ij) hq ab hf) (.inr q)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **An X-cobordism without graph glues to a filling of its incoming base.** -/
theorem exists_filling_glued (P : Filling S φ) (W : XCobordism.{0} X x 2)
    (f : P.surface.XHomeomorph W.xBase₀) :
    ∃ (Q : Filling S φ) (g : XCobordism.Gluing P.bare
        (W.map (ContinuousMap.const X PUnit.unit) rfl) Q.bare (P.attachIso W f))
      (e : W.xBase₁.XHomeomorph Q.surface) (F : P.GraphImage Q g.j₀),
      (∀ m, e.toDiffeomorph m = g.base₁.toDiffeomorph m) ∧ Function.Bijective F.index ∧
      ∀ w h, Q.map ⟨g.j₁ w, h⟩ = W.charMap w := by
  obtain ⟨Z, ⟨g⟩⟩ := exists_gluing P.bare (W.map (ContinuousMap.const X PUnit.unit) rfl)
    (P.attachIso W f)
  have hZ : IsEmpty Z.base₀.M :=
    @Function.isEmpty _ _ P.isEmpty₀ g.base₀.toDiffeomorph.symm
  let Ω : Set Z.W := (⋃ _ : Unit, g.j₀ '' P.graph.support)ᶜ
  have hout : ∀ w, g.j₀ w ∈ Ω → w ∈ P.graph.supportᶜ := fun w h h' =>
    h (mem_iUnion.2 ⟨(), w, h', rfl⟩)
  obtain ⟨G₀, hG₀, hG₁⟩ := exists_continuousMap_on_of_cover g.isClosedEmbedding₀
    g.isClosedEmbedding₁ g.range_union Ω
    (P.map.comp ⟨fun p => ⟨p.1, hout p.1 p.2⟩, continuous_subtype_val.subtype_mk _⟩)
    (W.charMap.comp ⟨fun q => q.1, continuous_subtype_val⟩) fun p q e => by
      obtain ⟨m, hm⟩ : g.j₀ p.1 ∈ range (g.j₀ ∘ P.bare.incl₁) :=
        g.range_inter ▸ ⟨⟨p.1, rfl⟩, ⟨q.1, e.symm⟩⟩
      have hp' : P.bare.incl₁ m = p.1 := g.isClosedEmbedding₀.injective hm
      have hq' : W.incl₀ (f.toDiffeomorph m) = q.1 :=
        g.isClosedEmbedding₁.injective ((g.glue m).symm.trans (hm.trans e))
      calc P.map ⟨p.1, hout p.1 p.2⟩ = P.surface.charMap m := congrArg P.map (Subtype.ext hp'.symm)
        _ = W.charMap (W.incl₀ (f.toDiffeomorph m)) := (f.charMap_comp m).symm
        _ = W.charMap q.1 := congrArg W.charMap hq'
  obtain ⟨Γ, map, hmap, u, F, hval, hsupp, hbij⟩ :=
    exists_filling_of_family (fun _ : Unit => P) Z hZ (fun _ => g.j₀) (fun _ => g.contMDiff₀)
      (fun _ => g.isPreserving₀) (fun _ => g.isClosedEmbedding₀.injective)
      (fun a b h => absurd (Subsingleton.elim a b) h) G₀
      (fun _ w h h' => hG₀ ⟨w, h'⟩) fun p hp h => by
        obtain ⟨p', hp', rfl⟩ := (g.base₁.image_basepoints ▸ hp : p ∈ _ '' _)
        exact (congrArg G₀ (Subtype.ext (g.incl₁_comp p').symm)).trans
          ((hG₁ ⟨W.incl₁ p', (congrArg (· ∈ Ω) (g.incl₁_comp p')).mpr h⟩).trans
            (W.charMap_basepoint₁ p' hp'))
  have hone : ∀ w h, map ⟨g.j₁ w, h⟩ = W.charMap w := fun w h =>
    (hval _ h (hsupp ▸ h)).trans (hG₁ ⟨w, show g.j₁ w ∈ (⋃ _ : Unit, g.j₀ '' P.graph.support)ᶜ from hsupp ▸ h⟩)
  let Q : Filling S φ := ⟨Z, hZ, Γ, map, hmap, u⟩
  refine ⟨Q, g, ⟨g.base₁.toDiffeomorph, g.base₁.isPreserving, g.base₁.image_basepoints,
    fun m => ?_⟩, F (), fun _ => rfl, ⟨(F ()).index_injective, fun c => ?_⟩, hone⟩
  · exact (congrArg map (Subtype.ext (g.incl₁_comp m).symm)).trans
      (hone (W.incl₁ m) ((congrArg (· ∈ Γ.supportᶜ) (g.incl₁_comp m)).mpr (Q.incl₁_mem _)))
  · obtain ⟨⟨_, c'⟩, hc⟩ := hbij.2 c
    exact ⟨c', hc⟩

/-- **Two fillings have a disjoint union.** -/
theorem exists_filling_sum (P P' : Filling S φ) :
    ∃ (Q : Filling S φ) (D₀ : XCobordism.DisjointUnion P.bare P'.bare Q.bare)
      (D₁ : XManifold.DisjointUnion P.surface P'.surface Q.surface)
      (F : P.GraphImage Q D₀.i) (F' : P'.GraphImage Q D₀.j),
      (∀ m, D₁.i m = D₀.base₁.i m) ∧ (∀ m, D₁.j m = D₀.base₁.j m) ∧
      IsCompl (range F.index) (range F'.index) := by
  let Z := sumCobordism P.bare P'.bare
  let D := sumCobordismUnion P.bare P'.bare
  have hZ : IsEmpty Z.base₀.M := by
    have := P.isEmpty₀
    have := P'.isEmpty₀
    exact inferInstanceAs (IsEmpty (P.bare.base₀.M ⊕ P'.bare.base₀.M))
  let j : ∀ b : Bool, (cond b P P').bare.W → Z.W := fun b =>
    match b with
    | true => Sum.inl
    | false => Sum.inr
  let Ω : Set Z.W := (⋃ b, j b '' (cond b P P').graph.support)ᶜ
  have hl : ∀ w, Sum.inl w ∈ Ω → w ∈ P.graph.supportᶜ := fun w h h' =>
    h (mem_iUnion.2 ⟨true, w, h', rfl⟩)
  have hr : ∀ w, Sum.inr w ∈ Ω → w ∈ P'.graph.supportᶜ := fun w h h' =>
    h (mem_iUnion.2 ⟨false, w, h', rfl⟩)
  obtain ⟨G₀, hG₀, hG₁⟩ := exists_continuousMap_on_of_cover
    (i := (Sum.inl : P.bare.W → Z.W)) (j := (Sum.inr : P'.bare.W → Z.W))
    IsClosedEmbedding.inl IsClosedEmbedding.inr range_inl_union_range_inr Ω
    (P.map.comp ⟨fun p => ⟨p.1, hl p.1 p.2⟩, continuous_subtype_val.subtype_mk _⟩)
    (P'.map.comp ⟨fun p => ⟨p.1, hr p.1 p.2⟩, continuous_subtype_val.subtype_mk _⟩)
    fun p q e => (Sum.inl_ne_inr e).elim
  obtain ⟨Γ, map, hmap, u, F, hval, hsupp, hbij⟩ :=
    exists_filling_of_family (fun b => cond b P P') Z hZ j
      (fun b => by cases b; exacts [D.isLocalDiffeomorph_j.contMDiff,
        D.isLocalDiffeomorph_i.contMDiff])
      (fun b => by cases b; exacts [D.isPreserving_j, D.isPreserving_i])
      (fun b => by cases b; exacts [Sum.inr_injective, Sum.inl_injective])
      (fun b b' h => by
        cases b <;> cases b'
        exacts [absurd rfl h, isCompl_range_inl_range_inr.disjoint.symm,
          isCompl_range_inl_range_inr.disjoint, absurd rfl h])
      G₀ (fun b w h h' => by cases b; exacts [hG₁ ⟨w, h'⟩, hG₀ ⟨w, h'⟩]) (by
        rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) h
        · exact (hG₀ ⟨P.bare.incl₁ p, h⟩).trans (P.map_basepoint p hp _)
        · exact (hG₁ ⟨P'.bare.incl₁ p, h⟩).trans (P'.map_basepoint p hp _))
  let Q : Filling S φ := ⟨Z, hZ, Γ, map, hmap, u⟩
  let D₁ : XManifold.DisjointUnion P.surface P'.surface Q.surface :=
    { D.base₁ with
      charMap_i := fun m => (F true).map_eq (P.bare.incl₁ m) (P.incl₁_mem m) (Q.incl₁_mem (Sum.inl m))
      charMap_j := fun m => (F false).map_eq (P'.bare.incl₁ m) (P'.incl₁_mem m) (Q.incl₁_mem (Sum.inr m)) }
  refine ⟨Q, D, D₁, F true, F false, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨c, rfl⟩, ⟨c', hc⟩⟩
    exact Bool.false_ne_true (congrArg Sigma.fst (hbij.1 (a₁ := ⟨false, c'⟩) (a₂ := ⟨true, c⟩) hc))
  · refine codisjoint_iff.2 (eq_univ_of_forall fun c => ?_)
    obtain ⟨⟨b, c'⟩, hc⟩ := hbij.2 c
    cases b
    exacts [Or.inr ⟨c', hc⟩, Or.inl ⟨c', hc⟩]

end FieldTheoryResults.HQFTUnique

end
