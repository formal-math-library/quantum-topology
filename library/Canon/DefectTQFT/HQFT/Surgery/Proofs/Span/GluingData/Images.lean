/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ExtendedFilling

/-!
# Images of graphs of fillings compose and descend

Images of graphs compose, and images of the two graphs of a disjoint union along the restrictions
of one map are an image of their union along that map.

## Main results

* `ShortProofs.SurgeryHQFT.mem_support_of_graphImage`: an image carries the graph into the graph.
* `ShortProofs.SurgeryHQFT.exists_graphImage_comp`: composites.
* `ShortProofs.SurgeryHQFT.exists_graphImage_of_union`: images of unions.
-/

open Set CategoryTheory TensorCat DefectTQFT FieldTheoryResults.SurgeryHQFT

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

/-- Two arcs at one coupon with one number are equal. -/
theorem arc_ext {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {a b : Γ.Arc} (h : a.1 = b.1)
    (h' : (a.2 : ℕ) = (b.2 : ℕ)) : a = b := by
  obtain ⟨c, l⟩ := a
  obtain ⟨c', l'⟩ := b
  obtain rfl : c = c' := h
  exact congrArg (Sigma.mk c) (Fin.ext h')

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- An image carries the points of a graph to points of the graph. -/
theorem mem_support_of_graphImage {P Q : Filling S φ} {i : P.bare.W → Q.bare.W}
    (F : P.GraphImage Q i) {w : P.bare.W} (hw : w ∈ P.graph.support) :
    i w ∈ Q.graph.support := by
  rcases hw with hw | hw <;> simp only [mem_iUnion, mem_image] at hw <;>
    obtain ⟨a, ⟨s, t, z⟩, hp, rfl⟩ := hw
  · obtain ⟨hs, ht, rfl : z = 0⟩ := hp
    exact Or.inl (mem_iUnion.2 ⟨F.index a, (s, t, 0), ⟨hs, ht, rfl⟩,
      F.coupon_eq a _ ⟨hs, ht, by norm_num⟩⟩)
  · obtain ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩ := hp
    exact Or.inr (mem_iUnion.2 ⟨⟨F.index a.1, Fin.cast (F.size_eq a.1) a.2⟩, (1 / 2, t, 0),
      ⟨rfl, ht, rfl⟩, F.arc_eq a _ ⟨⟨by norm_num, by norm_num⟩, ht, by norm_num⟩⟩)

/-- Where an image is off the graph, so is the point. -/
theorem notMem_support_of_graphImage {P Q : Filling S φ} {i : P.bare.W → Q.bare.W}
    (F : P.GraphImage Q i) {w : P.bare.W} (hw : i w ∈ Q.graph.supportᶜ) :
    w ∈ P.graph.supportᶜ :=
  fun h => hw (mem_support_of_graphImage F h)

/-- **Images of graphs compose.** -/
theorem exists_graphImage_comp {P Q R : Filling S φ} {i : P.bare.W → Q.bare.W}
    {j : Q.bare.W → R.bare.W} (F : P.GraphImage Q i) (K : Q.GraphImage R j)
    {J : P.bare.W → R.bare.W} (hJ : ∀ w, J w = j (i w)) :
    ∃ H : P.GraphImage R J, H.index = K.index ∘ F.index := by
  refine ⟨{ index := K.index ∘ F.index
            index_injective := K.index_injective.comp F.index_injective
            size_eq := fun c => (F.size_eq c).trans (K.size_eq _)
            perm_eq := fun a => ?_
            coupon_eq := fun c p hp => ?_
            arc_eq := fun a p hp => ?_
            map_eq := fun w h h' => ?_
            arcTrack_eq := fun a s => ?_
            couponTrack_eq := fun c s => ?_
            colour_eq := fun a => ?_
            hom_eq := fun c => ?_ }, rfl⟩
  · let b : Q.graph.Arc := ⟨F.index a.1, Fin.cast (F.size_eq a.1) a.2⟩
    have hb : Q.graph.perm b =
        ⟨F.index (P.graph.perm a).1, Fin.cast (F.size_eq _) (P.graph.perm a).2⟩ := F.perm_eq a
    refine Eq.trans ?_ ((K.perm_eq b).trans ?_)
    · exact congrArg R.graph.perm (arc_ext rfl rfl)
    · exact arc_ext (congrArg (fun d : Q.graph.Arc => K.index d.1) hb)
        (congrArg (fun d : Q.graph.Arc => (d.2 : ℕ)) hb)
  · rw [Function.comp_apply, K.coupon_eq _ p hp, F.coupon_eq c p hp, hJ]
  · rw [hJ, ← F.arc_eq a p hp, ← K.arc_eq _ p hp]
    exact congrFun (congrArg R.graph.arc (arc_ext rfl rfl)) p
  · have hi : j (i w) ∈ R.graph.supportᶜ := hJ w ▸ h'
    have hq : i w ∈ Q.graph.supportᶜ := notMem_support_of_graphImage K hi
    refine Eq.trans ?_ ((K.map_eq (i w) hq hi).trans (F.map_eq w h hq))
    exact congrArg R.map (Subtype.ext (hJ w))
  · exact (congrArg (fun d => R.colouring.arcTrack d s) (arc_ext rfl rfl) :
      _ = R.colouring.arcTrack _ s).trans ((K.arcTrack_eq _ s).trans (F.arcTrack_eq a s))
  · exact (K.couponTrack_eq _ s).trans (F.couponTrack_eq c s)
  · exact (congrArg R.colouring.colour (arc_ext rfl rfl)).trans
      ((K.colour_eq _).trans (F.colour_eq a))
  · obtain ⟨f, f', hf⟩ := F.hom_eq c
    obtain ⟨g, g', hg⟩ := K.hom_eq (F.index c)
    refine ⟨g.trans f, f'.trans g', ?_⟩
    show R.colouring.hom (K.index (F.index c)) = _
    rw [hg, hf]
    simp

/-- **Images of the two graphs of a disjoint union along the restrictions of a map are an image
of the union along the map.** -/
theorem exists_graphImage_of_union {P₁ P₂ P Q : Filling S φ} {i₁ : P₁.bare.W → P.bare.W}
    {i₂ : P₂.bare.W → P.bare.W} (hi : IsCompl (range i₁) (range i₂))
    (F₁ : P₁.GraphImage P i₁) (F₂ : P₂.GraphImage P i₂)
    (hF : IsCompl (range F₁.index) (range F₂.index))
    {j₁ : P₁.bare.W → Q.bare.W} {j₂ : P₂.bare.W → Q.bare.W}
    (K₁ : P₁.GraphImage Q j₁) (K₂ : P₂.GraphImage Q j₂)
    (hK : Disjoint (range K₁.index) (range K₂.index))
    {J : P.bare.W → Q.bare.W} (h₁ : ∀ w, J (i₁ w) = j₁ w) (h₂ : ∀ w, J (i₂ w) = j₂ w) :
    ∃ H : P.GraphImage Q J, range H.index = range K₁.index ∪ range K₂.index := by
  have hbij : Function.Bijective (Sum.elim F₁.index F₂.index) := by
    refine ⟨F₁.index_injective.sumElim F₂.index_injective fun a b e =>
      disjoint_left.1 hF.disjoint ⟨a, rfl⟩ ⟨b, e.symm⟩, fun c => ?_⟩
    rcases (Set.ext_iff.1 hF.sup_eq_top c).2 trivial with ⟨m, rfl⟩ | ⟨m, rfl⟩
    exacts [⟨.inl m, rfl⟩, ⟨.inr m, rfl⟩]
  obtain ⟨idx, hinj, hidx₁, hidx₂, hrange⟩ : ∃ idx : Fin P.graph.coupons → Fin Q.graph.coupons,
      Function.Injective idx ∧ (∀ c, idx (F₁.index c) = K₁.index c) ∧
        (∀ c, idx (F₂.index c) = K₂.index c) ∧
        range idx = range K₁.index ∪ range K₂.index := by
    let e := Equiv.ofBijective _ hbij
    refine ⟨Sum.elim K₁.index K₂.index ∘ e.symm,
      (K₁.index_injective.sumElim K₂.index_injective fun a b h =>
        disjoint_left.1 hK ⟨a, rfl⟩ ⟨b, h.symm⟩).comp e.symm.injective,
      fun c => congrArg (Sum.elim K₁.index K₂.index) (e.symm_apply_apply (.inl c)),
      fun c => congrArg (Sum.elim K₁.index K₂.index) (e.symm_apply_apply (.inr c)), ?_⟩
    rw [range_comp, e.symm.surjective.range_eq, image_univ, Sum.elim_range]
  have hsize : ∀ c, P.graph.size c = Q.graph.size (idx c) := fun c => by
    obtain ⟨d | d, rfl⟩ := hbij.2 c
    · exact (F₁.size_eq d).symm.trans ((K₁.size_eq d).trans (congrArg Q.graph.size (hidx₁ d).symm))
    · exact (F₂.size_eq d).symm.trans ((K₂.size_eq d).trans (congrArg Q.graph.size (hidx₂ d).symm))
  have harc : ∀ a : P.graph.Arc,
      (∃ b : P₁.graph.Arc, a = ⟨F₁.index b.1, Fin.cast (F₁.size_eq b.1) b.2⟩ ∧
        (⟨idx a.1, Fin.cast (hsize a.1) a.2⟩ : Q.graph.Arc) =
          ⟨K₁.index b.1, Fin.cast (K₁.size_eq b.1) b.2⟩) ∨
      ∃ b : P₂.graph.Arc, a = ⟨F₂.index b.1, Fin.cast (F₂.size_eq b.1) b.2⟩ ∧
        (⟨idx a.1, Fin.cast (hsize a.1) a.2⟩ : Q.graph.Arc) =
          ⟨K₂.index b.1, Fin.cast (K₂.size_eq b.1) b.2⟩ := by
    rintro ⟨c, l⟩
    obtain ⟨d | d, rfl⟩ := hbij.2 c
    · exact Or.inl ⟨⟨d, Fin.cast (F₁.size_eq d).symm l⟩, arc_ext rfl rfl,
        arc_ext (hidx₁ d) rfl⟩
    · exact Or.inr ⟨⟨d, Fin.cast (F₂.size_eq d).symm l⟩, arc_ext rfl rfl,
        arc_ext (hidx₂ d) rfl⟩
  refine ⟨{ index := idx
            index_injective := hinj
            size_eq := hsize
            perm_eq := fun a => ?_
            coupon_eq := fun c p hp => ?_
            arc_eq := fun a p hp => ?_
            map_eq := fun w h h' => ?_
            arcTrack_eq := fun a s => ?_
            couponTrack_eq := fun c s => ?_
            colour_eq := fun a => ?_
            hom_eq := fun c => ?_ }, hrange⟩
  · rcases harc a with ⟨b, rfl, e⟩ | ⟨b, rfl, e⟩
    · rw [e, K₁.perm_eq b]
      refine (arc_ext ?_ ?_).symm
      · rw [F₁.perm_eq b]; exact hidx₁ _
      · show ((P.graph.perm _).2 : ℕ) = _
        rw [F₁.perm_eq b]; rfl
    · rw [e, K₂.perm_eq b]
      refine (arc_ext ?_ ?_).symm
      · rw [F₂.perm_eq b]; exact hidx₂ _
      · show ((P.graph.perm _).2 : ℕ) = _
        rw [F₂.perm_eq b]; rfl
  · obtain ⟨d | d, rfl⟩ := hbij.2 c
    · show Q.graph.coupon (idx (F₁.index d)) p = J (P.graph.coupon (F₁.index d) p)
      rw [hidx₁, K₁.coupon_eq d p hp, F₁.coupon_eq d p hp, h₁]
    · show Q.graph.coupon (idx (F₂.index d)) p = J (P.graph.coupon (F₂.index d) p)
      rw [hidx₂, K₂.coupon_eq d p hp, F₂.coupon_eq d p hp, h₂]
  · rcases harc a with ⟨b, rfl, e⟩ | ⟨b, rfl, e⟩
    · rw [e, K₁.arc_eq b p hp, F₁.arc_eq b p hp, h₁]
    · rw [e, K₂.arc_eq b p hp, F₂.arc_eq b p hp, h₂]
  · rcases (Set.ext_iff.1 hi.sup_eq_top w).2 trivial with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · have hv := notMem_support_of_graphImage F₁ h
      have hj : j₁ v ∈ Q.graph.supportᶜ := h₁ v ▸ h'
      rw [F₁.map_eq v hv h, ← K₁.map_eq v hv hj]
      exact congrArg Q.map (Subtype.ext (h₁ v))
    · have hv := notMem_support_of_graphImage F₂ h
      have hj : j₂ v ∈ Q.graph.supportᶜ := h₂ v ▸ h'
      rw [F₂.map_eq v hv h, ← K₂.map_eq v hv hj]
      exact congrArg Q.map (Subtype.ext (h₂ v))
  · rcases harc a with ⟨b, rfl, e⟩ | ⟨b, rfl, e⟩
    · refine Eq.trans ?_ ((K₁.arcTrack_eq b s).trans (F₁.arcTrack_eq b s).symm)
      exact congrArg (fun d => (Q.colouring.arcTrack d s : X)) e
    · refine Eq.trans ?_ ((K₂.arcTrack_eq b s).trans (F₂.arcTrack_eq b s).symm)
      exact congrArg (fun d => (Q.colouring.arcTrack d s : X)) e
  · obtain ⟨d | d, rfl⟩ := hbij.2 c
    · exact (congrArg (fun e => (Q.colouring.couponTrack e s : X)) (hidx₁ d)).trans
        ((K₁.couponTrack_eq d s).trans (F₁.couponTrack_eq d s).symm)
    · exact (congrArg (fun e => (Q.colouring.couponTrack e s : X)) (hidx₂ d)).trans
        ((K₂.couponTrack_eq d s).trans (F₂.couponTrack_eq d s).symm)
  · rcases harc a with ⟨b, rfl, e⟩ | ⟨b, rfl, e⟩
    · rw [e, K₁.colour_eq b, F₁.colour_eq b]
    · rw [e, K₂.colour_eq b, F₂.colour_eq b]
  · obtain ⟨d | d, rfl⟩ := hbij.2 c
    · change ∃ h h', Q.colouring.hom (idx (F₁.index d)) =
        eqToHom h ≫ P.colouring.hom (F₁.index d) ≫ eqToHom h'
      obtain ⟨f, f', hf⟩ := F₁.hom_eq d
      obtain ⟨g, g', hg⟩ := K₁.hom_eq d
      generalize idx (F₁.index d) = c', hidx₁ d = hc
      subst hc
      refine ⟨g.trans f.symm, f'.symm.trans g', ?_⟩
      rw [hf, hg]
      simp
    · change ∃ h h', Q.colouring.hom (idx (F₂.index d)) =
        eqToHom h ≫ P.colouring.hom (F₂.index d) ≫ eqToHom h'
      obtain ⟨f, f', hf⟩ := F₂.hom_eq d
      obtain ⟨g, g', hg⟩ := K₂.hom_eq d
      generalize idx (F₂.index d) = c', hidx₂ d = hc
      subst hc
      refine ⟨g.trans f.symm, f'.symm.trans g', ?_⟩
      rw [hf, hg]
      simp

end ShortProofs.SurgeryHQFT

end
