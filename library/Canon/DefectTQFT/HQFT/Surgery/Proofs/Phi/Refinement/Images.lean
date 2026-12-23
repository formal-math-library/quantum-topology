/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.GluingData.Images

/-!
# Images of graphs lifted and descended

An image of a graph that lies in the injective image of a second graph is the composite of an
image in the latter, and an image descends along an image that meets every coupon.

## Main results

* `ShortProofs.SurgeryHQFT.exists_graphImage_lift`: images factor through injective images.
* `ShortProofs.SurgeryHQFT.exists_graphImage_descend`: images descend along full images.
-/

open Set CategoryTheory TensorCat DefectTQFT FieldTheoryResults.SurgeryHQFT

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **An image inside an injective image of a second graph factors through it.** -/
theorem exists_graphImage_lift {P Q R : Filling S φ} {i : P.bare.W → Q.bare.W}
    {j : Q.bare.W → R.bare.W} {J : P.bare.W → R.bare.W} (K : P.GraphImage R J)
    (F : Q.GraphImage R j) (hsub : range K.index ⊆ range F.index)
    (hoff : ∀ w ∈ Q.graph.supportᶜ, j w ∈ R.graph.supportᶜ)
    (hj : Function.Injective j) (hJ : ∀ w, J w = j (i w)) :
    ∃ H : P.GraphImage Q i, ∀ c, F.index (H.index c) = K.index c := by
  choose idx hidx using fun c => hsub ⟨c, rfl⟩
  have hinj : Function.Injective idx := fun c c' h =>
    K.index_injective ((hidx c).symm.trans ((congrArg F.index h).trans (hidx c')))
  have hsize : ∀ c, P.graph.size c = Q.graph.size (idx c) := fun c =>
    (K.size_eq c).trans ((congrArg R.graph.size (hidx c).symm).trans (F.size_eq _).symm)
  have harc : ∀ a : P.graph.Arc, (⟨F.index (idx a.1),
      Fin.cast (F.size_eq _) (Fin.cast (hsize a.1) a.2)⟩ : R.graph.Arc) =
        ⟨K.index a.1, Fin.cast (K.size_eq a.1) a.2⟩ := fun a => arc_ext (hidx a.1) rfl
  have hcast : ∀ a b : Q.graph.Arc,
      (⟨F.index a.1, Fin.cast (F.size_eq _) a.2⟩ : R.graph.Arc) =
        ⟨F.index b.1, Fin.cast (F.size_eq _) b.2⟩ → a = b := fun a b h =>
    arc_ext (F.index_injective (congrArg (fun d : R.graph.Arc => d.1) h))
      (congrArg (fun d : R.graph.Arc => (d.2 : ℕ)) h)
  refine ⟨{ index := idx
            index_injective := hinj
            size_eq := hsize
            perm_eq := fun a => hcast _ _ ?_
            coupon_eq := fun c p hp => hj ?_
            arc_eq := fun a p hp => hj ?_
            map_eq := fun w h h' => ?_
            arcTrack_eq := fun a s => ?_
            couponTrack_eq := fun c s => ?_
            colour_eq := fun a => ?_
            hom_eq := fun c => ?_ }, hidx⟩
  · refine (F.perm_eq _).symm.trans ((congrArg R.graph.perm (harc a)).trans ((K.perm_eq a).trans ?_))
    exact (harc _).symm
  · rw [← F.coupon_eq _ p hp, hidx, K.coupon_eq c p hp, hJ]
  · rw [← F.arc_eq _ p hp, harc, K.arc_eq a p hp, hJ]
  · have hR : J w ∈ R.graph.supportᶜ := (hJ w).symm ▸ hoff _ h'
    refine ((F.map_eq (i w) h' (hoff _ h')).symm.trans ?_).trans (K.map_eq w h hR)
    exact congrArg R.map (Subtype.ext (hJ w).symm)
  · refine (F.arcTrack_eq _ s).symm.trans (Eq.trans ?_ (K.arcTrack_eq a s))
    exact congrArg (fun d => (R.colouring.arcTrack d s : X)) (harc a)
  · refine (F.couponTrack_eq _ s).symm.trans (Eq.trans ?_ (K.couponTrack_eq c s))
    exact congrArg (fun d => (R.colouring.couponTrack d s : X)) (hidx c)
  · refine (F.colour_eq _).symm.trans (Eq.trans ?_ (K.colour_eq a))
    exact congrArg R.colouring.colour (harc a)
  · have hK := K.hom_eq c
    rw [← hidx c] at hK
    obtain ⟨p, q, hpq⟩ := F.hom_eq (idx c)
    obtain ⟨p', q', hpq'⟩ := hK
    refine ⟨p.symm.trans p', q'.trans q.symm, ?_⟩
    rw [← cancel_epi (eqToHom p), ← cancel_mono (eqToHom q), Category.assoc, ← hpq, hpq']
    simp

/-- **An image descends along an image that meets every coupon**, if the maps agree. -/
theorem exists_graphImage_descend {P Q R : Filling S φ} {i : P.bare.W → Q.bare.W}
    {J₀ : P.bare.W → R.bare.W} {J : Q.bare.W → R.bare.W} (F : P.GraphImage Q i)
    (hF : Function.Bijective F.index) (K : P.GraphImage R J₀) (hJ : ∀ w, J (i w) = J₀ w)
    (hmap : ∀ w h h', R.map ⟨J w, h'⟩ = Q.map ⟨w, h⟩) :
    ∃ H : Q.GraphImage R J, ∀ c, H.index (F.index c) = K.index c := by
  let e := Equiv.ofBijective _ hF
  obtain ⟨idx, hinj, hidx⟩ : ∃ idx : Fin Q.graph.coupons → Fin R.graph.coupons,
      Function.Injective idx ∧ ∀ c, idx (F.index c) = K.index c :=
    ⟨K.index ∘ e.symm, K.index_injective.comp e.symm.injective,
      fun c => congrArg K.index (e.symm_apply_apply c)⟩
  have hsize : ∀ c, Q.graph.size c = R.graph.size (idx c) := fun c => by
    obtain ⟨d, rfl⟩ := hF.2 c
    exact (F.size_eq d).symm.trans ((K.size_eq d).trans (congrArg R.graph.size (hidx d).symm))
  have harc : ∀ a : Q.graph.Arc, ∃ b : P.graph.Arc,
      a = ⟨F.index b.1, Fin.cast (F.size_eq b.1) b.2⟩ ∧
        (⟨idx a.1, Fin.cast (hsize a.1) a.2⟩ : R.graph.Arc) =
          ⟨K.index b.1, Fin.cast (K.size_eq b.1) b.2⟩ := by
    rintro ⟨c, l⟩
    obtain ⟨d, rfl⟩ := hF.2 c
    exact ⟨⟨d, Fin.cast (F.size_eq d).symm l⟩, arc_ext rfl rfl, arc_ext (hidx d) rfl⟩
  refine ⟨{ index := idx
            index_injective := hinj
            size_eq := hsize
            perm_eq := fun a => ?_
            coupon_eq := fun c p hp => ?_
            arc_eq := fun a p hp => ?_
            map_eq := hmap
            arcTrack_eq := fun a s => ?_
            couponTrack_eq := fun c s => ?_
            colour_eq := fun a => ?_
            hom_eq := fun c => ?_ }, hidx⟩
  · obtain ⟨b, rfl, e'⟩ := harc a
    rw [e', K.perm_eq b]
    refine (arc_ext ?_ ?_).symm
    · rw [F.perm_eq b]; exact hidx _
    · show ((Q.graph.perm _).2 : ℕ) = _
      rw [F.perm_eq b]; rfl
  · obtain ⟨d, rfl⟩ := hF.2 c
    rw [hidx, K.coupon_eq d p hp, F.coupon_eq d p hp, hJ]
  · obtain ⟨b, rfl, e'⟩ := harc a
    rw [e', K.arc_eq b p hp, F.arc_eq b p hp, hJ]
  · obtain ⟨b, rfl, e'⟩ := harc a
    refine Eq.trans ?_ ((K.arcTrack_eq b s).trans (F.arcTrack_eq b s).symm)
    exact congrArg (fun d => (R.colouring.arcTrack d s : X)) e'
  · obtain ⟨d, rfl⟩ := hF.2 c
    exact (congrArg (fun d => (R.colouring.couponTrack d s : X)) (hidx d)).trans
      ((K.couponTrack_eq d s).trans (F.couponTrack_eq d s).symm)
  · obtain ⟨b, rfl, e'⟩ := harc a
    rw [e', K.colour_eq b, F.colour_eq b]
  · obtain ⟨d, rfl⟩ := hF.2 c
    obtain ⟨f, f', hf⟩ := F.hom_eq d
    obtain ⟨g, g', hg⟩ := K.hom_eq d
    generalize idx (F.index d) = c', hidx d = hc
    subst hc
    refine ⟨g.trans f.symm, f'.symm.trans g', ?_⟩
    rw [hf, hg]
    simp

end ShortProofs.SurgeryHQFT

end
