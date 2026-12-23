/-
Moving the bundle part of a fibred submanifold along an isotopy that keeps the pair.
-/
import Canon.AlgebraicTopology.NegEulerCharacteristic
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalFibred.Transport
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Manifold3.ProductDisc

/-!
# The bundle part along isotopies

An isotopy that keeps `P` can be run backwards, and its last stage carries interval bundle parts
to interval bundle parts, spanning families to spanning families and interiors into interiors.

## Main results

* `SkeinStructure.Guts.KeepsSet.symm`
* `SkeinStructure.Guts.image_intervalBundlePart`
* `SkeinStructure.Guts.spans_image`
-/

open Set Topology Manifold3
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P : Set X}

/-- An isotopy of a compact space that keeps a set, run stage by stage backwards. -/
theorem KeepsSet.symm [T2Space X] [CompactSpace X] {h : I → X ≃ₜ X} (hh : KeepsSet P h) :
    KeepsSet P fun t => (h t).symm := by
  let Φ : I × X ≃ I × X :=
    { toFun := fun p => (p.1, h p.1 p.2)
      invFun := fun p => (p.1, (h p.1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hc : Continuous Φ := continuous_fst.prodMk hh.1
  refine ⟨continuous_snd.comp (hc.continuous_symm_of_equiv_compact_to_t2 (f := Φ)), ?_, fun t => ?_⟩
  · show (h 0).symm = _
    rw [hh.2.1]
    rfl
  · show (h t).symm '' P = P
    conv_lhs => rw [← hh.2.2 t]
    exact (h t).toEquiv.symm_image_image P

/-- A homeomorphism of pairs carries the bundle part to the bundle part. -/
theorem image_intervalBundlePart {X' : Type*} [TopologicalSpace X'] {P' : Set X'} (e : X ≃ₜ X')
    (he : e '' P = P') (C : Set X) :
    intervalBundlePart P' (e '' C) = e '' intervalBundlePart P C := by
  have hsymm : e.symm '' P' = P := by
    conv_lhs => rw [← he]
    exact e.toEquiv.symm_image_image P
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  constructor
  · rintro ⟨hy, hb⟩
    have hxC := (e.injective.mem_set_image).1 hy
    refine mem_image_of_mem _ ⟨hxC, ?_⟩
    rw [← e.image_connectedComponentIn hxC] at hb
    have h := isIntervalBundlePiece_image e.symm hsymm hb
    rwa [show e.symm '' (e '' connectedComponentIn C x) = connectedComponentIn C x from
      e.toEquiv.symm_image_image _] at h
  · rintro ⟨x', ⟨hx, hb⟩, hxx⟩
    obtain rfl := e.injective hxx
    refine ⟨mem_image_of_mem _ hx, ?_⟩
    rw [← e.image_connectedComponentIn hx]
    exact isIntervalBundlePiece_image e he hb

/-- A homeomorphism keeping `P` carries a spanning family to a spanning family. -/
theorem spans_image (e : X ≃ₜ X) (he : e '' P = P) {B : Set X} {E : Finset (Set X)}
    (h : Spans P B E) :
    Spans P (e '' B) (E.map ⟨Set.image e, image_injective.2 e.injective⟩) := by
  obtain ⟨hQ, hd, c, hc, hcB, hc0, hcP, hcomp⟩ := h
  have hmem : ∀ x, e x ∈ P ↔ x ∈ P := fun x => by
    conv_lhs => rw [← he]
    exact e.injective.mem_set_image
  set E' := E.map ⟨Set.image e, image_injective.2 e.injective⟩
  have hU : (⋃ Q ∈ E', Q) = e '' ⋃ Q ∈ E, Q := by
    simp [E', image_iUnion]
  let φ : ↥(⋃ Q ∈ E', Q) ≃ₜ ↥(⋃ Q ∈ E, Q) := (Homeomorph.setCongr hU).trans (e.image _).symm
  have hφ : ∀ x, e (φ x : X) = (x : X) := fun x =>
    congrArg Subtype.val ((e.image (⋃ Q ∈ E, Q)).apply_symm_apply (Homeomorph.setCongr hU x))
  let c' : ↥(⋃ Q ∈ E', Q) × ℝ → X := fun p => e (c (φ p.1, p.2))
  have himage : c' '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} = e '' (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, mem_image_of_mem c (show (φ p.1, p.2) ∈ {q | q.2 ∈ Ioo (-1 : ℝ) 1} from hp), rfl⟩
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨(φ.symm p.1, p.2), hp, by simp [c']⟩
  refine ⟨?_, ?_, c', e.isOpenEmbedding.comp
    (hc.comp (φ.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding), ?_, fun x => ?_, fun x t => ?_, ?_⟩
  · simp only [E', Finset.mem_map, forall_exists_index, and_imp]
    rintro _ Q hQE rfl
    exact ⟨isEssentialProductDisc_image e he (hQ Q hQE).1, image_mono (hQ Q hQE).2⟩
  · rintro _ hQ' _ hR' hne
    obtain ⟨Q, hQE, rfl⟩ := Finset.mem_map.1 hQ'
    obtain ⟨R, hRE, rfl⟩ := Finset.mem_map.1 hR'
    exact disjoint_image_of_injective e.injective (hd hQE hRE fun h => hne (h ▸ rfl))
  · rintro _ ⟨p, rfl⟩
    exact mem_image_of_mem e (hcB (mem_range_self _))
  · show e (c (φ x, 0)) = x
    rw [hc0, hφ]
  · show e (c (φ x, t)) ∈ P ↔ _
    rw [hmem, hcP, ← hφ x, hmem]
  · rw [himage, ← image_sdiff e.injective]
    rintro _ ⟨y, hy, rfl⟩
    rw [← e.image_connectedComponentIn hy]
    rcases hcomp y hy with ⟨g, hg, hr, hP⟩ | ⟨hI, ⟨f⟩⟩
    · exact Or.inl ⟨e ∘ g, e.isEmbedding.comp hg, by rw [range_comp, hr],
        fun p => (hmem _).trans (hP p)⟩
    · exact Or.inr ⟨isIntervalBundlePiece_image e he hI, ⟨(e.image _).symm.trans f⟩⟩

/-- No discs span the empty set. -/
theorem spans_empty (P : Set X) : Spans P ∅ (∅ : Finset (Set X)) := by
  have : IsEmpty ↥(⋃ Q ∈ (∅ : Finset (Set X)), Q) := ⟨fun x => by simpa using x.2⟩
  refine ⟨by simp, by simp, fun p => isEmptyElim p, ⟨IsEmbedding.of_subsingleton _, ?_⟩, ?_,
    isEmptyElim, fun x => isEmptyElim x, fun y hy => absurd hy.1 (notMem_empty y)⟩
  · simp [range_eq_empty]
  · simp [range_eq_empty]

/-- That the bundle components of negative Euler characteristic meet the parabolic part holds
also of the image under a homeomorphism keeping `P`. -/
theorem inter_parabolic_nonempty_image {X : Type} [TopologicalSpace X] {P C : Set X} (e : X ≃ₜ X)
    (he : e '' P = P) (h : ∀ x ∈ intervalBundlePart P C,
      AlgebraicTopology.eulerCharacteristic ↥(connectedComponentIn C x) < 0 →
        (connectedComponentIn C x ∩ parabolic P).Nonempty) :
    ∀ x ∈ intervalBundlePart P (e '' C),
      AlgebraicTopology.eulerCharacteristic ↥(connectedComponentIn (e '' C) x) < 0 →
        (connectedComponentIn (e '' C) x ∩ parabolic P).Nonempty := by
  intro x hx hneg
  obtain ⟨x₀, hx₀, rfl⟩ := (image_intervalBundlePart e he C).subset hx
  rw [← e.image_connectedComponentIn hx₀.1] at hneg ⊢
  rw [← AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph (e.image _)] at hneg
  obtain ⟨y, hy, hy'⟩ := h x₀ hx₀ hneg
  exact ⟨e y, mem_image_of_mem _ hy,
    (image_parabolic_homeomorph e he).subset (mem_image_of_mem _ hy')⟩

/-- What lies in the interior of a set is carried into the interior of a set containing the image
of that set. -/
theorem image_subset_interior (e : X ≃ₜ X) {A C₀ C : Set X} (hA : A ⊆ interior C₀)
    (hC : e '' C₀ ⊆ C) : e '' A ⊆ interior C :=
  (image_mono hA).trans ((e.image_interior C₀).trans_subset (interior_mono hC))

end SkeinStructure.Guts

end
