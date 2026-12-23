import Canon.Geometry.Manifold.OrientedFace
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.OutwardMap
import Canon.Manifold.OrientedBoundary

/-!
# Oriented faces of manifolds with corners

## Main results

* `ComplementaryLemmas.OrientedFace.isBoundary_iff`: an oriented face that is the whole boundary is the
  oriented boundary, and conversely.
* `ComplementaryLemmas.OrientedFace.isBoundary_sum`: two disjoint faces that are the whole boundary make up
  an oriented boundary.
* `ComplementaryLemmas.OrientedFace.toFun_eq_iff`: at an interior point of a face, two orientations of the
  manifold agree exactly when the two orientations of the face that belong to them do.
-/

open Function Manifold Module Set Topology
open scoped ContDiff Manifold

namespace ComplementaryLemmas.OrientedFace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {W : Type*} [TopologicalSpace W] [ChartedSpace H' W]
  [IsManifold J 1 W]

/-- A smooth map makes a manifold the oriented boundary of another one exactly when it embeds the
manifold as an oriented face that is the whole boundary. -/
theorem isBoundary_iff [IsManifold I 1 N] {oN : Manifold.Orientation I N}
    {oW : Manifold.Orientation J W} {j : N → W} (hj : ContMDiff I J ∞ j) :
    oN.IsBoundary j oW ↔
      IsOrientedFace I oN.toFun univ j oW ∧ IsEmbedding j ∧ range j = J.boundary W := by
  simp only [IsOrientedFace, Orientation.IsBoundary, contMDiffOn_univ, mfderivWithin_univ,
    mem_univ, true_imp_iff]
  constructor
  · rintro ⟨-, h2, h3, h4, h5⟩
    exact ⟨⟨hj, fun x _ ↦ h3 ▸ mem_range_self x, h4, h5⟩, h2, h3⟩
  · rintro ⟨⟨-, -, h4, h5⟩, h2, h3⟩
    exact ⟨hj.of_le (by exact_mod_cast le_top), h2, h3, h4, h5⟩

/-- Two oriented faces are together an oriented face. -/
theorem sumElim [IsManifold I 1 N] {N' : Type*} [TopologicalSpace N'] [ChartedSpace H N']
    [IsManifold I 1 N'] {oN : Manifold.Orientation I N} {oN' : Manifold.Orientation I N'}
    {oW : Manifold.Orientation J W} {j : N → W} {j' : N' → W}
    (h : IsOrientedFace I oN.toFun univ j oW) (h' : IsOrientedFace I oN'.toFun univ j' oW) :
    IsOrientedFace I (oN.sum oN').toFun univ (Sum.elim j j') oW := by
  have hl (x : N) : mfderivWithin I J (Sum.elim j j') univ (Sum.inl x : N ⊕ N') =
      mfderivWithin I J j univ x := by
    simp only [mfderivWithin_univ]
    exact (mfderiv_comp_inl (Sum.elim j j') x).symm
  have hr (x : N') : mfderivWithin I J (Sum.elim j j') univ (Sum.inr x : N ⊕ N') =
      mfderivWithin I J j' univ x := by
    simp only [mfderivWithin_univ]
    exact (mfderiv_comp_inr (Sum.elim j j') x).symm
  refine ⟨((contMDiffOn_univ.1 h.1).sumElim (contMDiffOn_univ.1 h'.1)).contMDiffOn, ?_, ?_,
    h.2.2.2.choose, ?_⟩
  · rintro (x | x) -
    exacts [h.2.1 trivial, h'.2.1 trivial]
  · rintro (x | x) -
    · exact (congrArg (fun f : E →L[ℝ] E' ↦ Injective f) (hl x)).mpr (h.2.2.1 x trivial)
    · exact (congrArg (fun f : E →L[ℝ] E' ↦ Injective f) (hr x)).mpr (h'.2.2.1 x trivial)
  · rintro (x | x) - b c hc hb
    · exact h.2.2.2.choose_spec x trivial b c hc fun i ↦
        (hb i).trans (congrArg (fun f : E →L[ℝ] E' ↦ f (b i)) (hl x))
    · exact h'.2.2.2.choose_spec x trivial b c hc fun i ↦
        (hb i).trans (congrArg (fun f : E →L[ℝ] E' ↦ f (b i)) (hr x))

/-- Two closed manifolds that are disjoint oriented faces, together the whole boundary, make up an
oriented boundary. -/
theorem isBoundary_sum [IsManifold I 1 N] [CompactSpace N] [T2Space W] {N' : Type*}
    [TopologicalSpace N'] [ChartedSpace H N'] [IsManifold I 1 N'] [CompactSpace N']
    {oN : Manifold.Orientation I N} {oN' : Manifold.Orientation I N'}
    {oW : Manifold.Orientation J W} {j : N → W} {j' : N' → W}
    (h : IsOrientedFace I oN.toFun univ j oW) (h' : IsOrientedFace I oN'.toFun univ j' oW)
    (hj : Injective j) (hj' : Injective j') (hd : Disjoint (range j) (range j'))
    (hr : range j ∪ range j' = J.boundary W) : (oN.sum oN').IsBoundary (Sum.elim j j') oW := by
  have hs := (contMDiffOn_univ.1 h.1).sumElim (contMDiffOn_univ.1 h'.1)
  refine (isBoundary_iff hs).2 ⟨sumElim h h', ?_, by rw [Set.Sum.elim_range, hr]⟩
  refine (hs.continuous.isClosedEmbedding ?_).isEmbedding
  exact hj.sumElim hj' fun a b hab ↦ Set.disjoint_left.1 hd ⟨a, rfl⟩ ⟨b, hab.symm⟩

/-- Two orientations agree exactly when both or neither are that of a given basis. -/
theorem eq_iff_basis_orientation {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (b : Basis (Fin n) ℝ V) (o o' : _root_.Orientation ℝ V (Fin n)) :
    o = o' ↔ (b.orientation = o ↔ b.orientation = o') := by
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  by_cases ho : b.orientation = o
  · rw [← ho, ← h.1 ho]
  · rw [(b.orientation_ne_iff_eq_neg _).1 (Ne.symm ho),
      (b.orientation_ne_iff_eq_neg _).1 (Ne.symm (mt h.2 ho))]

/-- At an interior point of a face, two orientations of the manifold agree exactly when the two
orientations of the face that belong to them do. -/
theorem toFun_eq_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {oN oN' : ∀ x : N, _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))} {A : Set N}
    {j : N → W} {oW oW' : Manifold.Orientation J W} (h : IsOrientedFace I oN A j oW)
    (h' : IsOrientedFace I oN' A j oW') {x : N} (hx : I.IsInteriorPoint x) (hA : A ∈ 𝓝 x) :
    oN x = oN' x ↔ oW.toFun (j x) = oW'.toFun (j x) := by
  obtain ⟨hj, hb, hinj, hd, hor⟩ := h
  obtain ⟨-, -, -, hd', hor'⟩ := h'
  have hxA := mem_of_mem_nhds hA
  let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := Module.finBasis ℝ E
  have hinj' := hinj x hxA
  rw [mfderivWithin_of_mem_nhds hA] at hinj'
  obtain ⟨c, hc0, hci⟩ := exists_outward_basis (((hj x hxA).contMDiffAt hA).mdifferentiableAt
    (by simp)) hx (hb hxA) hinj' hd b
  have hci' : ∀ i, c (Fin.cast hd i.succ) = mfderivWithin I J j A x (b i) := fun i ↦ by
    rw [mfderivWithin_of_mem_nhds hA, hci]
  rw [eq_iff_basis_orientation b, eq_iff_basis_orientation c, hor x hxA b c hc0 hci',
    hor' x hxA b c hc0 hci']

end ComplementaryLemmas.OrientedFace
