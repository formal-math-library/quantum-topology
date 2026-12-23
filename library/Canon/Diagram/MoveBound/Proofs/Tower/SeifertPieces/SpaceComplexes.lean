/-
Complexes of boundedly many simplices of space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandStages
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Triangulated
import Canon.Lemmas.LowDimensionalTopology.Tower.ConedRefinement
import Canon.Lemmas.LowDimensionalTopology.Tower.InversePieces
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedronImage
import Canon.Lemmas.LowDimensionalTopology.Tower.TetrahedronList

/-!
# Complexes in space

Two complexes with one union have a common refinement, the image of one under a map affine on its
simplices is one, and a complex of the frontier of a piece is numbered as a list, carried along a
map to the frontier of another piece.

## Main definitions

* `LowDimensionalTopology.Tower.IsSpaceComplex`: a complex of boundedly many simplices of space.

## Main results

* `LowDimensionalTopology.Tower.IsSpaceComplex.exists_refinement`: the common refinement of two complexes.
* `LowDimensionalTopology.Tower.exists_frontierRelabelling`: lists that correspond on the frontiers.
-/

open Set Function Diagram NormalSurfaces NormalSurfaces.Conjugacy
open Manifold3 (tetrahedraSpace)

noncomputable section

namespace LowDimensionalTopology.Tower

open scoped Classical in
/-- At most `n` simplices of space that make a complex with union `Z`. -/
structure IsSpaceComplex (n : ℕ) (A : Finset (Finset (EuclideanSpace ℝ (Fin 3))))
    (Z : Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  card_le : A.card ≤ n
  simplex : ∀ s ∈ A, s.Nonempty ∧ s.card ≤ 4 ∧
    AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)) ∧ ∀ u ⊆ s, u.Nonempty → u ∈ A
  inter : ∀ s ∈ A, ∀ u ∈ A,
    convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
        convexHull ℝ (u : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u)
  union_eq : Z = ⋃ s ∈ A, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))

namespace IsSpaceComplex

variable {n m : ℕ} {A B : Finset (Finset (EuclideanSpace ℝ (Fin 3)))}
    {Z : Set (EuclideanSpace ℝ (Fin 3))}

/-- The simplices lie in the union. -/
theorem hull_subset (hA : IsSpaceComplex n A Z) {s : Finset (EuclideanSpace ℝ (Fin 3))}
    (hs : s ∈ A) :
    convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Z :=
  hA.union_eq ▸ subset_iUnion₂_of_subset s hs subset_rfl

open scoped Classical in
/-- Two complexes with one union have a common refinement. -/
theorem exists_refinement (hA : IsSpaceComplex n A Z) (hB : IsSpaceComplex m B Z) :
    ∃ C, IsSpaceComplex ((128 * (n + m) + 2) ^ 12) C Z ∧ ∀ s ∈ C,
      (∃ a ∈ A, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ convexHull ℝ
          (a : Set (EuclideanSpace ℝ (Fin 3)))) ∧
        ∃ b ∈ B, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ convexHull ℝ
            (b : Set (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨C, hcard, hC, hglue, hun, hhull, -⟩ := exists_complex_of_hulls (J := ↥(A ∪ B)) (d := 4)
    (fun j => j.1) (fun j => (Finset.mem_union.1 j.2).elim (fun h => (hA.simplex _ h).2.1)
      fun h => (hB.simplex _ h).2.1) (fun i : Fin 0 => i.elim0)
  have hZ : Z = ⋃ j : ↥(A ∪ B), convexHull ℝ ((j : Finset (EuclideanSpace ℝ (Fin 3))) : Set
      (EuclideanSpace ℝ (Fin 3))) := by
    refine subset_antisymm (fun x hx => ?_) (iUnion_subset fun j =>
      (Finset.mem_union.1 j.2).elim hA.hull_subset hB.hull_subset)
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (hA.union_eq.subset hx)
    exact mem_iUnion.2 ⟨⟨s, Finset.mem_union_left _ hs⟩, hxs⟩
  refine ⟨C, ⟨hcard.trans ?_, fun s hs => ?_, hglue, hZ.trans hun⟩, fun s hs => ?_⟩
  · have := Finset.card_union_le A B
    have := hA.card_le
    have := hB.card_le
    simp only [Fintype.card_fin, Fintype.card_coe, finrank_euclideanSpace]
    rw [show (12 : ℕ) = 3 * 4 from rfl, pow_mul]
    refine Nat.pow_le_pow_left ((Nat.add_le_add_right (Nat.pow_le_pow_left
      (?_ : _ ≤ 128 * (n + m) + 1) 3) 1).trans
      (Nat.pow_lt_pow_left (Nat.lt_succ_self _) three_ne_zero)) 4
    omega
  · obtain ⟨hne, hc4, hind, hdown, -⟩ := hC s hs
    exact ⟨hne, by simpa using hc4, hind, hdown⟩
  · have hind : ∀ s ∈ C, AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)) := fun s hs =>
        (hC s hs).2.2.1
    have hcZ : vertexCentre s ∈ Z := hZ.trans hun |>.symm.subset
      (mem_iUnion₂.2 ⟨s, hs, vertexCentre_mem (hC s hs).1⟩)
    have key : ∀ D : Finset (Finset (EuclideanSpace ℝ (Fin 3))), D ⊆ A ∪ B → Z = ⋃ a ∈ D,
        convexHull ℝ (a : Set (EuclideanSpace ℝ (Fin 3))) →
        ∃ a ∈ D, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ convexHull ℝ
            (a : Set (EuclideanSpace ℝ (Fin 3))) := by
      intro D hD hDZ
      obtain ⟨a, ha, hca⟩ := mem_iUnion₂.1 (hDZ.subset hcZ)
      obtain ⟨s', hs', hsub, hcs'⟩ := hhull ⟨a, hD ha⟩ _ hca
      exact ⟨a, ha, (convexHull_mono (Finset.coe_subset.2
        (subset_of_vertexCentre_mem hind hglue hs (hC s hs).1 hs' hcs'))).trans hsub⟩
    exact ⟨key A Finset.subset_union_left hA.union_eq,
      key B Finset.subset_union_right hB.union_eq⟩

open scoped Classical in
/-- A map affine on the simplices and one to one carries a complex to one. -/
theorem image (hA : IsSpaceComplex n A Z) {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hinj : InjOn g Z)
    (haff : ∀ s ∈ A, ∃ φ : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3), EqOn g φ
        (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))) :
    IsSpaceComplex n (A.image (Finset.image g)) (g '' Z) ∧
      ∀ s ∈ A, convexHull ℝ ((s.image g : Finset (EuclideanSpace ℝ (Fin 3))) : Set
          (EuclideanSpace ℝ (Fin 3))) =
        g '' convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hhull : ∀ s ∈ A, convexHull ℝ ((s.image g : Finset (EuclideanSpace ℝ (Fin 3))) : Set
      (EuclideanSpace ℝ (Fin 3))) =
      g '' convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) := fun s hs => by
    obtain ⟨φ, hφ⟩ := haff s hs
    rw [hφ.image_eq, φ.image_convexHull, Finset.coe_image,
      (hφ.mono (subset_convexHull ℝ _)).image_eq]
  refine ⟨⟨Finset.card_image_le.trans hA.card_le, fun s' hs' => ?_, fun s' hs' u' hu' => ?_, ?_⟩,
    hhull⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hs'
    obtain ⟨hne, hc4, hind, hdown⟩ := hA.simplex s hs
    refine ⟨hne.image g, Finset.card_image_le.trans hc4, ?_, fun u hu hune => ?_⟩
    · obtain ⟨φ, hφ⟩ := haff s hs
      have hφinj : InjOn φ (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) :=
        hφ.injOn_iff.1 (hinj.mono (hA.hull_subset hs))
      obtain ⟨ψ, hψ⟩ := exists_affine_leftInverse (convex_convexHull ℝ _) φ hφinj
      refine AffineIndependent.of_comp ψ ?_
      have hmem : ∀ y : ↥(s.image g), ψ y ∈ s := fun y => by
        obtain ⟨v, hv, hvy⟩ := Finset.mem_image.1 y.2
        rwa [← hvy, hφ (subset_convexHull ℝ _ hv), hψ v (subset_convexHull ℝ _ hv)]
      refine hind.comp_embedding ⟨fun y : ↥(s.image g) => (⟨ψ y, hmem y⟩ : s), fun y y' e => ?_⟩
      obtain ⟨v, hv, hvy⟩ := Finset.mem_image.1 y.2
      obtain ⟨v', hv', hvy'⟩ := Finset.mem_image.1 y'.2
      have e' : ψ y = ψ y' := congrArg Subtype.val e
      rw [← hvy, ← hvy', hφ (subset_convexHull ℝ _ hv), hφ (subset_convexHull ℝ _ hv'),
        hψ v (subset_convexHull ℝ _ hv), hψ v' (subset_convexHull ℝ _ hv')] at e'
      exact Subtype.ext (by rw [← hvy, ← hvy', e'])
    · obtain ⟨u', hu', rfl⟩ := Finset.subset_image_iff.1 hu
      exact Finset.mem_image_of_mem _ (hdown u' hu' (Finset.image_nonempty.1 hune))
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hs'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hu'
    rw [hhull s hs, hhull u hu, ← hinj.image_inter (hA.hull_subset hs) (hA.hull_subset hu)]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨φ, hφ⟩ := haff s hs
    rw [hφ hx.1]
    refine convexHull_mono ?_ (φ.image_convexHull ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u) ▸
      mem_image_of_mem φ (hA.inter s hs u hu hx))
    rintro _ ⟨v, hv, rfl⟩
    rw [← hφ (subset_convexHull ℝ _ hv.1)]
    simp only [Finset.coe_image]
    exact ⟨mem_image_of_mem g hv.1, mem_image_of_mem g hv.2⟩
  · rw [hA.union_eq, image_iUnion₂, Finset.set_biUnion_finset_image]
    exact iUnion₂_congr fun s hs => (hhull s hs).symm

end IsSpaceComplex

open scoped Classical in
/-- The frontier of a polyhedron is the union of some simplices of a complex of the polyhedron. -/
theorem IsPolyhedronWith.exists_frontierComplex {t : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    (hX : IsPolyhedronWith t X) : ∃ T A, IsSpaceComplex ((128 * t + 4) ^ 12) T X ∧
      IsSpaceComplex ((128 * t + 4) ^ 12) A (frontier X) ∧ A ⊆ T := by
  obtain ⟨T, hcard, hT, hglue, hun, hfr⟩ := hX.exists_complex_affine
    (hasPiecesOn_affine (AffineMap.const ℝ (EuclideanSpace ℝ (Fin 3))
        (0 : ℝ)) _) continuous_const.continuousOn
  have hT' : IsSpaceComplex ((128 * t + 4) ^ 12) T X :=
    ⟨hcard.trans (le_of_eq (by simp)), fun s hs => ⟨(hT s hs).1, (hT s hs).2.1, (hT s hs).2.2.1,
      (hT s hs).2.2.2.1⟩, hglue, hun⟩
  refine ⟨T, T.filter fun s : Finset (EuclideanSpace ℝ (Fin 3)) => convexHull ℝ
      (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ frontier X, hT',
    ⟨(Finset.card_filter_le _ _).trans hT'.card_le, fun s hs => ?_, fun s hs u hu =>
      hglue s (Finset.filter_subset _ _ hs) u (Finset.filter_subset _ _ hu), ?_⟩,
    Finset.filter_subset _ _⟩
  · obtain ⟨hsT, hsub⟩ := Finset.mem_filter.1 hs
    obtain ⟨hne, h4, hind, hdown⟩ := hT'.simplex s hsT
    exact ⟨hne, h4, hind, fun u hu hune => Finset.mem_filter.2
      ⟨hdown u hu hune, (convexHull_mono (Finset.coe_subset.2 hu)).trans hsub⟩⟩
  · refine subset_antisymm (fun x hx => ?_) (iUnion₂_subset fun s hs => (Finset.mem_filter.1 hs).2)
    obtain ⟨s, hs, hsub, hxs⟩ := hfr x hx
    exact mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨hs, hsub⟩, hxs⟩

/-- An affine map takes a combination to the combination of the values. -/
theorem AffineMap.apply_sum_smul {V W ι : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (φ : V →ᵃ[ℝ] W) (s : Finset ι) (w : ι → ℝ) (x : ι → V)
    (h : ∑ i ∈ s, w i = 1) : φ (∑ i ∈ s, w i • x i) = ∑ i ∈ s, w i • φ (x i) := by
  have hd : ∀ y, φ y = φ.linear y + φ 0 := fun y => congrFun φ.decomp y
  rw [hd]
  simp only [map_sum, map_smul]
  conv_rhs => enter [2, i]; rw [hd, smul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, h, one_smul]

open scoped Classical in
/-- A complex of a piece of space with a subcomplex on the frontier, as a list of tetrahedra whose
frontier faces are the simplices of the subcomplex. -/
theorem IsSpaceComplex.exists_list {n m : ℕ} {T B : Finset (Finset (EuclideanSpace ℝ (Fin 3)))}
    {X : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : IsSpaceComplex n T X) (hB : IsSpaceComplex m B (frontier X)) (hBT : B ⊆ T)
    (hreg : X ⊆ closure (interior X)) :
    ∃ (d : ℕ × List (List ℕ)) (P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)),
      IsBandTriangulation (4 * n) X d P ∧
      (∀ u ∈ tetrahedraSpace d, P u ∈ frontier X → ∃ s ∈ B,
        ∀ i, u i ≠ 0 → Pi.single i 1 ∈ tetrahedraSpace d ∧ P (Pi.single i 1) ∈ s) ∧
      ∀ s ∈ B, ∃ l ∈ d.2, ∀ v ∈ s, ∃ i : Fin (d.1 + 1), (i : ℕ) ∈ l ∧ P (Pi.single i 1) = v := by
  let H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)) :=
      fun s => convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))
  have hHcl : ∀ s, IsClosed (H s) := fun s => (s.finite_toSet.isCompact_convexHull ℝ).isClosed
  set T₄ := T.filter fun s => s.card = 4
  have hcov : X = ⋃ s ∈ T₄, H s := by
    refine subset_antisymm (hreg.trans (closure_minimal ?_
      (T₄.finite_toSet.isClosed_biUnion fun s _ => hHcl s)))
      (iUnion₂_subset fun s hs => hT.hull_subset (Finset.mem_filter.1 hs).1)
    have hbad : interior (⋃ s ∈ T \ T₄, H s) = ∅ := interior_biUnion_eq_empty _ fun s hs =>
      ⟨hHcl s, interior_convexHull_eq_empty (by
        obtain ⟨hsT, hs4⟩ := Finset.mem_sdiff.1 hs
        have := (hT.simplex s hsT).2.1
        have : s.card ≠ 4 := fun h => hs4 (Finset.mem_filter.2 ⟨hsT, h⟩)
        omega)⟩
    intro z hz
    by_contra hzg
    have hopen : IsOpen (interior X \ ⋃ s ∈ T₄, H s) :=
      isOpen_interior.sdiff (T₄.finite_toSet.isClosed_biUnion fun s _ => hHcl s)
    have hsub : interior X \ ⋃ s ∈ T₄, H s ⊆ ⋃ s ∈ T \ T₄, H s := fun w hw => by
      obtain ⟨s, hs, hws⟩ := mem_iUnion₂.1 (hT.union_eq.subset (interior_subset hw.1))
      exact mem_iUnion₂.2 ⟨s, Finset.mem_sdiff.2 ⟨hs, fun h =>
        hw.2 (mem_iUnion₂.2 ⟨s, h, hws⟩)⟩, hws⟩
    exact (hbad ▸ hopen.subset_interior_iff.2 hsub ⟨hz, hzg⟩ : z ∈ (∅ : Set _)).elim
  have h₄T : ∀ {s}, s ∈ T₄ → s ∈ T := fun hs => (Finset.mem_filter.1 hs).1
  obtain ⟨d, P, hlist, hd1, hd2, hinj, himg, hface, hsub⟩ := exists_tetrahedronList T₄
    (fun s hs => (Finset.mem_filter.1 hs).2) (fun s hs => (hT.simplex s (h₄T hs)).2.2.1)
    fun s hs u hu => hT.inter s (h₄T hs) u (h₄T hu)
  have hsingle : ∀ {l}, l ∈ d.2 → ∀ {i : Fin (d.1 + 1)}, (i : ℕ) ∈ l →
      (Pi.single i 1 : Fin (d.1 + 1) → ℝ) ∈ faceSet d.1 l := fun _ i hi =>
    mem_faceSet.2 ⟨single_mem_stdSimplex ℝ i, fun j hj => by
      simp [show j ≠ i from fun e => hj (e ▸ hi)]⟩
  have hspace : ∀ {l}, l ∈ d.2 → faceSet d.1 l ⊆ tetrahedraSpace d := fun hl _ hy =>
    mem_tetrahedraSpace.2 ⟨_, hl, mem_faceSet.1 hy⟩
  -- the vertices of a member are those of its simplex
  have hcomb : ∀ u : Fin (d.1 + 1) → ℝ, P u = ∑ i, u i • P (Pi.single i 1) := fun u => by
    conv_lhs => rw [pi_eq_sum_univ' u, map_sum]
    simp only [map_smul]
  have hmember : ∀ l ∈ d.2, ∀ σ ∈ T₄, (∀ u ∈ faceSet d.1 l, P u ∈ H σ) →
      H σ ⊆ P '' faceSet d.1 l → ∀ v ∈ σ, ∃ i : Fin (d.1 + 1), (i : ℕ) ∈ l ∧
        P (Pi.single i 1) = v := by
    intro l hl σ hσ hin hon v hv
    obtain ⟨u, hu, hPu⟩ := hon (subset_convexHull ℝ _ hv)
    obtain ⟨hu01, hu0⟩ := mem_faceSet.1 hu
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra h
      push Not at h
      simpa [h] using hu01.2
    have hil : (i : ℕ) ∈ l := by_contra fun h => hi (hu0 i h)
    refine ⟨i, hil, by_contra fun hne => ?_⟩
    choose p hp0 hp1 hp2 using fun j : Fin (d.1 + 1) => show (j : ℕ) ∈ l →
        ∃ w : EuclideanSpace ℝ (Fin 3) → ℝ, (∀ y ∈ σ, 0 ≤ w y) ∧ ∑ y ∈ σ, w y = 1 ∧
          ∑ y ∈ σ, w y • y = P (Pi.single j 1) from
      fun hj => Finset.mem_convexHull'.1 (hin _ (hsingle hl hj))
    let r : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => ∑ j : Fin (d.1 + 1), if hj :
        (j : ℕ) ∈ l then u j * p j hj y else 0
    have hr1 : ∑ y ∈ σ, r y = 1 := by
      rw [Finset.sum_comm, ← hu01.2]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : (j : ℕ) ∈ l
      · simp only [dif_pos hj, ← Finset.mul_sum, hp1, mul_one]
      · simp [dif_neg hj, hu0 j hj]
    have hr2 : ∑ y ∈ σ, r y • y = v := by
      rw [← hPu, hcomb u]
      simp only [r, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : (j : ℕ) ∈ l
      · simp only [dif_pos hj, mul_smul, ← Finset.smul_sum, hp2]
      · simp [dif_neg hj, hu0 j hj]
    refine hne ?_
    rw [← hp2 i hil]
    have hzero : ∀ y ∈ σ, y ≠ v → p i hil y = 0 := fun y hy hyv => by
      have h := weights_eq ((hT.simplex σ (h₄T hσ)).2.2.1) (w := r)
        (w' := fun y => if y = v then 1 else 0) (hr1.trans (by simp [hv]))
        (hr2.trans (by simp [hv])) y hy
      simp only [if_neg hyv] at h
      have hnn : ∀ j ∈ (Finset.univ : Finset (Fin (d.1 + 1))),
          0 ≤ (if hj : (j : ℕ) ∈ l then u j * p j hj y else 0) := fun j _ => by
        split_ifs with hj
        · exact mul_nonneg (hu01.1 j) (hp0 j hj y hy)
        · exact le_rfl
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h i (Finset.mem_univ i)
      rw [dif_pos hil] at this
      exact (mul_eq_zero.1 this).resolve_left hi
    rw [Finset.sum_eq_single v (fun y hy hyv => by rw [hzero y hy hyv, zero_smul])
      (fun h => absurd hv h)]
    have : ∑ y ∈ σ, p i hil y = p i hil v :=
      Finset.sum_eq_single v hzero fun h => absurd hv h
    rw [← this, hp1, one_smul]
  -- every simplex is a face of a member
  have hB' : ∀ s ∈ B, ∃ l ∈ d.2, ∀ v ∈ s, ∃ i : Fin (d.1 + 1), (i : ℕ) ∈ l ∧
      P (Pi.single i 1) = v := fun s hs => by
    obtain ⟨hne, -, -, -⟩ := hB.simplex s hs
    have hcX : vertexCentre s ∈ X := hT.hull_subset (hBT hs) (vertexCentre_mem hne)
    rw [← himg.trans hcov.symm] at hcX
    obtain ⟨u, hu, hPu⟩ := hcX
    obtain ⟨l, hl, hul⟩ := mem_tetrahedraSpace.1 hu
    obtain ⟨σ, hσ, hin, hon⟩ := hface l hl
    have hsσ : s ⊆ σ := subset_of_vertexCentre_mem (fun s hs => (hT.simplex s hs).2.2.1) hT.inter
      (hBT hs) hne (h₄T hσ) (hPu ▸ hin u (mem_faceSet.2 hul))
    exact ⟨l, hl, fun v hv => hmember l hl σ hσ hin hon v (hsσ hv)⟩
  refine ⟨d, P, ⟨hlist, ?_, ?_, hinj, himg.trans hcov.symm, fun u hu v hv huv hufr => ?_⟩,
    fun u hu hufr => ?_, hB'⟩
  · have : ∀ L : List (List ℕ), (L.foldr insertNew []).length ≤ L.length := fun L => by
      induction L with
      | nil => simp
      | cons a L ih =>
        simp only [List.foldr_cons, insertNew]
        cases decide ((L.foldr insertNew []).idxOf a < (L.foldr insertNew []).length) <;>
          simp only [cond_true, cond_false, List.length_cons] <;> omega
    refine (this _).trans ?_
    rw [List.length_map, hd2]
    have : T₄.card ≤ n := (Finset.card_filter_le _ _).trans hT.card_le
    omega
  · exact hd1.trans (Nat.mul_le_mul_left 4 ((Finset.card_filter_le _ _).trans hT.card_le))
  · obtain ⟨r, hr, hur⟩ := mem_iUnion₂.1 (hB.union_eq.subset hufr)
    exact hB.hull_subset hr
      (hsub r (fun s hs => hT.inter s (h₄T hs) r (hBT hr)) u hu v hv huv hur)
  · obtain ⟨r, hr, hur⟩ := mem_iUnion₂.1 (hB.union_eq.subset hufr)
    obtain ⟨w, hw0, hw1, hw2⟩ := Finset.mem_convexHull'.1 hur
    obtain ⟨l, hl, hlab⟩ := hB' r hr
    choose j hjl hjP using hlab
    -- the point is the combination of the labels of the vertices
    let y : Fin (d.1 + 1) → ℝ := ∑ v ∈ r.attach, w v • Pi.single (j v.1 v.2) (1 : ℝ)
    have hy : y ∈ faceSet d.1 l := by
      refine mem_faceSet.2 ⟨(convex_stdSimplex ℝ _).sum_mem (fun v _ => hw0 v.1 v.2)
        (by rw [Finset.sum_attach r w, hw1]) fun v _ => single_mem_stdSimplex ℝ _, fun i hi => ?_⟩
      simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun v _ => ?_
      simp [show i ≠ j v.1 v.2 from fun e => hi (e ▸ hjl v.1 v.2)]
    have hPy : P y = P u := by
      simp only [y, map_sum, map_smul, hjP]
      rw [Finset.sum_attach r fun v => w v • v, hw2]
    have huy : u = y := hinj hu (hspace hl hy) hPy.symm
    refine ⟨r, hr, fun i hi => ?_⟩
    rw [huy] at hi
    simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
    obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    obtain rfl : i = j v.1 v.2 := by_contra fun e => hv (by simp [e])
    exact ⟨hspace hl (hsingle hl (hjl v.1 v.2)), (hjP v.1 v.2).symm ▸ v.2⟩

/-- A weight on labels of vertices of a simplex is carried into the simplex. -/
theorem map_mem_convexHull {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)} {s : Finset (EuclideanSpace ℝ (Fin 3))}
    {u : ι → ℝ} (hu : u ∈ stdSimplex ℝ ι) (hsu : ∀ i, u i ≠ 0 → P (Pi.single i 1) ∈ s) :
    P u ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) := by
  classical
  rw [pi_eq_sum_univ' u, map_sum,
    ← Finset.sum_subset (Finset.filter_subset (fun i => u i ≠ 0) _) fun i _ hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      simp [hi]]
  simp only [map_smul]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hu.1 i)
    (by rw [Finset.sum_filter_ne_zero, hu.2]) fun i hi =>
      subset_convexHull ℝ _ (hsu i (Finset.mem_filter.1 hi).2)

/-- A map affine on a simplex is linear in the weights of a point of it. -/
theorem apply_eq_sum_weights {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W]
    [DecidableEq ι] {P : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)} {f : EuclideanSpace ℝ (Fin 3) → W}
        {s : Finset (EuclideanSpace ℝ (Fin 3))} {φ : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] W}
    (hφ : EqOn f φ (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))) {u : ι → ℝ}
        (hu : u ∈ stdSimplex ℝ ι)
    (hsu : ∀ i, u i ≠ 0 → P (Pi.single i 1) ∈ s) :
    f (P u) = ∑ i, u i • f (P (Pi.single i 1)) := by
  have hPu : P u = ∑ i, u i • P (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' u, map_sum]
    simp only [map_smul]
  rw [hφ (map_mem_convexHull hu hsu), hPu, AffineMap.apply_sum_smul φ _ _ _ hu.2]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : u i = 0
  · simp [hi]
  · rw [hφ (subset_convexHull ℝ _ (hsu i hi))]

open scoped Classical in
/-- Two listed complexes whose subcomplexes on the frontiers are carried onto each other simplex by
simplex have a relabelling of the frontier faces. -/
theorem exists_frontierRelabelling {n n' : ℕ} {X X' : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {d d' : ℕ × List (List ℕ)} {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {P' : (Fin (d'.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
        {B B' : Finset (Finset (EuclideanSpace ℝ (Fin 3)))}
    (hP : IsBandTriangulation n X d P) (hP' : IsBandTriangulation n' X' d' P')
    (hinj : InjOn g (frontier X))
    (hBsub : ∀ s ∈ B, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ frontier X)
    (hPfr : ∀ u ∈ tetrahedraSpace d, P u ∈ frontier X → ∃ s ∈ B,
      ∀ i, u i ≠ 0 → Pi.single i 1 ∈ tetrahedraSpace d ∧ P (Pi.single i 1) ∈ s)
    (hP'lab : ∀ s ∈ B', ∃ l ∈ d'.2, ∀ v ∈ s, ∃ i : Fin (d'.1 + 1), (i : ℕ) ∈ l ∧
      P' (Pi.single i 1) = v)
    (hcarry : ∀ s ∈ B, (∃ φ : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3), EqOn g φ
        (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))) ∧
      ∃ s' ∈ B', ∀ v ∈ s, g v ∈ s') :
    ∃ σ, IsFrontierRelabelling X g P P' σ := by
  let σ : Fin (d.1 + 1) → Fin (d'.1 + 1) := fun i =>
    if h : ∃ j, Pi.single j 1 ∈ tetrahedraSpace d' ∧ P' (Pi.single j 1) = g (P (Pi.single i 1))
    then h.choose else 0
  refine ⟨σ, fun u hu hufr => ?_⟩
  obtain ⟨s, hs, hsu⟩ := hPfr u hu hufr
  obtain ⟨⟨φ, hφ⟩, s', hs', hcs⟩ := hcarry s hs
  obtain ⟨l, hl, hlab⟩ := hP'lab s' hs'
  have hsX : ∀ i, u i ≠ 0 → P (Pi.single i 1) ∈ frontier X := fun i hi =>
    hBsub s hs (subset_convexHull ℝ _ (hsu i hi).2)
  have hsingle : ∀ {k : Fin (d'.1 + 1)}, (k : ℕ) ∈ l →
      (Pi.single k 1 : Fin (d'.1 + 1) → ℝ) ∈ tetrahedraSpace d' := fun {k} hk =>
    mem_tetrahedraSpace.2 ⟨l, hl, single_mem_stdSimplex ℝ k, fun i hi => by
      simp [show i ≠ k from fun e => hi (e ▸ hk)]⟩
  have hσ : ∀ i, u i ≠ 0 → ((σ i : ℕ) ∈ l) ∧
      P' (Pi.single (σ i) 1) = g (P (Pi.single i 1)) := fun i hi => by
    obtain ⟨j, hjl, hjv⟩ := hlab _ (hcs _ (hsu i hi).2)
    have h : ∃ j, Pi.single j 1 ∈ tetrahedraSpace d' ∧
        P' (Pi.single j 1) = g (P (Pi.single i 1)) := ⟨j, hsingle hjl, hjv⟩
    have hchoose := h.choose_spec
    have e := congrFun (hP'.injOn hchoose.1 (hsingle hjl) (hchoose.2.trans hjv.symm)) h.choose
    have hj : h.choose = j := not_not.1 fun hne => by simp [hne] at e
    rw [show σ i = h.choose from dif_pos h]
    exact ⟨hj ▸ hjl, hchoose.2⟩
  obtain ⟨l₀, -, hu01, -⟩ := mem_tetrahedraSpace.1 hu
  refine ⟨fun i hi j hj e => ?_, ?_, ?_⟩
  · have h1 := (hσ i hi).2
    rw [e, (hσ j hj).2] at h1
    have := congrFun
      (hP.injOn (hsu j hj).1 (hsu i hi).1 (hinj (hsX j hj) (hsX i hi) h1)) i
    exact not_not.1 fun hne => by simp [hne] at this
  · refine mem_tetrahedraSpace.2 ⟨l, hl, (convex_stdSimplex ℝ _).sum_mem
      (fun i _ => hu01.1 i) hu01.2 fun i _ => single_mem_stdSimplex ℝ _, fun k hk => ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : u i = 0
    · simp [hi]
    · simp [show k ≠ σ i from fun e => hk (e ▸ (hσ i hi).1)]
  · rw [map_sum, apply_eq_sum_weights hφ hu01 fun i hi => (hsu i hi).2]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : u i = 0
    · simp [hi]
    · rw [map_smul, (hσ i hi).2]

end LowDimensionalTopology.Tower
