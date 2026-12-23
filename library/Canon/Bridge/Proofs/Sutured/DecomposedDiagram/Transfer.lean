/-
A homeomorphism of sutured manifolds gives a diffeomorphism that is standard on the annuli.
-/
import Canon.Bridge.Proofs.Sutured.DecomposedDiagram.BoundaryMap
import Canon.Lemmas.BordismPresentation.Model.Proofs.HomeoSmoothing
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.CollarInsertion

/-!
# From homeomorphisms to diffeomorphisms of sutured manifolds

Let `F` be a homeomorphism of compact sutured manifolds without tori, every boundary component of
which meets an annulus, that carries annuli, `R₊` and `R₋` onto the same parts and is somewhere
in each component an orientation preserving local diffeomorphism.  Then some diffeomorphism
preserves orientation, carries `R₊` and `R₋` onto the same parts and is `(z, t) ↦ (ρ z, t)` in the
collars near the annuli.

## Main results

* `Sutured.SuturedManifold.exists_diffeomorph_of_homeomorph`
-/

open scoped Manifold ContDiff
open Set Filter Function Manifold
open Topology

noncomputable section

namespace Manifold

/-- A compact set off the bottom of a collar is off a thin part of it. -/
theorem exists_pos_disjoint_image_halfLineCoord_le {B X : Type*} [TopologicalSpace B]
    [CompactSpace B] [TopologicalSpace X] [T2Space X] {c : EuclideanHalfSpace 1 × B → X}
    (hc : Continuous c) (hci : Injective c) {K : Set X} (hK : IsCompact K)
    (hK0 : ∀ y, c (halfLineMk 0, y) ∉ K) :
    ∃ δ > 0, Disjoint K (c '' {q | halfLineCoord q.1 ≤ δ}) := by
  let U : ℕ → Set X := fun n => (c '' {q | halfLineCoord q.1 ≤ 1 / ((n : ℝ) + 1)})ᶜ
  have hUm : Monotone U := fun m n hmn => compl_subset_compl.2 (image_mono fun q hq => by
    refine le_trans (show halfLineCoord q.1 ≤ _ from hq) (one_div_le_one_div_of_le (by positivity) ?_)
    exact add_le_add (Nat.cast_le.2 hmn) le_rfl)
  have hcov : K ⊆ ⋃ n, U n := by
    intro x hx
    by_cases hr : x ∈ range c
    · obtain ⟨q, rfl⟩ := hr
      have hpos : 0 < halfLineCoord q.1 := lt_of_le_of_ne (halfLineCoord_nonneg _) fun h =>
        hK0 q.2 (by rwa [h, halfLineMk_coord])
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact mem_iUnion.2 ⟨n, fun ⟨r, hr, he⟩ => not_lt.2
        (hci he ▸ (show halfLineCoord r.1 ≤ _ from hr)) hn⟩
    · exact mem_iUnion.2 ⟨0, fun ⟨r, _, he⟩ => hr ⟨r, he⟩⟩
  obtain ⟨n, hn⟩ := hK.elim_directed_cover U
    (fun n => (isClosed_image_halfLineCoord_le hc _).isOpen_compl) hcov hUm.directed_le
  exact ⟨1 / ((n : ℝ) + 1), by positivity, disjoint_left.2 fun x hx hx' => hn hx hx'⟩

end Manifold

namespace Sutured.SuturedManifold

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M M' : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M']
  [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'}

/-- A homeomorphism of the boundaries that is standard near the annuli carries `R₊` onto `R₊`
and `R₋` onto `R₋` when every boundary component meets an annulus. -/
theorem image_eq_of_standard (hT : γ.tori = ∅) (hT' : γ'.tori = ∅)
    (hB : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty)
    (Φ : M ≃ₜ M') (hbd : ∀ x, Φ x ∈ (𝓡∂ 3).boundary M' ↔ x ∈ (𝓡∂ 3).boundary M)
    {π : Fin γ.numAnnuli → Fin γ'.numAnnuli} (hπ : Bijective π)
    {ρ : Fin γ.numAnnuli → Circle → Circle} (hρ : ∀ i, Surjective (ρ i))
    (hstd : ∀ i z t, |t| ≤ 1 → Φ (γ.collar i (z, t)) = γ'.collar (π i) (ρ i z, t)) :
    Φ '' γ.rPlus = γ'.rPlus ∧ Φ '' γ.rMinus = γ'.rMinus ∧ Φ '' γ.annuli = γ'.annuli := by
  have hd := γ.disjoint_rPlus_rMinus
  have hd' := γ'.disjoint_rPlus_rMinus
  have hinvA : ∀ {x}, Φ x ∈ γ'.annuli → x ∈ γ.annuli := fun {x} hx => by
    obtain ⟨j, ⟨w, t⟩, ht, he⟩ := mem_iUnion.1 hx
    obtain ⟨i, rfl⟩ := hπ.2 j
    obtain ⟨z, rfl⟩ := hρ i w
    rw [← hstd i z t (abs_le.2 ht)] at he
    exact mem_iUnion.2 ⟨i, (z, t), ht, Φ.injective he⟩
  have hA : Φ '' γ.annuli = γ'.annuli := by
    refine subset_antisymm (image_subset_iff.2 fun x hx => ?_) fun y hy =>
      ⟨Φ.symm y, hinvA (by rwa [Φ.apply_symm_apply]), Φ.apply_symm_apply y⟩
    obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hx
    rw [mem_preimage, hstd i z t (abs_le.2 ht)]
    exact mem_iUnion.2 ⟨π i, (ρ i z, t), ht, rfl⟩
  have hacl : IsClosed γ.annuli := isClosed_iUnion_of_finite fun i =>
    ((show IsCompact {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} by
      convert (isCompact_univ (X := Circle)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) using 1
      ext p
      simp).image (γ.collar i).contMDiff.continuous).isClosed
  -- in the annuli the sides are matched
  have hside : ∀ x ∈ γ.annuli, (x ∈ γ.rPlus ↔ Φ x ∈ γ'.rPlus) ∧ (x ∈ γ.rMinus ↔ Φ x ∈ γ'.rMinus) := by
    intro x hx
    obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hx
    rw [hstd i z t (abs_le.2 ht), γ.mem_rPlus_iff, γ.mem_rMinus_iff, γ'.mem_rPlus_iff,
      γ'.mem_rMinus_iff]
    exact ⟨Iff.rfl, Iff.rfl⟩
  -- the only boundary points off the annuli are those of the two sides
  have hcov : ∀ x ∈ (𝓡∂ 3).boundary M, x ∈ γ.rPlus ∨ x ∈ γ.rMinus ∨ x ∈ γ.annuli := fun x hx => by
    rw [boundary_eq_union_annuli γ hT] at hx
    exact or_assoc.1 hx
  have hcov' : ∀ x, Φ x ∈ (𝓡∂ 3).boundary M' →
      Φ x ∈ γ'.rPlus ∨ Φ x ∈ γ'.rMinus ∨ Φ x ∈ γ'.annuli := fun x hx => by
    rw [boundary_eq_union_annuli γ' hT'] at hx
    exact or_assoc.1 hx
  have hcross : ∀ (P Q : Set M) (P' Q' : Set M'), IsClosed P → IsClosed Q → IsClosed P' →
      IsClosed Q' → P ⊆ (𝓡∂ 3).boundary M → Disjoint P' Q' →
      (∀ x ∈ (𝓡∂ 3).boundary M, x ∈ P ∨ x ∈ Q ∨ x ∈ γ.annuli) →
      (∀ x, Φ x ∈ (𝓡∂ 3).boundary M' → Φ x ∈ P' ∨ Φ x ∈ Q' ∨ Φ x ∈ γ'.annuli) →
      Disjoint P Q → (∀ x ∈ γ.annuli, x ∈ P → Φ x ∈ P') → ∀ x ∈ P, Φ x ∉ Q' := by
    intro P Q P' Q' hP hQ hP' hQ' hPB hPQ' hc hc' hPQ hedge x hx hxQ
    let W : Set ((𝓡∂ 3).boundary M) :=
      Subtype.val ⁻¹' P ∩ (Φ ∘ Subtype.val) ⁻¹' Q'
    have hWA : ∀ y ∈ W, (y : M) ∉ γ.annuli := fun y hy h =>
      disjoint_left.1 hPQ' (hedge _ h hy.1) hy.2
    have hW : IsClopen W := by
      refine ⟨(hP.preimage continuous_subtype_val).inter
        (hQ'.preimage (Φ.continuous.comp continuous_subtype_val)), isOpen_iff_mem_nhds.2 ?_⟩
      intro y hy
      have h1 : ∀ᶠ z : (𝓡∂ 3).boundary M in 𝓝 y, (z : M) ∉ γ.annuli :=
        (hacl.preimage continuous_subtype_val).isOpen_compl.mem_nhds (hWA y hy)
      have h2 : ∀ᶠ z : (𝓡∂ 3).boundary M in 𝓝 y, (z : M) ∉ Q :=
        (hQ.preimage continuous_subtype_val).isOpen_compl.mem_nhds (disjoint_left.1 hPQ hy.1)
      have h3 : ∀ᶠ z : (𝓡∂ 3).boundary M in 𝓝 y, Φ z ∉ P' :=
        (hP'.preimage (Φ.continuous.comp continuous_subtype_val)).isOpen_compl.mem_nhds
          (disjoint_right.1 hPQ' hy.2)
      filter_upwards [h1, h2, h3] with z hzA hzQ hzP
      exact ⟨((hc z z.2).resolve_right (not_or.2 ⟨hzQ, hzA⟩)),
        ((hc' z ((hbd z).2 z.2)).resolve_left hzP).resolve_right fun h => hzA (hinvA h)⟩
    obtain ⟨a, ha, haA⟩ := hB x (hPB hx)
    rw [connectedComponentIn_eq_image (hPB hx)] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact hWA b (hW.connectedComponent_subset ⟨hx, hxQ⟩ hb) haA
  have hPB : γ.rPlus ⊆ (𝓡∂ 3).boundary M := fun x hx => by
    rw [γ.boundary_eq]
    exact Or.inl (Or.inl (Or.inl hx))
  have hMB : γ.rMinus ⊆ (𝓡∂ 3).boundary M := fun x hx => by
    rw [γ.boundary_eq]
    exact Or.inl (Or.inl (Or.inr hx))
  have hp := hcross γ.rPlus γ.rMinus γ'.rPlus γ'.rMinus γ.isClosed_rPlus γ.isClosed_rMinus
    γ'.isClosed_rPlus γ'.isClosed_rMinus hPB hd' hcov hcov' hd fun x hA hx => (hside x hA).1.1 hx
  have hm := hcross γ.rMinus γ.rPlus γ'.rMinus γ'.rPlus γ.isClosed_rMinus γ.isClosed_rPlus
    γ'.isClosed_rMinus γ'.isClosed_rPlus hMB hd'.symm (fun x hx => or_left_comm.1 (hcov x hx))
    (fun x hx => or_left_comm.1 (hcov' x hx)) hd.symm fun x hA hx => (hside x hA).2.1 hx
  refine ⟨?_, ?_, hA⟩
  · refine subset_antisymm (image_subset_iff.2 fun x hx => ?_) fun y hy => ?_
    · rcases hcov' x ((hbd x).2 (hPB hx)) with h | h | h
      exacts [h, absurd h (hp x hx), (hside x (hinvA h)).1.1 hx]
    · refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
      have hyB : Φ (Φ.symm y) ∈ (𝓡∂ 3).boundary M' := by
        rw [Φ.apply_symm_apply, γ'.boundary_eq]
        exact Or.inl (Or.inl (Or.inl hy))
      rcases hcov _ ((hbd _).1 hyB) with h | h | h
      · exact h
      · exact absurd (by rwa [Φ.apply_symm_apply]) (hm _ h)
      · exact (hside _ h).1.2 (by rwa [Φ.apply_symm_apply])
  · refine subset_antisymm (image_subset_iff.2 fun x hx => ?_) fun y hy => ?_
    · rcases hcov' x ((hbd x).2 (hMB hx)) with h | h | h
      exacts [absurd h (hm x hx), h, (hside x (hinvA h)).2.1 hx]
    · refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
      have hyB : Φ (Φ.symm y) ∈ (𝓡∂ 3).boundary M' := by
        rw [Φ.apply_symm_apply, γ'.boundary_eq]
        exact Or.inl (Or.inl (Or.inr hy))
      rcases hcov _ ((hbd _).1 hyB) with h | h | h
      · exact absurd (by rwa [Φ.apply_symm_apply]) (hp _ h)
      · exact h
      · exact (hside _ h).2.2 (by rwa [Φ.apply_symm_apply])

/-- **From a homeomorphism to a diffeomorphism.** -/
theorem exists_diffeomorph_of_homeomorph (hT : γ.tori = ∅) (hT' : γ'.tori = ∅)
    (hB : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty)
    (F : M ≃ₜ M') (hA : F '' γ.annuli = γ'.annuli) (hP : F '' γ.rPlus = γ'.rPlus)
    (hM : F '' γ.rMinus = γ'.rMinus)
    (hor : ∀ x : M, ∃ y ∈ connectedComponent x, (𝓡∂ 3).IsInteriorPoint y ∧
      IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ F y ∧ o.PreservesAt o' F y) :
    ∃ (Φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M') (π : Fin γ.numAnnuli → Fin γ'.numAnnuli)
      (ρ : Fin γ.numAnnuli → Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle),
      Bijective π ∧ o.Preserves o' Φ ∧ Φ '' γ.rPlus = γ'.rPlus ∧ Φ '' γ.rMinus = γ'.rMinus ∧
      Φ '' γ.annuli = γ'.annuli ∧
      ∀ i z t, |t| ≤ 5 / 4 → Φ (γ.collar i (z, t)) = γ'.collar (π i) (ρ i z, t) := by
  obtain ⟨π, ρ, G, hπ, hGc, hGb, hG0, hG1, hstd⟩ := exists_boundary_isotopy hT hT' F hA hP hM
  obtain ⟨c, hcd, hc, hc0⟩ : ∃ c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c ∧ IsOpenEmbedding c ∧
        ∀ b, c (halfLineMk 0, b) = b := by
    obtain ⟨c, h₁, h₂, h₃, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M)
    exact ⟨c, h₁, h₂, h₃⟩
  obtain ⟨c', hcd', hc', hc0'⟩ : ∃ c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M' → M',
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c ∧ IsOpenEmbedding c ∧
        ∀ b, c (halfLineMk 0, b) = b := by
    obtain ⟨c, h₁, h₂, h₃, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M')
    exact ⟨c, h₁, h₂, h₃⟩
  have : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).isCompact
  have : CompactSpace ((𝓡∂ 3).boundary M') := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M') (n := ∞) (by simp)).isCompact
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  have hFbd : ∀ q, q ∈ (𝓡∂ 3).boundary M ↔ F q ∈ (𝓡∂ 3).boundary M' := fun q => by
    rw [boundary_eq_union_annuli γ hT, boundary_eq_union_annuli γ' hT', ← hP, ← hM, ← hA,
      ← image_union, ← image_union, F.injective.mem_set_image]
  have hint : IsOpen ((𝓡∂ 3).interior M) := (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
  have hregO : IsOpen {x | IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ F x} :=
    isOpen_iff_mem_nhds.2 fun x ⟨Ψ, hx, he⟩ =>
      mem_of_superset (Ψ.open_source.mem_nhds hx) fun y hy => ⟨Ψ, hy, he⟩
  -- a compact set inside with a point to be kept in every component
  choose y hyc hyi hyr hyo using hor
  have hN : ∀ x, ∃ N, IsCompact N ∧ N ∈ 𝓝 (y x) ∧
      N ⊆ (𝓡∂ 3).interior M ∩ {x | IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ F x} := fun x => by
    obtain ⟨N, hN, hNs, hNc⟩ :=
      local_compact_nhds ((hint.inter hregO).mem_nhds ⟨hyi x, hyr x⟩)
    exact ⟨N, hNc, hN, hNs⟩
  choose N hNc hNn hNs using hN
  obtain ⟨T, hTcov⟩ := isCompact_univ.elim_finite_subcover (fun x : M => connectedComponent x)
    (fun x => isOpen_connectedComponent) fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩
  set K : Set M := ⋃ x ∈ T, N x
  have hKc : IsCompact K := T.isCompact_biUnion fun x _ => hNc x
  have hKs : K ⊆ (𝓡∂ 3).interior M ∩ {x | IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ F x} :=
    iUnion₂_subset fun x _ => hNs x
  have hnb : ∀ {x}, x ∈ (𝓡∂ 3).interior M → x ∉ (𝓡∂ 3).boundary M := fun {x} hx h =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx h
  obtain ⟨δ, hδ, hKδ⟩ := Manifold.exists_pos_disjoint_image_halfLineCoord_le hc.continuous
    hc.injective hKc fun b h => hnb (hKs h).1 (by rw [hc0 b]; exact b.2)
  obtain ⟨δ', hδ', hKδ'⟩ := Manifold.exists_pos_disjoint_image_halfLineCoord_le hc'.continuous
    hc'.injective (hKc.image F.continuous) fun b h => by
      obtain ⟨x, hx, he⟩ := h
      exact hnb (hKs hx).1 ((hFbd x).2 (by rw [he, hc0' b]; exact b.2))
  set ε : ℝ := min δ δ' / 3
  have hε : 0 < ε := div_pos (lt_min hδ hδ') (by norm_num)
  have hεd : 3 * ε ≤ δ ∧ 3 * ε ≤ δ' := by
    constructor <;> linarith [min_le_left δ δ', min_le_right δ δ',
      show 3 * ε = min δ δ' by simp only [ε]; ring]
  obtain ⟨Ψ, hΨc, hΨout⟩ := Manifold.exists_homeomorph_collarInsertion hc hc' F G hGc hGb
    (fun b => by rw [hc0 b, hc0' (G 0 b), hG0]) hε
  have hΨK : ∀ x ∈ K, Ψ =ᶠ[𝓝 x] F := fun x hx => by
    have h1 : x ∉ c '' {q | halfLineCoord q.1 ≤ 3 * ε} := fun ⟨q, hq, he⟩ =>
      disjoint_left.1 hKδ hx ⟨q, le_trans (show halfLineCoord q.1 ≤ _ from hq) hεd.1, he⟩
    have h2 : F x ∉ c' '' {q | halfLineCoord q.1 ≤ 3 * ε} := fun ⟨q, hq, he⟩ =>
      disjoint_left.1 hKδ' (mem_image_of_mem F hx)
        ⟨q, le_trans (show halfLineCoord q.1 ≤ _ from hq) hεd.2, he⟩
    filter_upwards [(isClosed_image_halfLineCoord_le hc.continuous _).isOpen_compl.mem_nhds h1,
      ((isClosed_image_halfLineCoord_le hc'.continuous _).preimage
        F.continuous).isOpen_compl.mem_nhds h2] with z hz1 hz2
    exact hΨout z hz1 hz2
  have hΨ0 : ∀ b : (𝓡∂ 3).boundary M, Ψ b = G 1 b := fun b => by
    have h := hΨc (halfLineMk 0, b) (by
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      linarith)
    rwa [hc0 b, hc0' (G 1 b)] at h
  have hΨbd : ∀ x, Ψ x ∈ (𝓡∂ 3).boundary M' ↔ x ∈ (𝓡∂ 3).boundary M := fun x => by
    refine ⟨fun h => ?_, fun h => by rw [hΨ0 ⟨x, h⟩]; exact (G 1 _).2⟩
    obtain ⟨b, hb⟩ := (hGb 1).2 ⟨Ψ x, h⟩
    rw [← Ψ.injective ((hΨ0 b).trans (congrArg Subtype.val hb))]
    exact b.2
  set P : Set M := c '' {q | halfLineCoord q.1 ≤ ε / 4} ∪ K
  have hreg : ∀ x ∈ P, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ Ψ x := by
    rintro x (⟨q, hq, rfl⟩ | hx)
    · have hprod : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
          (Prod.map id (G 1)) (q.1, q.2) :=
        ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph q.1).prodMap
          (hG1 q.2)
      refine (hcd q).of_comp_right ((hprod.comp (K := 𝓡∂ 3) (P := M')
        (hcd' (q.1, G 1 q.2))).congr_of_eventuallyEq ?_)
      filter_upwards [((isOpen_lt continuous_halfLineCoord continuous_const).preimage
        continuous_fst).mem_nhds (show q ∈ Prod.fst ⁻¹' {p | halfLineCoord p < ε / 2} from
          show halfLineCoord q.1 < ε / 2 by linarith [show halfLineCoord q.1 ≤ ε / 4 from hq])]
        with r hr
      exact hΨc r (le_of_lt (show halfLineCoord r.1 < ε / 2 from hr))
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ((hKs hx).2) (hΨK x hx).symm
  obtain ⟨Φ, hΦP⟩ := BordismPresentation.exists_diffeomorph_eqOn_of_boundary
    finrank_euclideanSpace_fin Ψ (fun x => by
      rw [(𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint,
        (𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint]
      exact not_congr (hΨbd x).symm)
    ((isClosed_image_halfLineCoord_le hc.continuous _).union hKc.isClosed) (P := P)
    (fun x hx => Or.inl ⟨(halfLineMk 0, ⟨x,
        ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x).2 hx⟩),
      show halfLineCoord (halfLineMk 0) ≤ ε / 4 by
        rw [halfLineCoord_mk_of_nonneg le_rfl]; linarith, hc0 _⟩) hreg
  have hΦ0 : ∀ b : (𝓡∂ 3).boundary M, Φ b = G 1 b := fun b =>
    (hΦP (Or.inl ⟨(halfLineMk 0, b), show halfLineCoord (halfLineMk 0) ≤ ε / 4 by
      rw [halfLineCoord_mk_of_nonneg le_rfl]; linarith, hc0 b⟩)).trans (hΨ0 b)
  have hΦstd : ∀ i z t, |t| ≤ 5 / 4 → Φ (γ.collar i (z, t)) = γ'.collar (π i) (ρ i z, t) :=
    fun i z t ht => (hΦ0 (γ.collarToBoundary i (z, t))).trans
      (congrArg Subtype.val (hstd i z t ht))
  have hpres : o.Preserves o' Φ := fun x => by
    obtain ⟨x₀, hx₀, hx⟩ := mem_iUnion₂.1 (hTcov (mem_univ x))
    refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
      (by simp) isPreconnected_connectedComponent
      (fun z _ => Φ.isLocalDiffeomorph z) (hyc x₀) ?_ hx
    refine (hyo x₀).congr_of_eventuallyEq ?_
    have hyK : y x₀ ∈ K := mem_biUnion hx₀ (mem_of_mem_nhds (hNn x₀))
    filter_upwards [hNn x₀, hΨK _ hyK] with z hz hzF
    exact ((hΦP (Or.inr (mem_biUnion hx₀ hz))).trans hzF).symm
  obtain ⟨h1, h2, h3⟩ := image_eq_of_standard hT hT' hB Φ.toHomeomorph (fun x => by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨b, hb⟩ := (hGb 1).2 ⟨Φ x, h⟩
        rw [← Φ.injective ((hΦ0 b).trans (congrArg Subtype.val hb))]
        exact b.2
      · show Φ x ∈ _
        rw [hΦ0 ⟨x, h⟩]
        exact (G 1 _).2)
    hπ (ρ := fun i => ρ i) (fun i => (ρ i).surjective) fun i z t ht =>
      hΦstd i z t (ht.trans (by norm_num))
  exact ⟨Φ, π, ρ, hπ, hpres, h1, h2, h3, hΦstd⟩

end Sutured.SuturedManifold
