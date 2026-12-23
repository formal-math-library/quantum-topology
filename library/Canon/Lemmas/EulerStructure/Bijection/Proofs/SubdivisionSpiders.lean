/-
Spiders of a linear subdivision near the interiors of the simplices.
-/
import Canon.Lemmas.EulerStructure.Bijection.Barycentres
import Canon.Lemmas.EulerStructure.Bijection.Proofs.SmallStars
import Canon.Lemmas.EulerStructure.SubdivisionImage

/-!
# Spiders of a linear subdivision

An Euler structure of a triangulated space and its image for a linear subdivision are given by Euler
chains which differ by paths inside the open simplices, and the paths may be chosen at some distance
from their faces.

## Main results

* `TriangulationB.mem_openCell_iff_supportFace_eq`: the open cells are the open simplices.
* `Topology.CWComplex.exists_isSubdivisionImage_of_smallStar`: the Euler chains.
-/

universe u

open Set AbstractSimplicialComplex AlgebraicTopology SpineCalculus SpineCalculus.Singular Topology
  Topology.CWComplex TriangulationB

noncomputable section

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- If the closed cells are the closed simplices, the open cells are the open simplices. -/
theorem mem_openCell_iff_supportFace_eq [CWComplex (univ : Set X)]
    (hcell : ∀ n (i : cell (univ : Set X) n), ∃ s ∈ T.complex.faces,
      s.card = n.succ ∧ closedCell n i = T.simplex s)
    (hface : ∀ s ∈ T.complex.faces, ∃ (n : ℕ) (i : cell (univ : Set X) n),
      s.card = n.succ ∧ closedCell n i = T.simplex s) {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.complex.faces) {n : ℕ} {i : cell (univ : Set X) n}
    (hi : closedCell n i = T.simplex s) {x : X} : x ∈ openCell n i ↔ supportFace T x = s := by
  have key {s : Finset (Fin T.numVertices)} {n : ℕ} {i : cell (univ : Set X) n}
      (hsn : s.card = n.succ) (hi : closedCell n i = T.simplex s) (hx : supportFace T x = s) :
      x ∈ openCell n i := by
    have h1 : x ∈ closedCell n i :=
      hi ▸ (mem_carrier_iff T).2 ((coords_mem_closedFace_iff T).2 hx.subset)
    rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at h1
    refine h1.resolve_left fun h => ?_
    obtain ⟨J, hJ⟩ := cellFrontier_subset_finite_closedCell n i
    obtain ⟨m, hm, j, -, hj⟩ : ∃ m < n, ∃ j ∈ J m, x ∈ closedCell m j := by simpa using hJ h
    obtain ⟨t, -, htm, htj⟩ := hcell m j
    have := Finset.card_le_card ((coords_mem_closedFace_iff T).1 ((mem_carrier_iff T).1 (htj ▸ hj)))
    rw [hx] at this
    omega
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨m, j, htm, hj⟩ := hface _ (supportFace_mem T x)
    obtain ⟨rfl, h⟩ : (⟨m, j⟩ : Σ n, cell (univ : Set X) n) = ⟨n, i⟩ := by
      by_contra hne
      exact Set.disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne (C := (univ : Set X)) hne)
        (key htm hj rfl) hx
    exact eq_of_simplex_eq (supportFace_mem T x) hs (hj.symm.trans hi)
  · obtain ⟨t, ht, htn, hti⟩ := hcell n i
    obtain rfl := eq_of_simplex_eq hs ht (hi.symm.trans hti)
    exact key htn hi hx

/-- The barycentre lies in the small star. -/
theorem IsBarycentre.mem_smallStar {a : ℝ} {s : Finset (Fin T.numVertices)} {x : X}
    (hx : T.IsBarycentre s x) (ha : 0 < a) (has : a < (s.card : ℝ)⁻¹) : x ∈ T.smallStar a s := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨fun i hi => ?_, ?_⟩ <;> rw [coords_toHomeomorph]
  · rwa [hy, if_pos hi]
  · rwa [Finset.sum_eq_zero fun i hi => by rw [hy, if_neg (Finset.mem_compl.1 hi)]]

end TriangulationB

namespace Topology.CWComplex

variable {X : Type u} [TopologicalSpace X] {T A : TriangulationB X}
  {cw cw' : CWComplex (univ : Set X)}

/-- **Euler chains of a linear subdivision.**  Let the open cells of `cw` be the open simplices of
`T`, let `A` be a linear subdivision of `T`, and let the open cells of `cw'` lie in open simplices
of `A`.  Given an Euler chain at the barycentres and points in the cells of `cw'`, at some distance
from the faces of the simplices, the image of its Euler structure is given by an Euler chain at
these points, and paths which keep this distance make the difference. -/
theorem exists_isSubdivisionImage_of_smallStar [T2Space X]
    {fin' : @Finite X _ univ ∅ (@instRelCWComplex X _ univ cw')}
    {fin : @Finite X _ univ ∅ (@instRelCWComplex X _ univ cw)} {a : ℝ} (ha : 0 < a)
    (has : ∀ s ∈ T.faces, a < (s.card : ℝ)⁻¹) (h : IsLinearSubdivision T A)
    {σ : (Σ n, cw.cell n) → Finset (Fin T.numVertices)}
    (hσ : ∀ c x, x ∈ cw.map c.1 c.2 '' Metric.ball 0 1 ↔ supportFace T x = σ c)
    (hσT : ∀ s ∈ T.faces, ∃ c, σ c = s) {σ' : (Σ n, cw'.cell n) → Finset (Fin A.numVertices)}
    (hσ' : ∀ c' x, x ∈ cw'.map c'.1 c'.2 '' Metric.ball 0 1 → supportFace A x = σ' c')
    {ξ : @EulerChain X _ cw fin} (hξ : ∀ c, T.IsBarycentre (σ c) (@EulerChain.point X _ cw fin ξ c))
    {p : (Σ n, cw'.cell n) → X} (hp : ∀ c', p c' ∈ cw'.map c'.1 c'.2 '' Metric.ball 0 1)
    (hpa : ∀ c', p c' ∈ T.smallStar a (supportFace T (p c'))) :
    ∃ ξ' : @EulerChain X _ cw' fin', (∀ c', @EulerChain.point X _ cw' fin' ξ' c' = p c') ∧
      EulerStructure.IsSubdivisionImage (@EulerStructure.mk X _ cw fin ξ)
        (@EulerStructure.mk X _ cw' fin' ξ') ∧
      @EulerChain.chain X _ cw' fin' ξ' - @EulerChain.chain X _ cw fin ξ ∈
        carriedChains (⋃ s ∈ T.faces, T.smallStar a s) 1 := by
  have hsub : IsSubdivision cw' cw := fun n i => by
    have hx := hp ⟨n, i⟩
    obtain ⟨c, hc⟩ := hσT _ (supportFace_mem T (p ⟨n, i⟩))
    refine ⟨c.1, c.2, fun x hx' => (hσ c x).2 ?_⟩
    rw [hc, h.supportFace_eq, h.supportFace_eq, hσ' ⟨n, i⟩ x hx', hσ' ⟨n, i⟩ _ hx]
  obtain ⟨γ₀, hγ₀, hd⟩ := @IsSubdivision.exists_arcs X _ _ cw' cw fin' fin hsub
    (@EulerChain.point X _ cw fin ξ) (@EulerChain.point_mem X _ cw fin ξ) p hp
  choose c hr h0 h1 using hγ₀
  rw [@d_signedCellSum_simplexChain X _ cw' fin' X _ γ₀] at hd
  simp only [h0, h1] at hd
  have hc (c') : supportFace T (p c') = σ (c c') := (hσ _ _).1 (hr c' (h1 c' ▸ mem_range_self _))
  -- paths at some distance from the faces
  have key (c' : Σ n, cw'.cell n) : ∃ γ : C(stdSimplex ℝ (Fin 2), X),
      range γ ⊆ T.smallStar a (σ (c c')) ∩ T.simplex (σ (c c')) ∧
      γ (stdSimplex.vertex 0) = @EulerChain.point X _ cw fin ξ (c c') ∧
      γ (stdSimplex.vertex 1) = p c' := by
    have hs : σ (c c') ∈ T.faces := hc c' ▸ supportFace_mem T (p c')
    have := isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_smallStar_inter_simplex hs ha (has _ hs))
    exact exists_simplex_joining _ ⟨(hξ _).mem_smallStar ha (has _ hs), (hξ _).mem_simplex hs⟩
      ⟨hc c' ▸ hpa c', (mem_carrier_iff T).2 ((coords_mem_closedFace_iff T).2 (hc c').subset)⟩
  choose γ hγ hγ0 hγ1 using key
  have hd' := @d_signedCellSum_simplexChain X _ cw' fin' X _ γ
  simp only [hγ0, hγ1] at hd'
  refine ⟨@EulerChain.mk X _ cw' fin' (@EulerChain.chain X _ cw fin ξ +
    @signedCellSum X _ cw' _ _ fun c' => simplexChain (γ c')) p hp ?_, fun _ => rfl,
    ⟨hsub, ξ, _, γ, rfl, rfl, fun c' => ⟨c c', fun x hx => (hσ _ x).2 ?_, hγ0 c', hγ1 c'⟩, rfl⟩, ?_⟩
  · rw [map_add, @EulerChain.d_chain X _ cw fin ξ, hd', hd]
    abel
  · exact ((coords_mem_closedFace_iff T).1 ((mem_carrier_iff T).1 (hγ c' hx).2)).antisymm
      (subset_of_mem_smallStar ha (hγ c' hx).1 ((coords_mem_closedFace_iff T).2 subset_rfl))
  · rw [show ∀ x y : (intChains X).X 1, x + y - x = y from fun x y => add_sub_cancel_left x y]
    exact finsum_induction _ (zero_mem _) (fun _ _ => add_mem) fun c' => zsmul_mem
      (simplexChain_mem_carriedChains fun x hx => mem_iUnion₂.2
        ⟨σ (c c'), hc c' ▸ supportFace_mem T (p c'), (hγ c' hx).1⟩) _

end Topology.CWComplex
