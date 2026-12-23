/-
Self-bijections of an edge block from bijections of the boundary of its prism.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.AdjacentSigns
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.LevelMatching
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.VertexCones

/-!
# Cones on the boundary of a prism

A bijection of the top of a prism and one of its side that agree on the rim, the bottom staying
fixed, make a bijection of the base of the cell, and its cone one of the cell.  One fixed on a
piece shared with a neighbouring cell keeps the orientation.

## Main results

* `HandleCalculus.exists_prismCone`: the cone.
* `HandleCalculus.HasSign.eq_one_of_fixed`: the orientation.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (isCompactPolyhedron_image)

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

omit [DecidableEq E] in
/-- A copy of a polyhedron at one level. -/
theorem isCompactPolyhedron_level {U : Set E} (hU : IsCompactPolyhedron U) (t : ℝ) :
    IsCompactPolyhedron (U ×ˢ ({t} : Set ℝ)) := by
  classical
  rw [show U ×ˢ ({t} : Set ℝ) = (fun x ↦ (x, t)) '' U from prod_singleton]
  exact isCompactPolyhedron_image hU ((isPiecewiseAffineOn_continuousAffineMap
    ((ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E t)) _).congr fun _ _ ↦ rfl)

/-- **The cone.**  A bijection of the top and one of the side give one of the cell, the identity
at the bottom and linear on the radii. -/
theorem exists_prismCone {T : SimplicialComplex ℝ E} {c : Finset E → E} {hc : IsCentreMap T c}
    (hT : T.faces.Finite) {p : E} (hp : ({p} : Finset E) ∈ T.faces) {U R : Set E}
    (hU : IsCompactPolyhedron U) (hR : IsCompactPolyhedron R) (hRU : R ⊆ U)
    {Γ : E × ℝ → E} (hΓ : IsPiecewiseAffineBijOn Γ (U ×ˢ Icc (0 : ℝ) 1) (dualCell T c {p}))
    (hne : U.Nonempty)
    (hbase : Γ '' (U ×ˢ {0} ∪ U ×ˢ {1} ∪ R ×ˢ Icc (0 : ℝ) 1) = (upperLink T c hc {p}).space)
    {χ : E → E} (hχ : IsPiecewiseAffineBijOn χ U U) (hχR : χ '' R = R) {M : E × ℝ → E × ℝ}
    (hM : IsPiecewiseAffineBijOn M (R ×ˢ Icc (0 : ℝ) 1) (R ×ˢ Icc (0 : ℝ) 1))
    (hM0 : ∀ y ∈ R, M (y, 0) = (y, 0)) (hM1 : ∀ y ∈ R, M (y, 1) = (χ y, 1)) :
    ∃ g : E → E, IsPiecewiseAffineBijOn g (dualCell T c {p}) (dualCell T c {p}) ∧
      (∀ u ∈ U, g (Γ (u, 0)) = Γ (u, 0)) ∧ (∀ u ∈ U, g (Γ (u, 1)) = Γ (χ u, 1)) ∧
      (∀ z ∈ R ×ˢ Icc (0 : ℝ) 1, g (Γ z) = Γ (M z)) ∧
      ∀ y ∈ (upperLink T c hc {p}).space, ∀ t ∈ Icc (0 : ℝ) 1,
        g (p + t • (y - p)) = p + t • (g y - p) := by
  classical
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  -- the three pieces
  let B : Fin 3 → Set (E × ℝ) := ![U ×ˢ {0}, U ×ˢ {1}, R ×ˢ Icc (0 : ℝ) 1]
  let h : Fin 3 → E × ℝ → E × ℝ := ![id, Prod.map χ id, M]
  have hB : ∀ i, IsCompactPolyhedron (B i) := fun i ↦ by
    fin_cases i
    · exact isCompactPolyhedron_level hU 0
    · exact isCompactPolyhedron_level hU 1
    · obtain ⟨P, hP, hPs⟩ := hR
      obtain ⟨M', hM', hM's, -⟩ := exists_prism hP
      exact ⟨M', hM', by rw [hM's, hPs]; rfl⟩
  have hh : ∀ i, IsPiecewiseAffineBijOn (h i) (B i) (B i) := fun i ↦ by
    fin_cases i
    · exact ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ (E × ℝ)) _,
        bijOn_id _⟩
    · exact ⟨(hχ.isPiecewiseAffineOn.comp (isPiecewiseAffineOn_continuousAffineMap
          (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap _) fun _ hz ↦ hz.1).prodMk
        (isPiecewiseAffineOn_continuousAffineMap
          (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap _),
        hχ.bijOn.prodMap (bijOn_id _)⟩
    · exact hM
  have hpair : ∀ (e : ℝ), e ∈ Icc (0 : ℝ) 1 → U ×ˢ ({e} : Set ℝ) ∩ R ×ˢ Icc (0 : ℝ) 1 =
      R ×ˢ ({e} : Set ℝ) := fun e he ↦ by
    rw [prod_inter_prod, inter_eq_right.2 hRU,
      inter_eq_left.2 (singleton_subset_iff.2 he : ({e} : Set ℝ) ⊆ Icc 0 1)]
  have h01' : U ×ˢ ({0} : Set ℝ) ∩ U ×ˢ ({1} : Set ℝ) = ∅ := by
    rw [prod_inter_prod, singleton_inter_eq_empty.2 (by norm_num), prod_empty]
  have hχim : Prod.map χ id '' (R ×ˢ ({1} : Set ℝ)) = R ×ˢ ({1} : Set ℝ) := by
    rw [prodMap_image_prod, hχR, image_id]
  have heq0 : EqOn id M (R ×ˢ ({0} : Set ℝ)) := by
    rintro ⟨y, t⟩ ⟨hy, rfl⟩
    exact (hM0 y hy).symm
  have heq1 : EqOn (Prod.map χ id) M (R ×ˢ ({1} : Set ℝ)) := by
    rintro ⟨y, t⟩ ⟨hy, rfl⟩
    exact (hM1 y hy).symm
  obtain ⟨G, hG, hGeq⟩ := exists_bijOn_glue hB hh (fun i j ↦ by
    fin_cases i <;> fin_cases j
    all_goals simp only [B, h, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, inter_self, inter_comm (R ×ˢ Icc (0 : ℝ) 1) _,
      inter_comm (U ×ˢ ({1} : Set ℝ)) (U ×ˢ {0}), hpair 0 h01.1, hpair 1 h01.2, h01', eqOn_empty]
    · exact eqOn_refl _ _
    · exact heq0
    · exact eqOn_refl _ _
    · exact heq1
    · exact heq0.symm
    · exact heq1.symm
    · exact eqOn_refl _ _) (fun i j ↦ by
    fin_cases i <;> fin_cases j
    all_goals simp only [B, h, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, inter_self, inter_comm (R ×ˢ Icc (0 : ℝ) 1) _,
      inter_comm (U ×ˢ ({1} : Set ℝ)) (U ×ˢ {0}), hpair 0 h01.1, hpair 1 h01.2, h01',
      image_empty, empty_subset]
    · simp
    · simp
    · exact ((hh 1).bijOn.image_eq).superset
    · rw [hχim]
    · rw [← heq0.image_eq, image_id]
    · rw [← heq1.image_eq, hχim]
    · exact ((hh 2).bijOn.image_eq).superset)
  have hBU : ⋃ i, B i = U ×ˢ {0} ∪ U ×ˢ {1} ∪ R ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    simp [B, Fin.exists_fin_succ, or_assoc]
  rw [hBU] at hG
  set S := U ×ˢ ({0} : Set ℝ) ∪ U ×ˢ ({1} : Set ℝ) ∪ R ×ˢ Icc (0 : ℝ) 1
  have hS : S ⊆ U ×ˢ Icc (0 : ℝ) 1 := union_subset (union_subset
    (prod_mono subset_rfl (by simp)) (prod_mono subset_rfl (by simp))) (prod_mono hRU subset_rfl)
  have hΓS : IsPiecewiseAffineBijOn Γ S (upperLink T c hc {p}).space :=
    ⟨hΓ.isPiecewiseAffineOn.mono hS, hbase ▸ (hΓ.bijOn.injOn.mono hS).bijOn_image⟩
  obtain ⟨P, hP, hPs⟩ : IsCompactPolyhedron S := by
    rw [show S = ⋃ i, B i from hBU.symm]
    exact GluingSpines.isCompactPolyhedron_iUnion hB
  obtain ⟨k, hk, hkinv⟩ := exists_symm_space hP (hPs.symm ▸ hΓS)
  rw [hPs] at hk hkinv
  obtain ⟨u₀, hu₀⟩ := hne
  obtain ⟨g, hg, hgbase, hgval⟩ := exists_vertexCone (hc := hc) (hc' := hc) hT hp hp
    (hbase ▸ ⟨Γ (u₀, 0), mem_image_of_mem Γ (.inl (.inl ⟨hu₀, rfl⟩))⟩) (hΓS.comp (hG.comp hk))
  have hon : ∀ z ∈ S, g (Γ z) = Γ (G z) := fun z hz ↦ by
    rw [hgbase (hΓS.bijOn.mapsTo hz)]
    simp only [Function.comp_apply, hkinv.1 hz]
  refine ⟨g, hg, fun u hu ↦ ?_, fun u hu ↦ ?_, fun z hz ↦ ?_, fun y hy t ht ↦ ?_⟩
  · rw [hon (u, 0) (.inl (.inl ⟨hu, rfl⟩)), hGeq 0 (show (u, (0 : ℝ)) ∈ B 0 from ⟨hu, rfl⟩)]
    rfl
  · rw [hon (u, 1) (.inl (.inr ⟨hu, rfl⟩)), hGeq 1 (show (u, (1 : ℝ)) ∈ B 1 from ⟨hu, rfl⟩)]
    rfl
  · rw [hon _ (.inr hz), hGeq 2 (show z ∈ B 2 from hz)]
    rfl
  · rw [hgval y hy t ht, hgbase hy]

variable {m : ℕ} {K : SimplicialComplex ℝ E}

omit [FiniteDimensional ℝ E] in
/-- The identity keeps orientations. -/
theorem hasSign_id {n : ℕ} (ω : K.Orientation n) (S : Set E) : HasSign ω ω id S 1 := by
  intro p d d' _ _ hd hd'
  rw [Orientation.HasSignedVolume.unique hd' hd, one_mul]
  exact mul_self_nonneg d

/-- **Orientation.**  A bijection of a piece onto itself fixed where it meets a neighbour keeps
the orientation. -/
theorem HasSign.eq_one_of_fixed (hK : K.faces.Finite) (hKc : ∀ s ∈ K.faces, s.card ≤ m + 2)
    {ω : K.Orientation (m + 1)} {A A' C : SimplicialComplex ℝ E}
    (hA : A.IsCombinatorialManifoldWithBoundary (m + 1))
    (hA' : A'.IsCombinatorialManifoldWithBoundary (m + 1)) (hC : C.faces.Finite)
    (hCc : ∀ s ∈ C.faces, s.card ≤ m + 1) (hCtop : ∃ s ∈ C.faces, s.card = m + 1)
    (hAA' : A.space ∩ A'.space = C.space) (hAK : A.space ⊆ K.space) (hA'K : A'.space ⊆ K.space)
    {g : E → E} (hg : IsPiecewiseAffineBijOn g A.space A.space) (hfix : EqOn g id C.space)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hs : HasSign ω ω g A.space ε) : ε = 1 :=
  (HasSign.eq_of_adjacent hK hK hKc hKc hA hA' hC hCc hCtop hAA' hAK hA'K hAK hA'K hg
    ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _, bijOn_id _⟩ hfix
    (by rw [hAA', hfix.image_eq, image_id]) hε (.inl rfl) hs (hasSign_id ω _)).symm

end HandleCalculus
