/-
Triangulations of two pieces of space that correspond on the frontiers.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SpaceComplexes

/-!
# Matched triangulations

The frontier of a polyhedron of space is triangulated finely enough for a map to another and for a
further map to be affine on every simplex; the images refine the frontier of the other polyhedron
and are pulled back, so that the map is simplicial.  Both refinements are coned inside and numbered
as lists of tetrahedra.

## Main results

* `LowDimensionalTopology.Tower.exists_matched_triangulations`: **the matched triangulations**.

This file contains auxiliary lemmas only.
-/

open Set Function Diagram NormalSurfaces NormalSurfaces.Conjugacy
open Manifold3 (tetrahedraSpace)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The size of matched triangulations. -/
theorem matchedSize_le {t N K w : ℕ} :
    let n₀ := (128 * t + 4) ^ 12
    let n₁ := (128 * n₀ + 2 * ((3 + w) * (N * K) ^ 2) + 2) ^ 12
    let n₂ := (128 * (n₁ + n₀) + 2) ^ 12
    let n₃ := (128 * (n₂ + n₀) + 2) ^ 12
    4 * (4 * n₃ + n₀ + 1) ^ 4 ≤ iteratedExp 40 (t + N + K + w + 10) := by
  intro n₀ n₁ n₂ n₃
  set x := t + N + K + w + 10 with hx
  have hx0 : 0 < x := by omega
  have up : ∀ {a j k}, j ≤ k → a ≤ iteratedExp j x → a ≤ iteratedExp k x := fun h ha =>
    ha.trans (iteratedExp_le_iteratedExp h le_rfl)
  have small : ∀ {c k}, c ≤ 1024 → 1 ≤ k → c ≤ iteratedExp k x := fun {c k} hc hk =>
    up hk (hc.trans (by
      rw [iteratedExp_succ, iteratedExp_zero]
      exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (show 10 ≤ x by omega))))
  have lin : ∀ {a b c k}, c ≤ 1024 → 1 ≤ k → a ≤ iteratedExp k x → b ≤ iteratedExp k x →
      c * a + b ≤ iteratedExp (k + 3) x := fun hc hk ha hb =>
    iteratedExp_linear_le hx0 (small hc hk) ha hb
  have poly : ∀ {a k}, 1 ≤ k → a ≤ iteratedExp k x → a ^ 12 ≤ iteratedExp (k + 3) x :=
    fun hk ha => iteratedExp_pow_le hx0 ha (small (by norm_num) hk)
  have self : ∀ {a}, a ≤ x → a ≤ iteratedExp 1 x := fun ha =>
    ha.trans (self_le_iteratedExp 1 x)
  have h₀ : n₀ ≤ iteratedExp 7 x := poly (k := 4) (by norm_num)
    (lin (by norm_num) le_rfl (self (by omega)) (small (by norm_num) le_rfl))
  have hsq : (3 + w) * (N * K) ^ 2 ≤ iteratedExp 8 x :=
    iteratedExp_mul_le (k := 6) hx0 (up (by norm_num) (self (by omega))) (iteratedExp_pow_le hx0
      (iteratedExp_mul_le (k := 1) hx0 (self (by omega)) (self (by omega)))
      (small (by norm_num) (by norm_num)))
  have h₁ : n₁ ≤ iteratedExp 18 x := poly (k := 15) (by norm_num) (by
    rw [add_assoc]
    exact lin (k := 12) (by norm_num) (by norm_num) (up (by norm_num) h₀)
      (lin (k := 9) (by norm_num) (by norm_num) (up (by norm_num) hsq)
        (small (by norm_num) (by norm_num))))
  have hsum : ∀ {a b k}, a ≤ iteratedExp k x → b ≤ iteratedExp k x →
      a + b ≤ iteratedExp (k + 1) x := fun {a b k} ha hb =>
    le_trans (by omega) (two_mul_iteratedExp_le k hx0)
  have h₂ : n₂ ≤ iteratedExp 25 x := poly (k := 22) (by norm_num)
    (lin (k := 19) (by norm_num) (by norm_num) (hsum h₁ (up (by norm_num) h₀))
      (small (by norm_num) (by norm_num)))
  have h₃ : n₃ ≤ iteratedExp 32 x := poly (k := 29) (by norm_num)
    (lin (k := 26) (by norm_num) (by norm_num) (hsum h₂ (up (by norm_num) h₀))
      (small (by norm_num) (by norm_num)))
  have h₄ : (4 * n₃ + n₀ + 1) ^ 4 ≤ iteratedExp 38 x := by
    refine iteratedExp_pow_le (k := 35) hx0 ?_ (small (by norm_num) (by norm_num))
    rw [add_assoc]
    exact lin (k := 32) (by norm_num) (by norm_num) h₃
      (hsum (up (by norm_num : 7 ≤ 31) h₀) (small (by norm_num) (by norm_num)))
  exact iteratedExp_mul_le hx0 (small (by norm_num) (by norm_num)) h₄

open scoped Classical in
/-- Two polyhedra have complexes with subcomplexes on the frontiers that `g` carries onto each
other simplex by simplex, with `f` affine on the first one. -/
theorem exists_matched_complexes {t N K : ℕ} {X X' : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
        {f : EuclideanSpace ℝ (Fin 3) → W}
    (hX : IsPolyhedronWith t X) (hX' : IsPolyhedronWith t X')
    (hg : HasPiecesOn N g (frontier X)) (hgc : ContinuousOn g (frontier X))
    (hgb : BijOn g (frontier X) (frontier X'))
    (hf : HasPiecesOn K f (frontier X)) (hfc : ContinuousOn f (frontier X)) :
    ∃ n m U B U' B', 4 * n ≤ iteratedExp 40 (t + N + K + Module.finrank ℝ W + 10) ∧
      IsSpaceComplex n U X ∧ IsSpaceComplex m B (frontier X) ∧ B ⊆ U ∧
      IsSpaceComplex n U' X' ∧ IsSpaceComplex m B' (frontier X') ∧ B' ⊆ U' ∧
      ∀ s ∈ B, (∃ φ : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] W, EqOn f φ
          (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))) ∧
        (∃ φ : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3), EqOn g φ
            (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))) ∧
        ∃ s' ∈ B', ∀ v ∈ s, g v ∈ s' := by
  set n₀ := (128 * t + 4) ^ 12 with hn₀
  set n₁ := (128 * n₀ + 2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3) × W) *
      (N * K) ^ 2) + 2) ^ 12 with hn₁
  set n₂ := (128 * (n₁ + n₀) + 2) ^ 12 with hn₂
  set n₃ := (128 * (n₂ + n₀) + 2) ^ 12 with hn₃
  set n₄ := (4 * n₃ + n₀ + 1) ^ 4 with hn₄
  have hbound : 4 * n₄ ≤ iteratedExp 40 (t + N + K + Module.finrank ℝ W + 10) := by
    have h := matchedSize_le (t := t) (N := N) (K := K) (w := Module.finrank ℝ W)
    have hw : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3) × W) = 3 + Module.finrank ℝ W := by
      rw [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin]
    simpa only [hn₄, hn₃, hn₂, hn₁, hn₀, hw] using h
  obtain ⟨T, A, hT, hA, hAT⟩ := hX.exists_frontierComplex
  obtain ⟨T', A', hT', hA', hAT'⟩ := hX'.exists_frontierComplex
  -- fine enough for both maps
  have hfr : IsPolyhedronWith n₀ (frontier X) := by
    rw [hA.union_eq]
    refine ((IsPolyhedronWith.biUnion_finset A (B := 1)) fun s hs => ?_).mono
      ((mul_one _).trans_le hA.card_le)
    exact isPolyhedronWith_convexHull_finset (hA.simplex s hs).1 (hA.simplex s hs).2.1
  obtain ⟨Ag, hAg⟩ := hg
  obtain ⟨Af, hAf⟩ := hf
  have hgf : HasPiecesOn (N * K) (fun y => (g y, f y)) (frontier X) :=
    ⟨fun p => (Ag (finProdFinEquiv.symm p).1).prod (Af (finProdFinEquiv.symm p).2),
      fun y hy => by
        obtain ⟨i, hi⟩ := hAg y hy
        obtain ⟨j, hj⟩ := hAf y hy
        exact ⟨finProdFinEquiv (i, j), by simp [hi, hj]⟩⟩
  obtain ⟨A₁, hcard₁, hs₁, hglue₁, hun₁, -⟩ := hfr.exists_complex_affine hgf (hgc.prodMk hfc)
  have hA₁ : IsSpaceComplex n₁ A₁ (frontier X) := ⟨hcard₁, fun s hs => ⟨(hs₁ s hs).1,
    (hs₁ s hs).2.1, (hs₁ s hs).2.2.1, (hs₁ s hs).2.2.2.1⟩, hglue₁, hun₁⟩
  have haff₁ : ∀ s ∈ A₁, (∃ φ : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3), EqOn g φ
      (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))) ∧
      ∃ φ : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] W, EqOn f φ (convexHull ℝ
          (s : Set (EuclideanSpace ℝ (Fin 3)))) := fun s hs => by
    obtain ⟨φ, hφ⟩ := (hs₁ s hs).2.2.2.2
    exact ⟨⟨(LinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) W).toAffineMap.comp φ,
        fun y hy => congrArg Prod.fst (hφ hy)⟩,
      ⟨(LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) W).toAffineMap.comp φ,
          fun y hy => congrArg Prod.snd (hφ hy)⟩⟩
  obtain ⟨A₂, hA₂, href₂⟩ := hA₁.exists_refinement hA
  have haff₂ : ∀ s ∈ A₂, ∃ φ : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3), EqOn g φ
      (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) := fun s hs => by
    obtain ⟨⟨a, ha, hsa⟩, -⟩ := href₂ s hs
    obtain ⟨φ, hφ⟩ := (haff₁ a ha).1
    exact ⟨φ, hφ.mono hsa⟩
  obtain ⟨hgA₂, hgA₂hull⟩ := hA₂.image hgb.injOn haff₂
  rw [hgb.image_eq] at hgA₂
  obtain ⟨B', hB', href'⟩ := hgA₂.exists_refinement hA'
  -- back by the inverse
  set gi := Function.invFunOn g (frontier X) with hgi
  have hgileft : ∀ y ∈ frontier X, gi (g y) = y := hgb.injOn.leftInvOn_invFunOn
  have hgiinj : InjOn gi (frontier X') := fun y hy z hz e => by
    rw [← Function.invFunOn_eq (hgb.surjOn hy), ← Function.invFunOn_eq (hgb.surjOn hz)]
    exact congrArg g e
  have hgiX : gi '' frontier X' = frontier X := by
    refine subset_antisymm ?_ fun y hy => ⟨g y, hgb.mapsTo hy, hgileft y hy⟩
    rintro _ ⟨y, hy, rfl⟩
    exact Function.invFunOn_mem (hgb.surjOn hy)
  have hback : ∀ s ∈ B', ∃ a ∈ A₂, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      g '' convexHull ℝ (a : Set (EuclideanSpace ℝ (Fin 3))) :=
    fun s hs => by
      obtain ⟨⟨a', ha', hsa⟩, -⟩ := href' s hs
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
      exact ⟨a, ha, hgA₂hull a ha ▸ hsa⟩
  have haffi : ∀ s ∈ B', ∃ φ : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3), EqOn gi φ
      (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) := fun s hs => by
    obtain ⟨a, ha, hsa⟩ := hback s hs
    obtain ⟨φ, hφ⟩ := haff₂ a ha
    obtain ⟨ψ, hψ⟩ := exists_affine_leftInverse (convex_convexHull ℝ _) φ
      (hφ.injOn_iff.1 (hgb.injOn.mono (hA₂.hull_subset ha)))
    refine ⟨ψ, fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := hsa hy
    rw [hgileft z (hA₂.hull_subset ha hz), hφ hz, hψ z hz]
  obtain ⟨hB, hBhull⟩ := hB'.image hgiinj haffi
  rw [hgiX] at hB
  set B := B'.image (Finset.image gi) with hBdef
  have hBA : ∀ s ∈ B, ∃ a ∈ A₂, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ convexHull ℝ
      (a : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro s hs
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨a, ha, hsa⟩ := hback s' hs'
    refine ⟨a, ha, ?_⟩
    rw [hBhull s' hs']
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hsa hy
    rwa [hgileft z (hA₂.hull_subset ha hz)]
  have haffB : ∀ s ∈ B, (∃ φ : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3), EqOn g φ
      (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))) ∧
      ∃ φ : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] W, EqOn f φ (convexHull ℝ
          (s : Set (EuclideanSpace ℝ (Fin 3)))) := fun s hs => by
    obtain ⟨a, ha, hsa⟩ := hBA s hs
    obtain ⟨⟨a₁, ha₁, haa⟩, -⟩ := href₂ a ha
    obtain ⟨⟨φ, hφ⟩, ψ, hψ⟩ := haff₁ a₁ ha₁
    exact ⟨⟨φ, hφ.mono (hsa.trans haa)⟩, ψ, hψ.mono (hsa.trans haa)⟩
  -- coned inside
  have hcone : ∀ {Y : Set (EuclideanSpace ℝ (Fin 3))} {T C A : Finset
      (Finset (EuclideanSpace ℝ (Fin 3)))}, IsSpaceComplex n₀ T Y →
      IsSpaceComplex n₃ C (frontier Y) → IsSpaceComplex n₀ A (frontier Y) → A ⊆ T →
      (∀ s ∈ C, ∃ a ∈ A, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ convexHull ℝ
          (a : Set (EuclideanSpace ℝ (Fin 3)))) →
      ∃ U, IsSpaceComplex n₄ U Y ∧ C ⊆ U := by
    intro Y T C A hT hC hA hAT hCA
    obtain ⟨U, hcard, hU, hglue, hun, -, hCU⟩ := exists_coned_refinement
      (fun s hs => ⟨(hT.simplex s hs).2.2.1, (hT.simplex s hs).2.2.2⟩) hT.inter
      (fun s hs => ⟨(hC.simplex s hs).1, (hC.simplex s hs).2.2.1, (hC.simplex s hs).2.2.2⟩)
      hC.inter hC.union_eq fun s hs => by
        obtain ⟨a, ha, hsa⟩ := hCA s hs
        exact ⟨a, hAT ha, hsa, hA.hull_subset ha⟩
    refine ⟨U, ⟨hcard.trans ?_, fun s hs => ⟨(hU s hs).1, by simpa using (hU s hs).2.1,
      (hU s hs).2.2.1, (hU s hs).2.2.2.1⟩, hglue, hT.union_eq.trans hun⟩, hCU⟩
    rw [finrank_euclideanSpace, Fintype.card_fin]
    refine Nat.pow_le_pow_left ?_ _
    have := hT.card_le
    have := hC.card_le
    omega
  obtain ⟨U, hU, hBU⟩ := hcone hT hB hA hAT fun s hs => by
    obtain ⟨a, ha, hsa⟩ := hBA s hs
    obtain ⟨-, b, hb, hab⟩ := href₂ a ha
    exact ⟨b, hb, hsa.trans hab⟩
  obtain ⟨U', hU', hBU'⟩ := hcone hT' hB' hA' hAT' fun s hs => (href' s hs).2
  refine ⟨n₄, n₃, U, B, U', B', hbound, hU, hB, hBU, hU', hB', hBU', fun s hs =>
    ⟨(haffB s hs).2, (haffB s hs).1, ?_⟩⟩
  obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hs
  refine ⟨s', hs', fun v hv => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
  rwa [Function.invFunOn_eq (hgb.surjOn (hB'.hull_subset hs' (subset_convexHull ℝ _ hw)))]

/-- **Matched triangulations.**  Two polyhedra with a map `g` of the frontiers and a map `f` of the
first one have triangulations whose frontiers correspond under `g`, with `f` affine on the frontier
faces. -/
theorem exists_matched_triangulations {t N K : ℕ} {X X' : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
        {f : EuclideanSpace ℝ (Fin 3) → W}
    (hX : IsPolyhedronWith t X) (hX' : IsPolyhedronWith t X')
    (hreg : X ⊆ closure (interior X)) (hreg' : X' ⊆ closure (interior X'))
    (hg : HasPiecesOn N g (frontier X)) (hgc : ContinuousOn g (frontier X))
    (hgb : BijOn g (frontier X) (frontier X'))
    (hf : HasPiecesOn K f (frontier X)) (hfc : ContinuousOn f (frontier X)) :
    let B := iteratedExp 40 (t + N + K + Module.finrank ℝ W + 10)
    ∃ d d' P P' σ, IsBandTriangulation B X d P ∧ IsBandTriangulation B X' d' P' ∧
      IsFrontierRelabelling X g P P' σ ∧
      ∀ u ∈ tetrahedraSpace d, P u ∈ frontier X → ∃ φ : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] W,
        ∀ v ∈ stdSimplex ℝ (Fin (d.1 + 1)), (∀ i, u i = 0 → v i = 0) → f (P v) = φ (P v) := by
  classical
  obtain ⟨n, m, U, B, U', B', hbound, hU, hB, hBU, hU', hB', hBU', hcarry⟩ :=
    exists_matched_complexes hX hX' hg hgc hgb hf hfc
  obtain ⟨d, P, hP, hPfr, -⟩ := hU.exists_list hB hBU hreg
  obtain ⟨d', P', hP', -, hP'lab⟩ := hU'.exists_list hB' hBU' hreg'
  obtain ⟨σ, hσ⟩ := exists_frontierRelabelling hP hP' hgb.injOn (fun _ hs => hB.hull_subset hs)
    hPfr hP'lab fun s hs => (hcarry s hs).2
  intro size
  refine ⟨d, d', P, P', σ, hP.mono hbound, hP'.mono hbound, hσ, fun u hu hufr => ?_⟩
  obtain ⟨s, hs, hsu⟩ := hPfr u hu hufr
  obtain ⟨⟨φ, hφ⟩, -⟩ := hcarry s hs
  exact ⟨φ, fun v hv hzero => hφ (map_mem_convexHull hv fun i hi =>
    (hsu i fun h => hi (hzero i h)).2)⟩

end LowDimensionalTopology.Tower
