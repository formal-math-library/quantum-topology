import Canon.EulerStructure.Canonical
import Canon.Lemmas.Manifold.SphereFundamentalCycle
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Lemmas.Triangulation.SignedChain
import Canon.Manifold.FundamentalCycle
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# A triangulation with squared tail sums

In barycentric coordinates for numbered vertices the sums from a vertex to the last determine a
point. Squaring all these sums maps every simplex onto itself. Composed with it, a triangulation
keeps its simplices and, on edges, its chain up to a boundary; it is never of class `C¹` when it
has an edge, as each edge then leaves its first vertex with velocity zero.

## Main definitions

* `DefectTQFT.tailSum`, `DefectTQFT.reweight`: the sums and the maps that act on them.
* `DefectTQFT.squared`: the composed triangulation.

## Main results

* `DefectTQFT.isFundamentalCycle_squared`: in dimension one fundamental signs remain so.
* `DefectTQFT.not_isOfClass_squared`: it is not of class `C¹`.
-/

open Finset AbstractSimplicialComplex AlgebraicTopology CategoryTheory Simplicial Opposite
open scoped Manifold

noncomputable section

namespace DefectTQFT

variable {N : ℕ}

/-- The sum of the coordinates from number `k` on. -/
def tailSum (y : Fin N → ℝ) (k : ℕ) : ℝ := ∑ j ∈ univ.filter (fun j : Fin N => k ≤ j), y j

theorem tailSum_eq_add (y : Fin N → ℝ) (i : Fin N) :
    tailSum y i = y i + tailSum y (i + 1) := by
  rw [tailSum, tailSum,
    show univ.filter (fun j : Fin N => (i : ℕ) ≤ j) =
        insert i (univ.filter fun j : Fin N => (i : ℕ) + 1 ≤ j) by
      ext j; simp [Fin.ext_iff]; omega,
    sum_insert (by simp)]

theorem tailSum_eq_zero_of_le (y : Fin N → ℝ) {k : ℕ} (h : N ≤ k) : tailSum y k = 0 := by
  rw [tailSum, sum_eq_zero]
  intro j hj
  have := (mem_filter.1 hj).2
  omega

theorem tailSum_zero (y : Fin N → ℝ) : tailSum y 0 = ∑ j, y j := by
  simp [tailSum]

/-- The point whose tail sums are those of `y` through `φ`. -/
def reweight (φ : ℝ → ℝ) (y : Fin N → ℝ) (i : Fin N) : ℝ :=
  φ (tailSum y i) - φ (tailSum y (i + 1))

theorem tailSum_reweight {φ : ℝ → ℝ} (h0 : φ 0 = 0) (y : Fin N → ℝ) (k : ℕ) :
    tailSum (reweight φ y) k = φ (tailSum y k) := by
  by_cases h : N ≤ k
  · rw [tailSum_eq_zero_of_le _ h, tailSum_eq_zero_of_le _ h, h0]
  · push Not at h
    rw [show k = ((⟨k, h⟩ : Fin N) : ℕ) from rfl, tailSum_eq_add]
    show reweight φ y ⟨k, h⟩ + tailSum (reweight φ y) (k + 1) = _
    rw [tailSum_reweight h0 y (k + 1), reweight]
    show φ (tailSum y k) - φ (tailSum y (k + 1)) + φ (tailSum y (k + 1)) = φ (tailSum y k)
    ring
termination_by N - k

theorem reweight_reweight {φ ψ : ℝ → ℝ} (h0 : φ 0 = 0) (h : ∀ r, 0 ≤ r → ψ (φ r) = r)
    {y : Fin N → ℝ} (hy : ∀ j, 0 ≤ y j) : reweight ψ (reweight φ y) = y := by
  funext i
  rw [reweight, tailSum_reweight h0, tailSum_reweight h0,
    h _ (show 0 ≤ tailSum y i from sum_nonneg fun j _ => hy j),
    h _ (show 0 ≤ tailSum y (i + 1) from sum_nonneg fun j _ => hy j), tailSum_eq_add]
  ring

theorem reweight_mem_closedFace {φ : ℝ → ℝ} (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (hφ : MonotoneOn φ (Set.Ici 0)) {s : Finset (Fin N)} {y : Fin N → ℝ} (hy : y ∈ closedFace s) :
    reweight φ y ∈ closedFace s := by
  have hnn : ∀ k, 0 ≤ tailSum y k := fun k => sum_nonneg fun j _ => hy.1.1 j
  refine ⟨⟨fun i => sub_nonneg.2 (hφ (hnn _) (hnn _) ?_), ?_⟩, fun i hi => ?_⟩
  · rw [tailSum_eq_add y i]
    linarith [hy.1.1 i]
  · rw [← tailSum_zero, tailSum_reweight h0, tailSum_zero, hy.1.2, h1]
  · rw [reweight, tailSum_eq_add y i, hy.2 i hi, zero_add, sub_self]

theorem continuous_reweight {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (reweight φ : (Fin N → ℝ) → Fin N → ℝ) :=
  continuous_pi fun _ => (hφ.comp (continuous_finsetSum _ fun _ _ => continuous_apply _)).sub
    (hφ.comp (continuous_finsetSum _ fun _ _ => continuous_apply _))

theorem monotoneOn_sq : MonotoneOn (fun r : ℝ => r ^ 2) (Set.Ici 0) :=
  fun _ ha _ _ hab => pow_le_pow_left₀ ha hab 2

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

theorem reweight_mem_union {φ : ℝ → ℝ} (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (hφ : MonotoneOn φ (Set.Ici 0)) {y : Fin T.numVertices → ℝ}
    (hy : y ∈ ⋃ s ∈ T.faces, closedFace s) : reweight φ y ∈ ⋃ s ∈ T.faces, closedFace s := by
  obtain ⟨s, hs, hy⟩ := Set.mem_iUnion₂.1 hy
  exact Set.mem_iUnion₂.2 ⟨s, hs, reweight_mem_closedFace h0 h1 hφ hy⟩

/-- Squaring the tail sums, on the realisation. -/
def squareMap : ↥(⋃ s ∈ T.faces, closedFace s) ≃ₜ ↥(⋃ s ∈ T.faces, closedFace s) where
  toFun y := ⟨reweight (· ^ 2) y.1, reweight_mem_union T (by simp) (by simp) monotoneOn_sq y.2⟩
  invFun y := ⟨reweight Real.sqrt y.1, reweight_mem_union T (by simp) (by simp)
    (Real.sqrt_monotone.monotoneOn _) y.2⟩
  left_inv y := Subtype.ext <| reweight_reweight (by simp) (fun _ h => Real.sqrt_sq h) fun j => by
    obtain ⟨s, -, hy⟩ := Set.mem_iUnion₂.1 y.2
    exact hy.1.1 j
  right_inv y := Subtype.ext <| reweight_reweight (φ := Real.sqrt) (ψ := (· ^ 2)) Real.sqrt_zero
    (fun _ h => Real.sq_sqrt h) fun j => by
    obtain ⟨s, -, hy⟩ := Set.mem_iUnion₂.1 y.2
    exact hy.1.1 j
  continuous_toFun := ((continuous_reweight (continuous_id.pow 2)).comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_reweight Real.continuous_sqrt).comp
    continuous_subtype_val).subtype_mk _

/-- The triangulation with the tail sums squared. -/
def squared : TriangulationB X where
  numVertices := T.numVertices
  faces := T.faces
  nonempty_of_mem := T.nonempty_of_mem
  down_closed := T.down_closed
  singleton_mem := T.singleton_mem
  toHomeomorph := (squareMap T).trans T.toHomeomorph

/-- The height of the triangle between an edge and the squared edge. -/
def bendHeight (t : stdSimplex ℝ (Fin 3)) : stdSimplex ℝ (Fin 2) :=
  ⟨![t.1 0 + t.1 2 * (1 - (t.1 1 + t.1 2)),
      t.1 1 + t.1 2 * (t.1 1 + t.1 2)], by
    have h := t.2.2
    rw [Fin.sum_univ_three] at h
    have h0 := t.2.1 0
    have h1 := t.2.1 1
    have h2 := t.2.1 2
    refine ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, ?_⟩
    · simp only [Matrix.cons_val_zero]
      nlinarith
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      positivity
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith⟩

theorem continuous_bendHeight : Continuous bendHeight := by
  have hc : ∀ i : Fin 3, Continuous fun t : stdSimplex ℝ (Fin 3) => t.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  refine Continuous.subtype_mk (continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) _
  · exact (hc 0).add ((hc 2).mul (continuous_const.sub ((hc 1).add (hc 2))))
  · exact (hc 1).add ((hc 2).mul ((hc 1).add (hc 2)))

theorem map_coord {d e : ℕ} (f : Fin d → Fin e) (t : stdSimplex ℝ (Fin d)) (k : Fin e) :
    (stdSimplex.map f t).1 k = ∑ j, if f j = k then t.1 j else 0 := by
  show (stdSimplex.map f t : Fin e → ℝ) k = _
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, sum_filter]
  rfl

theorem stdSimplex_map_apply (s : T.Simplex 1) (t : stdSimplex ℝ (Fin 2)) (k : Fin T.numVertices) :
    (stdSimplex.map s.vertex t).1 k =
      (if k = s.vertex 0 then t.1 0 else 0) + if k = s.vertex 1 then t.1 1 else 0 := by
  rw [map_coord, Fin.sum_univ_two]
  simp only [eq_comm (a := k)]

theorem reweight_map (s : T.Simplex 1) (t : stdSimplex ℝ (Fin 2)) :
    reweight (· ^ 2) (stdSimplex.map s.vertex t).1 = fun k =>
      (if k = s.vertex 0 then 1 - t.1 1 ^ 2 else 0) + if k = s.vertex 1 then t.1 1 ^ 2 else 0 := by
  have hlt : s.vertex 0 < s.vertex 1 := s.vertex.strictMono (by decide)
  have h := t.2.2
  rw [Fin.sum_univ_two] at h
  have htail : ∀ m, tailSum (stdSimplex.map s.vertex t).1 m =
      (if m ≤ (s.vertex 0 : ℕ) then t.1 0 else 0) +
        if m ≤ (s.vertex 1 : ℕ) then t.1 1 else 0 := by
    intro m
    simp only [tailSum, stdSimplex_map_apply, sum_add_distrib, sum_ite_eq', mem_filter, mem_univ,
      true_and]
  funext k
  rw [reweight, htail, htail]
  rcases eq_or_ne k (s.vertex 0) with rfl | hk0
  · rw [if_pos le_rfl, if_pos (Fin.lt_def.1 hlt).le, if_neg (by omega),
      if_pos (by have := Fin.lt_def.1 hlt; omega), if_pos rfl, if_neg hlt.ne, h]
    ring
  rcases eq_or_ne k (s.vertex 1) with rfl | hk1
  · rw [if_neg (by have := Fin.lt_def.1 hlt; omega), if_pos le_rfl,
      if_neg (by have := Fin.lt_def.1 hlt; omega), if_neg (by omega), if_neg hlt.ne', if_pos rfl]
    ring
  rw [if_neg hk0, if_neg hk1]
  have h0 : (k : ℕ) ≠ (s.vertex 0 : ℕ) := fun e => hk0 (Fin.ext e)
  have h1 : (k : ℕ) ≠ (s.vertex 1 : ℕ) := fun e => hk1 (Fin.ext e)
  have e0 : ((k : ℕ) ≤ s.vertex 0 ↔ (k : ℕ) + 1 ≤ s.vertex 0) := by omega
  have e1 : ((k : ℕ) ≤ s.vertex 1 ↔ (k : ℕ) + 1 ≤ s.vertex 1) := by omega
  simp only [e0, e1]
  ring

/-- The constant edge at a point bounds the constant triangle at it. -/
theorem boundary_const_tri (x : X) :
    singularChainBoundary X (1 + 1)
        (Finsupp.single (SingularSimplex.ofMap (ContinuousMap.const _ x)) (1 : ℤ)) =
      Finsupp.single (SingularSimplex.ofMap (ContinuousMap.const _ x)) 1 := by
  rw [singularChainBoundary_single_eq_sum_single, Fin.sum_univ_three]
  simp only [SingularSimplex.δ_ofMap, ContinuousMap.const_comp]
  simp

/-- A squared edge differs from the edge by a boundary. -/
theorem exists_boundary_squared_edge (s : T.Simplex 1) :
    ∃ w : singularChain X 2, singularChainBoundary X (1 + 1) w =
      Finsupp.single (TriangulationB.Simplex.toSSet (T := squared T) s) 1 -
        Finsupp.single s.toSSet 1 := by
  let g : C(stdSimplex ℝ (Fin 2), X) := s.toSingular
  let H : C(stdSimplex ℝ (Fin 3), X) := g.comp ⟨bendHeight, continuous_bendHeight⟩
  let x : X := g (stdSimplex.vertex 1)
  refine ⟨Finsupp.single (SingularSimplex.ofMap (ContinuousMap.const _ x)) 1 -
    Finsupp.single (SingularSimplex.ofMap H) 1, ?_⟩
  rw [map_sub, boundary_const_tri, singularChainBoundary_single_eq_sum_single,
    Fin.sum_univ_three]
  simp only [SingularSimplex.δ_ofMap]
  have hsum : ∀ t : stdSimplex ℝ (Fin 2), t.1 0 + t.1 1 = 1 := fun t => by
    simpa [Fin.sum_univ_two] using t.2.2
  have hface : ∀ t : stdSimplex ℝ (Fin 2),
      ((stdSimplex.map (0 : Fin 3).succAbove t).1 = ![0, t.1 0, t.1 1]) ∧
        ((stdSimplex.map (1 : Fin 3).succAbove t).1 = ![t.1 0, 0, t.1 1]) ∧
          (stdSimplex.map (2 : Fin 3).succAbove t).1 = ![t.1 0, t.1 1, 0] := fun t => by
    refine ⟨?_, ?_, ?_⟩ <;> funext j <;> rw [map_coord, Fin.sum_univ_two] <;> fin_cases j <;>
      simp [Fin.succAbove]
  have h0 : H.comp ⟨stdSimplex.map (0 : Fin 3).succAbove, stdSimplex.continuous_map _⟩ =
      ContinuousMap.const _ x := by
    ext t
    have hz := (hface t).1
    rw [Fin.succAbove_zero] at hz
    refine congrArg g (Subtype.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))
    · simp [bendHeight, hz]
      exact Or.inr (by linarith [hsum t])
    · simp [bendHeight, hz]
      linear_combination (t.1 1 + 1) * hsum t
  have h2 : H.comp ⟨stdSimplex.map (2 : Fin 3).succAbove, stdSimplex.continuous_map _⟩ =
      s.toSingular := by
    ext t
    refine congrArg g (Subtype.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))) <;>
      simp [bendHeight, (hface t).2.2]
  have h1 : H.comp ⟨stdSimplex.map (1 : Fin 3).succAbove, stdSimplex.continuous_map _⟩ =
      TriangulationB.Simplex.toSingular (T := squared T) s := by
    ext t
    refine congrArg T.toHomeomorph (Subtype.ext ?_)
    show (stdSimplex.map s.vertex (bendHeight (stdSimplex.map (1 : Fin 3).succAbove t))).1 =
      reweight (· ^ 2) (stdSimplex.map s.vertex t).1
    rw [reweight_map]
    funext k
    rw [stdSimplex_map_apply]
    have e1 : (bendHeight (stdSimplex.map (1 : Fin 3).succAbove t)).1 1 = t.1 1 ^ 2 := by
      simp [bendHeight, (hface t).2.1]
      ring
    have e0 : (bendHeight (stdSimplex.map (1 : Fin 3).succAbove t)).1 0 = 1 - t.1 1 ^ 2 := by
      have := hsum (bendHeight (stdSimplex.map (1 : Fin 3).succAbove t))
      linarith
    rw [e0, e1]
  rw [h0, h1, h2]
  show _ = Finsupp.single (SingularSimplex.ofMap _) 1 - Finsupp.single (SingularSimplex.ofMap _) 1
  simp
  abel

/-- The chain of the squared triangulation differs from that of the triangulation by a
boundary. -/
theorem exists_boundary_squared (ε : T.Simplex 1 → ℤˣ) :
    ∃ w : singularChain X 2, (squared T).signedChain (d := 1) ε =
      T.signedChain ε + singularChainBoundary X (1 + 1) w := by
  classical
  choose w hw using exists_boundary_squared_edge T
  refine ⟨∑ s : T.Simplex 1, ((ε s : ℤˣ) : ℤ) • w s, ?_⟩
  simp only [map_sum, map_smul, hw, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one,
    sum_sub_distrib]
  show (∑ s : T.Simplex 1, _) = T.signedChain ε + (_ - T.signedChain ε)
  rw [add_sub_cancel]

/-- Fundamental signs of edges are fundamental for the squared triangulation. -/
theorem isFundamentalCycle_squared {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M}
    {T : TriangulationB M} {ε : T.Simplex 1 → ℤˣ}
    (h : Manifold.IsFundamentalCycle o (T.signedChain ε)) :
    Manifold.IsFundamentalCycle o ((squared T).signedChain (d := 1) ε) := by
  obtain ⟨W, hW⟩ := exists_boundary_squared T ε
  rw [hW]
  obtain ⟨hn, hb, hloc⟩ := h
  refine ⟨hn, ?_, fun x hx => ?_⟩
  · rw [map_add, singularChainBoundary_singularChainBoundary, add_zero]
    exact hb
  · obtain ⟨a, b, t₀, τ, w, u, c, h1, h2, h3, h4, h5, h6, h7⟩ := hloc x hx
    refine ⟨a, b, t₀, τ, w + W, u, c, h1, h2, h3, h4, h5, h6, ?_⟩
    rw [map_add, h7]
    abel

/-- With an edge the squared triangulation is not of class `C¹`. -/
theorem not_isOfClass_squared {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {T : TriangulationB M}
    (hT : T.IsOfClass I 1) (s : T.Simplex 1) : ¬ (squared T).IsOfClass I 1 := by
  classical
  intro hS
  obtain ⟨g, hg, hC, -⟩ := hT.2 s.1 s.2.1
  obtain ⟨g', hg', -, hinj⟩ := hS.2 s.1 s.2.1
  set a := s.vertex 0
  set b := s.vertex 1
  have hab : (a : ℕ) < b := s.vertex.strictMono (show (0 : Fin 2) < 1 by decide)
  set p : (Fin T.numVertices → ℝ) → Fin T.numVertices → ℝ := reweight (· ^ 2)
  set y₀ : Fin T.numVertices → ℝ := Pi.single a 1
  set v : Fin T.numVertices → ℝ := Pi.single b 1 - Pi.single a 1
  have hy₀ : y₀ ∈ closedFace s.1 := by
    refine ⟨single_mem_stdSimplex ℝ a, fun i hi => Pi.single_eq_of_ne ?_ _⟩
    rintro rfl
    exact hi (Finset.orderEmbOfFin_mem s.1 s.2.2 0)
  have hmaps : Set.MapsTo p (closedFace s.1) (closedFace s.1) :=
    fun y hy => reweight_mem_closedFace (by simp) (by simp) monotoneOn_sq hy
  let G : ℕ → (Fin T.numVertices → ℝ) →L[ℝ] ℝ := fun m =>
    ∑ j ∈ univ.filter (fun j : Fin T.numVertices => m ≤ j),
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T.numVertices => ℝ) j
  have hG : ∀ m y, G m y = tailSum y m := fun m y => by simp [G, tailSum]
  let P : (Fin T.numVertices → ℝ) →L[ℝ] (Fin T.numVertices → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin T.numVertices =>
      (2 * tailSum y₀ i) • G i - (2 * tailSum y₀ (i + 1)) • G (i + 1)
  have hsq : ∀ m, HasFDerivAt (fun y => tailSum y m ^ 2) ((2 * tailSum y₀ m) • G m) y₀ := by
    intro m
    have h := ((G m).hasFDerivAt (x := y₀)).pow 2
    simp only [hG] at h
    simpa using h
  have hp : HasFDerivAt p P y₀ := hasFDerivAt_pi.2 fun i => (hsq i).sub (hsq (i + 1))
  have hPv : P v = 0 := by
    have hm : ∀ m, tailSum y₀ m * G m v = 0 := by
      intro m
      have e1 : ∀ c : Fin T.numVertices, tailSum (Pi.single c 1) m =
          if m ≤ (c : ℕ) then 1 else 0 := fun c => by
        simp [tailSum]
      rw [map_sub, hG, hG, show tailSum y₀ m = _ from e1 a, e1]
      split_ifs <;> simp
      omega
    funext i
    simp only [P, ContinuousLinearMap.pi_apply, sub_apply, smul_apply,
      smul_eq_mul, Pi.zero_apply]
    linear_combination (2 : ℝ) * hm i - (2 : ℝ) * hm (i + 1)
  have hL := ((hC (p y₀) (hmaps hy₀)).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have hcomp := hL.comp y₀ (hasMFDerivAt_iff_hasFDerivAt.2 hp).hasMFDerivWithinAt hmaps
  have heq : ∀ y ∈ closedFace s.1, g' y = g (p y) := fun y hy => by
    have hu : y ∈ ⋃ t ∈ T.faces, closedFace t := Set.mem_iUnion₂.2 ⟨s.1, s.2.1, hy⟩
    rw [hg' ⟨y, hu⟩ hy]
    exact (hg (squareMap T ⟨y, hu⟩) (hmaps hy)).symm
  have hsupp : ∀ i : Fin T.numVertices, i ∉ s.1 → v i = 0 := fun i hi => by
    have ha : a ∈ s.1 := Finset.orderEmbOfFin_mem s.1 s.2.2 0
    have hb : b ∈ s.1 := Finset.orderEmbOfFin_mem s.1 s.2.2 1
    show (Pi.single b 1 - Pi.single a 1 : Fin T.numVertices → ℝ) i = 0
    rw [Pi.sub_apply, Pi.single_eq_of_ne (fun e : i = b => hi (e ▸ hb)),
      Pi.single_eq_of_ne (fun e : i = a => hi (e ▸ ha)), sub_zero]
  have hvsum : ∑ i, v i = 0 := by
    show ∑ i, (Pi.single b 1 - Pi.single a 1 : Fin T.numVertices → ℝ) i = 0
    simp
  have hv : v = 0 := hinj y₀ hy₀ _ (hcomp.congr_mono heq (heq _ hy₀) subset_rfl) v hsupp hvsum
    (by
      show (mfderivWithin _ _ _ _ _) (P v) = 0
      rw [hPv]
      exact (mfderivWithin _ _ _ _ _).map_zero)
  have := congrFun hv b
  have hne : b ≠ a := fun e => by omega
  simp [v, Pi.single_eq_of_ne hne] at this

end DefectTQFT

end
