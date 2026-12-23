/-
The data of Turaev's correspondence of Euler structures on a triangulated three-torus.
-/
import Canon.Lemmas.EulerStructure.SphereCanonical
import Canon.Lemmas.EulerStructure.TorusField
import Canon.Lemmas.EulerStructure.TorusKuhnField
import Canon.Lemmas.Manifold.TorusCubeChart
import Mathlib.Topology.UrysohnsLemma

/-!
# An Euler structure of the triangulated three-torus

The torus `ℝ³ / ℤ³` is triangulated by `27` cubes, each cut into six tetrahedra.  The singular
field of this triangulation is nowhere a non-positive multiple of the constant field `(1, 1, 1)`
near the planes `x j = 1 / 48`, so a multiple of that field, supported in the cube that these
planes bound, removes all its zeros.  The field so obtained is homologous to the parallel field
in the direction of the first coordinate: the canonical correspondence of Turaev relates the
parallel field to the Euler structure of a spider in the cube.

## Main results

* `TorusKuhn.signedCellSum_one_torusKuhnCW`: the alternating number of simplices is zero.
* `TorusKuhn.exists_eulerChain_torusKuhn`: an Euler chain through the barycentres inside a ball
  and coefficients without zeros, homologous to the parallel field, which are outside the ball
  those of the singular field.
-/

open scoped Manifold
open Set Metric Topology Topology.CWComplex AlgebraicTopology AbstractSimplicialComplex
  Manifold.FlatTorus

namespace TorusKuhn

/-- The triangulation of the torus `ℝᵈ / ℤᵈ` by cubes cut into simplices. -/
noncomputable def triangulation (d : ℕ) : TriangulationB (Manifold.FlatTorus d) :=
  TriangulationB.ofHomeomorph (complex d) (homeomorph d)

/-- The CW structure of the torus triangulated by cubes cut into simplices. -/
@[reducible] noncomputable def torusKuhnCW (d : ℕ) :
    Topology.CWComplex (univ : Set (Manifold.FlatTorus d)) :=
  (triangulation d).cwComplex

attribute [local instance] torusKuhnCW

/-- The CW structure of the triangulated torus is finite. -/
theorem finite_torusKuhnCW (d : ℕ) :
    Topology.RelCWComplex.Finite (univ : Set (Manifold.FlatTorus d)) :=
  (triangulation d).finite_cwComplex

attribute [local instance] finite_torusKuhnCW

/-- The chains of sets of coordinates that start with the empty set. -/
abbrev BasedChain (d : ℕ) : Type :=
  {C : Finset (Finset (Fin d)) // ∅ ∈ C ∧ ∀ S ∈ C, ∀ T ∈ C, S ⊆ T ∨ T ⊆ S}

/-- The simplices of the triangulated torus: a lowest vertex and a chain of sets starting with
the empty set. -/
theorem bijective_image_cubeVertex (d : ℕ) : Function.Bijective
    (fun p : (Fin d → Fin 3) × BasedChain d =>
      (⟨p.2.1.image (cubeVertex p.1), ⟨⟨cubeVertex p.1 ∅, Finset.mem_image_of_mem _ p.2.2.1⟩, p.1,
        fun k hk => by
          obtain ⟨S, -, rfl⟩ := Finset.mem_image.1 hk
          exact ⟨S, rfl⟩,
        fun S T hS hT => by
          obtain ⟨S', hS', eS⟩ := Finset.mem_image.1 hS
          obtain ⟨T', hT', eT⟩ := Finset.mem_image.1 hT
          rw [← cubeVertex_injective _ eS, ← cubeVertex_injective _ eT]
          exact p.2.2.2 S' hS' T' hT'⟩⟩ :
        {s : Finset (Fin (3 ^ d)) // s ∈ (complex d).faces})) := by
  classical
  constructor
  · rintro ⟨b, C, hC0, hC⟩ ⟨b', C', hC0', hC'⟩ h
    have h' : C.image (cubeVertex b) = C'.image (cubeVertex b') := congrArg Subtype.val h
    obtain ⟨S, -, hS⟩ := Finset.mem_image.1 (h' ▸ Finset.mem_image_of_mem (cubeVertex b) hC0)
    obtain ⟨T, -, hT⟩ := Finset.mem_image.1 (h'.symm ▸ Finset.mem_image_of_mem (cubeVertex b') hC0')
    have key : ∀ (u v : Fin 3) (p q : Bool), (if p then u + 1 else u) = v →
        (if q then v + 1 else v) = u → u = v := by decide
    have hbb : b = b' := by
      funext j
      have h1 := congrArg (fun k => level k j) hT
      have h2 := congrArg (fun k => level k j) hS
      simp only [level_cubeVertex, Finset.notMem_empty, if_false] at h1 h2
      refine key (b j) (b' j) (decide (j ∈ T)) (decide (j ∈ S)) ?_ ?_
      · simpa using h1
      · simpa using h2
    subst hbb
    exact Prod.ext rfl (Subtype.ext (Finset.image_injective (cubeVertex_injective b) h'))
  · rintro ⟨s, hne, b, hcube, hchain⟩
    let C₀ : Finset (Finset (Fin d)) := Finset.univ.filter fun S => cubeVertex b S ∈ s
    have hC₀ : C₀.Nonempty := by
      obtain ⟨k, hk⟩ := hne
      obtain ⟨S, rfl⟩ := hcube k hk
      exact ⟨S, Finset.mem_filter.2 ⟨Finset.mem_univ S, hk⟩⟩
    obtain ⟨m, hm, hmin⟩ := C₀.exists_minimal hC₀
    have hsub : ∀ S ∈ C₀, m ⊆ S := fun S hS =>
      (hchain m S (Finset.mem_filter.1 hm).2 (Finset.mem_filter.1 hS).2).elim id
        fun h => hmin hS h
    let b' : Fin d → Fin 3 := fun j => if j ∈ m then b j + 1 else b j
    have hrep : ∀ S ∈ C₀, cubeVertex b' (S \ m) = cubeVertex b S := fun S hS => by
      unfold cubeVertex
      congr 1
      funext j
      by_cases hj : j ∈ m
      · simp [b', hj, hsub S hS hj]
      · simp [b', hj]
    refine ⟨(b', ⟨C₀.image (· \ m), Finset.mem_image.2 ⟨m, hm, sdiff_self⟩, ?_⟩),
      Subtype.ext ?_⟩
    · intro S hS T hT
      obtain ⟨S', hS', rfl⟩ := Finset.mem_image.1 hS
      obtain ⟨T', hT', rfl⟩ := Finset.mem_image.1 hT
      exact (hchain S' T' (Finset.mem_filter.1 hS').2 (Finset.mem_filter.1 hT').2).imp
        (fun h => Finset.sdiff_subset_sdiff h subset_rfl)
        fun h => Finset.sdiff_subset_sdiff h subset_rfl
    · show (C₀.image (· \ m)).image (cubeVertex b') = s
      ext k
      simp only [Finset.mem_image, exists_exists_and_eq_and]
      constructor
      · rintro ⟨S, hS, rfl⟩
        rw [hrep S hS]
        exact (Finset.mem_filter.1 hS).2
      · intro hk
        obtain ⟨S, rfl⟩ := hcube k hk
        have hS : S ∈ C₀ := Finset.mem_filter.2 ⟨Finset.mem_univ S, hk⟩
        exact ⟨S, hS, hrep S hS⟩

set_option maxRecDepth 100000 in
/-- The alternating number of chains of subsets of three coordinates that start with the empty
set is zero. -/
theorem sum_neg_one_pow_basedChain :
    ∑ C : BasedChain 3, (-1 : ℤ) ^ (C.1.card - 1) = 0 := by
  decide +kernel

/-- The triangulation of the three-torus has as many simplices of even as of odd dimension. -/
theorem signedCellSum_one_torusKuhnCW :
    signedCellSum (fun _ : Σ n, cell (Set.univ : Set (Manifold.FlatTorus 3)) n => (1 : ℤ)) = 0 := by
  classical
  rw [TriangulationB.signedCellSum_eq_finsum_faces]
  show ∑ᶠ s : {s : Finset (Fin (3 ^ 3)) // s ∈ (complex 3).faces},
    (-1 : ℤ) ^ (s.1.card - 1) • (1 : ℤ) = 0
  rw [← finsum_comp_equiv (Equiv.ofBijective _ (bijective_image_cubeVertex 3)),
    finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun b _ => ?_
  refine Eq.trans (Finset.sum_congr rfl fun C _ => ?_) sum_neg_one_pow_basedChain
  rw [smul_eq_mul, mul_one]
  show (-1 : ℤ) ^ ((C.1.image (cubeVertex b)).card - 1) = (-1 : ℤ) ^ (C.1.card - 1)
  rw [Finset.card_image_of_injective _ (cubeVertex_injective b)]

/-- The singular field of the triangulated torus vanishes at the barycentres of the simplices. -/
theorem singularCoeff_barycentre {d : ℕ} (s : Finset (Fin (3 ^ d))) (hs : s ∈ (complex d).faces) :
    singularCoeff ((triangulation d).barycentre s hs) = 0 := by
  obtain ⟨b, hb⟩ := exists_isCubePoint_of_mem hs
  have h1 := singularCoeff_eq_cubeLinear ((triangulation d).barycentreCoord s hs)
    (hb _ fun k hk => if_neg hk)
  have h2 : singular ((triangulation d).barycentreCoord s hs).1 = 0 :=
    Manifold.mul_sum_sq_sub_barycentre s
  rw [h2, map_zero] at h1
  exact h1

/-- The centre of the cube in which the zeros of the singular field are removed. -/
noncomputable def cubeCentre : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ => 25 / 48

/-- Where all coefficients of the singular field are equal and not positive, the point lies in
the image of the open ball under the cube chart. -/
theorem mem_ball_of_singularCoeff_eq {q : Manifold.FlatTorus 3} {κ : ℝ} (hκ : κ ≤ 0)
    (h : ∀ j, singularCoeff q j = κ) :
    q ∈ cubeChart cubeCentre '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  obtain ⟨x, rfl, hx⟩ := exists_proj_eq_of_abs_le cubeCentre q
  refine proj_mem_cubeChart_image_ball fun i => ?_
  by_contra hi
  push Not at hi
  obtain ⟨n, f, hn, hf⟩ := eq_zero_or_le_of_singularCoeff_eq hκ h i
  have hc : cubeCentre i = 25 / 48 := rfl
  have h3 := abs_le.1 (hx i)
  rw [hc] at h3 hi
  rcases le_abs.1 hi with h4 | h4 <;> rcases hf with rfl | ⟨hf1, hf2⟩
  · have l1 : ((3 : ℤ) : ℝ) < n := by push_cast; linarith
    have l2 : (n : ℝ) < ((4 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 l1
    have := Int.cast_lt.1 l2
    omega
  · have l1 : ((2 : ℤ) : ℝ) < n := by push_cast; linarith
    have l2 : (n : ℝ) < ((3 : ℤ) : ℝ) := by push_cast; norm_num at hf1; linarith
    have := Int.cast_lt.1 l1
    have := Int.cast_lt.1 l2
    omega
  · have l1 : ((0 : ℤ) : ℝ) < n := by push_cast; linarith
    have l2 : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 l1
    have := Int.cast_lt.1 l2
    omega
  · have l1 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith
    have l2 : (n : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; norm_num at hf1; linarith
    have := Int.cast_lt.1 l1
    have := Int.cast_lt.1 l2
    omega

/-- Continuous coefficients without common zeros give a relative vector field of the torus. -/
theorem isRelativeVectorField_coeff {d : ℕ} {c : Manifold.FlatTorus d → EuclideanSpace ℝ (Fin d)}
    (hc : Continuous c) (h0 : ∀ q, c q ≠ 0) :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 d)
      (fun q : Manifold.FlatTorus d => (c q : TangentSpace (𝓡 d) q)) := by
  refine ⟨continuous_tangent_coeff continuous_id hc, fun q h => h0 q h, fun x hx => ?_⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
  exact absurd hx (notMem_empty x)

/-- Two fields given by coefficients joined by a homotopy of coefficients without zeros are
homologous. -/
theorem homologous_coeff {d : ℕ} {c c' : Manifold.FlatTorus d → EuclideanSpace ℝ (Fin d)}
    (F : ℝ → Manifold.FlatTorus d → EuclideanSpace ℝ (Fin d))
    (hF : Continuous fun a : ℝ × Manifold.FlatTorus d => F a.1 a.2)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, F t q ≠ 0) (hF0 : ∀ q, F 0 q = c q) (hF1 : ∀ q, F 1 q = c' q) :
    SmoothEulerStructure.Homologous (𝓡 d) (fun q => (c q : TangentSpace (𝓡 d) q))
      (fun q => (c' q : TangentSpace (𝓡 d) q)) :=
  fun _ => ⟨fun t q => F t q, (continuous_tangent_coeff continuous_snd hF).continuousOn,
    fun t ht q _ => ⟨h0 t ht q, fun hb => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
      exact absurd hb (notMem_empty q)⟩, fun q _ => ⟨hF0 q, hF1 q⟩⟩

/-- **The data of Turaev's correspondence on the triangulated three-torus.**  There are an Euler
chain through the barycentres inside a ball and coefficients without zeros which outside the
ball are those of the singular field and which give a field homologous to the parallel field of
the first coordinate. -/
theorem exists_eulerChain_torusKuhn :
    ∃ (ξ : EulerChain (Manifold.FlatTorus 3))
      (c : Manifold.FlatTorus 3 → EuclideanSpace ℝ (Fin 3)),
      (∀ k, ξ.point k = (triangulation 3).barycentre k.2.down.1 k.2.down.2.1) ∧
      (∃ ζ : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of ↥(cubeChart cubeCentre '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1))).X 1,
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
            (⟨Subtype.val, continuous_subtype_val⟩ :
              C(↥(cubeChart cubeCentre '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1),
                Manifold.FlatTorus 3)))).f 1).hom
                ζ = ξ.chain) ∧
      Continuous c ∧ (∀ x, c x ≠ 0) ∧
      (∀ x, x ∉ cubeChart cubeCentre '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        c x = singularCoeff x) ∧
      SmoothEulerStructure.Homologous (𝓡 3) (fun q => (c q : TangentSpace (𝓡 3) q))
        (torusFrame 0) := by
  set B : Set (Manifold.FlatTorus 3) :=
    cubeChart cubeCentre '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 with hB
  let Z : Set (Manifold.FlatTorus 3) :=
    {q | (∀ j, singularCoeff q j = singularCoeff q 0) ∧ singularCoeff q 0 ≤ 0}
  have hcoord : ∀ j, Continuous fun q : Manifold.FlatTorus 3 => singularCoeff q j := fun j =>
    (EuclideanSpace.proj j).continuous.comp continuous_singularCoeff
  have hZc : IsClosed Z := by
    have e : Z = (⋂ j, {q | singularCoeff q j = singularCoeff q 0}) ∩
        {q | singularCoeff q 0 ≤ 0} := by
      ext q
      simp [Z]
    rw [e]
    exact (isClosed_iInter fun j => isClosed_eq (hcoord j) (hcoord 0)).inter
      (isClosed_le (hcoord 0) continuous_const)
  have hZB : Z ⊆ B := fun q hq => mem_ball_of_singularCoeff_eq hq.2 hq.1
  have hφ := isOpenEmbedding_cubeChart cubeCentre
  have hBo : IsOpen B := hφ.isOpenMap _ isOpen_ball
  obtain ⟨μ, hμ0, hμ1, hμ⟩ := exists_continuous_zero_one_of_isClosed hBo.isClosed_compl hZc
    (disjoint_left.2 fun q h1 h2 => h1 (hZB h2))
  obtain ⟨L, hL⟩ := (isCompact_univ (X := Manifold.FlatTorus 3)).exists_bound_of_continuousOn
    (hcoord 0).continuousOn
  set K : ℝ := |L| + 1 with hK
  have hKpos : 0 < K := by positivity
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ => 1
  -- a convex combination with the constant field has no zero
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q,
      (1 - t) • singularCoeff q + ((1 - t) * (K * μ q) + t) • v ≠ 0 := by
    intro t ht q h
    have hj : ∀ j, (1 - t) * singularCoeff q j + ((1 - t) * (K * μ q) + t) = 0 := fun j => by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z j) h
      simpa [v] using this
    rcases ht.2.eq_or_lt with rfl | ht1
    · simpa using hj 0
    have hs : 0 < 1 - t := by linarith
    have hμ' : 0 ≤ (1 - t) * (K * μ q) := by
      have := (hμ q).1
      positivity
    have hκ : singularCoeff q 0 ≤ 0 := by nlinarith [hj 0, ht.1]
    have hq : q ∈ Z := ⟨fun j => by nlinarith [hj 0, hj j], hκ⟩
    have h1 : μ q = 1 := hμ1 hq
    have h2 := hL q (mem_univ q)
    rw [Real.norm_eq_abs] at h2
    have h3 := (abs_le.1 h2).1
    have h4 : L ≤ |L| := le_abs_self L
    have h5 := hj 0
    rw [h1, mul_one] at h5
    nlinarith [mul_lt_mul_of_pos_left (show -K < singularCoeff q 0 by linarith) hs, ht.1]
  let c : Manifold.FlatTorus 3 → EuclideanSpace ℝ (Fin 3) := fun q => singularCoeff q + (K * μ q) • v
  have hc : Continuous c :=
    continuous_singularCoeff.add ((continuous_const.mul μ.continuous).smul continuous_const)
  have hc0 : ∀ q, c q ≠ 0 := fun q => by
    simpa [c] using key 0 (left_mem_Icc.2 zero_le_one) q
  have hout : ∀ q, q ∉ B → c q = singularCoeff q := fun q hq => by
    have h1 : μ q = 0 := hμ0 hq
    simp [c, h1]
  have hbary : ∀ s (hs : s ∈ (triangulation 3).faces), (triangulation 3).barycentre s hs ∈ B := by
    intro s hs
    by_contra hq
    exact hc0 _ ((hout _ hq).trans (singularCoeff_barycentre s hs))
  have hP : PathConnectedSpace ↥B :=
    isPathConnected_iff_pathConnectedSpace.1
      (((convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).isPathConnected
        (nonempty_ball.2 one_pos)).image hφ.continuous)
  obtain ⟨ξ, hξ, ζ, hζ⟩ := (triangulation 3).exists_eulerChain_barycentre
    signedCellSum_one_torusKuhnCW _ hbary
  refine ⟨ξ, c, hξ, ⟨ζ, hζ⟩, hc, hc0, hout, ?_⟩
  -- the field is homologous to the constant field, and that to the parallel field
  have h1 : SmoothEulerStructure.Homologous (𝓡 3) (fun q => (c q : TangentSpace (𝓡 3) q))
      (fun q : Manifold.FlatTorus 3 => (v : TangentSpace (𝓡 3) q)) := by
    refine homologous_coeff (fun t q => (1 - t) • singularCoeff q +
      ((1 - t) * (K * μ q) + t) • v) ?_ key (fun q => by simp [c]) (fun q => by simp)
    exact ((continuous_const.sub continuous_fst).smul
      (continuous_singularCoeff.comp continuous_snd)).add
      ((((continuous_const.sub continuous_fst).mul
        (continuous_const.mul (μ.continuous.comp continuous_snd))).add continuous_fst).smul
        continuous_const)
  refine h1.trans (homologous_coeff (fun t _ => (1 - t) • v +
    t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
    (((continuous_const.sub continuous_fst).smul continuous_const).add
      (continuous_fst.smul continuous_const)) (fun t _ q h => ?_) (fun q => by simp)
    fun q => ?_)
  · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) h
    have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) h
    simp [v] at h0 h2
  · show (1 - 1 : ℝ) • v + (1 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) = _
    simp [torusFrame_apply]

end TorusKuhn
