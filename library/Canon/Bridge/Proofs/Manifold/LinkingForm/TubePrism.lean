/-
A prism round the core of an oriented tube, and its cap product with a cocycle.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Manifold.FundamentalCycle
import Canon.Lemmas.Manifold.InteriorEuclidean
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Lemmas.AlgebraicTopology.CapLeibniz
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Other.Proofs.Lemmas.Manifold.CupCube.TubeChain
import Canon.Other.Proofs.Manifold.LinkingForm

/-!
# The prism round the core of a tube

In the coordinates `(θ, re, im)` of an oriented tube the product of a triangle about the core and
one turn is the sum of three signed affine simplices.  A fundamental cycle of a closed oriented
3-manifold is homologous to this prism relative to the complement of the core, and the cap
product of the prism with a cochain which vanishes off the core is the value of the cochain on
the triangle times one longitude.

## Main results

* `Canon.IsOrientedTube.singularChainBoundary_prism_mem`: the boundary of the prism lies over the
  sides of the triangle.
* `Canon.IsOrientedTube.isLocalCycleAt_prism`: the prism represents the orientation along the core.
* `Canon.IsOrientedTube.exists_capChain_sub_eq_boundary`: the cap product of a fundamental cycle
  with a cocycle which vanishes off the core.
-/

noncomputable section

open Set Module AlgebraicTopology CategoryTheory Simplicial Opposite
open scoped Manifold ContDiff Topology

namespace Canon

open TubeChain (corner combination_ne_zero)

/-- The point with angle `θ` and transverse coordinate `z` in the coordinates of a solid torus. -/
def tubePoint (θ : ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 3) := !₂[θ, z.re, z.im]

@[simp] theorem tubePoint_zero (θ : ℝ) (z : ℂ) : tubePoint θ z 0 = θ := rfl

@[simp] theorem tubePoint_one (θ : ℝ) (z : ℂ) : tubePoint θ z 1 = z.re := rfl

@[simp] theorem tubePoint_two (θ : ℝ) (z : ℂ) : tubePoint θ z 2 = z.im := rfl

/-- The angles of the vertices of the three simplices of the prism, of height one turn. -/
def prismAngle : Fin 3 → Fin 4 → ℝ :=
  ![![0, 2 * Real.pi, 2 * Real.pi, 2 * Real.pi], ![0, 0, 2 * Real.pi, 2 * Real.pi],
    ![0, 0, 0, 2 * Real.pi]]

/-- The corners of the triangle under the vertices of the three simplices of the prism. -/
def prismCorner : Fin 3 → Fin 4 → Fin 3 := ![![0, 0, 1, 2], ![0, 1, 1, 2], ![0, 1, 2, 2]]

/-- The vertices of the three simplices of the prism over the triangle. -/
def prismVertices (i : Fin 3) (j : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  tubePoint (prismAngle i j) (corner (prismCorner i j))

/-- The continuity of the coordinates of a solid torus. -/
theorem continuous_solidTorusCoord : Continuous solidTorusCoord := by
  have h : solidTorusCoord = fun v : EuclideanSpace ℝ (Fin 3) =>
      (Circle.exp (v 0), (v 1 : ℂ) + (v 2 : ℂ) * Complex.I) :=
    funext fun v => Prod.ext rfl (Complex.ext (by simp [solidTorusCoord])
      (by simp [solidTorusCoord]))
  rw [h]
  fun_prop

theorem solidTorusCoord_tubePoint (θ : ℝ) (z : ℂ) :
    solidTorusCoord (tubePoint θ z) = (Circle.exp θ, z) :=
  Prod.ext rfl (Complex.ext rfl rfl)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {K : Set M}
  {τ : Circle × ℂ → M}

namespace IsOrientedTube

variable (hτ : IsOrientedTube o.toOther K τ)

/-- The tube read in the coordinates `(θ, re, im)`. -/
def coordMap : C(EuclideanSpace ℝ (Fin 3), M) :=
  ⟨fun v => τ (solidTorusCoord v),
    hτ.isOpenEmbedding.continuous.comp continuous_solidTorusCoord⟩

theorem coordMap_eq_iff (v w : EuclideanSpace ℝ (Fin 3)) :
    hτ.coordMap v = hτ.coordMap w ↔
      (∃ n : ℤ, v 0 = w 0 + n * (2 * Real.pi)) ∧ v 1 = w 1 ∧ v 2 = w 2 := by
  change τ _ = τ _ ↔ _
  rw [hτ.isOpenEmbedding.injective.eq_iff, solidTorusCoord, solidTorusCoord, Prod.ext_iff,
    Circle.exp_eq_exp, Complex.ext_iff]

/-- The triangle of the tube at the angle zero. -/
def disc : (TopCat.toSSet.obj (TopCat.of M)) _⦋2⦌ :=
  SingularSimplex.affineSimplex hτ.coordMap fun k => tubePoint 0 (corner k)

/-- One longitude through the first corner of the triangle. -/
def longitudeSimplex : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌ :=
  SingularSimplex.seg hτ.coordMap (tubePoint 0 (corner 0)) (tubePoint (2 * Real.pi) (corner 0))

/-- The signed sum of the three simplices of the prism. -/
def prism : singularChain M 3 :=
  Finsupp.single (SingularSimplex.affineSimplex hτ.coordMap (prismVertices 0)) 1 -
    Finsupp.single (SingularSimplex.affineSimplex hτ.coordMap (prismVertices 1)) 1 +
    Finsupp.single (SingularSimplex.affineSimplex hτ.coordMap (prismVertices 2)) 1

/-- The part of the tube over the sides of the triangle. -/
def sides (τ : Circle × ℂ → M) : Set M :=
  τ '' (univ ×ˢ ⋃ a : Fin 3, ⋃ b : Fin 3, segment ℝ (corner a) (corner b))

include hτ in
theorem isClosed_sides [T2Space M] : IsClosed (sides τ) :=
  ((isCompact_univ.prod (isCompact_iUnion fun a => isCompact_iUnion fun b => by
      rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop))).image hτ.isOpenEmbedding.continuous).isClosed

include hτ in
theorem sides_subset_compl : sides τ ⊆ Kᶜ := by
  rintro _ ⟨⟨w, z⟩, ⟨-, hz⟩, rfl⟩
  simp only [mem_iUnion, segment_eq_image] at hz
  obtain ⟨a, b, t, -, rfl⟩ := hz
  exact hτ.notMem (combination_ne_zero a b (sub_add_cancel 1 t))

/-- An affine simplex over two corners lies over the sides. -/
theorem toMap_affineSimplex_mem_sides {n : ℕ} (θ : Fin (n + 1) → ℝ) (c : Fin (n + 1) → Fin 3)
    (a b : Fin 3) (h : ∀ k, c k = a ∨ c k = b) (t : stdSimplex ℝ (Fin (n + 1))) :
    SingularSimplex.toMap (SingularSimplex.affineSimplex hτ.coordMap
      fun k => tubePoint (θ k) (corner (c k))) t ∈ sides τ := by
  classical
  rw [SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
  refine ⟨solidTorusCoord (SingularSimplex.affine _ t), ⟨trivial, ?_⟩, rfl⟩
  refine mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨b, ?_⟩⟩
  have hmem : (solidTorusCoord (SingularSimplex.affine
      (fun k => tubePoint (θ k) (corner (c k))) t)).2 = ∑ k, t k • corner (c k) := by
    apply Complex.ext <;>
      simp [solidTorusCoord, SingularSimplex.affine_apply, Complex.re_sum, Complex.im_sum,
        Finset.sum_apply]
  rw [hmem]
  refine (convex_segment (corner a) (corner b)).sum_mem (fun k _ => stdSimplex.zero_le t k)
    (stdSimplex.sum_eq_one t) fun k _ => ?_
  rcases h k with h1 | h1 <;> rw [h1]
  · exact left_mem_segment _ _ _
  · exact right_mem_segment _ _ _

/-- The triangle after one turn is the triangle. -/
theorem affineSimplex_turn :
    SingularSimplex.affineSimplex hτ.coordMap (fun k => tubePoint (2 * Real.pi) (corner k)) =
      hτ.disc := by
  refine SingularSimplex.ext_toMap fun t => ?_
  simp only [disc, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap,
    ContinuousMap.comp_apply]
  refine (hτ.coordMap_eq_iff _ _).2 ⟨⟨1, ?_⟩, ?_, ?_⟩ <;>
    simp [SingularSimplex.affine_apply, ← Finset.sum_mul, stdSimplex.sum_eq_one, Finset.sum_apply]

/-- The boundary of the prism lies over the sides of the triangle. -/
theorem singularChainBoundary_prism_mem :
    singularChainBoundary M 3 hτ.prism ∈ singularChainsIn M (sides τ) 2 := by
  have off : ∀ (i : Fin 3) (l : Fin 4) (a b : Fin 3),
      (∀ k, prismCorner i (l.succAbove k) = a ∨ prismCorner i (l.succAbove k) = b) →
      Finsupp.single (SingularSimplex.affineSimplex hτ.coordMap (prismVertices i ∘ l.succAbove))
          (1 : ℤ) ∈ singularChainsIn M (sides τ) 2 := fun i l a b h =>
    single_mem_singularChainsIn_of_forall_mem _
      (hτ.toMap_affineSimplex_mem_sides (prismAngle i ∘ l.succAbove)
        (prismCorner i ∘ l.succAbove) a b h) 1
  rw [prism, map_add, map_sub]
  simp only [singularChainBoundary_single_succ, Nat.reduceAdd, Fin.sum_univ_four,
    SingularSimplex.δ_affineSimplex, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, pow_zero, pow_one, one_smul,
    show ((-1 : ℤ)) ^ 2 = 1 by norm_num, show ((-1 : ℤ)) ^ 3 = -1 by norm_num, neg_smul]
  have top : prismVertices 0 ∘ (0 : Fin 4).succAbove =
      fun k => tubePoint (2 * Real.pi) (corner k) := by
    ext1 k; fin_cases k <;> simp [prismVertices, prismAngle, prismCorner]
  have bottom : prismVertices 2 ∘ (3 : Fin 4).succAbove = fun k => tubePoint 0 (corner k) := by
    ext1 k; fin_cases k <;> simp [prismVertices, prismAngle, prismCorner, Fin.succAbove]
  have mid₁ : prismVertices 1 ∘ (1 : Fin 4).succAbove =
      prismVertices 0 ∘ (1 : Fin 4).succAbove := by
    ext1 k; fin_cases k <;> simp [prismVertices, prismAngle, prismCorner, Fin.succAbove]
  have mid₂ : prismVertices 2 ∘ (2 : Fin 4).succAbove =
      prismVertices 1 ∘ (2 : Fin 4).succAbove := by
    ext1 k; fin_cases k <;> simp [prismVertices, prismAngle, prismCorner, Fin.succAbove]
  rw [top, bottom, mid₁, mid₂, hτ.affineSimplex_turn]
  have h02 := off 0 2 0 2 (by decide)
  have h03 := off 0 3 0 1 (by decide)
  have h10 := off 1 0 1 2 (by decide)
  have h13 := off 1 3 0 1 (by decide)
  have h20 := off 2 0 1 2 (by decide)
  have h21 := off 2 1 0 2 (by decide)
  convert add_mem (add_mem (sub_mem h02 h03) (sub_mem h13 h10)) (sub_mem h20 h21) using 1
  simp only [disc]
  abel

/-- The cap product of the prism with a cochain which vanishes on the simplices over the sides is
the value on the triangle times one longitude. -/
theorem capChain_prism (α : singularCochain M ℤ 2)
    (hα : ∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ sides τ) → α σ = 0) :
    capChain 1 2 3 α hτ.prism = α hτ.disc • Finsupp.single hτ.longitudeSimplex (1 : ℤ) := by
  have hmap : ∀ {m : ℕ} (f : ⦋m⦌ ⟶ ⦋3⦌) (v : Fin 4 → EuclideanSpace ℝ (Fin 3)),
      (TopCat.toSSet.obj (TopCat.of M)).map f.op (SingularSimplex.affineSimplex hτ.coordMap v) =
        SingularSimplex.affineSimplex hτ.coordMap (v ∘ f.toOrderHom) := by
    intro m f v
    refine SingularSimplex.ext_toMap fun t => ?_
    exact congrArg hτ.coordMap (SingularSimplex.affine_map v f.toOrderHom t)
  have top : prismVertices 0 ∘ (backFace 2 3).toOrderHom =
      fun k => tubePoint (2 * Real.pi) (corner k) := by
    ext1 k; fin_cases k <;> rfl
  have front : prismVertices 0 ∘ (frontFace 1 3).toOrderHom =
      ![tubePoint 0 (corner 0), tubePoint (2 * Real.pi) (corner 0)] := by
    ext1 k; fin_cases k <;> rfl
  have h1 : α (SingularSimplex.affineSimplex hτ.coordMap
      (prismVertices 1 ∘ (backFace 2 3).toOrderHom)) = 0 :=
    hα _ (hτ.toMap_affineSimplex_mem_sides (prismAngle 1 ∘ (backFace 2 3).toOrderHom)
      (prismCorner 1 ∘ (backFace 2 3).toOrderHom) 1 2
      (fun k => by fin_cases k <;> first | (exact Or.inl rfl) | (exact Or.inr rfl)))
  have h2 : α (SingularSimplex.affineSimplex hτ.coordMap
      (prismVertices 2 ∘ (backFace 2 3).toOrderHom)) = 0 :=
    hα _ (hτ.toMap_affineSimplex_mem_sides (prismAngle 2 ∘ (backFace 2 3).toOrderHom)
      (prismCorner 2 ∘ (backFace 2 3).toOrderHom) 1 2
      (fun k => by fin_cases k <;> first | (exact Or.inl rfl) | (exact Or.inr rfl)))
  simp only [prism, capChain, map_add, map_sub, Finsupp.linearCombination_single, one_smul]
  rw [hmap, hmap, hmap, hmap, hmap, hmap, h1, h2, top, front, hτ.affineSimplex_turn]
  simp only [Finsupp.single_zero, sub_zero, add_zero, Finsupp.smul_single, smul_eq_mul, mul_one,
    longitudeSimplex, SingularSimplex.seg]

/-- The point of the core at five sixths of a turn, in the coordinates of the tube. -/
def prismCentre : EuclideanSpace ℝ (Fin 3) := tubePoint (5 / 6 * (2 * Real.pi)) 0

omit hτ in
/-- Barycentric coordinates of the chosen point of the core in the first simplex. -/
theorem exists_affine_prismVertices_eq :
    ∃ t : stdSimplex ℝ (Fin 4), (∀ k, 0 < t k) ∧
      SingularSimplex.affine (prismVertices 0) t = prismCentre := by
  let t₀ : stdSimplex ℝ (Fin 4) :=
    ⟨![1 / 6, 1 / 6, 1 / 3, 1 / 3], fun k => by fin_cases k <;> simp,
      by simp [Fin.sum_univ_four]; norm_num⟩
  have ht : ∀ k, t₀ k = ![(1 / 6 : ℝ), 1 / 6, 1 / 3, 1 / 3] k := fun _ => rfl
  refine ⟨t₀, fun k => by rw [ht]; fin_cases k <;> simp, ?_⟩
  ext i
  fin_cases i <;>
    simp [SingularSimplex.affine_apply, Fin.sum_univ_four, prismVertices, prismAngle, prismCorner,
      ht, corner, prismCentre, tubePoint] <;> ring

/-- The chosen point lies on the core. -/
theorem coordMap_prismCentre_mem : hτ.coordMap prismCentre ∈ K := by
  have h : τ (Circle.exp (5 / 6 * (2 * Real.pi)), 0) ∈ range fun z : Circle => τ (z, 0) := ⟨_, rfl⟩
  change τ (solidTorusCoord prismCentre) ∈ K
  rw [prismCentre, solidTorusCoord_tubePoint]
  exact hτ.range_core ▸ h

/-- The last two simplices of the prism miss the chosen point. -/
theorem single_prismVertices_mem_compl {k : Fin 3} (hk : k ≠ 0) :
    Finsupp.single (SingularSimplex.affineSimplex hτ.coordMap (prismVertices k)) (1 : ℤ) ∈
      singularChainsIn M {hτ.coordMap prismCentre}ᶜ 3 := by
  refine single_mem_singularChainsIn_of_forall_mem _ ?_ 1
  intro t e
  have hπ : 0 < 2 * Real.pi := by positivity
  rw [mem_singleton_iff, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap,
    ContinuousMap.comp_apply, hτ.coordMap_eq_iff] at e
  obtain ⟨⟨n, hn⟩, hre, him⟩ := e
  have hsum : t 0 + t 1 + t 2 + t 3 = 1 := by
    rw [← Fin.sum_univ_four (f := fun l => t l)]; exact stdSimplex.sum_eq_one t
  have hpos : ∀ l, 0 ≤ t l := fun l => stdSimplex.zero_le t l
  have := hpos 0; have := hpos 1; have := hpos 2; have := hpos 3
  fin_cases k
  · exact hk rfl
  all_goals
    simp [SingularSimplex.affine_apply, Fin.sum_univ_four, prismVertices, prismAngle, prismCorner,
      corner, prismCentre, tubePoint] at hn hre him
  · have e : t 2 + t 3 = 5 / 6 + n := by
      apply mul_right_cancel₀ hπ.ne'; linarith
    rcases le_or_gt 0 n with hn0 | hn0
    · have : (0 : ℝ) ≤ n := by exact_mod_cast hn0
      linarith
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
      linarith
  · have e : t 3 = 5 / 6 + n := by
      apply mul_right_cancel₀ hπ.ne'; linarith
    rcases le_or_gt 0 n with hn0 | hn0
    · have : (0 : ℝ) ≤ n := by exact_mod_cast hn0
      linarith
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
      linarith

/-- The differential of the tube in coordinates is an equivalence, and it carries a positive
basis to a positive frame. -/
theorem exists_linearEquiv_coordMap (v : EuclideanSpace ℝ (Fin 3))
    (w : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (hw : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det w) :
    ∃ (L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
      (e : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) ≃ Fin 3)
      (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3))),
      HasFDerivAt (fun q => extChartAt (𝓡 3) (hτ.coordMap v) (hτ.coordMap q))
        (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) v ∧
      (∀ i, (e i : ℕ) = i) ∧ (∀ i, b i = L (w (e i))) ∧
      b.orientation = o.toFun (hτ.coordMap v) := by
  obtain ⟨h3, hframe⟩ := hτ.orientation v
  let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    differential (𝓡 3) (𝓡 3) (τ ∘ solidTorusCoord) v
  have hTi : Function.Injective T := by
    obtain ⟨f, -, -, hf⟩ := hframe
    have hli : LinearIndependent ℝ fun i => T (EuclideanSpace.single (Fin.cast h3 i) 1) := by
      by_contra h
      exact hf.ne' (f.map_linearDependent _ h)
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hu' : ∑ i : Fin 3, u i • T (EuclideanSpace.single i 1) = 0 := by
      rw [← hu]
      conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr u]
      simp
    have hz := Fintype.linearIndependent_iff.1 (hli.comp (Fin.cast h3.symm)
      (Fin.cast_injective _)) (fun i => u i) (by simpa using hu')
    ext i
    simpa using hz i
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearEquiv.ofInjectiveEndo T.toLinearMap hTi).toContinuousLinearEquiv
  have hLT : ∀ u, L u = T u := fun u => rfl
  have hmd : MDifferentiableAt (𝓡 3) (𝓡 3) (τ ∘ solidTorusCoord) v := by
    by_contra hnd
    have hT0 : T = 0 := mfderiv_zero_of_not_mdifferentiableAt hnd
    exact absurd (@hTi (EuclideanSpace.single 0 1) 0 (by simp [hT0])) (by simp)
  have hL : HasFDerivAt (fun q => extChartAt (𝓡 3) (hτ.coordMap v) (hτ.coordMap q))
      (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) v := by
    have h := hmd.hasMFDerivAt.2
    rw [show (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = T from
      ContinuousLinearMap.ext hLT]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, id_eq, ModelWithCorners.range_eq_univ] at h
    exact hasFDerivWithinAt_univ.1 h
  let e : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) ≃ Fin 3 := finCongr h3
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (w.map L.toLinearEquiv).reindex e.symm
  have hbi : ∀ i, b i = L (w (e i)) := fun i =>
    (Basis.reindex_apply _ _ _).trans (Basis.map_apply _ _ _)
  refine ⟨L, e, b, hL, fun i => rfl, hbi, ?_⟩
  symm
  refine (isPositiveFrame_basis_iff _ b).1 ?_
  obtain ⟨f, hf, hfo, hfv⟩ := hframe
  refine ⟨f, hf, hfo, ?_⟩
  let F : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→ₗ[ℝ] ℝ :=
    (f.domDomCongr e).compLinearMap T.toLinearMap
  let f₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hs : F f₀ = f fun i => T (EuclideanSpace.single (Fin.cast h3 i) 1) := by
    change f (fun i => T (f₀ (e i))) = _
    simp [f₀, e]
  have hFe := congrArg (fun G => G w) (F.eq_smul_basis_det f₀)
  simp only [AlternatingMap.smul_apply, smul_eq_mul] at hFe
  have hpos : 0 < F w := by
    rw [hFe, hs]
    exact mul_pos hfv hw
  have hbF : (b : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3)) =
      fun i => T (w (e i)) := funext fun i => (hbi i).trans (hLT _)
  exact lt_of_lt_of_eq hpos (congrArg f hbF).symm

omit hτ in
/-- The edge vectors of the first simplex form a positive basis. -/
theorem exists_basis_prismVertices :
    ∃ w : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det w ∧
        ∀ j, w j = prismVertices 0 j.succ - prismVertices 0 0 := by
  let f₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let v := fun j : Fin 3 => prismVertices 0 j.succ - prismVertices 0 0
  have hdet : f₀.det v = 3 * (2 * Real.pi) := by
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp [f₀, v, Basis.toMatrix_apply, prismVertices, prismAngle, prismCorner, corner, tubePoint]
    ring
  have h := (f₀.is_basis_iff_det).2 (isUnit_iff_ne_zero.2 (by rw [hdet]; positivity))
  refine ⟨Basis.mk h.1 h.2.ge, ?_, fun j => Basis.mk_apply _ _ j⟩
  rw [Basis.coe_mk]
  exact lt_of_lt_of_eq (by positivity) hdet.symm

/-- The first simplex represents the orientation at the chosen point. -/
theorem isLocalCycleAt_first :
    Manifold.IsLocalCycleAt o
      (Finsupp.single (SingularSimplex.affineSimplex hτ.coordMap (prismVertices 0)) 1)
      (hτ.coordMap prismCentre) := by
  let D : Set (EuclideanSpace ℝ (Fin 3)) :=
    (fun v => v 0) ⁻¹'
      Ioo (5 / 6 * (2 * Real.pi) - 2 * Real.pi) (5 / 6 * (2 * Real.pi) + 2 * Real.pi)
  have hπ : 0 < 2 * Real.pi := by positivity
  have hD : IsOpen D := isOpen_Ioo.preimage (by fun_prop)
  have hpD : prismCentre ∈ D := by
    simp only [D, mem_preimage, prismCentre, tubePoint_zero, mem_Ioo]
    constructor <;> linarith
  have hgp : ∀ q ∈ D, hτ.coordMap q = hτ.coordMap prismCentre → q = prismCentre := fun q hq e => by
    obtain ⟨⟨n, hn⟩, h1, h2⟩ := (hτ.coordMap_eq_iff _ _).1 e
    simp only [D, mem_preimage, mem_Ioo, hn, prismCentre, tubePoint_zero] at hq
    obtain rfl : n = 0 := by
      have hl : (-1 : ℝ) < n := by nlinarith
      have hu : (n : ℝ) < 1 := by nlinarith
      have : -1 < n := by exact_mod_cast hl
      have : n < 1 := by exact_mod_cast hu
      omega
    ext i
    fin_cases i
    · simpa using hn
    · exact h1
    · exact h2
  have ha : ∀ t : stdSimplex ℝ (Fin 4), SingularSimplex.affine (prismVertices 0) t ∈ D := by
    intro t
    have hsum : t 0 + t 1 + t 2 + t 3 = 1 := by
      rw [← Fin.sum_univ_four (f := fun l => t l)]; exact stdSimplex.sum_eq_one t
    have h : SingularSimplex.affine (prismVertices 0) t 0 = (t 1 + t 2 + t 3) * (2 * Real.pi) := by
      simp [SingularSimplex.affine_apply, Fin.sum_univ_four, prismVertices, prismAngle,
        prismCorner, tubePoint]; ring
    have := stdSimplex.zero_le t 0; have := stdSimplex.zero_le t 1
    have := stdSimplex.zero_le t 2; have := stdSimplex.zero_le t 3
    simp only [D, mem_preimage, h, mem_Ioo]
    constructor <;> nlinarith
  obtain ⟨t₀, ht₀, h₀⟩ := exists_affine_prismVertices_eq
  obtain ⟨w, hwpos, hw⟩ := exists_basis_prismVertices
  obtain ⟨L, e, b, hL, he, hbi, hbo⟩ := hτ.exists_linearEquiv_coordMap prismCentre w hwpos
  exact Manifold.isLocalCycleAt_single_affineSimplexOn finrank_euclideanSpace_fin
    hτ.coordMap.continuous.continuousOn (hD.mem_nhds hpD) BoundarylessManifold.isInteriorPoint
    hgp L hL (prismVertices 0) ha t₀ ht₀ h₀ b (fun i k hk => by
      obtain rfl : k = (e i).succ := Fin.ext (by simpa [he] using hk)
      exact (hbi i).trans (congrArg (⇑L) (hw (e i)))) 1 (Or.inl ⟨hbo, rfl⟩)

/-- The prism represents the orientation at every point of the core. -/
theorem isLocalCycleAt_prism [T2Space M] {x : M} (hx : x ∈ K) :
    Manifold.IsLocalCycleAt o hτ.prism x := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have hp := hτ.coordMap_prismCentre_mem
  have hall : Manifold.IsLocalCycleAt o hτ.prism (hτ.coordMap prismCentre) :=
    hτ.isLocalCycleAt_first.of_homologousRel ⟨0, _,
      add_mem (neg_mem (hτ.single_prismVertices_mem_compl (k := 1) (by decide)))
        (hτ.single_prismVertices_mem_compl (k := 2) (by decide)),
      by rw [map_zero, prism]; abel⟩
  have hKc : IsPreconnected K := by
    rw [← hτ.range_core]
    exact isPreconnected_range (hτ.isOpenEmbedding.continuous.comp (by fun_prop))
  have hKs : K ⊆ (sides τ)ᶜ := subset_compl_comm.1 hτ.sides_subset_compl
  let Ω : Set M := connectedComponentIn (sides τ)ᶜ (hτ.coordMap prismCentre)
  have hΩs : sides τ ⊆ Ωᶜ := subset_compl_comm.1 (connectedComponentIn_subset _ _)
  have hbd : singularChainBoundary M 3 hτ.prism ∈ singularChainsIn M Ωᶜ (3 - 1) :=
    singularChainsIn_mono hΩs 2 hτ.singularChainBoundary_prism_mem
  exact Manifold.IsLocalCycleAt.of_isPreconnected (Ω := Ω) finrank_euclideanSpace_fin
    ((hτ.isClosed_sides.isOpen_compl).connectedComponentIn (x := hτ.coordMap prismCentre))
    isPreconnected_connectedComponentIn (fun y _ => BoundarylessManifold.isInteriorPoint) hbd
    (mem_connectedComponentIn (hKs hp))
    (hKc.subset_connectedComponentIn hp hKs hx) hall

/-- The cap product of a fundamental cycle with a cocycle which vanishes off the core is
homologous to the value of the cocycle on the triangle times one longitude. -/
theorem exists_capChain_sub_eq_boundary [T2Space M] [CompactSpace M]
    {μ : singularChain M 3} (hμ : Manifold.IsFundamentalCycle o μ)
    (α : singularCochain M ℤ 2) (hα : singularCoboundary ℤ M ℤ 2 α = 0)
    (hK : ∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ Kᶜ) → α σ = 0) :
    ∃ a : singularChain M 2, singularChainBoundary M 2 a =
      capChain 1 2 3 α μ - α hτ.disc • Finsupp.single hτ.longitudeSimplex (1 : ℤ) := by
  have hKcomp : IsCompact K := by
    rw [← hτ.range_core]
    exact isCompact_range (hτ.isOpenEmbedding.continuous.comp (by fun_prop))
  have hbμ : singularChainBoundary M 3 μ = 0 := hμ.boundary_eq_zero
  obtain ⟨w, u, hu, hw⟩ := (Manifold.isLocallyDetected_of_isInteriorPoint (I := 𝓡 3) (by simp)
    hKcomp fun y _ => BoundarylessManifold.isInteriorPoint).2 (μ - hτ.prism)
    (by
      rw [map_sub, hbμ, zero_sub]
      exact neg_mem (singularChainsIn_mono hτ.sides_subset_compl _
        hτ.singularChainBoundary_prism_mem))
    (fun y hy => by
      obtain ⟨w, u, hu, hw⟩ := Manifold.IsLocalCycleAt.homologousRel (by simp)
        BoundarylessManifold.isInteriorPoint (hτ.isLocalCycleAt_prism hy)
        (show Manifold.IsLocalCycleAt o μ y from hμ.2.2 y BoundarylessManifold.isInteriorPoint)
      exact ⟨-w, -u, neg_mem hu, by rw [map_neg, hw]; abel⟩)
  have hcu : capChain 1 2 3 α u = 0 := by
    rw [capChain, Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun s hs => ?_
    change u s • Finsupp.single _ (α _) = 0
    rw [hK _ fun t => ?_, Finsupp.single_zero, smul_zero]
    rw [← SingularSimplex.ofMap_toMap s]
    exact (mem_singularChainsIn_iff u).1 hu s hs _
  refine ⟨-capChain 2 2 4 α w, ?_⟩
  have h := capChain_singularChainBoundary 1 2 4 rfl α hα w
  rw [hw] at h
  rw [map_neg, ← h]
  change -(capChain 1 2 3 α (0 - (μ - hτ.prism) - u)) = _
  rw [map_sub, map_sub, map_sub, map_zero, hcu,
    hτ.capChain_prism α fun σ hσ => hK σ fun t => hτ.sides_subset_compl (hσ t)]
  abel

end IsOrientedTube

end Canon
